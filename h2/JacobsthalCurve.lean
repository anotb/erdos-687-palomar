-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalStamp
public import JacobsthalLocus

@[expose] public section

open Finset Real Polynomial
open scoped Classical Polynomial.Bivariate

noncomputable section

namespace Jacobsthal.Cartesian

open Denominator Signed Signed.Boundary Interpolation

structure Curve (limit : ℕ) where
  order : ℕ
  short : order ≤ limit
  table : Table order
  nonzero : bivariate table ≠ 0

def Curve.through {limit : ℕ} (curve : Curve limit) (horizontal vertical : ℕ) : Prop :=
  (bivariate curve.table).evalEval (horizontal : ℤ) (vertical : ℤ) = 0

namespace Packet

variable {ell : ℝ} {window : ℕ} {residue : ℕ → ℕ}

def accepted (packet : Packet ell window residue) (original : ℕ → ℕ)
    (horizontal vertical : ℕ) : Prop :=
  ∃ primes ⊆ block packet.start,
    ((block packet.start).card : ℝ) / exp (gain ell) ^ 2 ≤ primes.card ∧
    ∀ modulus ∈ primes, ∃ slope ∈ packet.slopes modulus,
      (vertical + horizontal * slope) % modulus = original modulus % modulus

theorem accepts (packet : Packet ell window residue) {original : ℕ → ℕ}
    {horizontal vertical : ℕ} (affine : Affine original residue vertical horizontal (log window / 3)) :
    packet.accepted original horizontal vertical := by
  let actual := Buchstab.inherited residue packet.prime
  refine ⟨hits (block packet.start) actual packet.test (exp (-1.2 * gain ell)),
    filter_subset _ _, ?_, ?_⟩
  · have identity : exp (-2 * gain ell) = (exp (gain ell) ^ 2)⁻¹ := by
      rw [← exp_nat_mul, ← exp_neg]
      congr 1
      push_cast
      ring
    rw [div_eq_mul_inv, ← identity]
    exact packet.success.coverage
  intro modulus present
  obtain ⟨member, hit⟩ := mem_filter.mp present
  have upper := packet.upper
  rw [packet.child] at upper
  exact pulled_hit (lists := Lists.kept packet.test (exp (-1.2 * gain ell)))
    affine packet.large packet.panel upper modulus member hit

theorem same_accepted {other : ℕ} {next : ℕ → ℕ}
    {first : Packet ell window residue} {second : Packet ell other next}
    (same : first.stamp = second.stamp) : first.accepted = second.accepted := by
  obtain ⟨start, lists⟩ := reconstruct same
  funext original horizontal vertical
  unfold accepted
  rw [start, lists]

theorem curve {root limit : ℕ} (packet : Packet (log (log root)) window residue)
    (original : ℕ → ℕ) (size : window ≤ root) (cap : window ≤ limit) :
    ∃ curve : Curve limit, ∀ horizontal vertical : ℕ, horizontal ≤ root → vertical ≤ root →
      packet.accepted original horizontal vertical → curve.through horizontal vertical := by
  let ell := log (log root)
  let rate := exp (gain ell)
  have large : 10 ^ 24 ≤ ell := packet.ready.1
  have scale : 100 * exp ell ≤ rate := by
    have hundred : 100 ≤ exp 100 := by linarith only [add_one_le_exp 100]
    refine (mul_le_mul_of_nonneg_right hundred (exp_pos ell).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr (by unfold gain; nlinarith only [large])
  have high : 100 ≤ rate := (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 100)
    (one_le_exp_iff.mpr (by linarith only [large] : 0 ≤ ell))).trans scale
  have positive : 0 < window := packet.positive.trans_le packet.bounds.2.1
  have height := log_le_log (Nat.cast_pos.mpr positive) (Nat.cast_le.mpr size)
  have top : 1 ≤ log root := by linarith only [packet.large, height]
  have exactScale : exp ell = log root := exp_log (by linarith only [top])
  have above : 1 ≤ log packet.start := by
    exact (one_le_pow₀ (by linarith only [large] : 1 ≤ ell)).trans packet.high
  have startPos : 0 < (packet.start : ℝ) :=
    zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg _)).mp (by linarith only [above]))
  have room : rate ^ 4 ≤ packet.start := by
    unfold rate
    rw [← exp_nat_mul, ← le_log_iff_exp_le startPos]
    push_cast
    have lower : ell ^ 2 ≤ log packet.start := packet.high
    unfold gain
    linarith only [lower, sq_nonneg ell]
  have upper : log (2 * (packet.start : ℝ)) ≤ log root := by
    have fits := log_le_log (Nat.cast_pos.mpr packet.positive)
      (Nat.cast_le.mpr (packet.bounds.2.1.trans size))
    linarith only [fits, top, packet.upper]
  have many : 100 * (packet.start : ℝ) ≤ rate * (block packet.start).card := by
    refine (mul_le_mul_of_nonneg_left packet.many (by norm_num : (0 : ℝ) ≤ 100)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg _)
  have few : (∑ modulus ∈ block packet.start, ((packet.slopes modulus).card : ℝ)) ≤
      2 * (packet.start : ℝ) * (block packet.start).card / rate ^ 100 := by
    refine (pulled_density packet.prime (residue packet.prime % packet.prime) packet.start
      packet.test (exp (-1.2 * gain ell))).trans ?_
    have identity : (rate ^ 100)⁻¹ = exp (-100 * gain ell) := by
      unfold rate
      rw [← exp_nat_mul, ← exp_neg]
      congr 1
      push_cast
      ring
    rw [div_eq_mul_inv, identity]
    exact mul_le_mul_of_nonneg_left packet.sparse (by positivity)
  obtain ⟨table, nonzero, vanishes⟩ := common_locus original packet.slopes high top
    (by rw [← exactScale]; exact scale) above upper room many few
  have small : orderAt packet.start rate ≤ limit := by
    refine le_trans ?_ (packet.bounds.2.2.1.trans cap)
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (Nat.floor_le (by positivity : 0 ≤ (packet.start : ℝ) / rate ^ 4)).trans
      (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by linarith only [high])))
  refine ⟨⟨_, small, table, nonzero⟩, fun horizontal vertical left right proof => ?_⟩
  obtain ⟨primes, inside, common, hit⟩ := proof
  exact vanishes horizontal vertical primes left right inside common hit

end Packet

end Jacobsthal.Cartesian
