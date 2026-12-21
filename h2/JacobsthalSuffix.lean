-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCommonPaths

@[expose] public section

open Real Finset Filter
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Node Node.Envelope

def touches (primes : Finset ℕ) (value : ℕ) : Prop := ∃ prime ∈ primes, prime ∣ value

theorem touches.mul {primes : Finset ℕ} {value : ℕ} (hit : touches primes value) (factor : ℕ) :
    touches primes (value * factor) := by
  obtain ⟨prime, member, divides⟩ := hit
  exact ⟨prime, member, dvd_mul_of_dvd_left divides factor⟩

def hitPay (primes : Finset ℕ) (node : Node) := if touches primes node.frame.divisor then (1 : ℝ) else 0

theorem hit_nonneg (width : ℕ) (bottom : ℝ) (node : Node) (primes : Finset ℕ) :
    0 ≤ total width bottom node (hitPay primes) := by
  apply List.sum_nonneg
  intro term member
  obtain ⟨leaf, _, rfl⟩ := List.mem_map.mp member
  exact mul_nonneg (density_nonneg _ _) (ite_nonneg zero_le_one le_rfl)

def suffixSide : ℕ → Bool
  | 0 => true
  | count + 1 => !(suffixSide count)

theorem suffix_odd (pairs : ℕ) : suffixSide (2 * pairs + 1) = false := by
  induction pairs with
  | zero => rfl
  | succ pairs prior =>
    rw [show 2 * (pairs + 1) + 1 = 2 * pairs + 1 + 1 + 1 by omega, suffixSide, suffixSide, prior]
    rfl

def suffixRate (tol : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | count + 1, cap =>
    let middle := (1 - tol + cap) / 2
    suffixRate tol count middle * slabRate middle cap

theorem suffix_supply_explicit (count : ℕ) {tol cap : ℝ} (fine : tol ≤ 0.1)
    (openGap : 1 - tol < cap) (unit : cap ≤ 1) :
    0 < suffixRate tol count cap ∧ ∀ᶠ scale : ℝ in atTop,
      ∀ (width : ℕ) (bottom : ℝ) (node : Node) (primes : Finset ℕ),
      Valid width bottom node → 1 < node.frame.divisor → touches primes node.frame.divisor →
      bottom ≤ (1 - tol) * scale → cap * scale ≤ node.top →
      (node.upper = true → node.top ≤ scale) → node.upper = suffixSide count →
      ((count : ℝ) + 2.5) * scale ≤ node.height →
      node.height ≤ ((count : ℝ) * (1 - tol) + 2.6) * scale →
      suffixRate tol count cap / node.frame.divisor ≤ total width bottom node (hitPay primes) := by
  induction count generalizing cap with
  | zero =>
    simp only [suffixRate]
    refine ⟨zero_lt_one, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive width bottom node primes
      valid big hit _ top _ side _ upper
    have stopped : node.stopped := by
      refine ⟨big.ne', side, ?_⟩
      norm_num at upper
      linarith only [upper, top, positive, mul_le_mul_of_nonneg_right
        (show 0.9 ≤ cap by linarith only [fine, openGap]) positive.le]
    have high := valid.height_pos
    have height := high.trans_le valid.height_le
    have divisor : (0 : ℝ) < node.frame.divisor := Nat.cast_pos.mpr valid.divisor_pos
    have ratio := div_pos high height
    have shrink : (node.height / log width) ^ 2 ≤ 1 :=
      pow_le_one₀ ratio.le ((div_le_one height).mpr valid.height_le)
    rw [total, leaves, ite_eq_left stopped, List.map_singleton, List.sum_singleton, hitPay,
      ite_eq_left hit, mul_one, density]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_of_le_one_right divisor.le shrink)
  | succ count prior =>
    let middle := (1 - tol + cap) / 2
    have lower : 1 - tol < middle := by unfold middle; linarith
    have higher : middle < cap := by unfold middle; linarith
    obtain ⟨ratePos, enough⟩ := prior lower (higher.le.trans unit)
    obtain ⟨massPos, supply⟩ := slab_rate (by linarith only [fine, lower] : 0 < middle) higher
    simp only [suffixRate]
    refine ⟨mul_pos ratePos massPos, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), enough, supply]
      with scale positive tails full width bottom node primes valid big hit below top size side low high
    push_cast at low high
    have active : ¬node.stopped := by
      intro stopped
      linarith only [size stopped.2.1, stopped.2.2, low, positive,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) count) positive.le]
    let strip := band (middle * scale) (cap * scale)
    have nested : strip ⊆ node.branches bottom := by
      intro prime present
      obtain ⟨isPrime, start, finish⟩ := mem_band.mp present
      exact mem_band.mpr ⟨isPrime, below.trans
        ((mul_le_mul_of_nonneg_right lower.le positive.le).trans start), finish.trans_le top⟩
    rw [total_step _ _ _ active]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg nested (fun _ _ _ => hit_nonneg _ _ _ _))
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left full ratePos.le)
      (Nat.cast_nonneg node.frame.divisor)) ?_
    rw [mul_sum, sum_div]
    apply sum_le_sum
    intro prime member
    obtain ⟨isPrime, start, finish⟩ := mem_band.mp member
    have early := finish.trans_le (mul_le_of_le_one_left positive.le unit)
    have late := (mul_le_mul_of_nonneg_right lower.le positive.le).trans start
    have atom := tails width bottom (node.next prime) primes (valid.next active (nested member))
      (big.trans_le (Nat.le_mul_of_pos_right _ isPrime.pos)) (hit.mul prime) below
      start (fun _ => early.le) (by simp [Node.next, side, suffixSide])
      (by change _ ≤ node.height - log prime; linarith only [low, early])
      (by change node.height - log prime ≤ _; linarith only [high, late])
    change suffixRate tol count middle / (↑(node.frame.divisor * prime) : ℝ) ≤ _ at atom
    rw [Nat.cast_mul] at atom
    exact le_trans (le_of_eq (by ring)) atom

theorem suffix_supply (count : ℕ) {tol cap : ℝ} (fine : tol ≤ 0.1)
    (openGap : 1 - tol < cap) (unit : cap ≤ 1) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ᶠ scale : ℝ in atTop,
      ∀ (width : ℕ) (bottom : ℝ) (node : Node) (primes : Finset ℕ),
      Valid width bottom node → 1 < node.frame.divisor → touches primes node.frame.divisor →
      bottom ≤ (1 - tol) * scale → cap * scale ≤ node.top →
      (node.upper = true → node.top ≤ scale) → node.upper = suffixSide count →
      ((count : ℝ) + 2.5) * scale ≤ node.height →
      node.height ≤ ((count : ℝ) * (1 - tol) + 2.6) * scale →
      rate / node.frame.divisor ≤ total width bottom node (hitPay primes) :=
  ⟨suffixRate tol count cap, suffix_supply_explicit count fine openGap unit⟩

end Jacobsthal.Signed.Boundary
