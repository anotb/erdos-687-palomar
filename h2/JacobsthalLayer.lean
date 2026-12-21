-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSieve
public import JacobsthalCosts
public import JacobsthalCharacter

@[expose] public section

open Finset Filter Real
open scoped Classical Topology

noncomputable section

namespace Jacobsthal.EndData

variable (data : EndData) (width : ℕ) (residue : ℕ → ℕ)

def signedValue (point : ℕ) : ℤ := (data.denominator : ℤ) * point - data.numerator

def splitAt (point smooth tail : ℕ) : Prop :=
  (data.signedValue point).natAbs = smooth * tail ∧
  (smooth : ℝ) ≤ exp ((log width) ^ (0.2 : ℝ)) ∧
  (∀ prime : ℕ, prime.Prime → prime ∣ smooth → prime ≤ data.low) ∧
  tail.Prime ∧ exp (90 / 100 * log width) < (tail : ℝ)

def layer (select : Bool → ℕ → Prop) : Finset ℕ :=
  (range width).filter fun point ↦
    (∀ prime : ℕ, prime.Prime → prime ≤ data.low → point % prime ≠ residue prime % prime) ∧
    ∃ smooth tail, data.splitAt width point smooth tail ∧
      select (decide (0 < data.signedValue point)) smooth

def initial : Finset ℕ := data.layer width residue (fun _ _ ↦ True)

def positive (profile : Character.Profile) : Finset ℕ :=
  data.layer width residue (fun side smooth ↦ profile.coefficient side smooth = 1)

structure Geometry : Prop where
  denominator_pos : 0 < data.denominator
  denominator_low : data.denominator ≤ data.low
  center_pos : 0 < data.center
  ordered : data.center ≤ data.large
  lower : exp (55 / 100 * log width) ≤ (data.large : ℝ)
  upper : (data.large : ℝ) ≤ exp (60 / 100 * log width)

variable {data width residue} {select : Bool → ℕ → Prop} {point : ℕ}

theorem layer_inside : data.layer width residue select ⊆ range width := filter_subset _ _

theorem layer_sifted (member : point ∈ data.layer width residue select) :
    ∀ prime : ℕ, prime.Prime → prime ≤ data.low → point % prime ≠ residue prime % prime :=
  (mem_filter.mp member).2.1

theorem layer_divisors (geometry : data.Geometry width) (large : 1 ≤ (width : ℝ))
    (member : point ∈ data.layer width residue select) :
    ∃ smooth tail, (data.signedValue point).natAbs = smooth * tail ∧
      (∀ prime : ℕ, prime.Prime → prime ∣ smooth → prime ≤ data.low) ∧
      Nat.Prime tail ∧ data.large < tail := by
  obtain ⟨smooth, tail, ⟨value, _, small, primality, lower⟩, _⟩ := (mem_filter.mp member).2.2
  refine ⟨smooth, tail, value, small, primality, Nat.cast_lt (α := ℝ) |>.mp ?_⟩
  exact lt_of_le_of_lt (geometry.upper.trans (exp_le_exp.mpr (by linarith [log_nonneg large]))) lower

theorem Geometry.includes_root (geometry : data.Geometry width) (large : 1 ≤ (width : ℝ)) :
    √(width : ℝ) ≤ (data.large : ℝ) := by
  have positive := zero_lt_one.trans_le large
  refine le_trans ?_ geometry.lower
  rw [← log_le_iff_le_exp (Real.sqrt_pos_of_pos positive), log_sqrt positive.le]
  linarith [log_nonneg large]

theorem Geometry.large_le (geometry : data.Geometry width) (large : 1 ≤ (width : ℝ)) :
    (data.large : ℝ) ≤ width := by
  refine geometry.upper.trans ?_
  exact (exp_le_exp.mpr (show 60 / 100 * log width ≤ log width by
    linarith [log_nonneg large])).trans_eq (exp_log (zero_lt_one.trans_le large))

theorem avoids_linear (geometry : data.Geometry width) (large : 1 ≤ (width : ℝ))
    (member : point ∈ data.layer width residue select) {prime : ℕ} (isPrime : prime.Prime)
    (above : data.low < prime) (below : prime ≤ data.large) :
    ¬ data.numerator ≡ (data.denominator : ℤ) * point [ZMOD prime] := by
  intro equal
  have divides : prime ∣ (data.signedValue point).natAbs := Int.natCast_dvd.mp equal.dvd
  obtain ⟨smooth, tail, product, small, primality, high⟩ := layer_divisors geometry large member
  rw [product] at divides
  rcases isPrime.dvd_mul.mp divides with divisor | divisor
  · exact above.not_ge (small prime isPrime divisor)
  · have same := (Nat.prime_dvd_prime_iff_eq isPrime primality).mp divisor
    omega

theorem layer_omits (geometry : data.Geometry width) (large : 1 ≤ (width : ℝ))
    (prime : ℕ) (isPrime : prime.Prime) (below : (prime : ℝ) < √(width : ℝ)) :
    Omits (data.layer width residue select) prime := by
  by_cases small : prime ≤ data.low
  · exact ⟨residue prime, fun _ member ↦ layer_sifted member prime isPrime small⟩
  have above := lt_of_not_ge small
  have belowLarge := Nat.cast_le (α := ℝ) |>.mp (below.le.trans (geometry.includes_root large))
  have unit : Nat.Coprime data.denominator prime :=
    (isPrime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt geometry.denominator_pos
      (geometry.denominator_low.trans_lt above))).symm
  let label := (data.numerator % (prime : ℤ)).toNat
  obtain ⟨root, _, equal⟩ := Nat.exists_mul_mod_eq_of_coprime label unit isPrime.ne_zero
  have reduced : (label : ℤ) ≡ data.numerator [ZMOD prime] := by
    unfold label
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast isPrime.ne_zero))]
    exact Int.mod_modEq _ _
  refine ⟨root, fun point member hits ↦ avoids_linear geometry large member isPrime above belowLarge ?_⟩
  have same : point ≡ root [MOD prime] := hits
  have product : data.denominator * point ≡ label [MOD prime] :=
    (same.mul_left data.denominator).trans equal
  have lifted := Int.natCast_modEq_iff.mpr product
  rw [Int.natCast_mul] at lifted
  exact (lifted.trans reduced).symm

def preliminary (data : EndData) (width : ℕ) (residue : ℕ → ℕ) : EndData :=
  { data with
    candidates := data.initial width residue
    large := data.center
    small := data.center
    scale := (width : ℝ) / log width
    weight := fun point ↦ if point ∈ data.initial width residue then 2 else 0 }

theorem preliminary_rho (geometry : data.Geometry width) (primes : Finset ℕ) :
    (data.preliminary width residue).rho primes residue = data.rho primes residue := by
  unfold rho mismatches
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  apply Finset.ext
  intro prime
  constructor
  · intro present
    obtain ⟨listed, bound⟩ := Finset.mem_filter.mp present
    obtain ⟨member, above, _, different⟩ := Finset.mem_filter.mp listed
    have limit : prime ≤ data.center := bound
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨member, above, limit.trans geometry.ordered, different⟩, limit⟩
  · intro present
    obtain ⟨listed, bound⟩ := Finset.mem_filter.mp present
    obtain ⟨member, above, _, different⟩ := Finset.mem_filter.mp listed
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨member, above, bound, different⟩, bound⟩

end Jacobsthal.EndData
