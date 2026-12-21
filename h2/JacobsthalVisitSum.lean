-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalVisitPotential

@[expose] public section

open Real Finset
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Boundary

def reciprocalMass (primes : Finset ℕ) := ∑ prime ∈ primes, (1 : ℝ) / prime

def exposure (primes : Finset ℕ) (slope upper height : ℝ) :=
  ∑ prime ∈ primes, (1 / (prime : ℝ)) * visit slope upper height (log prime)

def testBand (primes : Finset ℕ) (slope upper height : ℝ) : Finset ℕ :=
  primes.filter fun prime : ℕ => 1 ≤ 4 * slope * (log prime / height) ∧ log prime ≤ upper * height

theorem exposure_le (primes : Finset ℕ) (slope upper height : ℝ) :
    exposure primes slope upper height ≤ reciprocalMass primes := by
  unfold exposure reciprocalMass
  exact sum_le_sum fun prime _ => mul_le_of_le_one_right (by positivity) (visit_le_one _ _ _ _)

theorem exposure_half {primes : Finset ℕ} {slope upper height : ℝ}
    (pos : 0 < slope) (high : 0 < height)
    (inside : ∀ prime ∈ primes, 0 < log prime ∧ log prime ≤ upper * height) :
    1 / 2 * reciprocalMass primes ≤ exposure primes slope upper height := by
  unfold reciprocalMass exposure
  rw [mul_sum]
  refine sum_le_sum fun prime member => ?_
  rw [mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (visit_half pos high (inside prime member).1
    (inside prime member).2) (by positivity)

theorem exposure_zero {primes : Finset ℕ} {slope upper height : ℝ}
    (outside : ∀ prime ∈ primes, upper * height < log prime) :
    exposure primes slope upper height = 0 := by
  unfold exposure
  refine sum_eq_zero fun prime member => ?_
  rw [visit, ite_eq_right (not_le.mpr (outside prime member)), mul_zero]

theorem exposure_step {Index : Type} [Fintype Index] (law : Paths.Law Index) (next : Index → ℝ)
    {primes : Finset ℕ} {slope upper height : ℝ} (pos : 0 < slope) (high : 0 < height)
    (positive : ∀ prime ∈ primes, 0 < log prime)
    (shrink : ∀ index, 0 < next index ∧ next index ≤ 0.61 * height)
    (jump : ∀ prime ∈ primes, 4 * slope * (log prime / height) < 1 →
      law.prob (fun index => upper * next index < log prime) ≤ slope / 2 * (log prime / height)) :
    exposure primes slope upper height ≤ reciprocalMass (testBand primes slope upper height) +
      ∑ index, law.weight index * exposure primes slope upper (next index) := by
  unfold exposure reciprocalMass testBand
  rw [sum_filter]
  simp only [mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun prime member => ?_
  refine (mul_le_mul_of_nonneg_left (visit_step law next pos high (positive prime member)
    shrink (jump prime member)) (by positivity : 0 ≤ 1 / (prime : ℝ))).trans_eq ?_
  rw [mul_add, mul_ite, mul_one, mul_zero, mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun index _ => mul_left_comm _ _ _)

end Jacobsthal.Signed.Boundary
