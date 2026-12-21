-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalLinear
public import JacobsthalFar

@[expose] public section

open Real Finset AnalyticNumberTheory.SieveMethods
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Boundary.Linear

def strictProduct (top : ℝ) := ∏ prime ∈ band 0 top, (1 - 1 / (prime : ℝ))

theorem listed_iff {prime : ℕ} {top : ℝ} :
    prime ∈ band 0 top ↔ prime.Prime ∧ (prime : ℝ) < exp top := by
  rw [mem_band]
  refine and_congr_right fun isPrime => ?_
  rw [and_iff_right (log_nonneg (show 1 ≤ (prime : ℝ) by exact_mod_cast isPrime.pos)),
    log_lt_iff_lt_exp (by exact_mod_cast isPrime.pos)]

theorem density_eq (height : ℝ) : density height = strictProduct (floorLog height) := by
  have same : pool height = band 0 (floorLog height) := by
    ext prime
    rw [pool_mem, listed_iff]
  rw [density, strictProduct, same]

theorem window_eq (bottom top : ℝ) :
    (band 0 top).filter (fun prime : ℕ => exp bottom ≤ prime ∧ (prime : ℝ) < exp top) =
      band bottom top := by
  ext prime
  rw [mem_filter, listed_iff, mem_band]
  constructor
  · rintro ⟨⟨isPrime, _⟩, high, small⟩
    have pos : (0 : ℝ) < prime := by exact_mod_cast isPrime.pos
    exact ⟨isPrime, (le_log_iff_exp_le pos).mpr high, (log_lt_iff_lt_exp pos).mpr small⟩
  · rintro ⟨isPrime, high, small⟩
    have pos : (0 : ℝ) < prime := by exact_mod_cast isPrime.pos
    have upper := (log_lt_iff_lt_exp pos).mp small
    exact ⟨⟨isPrime, upper⟩, (le_log_iff_exp_le pos).mp high, upper⟩

theorem below_eq {point top : ℝ} (small : point ≤ exp top) (positive : 0 < point) :
    sieveEulerBelow (band 0 top) (fun prime => 1 / (prime : ℝ)) point =
      strictProduct (log point) := by
  have same : (band 0 top).filter (fun prime : ℕ => (prime : ℝ) < point) = band 0 (log point) := by
    ext prime
    rw [mem_filter, listed_iff, listed_iff, exp_log positive]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le small⟩, h.2⟩⟩
  rw [sieveEulerBelow, same, strictProduct]

theorem valid_weight {prime : ℕ} (isPrime : prime.Prime) :
    0 ≤ 1 / (prime : ℝ) ∧ 1 / (prime : ℝ) < 1 := by
  have bound : 1 < (prime : ℝ) := by exact_mod_cast isPrime.one_lt
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr bound⟩

theorem product_range (primes : Finset ℕ) (valid : ∀ prime ∈ primes, Nat.Prime prime) :
    (∏ prime ∈ primes, (1 - (prime : ℝ)⁻¹)) ∈ Set.Ioc (0 : ℝ) 1 := by
  have bounds (prime) (member : prime ∈ primes) :
      0 < 1 - (prime : ℝ)⁻¹ ∧ 1 - (prime : ℝ)⁻¹ ≤ 1 := by
    have both := valid_weight (valid prime member)
    rw [one_div] at both
    exact ⟨sub_pos.mpr both.2, sub_le_self _ both.1⟩
  exact ⟨prod_pos fun prime member => (bounds prime member).1,
    prod_le_one₀ (fun prime member => (bounds prime member).1.le)
      (fun prime member => (bounds prime member).2)⟩

theorem endpoint_error (top : ℝ) :
    |strictProduct top - ∏ prime ∈ Nat.primesLE ⌊exp top⌋₊, (1 - (prime : ℝ)⁻¹)| ≤ 1 / exp top := by
  have closed (prime : ℕ) : prime ∈ Nat.primesLE ⌊exp top⌋₊ ↔ (prime : ℝ) ≤ exp top ∧ prime.Prime := by
    rw [Nat.mem_primesLE, Nat.le_floor_iff (exp_pos _).le]
  simp only [strictProduct, one_div]
  by_cases hit : ∃ prime : ℕ, prime.Prime ∧ (prime : ℝ) = exp top
  · obtain ⟨prime, isPrime, exactCut⟩ := hit
    have missing : prime ∉ band 0 top := fun h => (listed_iff.mp h).2.ne exactCut
    have same : Nat.primesLE ⌊exp top⌋₊ = insert prime (band 0 top) := by
      ext other
      rw [closed, mem_insert, listed_iff]
      constructor
      · rintro ⟨upper, valid⟩
        rcases upper.eq_or_lt with eq | lt
        · left
          exact_mod_cast eq.trans exactCut.symm
        · exact Or.inr ⟨valid, lt⟩
      · rintro (rfl | ⟨valid, small⟩)
        · exact ⟨exactCut.le, isPrime⟩
        · exact ⟨small.le, valid⟩
    have bounds := product_range (band 0 top) (fun _ member => (listed_iff.mp member).1)
    rw [same, prod_insert missing, exactCut, sub_mul, one_mul, sub_sub_cancel,
      abs_of_nonneg (mul_nonneg (by positivity) bounds.1.le)]
    exact mul_le_of_le_one_right (by positivity) bounds.2
  · have same : Nat.primesLE ⌊exp top⌋₊ = band 0 top := by
      ext prime
      rw [closed, listed_iff]
      exact ⟨fun h => ⟨h.2, h.1.lt_of_ne fun eq => hit ⟨prime, h.2, eq⟩⟩,
        fun h => ⟨h.2.le, h.1⟩⟩
    rw [same, sub_self, abs_zero]
    positivity

end Jacobsthal.Signed.Boundary.Linear
