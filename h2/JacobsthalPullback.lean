-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalRecord

@[expose] public section

open Finset Real

namespace Jacobsthal.Cartesian

open Denominator Signed Signed.Boundary

def pulled (prime base : ℕ) (lists : ℕ → Finset ℕ) (modulus : ℕ) :=
  (lists modulus).image (fun candidate => (base + prime * candidate) % modulus)

theorem pulled_card (prime base : ℕ) (lists : ℕ → Finset ℕ) (modulus : ℕ) :
    (pulled prime base lists modulus).card ≤ (lists modulus).card :=
  card_image_le

theorem pulled_hit {window prime start origin divisor : ℕ} {original table : ℕ → ℕ}
    {lists : ℕ → Finset ℕ} (affine : Affine original table origin divisor (log window / 3))
    (large : 2000 ≤ log window) (panel : prime ∈ firstPanel window)
    (upper : log (2 * (start : ℝ)) ≤ 0.365 * log ((window - 1) / prime : ℕ))
    (modulus : ℕ) (member : modulus ∈ block start)
    (hit : Buchstab.inherited table prime modulus % modulus ∈ lists modulus) :
    ∃ slope ∈ pulled prime (table prime % prime) lists modulus,
      (origin + divisor * slope) % modulus = original modulus % modulus := by
  obtain ⟨isPrime, above, _⟩ := mem_band.mp panel
  obtain ⟨_, bound, smaller⟩ := mem_block.mp member
  have low : log modulus ≤ log (2 * (start : ℝ)) :=
    log_le_log (Nat.cast_pos.mpr smaller.pos) (by exact_mod_cast bound)
  have child : log ((window - 1) / prime : ℕ) ≤ log window - log prime :=
    (panel_height large panel).1
  have first : log modulus < log prime := by linarith only [low, upper, child, above, large]
  have second : log modulus < log window / 3 := by linarith only [low, upper, child, above, large]
  let candidate := Buchstab.inherited table prime modulus % modulus
  have pulledBack := (((Affine.prime_step table isPrime).below modulus smaller first).2
    candidate).mpr (Nat.mod_mod _ _)
  refine ⟨(table prime % prime + prime * candidate) % modulus,
    mem_image.mpr ⟨candidate, hit, rfl⟩, ?_⟩
  exact ((affine.below modulus smaller second).2 _).mpr ((Nat.mod_mod _ _).trans pulledBack)

theorem pulled_density (prime base start : ℕ) (score : ℕ → ℕ → ℝ) (threshold : ℝ) :
    (∑ modulus ∈ block start,
      ((pulled prime base (Lists.kept score threshold) modulus).card : ℝ)) ≤
      2 * (start : ℝ) * (block start).card * Lists.density (block start) score threshold := by
  rcases (block start).eq_empty_or_nonempty with empty | inhabited
  · rw [empty, sum_empty, card_empty, Nat.cast_zero, mul_zero, zero_mul]
  have pos : 0 < ((block start).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr inhabited)
  rw [Lists.density, mul_assoc (2 * (start : ℝ)), mul_div_cancel₀ _ pos.ne', mul_sum]
  refine sum_le_sum fun modulus member => ?_
  obtain ⟨_, upper, isPrime⟩ := mem_block.mp member
  have modulusPos : 0 < (modulus : ℝ) := Nat.cast_pos.mpr isPrime.pos
  calc
    _ ≤ ((Lists.kept score threshold modulus).card : ℝ) :=
      Nat.cast_le.mpr (pulled_card prime base _ modulus)
    _ = (modulus : ℝ) * (((Lists.kept score threshold modulus).card : ℝ) / modulus) :=
      (mul_div_cancel₀ _ modulusPos.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast upper) (by positivity)

end Jacobsthal.Cartesian
