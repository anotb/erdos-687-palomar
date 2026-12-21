-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalDivisorMoment
public import JacobsthalRadical

@[expose] public section

open Real Finset

noncomputable section

namespace Jacobsthal.Denominator

theorem loss_budget {spread gain center target : ℝ} (wide : spread ≤ gain)
    (large : 1000 ≤ gain) (many : 1000 ≤ center) (gap : target ≤ center / 2) :
    ((spread + 4) * center + 16 * center ^ 2) / (center - target) ^ 2 ≤ 0.1 * gain := by
  have pos : 0 < center := by linarith
  rw [div_le_iff₀ (pow_pos (by linarith : 0 < center - target) 2)]
  have step := pow_le_pow_left₀ (by positivity : 0 ≤ center / 2)
    (show center / 2 ≤ center - target by linarith) 2
  have linear : spread + 4 + 16 * center ≤ 0.025 * gain * center := by
    nlinarith [mul_nonneg (sub_nonneg.mpr large) (sub_nonneg.mpr many)]
  linarith only [mul_le_mul_of_nonneg_right linear pos.le,
    mul_le_mul_of_nonneg_left step (by linarith : 0 ≤ 0.1 * gain)]

structure Eligible (primes : Finset ℕ) (lower upper needed : ℕ) (divisor : ℕ) : Prop where
  squarefree : Squarefree divisor
  small : divisor ≤ upper
  supported : lower < divisor → needed ≤ (primes.filter (fun prime => prime ∣ divisor)).card

theorem choose_denominators {primes : Finset ℕ} {lower upper needed : ℕ} {baseline gain : ℝ}
    (prime : ∀ index ∈ primes, Nat.Prime index)
    (fit : ∀ left ∈ primes, ∀ right ∈ primes, left * right ≤ lower)
    (positive : 0 < lower) (order : lower ≤ upper) (wide : log upper - log lower ≤ gain)
    (reach : baseline + gain / 2 ≤ log ((upper : ℝ) + 1)) (nonneg : 0 ≤ baseline)
    (large : 1000 ≤ gain) (many : 1000 ≤ load primes) (gap : (needed : ℝ) ≤ load primes / 2) :
    ∃ chosen : Finset ℕ, (∀ divisor ∈ chosen, Eligible primes lower upper needed divisor) ∧
      baseline + 0.4 * gain ≤ mass chosen ∧ mass chosen ≤ baseline + gain := by
  let bad := (Ioc lower upper).filter fun value => hits primes value < (needed : ℝ)
  let values := Icc 1 upper \ bad
  have inside : bad ⊆ Icc 1 upper := by
    intro value member
    obtain ⟨low, high⟩ := mem_Ioc.mp (mem_filter.mp member).1
    exact mem_Icc.mpr ⟨by omega, high⟩
  have good (value : ℕ) (member : value ∈ values) := mem_Icc.mp (mem_sdiff.mp member).1
  have discarded : (∑ value ∈ bad, (value : ℝ)⁻¹) ≤ 0.1 * gain :=
    (discard_bound (by linarith : (needed : ℝ) < load primes)
      (variance_bound prime fit positive order)).trans (loss_budget wide large many gap)
  have harmonic : log ((upper : ℝ) + 1) ≤ ∑ value ∈ Icc 1 upper, (value : ℝ)⁻¹ := by
    simpa only [Nat.cast_add, Nat.cast_one, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      log_add_one_le_harmonic upper
  have enough : baseline + 0.4 * gain ≤ mass (values.image rad) := by
    refine le_trans ?_ (radical_bound values fun value member => (good value member).1)
    unfold values
    rw [← sum_sdiff inside] at harmonic
    linarith only [discarded, harmonic, reach]
  obtain ⟨chosen, subset, bounds⟩ := trim_mass nonneg (by linarith) enough
  refine ⟨chosen, ?_, bounds⟩
  intro divisor member
  obtain ⟨value, valid, rfl⟩ := mem_image.mp (subset member)
  obtain ⟨low, high⟩ := good value valid
  have smaller := Nat.le_of_dvd (show 0 < value from low) (rad_dvd value)
  refine ⟨rad_squarefree value, smaller.trans high, fun above => ?_⟩
  have plenty : (needed : ℝ) ≤ hits primes value := by
    by_contra! few
    exact (mem_sdiff.mp valid).2 (mem_filter.mpr ⟨mem_Ioc.mpr ⟨above.trans_le smaller, high⟩, few⟩)
  unfold hits at plenty
  refine (Nat.cast_le.mp plenty).trans (card_le_card ?_)
  intro index present
  obtain ⟨listed, divides⟩ := mem_filter.mp present
  exact mem_filter.mpr ⟨listed, rad_prime low (prime index listed) divides⟩

end Jacobsthal.Denominator
