-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalEnd
public import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.SelbergEffectiveLower
public import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.WeightedRoughSieve

@[expose] public section

open Finset Real
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.SieveMethods

namespace Jacobsthal

def Omits (points : Finset ℕ) (prime : ℕ) : Prop :=
  ∃ label : ℕ, ∀ point ∈ points, point % prime ≠ label % prime

theorem Omits.subset {first second : Finset ℕ} {prime : ℕ} (omitted : Omits second prime)
    (within : first ⊆ second) : Omits first prime := by
  obtain ⟨label, avoids⟩ := omitted
  exact ⟨label, fun point member ↦ avoids point (within member)⟩

theorem translate_sifted {points : Finset ℕ} {width : ℕ} {level : ℝ}
    (nonnegative : 0 ≤ level)
    (inside : points ⊆ range width)
    (sifted : ∀ prime : ℕ, prime.Prime → (prime : ℝ) ≤ level → Omits points prime) :
    ∃ (start : ℕ) (shifted : Finset ℕ), shifted.card = points.card ∧
      shifted ⊆ Ioc start (start + width) ∧
      ∀ point ∈ shifted, ∀ prime : ℕ, prime.Prime → (prime : ℝ) ≤ level → ¬ prime ∣ point := by
  let primes := (range (⌊level⌋₊ + 1)).filter Nat.Prime
  have valid : ∀ prime ∈ primes, Nat.Prime prime := fun _ member ↦ (mem_filter.mp member).2
  have avoids : ∀ prime ∈ primes, Omits points prime := by
    intro prime member
    exact sifted prime (valid prime member) ((Nat.le_floor_iff nonnegative).mp
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp member).1)))
  let label (prime : ℕ) := if member : prime ∈ primes then (avoids prime member).choose else 0
  obtain ⟨start, residues⟩ := Nat.chineseRemainderOfFinset
    (fun prime ↦ offset (label prime + 1) prime) id primes
    (fun prime member ↦ (valid prime member).ne_zero)
    (fun first left second right different ↦
      (Nat.coprime_primes (valid first left) (valid second right)).mpr different)
  refine ⟨start, points.image (fun point ↦ start + 1 + point),
    card_image_of_injective _ (fun _ _ equal ↦ Nat.add_left_cancel equal), ?_, ?_⟩
  · intro shifted member
    obtain ⟨point, present, rfl⟩ := mem_image.mp member
    have := mem_range.mp (inside present)
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  intro shifted member prime isPrime below divides
  obtain ⟨point, present, rfl⟩ := mem_image.mp member
  have listed : prime ∈ primes := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor below)), isPrime⟩
  have chosen : prime ∣ label prime + 1 + start := (offset_spec isPrime.pos).mp (residues prime listed)
  rw [show label prime + 1 + start = start + 1 + label prime by omega] at chosen
  have same : point ≡ label prime [MOD prime] := Nat.ModEq.add_left_cancel' (start + 1)
    (divides.modEq_zero_nat.trans chosen.modEq_zero_nat.symm)
  simp only [label, dite_eq_left listed] at same
  exact (avoids prime listed).choose_spec point present same

theorem square_root_sieve {points : Finset ℕ} {width : ℕ} (large : 16000 ≤ width)
    (inside : points ⊆ range width)
    (sifted : ∀ prime : ℕ, prime.Prime → (prime : ℝ) < √(width : ℝ) → Omits points prime) :
    (points.card : ℝ) * log width ≤ 2 * width := by
  let level := (5/6 : ℝ) * √(width : ℝ)
  have enough : (16000 : ℝ) ≤ width := by exact_mod_cast large
  have root : (120 : ℝ) ≤ √(width : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have lower : 100 ≤ level := by unfold level; linarith
  have strict : level < √(width : ℝ) := by unfold level; linarith
  obtain ⟨start, shifted, count, fits, rough⟩ := translate_sifted (show 0 ≤ level by linarith) inside
    (fun prime isPrime below ↦ sifted prime isPrime (below.trans_lt strict))
  have hilbert : weightedHilbertConstant / π ≤ 36/25 :=
    (div_le_iff₀ pi_pos).mpr (by linarith only [weightedHilbertConstant_lt, Real.pi_gt_d2])
  have scale : weightedHilbertConstant / π * level ^ 2 ≤ (width : ℝ) := by
    refine (mul_le_mul_of_nonneg_right hilbert (sq_nonneg level)).trans_eq ?_
    rw [show level = (5/6 : ℝ) * √(width : ℝ) from rfl, mul_pow, sq_sqrt (Nat.cast_nonneg width)]
    ring
  have bound := card_rough_mul_weighted_denominator (show 1 ≤ level by linarith) scale shifted fits rough
  rw [count] at bound
  have denominator : log width / 2 ≤ selbergWeightedDenominator level := by
    refine le_trans ?_ (selbergWeightedDenominator_ge_log lower)
    have widthPos : 0 < (width : ℝ) := by linarith
    have lowerLog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 / 5 by norm_num)
    rw [show level = (6/5 : ℝ)⁻¹ * √(width : ℝ) by unfold level; ring,
      log_mul (by norm_num) (by positivity), log_inv, log_sqrt widthPos.le]
    linarith
  linarith [mul_le_mul_of_nonneg_left denominator (Nat.cast_nonneg (α := ℝ) points.card)]

theorem sieve_one_exception {points : Finset ℕ} {width except : ℕ} (large : 16000 ≤ width)
    (inside : points ⊆ range width) (exception : except.Prime)
    (sifted : ∀ prime : ℕ, prime.Prime → (prime : ℝ) < √(width : ℝ) → prime ≠ except →
      Omits points prime) : (points.card : ℝ) * log width ≤ 4 * width := by
  let left := points.filter fun point ↦ point % except = 0
  let right := points.filter fun point ↦ ¬point % except = 0
  have piece (part : Finset ℕ) (included : part ⊆ points) (miss : Omits part except) :
      (part.card : ℝ) * log width ≤ 2 * width := by
    refine square_root_sieve large (included.trans inside) ?_
    intro prime isPrime below
    by_cases same : prime = except
    · exact same.symm ▸ miss
    exact (sifted prime isPrime below same).subset included
  have first := piece left (filter_subset _ _) ⟨1, by
    intro point member
    rw [(mem_filter.mp member).2, Nat.mod_eq_of_lt exception.one_lt]
    decide⟩
  have second := piece right (filter_subset _ _) ⟨0, by
    intro point member
    simpa only [Nat.zero_mod] using (mem_filter.mp member).2⟩
  have count : left.card + right.card = points.card := card_filter_add_card_filter_not ..
  rw [← count, Nat.cast_add, add_mul]
  linarith

end Jacobsthal
