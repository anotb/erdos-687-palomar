-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import EffectiveKernelDefs

@[expose] public section

noncomputable section
namespace Jacobsthal.Effective

private def kernelPiece (count point : ℝ) : ℝ :=
  count - count * (count + 1) * point +
    count * (count + 1) * (2 * count + 1) * point ^ 2 / 6 - 1 / (3 * point)

private theorem kernelPiece_eq_sum (count : ℕ) (point : ℝ) :
    kernelPiece count point =
      (∑ index ∈ Finset.Ioc 0 count, (1 - (index : ℝ) * point) ^ 2) - 1 / (3 * point) := by
  induction count with
  | zero => simp [kernelPiece]
  | succ count ih =>
    have hset : Finset.Ioc 0 (count + 1) = insert (count + 1) (Finset.Ioc 0 count) :=
      (Finset.insert_Ioc_right_eq_Ioc_succ (Nat.zero_le count)).symm
    rw [hset, Finset.sum_insert (by simp), add_sub_assoc, ← ih]
    unfold kernelPiece
    push_cast
    ring

private theorem kernelError_eq_piece (point : ℝ) :
    kernelError point = kernelPiece ⌊1 / point⌋₊ point :=
  (kernelPiece_eq_sum _ _).symm

private theorem secant_factor_nonneg {center prod : ℝ} (hc : 0 ≤ center) (hp : 0 ≤ prod)
    (hbound : prod ≤ center ^ 2) : 0 ≤ 1 + (2 * center - 3) * prod := by
  rcases le_total 0 (2 * center - 3) with hpos | hneg
  · exact add_nonneg zero_le_one (mul_nonneg hpos hp)
  · calc
      0 ≤ (1 - center) ^ 2 * (1 + 2 * center) := by positivity
      _ = 1 + (2 * center - 3) * center ^ 2 := by ring
      _ ≤ 1 + (2 * center - 3) * prod :=
        add_le_add_right (mul_le_mul_of_nonpos_left hbound hneg) _

private theorem kernelPiece_mono {count left right : ℝ} (hc : 0 ≤ count) (hl : 0 < left)
    (hr : 0 < right) (hlr : left ≤ right) : kernelPiece count left ≤ kernelPiece count right := by
  let center := (2 * count + 1) * (left + right) / 4
  let prod := count * (count + 1) * left * right
  have hbound : prod ≤ center ^ 2 := by
    apply sub_nonneg.mp
    calc
      0 ≤ ((2 * count + 1) * (left - right)) ^ 2 / 16 + left * right / 4 := by positivity
      _ = center ^ 2 - prod := by unfold center prod; ring
  have hfactor := secant_factor_nonneg (by unfold center; positivity)
    (by unfold prod; positivity) hbound
  apply sub_nonneg.mp
  calc
    0 ≤ (right - left) * (1 + (2 * center - 3) * prod) / (3 * left * right) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hlr) hfactor) (by positivity)
    _ = kernelPiece count right - kernelPiece count left := by
      unfold kernelPiece center prod
      field_simp
      ring

private theorem kernelError_lower {point : ℝ} (hp : 0 < point) :
    -(1 / 2 : ℝ) + 1 / (6 * ((⌊1 / point⌋₊ : ℝ) + 1)) ≤ kernelError point := by
  let count : ℝ := ⌊1 / point⌋₊
  have hc : 0 ≤ count := Nat.cast_nonneg _
  have hc' : 0 < count + 1 := by positivity
  have hleft : 1 / (count + 1) ≤ point := by
    rw [div_le_iff₀ hc', mul_comm]
    exact ((div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (1 / point))).le
  rw [kernelError_eq_piece]
  calc
    -(1 / 2 : ℝ) + 1 / (6 * (count + 1)) = kernelPiece count (1 / (count + 1)) := by
      unfold kernelPiece
      field_simp
      ring
    _ ≤ kernelPiece count point := kernelPiece_mono hc (by positivity) hp hleft

private theorem kernelError_upper {point : ℝ} (hp : 0 < point)
    (hc : 0 < (⌊1 / point⌋₊ : ℝ)) :
    kernelError point ≤ -(1 / 2 : ℝ) + 1 / (6 * (⌊1 / point⌋₊ : ℝ)) := by
  let count : ℝ := ⌊1 / point⌋₊
  change 0 < count at hc
  have hright : point ≤ 1 / count := by
    rw [le_div_iff₀ hc, mul_comm]
    exact (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  rw [kernelError_eq_piece]
  calc
    kernelPiece count point ≤ kernelPiece count (1 / count) :=
      kernelPiece_mono hc.le hp (by positivity) hright
    _ = -(1 / 2 : ℝ) + 1 / (6 * count) := by
      unfold kernelPiece
      field_simp
      ring

theorem kernelError_mono : MonotoneOn kernelError (Set.Ioi 0) := by
  intro left hl right hr hlr
  change 0 < left at hl
  change 0 < right at hr
  have hcount := Nat.floor_mono (one_div_le_one_div_of_le hl hlr)
  rcases hcount.eq_or_lt with heq | hlt
  · rw [kernelError_eq_piece, kernelError_eq_piece, heq]
    exact kernelPiece_mono (Nat.cast_nonneg _) hl hr hlr
  · have hgap : (⌊1 / right⌋₊ : ℝ) + 1 ≤ ⌊1 / left⌋₊ := by exact_mod_cast hlt
    have hpos : 0 < (⌊1 / left⌋₊ : ℝ) := lt_of_lt_of_le (by positivity) hgap
    refine (kernelError_upper hl hpos).trans (le_trans ?_ (kernelError_lower hr))
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hgap (by norm_num : (0 : ℝ) ≤ 6))) _

theorem kernelError_bounds {t : ℝ} (ht : 0 < t) :
    -(1 / 2 : ℝ) ≤ kernelError t ∧ kernelError t ≤ 0 := by
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans (kernelError_lower ht), ?_⟩
  by_cases hzero : ⌊1 / t⌋₊ = 0
  · rw [kernelError_eq_piece, hzero]
    simpa [kernelPiece] using (by positivity : 0 ≤ 1 / (3 * t))
  · have hone : (1 : ℝ) ≤ ⌊1 / t⌋₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hzero
    refine (kernelError_upper ht (zero_lt_one.trans_le hone)).trans ?_
    have hsmall := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 6 * 1)
      (mul_le_mul_of_nonneg_left hone (by norm_num : (0 : ℝ) ≤ 6))
    linarith

end Jacobsthal.Effective
