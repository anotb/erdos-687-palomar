-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import EffectiveKernel

@[expose] public section

open Finset

namespace Jacobsthal.Effective

private theorem abelVariation (a e : ℕ → ℝ) {bound : ℝ} (hb : 0 ≤ bound)
    (prefixBound : ∀ n : ℕ, |∑ d ∈ Ioc 0 n, a d| ≤ bound)
    (mono : ∀ n : ℕ, 0 < n → e n ≤ e (n + 1))
    (bounds : ∀ n : ℕ, 0 < n → -(1 / 2 : ℝ) ≤ e n ∧ e n ≤ 0) (n : ℕ) :
    |∑ d ∈ Ioc 0 n, a d * e d| ≤ bound / 2 := by
  let partialSum (m : ℕ) := ∑ d ∈ Ioc 0 m, a d
  let weighted (m : ℕ) := ∑ d ∈ Ioc 0 m, a d * e d
  have invariant (m : ℕ) :
      |weighted m - partialSum m * e (m+1)| ≤ bound * (e (m+1) + 1/2) := by
    induction m with
    | zero =>
      simpa [weighted, partialSum] using mul_nonneg hb
        (show 0 ≤ e 1 + 1 / 2 by linarith only [(bounds 1 Nat.one_pos).1])
    | succ m ih =>
      have jump := sub_nonneg.mpr (mono (m + 1) (Nat.succ_pos m))
      have step : weighted (m+1) - partialSum (m+1) * e (m+1+1) =
          (weighted m - partialSum m * e (m+1)) -
          partialSum (m+1) * (e (m+1+1) - e (m+1)) := by
        unfold weighted partialSum
        rw [sum_Ioc_succ_top (Nat.zero_le m), sum_Ioc_succ_top (Nat.zero_le m)]
        ring
      rw [step]
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_of_nonneg jump]
      exact (add_le_add ih (mul_le_mul_of_nonneg_right (prefixBound (m+1)) jump)).trans_eq (by ring)
  have endSign := (bounds (n+1) (Nat.succ_pos n)).2
  calc
    |weighted n| = |(weighted n - partialSum n * e (n+1)) + partialSum n * e (n+1)| := by
      rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ bound * (e (n+1) + 1/2) + bound * (-e (n+1)) := by
      rw [abs_mul, abs_of_nonpos endSign]
      exact add_le_add (invariant n) (mul_le_mul_of_nonneg_right (prefixBound n) (neg_nonneg.mpr endSign))
    _ = bound / 2 := by ring

theorem kernel_remainder (a : ℕ → ℝ) {bound scale : ℝ} (hb : 0 ≤ bound) (hs : 0 < scale)
    (prefixBound : ∀ n : ℕ, |∑ d ∈ Ioc 0 n, a d| ≤ bound) (n : ℕ) :
    |∑ d ∈ Ioc 0 n, a d * kernelError (d / scale)| ≤ bound / 2 := by
  refine abelVariation a (fun d ↦ kernelError (d / scale)) hb prefixBound ?_ ?_ n
  · intro d hd
    exact kernelError_mono (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) hs.le)
  · intro d hd
    exact kernelError_bounds (by positivity)

theorem kernel_truncation (a : ℕ → ℝ) {size n : ℕ} (large : size ≤ n) :
    (∑ d ∈ Ioc 0 size, a d * sqKernel (d / (size : ℝ))) =
      ∑ d ∈ Ioc 0 n, a d * sqKernel (d / (size : ℝ)) := by
  refine sum_subset (Ioc_subset_Ioc_right large) ?_
  intro d hd outside
  have above : (size : ℝ) < d :=
    Nat.cast_lt.mpr (lt_of_not_ge fun le ↦ outside (mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1, le⟩))
  have tiny : 1 / ((d : ℝ) / size) < 1 := by
    rw [one_div, inv_div]
    exact (div_lt_one (lt_of_le_of_lt (Nat.cast_nonneg _) above)).mpr above
  rw [sqKernel, Nat.floor_eq_zero.mpr tiny]
  simp

end Jacobsthal.Effective
