-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalAnalytic

@[expose] public section

open Real Finset

noncomputable section

namespace Jacobsthal.EndData

def switchPoint (width : ℕ) := ⌊exp (log width ^ (0.30 : ℝ))⌋₊

theorem Parameters.switch_bounds {data : EndData} {width : ℕ}
    (params : data.Parameters width) (high : 400 ≤ log width) :
    switchPoint width ≤ data.small ∧ data.small ≤ data.large := by
  have pos : 0 ≤ log width := by linarith
  have root : 20 ≤ √(log width) := (le_sqrt (by norm_num) pos).mpr (by linarith)
  rw [params.small_eq, switchPoint]
  constructor
  · apply Nat.floor_mono
    apply exp_le_exp.mpr
    calc
      _ ≤ √(log width) := by
        rw [sqrt_eq_rpow]
        exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ _ := by linarith
  · have exponent : 10 * √(log width) ≤ 55 / 100 * log width := by
      linarith only [mul_le_mul_of_nonneg_right root (sqrt_nonneg (log width)), mul_self_sqrt pos, pos]
    exact Nat.cast_le (α := ℝ) |>.mp
      ((Nat.floor_le (exp_pos _).le).trans ((exp_le_exp.mpr exponent).trans params.lower))

structure SplitFibers (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (constant : ℝ) : Prop where
  small_bound : ∀ prime : ℕ, prime.Prime → data.low < prime → prime ≤ switchPoint width →
    ¬ data.numerator ≡ (data.denominator : ℤ) * residue prime [ZMOD prime] →
      ((forbiddenFiber data.candidates residue prime).card : ℝ) ≤ constant * data.scale / prime
  nonnegative : ∀ point ∈ range width, 0 ≤ data.weight point
  on_candidates : ∀ point ∈ data.candidates, data.weight point = 2
  total_bound : data.totalWeight width ≤ constant * data.scale
  middle_bound : ∀ prime : ℕ, prime.Prime → data.low < prime → switchPoint width < prime →
    prime ≤ data.large → ¬ data.numerator ≡ (data.denominator : ℤ) * residue prime [ZMOD prime] →
    ∑ point ∈ forbiddenFiber (range width) residue prime, data.weight point ≤
      (data.totalWeight width + data.scale) / prime

theorem SplitFibers.estimates {data : EndData} {width : ℕ} {residue : ℕ → ℕ} {constant : ℝ}
    (split : data.SplitFibers width residue constant) (inside : data.candidates ⊆ range width)
    (nonneg : 0 ≤ data.scale)
    (bounds : switchPoint width ≤ data.small ∧ data.small ≤ data.large) :
    data.FiberEstimates width residue (constant + 1) := by
  refine ⟨?_, split.nonnegative, split.on_candidates, split.total_bound.trans (by linarith), ?_⟩
  · intro prime isPrime low small different
    rcases le_or_gt prime (switchPoint width) with close | far
    · exact (split.small_bound prime isPrime low close different).trans
        (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    have bound := split.middle_bound prime isPrime low far (small.trans bounds.2) different
    calc
      _ = ∑ _point ∈ forbiddenFiber data.candidates residue prime, (1 : ℝ) := by simp
      _ ≤ ∑ point ∈ forbiddenFiber data.candidates residue prime, data.weight point := by
        refine sum_le_sum fun point member => ?_
        rw [split.on_candidates point (mem_filter.mp member).1]
        norm_num
      _ ≤ ∑ point ∈ forbiddenFiber (range width) residue prime, data.weight point :=
        sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ inside)
          (fun point member _ => split.nonnegative point (mem_filter.mp member).1)
      _ ≤ _ := bound.trans (div_le_div_of_nonneg_right (by linarith [split.total_bound])
        (Nat.cast_nonneg _))
  · intro prime isPrime low above
    exact split.middle_bound prime isPrime low (bounds.1.trans_lt above)

end Jacobsthal.EndData
