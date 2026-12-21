-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSynchronized

@[expose] public section

open Real Finset Filter
open scoped Classical

namespace Jacobsthal.Signed.Boundary

noncomputable def firstMismatch (width : ℕ) (residue : ℕ → ℕ) (center : ℚ) :=
  ∑ prime ∈ openBand (log width) with ¬Grid.hitsPrime residue prime center, 1 / (prime : ℝ)

theorem first_mismatch {coeff : ℝ} (pos : 0 < coeff) (third : coeff ≤ 1 / 3) :
    ∀ᶠ width : ℕ in atTop, ∀ residue paths, Rooted coeff width residue paths →
      ∀ center, firstMismatch width residue center ≤ paths.law.prob (fun point =>
        ¬Grid.aligned residue (Grid.cutoff width) (paths.value point) center) := by
  obtain ⟨_, _, marks⟩ := joint_rate pos third
  filter_upwards [marks, first_atoms, bridge_large] with width tag weights large residue paths rooted center
  obtain ⟨marked⟩ := tag residue paths rooted
  obtain ⟨_, atoms⟩ := weights
  let missed (prime : Choices width) := ¬Grid.hitsPrime residue prime.val center
  calc
    _ = ∑ prime : Choices width,
        if ¬Grid.hitsPrime residue prime.val center then 1 / (prime.val : ℝ) else 0 := by
      rw [firstMismatch, sum_filter]
      exact (sum_attach (openBand (log width)) (fun prime =>
        if ¬Grid.hitsPrime residue prime center then 1 / (prime : ℝ) else 0)).symm
    _ ≤ (firstLaw marked.positive).prob missed := by
      unfold Paths.Law.prob missed
      refine sum_le_sum fun prime _ => ?_
      by_cases hit : Grid.hitsPrime residue prime.val center
      · simp [hit]
      · simpa only [ite_eq_left hit] using (atoms prime).1
    _ = paths.law.prob (fun point => missed (marked.pick point)) := (marked.marginal missed).symm
    _ ≤ _ := by
      apply paths.law.mono
      intro point miss good
      have valid := (mem_band.mp (mem_filter.mp (marked.pick point).property).1).1
      exact miss (good _ valid (large.1 _) (marked.divides point))

end Jacobsthal.Signed.Boundary
