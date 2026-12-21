-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSynchronized

@[expose] public section

open Filter
open scoped Classical Topology

namespace Jacobsthal.Signed.Boundary

private theorem least_center (paths : Samples) (width : ℕ) (residue : ℕ → ℕ) :
    ∃ center : ℚ, ∀ epsilon : ℝ, Common paths width residue epsilon →
      Grid.short width center ∧ paths.law.prob (fun point =>
        ¬ Grid.aligned residue (Grid.cutoff width) (paths.value point) center) < epsilon := by
  let miss (center : ℚ) (point : paths.Space) :=
    ¬ Grid.aligned residue (Grid.cutoff width) (paths.value point) center
  let events : Set (paths.Space → Prop) := miss '' {center | Grid.short width center}
  by_cases available : events.Nonempty
  · obtain ⟨event, member, minimal⟩ :=
      Set.exists_min_image events paths.law.prob events.toFinite available
    obtain ⟨center, short, rfl⟩ := member
    refine ⟨center, ?_⟩
    rintro epsilon ⟨other, valid, small⟩
    exact ⟨short, (minimal (miss other) ⟨other, valid, rfl⟩).trans_lt small⟩
  · refine ⟨0, ?_⟩
    rintro epsilon ⟨other, valid, _⟩
    exact (available ⟨miss other, other, valid, rfl⟩).elim

theorem choose_common {width : ℕ → ℕ} {residue : ℕ → ℕ → ℕ} {paths : ℕ → Samples}
    (covers : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ index in atTop,
      Common (paths index) (width index) (residue index) epsilon) :
    ∃ center : ℕ → ℚ, (∀ᶠ index in atTop, Grid.short (width index) (center index)) ∧
      Tendsto (fun index => (paths index).law.prob (fun point =>
        ¬ Grid.aligned (residue index) (Grid.cutoff (width index))
          ((paths index).value point) (center index))) atTop (𝓝 0) := by
  choose center best using fun index => least_center (paths index) (width index) (residue index)
  refine ⟨center, ?_, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · exact (covers 1 zero_lt_one).mono fun index covered => (best index 1 covered).1
  · intro lower negative
    exact Eventually.of_forall fun index => negative.trans_le ((paths index).law.prob_nonneg _)
  · intro epsilon positive
    exact (covers epsilon positive).mono fun index covered => (best index epsilon covered).2

end Jacobsthal.Signed.Boundary
