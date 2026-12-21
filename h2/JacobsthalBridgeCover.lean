-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCenterPaths

@[expose] public section

open Finset
open scoped Classical

namespace Jacobsthal.Paths

theorem synchronize_flags {Path Root Bridge Center : Type}
    [Fintype Path] [Fintype Root] [Fintype Bridge] [Nonempty Bridge] [Nonempty Center]
    (law : Law Path) (independent : Law Bridge) (pick : Path → Root)
    (rootAligned : Root → Center → Prop) (bridgeAligned : Bridge → Center → Prop)
    (fits : Path → Center → Prop) (flag : Path → Bridge → Prop)
    {scale : ℝ} (positive : 0 < scale)
    (aligns : ∀ point center, fits point center → rootAligned (pick point) center)
    (exclusive : ∀ point left right, flag point left → flag point right → left = right)
    (bridges : ∀ point bridge center, flag point bridge → fits point center →
      bridgeAligned bridge center)
    (pairs : ∀ root bridge,
      scale * independent.weight bridge * law.prob (fun point => pick point = root) ≤
        law.prob (fun point => pick point = root ∧ flag point bridge)) :
    ∃ center, law.prob (fun point => ¬ fits point center) ≤
      bridgeError (law.prob (fun point => ¬ ∃ center, fits point center))
        (law.prob (fun point => ambiguous rootAligned (pick point)))
        (independent.prob (ambiguous bridgeAligned)) scale := by
  let decode (bridge : Bridge) : Center :=
    if found : ∃ center, bridgeAligned bridge center then found.choose else Classical.arbitrary Center
  let missing (point : Path) := ¬ ∃ center, fits point center
  let flagged (bridge : Bridge) (point : Path) := flag point bridge ∧ missing point
  let cost (bridge : Bridge) := law.prob (fun point => ¬ rootAligned (pick point) (decode bridge))
  have perBridge (bridge : Bridge) :
      scale * (independent.weight bridge * cost bridge) ≤ law.prob (flagged bridge) +
        scale * (if ambiguous bridgeAligned bridge then independent.weight bridge else 0) := by
    by_cases collision : ambiguous bridgeAligned bridge
    · rw [ite_eq_left collision]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (independent.nonneg bridge) (law.prob_le_one _)) positive.le).trans
        (le_add_of_nonneg_left (law.prob_nonneg _))
    rw [ite_eq_right collision, mul_zero, add_zero, ← mul_assoc]
    refine (law.restrict pick (fun root => ¬ rootAligned root (decode bridge))
      (fun point => flag point bridge) _ (fun root _ => pairs root bridge)).trans ?_
    apply law.mono
    rintro point ⟨miss, present⟩
    refine ⟨present, ?_⟩
    rintro ⟨center, valid⟩
    have aligned := bridges point bridge center present valid
    have found : ∃ candidate, bridgeAligned bridge candidate := ⟨center, aligned⟩
    have decoded : bridgeAligned bridge (decode bridge) := by
      simpa [decode, found] using found.choose_spec
    have same : center = decode bridge := by
      by_contra distinct
      exact collision ⟨center, decode bridge, aligned, decoded, distinct⟩
    apply miss
    rw [← same]
    exact aligns point center valid
  have disjoint : (∑ bridge, law.prob (flagged bridge)) ≤ law.prob missing :=
    law.disjoint_le univ flagged missing (fun _ _ _ event => event.2)
      (fun left _ right _ point first second => exclusive point left right first.1 second.1)
  have averaged := sum_le_sum (s := univ) (fun bridge _ => perBridge bridge)
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at averaged
  obtain ⟨bridge, cheap⟩ := independent.exists_le_average cost
  have cheapBound : cost bridge ≤ law.prob missing / scale +
      independent.prob (ambiguous bridgeAligned) := by
    apply cheap.trans
    rw [← mul_le_mul_iff_right₀ positive, mul_add, mul_div_cancel₀ _ positive.ne']
    exact averaged.trans (add_le_add disjoint le_rfl)
  refine ⟨decode bridge, ?_⟩
  let collision := fun point => ambiguous rootAligned (pick point)
  let rootMiss := fun point => ¬ rootAligned (pick point) (decode bridge)
  have inclusion (point : Path) (miss : ¬ fits point (decode bridge)) :
      (missing point ∨ collision point) ∨ rootMiss point := by
    by_cases absent : rootMiss point
    · exact Or.inr absent
    have rootGood : rootAligned (pick point) (decode bridge) := not_not.mp absent
    by_cases covered : ∃ center, fits point center
    · obtain ⟨center, valid⟩ := covered
      refine Or.inl (Or.inr ⟨center, decode bridge, aligns point center valid, rootGood, ?_⟩)
      intro same
      exact miss (same ▸ valid)
    · exact Or.inl (Or.inl covered)
  exact (law.mono inclusion).trans ((law.union_le _ rootMiss).trans
    (add_le_add (law.union_le missing collision) cheapBound))

end Jacobsthal.Paths
