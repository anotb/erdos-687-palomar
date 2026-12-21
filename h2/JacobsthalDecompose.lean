-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalComponent
public import JacobsthalGridSplit
public import JacobsthalGridLift

@[expose] public section

open Finset Polynomial
open scoped Classical Polynomial.Bivariate

noncomputable section

namespace Jacobsthal.Grid

def Covers (points : Finset Point) (size loss : ℕ) : Prop :=
  ∃ (lines : Finset (ℝ × ℝ)) (bad : Finset Point),
    lines.card ≤ size ∧ bad.card ≤ loss ∧
    ∀ point ∈ points, point ∈ bad ∨ ∃ line ∈ lines, onGraph line point

theorem combine {Index : Type} {size loss count : ℕ} {points : Finset Point}
    (items : Finset Index) (small : items.card ≤ count) (part : Index → Finset Point)
    (cover : ∀ point ∈ points, ∃ item ∈ items, point ∈ part item)
    (each : ∀ item ∈ items, Covers (part item) size loss) :
    Covers points (count * size) (count * loss) := by
  choose lines bad valid using (fun item : ↥items => each item.val item.property)
  refine ⟨items.attach.biUnion lines, items.attach.biUnion bad, ?_, ?_, ?_⟩
  · refine (card_biUnion_le_card_mul _ _ size (fun item _ => (valid item).1)).trans ?_
    rw [card_attach]
    exact Nat.mul_le_mul_right _ small
  · refine (card_biUnion_le_card_mul _ _ loss (fun item _ => (valid item).2.1)).trans ?_
    rw [card_attach]
    exact Nat.mul_le_mul_right _ small
  intro point member
  obtain ⟨item, inside, present⟩ := cover point member
  let entry : ↥items := ⟨item, inside⟩
  rcases (valid entry).2.2 point present with missed | ⟨line, listed, hit⟩
  · exact Or.inl (mem_biUnion.mpr ⟨entry, mem_attach _ _, missed⟩)
  exact Or.inr ⟨line, mem_biUnion.mpr ⟨entry, mem_attach _ _, listed⟩, hit⟩

theorem polynomial_cover {step length degree : ℕ} (positive : 0 < step)
    {poly : ℝ[X][Y]} (valid : poly ≠ 0) (outer : poly.natDegree ≤ degree)
    (inner : ∀ power, (poly.coeff power).natDegree ≤ degree)
    (points : Finset Point) (unique : Set.InjOn (fun point : Point => point.1) ↑points)
    (bounded : ∀ point ∈ points, point.1 < length * step ∧ point.2 < length * step)
    (hit : ∀ point ∈ points, onZero poly point) :
    Covers points (2 * degree) (2 * degree * errorBudget degree step length) := by
  obtain ⟨parts, small, bounds, roots⟩ := pieces valid outer inner
  let onPart := fun part => points.filter (onZero part)
  suffices Covers points (2 * degree * 1) (2 * degree * errorBudget degree step length) by
    simpa only [mul_one] using this
  refine combine parts small onPart ?_ ?_
  · intro point member
    obtain ⟨part, present, root⟩ := roots _ _ (hit point member)
    exact ⟨part, present, mem_filter.mpr ⟨member, root⟩⟩
  intro part present
  obtain ⟨irreducible, high, low⟩ := bounds part present
  rcases component positive irreducible high low (onPart part) (unique.mono (filter_subset _ _))
    (fun point member => bounded point (mem_filter.mp member).1)
    (fun _ member => (mem_filter.mp member).2) with ⟨line, passes⟩ | few
  · exact ⟨{line}, ∅, by simp, by simp, fun point member =>
      Or.inr ⟨line, mem_singleton_self _, passes point member⟩⟩
  exact ⟨∅, onPart part, by simp, few, fun _ member => Or.inl member⟩

theorem curve_cover {step length limit : ℕ} (positive : 0 < step)
    (curves : Finset (Cartesian.Curve limit))
    (points : Finset Point) (unique : Set.InjOn (fun point : Point => point.1) ↑points)
    (bounded : ∀ point ∈ points, point.1 < length * step ∧ point.2 < length * step)
    (hit : ∀ point ∈ points, ∃ curve ∈ curves, curve.through point.1 point.2) :
    Covers points (curves.card * (2 * limit))
      (curves.card * (2 * limit * errorBudget limit step length)) := by
  let onCurve := fun curve : Cartesian.Curve limit =>
    points.filter fun point => curve.through point.1 point.2
  refine combine curves le_rfl onCurve ?_ ?_
  · intro point member
    obtain ⟨curve, listed, passes⟩ := hit point member
    exact ⟨curve, listed, mem_filter.mpr ⟨member, passes⟩⟩
  intro curve _
  obtain ⟨poly, valid, outer, inner, transfer⟩ := curve.realize
  exact polynomial_cover positive valid outer inner (onCurve curve) (unique.mono (filter_subset _ _))
    (fun point member => bounded point (mem_filter.mp member).1)
    (fun _ member => transfer _ _ (mem_filter.mp member).2)

end Jacobsthal.Grid
