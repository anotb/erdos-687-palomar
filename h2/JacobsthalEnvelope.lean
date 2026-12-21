-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalFlow
public import JacobsthalPointCost
public import JacobsthalWord

@[expose] public section

open Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Node

def cutWidth (width : ℕ) (node : Node) : ℕ := (width - 1) / node.frame.divisor

def energy (profile : Profile) (offset : ℝ) (width : ℕ) (residue : ℕ → ℕ) : ℝ :=
  score profile (root width residue) + offset

def endpointEnergy (profile : Profile) (offset : ℝ) (width : ℕ) (node : Node) : ℝ :=
  energy profile offset (cutWidth width node) node.frame.residue

def below (width : ℕ) (threshold : ℝ) (node : Node) : ℝ :=
  if node.height ≤ threshold * log width then 1 else 0

def tailCost (bottom : ℝ) (node : Node) : ℝ := (bottom / node.height) ^ (1.04 : ℝ)

structure Envelope (width : ℕ) (bottom : ℝ) (profile : Profile)
    (harmonic budget : Node → ℝ) : Prop where
  big : 16 ≤ bottom
  fits : bottom ≤ log width / 3
  flat : ∀ parameter : ℝ, parameter ≤ 3 → profile true parameter = 2
  start : ∀ residue, harmonic (root width residue) = 1
  finish : ∀ node, Valid width bottom node → node.stopped → harmonic node = 1
  terminal : ∀ node, Valid width bottom node → node.stopped → tailCost bottom node ≤ budget node
  variation : ∀ node, Valid width bottom node → ¬node.stopped →
    |row bottom node harmonic - harmonic node| ≤ budget node - row bottom node budget
  cutoff : ∀ node, Valid width bottom node → ¬node.stopped →
    row bottom node budget - budget node ≤ discarded profile bottom node

namespace Envelope

variable {width : ℕ} {bottom : ℝ} {profile : Profile} {harmonic budget : Node → ℝ}
  (facts : Envelope width bottom profile harmonic budget)

include facts

theorem positive : 0 < bottom := by linarith [facts.big]

theorem terminal_nonneg {node : Node} (valid : Valid width bottom node) (last : node.stopped) :
    0 ≤ budget node :=
  (Real.rpow_nonneg (div_nonneg facts.positive.le valid.height_pos.le) _).trans
    (facts.terminal node valid last)

theorem drift {node : Node} (valid : Valid width bottom node) (active : ¬node.stopped) :
    row bottom node budget ≤ budget node :=
  sub_nonneg.mp ((abs_nonneg _).trans (facts.variation node valid active))

theorem mass (residue : ℕ → ℕ) :
    |total width bottom (root width residue) (fun _ ↦ 1) - 1| ≤ budget (root width residue) := by
  have upper := root_bound (potential := fun node ↦ harmonic node + budget node)
    (pay := fun _ ↦ 1) residue facts.positive facts.fits (by
      intro node valid last
      rw [facts.finish node valid last]
      exact le_add_of_nonneg_right (facts.terminal_nonneg valid last)) (by
      intro node valid active
      rw [row_add]
      linarith [(abs_le.mp (facts.variation node valid active)).2])
  have lower := root_bound (potential := fun node ↦ -harmonic node + budget node)
    (pay := fun _ ↦ -(1 : ℝ)) residue facts.positive facts.fits (by
      intro node valid last
      rw [facts.finish node valid last]
      exact le_add_of_nonneg_right (facts.terminal_nonneg valid last)) (by
      intro node valid active
      rw [row_add, row_neg]
      linarith [(abs_le.mp (facts.variation node valid active)).1])
  rw [facts.start] at upper
  rw [facts.start, total_neg width bottom _ (fun _ ↦ 1)] at lower
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem energy_bound (residue : ℕ → ℕ) {offset : ℝ} (nonnegative : 0 ≤ offset) :
    total width bottom (root width residue) (endpointEnergy profile offset width) ≤
      energy profile offset width residue + (1 + offset) * budget (root width residue) := by
  let potential := fun node ↦ (score profile node + offset * harmonic node) +
    (1 + offset) * budget node
  have bound := root_bound (potential := potential) (pay := endpointEnergy profile offset width)
    residue facts.positive facts.fits (by
      intro node valid last
      have estimate := terminal_defect profile valid.frame valid.height_eq
        (cut := cutWidth width node) rfl (valid.cut_large facts.big) facts.flat valid.top_pos last.2.2
      have cost : pointCost node.height ≤ budget node :=
        (valid.cost facts.big).trans (facts.terminal node valid last)
      have allowance := mul_nonneg nonnegative (facts.terminal_nonneg valid last)
      change defect profile true (Buchstab.Frame.root (cutWidth width node) node.frame.residue)
        (log (cutWidth width node)) (log (cutWidth width node) / 3) + offset ≤ _
      unfold potential score
      rw [facts.finish node valid last, last.2.1]
      linarith only [estimate, cost, allowance]) (by
      intro node valid active
      unfold potential
      rw [row_add, row_add, row_scale, row_scale, score_transfer profile valid]
      have error := (abs_le.mp (facts.variation node valid active)).2
      linarith only [facts.cutoff node valid active, mul_le_mul_of_nonneg_left error nonnegative])
  unfold potential at bound
  rw [facts.start, mul_one] at bound
  exact bound

theorem tail_bound (residue : ℕ → ℕ) {threshold : ℝ} (nonnegative : 0 ≤ threshold) :
    total width bottom (root width residue) (below width threshold) ≤
      (threshold * log width / bottom) ^ (1.04 : ℝ) * budget (root width residue) := by
  let factor := (threshold * log width / bottom) ^ (1.04 : ℝ)
  have bottomPos := facts.positive
  have widthPos : 0 < log width := by linarith [facts.fits]
  have factorPos : 0 ≤ factor := by unfold factor; positivity
  refine root_bound (potential := fun node ↦ factor * budget node) residue bottomPos facts.fits ?_ ?_
  · intro node valid last
    unfold below
    split
    next small =>
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (facts.terminal node valid last) factorPos)
      have nodePos := valid.height_pos
      unfold factor tailCost
      rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ bottomPos.ne']
      exact Real.one_le_rpow ((one_le_div nodePos).mpr small) (by norm_num)
    next => exact mul_nonneg factorPos (facts.terminal_nonneg valid last)
  · intro node valid active
    rw [row_scale]
    exact mul_le_mul_of_nonneg_left (facts.drift valid active) factorPos

theorem first_return (residue : ℕ → ℕ) {offset constant : ℝ} (nonnegative : 0 ≤ offset)
    (initial : budget (root width residue) ≤ constant * (bottom / log width) ^ (1.04 : ℝ)) :
    let start := root width residue
    let loss := constant * (bottom / log width) ^ (1.04 : ℝ)
    |total width bottom start (fun _ ↦ 1) - 1| ≤ loss ∧
    total width bottom start (endpointEnergy profile offset width) ≤
      energy profile offset width residue + (1 + offset) * loss ∧
    ∀ threshold : ℝ, 0 ≤ threshold → total width bottom start (below width threshold) ≤
      constant * threshold ^ (1.04 : ℝ) := by
  refine ⟨(facts.mass residue).trans initial, (facts.energy_bound residue nonnegative).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left initial (by positivity))), ?_⟩
  intro threshold positive
  have bottomPos := facts.positive
  have widthPos : 0 < log width := by linarith [facts.fits]
  refine (facts.tail_bound residue positive).trans
    ((mul_le_mul_of_nonneg_left initial (by positivity)).trans_eq ?_)
  rw [mul_left_comm, ← Real.mul_rpow (by positivity) (by positivity),
    div_mul_div_cancel₀ bottomPos.ne', mul_div_cancel_right₀ _ widthPos.ne']

end Envelope

end Jacobsthal.Signed.Node
