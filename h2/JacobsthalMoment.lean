-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalEndpoint
public import JacobsthalQuadrature

@[expose] public section

open Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Node

structure Mesh (width : ℕ) (bottom : ℝ) : Prop where
  big : 16 ≤ bottom
  fits : bottom ≤ log width / 3
  accurate : Mertens.allowance bottom * (1000 * (1 + log width / bottom)) ≤ 0.0005

def multiplier (extra : ℝ) := 2000 * (100000 + extra)

def budget (bottom extra : ℝ) (node : Node) :=
  multiplier extra * live bottom node + stopCharge bottom node

variable {width : ℕ} {bottom extra : ℝ} {node : Node}

theorem budget_end (bottom extra : ℝ) (last : node.stopped) :
    budget bottom extra node = tailCost bottom node := by
  simp [budget, live, stopCharge, last]

namespace Mesh

variable (mesh : Mesh width bottom)

include mesh

theorem positive : 0 < bottom := by linarith [mesh.big]

theorem scale_pos : 0 < log width := by linarith [mesh.big, mesh.fits]

theorem live_contraction (valid : Valid width bottom node) (active : ¬node.stopped) :
    row bottom node (live bottom) ≤ 0.9995 * amplitude bottom node := by
  have pos := mesh.positive
  have cost := Mertens.constant_nonneg
  have nonnegative : 0 ≤ Mertens.allowance bottom := by unfold Mertens.allowance; positivity
  have error := mul_le_mul_of_nonneg_left (live_start valid active) nonnegative
  rw [← mul_assoc] at error
  have small := error.trans (mul_le_mul_of_nonneg_right mesh.accurate (gauge_pos node).le)
  rw [live_sum valid active, amplitude, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (div_nonneg pos.le valid.height_pos.le) _)
  linarith only [small, live_quadrature valid active mesh.big]

theorem budget_room (valid : Valid width bottom node) (active : ¬node.stopped)
    (nonnegative : 0 ≤ extra) :
    extra * amplitude bottom node ≤ budget bottom extra node - row bottom node (budget bottom extra) := by
  have scale : 0 ≤ multiplier extra := by unfold multiplier; positivity
  have drift := mul_le_mul_of_nonneg_left (mesh.live_contraction valid active) scale
  unfold budget
  rw [row_add, row_scale, live, ite_eq_right active,
    show stopCharge bottom node = 0 by simp [stopCharge, active]]
  unfold multiplier at drift ⊢
  linarith only [drift, stop_bound valid active mesh.big]

theorem initial (residue : ℕ → ℕ) (nonnegative : 0 ≤ extra) :
    budget bottom extra (root width residue) ≤ multiplier extra * (bottom / log width) ^ (1.04 : ℝ) := by
  have valid := valid_root residue mesh.positive mesh.fits
  have active : ¬(root width residue).stopped := fun last => last.1 rfl
  have scale : 0 ≤ multiplier extra := by unfold multiplier; positivity
  rw [budget, stopCharge, live, ite_eq_right active, ite_eq_right active, add_zero]
  apply mul_le_mul_of_nonneg_left _ scale
  unfold amplitude
  apply mul_le_of_le_one_right (rpow_nonneg (div_nonneg mesh.positive.le mesh.scale_pos.le) _)
  change exp (-((root width residue).height / (root width residue).top)) ≤ 1
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg valid.height_pos.le valid.top_pos.le))

theorem weighted_tail (residue : ℕ → ℕ) {factor : ℝ} (positive : 0 ≤ factor)
    {pay : Node → ℝ} (bound : ∀ endpoint, Valid width bottom endpoint → endpoint.stopped →
      pay endpoint ≤ factor * tailCost bottom endpoint) :
    total width bottom (root width residue) pay ≤
      factor * (200000000 * (bottom / log width) ^ (1.04 : ℝ)) := by
  have boundRoot := mesh.initial residue (show (0 : ℝ) ≤ 0 by exact le_rfl)
  rw [show multiplier 0 = 200000000 by norm_num [multiplier]] at boundRoot
  refine le_trans (root_bound (potential := fun node => factor * budget bottom 0 node)
    residue mesh.positive mesh.fits ?_ ?_) (mul_le_mul_of_nonneg_left boundRoot positive)
  · intro endpoint valid last
    rw [budget_end _ _ last]
    exact bound endpoint valid last
  · intro parent valid active
    rw [row_scale]
    apply mul_le_mul_of_nonneg_left _ positive
    simpa only [zero_mul, sub_nonneg] using mesh.budget_room valid active (le_refl (0 : ℝ))

theorem moment (residue : ℕ → ℕ) :
    total width bottom (root width residue)
      (fun node => (log width / node.height) ^ (1.04 : ℝ)) ≤ 200000000 := by
  have pos := mesh.positive
  have high := mesh.scale_pos
  refine (mesh.weighted_tail residue (factor := (log width / bottom) ^ (1.04 : ℝ))
    (by positivity) ?_).trans_eq ?_
  · intro endpoint valid _
    have child := valid.height_pos
    rw [tailCost, ← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ pos.ne']
  · rw [mul_left_comm, ← Real.mul_rpow (by positivity) (by positivity),
      div_mul_div_cancel₀ pos.ne', div_self high.ne', Real.one_rpow, mul_one]

theorem tail (residue : ℕ → ℕ) {threshold : ℝ} (nonnegative : 0 ≤ threshold) :
    total width bottom (root width residue) (below width threshold) ≤
      200000000 * threshold ^ (1.04 : ℝ) := by
  have pos := mesh.positive
  have high := mesh.scale_pos
  refine (mesh.weighted_tail residue (factor := (threshold * log width / bottom) ^ (1.04 : ℝ))
    (by positivity) ?_).trans_eq ?_
  · intro endpoint valid _
    have child := valid.height_pos
    rw [tailCost, ← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ pos.ne']
    unfold below
    split
    next small => exact Real.one_le_rpow ((one_le_div child).mpr small) (by norm_num)
    next => positivity
  · rw [mul_left_comm, ← Real.mul_rpow (by positivity) (by positivity),
      div_mul_div_cancel₀ pos.ne', mul_div_cancel_right₀ _ high.ne']

end Mesh

end Jacobsthal.Signed.Node
