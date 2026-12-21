-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalAbel
public import JacobsthalPrefix

@[expose] public section

open Real MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Node

private theorem negative_decreases {first second : ℝ} (ordered : first ≤ second) :
    Tilt.Hneg second ≤ Tilt.Hneg first := by
  have levels := max_le_max (le_refl (3 : ℝ)) (sub_le_sub_right ordered 1)
  have positive : 0 < max 3 (first - 1) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have other := positive.trans_le levels
  unfold Tilt.Hneg Drift.Hminus
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply div_le_div₀ (by positivity) _ positive levels
  exact mul_le_mul (add_le_add_right (one_div_le_one_div_of_le positive levels) 1)
    (exp_le_exp.mpr (neg_le_neg levels)) (exp_pos _).le (by positivity)

theorem liveFactor_positive (upper : Bool) {point : ℝ} (positive : 0 < point) :
    0 < liveFactor upper point := by
  refine mul_pos (by positivity) ?_
  split
  · exact mul_pos (by norm_num) (Tilt.minus_pos _)
  · exact exp_pos _

theorem liveFactor_decreases (upper : Bool) {lower stop : ℝ} (far : 2 ≤ lower) :
    AntitoneOn (liveFactor upper) (Icc lower stop) := by
  intro first here second there ordered
  have firstPos : 0 < first := by linarith [here.1]
  have secondPos := firstPos.trans_le ordered
  unfold liveFactor
  refine mul_le_mul (rpow_le_rpow (by positivity)
    (add_le_add_right (one_div_le_one_div_of_le firstPos ordered) 1) (by norm_num)) ?_ ?_
    (by positivity)
  · split
    · exact negative_decreases ordered
    · exact exp_le_exp.mpr (neg_le_neg ordered)
  · split
    · exact mul_nonneg (by norm_num) (Tilt.minus_pos _).le
    · exact (exp_pos _).le

theorem liveFactor_continuous (upper : Bool) {lower stop : ℝ} (far : 2 ≤ lower) :
    ContinuousOn (liveFactor upper) (Icc lower stop) := by
  have denom : ∀ point ∈ Icc lower stop, point ≠ 0 := fun point here => by linarith [here.1]
  have level : ∀ point ∈ Icc lower stop, max 3 (point - 1) ≠ 0 := fun point _ => by
    linarith [le_max_left (3 : ℝ) (point - 1)]
  unfold liveFactor
  refine ContinuousOn.mul (ContinuousOn.rpow_const (continuousOn_const.add
    (continuousOn_const.div continuousOn_id denom)) (fun _ _ => Or.inr (by norm_num))) ?_
  cases upper
  · change ContinuousOn (fun point => exp (-point)) (Icc lower stop)
    fun_prop
  · change ContinuousOn Tilt.Hneg (Icc lower stop)
    unfold Tilt.Hneg Drift.Hminus
    have continuous : ContinuousOn (fun point => max 3 (point - 1)) (Icc lower stop) := by fun_prop
    exact continuousOn_const.mul (((continuousOn_const.add (continuousOn_const.div continuous level)).mul
      continuous.neg.rexp).div continuous level)

theorem tilted_density (upper : Bool) {point : ℝ} (positive : 0 < point) :
    logDensity point * liveFactor upper point =
      Tilt.kernel point * (if upper then Tilt.Hneg point else Tilt.Hplus point) := by
  rw [logDensity, liveFactor, Tilt.kernel_eq positive,
    show (3.04 : ℝ) = 2.04 + 1 by norm_num, rpow_add_one (by positivity)]
  field_simp
  ring

variable {width : ℕ} {bottom : ℝ} {node : Node}

theorem live_integral (valid : Valid width bottom node) (active : ¬node.stopped)
    {stop : ℝ} (ordered : leftEnd node ≤ stop) :
    (∫ point in leftEnd node..stop, logDensity point * liveFactor node.upper point) ≤
      0.999 * gauge node := by
  let integrand := fun point => Tilt.kernel point *
    (if node.upper then Tilt.Hneg point else Tilt.Hplus point)
  have far := valid.left_bound active
  have result : IntegrableOn integrand (Ioi (leftEnd node)) ∧
      (∫ point in Ioi (leftEnd node), integrand point) < 0.999 * gauge node := by
    by_cases even : node.upper = true
    · have state := (le_div_iff₀ valid.top_pos).mpr (valid.upper_margin active even)
      simp only [integrand, leftEnd, gauge, even]
      exact ⟨(Tilt.even_compare state).1, Tilt.even_bound state⟩
    · simp only [integrand, leftEnd, gauge, even]
      exact ⟨(Tilt.odd_compare _).1, Tilt.odd_bound _⟩
  have agree : EqOn (fun point => logDensity point * liveFactor node.upper point)
      integrand (uIcc (leftEnd node) stop) := by
    rw [uIcc_of_le ordered]
    exact fun point inside => tilted_density _ (by linarith [inside.1])
  rw [intervalIntegral.integral_congr agree, intervalIntegral.integral_of_le ordered]
  refine le_trans ?_ result.2.le
  refine setIntegral_mono_set result.1 ?_ (Filter.Eventually.of_forall fun _ here => here.1)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := leftEnd node))]
    with point member
  have positive : 0 < point := by linarith [mem_Ioi.mp member]
  change 0 ≤ Tilt.kernel point * _
  rw [← tilted_density _ positive]
  exact mul_nonneg (by unfold logDensity; positivity) (liveFactor_positive _ positive).le

theorem live_quadrature (valid : Valid width bottom node) (active : ¬node.stopped)
    (big : 16 ≤ bottom) :
    (∑ prime ∈ liveSet bottom node, (1 / (prime : ℝ)) * liveFactor node.upper (location node prime)) ≤
      0.999 * gauge node + Mertens.allowance bottom * liveFactor node.upper (leftEnd node) := by
  have far := valid.left_bound active
  have pos := valid.bottom_pos
  have cost := Mertens.constant_nonneg
  have nonnegative : 0 ≤ Mertens.allowance bottom := by unfold Mertens.allowance; positivity
  by_cases full : (liveSet bottom node).Nonempty
  · obtain ⟨prime, member⟩ := full
    have ordered := (live_location valid active member).1.trans (live_location valid active member).2
    refine le_trans (Abel.weighted_le (density := logDensity) (loc := location node)
      (test := liveFactor node.upper) (weight := fun prime : ℕ => 1 / (prime : ℝ)) ordered
      (fun _ inSet => live_location valid active inSet) (fun _ _ => by positivity) nonnegative
      (density_continuous far) ?_ (liveFactor_continuous _ far) ?_ (liveFactor_decreases _ far)
      (fun _ here => live_prefix valid active big here)) (add_le_add (live_integral valid active ordered) le_rfl)
    · intro point here
      have positive : 0 < point := by linarith [here.1]
      unfold logDensity
      positivity
    · exact fun _ here => (liveFactor_positive _ (by linarith [here.1])).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp full, Finset.sum_empty]
    exact add_nonneg (mul_nonneg (by norm_num) (gauge_pos _).le)
      (mul_nonneg nonnegative (liveFactor_positive _ (by linarith)).le)

end Jacobsthal.Signed.Node
