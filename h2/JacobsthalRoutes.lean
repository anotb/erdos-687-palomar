-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPlayed
public import JacobsthalUniversalCover
public import JacobsthalSynchronized

@[expose] public section

open Real Filter Finset Jacobsthal.Return
open scoped Classical Topology

namespace Jacobsthal.Signed.Boundary

open Node Denominator

structure Routes (coeff bound : ℝ) (width : ℕ) (residue : ℕ → ℕ) (paths : Samples) : Prop where
  history : Rooted coeff width residue paths
  model : paths.Encodes width residue coeff (targetHeight width)
    (fun test => terminalMean coeff test width residue)
  atoms : ∀ point, (width : ℝ) ^ (0.9 : ℝ) ≤ paths.value point ∧
    paths.law.weight point ≤ bound * log width ^ 2 / paths.value point

noncomputable def routeRate (constant : ℝ) : ℝ := 0.05 * 0.0000001 / panelFactor constant

theorem Inputs.route_explicit {profile : Profile} {threshold constant coeff : ℝ}
    (facts : Inputs profile threshold constant) (pos : 0 < coeff) :
    0 < routeRate constant ∧ ∀ᶠ width : ℕ in atTop, ∀ residue paths bound,
      Routes coeff bound width residue paths →
      routeRate constant * log (log width) ^ 2 * paths.missed (log (log width)) ≤
        terminalMean coeff (energy profile (constant + 1)) width residue := by
  obtain ⟨positive, choices⟩ := facts.panel_explicit
  obtain ⟨minimum, panels⟩ := eventually_atTop.mp choices
  refine ⟨by unfold routeRate; positivity, ?_⟩
  filter_upwards [profitable_panels pos, targetHeight_grows.eventually_ge_atTop (4 * threshold / coeff),
    targetHeight_grows.eventually_gt_atTop (2 * (minimum : ℝ) / coeff)]
    with width profit high wide residue paths bound run
  rw [← run.model.represents, Samples.missed, Paths.Law.prob, Samples.mean, mul_sum]
  apply sum_le_sum
  intro point _
  have low := (run.model.window point).1
  have enough : 2 * threshold ≤ log (paths.last point) := by
    linarith only [low, (div_le_iff₀ pos).mp high]
  have lastPos := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg (paths.last point))).mp
    (by linarith only [enough, facts.high]))
  have large : minimum ≤ paths.last point := Nat.cast_le.mp (show (minimum : ℝ) ≤ paths.last point by
    linarith only [low, (div_lt_iff₀ pos).mp wide, log_le_sub_one_of_pos lastPos])
  split_ifs with cheap
  · rw [mul_zero]
    exact mul_nonneg (paths.law.nonneg _) (zero_le_one.trans (facts.energy_one enough _))
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (lt_of_not_ge ?_).le (paths.law.nonneg point)
    intro small
    refine cheap (profit _ low _ _ (panels _ large _) ?_)
    refine (mul_le_mul_of_nonneg_left small positive.le).trans_eq ?_
    unfold routeRate gain
    field_simp

theorem Inputs.route_cost {profile : Profile} {threshold constant coeff : ℝ}
    (facts : Inputs profile threshold constant) (pos : 0 < coeff) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ᶠ width : ℕ in atTop, ∀ residue paths bound,
      Routes coeff bound width residue paths →
      rate * log (log width) ^ 2 * paths.missed (log (log width)) ≤
        terminalMean coeff (energy profile (constant + 1)) width residue :=
  ⟨_, facts.route_explicit pos⟩

theorem Data.fixed_routes {profile balance : Profile} {size : ℝ} (data : Data profile balance size) :
    ∃ coeff bound : ℝ, 0 < coeff ∧ coeff ≤ 1 / 3 ∧ 0 < bound ∧
      ∀ seq : Obstruction, ∃ paths : ℕ → Samples,
        (∀ᶠ index in atTop, Routes coeff bound (seq.width index) (seq.residue index) (paths index)) ∧
        ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ index in atTop,
          Common (paths index) (seq.width index) (seq.residue index) epsilon := by
  obtain ⟨threshold, constant, facts, smooth⟩ := data.inputs
  obtain ⟨coeff, pos, third, ⟨cost, nonneg, rows⟩, stops, means⟩ := facts.terminal_mean smooth
  let bound := 2 * exp (4 * Schedule.total cost coeff)
  have boundPos : 0 < bound := by unfold bound; positivity
  have models : ∀ᶠ width : ℕ in atTop, ∀ residue, ∃ paths, Routes coeff bound width residue paths := by
    filter_upwards [log_budget_limit.eventually_gt_atTop 0, first_atoms, stops, large_value,
      targetHeight_grows.eventually rows, targetHeight_grows.eventually_ge_atTop 1,
      targetHeight_grows.eventually_ge_atTop (16 / coeff)]
      with width high atoms done big valid large room residue
    obtain ⟨_, upper⟩ := atoms
    obtain ⟨paths, history, model, weight⟩ := (done residue).play high nonneg pos third large
      (by rw [mul_comm]; exact (div_le_iff₀ pos).mp room) (fun prime => (upper prime).2) valid
    exact ⟨paths, history, model, fun point =>
      ⟨big _ _ (model.positive point) (model.window point).2 (model.size point).2,
       (le_div_iff₀ (Nat.cast_pos.mpr (model.positive point))).mpr (weight point)⟩⟩
  obtain ⟨rate, ratePos, price⟩ := facts.route_cost pos
  refine ⟨coeff, bound, pos, third, boundPos, fun seq => ?_⟩
  let good index := Routes coeff bound (seq.width index) (seq.residue index)
  let paths (index : ℕ) := if found : ∃ paths, good index paths then found.choose
    else Samples.single (seq.width index) (seq.residue index)
  have runs : ∀ᶠ index in atTop, good index (paths index) := by
    filter_upwards [seq.width_limit.eventually models] with index supplies
    have found : ∃ paths, good index paths := supplies (seq.residue index)
    unfold paths
    rw [dite_eq_left found]
    exact found.choose_spec
  refine ⟨paths, runs, fun epsilon error => ?_⟩
  obtain ⟨delta, deltaPos, sync⟩ := synchronize_rooted pos third error
  have small := (means seq).eventually (gt_mem_nhds (by positivity : 0 < rate * (delta / 2 / 2)))
  filter_upwards [runs, seq.width_limit.eventually sync, seq.width_limit.eventually price,
    seq.width_limit.eventually (cover_profitable pos boundPos deltaPos),
    (loglog_budget_limit.comp seq.width_limit).eventually_gt_atTop 0, small]
    with index run combine compare cover high tiny
  refine combine _ _ run.history (cover _ _ run.model run.atoms ?_)
  have budget := compare _ _ _ run
  have scale : 0 < log (log (seq.width index)) ^ 2 := pow_pos high 2
  refine lt_of_mul_lt_mul_left (budget.trans_lt ?_) (mul_pos ratePos scale).le
  exact ((div_lt_iff₀ scale).mp tiny).trans_eq (by ring)

end Jacobsthal.Signed.Boundary
