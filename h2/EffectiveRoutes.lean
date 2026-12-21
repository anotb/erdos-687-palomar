-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalRoutes

@[expose] public section

open Real Filter Finset Jacobsthal.Return
open scoped Classical Topology

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Node Denominator Buchstab

private theorem Inputs.route_models {profile balance : Profile} {threshold constant : ℝ}
    (facts : Inputs profile threshold constant) (smooth : Smooth profile balance constant) :
    ∃ coeff : ℝ, 0 < coeff ∧ coeff ≤ 1 / 3 ∧
      ∀ᶠ width : ℕ in atTop, ∀ residue, ∃ paths, Routes coeff 6 width residue paths ∧
        terminalMean coeff (energy profile (constant + 1)) width residue ≤
          3 * firstMean profile constant width residue := by
  obtain ⟨coeff, pos, third, ⟨cost, nonneg, cap, rows⟩, stops⟩ :=
    facts.stopped_three smooth
  have bound : 2 * exp (4 * Schedule.total cost coeff) ≤ 6 := by
    linarith only [(exp_le_exp.mpr cap).trans exp_one_lt_three.le]
  refine ⟨coeff, pos, third, ?_⟩
  filter_upwards [log_budget_limit.eventually_gt_atTop 0, first_atoms, first_high,
    targetHeight_grows.eventually stops, large_value, targetHeight_grows.eventually rows,
    targetHeight_grows.eventually_ge_atTop 1, targetHeight_grows.eventually_ge_atTop (16 / coeff)]
    with width high atoms tall stop big valid large room residue
  obtain ⟨positive, upper⟩ := atoms
  have stopped (prime : Choices width) := stop _ (tall prime)
    ((Buchstab.Frame.root width residue).step prime.val).residue
  have done : terminates coeff width residue := ⟨positive, fun prime => (stopped prime).1⟩
  obtain ⟨paths, history, model, weight⟩ := done.play high nonneg pos third large
    (by rw [mul_comm]; exact (div_le_iff₀ pos).mp room) (fun prime => (upper prime).2) valid
  refine ⟨paths, ⟨history, model, fun point =>
    ⟨big _ _ (model.positive point) (model.window point).2 (model.size point).2,
     (le_div_iff₀ (Nat.cast_pos.mpr (model.positive point))).mpr
       ((weight point).trans (mul_le_mul_of_nonneg_right bound (sq_nonneg _)))⟩⟩, ?_⟩
  simp only [terminalMean, firstAfter, rounds]
  rw [← first_expectation positive, mul_sum]
  apply sum_le_sum
  intro prime _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (stopped prime).2.2 ((firstLaw positive).nonneg prime)

private theorem Inputs.fixed_first_mean {profile : Profile} {threshold constant tolerance : ℝ}
    (facts : Inputs profile threshold constant) (pos : 0 < tolerance) :
    ∀ᶠ width : ℕ in atTop, ∀ residue,
      ((rootSet width residue).card : ℝ) * log width ^ 2 / width ≤
        tolerance * log (log width) ^ 2 →
      firstMean profile constant width residue ≤ 4 * tolerance * log (log width) ^ 2 := by
  have masses := bandMass_limit.comp log_budget_limit
  have grows := (loglog_budget_limit.atTop_mul_atTop₀ loglog_budget_limit).const_mul_atTop pos
  filter_upwards [log_budget_limit.eventually_ge_atTop (8 * threshold),
    masses.eventually (le_mem_nhds (show (1 : ℝ) / 2 < log 2 by linarith only [log_two_gt_d9])),
    masses.eventually (ge_mem_nhds (show log 2 < 1 by linarith only [log_two_lt_d9])),
    grows.eventually_ge_atTop (10 * constant + 33)]
    with width high lower upper large residue small
  change 1 / 2 ≤ bandMass (log width) at lower
  change bandMass (log width) ≤ 1 at upper
  change 10 * constant + 33 ≤ tolerance * (log (log width) * log (log width)) at large
  have massPos : 0 < bandMass (log width) := by linarith only [lower]
  unfold firstMean
  refine (div_le_iff₀ massPos).mpr ?_
  refine (facts.first_sum_bounds residue high).2.trans ?_
  have product := mul_le_mul_of_nonneg_left lower
    (show 0 ≤ 4 * tolerance * log (log width) ^ 2 by positivity)
  linarith only [small, large, upper, product]

def absolutePanel : ℝ := 2 / slabRate 0.27 0.28 / slabRate 0.361 0.364

def absoluteRoute : ℝ := 0.05 * 0.0000001 / (2 * absolutePanel)

theorem Inputs.panel_additive {profile : Profile} {threshold constant : ℝ}
    (facts : Inputs profile threshold constant) :
    0 < absolutePanel ∧ ∀ᶠ width : ℕ in atTop, ∀ residue,
      PanelChoice width residue (absolutePanel *
        (energy profile (constant + 1) width residue + (89 * constant + 543))) := by
  let outer := slabRate 0.27 0.28
  let inner := slabRate 0.361 0.364
  obtain ⟨outerPos, first⟩ := slab_rate (by norm_num : (0 : ℝ) < 0.27)
    (by norm_num : (0.27 : ℝ) < 0.28)
  obtain ⟨innerPos, second⟩ := slab_rate (by norm_num : (0 : ℝ) < 0.361)
    (by norm_num : (0.361 : ℝ) < 0.364)
  change 0 < outer at outerPos
  change 0 < inner at innerPos
  obtain ⟨start, enough⟩ := eventually_atTop.mp second
  refine ⟨show 0 < 2 / outer / inner by positivity, ?_⟩
  filter_upwards [log_budget_limit.eventually first, log_budget_limit.eventually_ge_atTop 2000,
    log_budget_limit.eventually_ge_atTop (4 * threshold), log_budget_limit.eventually_ge_atTop (2 * start)]
    with width low high long late residue
  change outer ≤ ∑ prime ∈ firstPanel width, 1 / (prime : ℝ) at low
  have nonempty : (firstPanel width).Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty, sum_empty] at low
    exact outerPos.not_ge low
  let pay := energy profile (constant + 1) width residue + (89 * constant + 543)
  have payPos : 0 < pay := by
    unfold pay
    linarith only [facts.nonneg, facts.energy_one (by linarith : 2 * threshold ≤ log width) residue]
  let price := pay / outer
  have total : (∑ prime ∈ firstPanel width, 1 / (prime : ℝ) *
        panelSum ((width - 1) / prime) (inherited residue prime)) ≤
      ∑ prime ∈ firstPanel width, 1 / (prime : ℝ) * price := by
    rw [← sum_mul]
    refine (facts.panel_bound residue high long).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right low (by unfold price; positivity : 0 ≤ price)))
    exact (mul_div_cancel₀ pay outerPos.ne').symm.le
  obtain ⟨prime, member, cheap⟩ := exists_le_of_sum_le nonempty total
  have primePos : (0 : ℝ) < prime := Nat.cast_pos.mpr (mem_band.mp member).1.pos
  have cap := le_of_mul_le_mul_left cheap (by positivity : 0 < 1 / (prime : ℝ))
  have scale := (panel_height high member).2.2
  let child := (width - 1) / prime
  have large : 1000 ≤ log child := by unfold child; linarith
  have ready : start ≤ log child := by unfold child; linarith
  obtain ⟨base, above, below, inhabited, average⟩ := pick_dyadic large
    (panelPay child (inherited residue prime)) (panel_nonneg _ _) innerPos (enough _ ready) cap
  refine ⟨prime, member, base, above, below, inhabited, average.trans_eq ?_⟩
  unfold price pay absolutePanel outer inner
  ring

theorem Inputs.route_absolute {profile : Profile} {threshold constant coeff : ℝ}
    (facts : Inputs profile threshold constant) (pos : 0 < coeff) :
    0 < absoluteRoute ∧ ∀ᶠ width : ℕ in atTop, ∀ residue paths bound,
      Routes coeff bound width residue paths →
      absoluteRoute * log (log width) ^ 2 * paths.missed (log (log width)) ≤
        terminalMean coeff (energy profile (constant + 1)) width residue := by
  obtain ⟨positive, choices⟩ := facts.panel_additive
  obtain ⟨minimum, panels⟩ := eventually_atTop.mp choices
  have ratePos : 0 < absoluteRoute := by unfold absoluteRoute; positivity
  have grows := (loglog_budget_limit.atTop_mul_atTop₀ loglog_budget_limit).const_mul_atTop ratePos
  refine ⟨ratePos, ?_⟩
  filter_upwards [profitable_panels pos, targetHeight_grows.eventually_ge_atTop (4 * threshold / coeff),
    targetHeight_grows.eventually_gt_atTop (2 * (minimum : ℝ) / coeff),
    grows.eventually_ge_atTop (89 * constant + 543)]
    with width profit high wide cost residue paths bound run
  change 89 * constant + 543 ≤ absoluteRoute * (log (log width) * log (log width)) at cost
  rw [← sq] at cost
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
    refine (mul_le_mul_of_nonneg_left (add_le_add small cost) positive.le).trans_eq ?_
    unfold absoluteRoute gain
    field_simp
    ring

def rootTolerance (epsilon : ℝ) : ℝ := absoluteRoute * syncRate epsilon / 96

theorem Inputs.fixed_common {profile balance : Profile} {threshold constant : ℝ}
    (facts : Inputs profile threshold constant) (smooth : Smooth profile balance constant) :
    ∃ coeff : ℝ, 0 < coeff ∧ coeff ≤ 1 / 3 ∧
      ∀ epsilon : ℝ, 0 < epsilon → 0 < rootTolerance epsilon ∧
        ∀ᶠ width : ℕ in atTop, ∀ residue,
          ((rootSet width residue).card : ℝ) * log width ^ 2 / width ≤
            rootTolerance epsilon * log (log width) ^ 2 →
          ∃ paths, Rooted coeff width residue paths ∧ Common paths width residue epsilon := by
  obtain ⟨coeff, pos, third, models⟩ := facts.route_models smooth
  obtain ⟨ratePos, price⟩ := facts.route_absolute pos
  refine ⟨coeff, pos, third, ?_⟩
  intro epsilon error
  obtain ⟨deltaPos, sync⟩ := synchronize_explicit pos third error
  have tolPos : 0 < rootTolerance epsilon := by unfold rootTolerance; positivity
  refine ⟨tolPos, ?_⟩
  filter_upwards [models, sync, price, cover_profitable pos (by norm_num : (0 : ℝ) < 6) deltaPos,
    facts.fixed_first_mean tolPos, loglog_budget_limit.eventually_gt_atTop 0]
    with width model combine compare cover start high residue small
  obtain ⟨paths, run, terminal⟩ := model residue
  refine ⟨paths, run.history, combine _ _ run.history (cover _ _ run.model run.atoms ?_)⟩
  have scale : 0 < absoluteRoute * log (log width) ^ 2 := by positivity
  refine lt_of_mul_lt_mul_left (((compare _ _ _ run).trans terminal).trans_lt ?_) scale.le
  calc
    _ ≤ 3 * (4 * rootTolerance epsilon * log (log width) ^ 2) :=
      mul_le_mul_of_nonneg_left (start residue small) (by norm_num)
    _ = absoluteRoute * log (log width) ^ 2 * (syncRate epsilon / 8) := by
      unfold rootTolerance
      ring
    _ < _ := mul_lt_mul_of_pos_left (by linarith only [deltaPos]) scale

end Jacobsthal.Signed.Boundary
