-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSamples
public import JacobsthalPanelChoice

@[expose] public section

open Real Filter Finset Jacobsthal.Return
open scoped Classical Topology

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Node Node.Envelope

theorem first_size {width : ℕ} (high : 0 < log width) (prime : Choices width) :
    0 ≤ log ((width - 1) / prime.val : ℕ) ∧ log ((width - 1) / prime.val : ℕ) ≤ log width ∧
      log ((width - 1) / prime.val : ℕ) / 3 ≤ log prime.val := by
  obtain ⟨isPrime, above, below⟩ := mem_band.mp (mem_filter.mp prime.property).1
  have primePos : 0 < (prime.val : ℝ) := Nat.cast_pos.mpr isPrime.pos
  have widthPos := zero_lt_one.trans_le ((log_pos_iff (Nat.cast_nonneg width)).mp high).le
  have square : prime.val * prime.val < width := by
    have bound : log ((prime.val : ℝ) * prime.val) < log width := by
      rw [log_mul primePos.ne' primePos.ne']
      linarith
    exact_mod_cast (log_lt_log_iff (mul_pos primePos primePos) widthPos).mp bound
  have fits : prime.val ≤ (width - 1) / prime.val := (Nat.le_div_iff_mul_le isPrime.pos).mpr (by omega)
  have childPos := primePos.trans_le (Nat.cast_le.mpr fits)
  have bound : log ((width - 1) / prime.val : ℕ) ≤ log ((width : ℝ) / prime.val) :=
    log_le_log childPos (Nat.cast_div_le.trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le width 1)) primePos.le))
  rw [log_div widthPos.ne' primePos.ne'] at bound
  exact ⟨log_nonneg (by exact_mod_cast isPrime.one_lt.le.trans fits), by linarith, by linarith⟩

theorem terminates.encode {width : ℕ} {residue : ℕ → ℕ} {cost coeff : ℝ} {pay : Payoff}
    (done : terminates coeff width residue) (high : 0 < log width)
    (costPos : 0 ≤ cost) (pos : 0 < coeff) (third : coeff ≤ 1 / 3)
    (large : 1 ≤ targetHeight width) (room : 16 ≤ coeff * targetHeight width)
    (atoms : ∀ prime : Choices width, (firstLaw done.1).weight prime ≤ 2 / (prime.val : ℝ))
    (rows : ∀ child : ℕ, targetHeight width ≤ log child → ∀ table,
      StopRow pay cost coeff (targetHeight width) child table) :
    ∃ paths : Samples, paths.Encodes width residue coeff (targetHeight width)
      (fun test => terminalMean coeff test width residue) ∧
      ∀ point, paths.law.weight point * paths.value point ≤
        2 * exp (4 * Schedule.total cost coeff) * log width ^ 2 := by
  let base := targetHeight width
  have last (child : ℕ) (low : coeff * base / 2 ≤ log child) : 1 ≤ credit cost coeff base child := by
    have height : 1 ≤ log child := by unfold base at low; linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr
      (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Schedule.reserve_nonneg _))))
      (one_le_pow₀ height)
  have step (child : ℕ) (active : base ≤ log child) (table : ℕ → ℕ)
      (positive : 0 < returnMass (relativeCut coeff base child) child table)
      (index : Slots child (relativeCut coeff base child) table) :
      (returnLaw positive).weight index * (endpoint index).frame.divisor *
        credit cost coeff base (cutWidth child (endpoint index)) ≤ credit cost coeff base child := by
    obtain ⟨_, cover, fits⟩ := relative_bounds pos third large active
    exact (rows child active table).credit_step (room.trans cover) fits index
  choose child valid small bound using fun prime => (done.2 prime).encode pos third large room
    (credit cost coeff base) last step
  have primeFact (prime : Choices width) := (mem_band.mp (mem_filter.mp prime.property).1).1
  have tail (prime : Choices width) (point : (child prime).Space) :=
    (small prime point).mono (first_size high prime).2.2
  refine ⟨Samples.chain (firstLaw done.1) Subtype.val child, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro test
    rw [Samples.chain_mean]
    simp only [terminalMean, firstAfter, rounds, stoppedPay]
    exact sum_congr rfl fun prime _ => congrArg ((firstLaw done.1).weight prime * ·)
      ((valid prime).represents test)
  · exact Samples.chain_injective _ _ _ (fun prime => (primeFact prime).pos)
      (fun prime => (valid prime).unique) (fun first second left right equal => Subtype.ext
        (same_largest (primeFact first) (primeFact second) (tail first left) (tail second right) equal))
  · exact fun point => Nat.mul_pos (primeFact point.1).pos ((valid point.1).positive point.2)
  · exact fun point => (valid point.1).window point.2
  · exact fun point => Samples.rounding (width := width) (primeFact point.1).two_le
      ((valid point.1).size point.2)
  · rintro ⟨prime, point⟩
    obtain ⟨origin, affine⟩ := (valid prime).affine point
    refine ⟨_, (Affine.prime_step residue (primeFact prime)).compose affine (tail prime point) ?_⟩
    exact (div_le_div_of_nonneg_right ((valid prime).height room point) (by norm_num : (0 : ℝ) ≤ 3)).trans
      (first_size high prime).2.2
  · rintro ⟨prime, point⟩
    change (firstLaw done.1).weight prime * (child prime).law.weight point *
      (↑(prime.val * (child prime).value point) : ℝ) ≤ _
    rw [Nat.cast_mul, mul_mul_mul_comm, mul_assoc (2 : ℝ)]
    have low := first_size high prime
    refine mul_le_mul ((le_div_iff₀ (Nat.cast_pos.mpr (primeFact prime).pos)).mp (atoms prime))
      ((bound prime point).trans ?_) (mul_nonneg ((child prime).law.nonneg _) (Nat.cast_nonneg _))
      (by norm_num)
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Schedule.budget_le costPos pos.le _)
      (by norm_num))) (pow_le_pow_left₀ low.1 low.2.1 2) (sq_nonneg _) (exp_pos _).le

theorem large_value : ∀ᶠ width : ℕ in atTop, ∀ last value : ℕ, 0 < value →
    log last < targetHeight width → width + 2 ≤ value * (last + 2) →
    (width : ℝ) ^ (0.9 : ℝ) ≤ value := by
  have tiny := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.99)).comp log_budget_limit
  filter_upwards [log_budget_limit.eventually_ge_atTop 40,
    tiny.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 20)] with width large small last value pos short cap
  have high : 0 < log width := by linarith
  have widthPos := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg width)).mp high)
  have valuePos : 0 < (value : ℝ) := Nat.cast_pos.mpr pos
  change log width ^ (-(0.99 : ℝ)) ≤ 1 / 20 at small
  rw [show -(0.99 : ℝ) = 0.01 - 1 by norm_num, rpow_sub_one high.ne', div_le_iff₀ high] at small
  have height : log ((last : ℝ) + 2) ≤ log width / 10 := by
    by_cases zero : last = 0
    · subst last
      rw [Nat.cast_zero, zero_add]
      linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have one : (1 : ℝ) ≤ last := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
    have bound := log_le_log (by positivity : 0 < (last : ℝ) + 2)
      (show (last : ℝ) + 2 ≤ 3 * last by linarith)
    rw [log_mul (by norm_num) (by linarith)] at bound
    unfold targetHeight at short
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have compare := log_le_log widthPos (show (width : ℝ) ≤ value * ((last : ℝ) + 2) by
    exact_mod_cast (Nat.le_add_right width 2).trans cap)
  rw [log_mul valuePos.ne' (by positivity)] at compare
  rw [← log_le_log_iff (by positivity) valuePos, log_rpow widthPos]
  linarith

theorem Data.path_law {profile balance : Profile} {size : ℝ} (data : Data profile balance size) :
    ∃ coeff offset bound factor : ℝ, 0 < coeff ∧ coeff ≤ 1 / 3 ∧ 1 ≤ offset ∧ 0 < bound ∧ 0 < factor ∧
      (∀ᶠ width : ℕ in atTop, ∀ residue, ∃ paths : Samples,
        paths.Encodes width residue coeff (targetHeight width) (fun test => terminalMean coeff test width residue) ∧
        ∀ point, (width : ℝ) ^ (0.9 : ℝ) ≤ paths.value point ∧
          paths.law.weight point ≤ bound * log width ^ 2 / paths.value point ∧
          1 ≤ energy profile offset (paths.last point) (paths.table point) ∧
          PanelChoice (paths.last point) (paths.table point)
            (factor * energy profile offset (paths.last point) (paths.table point))) ∧
      ∀ seq : Obstruction, Tendsto (fun index => terminalMean coeff (energy profile offset)
        (seq.width index) (seq.residue index) / log (log (seq.width index)) ^ 2) atTop (𝓝 0) := by
  obtain ⟨threshold, constant, facts, smooth⟩ := data.inputs
  obtain ⟨coeff, pos, third, ⟨cost, costPos, rows⟩, stops, means⟩ := facts.terminal_mean smooth
  obtain ⟨factor, factorPos, choosePanel⟩ := facts.panel_choice
  obtain ⟨minimum, panels⟩ := eventually_atTop.mp choosePanel
  refine ⟨coeff, constant + 1, 2 * exp (4 * Schedule.total cost coeff), factor, pos, third,
    le_add_of_nonneg_left facts.nonneg, by positivity, factorPos, ?_, means⟩
  filter_upwards [log_budget_limit.eventually_gt_atTop 0, first_atoms, stops, large_value,
    targetHeight_grows.eventually rows, targetHeight_grows.eventually_ge_atTop 1,
    targetHeight_grows.eventually_ge_atTop (16 / coeff),
    targetHeight_grows.eventually_ge_atTop (4 * threshold / coeff),
    targetHeight_grows.eventually_gt_atTop (2 * log ((minimum : ℝ) + 1) / coeff)]
    with width high atoms done big valid large room scale next residue
  obtain ⟨positive, upper⟩ := atoms
  obtain ⟨paths, model, bound⟩ := (done residue).encode high costPos pos third large
    (by rw [mul_comm]; exact (div_le_iff₀ pos).mp room) (fun prime => (upper prime).2) valid
  refine ⟨paths, model, fun point => ⟨big _ _ (model.positive point) (model.window point).2
    (model.size point).2, (le_div_iff₀ (Nat.cast_pos.mpr (model.positive point))).mpr (bound point), ?_⟩⟩
  have low := (model.window point).1
  have enough : 2 * threshold ≤ log (paths.last point) := by linarith [(div_le_iff₀ pos).mp scale]
  have positiveLast := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg (paths.last point))).mp
    (by linarith [facts.high]))
  have wide := (log_lt_log_iff (by positivity : 0 < (minimum : ℝ) + 1) positiveLast).mp
    (by linarith [(div_lt_iff₀ pos).mp next])
  exact ⟨facts.energy_one enough _, panels _ (Nat.cast_le.mp
    (by linarith : (minimum : ℝ) ≤ paths.last point)) _⟩

end Jacobsthal.Signed.Boundary
