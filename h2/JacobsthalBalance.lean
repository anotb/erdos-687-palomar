-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBoundary
public import JacobsthalFlatness
public import JacobsthalRegularity

@[expose] public section

open Finset Real Filter
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed

structure Smooth (profile balance : Profile) (constant : ℝ) : Prop where
  unit : ∀ state : ℝ, state ≤ 3 → balance true state = 1
  tail : ∀ upper state, 2 ≤ state →
    |balance upper state| ≤ constant / 4 * exp (-1.01 * state)
  base : ∀ upper state, 1 ≤ state → (upper = false → 2 ≤ state) → |balance upper state| ≤ constant
  lipschitz : ∀ upper first last, 1 ≤ first → (upper = false → 2 ≤ first) → first ≤ last →
    |balance upper last - balance upper first| ≤ constant * (last - first)
  derivative : ∀ (upper : Bool) (height top : ℝ), 16 ≤ height → 0 < top → top ≤ height →
    (upper = false → 2 * top ≤ height) → ∀ point ∈ Set.Icc height (height + 1),
    HasDerivWithinAt (fun input => polarity upper * (profile upper (input / top) / input))
      (-(2 * balance upper (point / top) / point ^ 2)) (Set.Icc height (height + 1)) point

variable {profile balance : Profile} {width : ℕ} {bottom threshold constant : ℝ}

theorem Smooth.approx (smooth : Smooth profile balance constant) (nonnegative : 0 ≤ constant)
    (upper : Bool) {height top : ℝ} (big : 16 ≤ height) (positive : 0 < top)
    (ordered : top ≤ height) (odd : upper = false → 2 * top ≤ height) :
    |diff profile upper height top - balance upper (height / top)| ≤ 10 * constant / top := by
  have low := (one_le_div positive).mpr ordered
  have high := fun isOdd => (le_div_iff₀ positive).mpr (odd isOdd)
  refine diff_close profile balance upper big positive ordered nonnegative
    (smooth.derivative upper height top big positive ordered odd)
    (smooth.base upper _ low high) ?_
  intro point member
  rw [mul_div_assoc, sub_div]
  exact smooth.lipschitz upper _ _ low high (div_le_div_of_nonneg_right member.1 positive.le)

namespace Node

variable {node : Node}

theorem branch_mass (mesh : Mesh width bottom) (valid : Valid width bottom node)
    (active : ¬node.stopped) :
    ∑ prime ∈ node.branches bottom, weight node.height prime ≤ 4 * (1 + log width / bottom) := by
  have pos := mesh.positive
  have topPos := valid.top_pos
  have estimate := Mertens.primes_in_slab (primes := node.branches bottom)
    mesh.big (show bottom / 2 ≤ bottom by linarith) valid.top_le
    (fun _ member => ⟨(mem_band.mp member).1, (mem_band.mp member).2.1, (mem_band.mp member).2.2.le⟩)
  have step := log_le_sub_one_of_pos (div_pos topPos pos)
  rw [log_div topPos.ne' pos.ne'] at step
  have ratio := div_le_div_of_nonneg_right (valid.size.trans valid.height_le) pos.le
  have allowance : Mertens.allowance bottom ≤ 1 := by
    have amount := Mertens.constant_nonneg
    have small : 0 ≤ Mertens.allowance bottom := by unfold Mertens.allowance; positivity
    have high := mesh.scale_pos
    have enough : 1 ≤ 1000 * (1 + log width / bottom) := by linarith [div_pos high pos]
    exact (le_mul_of_one_le_right small enough).trans (mesh.accurate.trans (by norm_num))
  calc
    _ ≤ ∑ prime ∈ node.branches bottom, 4 / (prime : ℝ) :=
      sum_le_sum fun _ member => branch_weight valid active member
    _ = 4 * ∑ prime ∈ node.branches bottom, 1 / (prime : ℝ) := by
      simp only [mul_sum, ← mul_div_assoc, mul_one]
    _ ≤ _ := by linarith only [estimate, step, ratio, allowance]

def proxy (profile : Profile) (node : Node) := diff profile node.upper node.height node.top

theorem proxy_error (mesh : Mesh width bottom) (valid : Valid width bottom node)
    (smooth : Smooth profile balance constant) (nonnegative : 0 ≤ constant) :
    |proxy profile node - value balance node| ≤ 10 * constant / bottom := by
  have odd (isOdd : node.upper = false) : 2 * node.top ≤ node.height := by
    apply valid.margin
    intro last
    exact Bool.noConfusion (isOdd.symm.trans last.2.1)
  exact (smooth.approx nonnegative node.upper (mesh.big.trans (valid.top_le.trans valid.size))
    valid.top_pos valid.size odd).trans (div_le_div_of_nonneg_left (by positivity)
      mesh.positive valid.top_le)

theorem proxy_row_error (mesh : Mesh width bottom) (valid : Valid width bottom node)
    (active : ¬node.stopped) (smooth : Smooth profile balance constant) (nonnegative : 0 ≤ constant) :
    |row bottom node (proxy profile) - row bottom node (value balance)| ≤
      4 * (1 + log width / bottom) * (10 * constant / bottom) := by
  have pos := mesh.positive
  unfold row
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (branch_mass mesh valid active) (by positivity)))
  rw [sum_mul]
  apply sum_le_sum
  intro prime member
  rw [← mul_sub, abs_mul, abs_of_nonneg (weight_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (proxy_error mesh (valid.next active member) smooth nonnegative)
    (weight_nonneg _ _)

end Node

namespace Boundary

open Node

theorem Inputs.short_error (facts : Inputs profile threshold constant)
    {height top : ℝ} (long : 2 * threshold ≤ height) (ordered : floorLog height ≤ bottom)
    (fits : bottom ≤ top) (margin : 2 * top ≤ height) (upper : Bool) :
    |mainError profile upper height bottom top| ≤
      0.0006 * constant * height ^ (-1500 : ℝ) := by
  rw [main_split profile upper height ordered fits]
  refine (abs_sub _ _).trans ?_
  linarith only [facts.main long (ordered.trans fits) margin upper,
    facts.main long ordered (by linarith) upper]

theorem Inputs.shifted_error (facts : Inputs profile threshold constant)
    {height top : ℝ} (long : 2 * threshold ≤ height) (ordered : floorLog (height + 1) ≤ bottom)
    (positive : 0 < bottom) (fits : bottom ≤ top) (margin : 2 * top ≤ height) (upper : Bool) :
    |(height ^ 2 / 2) * (mainError profile upper height bottom top / height ^ 2 -
      mainError profile upper (height + 1) bottom top / (height + 1) ^ 2)| ≤
      0.0006 * constant * exp (-1.01 * (height / bottom)) := by
  have high : 16 ≤ height := by linarith [facts.high]
  have pos : 0 < height := by linarith
  have nonneg := facts.nonneg
  have first := (floor_mono high (le_add_of_nonneg_right zero_le_one)).trans ordered
  have rate_bound : height ^ (-1500 : ℝ) ≤ exp (-1.01 * (height / bottom)) :=
    (rate_lower high first positive).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (le_max_left _ _) (by norm_num)))
  have rate_next := (rpow_le_rpow_of_nonpos pos (show height ≤ height + 1 by linarith)
    (by norm_num : (-1500 : ℝ) ≤ 0)).trans rate_bound
  have low := (facts.short_error long first fits margin upper).trans
    (mul_le_mul_of_nonneg_left rate_bound (by positivity))
  have next := (facts.short_error (by linarith) ordered fits (by linarith) upper).trans
    (mul_le_mul_of_nonneg_left rate_next (by positivity))
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ height ^ 2 / 2)]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)).trans ?_
  rw [abs_div, abs_div, abs_of_nonneg (sq_nonneg height), abs_of_nonneg (sq_nonneg (height + 1))]
  refine (mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right low (sq_nonneg _))
    (div_le_div₀ (by positivity) next (by positivity : 0 < height ^ 2) (by nlinarith)))
    (by positivity)).trans_eq ?_
  field_simp
  ring

theorem flat_covers (mesh : Mesh width bottom) (flat : flatMesh width bottom) :
    floorLog (log width + 1) ≤ bottom ∧ log width ≤ bottom ^ 2 := by
  have pos := mesh.positive
  have high := mesh.scale_pos
  have ratio := div_pos high pos
  have small := flat
  unfold flatMesh at small
  rw [neg_mul, exp_neg, ← one_div, div_le_div_iff₀ pos (exp_pos _), one_mul] at small
  have one : 1 ≤ exp (1.01 * (log width / bottom)) := one_le_exp_iff.mpr (by positivity)
  have below := (le_mul_of_one_le_left (exp_pos _).le
    (show 1 ≤ 1000 * (1 + log width / bottom) by linarith)).trans small
  have compared : log width / bottom ≤ log (log width + 1) := by
    apply (le_log_iff_exp_le (by positivity)).mpr
    exact (exp_le_exp.mpr (by linarith : log width / bottom ≤ 1.01 * (log width / bottom))).trans
      (below.trans (by linarith [mesh.fits]))
  have large := (div_le_iff₀ pos).mp compared
  constructor
  · have enough : 0 < log (log width + 1) := ratio.trans_le compared
    unfold floorLog
    rw [div_le_iff₀ (by positivity)]
    linarith [mesh.big, mesh.fits]
  · have bound := (le_mul_of_one_le_right
      (show 0 ≤ 1000 * (1 + log width / bottom) by linarith) one).trans small
    have short : log width / bottom ≤ bottom := by linarith
    simpa [sq] using (div_le_iff₀ pos).mp short

theorem Inputs.balanced (facts : Inputs profile threshold constant)
    (smooth : Smooth profile balance constant) (mesh : Mesh width bottom)
    (flat : flatMesh width bottom) (high : threshold ≤ bottom) :
    Estimates width bottom profile balance constant := by
  have wide := (flat_covers mesh flat).1
  have width_big : 16 ≤ log width := by linarith [mesh.big, mesh.fits]
  have covers := (floor_mono width_big (le_add_of_nonneg_right zero_le_one)).trans wide
  refine facts.local_estimates mesh high covers smooth.unit ?_
  intro node valid active
  have pos := mesh.positive
  have width_pos := mesh.scale_pos
  have nonneg := facts.nonneg
  have margin : 2 * bottom ≤ node.height := by linarith [valid.margin active, valid.top_le]
  have node_big : 16 ≤ node.height := by linarith [mesh.big]
  have shifted := (floor_mono (small := node.height + 1) (by linarith)
    (add_le_add_left valid.height_le 1)).trans wide
  have transfer := diff_transfer profile node.upper (bottom := bottom) valid.height_pos (valid.margin active)
  have relation : row bottom node (proxy profile) - proxy profile node =
      -diff profile node.upper node.height bottom - (node.height ^ 2 / 2) *
        (mainError profile node.upper node.height bottom node.top / node.height ^ 2 -
         mainError profile node.upper (node.height + 1) bottom node.top / (node.height + 1) ^ 2) := transfer
  have shift := facts.shifted_error (by linarith : 2 * threshold ≤ node.height) shifted pos
    valid.top_le (valid.margin active) node.upper
  have terminal := smooth.tail node.upper _ ((le_div_iff₀ pos).mpr margin)
  have compensation := smooth.approx nonneg node.upper node_big pos (by linarith) (fun _ => margin)
  have localBound : |row bottom node (proxy profile) - proxy profile node| ≤
      10 * constant / bottom + (constant / 4 + 0.0006 * constant) * noise bottom node := by
    rw [relation]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, noise]
    linarith only [shift, terminal, abs_sub_abs_le_abs_sub _ _ |>.trans compensation]
  have compare : exp (-1.01 * (log width / bottom)) ≤ noise bottom node :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (div_le_div_of_nonneg_right valid.height_le pos.le) (by norm_num))
  have total := mul_le_mul_of_nonneg_left (flat.trans compare) nonneg
  have spent := mul_nonneg nonneg (show 0 ≤ noise bottom node from (exp_pos _).le)
  have costs := mul_nonneg nonneg (show 0 ≤ (log width / bottom) / bottom by positivity)
  have base := div_nonneg nonneg pos.le
  have outer := proxy_row_error mesh valid active smooth nonneg
  have inner := proxy_error mesh valid smooth nonneg
  simp only [div_eq_mul_inv] at total costs base outer inner localBound
  apply abs_le.mpr
  constructor
  · linarith only [total, spent, costs, base, (abs_le.mp outer).2, (abs_le.mp inner).1,
      (abs_le.mp localBound).1]
  · linarith only [total, spent, costs, base, (abs_le.mp outer).1, (abs_le.mp inner).2,
      (abs_le.mp localBound).2]

theorem Inputs.uniform (facts : Inputs profile threshold constant)
    (smooth : Smooth profile balance constant) {factor : ℝ} (positive : 0 < factor) :
    ∀ᶠ width : ℕ in atTop, ∀ bottom : ℝ,
      factor * log width / (1 + log (log width)) ^ (0.98 : ℝ) ≤ bottom →
      bottom ≤ log width / 3 → Estimates width bottom profile balance constant := by
  have grows : Tendsto (fun width : ℕ => log width) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_mesh positive, eventually_flat positive,
    grows.eventually_ge_atTop (threshold ^ 2)] with width meshBound flatBound high
  intro bottom lower fits
  have mesh := meshBound bottom lower fits
  have flat := flatBound bottom lower
  have threshold_le := high.trans (flat_covers mesh flat).2
  exact facts.balanced smooth mesh flat (by nlinarith [mesh.big, facts.high])

theorem Inputs.uniform_first_return (facts : Inputs profile threshold constant)
    (smooth : Smooth profile balance constant) {factor offset : ℝ}
    (positive : 0 < factor) (nonnegative : 0 ≤ offset) :
    ∀ᶠ width : ℕ in atTop, ∀ bottom : ℝ,
      factor * log width / (1 + log (log width)) ^ (0.98 : ℝ) ≤ bottom →
      bottom ≤ log width / 3 → ∀ residue : ℕ → ℕ,
      let start := root width residue
      let loss := multiplier (reserve constant) * (bottom / log width) ^ (1.04 : ℝ)
      |total width bottom start (fun _ => 1) - 1| ≤ loss ∧
      total width bottom start (endpointEnergy profile offset width) ≤
        energy profile offset width residue + (1 + offset) * loss ∧
      ∀ level : ℝ, 0 ≤ level → total width bottom start (below width level) ≤
        200000000 * level ^ (1.04 : ℝ) := by
  filter_upwards [facts.uniform smooth positive] with width estimates
  exact fun bottom lower fits residue => (estimates bottom lower fits).first_return residue nonnegative

open scoped Topology

theorem eventually_floor : ∀ᶠ height : ℝ in atTop,
    16 ≤ floorLog height ∧ Mertens.allowance (floorLog height) ≤ 0.0001 := by
  have grows : Tendsto floorLog atTop atTop := by
    have small : Tendsto (fun height : ℝ => log height / height) atTop (𝓝 0) := by
      simpa using (isLittleO_pow_log_id_atTop (n := 1)).tendsto_div_nhds_zero
    refine tendsto_atTop.mpr fun bound => ?_
    have tiny := small.const_mul (bound * 1000)
    rw [mul_zero] at tiny
    filter_upwards [eventually_gt_atTop (1 : ℝ), tiny.eventually_le_const zero_lt_one]
      with height high enough
    have pos := zero_lt_one.trans high
    have logPos := log_pos high
    rw [← mul_div_assoc, div_le_iff₀ pos] at enough
    rw [floorLog, le_div_iff₀ (by positivity)]
    linarith only [enough]
  have vanish : Tendsto (fun height => Mertens.allowance (floorLog height)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grows
  exact (grows.eventually_ge_atTop 16).and (vanish.eventually_le_const (by norm_num))

theorem eventually_tiny : ∀ᶠ height : ℝ in atTop,
    height ^ 2 * exp (-height / 2) ≤ height ^ (-1500 : ℝ) := by
  have vanish := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1502 (1 / 2) (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ), vanish.eventually_le_const zero_lt_one]
    with height positive small
  have scaled := mul_le_mul_of_nonneg_left small (show 0 ≤ height ^ (-1500 : ℝ) by positivity)
  rw [← mul_assoc, ← Real.rpow_add positive, show (-1500 : ℝ) + 1502 = 2 by norm_num,
    rpow_two, mul_one, show -(1 / 2 : ℝ) * height = -height / 2 by ring] at scaled
  exact scaled

theorem trivial_defect {frame : Buchstab.Frame} {height top size : ℝ} (upper : Bool)
    (valid : frame.Valid width) (exactHeight : height = log ((width : ℝ) / frame.divisor))
    (big : 16 ≤ height) (positive : 0 ≤ size) (large : 16 ≤ top) (margin : 2 * top ≤ height)
    (growth : ∀ upper state, 2 ≤ state → |profile upper state| ≤ size * state) :
    |defect profile upper frame height top| ≤ (size + 2) * height ^ 2 := by
  have pos : 0 < height := by linarith
  have topPos : 0 < top := by linarith
  have widthPos : 0 < width := by
    by_contra! short
    simp [Nat.eq_zero_of_le_zero short] at exactHeight
    linarith
  have divisorPos : 0 < frame.divisor := (Nat.zero_le _).trans_lt valid.reduced
  have cap : (count frame top : ℝ) ≤ exp height + 1 := by
    have counted : count frame top ≤ frame.width :=
      (card_le_card (filter_subset _ _)).trans_eq (card_range _)
    have bound := counted.trans (valid.width_bounds widthPos).2
    rw [exactHeight, exp_log (by positivity)]
    refine (Nat.cast_le (α := ℝ) |>.mpr bound).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.cast_div_le.trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _))) le_rfl
  have main := (growth upper _ ((le_div_iff₀ topPos).mpr margin)).trans
    (mul_le_mul_of_nonneg_left (div_le_self pos.le (by linarith : 1 ≤ top)) positive)
  have pay : pointCost height * count frame top ≤ 2 * height ^ 2 := by
    have cost : 0 ≤ pointCost height := by unfold pointCost; positivity
    have generous : exp height + 1 ≤ 2 * exp height := by linarith [add_one_le_exp height]
    refine (mul_le_mul_of_nonneg_left (cap.trans generous) cost).trans_eq ?_
    unfold pointCost
    field_simp
  have unit : |polarity upper| = 1 := by cases upper <;> norm_num [polarity]
  rw [defect, abs_mul, unit, one_mul]
  refine (abs_sub _ _).trans ?_
  rw [model, abs_mul, abs_of_pos pos, abs_of_nonneg (show 0 ≤ pointCost height * count frame top by
    unfold pointCost; positivity)]
  linarith only [mul_le_mul_of_nonneg_left main pos.le, pay]

structure Data (profile balance : Profile) (size : ℝ) : Prop where
  large : 1 ≤ size
  smooth : Smooth profile balance size
  flat : ∀ state : ℝ, state ≤ 3 → profile true state = 2
  flatNeg : ∀ state : ℝ, state ≤ 2 → profile false state = 0
  growth : ∀ upper state, 2 ≤ state → |profile upper state| ≤ size * state
  far : ∀ᶠ height : ℝ in atTop, ∀ {width : ℕ} {frame : Buchstab.Frame}, frame.Valid width →
    height = log ((width : ℝ) / frame.divisor) → ∀ upper,
    -(size * height ^ (-1500 : ℝ)) ≤ defect profile upper frame height (floorLog height)
  main : ∀ᶠ height : ℝ in atTop, ∀ top, floorLog height ≤ top → 2 * top ≤ height → ∀ upper,
    |mainError profile upper height (floorLog height) top| ≤ size * height ^ (-1500 : ℝ)

def energyBudget (level : ℕ) : ℕ :=
  10000 * level + (level + 2) * (2 * level) ^ 2 * 4 ^ (3 * level)

theorem Data.natural_inputs {size : ℝ} (data : Data profile balance size) :
    ∀ᶠ level : ℕ in atTop, Inputs profile level (energyBudget level) ∧
      Smooth profile balance (energyBudget level) := by
  obtain ⟨minimum, later⟩ := eventually_atTop.mp ((eventually_ge_atTop (16 : ℝ)).and
    (eventually_floor.and (eventually_tiny.and (data.far.and data.main))))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop minimum,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop size] with level first second
  let start := (level : ℝ)
  have estimates (height : ℝ) (large : start ≤ height) := later height (first.trans large)
  let fixed := (size + 2) * (2 * start) ^ 2
  let amount := (energyBudget level : ℝ)
  have high := (estimates start le_rfl).1
  have scale : exp (1.01 * (2 * start)) ≤ (4 : ℝ) ^ (3 * level) := by
    have four : 1 ≤ log 4 :=
      (le_log_iff_exp_le (by norm_num)).mpr (by linarith only [exp_one_lt_three])
    rw [← Real.exp_log (show 0 < (4 : ℝ) ^ (3 * level) by positivity), log_pow, exp_le_exp]
    push_cast
    change 1.01 * (2 * start) ≤ 3 * start * log 4
    linarith only [high, le_mul_of_one_le_right (by linarith only [high] : 0 ≤ 3 * start) four]
  have split : amount = 10000 * start + (start + 2) * (2 * start) ^ 2 * 4 ^ (3 * level) := by
    unfold amount energyBudget start
    push_cast
    rfl
  have enough : 10000 * size ≤ amount := by
    rw [split]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left second (by norm_num))
      (by unfold start; positivity)
  have larger : size ≤ amount := by linarith [data.large]
  have pays : size ≤ 0.0003 * amount := by linarith [data.large]
  have positive : 0 ≤ size := by linarith [data.large]
  have allow (height : ℝ) (long : 2 * start ≤ height) : size * height ^ (-1500 : ℝ) ≤
      0.0003 * amount * height ^ (-1500 : ℝ) :=
    mul_le_mul_of_nonneg_right pays (rpow_nonneg (by linarith) _)
  refine ⟨⟨high, positive.trans larger, data.flat, data.flatNeg, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨data.smooth.unit, ?_, ?_, ?_, data.smooth.derivative⟩⟩
  · intro width frame height top valid exactHeight large short lower margin upper
    have topBig := (estimates height large).2.1.1.trans lower
    have thick := high.trans large
    have raw := trivial_defect upper valid exactHeight thick positive topBig margin data.growth
    have bounded : |defect profile upper frame height top| ≤ fixed := raw.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) short 2) (by positivity))
    have small : max (height / top) 3 ≤ 2 * start :=
      max_le ((div_le_self (by linarith) (by linarith)).trans short) (by linarith)
    have cost : fixed * exp (1.01 * max (height / top) 3) ≤ amount :=
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith))
        (show 0 ≤ fixed by unfold fixed; positivity)).trans (show
          fixed * exp (1.01 * (2 * start)) ≤ amount by
        rw [split]
        refine le_add_of_nonneg_of_le (by unfold start; positivity) ?_
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (add_le_add second le_rfl) (sq_nonneg _)) scale
          (exp_pos _).le (by unfold start; positivity))
    rw [rate, neg_mul, exp_neg, ← div_eq_mul_inv]
    exact (abs_le.mp (bounded.trans ((le_div_iff₀ (exp_pos _)).mpr cost))).1
  · exact fun height long => (estimates height (by linarith)).2.1
  · intro height long
    have pos : 0 < height := by linarith
    refine (estimates height (by linarith)).2.2.1.trans ?_
    exact (le_mul_of_one_le_left (by positivity) data.large).trans (allow height long)
  · intro width frame height valid exactHeight long upper
    exact (neg_le_neg (allow height long)).trans
      ((estimates height (by linarith)).2.2.2.1 valid exactHeight upper)
  · intro height top long lower margin upper
    exact ((estimates height (by linarith)).2.2.2.2 top lower margin upper).trans (allow height long)
  · intro upper state lower
    exact (data.smooth.tail upper state lower).trans
      (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)
  · exact fun upper state lower odd => (data.smooth.base upper state lower odd).trans larger
  · intro upper first last lower odd ordered
    exact (data.smooth.lipschitz upper first last lower odd ordered).trans
      (mul_le_mul_of_nonneg_right larger (sub_nonneg.mpr ordered))

theorem Data.inputs {size : ℝ} (data : Data profile balance size) :
    ∃ threshold constant : ℝ, Inputs profile threshold constant ∧ Smooth profile balance constant := by
  obtain ⟨level, inputs⟩ := data.natural_inputs.exists
  exact ⟨level, energyBudget level, inputs⟩

theorem Data.first_return {size : ℝ} (data : Data profile balance size) :
    ∃ cost : ℝ, 0 < cost ∧ ∀ factor offset : ℝ, 0 < factor → 0 ≤ offset →
    ∀ᶠ width : ℕ in atTop, ∀ bottom : ℝ,
      factor * log width / (1 + log (log width)) ^ (0.98 : ℝ) ≤ bottom →
      bottom ≤ log width / 3 → ∀ residue : ℕ → ℕ,
      let start := root width residue
      let loss := cost * (bottom / log width) ^ (1.04 : ℝ)
      |total width bottom start (fun _ => 1) - 1| ≤ loss ∧
      total width bottom start (endpointEnergy profile offset width) ≤
        energy profile offset width residue + (1 + offset) * loss ∧
      ∀ level : ℝ, 0 ≤ level → total width bottom start (below width level) ≤
        200000000 * level ^ (1.04 : ℝ) := by
  obtain ⟨threshold, constant, facts, smooth⟩ := data.inputs
  have nonnegative := facts.nonneg
  refine ⟨multiplier (reserve constant), ?_, fun _ _ positive offset =>
    facts.uniform_first_return smooth positive offset⟩
  unfold multiplier reserve
  positivity

end Boundary

end Jacobsthal.Signed
