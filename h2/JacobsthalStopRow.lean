-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Compatibility changes are recorded in the source manifest.
module

public import JacobsthalIterate
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open Real Filter Jacobsthal.Return

noncomputable section

namespace Jacobsthal.Return.Schedule

open Finset MeasureTheory

theorem ceiling_bound : ceiling ≤ 1024 := by
  have greater : 1 < exponent := by norm_num [exponent]
  have power : -exponent < -1 := neg_lt_neg greater
  have zero : rate 0 = 0 := by
    simp [rate, Real.zero_rpow (show exponent ≠ 0 by linarith)]
  have first : rate 1 = 1 := by simp [rate]
  have total : ∑' index, rate index ≤ 54 := by
    have finite : Summable rate := Real.summable_one_div_nat_rpow.mpr greater
    apply finite.tsum_le_of_sum_range_le
    intro count
    cases count with
    | zero => norm_num
    | succ count =>
      rw [sum_range_succ', zero, add_zero]
      cases count with
      | zero => norm_num
      | succ count =>
        have anti : AntitoneOn (fun t : ℝ ↦ t ^ (-exponent))
            (Set.Icc ((1 : ℕ) : ℝ) ((count + 1 : ℕ) : ℝ)) := by
          intro left above right _ order
          exact rpow_le_rpow_of_nonpos ((show 0 < ((1 : ℕ) : ℝ) by norm_num).trans_le above.1)
            order (by linarith)
        have pos : 0 < ((1 : ℕ) : ℝ) := by norm_num
        have integral := anti.sum_Ico_le_integral (integrableOn_Ioi_rpow_of_lt power pos)
          (fun _ high ↦ rpow_nonneg (pos.trans high).le _)
        rw [integral_Ioi_rpow_of_lt power pos, Nat.cast_one, one_rpow] at integral
        have tail : ∑ index ∈ Ico 1 (count + 1), rate (index + 1) ≤ 53 := by
          refine le_trans ?_ (integral.trans (by norm_num [exponent]))
          apply le_of_eq
          refine sum_congr rfl fun index _ ↦ ?_
          rw [rate, one_div, Real.rpow_neg (Nat.cast_nonneg _)]
        rw [← sum_range_add_sum_Ico _ (Nat.succ_pos count), sum_range_one, zero_add, first]
        linarith only [tail]
  have small : (4 : ℝ) ^ exponent ≤ 16 := by
    refine (rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
      (show exponent ≤ 2 by norm_num [exponent])).trans ?_
    norm_num
  exact (mul_le_mul small total (tsum_nonneg rate_nonneg) (by norm_num)).trans (by norm_num)

end Jacobsthal.Return.Schedule

namespace Jacobsthal.Signed.Boundary

open Node Node.Envelope

def relativeCut (coeff base : ℝ) (width : ℕ) :=
  coeff * (1 + log (log width / base)) ^ (-0.98 : ℝ) * log width

def allowance (cost coeff base : ℝ) (width : ℕ) :=
  Schedule.budget cost coeff (log width / base)

structure StopRow (pay : Payoff) (cost coeff base : ℝ) (width : ℕ) (residue : ℕ → ℕ) : Prop where
  positive : 0 < returnMass (relativeCut coeff base width) width residue
  mass_cover : 1 ≤ exp (4 * Schedule.loss cost coeff (log width / base)) *
    returnMass (relativeCut coeff base width) width residue
  control : advance (relativeCut coeff base width) pay width residue ≤
    exp (4 * Schedule.loss cost coeff (log width / base)) * pay width residue
  children : ∀ index : Slots width (relativeCut coeff base width) residue,
    let child := cutWidth width (endpoint index)
    coeff * base / 2 ≤ log child ∧ log child ≤ 0.61 * log width ∧
      allowance cost coeff base child + Schedule.loss cost coeff (log width / base) ≤
        allowance cost coeff base width

theorem relative_bounds {coeff base : ℝ} {width : ℕ} (pos : 0 < coeff) (small : coeff ≤ 1 / 3)
    (large : 1 ≤ base) (active : base ≤ log width) :
    coeff * log width / (1 + log (log width)) ^ (0.98 : ℝ) ≤ relativeCut coeff base width ∧
    coeff * base ≤ relativeCut coeff base width ∧ relativeCut coeff base width ≤ log width / 3 := by
  have basePos := zero_lt_one.trans_le large
  have height := basePos.trans_le active
  have level := (one_le_div basePos).mpr active
  have arg : 1 ≤ 1 + log (log width / base) := le_add_of_nonneg_right (log_nonneg level)
  have power := Real.one_le_rpow arg (by norm_num : (0 : ℝ) ≤ 0.98)
  have powerPos := zero_lt_one.trans_le power
  rw [relativeCut, rpow_neg (zero_le_one.trans arg), ← div_eq_mul_inv, div_mul_eq_mul_div]
  refine ⟨div_le_div_of_nonneg_left (by positivity) powerPos (rpow_le_rpow (zero_le_one.trans arg)
    (add_le_add_right (log_le_log (div_pos height basePos) (div_le_self height.le large)) _) (by norm_num)),
    (le_div_iff₀ powerPos).mpr ?_, ?_⟩
  · have bound : (1 + log (log width / base)) ^ (0.98 : ℝ) ≤ log width / base := by
      refine (rpow_le_rpow_of_exponent_le arg (by norm_num : (0.98 : ℝ) ≤ 1)).trans ?_
      rw [rpow_one]
      linarith [log_le_sub_one_of_pos (div_pos height basePos)]
    rw [mul_assoc, mul_comm base]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ basePos).mp bound) pos.le
  · exact (div_le_self (by positivity) power).trans
      ((mul_le_mul_of_nonneg_right small height.le).trans_eq (by ring))

theorem compensated {profile : Profile} {offset loss bottom : ℝ} {width : ℕ} {residue : ℕ → ℕ}
    (small : loss ≤ 1 / 2) (floorBound : 1 ≤ energy profile offset width residue)
    (mass : |returnMass bottom width residue - 1| ≤ loss)
    (budget : total width bottom (root width residue) (endpointEnergy profile offset width) ≤
      energy profile offset width residue + loss) :
    0 < returnMass bottom width residue ∧ 1 ≤ exp (4 * loss) * returnMass bottom width residue ∧
      advance bottom (energy profile offset) width residue ≤
      exp (4 * loss) * energy profile offset width residue := by
  have nonneg := (abs_nonneg _).trans mass
  have lower := (abs_le.mp mass).1
  have positive : 0 < returnMass bottom width residue := by linarith
  have gain : 1 + loss ≤ exp (4 * loss) * returnMass bottom width residue := by
    calc
      _ ≤ (1 + 4 * loss) * (1 - loss) := by nlinarith
      _ ≤ _ := mul_le_mul (by linarith [add_one_le_exp (4 * loss)]) (by linarith)
        (by linarith) (exp_pos _).le
  refine ⟨positive, (le_add_of_nonneg_right nonneg).trans gain,
    (div_le_iff₀ positive).mpr (budget.trans ?_)⟩
  rw [mul_right_comm]
  exact le_trans (show energy profile offset width residue + loss ≤
    (1 + loss) * energy profile offset width residue by nlinarith)
    (mul_le_mul_of_nonneg_right gain (zero_le_one.trans floorBound))

theorem cut_lower {width : ℕ} {bottom : ℝ} {residue : ℕ → ℕ}
    (big : 16 ≤ bottom) (fits : bottom ≤ log width / 3) (index : Slots width bottom residue) :
    bottom / 2 ≤ log (cutWidth width (endpoint index)) := by
  have room : log ((⌈exp (bottom / 2)⌉₊ : ℝ) + 1) < bottom := by
    rw [log_lt_iff_lt_exp (by positivity)]
    have growth := mul_le_mul_of_nonneg_left (add_one_le_exp (bottom / 2)) (exp_pos (bottom / 2)).le
    rw [← exp_add, add_halves] at growth
    nlinarith [Nat.ceil_lt_add_one (exp_pos (bottom / 2)).le, add_one_le_exp (bottom / 2)]
  have enough := (Nat.le_ceil (exp (bottom / 2))).trans
    (Nat.cast_le.mpr (leaf_large room fits residue index))
  exact (le_log_iff_exp_le ((exp_pos _).trans_le enough)).mpr enough

theorem Inputs.stop_rows {profile balance : Profile} {constant threshold : ℝ}
    (facts : Inputs profile threshold constant) (smooth : Smooth profile balance constant) :
    ∃ cost coeff : ℝ, 0 ≤ cost ∧ 0 < coeff ∧ coeff ≤ 1 / 3 ∧
      4 * Schedule.total cost coeff ≤ 1 ∧
      ∀ᶠ base : ℝ in atTop, ∀ width : ℕ, base ≤ log width → ∀ residue,
        StopRow (energy profile (constant + 1)) cost coeff base width residue := by
  let offset := constant + 1
  let raw := multiplier (reserve constant)
  let cost := (1 + offset) * raw
  have constPos := facts.nonneg
  have offsetPos : 0 ≤ offset := by unfold offset; positivity
  have costPos : 0 ≤ cost := by unfold cost raw multiplier reserve; positivity
  let coeff := 1 / (3 + 4096 * cost)
  have pos : 0 < coeff := by unfold coeff; positivity
  have third : coeff ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith only [costPos])
  have tiny : cost * coeff ^ (1.04 : ℝ) ≤ 1 / 4096 := by
    have shrink := rpow_le_rpow_of_exponent_ge pos (by linarith only [third] : coeff ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 1.04)
    rw [rpow_one] at shrink
    refine (mul_le_mul_of_nonneg_left shrink costPos).trans ?_
    unfold coeff
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [costPos]
  have small : cost * coeff ^ (1.04 : ℝ) ≤ 1 / 2 := tiny.trans (by norm_num)
  have global : 4 * Schedule.total cost coeff ≤ 1 := by
    have nonneg : 0 ≤ Schedule.ceiling :=
      (Schedule.reserve_nonneg 1).trans (Schedule.reserve_le 1)
    unfold Schedule.total
    linarith only [mul_le_mul tiny Schedule.ceiling_bound nonneg (by norm_num)]
  refine ⟨cost, coeff, costPos, pos, third, global, ?_⟩
  obtain ⟨start, rows⟩ := eventually_atTop.mp (facts.uniform_first_return smooth pos offsetPos)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * threshold),
    eventually_ge_atTop (16 / coeff), eventually_gt_atTop (log ((start : ℝ) + 1))]
    with base large long room bigger width active residue
  have basePos := zero_lt_one.trans_le large
  have high := basePos.trans_le active
  have widthPos : 0 < (width : ℝ) := by
    by_contra! bad
    rw [le_antisymm bad (Nat.cast_nonneg _), log_zero] at high
    exact lt_irrefl _ high
  have enough : start ≤ width := by
    have strict := (log_lt_log_iff (by positivity) widthPos).mp (bigger.trans_le active)
    exact Nat.cast_le.mp (by linarith : (start : ℝ) ≤ width)
  obtain ⟨lower, cover, upper⟩ := relative_bounds pos third large active
  have size : 16 ≤ relativeCut coeff base width := by
    rw [div_le_iff₀ pos, mul_comm] at room
    exact room.trans cover
  obtain ⟨mass, budget, _⟩ := rows width enough _ lower upper residue
  let loss := Schedule.loss cost coeff (log width / base)
  have level := (one_le_div basePos).mpr active
  have lossBound : loss ≤ 1 / 2 := by
    have arg : 1 ≤ 1 + log (log width / base) := le_add_of_nonneg_right (log_nonneg level)
    refine le_trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
      (mul_le_of_le_one_right pos.le (rpow_le_one_of_one_le_of_nonpos arg (by norm_num : (-0.98 : ℝ) ≤ 0)))
      (by norm_num : (0 : ℝ) ≤ 1.04)) costPos) small
  have relation : loss = (1 + offset) * (raw * (relativeCut coeff base width / log width) ^ (1.04 : ℝ)) := by
    rw [relativeCut, mul_div_cancel_right₀ _ high.ne', ← mul_assoc]
    rfl
  have larger : raw * (relativeCut coeff base width / log width) ^ (1.04 : ℝ) ≤ loss := by
    rw [relation]
    exact le_mul_of_one_le_left ((abs_nonneg _).trans mass) (le_add_of_nonneg_right offsetPos)
  rw [← relation] at budget
  obtain ⟨positive, massCover, control⟩ := compensated lossBound (facts.energy_one (long.trans active) residue)
    (mass.trans larger) budget
  refine ⟨positive, massCover, control, fun index => ?_⟩
  obtain ⟨valid, stopped⟩ := (valid_root residue (by linarith : 0 < relativeCut coeff base width)
    upper).leaf (List.get_mem _ index)
  have low := (div_le_div_of_nonneg_right cover (by norm_num : (0 : ℝ) ≤ 2)).trans
    (cut_lower size upper index)
  have shrink : log (cutWidth width (endpoint index)) ≤ 0.61 * log width :=
    (valid.cut_height size).trans ((valid.shrink stopped).2.trans
      (mul_le_mul_of_nonneg_right (by norm_num) high.le))
  refine ⟨low, shrink, Schedule.budget_drop costPos pos.le level
    (div_pos (lt_of_lt_of_le (by positivity) low) basePos) ?_⟩
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right shrink basePos.le

end Jacobsthal.Signed.Boundary
