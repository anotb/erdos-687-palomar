-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBlockError
public import JacobsthalSlopeError
public import JacobsthalExpansion

@[expose] public section

open Real Finset Filter
open scoped Classical Topology

noncomputable section

namespace Jacobsthal.Page

def drift (width : ℕ) := 4 * log width ^ (0.35 : ℝ) / log width

theorem drift_nonneg (width : ℕ) : 0 ≤ drift width :=
  div_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (log_natCast_nonneg width) _))
    (log_natCast_nonneg width)

theorem drift_limit : Tendsto drift atTop (𝓝 0) := by
  have power := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.65)).comp log_budget_limit
  have result := power.const_mul 4
  rw [mul_zero] at result
  refine result.congr' ?_
  filter_upwards [log_budget_limit.eventually_gt_atTop 0] with width pos
  change 4 * log width ^ (-(0.65 : ℝ)) = drift width
  rw [drift, mul_div_assoc, show -(0.65 : ℝ) = 0.35 - 1 by norm_num, rpow_sub pos, rpow_one]

theorem coefficient_abs (profile : Character.Profile) (side : Bool) (value : ℕ) :
    |profile.coefficient side value| ≤ 1 := by
  unfold Character.Profile.coefficient
  split
  · rw [abs_mul, profile.signed_abs, one_mul, abs_prod]
    apply prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro prime member
    obtain ⟨nonnegative, bound⟩ := profile.factor_bounds value (Nat.prime_of_mem_primeFactors member)
    rwa [abs_of_nonneg nonnegative]
  · simp

theorem amplitude_bound {coef rate tick : ℝ} (small : |coef| ≤ 1) (nonneg : 0 ≤ rate)
    (high : 0 ≤ tick) : |1 - coef * exp (-rate * tick)| ≤ 2 := by
  have below := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr nonneg) high)
  apply (abs_sub _ _).trans
  rw [abs_one, abs_mul, abs_of_pos (exp_pos _)]
  linarith only [(mul_le_of_le_one_left (exp_pos _).le small).trans below]

theorem mass_scale {law : Character.Law} {value : ℕ} (member : value ∈ law.samples) :
    law.mass value * value ≤ 1 := by
  rw [Character.Law.mass_eq member, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (mem_filter.mp member).2.1)]
  refine prod_le_one₀ ?_ ?_
  · intro prime included
    exact Character.atom_nonneg (law.primality prime (mem_filter.mp included).1) 0
  · intro prime included
    have enough : (2 : ℝ) ≤ prime := by
      exact_mod_cast (law.primality prime (mem_filter.mp included).1).two_le
    exact sub_le_self _ (div_nonneg zero_le_one (by linarith only [enough]))

variable {data : EndData} {width value : ℕ} {residue : ℕ → ℕ}

theorem Family.middle (family : Family) (window : Window width) (shape : data.Parameters width)
    (small : drift width ≤ 1 / 2) (residue : ℕ → ℕ) (side : Bool) (valPos : 0 < value) :
    let profile := family.profile data width residue
    ∃ tick : ℝ, log width / 2 ≤ tick ∧ tick ≤ 2 * log width ∧
      |tick - log width| ≤ drift width * log width ∧
      profile.coefficient side value * family.jump data width side value =
        profile.coefficient side value * (span data width side value * exp (-profile.rate * tick)) := by
  intro profile
  have positive : 0 < log width := by linarith only [window.large]
  obtain ⟨left, right⟩ := window.edges shape side valPos
  rcases (family.picked width).choice with absent | marked
  · have missing : profile.missing = 0 := by
      change (family.key width).1 / Nat.gcd (family.key width).1 data.denominator = 0
      rw [absent.1, Nat.zero_div]
    have vanishes : profile.coefficient side value = 0 := by
      rw [Character.Profile.coefficient, ite_eq_right (fun square => square.ne_zero missing)]
    refine ⟨log width, by linarith, by linarith, ?_, by rw [vanishes, zero_mul, zero_mul]⟩
    rw [sub_self, abs_zero]
    exact mul_nonneg (drift_nonneg width) positive.le
  obtain ⟨_, _, _, _, _, _, half, _⟩ := marked
  obtain ⟨middle, reach, slope⟩ := exceptional_slope (by linarith only [half] : 0 < family.beta width)
    left (edge_order ..)
  have close := window_log_close (by linarith only [window.large] : 16 ≤ log width)
    ((le_max_left _ _).trans reach.1) (reach.2.trans right)
  have compare : |log middle - log width| ≤ drift width * log width := by
    rwa [drift, div_mul_cancel₀ _ positive.ne']
  have narrow := compare.trans (mul_le_mul_of_nonneg_right small positive.le)
  rw [abs_le] at narrow
  exact ⟨log middle, by linarith only [narrow], by linarith only [narrow], compare,
    congrArg (profile.coefficient side value * ·) slope⟩

def predictionAt (profile : Character.Profile) (side : Bool) (value : ℕ) (tick : ℝ) :=
  profile.proportion side * profile.law.mass value *
    (1 - profile.coefficient side value * exp (-profile.rate * tick))

theorem Family.span_cost (family : Family) (side : Bool) (positive : 0 < data.denominator)
    (widthPos : 0 < width) (member : value ∈ (law data width residue).samples)
    {tick : ℝ} (above : 0 ≤ tick)
    (slope : (family.profile data width residue).coefficient side value *
      family.jump data width side value = (family.profile data width residue).coefficient side value *
      (span data width side value * exp (-(family.profile data width residue).rate * tick))) :
    |family.full data width residue side value -
      width * predictionAt (family.profile data width residue) side value tick| ≤
        2 * (floorPoint width + 1) := by
  let profile := family.profile data width residue
  let factor := 1 - profile.coefficient side value * exp (-profile.rate * tick)
  let mass := (law data width residue).mass value
  have valPos := Nat.pos_of_ne_zero (mem_filter.mp member).2.1
  have bounded : |factor| ≤ 2 := amplitude_bound (coefficient_abs profile side value)
    (sub_nonneg.mpr (family.beta_lt width).le) above
  have pos : 0 < (data.denominator : ℝ) := Nat.cast_pos.mpr positive
  have scale : |mass * value / data.denominator| ≤ 1 := by
    have nonnegative : 0 ≤ mass := (law data width residue).mass_nonneg value
    rw [abs_of_nonneg (by positivity : 0 ≤ mass * value / data.denominator)]
    exact (div_le_one pos).mpr ((mass_scale member).trans (by
      exact_mod_cast (show 1 ≤ data.denominator from positive)))
  have identity : family.full data width residue side value -
      width * predictionAt profile side value tick =
      mass * value / data.denominator * factor *
        (span data width side value - data.part width side * data.denominator / value) := by
    have prop : profile.proportion side = data.part width side / width := by
      change data.proportions width side = _
      rw [EndData.proportions, ite_eq_right widthPos.ne']
    have widthReal := Nat.cast_pos (α := ℝ) |>.mpr widthPos
    have valueReal := Nat.cast_pos (α := ℝ) |>.mpr valPos
    rw [full, slope, predictionAt, prop]
    change mass * value / data.denominator * (_ - profile.coefficient side value * _) -
      width * (data.part width side / width * mass * factor) = _
    unfold factor profile
    field_simp
  rw [identity, abs_mul, abs_mul]
  exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) scale).trans bounded)
    (span_error data width side positive valPos) (abs_nonneg _) (by norm_num)

end Jacobsthal.Page
