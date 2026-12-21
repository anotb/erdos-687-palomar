-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPanelScale
public import JacobsthalGain

@[expose] public section

open Real Filter Finset
open scoped Topology Classical

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Denominator Buchstab Node

def surplus (width : ℕ) (table : ℕ → ℕ) (amount : ℝ) (prime : ℕ) :=
  amount ^ 2 * removed width table prime - amount * ((width : ℝ) / prime)

theorem block_gain {width start : ℕ} {table : ℕ → ℕ} {ell : ℝ} {chosen : Finset ℕ}
    (startPos : 0 < (start : ℝ)) (widthPos : 0 < (width : ℝ))
    (eligible : Extension ell (log width) (log start) chosen)
    (large : 10 ≤ log width - log start) (small : gain ell ≤ (log width - log start) / 10)
    (cheap : (∑ prime ∈ block start, panelPay width table prime) ≤ (block start).card * (0.05 * gain ell)) :
    (block start).card * ((width : ℝ) / start * (0.05 * gain ell)) ≤
      ∑ prime ∈ block start, surplus width table (mass chosen) prime := by
  have pos := div_pos widthPos startPos
  have height := log_div widthPos.ne' startPos.ne'
  calc
    _ ≤ (width : ℝ) / start * (∑ prime ∈ block start, (0.1 * gain ell - panelPay width table prime)) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [cheap]) pos.le
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro prime member
      obtain ⟨low, high, isPrime⟩ := mem_block.mp member
      have lower : (width : ℝ) / start / 2 ≤ (width : ℝ) / prime := by
        rw [← div_mul_eq_div_div, mul_comm (start : ℝ)]
        exact div_le_div_of_nonneg_left widthPos.le (Nat.cast_pos.mpr isPrime.pos) (by exact_mod_cast high)
      have upper := div_le_div_of_nonneg_left widthPos.le startPos (Nat.cast_le.mpr low.le)
      exact point_gain pos lower upper (by rw [height]; exact large) (by unfold gain; positivity)
        (by rw [height]; exact small) (by rw [height]; exact eligible.lower)
        (by rw [height]; exact eligible.upper)

def denominators (ell : ℝ) (width start : ℕ) : Finset ℕ :=
  if available : ∃ chosen, Extension ell (log width) (log start) chosen then
    available.choose
  else ∅

theorem denominators_valid {ell : ℝ} {width start : ℕ}
    (available : ∃ chosen, Extension ell (log width) (log start) chosen) :
    Extension ell (log width) (log start) (denominators ell width start) := by
  rw [denominators, dite_eq_left available]
  exact available.choose_spec

def Profitable (ell : ℝ) (width : ℕ) (residue : ℕ → ℕ) : Prop :=
  ∃ prime ∈ firstPanel width, ∃ start : ℕ, ∃ chosen : Finset ℕ,
    let child := (width - 1) / prime
    0.36 * log child ≤ log start ∧ log (2 * (start : ℝ)) ≤ 0.365 * log child ∧
    (block start).Nonempty ∧ chosen = denominators ell child start ∧
    Extension ell (log child) (log start) chosen ∧
    (block start).card * ((child : ℝ) / start * (0.05 * gain ell)) ≤
      ∑ other ∈ block start, surplus child (inherited residue prime) (mass chosen) other

theorem profitable_panels {coeff : ℝ} (pos : 0 < coeff) :
    ∀ᶠ width : ℕ in atTop, ∀ child : ℕ, coeff * targetHeight width / 2 ≤ log child →
      ∀ residue price, PanelChoice child residue price → price ≤ 0.05 * gain (log (log width)) →
        Profitable (log (log width)) child residue := by
  filter_upwards [usable_panels pos, targetHeight_grows.eventually_ge_atTop (4000 / coeff)]
    with width use large child high residue price choice cheap
  obtain ⟨prime, member, start, lower, upper, inhabited, average⟩ := choice
  obtain ⟨chosen, eligible, big, small⟩ := use child high prime member start lower upper
  have enough : 2000 ≤ log child := by linarith [(div_le_iff₀ pos).mp large]
  have level := (panel_height enough member).2.2
  have childPos := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg ((child - 1) / prime))).mp (by linarith))
  have startPos := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg start)).mp (by linarith))
  have fixed := denominators_valid (width := (child - 1) / prime) (start := start) ⟨chosen, eligible⟩
  exact ⟨prime, member, start, _, lower, upper, inhabited, rfl,
    fixed, block_gain startPos childPos fixed big small
      (average.trans (mul_le_mul_of_nonneg_left cheap (Nat.cast_nonneg _)))⟩

def Samples.missed (paths : Samples) (ell : ℝ) :=
  paths.law.prob (fun point => ¬ Profitable ell (paths.last point) (paths.table point))

theorem Data.profitable_paths {profile balance : Profile} {size : ℝ} (data : Data profile balance size) :
    ∃ coeff bound : ℝ, 0 < coeff ∧ coeff ≤ 1 / 3 ∧ 0 < bound ∧
      ∀ seq : Obstruction, ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ index in atTop,
        let width := seq.width index
        ∃ paths : Samples, paths.Encodes width (seq.residue index) coeff (targetHeight width)
          (fun test => terminalMean coeff test width (seq.residue index)) ∧
        (∀ point, (width : ℝ) ^ (0.9 : ℝ) ≤ paths.value point ∧
          paths.law.weight point ≤ bound * log width ^ 2 / paths.value point) ∧
        paths.missed (log (log width)) < epsilon := by
  obtain ⟨coeff, offset, bound, factor, pos, third, _, boundPos, factorPos, models, means⟩ := data.path_law
  refine ⟨coeff, bound, pos, third, boundPos, fun seq epsilon error => ?_⟩
  let rate : ℝ := 0.05 * 0.0000001
  have ratePos : 0 < rate := by unfold rate; norm_num
  have tiny := (means seq).eventually (gt_mem_nhds (by positivity : 0 < rate * epsilon / factor))
  filter_upwards [seq.width_limit.eventually models, seq.width_limit.eventually (profitable_panels pos),
    (loglog_budget_limit.comp seq.width_limit).eventually_gt_atTop 0, tiny] with index model profit high small
  let width := seq.width index
  let ell := log (log width)
  have positive : 0 < ell := high
  obtain ⟨paths, encoded, pointBound⟩ := model (seq.residue index)
  refine ⟨paths, encoded, fun point => ⟨(pointBound point).1, (pointBound point).2.1⟩, ?_⟩
  have markov : rate * ell ^ 2 * paths.missed ell ≤ factor * paths.mean (energy profile offset) := by
    rw [Samples.missed, Paths.Law.prob, Samples.mean, mul_sum, mul_sum]
    apply sum_le_sum
    intro point _
    obtain ⟨_, _, floorBound, choice⟩ := pointBound point
    rw [mul_left_comm factor]
    split_ifs with failure
    · rw [mul_zero]
      exact mul_nonneg (paths.law.nonneg _) (mul_nonneg factorPos.le (zero_le_one.trans floorBound))
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (lt_of_not_ge ?_).le (paths.law.nonneg point)
      intro cheap
      apply failure
      exact profit _ (encoded.window point).1 _ _ choice (by unfold gain; unfold rate ell width at cheap; linarith)
  rw [encoded.represents] at markov
  have estimate := (lt_div_iff₀ factorPos).mp small
  rw [div_mul_eq_mul_div, div_lt_iff₀ (pow_pos positive 2)] at estimate
  refine lt_of_mul_lt_mul_left (markov.trans_lt ?_) (by positivity)
  exact (mul_comm _ _).trans_lt (estimate.trans_eq (by ring))

end Jacobsthal.Signed.Boundary
