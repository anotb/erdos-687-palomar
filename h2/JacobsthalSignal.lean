-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSlots

@[expose] public section

open Finset Real Filter
open scoped Classical

noncomputable section

namespace Jacobsthal.Square

open Denominator Signed.Boundary

def signal (chosen : Finset ℕ) (ell : ℝ) (width start : ℕ) (table : ℕ → ℕ) (prime : ℕ) :=
  ∑ part ∈ retained chosen ell (log width - log start),
    coefficient chosen part * err width table prime part

theorem truncated_gain {chosen : Finset ℕ} {ell : ℝ} {width start : ℕ} {table : ℕ → ℕ}
    (eligible : Extension ell (log width) (log start) chosen) (large : 10 ^ 24 ≤ ell)
    (positive : 0 < width) (startPos : 0 < start) (light : load chosen ≤ 2 * ell)
    (profit : (block start).card * ((width : ℝ) / start * (0.05 * gain ell)) ≤
      ∑ prime ∈ block start, surplus width table (mass chosen) prime) :
    (block start).card * ((width : ℝ) / start * (0.04 * gain ell)) ≤
      ∑ prime ∈ block start, signal chosen ell width start table prime := by
  let span := log width - log start
  have gainEnough : 200 ≤ gain ell := by unfold gain; nlinarith
  have margin : 2 * exp (span - ell) ≤ (width : ℝ) / start * (0.01 * gain ell) := by
    have small := exp_le_exp.mpr (show span - ell ≤ span by linarith)
    have same : exp span = (width : ℝ) / start := by
      rw [show span = _ from rfl, exp_sub, exp_log (Nat.cast_pos.mpr positive),
        exp_log (Nat.cast_pos.mpr startPos)]
    rw [← same]
    linarith only [small, mul_le_mul_of_nonneg_left gainEnough (exp_pos span).le]
  have compare : (∑ prime ∈ block start, square chosen (err width table prime)) ≤
      ∑ prime ∈ block start, (signal chosen ell width start table prime +
        (width : ℝ) / start * (0.01 * gain ell)) := by
    apply sum_le_sum
    intro prime member
    exact (truncate eligible large light _ (fun _ present =>
      active_error eligible present member width table)).trans (add_le_add_right margin _)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at compare
  linarith only [profit.trans ((square_gain table eligible).trans compare)]

def Extracted (ell : ℝ) (window : ℕ) (residue : ℕ → ℕ) : Prop :=
  ∃ prime ∈ firstPanel window, ∃ start : ℕ, ∃ chosen : Finset ℕ,
    let width := (window - 1) / prime
    0.36 * log width ≤ log start ∧ log (2 * (start : ℝ)) ≤ 0.365 * log width ∧
    (block start).Nonempty ∧ chosen = denominators ell width start ∧
    Extension ell (log width) (log start) chosen ∧ 10 ^ 24 ≤ ell ∧
    0 < width ∧ (block start).card * ((width : ℝ) / start * (0.04 * gain ell)) ≤
      ∑ other ∈ block start, signal chosen ell width start (Buchstab.inherited residue prime) other

theorem extract {root window : ℕ} {residue : ℕ → ℕ}
    (large : 10 ^ 24 ≤ log (log root))
    (wide : Erdos970.Mertens.M + Mertens.constant ≤ log (log root))
    (tall : 1 ≤ log root) (high : 2000 ≤ log window) (fits : window ≤ root)
    (profit : Profitable (log (log root)) window residue) :
    Extracted (log (log root)) window residue := by
  obtain ⟨prime, member, start, chosen, lower, upper, inhabited, fixed, eligible, estimate⟩ := profit
  let width := (window - 1) / prime
  have scale : 0.7 * log window ≤ log width := (panel_height high member).2.2
  have widthPos : 0 < (width : ℝ) :=
    zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg width)).mp (by linarith))
  have startPos : 0 < (start : ℝ) :=
    zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg start)).mp (by linarith))
  have limit : log start ≤ log root := by
    have within : width ≤ root := (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans fits)
    have compare := log_le_log widthPos (Nat.cast_le.mpr within)
    rw [log_mul (by norm_num) startPos.ne'] at upper
    change log 2 + log start ≤ 0.365 * log width at upper
    linarith [log_two_gt_d9]
  have light : load chosen ≤ 2 * log (log root) := by
    refine (pool_load tall ?_).trans (by linarith only [wide])
    intro divisor present
    have smaller := below_start (Nat.cast_pos.mp startPos) eligible divisor present
    have pos := Nat.pos_of_ne_zero (eligible.support divisor present).squarefree.ne_zero
    exact (log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr smaller.le)).trans limit
  exact ⟨prime, member, start, chosen, lower, upper, inhabited, fixed, eligible, large,
    Nat.cast_pos.mp widthPos, truncated_gain eligible large (Nat.cast_pos.mp widthPos)
      (Nat.cast_pos.mp startPos) light estimate⟩

end Jacobsthal.Square
