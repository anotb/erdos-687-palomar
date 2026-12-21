-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalStopRow

@[expose] public section

open Real Filter Jacobsthal.Return
open scoped Topology

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Node Node.Envelope

def finish (coeff base : ℝ) (pay : Payoff) : ℕ → Payoff
  | 0 => pay
  | fuel + 1 => fun width residue => if base ≤ log width then
      advance (relativeCut coeff base width) (finish coeff base pay fuel) width residue
    else pay width residue

def complete (coeff base : ℝ) : ℕ → ℕ → (ℕ → ℕ) → Prop
  | 0, width, _ => coeff * base / 2 ≤ log width ∧ log width < base
  | fuel + 1, width, residue => if base ≤ log width then
      0 < returnMass (relativeCut coeff base width) width residue ∧
      ∀ index : Slots width (relativeCut coeff base width) residue,
        complete coeff base fuel (cutWidth width (endpoint index)) (endpoint index).frame.residue
    else coeff * base / 2 ≤ log width ∧ log width < base

variable {pay : Payoff} {cost coeff base : ℝ}

theorem stop_induction (costPos : 0 ≤ cost) (pos : 0 < coeff) (basePos : 0 < base)
    (floorBound : ∀ width : ℕ, coeff * base / 2 ≤ log width → ∀ residue, 0 ≤ pay width residue)
    (rows : ∀ width : ℕ, base ≤ log width → ∀ residue, StopRow pay cost coeff base width residue)
    (fuel width : ℕ) (low : coeff * base / 2 ≤ log width)
    (enough : Schedule.rank (log width / base) ≤ fuel) (residue : ℕ → ℕ) :
    complete coeff base fuel width residue ∧ 0 ≤ finish coeff base pay fuel width residue ∧
      finish coeff base pay fuel width residue ≤ exp (4 * allowance cost coeff base width) * pay width residue := by
  have terminal (width : ℕ) (low : coeff * base / 2 ≤ log width) (residue : ℕ → ℕ) :
      pay width residue ≤ exp (4 * allowance cost coeff base width) * pay width residue := by
    apply le_mul_of_one_le_left (floorBound width low residue)
    apply one_le_exp_iff.mpr
    exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Schedule.reserve_nonneg _))
  induction fuel generalizing width residue with
  | zero =>
    have last : log width < base := lt_of_not_ge fun active =>
      (not_lt_of_ge enough) (Schedule.rank_pos ((one_le_div basePos).mpr active))
    exact ⟨⟨low, last⟩, floorBound width low residue, terminal width low residue⟩
  | succ fuel prior =>
    simp only [finish, complete]
    split_ifs with active
    · have row := rows width active residue
      let loss := Schedule.loss cost coeff (log width / base)
      let room := allowance cost coeff base width - loss
      have children (index : Slots width (relativeCut coeff base width) residue) :
          let child := cutWidth width (endpoint index)
          let table := (endpoint index).frame.residue
          complete coeff base fuel child table ∧ 0 ≤ finish coeff base pay fuel child table ∧
            finish coeff base pay fuel child table ≤ exp (4 * room) * pay child table := by
        obtain ⟨lower, shrink, drop⟩ := row.children index
        have rank := Schedule.rank_drop ((one_le_div basePos).mpr active)
          (div_pos (lt_of_lt_of_le (by positivity) lower) basePos)
          (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right shrink basePos.le)
        obtain ⟨done, nonneg, bound⟩ := prior _ lower (Nat.le_of_lt_succ (rank.trans_le enough))
          (endpoint index).frame.residue
        refine ⟨done, nonneg, bound.trans (mul_le_mul_of_nonneg_right
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr drop) (by norm_num)))
          (floorBound _ lower _))⟩
      have estimate := advance_bounds row.positive (finish coeff base pay fuel) pay
        (factor := exp (4 * room)) (fun index => (children index).2)
      refine ⟨⟨row.positive, fun index => (children index).1⟩, estimate.1,
        estimate.2.trans ((mul_le_mul_of_nonneg_left row.control (exp_pos _).le).trans_eq ?_)⟩
      rw [← mul_assoc, ← exp_add]
      unfold room loss
      ring_nf
    · exact ⟨⟨low, lt_of_not_ge active⟩, floorBound width low residue, terminal width low residue⟩

def stoppedPay (coeff base : ℝ) (pay : Payoff) : Payoff := fun width residue =>
  finish coeff base pay (Schedule.rank (log width / base)) width residue

theorem Inputs.stopped_three {profile balance : Profile} {constant threshold : ℝ}
    (facts : Inputs profile threshold constant) (smooth : Smooth profile balance constant) :
    ∃ coeff : ℝ, 0 < coeff ∧ coeff ≤ 1 / 3 ∧
      (∃ cost : ℝ, 0 ≤ cost ∧ 4 * Schedule.total cost coeff ≤ 1 ∧
        ∀ᶠ base : ℝ in atTop, ∀ width : ℕ, base ≤ log width → ∀ residue,
        StopRow (energy profile (constant + 1)) cost coeff base width residue) ∧
      ∀ᶠ base : ℝ in atTop, ∀ width : ℕ, base ≤ log width → ∀ residue,
        complete coeff base (Schedule.rank (log width / base)) width residue ∧
        0 ≤ stoppedPay coeff base (energy profile (constant + 1)) width residue ∧
        stoppedPay coeff base (energy profile (constant + 1)) width residue ≤
          3 * energy profile (constant + 1) width residue := by
  obtain ⟨cost, coeff, costPos, pos, third, cap, rows⟩ := facts.stop_rows smooth
  refine ⟨coeff, pos, third, ⟨cost, costPos, cap, rows⟩, ?_⟩
  filter_upwards [rows, eventually_gt_atTop 0, eventually_ge_atTop (4 * threshold / coeff)]
    with base valid basePos large width active residue
  have lower : 2 * threshold ≤ coeff * base / 2 := by linarith [(div_le_iff₀ pos).mp large]
  have floorBound (child : ℕ) (high : coeff * base / 2 ≤ log child) (table : ℕ → ℕ) :=
    zero_le_one.trans (facts.energy_one (lower.trans high) table)
  have low : coeff * base / 2 ≤ log width := by nlinarith
  obtain ⟨done, nonneg, bound⟩ := stop_induction costPos pos basePos floorBound valid _ width low le_rfl residue
  exact ⟨done, nonneg, bound.trans (mul_le_mul_of_nonneg_right ((exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left (Schedule.budget_le costPos pos.le _) (by norm_num)).trans cap)).trans
    exp_one_lt_three.le)
    (floorBound width low residue))⟩

theorem Inputs.stopped {profile balance : Profile} {constant threshold : ℝ}
    (facts : Inputs profile threshold constant) (smooth : Smooth profile balance constant) :
    ∃ coeff factor : ℝ, 0 < coeff ∧ coeff ≤ 1 / 3 ∧ 0 < factor ∧
      (∃ cost : ℝ, 0 ≤ cost ∧ ∀ᶠ base : ℝ in atTop, ∀ width : ℕ, base ≤ log width → ∀ residue,
        StopRow (energy profile (constant + 1)) cost coeff base width residue) ∧
      ∀ᶠ base : ℝ in atTop, ∀ width : ℕ, base ≤ log width → ∀ residue,
        complete coeff base (Schedule.rank (log width / base)) width residue ∧
        0 ≤ stoppedPay coeff base (energy profile (constant + 1)) width residue ∧
        stoppedPay coeff base (energy profile (constant + 1)) width residue ≤
          factor * energy profile (constant + 1) width residue := by
  obtain ⟨coeff, pos, third, ⟨cost, nonneg, _, rows⟩, stops⟩ := facts.stopped_three smooth
  exact ⟨coeff, 3, pos, third, by norm_num, ⟨cost, nonneg, rows⟩, stops⟩

end Jacobsthal.Signed.Boundary
