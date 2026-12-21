-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalIntercept

@[expose] public section

open Finset Real Filter
open scoped Classical

noncomputable section

namespace Jacobsthal.Grid

open Denominator

def cutoff (root : ℕ) := expFloor (log root ^ (0.1 : ℝ))

def short (root : ℕ) (center : ℚ) : Prop :=
  (center.den : ℝ) ≤ exp (log root ^ (0.04 : ℝ)) ∧
  |(center.num : ℝ)| ≤ center.den * (root : ℝ) * exp (log root ^ (0.04 : ℝ))

theorem span_scale : ∀ᶠ root : ℕ in atTop,
    gapSpan root ≤ cutoff root ∧
    (∀ center : ℚ, compact root (gapSpan root) center → short root center) := by
  filter_upwards [log_budget_limit.eventually_gt_atTop 0,
    loglog_budget_limit.eventually_ge_atTop 1000] with root positive large
  let ell := log (log root)
  change 1000 ≤ ell at large
  have enough : 3 * exp (0.03 * ell) ≤ exp (0.04 * ell) := by
    refine (mul_le_mul_of_nonneg_right (show 3 ≤ exp (0.01 * ell) by
      linarith only [large, add_one_le_exp (0.01 * ell)]) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  have high : 1 ≤ exp (0.03 * ell) := one_le_exp_iff.mpr (by linarith)
  have identity (power : ℝ) : log root ^ power = exp (power * ell) := by
    rw [rpow_def_of_pos positive, mul_comm]
  have cap : 2 * (gapSpan root : ℝ) ≤ exp (log root ^ (0.04 : ℝ)) := by
    have upper : (gapSpan root : ℝ) ≤ exp (2 * exp (0.03 * ell)) := Nat.floor_le (exp_pos _).le
    refine (mul_le_mul exp_one_gt_two.le upper (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, identity, exp_le_exp]
    linarith only [enough, high]
  constructor
  · unfold gapSpan cutoff expFloor
    apply Nat.floor_mono
    rw [identity, exp_le_exp]
    exact (show 2 * exp (0.03 * ell) ≤ exp (0.04 * ell) by
      linarith only [enough, high]).trans (exp_le_exp.mpr (by linarith only [large]))
  intro center compactness
  have spanPos : 0 ≤ (gapSpan root : ℝ) := Nat.cast_nonneg _
  refine ⟨(Nat.cast_le.mpr compactness.1).trans (by linarith only [cap, spanPos]), ?_⟩
  have den : (1 : ℝ) ≤ center.den := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero center.den_nz)
  have size := Nat.cast_le (α := ℝ) |>.mpr compactness.2
  rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at size
  refine size.trans ((mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg root)).trans ?_)
  rw [mul_comm (exp _), mul_assoc]
  exact le_mul_of_one_le_left (by positivity) den

end Jacobsthal.Grid

namespace Jacobsthal.Signed.Boundary

open Grid

def Covered (paths : Samples) (root : ℕ) (residue : ℕ → ℕ) (epsilon : ℝ) : Prop :=
  ∃ pool : Finset ℚ, (pool.card : ℝ) ≤ exp (exp (0.03 * log (log root))) ∧
    (∀ center ∈ pool, Grid.short root center) ∧
    paths.law.prob (fun point =>
      ¬ ∃ center ∈ pool, Grid.aligned residue (Grid.cutoff root) (paths.value point) center) < epsilon

theorem Data.center_paths {profile balance : Profile} {size : ℝ} (data : Data profile balance size) :
    ∃ coeff bound : ℝ, 0 < coeff ∧ coeff ≤ 1 / 3 ∧ 0 < bound ∧
      ∀ seq : Obstruction, ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ index in atTop,
        let width := seq.width index
        ∃ paths : Samples, paths.Encodes width (seq.residue index) coeff (targetHeight width)
          (fun test => terminalMean coeff test width (seq.residue index)) ∧
        (∀ point, (width : ℝ) ^ (0.9 : ℝ) ≤ paths.value point ∧
          paths.law.weight point ≤ bound * log width ^ 2 / paths.value point) ∧
        Covered paths width (seq.residue index) epsilon := by
  obtain ⟨coeff, bound, pos, third, boundPos, models⟩ := data.line_paths
  refine ⟨coeff, bound, pos, third, boundPos, fun seq epsilon error => ?_⟩
  filter_upwards [models seq (epsilon / 2) (half_pos error), seq.width_limit.eventually span_scale,
    seq.width_limit.eventually_gt_atTop 0, seq.width_limit.eventually
      ((gap_limit bound boundPos).eventually_le_const (half_pos error))]
    with index model sizes positive budget
  obtain ⟨paths, encoded, atoms, ⟨located⟩⟩ := model
  obtain ⟨pool, number, compactness, missed⟩ :=
    centers located (Nat.cast_pos.mpr positive) boundPos encoded.unique atoms
  refine ⟨paths, encoded, atoms, pool, number, fun center member => sizes.2 center
    (compactness center member), lt_of_le_of_lt (paths.law.mono ?_)
      (missed.trans_le ((add_le_add le_rfl budget).trans_eq (add_halves _)))⟩
  intro point failure found
  obtain ⟨center, member, valid⟩ := found
  exact failure ⟨center, member, fun prime isPrime above =>
    valid prime isPrime (sizes.1.trans_lt above)⟩

end Jacobsthal.Signed.Boundary
