-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalDensity
public import JacobsthalBandCount
public import JacobsthalSamplePaths

@[expose] public section

open Finset Real Filter
open scoped Classical

namespace Jacobsthal.Cartesian

open Denominator Signed.Boundary Spectrum

structure Packet (ell : ℝ) (window : ℕ) (residue : ℕ → ℕ) where
  prime : ℕ
  width : ℕ
  start : ℕ
  group : GroupKey (depth ell)
  draw : Lists.Draw (depth ell) (samples ell)
  origin : ℕ
  large : 2000 ≤ log window
  panel : prime ∈ firstPanel window
  child : width = (window - 1) / prime
  low : 0.36 * log width ≤ log start
  upper : log (2 * (start : ℝ)) ≤ 0.365 * log width
  high : ell ^ 2 ≤ log start
  many : (start : ℝ) ≤ exp ell * (block start).card
  inhabited : (block start).Nonempty
  positive : 0 < width
  ready : Ready ell
  eligible : Extension ell (log width) (log start) (denominators ell width start)
  inside : origin < group.1
  core : ∀ other ∈ group.1.primeFactors,
    origin % other = Buchstab.inherited residue prime other % other
  success : Successful (denominators ell width start) ell width start
    (Buchstab.inherited residue prime) group draw
  sparse : Lists.density (block start)
    (score (denominators ell width start) ell width start (Buchstab.inherited residue prime) group draw)
    (exp (-1.2 * gain ell)) ≤ exp (-100 * gain ell)

theorem packets {coeff : ℝ} (pos : 0 < coeff) :
    ∀ᶠ root : ℕ in atTop, ∀ window : ℕ, window ≤ root →
      coeff * targetHeight root / 2 ≤ log window → ∀ residue,
      Listed (log (log root)) window residue → Nonempty (Packet (log (log root)) window residue) := by
  obtain ⟨minimum, enough⟩ := eventually_atTop.mp block_many
  filter_upwards [panel_scale pos, log_budget_limit.eventually_gt_atTop 0,
    loglog_budget_limit.eventually_ge_atTop (minimum : ℝ),
    loglog_budget_limit.eventually_ge_atTop (10 ^ 9 * (300 + gap)),
    loglog_budget_limit.eventually_ge_atTop fareyFactor]
    with root scale rootPos far big cheap window small long residue listed
  obtain ⟨prime, member, start, low, upper, inhabited, positive, ready, eligible, group, draw,
    success⟩ := listed
  let ell := log (log root)
  let width := (window - 1) / prime
  have tall : 1000 * ell * exp (0.008 * ell) ≤ log width := scale window long prime member
  have large : 10 ^ 24 ≤ ell := ready.1
  have huge : 8 * ell ^ 2 ≤ log width := by
    nlinarith only [tall, large, add_one_le_exp (0.008 * ell)]
  have high : ell ^ 2 ≤ log start := by linarith only [huge, low, sq_nonneg ell]
  have above : (minimum : ℝ) ≤ start := by
    have nonzero : 0 < (start : ℝ) :=
      zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg start)).mp
        ((sq_pos_of_pos (show 0 < ell by linarith only [large])).trans_le high))
    change (minimum : ℝ) ≤ ell at far
    nlinarith only [far, large, high, log_le_sub_one_of_pos nonzero]
  have widthLe : width ≤ window := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have fit : log width ≤ log window :=
    log_le_log (Nat.cast_pos.mpr positive) (Nat.cast_le.mpr widthLe)
  have fits : log width ≤ log root :=
    log_le_log (Nat.cast_pos.mpr positive) (Nat.cast_le.mpr (widthLe.trans small))
  have many : (start : ℝ) ≤ exp ell * (block start).card := by
    refine (enough start (Nat.cast_le.mp above)).trans
      (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [show exp ell = log root from exp_log rootPos]
    linarith only [fits, upper, rootPos]
  obtain ⟨origin, inside, core⟩ := success.origin
  have windowLarge : 2000 ≤ log window := by nlinarith only [fit, huge, large]
  exact ⟨⟨prime, width, start, group, draw, origin, windowLarge, member, rfl, low, upper,
    high, many, inhabited, positive, ready, eligible, inside, core, success,
    success.density eligible ready positive inhabited low high many big cheap⟩⟩

end Jacobsthal.Cartesian

namespace Jacobsthal.Signed.Boundary

theorem Data.sparse_paths {profile balance : Profile} {size : ℝ} (data : Data profile balance size) :
    ∃ coeff bound : ℝ, 0 < coeff ∧ coeff ≤ 1 / 3 ∧ 0 < bound ∧
      ∀ seq : Obstruction, ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ index in atTop,
        let width := seq.width index
        ∃ paths : Samples, paths.Encodes width (seq.residue index) coeff (targetHeight width)
          (fun test => terminalMean coeff test width (seq.residue index)) ∧
        (∀ point, (width : ℝ) ^ (0.9 : ℝ) ≤ paths.value point ∧
          paths.law.weight point ≤ bound * log width ^ 2 / paths.value point) ∧
        paths.law.prob (fun point => ¬ Nonempty
          (Cartesian.Packet (log (log width)) (paths.last point) (paths.table point))) < epsilon := by
  obtain ⟨coeff, bound, pos, third, boundPos, models⟩ := data.sample_paths
  refine ⟨coeff, bound, pos, third, boundPos, fun seq epsilon error => ?_⟩
  filter_upwards [models seq epsilon error, seq.width_limit.eventually (Cartesian.packets pos)]
    with index model build
  obtain ⟨paths, encoded, atoms, missed⟩ := model
  refine ⟨paths, encoded, atoms, lt_of_le_of_lt (paths.law.mono ?_) missed⟩
  intro point failure found
  exact failure (build _ ((Nat.le_mul_of_pos_left _ (encoded.positive point)).trans
    (encoded.size point).1) (encoded.window point).1 _ found)

end Jacobsthal.Signed.Boundary
