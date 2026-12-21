-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCenterPaths

@[expose] public section

open Real Filter
open scoped Classical

namespace Jacobsthal.Signed.Boundary

open Cartesian Denominator Grid

private theorem profitable_packet {coeff : ℝ} (pos : 0 < coeff) :
    ∀ᶠ root : ℕ in atTop, ∀ window : ℕ, window ≤ root →
      coeff * targetHeight root / 2 ≤ log window → ∀ table,
      Profitable (log (log root)) window table →
        Nonempty (Packet (log (log root)) window table) := by
  filter_upwards [loglog_budget_limit.eventually_ge_atTop (10 ^ 24),
    loglog_budget_limit.eventually_ge_atTop (Erdos970.Mertens.M + Mertens.constant),
    log_budget_limit.eventually_ge_atTop 1, targetHeight_grows.eventually_ge_atTop (4000 / coeff),
    loglog_budget_limit.eventually Cartesian.eventually_ready, Cartesian.packets pos]
    with root large wide tall room ready build window small height table profit
  have high : 2000 ≤ log window := by linarith only [height, (div_le_iff₀ pos).mp room]
  exact build window small height table
    (Cartesian.listed ready (Square.extract large wide tall high small profit))

theorem cover_profitable {coeff bound epsilon : ℝ} (pos : 0 < coeff) (boundPos : 0 < bound)
    (error : 0 < epsilon) :
    ∀ᶠ root : ℕ in atTop, ∀ (paths : Samples) (residue : ℕ → ℕ),
      paths.Encodes root residue coeff (targetHeight root)
        (fun test => terminalMean coeff test root residue) →
      (∀ point, (root : ℝ) ^ (0.9 : ℝ) ≤ paths.value point ∧
        paths.law.weight point ≤ bound * log root ^ 2 / paths.value point) →
      paths.missed (log (log root)) < epsilon / 2 / 2 →
      Covered paths root residue epsilon := by
  filter_upwards [profitable_packet pos, log_budget_limit.eventually_gt_atTop 0,
    loglog_budget_limit.eventually_ge_atTop (10 ^ 24), locate pos boundPos (half_pos error),
    span_scale, (gap_limit bound boundPos).eventually_le_const (half_pos error)]
    with root build positive large lift sizes budget paths residue encoded atoms missed
  obtain ⟨curves, counts, covers⟩ := collection root (limitAt root) residue
  have count : (curves.card : ℝ) ≤ exp (exp (0.025 * log (log root))) := by
    have cardinal : 0 < (book (log (log root)) (limitAt root)).card := by
      rw [book_card]
      positivity
    exact (Nat.cast_le.mpr counts).trans ((log_le_iff_le_exp (Nat.cast_pos.mpr cardinal)).mp
      (book_cost (root := root) positive large))
  have present : Nonempty (Located paths root residue (epsilon / 2)) := by
    refine lift paths residue curves encoded atoms count ?_
    unfold Samples.missed at missed
    refine lt_of_le_of_lt (paths.law.mono ?_) missed
    intro point failure profit
    have small := (Nat.le_mul_of_pos_left _ (encoded.positive point)).trans (encoded.size point).1
    have found := build _ small (encoded.window point).1 _ profit
    have windowPos : 0 < paths.last point := found.some.positive.trans_le found.some.bounds.2.1
    have cap := (expFloor_iff windowPos (targetHeight root)).mpr (encoded.window point).2.le
    have fit := (Nat.le_mul_of_pos_right _ windowPos).trans (encoded.size point).1
    obtain ⟨origin, affine⟩ := encoded.affine point
    exact failure ⟨origin, affine, covers _ _ small cap found _ _ fit (affine.reduced.le.trans fit) affine⟩
  obtain ⟨located⟩ := present
  have rootPos := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg root)).mp positive)
  obtain ⟨pool, number, compactness, uncovered⟩ :=
    centers located rootPos boundPos encoded.unique atoms
  refine ⟨pool, number, fun center member => sizes.2 center (compactness center member),
    lt_of_le_of_lt (paths.law.mono ?_)
      (uncovered.trans_le ((add_le_add le_rfl budget).trans_eq (add_halves _)))⟩
  intro point failure found
  obtain ⟨center, member, valid⟩ := found
  exact failure ⟨center, member, fun prime isPrime above =>
    valid prime isPrime (sizes.1.trans_lt above)⟩

end Jacobsthal.Signed.Boundary
