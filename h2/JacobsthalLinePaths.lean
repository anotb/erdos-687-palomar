-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalGridLoss
public import JacobsthalDecompose

@[expose] public section

open Finset Real Filter
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Grid Cartesian

structure Located (paths : Samples) (root : ℕ) (residue : ℕ → ℕ) (epsilon : ℝ) where
  origin : paths.Space → ℕ
  lines : Finset (ℝ × ℝ)
  fits : ∀ point, paths.value point ≤ root
  affine : ∀ point, Affine residue (paths.table point) (origin point) (paths.value point)
    (log (paths.last point) / 3)
  size : (lines.card : ℝ) ≤ exp (exp (0.03 * log (log root)))
  missed : paths.law.prob (fun point =>
    ¬ ∃ line ∈ lines, onGraph line (paths.value point, origin point)) < epsilon

theorem locate {coeff bound epsilon : ℝ} (pos : 0 < coeff) (boundPos : 0 < bound)
    (error : 0 < epsilon) :
    ∀ᶠ root : ℕ in atTop, ∀ (paths : Samples) (residue : ℕ → ℕ)
      (curves : Finset (Curve (limitAt root))),
      paths.Encodes root residue coeff (targetHeight root)
        (fun test => terminalMean coeff test root residue) →
      (∀ point, (root : ℝ) ^ (0.9 : ℝ) ≤ paths.value point ∧
        paths.law.weight point ≤ bound * log root ^ 2 / paths.value point) →
      (curves.card : ℝ) ≤ exp (exp (0.025 * log (log root))) →
      paths.law.prob (fun point => ¬ ∃ origin,
        Affine residue (paths.table point) origin (paths.value point) (log (paths.last point) / 3) ∧
        ∃ curve ∈ curves, curve.through (paths.value point) origin) < epsilon / 2 →
      Nonempty (Located paths root residue epsilon) := by
  filter_upwards [grid_scale, loglog_budget_limit.eventually_ge_atTop (10 ^ 24),
    (loss_limit bound).eventually_le_const (half_pos error)] with root scale large small
      paths residue curves encoded atoms count missed
  obtain ⟨positive, cover, high, steps, rows, sizes, few⟩ := scale
  have logPos : 0 < log root := by linarith only [high]
  have rootPos := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg root)).mp logPos)
  have fits (point : paths.Space) : paths.value point ≤ root := by
    have top : 0 < targetHeight root := rpow_pos_of_pos logPos _
    have above := (show 0 < coeff * targetHeight root / 2 by positivity).trans_le
      (encoded.window point).1
    have last := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg _)).mp above)
    exact (Nat.le_mul_of_pos_right _ (Nat.cast_pos.mp last)).trans (encoded.size point).1
  let valid := fun point origin => Affine residue (paths.table point) origin (paths.value point)
    (log (paths.last point) / 3)
  let good := fun point => ∃ origin, valid point origin ∧
    ∃ curve ∈ curves, curve.through (paths.value point) origin
  have select (point : paths.Space) : ∃ origin, valid point origin ∧
      (good point → ∃ curve ∈ curves, curve.through (paths.value point) origin) := by
    by_cases hit : good point
    · obtain ⟨origin, affine, present⟩ := hit
      exact ⟨origin, affine, fun _ => present⟩
    obtain ⟨origin, affine⟩ := encoded.affine point
    exact ⟨origin, affine, fun found => False.elim (hit found)⟩
  choose origin affine pass using select
  let place := fun point => (paths.value point, origin point)
  let points := (univ.filter good).image place
  have unique : Set.InjOn (fun point : Point => point.1) ↑points := by
    intro first inside second within equal
    obtain ⟨left, _, rfl⟩ := mem_image.mp inside
    obtain ⟨right, _, rfl⟩ := mem_image.mp within
    exact congrArg place (encoded.unique equal)
  have bounded (item : Point) (member : item ∈ points) :
      item.1 < rowsAt root * stepAt root ∧ item.2 < rowsAt root * stepAt root := by
    obtain ⟨point, _, rfl⟩ := mem_image.mp member
    exact ⟨(fits point).trans_lt cover, (affine point).reduced.trans ((fits point).trans_lt cover)⟩
  have hit (item : Point) (member : item ∈ points) :
      ∃ curve ∈ curves, curve.through item.1 item.2 := by
    obtain ⟨point, active, rfl⟩ := mem_image.mp member
    exact pass point (mem_filter.mp active).2
  obtain ⟨lines, bad, short, sparse, covered⟩ := curve_cover positive curves points unique bounded hit
  have negligible := loss_bound boundPos rootPos paths encoded.unique atoms place (fun _ => rfl) bad
    ((Nat.cast_le.mpr sparse).trans (error_budget high steps rows sizes (count.trans (exp_le_exp.mpr few))))
  refine ⟨⟨origin, lines, fits, affine, (Nat.cast_le.mpr short).trans (line_count logPos large count),
    lt_of_le_of_lt (paths.law.mono ?_) ((paths.law.union_le (fun point => ¬ good point)
      (fun point => place point ∈ bad)).trans_lt ?_)⟩⟩
  · intro point failure
    by_cases present : good point
    · exact Or.inr ((covered _ (mem_image_of_mem place
        (mem_filter.mpr ⟨mem_univ point, present⟩))).resolve_right failure)
    exact Or.inl present
  exact (add_lt_add_of_lt_of_le missed (negligible.trans small)).trans_eq (add_halves _)

theorem Data.line_paths {profile balance : Profile} {size : ℝ} (data : Data profile balance size) :
    ∃ coeff bound : ℝ, 0 < coeff ∧ coeff ≤ 1 / 3 ∧ 0 < bound ∧
      ∀ seq : Obstruction, ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ index in atTop,
        let width := seq.width index
        ∃ paths : Samples, paths.Encodes width (seq.residue index) coeff (targetHeight width)
          (fun test => terminalMean coeff test width (seq.residue index)) ∧
        (∀ point, (width : ℝ) ^ (0.9 : ℝ) ≤ paths.value point ∧
          paths.law.weight point ≤ bound * log width ^ 2 / paths.value point) ∧
        Nonempty (Located paths width (seq.residue index) epsilon) := by
  obtain ⟨coeff, bound, pos, third, boundPos, models⟩ := data.curve_paths
  refine ⟨coeff, bound, pos, third, boundPos, fun seq epsilon error => ?_⟩
  filter_upwards [models seq (epsilon / 2) (half_pos error),
    seq.width_limit.eventually (locate pos boundPos error)] with index model lift
  obtain ⟨paths, curves, encoded, atoms, count, missed⟩ := model
  exact ⟨paths, encoded, atoms, lift paths _ curves encoded atoms count missed⟩

end Jacobsthal.Signed.Boundary
