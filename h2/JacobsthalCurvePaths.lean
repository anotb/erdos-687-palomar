-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCurve
public import JacobsthalBookCost

@[expose] public section

open Finset Real Filter
open scoped Classical

noncomputable section

namespace Jacobsthal.Cartesian

open Denominator Signed Signed.Boundary

theorem collection (root limit : ℕ) (original : ℕ → ℕ) :
    ∃ curves : Finset (Curve limit),
      curves.card ≤ (book (log (log root)) limit).card ∧
      ∀ (window : ℕ) (residue : ℕ → ℕ), window ≤ root → window ≤ limit →
        Nonempty (Packet (log (log root)) window residue) →
        ∀ horizontal vertical : ℕ, horizontal ≤ root → vertical ≤ root →
          Affine original residue vertical horizontal (log window / 3) →
          ∃ curve ∈ curves, curve.through horizontal vertical := by
  let ell := log (log root)
  let used := (book ell limit).filter fun code =>
    ∃ (window : ℕ) (residue : ℕ → ℕ), window ≤ root ∧ window ≤ limit ∧
      ∃ packet : Packet ell window residue, packet.stamp = code
  have assign (entry : ↥used) : ∃ curve : Curve limit,
      ∀ (window : ℕ) (residue : ℕ → ℕ) (packet : Packet ell window residue),
        packet.stamp = entry.val → ∀ horizontal vertical : ℕ,
          horizontal ≤ root → vertical ≤ root →
          Affine original residue vertical horizontal (log window / 3) →
          curve.through horizontal vertical := by
    obtain ⟨_, _, small, cap, first, same⟩ := (mem_filter.mp entry.property).2
    obtain ⟨curve, through⟩ := first.curve original small cap
    refine ⟨curve, fun _ _ packet equal horizontal vertical left right affine =>
      through horizontal vertical left right ?_⟩
    rw [Packet.same_accepted (same.trans equal.symm)]
    exact packet.accepts affine
  choose make valid using assign
  refine ⟨used.attach.image make, card_image_le.trans ?_, ?_⟩
  · rw [card_attach]
    exact card_le_card (filter_subset _ _)
  intro window residue small cap available horizontal vertical left right affine
  obtain ⟨packet⟩ := available
  let entry : ↥used := ⟨packet.stamp, mem_filter.mpr ⟨packet.in_book cap,
    window, residue, small, cap, packet, rfl⟩⟩
  exact ⟨make entry, mem_image_of_mem _ (mem_attach _ _),
    valid entry window residue packet rfl horizontal vertical left right affine⟩

end Jacobsthal.Cartesian

namespace Jacobsthal.Signed.Boundary

open Denominator Cartesian

theorem Data.curve_paths {profile balance : Profile} {size : ℝ} (data : Data profile balance size) :
    ∃ coeff bound : ℝ, 0 < coeff ∧ coeff ≤ 1 / 3 ∧ 0 < bound ∧
      ∀ seq : Obstruction, ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ index in atTop,
        let width := seq.width index
        let limit := expFloor (targetHeight width)
        ∃ (paths : Samples) (curves : Finset (Curve limit)),
          paths.Encodes width (seq.residue index) coeff (targetHeight width)
            (fun test => terminalMean coeff test width (seq.residue index)) ∧
          (∀ point, (width : ℝ) ^ (0.9 : ℝ) ≤ paths.value point ∧
            paths.law.weight point ≤ bound * log width ^ 2 / paths.value point) ∧
          (curves.card : ℝ) ≤ exp (exp (0.025 * log (log width))) ∧
          paths.law.prob (fun point => ¬ ∃ origin,
            Affine (seq.residue index) (paths.table point) origin (paths.value point)
              (log (paths.last point) / 3) ∧
            ∃ curve ∈ curves, curve.through (paths.value point) origin) < epsilon := by
  obtain ⟨coeff, bound, pos, third, boundPos, models⟩ := data.sparse_paths
  refine ⟨coeff, bound, pos, third, boundPos, fun seq epsilon error => ?_⟩
  filter_upwards [models seq epsilon error,
    (log_budget_limit.comp seq.width_limit).eventually_gt_atTop 0,
    (loglog_budget_limit.comp seq.width_limit).eventually_ge_atTop (10 ^ 24)]
    with index model positive large
  obtain ⟨paths, encoded, atoms, missed⟩ := model
  let width := seq.width index
  let limit := expFloor (targetHeight width)
  obtain ⟨curves, counts, covers⟩ := collection width limit (seq.residue index)
  refine ⟨paths, curves, encoded, atoms, ?_, lt_of_le_of_lt (paths.law.mono ?_) missed⟩
  · have cardinal : 0 < (book (log (log width)) limit).card := by
      rw [book_card]
      positivity
    exact (Nat.cast_le.mpr counts).trans ((log_le_iff_le_exp (Nat.cast_pos.mpr cardinal)).mp
      (book_cost (root := width) positive large))
  intro point failure found
  obtain ⟨origin, affine⟩ := encoded.affine point
  have windowPos : 0 < paths.last point := found.some.positive.trans_le found.some.bounds.2.1
  have small := (Nat.le_mul_of_pos_left _ (encoded.positive point)).trans (encoded.size point).1
  have cap := (expFloor_iff windowPos (targetHeight width)).mpr (encoded.window point).2.le
  have fit := (Nat.le_mul_of_pos_right _ windowPos).trans (encoded.size point).1
  exact failure ⟨origin, affine, covers _ _ small cap found _ _ fit (affine.reduced.le.trans fit) affine⟩

end Jacobsthal.Signed.Boundary
