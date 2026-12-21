-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalAlloc
public import JacobsthalRecolor

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Jacobsthal.Cartesian

variable {Index Pick : Type} [Fintype Index] [DecidableEq Index]
  [Fintype Pick] [DecidableEq Pick]

def grids (allowed : Index → Finset ℕ) (Pick : Type) [Fintype Pick] [DecidableEq Pick] :=
  arrangements (fun cell : Index × Pick => allowed cell.1)

def read (choice : Index → Pick) (grid : Index × Pick → ℕ) (index : Index) :=
  grid (index, choice index)

theorem read_mem {allowed : Index → Finset ℕ} (choice : Index → Pick)
    {grid : Index × Pick → ℕ} (member : grid ∈ grids allowed Pick) :
    read choice grid ∈ arrangements allowed := by
  obtain ⟨inside, injective⟩ := mem_arrangements.mp member
  exact mem_arrangements.mpr ⟨fun index => inside (index, choice index),
    fun _ _ equal => congrArg Prod.fst (injective equal)⟩

def copies (allowed : Index → Finset ℕ) (choice : Index → Pick) (tuple : Index → ℕ) :=
  (grids allowed Pick).filter fun grid => read choice grid = tuple

private theorem copies_map {allowed : Index → Finset ℕ} {choice : Index → Pick}
    {left right : Index → ℕ} (perm : Equiv.Perm ℕ)
    (preserves : ∀ index value, perm value ∈ allowed index ↔ value ∈ allowed index)
    (sends : ∀ index, perm (left index) = right index)
    (grid : Index × Pick → ℕ) (present : grid ∈ copies allowed choice left) :
    perm ∘ grid ∈ copies allowed choice right := by
  obtain ⟨member, agrees⟩ := mem_filter.mp present
  obtain ⟨inside, injective⟩ := mem_arrangements.mp member
  refine mem_filter.mpr ⟨mem_arrangements.mpr ⟨fun cell =>
    (preserves cell.1 _).mpr (inside cell), perm.injective.comp injective⟩, ?_⟩
  funext index
  exact (congrArg perm (congrFun agrees index)).trans (sends index)

theorem equal_copies {allowed : Index → Finset ℕ}
    (coherent : ∀ first second, allowed first = allowed second ∨ Disjoint (allowed first) (allowed second))
    (choice : Index → Pick) {left right : Index → ℕ}
    (first : left ∈ arrangements allowed) (second : right ∈ arrangements allowed) :
    (copies allowed choice left).card = (copies allowed choice right).card := by
  obtain ⟨leftIn, leftInj⟩ := mem_arrangements.mp first
  obtain ⟨rightIn, rightInj⟩ := mem_arrangements.mp second
  obtain ⟨perm, preserves, sends⟩ := recolor coherent leftIn rightIn leftInj rightInj
  have reverse (index : Index) (value : ℕ) : perm.symm value ∈ allowed index ↔ value ∈ allowed index := by
    simpa using (preserves index (perm.symm value)).symm
  have back (index : Index) : perm.symm (right index) = left index := by
    rw [← sends, Equiv.symm_apply_apply]
  exact card_bij' (fun grid _ => perm ∘ grid) (fun grid _ => perm.symm ∘ grid)
    (copies_map perm preserves sends) (copies_map perm.symm reverse back)
    (fun grid _ => funext fun cell => perm.symm_apply_apply (grid cell))
    (fun grid _ => funext fun cell => perm.apply_symm_apply (grid cell))

theorem marginal {allowed : Index → Finset ℕ}
    (coherent : ∀ first second, allowed first = allowed second ∨ Disjoint (allowed first) (allowed second))
    (choice : Index → Pick) (score : (Index → ℕ) → ℝ) :
    (arrangements allowed).card * (∑ grid ∈ grids allowed Pick, score (read choice grid)) =
      (grids allowed Pick).card * ∑ tuple ∈ arrangements allowed, score tuple := by
  have lands := fun grid member => read_mem (allowed := allowed) choice (grid := grid) member
  have weighted (test : (Index → ℕ) → ℝ) :
      (∑ grid ∈ grids allowed Pick, test (read choice grid)) =
        ∑ tuple ∈ arrangements allowed, (copies allowed choice tuple).card * test tuple := by
    rw [← sum_fiberwise_of_maps_to' lands]
    exact sum_congr rfl fun _ _ => by rw [sum_const, nsmul_eq_mul]; rfl
  have total := weighted (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at total
  rw [weighted, total, mul_sum, mul_sum]
  apply sum_congr rfl
  intro tuple member
  rw [← mul_assoc, ← nsmul_eq_mul, ← sum_const]
  exact congrArg (fun count : ℝ => count * score tuple)
    (sum_congr rfl fun _ other => by rw [equal_copies coherent choice member other])

end Jacobsthal.Cartesian
