-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCenterPaths

@[expose] public section

open Real Filter Finset
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Node Node.Envelope

inductive Played (coeff base : ℝ) : ℕ → (ℕ → ℕ) → Samples → Prop
  | stop {width : ℕ} {table : ℕ → ℕ} (short : log width < base) :
      Played coeff base width table (Samples.single width table)
  | step {width : ℕ} {table : ℕ → ℕ}
      (active : base ≤ log width)
      (positive : 0 < returnMass (relativeCut coeff base width) width table)
      (child : Slots width (relativeCut coeff base width) table → Samples)
      (follows : ∀ index, Played coeff base (cutWidth width (endpoint index))
        (endpoint index).frame.residue (child index)) :
      Played coeff base width table
        (Samples.chain (returnLaw positive) (fun index => (endpoint index).frame.divisor) child)

def Rooted (coeff : ℝ) (width : ℕ) (residue : ℕ → ℕ) (paths : Samples) : Prop :=
  ∃ (positive : 0 < bandMass (log width)) (child : Choices width → Samples),
    (∀ prime, Played coeff (targetHeight width) ((width - 1) / prime.val)
      ((Buchstab.Frame.root width residue).step prime.val).residue (child prime)) ∧
    paths = Samples.chain (firstLaw positive) Subtype.val child

namespace Samples

variable {Index : Type} [Fintype Index] (law : Paths.Law Index)
  (factor : Index → ℕ) (child : Index → Samples)

theorem chain_prob (event : (chain law factor child).Space → Prop) :
    (chain law factor child).law.prob event =
      ∑ index, law.weight index * (child index).law.prob (fun point => event ⟨index, point⟩) := by
  unfold Paths.Law.prob chain
  rw [Fintype.sum_sigma]
  simp only [mul_sum, mul_ite, mul_zero]

theorem chain_first (event : Index → Prop) :
    (chain law factor child).law.prob (fun point => event point.1) = law.prob event := by
  rw [chain_prob]
  unfold Paths.Law.prob
  apply sum_congr rfl
  intro index _
  by_cases hit : event index <;> simp [hit, (child index).law.total]

theorem chain_joint (index : Index) (event : ∀ other, (child other).Space → Prop) :
    (chain law factor child).law.prob (fun point => point.1 = index ∧ event point.1 point.2) =
      law.weight index * (child index).law.prob (event index) := by
  rw [chain_prob, sum_eq_single_of_mem index (mem_univ _)]
  · simp
  · intro other _ different
    simp [different, Paths.Law.prob]

end Samples

end Jacobsthal.Signed.Boundary
