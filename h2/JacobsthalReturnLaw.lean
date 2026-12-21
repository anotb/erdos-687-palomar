-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalFirstLaw
public import JacobsthalScheduled
public import JacobsthalBalance

@[expose] public section

open Finset Real Filter

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Node Node.Envelope

abbrev Payoff := ℕ → (ℕ → ℕ) → ℝ

def returnMass (bottom : ℝ) (width : ℕ) (residue : ℕ → ℕ) :=
  total width bottom (root width residue) (fun _ => 1)

def advance (bottom : ℝ) (pay : Payoff) (width : ℕ) (residue : ℕ → ℕ) :=
  total width bottom (root width residue) (fun node => pay (cutWidth width node) node.frame.residue) /
    returnMass bottom width residue

variable {bottom : ℝ} {width : ℕ} {residue : ℕ → ℕ}

def returnLaw (positive : 0 < returnMass bottom width residue) :
    Paths.Law (Slots width bottom residue) where
  weight index := density width (endpoint index) / returnMass bottom width residue
  nonneg index := div_nonneg (density_nonneg _ _) positive.le
  total := by
    rw [← sum_div]
    have mass : (∑ index : Slots width bottom residue, density width (endpoint index)) =
        returnMass bottom width residue := by
      rw [returnMass, total_sum]
      simp only [mul_one]
    rw [mass, div_self positive.ne']

theorem advance_eq (positive : 0 < returnMass bottom width residue) (pay : Payoff) :
    advance bottom pay width residue = ∑ index : Slots width bottom residue,
      (returnLaw positive).weight index *
        pay (cutWidth width (endpoint index)) (endpoint index).frame.residue := by
  rw [advance, total_sum, Finset.sum_div]
  exact sum_congr rfl fun _ _ => (div_mul_eq_mul_div _ _ _).symm

theorem advance_bounds (positive : 0 < returnMass bottom width residue)
    (pay major : Payoff) {factor : ℝ}
    (bounds : ∀ index : Slots width bottom residue,
      let child := cutWidth width (endpoint index)
      let table := (endpoint index).frame.residue
      0 ≤ pay child table ∧ pay child table ≤ factor * major child table) :
    0 ≤ advance bottom pay width residue ∧
    advance bottom pay width residue ≤ factor * advance bottom major width residue := by
  rw [advance_eq positive, advance_eq positive major, mul_sum]
  constructor
  · exact sum_nonneg fun index _ => mul_nonneg ((returnLaw positive).nonneg index) (bounds index).1
  · apply sum_le_sum
    intro index _
    rw [mul_left_comm factor]
    exact mul_le_mul_of_nonneg_left (bounds index).2 ((returnLaw positive).nonneg index)

theorem normalize_energy {profile : Profile} {offset loss : ℝ} (offsetPos : 0 ≤ offset)
    (small : loss ≤ 1 / 2) (floorBound : 1 ≤ energy profile offset width residue)
    (mass : |returnMass bottom width residue - 1| ≤ loss)
    (budget : total width bottom (root width residue) (endpointEnergy profile offset width) ≤
      energy profile offset width residue + (1 + offset) * loss) :
    0 < returnMass bottom width residue ∧ advance bottom (energy profile offset) width residue ≤
      (3 + offset) * energy profile offset width residue := by
  have lower : 1 / 2 ≤ returnMass bottom width residue := by linarith [(abs_le.mp mass).1]
  have positive : 0 < returnMass bottom width residue := by linarith
  refine ⟨positive, (div_le_iff₀ positive).mpr (budget.trans ?_)⟩
  have cost : 0 ≤ 1 + offset := by linarith
  have payPos := zero_le_one.trans floorBound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lower
    (mul_nonneg (by positivity : 0 ≤ 3 + offset) payPos))
  nlinarith only [mul_le_mul_of_nonneg_left small cost,
    mul_le_mul_of_nonneg_left floorBound cost]

end Jacobsthal.Signed.Boundary
