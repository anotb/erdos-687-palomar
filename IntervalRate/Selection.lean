module

public import JacobsthalPageProfile

@[expose] public section

/-! An initial layer this sparse would select a genuine zero above seven eighths. -/

open Real Jacobsthal

namespace IntervalRate

/-- The part of the Dirichlet nonvanishing theorem used in the proof. -/
def RealZeroFree : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ),
    χ ≠ 1 → (7 / 8 : ℝ) < β → DirichletCharacter.LFunction χ (β : ℂ) ≠ 0

private theorem beta_le (hz : RealZeroFree) (family : Page.Family) (m : ℕ)
    (positive : 0 < (family.key m).1) : family.beta m ≤ 7 / 8 := by
  rcases (family.picked m).choice with absent | marked
  · exact (positive.ne' absent.1).elim
  obtain ⟨inst, _, _, _, _, hχ, _, _, _, hroot⟩ := marked
  exact le_of_not_gt fun h => @hz _ inst (family.key m).2 (family.beta m) hχ h hroot

/-- Page's empty alternative has zero conductor. The other alternative
contradicts nonvanishing because the layer estimate forces a rate below 1/8. -/
theorem no_small_rate (hz : RealZeroFree) (family : Page.Family) {m : ℕ}
    (high : 200000 ≤ log m) (present : 0 < (family.key m).1)
    (small : (1 - family.beta m) * log m ≤ 1 / 300) : False := by
  have upper := beta_le hz family m present
  have lower := mul_le_mul (show (1 / 8 : ℝ) ≤ 1 - family.beta m by linarith only [upper])
    high (by norm_num) (by linarith only [upper])
  linarith only [lower, small]

end IntervalRate
