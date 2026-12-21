-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPageProfile
public import H2ANT.PrimeDistribution.ArithmeticProgressions

@[expose] public section

open H2ANT.PrimeDistribution
open scoped Classical

namespace Jacobsthal.Page

theorem average_error {modulus number : ℕ} [NeZero modulus] {endpoint error : ℝ}
    (coprime : Nat.Coprime number modulus) (model : DirichletCharacter ℂ modulus → ℂ)
    (bound : ∀ chi : DirichletCharacter ℂ modulus, ‖psiChar endpoint chi - model chi‖ ≤ error) :
    ‖(psiAP endpoint modulus number : ℂ) - (modulus.totient : ℂ)⁻¹ *
      ∑ chi : DirichletCharacter ℂ modulus, star (chi number) * model chi‖ ≤ error := by
  have positive : (0 : ℝ) < modulus.totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos modulus))
  have scale : ‖(modulus.totient : ℂ)⁻¹‖ = (modulus.totient : ℝ)⁻¹ := by
    rw [norm_inv, ← Complex.ofReal_natCast, Complex.norm_of_nonneg (Nat.cast_nonneg _)]
  rw [psiAP_eq_inv_totient_mul_sum_psiChar (NeZero.ne modulus) coprime, ← mul_sub,
    ← Finset.sum_sub_distrib, norm_mul, scale]
  calc
    _ ≤ (modulus.totient : ℝ)⁻¹ * ∑ _chi : DirichletCharacter ℂ modulus, error := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr positive.le)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun chi _ => ?_)
      rw [← mul_sub, norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (chi.norm_le_one (number : ZMod modulus))).trans
        (bound chi)
    _ = error := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, inv_mul_cancel_left₀ positive.ne']

end Jacobsthal.Page
