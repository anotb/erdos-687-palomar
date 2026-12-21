-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalRetained
public import H2ANT.PrimeDistribution.PrincipalCharacterMainTerm

@[expose] public section

open Real H2ANT.PrimeDistribution
open scoped Classical

noncomputable section

namespace Jacobsthal.Page

def remainder (speed size : ℝ) := size * exp (-speed * √(log size))

theorem remainder_mono {fast slow size : ℝ} (ordered : slow ≤ fast) (positive : 0 ≤ size) :
    remainder fast size ≤ remainder slow size :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg ordered) (sqrt_nonneg _))) positive

theorem missed_term {speed beta size endpoint : ℝ}
    (positive : 0 < speed) (large : exp 1 ≤ size) (above : 1 ≤ endpoint) (below : endpoint ≤ size)
    (half : 1 / 2 ≤ beta) (miss : beta < 1 - 2 * speed / √(log size)) :
    ‖(exceptionalTerm beta endpoint : ℂ)‖ ≤ 2 * remainder (speed / 2) size := by
  have pos : 0 < size := (exp_pos _).trans_le large
  have betaPos : 0 < beta := by linarith only [half]
  have logs : 1 ≤ log size := (le_log_iff_exp_le pos).mpr large
  have rootPos : 0 < √(log size) := sqrt_pos_of_pos (by linarith only [logs])
  have shifted := mul_lt_mul_of_pos_right miss rootPos
  rw [sub_mul, one_mul, div_mul_cancel₀ _ rootPos.ne'] at shifted
  have expo : log size * beta ≤ log size + -(speed / 2) * √(log size) := by
    have product := mul_le_mul_of_nonneg_right shifted.le rootPos.le
    rw [mul_assoc, ← sq, sq_sqrt (by linarith only [logs]), sub_mul, ← sq,
      sq_sqrt (by linarith only [logs])] at product
    nlinarith only [product, mul_pos positive rootPos]
  have major : endpoint ^ beta ≤ remainder (speed / 2) size := by
    refine (rpow_le_rpow (by linarith only [above]) below betaPos.le).trans ?_
    rw [rpow_def_of_pos pos, remainder]
    refine (exp_le_exp.mpr expo).trans_eq ?_
    rw [exp_add, exp_log pos]
  have atLeast := one_le_rpow above betaPos.le
  have nonnegative : 0 ≤ remainder (speed / 2) size := zero_le_one.trans (atLeast.trans major)
  rw [Complex.norm_real, Real.norm_eq_abs, exceptionalTerm,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr atLeast) betaPos.le), div_le_iff₀ betaPos]
  nlinarith only [major, mul_le_mul_of_nonneg_left half nonnegative]

namespace Family

def secondary (family : Family) (width : ℕ) (endpoint : ℝ) {modulus : ℕ}
    (chi : DirichletCharacter ℂ modulus) : ℂ :=
  if source chi = family.key width then (exceptionalTerm (family.beta width) endpoint : ℂ) else 0

theorem retained_cost (family : Family) {width modulus : ℕ} [NeZero modulus]
    {size endpoint : ℝ} {chi : DirichletCharacter ℂ modulus}
    (large : exp 1 ≤ size) (rangeBound : limitAt width ≤ exp (family.speed * √(log size)))
    (bounded : (modulus : ℝ) ≤ limitAt width) (nonprincipal : chi ≠ 1)
    (above : 1 ≤ endpoint) (below : endpoint ≤ size) :
    ‖family.secondary width endpoint chi -
      rightmostPerronZeroSum chi endpoint (1 - 2 * family.speed / √(log size))
        (exp (family.speed * √(log size)))‖ ≤ 2 * remainder (family.speed / 2) size := by
  rw [family.retained large rangeBound bounded nonprincipal (zero_lt_one.trans_le above), secondary]
  have nonnegative : 0 ≤ 2 * remainder (family.speed / 2) size :=
    mul_nonneg (by norm_num) (mul_nonneg ((exp_pos _).le.trans large) (exp_pos _).le)
  by_cases same : source chi = family.key width
  · simp only [same, ite_true, true_and]
    split
    · rwa [sub_self, norm_zero]
    · rename_i missed
      obtain ⟨_, _, _, _, _, _, half, _⟩ := (family.picked width).of_source same
      rw [sub_zero]
      exact missed_term family.speed_pos large above below half (lt_of_not_ge missed)
  · simpa only [same, false_and, ite_false, sub_self, norm_zero] using nonnegative

theorem nonprincipal_estimate (family : Family) :
    ∃ constant : ℝ, 0 < constant ∧ ∀ {width modulus : ℕ} [NeZero modulus] {size endpoint : ℝ},
      exp 1 ≤ size → limitAt width ≤ exp (family.speed * √(log size)) →
      (modulus : ℝ) ≤ limitAt width → 1 ≤ endpoint → endpoint ≤ size →
      ∀ chi : DirichletCharacter ℂ modulus, chi ≠ 1 →
        ‖psiChar endpoint chi + family.secondary width endpoint chi‖ ≤
          constant * remainder (family.speed / 2) size := by
  obtain ⟨constant, positive, estimate⟩ :=
    nonprincipal_psi_sqrtLog_explicit family.speed_pos family.speed_le
  refine ⟨constant + 2, by positivity, ?_⟩
  intro width modulus inst size endpoint large rangeBound bounded above below chi nonprincipal
  have raw := estimate large (bounded.trans rangeBound) nonprincipal above below
  have cost := family.retained_cost large rangeBound bounded nonprincipal above below
  let kept := rightmostPerronZeroSum chi endpoint (1 - 2 * family.speed / √(log size))
    (exp (family.speed * √(log size)))
  rw [show psiChar endpoint chi + family.secondary width endpoint chi =
    (psiChar endpoint chi + kept) + (family.secondary width endpoint chi - kept) by abel]
  refine (norm_add_le _ _).trans ((add_le_add raw cost).trans ?_)
  rw [add_mul, mul_assoc constant size]
  exact le_rfl

end Family
end Jacobsthal.Page
