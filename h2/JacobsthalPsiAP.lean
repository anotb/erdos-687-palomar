-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalInduced
public import JacobsthalExplicit
public import JacobsthalPsiAverage

@[expose] public section

open Real Finset H2ANT.PrimeDistribution
open scoped Classical

noncomputable section

namespace Jacobsthal.Page.Family

variable (family : Family) {width modulus number : ℕ} [NeZero modulus] {size endpoint : ℝ}

def primary (endpoint : ℝ) {modulus : ℕ} (chi : DirichletCharacter ℂ modulus) : ℂ :=
  if chi = 1 then ((endpoint - 1 : ℝ) : ℂ) else 0

def model (width : ℕ) (endpoint : ℝ) {modulus : ℕ} (chi : DirichletCharacter ℂ modulus) : ℂ :=
  primary endpoint chi - family.secondary width endpoint chi

def mainTerm (width modulus number : ℕ) (endpoint : ℝ) : ℝ :=
  ((endpoint - 1) - family.symbol width modulus number *
    exceptionalTerm (family.beta width) endpoint) / modulus.totient

theorem model_sum (bounded : (modulus : ℝ) ≤ limitAt width) (coprime : Nat.Coprime number modulus)
    (endpoint : ℝ) :
    (modulus.totient : ℂ)⁻¹ * ∑ chi : DirichletCharacter ℂ modulus,
      star (chi number) * family.model width endpoint chi =
      (family.mainTerm width modulus number endpoint : ℂ) := by
  have principal :
      (∑ chi : DirichletCharacter ℂ modulus, star (chi number) * primary endpoint chi) =
        ((endpoint - 1 : ℝ) : ℂ) := by
    unfold primary
    rw [sum_eq_single_of_mem 1 (mem_univ _)]
    · rw [ite_eq_left rfl, MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr coprime),
        star_one, one_mul]
    · intro chi _ nonprincipal
      rw [ite_eq_right nonprincipal, mul_zero]
  have correction :
      (∑ chi : DirichletCharacter ℂ modulus, star (chi number) * family.secondary width endpoint chi) =
        (family.symbol width modulus number : ℂ) * (exceptionalTerm (family.beta width) endpoint : ℂ) := by
    rw [← family.induced_sum width bounded coprime, sum_mul]
    refine sum_congr rfl fun chi _ => ?_
    unfold secondary
    split <;> simp
  simp only [model, mul_sub, sum_sub_distrib]
  rw [← mul_sub, principal, correction, mainTerm, Complex.ofReal_div, Complex.ofReal_natCast,
    div_eq_inv_mul]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul]

theorem range_size (large : exp 1 ≤ size)
    (rangeBound : limitAt width ≤ exp (family.speed * √(log size))) : limitAt width ≤ size := by
  have above : 1 ≤ log size := (le_log_iff_exp_le ((exp_pos _).trans_le large)).mpr large
  have root : √(log size) ≤ log size := by
    rw [sqrt_le_iff]
    exact ⟨zero_le_one.trans above, by nlinarith only [above]⟩
  refine rangeBound.trans ((exp_le_exp.mpr ?_).trans_eq (exp_log ((exp_pos _).trans_le large)))
  exact (mul_le_of_le_one_left (sqrt_nonneg _) (by linarith only [family.speed_le])).trans root

theorem uniform_model :
    ∃ speed constant : ℝ, 0 < speed ∧ 0 < constant ∧
      ∀ {width modulus : ℕ} [NeZero modulus] {size endpoint : ℝ},
      exp 1 ≤ size → limitAt width ≤ exp (family.speed * √(log size)) →
      (modulus : ℝ) ≤ limitAt width → 1 ≤ endpoint → endpoint ≤ size →
      ∀ chi : DirichletCharacter ℂ modulus,
        ‖psiChar endpoint chi - family.model width endpoint chi‖ ≤ constant * remainder speed size := by
  obtain ⟨speed, first, speedPos, firstPos, principal⟩ := principal_psi_sub_linear_uniform_exp
  obtain ⟨second, secondPos, other⟩ := family.nonprincipal_estimate
  refine ⟨min speed (family.speed / 2), max first second,
    lt_min speedPos (half_pos family.speed_pos), firstPos.trans_le (le_max_left _ _), ?_⟩
  intro width modulus inst size endpoint large rangeBound bounded above below chi
  have sizePos := (exp_pos _).trans_le large
  by_cases trivial : chi = 1
  · subst chi
    have two : 2 ≤ size := le_trans (by linarith only [add_one_le_exp 1]) large
    have estimate := principal two (bounded.trans (family.range_size large rangeBound)) above below
    rw [model, secondary, ite_eq_right (family.principal_ne width modulus), sub_zero, primary,
      ite_eq_left rfl]
    rw [mul_assoc] at estimate
    exact estimate.trans (mul_le_mul (le_max_left _ _) (remainder_mono (min_le_left _ _) sizePos.le)
      (mul_nonneg sizePos.le (exp_pos _).le) (firstPos.le.trans (le_max_left _ _)))
  · rw [model, primary, ite_eq_right trivial, zero_sub, sub_neg_eq_add]
    exact (other large rangeBound bounded above below chi trivial).trans
      (mul_le_mul (le_max_right _ _) (remainder_mono (min_le_right _ _) sizePos.le)
        (mul_nonneg sizePos.le (exp_pos _).le) (firstPos.le.trans (le_max_left _ _)))

theorem psi_estimate :
    ∃ speed constant : ℝ, 0 < speed ∧ 0 < constant ∧
      ∀ {width modulus number : ℕ} [NeZero modulus] {size endpoint : ℝ},
      exp 1 ≤ size → limitAt width ≤ exp (family.speed * √(log size)) →
      (modulus : ℝ) ≤ limitAt width → Nat.Coprime number modulus → 1 ≤ endpoint → endpoint ≤ size →
      |psiAP endpoint modulus number - family.mainTerm width modulus number endpoint| ≤
        constant * remainder speed size := by
  obtain ⟨speed, constant, positive, pos, estimate⟩ := family.uniform_model
  refine ⟨speed, constant, positive, pos, ?_⟩
  intro width modulus number inst size endpoint large rangeBound bounded coprime above below
  have error := average_error coprime (family.model width endpoint)
    (estimate large rangeBound bounded above below)
  rw [family.model_sum bounded coprime endpoint, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at error
  exact error

theorem theta_estimate :
    ∃ speed constant : ℝ, 0 < speed ∧ 0 < constant ∧
      ∀ {width modulus number : ℕ} [NeZero modulus] {size endpoint : ℝ},
      exp 1 ≤ size → limitAt width ≤ exp (family.speed * √(log size)) →
      (modulus : ℝ) ≤ limitAt width → Nat.Coprime number modulus → 1 ≤ endpoint → endpoint ≤ size →
      |thetaAP endpoint modulus number - family.mainTerm width modulus number endpoint| ≤
        constant * remainder speed size := by
  obtain ⟨speed, constant, positive, pos, estimate⟩ := family.psi_estimate
  have factor : 0 < (log 4 + 4) * 3 := by positivity
  refine ⟨speed, (log 4 + 4) * 3 * exp (speed ^ 2 / 2) + constant, positive, by positivity, ?_⟩
  intro width modulus number inst size endpoint large rangeBound bounded coprime above below
  refine (abs_sub_le _ (psiAP endpoint modulus number) _).trans ?_
  rw [abs_sub_comm (thetaAP _ _ _), add_mul]
  refine add_le_add ?_ (estimate large rangeBound bounded coprime above below)
  refine (abs_psiAP_sub_thetaAP_le endpoint modulus number).trans ?_
  rw [mul_assoc _ (exp _)]
  apply mul_le_mul_of_nonneg_left _ factor.le
  have smaller := sqrt_le_exp_sqrtLog_error (above.trans below) speed
  rw [mul_assoc] at smaller
  exact (sqrt_le_sqrt below).trans smaller

end Jacobsthal.Page.Family
