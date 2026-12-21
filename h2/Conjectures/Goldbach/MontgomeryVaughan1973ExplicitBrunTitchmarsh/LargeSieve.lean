-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Adjusted imports and the strong induction case name.
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.Convergence
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.LiminfLimsup
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.ArithmeticProgressions

@[expose] public section

/- Adapted from the analytic number theory library of lixiang90 at project revision 0851ae8f, AnalyticNumberTheory.SieveMethods.LargeSieve, Apache License 2.0. -/
noncomputable section

open Complex Real Finset MeasureTheory Filter

open scoped Topology Matrix ArithmeticFunction.Moebius Classical InnerProductSpace



open AnalyticNumberTheory.PrimeDistribution

open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.SieveMethods

 

section AdditiveCharacterAndSpacing

 

def e (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * α * Complex.I)

 

@[simp]
theorem e_add_one (α : ℝ) : e (α + 1) = e α := by
  unfold e
  have h : 2 * Real.pi * ((α + 1 : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * (α : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

 

@[simp]
theorem e_add_int (α : ℝ) (k : ℤ) : e (α + k) = e α := by
  unfold e
  have h : 2 * Real.pi * ((α + k : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * (α : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

 

@[simp]
theorem e_zero : e 0 = 1 := by
  simp [e]

 

theorem e_add (α β : ℝ) : e (α + β) = e α * e β := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

 

theorem e_neg (α : ℝ) : e (-α) = star (e α) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

 

@[simp]
theorem norm_e (α : ℝ) : ‖e α‖ = 1 := by
  have h : 2 * Real.pi * (α : ℂ) * Complex.I = (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [e, h, Complex.norm_exp_ofReal_mul_I]

 

@[simp]
theorem e_mul_star_e (α : ℝ) : e α * star (e α) = 1 := by
  rw [← e_neg, ← e_add, add_neg_cancel, e_zero]

 

def distToInt (α : ℝ) : ℝ :=
  |α - round α|

 

theorem distToInt_le_abs_sub (α : ℝ) (k : ℤ) : distToInt α ≤ |α - k| :=
  round_le α k

 

@[simp]
theorem distToInt_add_intCast (α : ℝ) (k : ℤ) : distToInt (α + k) = distToInt α := by
  refine le_antisymm ?_ ?_
  · calc
      distToInt (α + k) ≤ |(α + k) - ((round α + k : ℤ) : ℝ)| :=
        distToInt_le_abs_sub (α + k) (round α + k)
      _ = |α - round α| := by push_cast; ring_nf
      _ = distToInt α := rfl
  · calc
      distToInt α ≤ |α - ((round (α + k) - k : ℤ) : ℝ)| :=
        distToInt_le_abs_sub α (round (α + k) - k)
      _ = |(α + k) - round (α + k)| := by push_cast; ring_nf
      _ = distToInt (α + k) := rfl

 

def trigPoly (a : ℕ → ℂ) (M N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc M (M + N), a n * e (α * n)

end AdditiveCharacterAndSpacing

 

section GallagherSobolev

end GallagherSobolev

 

section DualityPrinciple

 

theorem duality_iff_bilinear_iff_dual {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (c : κ → ι → ℂ) {D : ℝ} (hD : 0 ≤ D) :
    ((∀ a : ι → ℂ, ∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ ^ 2 ≤ D * ∑ n ∈ I, ‖a n‖ ^ 2) ↔
      (∀ (a : ι → ℂ) (b : κ → ℂ),
        ‖∑ r ∈ J, ∑ n ∈ I, a n * star (b r) * c r n‖ ^ 2 ≤
          D * (∑ n ∈ I, ‖a n‖ ^ 2) * (∑ r ∈ J, ‖b r‖ ^ 2))) ∧
    ((∀ (a : ι → ℂ) (b : κ → ℂ),
        ‖∑ r ∈ J, ∑ n ∈ I, a n * star (b r) * c r n‖ ^ 2 ≤
          D * (∑ n ∈ I, ‖a n‖ ^ 2) * (∑ r ∈ J, ‖b r‖ ^ 2)) ↔
      (∀ b : κ → ℂ, ∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2 ≤ D * ∑ r ∈ J, ‖b r‖ ^ 2)) := by
  have h12 :
      (∀ a : ι → ℂ, ∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ ^ 2 ≤ D * ∑ n ∈ I, ‖a n‖ ^ 2) ↔
        (∀ (a : ι → ℂ) (b : κ → ℂ),
          ‖∑ r ∈ J, ∑ n ∈ I, a n * star (b r) * c r n‖ ^ 2 ≤
            D * (∑ n ∈ I, ‖a n‖ ^ 2) * (∑ r ∈ J, ‖b r‖ ^ 2)) := by
    constructor
    · intro hI a b
      have hrewrite : ∑ r ∈ J, ∑ n ∈ I, a n * star (b r) * c r n =
          ∑ r ∈ J, (∑ n ∈ I, a n * c r n) * star (b r) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
      rw [hrewrite]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq J
        (fun r => ‖∑ n ∈ I, a n * c r n‖) (fun r => ‖b r‖)
      have hnorm : ‖∑ r ∈ J, (∑ n ∈ I, a n * c r n) * star (b r)‖ ≤
          ∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ * ‖b r‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [norm_mul, norm_star]
      have hsq : ‖∑ r ∈ J, (∑ n ∈ I, a n * c r n) * star (b r)‖ ^ 2 ≤
          (∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ * ‖b r‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      calc
        ‖∑ r ∈ J, (∑ n ∈ I, a n * c r n) * star (b r)‖ ^ 2
            ≤ (∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ ^ 2) * (∑ r ∈ J, ‖b r‖ ^ 2) := hsq.trans hcs
        _ ≤ (D * ∑ n ∈ I, ‖a n‖ ^ 2) * (∑ r ∈ J, ‖b r‖ ^ 2) := by
            gcongr
            exact hI a
    · intro hII a
      let b : κ → ℂ := fun r => ∑ n ∈ I, a n * c r n
      have hspec := hII a b
      have hrew : ∑ r ∈ J, ∑ n ∈ I, a n * star (b r) * c r n =
          ((∑ r ∈ J, ‖b r‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : ∑ n ∈ I, a n * star (b r) * c r n = b r * star (b r) := by
          dsimp [b]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => ?_
          ring
        rw [h1, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hrew, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hspec
      let S := ∑ r ∈ J, ‖b r‖ ^ 2
      change S ^ 2 ≤ D * (∑ n ∈ I, ‖a n‖ ^ 2) * S at hspec
      have hSnn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rcases eq_or_lt_of_le hSnn with hS0 | hSpos
      · change S ≤ D * ∑ n ∈ I, ‖a n‖ ^ 2
        rw [← hS0]
        exact mul_nonneg hD (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · change S ≤ D * ∑ n ∈ I, ‖a n‖ ^ 2
        nlinarith
  have h23 :
      (∀ (a : ι → ℂ) (b : κ → ℂ),
          ‖∑ r ∈ J, ∑ n ∈ I, a n * star (b r) * c r n‖ ^ 2 ≤
            D * (∑ n ∈ I, ‖a n‖ ^ 2) * (∑ r ∈ J, ‖b r‖ ^ 2)) ↔
        (∀ b : κ → ℂ, ∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2 ≤ D * ∑ r ∈ J, ‖b r‖ ^ 2) := by
    constructor
    · intro hII b
      let a : ι → ℂ := fun n => star (∑ r ∈ J, b r * c r n)
      have hspec := hII a (fun r => star (b r))
      have ha_norm : ∑ n ∈ I, ‖a n‖ ^ 2 = ∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        dsimp [a]
        simp only [Complex.norm_conj]
      have hb_norm : ∑ r ∈ J, ‖star (b r)‖ ^ 2 = ∑ r ∈ J, ‖b r‖ ^ 2 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Complex.star_def, Complex.norm_conj]
      have hrew : ∑ r ∈ J, ∑ n ∈ I, a n * star (star (b r)) * c r n =
          ((∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_comm]
        push_cast
        refine Finset.sum_congr rfl fun n _ => ?_
        have h1 : ∑ r ∈ J, a n * star (star (b r)) * c r n =
            star (∑ r ∈ J, b r * c r n) * (∑ r ∈ J, b r * c r n) := by
          dsimp [a]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Complex.conj_conj]
          ring
        rw [h1, mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      rw [hrew, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        ha_norm, hb_norm] at hspec
      let S := ∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2
      change S ^ 2 ≤ D * S * ∑ r ∈ J, ‖b r‖ ^ 2 at hspec
      have hSnn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rcases eq_or_lt_of_le hSnn with hS0 | hSpos
      · change S ≤ D * ∑ r ∈ J, ‖b r‖ ^ 2
        rw [← hS0]
        exact mul_nonneg hD (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · change S ≤ D * ∑ r ∈ J, ‖b r‖ ^ 2
        nlinarith
    · intro hIII a b
      have hrewrite : ∑ r ∈ J, ∑ n ∈ I, a n * star (b r) * c r n =
          ∑ n ∈ I, a n * (∑ r ∈ J, star (b r) * c r n) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      rw [hrewrite]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq I
        (fun n => ‖a n‖) (fun n => ‖∑ r ∈ J, star (b r) * c r n‖)
      have hnorm : ‖∑ n ∈ I, a n * (∑ r ∈ J, star (b r) * c r n)‖ ≤
          ∑ n ∈ I, ‖a n‖ * ‖∑ r ∈ J, star (b r) * c r n‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [norm_mul]
      have hsq : ‖∑ n ∈ I, a n * (∑ r ∈ J, star (b r) * c r n)‖ ^ 2 ≤
          (∑ n ∈ I, ‖a n‖ * ‖∑ r ∈ J, star (b r) * c r n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hb_star := hIII (fun r => star (b r))
      have hb_norm : ∑ r ∈ J, ‖star (b r)‖ ^ 2 = ∑ r ∈ J, ‖b r‖ ^ 2 :=
        Finset.sum_congr rfl fun r _ => by simp only [Complex.star_def, Complex.norm_conj]
      rw [hb_norm] at hb_star
      calc
        ‖∑ n ∈ I, a n * (∑ r ∈ J, star (b r) * c r n)‖ ^ 2
            ≤ (∑ n ∈ I, ‖a n‖ ^ 2) * (∑ n ∈ I, ‖∑ r ∈ J, star (b r) * c r n‖ ^ 2) := hsq.trans hcs
        _ ≤ (∑ n ∈ I, ‖a n‖ ^ 2) * (D * ∑ r ∈ J, ‖b r‖ ^ 2) := by
            gcongr
        _ = D * (∑ n ∈ I, ‖a n‖ ^ 2) * (∑ r ∈ J, ‖b r‖ ^ 2) := by ring
  exact ⟨h12, h23⟩

 

theorem duality_iff {ι κ : Type*} (I : Finset ι) (J : Finset κ) (c : κ → ι → ℂ)
    {D : ℝ} (hD : 0 ≤ D) :
    (∀ a : ι → ℂ, ∑ r ∈ J, ‖∑ n ∈ I, a n * c r n‖ ^ 2 ≤ D * ∑ n ∈ I, ‖a n‖ ^ 2) ↔
      (∀ b : κ → ℂ, ∑ n ∈ I, ‖∑ r ∈ J, b r * c r n‖ ^ 2 ≤ D * ∑ r ∈ J, ‖b r‖ ^ 2) :=
  (duality_iff_bilinear_iff_dual I J c hD).1.trans (duality_iff_bilinear_iff_dual I J c hD).2

 

end DualityPrinciple

 

section HilbertAndAnalyticLargeSieve

private theorem e_half_sub_neg_half (θ : ℝ) :
    e (θ / 2) - e (-(θ / 2)) = 2 * Complex.I * ((Real.sin (Real.pi * θ) : ℝ) : ℂ) := by
  dsimp [e]
  have h1 : 2 * (Real.pi : ℂ) * ((θ / 2 : ℝ) : ℂ) * Complex.I =
      ((Real.pi * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * ((-(θ / 2) : ℝ) : ℂ) * Complex.I =
      -((Real.pi * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2]
  have hsin : Complex.sin ((Real.pi * θ : ℝ) : ℂ) =
      (Complex.exp (-((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)) * Complex.I / 2 := by
    rw [Complex.sin]
  have hsinR : Complex.sin ((Real.pi * θ : ℝ) : ℂ) = ((Real.sin (Real.pi * θ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sin]
  rw [hsinR] at hsin
  calc
    Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((Real.pi * θ : ℝ) : ℂ) * Complex.I)
        = -(Complex.exp (-((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)) := by ring
    _ = 2 * Complex.I *
          ((Complex.exp (-((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) := by
        calc
          -(Complex.exp (-((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I))
              = (Complex.I * Complex.I) * (Complex.exp (-((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
                  Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)) := by
                rw [Complex.I_mul_I]; ring
          _ = 2 * Complex.I *
                ((Complex.exp (-((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
                    Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) := by ring
    _ = 2 * Complex.I * ((Real.sin (Real.pi * θ) : ℝ) : ℂ) := by rw [← hsin]

private theorem sum_e_Ioc_formula (θ : ℝ) (M N : ℕ) (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    ∑ n ∈ Finset.Ioc M (M + N), e (θ * (n : ℝ)) =
      (e (θ * ((M : ℝ) + (N : ℝ) + 1 / 2)) - e (θ * ((M : ℝ) + 1 / 2))) /
        (2 * Complex.I * ((Real.sin (Real.pi * θ) : ℝ) : ℂ)) := by
  have hden := e_half_sub_neg_half θ
  have hden_nz : e (θ / 2) - e (-(θ / 2)) ≠ 0 := by
    rw [hden]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hsin)
  have hmul_tele :
      (e (θ / 2) - e (-(θ / 2))) * ∑ n ∈ Finset.Ioc M (M + N), e (θ * (n : ℝ)) =
        e (θ * ((M : ℝ) + (N : ℝ) + 1 / 2)) - e (θ * ((M : ℝ) + 1 / 2)) := by
    rw [Finset.mul_sum]
    have hstep : ∀ n : ℕ,
        (e (θ / 2) - e (-(θ / 2))) * e (θ * (n : ℝ)) =
          e (θ * ((n : ℝ) + 1 / 2)) - e (θ * ((n : ℝ) - 1 / 2)) := by
      intro n
      rw [sub_mul, ← e_add, ← e_add,
        show θ / 2 + θ * (n : ℝ) = θ * ((n : ℝ) + 1 / 2) by ring,
        show -(θ / 2) + θ * (n : ℝ) = θ * ((n : ℝ) - 1 / 2) by ring]
    simp_rw [hstep]
    induction N with
    | zero => simp
    | succ K ih =>
      have hIoc : Finset.Ioc M (M + (K + 1)) = insert (M + K + 1) (Finset.Ioc M (M + K)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]
      push_cast; ring_nf
  rw [← hden, eq_div_iff hden_nz, mul_comm, hmul_tele]

 

theorem dual_large_sieve_of_cosecant {κ : Type*} [DecidableEq κ] (J : Finset κ) (α ρ : κ → ℝ)
    (hsin : ∀r∈J,∀s∈J,r≠s → Real.sin (Real.pi*(α r-α s))≠0)
    (hperiod : ∀u : κ→ℂ, ‖∑r∈J,∑s∈J,if r=s then 0 else
      u r*star (u s)/((Real.sin (Real.pi*(α r-α s)):ℝ):ℂ)‖≤∑r∈J,ρ r*‖u r‖^2)
    (b : κ→ℂ) (M N : ℕ) :
    |(∑n∈Finset.Ioc M (M+N),‖∑r∈J,b r*e (α r*(n:ℝ))‖^2)-(N:ℝ)*∑r∈J,‖b r‖^2|≤
      ∑r∈J,ρ r*‖b r‖^2 := by
  let S := Finset.Ioc M (M+N)
  let c : κ→ℕ→ℂ := fun r n => e (α r*(n:ℝ))
  have hnorm_sq : ∀ n : ℕ, ((‖∑ r ∈ J, b r * c r n‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ J, ∑ s ∈ J, b r * star (b s) * e ((α r - α s) * (n : ℝ)) := by
    intro n
    let w := ∑ r ∈ J, b r * c r n
    have hw : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * starRingEnd ℂ w := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hw]
    dsimp [w]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp [c]
    simp only [map_mul, ← Complex.star_def, ← e_neg]
    rw [mul_mul_mul_comm, ← e_add]
    have harg : α r * (n : ℝ) + -(α s * (n : ℝ)) = (α r - α s) * (n : ℝ) := by ring
    rw [harg]
  have hsum_eq :
      ((∑ n ∈ S, ‖∑ r ∈ J, b r * c r n‖ ^ 2 : ℝ) : ℂ) =
        ((N : ℝ) : ℂ) * ((∑ r ∈ J, ‖b r‖ ^ 2 : ℝ) : ℂ) +
          ∑ r ∈ J, ∑ s ∈ J,
            (if r = s then (0 : ℂ) else
              b r * star (b s) * ∑ n ∈ S, e ((α r - α s) * (n : ℝ))) := by
    rw [Complex.ofReal_sum]
    simp_rw [hnorm_sq]
    rw [Finset.sum_comm]
    have hswap :
        (∑ r ∈ J, ∑ n ∈ S, ∑ s ∈ J, b r * star (b s) * e ((α r - α s) * (n : ℝ))) =
        ∑ r ∈ J, ∑ s ∈ J, b r * star (b s) * ∑ n ∈ S, e ((α r - α s) * (n : ℝ)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum]
    rw [hswap]
    have hsplit : ∀ r s : κ,
        b r * star (b s) * (∑ n ∈ S, e ((α r - α s) * (n : ℝ))) =
          (if r = s then ((N : ℂ) * ((‖b r‖ ^ 2 : ℝ) : ℂ)) else 0) +
            (if r = s then 0 else b r * star (b s) * ∑ n ∈ S, e ((α r - α s) * (n : ℝ))) := by
      intro r s
      by_cases hrs : r = s
      · subst hrs
        simp only [↓reduceIte, sub_self, zero_mul, e_zero, Finset.sum_const, S, Nat.card_Ioc,
          Nat.add_sub_cancel_left, nsmul_eq_mul, add_zero]
        have hbb : b r * star (b r) = ((‖b r‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [hbb]
        ring
      · simp [hrs]
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => hsplit r s]
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    have hdiag : (∑ r ∈ J, ∑ s ∈ J, if r = s then (N : ℂ) * ((‖b r‖ ^ 2 : ℝ) : ℂ) else 0) =
        ((N : ℝ) : ℂ) * ((∑ r ∈ J, ‖b r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_natCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hsr; simp [Ne.symm hsr]
      · intro hn; exact absurd hr hn
    exact hdiag
  have hdiag_real :
      ((∑ n ∈ S, ‖∑ r ∈ J, b r * c r n‖ ^ 2 : ℝ) : ℂ) -
          ((N : ℝ) : ℂ) * ((∑ r ∈ J, ‖b r‖ ^ 2 : ℝ) : ℂ) =
        ∑ r ∈ J, ∑ s ∈ J,
          (if r = s then (0 : ℂ) else b r * star (b s) * ∑ n ∈ S, e ((α r - α s) * (n : ℝ))) := by
    rw [hsum_eq]; ring
  let u1 : κ → ℂ := fun r => b r * e (α r * ((M : ℝ) + 1 / 2))
  let u2 : κ → ℂ := fun r => b r * e (α r * ((M : ℝ) + (N : ℝ) + 1 / 2))
  have hu1_norm : ∀ r, ‖u1 r‖ = ‖b r‖ := fun r => by
    dsimp [u1]; rw [norm_mul, norm_e, mul_one]
  have hu2_norm : ∀ r, ‖u2 r‖ = ‖b r‖ := fun r => by
    dsimp [u2]; rw [norm_mul, norm_e, mul_one]
  have hsin_tele : ∀ r s : κ, r ∈ J → s ∈ J → r ≠ s →
      b r * star (b s) * ∑ n ∈ S, e ((α r - α s) * (n : ℝ)) =
        (1 / (2 * Complex.I)) *
          (u2 r * star (u2 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ) -
           u1 r * star (u1 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ)) := by
    intro r s hr hs hrs
    have hsin_nz := hsin r hr s hs hrs
    have hsum_formula : ∑ n ∈ S, e ((α r - α s) * (n : ℝ)) =
        (e ((α r - α s) * ((M : ℝ) + (N : ℝ) + 1 / 2)) - e ((α r - α s) * ((M : ℝ) + 1 / 2))) /
          (2 * Complex.I * ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ)) :=
      sum_e_Ioc_formula (α r - α s) M N hsin_nz
    have hu1_prod : u1 r * star (u1 s) = b r * star (b s) * e ((α r - α s) * ((M : ℝ) + 1 / 2)) := by
      dsimp [u1]
      simp only [map_mul, ← Complex.star_def, ← e_neg]
      rw [mul_mul_mul_comm, ← e_add,
        show α r * ((M : ℝ) + 1 / 2) + -(α s * ((M : ℝ) + 1 / 2)) =
          (α r - α s) * ((M : ℝ) + 1 / 2) by ring]
    have hu2_prod : u2 r * star (u2 s) = b r * star (b s) * e ((α r - α s) * ((M : ℝ) + (N : ℝ) + 1 / 2)) := by
      dsimp [u2]
      simp only [map_mul, ← Complex.star_def, ← e_neg]
      rw [mul_mul_mul_comm, ← e_add,
        show α r * ((M : ℝ) + (N : ℝ) + 1 / 2) + -(α s * ((M : ℝ) + (N : ℝ) + 1 / 2)) =
          (α r - α s) * ((M : ℝ) + (N : ℝ) + 1 / 2) by ring]
    rw [hsum_formula, hu1_prod, hu2_prod]
    have hsinC : ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsin_nz
    field_simp [Complex.I_ne_zero, hsinC]
  have hsplit_u :
      ∑ r ∈ J, ∑ s ∈ J,
        (if r = s then (0 : ℂ) else b r * star (b s) * ∑ n ∈ S, e ((α r - α s) * (n : ℝ))) =
      (1 / (2 * Complex.I)) *
        ((∑ r ∈ J, ∑ s ∈ J,
            if r = s then (0 : ℂ) else
              u2 r * star (u2 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ)) -
         (∑ r ∈ J, ∑ s ∈ J,
            if r = s then (0 : ℂ) else
              u1 r * star (u1 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ))) := by
    have h1 :
        ∑ r ∈ J, ∑ s ∈ J,
          (if r = s then (0 : ℂ) else b r * star (b s) * ∑ n ∈ S, e ((α r - α s) * (n : ℝ))) =
        ∑ r ∈ J, ∑ s ∈ J,
          ((1 / (2 * Complex.I)) *
            ((if r = s then (0 : ℂ) else
                u2 r * star (u2 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ)) -
             (if r = s then (0 : ℂ) else
                u1 r * star (u1 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ)))) := by
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
      by_cases hrs : r = s
      · simp [hrs]
      · simp only [hrs, ↓reduceIte]
        exact hsin_tele r s hr hs hrs
    rw [h1]
    trans (1 / (2 * Complex.I)) * ∑ r ∈ J, ∑ s ∈ J,
      ((if r = s then (0 : ℂ) else
          u2 r * star (u2 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ)) -
       (if r = s then (0 : ℂ) else
          u1 r * star (u1 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ)))
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    · congr 1
      simp_rw [Finset.sum_sub_distrib]
  have hdiff_norm :
      |∑ n ∈ S, ‖∑ r ∈ J, b r * c r n‖ ^ 2 - (N : ℝ) * ∑ r ∈ J, ‖b r‖ ^ 2| ≤
        ∑ r ∈ J, ρ r * ‖b r‖^2 := by
    have hsub_eq := hdiag_real.trans hsplit_u
    have hnorm_lhs :
        |∑ n ∈ S, ‖∑ r ∈ J, b r * c r n‖ ^ 2 - (N : ℝ) * ∑ r ∈ J, ‖b r‖ ^ 2| =
          ‖((∑ n ∈ S, ‖∑ r ∈ J, b r * c r n‖ ^ 2 : ℝ) : ℂ) -
            ((N : ℝ) : ℂ) * ((∑ r ∈ J, ‖b r‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_lhs, hsub_eq, norm_mul]
    have hcoef : ‖(1 : ℂ) / (2 * Complex.I)‖ = 1 / 2 := by
      rw [one_div, norm_inv, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_I, mul_one,
        one_div]
    have hb1 := hperiod u1
    have hb2 := hperiod u2
    simp_rw [hu1_norm] at hb1
    simp_rw [hu2_norm] at hb2
    rw [hcoef]
    have htri := norm_sub_le
      (∑ r ∈ J, ∑ s ∈ J,
        if r = s then (0 : ℂ) else u2 r * star (u2 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ))
      (∑ r ∈ J, ∑ s ∈ J,
        if r = s then (0 : ℂ) else u1 r * star (u1 s) / ((Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ))
    nlinarith
  exact hdiff_norm

 

def fareyPairs (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 Q).biUnion fun q =>
    ((Finset.range q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a))

 

def fareyFraction (p : ℕ × ℕ) : ℝ := (p.2 : ℝ) / (p.1 : ℝ)

 

theorem farey_pair_spacing {Q : ℕ} {p1 p2 : ℕ×ℕ} (hp1 : p1∈fareyPairs Q)
    (hp2 : p2∈fareyPairs Q) (hne : p1≠p2) :
    ((p1.1:ℝ)*(p2.1:ℝ))⁻¹ ≤ distToInt (fareyFraction p1-fareyFraction p2) := by
  rw [fareyPairs, Finset.mem_biUnion] at hp1 hp2
  rcases hp1 with ⟨q1, hq1_mem, hp1'⟩
  rcases hp2 with ⟨q2, hq2_mem, hp2'⟩
  rw [Finset.mem_image] at hp1' hp2'
  rcases hp1' with ⟨a1, ha1_mem, rfl⟩
  rcases hp2' with ⟨a2, ha2_mem, rfl⟩
  rw [Finset.mem_Icc] at hq1_mem hq2_mem
  rw [Finset.mem_filter, Finset.mem_range] at ha1_mem ha2_mem
  let m : ℤ := round (fareyFraction (q1, a1) - fareyFraction (q2, a2))
  let num : ℤ := (a1 : ℤ) * (q2 : ℤ) - (a2 : ℤ) * (q1 : ℤ) - m * (q1 : ℤ) * (q2 : ℤ)
  have hnum_ne : num ≠ 0 := by
    intro h0
    have hq1_dvd : (q1 : ℤ) ∣ (a1 : ℤ) * (q2 : ℤ) :=
      ⟨(a2 : ℤ) + m * (q2 : ℤ), by dsimp [num] at h0; linarith⟩
    have hq2_dvd : (q2 : ℤ) ∣ (a2 : ℤ) * (q1 : ℤ) :=
      ⟨(a1 : ℤ) - m * (q1 : ℤ), by dsimp [num] at h0; linarith⟩
    have hc1 : IsCoprime (q1 : ℤ) (a1 : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr ha1_mem.2.symm
    have hc2 : IsCoprime (q2 : ℤ) (a2 : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr ha2_mem.2.symm
    have hd1Z : (q1 : ℤ) ∣ (q2 : ℤ) := hc1.dvd_of_dvd_mul_left hq1_dvd
    have hd2Z : (q2 : ℤ) ∣ (q1 : ℤ) := hc2.dvd_of_dvd_mul_left hq2_dvd
    have hd1 : q1 ∣ q2 := Int.natCast_dvd_natCast.mp hd1Z
    have hd2 : q2 ∣ q1 := Int.natCast_dvd_natCast.mp hd2Z
    have hq_eq : q1 = q2 := Nat.dvd_antisymm hd1 hd2
    subst hq_eq
    have hm_eq : (a1 : ℤ) - (a2 : ℤ) = m * (q1 : ℤ) := by
      have hq1_ne : (q1 : ℤ) ≠ 0 := by omega
      have hmul : ((a1 : ℤ) - (a2 : ℤ) - m * (q1 : ℤ)) * (q1 : ℤ) = 0 := by
        dsimp [num] at h0; linarith
      rcases mul_eq_zero.mp hmul with h | h
      · linarith
      · exact absurd h hq1_ne
    have hm0 : m = 0 := by
      have hq1_Z : (0 : ℤ) < q1 := by exact_mod_cast hq1_mem.1
      have ha1 : (a1 : ℤ) < (q1 : ℤ) := by exact_mod_cast ha1_mem.1
      have ha2 : (a2 : ℤ) < (q1 : ℤ) := by exact_mod_cast ha2_mem.1
      by_contra hm_ne
      rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
      · have : m ≤ -1 := by omega
        have : m * (q1 : ℤ) ≤ -(q1 : ℤ) := by nlinarith
        omega
      · have : 1 ≤ m := by omega
        have : (q1 : ℤ) ≤ m * (q1 : ℤ) := by nlinarith
        omega
    rw [hm0, zero_mul] at hm_eq
    have ha_eq : a1 = a2 := by omega
    exact hne (by simp [ha_eq])
  have hnum_ge1 : (1 : ℝ) ≤ |(num : ℝ)| := by
    have hnat : 1 ≤ num.natAbs := by omega
    have hreal : (1 : ℝ) ≤ (num.natAbs : ℝ) := by exact_mod_cast hnat
    simpa [Int.cast_abs] using hreal
  have hq1_pos : (0 : ℝ) < q1 := by exact_mod_cast hq1_mem.1
  have hq2_pos : (0 : ℝ) < q2 := by exact_mod_cast hq2_mem.1
  have hden_pos : (0 : ℝ) < (q1 : ℝ) * (q2 : ℝ) := mul_pos hq1_pos hq2_pos
  have hdiff_eq : fareyFraction (q1, a1) - fareyFraction (q2, a2) - (m : ℝ) =
      (num : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) := by
    dsimp [fareyFraction, num]
    push_cast
    field_simp [hq1_pos.ne', hq2_pos.ne']
  change ((q1:ℝ)*(q2:ℝ))⁻¹ ≤ |fareyFraction (q1,a1)-fareyFraction (q2,a2)-(m:ℝ)|
  rw [hdiff_eq,abs_div,abs_of_pos hden_pos,←one_div]
  exact div_le_div_of_nonneg_right hnum_ge1 hden_pos.le

 

theorem farey_denominator_mem {Q : ℕ} {p : ℕ×ℕ} (hp : p∈fareyPairs Q) : p.1∈Finset.Icc 1 Q := by
  obtain ⟨q,hq,h⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
  exact hq

 

def residueSum (a : ℕ → ℂ) (M N q h : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Ioc M (M + N)).filter (fun n => n ≡ h [MOD q]), a n

private theorem parseval_mod_prime (p : ℕ) (hp_pos : 0 < p) (b : ℕ → ℂ) :
    ((p : ℝ) * ∑ h ∈ Finset.range p, ‖b h‖ ^ 2 : ℝ) =
      ∑ r ∈ Finset.range p, ‖∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ))‖ ^ 2 := by
  have hc :
      ((p : ℂ) * ∑ h ∈ Finset.range p, ((‖b h‖ ^ 2 : ℝ) : ℂ)) =
        ∑ r ∈ Finset.range p,
          ((‖∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ))‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ r : ℕ,
        ((‖∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ))‖ ^ 2 : ℝ) : ℂ) =
          ∑ h1 ∈ Finset.range p, ∑ h2 ∈ Finset.range p,
            b h1 * star (b h2) * e ((r : ℝ) * ((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ)) := by
      intro r
      let w := ∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ))
      have hw : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * starRingEnd ℂ w := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hw]
      dsimp [w]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h2 _ => ?_
      simp only [map_mul, ← Complex.star_def, ← e_neg]
      rw [mul_mul_mul_comm, ← e_add]
      have harg : (r : ℝ) * (h1 : ℝ) / (p : ℝ) + -((r : ℝ) * (h2 : ℝ) / (p : ℝ)) =
          (r : ℝ) * ((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ) := by push_cast; ring
      rw [harg]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap :
        (∑ h1 ∈ Finset.range p, ∑ r ∈ Finset.range p, ∑ h2 ∈ Finset.range p,
          b h1 * star (b h2) * e ((r : ℝ) * ((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ))) =
        ∑ h1 ∈ Finset.range p, ∑ h2 ∈ Finset.range p,
          b h1 * star (b h2) * ∑ r ∈ Finset.range p, e ((r : ℝ) * ((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ)) := by
      refine Finset.sum_congr rfl fun h1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h2 _ => by rw [← Finset.mul_sum]
    rw [hswap]
    have hgeo : ∀ h1 h2 : ℕ, h1 ∈ Finset.range p → h2 ∈ Finset.range p →
        ∑ r ∈ Finset.range p, e ((r : ℝ) * ((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ)) =
          if h1 = h2 then (p : ℂ) else 0 := by
      intro h1 h2 hh1 hh2
      rw [Finset.mem_range] at hh1 hh2
      by_cases heq : h1 = h2
      · subst heq
        simp [e_zero]
      · simp only [heq, ↓reduceIte]
        let z := e (((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ))
        have hz_pow : ∀ r : ℕ, e ((r : ℝ) * ((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ)) = z ^ r := by
          intro r
          dsimp [z, e]
          rw [← Complex.exp_nat_mul]
          congr 1
          push_cast
          ring
        have hzp : z ^ p = 1 := by
          rw [← hz_pow p]
          have harg : (p : ℝ) * (((h1 : ℤ) : ℝ) - ((h2 : ℤ) : ℝ)) / (p : ℝ) =
              0 + (((h1 : ℤ) - (h2 : ℤ) : ℤ) : ℝ) := by
            have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
            push_cast
            field_simp [hpR]
            ring
          rw [harg, e_add_int, e_zero]
        have hz_ne : z ≠ 1 := by
          intro h1z
          dsimp [z, e] at h1z
          rw [Complex.exp_eq_one_iff] at h1z
          obtain ⟨k, hk⟩ := h1z
          have hden : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
          have hdiv : ((((h1 : ℤ) - (h2 : ℤ) : ℤ) : ℝ) / (p : ℝ) : ℂ) = (k : ℂ) := by
            have hmul : (((((h1 : ℤ) - (h2 : ℤ) : ℤ) : ℝ) / (p : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) =
                (k : ℂ) * (2 * Real.pi * Complex.I) := by
              push_cast at hk ⊢; linear_combination hk
            exact mul_right_cancel₀ hden hmul
          have hre' := congrArg Complex.re hdiv
          simp only [← Complex.ofReal_intCast, ← Complex.ofReal_div, Complex.ofReal_re] at hre'
          have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
          have hZ : (h1 : ℤ) - (h2 : ℤ) = k * (p : ℤ) := by
            have hmulR : (((h1 : ℤ) - (h2 : ℤ) : ℤ) : ℝ) = ((k * (p : ℤ) : ℤ) : ℝ) := by
              field_simp [hpR] at hre'
              push_cast at hre' ⊢
              linarith [hre']
            exact_mod_cast hmulR
          have h1Z : (h1 : ℤ) < (p : ℤ) := by exact_mod_cast hh1
          have h2Z : (h2 : ℤ) < (p : ℤ) := by exact_mod_cast hh2
          have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
          rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
          · have : k ≤ -1 := by omega
            have : k * (p : ℤ) ≤ -(p : ℤ) := by nlinarith
            omega
          · simp at hZ; omega
          · have : 1 ≤ k := by omega
            have : (p : ℤ) ≤ k * (p : ℤ) := by nlinarith
            omega
        simp_rw [hz_pow]
        have hsum_gp := geom_sum_mul z p
        rw [hzp, sub_self, mul_eq_zero] at hsum_gp
        exact hsum_gp.resolve_right (sub_ne_zero.mpr hz_ne)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h1 hh1 => ?_
    rw [Finset.sum_eq_single h1]
    · rw [hgeo h1 h1 hh1 hh1]
      simp only [ite_true]
      have hbb : b h1 * star (b h1) = ((‖b h1‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hbb]
      ring
    · intro h2 hh2 hne
      rw [hgeo h1 h2 hh1 hh2]
      simp [hne.symm]
    · intro hnot
      exact absurd hh1 hnot
  exact_mod_cast hc

private theorem sum_e_div_prime_eq_zero {p r : ℕ} (hp_pos : 0 < p) (hr_pos : 0 < r) (hr_lt : r < p) :
    ∑ h ∈ Finset.range p, e ((r : ℝ) * (h : ℝ) / (p : ℝ)) = 0 := by
  let z := e ((r : ℝ) / (p : ℝ))
  have hz_pow : ∀ h : ℕ, e ((r : ℝ) * (h : ℝ) / (p : ℝ)) = z ^ h := fun h => by
    dsimp [z, e]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hzp : z ^ p = 1 := by
    rw [← hz_pow p]
    have harg : (r : ℝ) * (p : ℝ) / (p : ℝ) = 0 + ((r : ℤ) : ℝ) := by
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      push_cast; field_simp [hpR]; ring
    rw [harg, e_add_int, e_zero]
  have hz_ne : z ≠ 1 := by
    intro h1z
    dsimp [z, e] at h1z
    rw [Complex.exp_eq_one_iff] at h1z
    obtain ⟨k, hk⟩ := h1z
    have hden : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hdiv : ((r : ℝ) / (p : ℝ) : ℂ) = (k : ℂ) := by
      have hmul : (((r : ℝ) / (p : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast at hk ⊢; linear_combination hk
      exact mul_right_cancel₀ hden hmul
    have hre := congrArg Complex.re hdiv
    simp only [← Complex.ofReal_intCast, ← Complex.ofReal_div, Complex.ofReal_re] at hre
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    have hrZ : (r : ℤ) = k * (p : ℤ) := by
      have hmulR : ((r : ℤ) : ℝ) = ((k * (p : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp [hpR] at hre; linarith [hre]
      exact_mod_cast hmulR
    have hr_posZ : (0 : ℤ) < r := by exact_mod_cast hr_pos
    have hr_ltZ : (r : ℤ) < p := by exact_mod_cast hr_lt
    have hpZ : (0 : ℤ) < p := by exact_mod_cast hp_pos
    rcases le_or_gt k 0 with hk0 | hk1
    · have : k * (p : ℤ) ≤ 0 := by nlinarith
      omega
    · have : (p : ℤ) ≤ k * (p : ℤ) := by nlinarith
      omega
  simp_rw [hz_pow]
  have hsum_gp := geom_sum_mul z p
  rw [hzp, sub_self, mul_eq_zero] at hsum_gp
  exact hsum_gp.resolve_right (sub_ne_zero.mpr hz_ne)

 

end HilbertAndAnalyticLargeSieve

section ArithmeticLargeSieve

private theorem sum_residueSum_range (a : ℕ → ℂ) (M N q : ℕ) (hq_pos : 0 < q) :
    ∑ h ∈ Finset.range q, residueSum a M N q h = ∑ n ∈ Finset.Ioc M (M + N), a n := by
  simp_rw [residueSum]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨_, _, hn, _⟩; exact hn
    · intro hn
      exact ⟨n % q, Nat.mod_lt n hq_pos, hn, (Nat.mod_modEq n q).symm⟩
  · intro h1 hh1 h2 hh2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    have hm1 : n % q = h1 := (Nat.mod_eq_of_lt (Finset.mem_range.mp hh1)) ▸ hn1.2
    have hm2 : n % q = h2 := (Nat.mod_eq_of_lt (Finset.mem_range.mp hh2)) ▸ hn2.2
    exact hne (hm1.symm.trans hm2)

private theorem trigPoly_prime_sum_eq_parseval (a : ℕ → ℂ) (M N p : ℕ) (hp : p.Prime) :
    (p : ℝ) * ∑ h ∈ Finset.range p,
        ‖residueSum a M N p h - (∑ n ∈ Finset.Ioc M (M + N), a n) / (p : ℂ)‖ ^ 2 =
      ∑ r ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
        ‖trigPoly a M N ((r : ℝ) / (p : ℝ))‖ ^ 2 := by
  have hp_pos : 0 < p := hp.pos
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  let Z : ℂ := ∑ n ∈ Finset.Ioc M (M + N), a n
  have hparseval := parseval_mod_prime p hp_pos (fun h => residueSum a M N p h - Z / (p : ℂ))
  have hsum_Z : ∑ h ∈ Finset.range p, residueSum a M N p h = Z :=
    sum_residueSum_range a M N p hp_pos
  have hsplit : Finset.range p = insert 0 ((Finset.range p).filter (fun r => Nat.Coprime r p)) := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hr
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · left; rfl
      · right
        refine ⟨hr, (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hrpos hr)).symm⟩
    · rintro (rfl | ⟨hr, _⟩)
      · exact hp_pos
      · exact hr
  have hzero_not : (0 : ℕ) ∉ (Finset.range p).filter (fun r => Nat.Coprime r p) := by
    simp only [Finset.mem_filter, Finset.mem_range, Nat.coprime_zero_left]
    intro h
    exact hp.ne_one h.2
  have h0 :
      ∑ h ∈ Finset.range p, (residueSum a M N p h - Z / (p : ℂ)) *
          e (((0 : ℕ) : ℝ) * (h : ℝ) / (p : ℝ)) = 0 := by
    have he0 : ∀ h : ℕ, e (((0 : ℕ) : ℝ) * (h : ℝ) / (p : ℝ)) = 1 := fun h => by
      simp [e_zero]
    simp_rw [he0, mul_one, Finset.sum_sub_distrib, hsum_Z, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_div_cancel₀ _ hpC, sub_self]
  have hr_id : ∀ r ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
      ∑ h ∈ Finset.range p, (residueSum a M N p h - Z / (p : ℂ)) *
          e ((r : ℝ) * (h : ℝ) / (p : ℝ)) =
        trigPoly a M N ((r : ℝ) / (p : ℝ)) := by
    intro r hr
    have hr' := Finset.mem_filter.mp hr
    have hr_lt : r < p := Finset.mem_range.mp hr'.1
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 => by
      subst hr0
      exact hp.ne_one (by simpa using hr'.2 : p = 1)
    have hshift :
        ∑ h ∈ Finset.range p, (Z / (p : ℂ)) * e ((r : ℝ) * (h : ℝ) / (p : ℝ)) = 0 := by
      rw [← Finset.mul_sum, sum_e_div_prime_eq_zero hp_pos hr_pos hr_lt, mul_zero]
    simp_rw [sub_mul, Finset.sum_sub_distrib, hshift, sub_zero]
    dsimp [trigPoly, residueSum]
    have hin : ∀ h ∈ Finset.range p,
        (∑ n ∈ (Finset.Ioc M (M + N)).filter (fun n => n ≡ h [MOD p]), a n) *
          e ((r : ℝ) * (h : ℝ) / (p : ℝ)) =
        ∑ n ∈ (Finset.Ioc M (M + N)).filter (fun n => n ≡ h [MOD p]),
          a n * e ((r : ℝ) / (p : ℝ) * (n : ℝ)) := by
      intro h hh
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hmod := (Finset.mem_filter.mp hn).2
      have hnp : n % p = h := (Nat.mod_eq_of_lt (Finset.mem_range.mp hh)) ▸ hmod
      let k := n / p
      have hn_eq : n = p * k + h := by
        change n = p * (n / p) + h
        rw [← hnp, Nat.div_add_mod]
      have harg : (r : ℝ) / (p : ℝ) * (n : ℝ) =
          (r : ℝ) * (h : ℝ) / (p : ℝ) + (((r * k : ℕ) : ℤ) : ℝ) := by
        conv_lhs => rw [hn_eq]
        rw [Nat.cast_add, Nat.cast_mul, Int.cast_natCast, Nat.cast_mul]
        have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
        field_simp [hpR]
        ring
      rw [harg, e_add_int]
    rw [Finset.sum_congr rfl hin, ← Finset.sum_biUnion]
    · congr 1
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨_, _, hn, _⟩; exact hn
      · intro hn
        exact ⟨n % p, Nat.mod_lt n hp_pos, hn, (Nat.mod_modEq n p).symm⟩
    · intro h1 hh1 h2 hh2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro n hn1 hn2
      rw [Finset.mem_filter] at hn1 hn2
      have hm1 : n % p = h1 := (Nat.mod_eq_of_lt (Finset.mem_range.mp hh1)) ▸ hn1.2
      have hm2 : n % p = h2 := (Nat.mod_eq_of_lt (Finset.mem_range.mp hh2)) ▸ hn2.2
      exact hne (hm1.symm.trans hm2)
  have hlhs :
      ∑ r ∈ Finset.range p,
          ‖∑ h ∈ Finset.range p,
            (residueSum a M N p h - Z / (p : ℂ)) * e ((r : ℝ) * (h : ℝ) / (p : ℝ))‖ ^ 2 =
        ∑ r ∈ insert 0 ((Finset.range p).filter (fun r => Nat.Coprime r p)),
          ‖∑ h ∈ Finset.range p,
            (residueSum a M N p h - Z / (p : ℂ)) * e ((r : ℝ) * (h : ℝ) / (p : ℝ))‖ ^ 2 :=
    Finset.sum_congr hsplit fun _ _ => rfl
  rw [hparseval, hlhs, Finset.sum_insert hzero_not, h0, norm_zero, sq, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [hr_id r hr]

private theorem prime_step_sieve_inequality (a : ℕ → ℂ) (M N p : ℕ) (hp : p.Prime)
    (Ωp : Finset ℕ) (hΩ : Ωp ⊆ Finset.range p) (hω : Ωp.card < p)
    (ha : ∀ n ∈ Finset.Ioc M (M + N), n % p ∈ Ωp → a n = 0) :
    ((Ωp.card : ℝ) / ((p : ℝ) - (Ωp.card : ℝ))) *
        ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 ≤
      ∑ r ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
        ‖trigPoly a M N ((r : ℝ) / (p : ℝ))‖ ^ 2 := by
  by_cases hω0 : Ωp.card = 0
  · rw [hω0]
    simp only [Nat.cast_zero, zero_div, zero_mul]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp_pos : 0 < p := hp.pos
  have hpR_pos : (0 : ℝ) < p := by exact_mod_cast hp_pos
  have hpR_ne : (p : ℝ) ≠ 0 := hpR_pos.ne'
  have hpC_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  let Z : ℂ := ∑ n ∈ Finset.Ioc M (M + N), a n
  let U : Finset ℕ := (Finset.range p) \ Ωp
  have hpart_disj : Disjoint U Ωp := disjoint_sdiff_self_left
  have hpart_union : U ∪ Ωp = Finset.range p := Finset.sdiff_union_of_subset hΩ
  have hU_card : U.card + Ωp.card = p := by
    rw [← Finset.card_union_of_disjoint hpart_disj, hpart_union, Finset.card_range]
  have hU_pos : 0 < U.card := by omega
  have hU_R : (U.card : ℝ) = (p : ℝ) - (Ωp.card : ℝ) := by
    have : (U.card : ℝ) + (Ωp.card : ℝ) = p := by exact_mod_cast hU_card
    linarith
  have hU_posR : (0 : ℝ) < (p : ℝ) - (Ωp.card : ℝ) := by rw [← hU_R]; exact_mod_cast hU_pos
  have hΩ_res_zero : ∀ h ∈ Ωp, residueSum a M N p h = 0 := by
    intro h hh
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn' := Finset.mem_filter.mp hn
    have hlt : h < p := Finset.mem_range.mp (hΩ hh)
    have hmod : n % p = h := (Nat.mod_eq_of_lt hlt) ▸ hn'.2
    rw [← hmod] at hh
    exact ha n hn'.1 hh
  have hsum_U : ∑ h ∈ U, residueSum a M N p h = Z := by
    have htot := sum_residueSum_range a M N p hp_pos
    rw [← hpart_union, Finset.sum_union hpart_disj] at htot
    have hzero : ∑ h ∈ Ωp, residueSum a M N p h = 0 := Finset.sum_eq_zero hΩ_res_zero
    rw [hzero, add_zero] at htot
    exact htot
  let b : ℕ → ℂ := fun h => residueSum a M N p h - Z / (p : ℂ)
  have hsum_Ω_val : ∑ h ∈ Ωp, ‖b h‖ ^ 2 = (Ωp.card : ℝ) * (‖Z‖ ^ 2 / (p : ℝ) ^ 2) := by
    have hterm : ∀ h ∈ Ωp, ‖b h‖ ^ 2 = ‖Z‖ ^ 2 / (p : ℝ) ^ 2 := by
      intro h hh
      dsimp [b]
      rw [hΩ_res_zero h hh, zero_sub, norm_neg, norm_div, Complex.norm_natCast, div_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hsum_U_val : ∑ h ∈ U, b h = ((Ωp.card : ℂ) / (p : ℂ)) * Z := by
    dsimp [b]
    rw [Finset.sum_sub_distrib, hsum_U, Finset.sum_const, nsmul_eq_mul]
    have hUC : (U.card : ℂ) = (p : ℂ) - (Ωp.card : ℂ) := by
      have : (U.card : ℂ) + (Ωp.card : ℂ) = p := by exact_mod_cast hU_card
      linear_combination this
    rw [hUC]
    field_simp [hpC_ne]
    ring
  have hCS : ((Ωp.card : ℝ) / (p : ℝ)) ^ 2 * ‖Z‖ ^ 2 ≤ (U.card : ℝ) * ∑ h ∈ U, ‖b h‖ ^ 2 := by
    have hnorm_sum_sq : ‖∑ h ∈ U, b h‖ ^ 2 = ((Ωp.card : ℝ) / (p : ℝ)) ^ 2 * ‖Z‖ ^ 2 := by
      rw [hsum_U_val, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, mul_pow]
    have htri : ‖∑ h ∈ U, b h‖ ≤ ∑ h ∈ U, ‖b h‖ := norm_sum_le _ _
    have htri_sq : ‖∑ h ∈ U, b h‖ ^ 2 ≤ (∑ h ∈ U, ‖b h‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq := sq_sum_le_card_mul_sum_sq (s := U) (f := fun h => ‖b h‖)
    rw [← hnorm_sum_sq]
    exact htri_sq.trans hsq
  have hsum_U_ge :
      (((Ωp.card : ℝ) / (p : ℝ)) ^ 2 * ‖Z‖ ^ 2) / ((p : ℝ) - (Ωp.card : ℝ)) ≤ ∑ h ∈ U, ‖b h‖ ^ 2 := by
    rw [div_le_iff₀ hU_posR, ← hU_R, mul_comm _ (U.card : ℝ)]
    exact hCS
  have hsum_split : ∑ h ∈ Finset.range p, ‖b h‖ ^ 2 = (∑ h ∈ U, ‖b h‖ ^ 2) + (∑ h ∈ Ωp, ‖b h‖ ^ 2) := by
    rw [← hpart_union, Finset.sum_union hpart_disj]
  have halg :
      (p : ℝ) * ((((Ωp.card : ℝ) / (p : ℝ)) ^ 2 * ‖Z‖ ^ 2) / ((p : ℝ) - (Ωp.card : ℝ)) +
          (Ωp.card : ℝ) * (‖Z‖ ^ 2 / (p : ℝ) ^ 2)) =
        ((Ωp.card : ℝ) / ((p : ℝ) - (Ωp.card : ℝ))) * ‖Z‖ ^ 2 := by
    have hsub_ne : ((p : ℝ) - (Ωp.card : ℝ)) ≠ 0 := hU_posR.ne'
    field_simp [hpR_ne, hsub_ne]
    ring
  calc
    ((Ωp.card : ℝ) / ((p : ℝ) - (Ωp.card : ℝ))) * ‖Z‖ ^ 2
        = (p : ℝ) * ((((Ωp.card : ℝ) / (p : ℝ)) ^ 2 * ‖Z‖ ^ 2) / ((p : ℝ) - (Ωp.card : ℝ)) +
            (Ωp.card : ℝ) * (‖Z‖ ^ 2 / (p : ℝ) ^ 2)) := halg.symm
    _ ≤ (p : ℝ) * ((∑ h ∈ U, ‖b h‖ ^ 2) + (∑ h ∈ Ωp, ‖b h‖ ^ 2)) := by
          gcongr
          rw [← hsum_Ω_val]
    _ = (p : ℝ) * ∑ h ∈ Finset.range p, ‖b h‖ ^ 2 := by rw [← hsum_split]
    _ = ∑ r ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
          ‖trigPoly a M N ((r : ℝ) / (p : ℝ))‖ ^ 2 := trigPoly_prime_sum_eq_parseval a M N p hp

private theorem mod_coprime_of_coprime {k q : ℕ} (_hq : 0 < q) (hk : Nat.Coprime k q) :
    Nat.Coprime (k % q) q := by
  rw [Nat.coprime_iff_gcd_eq_one] at hk ⊢
  refine Nat.eq_one_of_dvd_one ?_
  rw [← hk]
  refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (k % q) q)
  have h1 : (k % q).gcd q ∣ q * (k / q) :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_right (k % q) q) (k / q)
  have h2 : (k % q).gcd q ∣ k % q := Nat.gcd_dvd_left (k % q) q
  have h3 : (k % q).gcd q ∣ q * (k / q) + k % q := Nat.dvd_add h1 h2
  rwa [Nat.div_add_mod k q] at h3

private theorem coprime_crt_mem_and_inj {m p : ℕ} (hm_pos : 0 < m) (hp_pos : 0 < p)
    (hm_cop : Nat.Coprime m p) :
    (∀ r ∈ (Finset.range m).filter (fun r => Nat.Coprime r m),
      ∀ c ∈ (Finset.range p).filter (fun c => Nat.Coprime c p),
        ((r * p + c * m) % (m * p)) ∈
          (Finset.range (m * p)).filter (fun x => Nat.Coprime x (m * p))) ∧
    Set.InjOn (fun x : ℕ × ℕ => (x.1 * p + x.2 * m) % (m * p))
      (((Finset.range m).filter (fun r => Nat.Coprime r m)) ×ˢ
        ((Finset.range p).filter (fun c => Nat.Coprime c p)) : Set (ℕ × ℕ)) := by
  have hmp_pos : 0 < m * p := Nat.mul_pos hm_pos hp_pos
  constructor
  · intro r hr c hc
    have hr' := Finset.mem_filter.mp hr
    have hc' := Finset.mem_filter.mp hc
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hmp_pos, mod_coprime_of_coprime hmp_pos ?_⟩
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.coprime_comm]
      have h1 : Nat.Coprime m (r * p) := Nat.Coprime.mul_right hr'.2.symm hm_cop
      exact (Nat.coprime_add_mul_right_right m (r * p) c).mpr h1
    · rw [Nat.coprime_comm]
      have h1 : Nat.Coprime p (c * m) := Nat.Coprime.mul_right hc'.2.symm hm_cop.symm
      have h2 : Nat.Coprime p (c * m + r * p) :=
        (Nat.coprime_add_mul_right_right p (c * m) r).mpr h1
      simpa [add_comm] using h2
  · rintro ⟨r1, c1⟩ h1 ⟨r2, c2⟩ h2 heq
    simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at h1 h2
    have hmod : (r1 * p + c1 * m) ≡ (r2 * p + c2 * m) [MOD m * p] := heq
    have hmod_m : (r1 * p + c1 * m) ≡ (r2 * p + c2 * m) [MOD m] :=
      hmod.of_dvd (dvd_mul_right m p)
    have hmod_m' : r1 * p ≡ r2 * p [MOD m] := by
      have hcm1 : r1 * p + c1 * m ≡ r1 * p + 0 [MOD m] :=
        Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left m c1))
      have hcm2 : r2 * p + c2 * m ≡ r2 * p + 0 [MOD m] :=
        Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left m c2))
      exact hcm1.symm.trans (hmod_m.trans hcm2)
    have hr_mod : r1 ≡ r2 [MOD m] :=
      Nat.ModEq.cancel_right_of_coprime hm_cop hmod_m'
    have hr_eq : r1 = r2 := by
      change r1 % m = r2 % m at hr_mod
      rwa [Nat.mod_eq_of_lt h1.1.1, Nat.mod_eq_of_lt h2.1.1] at hr_mod
    have hmod_p : (r1 * p + c1 * m) ≡ (r2 * p + c2 * m) [MOD p] :=
      hmod.of_dvd (dvd_mul_left p m)
    have hmod_p' : c1 * m ≡ c2 * m [MOD p] := by
      have hrp1 : r1 * p + c1 * m ≡ 0 + c1 * m [MOD p] :=
        Nat.ModEq.add_right _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left p r1))
      have hrp2 : r2 * p + c2 * m ≡ 0 + c2 * m [MOD p] :=
        Nat.ModEq.add_right _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left p r2))
      simpa only [zero_add] using hrp1.symm.trans (hmod_p.trans hrp2)
    have hc_mod : c1 ≡ c2 [MOD p] :=
      Nat.ModEq.cancel_right_of_coprime hm_cop.symm hmod_p'
    have hc_eq : c1 = c2 := by
      change c1 % p = c2 % p at hc_mod
      rwa [Nat.mod_eq_of_lt h1.2.1, Nat.mod_eq_of_lt h2.2.1] at hc_mod
    exact Prod.ext hr_eq hc_eq

private theorem crt_shift_real {m p r c n k rem : ℝ} (hm : m ≠ 0) (hp : p ≠ 0)
    (h : r * p + c * m = m * p * k + rem) :
    c / p * n + r / m * n = rem / (m * p) * n + k * n := by
  have hmp : m * p ≠ 0 := mul_ne_zero hm hp
  apply mul_right_cancel₀ hmp
  calc
    (c / p * n + r / m * n) * (m * p)
        = (c / p * p) * n * m + (r / m * m) * n * p := by ring
    _ = (r * p + c * m) * n := by rw [div_mul_cancel₀ _ hp, div_mul_cancel₀ _ hm]; ring
    _ = (m * p * k + rem) * n := by rw [h]
    _ = (rem / (m * p) * (m * p)) * n + k * n * (m * p) := by
          rw [div_mul_cancel₀ _ hmp]; ring
    _ = (rem / (m * p) * n + k * n) * (m * p) := by ring

private theorem e_crt_shift (m p r c n : ℕ) (hm_pos : 0 < m) (hp_pos : 0 < p) :
    e ((c : ℝ) / (p : ℝ) * (n : ℝ)) * e ((r : ℝ) / (m : ℝ) * (n : ℝ)) =
      e ((((r * p + c * m) % (m * p) : ℕ) : ℝ) / ((m * p : ℕ) : ℝ) * (n : ℝ)) := by
  rw [← e_add]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hdiv : r * p + c * m = (m * p) * ((r * p + c * m) / (m * p)) + (r * p + c * m) % (m * p) :=
    (Nat.div_add_mod _ _).symm
  have hdivR : (r : ℝ) * (p : ℝ) + (c : ℝ) * (m : ℝ) =
      (m : ℝ) * (p : ℝ) * (((r * p + c * m) / (m * p) : ℕ) : ℝ) +
        (((r * p + c * m) % (m * p) : ℕ) : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hdiv
    simpa only [Nat.cast_add, Nat.cast_mul] using h
  have harg : (c : ℝ) / (p : ℝ) * (n : ℝ) + (r : ℝ) / (m : ℝ) * (n : ℝ) =
      (((r * p + c * m) % (m * p) : ℕ) : ℝ) / ((m * p : ℕ) : ℝ) * (n : ℝ) +
        ((((r * p + c * m) / (m * p) * n : ℕ) : ℤ) : ℝ) := by
    rw [Nat.cast_mul, Int.cast_natCast, Nat.cast_mul]
    exact crt_shift_real hmR hpR hdivR
  rw [harg, e_add_int]

private theorem trigPoly_crt_shift (a : ℕ → ℂ) (M N m p r c : ℕ)
    (hm_pos : 0 < m) (hp_pos : 0 < p) :
    trigPoly (fun n => a n * e ((c : ℝ) / (p : ℝ) * (n : ℝ))) M N ((r : ℝ) / (m : ℝ)) =
      trigPoly a M N ((((r * p + c * m) % (m * p) : ℕ) : ℝ) / ((m * p : ℕ) : ℝ)) := by
  dsimp [trigPoly]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_assoc, e_crt_shift m p r c n hm_pos hp_pos]

 

noncomputable def sieveWeight (Ω : ℕ → Finset ℕ) (q : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - ((Ω p).card : ℝ))

 

theorem sieveWeight_one (Ω : ℕ → Finset ℕ) : sieveWeight Ω 1 = 1 := by
  simp [sieveWeight]

 

theorem sieveWeight_nonneg {Ω : ℕ → Finset ℕ} {q : ℕ}
    (hω : ∀ p ∈ q.primeFactors, (Ω p).card ≤ p) : 0 ≤ sieveWeight Ω q := by
  refine Finset.prod_nonneg fun p hp => div_nonneg (Nat.cast_nonneg _) ?_
  have hle : ((Ω p).card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hω p hp
  linarith

 

theorem sieveWeight_mul_prime {Ω : ℕ → Finset ℕ} {m p : ℕ} (hm_pos : 0 < m)
    (hp : p.Prime) (hndvd : ¬ p ∣ m) :
    sieveWeight Ω (m * p) =
      sieveWeight Ω m * (((Ω p).card : ℝ) / ((p : ℝ) - ((Ω p).card : ℝ))) := by
  have hpf : (m * p).primeFactors = insert p m.primeFactors := by
    ext r
    simp only [Nat.mem_primeFactors, Finset.mem_insert, ne_eq, Nat.mul_eq_zero, not_or]
    constructor
    · rintro ⟨hr, hr_dvd, hm0, _⟩
      rcases hr.dvd_mul.mp hr_dvd with hdm | hdp
      · right; exact ⟨hr, hdm, hm0⟩
      · left; exact ((Nat.dvd_prime hp).mp hdp).resolve_left hr.ne_one
    · rintro (hrp | ⟨hr, hr_dvd, hm0⟩)
      · rw [hrp]; exact ⟨hp, dvd_mul_left p m, hm_pos.ne', hp.ne_zero⟩
      · exact ⟨hr, dvd_mul_of_dvd_left hr_dvd p, hm0, hp.ne_zero⟩
  have hp_not_mem : p ∉ m.primeFactors := by
    rw [Nat.mem_primeFactors]
    rintro ⟨_, hdvd, _⟩
    exact hndvd hdvd
  rw [sieveWeight, hpf, Finset.prod_insert hp_not_mem, mul_comm]
  rfl

private theorem arithmetic_large_sieve_squarefree_ind (Ω : ℕ → Finset ℕ) (M N : ℕ) :
    ∀ q : ℕ, 1 ≤ q → Squarefree q →
      (∀ p ∈ q.primeFactors, Ω p ⊆ Finset.range p ∧ (Ω p).card < p) →
      ∀ a : ℕ → ℂ,
      (∀ p ∈ q.primeFactors, ∀ n ∈ Finset.Ioc M (M + N), n % p ∈ Ω p → a n = 0) →
      sieveWeight Ω q * ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 ≤
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖trigPoly a M N ((r : ℝ) / (q : ℝ))‖ ^ 2 := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq1 hsq hΩ a ha
    by_cases hq_one : q = 1
    · subst hq_one
      rw [sieveWeight_one, one_mul]
      have hf1 : (Finset.range 1).filter (fun r => Nat.Coprime r 1) = {0} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro h; omega
        · rintro rfl; exact ⟨by omega, Nat.coprime_one_right 0⟩
      rw [hf1, Finset.sum_singleton]
      have htp : trigPoly a M N (((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) =
          ∑ n ∈ Finset.Ioc M (M + N), a n := by
        dsimp [trigPoly]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp [zero_mul, e_zero]
      rw [htp]
    · have hq_gt : 1 < q := lt_of_le_of_ne hq1 (Ne.symm hq_one)
      let p : ℕ := q.minFac
      have hp : p.Prime := Nat.minFac_prime hq_gt.ne'
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      let m : ℕ := q / p
      have hqm : q = m * p := (Nat.div_mul_cancel hp_dvd).symm
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp.pos
      have hm_lt : m < q := Nat.div_lt_self (by omega) hp.one_lt
      have hsq_m : Squarefree m := hsq.squarefree_of_dvd (hqm ▸ dvd_mul_right m p)
      have hndvd : ¬ p ∣ m := by
        intro hpm
        have hpp : p * p ∣ q := by
          rw [hqm]
          exact mul_dvd_mul_right hpm p
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
      have hm_cop : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
      have hm_pf_sub : m.primeFactors ⊆ q.primeFactors := by
        intro r hr
        rw [Nat.mem_primeFactors] at hr ⊢
        exact ⟨hr.1, hr.2.1.trans (hqm ▸ dvd_mul_right m p), (by omega)⟩
      have hp_pf : p ∈ q.primeFactors := by
        rw [Nat.mem_primeFactors]
        exact ⟨hp, hp_dvd, by omega⟩
      have hΩp := hΩ p hp_pf
      have ha_p : ∀ n ∈ Finset.Ioc M (M + N), n % p ∈ Ω p → a n = 0 := ha p hp_pf
      have hstep_p := prime_step_sieve_inequality a M N p hp (Ω p) hΩp.1 hΩp.2 ha_p
      have hsw : sieveWeight Ω q =
          sieveWeight Ω m * (((Ω p).card : ℝ) / ((p : ℝ) - ((Ω p).card : ℝ))) := by
        rw [hqm]
        exact sieveWeight_mul_prime hm_pos hp hndvd
      have hsw_m_nonneg : 0 ≤ sieveWeight Ω m :=
        sieveWeight_nonneg fun r hr => (hΩ r (hm_pf_sub hr)).2.le
      have hstep_c : ∀ c ∈ (Finset.range p).filter (fun c => Nat.Coprime c p),
          sieveWeight Ω m *
              ‖trigPoly a M N ((c : ℝ) / (p : ℝ))‖ ^ 2 ≤
            ∑ r ∈ (Finset.range m).filter (fun r => Nat.Coprime r m),
              ‖trigPoly (fun n => a n * e ((c : ℝ) / (p : ℝ) * (n : ℝ))) M N
                ((r : ℝ) / (m : ℝ))‖ ^ 2 := by
        intro c _
        have hbc := ih m hm_lt hm_pos hsq_m
          (fun r hr => hΩ r (hm_pf_sub hr))
          (fun n => a n * e ((c : ℝ) / (p : ℝ) * (n : ℝ)))
          (fun r hr n hn hmod => by rw [ha r (hm_pf_sub hr) n hn hmod, zero_mul])
        exact hbc
      have hsum_c :
          sieveWeight Ω m *
              ∑ c ∈ (Finset.range p).filter (fun c => Nat.Coprime c p),
                ‖trigPoly a M N ((c : ℝ) / (p : ℝ))‖ ^ 2 ≤
            ∑ c ∈ (Finset.range p).filter (fun c => Nat.Coprime c p),
              ∑ r ∈ (Finset.range m).filter (fun r => Nat.Coprime r m),
                ‖trigPoly a M N
                  ((((r * p + c * m) % (m * p) : ℕ) : ℝ) / ((m * p : ℕ) : ℝ))‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun c hc => ?_
        calc
          sieveWeight Ω m * ‖trigPoly a M N ((c : ℝ) / (p : ℝ))‖ ^ 2
              ≤ ∑ r ∈ (Finset.range m).filter (fun r => Nat.Coprime r m),
                  ‖trigPoly (fun n => a n * e ((c : ℝ) / (p : ℝ) * (n : ℝ))) M N
                    ((r : ℝ) / (m : ℝ))‖ ^ 2 := hstep_c c hc
          _ = ∑ r ∈ (Finset.range m).filter (fun r => Nat.Coprime r m),
                ‖trigPoly a M N
                  ((((r * p + c * m) % (m * p) : ℕ) : ℝ) / ((m * p : ℕ) : ℝ))‖ ^ 2 := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [trigPoly_crt_shift a M N m p r c hm_pos hp.pos]
      have hcrt := coprime_crt_mem_and_inj hm_pos hp.pos hm_cop
      let Sm := (Finset.range m).filter (fun r => Nat.Coprime r m)
      let Sp := (Finset.range p).filter (fun c => Nat.Coprime c p)
      let Smp := (Finset.range (m * p)).filter (fun x => Nat.Coprime x (m * p))
      let φ : ℕ × ℕ → ℕ := fun x => (x.1 * p + x.2 * m) % (m * p)
      have hprod_le :
          ∑ c ∈ Sp, ∑ r ∈ Sm, ‖trigPoly a M N ((φ (r, c) : ℝ) / ((m * p : ℕ) : ℝ))‖ ^ 2 ≤
            ∑ x ∈ Smp, ‖trigPoly a M N ((x : ℝ) / ((m * p : ℕ) : ℝ))‖ ^ 2 := by
        rw [Finset.sum_comm, ← Finset.sum_product']
        have himg :
            ∑ x ∈ Sm ×ˢ Sp, ‖trigPoly a M N ((φ x : ℝ) / ((m * p : ℕ) : ℝ))‖ ^ 2 =
              ∑ y ∈ (Sm ×ˢ Sp).image φ, ‖trigPoly a M N ((y : ℝ) / ((m * p : ℕ) : ℝ))‖ ^ 2 := by
          rw [Finset.sum_image]
          intro x1 hx1 x2 hx2 hxy
          rw [Finset.coe_product] at hx1 hx2
          dsimp [Sm, Sp] at hx1 hx2
          exact hcrt.2 hx1 hx2 hxy
        rw [himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨⟨r, c⟩, hrc, rfl⟩
        rcases Finset.mem_product.mp hrc with ⟨hr, hc⟩
        exact hcrt.1 r hr c hc
      calc
        sieveWeight Ω q * ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2
            = sieveWeight Ω m * ((((Ω p).card : ℝ) / ((p : ℝ) - ((Ω p).card : ℝ))) *
                ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2) := by rw [hsw]; ring
        _ ≤ sieveWeight Ω m * ∑ c ∈ Sp, ‖trigPoly a M N ((c : ℝ) / (p : ℝ))‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hstep_p hsw_m_nonneg
        _ ≤ ∑ c ∈ Sp, ∑ r ∈ Sm, ‖trigPoly a M N ((φ (r, c) : ℝ) / ((m * p : ℕ) : ℝ))‖ ^ 2 :=
              hsum_c
        _ ≤ ∑ x ∈ Smp, ‖trigPoly a M N ((x : ℝ) / ((m * p : ℕ) : ℝ))‖ ^ 2 := hprod_le
        _ = ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
              ‖trigPoly a M N ((r : ℝ) / (q : ℝ))‖ ^ 2 := by dsimp [Smp]; rw [← hqm]

 

theorem arithmetic_large_sieve_squarefree (Ω : ℕ → Finset ℕ) (a : ℕ → ℂ) (M N q : ℕ)
    (hq : 1 ≤ q) (hsq : Squarefree q)
    (hΩ : ∀ p ∈ q.primeFactors, Ω p ⊆ Finset.range p ∧ (Ω p).card < p)
    (ha : ∀ p ∈ q.primeFactors, ∀ n ∈ Finset.Ioc M (M + N), n % p ∈ Ω p → a n = 0) :
    sieveWeight Ω q * ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 ≤
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ‖trigPoly a M N ((r : ℝ) / (q : ℝ))‖ ^ 2 :=
  arithmetic_large_sieve_squarefree_ind Ω M N q hq hsq hΩ a ha

 

end ArithmeticLargeSieve

section BrunTitchmarshAndSelberg

private theorem sum_image_le_sum_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (φ : α → β) (f : β → ℝ) (hf : ∀ x ∈ s, 0 ≤ f (φ x)) :
    ∑ y ∈ s.image φ, f y ≤ ∑ x ∈ s, f (φ x) := by
  have hfib : ∑ x ∈ s, f (φ x) =
      ∑ y ∈ s.image φ, ∑ x ∈ s with φ x = y, f (φ x) :=
    (Finset.sum_fiberwise_of_maps_to (fun _ hx => Finset.mem_image_of_mem φ hx)
      (fun x => f (φ x))).symm
  rw [hfib]
  refine Finset.sum_le_sum fun y hy => ?_
  rcases Finset.mem_image.mp hy with ⟨x0, hx0, rfl⟩
  have hmem : x0 ∈ s.filter (fun x => φ x = φ x0) := Finset.mem_filter.mpr ⟨hx0, rfl⟩
  exact Finset.single_le_sum (fun x hx => hf x (Finset.mem_filter.mp hx).1) hmem

private theorem one_sub_mul_geom_sum (r : ℝ) (n : ℕ) :
    (1 - r) * ∑ e ∈ Finset.range n, r ^ e = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private theorem squarefree_prod_primes_set {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp_not ih =>
    rw [Finset.prod_insert hp_not]
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : Squarefree (∏ q ∈ S, q) := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : q.Prime := hS q (Finset.mem_insert_of_mem hq)
      exact (hp.coprime_iff_not_dvd.mpr fun hdvd =>
        hp_not ((((Nat.dvd_prime hqp).mp hdvd).resolve_left hp.ne_one) ▸ hq))
    exact Nat.squarefree_mul hcop |>.mpr ⟨hp.squarefree, hS'⟩

 

theorem totient_squarefree_eq_prod {s : ℕ} (hs_pos : 0 < s) (hsq : Squarefree s) :
    s.totient = ∏ p ∈ s.primeFactors, (p - 1) := by
  have hprod := Nat.totient_mul_prod_primeFactors s
  have hsf : ∏ p ∈ s.primeFactors, p = s := Nat.prod_primeFactors_of_squarefree hsq
  rw [hsf, mul_comm s _] at hprod
  exact Nat.eq_of_mul_eq_mul_right hs_pos hprod

private theorem sum_inv_primeFactors_subset_le (M : ℕ) :
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ T), (k : ℝ)⁻¹ ≤
        ∏ p ∈ T, (p : ℝ) / ((p : ℝ) - 1) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    have hf : (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ ∅) =
        if 1 ≤ M then {1} else ∅ := by
      ext k
      split_ifs with hM
      · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hk, hpf⟩
          have hk0 : k ≠ 0 := by omega
          rcases Nat.primeFactors_eq_empty.mp hpf with rfl | rfl <;> omega
        · rintro rfl
          exact ⟨⟨le_rfl, hM⟩, Nat.primeFactors_one⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        rintro ⟨hk, _⟩
        omega
    rw [hf, Finset.prod_empty]
    split_ifs <;> simp
  | @insert p T hp_not ih =>
    intro hT
    have hp : p.Prime := hT p (Finset.mem_insert_self p T)
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have ih' := ih fun q hq => hT q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp_not]
    let S_ins := (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ insert p T)
    let S_T := (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ T)
    let E := Finset.range (M + 1)
    let φ : ℕ × ℕ → ℕ := fun x => p ^ x.1 * x.2
    have hmem_im : ∀ k ∈ S_ins,
        ∃ x ∈ E ×ˢ S_T, φ x = k := by
      intro k hk
      have hk' := Finset.mem_filter.mp hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk'.1).1
      have hkM : k ≤ M := (Finset.mem_Icc.mp hk'.1).2
      have hk0 : k ≠ 0 := by omega
      let e := k.factorization p
      let k' := k / p ^ e
      have hdvd : p ^ e ∣ k := Nat.ordProj_dvd k p
      have hk_eq : p ^ e * k' = k := Nat.mul_div_cancel' hdvd
      have he_le : e ≤ M := by
        have h2e : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        have he2 : e ≤ 2 ^ e := (Nat.lt_pow_self (by decide)).le
        have hpe_le : p ^ e ≤ k := Nat.le_of_dvd (by omega) hdvd
        exact le_trans (le_trans (le_trans he2 h2e) hpe_le) hkM
      have hk'_pos : 1 ≤ k' := Nat.div_pos (Nat.le_of_dvd hk1 hdvd) (pow_pos hp.pos e)
      have hk'_le : k' ≤ M := (Nat.div_le_self k (p ^ e)).trans hkM
      have hndvd_p : ¬ p ∣ k' := Nat.not_dvd_ordCompl hp hk0
      have hk'_pf : k'.primeFactors ⊆ T := by
        intro q hq
        rw [Nat.mem_primeFactors] at hq
        have hq_k : q ∈ k.primeFactors := by
          rw [Nat.mem_primeFactors]
          exact ⟨hq.1, hq.2.1.trans (hk_eq ▸ dvd_mul_left k' (p ^ e)), hk0⟩
        have hq_ins := hk'.2 hq_k
        rcases Finset.mem_insert.mp hq_ins with rfl | hqT
        · exact absurd hq.2.1 hndvd_p
        · exact hqT
      refine ⟨(e, k'), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk'_pos, hk'_le⟩, hk'_pf⟩⟩, hk_eq⟩
    have hsum_le_prod :
        ∑ k ∈ S_ins, (k : ℝ)⁻¹ ≤
          (∑ e ∈ E, ((p : ℝ) ^ e)⁻¹) * ∑ k' ∈ S_T, (k' : ℝ)⁻¹ := by
      have h1 : ∑ k ∈ S_ins, (k : ℝ)⁻¹ ≤
          ∑ x ∈ E ×ˢ S_T, (φ x : ℝ)⁻¹ := by
        have himg : S_ins ⊆ (E ×ˢ S_T).image φ := by
          intro k hk
          rcases hmem_im k hk with ⟨x, hx, rfl⟩
          exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
        calc
          ∑ k ∈ S_ins, (k : ℝ)⁻¹
              ≤ ∑ k ∈ (E ×ˢ S_T).image φ, (k : ℝ)⁻¹ :=
                Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
          _ ≤ ∑ x ∈ E ×ˢ S_T, (φ x : ℝ)⁻¹ :=
                sum_image_le_sum_of_nonneg (E ×ˢ S_T) φ (fun k : ℕ => (k : ℝ)⁻¹)
                  (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      have h2 : ∑ x ∈ E ×ˢ S_T, (φ x : ℝ)⁻¹ =
          (∑ e ∈ E, ((p : ℝ) ^ e)⁻¹) * ∑ k' ∈ S_T, (k' : ℝ)⁻¹ := by
        rw [Finset.sum_product]
        have hterm : ∀ e : ℕ, ∀ k' : ℕ, (φ (e, k') : ℝ)⁻¹ = ((p : ℝ) ^ e)⁻¹ * (k' : ℝ)⁻¹ := by
          intro e k'
          dsimp [φ]
          rw [Nat.cast_mul, Nat.cast_pow, mul_inv]
        simp_rw [hterm]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
      exact h1.trans_eq h2
    have hgeom : ∑ e ∈ E, ((p : ℝ) ^ e)⁻¹ ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      have hr : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have h1_r : 0 < 1 - (p : ℝ)⁻¹ := by linarith
      have hsum_eq : (1 - (p : ℝ)⁻¹) * ∑ e ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ e =
          1 - ((p : ℝ)⁻¹) ^ (M + 1) :=
        one_sub_mul_geom_sum (p : ℝ)⁻¹ (M + 1)
      have hgeom_id : (∑ e ∈ E, ((p : ℝ) ^ e)⁻¹) =
          ∑ e ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ e := by
        refine Finset.sum_congr rfl fun e _ => by rw [inv_pow]
      rw [hgeom_id, ← mul_le_mul_iff_of_pos_left h1_r]
      have hle1 : (1 - (p : ℝ)⁻¹) * ∑ e ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ e ≤ 1 := by
        rw [hsum_eq]
        have hpow_nn : 0 ≤ ((p : ℝ)⁻¹) ^ (M + 1) := pow_nonneg (inv_nonneg.mpr hp_pos.le) _
        linarith
      have hEq : (1 - (p : ℝ)⁻¹) * ((p : ℝ) / ((p : ℝ) - 1)) = 1 := by
        field_simp [hp_pos.ne', hp_sub_pos.ne']
      linarith
    calc
      ∑ k ∈ S_ins, (k : ℝ)⁻¹
          ≤ (∑ e ∈ E, ((p : ℝ) ^ e)⁻¹) * ∑ k' ∈ S_T, (k' : ℝ)⁻¹ := hsum_le_prod
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * ∏ q ∈ T, (q : ℝ) / ((q : ℝ) - 1) := by
            gcongr

 

theorem sum_inv_ge_log_succ (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 n, (m : ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
    have hlog_step : Real.log (((k : ℕ) + 1 : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
        ((k + 1 : ℕ) : ℝ)⁻¹ := by
      have hdiv : ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) > 0 := div_pos hk2 hk1
      rw [Nat.cast_add, Nat.cast_one, ← Real.log_div hk2.ne' hk1.ne']
      calc
        Real.log (((k : ℝ) + 1 + 1) / ((k : ℝ) + 1))
            ≤ ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) - 1 := Real.log_le_sub_one_of_pos hdiv
        _ = ((k : ℝ) + 1)⁻¹ := by field_simp [hk1.ne']; ring
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot]
    push_cast at hlog_step ⊢
    linarith

 

theorem sum_squarefree_coprime_inv_totient_ge_harmonic (M k₀ : ℕ) :
    ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m.Coprime k₀), (m : ℝ)⁻¹ ≤
      ∑ s ∈ ((Finset.Icc 1 M).filter (fun m => m.Coprime k₀)).filter Squarefree, (s.totient : ℝ)⁻¹ := by
  let rad : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors, p
  let SF := ((Finset.Icc 1 M).filter (fun m => m.Coprime k₀)).filter Squarefree
  let A := (Finset.Icc 1 M).filter (fun m => m.Coprime k₀)
  have hrad_mem : ∀ m ∈ A, rad m ∈ SF := by
    intro m hm
    have hma := Finset.mem_filter.mp hm
    have hm' := Finset.mem_Icc.mp hma.1
    have hsq : Squarefree (rad m) := squarefree_prod_primes_set fun p hp => (Nat.mem_primeFactors.mp hp).1
    have hdvd : rad m ∣ m := Nat.prod_primeFactors_dvd m
    have hpos : 1 ≤ rad m := Nat.pos_of_ne_zero hsq.ne_zero
    have hle : rad m ≤ M := (Nat.le_of_dvd (by omega) hdvd).trans hm'.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩,hma.2.coprime_dvd_left hdvd⟩, hsq⟩
  have hfiber : ∑ m ∈ A, (m : ℝ)⁻¹ =
      ∑ s ∈ SF, ∑ m ∈ A.filter (fun m => rad m = s), (m : ℝ)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
  change ∑m∈A,(m:ℝ)⁻¹≤_
  rw [hfiber]
  refine Finset.sum_le_sum fun s hs => ?_
  have hs' := Finset.mem_filter.mp hs
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs'.1).1).1
  have hs_sq : Squarefree s := hs'.2
  have hs_pos : 0 < s := by omega
  let T := s.primeFactors
  have hT_prime : ∀ p ∈ T, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hsub_fib :
      ∑ m ∈ A.filter (fun m => rad m = s), (m : ℝ)⁻¹ ≤
        (s : ℝ)⁻¹ * ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ T), (k : ℝ)⁻¹ := by
    let F_k := (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ T)
    let F_m := A.filter (fun m => rad m = s)
    have hinj : ∀ m ∈ F_m, ∃ k ∈ F_k, s * k = m := by
      intro m hm
      have hm' := Finset.mem_filter.mp hm
      have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm'.1).1
      have hrad_eq : rad m = s := hm'.2
      have hs_dvd : s ∣ m := hrad_eq ▸ Nat.prod_primeFactors_dvd m
      let k := m / s
      have hk_eq : s * k = m := Nat.mul_div_cancel' hs_dvd
      have hm1 : 1 ≤ m := hm_icc.1
      have hk_pos : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd hm1 hs_dvd) hs_pos
      have hk_le : k ≤ M := (Nat.div_le_self m s).trans hm_icc.2
      have hk_pf : k.primeFactors ⊆ T := by
        intro p hp
        rw [Nat.mem_primeFactors] at hp
        have hp_m : p ∈ m.primeFactors := by
          rw [Nat.mem_primeFactors]
          exact ⟨hp.1, hp.2.1.trans (hk_eq ▸ dvd_mul_left k s), (by omega)⟩
        have hp_rad : p ∣ rad m := Finset.dvd_prod_of_mem _ hp_m
        rw [hrad_eq] at hp_rad
        exact Nat.mem_primeFactors.mpr ⟨hp.1, hp_rad, hs_pos.ne'⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hk_pf⟩, hk_eq⟩
    have himg : F_m ⊆ F_k.image (fun k => s * k) := by
      intro m hm
      rcases hinj m hm with ⟨k, hk, rfl⟩
      exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
    calc
      ∑ m ∈ F_m, (m : ℝ)⁻¹
          ≤ ∑ m ∈ F_k.image (fun k => s * k), (m : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ ∑ k ∈ F_k, ((s * k : ℕ) : ℝ)⁻¹ :=
            sum_image_le_sum_of_nonneg F_k (fun k => s * k) (fun m : ℕ => (m : ℝ)⁻¹)
              (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = (s : ℝ)⁻¹ * ∑ k ∈ F_k, (k : ℝ)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by rw [Nat.cast_mul, mul_inv]
  have hprod_id :
      (s : ℝ)⁻¹ * ∏ p ∈ T, (p : ℝ) / ((p : ℝ) - 1) = (s.totient : ℝ)⁻¹ := by
    have hs_prod : (s : ℝ) = ∏ p ∈ T, (p : ℝ) := by
      have := Nat.prod_primeFactors_of_squarefree hs_sq
      rw [← this]
      simp [T]
    have hφ_prod : (s.totient : ℝ) = ∏ p ∈ T, ((p : ℝ) - 1) := by
      rw [totient_squarefree_eq_prod hs_pos hs_sq, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (hT_prime p hp).one_lt.le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    have hprod_inv : (s : ℝ)⁻¹ = ∏ p ∈ T, (p : ℝ)⁻¹ := by
      rw [hs_prod, Finset.prod_inv_distrib]
    rw [hprod_inv, ← Finset.prod_mul_distrib, hφ_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hT_prime p hp).pos
    have hp_sub : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hT_prime p hp).two_le
      linarith
    field_simp [hp_pos.ne', hp_sub]
  calc
    ∑ m ∈ A.filter (fun m => rad m = s), (m : ℝ)⁻¹
        ≤ (s : ℝ)⁻¹ * ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ T), (k : ℝ)⁻¹ :=
          hsub_fib
    _ ≤ (s : ℝ)⁻¹ * ∏ p ∈ T, (p : ℝ) / ((p : ℝ) - 1) := by
          gcongr
          exact sum_inv_primeFactors_subset_le M T hT_prime
    _ = (s.totient : ℝ)⁻¹ := hprod_id

 

theorem sum_squarefree_inv_totient_ge_sum_inv (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ ≤
      ∑ s ∈ (Finset.Icc 1 M).filter Squarefree, (s.totient : ℝ)⁻¹ := by
  simpa using sum_squarefree_coprime_inv_totient_ge_harmonic M 1

 

theorem sum_squarefree_inv_totient_ge_log_succ (z : ℝ) :
    Real.log ((⌊z⌋₊ : ℝ) + 1) ≤
      ∑ s ∈ (Finset.Icc 1 ⌊z⌋₊).filter Squarefree, (s.totient : ℝ)⁻¹ :=
  (sum_inv_ge_log_succ ⌊z⌋₊).trans (sum_squarefree_inv_totient_ge_sum_inv ⌊z⌋₊)

 

theorem sum_squarefree_inv_totient_ge_log {z : ℝ} (hz : 1 ≤ z) :
    Real.log z ≤
      ∑ s ∈ (Finset.Icc 1 ⌊z⌋₊).filter Squarefree, (s.totient : ℝ)⁻¹ := by
  have hz_lt : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
  have hlog : Real.log z ≤ Real.log ((⌊z⌋₊ : ℝ) + 1) :=
    Real.log_le_log (by linarith) hz_lt.le
  exact hlog.trans (sum_squarefree_inv_totient_ge_log_succ z)

theorem piAP_sub_eq_card_interval {x y : ℝ} (q a : ℕ) (hy : 0≤ y) :
      piAP (x + y) q a - piAP x q a =
        (((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card : ℝ) := by
  rw [piAP, piAP, primeCountingAP, primeCountingAP]
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q]) ⊆
      (Finset.Icc 1 ⌊x + y⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q]) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp_icc := Finset.mem_Icc.mp hp'.1
    have hfl : ⌊x⌋₊ ≤ ⌊x + y⌋₊ := Nat.floor_mono (by linarith)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_icc.1, hp_icc.2.trans hfl⟩, hp'.2⟩
  have hsdiff :
      ((Finset.Icc 1 ⌊x + y⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q])) \
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q])) =
        (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q]) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hp2⟩, hpP⟩, hnot⟩
      refine ⟨⟨?_, hp2⟩, hpP⟩
      by_contra hle
      exact hnot ⟨⟨hpP.1.one_lt.le, by omega⟩, hpP⟩
    · rintro ⟨⟨hp1, hp2⟩, hpP⟩
      exact ⟨⟨⟨hpP.1.one_lt.le, hp2⟩, hpP⟩, fun h => by omega⟩
  have hcard_eq :
      ((Finset.Icc 1 ⌊x + y⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card =
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card +
          ((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card := by
    rw [← hsdiff, ← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hsub]
  have hR : (((Finset.Icc 1 ⌊x + y⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card : ℝ) =
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card : ℝ) +
        (((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card : ℝ) := by
    exact_mod_cast hcard_eq
  linarith

 

end BrunTitchmarshAndSelberg

end AnalyticNumberTheory.SieveMethods
