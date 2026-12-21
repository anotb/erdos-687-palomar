-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Adjusted Mathlib imports.
module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.EulerProduct.Basic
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
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.LiminfLimsup
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.SelbergSharpInterval

@[expose] public section

/- Adapted from the analytic number theory library of lixiang90 at project revision 0851ae8f, AnalyticNumberTheory.SieveMethods.SelbergSmallPrimeComparison, Apache License 2.0. -/
open Finset Real

namespace AnalyticNumberTheory.SieveMethods

 

noncomputable def coprimeHarmonicSum (k M : ℕ) : ℝ :=
  ∑m∈(Icc 1 M).filter (fun n => n.Coprime k),(m:ℝ)⁻¹

 

theorem selbergDenominator_ge_small_prime_model (k M : ℕ) (hk : Squarefree k) :
    (∑d∈k.divisors,(d.totient:ℝ)⁻¹*coprimeHarmonicSum k (M/d))≤ selbergDenominator M := by
  let S := (Icc 1 M).filter Squarefree
  let T (d : ℕ) := ((Icc 1 (M/d)).filter (fun n => n.Coprime k)).filter Squarefree
  have hsplit : (∑s∈S,(s.totient:ℝ)⁻¹)=∑d∈k.divisors,∑s∈S.filter (fun n => n.gcd k=d),(s.totient:ℝ)⁻¹ := by
    rw [sum_fiberwise_of_maps_to]; intro i _;exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hk.ne_zero⟩
  change _ ≤ selbergDenominator (M:ℝ)
  rw [selbergDenominator,Nat.floor_natCast]
  change _ ≤ ∑s∈S,(s.totient:ℝ)⁻¹
  rw [hsplit]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hdk,_⟩ := Nat.mem_divisors.mp hd
  have hdpos := Nat.pos_of_mem_divisors hd
  have hdinj : Function.Injective (fun m : ℕ => d*m) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hdpos he
  have hget (m : ℕ) (hm : m∈T d) : m.Coprime k ∧ m.Coprime d ∧ Squarefree m := by
    have h := (mem_filter.mp (mem_filter.mp hm).1).2
    exact ⟨h,h.coprime_dvd_right hdk,(mem_filter.mp hm).2⟩
  have hmaps : (T d).image (fun m => d*m)⊆S.filter (fun n => n.gcd k=d) := by
    intro s hs
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hs
    obtain ⟨hc,hc',hsq⟩ := hget m hm
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hm).1).1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hdpos h₁,?_⟩,?_⟩,?_⟩
    · rw [mul_comm];exact (Nat.le_div_iff_mul_le hdpos).mp h₂
    · exact (Nat.squarefree_mul hc'.symm).mpr ⟨hk.squarefree_of_dvd hdk,hsq⟩
    · have hred := hc.coprime_dvd_right (Nat.div_dvd_of_dvd hdk)
      conv_lhs => rhs; rw [←Nat.mul_div_cancel' hdk]
      rw [Nat.gcd_mul_left];simpa using congrArg (d*·) hred.gcd_eq_one
  calc
    _ ≤ (d.totient:ℝ)⁻¹*∑s∈T d,(s.totient:ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (sum_squarefree_coprime_inv_totient_ge_harmonic (M/d) k) (by positivity)
    _ = ∑s∈(T d).image (fun m => d*m),(s.totient:ℝ)⁻¹ := by
      rw [mul_sum,sum_image (g:=fun m : ℕ => d*m) (fun _ _ _ _ h => hdinj h)]
      refine sum_congr rfl fun m hm => ?_
      rw [Nat.totient_mul (hget m hm).2.1.symm,Nat.cast_mul,mul_inv]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity)

end AnalyticNumberTheory.SieveMethods
