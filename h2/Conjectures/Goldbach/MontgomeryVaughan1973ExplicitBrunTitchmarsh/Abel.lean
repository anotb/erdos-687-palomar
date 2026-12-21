-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

/- Adapted from the analytic number theory library of lixiang90 at project revision 0851ae8f, AnalyticNumberTheory.AnalyticTools.Summation.Abel, Apache License 2.0. -/
noncomputable section

open Finset MeasureTheory Set Filter Asymptotics

open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.Summation

section DiscreteAbel

 

end DiscreteAbel

section ContinuousAbel

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma sum_Icc_zero_ite_eq {c : ℕ → 𝕜} (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, (if k = 0 then (0 : 𝕜) else c k) = ∑ k ∈ Finset.Icc 1 n, c k := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le n), Finset.sum_cons, ← Finset.Icc_add_one_left_eq_Ioc,
    zero_add]
  simp only [↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : k ≠ 0 := by
    have := (Finset.mem_Icc.mp hk).1
    omega
  split_ifs with h
  · exact absurd h hk0
  · rfl

 

theorem abel_summation_Ioc (c : ℕ → 𝕜) {f : ℝ → 𝕜} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_cont : ContinuousOn (deriv f) (Set.Icc a b)) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, c k * f k =
      (∑ k ∈ Finset.Icc 0 ⌊b⌋₊, c k) * f b - (∑ k ∈ Finset.Icc 0 ⌊a⌋₊, c k) * f a -
        ∫ t in a..b, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) * deriv f t := by
  have h := sum_mul_eq_sub_sub_integral_mul c ha hab hf_diff hf_cont.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab] at h
  have hsum : ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, c k * f k =
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hsum, h, mul_comm (f b), mul_comm (f a)]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [mul_comm]

 

theorem abel_summation_Ioc_one (c : ℕ → 𝕜) {f : ℝ → 𝕜} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_cont : ContinuousOn (deriv f) (Set.Icc a b)) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, c k * f k =
      (∑ k ∈ Finset.Icc 1 ⌊b⌋₊, c k) * f b - (∑ k ∈ Finset.Icc 1 ⌊a⌋₊, c k) * f a -
        ∫ t in a..b, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k) * deriv f t := by
  let c₀ : ℕ → 𝕜 := fun k => if k = 0 then 0 else c k
  have h := abel_summation_Ioc c₀ ha hab hf_diff hf_cont
  have hLHS : ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, c₀ k * f k =
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, c k * f k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by
      have := (Finset.mem_Ioc.mp hk).1
      omega
    simp [c₀, hk0]
  rw [hLHS] at h
  simp_rw [c₀, sum_Icc_zero_ite_eq] at h
  exact h

 

theorem abel_summation_Icc_one (c : ℕ → 𝕜) {f : ℝ → 𝕜} {x : ℝ}
    (hx : 1 ≤ x)
    (hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ f t)
    (hf_cont : ContinuousOn (deriv f) (Set.Icc (1 : ℝ) x)) :
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, c k * f k =
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, c k) * f x -
        ∫ t in (1 : ℝ)..x, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k) * deriv f t := by
  have hIoc := abel_summation_Ioc_one c zero_le_one hx hf_diff hf_cont
  have hfloor1 : ⌊(1 : ℝ)⌋₊ = 1 := Nat.floor_one
  have hle : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have hsplit : ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, c k * f k =
      c 1 * f 1 + ∑ k ∈ Finset.Ioc 1 ⌊x⌋₊, c k * f k := by
    rw [Finset.Icc_eq_cons_Ioc hle, Finset.sum_cons, Nat.cast_one]
  rw [hfloor1, Finset.Icc_self, Finset.sum_singleton] at hIoc
  rw [hsplit, hIoc]
  ring

 

theorem abel_summation_Icc_one_hasDerivAt (c : ℕ → 𝕜) {f f' : ℝ → 𝕜} {x : ℝ}
    (hx : 1 ≤ x)
    (hf_deriv : ∀ t ∈ Set.Icc (1 : ℝ) x, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc (1 : ℝ) x)) :
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, c k * f k =
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, c k) * f x -
        ∫ t in (1 : ℝ)..x, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k) * f' t := by
  have hdiff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ f t := fun t ht =>
    (hf_deriv t ht).differentiableAt
  have hEq : Set.EqOn (deriv f) f' (Set.Icc (1 : ℝ) x) := fun t ht =>
    (hf_deriv t ht).deriv
  have hcont : ContinuousOn (deriv f) (Set.Icc (1 : ℝ) x) := hf'_cont.congr hEq
  rw [abel_summation_Icc_one c hx hdiff hcont]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hx] at ht
  rw [hEq ht]

 

end ContinuousAbel

section InternalAux

end InternalAux

section HarmonicBounds

 

end HarmonicBounds

section LogHarmonicSum

 

end LogHarmonicSum

section PowerSums

 

end PowerSums

 

end AnalyticNumberTheory.AnalyticTools.Summation
