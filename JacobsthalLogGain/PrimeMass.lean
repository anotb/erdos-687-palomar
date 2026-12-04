/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Reciprocal-prime mass in a polylogarithmic terminal band.
The only prime-growth input is mathlib's elementary primorial bound. -/
namespace DyadicPrimeMass
open Filter

noncomputable def band (z : ℝ) (x : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊z⌋₊ x).filter Nat.Prime

private def upTo (N : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter Nat.Prime

private theorem theta_le (N : ℕ) :
    ∑ p ∈ upTo N, Real.log (p : ℝ) ≤ (N : ℝ) * Real.log 4 := by
  have hp : ∀ p ∈ upTo N, (p : ℝ) ≠ 0 := by
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  rw [← Real.log_prod hp]
  have hprod : ∏ p ∈ upTo N, (p : ℝ) = (primorial N : ℝ) := by
    simp [primorial, upTo]
  rw [hprod, ← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast primorial_pos N)
  exact_mod_cast primorial_le_four_pow N

private theorem shell {z t : ℝ} (hz : 1 < z) (ht : z ≤ t) :
    ∑ p ∈ band t ⌊2*t⌋₊, (p : ℝ)⁻¹ ≤ 2*Real.log 4 / Real.log z := by
  have ht0 : 0 < t := by linarith
  have hz0 : 0 < z := by linarith
  let N := ⌊2*t⌋₊
  have hs : band t N ⊆ upTo N := by
    intro p hp
    obtain ⟨hI,hp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := (Finset.mem_Ioc.mp hI).2
      omega),hp⟩
  have leterm : ∀ p ∈ band t N, (p : ℝ)⁻¹ * Real.log z ≤ Real.log (p : ℝ) / t := by
    intro p hp
    have htp := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hpp : 0 < (p : ℝ) := lt_trans ht0 htp
    rw [inv_mul_eq_div]
    exact div_le_div₀ (Real.log_nonneg (by linarith)) (Real.log_le_log hz0 (ht.trans htp.le)) ht0 htp.le
  apply (le_div_iff₀ (Real.log_pos hz)).mpr
  change (∑ p ∈ band t N, (p : ℝ)⁻¹) * Real.log z ≤ _
  calc
    _ = ∑ p ∈ band t N, (p : ℝ)⁻¹ * Real.log z := Finset.sum_mul ..
    _ ≤ ∑ p ∈ band t N, Real.log (p : ℝ) / t := Finset.sum_le_sum leterm
    _ ≤ ∑ p ∈ upTo N, Real.log (p : ℝ) / t := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hs
      intro p hp _
      have hp1 := (Finset.mem_filter.mp hp).2.one_lt
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp1.le)) ht0.le
    _ = (∑ p ∈ upTo N, Real.log (p : ℝ)) / t := (Finset.sum_div ..).symm
    _ ≤ ((N : ℝ)*Real.log 4)/t := div_le_div_of_nonneg_right (theta_le N) ht0.le
    _ ≤ 2*Real.log 4 := by
      apply (div_le_iff₀ ht0).mpr
      have hN : (N : ℝ) ≤ 2*t := Nat.floor_le (by positivity)
      have := mul_le_mul_of_nonneg_right hN (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))
      linarith

private theorem dyadic (z : ℝ) (hz : 1 < z) (j : ℕ) :
    ∑ p ∈ band z ⌊(2:ℝ)^j*z⌋₊, (p : ℝ)⁻¹ ≤ (j : ℝ)*(2*Real.log 4/Real.log z) := by
  induction j with
  | zero => simp [band]
  | succ j ih =>
    let t : ℝ := 2^j*z
    have ht : z ≤ t := by
      have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)
      dsimp [t]
      simpa using mul_le_mul_of_nonneg_right h (show 0 ≤ z by linarith)
    have he : (2:ℝ)^(j+1)*z = 2*t := by dsimp [t]; rw [pow_succ]; ring
    rw [he]
    have hdis : Disjoint (band z ⌊t⌋₊) (band t ⌊2*t⌋₊) := by
      apply Finset.disjoint_left.mpr
      intro p hp hq
      have hl := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      have hu := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      omega
    have hsub : band z ⌊2*t⌋₊ ⊆ band z ⌊t⌋₊ ∪ band t ⌊2*t⌋₊ := by
      intro p hp
      obtain ⟨hI,hp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hI
      by_cases h : p ≤ ⌊t⌋₊
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hl,h⟩,hp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,hu⟩,hp⟩)
    calc
      _ ≤ ∑ p ∈ band z ⌊t⌋₊ ∪ band t ⌊2*t⌋₊, (p : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ = _ + _ := Finset.sum_union hdis
      _ ≤ (j : ℝ)*(2*Real.log 4/Real.log z) + 2*Real.log 4/Real.log z :=
        add_le_add ih (shell hz ht)
      _ = _ := by push_cast; ring

theorem prime_mass :
    ∃ D : ℝ, 0 < D ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 →
      ∀ᶠ z : ℝ in atTop, ∀ x : ℕ, z ≤ x → (x : ℝ) ≤ z*(Real.log z)^κ →
        (∑ p ∈ band z x, (p : ℝ)⁻¹) ≤ D*(1+κ*Real.log (Real.log z))/Real.log z := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨(2*Real.log 4)*(1 + (Real.log 2)⁻¹), by positivity, ?_⟩
  intro κ hκ _
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with z hz
  intro x _ hxu
  have hz1 : 1 < z := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hz
  have hL : 1 ≤ Real.log z := (Real.le_log_iff_exp_le (by linarith)).mpr hz
  let b := κ * Real.log (Real.log z)
  have hb : 0 ≤ b := mul_nonneg hκ.le (Real.log_nonneg hL)
  let j := ⌈b / Real.log 2⌉₊
  have hj : b ≤ (j : ℝ)*Real.log 2 := (div_le_iff₀ h2).mp (Nat.le_ceil _)
  have hb0 : 0 < Real.log z := by linarith
  have he : (Real.log z)^κ ≤ (2:ℝ)^j := by
    rw [Real.rpow_def_of_pos hb0, ← Real.exp_log (by positivity : (0:ℝ)<2^j), Real.log_pow]
    apply Real.exp_le_exp.mpr
    dsimp [b] at hj
    linarith
  have hup : x ≤ ⌊(2:ℝ)^j*z⌋₊ := by
    apply Nat.le_floor
    exact hxu.trans (by simpa [mul_comm z] using mul_le_mul_of_nonneg_left he (show 0 ≤ z by linarith))
  have hsub : band z x ⊆ band z ⌊(2:ℝ)^j*z⌋₊ := by
    intro p hp
    obtain ⟨hI,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hl,hu.trans hup⟩,hp⟩
  have hj' : (j : ℝ) ≤ (1+b)*(1+(Real.log 2)⁻¹) := by
    have h := (Nat.ceil_lt_add_one (div_nonneg hb h2.le)).le
    change (j : ℝ) ≤ b / Real.log 2 + 1 at h
    rw [div_eq_mul_inv] at h
    nlinarith [inv_pos.mpr h2]
  calc
    _ ≤ ∑ p ∈ band z ⌊(2:ℝ)^j*z⌋₊, (p : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ (j : ℝ)*(2*Real.log 4/Real.log z) := dyadic z hz1 j
    _ ≤ ((1+b)*(1+(Real.log 2)⁻¹))*(2*Real.log 4/Real.log z) :=
      mul_le_mul_of_nonneg_right hj' (by positivity)
    _ = _ := by dsimp [b]; ring

end DyadicPrimeMass
