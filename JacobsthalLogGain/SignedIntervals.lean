/- SPDX-License-Identifier: Apache-2.0 -/
/- Definitions attributed to The Formal Conjectures Authors (2026),
   FormalConjectures/ErdosProblems/970.lean, Apache-2.0. -/
module

public import JacobsthalLogGain.GeneralK
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.PrimeFin

@[expose] public section

namespace LogGain.GeneralK
open Filter Asymptotics

/-- These definitions are the two predicates of the Formal Conjectures
    #970 statement, copied here under a local namespace. -/
def IsJacobsthalBound (k m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a+i).natAbs.Coprime n

noncomputable def jacobsthalFunction (k : ℕ) : ℕ :=
  sInf {m : ℕ | IsJacobsthalBound k m}

/-- Shift any failed signed interval to the covering board [1,m]. -/
theorem cover_of_failed_bound {k m : ℕ} (failed : ¬ IsJacobsthalBound k m) : CoveredBy k m := by
  classical
  unfold IsJacobsthalBound at failed
  push Not at failed
  obtain ⟨n,hn,hk,a,ha⟩ := failed
  let b := fun p : ℕ => ((1-a)%(p:ℤ)).toNat
  refine ⟨n.primeFactors,b,hk,fun p hp => (Nat.mem_primeFactors.mp hp).1,?_⟩
  intro j hj
  obtain ⟨hj1,hjm⟩ := Finset.mem_Icc.mp hj
  obtain ⟨p,hp,hpj,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp (ha (j-1) (by omega))
  refine ⟨p,(Nat.mem_primeFactors_of_ne_zero hn.ne').mpr ⟨hp,hpn⟩,?_⟩
  have hdiv : (p:ℤ) ∣ a+((j-1:ℕ):ℤ) := Int.natCast_dvd.mpr hpj
  have hmod : 1-a ≡ (j:ℤ) [ZMOD p] := by
    apply Int.modEq_iff_dvd.mpr
    convert hdiv using 1; omega
  have hs : ((b p):ℤ) = (1-a)%(p:ℤ) := Int.toNat_of_nonneg
    (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0))
  apply Int.natCast_modEq_iff.mp
  rw [hs]
  change (j:ℤ)%(p:ℤ) = ((1-a)%(p:ℤ))%(p:ℤ)
  simpa [Int.ModEq] using hmod.symm

theorem signed_fixed_gain {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hc : 0 < c)
    (ret : Retained κ c) (padded : PaddedProgressionEstimate) :
    (fun k : ℕ => (jacobsthalFunction k : ℝ)) =O[atTop]
        (fun k : ℕ => (k : ℝ)^2/(Real.log k)^(2*κ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [uniform_run_bound hκ hκ1 hc ret padded,eventually_ge_atTop (1:ℕ)] with k hh hk
  let M := (k : ℝ)^2/(Real.log k)^(2*κ)
  have hlog := Real.log_nonneg (by exact_mod_cast hk : 1 ≤ (k:ℝ))
  have hM : 0 ≤ M := div_nonneg (sq_nonneg _) (Real.rpow_nonneg hlog _)
  have hm : IsJacobsthalBound k ⌊M⌋₊ := by
    by_contra hf
    have h := hh.2 _ (cover_of_failed_bound hf)
    have hlt := Nat.lt_floor_add_one M
    change ((⌊M⌋₊ + 1 : ℕ):ℝ) ≤ M at h
    push_cast at h
    linarith
  have hnat : jacobsthalFunction k ≤ ⌊M⌋₊ := Nat.sInf_le hm
  have hreal : (jacobsthalFunction k : ℝ) ≤ M :=
    (by exact_mod_cast hnat : (jacobsthalFunction k : ℝ) ≤ (⌊M⌋₊:ℝ)).trans (Nat.floor_le hM)
  simpa [Real.norm_of_nonneg (Nat.cast_nonneg (jacobsthalFunction k)),Real.norm_of_nonneg hM,M]
    using hreal

end LogGain.GeneralK
