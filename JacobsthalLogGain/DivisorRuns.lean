/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.GeneralK
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.BigOperators.Associated

@[expose] public section

namespace LogGain.GeneralK

/-- Actual integer moduli and translated intervals, both independent of the
    auxiliary prime cutoffs. Every positive interval is represented. -/
def NonCoprimeRun (k l : ℕ) : Prop :=
  ∃ d s : ℕ, 0 < d ∧ d.primeFactors.card ≤ k ∧
    ∀ m ∈ Finset.Icc 1 l, ¬(s+m).Coprime d

noncomputable def jacobsthalMax (k : ℕ) : ℕ :=
  sSup {D : ℕ | ∃ l, D = l+1 ∧ NonCoprimeRun k l}

private theorem neg_residue {p : ℕ} (hp : 0 < p) (v : ℕ) :
    (p - v%p) + v ≡ 0 [MOD p] := by
  calc (p - v%p) + v ≡ (p-v%p) + v%p [MOD p] :=
          (Nat.mod_modEq v p).symm.add_left _
       _ = p := Nat.sub_add_cancel (Nat.mod_lt _ hp).le
       _ ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)

theorem covered_iff_noncoprime (k l : ℕ) : CoveredBy k l ↔ NonCoprimeRun k l := by
  classical
  constructor
  · rintro ⟨P,a,hPk,hPr,cover⟩
    let d : ℕ := P.prod id
    have hd : 0 < d := Finset.prod_pos fun p hp => (hPr p hp).pos
    have hfac : d.primeFactors ⊆ P := by
      intro p hp
      obtain ⟨hpr,hdvd⟩ := Nat.mem_primeFactors_of_ne_zero hd.ne' |>.mp hp
      obtain ⟨q,hq,hdiv⟩ := hpr.prime.exists_mem_finset_dvd (show p ∣ P.prod id from hdvd)
      have eqn := (Nat.prime_dvd_prime_iff_eq hpr (hPr q hq)).mp hdiv
      simpa [eqn] using hq
    have hn : ∀ p ∈ P, (id p : ℕ) ≠ 0 := fun p hp => (hPr p hp).ne_zero
    have hpair : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime id) :=
      fun p hp q hq hne => (Nat.coprime_primes (hPr p hp) (hPr q hq)).mpr hne
    let s := Nat.chineseRemainderOfFinset (fun p => p - a p%p) id P hn hpair
    refine ⟨d,s.val,hd,(Finset.card_le_card hfac).trans hPk,?_⟩
    intro m hm
    obtain ⟨p,hp,hit⟩ := cover m hm
    have ht := (s.property p hp).add (show m ≡ a p [MOD p] from hit)
    have hzero := ht.trans (neg_residue (hPr p hp).pos (a p))
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hPr p hp,Nat.modEq_zero_iff_dvd.mp hzero,Finset.dvd_prod_of_mem id hp⟩
  · rintro ⟨d,s,hd,hdk,hbad⟩
    let a := fun p : ℕ => p - s%p
    refine ⟨d.primeFactors,a,hdk,fun p hp => (Nat.mem_primeFactors.mp hp).1,?_⟩
    intro m hm
    obtain ⟨p,hp,hmdiv,hddiv⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hbad m hm)
    refine ⟨p,(Nat.mem_primeFactors_of_ne_zero hd.ne').mpr ⟨hp,hddiv⟩,?_⟩
    have h0 : m+s ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (by simpa [Nat.add_comm] using hmdiv)
    exact Nat.ModEq.add_right_cancel' s (h0.trans (neg_residue hp.pos s).symm)

theorem jacobsthalMax_eq_H (k : ℕ) : jacobsthalMax k = H k := by
  simp [jacobsthalMax,H,covered_iff_noncoprime]

end LogGain.GeneralK
