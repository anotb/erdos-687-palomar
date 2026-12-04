/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.GeneralKConsequence
public import JacobsthalLogGain.FixedTransfer

@[expose] public section

namespace LogGain.GeneralK
open Filter Asymptotics FixedTransfer

private theorem removed_subset (z : ℝ) (x : ℕ) (a : ℕ → ℕ) :
    survivors ⌊z⌋₊ (lengthAt z) a \ survivors x (lengthAt z) a ⊆
    (band z x).biUnion (hits (survivors ⌊z⌋₊ (lengthAt z) a) a) := by
  classical
  intro n hn
  obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hn
  obtain ⟨hI,hsmall⟩ := mem_survivors.mp hs
  change n ∉ survivors x (lengthAt z) a at ht
  simp only [mem_survivors, hI, true_and, not_forall,
    not_not] at ht
  obtain ⟨p,hprange,hprime,hit⟩ := ht
  have hpbig : ⌊z⌋₊ < p := by
    by_contra! h
    exact hsmall p (Finset.mem_range.mpr (by omega)) hprime hit
  apply Finset.mem_biUnion.mpr
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpbig,?_⟩,hprime⟩,
    Finset.mem_filter.mpr ⟨hs,hit⟩⟩
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hprange)

/-- Track the mass *remaining*, so subsequent large divisor primes can be removed. -/
theorem retained_of_fixed_estimates {κ ε c P : ℝ} (hk : 0 < κ) (hk1 : κ ≤ 1)
    (he : 0 < ε) (hp : 0 ≤ P) (hcore : BaseAt c) (hcap : CapAt P) :
    Retained κ (c-P*(κ+ε)) := by
  classical
  have ll := (tendsto_rpow_atTop hk).comp Real.tendsto_log_atTop
  filter_upwards [hcore,hcap,ExactMass.sharp_mass κ ε hk he,
    eventually_gt_atTop (Real.exp 1),ll.eventually_ge_atTop 2] with z hb hc hs hz hpow
  intro a
  let L := Real.log z
  let X := z*L^κ
  let x := ⌊X⌋₊
  let s := survivors ⌊z⌋₊ (lengthAt z) a
  let t := survivors x (lengthAt z) a
  have hzpos := (Real.exp_pos 1).trans hz
  have hL : 1 < L := by simpa [L] using Real.log_lt_log (Real.exp_pos 1) hz
  have hLp : 0 < L := by linarith
  have hxpos : 0 ≤ X := mul_nonneg hzpos.le (Real.rpow_nonneg hLp.le _)
  have hzx : z ≤ (x:ℝ) := by
    change 2 ≤ L^κ at hpow
    have hfloor := Nat.lt_floor_add_one X
    have hzone := Real.add_one_le_exp (1:ℝ)
    dsimp [X] at hfloor
    change z ≤ (⌊X⌋₊:ℝ)
    nlinarith [mul_le_mul_of_nonneg_left hpow hzpos.le]
  have hx : (x:ℝ) ≤ z*L^κ := Nat.floor_le hxpos
  have hxwide : (x:ℝ) ≤ z*Real.log z := calc
    _ ≤ z*L^κ := hx
    _ ≤ z*L^(1:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL.le hk1) hzpos.le
    _ = z*Real.log z := by rw [Real.rpow_one]
  let A := P*((lengthAt z:ℝ)/L)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hnat : (s \ t).card ≤ ∑ p ∈ band z x, (hits s a p).card :=
    (Finset.card_le_card (removed_subset z x a)).trans Finset.card_biUnion_le
  have hreal : ((s \ t).card:ℝ) ≤ ∑ p ∈ band z x, ((hits s a p).card:ℝ) := by exact_mod_cast hnat
  have hsum : ((s \ t).card:ℝ) ≤ A*((κ+ε)*Real.log L/L) := calc
    _ ≤ _ := hreal
    _ ≤ ∑ p ∈ band z x, A*(p:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp'
      obtain ⟨hpI,hppr⟩ := Finset.mem_filter.mp hp'
      obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hpI
      exact hc a p hppr (Nat.lt_of_floor_lt hl) ((by exact_mod_cast hu : (p:ℝ) ≤ x).trans hxwide)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs x hzx hx) hA
  have hc' := hb a
  change c*Real.log L*((lengthAt z:ℝ)/L^2) ≤ (s.card:ℝ) at hc'
  have hcard : (s.card:ℝ) ≤ ((s \ t).card:ℝ)+(t.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s:=s) (t:=t))
  change (c-P*(κ+ε))*Real.log L*((lengthAt z:ℝ)/L^2) ≤ (t.card:ℝ)
  dsimp only [A] at hsum
  ring_nf at hsum hc' ⊢
  linarith

theorem signed_fixed_of_estimates {κ ε c P : ℝ} (hk : 0 < κ) (hk1 : κ ≤ 1)
    (he : 0 < ε) (hp : 0 ≤ P) (margin : P*(κ+ε) < c)
    (hcore : BaseAt c) (hcap : CapAt P) :
    (fun k : ℕ => (jacobsthalFunction k:ℝ)) =O[atTop]
      (fun k : ℕ => (k:ℝ)^2/(Real.log k)^(2*κ)) :=
  signed_fixed_gain hk hk1 (sub_pos.mpr margin)
    (retained_of_fixed_estimates hk hk1 he hp hcore hcap)
    LogGain.ProgressionBridge.padded_progression_estimate

end LogGain.GeneralK

