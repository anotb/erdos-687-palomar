/-
Copyright 2026 The Formal Conjectures Authors (covering and Jacobsthal definitions).
Copyright 2026 Rahil Banthia (adaptation). Released under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a quantitative survivor count to the two interval bounds

The survivor estimate uses zero-based intervals. We translate the excluded
classes by one for the covering problem and by the signed starting point
for the Jacobsthal problem.
-/
@[expose] public section
namespace PrimeCovering
open Filter Asymptotics

/-- The chosen classes modulo the primes up to `x` cover every position from 1 to `y`. -/
def Covered (x y : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p]

/-- The greatest length of a covered interval for a given prime cutoff. -/
noncomputable def Y (x : ℕ) : ℕ := sSup {y : ℕ | Covered x y}

/-- Every signed interval of length `m` meets the integers coprime to each positive
modulus with at most `k` distinct prime factors. -/
def IsJacobsthalBound (k m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n

/-- The least interval length with this uniform coprimality property. -/
noncomputable def h (k : ℕ) : ℕ := sInf {m : ℕ | IsJacobsthalBound k m}

open Finset
open scoped Classical

/-- Uniform survivor count for arbitrary finite sets of primes. -/
def SurvivorBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
    (k : ℝ)^2 * Real.exp (-c * Real.log (Real.log k)^2) ≤ (m : ℝ) →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≤ k → ∀ r : ℕ → ℕ,
    c * (m : ℝ) * Real.log (Real.log m)^2 / Real.log m^2 ≤
      (((range m).filter fun n => ∀ p ∈ P, n % p ≠ r p % p).card : ℝ)

open Real

private theorem log_nat_limit : Tendsto (fun k : ℕ => log k) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem loglog_nat_limit : Tendsto (fun k : ℕ => log (log k)) atTop atTop :=
  tendsto_log_atTop.comp log_nat_limit

/-- Halving the exponent coefficient absorbs rounding the length down.
The original threshold eventually exceeds the number of allowed primes. -/
private theorem rounded_length {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, k ≤ m ∧
      (k : ℝ)^2 * exp (-c * log (log k)^2) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ (k : ℝ)^2 * exp (-(c/2) * log (log k)^2) := by
  have small := (isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp log_nat_limit
  have grows : Tendsto (fun k : ℕ => c / 2 * log (log k)^2) atTop atTop := by
    simpa only [sq] using
      (loglog_nat_limit.atTop_mul_atTop₀ loglog_nat_limit).const_mul_atTop (half_pos hc)
  filter_upwards [eventually_ge_atTop 1, log_nat_limit.eventually_gt_atTop 0,
    small.eventually_le_const (show (0 : ℝ) < 1 / c by positivity),
    grows.eventually_ge_atTop 1] with k hk hl hs hg
  change log (log k)^2 / log k ≤ 1 / c at hs
  let A := (k : ℝ)^2 * exp (-c * log (log k)^2)
  let B := (k : ℝ)^2 * exp (-(c/2) * log (log k)^2)
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := zero_lt_one.trans_le hk'
  have hA : (k : ℝ) ≤ A := by
    have hcost := (div_le_div_iff₀ hl hc).mp hs
    have heq : A = exp (2 * log k - c * log (log k)^2) := by
      rw [sub_eq_add_neg, exp_add, two_mul, exp_add, exp_log hk0, ← neg_mul, ← sq]
    rw [heq]
    exact (exp_log hk0).symm.le.trans (exp_le_exp.mpr (by linarith only [hl, hcost]))
  have hB : A + 1 ≤ B := by
    calc
      A + 1 ≤ A + A := add_le_add_right (hk'.trans hA) _
      _ = A * 2 := (mul_two _).symm
      _ ≤ A * exp (c/2 * log (log k)^2) := by
        apply mul_le_mul_of_nonneg_left _ (hk0.le.trans hA)
        exact le_trans (by linarith only [hg]) (Real.add_one_le_exp _)
      _ = B := by
        unfold A B
        rw [mul_assoc, ← exp_add]
        congr 2
        ring
  have hfloor : A ≤ (⌊B⌋₊ : ℝ) := by linarith only [hB, Nat.lt_floor_add_one B]
  exact ⟨⌊B⌋₊, Nat.cast_le.mp (hA.trans hfloor), hfloor, Nat.floor_le (by unfold B; positivity)⟩

/-- At the rounded length, the count is strictly positive. Integer residues
allow the two applications to choose their own interval origins. -/
private theorem avoiding_of (hS : SurvivorBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∃ m : ℕ,
      (m : ℝ) ≤ (k : ℝ)^2 * exp (-c * log (log k)^2) ∧
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≤ k → ∀ b : ℕ → ℤ,
        ∃ i : ℕ, i < m ∧ ∀ p ∈ P, ¬ b p ≡ (i : ℤ) [ZMOD p] := by
  obtain ⟨c, hc, surv⟩ := hS
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [surv, rounded_length hc, eventually_gt_atTop 0,
    log_nat_limit.eventually_gt_atTop 1] with k hs hr hk hl
  obtain ⟨m, hkm, hmin, hmax⟩ := hr
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (hk.trans_le hkm)
  have hlog : 1 < log m := hl.trans_le
    (log_le_log (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr hkm))
  have hpos : 0 < c * (m : ℝ) * log (log m)^2 / log m^2 :=
    div_pos (mul_pos (mul_pos hc hm) (sq_pos_of_pos (log_pos hlog)))
      (sq_pos_of_pos (zero_lt_one.trans hlog))
  refine ⟨m, hmax, ?_⟩
  intro P hP hcard b
  let r := fun p : ℕ => (b p % (p : ℤ)).toNat
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (hpos.trans_le (hs m hmin P hP hcard r)))
  obtain ⟨hi, ha⟩ := Finset.mem_filter.mp hi
  refine ⟨i, Finset.mem_range.mp hi, ?_⟩
  intro p hp hit
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (hP p hp).ne_zero
  have he : (r p : ℤ) = b p % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hp0)
  apply ha p hp
  apply Int.natCast_modEq_iff.mp
  rw [he]
  simpa [Int.ModEq] using hit.symm

/-- A squared iterated logarithm in the exponent for the maximal covered length. -/
theorem covering_rate_of (hS : SurvivorBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
      (Y x : ℝ) ≤ (x : ℝ)^2 * Real.exp (-c * Real.log (Real.log x)^2) := by
  obtain ⟨c, hc, avoid⟩ := avoiding_of hS
  refine ⟨c, hc, ?_⟩
  filter_upwards [avoid] with x hx
  obtain ⟨m, hm, hsurv⟩ := hx
  suffices Y x ≤ m from (Nat.cast_le.mpr this).trans hm
  have h0 : Covered x 0 := ⟨fun _ => 0, by simp⟩
  apply csSup_le ⟨0, h0⟩
  rintro y ⟨a, cover⟩
  by_contra! hlong
  let P := (Finset.Icc 1 x).filter Nat.Prime
  have hcard : P.card ≤ x := by
    exact (Finset.card_filter_le ..).trans (by simp)
  obtain ⟨i, hi, havoid⟩ := hsurv P (fun _ hp => (mem_filter.mp hp).2) hcard
    (fun p => (a p : ℤ) - 1)
  obtain ⟨p, hpx, hp, hit⟩ := cover (i+1) (mem_Icc.mpr ⟨by omega, by omega⟩)
  apply havoid p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, hpx⟩, hp⟩)
  simpa using (Int.natCast_modEq_iff.mpr hit.symm).sub_right 1

/-- A squared iterated logarithm in the exponent for signed intervals. -/
theorem jacobsthal_rate_of (hS : SurvivorBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      (h k : ℝ) ≤ (k : ℝ)^2 * Real.exp (-c * Real.log (Real.log k)^2) := by
  obtain ⟨c, hc, avoid⟩ := avoiding_of hS
  refine ⟨c, hc, ?_⟩
  filter_upwards [avoid] with k hk
  obtain ⟨m, hm, hsurv⟩ := hk
  suffices IsJacobsthalBound k m from
    (Nat.cast_le.mpr (show h k ≤ m from Nat.sInf_le this)).trans hm
  intro n hn hcard a
  obtain ⟨i, hi, havoid⟩ := hsurv n.primeFactors
    (fun _ hp => (Nat.mem_primeFactors.mp hp).1) hcard (fun _ => -a)
  refine ⟨i, hi, ?_⟩
  by_contra bad
  obtain ⟨p, hp, hpi, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  apply havoid p ((Nat.mem_primeFactors_of_ne_zero hn.ne').mpr ⟨hp, hpn⟩)
  apply Int.modEq_iff_dvd.mpr
  simpa [sub_neg_eq_add, add_comm] using (Int.natCast_dvd.mpr hpi : (p : ℤ) ∣ a + i)

private theorem fixed_power {f : ℕ → ℕ}
    (rate : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      (f k : ℝ) ≤ (k : ℝ)^2 * exp (-c * log (log k)^2)) (a : ℝ) :
    (fun k : ℕ ↦ (f k : ℝ)) =O[atTop] (fun k : ℕ ↦ (k : ℝ)^2 / (log k)^a) := by
  obtain ⟨c, hc, hr⟩ := rate
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [hr, log_nat_limit.eventually_gt_atTop 1,
    loglog_nat_limit.eventually_ge_atTop (a / c)] with k hk hl ha
  have hL : 0 < log k := zero_lt_one.trans hl
  have hpow : exp (-c * log (log k)^2) ≤ ((log k)^a)⁻¹ := by
    rw [Real.rpow_def_of_pos hL, ← exp_neg, neg_mul]
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp ha) (log_pos hl).le
    linarith only [h]
  have hright : 0 ≤ (k : ℝ)^2 / (log k)^a :=
    div_nonneg (sq_nonneg _) (Real.rpow_nonneg hL.le _)
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hright, div_eq_mul_inv]
  exact hk.trans (mul_le_mul_of_nonneg_left hpow (sq_nonneg _))

/-- The maximal covering length has a fixed logarithmic saving beyond the square of the logarithm. -/
theorem covering_bound_of (hS : SurvivorBound) :
    (fun x : ℕ ↦ (Y x : ℝ)) =O[atTop]
      (fun x : ℕ ↦ (x : ℝ)^2 / (Real.log x)^(2 + (1/8 : ℝ))) :=
  fixed_power (covering_rate_of hS) _

/-- The maximal Jacobsthal function admits the same fixed logarithmic saving. -/
theorem jacobsthal_bound_of (hS : SurvivorBound) :
    (fun k : ℕ ↦ (h k : ℝ)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)^2 / (Real.log k)^(1/8 : ℝ)) :=
  fixed_power (jacobsthal_rate_of hS) _

end PrimeCovering
