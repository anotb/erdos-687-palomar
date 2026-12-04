/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.ThinPrimeMass

@[expose] public section

/-! Quantitative transfer using the sharp harmonic mass of a logarithmic prime band. -/
namespace LogGain.FixedTransfer
open Filter Asymptotics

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

private theorem Y_le_of_survivors {x l : ℕ} (h : ∀ a, (survivors x l a).Nonempty) :
    Y x ≤ l := by
  have bound (y : ℕ) (hy : covered x y) : y ≤ l := by
    obtain ⟨a,ha⟩ := hy
    obtain ⟨m,hm⟩ := h a
    obtain ⟨hI,havoid⟩ := mem_survivors.mp hm
    obtain ⟨hm1,hml⟩ := Finset.mem_Icc.mp hI
    by_contra! hly
    obtain ⟨p,hpx,hp,hit⟩ := ha m (Finset.mem_Icc.mpr ⟨hm1,by omega⟩)
    exact havoid p (Finset.mem_range.mpr (by omega)) hp hit
  apply csSup_le _ bound
  refine ⟨0, fun _ => 0, ?_⟩
  simp

private theorem eventually_parameterized {κ : ℝ} (hk : 0 < κ) (Z : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∃ z : ℝ, Z ≤ z ∧ 1 ≤ Real.log z ∧ 0 < z ∧
      z ≤ x ∧ (x : ℝ) = z*(Real.log z)^κ := by
  let s := max Z (Real.exp 1)
  let f := fun t : ℝ => t*(Real.log t)^κ
  have hs : 0 < s := (Real.exp_pos 1).trans_le (le_max_right _ _)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max s (f s))]
    with x hx
  have hsx : s ≤ x := (le_max_left _ _).trans hx
  have hfs : f s ≤ x := (le_max_right _ _).trans hx
  have hln (t : ℝ) (ht : s ≤ t) : 1 ≤ Real.log t := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans ht)
  have hfx : (x : ℝ) ≤ f x := by
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (hln _ hsx) hk.le)
  have hcont : ContinuousOn f (Set.Icc s (x : ℝ)) := by
    apply continuous_id.continuousOn.mul
    apply (Real.continuous_rpow_const hk.le).comp_continuousOn
    exact Real.continuousOn_log.mono (fun t ht => ne_of_gt (hs.trans_le ht.1))
  obtain ⟨z,⟨hsz,hzx⟩,hz⟩ := intermediate_value_Icc hsx hcont ⟨hfs,hfx⟩
  exact ⟨z,(le_max_left _ _).trans hsz,hln z hsz,hs.trans_le hsz,hzx,hz.symm⟩


private theorem bound_of_protected_band {κ : ℝ} (hk : 0 < κ) (hk1 : κ ≤ 1)
    (hprotect : ∀ᶠ z : ℝ in atTop, ∀ x : ℕ, z ≤ x →
      (x : ℝ) ≤ z*(Real.log z)^κ → (Y x : ℝ) ≤ z^2/(Real.log z)^2) :
    (fun x : ℕ => (Y x : ℝ)) =O[atTop]
      (fun x : ℕ => (x : ℝ)^2 / (Real.log (x : ℝ))^(2+2*κ)) := by
  obtain ⟨Z,hZ⟩ := eventually_atTop.1 hprotect
  refine Asymptotics.IsBigO.of_bound (2^(2+2*κ) : ℝ) ?_
  filter_upwards [eventually_parameterized hk Z] with x hx
  obtain ⟨z,hz,hL,hzp,hzx,he⟩ := hx
  have hY := hZ z hz x hzx he.le
  let L := Real.log z
  have hLp : 0 < L := by dsimp [L]; linarith
  have hlogx : Real.log (x : ℝ) = L + κ * Real.log L := by
    rw [he, Real.log_mul hzp.ne' (Real.rpow_pos_of_pos hLp _).ne', Real.log_rpow hLp]
  have hlog2 : Real.log (x : ℝ) ≤ 2*L := by
    rw [hlogx]
    have h0 := Real.log_nonneg hL
    have hl := Real.log_le_sub_one_of_pos hLp
    nlinarith [mul_le_mul_of_nonneg_right hk1 h0]
  have hlogxp : 0 < Real.log (x : ℝ) := by
    rw [hlogx]
    exact add_pos_of_pos_of_nonneg hLp (mul_nonneg hk.le (Real.log_nonneg hL))
  have hexp : 0 ≤ 2+2*κ := by linarith
  have hp := Real.rpow_le_rpow hlogxp.le hlog2 hexp
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hLp.le] at hp
  have hpL : L^(2+2*κ) = L^2 * (L^κ)^2 := by
    rw [Real.rpow_add hLp, show (2:ℝ)*κ=κ*2 by ring, Real.rpow_mul hLp.le]
    norm_num
  rw [hpL] at hp
  have hh : z^2 / L^2 ≤ (2 : ℝ)^(2+2*κ)* ((x:ℝ)^2/(Real.log x)^(2+2*κ)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hLp) (Real.rpow_pos_of_pos hlogxp _)]
    calc z^2 * Real.log (x:ℝ)^(2+2*κ)
          ≤ z^2 * ((2:ℝ)^(2+2*κ)*(L^2*(L^κ)^2)) := mul_le_mul_of_nonneg_left hp (sq_nonneg z)
      _ = (2:ℝ)^(2+2*κ)*(x:ℝ)^2*L^2 := by rw [he]; dsimp [L]; ring
  simpa [Real.norm_of_nonneg (Nat.cast_nonneg (Y x)),
    Real.norm_of_nonneg (div_nonneg (sq_nonneg (x:ℝ)) (Real.rpow_nonneg hlogxp.le _))]
    using hY.trans hh


def BaseAt (c : ℝ) : Prop := ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
  c * Real.log (Real.log z) * ((lengthAt z : ℝ) / (Real.log z)^2)
  ≤ ((survivors ⌊z⌋₊ (lengthAt z) a).card : ℝ)

def CapAt (P : ℝ) : Prop := ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ, ∀ p : ℕ,
  p.Prime → z < p → (p : ℝ) ≤ z * Real.log z →
    ((hits (survivors ⌊z⌋₊ (lengthAt z) a) a p).card : ℝ)
      ≤ (P * ((lengthAt z : ℝ) / Real.log z)) * (p : ℝ)⁻¹

theorem fixed_power {κ ε c P : ℝ} (hk : 0 < κ) (hk1 : κ ≤ 1) (he : 0 < ε)
    (hp : 0 ≤ P) (margin : P*(κ+ε) < c) (hcore : BaseAt c) (hcap : CapAt P) :
    (fun x : ℕ => (Y x : ℝ)) =O[atTop]
      (fun x : ℕ => (x : ℝ)^2 / (Real.log (x : ℝ))^(2+2*κ)) := by
  classical
  apply bound_of_protected_band hk hk1
  filter_upwards [hcore,hcap,ExactMass.sharp_mass κ ε hk he,eventually_gt_atTop (Real.exp 1)] with z hb hc hs hz
  have hzpos := (Real.exp_pos 1).trans hz
  have hL : 1 < Real.log z := by simpa using Real.log_lt_log (Real.exp_pos 1) hz
  have hLpos : 0 < Real.log z := by linarith
  have hLL := Real.log_pos hL
  have hfloor : 1 ≤ lengthAt z := by
    apply Nat.le_floor
    apply (le_div_iff₀ (sq_pos_of_pos hLpos)).mpr
    simp only [Nat.cast_one, one_mul]
    exact pow_le_pow_left₀ hLpos.le (Real.log_le_self hzpos.le) 2
  intro x hzx hx
  have hy := Y_le_of_survivors (x := x) (l := lengthAt z) (by
    intro a
    let s := survivors ⌊z⌋₊ (lengthAt z) a
    let t := survivors x (lengthAt z) a
    change t.Nonempty
    by_contra hempty
    have ht := Finset.not_nonempty_iff_eq_empty.mp hempty
    have hincl : s \ t ⊆ (band z x).biUnion (hits s a) := removed_subset z x a
    rw [ht, Finset.sdiff_empty] at hincl
    have hint : s.card ≤ ∑ p ∈ band z x, (hits s a p).card :=
      (Finset.card_le_card hincl).trans Finset.card_biUnion_le
    have hreal : (s.card : ℝ) ≤ ∑ p ∈ band z x, ((hits s a p).card : ℝ) := by
      exact_mod_cast hint
    let A := P * ((lengthAt z : ℝ) / Real.log z)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hxwide : (x:ℝ) ≤ z * Real.log z := by
      calc _ ≤ z * (Real.log z)^κ := hx
        _ ≤ z * (Real.log z)^(1:ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL.le hk1) hzpos.le
        _ = _ := by rw [Real.rpow_one]
    have hup : (s.card : ℝ) ≤ A * ((κ+ε : ℝ)*Real.log (Real.log z)/Real.log z) := by
      calc (s.card : ℝ) ≤ ∑ p ∈ band z x, ((hits s a p).card : ℝ) := hreal
        _ ≤ ∑ p ∈ band z x, A * (p : ℝ)⁻¹ := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hpI,hpprime⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpz,hpx⟩ := Finset.mem_Ioc.mp hpI
          exact hc a p hpprime (Nat.lt_of_floor_lt hpz) ((by exact_mod_cast hpx : (p:ℝ) ≤ x).trans hxwide)
        _ = A * ∑ p ∈ band z x, (p : ℝ)⁻¹ := (Finset.mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hs x hzx hx) hA
    have hscale : 0 < Real.log (Real.log z) * ((lengthAt z : ℝ) / (Real.log z)^2) := by positivity
    have hlt := mul_lt_mul_of_pos_right
      margin hscale
    have hlo := hb a
    change _ ≤ (s.card : ℝ) at hlo
    dsimp only [A] at hup
    ring_nf at hup hlo hlt
    linarith)
  exact (by exact_mod_cast hy : (Y x : ℝ) ≤ lengthAt z).trans
    (Nat.floor_le (by positivity : 0 ≤ z^2/(Real.log z)^2))


end LogGain.FixedTransfer
