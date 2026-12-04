/- SPDX-License-Identifier: Apache-2.0 -/
module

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

/-! A logarithmic gain for the primorial interval sieve, conditional on the
quantitative survivor estimate and the short-band deletion estimate specified
below. Both are uniform in the residue assignment. -/
namespace LogGain
open Filter Asymptotics

def covered (x y : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p]

noncomputable def Y (x : ℕ) : ℕ := sSup {y : ℕ | covered x y}

noncomputable def lengthAt (z : ℝ) : ℕ := ⌊z^2 / (Real.log z)^2⌋₊

noncomputable def survivors (k l : ℕ) (a : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 l).filter fun m =>
    ∀ p ∈ Finset.range (k+1), p.Prime → m % p ≠ a p % p

@[simp] theorem mem_survivors {m k l : ℕ} {a : ℕ → ℕ} :
    m ∈ survivors k l a ↔ m ∈ Finset.Icc 1 l ∧
      ∀ p ∈ Finset.range (k+1), p.Prime → m % p ≠ a p % p := by
  classical
  simp only [survivors, Finset.mem_filter]

/- Theorem 1.2 of the Jacobsthal manuscript and Mertens' estimate. -/
def CoreEstimate : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
    c * Real.log (Real.log z) * ((lengthAt z : ℝ) / (Real.log z)^2)
      ≤ ((survivors ⌊z⌋₊ (lengthAt z) a).card : ℝ)

/- Union bound on survivors lost to primes in (z,x]. The constant C is
independent of κ. The onset of the estimate may depend on κ. -/
def TailEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 →
    ∀ᶠ z : ℝ in atTop, ∀ x : ℕ, z ≤ x → (x : ℝ) ≤ z*(Real.log z)^κ →
    ∀ a : ℕ → ℕ,
    (((survivors ⌊z⌋₊ (lengthAt z) a) \ (survivors x (lengthAt z) a)).card : ℝ)
      ≤ C * (1 + κ * Real.log (Real.log z)) * ((lengthAt z : ℝ) / (Real.log z)^2)

noncomputable def band (z : ℝ) (x : ℕ) : Finset ℕ := (Finset.Ioc ⌊z⌋₊ x).filter Nat.Prime

def hits (s : Finset ℕ) (a : ℕ → ℕ) (p : ℕ) : Finset ℕ :=
  s.filter fun m => m % p = a p % p

/-- Upper-bound sieve on a single progression in the small-prime survivors. -/
def ProgressionEstimate : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ, ∀ p : ℕ,
    p.Prime → z < p → (p : ℝ) ≤ z * Real.log z →
      ((hits (survivors ⌊z⌋₊ (lengthAt z) a) a p).card : ℝ)
        ≤ (A * ((lengthAt z : ℝ) / Real.log z)) * (p : ℝ)⁻¹

/-- Thin-band upper bound for prime reciprocal sums. In particular the
    implied constant must not grow as κ goes to zero. -/
def PrimeMassEstimate : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 →
    ∀ᶠ z : ℝ in atTop, ∀ x : ℕ, z ≤ x → (x : ℝ) ≤ z * (Real.log z)^κ →
      (∑ p ∈ band z x, (p : ℝ)⁻¹) ≤ D * (1 + κ * Real.log (Real.log z)) / Real.log z

theorem tail_of_progression_and_prime_mass (prog : ProgressionEstimate)
    (mass : PrimeMassEstimate) : TailEstimate := by
  classical
  obtain ⟨A,hA,hprog⟩ := prog
  obtain ⟨D,hD,hmass⟩ := mass
  refine ⟨A*D, mul_pos hA hD, ?_⟩
  intro κ hk hk1
  filter_upwards [hprog,hmass κ hk hk1,eventually_ge_atTop (Real.exp 1)] with z hpr hma hz
  intro x hzx hx a
  have hzp := (Real.exp_pos 1).trans_le hz
  have hlog : 1 ≤ Real.log z := (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1) hz
  have hlp : 0 < Real.log z := by linarith
  let s := survivors ⌊z⌋₊ (lengthAt z) a
  let t := survivors x (lengthAt z) a
  have hsub : s \ t ⊆ (band z x).biUnion (hits s a) := by
    intro n hn
    obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hI,hsmall⟩ := mem_survivors.mp hs
    change n ∉ survivors x (lengthAt z) a at ht
    simp only [mem_survivors, hI, true_and, not_forall, not_not] at ht
    obtain ⟨p,hprange,hprime,hit⟩ := ht
    have hpbig : ⌊z⌋₊ < p := by
      by_contra! h
      exact hsmall p (Finset.mem_range.mpr (by omega)) hprime hit
    apply Finset.mem_biUnion.mpr
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpbig,?_⟩,hprime⟩,
      Finset.mem_filter.mpr ⟨hs,hit⟩⟩
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hprange)
  have hup : (s \ t).card ≤ ∑ p ∈ band z x, (hits s a p).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hxlog : (x : ℝ) ≤ z * Real.log z := by
    calc (x : ℝ) ≤ z*(Real.log z)^κ := hx
      _ ≤ z*(Real.log z)^(1:ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hlog hk1) hzp.le
      _ = _ := by rw [Real.rpow_one]
  let d := A * ((lengthAt z : ℝ) / Real.log z)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hraw : (↑(s \ t).card : ℝ) ≤ ∑ p ∈ band z x, ((hits s a p).card : ℝ) := by
    exact_mod_cast hup
  calc (↑(s \ t).card : ℝ)
      ≤ ∑ p ∈ band z x, ((hits s a p).card : ℝ) := hraw
    _ ≤ ∑ p ∈ band z x, d*(p:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      have hpb := Finset.mem_filter.mp hp
      obtain ⟨hpl,hpu⟩ := Finset.mem_Ioc.mp hpb.1
      exact hpr a p hpb.2 (Nat.lt_of_floor_lt hpl) ((by exact_mod_cast hpu : (p:ℝ) ≤ x).trans hxlog)
    _ = d * ∑ p ∈ band z x, (p:ℝ)⁻¹ := (Finset.mul_sum ..).symm
    _ ≤ d * (D*(1+κ*Real.log (Real.log z))/Real.log z) := mul_le_mul_of_nonneg_left (hma x hzx hx) hd
    _ = _ := by dsimp [d]; ring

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

private theorem eventually_protected (base : CoreEstimate) (tail : TailEstimate) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ᶠ z : ℝ in atTop, ∀ x : ℕ,
     z ≤ x → (x : ℝ) ≤ z*(Real.log z)^κ → (Y x : ℝ) ≤ z^2/(Real.log z)^2 := by
  classical
  obtain ⟨c,hc,hbase⟩ := base
  obtain ⟨C,hC,htail⟩ := tail
  let κ := min 1 (c/(2*C))
  have hk : 0 < κ := lt_min (by norm_num) (by positivity)
  have hk1 : κ ≤ 1 := min_le_left _ _
  have hck : κ * (2*C) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨κ,hk,hk1,?_⟩
  have hinf := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hbase, htail κ hk hk1, eventually_ge_atTop (2 : ℝ),
      hinf.eventually_gt_atTop (2*C / c)] with z hb ht hz hl
  change 2*C / c < Real.log (Real.log z) at hl
  have hlpos : 0 < Real.log (Real.log z) := (by positivity : 0 < 2*C/c).trans hl
  have hlz := Real.log_pos (by linarith : 1 < z)
  have hzpos : 0 < z := by linarith
  have hfloor : 1 ≤ lengthAt z := by
    apply Nat.le_floor
    apply (le_div_iff₀ (sq_pos_of_pos hlz)).mpr
    simp only [Nat.cast_one, one_mul]
    exact pow_le_pow_left₀ hlz.le (Real.log_le_self hzpos.le) 2
  have hfactor : 0 < (lengthAt z : ℝ) / (Real.log z)^2 := by positivity
  have hcoeff : C*(1+κ*Real.log (Real.log z)) < c*Real.log (Real.log z) := by
    have hla := (div_lt_iff₀ hc).mp hl
    nlinarith [mul_le_mul_of_nonneg_right hck hlpos.le]
  intro x hzx hx
  have ybound := Y_le_of_survivors (x := x) (l := lengthAt z) (by
    intro a
    by_contra hempty
    have hh := Finset.not_nonempty_iff_eq_empty.mp hempty
    have hh' := ht x hzx hx a
    rw [hh, Finset.sdiff_empty] at hh'
    exact (not_lt_of_ge (le_trans (hb a) hh')) (mul_lt_mul_of_pos_right hcoeff hfactor))
  exact (by exact_mod_cast ybound : (Y x : ℝ) ≤ lengthAt z).trans
    (Nat.floor_le (by positivity : 0 ≤ z^2/(Real.log z)^2))

-- Parametrize every sufficiently large x by x=z(log z)^κ via the intermediate
-- value theorem. The cutoff z may be real in the quantitative hypotheses.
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

theorem fixed_log_gain (base : CoreEstimate) (tail : TailEstimate) :
    ∃ δ : ℝ, 0 < δ ∧
      (fun x : ℕ => (Y x : ℝ)) =O[atTop]
        (fun x : ℕ => (x : ℝ)^2 / (Real.log (x : ℝ))^(2+δ)) := by
  obtain ⟨κ,hk,hk1,hprotect⟩ := eventually_protected base tail
  obtain ⟨Z,hZ⟩ := eventually_atTop.1 hprotect
  refine ⟨2*κ,by positivity,Asymptotics.IsBigO.of_bound (2^(2+2*κ) : ℝ) ?_⟩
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


theorem fixed_log_gain_of_estimates (base : CoreEstimate)
    (prog : ProgressionEstimate) (mass : PrimeMassEstimate) :
    ∃ δ : ℝ, 0 < δ ∧ (fun x : ℕ => (Y x : ℝ)) =O[atTop]
      (fun x : ℕ => (x : ℝ)^2 / (Real.log (x : ℝ))^(2+δ)) :=
  fixed_log_gain base (tail_of_progression_and_prime_mass prog mass)

end LogGain
