/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.Combined
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Longest interval covered by one class for each of at most k distinct primes.
    The two analytic inputs concern survivors at a primorial cutoff and points in
    arbitrarily large prime progressions within that same initial sieve. -/
namespace LogGain.GeneralK
open Filter Asymptotics

def CoveredBy (k l : ℕ) : Prop :=
  ∃ (P : Finset ℕ) (a : ℕ → ℕ), P.card ≤ k ∧ (∀ p ∈ P, p.Prime) ∧
    ∀ m ∈ Finset.Icc 1 l, ∃ p ∈ P, m % p = a p % p

/-- Maximal covered run plus one, with all choices of the prime set and
    residue classes allowed. Translation of the interval is absorbed in a. -/
noncomputable def H (k : ℕ) : ℕ := sSup {d : ℕ | ∃ l, d = l+1 ∧ CoveredBy k l}

def PaddedProgressionEstimate : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ z : ℝ in atTop, ∀ X : ℝ,
    z ≤ X → X ≤ z * Real.log z → ∀ (a : ℕ → ℕ) (p : ℕ), p.Prime → X < p →
      ((hits (survivors ⌊z⌋₊ (lengthAt z) a) a p).card : ℝ) ≤
        (A*((lengthAt z : ℝ)/Real.log z))*X⁻¹

def Retained (κ c : ℝ) : Prop :=
  ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
    c * Real.log (Real.log z) * ((lengthAt z : ℝ)/(Real.log z)^2) ≤
      ((survivors ⌊z * (Real.log z)^κ⌋₊ (lengthAt z) a).card : ℝ)

theorem retained_of_estimates (base : CoreEstimate) (tail : TailEstimate) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∃ c : ℝ, 0 < c ∧ Retained κ c := by
  classical
  obtain ⟨b,hb,hbase⟩ := base
  obtain ⟨D,hD,htail⟩ := tail
  let κ := min 1 (b/(4*D))
  have hk : 0 < κ := lt_min (by norm_num) (by positivity)
  have hk1 : κ ≤ 1 := min_le_left _ _
  have hkb : κ*(4*D) ≤ b := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨κ,hk,hk1,b/2,by positivity,?_⟩
  have hll := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hp := (tendsto_rpow_atTop hk).comp Real.tendsto_log_atTop
  filter_upwards [hbase,htail κ hk hk1,eventually_ge_atTop (2:ℝ),
    hll.eventually_ge_atTop (4*D/b),hp.eventually_ge_atTop 2] with z h0 ht hz hLg hpow
  change 4*D/b ≤ Real.log (Real.log z) at hLg
  change 2 ≤ (Real.log z)^κ at hpow
  let X := z*(Real.log z)^κ
  have hzpos : 0 < z := by linarith
  have hzX : z ≤ (⌊X⌋₊ : ℝ) := by
    have hXF := Nat.lt_floor_add_one X
    dsimp [X] at hXF
    nlinarith [mul_le_mul_of_nonneg_left hpow hzpos.le]
  have hXpos : 0 ≤ X := mul_nonneg hzpos.le (Real.rpow_nonneg (Real.log_nonneg (by linarith)) κ)
  have hlpos : 0 ≤ Real.log (Real.log z) := (by positivity : 0 ≤ 4*D/b).trans hLg
  have hUnit : D * (1+κ*Real.log (Real.log z)) ≤ (b/2)*Real.log (Real.log z) := by
    have hd := (div_le_iff₀ hb).mp hLg
    nlinarith [mul_le_mul_of_nonneg_right hkb hlpos]
  intro a
  let S := survivors ⌊z⌋₊ (lengthAt z) a
  let U := survivors ⌊X⌋₊ (lengthAt z) a
  have hcard : (S.card:ℝ) ≤ ((S \ U).card : ℝ) + (U.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s:=S) (t:=U))
  have hLoss := ht ⌊X⌋₊ hzX (Nat.floor_le hXpos) a
  change ((S \ U).card : ℝ) ≤ _ at hLoss
  have hN : 0 ≤ ((lengthAt z : ℝ)/(Real.log z)^2) := by positivity
  have hbase' := h0 a
  change _ ≤ (S.card:ℝ) at hbase'
  change _ ≤ (U.card:ℝ)
  linarith [mul_le_mul_of_nonneg_right hUnit hN]

/-- Uniform estimate for the run length after arbitrary further prime divisors. -/
private theorem H_le_of_budget {k x N : ℕ} {K : ℝ}
    (lower : ∀ a : ℕ → ℕ, (k:ℝ)*K < ((survivors x N a).card : ℝ))
    (cap : ∀ (a : ℕ → ℕ) (p : ℕ), p.Prime → x < p →
      ((hits (survivors x N a) a p).card : ℝ) ≤ K) (hK : 0 ≤ K) :
    H k ≤ N ∧ (∀ l, CoveredBy k l → l+1 ≤ N) := by
  classical
  have lengths : ∀ l, CoveredBy k l → l+1 ≤ N := by
    rintro l ⟨P,a,hPk,hprime,hcover⟩
    by_contra! hbad
    have hNl : N ≤ l := by omega
    let S := survivors x N a
    let Q := P.filter (x < ·)
    have hsub : S ⊆ Q.biUnion (hits S a) := by
      intro m hm
      obtain ⟨hI,ha⟩ := LogGain.mem_survivors.mp hm
      obtain ⟨hm1,hmN⟩ := Finset.mem_Icc.mp hI
      obtain ⟨p,hp,hit⟩ := hcover m (Finset.mem_Icc.mpr ⟨hm1,hmN.trans hNl⟩)
      have hxp : x < p := by
        by_contra! hh
        exact ha p (Finset.mem_range.mpr (by omega)) (hprime p hp) hit
      exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hxp⟩,Finset.mem_filter.mpr ⟨hm,hit⟩⟩
    have hn : S.card ≤ ∑ p ∈ Q, (hits S a p).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hqk : Q.card ≤ k := (Finset.card_filter_le ..).trans hPk
    have hsum : (S.card : ℝ) ≤ ∑ p ∈ Q, ((hits S a p).card : ℝ) := by exact_mod_cast hn
    have hup : (S.card : ℝ) ≤ (k:ℝ)*K := calc
      _ ≤ _ := hsum
      _ ≤ ∑ _ ∈ Q, K := Finset.sum_le_sum (fun p hp =>
        cap a p (hprime _ (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2)
      _ = (Q.card:ℝ)*K := by simp
      _ ≤ (k:ℝ)*K := mul_le_mul_of_nonneg_right (by exact_mod_cast hqk) hK
    exact (not_lt_of_ge hup) (lower a)
  refine ⟨csSup_le ?_ ?_,lengths⟩
  · refine ⟨1,0,rfl,∅,fun _ => 0,by simp,by simp,?_⟩
    simp
  · rintro d ⟨l,rfl,hcover⟩
    exact lengths l hcover

private theorem H_at_scale {κ c A z : ℝ} {k : ℕ} (hk : 0 < κ) (hk1 : κ ≤ 1)
    (hA : 0 < A) (hz : 2 ≤ z) (hL : 1 ≤ Real.log z)
    (hkz : (k:ℝ) * Real.log z ≤ 2*(z*(Real.log z)^κ))
    (hgain : 2*A < c*Real.log (Real.log z))
    (hmass : ∀ a : ℕ → ℕ, c*Real.log (Real.log z)*((lengthAt z:ℝ)/(Real.log z)^2)
            ≤ ((survivors ⌊z*(Real.log z)^κ⌋₊ (lengthAt z) a).card : ℝ))
    (hcap : ∀ X : ℝ, z ≤ X → X ≤ z*Real.log z → ∀ (a : ℕ → ℕ) (p : ℕ), p.Prime → X < p →
      ((hits (survivors ⌊z⌋₊ (lengthAt z) a) a p).card : ℝ) ≤
        (A*((lengthAt z : ℝ)/Real.log z))*X⁻¹) :
    H k ≤ lengthAt z ∧ (∀ l, CoveredBy k l → l+1 ≤ lengthAt z) := by
  let L := Real.log z
  let X := z*L^κ
  let N := lengthAt z
  have hzpos : 0 < z := by linarith
  have hLp : 0 < L := by dsimp [L]; linarith
  have hxpos : 0 < X := by dsimp [X]; positivity
  have hzx : z ≤ X := le_mul_of_one_le_right hzpos.le (Real.one_le_rpow hL hk.le)
  have hxz : X ≤ z*L := by
    calc X ≤ z*L^(1:ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hk1) hzpos.le
         _ = _ := by rw [Real.rpow_one]
  have hNpos : 0 < (N:ℝ) := by
    have hN1 : 1 ≤ N := by
      apply Nat.le_floor
      rw [Nat.cast_one,le_div_iff₀ (sq_pos_of_pos hLp),one_mul]
      exact pow_le_pow_left₀ hLp.le (Real.log_le_self hzpos.le) 2
    exact_mod_cast (show 0 < N by omega)
  let K := (A*((N:ℝ)/L))*X⁻¹
  have hratio : (k:ℝ)*L/X ≤ 2 := (div_le_iff₀ hxpos).mpr hkz
  have hkCap : (k:ℝ)*K ≤ (2*A)*((N:ℝ)/L^2) := calc
    _ = ((k:ℝ)*L/X)*(A*((N:ℝ)/L^2)) := by dsimp only [K]; field_simp
    _ ≤ 2*(A*((N:ℝ)/L^2)) := mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = _ := by ring
  refine H_le_of_budget (x:=⌊X⌋₊) (K:=K) ?_ ?_ (by dsimp [K]; positivity)
  · intro a
    exact hkCap.trans_lt ((mul_lt_mul_of_pos_right hgain (by positivity : 0 < (N:ℝ)/L^2)).trans_le (hmass a))
  · intro a p hp hxp
    have hsub : hits (survivors ⌊X⌋₊ N a) a p ⊆ hits (survivors ⌊z⌋₊ N a) a p := by
      intro m hm
      obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hm
      obtain ⟨hI,havoid⟩ := LogGain.mem_survivors.mp hm
      refine Finset.mem_filter.mpr ⟨LogGain.mem_survivors.mpr ⟨hI,?_⟩,hr⟩
      intro q hq hpr
      exact havoid q (Finset.mem_range.mpr (by have := Finset.mem_range.mp hq; have := Nat.floor_mono hzx; omega)) hpr
    exact (by exact_mod_cast Finset.card_le_card hsub :
      ((hits (survivors ⌊X⌋₊ N a) a p).card : ℝ) ≤ ((hits (survivors ⌊z⌋₊ N a) a p).card:ℝ)).trans
      (hcap X hzx hxz a p hp (Nat.lt_of_floor_lt hxp))

theorem uniform_run_bound {κ c : ℝ} (hk : 0 < κ) (hk1 : κ ≤ 1) (hc : 0 < c)
    (ret : Retained κ c) (padded : PaddedProgressionEstimate) :
    ∀ᶠ k : ℕ in atTop,
      (H k : ℝ) ≤ (k:ℝ)^2/(Real.log k)^(2*κ) ∧
      ∀ l, CoveredBy k l → ((l+1:ℕ):ℝ) ≤ (k:ℝ)^2/(Real.log k)^(2*κ) := by
  obtain ⟨A,hA,hpad⟩ := padded
  obtain ⟨Z₁,hZ₁⟩ := eventually_atTop.mp ret
  obtain ⟨Z₂,hZ₂⟩ := eventually_atTop.mp hpad
  let realNat := (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop)
  have hloglog := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp realNat)).eventually_gt_atTop (2*A/c)
  filter_upwards [realNat.eventually_ge_atTop (max (max Z₁ Z₂) (Real.exp 1)),
    hloglog] with k hlarge hll
  change 2*A/c < Real.log (Real.log (k:ℝ)) at hll
  let t : ℝ := k
  let L := Real.log t
  let z := t*L^(1-κ)
  have htE : Real.exp 1 ≤ t := (le_max_right _ _).trans hlarge
  have ht2 : 2 ≤ t := (by linarith [Real.add_one_le_exp (1:ℝ)] : 2 ≤ Real.exp 1).trans htE
  have ht : 0 < t := by linarith
  have hL : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos _) htE
  have hLp : 0 < L := by linarith
  have h1k : 0 ≤ 1-κ := by linarith
  have htz : t ≤ z := le_mul_of_one_le_right ht.le (Real.one_le_rpow hL h1k)
  have hzp : 0 < z := ht.trans_le htz
  have hLz : L ≤ Real.log z := Real.log_le_log ht htz
  have hlogz : Real.log z = L + (1-κ)*Real.log L := by
    dsimp only [z]; rw [Real.log_mul ht.ne' (Real.rpow_pos_of_pos hLp _).ne',Real.log_rpow hLp]
  have hlog2 : Real.log z ≤ 2*L := by
    rw [hlogz]
    have hb := mul_le_mul_of_nonneg_right (show 1-κ ≤ 1 by linarith) (Real.log_nonneg hL)
    nlinarith [Real.log_le_sub_one_of_pos hLp]
  have hkadd : L^(1-κ)*L^κ = L := by rw [← Real.rpow_add hLp,sub_add_cancel,Real.rpow_one]
  have hXL : t*L ≤ z*(Real.log z)^κ := calc
    _ = z*L^κ := by dsimp only [z]; rw [mul_assoc,hkadd]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLp.le hLz hk.le) hzp.le
  have hbud : t*Real.log z ≤ 2*(z*(Real.log z)^κ) := by
    have := mul_le_mul_of_nonneg_left hlog2 ht.le
    nlinarith
  have hg0 := (div_lt_iff₀ hc).mp hll
  have hg : 2*A < c*Real.log (Real.log z) := by
    have := mul_le_mul_of_nonneg_left (Real.log_le_log hLp hLz) hc.le
    change 2*A < L.log*c at hg0
    linarith
  have hzw1 : Z₁ ≤ z := (le_max_left _ _).trans ((le_max_left _ _).trans (hlarge.trans htz))
  have hzw2 : Z₂ ≤ z := (le_max_right _ _).trans ((le_max_left _ _).trans (hlarge.trans htz))
  have hH := H_at_scale (k:=k) hk hk1 hA (ht2.trans htz) (hL.trans hLz)
    hbud hg (hZ₁ z hzw1) (hZ₂ z hzw2)
  have hNs : (lengthAt z:ℝ) ≤ z^2/(Real.log z)^2 := Nat.floor_le (by positivity)
  have hx : z^2/(Real.log z)^2 ≤ t^2/L^(2*κ) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos (hLp.trans_le hLz)) (Real.rpow_pos_of_pos hLp _)).mpr
    have he : L^(2*κ) = (L^κ)^2 := by
      rw [mul_comm (2:ℝ) κ,Real.rpow_mul hLp.le]; norm_num
    rw [he,← mul_pow]
    have he2 : z * L^κ = t*L := by dsimp only [z]; rw [mul_assoc,hkadd]
    rw [he2,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLp.le hLz 2) (sq_nonneg t)
  refine ⟨(by exact_mod_cast hH.1 : (H k:ℝ) ≤ lengthAt z).trans (hNs.trans hx),?_⟩
  intro l hl
  exact (by exact_mod_cast hH.2 l hl : ((l+1:ℕ):ℝ) ≤ lengthAt z).trans (hNs.trans hx)

theorem general_fixed_gain {κ c : ℝ} (hk : 0 < κ) (hk1 : κ ≤ 1) (hc : 0 < c)
    (ret : Retained κ c) (padded : PaddedProgressionEstimate) :
    (fun k : ℕ => (H k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ)^2/(Real.log k)^(2*κ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [uniform_run_bound hk hk1 hc ret padded,
      eventually_ge_atTop (1:ℕ)] with k hb hkpos
  have hlog := Real.log_nonneg (by exact_mod_cast hkpos : 1 ≤ (k:ℝ))
  simpa [Real.norm_of_nonneg (Nat.cast_nonneg (H k)), Real.norm_of_nonneg
      (div_nonneg (sq_nonneg (k:ℝ)) (Real.rpow_nonneg hlog _))] using hb.1

theorem general_log_gain (base : CoreEstimate) (prog : ProgressionEstimate)
    (padded : PaddedProgressionEstimate) :
    ∃ δ : ℝ, 0 < δ ∧ (fun k : ℕ => (H k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ)^2/(Real.log k)^δ) := by
  obtain ⟨κ,hk,hk1,c,hc,ret⟩ := retained_of_estimates base
    (tail_of_progression_and_prime_mass prog dyadic_prime_mass)
  exact ⟨2*κ,by positivity,general_fixed_gain hk hk1 hc ret padded⟩

end LogGain.GeneralK
