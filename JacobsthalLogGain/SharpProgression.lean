/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.SharpSelberg
public import Mathlib.Data.Int.GCD

@[expose] public section

namespace LogGain.ProgressionBridge
open Filter Real

private theorem sharp_progression_residues {k p r : ℕ} (hp : p.Prime) (hkp : k < p)
    (a : ℕ → ℕ) : ∃ b : ℕ → ℕ, ∀ q, q.Prime → q ≤ k → ∀ j,
    j ≡ b q [MOD q] → (r+p*j) ≡ a q [MOD q] := by
  classical
  have ex : ∀ q, ∃ u : ℕ, q.Prime → q ≤ k → ∀ j,
      j ≡ u [MOD q] → (r+p*j) ≡ a q [MOD q] := by
    intro q
    by_cases hh : q.Prime ∧ q ≤ k
    · have hcop := (Nat.coprime_primes hp hh.1).mpr (by omega : p ≠ q)
      obtain ⟨inv, _, hinv⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hcop hh.1.ne_zero
      have hi : p*inv ≡ 1 [MOD q] := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hh.1.one_lt] using hinv
      let d := q - r%q + a q
      refine ⟨inv*d, ?_⟩
      intro _ _ j hj
      have hmul : p*j ≡ d [MOD q] :=
        (hj.mul_left p).trans (by simpa [Nat.mul_assoc] using hi.mul_right d)
      have h := (Nat.mod_modEq r q).symm.add hmul
      have hd : r%q + d = q + a q := by
        dsimp [d]
        have := Nat.mod_lt r hh.1.pos
        omega
      rw [hd] at h
      exact h.trans (by simp [Nat.ModEq])
    · exact ⟨0, fun hq hqk => (hh ⟨hq,hqk⟩).elim⟩
  choose b hb using ex
  exact ⟨b,hb⟩

private theorem sharp_hit_card_le {N k p : ℕ} (hp : p.Prime) (hkp : k < p) (a : ℕ → ℕ) :
    ∃ b, (hits (survivors k N a) a p).card ≤ (shortBoard (N/p+1) k b).card := by
  obtain ⟨b,hb⟩ := sharp_progression_residues (r := a p % p) hp hkp a
  refine ⟨b, Finset.card_le_card_of_injOn (fun m : ℕ => m/p) ?_ ?_⟩
  · intro m hm
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hm
    obtain ⟨hI,havoid⟩ := LogGain.mem_survivors.mp hs
    refine mem_shortBoard.mpr ⟨Nat.lt_succ_of_le
        (Nat.div_le_div_right (Finset.mem_Icc.mp hI).2),?_⟩
    intro q hq hprime hbad
    have hit := hb q hprime (by have := Finset.mem_range.mp hq; omega) (m/p) hbad
    have hdecomp := Nat.mod_add_div m p
    rw [he] at hdecomp
    rw [hdecomp] at hit
    exact havoid q hq hprime hit
  · intro m hm v hv he
    obtain ⟨_,hm'⟩ := Finset.mem_filter.mp hm
    obtain ⟨_,hv'⟩ := Finset.mem_filter.mp hv
    change m/p = v/p at he
    have h1 := Nat.mod_add_div m p
    have h2 := Nat.mod_add_div v p
    rw [hm', he] at h1
    rw [hv'] at h2
    exact h1.symm.trans h2


private theorem eventual_log_frac : ∀ᶠ z : ℝ in atTop,
    2*(log z)^3 ≤ z^(1/100:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop 3 (show (0:ℝ) < 1/100 by norm_num)).bound
      (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with z hh hz
  change ‖log z ^ (3:ℝ)‖ ≤ _ * ‖z ^ (1/100:ℝ)‖ at hh
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hz) 3),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hz) _)] at hh
  linarith

/-- Across the short prime band the progression has asymptotic length N/p and
    logarithm at least 0.99 log z. Combine with the short-board Selberg sieve. -/
theorem sharp_progression_214 :
    ∀ᶠ z : ℝ in atTop, ∀ (a : ℕ → ℕ) (p : ℕ), p.Prime → z < (p : ℝ) →
      (p : ℝ) ≤ z*log z →
      ((hits (survivors ⌊z⌋₊ (lengthAt z) a) a p).card : ℝ) ≤
        ((214/100:ℝ) * ((lengthAt z : ℝ) / log z)) * (p:ℝ)⁻¹ := by
  obtain ⟨T0,hboard⟩ := eventually_atTop.mp eventually_shortBoard_205
  let b : ℝ := 99/100
  have hb : 0 < b := by norm_num [b]
  have hs := (tendsto_rpow_atTop hb).eventually_ge_atTop (max 100 (T0:ℝ))
  filter_upwards [eventual_log_frac, hs, Real.tendsto_log_atTop.eventually_ge_atTop 2,
      eventually_ge_atTop (4:ℝ)] with z hscale hs hl hz
  intro a p hp hzp hpz
  let L := log z
  let s := z^b
  let N := lengthAt z
  let U := (N:ℝ)/p
  let T := N/p+1
  change max 100 (T0:ℝ) ≤ s at hs
  change 2 ≤ L at hl
  have hzpos : 0 < z := by linarith
  have hLp : 0 < L := by linarith
  have hsp : 0 < s := Real.rpow_pos_of_pos hzpos _
  have hps : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hu : (N:ℝ) ≤ z^2/L^2 := Nat.floor_le (by positivity)
  have heq : s*z^(1/100:ℝ) = z := by
    dsimp [s, b]; rw [← Real.rpow_add hzpos]; norm_num
  have hs100 := (le_max_left 100 (T0:ℝ)).trans hs
  have hlow : z*L*s ≤ (N:ℝ) := by
    have hmul : 2*(z*L*s)*L^2 ≤ z^2 := calc
      _ = (z*s)*(2*L^3) := by ring
      _ ≤ (z*s)*(z^(1/100:ℝ)) := mul_le_mul_of_nonneg_left hscale (mul_nonneg hzpos.le hsp.le)
      _ = _ := by rw [mul_assoc, heq]; ring
    have hprod : 1 ≤ z*L*s := by
      have h1 := mul_le_mul_of_nonneg_left hl hzpos.le
      have h2 := mul_le_mul_of_nonneg_left hs100 (mul_nonneg hzpos.le hLp.le)
      nlinarith
    have hplus : z*L*s+1 ≤ z^2/L^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hLp)).mpr
      exact (mul_le_mul_of_nonneg_right (by linarith : z*L*s+1 ≤ 2*(z*L*s)) (sq_nonneg L)).trans hmul
    have hfl := Nat.lt_floor_add_one (z^2/L^2)
    change z^2/L^2 < (N:ℝ)+1 at hfl
    linarith
  have hUs : s ≤ U := by
    apply (le_div_iff₀ hps).mpr
    simpa [mul_comm,mul_assoc,mul_left_comm] using
      (mul_le_mul_of_nonneg_right hpz hsp.le).trans hlow
  have hTU : (T:ℝ) ≤ (101/100:ℝ)*U := by
    have hh : (T:ℝ) ≤ U+1 := by
      dsimp [T,U]; push_cast
      linarith [Nat.cast_div_le (m:=N) (n:=p) (α:=ℝ)]
    linarith
  have hUT : U ≤ (T:ℝ) := by
    apply (div_le_iff₀ hps).mpr
    have h := (Nat.lt_mul_div_succ N hp.pos).le
    change N ≤ p*T at h
    have hh : (N:ℝ) ≤ (p:ℝ)*(T:ℝ) := by exact_mod_cast h
    linarith
  have hTz : T ≤ ⌊z⌋₊ := by
    apply Nat.le_floor
    have hUz : U ≤ z/2 := by
      apply (div_le_iff₀ hps).mpr
      have hhalf : z^2/L^2 ≤ z/2*z := by
        apply (div_le_iff₀ (sq_pos_of_pos hLp)).mpr
        nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ L^2 by nlinarith) (sq_nonneg z)]
      exact hu.trans (hhalf.trans (mul_le_mul_of_nonneg_left hzp.le (by positivity)))
    linarith
  have hlogT : b*L ≤ log (T:ℝ) := by
    have hg := Real.log_le_log hsp (hUs.trans hUT)
    simpa [s, L, Real.log_rpow hzpos] using hg
  have hlogpos : 0 < log (T:ℝ) := (mul_pos hb hLp).trans_le hlogT
  obtain ⟨r,hr⟩ := sharp_hit_card_le (N:=N) hp (by exact_mod_cast (Nat.floor_lt hzpos.le).mpr hzp) a
  have hT0 : T0 ≤ T := by
    exact_mod_cast ((le_max_right 100 (T0:ℝ)).trans (hs.trans (hUs.trans hUT)))
  have hcap := hboard T hT0 _ r hTz
  have hUpos := hsp.trans_le hUs
  calc
    _ ≤ ((shortBoard T ⌊z⌋₊ r).card : ℝ) := by exact_mod_cast hr
    _ ≤ (41/20:ℝ)*T/log (T:ℝ) := hcap
    _ ≤ (214/100:ℝ)*(U/L) := by
      apply (div_le_iff₀ hlogpos).mpr
      have hh := mul_le_mul_of_nonneg_left hlogT (show 0 ≤ (214/100:ℝ)*(U/L) by positivity)
      have he : (214/100:ℝ)*(U/L)*(b*L) = (214/100:ℝ)*b*U := by field_simp
      rw [he] at hh
      dsimp [b] at hh
      linarith
    _ = _ := by dsimp [U,L,N]; ring

end LogGain.ProgressionBridge
