/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.LogGain
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Int.GCD

@[expose] public section

/-! Pull a single prime progression back to a short board of consecutive indices.
    The board is indexed from zero, as in the upstream uniform upper sieve. -/
namespace LogGain
namespace ProgressionBridge
open Filter Real

noncomputable def shortBoard (T z : ℕ) (a : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (Finset.range T).filter fun j =>
    ∀ q ∈ Finset.range (z+1), q.Prime → j % q ≠ a q % q

@[simp] theorem mem_shortBoard {T z j : ℕ} {a : ℕ → ℕ} :
    j ∈ shortBoard T z a ↔ j < T ∧ ∀ q ∈ Finset.range (z+1), q.Prime → j % q ≠ a q % q := by
  classical
  simp only [shortBoard, Finset.mem_filter, Finset.mem_range]
 
def ShortBoardEstimate : Prop :=
  ∀ T z : ℕ, ∀ a : ℕ → ℕ, T ≤ z →
    ((shortBoard T z a).card : ℝ) ≤ 255 * (1+(T:ℝ)/Real.log (T:ℝ))

private theorem progression_residues {k p r : ℕ} (hp : p.Prime) (hkp : k < p)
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

private theorem hit_card_le {N k p : ℕ} (hp : p.Prime) (hkp : k < p) (a : ℕ → ℕ) :
    ∃ b, (hits (survivors k N a) a p).card ≤ (shortBoard (N/p+1) k b).card := by
  obtain ⟨b,hb⟩ := progression_residues (r := a p % p) hp hkp a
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

private theorem eventual_log_sqrt : ∀ᶠ z : ℝ in atTop,
    2*(Real.log z)^3 ≤ Real.sqrt z := by
  have h := (isLittleO_log_rpow_rpow_atTop 3 (show (0:ℝ) < 1/2 by norm_num)).bound
      (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with z hh hz
  change ‖Real.log z ^ (3:ℝ)‖ ≤ _ at hh
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hz) 3)] at hh
  change _ ≤ _ * ‖z ^ (1/2 : ℝ)‖ at hh
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hh
  linarith

/-- Bound a class for any p at least X, including p beyond the board length.
    Padding the pullback before applying the upper sieve keeps the estimate uniform. -/
theorem padded_of_short_board (upper : ShortBoardEstimate) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ z : ℝ in atTop, ∀ X : ℝ, z ≤ X → X ≤ z*log z →
      ∀ (a : ℕ → ℕ) (p : ℕ), p.Prime → z < (p : ℝ) → X ≤ (p : ℝ) →
      ((hits (survivors ⌊z⌋₊ (lengthAt z) a) a p).card : ℝ) ≤
        (A * ((lengthAt z : ℝ) / log z)) * X⁻¹ := by
  refine ⟨1275, by norm_num, ?_⟩
  filter_upwards [eventual_log_sqrt, Real.tendsto_log_atTop.eventually_ge_atTop 2,
      eventually_ge_atTop (4:ℝ)] with z hscale hlog hz
  intro X hzx hX a p hp hzp hXp
  let L := Real.log z
  let s := Real.sqrt z
  let N := lengthAt z
  let U := (N:ℝ)/X
  let T := ⌊U⌋₊+1
  have hzpos : 0 < z := by linarith
  have hLp : 0 < L := by dsimp [L]; linarith
  have hL2 : 2 ≤ L := hlog
  have hs2 : s*s = z := Real.mul_self_sqrt hzpos.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg z
  have hsL : L ≤ s := by
    change 2*L^3 ≤ s at hscale
    nlinarith [sq_nonneg (L-1), mul_nonneg (sq_nonneg (L-1)) hLp.le]
  have hpL : X ≤ z*L := hX
  have hXpos := hzpos.trans_le hzx
  have hpp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hu : (N:ℝ) ≤ z^2/L^2 := Nat.floor_le (by positivity)
  have hlow : z*L*s ≤ (N:ℝ) := by
    have hmul : 2*(z*L*s)*L^2 ≤ z^2 := calc
      _ = (z*s)*(2*L^3) := by ring
      _ ≤ (z*s)*s := mul_le_mul_of_nonneg_left hscale (mul_nonneg hzpos.le hs0)
      _ = _ := by rw [mul_assoc, hs2]; ring
    have hprod : 1 ≤ z*L*s := by
      have := mul_le_mul_of_nonneg_left hsL (mul_nonneg hzpos.le hLp.le)
      nlinarith [mul_le_mul_of_nonneg_left hL2 hzpos.le, mul_le_mul_of_nonneg_left hL2 (mul_nonneg hzpos.le hLp.le)]
    have hplus : z*L*s+1 ≤ z^2/L^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hLp)).mpr
      exact (mul_le_mul_of_nonneg_right (by linarith : z*L*s+1 ≤ 2*(z*L*s)) (sq_nonneg L)).trans hmul
    have hfl := Nat.lt_floor_add_one (z^2/L^2)
    change z^2/L^2 < (N:ℝ)+1 at hfl
    linarith
  have hUs : s ≤ U := by
    apply (le_div_iff₀ hXpos).mpr
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (mul_le_mul_of_nonneg_right hpL hs0).trans hlow
  have hUlarge : L ≤ U := hsL.trans hUs
  have hUpos : 0 ≤ U := hs0.trans hUs
  have hTupper : (T:ℝ) ≤ U+1 := by
    dsimp [T]
    push_cast
    linarith [Nat.floor_le hUpos]
  have hUT : U ≤ (T:ℝ) := by
    simpa only [T,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one U).le
  have hTU : (T:ℝ) ≤ 2*U := by linarith
  have hTz : T ≤ ⌊z⌋₊ := by
    apply Nat.le_floor
    have hUz : U ≤ z/2 := by
      apply (div_le_iff₀ hXpos).mpr
      have hhalf : z^2/L^2 ≤ z/2*z := by
        apply (div_le_iff₀ (sq_pos_of_pos hLp)).mpr
        nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ L^2 by nlinarith) (sq_nonneg z)]
      exact hu.trans (hhalf.trans (mul_le_mul_of_nonneg_left hzx (by positivity)))
    linarith
  have hlogT : L/2 ≤ Real.log (T:ℝ) := by
    have hspos : 0 < s := Real.sqrt_pos.mpr hzpos
    have h := Real.log_le_log hspos (hUs.trans hUT)
    simpa [s, L, Real.log_sqrt hzpos.le] using h
  obtain ⟨b, hb⟩ := hit_card_le (N:=N) hp (by exact_mod_cast (Nat.floor_lt hzpos.le).mpr hzp) a
  have hpad : N/p+1 ≤ T := by
    apply Nat.succ_le_succ
    apply Nat.le_floor
    exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hXpos hXp)
  have hsub : shortBoard (N/p+1) ⌊z⌋₊ b ⊆ shortBoard T ⌊z⌋₊ b := by
    intro j hj
    obtain ⟨hj,ha⟩ := mem_shortBoard.mp hj
    exact mem_shortBoard.mpr ⟨hj.trans_le hpad,ha⟩
  have hc : ((hits (survivors ⌊z⌋₊ N a) a p).card : ℝ) ≤ (shortBoard T ⌊z⌋₊ b).card := by
    exact_mod_cast hb.trans (Finset.card_le_card hsub)
  have hlogpos : 0 < Real.log (T:ℝ) := by linarith
  have hULpos : 0 ≤ U/L := by positivity
  have hone : 1 ≤ U/L := (one_le_div hLp).mpr hUlarge
  have hratio : (T:ℝ)/Real.log (T:ℝ) ≤ 4*(U/L) := by
    apply (div_le_iff₀ hlogpos).mpr
    have h := mul_le_mul_of_nonneg_left hlogT (by positivity : 0 ≤ 4*(U/L))
    have heq : 4*(U/L)*(L/2) = 2*U := by field_simp; ring
    linarith
  calc _ ≤ ((shortBoard T ⌊z⌋₊ b).card : ℝ) := hc
    _ ≤ 255*(1+(T:ℝ)/Real.log (T:ℝ)) := upper _ _ _ hTz
    _ ≤ 1275*(U/L) := by linarith
    _ = _ := by dsimp [U,L,N]; ring
theorem progression_of_short_board (upper : ShortBoardEstimate) : ProgressionEstimate := by
  obtain ⟨A,hA,h⟩ := padded_of_short_board upper
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with z hz
  intro a p hp hzp hpz
  exact hz p hzp.le hpz a p hp hzp le_rfl

end ProgressionBridge
end LogGain

