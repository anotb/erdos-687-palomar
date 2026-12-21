module

public import IntervalRate.Targets
public import JacobsthalScales

@[expose] public section

/-!
# Many survivors for arbitrary sets of primes

The sieve for the primes below the cutoff pays for each larger prime
by a direct count on its arithmetic progression. This step allows the
primes in the set to be arbitrarily large.
-/

open Real Filter Finset Jacobsthal
open scoped Classical
noncomputable section
namespace IntervalRate

def remaining (m : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) : Finset ℕ :=
  (range m).filter fun n => ∀ p ∈ P, n % p ≠ r p % p

private theorem cost {m : ℕ} {z : ℝ} (hz : 0 < z) (hm : z ≤ m)
    (P : Finset ℕ) (prime : ∀ p ∈ P, p.Prime) (r : ℕ → ℕ) :
    ((survivors m z r).card : ℝ) ≤ ((remaining m P r).card : ℝ) +
      (P.card : ℝ) * (2 * m / z) := by
  let U := survivors m z r
  let tail := P.filter fun p : ℕ => z ≤ (p : ℝ)
  let fiber := forbiddenFiber U r
  have sub : U ⊆ remaining m P r ∪ tail.biUnion fiber := by
    intro n hn
    by_cases pass : n ∈ remaining m P r
    · exact mem_union_left _ pass
    obtain ⟨hi, htest⟩ := mem_filter.mp hn
    have enter : ∃ p ∈ P, n % p = r p % p := by
      by_contra! h
      exact pass (mem_filter.mpr ⟨hi, h⟩)
    obtain ⟨p, hp, hit⟩ := enter
    have big : z ≤ p := le_of_not_gt fun h => htest p (prime p hp) h hit
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨p, mem_filter.mpr ⟨hp, big⟩, mem_filter.mpr ⟨hn, hit⟩⟩)
  have bound : (U.card : ℝ) ≤ ((remaining m P r).card : ℝ) +
      ∑ p ∈ tail, ((fiber p).card : ℝ) := by
    exact_mod_cast ((card_le_card sub).trans (card_union_le _ _)).trans
      (Nat.add_le_add_left card_biUnion_le _)
  refine bound.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ _p ∈ tail, 2 * (m : ℝ) / z := by
      apply sum_le_sum
      intro p hp
      have big : z ≤ p := (mem_filter.mp hp).2
      have hraw : ((fiber p).card : ℝ) ≤ ((m / p + 1 : ℕ) : ℝ) := by
        exact_mod_cast forbiddenFiber_card_le (show U ⊆ range m from filter_subset _ _) r p
      rw [Nat.cast_add, Nat.cast_one] at hraw
      have hq : ((m / p : ℕ) : ℝ) ≤ (m : ℝ) / z :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg m) hz big)
      rw [mul_div_assoc]
      linarith only [hraw, hq, (one_le_div hz).mpr hm]
    _ = (tail.card : ℝ) * (2 * m / z) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by positivity)

private theorem cutoff {m c : ℝ} (hm : 0 < m) (hl : 0 < log m) (hc : 0 < c)
    (hu : 1 ≤ log (log m)) (hb : 2 / c ≤ log (log m))
    (hs : log (log m)^2 / log m ≤ 1 / (4 * c)) :
    √m * exp (2 * c * log (log m)^2) ≤ m ∧
    √m * exp (c * log (log m)^2) * (2 * m / (√m * exp (2 * c * log (log m)^2))) ≤
      c * m * log (log m)^2 / log m^2 := by
  have hlow : 2 * log (log m) ≤ c * log (log m)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hb)
      (show 0 ≤ log (log m) by linarith)]
  have hpow : log m ^ 2 ≤ exp (c * log (log m)^2) := by
    convert Real.exp_le_exp.mpr hlow using 1
    rw [two_mul, Real.exp_add, exp_log hl, sq]
  constructor
  · have hsq := (div_le_div_iff₀ hl (show 0 < 4 * c by positivity)).mp hs
    apply (Real.log_le_log_iff (by positivity) hm).mp
    rw [Real.log_mul (Real.sqrt_pos.mpr hm).ne' (Real.exp_pos _).ne',
      Real.log_sqrt hm.le, Real.log_exp]
    linarith only [hsq]
  · calc
      _ = 2 * m / exp (c * log (log m)^2) := by
        rw [mul_assoc (2 : ℝ) c, two_mul (c * log (log m)^2), exp_add]
        have hr := Real.sqrt_pos.mpr hm
        field_simp
      _ ≤ 2 * m / log m ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ ≤ _ := div_le_div_of_nonneg_right
        (by nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ c * log (log m)^2 by
          linarith only [hlow, hu]) hm.le]) (sq_nonneg _)

def ArbitraryCount : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
    (P.card : ℝ) ≤ √(m : ℝ) * exp (c * log (log m)^2) → ∀ r : ℕ → ℕ,
    c * (m : ℝ) * log (log m)^2 / log m^2 ≤ ((remaining m P r).card : ℝ)

/-- The cutoff on the sizes of the primes is replaced by a budget on
their number. A fixed fraction of the lower bound remains. -/
theorem arbitrary_of_beyond (h : BeyondRootBound) : ArbitraryCount := by
  obtain ⟨δ, hδ, hsurv⟩ := h
  let c := δ / 2
  have hc : 0 < c := half_pos hδ
  have hd : δ = 2 * c := by unfold c; ring
  rw [hd] at hsurv
  refine ⟨c, hc, ?_⟩
  filter_upwards [hsurv, eventually_ge_atTop 1, log_budget_limit.eventually_gt_atTop 0,
    loglog_budget_limit.eventually_ge_atTop 1,
    loglog_budget_limit.eventually_ge_atTop (2 / c),
    loglog_square_small.eventually_le_const (show (0 : ℝ) < 1 / (4 * c) by positivity)]
    with m hs hm hL hu hb hsmall
  have hm' : 0 < (m : ℝ) := by positivity
  obtain ⟨hz, hcost⟩ := cutoff hm' hL hc hu hb hsmall
  intro P hP hsize r
  have keep := (hs r).trans (cost (by positivity) hz P hP r)
  have rem := (mul_le_mul_of_nonneg_right hsize
    (show (0 : ℝ) ≤ 2 * m / (√(m : ℝ) * exp (2 * c * log (log m)^2)) by positivity)).trans hcost
  rw [show 2 * c * (m : ℝ) * log (log m)^2 / log m^2 =
      2 * (c * (m : ℝ) * log (log m)^2 / log m^2) by ring] at keep
  linarith only [keep, rem]

private theorem conversion {k m : ℕ} {c : ℝ} (hk : 0 < k) (hc : 0 < c)
    (hl : 1 ≤ log k) (hs : log (log k)^2 / log k ≤ 1 / (4 * c))
    (hm : (k : ℝ)^2 * exp (-c * log (log k)^2) ≤ (m : ℝ)) :
    k ≤ m ∧ (k : ℝ) ≤ √(m : ℝ) * exp (c * log (log m)^2) := by
  have hk' : 0 < (k : ℝ) := by positivity
  have hp : 0 < log k := by linarith
  have hs' := (div_le_div_iff₀ hp (by positivity : 0 < 4 * c)).mp hs
  have hlo : exp (2 * log k - c * log (log k)^2) ≤ (m : ℝ) := by
    simpa only [Real.exp_sub, two_mul, Real.exp_add, Real.exp_log hk', neg_mul,
      Real.exp_neg, sq, div_eq_mul_inv] using hm
  have hkm : (k : ℝ) ≤ m := by
    exact (Real.exp_log hk').symm.le.trans ((Real.exp_le_exp.mpr (by linarith only [hs', hp])).trans hlo)
  refine ⟨Nat.cast_le.mp hkm, ?_⟩
  have hm' := hk'.trans_le hkm
  have hlog : log k ≤ log m := Real.log_le_log hk' hkm
  have hmono := pow_le_pow_left₀ (Real.log_nonneg hl) (Real.log_le_log hp hlog) 2
  apply (Real.log_le_log_iff hk' (by positivity)).mp
  rw [Real.log_mul (Real.sqrt_pos.mpr hm').ne' (Real.exp_pos _).ne',
    Real.log_sqrt hm'.le, Real.log_exp]
  have hf := (Real.le_log_iff_exp_le hm').mpr hlo
  linarith only [hf, mul_le_mul_of_nonneg_left hmono hc.le,
    mul_nonneg hc.le (sq_nonneg (log (log (m : ℝ))))]

theorem length_form (h : ArbitraryCount) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
      (k : ℝ)^2 * exp (-c * log (log k)^2) ≤ (m : ℝ) →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≤ k → ∀ r : ℕ → ℕ,
      c * (m : ℝ) * log (log m)^2 / log m^2 ≤ ((remaining m P r).card : ℝ) := by
  obtain ⟨c, hc, hsurv⟩ := h
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hsurv
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop m₀, eventually_gt_atTop 0,
    log_budget_limit.eventually_ge_atTop 1,
    loglog_square_small.eventually_le_const (show (0 : ℝ) < 1 / (4 * c) by positivity)]
    with k hmin hk hl hs
  intro m hm P hP hp r
  obtain ⟨hkm, hcap⟩ := conversion hk hc hl hs hm
  exact hm₀ m (hmin.trans hkm) P hP ((Nat.cast_le.mpr hp).trans hcap) r

end IntervalRate
