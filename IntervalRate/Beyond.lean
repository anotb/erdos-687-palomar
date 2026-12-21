module

public import IntervalRate.Targets
public import IntervalRate.Scale

@[expose] public section

/-!
The cost of increasing the prime cutoff from √m to √m exp(t).
We use the fibre sieve and the Chebyshev estimate from JacobsthalRoot
and keep the survivors in the count throughout.
-/

open Finset Real Filter Jacobsthal
open scoped Classical

noncomputable section
namespace IntervalRate

/-- Charge each lost point to a prime in the new band. The resulting cost in
units of m / log² m is at most a constant times t + 2. -/
theorem band_loss {m : ℕ} (high : 200000 ≤ log m) (r : ℕ → ℕ) {t : ℝ} (ht : 0 ≤ t)
    (cap : log m / 2 + t ≤ 60 / 100 * log m) :
    ((rootSet m r).card : ℝ) * log m^2 / m ≤
      ((survivors m (√(m : ℝ) * exp t) r).card : ℝ) * log m^2 / m +
      60 * ((t + 2) * (log 4 * exp 1)) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by have := sieve_width high; omega)
  have hL : 0 < log m := by linarith only [high]
  let z := √(m : ℝ) * exp t
  have hz : z = exp (log m / 2 + t) := by
    rw [exp_add, ← Real.log_sqrt hm.le, exp_log (Real.sqrt_pos.mpr hm)]
  let band := (range ⌈z⌉₊).filter fun p : ℕ => p.Prime ∧ √(m : ℝ) ≤ p
  let fiber := forbiddenFiber (rootSet m r) r
  have included : rootSet m r ⊆ survivors m z r ∪ band.biUnion fiber := by
    intro n hn
    by_cases kept : n ∈ survivors m z r
    · exact mem_union_left _ kept
    have hit : ∃ p : ℕ, p.Prime ∧ (p : ℝ) < z ∧ n % p = r p % p := by
      by_contra! h
      exact kept (mem_filter.mpr ⟨(mem_filter.mp hn).1, h⟩)
    obtain ⟨p, hp, hpz, he⟩ := hit
    have ge : √(m : ℝ) ≤ p := le_of_not_gt fun h => (mem_filter.mp hn).2 p hp h he
    exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_ceil.mpr hpz), hp, ge⟩, mem_filter.mpr ⟨hn, he⟩⟩)
  have total : ((rootSet m r).card : ℝ) ≤ ((survivors m z r).card : ℝ) +
      ∑ p ∈ band, ((fiber p).card : ℝ) := by
    exact_mod_cast ((card_le_card included).trans (card_union_le _ _)).trans
      (Nat.add_le_add_left card_biUnion_le _)
  have bounds (p : ℕ) (hp : p ∈ band) :
      p.Prime ∧ exp (log m / 2) ≤ p ∧ (p : ℝ) ≤ exp (log m / 2 + t) := by
    obtain ⟨hin, hpr, hge⟩ := mem_filter.mp hp
    refine ⟨hpr, ?_, (Nat.lt_ceil.mp (mem_range.mp hin)).le.trans_eq hz⟩
    rw [← Real.log_sqrt hm.le, exp_log (Real.sqrt_pos.mpr hm)]
    exact hge
  have mass := prime_log_band ht bounds
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right total (sq_nonneg _))
    hm.le).trans ?_
  rw [add_mul, add_div]
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left mass
    (show (0 : ℝ) ≤ 60 by norm_num)))
  rw [sum_mul, sum_div, mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpr, hge, hupper⟩ := bounds p hp
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hlog : log m ≤ 2 * log p := by
    linarith only [(Real.le_log_iff_exp_le hp0).mpr hge]
  have raw := fiber_sieve_at high (rootSet m r) r p (filter_subset _ _)
    (rootSet_omits m r) hpr (hupper.trans (exp_le_exp.mpr cap))
  calc
    _ = ((fiber p).card * log m : ℝ) * log m / m := by ring
    _ ≤ (30 * m / (p : ℝ)) * (2 * log p) / m :=
      div_le_div_of_nonneg_right (mul_le_mul raw hlog hL.le (by positivity)) hm.le
    _ = _ := by field_simp; ring

/-- An absolute positive fraction of the root lower bound pays for a band
whose logarithmic width is proportional to (log log m)². -/
theorem beyond_of_root (h : RootBound) : BeyondRootBound := by
  obtain ⟨τ, hτ, hroot⟩ := h
  obtain ⟨δ, hδ, budget⟩ := extra_band_budget hτ
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hroot, log_budget_limit.eventually_ge_atTop 200000, budget]
    with m hroot high hbudget r
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by have := sieve_width high; omega)
  have hL : 0 < log m := by linarith only [high]
  have loss := band_loss high r (mul_nonneg hδ.le (sq_nonneg _)) hbudget.1
  have first := (normalized_iff hm hL τ _).mp (hroot r)
  apply (normalized_iff hm hL δ _).mpr
  exact le_of_add_le_add_right (hbudget.2.trans (first.trans loss))

end IntervalRate
