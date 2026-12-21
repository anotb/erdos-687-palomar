module

public import IntervalRate.Targets
public import IntervalRate.Partial
public import IntervalRate.Scale
public import JacobsthalScarcity

@[expose] public section

/-!
The comparison with the initial layer retains all uncovered points.
No assumption that the given congruences cover the interval is needed.
-/

open Finset Real Jacobsthal
open scoped Classical

noncomputable section
namespace IntervalRate

def belowRoot (m : ℕ) : Finset ℕ := (range ⌈√(m : ℝ)⌉₊).filter Nat.Prime

theorem mem_belowRoot {p m : ℕ} :
    p ∈ belowRoot m ↔ p.Prime ∧ (p : ℝ) < √(m : ℝ) := by
  rw [belowRoot, mem_filter, mem_range, Nat.lt_ceil, and_comm]

/-- The union bound costs at most 30 times the reciprocal mass of the mismatches,
in units of m / log m. -/
theorem initial_comparison {m : ℕ} (r : ℕ → ℕ) (d : EndData)
    (high : 200000 ≤ log m) (hg : d.Geometry m) (hc : ⌈√(m : ℝ)⌉₊ ≤ d.center) :
    ((d.initial m r).card : ℝ) ≤ ((rootSet m r).card : ℝ) +
      30 * ((m : ℝ) / log m) * d.rho (belowRoot m) r := by
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by have := sieve_width high; omega)
  have hb := EndData.preliminary_bounds_at high d (belowRoot m) r hg
    (fun p hp => (mem_belowRoot.mp hp).1)
  rw [← EndData.preliminary_rho (residue := r) hg]
  refine partial_cover hb le_rfl ?_
  intro n hn hsurv
  change n ∈ d.initial m r at hn
  have hhit : ∃ p : ℕ, p.Prime ∧ (p : ℝ) < √(m : ℝ) ∧ n % p = r p % p := by
    by_contra! h
    exact hsurv (mem_filter.mpr ⟨hb.inside hn, h⟩)
  obtain ⟨p, hp, hpr, he⟩ := hhit
  have below := (Nat.lt_ceil.mpr hpr).le.trans hc
  have above : d.low < p := lt_of_not_ge fun hlo =>
    hb.sifted n hn p (mem_belowRoot.mpr ⟨hp, hpr⟩) hlo he
  have mismatch : ¬ d.numerator ≡ (d.denominator : ℤ) * r p [ZMOD p] := by
    intro aligned
    have same := Int.natCast_modEq_iff.mpr (show n ≡ r p [MOD p] from he)
    exact EndData.avoids_linear hg hm hn hp above (below.trans hg.ordered)
      (aligned.trans (same.symm.mul_left (d.denominator : ℤ)))
  exact ⟨p, mem_filter.mpr ⟨mem_belowRoot.mpr ⟨hp, hpr⟩, above, below, mismatch⟩,
    below, he⟩

/-- If the root count is small, the mismatch estimate forces a sparse layer.
The two contributions on this scale are at most 1/1000 and 30/64000. -/
theorem initial_sparse {m : ℕ} {τ : ℝ} {r : ℕ → ℕ} (high : 200000 ≤ log m)
    (hτ : 0 < τ) (small : log (log m)^2 / log m ≤ (1 / 1000) / τ)
    (ht : ((rootSet m r).card : ℝ) * log m^2 / m ≤ τ * log (log m)^2)
    (d : EndData) (hg : d.Geometry m) (hc : ⌈√(m : ℝ)⌉₊ ≤ d.center)
    (hρ : d.rho (belowRoot m) r ≤ 1 / 64000) :
    ((d.initial m r).card : ℝ) / ((m : ℝ) / log m) ≤ 1 / 500 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by have := sieve_width high; omega)
  have hL : 0 < log m := by linarith only [high]
  have hratio := small_count hm hL hτ small ht
  have hi := initial_comparison r d high hg hc
  have hnorm : ((d.initial m r).card : ℝ) / ((m : ℝ) / log m) ≤
      ((rootSet m r).card : ℝ) / ((m : ℝ) / log m) + 30 * d.rho (belowRoot m) r := by
    refine (div_le_div_of_nonneg_right hi (div_nonneg hm.le hL.le)).trans_eq ?_
    rw [add_div]
    congr 1
    field_simp
  linarith only [hnorm, hratio, hρ]

end IntervalRate
