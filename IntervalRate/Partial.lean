module

public import JacobsthalEnd

@[expose] public section

/-!
A partial covering estimate. The set S of uncharged candidates is arbitrary.
In particular it can be the entire surviving set, even when it is nonempty.
-/

open Finset Jacobsthal

namespace IntervalRate

/-- Bound a candidate set using the fibres at mismatching primes up to the
centre cutoff and the points left uncovered by those fibres. -/
theorem partial_cover {m : ℕ} {P S : Finset ℕ} {r : ℕ → ℕ} {K : ℝ} {d : EndData}
    (bounds : EndBounds P r m K d) (small : d.center ≤ d.small)
    (charge : ∀ n ∈ d.candidates, n ∉ S →
      ∃ p ∈ d.mismatches P r, p ≤ d.center ∧ n % p = r p % p) :
    (d.candidates.card : ℝ) ≤ (S.card : ℝ) + K * d.scale * d.rho P r := by
  let bad := (d.mismatches P r).filter fun p => p ≤ d.center
  let fiber := forbiddenFiber d.candidates r
  have inside : d.candidates ⊆ S ∪ bad.biUnion fiber := by
    intro n hn
    by_cases hs : n ∈ S
    · exact mem_union_left _ hs
    obtain ⟨p, hp, hpc, he⟩ := charge n hn hs
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨p, mem_filter.mpr ⟨hp, hpc⟩, mem_filter.mpr ⟨hn, he⟩⟩)
  have hu : (d.candidates.card : ℝ) ≤ (S.card : ℝ) + ∑ p ∈ bad, ((fiber p).card : ℝ) := by
    exact_mod_cast ((card_le_card inside).trans (card_union_le _ _)).trans
      (Nat.add_le_add_left card_biUnion_le _)
  refine hu.trans (add_le_add le_rfl ?_)
  rw [EndData.rho, mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hmis, hpc⟩ := mem_filter.mp hp
  rw [← mul_div_assoc, mul_one]
  exact bounds.small_bound p (mem_filter.mpr ⟨hmis, hpc.trans small⟩)

end IntervalRate
