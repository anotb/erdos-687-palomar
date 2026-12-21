-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalThinBand
public import JacobsthalVisitSum

@[expose] public section

open Real Finset Filter
open scoped Classical

namespace Jacobsthal.Signed.Boundary

private theorem split_mass (primes : Finset ℕ) (test : ℕ → Prop) [DecidablePred test] :
    reciprocalMass primes =
      reciprocalMass (primes.filter test) + reciprocalMass (primes.filter fun prime => ¬test prime) :=
  (sum_filter_add_sum_filter_not primes test (fun prime => 1 / (prime : ℝ))).symm

theorem split_band {delta : ℝ} (pos : 0 < delta) (small : delta < 0.01) :
    ∀ᶠ width : ℕ in atTop, ∀ (residue : ℕ → ℕ) (center : ℚ) (primes : Finset ℕ),
      (∀ prime ∈ primes, Nat.Prime prime ∧ log prime ≤ (0.5 + delta) * log width ∧
        ¬Grid.hitsPrime residue prime center) →
      reciprocalMass primes ≤
        reciprocalMass (primes.filter fun prime : ℕ => log prime ≤ (0.25 - delta) * log width) +
          firstMismatch width residue center + 20 * delta := by
  filter_upwards [thin_band pos small, upper_band pos small]
    with width lower upper residue center primes valid
  let early (prime : ℕ) := log prime ≤ (0.25 - delta) * log width
  let rest := primes.filter fun prime => ¬early prime
  let edge (prime : ℕ) := log prime ≤ 0.25 * log width
  let later := rest.filter fun prime => ¬edge prime
  let core (prime : ℕ) := log prime < 0.5 * log width
  have low : reciprocalMass (rest.filter edge) ≤ 10 * delta := by
    apply lower
    intro prime member
    obtain ⟨inside, ends⟩ := mem_filter.mp member
    obtain ⟨present, starts⟩ := mem_filter.mp inside
    exact ⟨(valid prime present).1, (lt_of_not_ge starts).le, ends⟩
  have middle : reciprocalMass (later.filter core) ≤ firstMismatch width residue center := by
    unfold reciprocalMass firstMismatch
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro prime member
    obtain ⟨inside, ends⟩ := mem_filter.mp member
    obtain ⟨within, starts⟩ := mem_filter.mp inside
    obtain ⟨isPrime, _, missed⟩ := valid prime (mem_filter.mp within).1
    have above : log width / 4 < log prime := by
      unfold edge at starts
      linarith only [starts]
    have below : log prime < log width / 2 := by
      unfold core at ends
      linarith only [ends]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_band.mpr ⟨isPrime, above.le, below⟩, above⟩, missed⟩
  have high : reciprocalMass (later.filter fun prime => ¬core prime) ≤ 10 * delta := by
    apply upper
    intro prime member
    obtain ⟨inside, starts⟩ := mem_filter.mp member
    have present := (mem_filter.mp (mem_filter.mp inside).1).1
    exact ⟨(valid prime present).1, le_of_not_gt starts, (valid prime present).2.1⟩
  change reciprocalMass primes ≤ reciprocalMass (primes.filter early) +
    firstMismatch width residue center + 20 * delta
  rw [split_mass primes early, split_mass rest edge, split_mass later core]
  linarith only [low, middle, high]

end Jacobsthal.Signed.Boundary
