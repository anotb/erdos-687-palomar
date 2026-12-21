-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalExposure
public import JacobsthalRootAccess

@[expose] public section

open Real Filter Finset
open scoped Classical

namespace Jacobsthal.Signed.Boundary

open Node Node.Envelope

noncomputable def interiorChance (delta : ℝ) : ℝ := rootChance delta / 2

theorem interior_explicit {coeff delta : ℝ} (pos : 0 < coeff) (third : coeff ≤ 1 / 3)
    (deltaPos : 0 < delta) (small : delta < 0.01) :
    0 < interiorRate ∧ 0 < interiorChance delta ∧ ∀ᶠ width : ℕ in atTop,
      ∀ residue paths, Rooted coeff width residue paths → ∀ primes : Finset ℕ,
      (∀ prime ∈ primes, Nat.Prime prime ∧ log width ^ (0.1 : ℝ) ≤ log prime ∧
        log prime ≤ (0.25 - delta) * log width) →
      interiorRate * (interiorChance delta - touched paths primes) * reciprocalMass primes ≤
        touched paths primes := by
  obtain ⟨slopePos, ratePos, rows⟩ := access_rows_explicit pos third
  obtain ⟨chancePos, access⟩ := root_access_explicit deltaPos small
  refine ⟨ratePos, half_pos chancePos, ?_⟩
  filter_upwards [rows, access, first_high, targetHeight_grows.eventually_gt_atTop 0]
    with width enough start high basePos residue paths
    history primes support
  obtain ⟨tall, gap, estimates⟩ := enough
  obtain ⟨positive, child, played, rfl⟩ := history
  let law := firstLaw positive
  let upper := 1 / 3 - delta / 2
  let event (prime : Choices width) :=
    (0.25 - delta) * log width ≤ upper * log ((width - 1) / prime.val : ℕ)
  let mass := reciprocalMass primes
  have nonneg : 0 ≤ mass := reciprocal_nonneg _
  have low : 0.25 ≤ upper := by unfold upper; linarith
  have cap : upper < 1 / 3 := by unfold upper; linarith
  have estimate :
      interiorRate * (1 / 2 * mass) * law.prob event ≤
        (1 + interiorRate * mass) * touched (Samples.chain law Subtype.val child) primes := by
    rw [touched, Samples.chain_prob, Paths.Law.prob, mul_sum, mul_sum]
    apply sum_le_sum
    intro prime _
    rw [mul_left_comm (1 + _)]
    by_cases inside : event prime
    · rw [ite_eq_left inside, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (law.nonneg prime)
      have height := basePos.trans_le (high prime)
      have half := exposure_half (primes := primes) (upper := upper) slopePos height
        (fun test member => ⟨(zero_lt_one.trans_le tall).trans_le (support test member).2.1,
          (support test member).2.2.trans inside⟩)
      have price := (played prime).charge slopePos ratePos low cap tall gap
        (primes := primes) (fun test member => (support test member).2.1)
        (fun window wide => estimates window wide upper low cap primes
          (fun test member => ⟨(support test member).1, (support test member).2.1⟩))
      refine (mul_le_mul_of_nonneg_left half ratePos.le).trans (price.trans
        (mul_le_mul_of_nonneg_left ((child prime).law.mono ?_) (by positivity)))
      rintro point ⟨test, member, divides⟩
      exact ⟨test, member, dvd_mul_of_dvd_right divides _⟩
    · rw [ite_eq_right inside, mul_zero]
      exact mul_nonneg (law.nonneg _) (mul_nonneg (by positivity) ((child prime).law.prob_nonneg _))
  have bound := (mul_le_mul_of_nonneg_left (start positive)
    (by positivity : 0 ≤ interiorRate * (1 / 2 * mass))).trans estimate
  change interiorRate * (rootChance delta / 2 - touched (Samples.chain law Subtype.val child) primes) *
    mass ≤ _
  linarith only [bound]

theorem interior_control {coeff delta : ℝ} (pos : 0 < coeff) (third : coeff ≤ 1 / 3)
    (deltaPos : 0 < delta) (small : delta < 0.01) :
    ∃ rate chance : ℝ, 0 < rate ∧ 0 < chance ∧ ∀ᶠ width : ℕ in atTop,
      ∀ residue paths, Rooted coeff width residue paths → ∀ primes : Finset ℕ,
      (∀ prime ∈ primes, Nat.Prime prime ∧ log width ^ (0.1 : ℝ) ≤ log prime ∧
        log prime ≤ (0.25 - delta) * log width) →
      rate * (chance - touched paths primes) * reciprocalMass primes ≤ touched paths primes :=
  ⟨interiorRate, interiorChance delta, interior_explicit pos third deltaPos small⟩

end Jacobsthal.Signed.Boundary
