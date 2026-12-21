-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalTouchRow

@[expose] public section

open Real Filter Finset
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Node Node.Envelope

def touched (paths : Samples) (primes : Finset ℕ) :=
  paths.law.prob (fun point => touches primes (paths.value point))

theorem reciprocal_nonneg (primes : Finset ℕ) : 0 ≤ reciprocalMass primes :=
  sum_nonneg fun _ _ => by positivity

theorem touched_nonneg (paths : Samples) (primes : Finset ℕ) : 0 ≤ touched paths primes :=
  paths.law.prob_nonneg _

theorem chain_charge {Index : Type} [Fintype Index] (law : Paths.Law Index) (factor : Index → ℕ)
    (child : Index → Samples) (primes : Finset ℕ) (price : Index → ℝ) {rate : ℝ}
    (ratePos : 0 < rate) (cap : ∀ index, price index ≤ reciprocalMass primes)
    (prior : ∀ index, rate * price index ≤
      (1 + rate * reciprocalMass primes) * touched (child index) primes) :
    law.prob (fun index => touches primes (factor index)) +
      rate * (∑ index, law.weight index * price index) ≤
    (1 + rate * reciprocalMass primes) * touched (Samples.chain law factor child) primes := by
  rw [touched, Samples.chain_prob, Paths.Law.prob, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro index _
  let event (point : (child index).Space) := touches primes (factor index * (child index).value point)
  change _ ≤ (1 + rate * reciprocalMass primes) * (law.weight index * (child index).law.prob event)
  rw [mul_left_comm rate, mul_left_comm (1 + _)]
  by_cases hit : touches primes (factor index)
  · have all (point : (child index).Space) : event point := hit.mul _
    have full : (child index).law.prob event = 1 := by
      simp only [Paths.Law.prob, ite_eq_left (all _), (child index).law.total]
    rw [ite_eq_left hit, full, mul_one, mul_add, mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (cap index) ratePos.le) (law.nonneg _))
  · rw [ite_eq_right hit, zero_add]
    have mass := reciprocal_nonneg primes
    refine mul_le_mul_of_nonneg_left ((prior index).trans
      (mul_le_mul_of_nonneg_left ((child index).law.mono ?_) (by positivity))) (law.nonneg index)
    rintro point ⟨prime, member, divides⟩
    exact ⟨prime, member, dvd_mul_of_dvd_right divides _⟩

theorem Played.charge {coeff base slope upper rate level : ℝ} {primes : Finset ℕ}
    {width : ℕ} {table : ℕ → ℕ} {paths : Samples}
    (run : Played coeff base width table paths) (pos : 0 < slope) (ratePos : 0 < rate)
    (low : 0.25 ≤ upper) (high : upper < 1 / 3) (tall : 1 ≤ level) (gap : base < level)
    (valid : ∀ prime ∈ primes, level ≤ log prime)
    (rows : ∀ width : ℕ, level ≤ log width → ∀ table,
      ∀ positive : 0 < returnMass (relativeCut coeff base width) width table,
        AccessRow primes slope upper rate (relativeCut coeff base width) width table positive) :
    rate * exposure primes slope upper (log width) ≤
      (1 + rate * reciprocalMass primes) * touched paths primes := by
  have positive := zero_lt_one.trans_le tall
  have mass := reciprocal_nonneg primes
  have outside (width : ℕ) (short : log width < level) (model : Samples) :
      rate * exposure primes slope upper (log width) ≤
        (1 + rate * reciprocalMass primes) * touched model primes := by
    have empty (prime : ℕ) (member : prime ∈ primes) : upper * log width < log prime :=
      ((mul_lt_mul_of_pos_left short (by linarith only [low] : 0 < upper)).trans_le
        (mul_le_of_le_one_left positive.le (by linarith only [high]))).trans_le (valid prime member)
    rw [exposure_zero empty, mul_zero]
    exact mul_nonneg (by positivity) (touched_nonneg _ _)
  induction run with
  | stop short => exact outside _ (short.trans gap) _
  | @step width table active positiveMass child follows prior =>
    by_cases large : level ≤ log width
    · have row := rows width large table positiveMass
      have step := exposure_step (returnLaw positiveMass)
        (fun index => log (cutWidth width (endpoint index))) pos (positive.trans_le large)
        (primes := primes) (upper := upper) (fun prime member => positive.trans_le (valid prime member))
        row.shrink row.skip
      refine (mul_le_mul_of_nonneg_left step ratePos.le).trans ?_
      rw [mul_add]
      exact (add_le_add row.hit le_rfl).trans
        (chain_charge (returnLaw positiveMass) (fun index => (endpoint index).frame.divisor) child
          primes (fun index => exposure primes slope upper (log (cutWidth width (endpoint index))))
          ratePos (fun _ => exposure_le _ _ _ _) prior)
    · exact outside _ (lt_of_not_ge large) _

end Jacobsthal.Signed.Boundary
