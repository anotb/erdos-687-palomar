-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPairing

@[expose] public section

open Finset Real

noncomputable section

namespace Jacobsthal.Square

open Denominator Signed.Boundary

theorem piece_survivor {table : ℕ → ℕ} {point prime divisor : ℕ}
    (small : divisor < prime)
    (avoids : ∀ other : ℕ, other.Prime → other < prime → point % other ≠ table other % other) :
    piece table point divisor = 1 := by
  rw [piece, sum_eq_single_of_mem ∅ (empty_mem_powerset _)]
  · simp [sign, hit]
  intro part member nonempty
  obtain ⟨other, inside⟩ := nonempty_iff_ne_empty.mpr nonempty
  have divides := mem_powerset.mp member inside
  have misses := avoids other (Nat.prime_of_mem_primeFactors divides)
    ((Nat.le_of_mem_primeFactors divides).trans_lt small)
  have impossible : ¬ ∀ other ∈ part, point % other = table other % other :=
    fun allHit => misses (allHit other inside)
  rw [hit, ite_eq_right impossible, mul_zero]

theorem square_error {chosen : Finset ℕ} (width : ℕ) (table : ℕ → ℕ) (prime : ℕ)
    (free : ∀ divisor ∈ chosen, Squarefree divisor) :
    square chosen (err width table prime) =
      (∑ point ∈ fiber width table prime, sieve chosen table point ^ 2) -
        mass chosen * ((width : ℝ) / prime) := by
  have identity : err width table prime = (∑ point ∈ fiber width table prime, hit table point) -
      ((width : ℝ) / prime) • reference := by
    ext part
    rw [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, err]
  rw [identity, map_sub, map_sum, map_smul, smul_eq_mul, square_reference free,
    mul_comm ((width : ℝ) / prime)]
  simp only [square_hit]

theorem surplus_le {chosen : Finset ℕ} {prime : ℕ} (width : ℕ) (table : ℕ → ℕ)
    (isPrime : prime.Prime) (free : ∀ divisor ∈ chosen, Squarefree divisor)
    (small : ∀ divisor ∈ chosen, divisor < prime) :
    surplus width table (mass chosen) prime ≤ square chosen (err width table prime) := by
  rw [surplus, square_error width table prime free]
  refine sub_le_sub_right ?_ _
  refine sieve_compare isPrime (sieve chosen table) (mass chosen) ?_
  intro point _ avoids
  rw [sieve, mass]
  exact sum_congr rfl fun divisor member => by
    rw [piece_survivor (small divisor member) avoids, mul_one]

theorem below_start {chosen : Finset ℕ} {ell height : ℝ} {start : ℕ}
    (positive : 0 < start) (eligible : Extension ell height (log start) chosen) :
    ∀ divisor ∈ chosen, divisor < start := by
  intro divisor member
  have upper := eligible.small
  rw [exp_log (Nat.cast_pos.mpr positive)] at upper
  exact (eligible.support divisor member).small.trans_lt (Nat.cast_lt.mp upper)

theorem square_gain {chosen : Finset ℕ} {ell : ℝ} {start width : ℕ} (table : ℕ → ℕ)
    (eligible : Extension ell (log width) (log start) chosen) :
    ∑ prime ∈ block start, surplus width table (mass chosen) prime ≤
      ∑ prime ∈ block start, square chosen (err width table prime) := by
  apply sum_le_sum
  intro prime member
  obtain ⟨low, high, isPrime⟩ := mem_block.mp member
  have positive : 0 < start := by omega
  exact surplus_le width table isPrime (fun _ present => (eligible.support _ present).squarefree)
    (fun _ present => (below_start positive eligible _ present).trans low)

end Jacobsthal.Square
