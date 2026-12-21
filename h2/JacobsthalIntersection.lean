-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Compatibility changes are recorded in the source manifest.
module

public import JacobsthalSigned
public import Mathlib.Data.Int.CardIntervalMod

@[expose] public section

open Finset

namespace Jacobsthal.Signed

private theorem progression_error (length start : ℕ) {modulus : ℕ} (positive : 0 < modulus) :
    |(((range length).filter (fun point ↦ point ≡ start [MOD modulus])).card : ℝ) -
      (length : ℝ) / modulus| ≤ 1 := by
  have lower : ((length / modulus : ℕ) : ℝ) ≤ (length : ℝ) / modulus := Nat.cast_div_le
  have upper : (length : ℝ) / modulus < ((length / modulus : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ (by positivity), add_mul, one_mul]
    exact_mod_cast Nat.lt_div_mul_add (a := length) positive
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card length positive, abs_le]
  split <;> push_cast <;> constructor <;> linarith

theorem intersection_bound (primes : Finset ℕ) (residue : ℕ → ℕ) (length : ℕ)
    (valid : ∀ prime ∈ primes, Nat.Prime prime) :
    |(((range length).filter (fun point ↦ ∀ prime ∈ primes,
      point % prime = residue prime % prime)).card : ℝ) -
      (length : ℝ) / ∏ prime ∈ primes, (prime : ℝ)| ≤ 1 := by
  have coprime : ∀ first ∈ primes, ∀ second ∈ primes, first ≠ second → first.Coprime second :=
    fun first left second right ↦ (Nat.coprime_primes (valid first left) (valid second right)).mpr
  obtain ⟨start, residues⟩ := Nat.chineseRemainderOfFinset residue id primes
    (fun prime present ↦ (valid prime present).ne_zero) coprime
  have pairwise : primes.toList.Pairwise Nat.Coprime :=
    primes.nodup_toList.pairwise_of_forall_ne (by simpa only [mem_toList] using coprime)
  have progression : (range length).filter (fun point ↦ ∀ prime ∈ primes,
      point % prime = residue prime % prime) =
      (range length).filter (fun point ↦ point ≡ start [MOD ∏ prime ∈ primes, prime]) := by
    apply filter_congr
    intro point _
    have combined := Nat.modEq_list_map_prod_iff (a := point) (b := start) (s := id) pairwise
    rw [prod_map_toList] at combined
    simp only [mem_toList, id_eq] at combined
    rw [combined]
    refine forall_congr' fun prime ↦ forall_congr' fun present ↦ ?_
    change point ≡ residue prime [MOD prime] ↔ point ≡ start [MOD prime]
    exact ⟨fun hits ↦ hits.trans (residues prime present).symm,
      fun hits ↦ hits.trans (residues prime present)⟩
  rw [progression, ← Nat.cast_prod (fun prime ↦ prime) primes]
  exact progression_error length start (Nat.pos_of_ne_zero (prime_set_product valid).1)

end Jacobsthal.Signed
