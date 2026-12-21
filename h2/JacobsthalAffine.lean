-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalDecode

@[expose] public section

open Real
open scoped Classical

namespace Jacobsthal.Signed

open Buchstab

structure Affine (original table : ℕ → ℕ) (origin divisor : ℕ) (top : ℝ) : Prop where
  reduced : origin < divisor
  hits : ∀ prime : ℕ, prime.Prime → prime ∣ divisor → ∀ point : ℕ,
    (origin + divisor * point) % prime = original prime % prime
  below : ∀ prime : ℕ, prime.Prime → log prime < top → ¬ prime ∣ divisor ∧
    ∀ point : ℕ, (origin + divisor * point) % prime = original prime % prime ↔
      point % prime = table prime % prime

namespace Affine

variable {original middle table : ℕ → ℕ} {start step origin divisor : ℕ} {top bound : ℝ}

theorem identity (original : ℕ → ℕ) (top : ℝ) : Affine original original 0 1 top := by
  exact ⟨Nat.zero_lt_one, fun _ prime divides => (prime.not_dvd_one divides).elim,
    fun _ prime _ => ⟨prime.not_dvd_one, fun _ => by simp⟩⟩

theorem prime_step (original : ℕ → ℕ) {prime : ℕ} (isPrime : prime.Prime) :
    Affine original (inherited original prime) (original prime % prime) prime (log prime) := by
  refine ⟨Nat.mod_lt _ isPrime.pos, ?_, ?_⟩
  · intro small smaller divides point
    have equal := (Nat.prime_dvd_prime_iff_eq smaller isPrime).mp divides
    subst small
    simp [Nat.add_mul_mod_self_left]
  · intro small smaller less
    have below : small < prime := by
      exact_mod_cast (log_lt_log_iff (Nat.cast_pos.mpr smaller.pos) (Nat.cast_pos.mpr isPrime.pos)).mp less
    exact ⟨fun divides => below.ne ((Nat.prime_dvd_prime_iff_eq smaller isPrime).mp divides),
      inherited_iff original prime isPrime small smaller below⟩

theorem compose (first : Affine original middle start step top)
    (second : Affine middle table origin divisor bound)
    (small : Node.smallerFactors divisor top) (ordered : bound ≤ top) :
    Affine original table (start + step * origin) (step * divisor) bound := by
  have coord (point : ℕ) : start + step * origin + step * divisor * point =
      start + step * (origin + divisor * point) := by ring
  refine ⟨?_, ?_, ?_⟩
  · have fit := Nat.mul_le_mul_left step (show origin + 1 ≤ divisor from second.reduced)
    rw [Nat.mul_succ] at fit
    have reduced := first.reduced
    omega
  · intro prime isPrime divides point
    rw [coord]
    rcases isPrime.dvd_mul.mp divides with earlier | later
    · exact first.hits prime isPrime earlier _
    · exact ((first.below prime isPrime (small prime isPrime later)).2 _).mpr
        (second.hits prime isPrime later point)
  · intro prime isPrime less
    obtain ⟨left, before⟩ := first.below prime isPrime (less.trans_le ordered)
    obtain ⟨right, after⟩ := second.below prime isPrime less
    refine ⟨fun divides => (isPrime.dvd_mul.mp divides).elim left right, fun point => ?_⟩
    rw [coord, before, after]

theorem restrict (first : Affine original middle start step top) (ordered : bound ≤ top) :
    Affine original middle start step bound :=
  ⟨first.reduced, first.hits, fun prime isPrime less => first.below prime isPrime (less.trans_le ordered)⟩

end Affine

namespace Node

theorem leaf_affine {original : ℕ → ℕ} {bottom : ℝ} {node endpoint : Node}
    (initial : Affine original node.frame.residue node.frame.origin node.frame.divisor node.top)
    (member : endpoint ∈ leaves bottom node) :
    Affine original endpoint.frame.residue endpoint.frame.origin endpoint.frame.divisor endpoint.top := by
  induction node using (measure rank).wf.induction with
  | h node previous =>
  rw [leaves] at member
  split at member
  · rw [List.mem_singleton] at member
    exact member.symm ▸ initial
  obtain ⟨branch, _, below⟩ := List.mem_flatMap.mp member
  obtain ⟨prime, _, smaller⟩ := mem_band.mp branch.property
  refine previous _ (rank_drop branch.property) (initial.compose
    (Affine.prime_step _ prime) ?_ smaller.le) below
  intro factor isPrime divides
  exact ((Nat.prime_dvd_prime_iff_eq isPrime prime).mp divides).symm ▸ smaller

end Node

end Jacobsthal.Signed
