-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalInterpolation
public import JacobsthalDyadic

@[expose] public section

open Finset Real Jacobsthal.Signed.Boundary

namespace Jacobsthal.Interpolation

theorem line_family (start : ℕ) (original : ℕ → ℕ) (slopes : ℕ → Finset ℕ) :
    ∃ (count : ℕ) (lines : Fin count → Line),
      count = (∑ prime ∈ block start, (slopes prime).card) ∧
      (∀ index, (lines index).modulus ≤ 2 * start) ∧
      ∀ (horizontal vertical : ℕ) (primes : Finset ℕ), primes ⊆ block start →
        (∀ prime ∈ primes, ∃ slope ∈ slopes prime,
          (vertical + horizontal * slope) % prime = original prime % prime) →
        Hits lines primes horizontal vertical := by
  let entries : Finset (Σ _prime : ℕ, ℕ) := (block start).sigma slopes
  let encode := Fintype.equivFin ↥entries
  let make (entry : ↥entries) : Line :=
    ⟨entry.val.1, (mem_block.mp (mem_sigma.mp entry.property).1).2.2,
      original entry.val.1, entry.val.2⟩
  refine ⟨Fintype.card ↥entries, fun index ↦ make (encode.symm index), ?_, ?_, ?_⟩
  · rw [Fintype.card_coe]
    exact card_sigma (block start) slopes
  · intro index
    exact (mem_block.mp (mem_sigma.mp (encode.symm index).property).1).2.1
  · intro horizontal vertical primes inside agreements prime member
    obtain ⟨slope, listed, equation⟩ := agreements prime member
    let entry : ↥entries := ⟨⟨prime, slope⟩, mem_sigma.mpr ⟨inside member, listed⟩⟩
    refine ⟨encode entry, ?_⟩
    simp only [encode.symm_apply_apply]
    refine ⟨rfl, ?_⟩
    change ((vertical : ℤ) : ZMod prime) =
      (original prime : ZMod prime) - (slope : ZMod prime) * ((horizontal : ℤ) : ZMod prime)
    rw [Int.cast_natCast, Int.cast_natCast, eq_sub_iff_add_eq, mul_comm (slope : ZMod prime),
      ← Nat.cast_mul, ← Nat.cast_add]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr equation

theorem line_product_bound {count start : ℕ} {lines : Fin count → Line}
    (bounded : ∀ index, (lines index).modulus ≤ 2 * start) (order : ℕ) :
    (∏ index, (lines index).modulus ^ (2 * order + 1)) ≤
      (2 * start) ^ (count * (2 * order + 1)) := by
  calc
    _ ≤ ∏ _index : Fin count, (2 * start) ^ (2 * order + 1) :=
      prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun index _ ↦ Nat.pow_le_pow_left (bounded index) _
    _ = _ := by
      rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm (2 * order + 1)]

end Jacobsthal.Interpolation
