-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalRecord

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Cartesian

open Denominator Signed.Boundary

def sampleRow (chosen : Finset ℕ) (ell : ℝ) (width start : ℕ) (table : ℕ → ℕ)
    (group : GroupKey (depth ell)) (draw : Lists.Draw (depth ell) (samples ell))
    (origin : ℕ) (choice : Lists.Choice (depth ell) (samples ell)) (point : ℕ) :=
  groupValue (family chosen ell width start) (key ell) (chooseTuple ell)
    (fun part => Square.coefficient chosen part *
      Square.hit table (origin + group.1 * point) part) group (selected draw choice)

variable {chosen part : Finset ℕ} {ell : ℝ} {width start : ℕ} {table : ℕ → ℕ}
  {group : GroupKey (depth ell)} {draw : Lists.Draw (depth ell) (samples ell)}
  {origin : ℕ}

theorem core_spec (eligible : Extension ell (log width) (log start) chosen)
    (member : part ∈ family chosen ell width start) :
    Squarefree (key ell part).1 ∧
    (key ell part).1.primeFactors = part \ factors (chooseTuple ell part) ∧
    ∀ prime ∈ (key ell part).1.primeFactors, (start : ℕ) ≠ 0 → prime < start := by
  have inside := Square.active_inside (mem_filter.mp member).1
  have sub := sdiff_subset (t := factors (chooseTuple ell part)) |>.trans inside
  refine ⟨Square.modulus_free sub, Square.modulus_factors sub, ?_⟩
  intro prime listed nonzero
  have primeIn : prime ∈ part \ factors (chooseTuple ell part) := by
    rw [← Square.modulus_factors sub]
    exact listed
  obtain ⟨divisor, source, divides⟩ := mem_biUnion.mp (sub primeIn)
  exact (Nat.le_of_mem_primeFactors divides).trans_lt
    (Square.below_start (Nat.pos_of_ne_zero nonzero) eligible divisor source)

theorem Successful.core (success : Successful chosen ell width start table group draw)
    (eligible : Extension ell (log width) (log start) chosen) :
    Squarefree group.1 ∧ ∀ prime ∈ block start, Nat.Coprime prime group.1 := by
  obtain ⟨part, member, rfl⟩ := mem_image.mp success.listed
  obtain ⟨free, _, bound⟩ := core_spec eligible member
  refine ⟨free, fun prime listed => ?_⟩
  obtain ⟨above, below, isPrime⟩ := mem_block.mp listed
  exact isPrime.coprime_iff_not_dvd.mpr fun divides =>
    above.not_ge (bound prime (isPrime.mem_primeFactors divides free.ne_zero) (by omega)).le

theorem row_bound (eligible : Extension ell (log width) (log start) chosen) (large : 10 ^ 24 ≤ ell)
    (choice : Lists.Choice (depth ell) (samples ell)) (point : ℕ) :
    |sampleRow chosen ell width start table group draw origin choice point| ≤ exp (gain ell / 20) := by
  unfold sampleRow
  by_cases existsPart : ∃ part ∈ family chosen ell width start,
      key ell part = group ∧ chooseTuple ell part = selected draw choice
  · obtain ⟨part, member, same, equal⟩ := existsPart
    rw [groupValue_eq _ (key_unique eligible large) member same equal, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (mem_filter.mp member).2.2.2
    unfold Square.hit
    split <;> norm_num
  rw [groupValue_zero _ existsPart, abs_zero]
  exact (exp_pos _).le

theorem row_consistent (eligible : Extension ell (log width) (log start) chosen) (large : 10 ^ 24 ≤ ell) :
    draw.Consistent (sampleRow chosen ell width start table group draw origin) := by
  intro choice left right first second slot
  have available : ∃ part ∈ family chosen ell width start,
      key ell part = group ∧ chooseTuple ell part = selected draw choice := by
    by_contra absent
    exact first (groupValue_zero _ absent)
  obtain ⟨part, member, same, equal⟩ := available
  unfold sampleRow at first second
  rw [groupValue_eq _ (key_unique eligible large) member same equal] at first second
  let prime := draw.modulus slot (choice slot)
  have factor : prime ∈ factors (chooseTuple ell part) := by
    rw [equal]
    exact mem_image_of_mem _ (mem_univ slot)
  have inside : prime ∈ part := (mem_inter.mp ((tuple_spec eligible large member).2 factor)).1
  obtain ⟨free, description, _⟩ := core_spec eligible member
  rw [same] at free description
  have coprime : Nat.Coprime prime group.1 := by
    have isPrime := draw.prime slot (choice slot)
    apply isPrime.coprime_iff_not_dvd.mpr
    intro divides
    have listed := isPrime.mem_primeFactors divides free.ne_zero
    rw [description] at listed
    exact (mem_sdiff.mp listed).2 factor
  have agrees (point : ℕ) (hit : Square.hit table (origin + group.1 * point) part ≠ 0) :
      origin + group.1 * point ≡ table prime [MOD prime] := by
    unfold Square.hit at hit
    split at hit
    · rename_i allHit
      exact allHit prime inside
    exact (hit rfl).elim
  exact Nat.ModEq.cancel_left_of_coprime coprime (Nat.ModEq.add_left_cancel' origin
    ((agrees left (mul_ne_zero_iff.mp first).2).trans (agrees right (mul_ne_zero_iff.mp second).2).symm))

end Jacobsthal.Cartesian
