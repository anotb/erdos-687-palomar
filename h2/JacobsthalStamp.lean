-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalStampBounds
public import JacobsthalPullback

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Cartesian

open Denominator Signed.Boundary

abbrev Grid (ell : ℝ) := Fin (depth ell) → Fin (samples ell) → ℕ

abbrev Stamp (ell : ℝ) :=
  ℕ × ℕ × ℕ × ℕ × GroupKey (depth ell) × ℕ × Grid ell × Grid ell

def book (ell : ℝ) (limit : ℕ) : Finset (Stamp ell) :=
  let numbers := range (limit + 1)
  let bins := Fintype.piFinset fun _ : Fin (depth ell) => numbers
  let grids := Fintype.piFinset fun _ : Fin (depth ell) =>
    Fintype.piFinset fun _ : Fin (samples ell) => numbers
  numbers ×ˢ numbers ×ˢ numbers ×ˢ numbers ×ˢ (numbers ×ˢ bins) ×ˢ numbers ×ˢ grids ×ˢ grids

theorem book_card (ell : ℝ) (limit : ℕ) :
    (book ell limit).card = (limit + 1) ^ (6 + depth ell + 2 * depth ell * samples ell) := by
  simp only [book, card_product, card_range, Fintype.card_piFinset, prod_const,
    card_univ, Fintype.card_fin]
  rw [← pow_mul, pow_add, pow_add,
    show 2 * depth ell * samples ell = samples ell * depth ell * 2 by ring,
    pow_mul (limit + 1) (samples ell * depth ell) 2]
  ring

private theorem draw_eq {slots picks : ℕ} {first second : Lists.Draw slots picks}
    (scale : first.box = second.box) (sample : first.modulus = second.modulus) : first = second := by
  cases first
  cases second
  congr

namespace Packet

variable {ell : ℝ} {window other : ℕ} {residue next : ℕ → ℕ}

def stamp (packet : Packet ell window residue) : Stamp ell :=
  (packet.prime, packet.width, packet.start, residue packet.prime % packet.prime, packet.group,
    packet.origin, packet.draw.modulus, labels ell packet.draw (Buchstab.inherited residue packet.prime))

def test (packet : Packet ell window residue) :=
  score (denominators ell packet.width packet.start) ell packet.width packet.start
    (Buchstab.inherited residue packet.prime) packet.group packet.draw

def slopes (packet : Packet ell window residue) :=
  pulled packet.prime (residue packet.prime % packet.prime)
    (Lists.kept packet.test (exp (-1.2 * gain ell)))

theorem in_book (packet : Packet ell window residue) {limit : ℕ} (size : window ≤ limit) :
    packet.stamp ∈ book ell limit := by
  obtain ⟨prime, width, start, core, levels, draws⟩ := packet.bounds
  have fits {number : ℕ} (small : number ≤ window) : number ∈ range (limit + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (small.trans size))
  simp only [stamp, book, mem_product]
  exact ⟨fits prime, fits width, fits start,
    fits ((Nat.mod_lt _ (Signed.mem_band.mp packet.panel).1.pos).le.trans prime),
    ⟨fits core, Fintype.mem_piFinset.mpr fun slot => fits (levels slot)⟩,
    fits (packet.inside.le.trans core),
    Fintype.mem_piFinset.mpr fun slot => Fintype.mem_piFinset.mpr fun pick => fits (draws slot pick),
    Fintype.mem_piFinset.mpr fun slot => Fintype.mem_piFinset.mpr fun pick =>
      fits ((Nat.mod_lt _ (packet.draw.prime slot pick).pos).le.trans (draws slot pick))⟩

theorem reconstruct {first : Packet ell window residue} {second : Packet ell other next}
    (same : first.stamp = second.stamp) :
    first.start = second.start ∧ first.slopes = second.slopes := by
  simp only [stamp, Prod.mk.injEq] at same
  obtain ⟨prime, width, start, base, group, origin, sample, recorded⟩ := same
  have draw := draw_eq (first.success.scales.trans (by rw [group, second.success.scales])) sample
  have core := first.core
  rw [prime, group, origin] at core
  rw [prime, draw] at recorded
  refine ⟨start, ?_⟩
  unfold slopes test
  rw [base, prime, width, start, group, draw,
    same_record second.eligible second.ready.1 core second.core recorded]

end Packet

end Jacobsthal.Cartesian
