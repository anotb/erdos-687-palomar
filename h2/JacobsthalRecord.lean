-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSampleList

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Cartesian

open Denominator Signed.Boundary

variable {chosen : Finset ℕ} {ell : ℝ} {width start : ℕ} {table : ℕ → ℕ}
  {group : GroupKey (depth ell)} {draw : Lists.Draw (depth ell) (samples ell)}

theorem score_blind (eligible : Extension ell (log width) (log start) chosen) (positive : 0 < start)
    {left right : ℕ → ℕ}
    (same : ∀ prime : ℕ, prime.Prime → prime < start → left prime % prime = right prime % prime) :
    score chosen ell width start left group draw = score chosen ell width start right group draw := by
  funext prime candidate
  unfold score
  congr 1
  apply sum_congr rfl
  intro choice _
  unfold entry groupValue
  apply sum_congr rfl
  intro part member
  have inside := Square.active_inside (mem_filter.mp (mem_filter.mp member).1).1
  apply congrArg (fun error : ℝ => Square.coefficient chosen part * error)
  apply discrepancy_congr
  intro other listed
  obtain ⟨divisor, source, divides⟩ := mem_biUnion.mp (inside listed)
  exact same other (Nat.prime_of_mem_primeFactors divides)
    ((Nat.le_of_mem_primeFactors divides).trans_lt (Square.below_start positive eligible divisor source))

theorem Successful.origin (success : Successful chosen ell width start table group draw) :
    ∃ origin < group.1, ∀ prime ∈ group.1.primeFactors, origin % prime = table prime % prime := by
  have positive : 0 < group.1 := by
    obtain ⟨part, member, equal⟩ := mem_image.mp success.listed
    rw [← equal]
    exact Square.modulus_pos (sdiff_subset.trans
      (Square.active_inside (mem_filter.mp member).1))
  have valid (prime : ℕ) (inside : prime ∈ group.1.primeFactors) := Nat.prime_of_mem_primeFactors inside
  obtain ⟨value, residues⟩ := Nat.chineseRemainderOfFinset table id group.1.primeFactors
    (fun prime member => (valid prime member).ne_zero)
    (fun first left second right => (Nat.coprime_primes (valid first left) (valid second right)).mpr)
  refine ⟨value % group.1, Nat.mod_lt _ positive, ?_⟩
  intro prime member
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mem_primeFactors member)]
  exact residues prime member

def labels (ell : ℝ) (draw : Lists.Draw (depth ell) (samples ell)) (table : ℕ → ℕ) :=
  fun slot pick => table (draw.modulus slot pick) % draw.modulus slot pick

theorem same_record (eligible : Extension ell (log width) (log start) chosen) (large : 10 ^ 24 ≤ ell)
    {left right : ℕ → ℕ} {origin : ℕ}
    (first : ∀ prime ∈ group.1.primeFactors, origin % prime = left prime % prime)
    (second : ∀ prime ∈ group.1.primeFactors, origin % prime = right prime % prime)
    (same : labels ell draw left = labels ell draw right) (threshold : ℝ) :
    Lists.kept (score chosen ell width start left group draw) threshold =
      Lists.kept (score chosen ell width start right group draw) threshold := by
  exact congrArg (fun test => Lists.kept test threshold) (score_congr eligible large
    (fun prime member => (first prime member).symm.trans (second prime member))
    (fun slot pick => congrFun (congrFun same slot) pick))

def Listed (ell : ℝ) (window : ℕ) (residue : ℕ → ℕ) : Prop :=
  ∃ prime ∈ firstPanel window, ∃ start : ℕ,
    let width := (window - 1) / prime
    let chosen := denominators ell width start
    0.36 * log width ≤ log start ∧ log (2 * (start : ℝ)) ≤ 0.365 * log width ∧
    (block start).Nonempty ∧ 0 < width ∧ Ready ell ∧ Extension ell (log width) (log start) chosen ∧
    ∃ group draw, Successful chosen ell width start (Buchstab.inherited residue prime) group draw

theorem listed {window : ℕ} {residue : ℕ → ℕ} (ready : Ready ell)
    (found : Square.Extracted ell window residue) : Listed ell window residue := by
  obtain ⟨prime, member, start, chosen, lower, upper, inhabited, fixed, eligible, _, positive, profit⟩ := found
  subst chosen
  exact ⟨prime, member, start, lower, upper, inhabited, positive, ready, eligible,
    successful ready positive inhabited eligible profit⟩

end Jacobsthal.Cartesian
