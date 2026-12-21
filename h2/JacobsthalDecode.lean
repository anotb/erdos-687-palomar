-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalStopTail

@[expose] public section

open Real
open scoped Classical

namespace Jacobsthal.Signed.Node

def smallerFactors (value : ℕ) (top : ℝ) : Prop :=
  ∀ prime : ℕ, prime.Prime → prime ∣ value → log prime < top

theorem smallerFactors.mono {value : ℕ} {top bound : ℝ} (small : smallerFactors value top)
    (above : top ≤ bound) : smallerFactors value bound :=
  fun prime isPrime divides => (small prime isPrime divides).trans_le above

theorem same_largest {left right first second : ℕ} (leftPrime : left.Prime)
    (rightPrime : right.Prime) (leftSmall : smallerFactors first (log left))
    (rightSmall : smallerFactors second (log right)) (equal : left * first = right * second) :
    left = right := by
  by_contra distinct
  have leftLater : left ∣ second := by
    have divides : left ∣ right * second := equal ▸ dvd_mul_right _ _
    exact (leftPrime.dvd_mul.mp divides).resolve_left fun hit =>
      distinct ((Nat.prime_dvd_prime_iff_eq leftPrime rightPrime).mp hit)
  have rightLater : right ∣ first := by
    have divides : right ∣ left * first := equal.symm ▸ dvd_mul_right _ _
    exact (rightPrime.dvd_mul.mp divides).resolve_left fun hit =>
      distinct ((Nat.prime_dvd_prime_iff_eq rightPrime leftPrime).mp hit).symm
  exact lt_asymm (leftSmall right rightPrime rightLater) (rightSmall left leftPrime leftLater)

variable {node first second : Node} {bottom : ℝ} {left right : ℕ}

theorem leaf_suffix (member : first ∈ leaves bottom node) (small : smallerFactors left first.top) :
    ∃ factor, first.frame.divisor * left = node.frame.divisor * factor ∧ smallerFactors factor node.top := by
  induction node using (measure rank).wf.induction with
  | h node previous =>
  rw [leaves] at member
  split at member
  · rw [List.mem_singleton] at member
    subst first
    exact ⟨left, rfl, small⟩
  · obtain ⟨branch, _, below⟩ := List.mem_flatMap.mp member
    obtain ⟨firstPrime, _, firstBelow⟩ := mem_band.mp branch.property
    obtain ⟨factor, product, smaller⟩ := previous (node.next branch.val) (rank_drop branch.property) below
    refine ⟨branch.val * factor, product.trans (Nat.mul_assoc _ _ _), ?_⟩
    intro prime isPrime divides
    rcases isPrime.dvd_mul.mp divides with hit | later
    · exact ((Nat.prime_dvd_prime_iff_eq isPrime firstPrime).mp hit).symm ▸ firstBelow
    · exact (smaller prime isPrime later).trans firstBelow

theorem decode_leaf (positive : 0 < node.frame.divisor)
    (firstMember : first ∈ leaves bottom node) (secondMember : second ∈ leaves bottom node)
    (leftSmall : smallerFactors left first.top) (rightSmall : smallerFactors right second.top)
    (equal : first.frame.divisor * left = second.frame.divisor * right) : first = second := by
  induction node using (measure rank).wf.induction with
  | h node previous =>
  rw [leaves] at firstMember secondMember
  split at firstMember <;> rename_i condition
  · simp only [condition, ite_true, List.mem_singleton] at firstMember secondMember
    exact firstMember.trans secondMember.symm
  · rw [ite_eq_right condition] at secondMember
    obtain ⟨branch, _, firstBelow⟩ := List.mem_flatMap.mp firstMember
    obtain ⟨other, _, secondBelow⟩ := List.mem_flatMap.mp secondMember
    obtain ⟨factor, product, smaller⟩ := leaf_suffix firstBelow leftSmall
    obtain ⟨tail, otherProduct, later⟩ := leaf_suffix secondBelow rightSmall
    have common : node.frame.divisor * branch.val * factor = node.frame.divisor * other.val * tail :=
      product.symm.trans (equal.trans otherProduct)
    rw [mul_assoc, mul_assoc] at common
    have prime := (mem_band.mp branch.property).1
    have same : branch = other := Subtype.ext (same_largest prime (mem_band.mp other.property).1
      smaller later (Nat.mul_left_cancel positive common))
    subst other
    exact previous _ (rank_drop branch.property) (Nat.mul_pos positive prime.pos) firstBelow secondBelow

namespace Envelope

theorem decode_slot {width : ℕ} {residue : ℕ → ℕ} {firstIndex secondIndex : Slots width bottom residue}
    (leftSmall : smallerFactors left (endpoint firstIndex).top)
    (rightSmall : smallerFactors right (endpoint secondIndex).top)
    (equal : (endpoint firstIndex).frame.divisor * left = (endpoint secondIndex).frame.divisor * right) :
    firstIndex = secondIndex := by
  have same := decode_leaf (node := root width residue) (bottom := bottom) Nat.zero_lt_one
    (List.get_mem _ firstIndex) (List.get_mem _ secondIndex) leftSmall rightSmall equal
  have pair := List.pairwise_iff_getElem.mp (leaves_divisor_pairwise bottom
    (node := root width residue) Nat.zero_lt_one)
  rcases lt_trichotomy firstIndex.val secondIndex.val with before | identical | after
  · exact (pair _ _ firstIndex.isLt secondIndex.isLt before (congrArg (fun point => point.frame.divisor) same)).elim
  · exact Fin.ext identical
  · exact (pair _ _ secondIndex.isLt firstIndex.isLt after (congrArg (fun point => point.frame.divisor) same.symm)).elim

end Envelope

end Jacobsthal.Signed.Node
