-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalExcursion

@[expose] public section

open Real
open scoped Classical

namespace Jacobsthal.Signed.Node

variable {bottom : ℝ} {node endpoint : Node}

theorem leaf_factor (member : endpoint ∈ leaves bottom node) :
    ∃ factor : ℕ, endpoint.frame.divisor = node.frame.divisor * factor ∧
      ∀ prime : ℕ, prime.Prime → prime ∣ factor → log prime < node.top := by
  induction node using (measure rank).wf.induction with
  | h node previous =>
  rw [leaves] at member
  split at member
  · rw [List.mem_singleton] at member
    subst endpoint
    exact ⟨1, (mul_one _).symm, fun _ isPrime divides => (isPrime.not_dvd_one divides).elim⟩
  · obtain ⟨branch, _, below⟩ := List.mem_flatMap.mp member
    obtain ⟨firstPrime, _, firstBelow⟩ := mem_band.mp branch.property
    obtain ⟨factor, product, smaller⟩ := previous (node.next branch.val)
      (rank_drop branch.property) below
    refine ⟨branch.val * factor, product.trans (Nat.mul_assoc _ _ _), ?_⟩
    intro prime isPrime divides
    rcases isPrime.dvd_mul.mp divides with first | later
    · exact ((Nat.prime_dvd_prime_iff_eq isPrime firstPrime).mp first).symm ▸ firstBelow
    · exact (smaller prime isPrime later).trans firstBelow

theorem same_branch {left right : ℕ} {first second : Node}
    (positive : 0 < node.frame.divisor)
    (leftPrime : left.Prime) (rightPrime : right.Prime)
    (firstMember : first ∈ leaves bottom (node.next left))
    (secondMember : second ∈ leaves bottom (node.next right))
    (equal : first.frame.divisor = second.frame.divisor) : left = right := by
  obtain ⟨leftFactor, leftProduct, leftSmall⟩ := leaf_factor firstMember
  obtain ⟨rightFactor, rightProduct, rightSmall⟩ := leaf_factor secondMember
  have common : node.frame.divisor * left * leftFactor = node.frame.divisor * right * rightFactor :=
    leftProduct.symm.trans (equal.trans rightProduct)
  rw [mul_assoc, mul_assoc] at common
  have products := Nat.mul_left_cancel positive common
  by_contra distinct
  have leftLater : left ∣ rightFactor := by
    have divides : left ∣ right * rightFactor := products ▸ dvd_mul_right _ _
    exact (leftPrime.dvd_mul.mp divides).resolve_left fun dividesPrime =>
      distinct ((Nat.prime_dvd_prime_iff_eq leftPrime rightPrime).mp dividesPrime)
  have rightLater : right ∣ leftFactor := by
    have divides : right ∣ left * leftFactor := products.symm ▸ dvd_mul_right _ _
    exact (rightPrime.dvd_mul.mp divides).resolve_left fun dividesPrime =>
      distinct ((Nat.prime_dvd_prime_iff_eq rightPrime leftPrime).mp dividesPrime).symm
  exact lt_asymm (leftSmall right rightPrime rightLater) (rightSmall left leftPrime leftLater)

theorem leaves_divisor_pairwise (bottom : ℝ) {node : Node}
    (positive : 0 < node.frame.divisor) :
    (leaves bottom node).Pairwise fun first second => first.frame.divisor ≠ second.frame.divisor := by
  induction node using (measure rank).wf.induction with
  | h node previous =>
  rw [leaves]
  split
  · simp
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro branch _
      exact previous (node.next branch.val) (rank_drop branch.property)
        (Nat.mul_pos positive (mem_band.mp branch.property).1.pos)
    · apply (node.branches bottom).attach.nodup_toList.pairwise_of_forall_ne
      intro left _ right _ different first firstMember second secondMember equal
      exact different (Subtype.ext (same_branch positive (mem_band.mp left.property).1
        (mem_band.mp right.property).1 firstMember secondMember equal))

theorem leaves_divisor_nodup (bottom : ℝ) {node : Node} (positive : 0 < node.frame.divisor) :
    ((leaves bottom node).map fun endpoint => endpoint.frame.divisor).Nodup :=
  List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr (leaves_divisor_pairwise bottom positive))

theorem Valid.leaves_divisor_nodup {width : ℕ} (valid : Valid width bottom node) :
    ((leaves bottom node).map fun endpoint => endpoint.frame.divisor).Nodup :=
  Node.leaves_divisor_nodup bottom valid.divisor_pos

theorem root_leaves_divisor_nodup (width : ℕ) (residue : ℕ → ℕ) (bottom : ℝ) :
    ((leaves bottom (root width residue)).map fun endpoint => endpoint.frame.divisor).Nodup :=
  leaves_divisor_nodup bottom (node := root width residue) Nat.zero_lt_one

end Jacobsthal.Signed.Node
