-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSigned

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed

open Buchstab

structure Node where
  frame : Frame
  height : ℝ
  top : ℝ
  upper : Bool

namespace Node

def root (width : ℕ) (residue : ℕ → ℕ) : Node :=
  ⟨Frame.root width residue, log width, log width / 3, true⟩

def next (node : Node) (prime : ℕ) : Node :=
  ⟨node.frame.step prime, childHeight node.height prime, log prime, !node.upper⟩

def stopped (node : Node) : Prop :=
  node.frame.divisor ≠ 1 ∧ node.upper = true ∧ node.height ≤ 3 * node.top

def rank (node : Node) := ⌈exp node.top⌉₊

def branches (node : Node) (bottom : ℝ) : Finset ℕ := band bottom node.top

theorem rank_drop {node : Node} {bottom : ℝ} {prime : ℕ} (member : prime ∈ node.branches bottom) :
    (node.next prime).rank < node.rank := by
  obtain ⟨isPrime, _, smaller⟩ := mem_band.mp member
  have positive : (0 : ℝ) < prime := by exact_mod_cast isPrime.pos
  change ⌈exp (log prime)⌉₊ < ⌈exp node.top⌉₊
  rw [exp_log positive, Nat.ceil_natCast, Nat.lt_ceil]
  exact (log_lt_iff_lt_exp positive).mp smaller

def leaves (bottom : ℝ) (node : Node) : List Node :=
  if node.stopped then [node] else
    (node.branches bottom).attach.toList.flatMap fun prime ↦ leaves bottom (node.next prime.val)
termination_by node.rank
decreasing_by exact rank_drop prime.property

variable {width : ℕ} {residue : ℕ → ℕ} {bottom : ℝ} {node : Node}

structure Valid (width : ℕ) (bottom : ℝ) (node : Node) : Prop where
  frame : node.frame.Valid width
  height_eq : node.height = log ((width : ℝ) / node.frame.divisor)
  bottom_pos : 0 < bottom
  top_le : bottom ≤ node.top
  size : node.top ≤ node.height
  margin : ¬node.stopped → 2 * node.top ≤ node.height
  upper_margin : ¬node.stopped → node.upper = true → 3 * node.top ≤ node.height
  first_upper : node.frame.divisor = 1 → node.upper = true
  earlier : node.frame.divisor ≠ 1 → node.height + node.top ≤ log width
  pair : node.frame.divisor ≠ 1 → node.upper = true → node.height + 2 * node.top ≤ log width

theorem valid_root (residue : ℕ → ℕ) (positive : 0 < bottom) (fits : bottom ≤ log width / 3) :
    Valid width bottom (root width residue) := by
  refine ⟨Frame.root_valid width residue, ?_, positive, fits, ?_, ?_, ?_, fun _ ↦ rfl, ?_, ?_⟩
  · simp [root, Frame.root]
  · simp only [root]; linarith
  · intro _; simp only [root]; linarith
  · intro _ _; simp only [root]; linarith
  · simp [root, Frame.root]
  · simp [root, Frame.root]

theorem Valid.top_pos (valid : Valid width bottom node) : 0 < node.top :=
  valid.bottom_pos.trans_le valid.top_le

theorem Valid.height_pos (valid : Valid width bottom node) : 0 < node.height :=
  valid.top_pos.trans_le valid.size

theorem Valid.divisor_pos (valid : Valid width bottom node) : 0 < node.frame.divisor :=
  lt_of_le_of_lt (Nat.zero_le _) valid.frame.reduced

theorem Valid.width_pos (valid : Valid width bottom node) : 0 < width := by
  by_contra! failure
  have equal := Nat.eq_zero_of_le_zero failure
  have positive := valid.height_pos
  rw [valid.height_eq, equal] at positive
  simp at positive

theorem Valid.height_le (valid : Valid width bottom node) : node.height ≤ log width := by
  have pos : (0 : ℝ) < width := by exact_mod_cast valid.width_pos
  have lower : (1 : ℝ) ≤ node.frame.divisor := by exact_mod_cast valid.divisor_pos
  rw [valid.height_eq]
  exact log_le_log (div_pos pos (zero_lt_one.trans_le lower)) (div_le_self pos.le lower)

theorem Valid.next (valid : Valid width bottom node) (active : ¬node.stopped)
    {prime : ℕ} (member : prime ∈ node.branches bottom) : Valid width bottom (node.next prime) := by
  obtain ⟨isPrime, above, below⟩ := mem_band.mp member
  have longer : 1 < node.frame.divisor * prime :=
    isPrime.one_lt.trans_le (Nat.le_mul_of_pos_left _ valid.divisor_pos)
  have moved : (node.next prime).frame.divisor ≠ 1 := longer.ne'
  have height : (node.next prime).height = node.height - log prime := rfl
  have top : (node.next prime).top = log prime := rfl
  have twice := valid.margin active
  have triple (isUpper : (node.next prime).upper = true) :
      3 * (node.next prime).top ≤ (node.next prime).height ∨ (node.next prime).stopped := by
    by_cases close : (node.next prime).height ≤ 3 * (node.next prime).top
    · exact Or.inr ⟨moved, isUpper, close⟩
    exact Or.inl (le_of_not_ge close)
  refine ⟨valid.frame.step isPrime.pos, ?_, valid.bottom_pos, above, ?_, ?_, ?_,
    fun same ↦ (moved same).elim, ?_, ?_⟩
  · have widthPos : (0 : ℝ) < width := by exact_mod_cast valid.width_pos
    have primePos : (0 : ℝ) < prime := by exact_mod_cast isPrime.pos
    have divisorPos : (0 : ℝ) < node.frame.divisor := by exact_mod_cast valid.divisor_pos
    change node.height - log prime = log ((width : ℝ) / (↑(node.frame.divisor * prime) : ℝ))
    rw [valid.height_eq, Nat.cast_mul, ← div_div, log_div (by positivity) primePos.ne']
  · rw [height, top]; linarith
  · intro openChild
    by_cases upper : node.upper = true
    · rw [height, top]; linarith [valid.upper_margin active upper]
    · have flipped : (node.next prime).upper = true := by simp [Node.next, upper]
      linarith [(triple flipped).resolve_right openChild, show 0 < (node.next prime).top from
        valid.bottom_pos.trans_le above]
  · exact fun openChild isUpper ↦ (triple isUpper).resolve_right openChild
  · intro _; rw [height, top]; linarith [valid.height_le]
  · intro _ upper
    have odd : node.upper ≠ true := by
      intro even
      simp [Node.next, even] at upper
    have prior : node.frame.divisor ≠ 1 := fun same ↦ odd (valid.first_upper same)
    rw [height, top]
    linarith [valid.earlier prior]

theorem Valid.shrink (valid : Valid width bottom node) (returned : node.stopped) :
    bottom ≤ node.height ∧ node.height ≤ 3 / 5 * log width := by
  exact ⟨valid.top_le.trans valid.size, by
    linarith [valid.pair returned.1 returned.2.1, returned.2.2]⟩

theorem Valid.leaf {endpoint : Node} (valid : Valid width bottom node)
    (member : endpoint ∈ leaves bottom node) : Valid width bottom endpoint ∧ endpoint.stopped := by
  induction node using (measure rank).wf.induction with
  | h node induction =>
  rw [leaves] at member
  split at member
  next returned =>
    rw [List.mem_singleton] at member
    subst endpoint
    exact ⟨valid, returned⟩
  next active =>
    obtain ⟨prime, _, inside⟩ := List.mem_flatMap.mp member
    exact induction (node.next prime.val) (rank_drop prime.property)
      (valid.next active prime.property) inside

end Node

end Jacobsthal.Signed
