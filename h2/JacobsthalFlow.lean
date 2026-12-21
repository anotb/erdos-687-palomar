-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalExcursion

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Node

def density (width : ℕ) (node : Node) : ℝ :=
  1 / ((node.frame.divisor : ℝ) * (node.height / log width) ^ 2)

def total (width : ℕ) (bottom : ℝ) (node : Node) (pay : Node → ℝ) : ℝ :=
  ((leaves bottom node).map fun endpoint ↦ density width endpoint * pay endpoint).sum

def row (bottom : ℝ) (node : Node) (pay : Node → ℝ) : ℝ :=
  ∑ prime ∈ node.branches bottom, weight node.height prime * pay (node.next prime)

variable {width : ℕ} {bottom : ℝ} {node : Node}

theorem density_nonneg (width : ℕ) (node : Node) : 0 ≤ density width node := by
  unfold density
  positivity

theorem density_root (residue : ℕ → ℕ) (positive : 0 < log width) :
    density width (root width residue) = 1 := by
  simp [density, root, Buchstab.Frame.root, positive.ne']

theorem density_step (valid : Valid width bottom node) (prime : ℕ) :
    density width (node.next prime) = density width node * weight node.height prime := by
  have pos := valid.height_pos
  have enough := pos.trans_le valid.height_le
  change 1 / ((↑(node.frame.divisor * prime) : ℝ) * (childHeight node.height prime / log width) ^ 2) = _
  rw [Nat.cast_mul, density, weight]
  by_cases zero : prime = 0
  · simp [zero]
  by_cases short : childHeight node.height prime = 0
  · simp [short]
  have positive := valid.divisor_pos
  field_simp

private theorem flatten_pay {Index : Type} (indices : List Index) (children : Index → List Node)
    (charge : Node → ℝ) : ((indices.flatMap children).map charge).sum =
    (indices.map fun index ↦ ((children index).map charge).sum).sum := by
  induction indices with
  | nil => simp
  | cons head rest induction => simp [induction]

theorem total_step (width : ℕ) (bottom : ℝ) (pay : Node → ℝ) (active : ¬node.stopped) :
    total width bottom node pay =
      ∑ prime ∈ node.branches bottom, total width bottom (node.next prime) pay := by
  unfold total
  rw [leaves, ite_eq_right active, flatten_pay, Finset.sum_map_toList]
  exact sum_attach _ (fun prime ↦ ((leaves bottom (node.next prime)).map
    fun endpoint ↦ density width endpoint * pay endpoint).sum)

theorem total_neg (width : ℕ) (bottom : ℝ) (node : Node) (pay : Node → ℝ) :
    total width bottom node (fun endpoint ↦ -pay endpoint) = -total width bottom node pay := by
  unfold total
  induction leaves bottom node with
  | nil => simp
  | cons head rest induction =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, induction, mul_neg, neg_add]

theorem row_neg (bottom : ℝ) (node : Node) (pay : Node → ℝ) :
    row bottom node (fun child ↦ -pay child) = -row bottom node pay := by
  simp [row]

theorem row_add (bottom : ℝ) (node : Node) (first second : Node → ℝ) :
    row bottom node (fun child ↦ first child + second child) =
      row bottom node first + row bottom node second := by
  simp [row, mul_add, sum_add_distrib]

theorem row_scale (bottom : ℝ) (node : Node) (factor : ℝ) (pay : Node → ℝ) :
    row bottom node (fun child ↦ factor * pay child) = factor * row bottom node pay := by
  unfold row
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem total_bound {pay potential : Node → ℝ} (valid : Valid width bottom node)
    (atStop : ∀ endpoint, Valid width bottom endpoint → endpoint.stopped → pay endpoint ≤ potential endpoint)
    (atStep : ∀ parent, Valid width bottom parent → ¬parent.stopped →
      row bottom parent potential ≤ potential parent) :
    total width bottom node pay ≤ density width node * potential node := by
  induction node using (measure rank).wf.induction with
  | h node induction =>
    by_cases returned : node.stopped
    · rw [total, leaves, ite_eq_left returned, List.map_singleton, List.sum_singleton]
      exact mul_le_mul_of_nonneg_left (atStop node valid returned) (density_nonneg _ _)
    rw [total_step _ _ _ returned]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (atStep node valid returned) (density_nonneg _ _))
    rw [row, mul_sum]
    apply sum_le_sum
    intro prime member
    rw [← mul_assoc, ← density_step valid]
    exact induction _ (rank_drop member) (valid.next returned member)

theorem root_bound {pay potential : Node → ℝ} (residue : ℕ → ℕ)
    (positive : 0 < bottom) (fits : bottom ≤ log width / 3)
    (atStop : ∀ endpoint, Valid width bottom endpoint → endpoint.stopped → pay endpoint ≤ potential endpoint)
    (atStep : ∀ parent, Valid width bottom parent → ¬parent.stopped →
      row bottom parent potential ≤ potential parent) :
    total width bottom (root width residue) pay ≤ potential (root width residue) := by
  have bound := total_bound (valid_root residue positive fits) atStop atStep
  rwa [density_root residue (by linarith), one_mul] at bound

def score (profile : Profile) (node : Node) : ℝ :=
  defect profile node.upper node.frame node.height node.top

def discarded (profile : Profile) (bottom : ℝ) (node : Node) : ℝ :=
  defect profile node.upper node.frame node.height bottom +
    mainError profile node.upper node.height bottom node.top

theorem score_transfer (profile : Profile) (valid : Valid width bottom node) :
    row bottom node (score profile) = score profile node - discarded profile bottom node := by
  have recurrence := transfer profile node.upper node.frame valid.top_le valid.size
  unfold score discarded row branches
  simp only [next]
  linarith only [recurrence]

end Jacobsthal.Signed.Node
