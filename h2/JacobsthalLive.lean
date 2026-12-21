-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalStopCharge

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Node

def live (bottom : ℝ) (node : Node) : ℝ :=
  if node.stopped then 0 else amplitude bottom node

def liveSet (bottom : ℝ) (node : Node) : Finset ℕ :=
  (node.branches bottom).filter fun prime => ¬(node.next prime).stopped

def leftEnd (node : Node) : ℝ :=
  if node.upper then node.height / node.top - 1 else max 3 (node.height / node.top - 1)

def location (node : Node) (prime : ℕ) : ℝ :=
  (node.next prime).height / (node.next prime).top

def liveFactor (upper : Bool) (point : ℝ) : ℝ :=
  (1 + 1 / point) ^ (3.04 : ℝ) * (if upper then Tilt.Hneg point else Tilt.Hplus point)

variable {width : ℕ} {bottom : ℝ} {node : Node}

theorem live_location (valid : Valid width bottom node) (active : ¬node.stopped) {prime : ℕ}
    (member : prime ∈ liveSet bottom node) :
    leftEnd node ≤ location node prime ∧ location node prime ≤ node.height / bottom := by
  obtain ⟨branch, continuing⟩ := mem_filter.mp member
  obtain ⟨_, above, below⟩ := mem_band.mp branch
  have child := valid.next active branch
  have logPos : 0 < log prime := valid.bottom_pos.trans_le above
  have coordinate : location node prime = node.height / log prime - 1 := by
    change (node.height - log prime) / log prime = _
    rw [sub_div, div_self logPos.ne']
  have lower : node.height / node.top - 1 ≤ location node prime := by
    rw [coordinate]
    exact sub_le_sub (div_le_div_of_nonneg_left valid.height_pos.le logPos below.le) le_rfl
  constructor
  · unfold leftEnd
    split
    · exact lower
    · next odd =>
        have even : (node.next prime).upper = true := by simp [Node.next, odd]
        exact max_le ((le_div_iff₀ child.top_pos).mpr (child.upper_margin continuing even)) lower
  · rw [coordinate]
    exact (sub_le_self _ zero_le_one).trans
      (div_le_div_of_nonneg_left valid.height_pos.le valid.bottom_pos above)

theorem branch_amplitude (valid : Valid width bottom node) (active : ¬node.stopped) {prime : ℕ}
    (member : prime ∈ node.branches bottom) :
    weight node.height prime * amplitude bottom (node.next prime) =
      tailCost bottom node * (1 / (prime : ℝ) * liveFactor node.upper (location node prime)) := by
  have childPos : 0 < childHeight node.height prime := (valid.next active member).height_pos
  have ratioPos := div_pos valid.height_pos childPos
  have changeRatio : 1 + 1 / location node prime = node.height / childHeight node.height prime := by
    change 1 + 1 / (childHeight node.height prime / log prime) = _
    rw [one_div, inv_div]
    field_simp
    unfold childHeight
    ring
  have childTail : tailCost bottom (node.next prime) = tailCost bottom node *
      (node.height / childHeight node.height prime) ^ (1.04 : ℝ) := by
    unfold tailCost
    rw [← Real.mul_rpow (div_pos valid.bottom_pos valid.height_pos).le ratioPos.le,
      div_mul_div_cancel₀ valid.height_pos.ne']
    rfl
  have flipGauge : gauge (node.next prime) = if node.upper then Tilt.Hneg (location node prime)
      else Tilt.Hplus (location node prime) := by
    cases parity : node.upper <;> simp [gauge, location, Node.next, parity]
  rw [amplitude, childTail, flipGauge, liveFactor, changeRatio,
    show (3.04 : ℝ) = (2 : ℕ) + 1.04 by norm_num,
    Real.rpow_add ratioPos, Real.rpow_natCast, weight]
  ring

theorem live_sum (valid : Valid width bottom node) (active : ¬node.stopped) :
    row bottom node (live bottom) = tailCost bottom node *
      ∑ prime ∈ liveSet bottom node, (1 / (prime : ℝ)) * liveFactor node.upper (location node prime) := by
  rw [row, liveSet, mul_sum, sum_filter]
  apply sum_congr rfl
  intro prime member
  by_cases returns : (node.next prime).stopped
  · simp [live, returns]
  · simpa only [live, ite_eq_right returns, ite_eq_left returns] using
      branch_amplitude valid active member

end Jacobsthal.Signed.Node
