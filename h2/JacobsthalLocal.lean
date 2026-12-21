-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalRange
public import JacobsthalDecay

@[expose] public section

open Real

noncomputable section

namespace Jacobsthal.Signed.Node

def value (balance : Profile) (node : Node) := balance node.upper (node.height / node.top)

def noise (bottom : ℝ) (node : Node) := exp (-1.01 * (node.height / bottom))

def reserve (coefficient : ℝ) := 72000000 * coefficient

structure Estimates (width : ℕ) (bottom : ℝ) (profile balance : Profile) (coefficient : ℝ) : Prop where
  mesh : Mesh width bottom
  nonnegative : 0 ≤ coefficient
  flat : ∀ state : ℝ, state ≤ 3 → profile true state = 2
  unit : ∀ state : ℝ, state ≤ 3 → balance true state = 1
  harmonic : ∀ node, Valid width bottom node → ¬node.stopped →
    |row bottom node (value balance) - value balance node| ≤ coefficient * noise bottom node
  main : ∀ node, Valid width bottom node → ¬node.stopped →
    |mainError profile node.upper node.height bottom node.top| ≤ coefficient * noise bottom node
  boundary : ∀ node, Valid width bottom node → ¬node.stopped →
    -(coefficient * noise bottom node) ≤ defect profile node.upper node.frame node.height bottom

variable {width : ℕ} {bottom coefficient : ℝ} {node : Node} {profile balance : Profile}

theorem noise_estimate (valid : Valid width bottom node) (active : ¬node.stopped) :
    noise bottom node ≤ 36000000 * amplitude bottom node := by
  have pos := valid.bottom_pos
  have high := valid.height_pos
  obtain ⟨large, inside⟩ := valid.state_bounds active
  have both := Tilt.decay_bounds large inside
  have selected : (node.height / bottom) ^ (1.04 : ℝ) * noise bottom node ≤ 36000000 * gauge node := by
    unfold gauge
    split
    · exact both.1
    · exact both.2
  have paid := mul_le_mul_of_nonneg_left selected (show 0 ≤ tailCost bottom node by
    unfold tailCost; positivity)
  rw [← mul_assoc, tailCost, ← Real.mul_rpow (by positivity) (by positivity),
    div_mul_div_cancel₀ high.ne', div_self pos.ne', Real.one_rpow, one_mul, mul_left_comm] at paid
  exact paid

namespace Estimates

variable (facts : Estimates width bottom profile balance coefficient)

include facts

theorem reserve_nonneg : 0 ≤ reserve coefficient := mul_nonneg (by norm_num) facts.nonnegative

theorem room (valid : Valid width bottom node) (active : ¬node.stopped) :
    2 * (coefficient * noise bottom node) ≤ budget bottom (reserve coefficient) node -
      row bottom node (budget bottom (reserve coefficient)) := by
  refine le_trans ?_ (facts.mesh.budget_room valid active facts.reserve_nonneg)
  unfold reserve
  linarith only [mul_le_mul_of_nonneg_left (noise_estimate valid active) facts.nonnegative]

theorem envelope : Envelope width bottom profile (value balance) (budget bottom (reserve coefficient)) := by
  refine ⟨facts.mesh.big, facts.mesh.fits, facts.flat, ?_, ?_, ?_, ?_, ?_⟩
  · intro residue
    have valid := valid_root residue facts.mesh.positive facts.mesh.fits
    apply facts.unit
    change log width / (log width / 3) ≤ 3
    exact (div_le_iff₀ valid.top_pos).mpr (by simp only [root]; linarith)
  · intro endpoint valid last
    rw [value, last.2.1]
    exact facts.unit _ ((div_le_iff₀ valid.top_pos).mpr last.2.2)
  · intro endpoint _ last
    exact (budget_end _ _ last).symm.le
  · intro parent valid active
    have estimate := facts.harmonic parent valid active
    linarith only [estimate, abs_nonneg (row bottom parent (value balance) - value balance parent),
      facts.room valid active]
  · intro parent valid active
    unfold discarded
    linarith only [facts.room valid active, facts.boundary parent valid active,
      (abs_le.mp (facts.main parent valid active)).1]

theorem first_return (residue : ℕ → ℕ) {offset : ℝ} (nonnegative : 0 ≤ offset) :
    let start := root width residue
    let loss := multiplier (reserve coefficient) * (bottom / log width) ^ (1.04 : ℝ)
    |total width bottom start (fun _ => 1) - 1| ≤ loss ∧
    total width bottom start (endpointEnergy profile offset width) ≤
      energy profile offset width residue + (1 + offset) * loss ∧
    ∀ threshold : ℝ, 0 ≤ threshold → total width bottom start (below width threshold) ≤
      200000000 * threshold ^ (1.04 : ℝ) := by
  have bounds := facts.envelope.first_return residue nonnegative
    (facts.mesh.initial residue facts.reserve_nonneg)
  exact ⟨bounds.1, bounds.2.1, fun _ nonneg => facts.mesh.tail residue nonneg⟩

end Estimates

end Jacobsthal.Signed.Node
