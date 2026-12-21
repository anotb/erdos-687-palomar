-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalEnvelope
public import JacobsthalReturn

@[expose] public section

open Real Jacobsthal.Return

noncomputable section

namespace Jacobsthal.Signed.Node

theorem Valid.cut_height {width : ℕ} {bottom : ℝ} {node : Node}
    (valid : Valid width bottom node) (big : 16 ≤ bottom) :
    log (cutWidth width node) ≤ node.height := by
  have large : 16000 ≤ cutWidth width node := valid.cut_large big
  have positive : 0 < (cutWidth width node : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [valid.height_eq]
  apply Real.log_le_log positive
  unfold cutWidth
  exact Nat.cast_div_le.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le width 1)) (Nat.cast_nonneg _))

namespace Envelope

abbrev Slots (width : ℕ) (bottom : ℝ) (residue : ℕ → ℕ) :=
  Fin (leaves bottom (root width residue)).length

variable {width : ℕ} {bottom : ℝ} {residue : ℕ → ℕ} {profile : Profile}
  {harmonic budget : Node → ℝ} {offset : ℝ} {parent : Window}
  {child : Slots width bottom residue → Tree}

def endpoint (index : Slots width bottom residue) : Node :=
  (leaves bottom (root width residue)).get index

theorem total_sum (pay : Node → ℝ) :
    total width bottom (root width residue) pay =
      ∑ index : Slots width bottom residue, density width (endpoint index) * pay (endpoint index) := by
  let endpoints := leaves bottom (root width residue)
  let charge := fun node => density width node * pay node
  change (endpoints.map charge).sum = ∑ index, (charge ∘ endpoints.get) index
  rw [← List.sum_ofFn, ← List.map_ofFn, List.ofFn_get]

theorem endpoint_valid (facts : Envelope width bottom profile harmonic budget)
    (index : Slots width bottom residue) :
    Valid width bottom (endpoint index) ∧ (endpoint index).stopped :=
  (valid_root residue facts.positive facts.fits).leaf (List.get_mem _ index)

structure Realization (profile : Profile) (offset : ℝ) (parent : Window)
    (child : Slots width bottom residue → Tree) : Prop where
  height : parent.height = log width
  energy_eq : parent.energy = energy profile offset width residue
  next_divisor : ∀ index, (child index).root.divisor =
    parent.divisor * (endpoint index).frame.divisor
  next_ratio : ∀ index, (child index).root.ratio = (endpoint index).height / log width
  next_height : ∀ index, (child index).root.height = log (cutWidth width (endpoint index))
  next_energy : ∀ index, (child index).root.energy = endpointEnergy profile offset width (endpoint index)

theorem Realization.weight (model : Realization profile offset parent child)
    (index : Slots width bottom residue) :
    parent.weight (child index).root = density width (endpoint index) := by
  rw [Window.weight, model.next_divisor, model.next_ratio, mul_assoc, density]
  simpa only [mul_one] using mul_div_mul_left (1 : ℝ)
    (((endpoint index).frame.divisor : ℝ) * ((endpoint index).height / log width) ^ 2)
    parent.divisor_pos.ne'

theorem Realization.mass (model : Realization profile offset parent child) :
    Tree.mass parent child = total width bottom (root width residue) (fun _ => 1) := by
  rw [Tree.mass, total_sum]
  exact Finset.sum_congr rfl fun index _ => by rw [model.weight, mul_one]

theorem Realization.energy_sum (model : Realization profile offset parent child) :
    (∑ index, parent.weight (child index).root * (child index).root.energy) =
      total width bottom (root width residue) (endpointEnergy profile offset width) := by
  rw [total_sum]
  exact Finset.sum_congr rfl fun index _ => by rw [model.weight, model.next_energy]

theorem Realization.shrink (model : Realization profile offset parent child)
    (facts : Envelope width bottom profile harmonic budget) (index : Slots width bottom residue) :
    (child index).root.height ≤ (child index).root.ratio * parent.height ∧
    (child index).root.height ≤ 0.61 * parent.height := by
  obtain ⟨valid, stopped⟩ := facts.endpoint_valid index
  have positive : 0 < log width := valid.height_pos.trans_le valid.height_le
  have cut := valid.cut_height facts.big
  rw [model.next_height, model.next_ratio, model.height, div_mul_cancel₀ _ positive.ne']
  exact ⟨cut, cut.trans ((valid.shrink stopped).2.trans
    (mul_le_mul_of_nonneg_right (by norm_num) positive.le))⟩

theorem scheduled (facts : Envelope width bottom profile harmonic budget)
    (model : Realization profile offset parent child) {constant cutoff base : ℝ}
    (offset_nonneg : 0 ≤ offset) (constant_nonneg : 0 ≤ constant)
    (initial : budget (root width residue) ≤ constant * (bottom / log width) ^ (1.04 : ℝ))
    (cutoff_nonneg : 0 ≤ cutoff) (base_pos : 0 < base) (active : 1 ≤ parent.height / base)
    (schedule : bottom / log width = cutoff * (1 + log (parent.height / base)) ^ (-0.98 : ℝ))
    (room : parent.budget = Schedule.budget ((1 + offset) * constant) cutoff (parent.height / base))
    (room_next : ∀ index, (child index).root.budget =
      Schedule.budget ((1 + offset) * constant) cutoff ((child index).root.height / base))
    (small : Schedule.loss ((1 + offset) * constant) cutoff (parent.height / base) ≤ 1 / 2) :
    Tree.Local parent child (Schedule.loss ((1 + offset) * constant) cutoff (parent.height / base)) := by
  obtain ⟨mass_bound, energy_bound, _⟩ := facts.first_return residue offset_nonneg initial
  have loss_eq : Schedule.loss ((1 + offset) * constant) cutoff (parent.height / base) =
      (1 + offset) * (constant * (bottom / log width) ^ (1.04 : ℝ)) := by
    rw [Schedule.loss, schedule, mul_assoc]
  refine Tree.Local.scheduled (by positivity) cutoff_nonneg base_pos active rfl room room_next
    small ?_ ?_ (fun index => (model.shrink facts index).1) (fun index => (model.shrink facts index).2)
  · rw [model.mass, loss_eq]
    have loss_nonneg := (abs_nonneg _).trans mass_bound
    have increase := le_mul_of_one_le_left loss_nonneg (le_add_of_nonneg_right offset_nonneg)
    linarith only [increase, (abs_le.mp mass_bound).1]
  · rw [model.energy_sum, model.energy_eq, loss_eq]
    exact energy_bound

end Envelope

end Jacobsthal.Signed.Node
