-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPanel
public import JacobsthalSlabMass
public import JacobsthalDyadic
public import JacobsthalEnergyFloor

@[expose] public section

open Real Filter Finset

namespace Jacobsthal.Signed.Boundary

open Buchstab

def PanelChoice (width : ℕ) (residue : ℕ → ℕ) (price : ℝ) : Prop :=
  ∃ prime ∈ firstPanel width, ∃ start : ℕ,
    let child := (width - 1) / prime
    0.36 * log child ≤ log start ∧ log (2 * (start : ℝ)) ≤ 0.365 * log child ∧
    (block start).Nonempty ∧ (∑ other ∈ block start, panelPay child (inherited residue prime) other) ≤
      (block start).card * price

noncomputable def panelFactor (constant : ℝ) : ℝ :=
  2 * ((89 * constant + 544) / slabRate 0.27 0.28) / slabRate 0.361 0.364

theorem Inputs.panel_explicit {profile : Profile} {threshold constant : ℝ}
    (facts : Inputs profile threshold constant) :
    0 < panelFactor constant ∧ ∀ᶠ width : ℕ in atTop, ∀ residue,
      PanelChoice width residue (panelFactor constant * Node.energy profile (constant + 1) width residue) := by
  let outer := slabRate 0.27 0.28
  let inner := slabRate 0.361 0.364
  obtain ⟨outerPos, first⟩ := slab_rate (by norm_num : (0 : ℝ) < 0.27)
    (by norm_num : (0.27 : ℝ) < 0.28)
  obtain ⟨innerPos, second⟩ := slab_rate (by norm_num : (0 : ℝ) < 0.361)
    (by norm_num : (0.361 : ℝ) < 0.364)
  change 0 < outer at outerPos
  change 0 < inner at innerPos
  obtain ⟨start, enough⟩ := eventually_atTop.mp second
  have nonneg := facts.nonneg
  let cost := 89 * constant + 544
  have costPos : 0 < cost := by unfold cost; positivity
  change 0 < 2 * (cost / outer) / inner ∧ _
  refine ⟨by positivity, ?_⟩
  filter_upwards [log_budget_limit.eventually first, log_budget_limit.eventually_ge_atTop 2000,
    log_budget_limit.eventually_ge_atTop (4 * threshold), log_budget_limit.eventually_ge_atTop (2 * start)]
    with width low high long late residue
  change outer ≤ ∑ prime ∈ firstPanel width, 1 / (prime : ℝ) at low
  have nonempty : (firstPanel width).Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty, sum_empty] at low
    exact outerPos.not_ge low
  let pay := Node.energy profile (constant + 1) width residue
  have floorBound : 1 ≤ pay := facts.energy_one (by linarith) residue
  have payPos := zero_lt_one.trans_le floorBound
  let price := cost / outer * pay
  have total : (∑ prime ∈ firstPanel width, 1 / (prime : ℝ) *
        panelSum ((width - 1) / prime) (inherited residue prime)) ≤
      ∑ prime ∈ firstPanel width, 1 / (prime : ℝ) * price := by
    rw [← sum_mul]
    refine (facts.panel_bound residue high long).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right low (by unfold price; positivity : 0 ≤ price)))
    unfold price
    rw [← mul_assoc, mul_div_cancel₀ _ outerPos.ne']
    change pay + (89 * constant + 543) ≤ cost * pay
    unfold cost
    nlinarith
  obtain ⟨prime, member, cheap⟩ := exists_le_of_sum_le nonempty total
  have primePos : (0 : ℝ) < prime := Nat.cast_pos.mpr (mem_band.mp member).1.pos
  have cap := le_of_mul_le_mul_left cheap (by positivity : 0 < 1 / (prime : ℝ))
  have scale := (panel_height high member).2.2
  let child := (width - 1) / prime
  have large : 1000 ≤ log child := by unfold child; linarith
  have ready : start ≤ log child := by unfold child; linarith
  obtain ⟨base, above, below, inhabited, average⟩ := pick_dyadic large
    (panelPay child (inherited residue prime)) (panel_nonneg _ _) innerPos (enough _ ready) cap
  refine ⟨prime, member, base, above, below, inhabited, average.trans_eq ?_⟩
  unfold price pay panelFactor cost outer inner
  ring

theorem Inputs.panel_choice {profile : Profile} {threshold constant : ℝ}
    (facts : Inputs profile threshold constant) :
    ∃ factor : ℝ, 0 < factor ∧ ∀ᶠ width : ℕ in atTop, ∀ residue,
      PanelChoice width residue (factor * Node.energy profile (constant + 1) width residue) :=
  ⟨_, facts.panel_explicit⟩

end Jacobsthal.Signed.Boundary
