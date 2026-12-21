-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCatalogBound
public import JacobsthalGroupChoice

@[expose] public section

open Finset Real Filter
open scoped Classical

noncomputable section

namespace Jacobsthal.Cartesian

open Denominator Signed.Boundary

def family (chosen : Finset ℕ) (ell : ℝ) (width start : ℕ) :=
  Square.retained chosen ell (log width - log start)

def term (chosen : Finset ℕ) (width : ℕ) (table : ℕ → ℕ) (prime : ℕ) (part : Finset ℕ) :=
  Square.coefficient chosen part * Square.err width table prime part

def payoff (chosen : Finset ℕ) (width start : ℕ) (table : ℕ → ℕ) (part : Finset ℕ) :=
  ∑ prime ∈ block start, term chosen width table prime part

def bucketScore (chosen : Finset ℕ) (ell : ℝ) (width start : ℕ) (table : ℕ → ℕ) :=
  groupValue (family chosen ell width start) (key ell) (chooseTuple ell) (payoff chosen width start table)

def Ready (ell : ℝ) : Prop :=
  10 ^ 24 ≤ ell ∧ gap ≤ ell ∧
  ∀ height top : ℝ, ∀ chosen : Finset ℕ, Extension ell height top chosen →
    (∑ group ∈ (Square.retained chosen ell (height - top)).image (key ell),
      ((options group).card : ℝ)) ≤ exp (height - top + 1.01 * gain ell)

theorem eventually_ready : ∀ᶠ ell : ℝ in atTop, Ready ell := by
  filter_upwards [eventually_ge_atTop (10 ^ 24 : ℝ), eventually_ge_atTop gap, catalog_bound]
    with ell large wide estimate
  exact ⟨large, wide, estimate⟩

variable {chosen : Finset ℕ} {ell : ℝ} {width start : ℕ} {table : ℕ → ℕ}

theorem harvest (ready : Ready ell) (positive : 0 < width) (inhabited : (block start).Nonempty)
    (eligible : Extension ell (log width) (log start) chosen)
    (profit : (block start).card * ((width : ℝ) / start * (0.04 * gain ell)) ≤
      ∑ prime ∈ block start, Square.signal chosen ell width start table prime) :
    ∃ group ∈ (family chosen ell width start).image (key ell),
      (options group).card * ((block start).card * exp (-1.1 * gain ell)) ≤
        ∑ entry ∈ options group, bucketScore chosen ell width start table group entry := by
  have huge : 100 ≤ gain ell := by unfold gain; nlinarith [ready.1]
  have startPos : 0 < start := by
    obtain ⟨prime, member⟩ := inhabited
    obtain ⟨low, high, _⟩ := mem_block.mp member
    omega
  have total : (block start).card * ((width : ℝ) / start * (0.04 * gain ell)) ≤
      ∑ part ∈ family chosen ell width start, payoff chosen width start table part := by
    unfold payoff term family
    rw [sum_comm]
    exact profit
  have countPos := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr inhabited)
  have nonempty : (family chosen ell width start).Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty, sum_empty] at total
    have price : 0 < gain ell := by linarith
    exact total.not_gt (by positivity)
  apply group_choice _ _ _ _ _ nonempty (fun _ member => tuple_fits eligible ready.1 member)
  refine le_trans ?_ total
  have bound := ready.2.2 _ _ _ eligible
  refine (mul_le_mul_of_nonneg_right bound (by positivity :
    0 ≤ (block start).card * exp (-1.1 * gain ell))).trans ?_
  rw [mul_left_comm, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ countPos.le
  refine le_trans (b := exp (log width - log start)) (exp_le_exp.mpr (by linarith)) ?_
  rw [exp_sub, exp_log (Nat.cast_pos.mpr positive), exp_log (Nat.cast_pos.mpr startPos)]
  exact le_mul_of_one_le_right (by positivity) (by linarith)

theorem draw_group (ready : Ready ell)
    (eligible : Extension ell (log width) (log start) chosen)
    {group : GroupKey (depth ell)} (present : group ∈ (family chosen ell width start).image (key ell))
    {score : (Fin (depth ell) → ℕ) → ℝ} {target : ℝ}
    (large : (options group).card * target ≤ ∑ entry ∈ options group, score entry) :
    ∃ draw : Lists.Draw (depth ell) (samples ell),
      draw.box = (fun slot => exp (base (group.2 slot))) ∧
      (∀ slot pick, draw.modulus slot pick ∈ box (group.2 slot)) ∧
      (samples ell : ℝ) ^ depth ell * target ≤
        ∑ choice : Lists.Choice (depth ell) (samples ell),
          score (fun slot => draw.modulus slot (choice slot)) := by
  obtain ⟨part, member, rfl⟩ := mem_image.mp present
  refine sample_draw (sample_pos (by linarith [ready.1])) (fun _ => exp_pos _)
    ?_ ?_ (fun _ _ => coherent_boxes _ _) score large
  · intro slot prime listed
    obtain ⟨isPrime, above, _⟩ := mem_bin.mp listed
    exact ⟨(le_log_iff_exp_le (Nat.cast_pos.mpr isPrime.pos)).mp above.le, isPrime⟩
  intro slot
  have above := (supply_mem (tuple_supply eligible ready.1 member slot)).2.1
  have upper := (mem_bin.mp ((mem_arrangements.mp (tuple_fits eligible ready.1 member)).1 slot)).2.2
  exact room (by linarith [ready.1]) ready.2.1 (above.le.trans upper)

end Jacobsthal.Cartesian
