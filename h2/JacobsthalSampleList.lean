-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalScore

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Cartesian

open Denominator Signed.Boundary

variable {chosen : Finset ℕ} {ell : ℝ} {width start : ℕ} {table : ℕ → ℕ}
  {group : GroupKey (depth ell)} {draw : Lists.Draw (depth ell) (samples ell)}

theorem score_congr (eligible : Extension ell (log width) (log start) chosen) (large : 10 ^ 24 ≤ ell)
    {left right : ℕ → ℕ}
    (core : ∀ prime ∈ group.1.primeFactors, left prime % prime = right prime % prime)
    (labels : ∀ slot pick, let prime := draw.modulus slot pick
      left prime % prime = right prime % prime) :
    score chosen ell width start left group draw = score chosen ell width start right group draw := by
  funext prime candidate
  unfold score
  congr 1
  apply sum_congr rfl
  intro choice _
  unfold entry groupValue
  apply sum_congr rfl
  intro part present
  obtain ⟨member, same, equal⟩ := mem_filter.mp present
  have restore := unpack eligible large member
  rw [same, equal] at restore
  apply congrArg (fun error : ℝ => Square.coefficient chosen part * error)
  apply discrepancy_congr
  intro other inside
  rw [← restore] at inside
  rcases mem_union.mp inside with basePrime | drawn
  · exact core other basePrime
  obtain ⟨slot, _, rfl⟩ := mem_image.mp drawn
  exact labels slot (choice slot)

def hits (band : Finset ℕ) (table : ℕ → ℕ) (test : ℕ → ℕ → ℝ) (threshold : ℝ) :=
  band.filter fun prime => table prime % prime ∈ Lists.kept test threshold prime

structure Successful (chosen : Finset ℕ) (ell : ℝ) (width start : ℕ) (table : ℕ → ℕ)
    (group : GroupKey (depth ell)) (draw : Lists.Draw (depth ell) (samples ell)) : Prop where
  listed : group ∈ (family chosen ell width start).image (key ell)
  scales : draw.box = fun slot => exp (base (group.2 slot))
  bins : ∀ slot pick, draw.modulus slot pick ∈ box (group.2 slot)
  mean : (block start).card * exp (-1.1 * gain ell) ≤
    ∑ prime ∈ block start, score chosen ell width start table group draw prime (table prime % prime)
  coverage : (block start).card * exp (-2 * gain ell) ≤
    ((hits (block start) table (score chosen ell width start table group draw)
      (exp (-1.2 * gain ell))).card : ℝ)

theorem successful (ready : Ready ell) (positive : 0 < width) (inhabited : (block start).Nonempty)
    (eligible : Extension ell (log width) (log start) chosen)
    (profit : (block start).card * ((width : ℝ) / start * (0.04 * gain ell)) ≤
      ∑ prime ∈ block start, Square.signal chosen ell width start table prime) :
    ∃ group draw, Successful chosen ell width start table group draw := by
  obtain ⟨group, present, achieved⟩ := harvest ready positive inhabited eligible profit
  obtain ⟨draw, scales, bins, lower⟩ := draw_group ready eligible present achieved
  let test := score chosen ell width start table group draw
  have pos := sample_pos (ell := ell) (by linarith [ready.1])
  have mean : (block start).card * exp (-1.1 * gain ell) ≤
      ∑ prime ∈ block start, test prime (table prime % prime) := by
    unfold test
    rw [score_total, le_div_iff₀ (by positivity), mul_comm]
    exact lower
  refine ⟨group, draw, present, scales, bins, mean, ?_⟩
  have small (prime : ℕ) (member : prime ∈ block start) :
      table prime % prime < prime := Nat.mod_lt _ (mem_block.mp member).2.2.pos
  have limit (prime : ℕ) (member : prime ∈ block start) :
      test prime (table prime % prime) ≤ exp (gain ell / 20) :=
    (le_abs_self _).trans (score_limit eligible ready.1 member (small prime member))
  have bound := hit_rate _ (by unfold gain; nlinarith [ready.1] : 100 ≤ gain ell) limit mean
  refine bound.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro prime listed
  obtain ⟨member, high⟩ := mem_filter.mp listed
  exact mem_filter.mpr ⟨member, mem_filter.mpr ⟨mem_range.mpr (small prime member), high⟩⟩

end Jacobsthal.Cartesian
