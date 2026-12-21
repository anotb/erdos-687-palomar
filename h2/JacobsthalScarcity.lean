-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalLayer
public import JacobsthalFibers
public import JacobsthalSavings

@[expose] public section

open Finset Filter Real
open scoped Classical Topology

namespace Jacobsthal

theorem EndData.preliminary_bounds_at {width : ℕ} (high : 200000 ≤ log width) :
    ∀ (data : EndData) (primes : Finset ℕ) (residue : ℕ → ℕ),
    data.Geometry width → (∀ prime ∈ primes, Nat.Prime prime) →
    EndBounds primes residue width 30 (data.preliminary width residue) := by
  have enough := sieve_width high
  have sieve := fiber_sieve_at high
  intro data primes residue geometry valid
  have large : (1 : ℝ) < width := by exact_mod_cast (show 1 < width by omega)
  have widthPos := zero_lt_one.trans large
  have logPos := log_pos large
  have inside : data.initial width residue ⊆ range width := layer_inside
  have sifted := layer_omits (residue := residue) (select := fun _ _ ↦ True) geometry large.le
  refine ⟨valid, geometry.center_pos, geometry.center_pos, div_pos widthPos logPos, inside,
    fun _ member prime listed ↦ layer_sifted member prime (valid prime listed), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro point member
    obtain ⟨smooth, tail, value, factors, primality, bound⟩ := layer_divisors
      (select := fun _ _ ↦ True) (residue := residue) geometry large.le member
    exact ⟨smooth, tail, value, factors, primality, geometry.ordered.trans_lt bound⟩
  · intro prime member
    obtain ⟨present, _, limit, _⟩ := mem_filter.mp (mem_filter.mp member).1
    have below : prime ≤ data.center := limit
    have bound := sieve _ residue prime inside sifted (valid prime present)
      ((Nat.cast_le.mpr (below.trans geometry.ordered)).trans geometry.upper)
    change ((forbiddenFiber (data.initial width residue) residue prime).card : ℝ) ≤
      30 * ((width : ℝ) / log width) / prime
    rw [← mul_div_assoc, div_right_comm]
    exact (le_div_iff₀ logPos).mpr bound
  · intro point _
    simp only [preliminary]
    split <;> norm_num
  · intro point member
    exact ite_eq_left (show point ∈ data.initial width residue from member)
  · have count := square_root_sieve enough inside sifted
    change (∑ point ∈ range width, if point ∈ data.initial width residue then (2 : ℝ) else 0) ≤
      30 * ((width : ℝ) / log width)
    have kept : (range width).filter (· ∈ data.initial width residue) =
        data.initial width residue := by
      ext point
      exact mem_filter.trans (and_iff_right_of_imp fun member ↦ inside member)
    rw [← sum_filter, kept, sum_const, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ logPos]
    linarith
  · intro prime member
    obtain ⟨mismatch, above⟩ := mem_filter.mp member
    exact False.elim (above.not_ge (mem_filter.mp mismatch).2.2.1)

theorem EndData.preliminary_bounds : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (primes : Finset ℕ) (residue : ℕ → ℕ),
    data.Geometry width → (∀ prime ∈ primes, Nat.Prime prime) →
    EndBounds primes residue width 30 (data.preliminary width residue) := by
  filter_upwards [log_budget_limit.eventually_ge_atTop 200000] with width high
  exact EndData.preliminary_bounds_at high

namespace Obstruction

variable (seq : Obstruction)

noncomputable def relativeCount (data : ℕ → EndData) (index : ℕ) : ℝ :=
  (((data index).initial (seq.width index) (seq.residue index)).card : ℝ) /
    ((seq.width index : ℝ) / log (seq.width index))

theorem preliminary_cost {data : ℕ → EndData}
    (geometry : ∀ᶠ index in atTop, (data index).Geometry (seq.width index))
    (enough : ∀ᶠ index in atTop, exp (seq.centerExponent index) / 2 ≤ ((data index).center : ℝ)) :
    Tendsto (fun index ↦ ((seq.primes index).card : ℝ) *
      ((seq.width index : ℝ) / (data index).center + 1) /
      ((seq.width index : ℝ) / log (seq.width index))) atTop (𝓝 0) := by
  have small := (seq.center_saving (center := fun index ↦ (data index).center) enough 1).const_mul 2
  simp only [pow_one, mul_zero] at small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small ?_ ?_
  · filter_upwards [seq.log_width_limit.eventually_gt_atTop 0] with index positive
    positivity
  filter_upwards [geometry, seq.width_limit.eventually (eventually_gt_atTop 1)] with index shape large
  have above : (1 : ℝ) < seq.width index := by exact_mod_cast large
  have widthPos := zero_lt_one.trans above
  have logPos := log_pos above
  have centerPos : (0 : ℝ) < (data index).center := by exact_mod_cast shape.center_pos
  have bound : (1 : ℝ) ≤ (seq.width index : ℝ) / (data index).center :=
    (one_le_div centerPos).mpr ((Nat.cast_le.mpr shape.ordered).trans (shape.large_le above.le))
  have doubled := show (seq.width index : ℝ) / (data index).center + 1 ≤
      2 * ((seq.width index : ℝ) / (data index).center) by linarith
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left doubled
    (Nat.cast_nonneg (seq.primes index).card)) (div_nonneg widthPos.le logPos.le)).trans_eq ?_
  field_simp

theorem scarce {data : ℕ → EndData}
    (geometry : ∀ᶠ index in atTop, (data index).Geometry (seq.width index))
    (enough : ∀ᶠ index in atTop, exp (seq.centerExponent index) / 2 ≤ ((data index).center : ℝ))
    (synchronized : Tendsto (fun index ↦ (data index).rho (seq.primes index) (seq.residue index))
      atTop (𝓝 0)) : Tendsto (seq.relativeCount data) atTop (𝓝 0) := by
  have ratio := seq.center_ratio (center := fun index ↦ (data index).center) enough
  have small := ((synchronized.add ratio).const_mul (30 + 1)).add (seq.preliminary_cost geometry enough)
  simp only [add_zero, mul_zero] at small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small ?_ ?_
  · filter_upwards [seq.log_width_limit.eventually_gt_atTop 0] with index positive
    unfold relativeCount
    positivity
  filter_upwards [geometry, seq.width_limit.eventually EndData.preliminary_bounds]
    with index shape fits
  have counting := (fits (data index) (seq.primes index) (seq.residue index) shape
    (seq.primality index)).normalized_bound (by norm_num) (seq.cover index)
  rw [EndData.preliminary_rho shape] at counting
  exact counting

end Obstruction

end Jacobsthal
