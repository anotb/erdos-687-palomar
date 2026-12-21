-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCommonPaths

@[expose] public section

open Real Finset Filter
open scoped Classical

namespace Jacobsthal.Signed.Boundary

private theorem accessible_child {delta : ℝ} {width prime : ℕ}
    (pos : 0 < delta) (small : delta < 0.01) (high : 0 < log width)
    (long : 10 / delta ≤ log width) (isPrime : prime.Prime)
    (below : log prime < (0.25 + delta) * log width) :
    (0.25 - delta) * log width ≤ (1 / 3 - delta / 2) * log ((width - 1) / prime : ℕ) := by
  let child := (width - 1) / prime
  have widthPos := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg width)).mp high)
  have primePos : 0 < (prime : ℝ) := Nat.cast_pos.mpr isPrime.pos
  have fits : prime < width := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    apply (log_lt_log_iff primePos widthPos).mp
    linarith only [below, high, mul_lt_mul_of_pos_right small high]
  have one : (1 : ℝ) ≤ child :=
    Nat.one_le_cast.mpr (Nat.div_pos (show prime ≤ width - 1 by omega) isPrime.pos)
  have childPos := zero_lt_one.trans_le one
  have next : width - 1 < (child + 1) * prime :=
    (Nat.div_lt_iff_lt_mul isPrime.pos).mp (Nat.lt_succ_self child)
  have cover : width ≤ (child + 1) * prime := by omega
  have bound : (width : ℝ) / prime ≤ (child : ℝ) * 2 := by
    refine ((div_le_iff₀ primePos).mpr
      (by exact_mod_cast cover : (width : ℝ) ≤ (child + 1 : ℝ) * prime)).trans ?_
    linarith only [one]
  have rounded := log_le_log (div_pos widthPos primePos) bound
  rw [log_div widthPos.ne' primePos.ne', log_mul childPos.ne' (by norm_num)] at rounded
  have lower : (0.75 - 1.1 * delta) * log width ≤ log child := by
    linarith only [rounded, below, (div_le_iff₀ pos).mp long, log_two_lt_d9]
  have ratio : 0.25 - delta ≤ (1 / 3 - delta / 2) * (0.75 - 1.1 * delta) := by
    nlinarith only [pos, sq_nonneg delta]
  refine (mul_le_mul_of_nonneg_right ratio high.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left lower (by linarith only [small])

noncomputable def rootChance (delta : ℝ) : ℝ := slabRate (0.25 + delta / 2) (0.25 + delta)

theorem root_access_explicit {delta : ℝ} (pos : 0 < delta) (small : delta < 0.01) :
    0 < rootChance delta ∧ ∀ᶠ width : ℕ in atTop, ∀ positive : 0 < bandMass (log width),
      rootChance delta ≤ (firstLaw positive).prob (fun prime =>
        (0.25 - delta) * log width ≤ (1 / 3 - delta / 2) * log ((width - 1) / prime.val : ℕ)) := by
  obtain ⟨chancePos, plentiful⟩ := slab_rate
    (show 0 < 0.25 + delta / 2 by positivity) (show 0.25 + delta / 2 < 0.25 + delta by linarith)
  refine ⟨chancePos, ?_⟩
  filter_upwards [log_budget_limit.eventually plentiful, first_atoms,
    log_budget_limit.eventually_gt_atTop 0, log_budget_limit.eventually_ge_atTop (10 / delta)]
    with width enough weights high long positive
  obtain ⟨_, atoms⟩ := weights
  let event (prime : ℕ) :=
    (0.25 - delta) * log width ≤ (1 / 3 - delta / 2) * log ((width - 1) / prime : ℕ)
  have inside : band ((0.25 + delta / 2) * log width) ((0.25 + delta) * log width) ⊆
      (openBand (log width)).filter event := by
    intro prime member
    obtain ⟨isPrime, above, below⟩ := mem_band.mp member
    have starts : log width / 4 < log prime := by linarith only [above, mul_pos pos high]
    have ends : log prime < log width / 2 := by
      linarith only [below, high, mul_lt_mul_of_pos_right small high]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_band.mpr ⟨isPrime, starts.le, ends⟩, starts⟩,
      accessible_child pos small high long isPrime below⟩
  refine enough.trans ?_
  calc
    _ ≤ ∑ prime ∈ openBand (log width) with event prime, 1 / (prime : ℝ) :=
      sum_le_sum_of_subset_of_nonneg inside fun _ _ _ => by positivity
    _ = ∑ prime : Choices width, if event prime.val then 1 / (prime.val : ℝ) else 0 := by
      rw [sum_filter]
      exact (sum_attach (openBand (log width))
        (fun prime => if event prime then 1 / (prime : ℝ) else 0)).symm
    _ ≤ (firstLaw positive).prob (fun prime => event prime.val) := by
      unfold Paths.Law.prob
      refine sum_le_sum fun prime _ => ?_
      by_cases hit : event prime.val
      · simpa only [ite_eq_left hit] using (atoms prime).1
      · simp [hit]

theorem root_access {delta : ℝ} (pos : 0 < delta) (small : delta < 0.01) :
    ∃ chance : ℝ, 0 < chance ∧ ∀ᶠ width : ℕ in atTop, ∀ positive : 0 < bandMass (log width),
      chance ≤ (firstLaw positive).prob (fun prime =>
        (0.25 - delta) * log width ≤ (1 / 3 - delta / 2) * log ((width - 1) / prime.val : ℕ)) :=
  ⟨rootChance delta, root_access_explicit pos small⟩

end Jacobsthal.Signed.Boundary
