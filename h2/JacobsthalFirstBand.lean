-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBalance

@[expose] public section

open Finset Real Filter

namespace Jacobsthal.Signed.Boundary

open Buchstab

variable {profile : Profile} {threshold constant : ℝ} {width : ℕ}

theorem rate_le_one (height top : ℝ) : rate height top ≤ 1 := by
  apply exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith [le_max_right (height / top) 3])

theorem first_mass {height : ℝ} (big : 16 ≤ floorLog height)
    (small : Mertens.allowance (floorLog height) ≤ 0.0001)
    (quarter : floorLog height ≤ height / 4) :
    ∑ prime ∈ band (height / 4) (height / 2), weight height prime ≤ 8 := by
  have pos : 0 < height := by linarith
  have sum := Mertens.primes_in_slab (primes := band (height / 4) (height / 2))
    big (show floorLog height / 2 ≤ height / 4 by linarith)
    (show height / 4 ≤ height / 2 by linarith)
    (fun _ member ↦ ⟨(mem_band.mp member).1, (mem_band.mp member).2.1, (mem_band.mp member).2.2.le⟩)
  have step := log_le_sub_one_of_pos (show 0 < height / 2 / (height / 4) by positivity)
  rw [log_div (by positivity) (by positivity),
    show height / 2 / (height / 4) = 2 by field_simp; norm_num] at step
  calc
    _ ≤ ∑ prime ∈ band (height / 4) (height / 2), 4 / (prime : ℝ) := by
      apply sum_le_sum
      intro prime member
      have high := (mem_band.mp member).2.2
      have childPos : 0 < childHeight height prime := by unfold childHeight; linarith
      have ratio : height / childHeight height prime ≤ 2 := by
        rw [div_le_iff₀ childPos, childHeight]
        linarith
      exact div_le_div_of_nonneg_right
        ((pow_le_pow_left₀ (by positivity) ratio 2).trans (by norm_num)) (Nat.cast_nonneg _)
    _ = 4 * ∑ prime ∈ band (height / 4) (height / 2), 1 / (prime : ℝ) := by
      simp only [mul_sum, ← mul_div_assoc, mul_one]
    _ ≤ 8 := by linarith only [sum, small, step]

private theorem first_cut {prime : ℕ} (positive : 0 < prime)
    (large : 16 ≤ log ((width : ℝ) / prime)) : 16000 ≤ (width - 1) / prime := by
  have wide : 0 < width := by
    by_contra! short
    norm_num [Nat.eq_zero_of_le_zero short] at large
  have primePos : 0 < (prime : ℝ) := by positivity
  have bound : (16000 : ℝ) < (width : ℝ) / prime := by
    calc
      (16000 : ℝ) < 2 ^ 16 := by norm_num
      _ ≤ exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le 16
      _ = exp 16 := by rw [← exp_nat_mul]; norm_num
      _ ≤ exp (log ((width : ℝ) / prime)) := exp_le_exp.mpr large
      _ = _ := exp_log (by positivity)
  have strict : 16000 * prime < width := by exact_mod_cast (lt_div_iff₀ primePos).mp bound
  exact (Nat.le_div_iff_mul_le positive).mpr (by omega)

private theorem Inputs.first_child (facts : Inputs profile threshold constant) (residue : ℕ → ℕ)
    (long : 2 * threshold ≤ log width) (quarter : floorLog (log width) ≤ log width / 4)
    {prime : ℕ} (member : prime ∈ band (log width / 4) (log width / 2)) :
    (1 / (prime : ℝ)) * Node.energy profile constant ((width - 1) / prime)
        ((Frame.root width residue).step prime).residue ≤
      weight (log width) prime * (defect profile true ((Frame.root width residue).step prime)
        (childHeight (log width) prime) (log prime) + (constant + 4)) := by
  obtain ⟨isPrime, above, below⟩ := mem_band.mp member
  have high := facts.high
  have pos : 0 < log width := by linarith
  have topPos : 0 < log prime := by linarith
  have thick : threshold ≤ childHeight (log width) prime := by unfold childHeight; linarith
  have big := high.trans thick
  have childPos : 0 < childHeight (log width) prime := by linarith
  have smaller : childHeight (log width) prime ≤ log width := by unfold childHeight; linarith
  have valid := Frame.root_valid width residue
  have exactHeight := frame_step valid (by simp [Frame.root]) pos isPrime
  have divisor : ((Frame.root width residue).step prime).divisor = prime := by simp [Frame.root, Frame.step]
  have large := first_cut isPrime.pos (width := width) (by rw [← divisor, ← exactHeight]; exact big)
  have next := valid.step isPrime.pos
  have terminal := terminal_defect profile next exactHeight (cut := (width - 1) / prime)
    (by rw [divisor]) large facts.flat topPos (by unfold childHeight; linarith)
  have cost : pointCost (childHeight (log width) prime) ≤ 4 := by
    refine (pointCost_antitone (lower := 2) le_rfl (by linarith)).trans ?_
    rw [pointCost, div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp 2]
  have nonnegative : 0 ≤ defect profile true ((Frame.root width residue).step prime)
      (childHeight (log width) prime) (log prime) + (constant + 4) := by
    rcases le_total (2 * log prime) (childHeight (log width) prime) with margin | near
    · have fits := (floor_mono big smaller).trans (quarter.trans above)
      have lower := facts.lower next exactHeight thick fits margin true
      linarith only [lower, mul_le_mul_of_nonneg_left
        (rate_le_one (childHeight (log width) prime) (log prime)) facts.nonneg]
    · have lower := near_bound profile true next exactHeight big topPos near facts.flat facts.flatNeg
      linarith only [lower, cost, facts.nonneg]
  have weighted : 1 / (prime : ℝ) ≤ weight (log width) prime := by
    exact div_le_div_of_nonneg_right (one_le_pow₀ ((one_le_div childPos).mpr smaller))
      (Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right weighted nonnegative)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (add_le_add_left terminal constant).trans (by linarith only [cost])

theorem Inputs.first_band (facts : Inputs profile threshold constant) (residue : ℕ → ℕ)
    (long : 2 * threshold ≤ log width) :
    (∑ prime ∈ band (log width / 4) (log width / 2),
      (1 / (prime : ℝ)) * Node.energy profile constant ((width - 1) / prime)
        ((Frame.root width residue).step prime).residue) ≤
      defect profile false (Frame.root width residue) (log width) (log width / 2) +
        (10 * constant + 32) := by
  obtain ⟨big, small⟩ := facts.scale _ long
  have high := facts.high
  have pos : 0 < log width := by linarith
  have logBig : 1 ≤ log (log width) := (le_log_iff_exp_le pos).mpr (by linarith [exp_one_lt_three])
  have quarter : floorLog (log width) ≤ log width / 4 := by
    rw [floorLog, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left logBig pos.le, pos]
  have ordered : log width / 4 ≤ log width / 2 := by linarith
  have valid := Frame.root_valid width residue
  have lower := facts.lower valid (by simp [Frame.root]) (show threshold ≤ log width by linarith)
    quarter (by linarith) false
  have error := (abs_le.mp (facts.short_error long quarter ordered (by linarith) false)).1
  have rateBound := rate_le_one (log width) (log width / 4)
  have power := (rate_lower (by linarith : 16 ≤ log width) quarter (by positivity)).trans rateBound
  have mass := mul_le_mul_of_nonneg_right (first_mass big small quarter)
    (show 0 ≤ constant + 4 by linarith [facts.nonneg])
  rw [transfer profile false (Frame.root width residue) ordered (by linarith)]
  refine le_trans (sum_le_sum fun _ member ↦ facts.first_child residue long quarter member) ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul, Bool.not_false]
  linarith only [mass, lower, error, facts.nonneg, mul_le_mul_of_nonneg_left rateBound facts.nonneg,
    mul_le_mul_of_nonneg_left power facts.nonneg]

theorem Inputs.eventually_first_band (facts : Inputs profile threshold constant) :
    ∀ᶠ width : ℕ in atTop, ∀ residue : ℕ → ℕ,
      (∑ prime ∈ band (log width / 4) (log width / 2),
        (1 / (prime : ℝ)) * Node.energy profile constant ((width - 1) / prime)
          ((Frame.root width residue).step prime).residue) ≤
        defect profile false (Frame.root width residue) (log width) (log width / 2) +
          (10 * constant + 32) := by
  have grows : Tendsto (fun width : ℕ => log width) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grows.eventually_ge_atTop (2 * threshold)] with width long
  exact fun residue ↦ facts.first_band residue long

end Jacobsthal.Signed.Boundary
