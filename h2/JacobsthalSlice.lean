-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalFirstBand

@[expose] public section

open Real Finset Filter

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Buchstab

def branchPay (profile : Profile) (upper : Bool) (frame : Frame) (height : ℝ) (prime : ℕ) :=
  defect profile (!upper) (frame.step prime) (childHeight height prime) (log prime)

variable {profile : Profile} {threshold constant height top : ℝ} {width : ℕ} {frame : Frame}

theorem Inputs.slice (facts : Inputs profile threshold constant) (valid : frame.Valid width)
    (exactHeight : height = log ((width : ℝ) / frame.divisor)) (long : 2 * threshold ≤ height)
    (ordered : height / 4 ≤ top) (margin : 2 * top ≤ height) (upper : Bool)
    {primes : Finset ℕ} (inside : primes ⊆ band (height / 4) top)
    (pay : ℕ → ℝ) {extra : ℝ} (nonneg : 0 ≤ extra)
    (dominated : ∀ prime ∈ primes, pay prime ≤ branchPay profile upper frame height prime + extra) :
    (∑ prime ∈ primes, 1 / (prime : ℝ) * pay prime) ≤
      defect profile upper frame height top + (10 * constant + 32 + 8 * extra) := by
  obtain ⟨big, small⟩ := facts.scale _ long
  have high := facts.high
  have pos : 0 < height := by linarith
  have logBig : 1 ≤ log height := (le_log_iff_exp_le pos).mpr (by linarith [exp_one_lt_three])
  have quarter : floorLog height ≤ height / 4 := by
    rw [floorLog, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left logBig pos.le, pos]
  let shift := constant + 4 + extra
  have offset : 0 ≤ shift := by unfold shift; linarith [facts.nonneg]
  have regular (prime : ℕ) (member : prime ∈ band (height / 4) top) :
      0 ≤ branchPay profile upper frame height prime + shift := by
    obtain ⟨isPrime, above, below⟩ := mem_band.mp member
    have thick : threshold ≤ childHeight height prime := by unfold childHeight; linarith
    have large := high.trans thick
    have child := frame_step valid exactHeight pos isPrime
    have next := valid.step isPrime.pos
    unfold branchPay shift
    rcases le_total (2 * log prime) (childHeight height prime) with fits | near
    · have floor := (floor_mono large (show childHeight height prime ≤ height by
        unfold childHeight; linarith)).trans (quarter.trans above)
      have bound := facts.lower next child thick floor fits (!upper)
      linarith [mul_le_mul_of_nonneg_left (rate_le_one (childHeight height prime) (log prime)) facts.nonneg]
    · have bound := near_bound profile (!upper) next child large (by linarith) near facts.flat facts.flatNeg
      have cost : pointCost (childHeight height prime) ≤ 4 := by
        refine (pointCost_antitone (lower := 2) le_rfl (by linarith)).trans ?_
        rw [pointCost, div_le_iff₀ (exp_pos _)]
        linarith [add_one_le_exp 2]
      linarith [facts.nonneg]
  have mass : (∑ prime ∈ band (height / 4) top, weight height prime) ≤ 8 := by
    refine le_trans ?_ (first_mass big small quarter)
    apply sum_le_sum_of_subset_of_nonneg _ (fun prime _ _ => weight_nonneg height prime)
    intro prime member
    obtain ⟨primeFact, low, below⟩ := mem_band.mp member
    exact mem_band.mpr ⟨primeFact, low, by linarith⟩
  calc
    _ ≤ ∑ prime ∈ primes, weight height prime * (branchPay profile upper frame height prime + shift) := by
      apply sum_le_sum
      intro prime member
      obtain ⟨_, low, below⟩ := mem_band.mp (inside member)
      have smaller : childHeight height prime ≤ height := by unfold childHeight; linarith
      have childPos : 0 < childHeight height prime := by unfold childHeight; linarith
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 1 / (prime : ℝ)))
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (one_le_pow₀ ((one_le_div childPos).mpr smaller)) (Nat.cast_nonneg _)) (regular prime (inside member)))
      unfold shift
      linarith [dominated prime member, facts.nonneg]
    _ ≤ ∑ prime ∈ band (height / 4) top, weight height prime *
        (branchPay profile upper frame height prime + shift) :=
      sum_le_sum_of_subset_of_nonneg inside fun prime member _ =>
        mul_nonneg (weight_nonneg _ _) (regular prime member)
    _ ≤ _ := by
      have lower := facts.lower valid exactHeight (by linarith) quarter (by linarith) upper
      have error := (abs_le.mp (facts.short_error long quarter ordered margin upper)).1
      have rateBound := rate_le_one height (height / 4)
      have power := (rate_lower (by linarith : 16 ≤ height) quarter (by positivity)).trans rateBound
      rw [transfer profile upper frame ordered (by linarith)]
      simp only [branchPay, mul_add, sum_add_distrib, ← sum_mul]
      have price := mul_le_mul_of_nonneg_right mass offset
      unfold shift at price ⊢
      linarith only [price, lower, error, facts.nonneg, mul_le_mul_of_nonneg_left rateBound facts.nonneg,
        mul_le_mul_of_nonneg_left power facts.nonneg]

end Jacobsthal.Signed.Boundary
