-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSlice

@[expose] public section

open Real Filter Finset

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Buchstab

def panelPay (width : ℕ) (table : ℕ → ℕ) (prime : ℕ) :=
  let length := (width : ℝ) / prime
  max 0 (log length * (2 - (removed width table prime : ℝ) * log length / length))

theorem panel_nonneg (width : ℕ) (table : ℕ → ℕ) (prime : ℕ) : 0 ≤ panelPay width table prime :=
  le_max_left _ _

theorem truncated_count {frame : Frame} {width prime : ℕ} (near : frame.width ≤ width + 1)
    (isPrime : prime.Prime) :
    count (frame.step prime) (log prime) ≤ removed width frame.residue prime + 1 := by
  have fits : childWidth frame.width frame.residue prime ≤ childWidth width frame.residue prime + 1 := by
    by_contra! failure
    have inside := (child_fits frame.width frame.residue prime isPrime.pos _).mp failure
    have outside := (child_fits width frame.residue prime isPrime.pos _).not.mp
      (lt_irrefl (childWidth width frame.residue prime))
    rw [liftPoint, Nat.mul_succ] at inside
    unfold liftPoint at outside
    have positive := isPrime.pos
    omega
  rw [count, exp_log (Nat.cast_pos.mpr isPrime.pos), Nat.ceil_natCast, removed, ite_eq_left isPrime]
  exact survivors_truncate _ fits le_rfl

variable {profile : Profile} {threshold constant height : ℝ} {width total prime : ℕ} {frame : Frame}

theorem Inputs.panel_cost (facts : Inputs profile threshold constant) (valid : frame.Valid total)
    (exactHeight : height = log ((total : ℝ) / frame.divisor)) (near : frame.width ≤ width + 1)
    (large : 1000 ≤ log width) (lower : log width ≤ height) (upper : height ≤ log width + 1)
    (member : prime ∈ band (0.36 * log width) (0.365 * log width)) :
    panelPay width frame.residue prime ≤ branchPay profile false frame height prime + 4 := by
  obtain ⟨isPrime, above, below⟩ := mem_band.mp member
  have widthPos := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg width)).mp (by linarith))
  have primePos : 0 < (prime : ℝ) := Nat.cast_pos.mpr isPrime.pos
  have lengthPos := div_pos widthPos primePos
  have lengthLog := log_div widthPos.ne' primePos.ne'
  have topPos : 0 < log prime := by linarith
  have big : 16 ≤ childHeight height prime := by unfold childHeight; linarith
  have close : childHeight height prime ≤ 2 * log prime := by unfold childHeight; linarith
  have child := frame_step valid exactHeight (by linarith) isPrime
  have boundary := near_bound profile true (valid.step isPrime.pos) child big topPos close facts.flat facts.flatNeg
  have cost : pointCost (childHeight height prime) ≤ 4 := by
    refine (pointCost_antitone (lower := 2) le_rfl (by linarith)).trans ?_
    rw [pointCost, div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp 2]
  have ordered : log ((width : ℝ) / prime) ≤ childHeight height prime := by
    rw [lengthLog, childHeight]; linarith
  have monotone := pointCost_antitone (by linarith : 2 ≤ log ((width : ℝ) / prime)) ordered
  have counts : (count (frame.step prime) (log prime) : ℝ) ≤ removed width frame.residue prime + (1 : ℝ) :=
    by exact_mod_cast truncated_count near isPrime
  have compare := mul_le_mul_of_nonneg_left counts
    (show 0 ≤ pointCost (childHeight height prime) by unfold pointCost; positivity)
  have scale := mul_le_mul_of_nonneg_right monotone (Nat.cast_nonneg (α := ℝ) (removed width frame.residue prime))
  have flat := facts.flat _ ((div_le_iff₀ topPos).mpr (show childHeight height prime ≤ 3 * log prime by linarith))
  unfold panelPay branchPay
  apply max_le
  · simp only [Bool.not_false]; linarith
  · simp only [Bool.not_false, defect, polarity, model, ite_true, one_mul, flat]
    have identity : log ((width : ℝ) / prime) * (2 - (removed width frame.residue prime : ℝ) *
        log ((width : ℝ) / prime) / ((width : ℝ) / prime)) =
        2 * log ((width : ℝ) / prime) - pointCost (log ((width : ℝ) / prime)) * removed width frame.residue prime := by
      rw [pointCost, exp_log lengthPos]
      ring
    linarith only [identity, ordered, compare, scale, cost]

def firstPanel (width : ℕ) := band (0.27 * log width) (0.28 * log width)

def secondPanel (width : ℕ) := band (0.36 * log width) (0.365 * log width)

def panelSum (width : ℕ) (table : ℕ → ℕ) :=
  ∑ prime ∈ secondPanel width, 1 / (prime : ℝ) * panelPay width table prime

theorem panel_height (high : 2000 ≤ log width) (member : prime ∈ firstPanel width) :
    let child := (width - 1) / prime
    let height := childHeight (log width) prime
    log child ≤ height ∧ height ≤ log child + 1 ∧ 0.7 * log width ≤ log child := by
  obtain ⟨isPrime, above, below⟩ := mem_band.mp member
  have pos : 0 < (prime : ℝ) := Nat.cast_pos.mpr isPrime.pos
  have widthPos := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg width)).mp (by linarith))
  have small : prime < width := by
    exact_mod_cast (log_lt_log_iff pos widthPos).mp (by linarith)
  let child := (width - 1) / prime
  have one : (1 : ℝ) ≤ child := by
    exact_mod_cast (Nat.le_div_iff_mul_le isPrime.pos).mpr (show 1 * prime ≤ width - 1 by omega)
  have positive := zero_lt_one.trans_le one
  have lower : (child : ℝ) ≤ (width : ℝ) / prime :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) pos.le)
  have upper : (width : ℝ) / prime ≤ child * exp 1 := by
    have next := (Nat.div_lt_iff_lt_mul isPrime.pos).mp (Nat.lt_succ_self child)
    rw [Nat.succ_eq_add_one] at next
    have wide : width ≤ (child + 1) * prime := by omega
    refine le_trans ((div_le_iff₀ pos).mpr (by exact_mod_cast wide : (width : ℝ) ≤ (child + 1 : ℝ) * prime)) ?_
    nlinarith [exp_one_gt_two]
  have first := log_le_log positive lower
  have second := log_le_log (div_pos widthPos pos) upper
  rw [log_div widthPos.ne' pos.ne'] at first second
  rw [log_mul positive.ne' (exp_pos _).ne', log_exp] at second
  exact ⟨first, second, show 0.7 * log width ≤ log child by linarith⟩

theorem Inputs.inner_frame (facts : Inputs profile threshold constant) (valid : frame.Valid total)
    (exactHeight : height = log ((total : ℝ) / frame.divisor)) (near : frame.width ≤ width + 1)
    (large : 1000 ≤ log width) (lower : log width ≤ height) (upper : height ≤ log width + 1)
    (long : 2 * threshold ≤ height) {top : ℝ} (ordered : height / 4 ≤ top)
    (margin : 2 * top ≤ height) (inside : secondPanel width ⊆ band (height / 4) top) :
    panelSum width frame.residue ≤ defect profile false frame height top + (10 * constant + 64) := by
  have estimate := facts.slice valid exactHeight long ordered margin false inside
    (panelPay width frame.residue) (by norm_num : (0 : ℝ) ≤ 4)
    (fun _ present => facts.panel_cost valid exactHeight near large lower upper present)
  rw [show 10 * constant + 32 + 8 * 4 = 10 * constant + 64 by ring] at estimate
  exact estimate

theorem Inputs.inner_panel (facts : Inputs profile threshold constant) (residue : ℕ → ℕ)
    (high : 2000 ≤ log width) (long : 4 * threshold ≤ log width) (member : prime ∈ firstPanel width) :
    panelSum ((width - 1) / prime) (inherited residue prime) ≤
      branchPay profile true (Frame.root width residue) (log width) prime + (10 * constant + 64) := by
  obtain ⟨lower, upper, scale⟩ := panel_height high member
  obtain ⟨isPrime, above, below⟩ := mem_band.mp member
  let child := (width - 1) / prime
  let height := childHeight (log width) prime
  have valid := Frame.root_valid width residue
  have exactHeight := frame_step valid (by simp [Frame.root]) (by linarith : 0 < log width) isPrime
  have next := valid.step isPrime.pos
  have widthPos : 0 < width := Nat.cast_pos.mp
    (zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg width)).mp (by linarith)))
  have near := (next.width_bounds widthPos).2
  rw [show ((Frame.root width residue).step prime).divisor = prime by simp [Frame.step, Frame.root]] at near
  have inside : secondPanel child ⊆ band (height / 4) (log prime) := by
    intro other present
    obtain ⟨otherPrime, first, last⟩ := mem_band.mp present
    unfold height
    unfold child at first last
    unfold childHeight at lower upper ⊢
    exact mem_band.mpr ⟨otherPrime, by linarith, by linarith⟩
  exact facts.inner_frame next exactHeight near (by linarith) lower upper
    (by unfold childHeight; linarith) (by unfold childHeight; linarith)
    (by unfold childHeight; linarith) inside

theorem Inputs.panel_bound (facts : Inputs profile threshold constant) (residue : ℕ → ℕ)
    (high : 2000 ≤ log width) (long : 4 * threshold ≤ log width) :
    (∑ prime ∈ firstPanel width, 1 / (prime : ℝ) *
      panelSum ((width - 1) / prime) (inherited residue prime)) ≤
      Node.energy profile (constant + 1) width residue + (89 * constant + 543) := by
  have inside : firstPanel width ⊆ band (log width / 4) (log width / 3) := by
    intro prime member
    obtain ⟨isPrime, above, below⟩ := mem_band.mp member
    exact mem_band.mpr ⟨isPrime, by linarith, by linarith⟩
  have estimate := facts.slice (Frame.root_valid width residue)
    (show log width = _ by simp [Frame.root]) (by linarith) (by linarith) (by linarith) true inside
    (fun prime => panelSum ((width - 1) / prime) (inherited residue prime))
    (by linarith [facts.nonneg] : 0 ≤ 10 * constant + 64) (fun _ => facts.inner_panel residue high long)
  refine estimate.trans_eq ?_
  unfold Node.energy Node.score Node.root
  dsimp
  ring

end Jacobsthal.Signed.Boundary
