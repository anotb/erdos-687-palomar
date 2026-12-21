-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalEnvelope
public import JacobsthalTilt

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Node

def stopCharge (bottom : ℝ) (node : Node) : ℝ :=
  if node.stopped then tailCost bottom node else 0

def gauge (node : Node) : ℝ :=
  if node.upper then Tilt.Hplus (node.height / node.top) else Tilt.Hneg (node.height / node.top)

def amplitude (bottom : ℝ) (node : Node) : ℝ := tailCost bottom node * gauge node

variable {width : ℕ} {bottom : ℝ} {node : Node}

theorem gauge_pos (node : Node) : 0 < gauge node := by
  unfold gauge
  split
  · exact exp_pos _
  · exact mul_pos (by norm_num) (Tilt.minus_pos _)

theorem amplitude_pos (valid : Valid width bottom node) : 0 < amplitude bottom node :=
  mul_pos (rpow_pos_of_pos (div_pos valid.bottom_pos valid.height_pos) _) (gauge_pos node)

private theorem stop_gauge (valid : Valid width bottom node) {prime : ℕ}
    (member : prime ∈ node.branches bottom) (returns : (node.next prime).stopped) :
    1 / 81 ≤ gauge node := by
  have odd : node.upper ≠ true := by
    intro even
    have upper := returns.2.1
    simp [Node.next, even] at upper
  have close : node.height - log prime ≤ 3 * log prime := returns.2.2
  have ratio : node.height / node.top ≤ 4 :=
    (div_le_iff₀ valid.top_pos).mpr (by linarith [(mem_band.mp member).2.2])
  have small : exp 3 ≤ 27 := by
    calc
      exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
      _ = _ := by norm_num
  have enough := one_div_le_one_div_of_le (exp_pos _) small
  simp only [gauge, ite_eq_right odd, Tilt.Hneg, Drift.Hminus,
    max_eq_left (show node.height / node.top - 1 ≤ 3 by linarith), exp_neg]
  rw [← one_div]
  linarith

private theorem stop_reciprocals (valid : Valid width bottom node) (active : ¬node.stopped)
    (big : 16 ≤ bottom) :
    ∑ prime ∈ node.branches bottom with (node.next prime).stopped, (1 : ℝ) / prime ≤ 18 := by
  let finals := (node.branches bottom).filter fun prime => (node.next prime).stopped
  have high : 16 ≤ node.height := big.trans (valid.top_le.trans valid.size)
  have interval (prime : ℕ) (member : prime ∈ finals) :
      prime.Prime ∧ node.height / 4 ≤ log prime ∧ log prime ≤ node.height / 2 := by
    obtain ⟨branch, returns⟩ := mem_filter.mp member
    obtain ⟨isPrime, _, below⟩ := mem_band.mp branch
    have close : node.height - log prime ≤ 3 * log prime := returns.2.2
    exact ⟨isPrime, by linarith, by linarith [valid.margin active]⟩
  have weighted := Jacobsthal.prime_log_band (primes := finals) (start := node.height / 4)
    (length := node.height / 4) (by linarith) (by
      intro prime member
      obtain ⟨isPrime, lower, upper⟩ := interval prime member
      have positive : 0 < (prime : ℝ) := Nat.cast_pos.mpr isPrime.pos
      exact ⟨isPrime, (exp_le_exp.mpr lower).trans_eq (exp_log positive),
        (log_le_iff_le_exp positive).mp (by linarith)⟩)
  have constant : log 4 * exp 1 ≤ 9 := by
    have first : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact (mul_le_mul first exp_one_lt_three.le (exp_pos _).le (by norm_num)).trans (by norm_num)
  apply le_of_mul_le_mul_left _ (show 0 < node.height / 4 by linarith)
  rw [mul_sum]
  refine le_trans ?_ (weighted.trans ?_)
  · apply sum_le_sum
    intro prime member
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (interval prime member).2.1 (Nat.cast_nonneg prime)
  · exact (mul_le_mul_of_nonneg_left constant (by linarith : 0 ≤ node.height / 4 + 2)).trans
      (by linarith)

theorem branch_weight (valid : Valid width bottom node) (active : ¬node.stopped)
    {prime : ℕ} (member : prime ∈ node.branches bottom) :
    weight node.height prime ≤ 4 / prime := by
  have childPos : 0 < childHeight node.height prime := (valid.next active member).height_pos
  have upper : node.height / childHeight node.height prime ≤ 2 := by
    apply (div_le_iff₀ childPos).mpr
    unfold childHeight
    linarith [valid.margin active, (mem_band.mp member).2.2]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (pow_le_pow_left₀ (div_nonneg valid.height_pos.le childPos.le) upper 2).trans (by norm_num)

theorem branch_tailCost (valid : Valid width bottom node) (active : ¬node.stopped)
    {prime : ℕ} (member : prime ∈ node.branches bottom) :
    tailCost bottom (node.next prime) ≤ 4 * tailCost bottom node := by
  have childPos := (valid.next active member).height_pos
  have half : node.height ≤ 2 * (node.next prime).height := by
    change node.height ≤ 2 * (node.height - log prime)
    linarith [valid.margin active, (mem_band.mp member).2.2]
  have ratio : bottom / (node.next prime).height ≤ 2 * (bottom / node.height) := by
    rw [← mul_div_assoc, div_le_div_iff₀ childPos valid.height_pos]
    linarith only [mul_le_mul_of_nonneg_left half valid.bottom_pos.le]
  have constant : (2 : ℝ) ^ (1.04 : ℝ) ≤ 4 := by
    refine (rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1.04 : ℝ) ≤ (2 : ℕ))).trans ?_
    rw [rpow_natCast]
    norm_num
  have parent := div_nonneg valid.bottom_pos.le valid.height_pos.le
  unfold tailCost
  refine (rpow_le_rpow (div_nonneg valid.bottom_pos.le childPos.le) ratio (by norm_num)).trans ?_
  rw [Real.mul_rpow (by norm_num) parent]
  exact mul_le_mul_of_nonneg_right constant (rpow_nonneg parent _)

theorem stop_bound {width : ℕ} {bottom : ℝ} {node : Node}
    (valid : Valid width bottom node) (active : ¬node.stopped) (big : 16 ≤ bottom) :
    row bottom node (stopCharge bottom) ≤ 100000 * amplitude bottom node := by
  have parent : 0 ≤ tailCost bottom node :=
    rpow_nonneg (div_nonneg valid.bottom_pos.le valid.height_pos.le) _
  have positive := amplitude_pos valid
  have aggregate := mul_le_mul_of_nonneg_left (stop_reciprocals valid active big)
    (show 0 ≤ 1296 * amplitude bottom node by positivity)
  refine le_trans ?_ (aggregate.trans (by linarith only [positive]))
  unfold row stopCharge
  rw [mul_sum, sum_filter]
  apply sum_le_sum
  intro prime member
  by_cases returns : (node.next prime).stopped
  · rw [ite_eq_left returns, ite_eq_left returns]
    have gaugeBound := mul_le_mul_of_nonneg_left (stop_gauge valid member returns) parent
    have scaled : 16 * tailCost bottom node ≤ 1296 * amplitude bottom node := by
      unfold amplitude
      linarith only [gaugeBound]
    calc
      _ ≤ (4 / prime) * (4 * tailCost bottom node) :=
        mul_le_mul (branch_weight valid active member) (branch_tailCost valid active member)
          (rpow_nonneg (div_nonneg valid.bottom_pos.le (valid.next active member).height_pos.le) _)
          (by positivity)
      _ = 16 * tailCost bottom node * (1 / prime) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right scaled (by positivity)
  · simp [returns]

end Jacobsthal.Signed.Node
