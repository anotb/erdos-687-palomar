-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Jacobsthal.Return

noncomputable section

open Finset Real

namespace Schedule

def exponent : ℝ := 0.98 * 1.04

def rank (scale : ℝ) : ℕ := ⌊4 * (1 + log scale)⌋₊

def rate (index : ℕ) : ℝ := 1 / (index : ℝ) ^ exponent

def reserve (scale : ℝ) : ℝ := 4 ^ exponent * ∑ index ∈ range (rank scale + 1), rate index

def ceiling : ℝ := 4 ^ exponent * ∑' index, rate index

theorem rate_nonneg (index : ℕ) : 0 ≤ rate index := by
  unfold rate
  positivity

theorem reserve_nonneg (scale : ℝ) : 0 ≤ reserve scale :=
  mul_nonneg (by positivity) (sum_nonneg fun index _ => rate_nonneg index)

theorem reserve_le (scale : ℝ) : reserve scale ≤ ceiling := by
  have finite : Summable rate := Real.summable_one_div_nat_rpow.mpr (by norm_num [exponent])
  exact mul_le_mul_of_nonneg_left (finite.sum_le_tsum _ fun index _ => rate_nonneg index)
    (by positivity)

variable {scale nextScale : ℝ}

theorem rank_pos (active : 1 ≤ scale) : 0 < rank scale := by
  apply Nat.le_floor
  push_cast
  linarith [Real.log_nonneg active]

theorem rank_drop (active : 1 ≤ scale) (positive : 0 < nextScale)
    (shrink : nextScale ≤ 0.61 * scale) : rank nextScale < rank scale := by
  by_cases bottom : 4 * (1 + log nextScale) ≤ 0
  · rw [rank, Nat.floor_of_nonpos bottom]
    exact rank_pos active
  have descent := Real.log_le_log positive shrink
  rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le active).ne'] at descent
  apply Nat.le_floor
  rw [Nat.cast_succ, rank]
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 0.61 by norm_num),
    Nat.floor_le (not_le.mp bottom).le]

theorem charge_le (active : 1 ≤ scale) :
    1 / (1 + log scale) ^ exponent ≤ 4 ^ exponent * rate (rank scale) := by
  have argument : 0 < 1 + log scale := by linarith [Real.log_nonneg active]
  have level : 0 < (rank scale : ℝ) := Nat.cast_pos.mpr (rank_pos active)
  have unit : 0 ≤ exponent := by norm_num [exponent]
  have rank_bound : (rank scale : ℝ) ≤ 4 * (1 + log scale) := Nat.floor_le (by positivity)
  unfold rate
  rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← Real.mul_rpow (by norm_num) argument.le]
  exact Real.rpow_le_rpow level.le rank_bound unit

theorem reserve_drop (active : 1 ≤ scale) (positive : 0 < nextScale)
    (shrink : nextScale ≤ 0.61 * scale) :
    reserve nextScale + 1 / (1 + log scale) ^ exponent ≤ reserve scale := by
  have levels := rank_drop active positive shrink
  have prefix_le : ∑ index ∈ range (rank nextScale + 1), rate index ≤
      ∑ index ∈ range (rank scale), rate index :=
    sum_le_sum_of_subset_of_nonneg (range_mono levels) fun index _ _ => rate_nonneg index
  unfold reserve
  rw [sum_range_succ rate (rank scale), mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left prefix_le (by positivity)) (charge_le active)

def budget (cost cutoff scale : ℝ) : ℝ := cost * cutoff ^ (1.04 : ℝ) * reserve scale

def total (cost cutoff : ℝ) : ℝ := cost * cutoff ^ (1.04 : ℝ) * ceiling

theorem budget_le {cost cutoff : ℝ} (cost_nonneg : 0 ≤ cost) (cutoff_nonneg : 0 ≤ cutoff)
    (scale : ℝ) : budget cost cutoff scale ≤ total cost cutoff :=
  mul_le_mul_of_nonneg_left (reserve_le scale) (by positivity)

def loss (cost cutoff scale : ℝ) : ℝ :=
  cost * (cutoff * (1 + log scale) ^ (-0.98 : ℝ)) ^ (1.04 : ℝ)

theorem budget_drop {cost cutoff : ℝ} (cost_nonneg : 0 ≤ cost) (cutoff_nonneg : 0 ≤ cutoff)
    (active : 1 ≤ scale) (positive : 0 < nextScale) (shrink : nextScale ≤ 0.61 * scale) :
    budget cost cutoff nextScale + loss cost cutoff scale ≤ budget cost cutoff scale := by
  have argument : 0 ≤ 1 + log scale := by linarith [Real.log_nonneg active]
  have power : ((1 + log scale) ^ (-0.98 : ℝ)) ^ (1.04 : ℝ) =
      1 / (1 + log scale) ^ exponent := by
    rw [← Real.rpow_mul argument, neg_mul, Real.rpow_neg argument, one_div, exponent]
  unfold budget loss
  rw [Real.mul_rpow cutoff_nonneg (Real.rpow_nonneg argument _), power,
    ← mul_assoc cost, ← mul_add]
  exact mul_le_mul_of_nonneg_left (reserve_drop active positive shrink) (by positivity)

end Schedule

structure Window where
  divisor : ℝ
  height : ℝ
  ratio : ℝ
  energy : ℝ
  budget : ℝ
  divisor_pos : 0 < divisor
  height_one : 1 ≤ height
  ratio_pos : 0 < ratio
  energy_one : 1 ≤ energy
  budget_nonneg : 0 ≤ budget

def Window.weight (parent child : Window) : ℝ :=
  parent.divisor / (child.divisor * child.ratio ^ 2)

def Window.potential (point : Window) : ℝ := point.divisor * point.height ^ 2

theorem Window.weight_pos (parent child : Window) : 0 < parent.weight child :=
  div_pos parent.divisor_pos (mul_pos child.divisor_pos (pow_pos child.ratio_pos 2))

theorem Window.divisor_le (point : Window) : point.divisor ≤ point.potential := by
  exact le_mul_of_one_le_right point.divisor_pos.le (one_le_pow₀ point.height_one)

theorem Window.potential_pos (point : Window) : 0 < point.potential :=
  point.divisor_pos.trans_le point.divisor_le

theorem Window.weight_potential {parent child : Window}
    (shrink : child.height ≤ child.ratio * parent.height) :
    parent.weight child * child.potential ≤ parent.potential := by
  unfold weight potential
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (mul_pos child.divisor_pos (pow_pos child.ratio_pos 2))).mpr
  calc
    _ ≤ parent.divisor * (child.divisor * (child.ratio * parent.height) ^ 2) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans child.height_one) shrink 2)
        child.divisor_pos.le) parent.divisor_pos.le
    _ = _ := by ring

inductive Tree where
  | leaf (point : Window)
  | step {width : ℕ} (parent : Window) (child : Fin width → Tree)

namespace Tree

def root : Tree → Window
  | leaf point => point
  | step parent _ => parent

variable {width : ℕ} {parent : Window} {child : Fin width → Tree}

def mass (parent : Window) (child : Fin width → Tree) : ℝ :=
  ∑ index, parent.weight (child index).root

def mean (score : Window → ℝ) : Tree → ℝ
  | leaf point => score point
  | step parent child =>
      (∑ index, parent.weight (child index).root * mean score (child index)) / mass parent child

def leafSum (score : Window → ℝ) : Tree → ℝ
  | leaf point => score point
  | step _ child => ∑ index, leafSum score (child index)

structure Local (parent : Window) (child : Fin width → Tree) (loss : ℝ) : Prop where
  nonneg : 0 ≤ loss
  small : loss ≤ 1 / 2
  lower : 1 - loss ≤ mass parent child
  upper : (∑ index, parent.weight (child index).root * (child index).root.energy) ≤
    parent.energy + loss
  shrink : ∀ index, (child index).root.height ≤ (child index).root.ratio * parent.height
  reserve : ∀ index, (child index).root.budget + loss ≤ parent.budget

inductive Valid : Tree → Prop where
  | leaf (point : Window) : Valid (.leaf point)
  | step {width : ℕ} {parent : Window} {child : Fin width → Tree} {loss : ℝ}
      (row : Local parent child loss) (sub : ∀ index, Valid (child index)) :
      Valid (.step parent child)

variable {loss : ℝ} {tree : Tree}

theorem Local.initial (unit : parent.divisor = 1)
    (ratios : ∀ index, (child index).root.ratio = 1)
    (heights : ∀ index, (child index).root.height ≤ parent.height)
    (lower : 1 / 2 ≤ ∑ index, 1 / (child index).root.divisor)
    (upper : (∑ index, (child index).root.energy / (child index).root.divisor) ≤ parent.energy)
    (room : ∀ index, (child index).root.budget + 1 / 2 ≤ parent.budget) :
    Local parent child (1 / 2) := by
  refine ⟨by norm_num, le_rfl, ?_, ?_, ?_, room⟩
  · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    simpa only [mass, Window.weight, unit, ratios, one_pow, mul_one] using lower
  · refine le_trans ?_ (upper.trans (le_add_of_nonneg_right (by norm_num)))
    apply le_of_eq
    refine sum_congr rfl fun index _ => ?_
    rw [Window.weight, unit, ratios, one_pow, mul_one, div_mul_eq_mul_div, one_mul]
  · intro index
    rw [ratios, one_mul]
    exact heights index

theorem Local.scheduled {cost cutoff base : ℝ} (cost_nonneg : 0 ≤ cost)
    (cutoff_nonneg : 0 ≤ cutoff) (base_pos : 0 < base) (active : 1 ≤ parent.height / base)
    (scheduled_loss : loss = Schedule.loss cost cutoff (parent.height / base))
    (room : parent.budget = Schedule.budget cost cutoff (parent.height / base))
    (room_next : ∀ index, (child index).root.budget =
      Schedule.budget cost cutoff ((child index).root.height / base))
    (small : loss ≤ 1 / 2) (lower : 1 - loss ≤ mass parent child)
    (upper : (∑ index, parent.weight (child index).root * (child index).root.energy) ≤
      parent.energy + loss)
    (shrink : ∀ index, (child index).root.height ≤ (child index).root.ratio * parent.height)
    (decay : ∀ index, (child index).root.height ≤ 0.61 * parent.height) :
    Local parent child loss := by
  refine ⟨?_, small, lower, upper, shrink, ?_⟩
  · rw [scheduled_loss, Schedule.loss]
    have argument := Real.log_nonneg active
    positivity
  · intro index
    rw [scheduled_loss, room, room_next]
    apply Schedule.budget_drop cost_nonneg cutoff_nonneg active
      (div_pos (zero_lt_one.trans_le (child index).root.height_one) base_pos)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (decay index) base_pos.le

theorem Local.mass_pos (row : Local parent child loss) : 0 < mass parent child := by
  linarith [row.lower, row.small]

theorem Local.compensation (row : Local parent child loss) :
    1 + loss ≤ mass parent child * exp (4 * loss) := by
  have linear : 1 + 4 * loss ≤ exp (4 * loss) := by linarith [add_one_le_exp (4 * loss)]
  calc
    _ ≤ (1 - loss) * (1 + 4 * loss) := by nlinarith [row.small, row.nonneg]
    _ ≤ mass parent child * exp (4 * loss) :=
      mul_le_mul row.lower linear (by linarith [row.nonneg]) row.mass_pos.le

theorem Local.energy (row : Local parent child loss) :
    exp (4 * (parent.budget - loss)) *
        (∑ index, parent.weight (child index).root * (child index).root.energy) ≤
      exp (4 * parent.budget) * parent.energy * mass parent child := by
  have increase : parent.energy + loss ≤ (1 + loss) * parent.energy := by
    nlinarith [parent.energy_one, row.nonneg]
  calc
    _ ≤ exp (4 * (parent.budget - loss)) *
        (mass parent child * exp (4 * loss) * parent.energy) :=
      mul_le_mul_of_nonneg_left (row.upper.trans (increase.trans
        (mul_le_mul_of_nonneg_right row.compensation (zero_le_one.trans parent.energy_one))))
        (exp_pos _).le
    _ = _ := by
      rw [show 4 * parent.budget = 4 * (parent.budget - loss) + 4 * loss by ring, exp_add]
      ring

theorem Local.atom (row : Local parent child loss) (index : Fin width) :
    parent.weight (child index).root *
      (exp (4 * (child index).root.budget) * (child index).root.potential) ≤
      exp (4 * parent.budget) * parent.potential * mass parent child := by
  have reserve := row.reserve index
  have cover : 1 ≤ mass parent child * exp (4 * loss) :=
    (le_add_of_nonneg_right row.nonneg).trans row.compensation
  rw [mul_left_comm]
  calc
    _ ≤ exp (4 * (parent.budget - loss)) * parent.potential := by
      exact mul_le_mul (exp_le_exp.mpr (by linarith)) (Window.weight_potential (row.shrink index))
        (mul_pos (parent.weight_pos _) (child index).root.potential_pos).le (exp_pos _).le
    _ ≤ exp (4 * (parent.budget - loss)) * parent.potential *
          (mass parent child * exp (4 * loss)) :=
      le_mul_of_one_le_right (mul_pos (exp_pos _) parent.potential_pos).le cover
    _ = _ := by
      rw [show 4 * parent.budget = 4 * (parent.budget - loss) + 4 * loss by ring, exp_add]
      ring

theorem normalized (valid : Valid tree) : tree.mean (fun _ => 1) = 1 := by
  induction valid with
  | leaf point => rfl
  | step row _ descend =>
      rw [mean]
      simp only [descend, mul_one]
      exact div_self row.mass_pos.ne'

theorem energy_bound (valid : Valid tree) :
    tree.mean Window.energy ≤ exp (4 * tree.root.budget) * tree.root.energy := by
  induction valid with
  | leaf point =>
      exact le_mul_of_one_le_left (zero_le_one.trans point.energy_one)
        (one_le_exp_iff.mpr (mul_nonneg (by norm_num) point.budget_nonneg))
  | @step width parent child loss row _ descend =>
      rw [mean, root, div_le_iff₀ row.mass_pos]
      refine le_trans ?_ row.energy
      rw [mul_sum]
      refine sum_le_sum fun index _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((descend index).trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [row.reserve index]))
          (zero_le_one.trans (child index).root.energy_one))) (parent.weight_pos _).le

theorem markov (valid : Valid tree) (threshold : ℝ) :
    threshold * tree.mean (fun point => if threshold ≤ point.energy then 1 else 0) ≤
      exp (4 * tree.root.budget) * tree.root.energy := by
  refine le_trans ?_ (energy_bound valid)
  induction valid with
  | leaf point =>
      rw [mean, mean]
      split
      · simpa
      · simpa using (zero_le_one.trans point.energy_one)
  | step row _ descend =>
      rw [mean, mean, ← mul_div_assoc, mul_sum]
      refine div_le_div_of_nonneg_right (sum_le_sum fun index _ => ?_) row.mass_pos.le
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (descend index) (Window.weight_pos _ _).le

theorem leafSum_nonneg {score : Window → ℝ} (nonneg : ∀ point, 0 ≤ score point) :
    0 ≤ tree.leafSum score := by
  induction tree with
  | leaf point => exact nonneg point
  | step _ _ descend => exact sum_nonneg fun index _ => descend index

def atDivisor (target : ℝ) (point : Window) : ℝ := if point.divisor = target then 1 else 0

theorem divisor_bound (valid : Valid tree) (target : ℝ) :
    target * tree.mean (atDivisor target) ≤
      exp (4 * tree.root.budget) * tree.root.potential * tree.leafSum (atDivisor target) := by
  induction valid with
  | leaf point =>
      rw [mean, leafSum, root, atDivisor]
      split
      · subst target
        simp only [mul_one]
        exact point.divisor_le.trans (le_mul_of_one_le_left point.potential_pos.le
          (one_le_exp_iff.mpr (mul_nonneg (by norm_num) point.budget_nonneg)))
      · simp
  | @step width parent child loss row _ descend =>
      rw [mean, leafSum, root, ← mul_div_assoc, div_le_iff₀ row.mass_pos,
        mul_sum, mul_sum, sum_mul]
      refine sum_le_sum fun index _ => ?_
      rw [mul_left_comm, mul_right_comm _ _ (mass parent child)]
      refine (mul_le_mul_of_nonneg_left (descend index) (parent.weight_pos _).le).trans ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right (row.atom index)
      apply leafSum_nonneg
      intro point
      unfold atDivisor
      split <;> norm_num

theorem probability_bound (valid : Valid tree) {target : ℝ} (positive : 0 < target)
    (unique : tree.leafSum (atDivisor target) ≤ 1) :
    tree.mean (atDivisor target) ≤ exp (4 * tree.root.budget) * tree.root.potential / target := by
  rw [le_div_iff₀ positive, mul_comm]
  exact (divisor_bound valid target).trans
    (mul_le_of_le_one_right (mul_pos (exp_pos _) tree.root.potential_pos).le unique)

end Tree

end

end Jacobsthal.Return
