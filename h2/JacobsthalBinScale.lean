-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBinSupply
public import JacobsthalSampling

@[expose] public section

open Real Finset

noncomputable section

namespace Jacobsthal.Cartesian

open Denominator

def samples (ell : ℝ) := expFloor (0.01 * ell)

def index (prime : ℕ) := ⌈log prime / gap⌉₊ - 1

def base (level : ℕ) := (level : ℝ) * gap

def box (level : ℕ) := bin (base level)

theorem assigned {prime : ℕ} (isPrime : prime.Prime) : prime ∈ box (index prime) := by
  have wide := gap_large
  have positive : 0 < gap := by linarith
  have high := log_pos (by exact_mod_cast isPrime.one_lt : 1 < (prime : ℝ))
  have pos := div_pos high positive
  have left := (div_le_iff₀ positive).mp (Nat.le_ceil (log prime / gap))
  have right := Nat.ceil_lt_add_one pos.le
  have floor : (index prime : ℝ) = (⌈log prime / gap⌉₊ : ℝ) - 1 := by
    rw [index, Nat.cast_sub (Nat.ceil_pos.mpr pos), Nat.cast_one]
  apply mem_bin.mpr
  rw [base, floor, sub_mul, one_mul]
  refine ⟨isPrime, ?_, by linarith⟩
  have strict := (lt_div_iff₀ positive).mp
    (show (⌈log prime / gap⌉₊ : ℝ) - 1 < log prime / gap by linarith)
  linarith

theorem coherent_boxes (first second : ℕ) :
    box first = box second ∨ Disjoint (box first) (box second) := by
  by_cases same : first = second
  · exact Or.inl (congrArg box same)
  right
  apply disjoint_left.mpr
  intro prime left right
  have inFirst := mem_bin.mp left
  have inSecond := mem_bin.mp right
  have step (lower upper : ℕ) (before : lower < upper) : base lower + gap ≤ base upper := by
    have bound : (lower : ℝ) + 1 ≤ upper := by exact_mod_cast before
    unfold base
    linarith only [mul_le_mul_of_nonneg_right bound (by linarith [gap_large] : 0 ≤ gap)]
  rcases lt_or_gt_of_ne same with before | after
  · exact inSecond.2.1.not_ge (inFirst.2.2.trans (step first second before))
  exact inFirst.2.1.not_ge (inSecond.2.2.trans (step second first after))

theorem sample_pos {ell : ℝ} (pos : 0 ≤ ell) : 0 < samples ell :=
  (expFloor_bounds (by positivity : 0 ≤ 0.01 * ell)).1

theorem room {ell : ℝ} {level : ℕ} (large : 100 ≤ ell) (wide : gap ≤ ell)
    (above : ell ^ 2 ≤ base level + gap) :
    depth ell * samples ell ≤ (box level).card := by
  have tall : 4 * ell ≤ base level := by nlinarith
  have pos : 0 < base level := by linarith
  have slots : (depth ell : ℝ) ≤ exp ell := by
    have bound : (depth ell : ℝ) ≤ ell / 400 := Nat.floor_le (by linarith)
    linarith [add_one_le_exp ell]
  have picks : (samples ell : ℝ) ≤ exp (0.01 * ell) := Nat.floor_le (exp_pos _).le
  have denominator : base level ≤ exp (base level / 2) := by
    have growth := Real.pow_div_factorial_le_exp (base level / 2) (by linarith) 2
    norm_num [Nat.factorial] at growth
    nlinarith
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  refine le_trans ?_ (bin_capacity (base := base level) (by linarith))
  rw [le_div_iff₀ pos]
  refine (mul_le_mul (mul_le_mul slots picks (Nat.cast_nonneg _) (exp_pos _).le)
    denominator pos.le (by positivity)).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith

end Jacobsthal.Cartesian
