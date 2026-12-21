-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalDenominator
public import JacobsthalFloorBands
public import JacobsthalPrimeSupply

@[expose] public section

open Real Finset Filter

noncomputable section

namespace Jacobsthal.Denominator

def gain (ell : ℝ) := 0.0000001 * ell ^ 2

def depth (ell : ℝ) := ⌊ell / 400⌋₊

def cutoff (ell baseline : ℝ) := expFloor (baseline - 100 * ell)

def extended (ell baseline : ℝ) := expFloor (baseline + gain ell / 2)

structure Extension (ell height top : ℝ) (chosen : Finset ℕ) : Prop where
  small : (extended ell ((height - top) / 2) : ℝ) < exp top
  support : ∀ divisor ∈ chosen, Eligible (supply ell) (cutoff ell ((height - top) / 2))
    (extended ell ((height - top) / 2)) (depth ell) divisor
  lower : (height - top) / 2 + 0.4 * gain ell ≤ mass chosen
  upper : mass chosen ≤ (height - top) / 2 + gain ell
  slots : 0 < depth ell
  primes : ∀ prime ∈ supply ell, Nat.Prime prime ∧ 10 * gain ell < log prime ∧
    log prime ≤ height / (100 * (depth ell : ℝ))

theorem extension_exists : ∀ᶠ ell : ℝ in atTop, ∀ height top : ℝ,
    1000 * ell * exp (0.008 * ell) ≤ height → 0.36 * height ≤ top → top ≤ 0.365 * height →
    ∃ chosen, Extension ell height top chosen := by
  filter_upwards [supply_large, eventually_ge_atTop (3000000000 : ℝ)] with ell supplyBound large
    height top enough lower upper
  have positive : 0 < ell := by linarith
  have growth := add_one_le_exp (0.008 * ell)
  have scales : 8 * ell ^ 2 ≤ height := by nlinarith
  have huge : 1000 ≤ gain ell := by unfold gain; nlinarith
  have wide : 100 * ell + 1 ≤ gain ell / 2 := by unfold gain; nlinarith
  have tiny : gain ell ≤ 0.01 * height := by unfold gain; linarith [sq_nonneg ell]
  have heightPos : 0 < height := by linarith
  let baseline := (height - top) / 2
  have baselineLow : 0.31 * height ≤ baseline := by unfold baseline; linarith
  have baselineHigh : baseline ≤ 0.32 * height := by unfold baseline; linarith
  have start : 0 ≤ baseline - 100 * ell := by linarith
  have stop : 0 ≤ baseline + gain ell / 2 := by linarith
  obtain ⟨pos, bottom, _⟩ := expFloor_bounds start
  obtain ⟨last, _, ceiling, reach⟩ := expFloor_bounds stop
  have above : exp (0.008 * ell) * 2 ≤ baseline - 100 * ell := by
    have spare := mul_le_mul_of_nonneg_right (show 1000 ≤ 1000 * ell by linarith) (exp_pos (0.008 * ell)).le
    linarith
  have fit (left : ℕ) (first : left ∈ supply ell) (right : ℕ) (second : right ∈ supply ell) :
      left * right ≤ expFloor (baseline - 100 * ell) := by
    obtain ⟨leftPrime, _, leftHigh⟩ := supply_mem first
    obtain ⟨rightPrime, _, rightHigh⟩ := supply_mem second
    rw [expFloor_iff (Nat.mul_pos leftPrime.pos rightPrime.pos), Nat.cast_mul,
      log_mul (Nat.cast_pos.mpr leftPrime.pos).ne' (Nat.cast_pos.mpr rightPrime.pos).ne']
    linarith
  have order : expFloor (baseline - 100 * ell) ≤ expFloor (baseline + gain ell / 2) :=
    Nat.floor_mono (exp_le_exp.mpr (by linarith))
  obtain ⟨chosen, supported, bounds⟩ := choose_denominators (fun _ member => (supply_mem member).1)
    fit pos order (by linarith : log (expFloor (baseline + gain ell / 2)) -
      log (expFloor (baseline - 100 * ell)) ≤ gain ell) reach (by linarith) huge supplyBound.1 supplyBound.2
  have slots : 0 < depth ell := Nat.le_floor (by push_cast; linarith)
  refine ⟨chosen, (log_lt_iff_lt_exp (Nat.cast_pos.mpr last)).mp (by linarith), supported,
    bounds.1, bounds.2, slots, ?_⟩
  intro prime member
  obtain ⟨primality, low, high⟩ := supply_mem member
  refine ⟨primality, by unfold gain; nlinarith, ?_⟩
  have depthPos : 0 < (depth ell : ℝ) := Nat.cast_pos.mpr slots
  have depthLe : (depth ell : ℝ) ≤ ell / 400 := Nat.floor_le (by positivity)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_left high (by positivity : 0 ≤ 100 * (depth ell : ℝ))).trans
    ((mul_le_mul_of_nonneg_right (by linarith : 100 * (depth ell : ℝ) ≤ 1000 * ell)
      (exp_pos _).le).trans enough)

end Jacobsthal.Denominator
