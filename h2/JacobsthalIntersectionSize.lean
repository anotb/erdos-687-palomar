-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalArgument
public import JacobsthalInactive

@[expose] public section

open Finset Real Filter

noncomputable section

namespace Jacobsthal.Page

def cutOrder (width : ℕ) := ⌊log width ^ (0.06 : ℝ)⌋₊

def smallParts (primes : Finset ℕ) (width : ℕ) :=
  primes.powerset.filter fun part => part.card ≤ cutOrder width

theorem mem_smallParts {primes part : Finset ℕ} {width : ℕ} :
    part ∈ smallParts primes width ↔ part ⊆ primes ∧ part.card ≤ cutOrder width := by
  rw [smallParts, mem_filter, mem_powerset]

private theorem small_product {width value : ℕ} {residue : ℕ → ℕ} {data : EndData}
    (params : data.LayerParams width residue (law data width residue))
    (low : data.low = ⌊exp (log width ^ (0.1 : ℝ))⌋₊)
    {part : Finset ℕ} (member : part ∈ smallParts (active data width residue value) width) :
    ((∏ prime ∈ part, prime : ℕ) : ℝ) ≤ exp (log width ^ (0.16 : ℝ)) := by
  obtain ⟨inside, short⟩ := mem_smallParts.mp member
  have positive : 0 < log width := by linarith only [params.high]
  have size : (part.card : ℝ) ≤ log width ^ (0.06 : ℝ) :=
    (Nat.le_floor_iff (rpow_nonneg positive.le _)).mp short
  have bound (prime : ℕ) (belongs : prime ∈ part) : (prime : ℝ) ≤ exp (log width ^ (0.1 : ℝ)) := by
    have small := active_small params (inside belongs)
    rw [low] at small
    exact (Nat.le_floor_iff (exp_pos _).le).mp small
  rw [Nat.cast_prod]
  refine (prod_le_prod₀ (s := part) (g := fun _ => exp (log width ^ (0.1 : ℝ)))
    (fun prime _ => Nat.cast_nonneg prime) bound).trans ?_
  rw [prod_const, ← exp_nat_mul, exp_le_exp]
  refine (mul_le_mul_of_nonneg_right size (rpow_nonneg positive.le _)).trans_eq ?_
  rw [← rpow_add positive, show (0.06 : ℝ) + 0.1 = 0.16 by norm_num]

theorem size_bounds : ∀ᶠ width : ℕ in atTop, 1 ≤ cutOrder width ∧
    ∀ (data : EndData) (residue : ℕ → ℕ) (value : ℕ), data.Parameters width →
      ((smallParts (active data width residue value) width).card : ℝ) ≤
        exp (log width ^ (0.16 : ℝ)) ∧
      ∀ part ∈ smallParts (active data width residue value) width,
        (intersectionMod data part : ℝ) ≤ limitAt width := by
  have grows : Tendsto (fun width : ℕ => log width ^ (0.24 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.24)).comp log_budget_limit
  filter_upwards [log_budget_limit.eventually_ge_atTop 16, grows.eventually_ge_atTop 2,
    eventually_ge_atTop 1] with width high enough large
  have one : 1 ≤ log width := by linarith only [high]
  have positive := zero_lt_one.trans_le one
  constructor
  · unfold cutOrder
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact one_le_rpow one (by norm_num)
  intro data residue value shape
  have params : data.LayerParams width residue (law data width residue) :=
    ⟨shape.toGeometry, shape.reduced, by exact_mod_cast large, rfl, pool_iff data width residue, high⟩
  let family := smallParts (active data width residue value) width
  have factors (part : Finset ℕ) (member : part ∈ family) :=
    prime_set_product (primes := part) fun _ listed =>
      active_prime ((mem_smallParts.mp member).1 listed)
  constructor
  · have count : family.card ≤ (Icc 1 ⌊exp (log width ^ (0.16 : ℝ))⌋₊).card := by
      refine card_le_card_of_injOn (fun part : Finset ℕ => ∏ prime ∈ part, prime) ?_ ?_
      · intro part member
        exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (factors part member).1,
          Nat.le_floor (small_product params shape.low_eq member)⟩
      · intro first firstMem second secondMem same
        exact (factors first firstMem).2.symm.trans
          ((congrArg Nat.primeFactors same).trans (factors second secondMem).2)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at count
    exact (Nat.le_floor_iff (exp_pos _).le).mp count
  intro part member
  refine le_trans ?_ (le_max_right (2 : ℝ) (exp (log width ^ (0.4 : ℝ))))
  rw [intersectionMod, Nat.cast_mul]
  refine (mul_le_mul shape.height (small_product params shape.low_eq member)
    (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  calc
    _ ≤ 2 * log width ^ (0.16 : ℝ) := by
      linarith only [rpow_le_rpow_of_exponent_le one (by norm_num : (0.04 : ℝ) ≤ 0.16)]
    _ ≤ log width ^ (0.24 : ℝ) * log width ^ (0.16 : ℝ) :=
      mul_le_mul_of_nonneg_right enough (rpow_nonneg positive.le _)
    _ = log width ^ (0.4 : ℝ) := by
      rw [← rpow_add positive, show (0.24 : ℝ) + 0.16 = 0.4 by norm_num]

end Jacobsthal.Page
