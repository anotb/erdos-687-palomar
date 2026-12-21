-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Jacobsthal.Lists

noncomputable section

open Finset

variable {slots samples length : ℕ}

abbrev Choice (slots samples : ℕ) := Fin slots → Fin samples

structure Draw (slots samples : ℕ) where
  box : Fin slots → ℝ
  modulus : Fin slots → Fin samples → ℕ
  pos : ∀ slot, 0 < box slot
  large : ∀ slot pick, box slot ≤ modulus slot pick
  prime : ∀ slot pick, Nat.Prime (modulus slot pick)
  distinct : ∀ slot pick other nextPick, modulus slot pick = modulus other nextPick →
    slot = other ∧ pick = nextPick

theorem merge_congruences {first second : ℕ} {factor : Fin slots → ℕ}
    (separate : ∀ slot other, slot ≠ other → Nat.Coprime (factor slot) (factor other))
    (agree : ∀ slot, first ≡ second [MOD factor slot]) (indices : Finset (Fin slots)) :
    first ≡ second [MOD ∏ slot ∈ indices, factor slot] := by
  induction indices using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert slot indices fresh descend =>
      have coprime : Nat.Coprime (factor slot) (∏ other ∈ indices, factor other) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro other member
        exact separate slot other (fun equal => fresh (equal.symm ▸ member))
      rw [prod_insert fresh]
      exact (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp ⟨agree slot, descend⟩

theorem class_card {points : Finset ℕ} {modulus : ℕ} (inside : points ⊆ range length)
    (same : ∀ first ∈ points, ∀ second ∈ points, first ≡ second [MOD modulus]) :
    (points.card : ℝ) ≤ (length : ℝ) / modulus + 1 := by
  have count : points.card ≤ (range (length / modulus + 1)).card := by
    apply card_le_card_of_injOn (fun point => point / modulus)
    · intro point member
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (inside member)).le))
    · intro first first_mem second second_mem equal
      change first / modulus = second / modulus at equal
      have congruent : first % modulus = second % modulus := same first first_mem second second_mem
      calc
        first = modulus * (first / modulus) + first % modulus := (Nat.div_add_mod _ _).symm
        _ = modulus * (second / modulus) + second % modulus := by rw [equal, congruent]
        _ = second := Nat.div_add_mod _ _
  rw [card_range] at count
  have cast := Nat.cast_le (α := ℝ) |>.mpr count
  rw [Nat.cast_add, Nat.cast_one] at cast
  exact cast.trans (add_le_add_left Nat.cast_div_le _)

namespace Draw

variable (draw : Draw slots samples)

def factor (slot : Fin slots) (left right : Fin samples) : ℕ :=
  if left = right then draw.modulus slot left else draw.modulus slot left * draw.modulus slot right

def kernel (slot : Fin slots) (left right : Fin samples) : ℝ :=
  1 / draw.box slot ^ 2 + if left = right then 1 / draw.box slot else 0

theorem coprime {slot other : Fin slots} (different : slot ≠ other) (left right : Fin samples) :
    Nat.Coprime (draw.modulus slot left) (draw.modulus other right) := by
  apply (Nat.coprime_primes (draw.prime _ _) (draw.prime _ _)).mpr
  exact fun equal => different (draw.distinct _ _ _ _ equal).1

theorem factors_coprime {slot other : Fin slots} (different : slot ≠ other)
    (left right first second : Fin samples) :
    Nat.Coprime (draw.factor slot left right) (draw.factor other first second) := by
  unfold factor
  split <;> split <;> repeat' first
    | exact draw.coprime different _ _
    | apply Nat.coprime_mul_iff_left.mpr
    | apply Nat.coprime_mul_iff_right.mpr
    | constructor

theorem factor_agree {slot : Fin slots} {left right : Fin samples} {first second : ℕ}
    (agree_left : first ≡ second [MOD draw.modulus slot left])
    (agree_right : first ≡ second [MOD draw.modulus slot right]) :
    first ≡ second [MOD draw.factor slot left right] := by
  unfold factor
  split
  · exact agree_left
  · rename_i different
    have cop := (Nat.coprime_primes (draw.prime slot left) (draw.prime slot right)).mpr
      (fun equal => different (draw.distinct _ _ _ _ equal).2)
    exact (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨agree_left, agree_right⟩

theorem inverse_le_kernel (slot : Fin slots) (left right : Fin samples) :
    1 / (draw.factor slot left right : ℝ) ≤ draw.kernel slot left right := by
  have positive := draw.pos slot
  unfold factor kernel
  split
  · exact (one_div_le_one_div_of_le positive (draw.large slot left)).trans
      (le_add_of_nonneg_left (by positivity))
  · rw [add_zero, Nat.cast_mul]
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]
    exact mul_le_mul (draw.large slot left) (draw.large slot right) positive.le (by positivity)

variable {entry : Choice slots samples → ℕ → ℝ}

def Consistent (entry : Choice slots samples → ℕ → ℝ) : Prop :=
  ∀ choice first second, entry choice first ≠ 0 → entry choice second ≠ 0 →
    ∀ slot, first ≡ second [MOD draw.modulus slot (choice slot)]

theorem overlap (consistent : draw.Consistent entry) (left right : Choice slots samples) :
    (((range length).filter fun point => entry left point * entry right point ≠ 0).card : ℝ) ≤
      length * (∏ slot, draw.kernel slot (left slot) (right slot)) + 1 := by
  let factorAt := fun slot => draw.factor slot (left slot) (right slot)
  refine le_trans (class_card (modulus := ∏ slot, factorAt slot) (filter_subset _ _ ) ?_) ?_
  · intro first first_mem second second_mem
    obtain ⟨first_left, first_right⟩ := mul_ne_zero_iff.mp (mem_filter.mp first_mem).2
    obtain ⟨second_left, second_right⟩ := mul_ne_zero_iff.mp (mem_filter.mp second_mem).2
    apply merge_congruences (fun _ _ different => draw.factors_coprime different _ _ _ _)
    intro slot
    exact draw.factor_agree (consistent left first second first_left second_left slot)
      (consistent right first second first_right second_right slot)
  · rw [Nat.cast_prod, div_eq_mul_one_div]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have reciprocal : (∏ slot, 1 / (factorAt slot : ℝ)) = 1 / (∏ slot, (factorAt slot : ℝ)) := by
      rw [prod_div_distrib, prod_const_one]
    rw [← reciprocal]
    exact prod_le_prod₀ (fun _ _ => by positivity)
      (fun slot _ => draw.inverse_le_kernel slot (left slot) (right slot))

def rowCost : ℝ := Real.exp (∑ slot, samples / draw.box slot) / ∏ slot, draw.box slot

theorem kernel_sum (left : Choice slots samples) :
    (∑ right : Choice slots samples, ∏ slot, draw.kernel slot (left slot) (right slot)) ≤
    draw.rowCost := by
  have row (slot : Fin slots) : (∑ pick, draw.kernel slot (left slot) pick) ≤
      Real.exp (samples / draw.box slot) / draw.box slot := by
    have positive := draw.pos slot
    simp only [kernel, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_eq, mem_univ, ite_true]
    calc
      _ = ((samples : ℝ) / draw.box slot + 1) / draw.box slot := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (Real.add_one_le_exp _) positive.le
  rw [← Fintype.prod_sum (fun slot pick => draw.kernel slot (left slot) pick), rowCost,
    Real.exp_sum, ← prod_div_distrib]
  apply prod_le_prod₀ _ (fun slot _ => row slot)
  intro slot _
  have positive := draw.pos slot
  apply sum_nonneg
  intro pick _
  unfold kernel
  split <;> positivity

theorem correlation {bound : ℝ} (consistent : draw.Consistent entry)
    (limited : ∀ choice point, |entry choice point| ≤ bound) (left right : Choice slots samples) :
    (∑ point ∈ range length, entry left point * entry right point) ≤
      (length * (∏ slot, draw.kernel slot (left slot) (right slot)) + 1) * bound ^ 2 := by
  let shared := (range length).filter fun point => entry left point * entry right point ≠ 0
  calc
    _ = ∑ point ∈ shared, entry left point * entry right point := by
      unfold shared
      rw [sum_filter]
      apply sum_congr rfl
      intro point _
      split
      · rfl
      · rename_i vanishes
        exact not_ne_iff.mp vanishes
    _ ≤ ∑ _point ∈ shared, bound ^ 2 := by
      refine sum_le_sum fun point _ => (le_abs_self _).trans ?_
      rw [abs_mul, sq]
      exact mul_le_mul (limited _ _) (limited _ _) (abs_nonneg _) ((abs_nonneg _).trans (limited left point))
    _ = (shared.card : ℝ) * bound ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (draw.overlap consistent left right) (sq_nonneg _)

def average (entry : Choice slots samples → ℕ → ℝ) (point : ℕ) : ℝ :=
  (∑ choice, entry choice point) / (samples : ℝ) ^ slots

theorem energy {bound : ℝ} (positive : 0 < samples) (consistent : draw.Consistent entry)
    (limited : ∀ choice point, |entry choice point| ≤ bound) :
    (∑ point ∈ range length, average entry point ^ 2) ≤
      ((length : ℝ) * draw.rowCost / (samples : ℝ) ^ slots + 1) * bound ^ 2 := by
  have count : (Fintype.card (Choice slots samples) : ℝ) = (samples : ℝ) ^ slots := by
    simp [Choice]
  have row (left : Choice slots samples) :
      (∑ right, ∑ point ∈ range length, entry left point * entry right point) ≤
      (length * draw.rowCost + (samples : ℝ) ^ slots) * bound ^ 2 := by
    refine le_trans (sum_le_sum fun right _ => draw.correlation (length := length)
      consistent limited left right) ?_
    rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, count, mul_one]
    exact mul_le_mul_of_nonneg_right (add_le_add_left
      (mul_le_mul_of_nonneg_left (draw.kernel_sum left) (Nat.cast_nonneg length)) _) (sq_nonneg _)
  simp only [average, div_pow]
  conv_lhs => simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ = ∑ left, ∑ right, ∑ point ∈ range length, entry left point * entry right point := by
      simp_rw [sq, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro left _
      rw [sum_comm]
    _ ≤ ∑ _left : Choice slots samples,
        (length * draw.rowCost + (samples : ℝ) ^ slots) * bound ^ 2 := sum_le_sum fun left _ => row left
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, count]
      field_simp

end Draw

def kept (score : ℕ → ℕ → ℝ) (threshold : ℝ) (modulus : ℕ) : Finset ℕ :=
  (range modulus).filter fun residue => threshold ≤ score modulus residue

def density (band : Finset ℕ) (score : ℕ → ℕ → ℝ) (threshold : ℝ) : ℝ :=
  (∑ modulus ∈ band, ((kept score threshold modulus).card : ℝ) / modulus) / band.card

variable {score centered : ℕ → ℕ → ℝ} {threshold margin lower : ℝ} {band : Finset ℕ}

theorem local_density {modulus : ℕ} (positive : 0 < lower) (size : lower ≤ modulus)
    (gap : 0 < margin)
    (replaced : ∀ residue < modulus, score modulus residue - centered modulus residue ≤ threshold - margin) :
    ((kept score threshold modulus).card : ℝ) / modulus * (lower ^ 2 * margin ^ 2) ≤
      modulus * ∑ residue ∈ range modulus, centered modulus residue ^ 2 := by
  have modulus_pos := positive.trans_le size
  have counts : ((kept score threshold modulus).card : ℝ) * margin ^ 2 ≤
      ∑ residue ∈ range modulus, centered modulus residue ^ 2 := by
    calc
      _ = ∑ _residue ∈ kept score threshold modulus, margin ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ residue ∈ kept score threshold modulus, centered modulus residue ^ 2 := by
        refine sum_le_sum fun residue member => ?_
        obtain ⟨inside, signal⟩ := mem_filter.mp member
        exact pow_le_pow_left₀ gap.le (by linarith [replaced residue (mem_range.mp inside)]) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  calc
    _ ≤ ((kept score threshold modulus).card : ℝ) / modulus * ((modulus : ℝ) ^ 2 * margin ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ positive.le size 2) (sq_nonneg _)) (by positivity)
    _ = modulus * (((kept score threshold modulus).card : ℝ) * margin ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left counts modulus_pos.le

theorem sparse_lists {draw : Draw slots samples} {entry : Choice slots samples → ℕ → ℝ}
    {bound sieve : ℝ} (positive : 0 < samples) (consistent : draw.Consistent entry)
    (limited : ∀ choice point, |entry choice point| ≤ bound)
    (nonempty : band.Nonempty) (lower_pos : 0 < lower) (sizes : ∀ modulus ∈ band, lower ≤ modulus)
    (gap : 0 < margin) (replaced : ∀ modulus ∈ band, ∀ residue < modulus,
      score modulus residue - centered modulus residue ≤ threshold - margin)
    (sieve_nonneg : 0 ≤ sieve)
    (large_sieve : (∑ modulus ∈ band, (modulus : ℝ) * ∑ residue ∈ range modulus,
      centered modulus residue ^ 2) ≤ sieve * ∑ point ∈ range length, Draw.average entry point ^ 2) :
    density band score threshold ≤ sieve *
      (((length : ℝ) * draw.rowCost / (samples : ℝ) ^ slots + 1) * bound ^ 2) /
      ((band.card : ℝ) * (lower ^ 2 * margin ^ 2)) := by
  have card_pos : 0 < (band.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  unfold density
  rw [le_div_iff₀ (by positivity), ← mul_assoc, div_mul_cancel₀ _ card_pos.ne', sum_mul]
  exact le_trans (sum_le_sum fun modulus member =>
    local_density lower_pos (sizes modulus member) gap (replaced modulus member))
    (large_sieve.trans (mul_le_mul_of_nonneg_left (draw.energy positive consistent limited) sieve_nonneg))

theorem power_saving {bound copies weightedLength sieve primeCount overhead ratio cost : ℝ}
    (bound_pos : 0 < bound) (lower_pos : 0 < lower) (count_pos : 0 < primeCount)
    (sieve_nonneg : 0 ≤ sieve) (cost_nonneg : 0 ≤ cost) (overhead_nonneg : 0 ≤ overhead)
    (sieve_bound : sieve ≤ cost * lower ^ 2) (long : (bound ^ 20) ^ 200 ≤ copies)
    (short : copies ≤ lower) (many : lower ≤ ratio * primeCount)
    (window : weightedLength ≤ overhead * lower)
    (moderate : 4 * cost * (overhead + 1) * ratio ≤ bound ^ 1950) :
    sieve * ((weightedLength / copies + 1) * bound ^ 2) /
      (primeCount * (lower ^ 2 * (1 / (2 * bound ^ 24)) ^ 2)) ≤ 1 / (bound ^ 20) ^ 100 := by
  have copies_pos : 0 < copies := lt_of_lt_of_le (by positivity) long
  have fraction : weightedLength / copies + 1 ≤ (overhead + 1) * lower / copies := by
    field_simp
    linarith
  have coefficient : 4 * cost * (overhead + 1) * lower ≤ bound ^ 1950 * primeCount := by
    calc
      _ ≤ 4 * cost * (overhead + 1) * (ratio * primeCount) :=
        mul_le_mul_of_nonneg_left many (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right moderate count_pos.le
  calc
    _ ≤ cost * lower ^ 2 * (((overhead + 1) * lower / copies) * bound ^ 2) /
        (primeCount * (lower ^ 2 * (1 / (2 * bound ^ 24)) ^ 2)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fraction (sq_nonneg _))
        sieve_nonneg).trans (mul_le_mul_of_nonneg_right sieve_bound (by positivity))
    _ = (4 * cost * (overhead + 1) * lower) * bound ^ 50 / (primeCount * copies) := by
      field_simp
      ring
    _ ≤ (bound ^ 1950 * primeCount) * bound ^ 50 / (primeCount * copies) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right coefficient (by positivity)) (by positivity)
    _ = (bound ^ 20) ^ 100 / copies := by
      rw [mul_right_comm, ← pow_add, ← pow_mul]
      field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← sq, ← pow_mul]
      exact long

theorem sparse_lists_power {draw : Draw slots samples} {entry : Choice slots samples → ℕ → ℝ}
    {bound sieve overhead ratio cost : ℝ} (positive : 0 < samples) (consistent : draw.Consistent entry)
    (limited : ∀ choice point, |entry choice point| ≤ bound) (bound_pos : 0 < bound)
    (nonempty : band.Nonempty) (lower_pos : 0 < lower) (sizes : ∀ modulus ∈ band, lower ≤ modulus)
    (replaced : ∀ modulus ∈ band, ∀ residue < modulus,
      score modulus residue - centered modulus residue ≤ 1 / (2 * bound ^ 24))
    (sieve_nonneg : 0 ≤ sieve)
    (large_sieve : (∑ modulus ∈ band, (modulus : ℝ) * ∑ residue ∈ range modulus,
      centered modulus residue ^ 2) ≤ sieve * ∑ point ∈ range length, Draw.average entry point ^ 2)
    (cost_nonneg : 0 ≤ cost) (overhead_nonneg : 0 ≤ overhead)
    (sieve_bound : sieve ≤ cost * lower ^ 2) (long : (bound ^ 20) ^ 200 ≤ (samples : ℝ) ^ slots)
    (short : (samples : ℝ) ^ slots ≤ lower) (many : lower ≤ ratio * band.card)
    (window : length * draw.rowCost ≤ overhead * lower)
    (moderate : 4 * cost * (overhead + 1) * ratio ≤ bound ^ 1950) :
    density band score (1 / bound ^ 24) ≤ 1 / (bound ^ 20) ^ 100 := by
  have gap : 0 < 1 / (2 * bound ^ 24) := by positivity
  have count_pos : 0 < (band.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  refine le_trans (sparse_lists positive consistent limited nonempty lower_pos sizes gap ?_
      sieve_nonneg large_sieve) (power_saving bound_pos lower_pos count_pos sieve_nonneg
        cost_nonneg overhead_nonneg sieve_bound long short many window moderate)
  intro modulus member residue inside
  refine (replaced modulus member residue inside).trans ?_
  field_simp
  norm_num

end

end Jacobsthal.Lists
