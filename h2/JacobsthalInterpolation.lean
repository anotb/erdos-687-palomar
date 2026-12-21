-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Jacobsthal.Interpolation

open Finset Polynomial
open scoped Polynomial.Bivariate

noncomputable section

structure Line where
  modulus : ℕ
  prime : Nat.Prime modulus
  offset : ZMod modulus
  slope : ZMod modulus

instance (line : Line) : NeZero line.modulus := ⟨line.prime.ne_zero⟩

def Line.through (line : Line) (horizontal vertical : ℤ) : Prop :=
  (vertical : ZMod line.modulus) = line.offset - line.slope * horizontal

abbrev Index (order : ℕ) := Fin (order + 1) × Fin (order + 1)
abbrev Table (order : ℕ) := Index order → ℤ
abbrev Box (order height : ℕ) := Index order → Fin (height + 1)

variable {order height count : ℕ}

def bivariate (table : Table order) : ℤ[X][Y] :=
  ∑ index, C (C (table index) * X ^ index.1.val) * Y ^ index.2.val

theorem recover (table : Table order) (index : Index order) :
    ((bivariate table).coeff index.2.val).coeff index.1.val = table index := by
  rw [bivariate, finsetSum_coeff, finsetSum_coeff, sum_eq_single index]
  · simp only [coeff_C_mul_X_pow, ite_true]
  · intro other _ different
    rw [coeff_C_mul_X_pow]
    split
    · rename_i vertical
      rw [coeff_C_mul_X_pow, ite_eq_right]
      exact fun horizontal => different (Prod.ext (Fin.ext horizontal.symm) (Fin.ext vertical.symm))
    · exact coeff_zero _
  · simp

theorem value (table : Table order) (horizontal vertical : ℤ) :
    (bivariate table).evalEval horizontal vertical =
      ∑ index, table index * horizontal ^ index.1.val * vertical ^ index.2.val := by
  simp only [bivariate, evalEval, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

def restrictLine (line : Line) (table : Table order) : (ZMod line.modulus)[X] :=
  ∑ index, C (table index : ZMod line.modulus) * X ^ index.1.val *
      (C line.offset - C line.slope * X) ^ index.2.val

theorem restriction_degree (line : Line) (table : Table order) :
    (restrictLine line table).natDegree ≤ 2 * order := by
  have linear : (C line.offset - C line.slope * X).natDegree ≤ 1 := by
    have constant : (C line.offset).natDegree ≤ 0 := (natDegree_C _).le
    have product := natDegree_mul_le_of_le (natDegree_C line.slope).le natDegree_X_le
    exact natDegree_sub_le_of_le constant product
  unfold restrictLine
  apply natDegree_sum_le_of_forall_le
  intro index _
  refine (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_C _).le
    (natDegree_pow_le_of_le _ natDegree_X_le)) (natDegree_pow_le_of_le _ linear)).trans ?_
  omega

theorem restrict_sub (line : Line) (first second : Table order) :
    restrictLine line (first - second) = restrictLine line first - restrictLine line second := by
  simp only [restrictLine, Pi.sub_apply, Int.cast_sub, map_sub, sub_mul, sum_sub_distrib]

theorem point_divisible {line : Line} {table : Table order} {horizontal vertical : ℤ}
    (vanishes : restrictLine line table = 0) (hit : line.through horizontal vertical) :
    line.modulus ∣ ((bivariate table).evalEval horizontal vertical).natAbs := by
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, value]
  have evaluation := congrArg (eval (horizontal : ZMod line.modulus)) vanishes
  unfold Line.through at hit
  simp only [restrictLine, eval_finsetSum, eval_mul, eval_pow, eval_C, eval_X, eval_sub, eval_zero,
    ← hit] at evaluation
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow] using evaluation

def unpack (table : Box order height) : Table order := fun index => (table index).val

abbrev Code (lines : Fin count → Line) (order : ℕ) :=
  ∀ index, Fin (2 * order + 1) → ZMod (lines index).modulus

def encode (lines : Fin count → Line) (table : Box order height) : Code lines order :=
  fun index power => (restrictLine (lines index) (unpack table)).coeff power.val

theorem code_count (lines : Fin count → Line) (order : ℕ) :
    Fintype.card (Code lines order) = ∏ index, (lines index).modulus ^ (2 * order + 1) := by
  unfold Code
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem box_count (order height : ℕ) :
    Fintype.card (Box order height) = (height + 1) ^ ((order + 1) ^ 2) := by
  simp [Box, Index, sq]

theorem same_code {lines : Fin count → Line} {first second : Box order height}
    (same : encode lines first = encode lines second) (index : Fin count) :
    restrictLine (lines index) (unpack first - unpack second) = 0 := by
  rw [restrict_sub, sub_eq_zero]
  ext power
  by_cases small : power < 2 * order + 1
  · exact congrFun (congrFun same index) ⟨power, small⟩
  · have high : 2 * order < power := by omega
    rw [coeff_eq_zero_of_natDegree_lt ((restriction_degree _ _).trans_lt high),
      coeff_eq_zero_of_natDegree_lt ((restriction_degree _ _).trans_lt high)]

theorem interpolate (lines : Fin count → Line)
    (capacity : (∏ index, (lines index).modulus ^ (2 * order + 1)) <
      (height + 1) ^ ((order + 1) ^ 2)) :
    ∃ table : Table order, bivariate table ≠ 0 ∧ (∀ index, (table index).natAbs ≤ height) ∧
      ∀ index, restrictLine (lines index) table = 0 := by
  rw [← code_count, ← box_count] at capacity
  obtain ⟨first, second, different, same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (encode lines (order := order) (height := height)) capacity
  refine ⟨unpack first - unpack second, ?_, ?_, same_code same⟩
  · intro zero
    apply different
    funext index
    apply Fin.ext
    have equal := recover (unpack first - unpack second) index
    rw [zero, coeff_zero, coeff_zero, Pi.sub_apply, unpack, unpack] at equal
    omega
  · intro index
    simp only [Pi.sub_apply, unpack]
    omega

theorem product_divides {number : ℕ} {primes : Finset ℕ}
    (prime : ∀ modulus ∈ primes, Nat.Prime modulus)
    (divides : ∀ modulus ∈ primes, modulus ∣ number) : (∏ modulus ∈ primes, modulus) ∣ number := by
  induction primes using Finset.induction_on with
  | empty => simp
  | @insert modulus primes fresh descend =>
      have separate : Nat.Coprime modulus (∏ other ∈ primes, other) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro other member
        apply (Nat.coprime_primes (prime modulus (mem_insert_self _ _))
          (prime other (mem_insert_of_mem member))).mpr
        exact fun equal => fresh (equal.symm ▸ member)
      rw [prod_insert fresh]
      exact separate.mul_dvd_of_dvd_of_dvd (divides modulus (mem_insert_self _ _))
        (descend (fun other member => prime other (mem_insert_of_mem member))
          (fun other member => divides other (mem_insert_of_mem member)))

theorem value_bound {table : Table order} {horizontal vertical : ℤ} {side : ℕ}
    (bounded : ∀ index, (table index).natAbs ≤ height) (positive : 1 ≤ side)
    (horizontal_le : horizontal.natAbs ≤ side) (vertical_le : vertical.natAbs ≤ side) :
    ((bivariate table).evalEval horizontal vertical).natAbs ≤
      (order + 1) ^ 2 * (height * side ^ (2 * order)) := by
  rw [value]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _index : Index order, height * side ^ (2 * order) := by
      refine sum_le_sum fun index _ => ?_
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, mul_assoc]
      refine Nat.mul_le_mul (bounded index) ?_
      calc
        _ ≤ side ^ index.1.val * side ^ index.2.val := Nat.mul_le_mul
          (Nat.pow_le_pow_left horizontal_le _) (Nat.pow_le_pow_left vertical_le _)
        _ ≤ _ := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right positive (by omega)
    _ = _ := by simp [Index, sq]

def Hits (lines : Fin count → Line) (primes : Finset ℕ) (horizontal vertical : ℤ) : Prop :=
  ∀ modulus ∈ primes, ∃ index, (lines index).modulus = modulus ∧ (lines index).through horizontal vertical

theorem vanishes_of_product {lines : Fin count → Line} {table : Table order}
    {primes : Finset ℕ} {horizontal vertical : ℤ}
    (restricts : ∀ index, restrictLine (lines index) table = 0)
    (hits : Hits lines primes horizontal vertical)
    (larger : ((bivariate table).evalEval horizontal vertical).natAbs < ∏ modulus ∈ primes, modulus) :
    (bivariate table).evalEval horizontal vertical = 0 := by
  have prime : ∀ modulus ∈ primes, Nat.Prime modulus := by
    intro modulus member
    obtain ⟨index, rfl, _⟩ := hits modulus member
    exact (lines index).prime
  have divides : ∀ modulus ∈ primes, modulus ∣ ((bivariate table).evalEval horizontal vertical).natAbs := by
    intro modulus member
    obtain ⟨index, rfl, hit⟩ := hits modulus member
    exact point_divisible (restricts index) hit
  by_contra nonzero
  exact larger.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr nonzero) (product_divides prime divides))

theorem integer_locus (lines : Fin count → Line)
    (capacity : (∏ index, (lines index).modulus ^ (2 * order + 1)) <
      (height + 1) ^ ((order + 1) ^ 2)) :
    ∃ table : Table order, bivariate table ≠ 0 ∧ (∀ index, (table index).natAbs ≤ height) ∧
      (∀ index, restrictLine (lines index) table = 0) ∧
      ∀ (horizontal vertical : ℤ) (side : ℕ) (primes : Finset ℕ), 1 ≤ side →
        horizontal.natAbs ≤ side → vertical.natAbs ≤ side → Hits lines primes horizontal vertical →
        (order + 1) ^ 2 * (height * side ^ (2 * order)) < (∏ modulus ∈ primes, modulus) →
        (bivariate table).evalEval horizontal vertical = 0 := by
  obtain ⟨table, nonzero, bounded, restricts⟩ := interpolate lines capacity
  refine ⟨table, nonzero, bounded, restricts, ?_⟩
  intro horizontal vertical side primes positive horizontal_le vertical_le hits larger
  exact vanishes_of_product restricts hits
    ((value_bound bounded positive horizontal_le vertical_le).trans_lt larger)

theorem choose_height (size dimension : ℕ) (positive : 1 ≤ dimension) :
    ∃ chosen : ℕ, chosen ^ dimension ≤ size ∧ size < (chosen + 1) ^ dimension := by
  have exists_large : ∃ chosen : ℕ, size < (chosen + 1) ^ dimension := by
    refine ⟨size, lt_of_lt_of_le (Nat.lt_succ_self size) ?_⟩
    exact (pow_one (size + 1)).symm.le.trans (Nat.pow_le_pow_right (by omega) positive)
  refine ⟨Nat.find exists_large, ?_, Nat.find_spec exists_large⟩
  cases chosen_eq : Nat.find exists_large with
  | zero => rw [zero_pow (by omega)]; exact Nat.zero_le _
  | succ previous =>
      exact le_of_not_gt (Nat.find_min exists_large (m := previous) (by omega))

theorem bounded_interpolation (lines : Fin count → Line) (order : ℕ) :
    ∃ (height : ℕ) (table : Table order),
      height ^ ((order + 1) ^ 2) ≤ (∏ index, (lines index).modulus ^ (2 * order + 1)) ∧
      bivariate table ≠ 0 ∧ (∀ index, (table index).natAbs ≤ height) ∧
      (∀ index, restrictLine (lines index) table = 0) ∧
      ∀ (horizontal vertical : ℤ) (side : ℕ) (primes : Finset ℕ), 1 ≤ side →
        horizontal.natAbs ≤ side → vertical.natAbs ≤ side → Hits lines primes horizontal vertical →
        (order + 1) ^ 2 * (height * side ^ (2 * order)) < (∏ modulus ∈ primes, modulus) →
        (bivariate table).evalEval horizontal vertical = 0 := by
  obtain ⟨chosen, small, enough⟩ := choose_height (∏ index, (lines index).modulus ^ (2 * order + 1))
    ((order + 1) ^ 2) (Nat.succ_le_of_lt (Nat.pow_pos (Nat.succ_pos _)))
  obtain ⟨table, valid⟩ := integer_locus lines enough
  exact ⟨chosen, table, small, valid⟩

end

end Jacobsthal.Interpolation
