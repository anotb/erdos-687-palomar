-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Narrowed Mathlib imports for the Windows build.
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

open Finset Filter
open scoped Topology

noncomputable section

namespace Jacobsthal.Character

def atom (prime power : ℕ) : ℝ :=
  if power = 0 then 1 - 1 / ((prime : ℝ) - 1) else (1 / (prime : ℝ)) ^ power

theorem atom_nonneg {prime : ℕ} (isPrime : prime.Prime) (power : ℕ) : 0 ≤ atom prime power := by
  have lower : (2 : ℝ) ≤ prime := by exact_mod_cast isPrime.two_le
  unfold atom
  split
  · exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < (prime : ℝ) - 1)).mpr (by linarith))
  · positivity

theorem atom_partial {prime : ℕ} (isPrime : prime.Prime) (count : ℕ) :
    ∑ power ∈ range (count + 1), atom prime power =
      1 - (1 / (prime : ℝ)) ^ count / ((prime : ℝ) - 1) := by
  have lower : (2 : ℝ) ≤ prime := by exact_mod_cast isPrime.two_le
  have positive : (0 : ℝ) < prime := by linarith
  have above : (0 : ℝ) < (prime : ℝ) - 1 := by linarith
  induction count with
  | zero => simp [atom]
  | succ count previous =>
    rw [sum_range_succ, previous, atom, ite_eq_right (Nat.succ_ne_zero _), pow_succ]
    field_simp
    ring

structure Law where
  pool : Finset ℕ
  primality : ∀ prime ∈ pool, Nat.Prime prime
  cutoff : ℕ

namespace Law

def samples (law : Law) : Finset ℕ :=
  (range (law.cutoff + 1)).filter fun value => value ≠ 0 ∧ value.primeFactors ⊆ law.pool

def mass (law : Law) (value : ℕ) : ℝ :=
  ∏ prime ∈ law.pool, atom prime (value.factorization prime)

theorem mass_nonneg (law : Law) (value : ℕ) : 0 ≤ law.mass value :=
  prod_nonneg fun prime member => atom_nonneg (law.primality prime member) _

theorem reconstruct {law : Law} {value : ℕ} (member : value ∈ law.samples) :
    ∏ prime ∈ law.pool, prime ^ value.factorization prime = value := by
  obtain ⟨nonzero, smooth⟩ := (mem_filter.mp member).2
  refine Eq.trans (prod_subset smooth ?_).symm (Nat.prod_primeFactors_pow_factorization nonzero).symm
  intro prime included outside
  have misses : ¬ prime ∣ value := fun divides =>
    outside (Nat.mem_primeFactors.mpr ⟨law.primality prime included, divides, nonzero⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd misses, pow_zero]

theorem mass_eq {law : Law} {value : ℕ} (member : value ∈ law.samples) :
    law.mass value = (∏ prime ∈ law.pool with ¬prime ∣ value, (1 - 1 / ((prime : ℝ) - 1))) / value := by
  have realProduct : ∏ prime ∈ law.pool, (prime : ℝ) ^ value.factorization prime = value := by
    exact_mod_cast reconstruct member
  rw [prod_filter, ← realProduct, ← prod_div_distrib]
  refine prod_congr rfl fun prime included => ?_
  have nonzero := (mem_filter.mp member).2.1
  have isPrime := law.primality prime included
  unfold atom
  by_cases divides : prime ∣ value
  · have positive : value.factorization prime ≠ 0 := by
      rw [Ne, Nat.factorization_eq_zero_iff]
      exact fun invalid => invalid.elim (· isPrime) (fun other => other.elim (· divides) nonzero)
    rw [ite_eq_right positive, ite_eq_right (not_not.mpr divides), div_pow, one_pow]
  · simp [divides, Nat.factorization_eq_zero_of_not_dvd divides]

theorem box_bound {law : Law} {selected : Finset ℕ} (included : selected ⊆ law.samples)
    (choices : ℕ → Finset ℕ) (allowed : ∀ value ∈ selected, ∀ prime ∈ law.pool,
      value.factorization prime ∈ choices prime) :
    ∑ value ∈ selected, law.mass value ≤
      ∏ prime ∈ law.pool, ∑ power ∈ choices prime, atom prime power := by
  rw [prod_sum (κ := fun _ => ℕ) law.pool choices atom]
  let encode (value : ℕ) (prime : ℕ) (_member : prime ∈ law.pool) := value.factorization prime
  refine sum_le_sum_of_injOn encode ?_ ?_ ?_ ?_
  · intro first firstMem second secondMem equality
    refine (reconstruct (included firstMem)).symm.trans (Eq.trans ?_ (reconstruct (included secondMem)))
    refine prod_congr rfl fun prime member => congrArg (prime ^ ·) ?_
    exact congrFun (congrFun equality prime) member
  · intro assignment member
    obtain ⟨value, selectedMem, rfl⟩ := mem_image.mp member
    exact mem_pi.mpr (allowed value selectedMem)
  · intro value _
    exact (prod_attach law.pool (fun prime => atom prime (value.factorization prime))).symm.le
  · intro assignment _ _
    exact prod_nonneg fun prime _ => atom_nonneg (law.primality prime.val prime.property) _

theorem sum_bound (law : Law) (blocked : Finset ℕ) :
    ∑ value ∈ law.samples with ∀ prime ∈ blocked, ¬prime ∣ value, law.mass value ≤
      ∏ prime ∈ law.pool, if prime ∈ blocked then atom prime 0 else 1 := by
  let choices (prime : ℕ) := if prime ∈ blocked then ({0} : Finset ℕ) else range (law.cutoff + 1)
  refine (box_bound (filter_subset _ _) choices ?_).trans ?_
  · intro value member prime _
    obtain ⟨sample, misses⟩ := mem_filter.mp member
    obtain ⟨inRange, nonzero, _⟩ := mem_filter.mp sample
    unfold choices
    split
    · rename_i blockedMem
      exact mem_singleton.mpr (Nat.factorization_eq_zero_of_not_dvd (misses prime blockedMem))
    · exact mem_range.mpr ((Nat.factorization_lt prime nonzero).trans (mem_range.mp inRange))
  · apply Finset.prod_le_prod₀
    · exact fun prime member => sum_nonneg fun power _ => atom_nonneg (law.primality prime member) power
    intro prime member
    unfold choices
    split
    · exact (sum_singleton _ _).le
    · rw [atom_partial (law.primality prime member)]
      have lower : (2 : ℝ) ≤ prime := by exact_mod_cast (law.primality prime member).two_le
      exact sub_le_self _ (div_nonneg (by positivity) (by linarith))

theorem total_le (law : Law) : ∑ value ∈ law.samples, law.mass value ≤ 1 := by
  simpa using law.sum_bound ∅

theorem three_le (law : Law) (member : 3 ∈ law.pool) :
    ∑ value ∈ law.samples with ¬3 ∣ value, law.mass value ≤ 1 / 2 := by
  have bound := law.sum_bound {3}
  simp only [mem_singleton, forall_eq, prod_ite_eq', ite_eq_left member] at bound
  norm_num [atom] at bound ⊢
  exact bound

end Law

structure Profile where
  law : Law
  denominator : ℕ
  conductor : ℕ
  positiveSign : Bool → ℕ → Bool
  proportion : Bool → ℝ
  proportion_nonneg : ∀ side, 0 ≤ proportion side
  proportion_sum : ∑ side, proportion side = 1
  rate : ℝ
  logSize : ℝ
  exponent_nonneg : 0 ≤ rate * logSize

namespace Profile

def missing (profile : Profile) : ℕ :=
  profile.conductor / Nat.gcd profile.conductor profile.denominator

def density (profile : Profile) (value prime : ℕ) : ℝ :=
  if prime ∣ profile.denominator then 1 / (prime : ℝ)
  else if prime ∈ profile.law.pool ∧ ¬prime ∣ value then 1 / ((prime : ℝ) - 1) else 0

def factor (profile : Profile) (value prime : ℕ) : ℝ :=
  profile.density value prime / (1 - profile.density value prime)

def signed (profile : Profile) (side : Bool) (value : ℕ) : ℝ :=
  (-1 : ℝ) ^ profile.missing.primeFactors.card * (if profile.positiveSign side value then 1 else -1)

def coefficient (profile : Profile) (side : Bool) (value : ℕ) : ℝ :=
  if Squarefree profile.missing then
    profile.signed side value * ∏ prime ∈ profile.missing.primeFactors, profile.factor value prime
  else 0

def average (profile : Profile) (function : Bool → ℕ → ℝ) : ℝ :=
  ∑ side, profile.proportion side *
    ∑ value ∈ profile.law.samples, profile.law.mass value * function side value

def expectation (profile : Profile) : ℝ := profile.average profile.coefficient

def positiveMass (profile : Profile) : ℝ :=
  ∑ side, profile.proportion side *
    ∑ value ∈ profile.law.samples with profile.coefficient side value = 1, profile.law.mass value

def attenuation (profile : Profile) : ℝ := Real.exp (-(profile.rate * profile.logSize))

theorem factor_eq (profile : Profile) (value : ℕ) {prime : ℕ} (isPrime : prime.Prime) :
    profile.factor value prime =
      if prime ∣ profile.denominator then 1 / ((prime : ℝ) - 1)
      else if prime ∈ profile.law.pool ∧ ¬prime ∣ value then 1 / ((prime : ℝ) - 2) else 0 := by
  have lower : (2 : ℝ) ≤ prime := by exact_mod_cast isPrime.two_le
  have ratio (base : ℝ) (positive : 0 < base) :
      1 / base / (1 - 1 / base) = 1 / (base - 1) := by
    rw [show 1 - 1 / base = (base - 1) / base by field_simp, div_div_div_cancel_right₀ positive.ne']
  unfold factor density
  split
  · exact ratio prime (by linarith)
  · split
    · rw [ratio _ (by linarith), show (prime : ℝ) - 1 - 1 = prime - 2 by ring]
    · simp

theorem factor_bounds (profile : Profile) (value : ℕ) {prime : ℕ} (isPrime : prime.Prime) :
    0 ≤ profile.factor value prime ∧ profile.factor value prime ≤ 1 := by
  have lower : (2 : ℝ) ≤ prime := by exact_mod_cast isPrime.two_le
  rw [profile.factor_eq value isPrime]
  split
  · exact ⟨div_nonneg zero_le_one (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
  · split
    · by_cases two : prime = 2
      · norm_num [two]
      have larger : (3 : ℝ) ≤ prime := by exact_mod_cast (show 3 ≤ prime by have := isPrime.two_le; omega)
      exact ⟨div_nonneg zero_le_one (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
    · exact ⟨le_rfl, zero_le_one⟩

theorem signed_abs (profile : Profile) (side : Bool) (value : ℕ) : |profile.signed side value| = 1 := by
  unfold signed
  split <;> simp [abs_pow]

theorem coefficient_le_product (profile : Profile) (side : Bool) (value : ℕ) :
    profile.coefficient side value ≤
      ∏ prime ∈ profile.missing.primeFactors, profile.factor value prime := by
  have nonnegative := prod_nonneg (s := profile.missing.primeFactors) (f := profile.factor value)
    fun _ member => (profile.factor_bounds value (Nat.prime_of_mem_primeFactors member)).1
  unfold coefficient
  split
  · exact mul_le_of_le_one_left nonnegative ((le_abs_self _).trans (profile.signed_abs side value).le)
  · exact nonnegative

theorem coefficient_le_one (profile : Profile) (side : Bool) (value : ℕ) :
    profile.coefficient side value ≤ 1 := by
  refine (profile.coefficient_le_product side value).trans (prod_le_one₀ ?_ ?_)
  · exact fun _ member => (profile.factor_bounds value (Nat.prime_of_mem_primeFactors member)).1
  · exact fun _ member => (profile.factor_bounds value (Nat.prime_of_mem_primeFactors member)).2

theorem coefficient_le_factor (profile : Profile) (side : Bool) (value : ℕ) {prime : ℕ}
    (member : prime ∈ profile.missing.primeFactors) :
    profile.coefficient side value ≤ profile.factor value prime := by
  refine (profile.coefficient_le_product side value).trans ?_
  rw [← prod_erase_mul _ _ member]
  refine mul_le_of_le_one_left (profile.factor_bounds value (Nat.prime_of_mem_primeFactors member)).1
    (prod_le_one₀ ?_ ?_)
  · exact fun _ included => (profile.factor_bounds value
      (Nat.prime_of_mem_primeFactors (mem_of_mem_erase included))).1
  · exact fun _ included => (profile.factor_bounds value
      (Nat.prime_of_mem_primeFactors (mem_of_mem_erase included))).2

theorem average_le {profile : Profile} {function : Bool → ℕ → ℝ} {bound : ℝ}
    (perSide : ∀ side, ∑ value ∈ profile.law.samples, profile.law.mass value * function side value ≤ bound) :
    profile.average function ≤ bound := by
  calc
    _ ≤ ∑ side, profile.proportion side * bound :=
      sum_le_sum fun side _ => mul_le_mul_of_nonneg_left (perSide side) (profile.proportion_nonneg side)
    _ = bound := by rw [← sum_mul, profile.proportion_sum, one_mul]

theorem expectation_le (profile : Profile) : profile.expectation ≤ 1 := by
  apply average_le
  intro side
  exact le_trans (sum_le_sum fun value _ => mul_le_of_le_one_right (profile.law.mass_nonneg value)
    (profile.coefficient_le_one side value)) profile.law.total_le

theorem odd_factor_gap (profile : Profile) {prime : ℕ} (member : prime ∈ profile.missing.primeFactors)
    (odd : prime ≠ 2) : profile.expectation ≤ 1 / 2 := by
  have isPrime := Nat.prime_of_mem_primeFactors member
  have minimum : 3 ≤ prime := by have := isPrime.two_le; omega
  apply average_le
  intro side
  by_cases exceptional : prime = 3 ∧ ¬3 ∣ profile.denominator ∧ 3 ∈ profile.law.pool
  · obtain ⟨rfl, notDividing, inPool⟩ := exceptional
    refine le_trans ?_ (profile.law.three_le inPool)
    rw [sum_filter]
    refine sum_le_sum fun value _ => ?_
    by_cases divides : 3 ∣ value
    · have upper := profile.coefficient_le_factor side value member
      rw [profile.factor_eq value isPrime] at upper
      simp [notDividing, divides] at upper
      rw [ite_eq_right (not_not.mpr divides)]
      exact mul_nonpos_of_nonneg_of_nonpos (profile.law.mass_nonneg value) upper
    · rw [ite_eq_left divides]
      exact mul_le_of_le_one_right (profile.law.mass_nonneg value) (profile.coefficient_le_one side value)
  · calc
      _ ≤ ∑ value ∈ profile.law.samples, profile.law.mass value * (1 / 2) := by
        refine sum_le_sum fun value _ => mul_le_mul_of_nonneg_left
          ((profile.coefficient_le_factor side value member).trans ?_) (profile.law.mass_nonneg value)
        rw [profile.factor_eq _ isPrime]
        split
        · have lower : (3 : ℝ) ≤ prime := by exact_mod_cast minimum
          exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
        · rename_i notDividing
          split
          · rename_i active
            have different : prime ≠ 3 := by
              intro equal
              subst prime
              exact exceptional ⟨rfl, notDividing, active.1⟩
            have lower : (4 : ℝ) ≤ prime := by exact_mod_cast (show 4 ≤ prime by omega)
            exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
          · norm_num
      _ ≤ 1 / 2 := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (by norm_num) profile.law.total_le

theorem expectation_nonpos (profile : Profile)
    (negative : ∀ side value, profile.coefficient side value ≤ 0) : profile.expectation ≤ 0 := by
  apply average_le
  exact fun side => sum_nonpos fun value _ =>
    mul_nonpos_of_nonneg_of_nonpos (profile.law.mass_nonneg value) (negative side value)

theorem surviving_factors {profile : Profile} (dominant : 1 / 2 < profile.expectation) :
    Squarefree profile.missing ∧
      ∀ prime ∈ profile.missing.primeFactors, prime = 2 ∧ 2 ∣ profile.denominator := by
  have positive : 0 < profile.expectation := by linarith
  constructor
  · by_contra repeated
    exact positive.not_ge (profile.expectation_nonpos fun side value => by simp [coefficient, repeated])
  intro prime member
  have two : prime = 2 := by
    by_contra odd
    exact dominant.not_ge (profile.odd_factor_gap member odd)
  subst prime
  refine ⟨rfl, ?_⟩
  by_contra notEven
  apply positive.not_ge
  refine profile.expectation_nonpos fun side value => (profile.coefficient_le_factor side value member).trans ?_
  rw [profile.factor_eq _ Nat.prime_two]
  norm_num [notEven]

theorem conductor_restriction {profile : Profile} (dominant : 1 / 2 < profile.expectation) :
    0 < profile.conductor ∧ profile.conductor ∣ 2 * profile.denominator ∧
      (profile.missing = 1 ∨ profile.missing = 2 ∧ 2 ∣ profile.denominator) := by
  obtain ⟨squarefree, factors⟩ := surviving_factors dominant
  have positive : 0 < profile.conductor := Nat.pos_of_ne_zero fun zero =>
    squarefree.ne_zero (by simp [missing, zero])
  have shape : profile.missing = 1 ∨ profile.missing = 2 ∧ 2 ∣ profile.denominator := by
    by_cases member : 2 ∈ profile.missing.primeFactors
    · have singleton : profile.missing.primeFactors = {2} := by
        ext prime
        exact ⟨fun included => mem_singleton.mpr (factors prime included).1,
          fun included => (mem_singleton.mp included).symm ▸ member⟩
      right
      refine ⟨?_, (factors 2 member).2⟩
      rw [← Nat.prod_primeFactors_of_squarefree squarefree, singleton, prod_singleton]
    · have empty : profile.missing.primeFactors = ∅ := by
        exact eq_empty_of_forall_notMem fun prime included => member ((factors prime included).1 ▸ included)
      left
      rw [← Nat.prod_primeFactors_of_squarefree squarefree, empty, prod_empty]
  have divides : profile.missing ∣ 2 := by
    rcases shape with unit | pair
    · rw [unit]
      exact one_dvd _
    · rw [pair.1]
  refine ⟨positive, ?_, shape⟩
  have product := Nat.mul_dvd_mul divides (Nat.gcd_dvd_right profile.conductor profile.denominator)
  rwa [missing, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at product

theorem positive_mass_bounds {profile : Profile} (dominant : 1 / 2 < profile.expectation) :
    profile.expectation ≤ profile.positiveMass ∧ profile.positiveMass ≤ 1 := by
  obtain ⟨squarefree, factors⟩ := surviving_factors dominant
  have exactSign (side : Bool) (value : ℕ) : |profile.coefficient side value| = 1 := by
    have trivialProduct : ∏ prime ∈ profile.missing.primeFactors, profile.factor value prime = 1 := by
      apply prod_eq_one
      intro prime member
      obtain ⟨rfl, evenDenominator⟩ := factors prime member
      rw [profile.factor_eq value Nat.prime_two]
      norm_num [evenDenominator]
    rw [coefficient, ite_eq_left squarefree, trivialProduct, mul_one, profile.signed_abs]
  constructor
  · unfold expectation average positiveMass
    refine sum_le_sum fun side _ => mul_le_mul_of_nonneg_left ?_ (profile.proportion_nonneg side)
    rw [sum_filter]
    refine sum_le_sum fun value _ => ?_
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (exactSign side value) with plus | minus
    · simp [plus]
    · rw [minus, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)]
      exact mul_nonpos_of_nonneg_of_nonpos (profile.law.mass_nonneg value) (by norm_num)
  · calc
      _ ≤ ∑ side, profile.proportion side := by
        refine sum_le_sum fun side _ => mul_le_of_le_one_right (profile.proportion_nonneg side) ?_
        refine le_trans ?_ profile.law.total_le
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun value _ _ => profile.law.mass_nonneg value
      _ = 1 := profile.proportion_sum

end Profile

theorem extract_character {profiles : ℕ → Profile} {normalized : ℕ → ℝ}
    (sparse : Tendsto normalized atTop (𝓝 0))
    (expansion : Tendsto (fun index => normalized index -
      (1 - (profiles index).attenuation * (profiles index).expectation)) atTop (𝓝 0)) :
    Tendsto (fun index => (profiles index).rate * (profiles index).logSize) atTop (𝓝 0) ∧
    Tendsto (fun index => (profiles index).expectation) atTop (𝓝 1) ∧
    Tendsto (fun index => (profiles index).positiveMass) atTop (𝓝 1) ∧
    ∀ᶠ index in atTop, 0 < (profiles index).conductor ∧
      (profiles index).conductor ∣ 2 * (profiles index).denominator ∧
      ((profiles index).missing = 1 ∨
        (profiles index).missing = 2 ∧ 2 ∣ (profiles index).denominator) := by
  have product : Tendsto (fun index => (profiles index).attenuation * (profiles index).expectation)
      atTop (𝓝 1) := by
    have combined := (expansion.sub sparse).add_const 1
    rw [sub_zero, zero_add] at combined
    refine combined.congr' (Eventually.of_forall fun index => ?_)
    dsimp
    ring
  have attenuated : Tendsto (fun index => (profiles index).attenuation) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le product tendsto_const_nhds
    · exact fun index => mul_le_of_le_one_right (Real.exp_pos _).le (profiles index).expectation_le
    · exact fun index => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (profiles index).exponent_nonneg)
  have mean : Tendsto (fun index => (profiles index).expectation) atTop (𝓝 1) := by
    have quotient := product.div attenuated one_ne_zero
    rw [div_one] at quotient
    refine quotient.congr' (Eventually.of_forall fun index => ?_)
    exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'
  have dominant := mean.eventually_const_lt (by norm_num : (1 : ℝ) / 2 < 1)
  refine ⟨?_, mean, ?_, dominant.mono fun _ above => Profile.conductor_restriction above⟩
  · simpa only [Profile.attenuation, Real.log_exp, Real.log_one, neg_neg, neg_zero]
      using (attenuated.log one_ne_zero).neg
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' mean tendsto_const_nhds
      (dominant.mono fun _ above => (Profile.positive_mass_bounds above).1)
      (dominant.mono fun _ above => (Profile.positive_mass_bounds above).2)

theorem effective_rate {profile : Profile} {constant height : ℝ}
    (dominant : 1 / 2 < profile.expectation) (positive : 0 < profile.denominator)
    (bounded : (profile.denominator : ℝ) ≤ Real.exp height) (nonnegative : 0 ≤ constant)
    (effective : constant / (profile.conductor : ℝ) ^ 2 ≤ profile.rate) :
    constant / 4 * Real.exp (-(2 * height)) ≤ profile.rate := by
  obtain ⟨existsCharacter, divides, _⟩ := Profile.conductor_restriction dominant
  have conductorBound : (profile.conductor : ℝ) ≤ 2 * Real.exp height := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left bounded (by norm_num : (0 : ℝ) ≤ 2))
    exact_mod_cast Nat.le_of_dvd (by positivity) divides
  have squareBound : (profile.conductor : ℝ) ^ 2 ≤ 4 * Real.exp (2 * height) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) conductorBound 2).trans_eq ?_
    rw [two_mul height, Real.exp_add]
    ring
  rw [Real.exp_neg, ← div_eq_mul_inv, div_div]
  exact le_trans (div_le_div_of_nonneg_left nonnegative
    (pow_pos (Nat.cast_pos.mpr existsCharacter) 2) squareBound) effective

theorem forced_intersections {active required : Finset ℕ} (included : required ⊆ active)
    (density : ℕ → ℝ) (regular : ∀ prime ∈ active, 1 - density prime ≠ 0) :
    (∑ part ∈ active.powerset with required ⊆ part,
      (-1 : ℝ) ^ part.card * ∏ prime ∈ part, density prime) /
      (∏ prime ∈ active, (1 - density prime)) =
      (-1 : ℝ) ^ required.card * ∏ prime ∈ required, density prime / (1 - density prime) := by
  have summed : (∑ part ∈ active.powerset with required ⊆ part,
      (-1 : ℝ) ^ part.card * ∏ prime ∈ part, density prime) =
      (∏ prime ∈ active \ required, (1 - density prime)) *
      ((-1 : ℝ) ^ required.card * ∏ prime ∈ required, density prime) := by
    simp only [sub_eq_add_neg, prod_one_add, sum_mul, ← prod_neg]
    refine sum_bij' (fun part _ => part \ required) (fun rest _ => rest ∪ required) ?_ ?_ ?_ ?_ ?_
    · intro part member
      exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp member).1) Subset.rfl)
    · intro rest member
      exact mem_filter.mpr ⟨mem_powerset.mpr
        (union_subset ((mem_powerset.mp member).trans sdiff_subset) included), subset_union_right⟩
    · exact fun part member => sdiff_union_of_subset (mem_filter.mp member).2
    · intro rest member
      apply Finset.ext
      intro prime
      have disjoint : prime ∈ rest → prime ∉ required := fun belongs =>
        (mem_sdiff.mp (mem_powerset.mp member belongs)).2
      constructor
      · intro belongs
        obtain ⟨inUnion, outside⟩ := mem_sdiff.mp belongs
        exact (mem_union.mp inUnion).resolve_right outside
      · exact fun belongs => mem_sdiff.mpr ⟨mem_union_left _ belongs, disjoint belongs⟩
    · exact fun part member => (prod_sdiff (mem_filter.mp member).2).symm
  have notZero : (∏ prime ∈ active \ required, (1 - density prime)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun prime member => regular prime (mem_sdiff.mp member).1
  rw [summed, ← prod_sdiff (f := fun prime => 1 - density prime) included,
    mul_div_mul_left _ _ notZero, prod_div_distrib, mul_div_assoc]

end Jacobsthal.Character
