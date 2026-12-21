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
public import JacobsthalBase

@[expose] public section

open Finset Filter
open scoped Topology

namespace Jacobsthal

def forbiddenFiber (points : Finset ℕ) (residue : ℕ → ℕ) (prime : ℕ) : Finset ℕ :=
  points.filter fun point => point % prime = residue prime % prime

theorem forbiddenFiber_card_le {points : Finset ℕ} {width : ℕ} (inside : points ⊆ range width)
    (residue : ℕ → ℕ) (prime : ℕ) :
    (forbiddenFiber points residue prime).card ≤ width / prime + 1 := by
  refine (card_le_card_of_injOn (t := range (width / prime + 1)) (fun point => point / prime)
    ?_ ?_).trans (card_range _).le
  · intro point member
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (inside (mem_filter.mp member).1)).le))
  · intro first firstMem second secondMem quotient
    have same : first % prime = second % prime :=
      (mem_filter.mp firstMem).2.trans (mem_filter.mp secondMem).2.symm
    exact (Nat.mod_add_div first prime).symm.trans
      ((congrArg₂ (· + ·) same (congrArg (prime * ·) quotient)).trans
        (Nat.mod_add_div second prime))

structure EndData where
  candidates : Finset ℕ
  numerator : ℤ
  denominator : ℕ
  low : ℕ
  small : ℕ
  center : ℕ
  large : ℕ
  scale : ℝ
  weight : ℕ → ℝ

namespace EndData

def mismatches (data : EndData) (primes : Finset ℕ) (residue : ℕ → ℕ) : Finset ℕ :=
  primes.filter fun prime => data.low < prime ∧ prime ≤ data.large ∧
    ¬ data.numerator ≡ (data.denominator : ℤ) * residue prime [ZMOD prime]

def smallPrimes (data : EndData) (primes : Finset ℕ) (residue : ℕ → ℕ) : Finset ℕ :=
  (data.mismatches primes residue).filter fun prime => prime ≤ data.small

def middlePrimes (data : EndData) (primes : Finset ℕ) (residue : ℕ → ℕ) : Finset ℕ :=
  (data.mismatches primes residue).filter fun prime => data.small < prime

def largePrimes (data : EndData) (primes : Finset ℕ) : Finset ℕ :=
  primes.filter fun prime => data.large < prime

noncomputable def rho (data : EndData) (primes : Finset ℕ) (residue : ℕ → ℕ) : ℝ :=
  ∑ prime ∈ data.mismatches primes residue with prime ≤ data.center, (1 : ℝ) / prime

noncomputable def totalWeight (data : EndData) (width : ℕ) : ℝ :=
  ∑ point ∈ range width, data.weight point

end EndData

structure EndBounds (primes : Finset ℕ) (residue : ℕ → ℕ) (width : ℕ)
    (constant : ℝ) (data : EndData) : Prop where
  primality : ∀ prime ∈ primes, Nat.Prime prime
  center_pos : 0 < data.center
  large_pos : 0 < data.large
  scale_pos : 0 < data.scale
  inside : data.candidates ⊆ range width
  sifted : ∀ point ∈ data.candidates, ∀ prime ∈ primes, prime ≤ data.low →
    point % prime ≠ residue prime % prime
  factorization : ∀ point ∈ data.candidates, ∃ smooth tail : ℕ,
    ((data.denominator : ℤ) * point - data.numerator).natAbs = smooth * tail ∧
    (∀ divisor : ℕ, divisor.Prime → divisor ∣ smooth → divisor ≤ data.low) ∧
    tail.Prime ∧ data.large < tail
  small_bound : ∀ prime ∈ data.smallPrimes primes residue,
    ((forbiddenFiber data.candidates residue prime).card : ℝ) ≤ constant * data.scale / prime
  nonnegative : ∀ point ∈ range width, 0 ≤ data.weight point
  on_candidates : ∀ point ∈ data.candidates, data.weight point = 2
  total_bound : data.totalWeight width ≤ constant * data.scale
  middle_bound : ∀ prime ∈ data.middlePrimes primes residue,
    ∑ point ∈ forbiddenFiber (range width) residue prime, data.weight point ≤
      (data.totalWeight width + data.scale) / prime

namespace EndBounds

variable {primes : Finset ℕ} {residue : ℕ → ℕ} {width : ℕ} {constant : ℝ} {data : EndData}

theorem covered_subset (bounds : EndBounds primes residue width constant data)
    (cover : Covers primes residue width) :
    data.candidates ⊆ (data.mismatches primes residue).biUnion
      (forbiddenFiber data.candidates residue) ∪
      (data.largePrimes primes).biUnion (forbiddenFiber data.candidates residue) := by
  intro point member
  obtain ⟨prime, listed, hits⟩ := cover point (mem_range.mp (bounds.inside member))
  have fiber : point ∈ forbiddenFiber data.candidates residue prime := mem_filter.mpr ⟨member, hits⟩
  by_cases high : data.large < prime
  · exact mem_union_right _ (mem_biUnion.mpr ⟨prime, mem_filter.mpr ⟨listed, high⟩, fiber⟩)
  have above : data.low < prime := lt_of_not_ge fun low =>
    bounds.sifted point member prime listed low hits
  refine mem_union_left _ (mem_biUnion.mpr ⟨prime, mem_filter.mpr
    ⟨listed, above, le_of_not_gt high, ?_⟩, fiber⟩)
  intro aligned
  have lifted := Int.natCast_modEq_iff.mpr (show point ≡ residue prime [MOD prime] from hits)
  have divides := Int.natCast_dvd.mp (aligned.trans
    (lifted.symm.mul_left (data.denominator : ℤ))).dvd
  obtain ⟨smooth, tail, product, factors, tailPrime, tailLarge⟩ := bounds.factorization point member
  rw [product] at divides
  have isPrime := bounds.primality prime listed
  rcases isPrime.dvd_mul.mp divides with smallFactor | tailFactor
  · exact above.not_ge (factors prime isPrime smallFactor)
  · exact high ((Nat.prime_dvd_prime_iff_eq isPrime tailPrime).mp tailFactor ▸ tailLarge)

theorem mismatch_bound (bounds : EndBounds primes residue width constant data)
    {prime : ℕ} (member : prime ∈ data.mismatches primes residue) :
    ((forbiddenFiber data.candidates residue prime).card : ℝ) ≤
      (constant + 1) * data.scale / prime := by
  have scale := bounds.scale_pos
  by_cases small : prime ≤ data.small
  · refine (bounds.small_bound prime (mem_filter.mpr ⟨member, small⟩)).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have middle := bounds.middle_bound prime (mem_filter.mpr ⟨member, lt_of_not_ge small⟩)
  calc
    _ = ∑ _point ∈ forbiddenFiber data.candidates residue prime, (1 : ℝ) := by simp
    _ ≤ ∑ point ∈ forbiddenFiber data.candidates residue prime, data.weight point := by
      refine sum_le_sum fun point belongs => ?_
      rw [bounds.on_candidates point (mem_filter.mp belongs).1]
      norm_num
    _ ≤ ∑ point ∈ forbiddenFiber (range width) residue prime, data.weight point := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ bounds.inside)
      exact fun point belongs _ => bounds.nonnegative point (mem_filter.mp belongs).1
    _ ≤ _ := middle.trans (div_le_div_of_nonneg_right
      (by linarith [bounds.total_bound]) (Nat.cast_nonneg _))

theorem reciprocal_bound (bounds : EndBounds primes residue width constant data) :
    ∑ prime ∈ data.mismatches primes residue, (1 : ℝ) / prime ≤
      data.rho primes residue + (primes.card : ℝ) / data.center := by
  rw [← sum_filter_add_sum_filter_not _ (fun prime => prime ≤ data.center)]
  apply add_le_add le_rfl
  let beyond := (data.mismatches primes residue).filter fun prime => ¬ prime ≤ data.center
  have included : beyond ⊆ primes := fun _ member => (mem_filter.mp (mem_filter.mp member).1).1
  have positive : (0 : ℝ) < data.center := by exact_mod_cast bounds.center_pos
  calc
    _ ≤ ∑ _prime ∈ beyond, (1 : ℝ) / data.center := by
      refine sum_le_sum fun prime member => div_le_div_of_nonneg_left zero_le_one positive ?_
      exact_mod_cast (lt_of_not_ge (mem_filter.mp member).2).le
    _ = (beyond.card : ℝ) / data.center := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast card_le_card included) positive.le

theorem mismatch_union_bound (bounds : EndBounds primes residue width constant data)
    (constant_nonneg : 0 ≤ constant) :
    (((data.mismatches primes residue).biUnion (forbiddenFiber data.candidates residue)).card : ℝ) ≤
      (constant + 1) * data.scale * (data.rho primes residue + (primes.card : ℝ) / data.center) := by
  calc
    _ ≤ ∑ prime ∈ data.mismatches primes residue,
          ((forbiddenFiber data.candidates residue prime).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ prime ∈ data.mismatches primes residue, (constant + 1) * data.scale / prime :=
      sum_le_sum fun _ member => bounds.mismatch_bound member
    _ = (constant + 1) * data.scale * ∑ prime ∈ data.mismatches primes residue, (1 : ℝ) / prime := by
      simp only [mul_sum, ← mul_div_assoc, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left bounds.reciprocal_bound
      (mul_nonneg (by linarith) bounds.scale_pos.le)

theorem large_union_bound (bounds : EndBounds primes residue width constant data) :
    (((data.largePrimes primes).biUnion (forbiddenFiber data.candidates residue)).card : ℝ) ≤
      (primes.card : ℝ) * ((width : ℝ) / data.large + 1) := by
  have included : data.largePrimes primes ⊆ primes := filter_subset _ _
  have count : ((data.largePrimes primes).biUnion (forbiddenFiber data.candidates residue)).card ≤
      primes.card * (width / data.large + 1) := by
    calc
      _ ≤ ∑ prime ∈ data.largePrimes primes, (forbiddenFiber data.candidates residue prime).card :=
        card_biUnion_le
      _ ≤ ∑ _prime ∈ data.largePrimes primes, (width / data.large + 1) := by
        refine sum_le_sum fun prime member => (forbiddenFiber_card_le bounds.inside residue prime).trans ?_
        exact Nat.add_le_add_right (Nat.div_le_div_left (mem_filter.mp member).2.le bounds.large_pos) _
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card included)
  calc
    _ ≤ (primes.card : ℝ) * (↑(width / data.large) + 1) := by exact_mod_cast count
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left Nat.cast_div_le _) (Nat.cast_nonneg _)

theorem normalized_bound (bounds : EndBounds primes residue width constant data)
    (constant_nonneg : 0 ≤ constant) (cover : Covers primes residue width) :
    (data.candidates.card : ℝ) / data.scale ≤
      (constant + 1) * (data.rho primes residue + (primes.card : ℝ) / data.center) +
      (primes.card : ℝ) * ((width : ℝ) / data.large + 1) / data.scale := by
  have raw := (card_le_card (bounds.covered_subset cover)).trans (card_union_le _ _)
  have both := add_le_add (bounds.mismatch_union_bound constant_nonneg) bounds.large_union_bound
  apply (div_le_iff₀ bounds.scale_pos).mpr
  rw [add_mul, div_mul_cancel₀ _ bounds.scale_pos.ne', mul_right_comm (constant + 1)]
  exact le_trans (by exact_mod_cast raw) both

end EndBounds

def EndEstimates (primes : ℕ → Finset ℕ) (residue : ℕ → ℕ → ℕ) (width : ℕ → ℕ) : Prop :=
  ∃ (constant : ℝ) (data : ℕ → EndData), 0 ≤ constant ∧
    (∀ᶠ index in atTop, EndBounds (primes index) (residue index) (width index) constant (data index)) ∧
    Tendsto (fun index => ((data index).candidates.card : ℝ) / (data index).scale) atTop (𝓝 1) ∧
    Tendsto (fun index => (data index).rho (primes index) (residue index)) atTop (𝓝 0) ∧
    Tendsto (fun index => ((primes index).card : ℝ) / (data index).center) atTop (𝓝 0) ∧
    Tendsto (fun index => ((primes index).card : ℝ) *
      ((width index : ℝ) / (data index).large + 1) / (data index).scale) atTop (𝓝 0)

theorem no_cover_of_end_estimates {primes : ℕ → Finset ℕ} {residue : ℕ → ℕ → ℕ}
    {width : ℕ → ℕ} (estimates : EndEstimates primes residue width)
    (cover : ∀ index, Covers (primes index) (residue index) (width index)) : False := by
  obtain ⟨constant, data, nonnegative, valid, mass, rho, ratio, large⟩ := estimates
  have vanishes := ((rho.add ratio).const_mul (constant + 1)).add large
  have impossible := le_of_tendsto_of_tendsto mass vanishes
    (valid.mono fun index bounds => bounds.normalized_bound nonnegative (cover index))
  norm_num at impossible

end Jacobsthal
