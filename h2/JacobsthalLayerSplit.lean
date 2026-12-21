-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalAnalytic

@[expose] public section

open Real Finset
open scoped Classical

noncomputable section

namespace Jacobsthal.EndData

structure LayerParams (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (law : Character.Law) : Prop where
  geometry : data.Geometry width
  reduced : Nat.Coprime data.denominator data.numerator.natAbs
  large : 1 ≤ (width : ℝ)
  cutoff : law.cutoff = ⌊exp ((log width) ^ (0.2 : ℝ))⌋₊
  pool : ∀ prime : ℕ, prime ∈ law.pool ↔ prime.Prime ∧ prime ≤ data.low ∧
    ¬ prime ∣ data.denominator ∧
    ¬ data.numerator ≡ (data.denominator : ℤ) * residue prime [ZMOD prime]
  high : 16 ≤ log width

def block (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (side : Bool) (value : ℕ) : Finset ℕ :=
  (range width).filter fun point =>
    (∀ prime : ℕ, prime.Prime → prime ≤ data.low → point % prime ≠ residue prime % prime) ∧
    decide (0 < data.signedValue point) = side ∧ ∃ tail, data.splitAt width point value tail

variable {data : EndData} {width : ℕ} {residue : ℕ → ℕ} {law : Character.Law}
    {point smooth tail : ℕ}

private theorem smooth_nonzero (split : data.splitAt width point smooth tail) : smooth ≠ 0 := by
  intro zero
  obtain ⟨prime, above, primality⟩ := Nat.exists_infinite_primes (data.low + 1)
  have small := split.2.2.1 prime primality (by rw [zero]; exact dvd_zero _)
  omega

theorem LayerParams.smooth_mem (params : data.LayerParams width residue law)
    (sifted : ∀ prime : ℕ, prime.Prime → prime ≤ data.low → point % prime ≠ residue prime % prime)
    (split : data.splitAt width point smooth tail) : smooth ∈ law.samples := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), smooth_nonzero split, ?_⟩
  · rw [params.cutoff, Nat.le_floor_iff (exp_pos _).le]
    exact split.2.1
  intro prime member
  obtain ⟨primality, divides, _⟩ := Nat.mem_primeFactors.mp member
  have small := split.2.2.1 prime primality divides
  have factor : prime ∣ (data.signedValue point).natAbs := by
    rw [split.1]
    exact dvd_mul_of_dvd_left divides _
  have aligned : data.numerator ≡ (data.denominator : ℤ) * point [ZMOD prime] :=
    Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr factor)
  have free : ¬ prime ∣ data.denominator := by
    intro bad
    have zero : (data.denominator : ℤ) * point ≡ 0 [ZMOD prime] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr bad) _)
    have both := Nat.dvd_gcd bad (Int.natCast_dvd.mp (Int.modEq_zero_iff_dvd.mp (aligned.trans zero)))
    rw [params.reduced.gcd_eq_one] at both
    exact primality.not_dvd_one both
  refine (params.pool prime).mpr ⟨primality, small, free, ?_⟩
  intro impossible
  have same := aligned.symm.trans impossible
  rw [← Int.natCast_mul, ← Int.natCast_mul] at same
  exact sifted prime primality small (Nat.ModEq.cancel_left_of_coprime
    (primality.coprime_iff_not_dvd.mpr free) (Int.natCast_modEq_iff.mp same))

theorem LayerParams.smooth_unique (params : data.LayerParams width residue law)
    {other rest : ℕ} (first : data.splitAt width point smooth tail)
    (second : data.splitAt width point other rest) : smooth = other := by
  have high := params.high
  have bound : log width ^ (0.2 : ℝ) ≤ 90 / 100 * log width := by
    calc
      _ ≤ √(log width) := by
        rw [sqrt_eq_rpow]
        exact rpow_le_rpow_of_exponent_le (by linarith only [high]) (by norm_num)
      _ ≤ _ := by
        rw [sqrt_le_iff]
        exact ⟨by linarith only [high], by nlinarith only [high, sq_nonneg (log width - 16)]⟩
  have small : other < tail := Nat.cast_lt (α := ℝ) |>.mp
    ((second.2.1.trans (exp_le_exp.mpr bound)).trans_lt first.2.2.2.2)
  have equal := first.1.symm.trans second.1
  have divides : tail ∣ other * rest := equal ▸ dvd_mul_left tail smooth
  have tails : tail = rest := (Nat.prime_dvd_prime_iff_eq first.2.2.2.1 second.2.2.2.1).mp
    ((first.2.2.2.1.dvd_mul.mp divides).resolve_left
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (smooth_nonzero second)) small))
  rw [← tails] at equal
  exact mul_right_cancel₀ first.2.2.2.1.ne_zero equal

theorem LayerParams.layer_card (params : data.LayerParams width residue law)
    (select : Bool → ℕ → Prop) :
    (data.layer width residue select).card = ∑ side : Bool, ∑ value ∈ law.samples,
      if select side value then (data.block width residue side value).card else 0 := by
  let keys := ((univ : Finset Bool) ×ˢ law.samples).filter fun key => select key.1 key.2
  let pieces := fun key : Bool × ℕ => data.block width residue key.1 key.2
  have partition : data.layer width residue select = keys.biUnion pieces := by
    ext point
    constructor
    · intro member
      obtain ⟨inside, sifted, value, last, split, chosen⟩ := mem_filter.mp member
      refine mem_biUnion.mpr ⟨(decide (0 < data.signedValue point), value), ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, params.smooth_mem sifted split⟩, chosen⟩
      · exact mem_filter.mpr ⟨inside, sifted, rfl, last, split⟩
    · intro member
      obtain ⟨key, listed, present⟩ := mem_biUnion.mp member
      obtain ⟨inside, sifted, side, last, split⟩ := mem_filter.mp present
      refine mem_filter.mpr ⟨inside, sifted, key.2, last, split, ?_⟩
      rw [side]
      exact (mem_filter.mp listed).2
  have separate : (keys : Set (Bool × ℕ)).PairwiseDisjoint pieces := by
    intro left _ right _ different
    refine disjoint_left.mpr ?_
    intro point first second
    obtain ⟨_, _, leftSign, _, leftSplit⟩ := mem_filter.mp first
    obtain ⟨_, _, rightSign, _, rightSplit⟩ := mem_filter.mp second
    exact different (Prod.ext (leftSign.symm.trans rightSign) (params.smooth_unique leftSplit rightSplit))
  rw [partition, card_biUnion separate]
  simp only [keys, pieces, sum_filter, sum_product]

end Jacobsthal.EndData
