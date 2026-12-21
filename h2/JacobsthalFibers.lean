-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSieve

@[expose] public section

open Finset Filter Real

namespace Jacobsthal

def fiberProjection (points : Finset ℕ) (residue : ℕ → ℕ) (prime : ℕ) : Finset ℕ :=
  (forbiddenFiber points residue prime).image fun point => point / prime

theorem fiberProjection_card (points : Finset ℕ) (residue : ℕ → ℕ) (prime : ℕ) :
    (fiberProjection points residue prime).card = (forbiddenFiber points residue prime).card := by
  apply card_image_of_injOn
  intro left leftMem right rightMem same
  have equal : left % prime = right % prime :=
    (mem_filter.mp leftMem).2.trans (mem_filter.mp rightMem).2.symm
  exact (Nat.mod_add_div left prime).symm.trans
    ((congrArg₂ (· + ·) equal (congrArg (prime * ·) same)).trans (Nat.mod_add_div right prime))

theorem fiberProjection_omits {points : Finset ℕ} (residue : ℕ → ℕ) {prime small : ℕ}
    (coprime : Nat.Coprime prime small) (positive : 0 < small) (omitted : Omits points small) :
    Omits (fiberProjection points residue prime) small := by
  obtain ⟨label, avoids⟩ := omitted
  let base := residue prime % prime
  obtain ⟨missing, _, solves⟩ := Nat.exists_mul_mod_eq_of_coprime
    (offset base small + label) coprime positive.ne'
  have zero : small ∣ base + offset base small := (offset_spec positive).mp rfl
  have target : base + (offset base small + label) ≡ label [MOD small] := by
    rw [← add_assoc]
    simpa only [zero_add] using zero.modEq_zero_nat.add_right label
  refine ⟨missing, ?_⟩
  intro quotient present same
  obtain ⟨point, member, rfl⟩ := mem_image.mp present
  obtain ⟨inside, chosen⟩ := mem_filter.mp member
  have splitPoint : base + prime * (point / prime) = point := by
    unfold base
    rw [← chosen, Nat.mod_add_div]
  have equal : point / prime ≡ missing [MOD small] := same
  have solution : prime * missing ≡ offset base small + label [MOD small] := solves
  have congruent := (Nat.ModEq.add_left base ((equal.mul_left prime).trans solution)).trans target
  rw [splitPoint] at congruent
  exact avoids point inside congruent

theorem fiber_sieve_compressed {points : Finset ℕ} {width prime : ℕ} (residue : ℕ → ℕ)
    (inside : points ⊆ range width)
    (sifted : ∀ small : ℕ, small.Prime → (small : ℝ) < √(width : ℝ) → Omits points small)
    (isPrime : prime.Prime) (large : 16000 ≤ width / prime + 1) :
    ((forbiddenFiber points residue prime).card : ℝ) * log (width / prime + 1 : ℕ) ≤
      4 * (width / prime + 1 : ℕ) := by
  have widthPos : 0 < width := by
    by_contra! zero
    simp [Nat.eq_zero_of_le_zero zero] at large
  have smaller : width / prime + 1 ≤ width := Nat.div_lt_self widthPos isPrime.one_lt
  rw [← fiberProjection_card]
  refine sieve_one_exception large ?_ isPrime ?_
  · intro quotient member
    obtain ⟨point, present, rfl⟩ := mem_image.mp member
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (inside (mem_filter.mp present).1)).le))
  · intro small smallPrime below different
    exact fiberProjection_omits residue ((Nat.coprime_primes isPrime smallPrime).mpr different.symm)
      smallPrime.pos (sifted small smallPrime
        (below.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast smaller))))

theorem sieve_width {width : ℕ} (high : 200000 ≤ log width) : 16000 ≤ width := by
  have large := (log_pos_iff (Nat.cast_nonneg width)).mp (by linarith only [high])
  have bound := log_le_sub_one_of_pos (zero_lt_one.trans large)
  exact_mod_cast (show (16000 : ℝ) ≤ width by linarith only [bound, high])

theorem fiber_sieve_at {width : ℕ} (high : 200000 ≤ log width) :
    ∀ (points : Finset ℕ) (residue : ℕ → ℕ) (prime : ℕ), points ⊆ range width →
      (∀ small : ℕ, small.Prime → (small : ℝ) < √(width : ℝ) → Omits points small) →
      prime.Prime → (prime : ℝ) ≤ Real.exp (60 / 100 * Real.log width) →
      ((forbiddenFiber points residue prime).card : ℝ) * Real.log width ≤ 30 * width / prime := by
  have positive : 1 ≤ width := (show 1 ≤ 16000 by norm_num).trans (sieve_width high)
  have enough : 16000 ≤ exp (40 / 100 * log width) := by
    linarith only [high, add_one_le_exp (40 / 100 * log width)]
  intro points residue prime inside sifted isPrime cap
  have widthPos : 0 < (width : ℝ) := by exact_mod_cast (show 0 < width from positive)
  have primePos : 0 < (prime : ℝ) := by exact_mod_cast isPrime.pos
  have lower : exp (40 / 100 * log width) ≤ (width : ℝ) / prime := by
    rw [show (40 : ℝ) / 100 * log width = log width - 60 / 100 * log width by ring,
      exp_sub, exp_log widthPos]
    exact div_le_div_of_nonneg_left widthPos.le primePos cap
  have rounded : (width : ℝ) / prime < ((width / prime + 1 : ℕ) : ℝ) := by
    apply (div_lt_iff₀ primePos).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul isPrime.pos).mp (Nat.lt_succ_self (width / prime))
  have upper : ((width / prime + 1 : ℕ) : ℝ) ≤ (width : ℝ) / prime + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add Nat.cast_div_le le_rfl
  have big : (16000 : ℝ) ≤ (width : ℝ) / prime := enough.trans lower
  have large : 16000 ≤ width / prime + 1 := by exact_mod_cast big.trans rounded.le
  have logarithm := Real.log_le_log (exp_pos _) (lower.trans rounded.le)
  rw [Real.log_exp] at logarithm
  have raw := fiber_sieve_compressed residue inside sifted isPrime large
  have scaled := mul_le_mul_of_nonneg_left logarithm
    (Nat.cast_nonneg (α := ℝ) (forbiddenFiber points residue prime).card)
  rw [mul_div_assoc]
  linarith only [big, upper, raw, scaled]

theorem fiber_sieve : ∀ᶠ width : ℕ in atTop,
    ∀ (points : Finset ℕ) (residue : ℕ → ℕ) (prime : ℕ), points ⊆ range width →
      (∀ small : ℕ, small.Prime → (small : ℝ) < √(width : ℝ) → Omits points small) →
      prime.Prime → (prime : ℝ) ≤ Real.exp (60 / 100 * Real.log width) →
      ((forbiddenFiber points residue prime).card : ℝ) * Real.log width ≤ 30 * width / prime := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    200000] with width high
  exact fiber_sieve_at high

end Jacobsthal
