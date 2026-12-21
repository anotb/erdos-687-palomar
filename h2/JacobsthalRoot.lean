-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalFibers
public import JacobsthalSavings
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

open Finset Filter Real
open scoped Classical Topology

noncomputable section

namespace Jacobsthal

def rootSet (width : ℕ) (residue : ℕ → ℕ) : Finset ℕ :=
  (range width).filter fun point => ∀ prime : ℕ, prime.Prime → (prime : ℝ) < √(width : ℝ) →
    point % prime ≠ residue prime % prime

theorem rootSet_omits (width : ℕ) (residue : ℕ → ℕ) (prime : ℕ) (isPrime : prime.Prime)
    (below : (prime : ℝ) < √(width : ℝ)) : Omits (rootSet width residue) prime :=
  ⟨residue prime, fun _ member => (mem_filter.mp member).2 prime isPrime below⟩

theorem prime_log_block {primes : Finset ℕ} {start : ℝ}
    (bounds : ∀ prime ∈ primes, Nat.Prime prime ∧ exp start ≤ prime ∧
      (prime : ℝ) ≤ exp (start + 1)) :
    ∑ prime ∈ primes, log prime / prime ≤ log 4 * exp 1 := by
  have theta : ∑ prime ∈ primes, log prime ≤ Chebyshev.theta (exp (start + 1)) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro prime member
      obtain ⟨isPrime, _, upper⟩ := bounds prime member
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨isPrime.pos, Nat.le_floor upper⟩, isPrime⟩
    · intro prime member _
      exact log_nonneg (by exact_mod_cast (mem_filter.mp member).2.one_lt.le)
  calc
    _ ≤ ∑ prime ∈ primes, log prime / exp start := by
      apply sum_le_sum
      intro prime member
      obtain ⟨isPrime, lower, _⟩ := bounds prime member
      exact div_le_div_of_nonneg_left (log_nonneg (by exact_mod_cast isPrime.one_lt.le))
        (exp_pos _) lower
    _ = (∑ prime ∈ primes, log prime) / exp start := (sum_div ..).symm
    _ ≤ log 4 * exp (start + 1) / exp start := div_le_div_of_nonneg_right
      (theta.trans (Chebyshev.theta_le_log4_mul_x (exp_pos _).le)) (exp_pos _).le
    _ = _ := by rw [exp_add, div_eq_iff (exp_pos start).ne']; ring

theorem prime_log_blocks (start : ℝ) (steps : ℕ) {primes : Finset ℕ}
    (bounds : ∀ prime ∈ primes, Nat.Prime prime ∧ exp start ≤ prime ∧
      (prime : ℝ) ≤ exp (start + steps)) :
    ∑ prime ∈ primes, log prime / prime ≤ ((steps : ℝ) + 1) * (log 4 * exp 1) := by
  induction steps generalizing primes with
  | zero =>
    rw [Nat.cast_zero, zero_add, one_mul]
    apply prime_log_block (start := start)
    intro prime member
    obtain ⟨isPrime, lower, upper⟩ := bounds prime member
    exact ⟨isPrime, lower, upper.trans (exp_le_exp.mpr (by simp))⟩
  | succ steps previous =>
    let first := fun prime : ℕ => (prime : ℝ) ≤ exp (start + steps)
    have earlier := previous (primes := primes.filter first) (by
      intro prime member
      obtain ⟨original, low⟩ := mem_filter.mp member
      exact ⟨(bounds prime original).1, (bounds prime original).2.1, low⟩)
    have last := prime_log_block (start := start + steps)
        (primes := primes.filter fun prime => ¬first prime) (by
      intro prime member
      obtain ⟨original, high⟩ := mem_filter.mp member
      obtain ⟨isPrime, _, upper⟩ := bounds prime original
      exact ⟨isPrime, (lt_of_not_ge high).le, by simpa [add_assoc] using upper⟩)
    rw [← sum_filter_add_sum_filter_not primes first, Nat.cast_succ]
    exact (add_le_add earlier last).trans_eq (by ring)

theorem prime_log_band {primes : Finset ℕ} {start length : ℝ} (positive : 0 ≤ length)
    (bounds : ∀ prime ∈ primes, Nat.Prime prime ∧ exp start ≤ prime ∧
      (prime : ℝ) ≤ exp (start + length)) :
    ∑ prime ∈ primes, log prime / prime ≤ (length + 2) * (log 4 * exp 1) := by
  refine (prime_log_blocks start ⌈length⌉₊ (primes := primes) ?_).trans ?_
  · intro prime member
    obtain ⟨isPrime, lower, upper⟩ := bounds prime member
    exact ⟨isPrime, lower, upper.trans (exp_le_exp.mpr (add_le_add le_rfl (Nat.le_ceil _)))⟩
  · apply mul_le_mul_of_nonneg_right _ (mul_nonneg (log_nonneg (by norm_num)) (exp_pos _).le)
    linarith [Nat.ceil_lt_add_one positive]

theorem root_bound_at {width : ℕ} (high : 200000 ≤ log width) :
    ∀ (primes : Finset ℕ) (residue : ℕ → ℕ)
    (length : ℝ), (∀ prime ∈ primes, Nat.Prime prime) → Covers primes residue width →
    0 ≤ length → log width / 2 + length ≤ 60 / 100 * log width →
    ((rootSet width residue).card : ℝ) * log width ^ 2 / width ≤
      60 * ((length + 2) * (log 4 * exp 1)) +
        2 * ((primes.card : ℝ) / ⌈exp (log width / 2 + length)⌉₊ * log width ^ 2) := by
  have sieve := fiber_sieve_at high
  have logPos : 0 < log width := by linarith only [high]
  have positive : 1 ≤ width := (show 1 ≤ 16000 by norm_num).trans (sieve_width high)
  intro primes residue length primality cover lengthPos cap
  let points := rootSet width residue
  let fiber := forbiddenFiber points residue
  let cutoff := exp (log width / 2 + length)
  let center := ⌈cutoff⌉₊
  let band := primes.filter fun prime : ℕ => √(width : ℝ) ≤ prime ∧ (prime : ℝ) ≤ cutoff
  let tail := primes.filter fun prime : ℕ => cutoff < prime
  have widthPos : (0 : ℝ) < width := by exact_mod_cast (show 0 < width from positive)
  have centerPos : (0 : ℝ) < center := (exp_pos _).trans_le (Nat.le_ceil cutoff)
  have centerLe : (center : ℝ) ≤ width := by
    apply Nat.cast_le.mpr
    exact Nat.ceil_le.mpr ((exp_le_exp.mpr (show log width / 2 + length ≤ log width by
      linarith)).trans_eq (exp_log widthPos))
  have inside : points ⊆ range width := filter_subset _ _
  have included : points ⊆ band.biUnion fiber ∪ tail.biUnion fiber := by
    intro point member
    obtain ⟨prime, listed, hits⟩ := cover point (mem_range.mp (inside member))
    have present : point ∈ fiber prime := mem_filter.mpr ⟨member, hits⟩
    by_cases above : cutoff < prime
    · exact mem_union_right _ (mem_biUnion.mpr ⟨prime, mem_filter.mpr ⟨listed, above⟩, present⟩)
    have high : √(width : ℝ) ≤ prime := le_of_not_gt fun small =>
      (mem_filter.mp member).2 prime (primality prime listed) small hits
    exact mem_union_left _ (mem_biUnion.mpr
      ⟨prime, mem_filter.mpr ⟨listed, high, le_of_not_gt above⟩, present⟩)
  have bandLogs (prime : ℕ) (member : prime ∈ band) : log width / 2 ≤ log prime := by
    rw [← Real.log_sqrt widthPos.le]
    exact Real.log_le_log (Real.sqrt_pos.2 widthPos) (mem_filter.mp member).2.1
  have logSum : ∑ prime ∈ band, log prime / prime ≤ (length + 2) * (log 4 * exp 1) := by
    apply prime_log_band (start := log width / 2) lengthPos
    intro prime member
    obtain ⟨listed, _, upper⟩ := mem_filter.mp member
    have isPrime := primality prime listed
    exact ⟨isPrime, (exp_le_exp.mpr (bandLogs prime member)).trans_eq
      (exp_log (Nat.cast_pos.mpr isPrime.pos)), upper⟩
  have bandBound : (∑ prime ∈ band, ((fiber prime).card : ℝ)) * log width ^ 2 / width ≤
      60 * ((length + 2) * (log 4 * exp 1)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left logSum (by norm_num : (0 : ℝ) ≤ 60))
    rw [sum_mul, sum_div, mul_sum]
    apply sum_le_sum
    intro prime member
    obtain ⟨listed, _, upper⟩ := mem_filter.mp member
    have isPrime := primality prime listed
    have raw := sieve points residue prime inside (rootSet_omits width residue) isPrime
      (upper.trans (exp_le_exp.mpr cap))
    have primePos : 0 < (prime : ℝ) := Nat.cast_pos.mpr isPrime.pos
    calc
      _ = ((fiber prime).card * log width : ℝ) * log width / width := by ring
      _ ≤ (30 * width / prime) * (2 * log prime) / width :=
        div_le_div_of_nonneg_right (mul_le_mul raw (by linarith [bandLogs prime member])
          logPos.le (by positivity)) widthPos.le
      _ = _ := by field_simp; ring
  have tailBound : (∑ prime ∈ tail, ((fiber prime).card : ℝ)) * log width ^ 2 / width ≤
      2 * ((primes.card : ℝ) / center * log width ^ 2) := by
    have count : ∑ prime ∈ tail, ((fiber prime).card : ℝ) ≤
        (primes.card : ℝ) * (2 * width / center) := by
      calc
        _ ≤ ∑ _prime ∈ tail, 2 * (width : ℝ) / center := by
          apply sum_le_sum
          intro prime member
          have high : center ≤ prime := Nat.ceil_le.mpr (mem_filter.mp member).2.le
          have raw : ((fiber prime).card : ℝ) ≤ ((width / prime + 1 : ℕ) : ℝ) := by
            exact_mod_cast forbiddenFiber_card_le inside residue prime
          rw [Nat.cast_add, Nat.cast_one] at raw
          have divides : ((width / prime : ℕ) : ℝ) ≤ (width : ℝ) / center :=
            (Nat.cast_div_le.trans (div_le_div_of_nonneg_left widthPos.le centerPos
              (by exact_mod_cast high)))
          rw [mul_div_assoc]
          linarith [(one_le_div centerPos).mpr centerLe]
        _ = (tail.card : ℝ) * (2 * width / center) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          (card_le_card (show tail ⊆ primes from filter_subset _ _))) (by positivity)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right count (sq_nonneg _))
      widthPos.le).trans_eq (by field_simp)
  have total : (points.card : ℝ) ≤ (∑ prime ∈ band, ((fiber prime).card : ℝ)) +
      ∑ prime ∈ tail, ((fiber prime).card : ℝ) := by
    exact_mod_cast ((card_le_card included).trans (card_union_le _ _)).trans
      (Nat.add_le_add card_biUnion_le card_biUnion_le)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right total (sq_nonneg _))
    widthPos.le).trans ?_
  rw [add_mul, add_div]
  exact add_le_add bandBound tailBound

theorem root_bound : ∀ᶠ width : ℕ in atTop, ∀ (primes : Finset ℕ) (residue : ℕ → ℕ)
    (length : ℝ), (∀ prime ∈ primes, Nat.Prime prime) → Covers primes residue width →
    0 ≤ length → log width / 2 + length ≤ 60 / 100 * log width →
    ((rootSet width residue).card : ℝ) * log width ^ 2 / width ≤
      60 * ((length + 2) * (log 4 * exp 1)) +
        2 * ((primes.card : ℝ) / ⌈exp (log width / 2 + length)⌉₊ * log width ^ 2) := by
  filter_upwards [log_budget_limit.eventually_ge_atTop 200000] with width high
  exact root_bound_at high

theorem Obstruction.root_limit (seq : Obstruction) :
    Tendsto (fun index => ((rootSet (seq.width index) (seq.residue index)).card : ℝ) *
      log (seq.width index) ^ 2 / (seq.width index) / log (log (seq.width index)) ^ 2)
      atTop (𝓝 0) := by
  let scale := fun index => log (log (seq.width index)) ^ 2
  let center := fun index => ⌈exp (seq.centerExponent index)⌉₊
  have logs := loglog_budget_limit.comp seq.width_limit
  have diverges : Tendsto scale atTop atTop := by
    simpa only [scale, sq, Function.comp_def] using logs.atTop_mul_atTop₀ logs
  have enough : ∀ᶠ index in atTop, exp (seq.centerExponent index) / 2 ≤ (center index : ℝ) := by
    exact Eventually.of_forall fun index => (half_le_self (exp_pos _).le).trans (Nat.le_ceil _)
  have tail := (seq.center_saving enough 2).div_atTop diverges
  have trim : Tendsto (fun index => (2 : ℝ) / scale index) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop diverges
  have small := (((speed_limit.add trim).mul_const (log 4 * exp 1)).const_mul 60).add
    (tail.const_mul 2)
  simp only [add_zero, zero_mul, mul_zero] at small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [seq.width_limit.eventually root_bound,
    seq.log_width_limit.eventually_gt_atTop 0, diverges.eventually_gt_atTop 0,
    (loglog_square_small.comp seq.width_limit).eventually_le_const
      (show (0 : ℝ) < 1 / 10 by norm_num)] with index bound positive large tiny
  have speedLe : speed index ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < index + 1)).mpr (by simp)
  have ratio : scale index ≤ 1 / 10 * log (seq.width index) := (div_le_iff₀ positive).mp tiny
  have cap : log (seq.width index) / 2 + speed index * scale index ≤
      60 / 100 * log (seq.width index) := by
    linarith [mul_le_of_le_one_left large.le speedLe]
  have raw := bound (seq.primes index) (seq.residue index) (speed index * scale index)
    (seq.primality index) (seq.cover index) (mul_nonneg (speed_pos index).le large.le) cap
  refine (div_le_div_of_nonneg_right raw large.le).trans_eq ?_
  change (60 * ((speed index * scale index + 2) * (log 4 * exp 1)) +
    2 * (((seq.primes index).card : ℝ) / center index * log (seq.width index) ^ 2)) / scale index = _
  rw [add_div, mul_div_assoc, mul_div_right_comm, add_div, mul_div_cancel_right₀ _ large.ne',
    mul_div_assoc 2]

end Jacobsthal
