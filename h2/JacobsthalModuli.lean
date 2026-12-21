-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBalance

@[expose] public section

open Real Finset Filter

noncomputable section

namespace Jacobsthal.Signed.Boundary

def pool (height : ℝ) := (range ⌈exp (floorLog height)⌉₊).filter Nat.Prime

def depth (height : ℝ) := ⌊500 * log height⌋₊

def remainder (height : ℝ) := (1 / 100 : ℝ) ^ depth height *
  exp (100 * ∑ prime ∈ pool height, 1 / (prime : ℝ))

variable {height : ℝ}

theorem pool_mem {prime : ℕ} : prime ∈ pool height ↔ prime.Prime ∧ (prime : ℝ) < exp (floorLog height) := by
  rw [pool, mem_filter, mem_range, Nat.lt_ceil, and_comm]

theorem moduli (high : 16 ≤ height) (family : Finset (Finset ℕ))
    (support : ∀ subset ∈ family, subset ⊆ pool height ∧ subset.card ≤ depth height) :
    (family.card : ℝ) ≤ exp (height / 2) := by
  have pos : 0 < height := by linarith
  have logPos := log_pos (show 1 < height by linarith)
  have primes (subset) (member : subset ∈ family) (prime) (inside : prime ∈ subset) :=
    (pool_mem.mp ((support subset member).1 inside)).1
  let modulus := fun subset : Finset ℕ => ∏ prime ∈ subset, prime
  have injective : Set.InjOn modulus family := by
    intro first member second other same
    exact (Nat.primeFactors_prod (primes first member)).symm.trans
      ((congrArg Nat.primeFactors same).trans (Nat.primeFactors_prod (primes second other)))
  have contained : family.image modulus ⊆ Ioc 0 ⌊exp (height / 2)⌋₊ := by
    intro value present
    obtain ⟨subset, member, rfl⟩ := mem_image.mp present
    refine mem_Ioc.mpr ⟨prod_pos (fun prime inside => (primes subset member prime inside).pos),
      (Nat.le_floor_iff (exp_pos _).le).mpr ?_⟩
    have length := (Nat.cast_le (α := ℝ) |>.mpr (support subset member).2).trans
      (Nat.floor_le (by positivity : 0 ≤ 500 * log height))
    unfold modulus
    rw [Nat.cast_prod]
    refine (Finset.prod_le_prod₀ (s := subset) (g := fun _ => exp (floorLog height))
      (fun prime _ => Nat.cast_nonneg prime) (fun prime inside =>
      (pool_mem.mp ((support subset member).1 inside)).2.le)).trans ?_
    rw [prod_const, ← exp_nat_mul, exp_le_exp]
    refine (mul_le_mul_of_nonneg_right length (show 0 ≤ floorLog height by unfold floorLog; positivity)).trans_eq ?_
    unfold floorLog
    field_simp
    norm_num
  have size := card_le_card contained
  rw [card_image_of_injOn injective, Nat.card_Ioc, Nat.sub_zero] at size
  exact (Nat.le_floor_iff (exp_pos _).le).mp size

theorem eventually_remainder : ∀ᶠ height : ℝ in atTop, remainder height ≤ height ^ (-1700 : ℝ) := by
  filter_upwards [eventually_floor, tendsto_log_atTop.eventually_ge_atTop
    (|Erdos970.Mertens.M| + Mertens.constant + 10)] with height ready big
  have amount := Mertens.constant_nonneg
  have large : 1 ≤ log height := by linarith [abs_nonneg Erdos970.Mertens.M]
  have pos : 0 < height := by
    by_contra! small
    have bottom := ready.1
    unfold floorLog at bottom
    have scaled := (le_div_iff₀ (by positivity : 0 < 1000 * log height)).mp bottom
    linarith
  have smaller : floorLog height ≤ height := div_le_self pos.le (by linarith)
  have subset : pool height ⊆ Mertens.through height := by
    intro prime member
    obtain ⟨isPrime, limit⟩ := pool_mem.mp member
    exact Mertens.through_mem.mpr ⟨isPrime, (log_le_iff_le_exp
      (by exact_mod_cast isPrime.pos)).mpr (limit.le.trans (exp_le_exp.mpr smaller))⟩
  have reciprocal := sum_le_sum_of_subset_of_nonneg (f := fun prime : ℕ => 1 / (prime : ℝ))
    subset (fun _ _ _ => by positivity)
  have mass : (∑ prime ∈ pool height, 1 / (prime : ℝ)) ≤ 2 * log height := by
    have enough : 1 ≤ height := by linarith [ready.1]
    linarith only [reciprocal, (abs_le.mp (Mertens.cumulative enough)).2,
      div_le_self amount enough, le_abs_self Erdos970.Mertens.M, big]
  have base : (1 / 100 : ℝ) ≤ exp (-4) := by
    rw [exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (exp_pos _)
    have estimate := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 4
    rw [← exp_nat_mul] at estimate
    norm_num at estimate
    linarith
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) base (depth height))
    (exp_pos _).le).trans ?_
  rw [← exp_nat_mul, ← exp_add, Real.rpow_def_of_pos pos, exp_le_exp]
  unfold depth
  linarith only [mass, large, Nat.lt_floor_add_one (500 * log height)]

end Jacobsthal.Signed.Boundary
