-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalHarmonicShell
public import JacobsthalTrim

@[expose] public section

open Real Finset

noncomputable section

namespace Jacobsthal.Denominator

def load (primes : Finset ℕ) := ∑ prime ∈ primes, (prime : ℝ)⁻¹

def hits (primes : Finset ℕ) (value : ℕ) := ((primes.filter (fun prime => prime ∣ value)).card : ℝ)

theorem hits_sum (primes : Finset ℕ) (value : ℕ) :
    hits primes value = ∑ prime ∈ primes, if prime ∣ value then (1 : ℝ) else 0 := by
  rw [← sum_filter]
  simp [hits]

variable {lower upper : ℕ} {primes : Finset ℕ}

theorem firstMoment (prime : ∀ index ∈ primes, Nat.Prime index)
    (fit : ∀ left ∈ primes, ∀ right ∈ primes, left * right ≤ lower) (order : lower ≤ upper) :
    (log upper - log lower - 4) * load primes ≤
      ∑ value ∈ Ioc lower upper, (value : ℝ)⁻¹ * hits primes value := by
  simp only [hits_sum, mul_sum, load]
  rw [sum_comm (s := Ioc lower upper)]
  apply sum_le_sum
  intro index inside
  have pos := (prime index inside).pos
  have fits := (Nat.le_mul_of_pos_right index pos).trans (fit index inside index inside)
  have bound := (abs_le.mp (shell_error pos fits order)).1
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  rw [← div_eq_mul_inv, sub_div]
  exact sub_le_iff_le_add.mpr (by unfold shellMass at bound; linarith)

theorem pairMoment (prime : ∀ index ∈ primes, Nat.Prime index)
    (fit : ∀ left ∈ primes, ∀ right ∈ primes, left * right ≤ lower) (order : lower ≤ upper)
    {left right : ℕ} (first : left ∈ primes) (second : right ∈ primes) :
    (∑ value ∈ Ioc lower upper, (value : ℝ)⁻¹ *
      ((if left ∣ value then (1 : ℝ) else 0) * (if right ∣ value then (1 : ℝ) else 0))) ≤
      (log upper - log lower + 4) * ((left : ℝ)⁻¹ * (right : ℝ)⁻¹ +
        if left = right then (left : ℝ)⁻¹ else 0) := by
  have leftPrime := prime left first
  have rightPrime := prime right second
  have pos := leftPrime.pos
  have fits := (Nat.le_mul_of_pos_right left rightPrime.pos).trans (fit left first right second)
  by_cases same : left = right
  · subst right
    have estimate := (abs_le.mp (shell_error pos fits order)).2
    have nonneg : 0 ≤ log upper - log lower + 4 := by
      have low := pos.trans_le fits
      linarith [log_le_log (Nat.cast_pos.mpr low) (Nat.cast_le.mpr order)]
    refine le_trans (b := shellMass lower upper left) (le_of_eq ?_) ?_
    · rw [shellMass, sum_filter]
      exact sum_congr rfl fun value _ => by split_ifs <;> simp
    · rw [ite_eq_left rfl]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) nonneg)
      rw [← div_eq_mul_inv, add_div]
      linarith
  · have coprime := (Nat.coprime_primes leftPrime rightPrime).mpr same
    have estimate := (abs_le.mp (shell_error (Nat.mul_pos pos rightPrime.pos)
      (fit left first right second) order)).2
    refine le_trans (b := shellMass lower upper (left * right)) (le_of_eq ?_) ?_
    · rw [shellMass, sum_filter]
      apply sum_congr rfl
      intro value _
      have both : left * right ∣ value ↔ left ∣ value ∧ right ∣ value :=
        ⟨fun hit => ⟨(dvd_mul_right _ _).trans hit, (dvd_mul_left _ _).trans hit⟩,
          fun hit => coprime.mul_dvd_of_dvd_of_dvd hit.1 hit.2⟩
      simp only [both]
      by_cases leftHit : left ∣ value <;> by_cases rightHit : right ∣ value <;> simp [leftHit, rightHit]
    · rw [ite_eq_right same, add_zero, ← mul_inv, ← Nat.cast_mul, ← div_eq_mul_inv, add_div]
      linarith

theorem secondMoment (prime : ∀ index ∈ primes, Nat.Prime index)
    (fit : ∀ left ∈ primes, ∀ right ∈ primes, left * right ≤ lower) (order : lower ≤ upper) :
    (∑ value ∈ Ioc lower upper, (value : ℝ)⁻¹ * hits primes value ^ 2) ≤
      (log upper - log lower + 4) * (load primes ^ 2 + load primes) := by
  simp only [hits_sum, sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm (s := Ioc lower upper)]
  let cost := log upper - log lower + 4
  calc
    _ ≤ ∑ left ∈ primes, ∑ right ∈ primes, cost * ((left : ℝ)⁻¹ * (right : ℝ)⁻¹ +
        if left = right then (left : ℝ)⁻¹ else 0) := by
      apply sum_le_sum
      intro left member
      rw [sum_comm]
      exact sum_le_sum fun _ inside => pairMoment prime fit order member inside
    _ = _ := by
      simp only [← mul_sum, sum_add_distrib, sum_ite_eq, sum_ite_mem, inter_self, load, cost]
      rw [← sum_mul]

theorem variance_bound (prime : ∀ index ∈ primes, Nat.Prime index)
    (fit : ∀ left ∈ primes, ∀ right ∈ primes, left * right ≤ lower)
    (positive : 0 < lower) (order : lower ≤ upper) :
    (∑ value ∈ Ioc lower upper, (value : ℝ)⁻¹ * (hits primes value - load primes) ^ 2) ≤
      (log upper - log lower + 4) * load primes + 16 * load primes ^ 2 := by
  have mass := (abs_le.mp (shell_error Nat.zero_lt_one positive order)).2
  simp [shellMass] at mass
  have pos : 0 ≤ load primes := sum_nonneg fun _ _ => by positivity
  have expand (value : ℕ) : (value : ℝ)⁻¹ * (hits primes value - load primes) ^ 2 =
      (value : ℝ)⁻¹ * hits primes value ^ 2 - (value : ℝ)⁻¹ * hits primes value * (2 * load primes) +
      (value : ℝ)⁻¹ * load primes ^ 2 := by ring
  simp only [expand, sum_add_distrib, sum_sub_distrib, ← sum_mul]
  linarith only [secondMoment prime fit order,
    mul_le_mul_of_nonneg_right (firstMoment prime fit order) (by positivity : 0 ≤ 2 * load primes),
    mul_le_mul_of_nonneg_right mass (sq_nonneg (load primes))]

end Jacobsthal.Denominator
