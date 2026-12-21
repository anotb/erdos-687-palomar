-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSuffix
public import JacobsthalVisitSum

@[expose] public section

open Real Finset Filter
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Node Node.Envelope

def touchCount (lower : ℝ) : ℕ := 2 * ⌈1 / lower⌉₊ + 1

def touchDenom (lower : ℝ) : ℝ := (touchCount lower : ℝ) + 2.5

def touchEta (lower : ℝ) : ℝ := 1 / touchDenom lower / 3

def touchRate (lower : ℝ) : ℝ := suffixRate (0.1 / touchDenom lower) (touchCount lower) 1

theorem touch_supply_explicit {lower : ℝ} (pos : 0 < lower) :
    0 < touchEta lower ∧ 0 < touchRate lower ∧ ∀ᶠ width : ℕ in atTop,
      ∀ bottom : ℝ, 0 < bottom → bottom ≤ touchEta lower * log width → ∀ table primes,
      (∀ prime ∈ primes, Nat.Prime prime ∧ lower * log width ≤ log prime ∧ 3 * log prime < log width) →
      touchRate lower * reciprocalMass primes ≤ total width bottom (root width table) (hitPay primes) := by
  let pairs := ⌈1 / lower⌉₊
  have many : 1 / lower ≤ (pairs : ℝ) := Nat.le_ceil _
  let count := 2 * pairs + 1
  let denom := (count : ℝ) + 2.5
  have long : 1 ≤ denom := by unfold denom; linarith [Nat.cast_nonneg (α := ℝ) count]
  have denomPos := zero_lt_one.trans_le long
  have far : 1 / denom ≤ lower := by
    have past : (pairs : ℝ) ≤ denom := by
      unfold denom count
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) pairs]
    rw [div_le_iff₀ denomPos, mul_comm, ← div_le_iff₀ pos]
    exact many.trans past
  let tol := 0.1 / denom
  have narrow : 0 < tol := by unfold tol; positivity
  have fine : tol ≤ 0.1 := div_le_self (by norm_num) long
  have allowance : (count : ℝ) * tol ≤ 0.1 := by
    refine (mul_le_mul_of_nonneg_right (by unfold denom; linarith : (count : ℝ) ≤ denom)
      narrow.le).trans_eq ?_
    exact mul_div_cancel₀ _ denomPos.ne'
  obtain ⟨ratePos, supply⟩ := suffix_supply_explicit count fine
    (by linarith only [narrow] : 1 - tol < 1) le_rfl
  obtain ⟨minimum, good⟩ := eventually_atTop.mp supply
  let eta := 1 / denom / 3
  have etaPos : 0 < eta := by unfold eta; positivity
  refine ⟨etaPos, ratePos, ?_⟩
  filter_upwards [log_budget_limit.eventually_gt_atTop 0,
    log_budget_limit.eventually_ge_atTop (3 * (minimum * denom))]
    with width high large bottom above small table primes inside
  have cap : eta * log width = log width / denom / 3 := by unfold eta; ring
  change bottom ≤ eta * log width at small
  rw [cap] at small
  have fits := small.trans (div_le_div_of_nonneg_right (div_le_self high.le long) (by norm_num))
  have active : ¬(root width table).stopped := fun stopped => stopped.1 rfl
  have start (prime : ℕ) (member : prime ∈ primes) :
      log width / denom ≤ log prime := by
    refine le_trans ?_ (inside prime member).2.1
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right far high.le)
  have nested : primes ⊆ (root width table).branches bottom := by
    intro prime member
    obtain ⟨isPrime, _, late⟩ := inside prime member
    refine mem_band.mpr ⟨isPrime, small.trans (le_trans ?_ (start prime member)), ?_⟩
    · exact div_le_self (by positivity) (by norm_num)
    · change log prime < log width / 3
      linarith only [late]
  rw [total_step _ _ _ active, reciprocalMass, mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg nested
    (fun _ _ _ => hit_nonneg _ _ _ _))
  intro prime member
  obtain ⟨isPrime, _, late⟩ := inside prime member
  let scale := (log width - log prime) / denom
  have scalePos : 0 < scale := div_pos (by linarith only [late, high]) denomPos
  have threshold : minimum ≤ scale :=
    (le_div_iff₀ denomPos).mpr (by linarith only [late, high, large])
  have room : bottom ≤ (1 - tol) * scale := by
    refine small.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (show 0.9 ≤ 1 - tol by linarith only [fine]) scalePos.le))
    unfold scale
    rw [div_right_comm, ← mul_div_assoc, div_le_div_iff_of_pos_right denomPos]
    linarith only [late, high]
  have ceiling : 1 * scale ≤ log prime := by
    rw [one_mul]
    exact (div_le_div_of_nonneg_right (sub_le_self _ (log_nonneg
      (by exact_mod_cast isPrime.one_lt.le : 1 ≤ (prime : ℝ)))) denomPos.le).trans (start prime member)
  have height : denom * scale = log width - log prime := mul_div_cancel₀ _ denomPos.ne'
  let node := (root width table).next prime
  have divisor : node.frame.divisor = prime := one_mul prime
  have bound := good scale threshold width bottom node primes
    ((valid_root table above fits).next active (nested member))
    (by rw [divisor]; exact isPrime.one_lt) ⟨prime, member, divisor.symm ▸ dvd_refl _⟩
    room ceiling (fun wrong => (Bool.false_ne_true wrong).elim) (suffix_odd pairs).symm
    height.le (by
      change log width - log prime ≤ _
      rw [← height]
      exact mul_le_mul_of_nonneg_right (by unfold denom; linarith only [allowance]) scalePos.le)
  rw [divisor] at bound
  rw [mul_one_div]
  exact bound

theorem touch_supply {lower : ℝ} (pos : 0 < lower) :
    ∃ eta rate : ℝ, 0 < eta ∧ 0 < rate ∧ ∀ᶠ width : ℕ in atTop,
      ∀ bottom : ℝ, 0 < bottom → bottom ≤ eta * log width → ∀ table primes,
      (∀ prime ∈ primes, Nat.Prime prime ∧ lower * log width ≤ log prime ∧ 3 * log prime < log width) →
      rate * reciprocalMass primes ≤ total width bottom (root width table) (hitPay primes) :=
  ⟨touchEta lower, touchRate lower, touch_supply_explicit pos⟩

end Jacobsthal.Signed.Boundary
