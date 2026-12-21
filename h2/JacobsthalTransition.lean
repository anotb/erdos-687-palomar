-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalEulerBelow

@[expose] public section

open Real Finset AnalyticNumberTheory.SieveMethods
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Boundary.Linear

def anchor (top : ℝ) := exp (-eulerMascheroniConstant) / top

def term (factor : ℝ → ℝ) (upper : Bool) (height top : ℝ) :=
  factor top * linearSieveProfile upper (height / top)

def childTerm (factor : ℝ → ℝ) (upper : Bool) (height : ℝ) (prime : ℕ) :=
  1 / (prime : ℝ) * term factor (!upper) (childHeight height prime) (log prime)

def residual (factor : ℝ → ℝ) (upper : Bool) (height bottom top : ℝ) :=
  term factor upper height bottom - term factor upper height top -
    ∑ prime ∈ band bottom top, childTerm factor upper height prime

def cap := 2 * exp eulerMascheroniConstant

theorem cap_pos : 0 < cap := by unfold cap; positivity

theorem model_eq (upper : Bool) {height top : ℝ} (pos : 0 < top) (fits : top ≤ height) :
    model profile upper height top = height ^ 2 * term anchor upper height top := by
  rw [model, profile, max_eq_right ((one_le_div pos).mpr fits)]
  unfold scaled term anchor
  ring

theorem weighted_eq (upper : Bool) {height : ℝ} {prime : ℕ}
    (positive : 0 < log prime) (small : 2 * log prime ≤ height) :
    weight height prime * model profile (!upper) (childHeight height prime) (log prime) =
      height ^ 2 * childTerm anchor upper height prime := by
  have fits : log prime ≤ childHeight height prime := by unfold childHeight; linarith
  have pos := positive.trans_le fits
  rw [model_eq _ positive fits, weight, childTerm, div_pow, div_right_comm]
  field_simp

theorem main_eq (upper : Bool) {height bottom top : ℝ} (low : 0 < bottom)
    (order : bottom ≤ top) (high : 2 * top ≤ height) :
    |mainError profile upper height bottom top| = height ^ 2 * |residual anchor upper height bottom top| := by
  have fits : top ≤ height := by linarith
  have sumEq : (∑ prime ∈ band bottom top,
      weight height prime * model profile (!upper) (childHeight height prime) (log prime)) =
      height ^ 2 * ∑ prime ∈ band bottom top, childTerm anchor upper height prime := by
    rw [mul_sum]
    apply sum_congr rfl
    intro prime member
    obtain ⟨_, above, below⟩ := mem_band.mp member
    exact weighted_eq upper (low.trans_le above) (by linarith)
  rw [mainError, abs_mul, polarity_abs, one_mul, sumEq, model_eq _ (low.trans_le order) fits,
    model_eq _ low (order.trans fits)]
  unfold residual
  conv_rhs => lhs; rw [← abs_of_nonneg (sq_nonneg height)]
  rw [← abs_mul]
  exact (congrArg abs (show _ = -(height ^ 2 * _) by ring)).trans (abs_neg _)

theorem ratio_error {top point height error : ℝ} (positive : 1 ≤ point) (order : point ≤ top)
    (fits : top ≤ height) (first : |strictProduct point - anchor point| ≤ error)
    (last : |strictProduct top - anchor top| ≤ error) :
    |strictProduct point - strictProduct top * (top / point)| ≤ (1 + height) * error := by
  have pos := zero_lt_one.trans_le positive
  have topPos := pos.trans_le order
  have exactRatio : anchor top * (top / point) = anchor point := by
    unfold anchor
    field_simp
  refine (abs_sub_le _ (anchor point) _).trans ?_
  rw [← exactRatio, ← sub_mul, abs_mul, abs_sub_comm (anchor top),
    abs_of_pos (div_pos topPos pos), add_mul, one_mul]
  rw [exactRatio]
  exact add_le_add first ((mul_le_mul last ((div_le_self topPos.le positive).trans fits)
    (by positivity) (abs_nonneg _ |>.trans last)).trans_eq (mul_comm _ _))

theorem product_transition (upper : Bool) {height bottom top error : ℝ} (low : 1 ≤ bottom)
    (order : bottom ≤ top) (high : 2 * top ≤ height) (nonneg : 0 ≤ error)
    (uniform : ∀ point, bottom ≤ point → |strictProduct point - anchor point| ≤ error) :
    |residual strictProduct upper height bottom top| ≤ 3 * cap * ((1 + height) * error) := by
  have pos : 0 < bottom := by linarith
  have topPos := pos.trans_le order
  have heightPos : 0 < height := by linarith
  have compare (point : ℝ) (inside : point ∈ Set.Icc (exp bottom) (exp top)) :
      |sieveEulerBelow (band 0 top) (fun prime => 1 / (prime : ℝ)) point -
        sieveEulerBelow (band 0 top) (fun prime => 1 / (prime : ℝ)) (exp top) *
        (log (exp top) / log point)| ≤ (1 + height) * error := by
    have pointPos := (exp_pos _).trans_le inside.1
    have lower := (le_log_iff_exp_le pointPos).mpr inside.1
    have smaller := (log_le_iff_le_exp pointPos).mpr inside.2
    rw [below_eq inside.2 pointPos, below_eq le_rfl (exp_pos _), log_exp]
    exact ratio_error (low.trans lower) smaller (by linarith) (uniform _ lower) (uniform _ order)
  have domain : (if upper then (1 : ℝ) else 2) ≤ height / log (exp top) := by
    rw [log_exp]
    exact le_trans (by cases upper <;> norm_num) ((le_div_iff₀ topPos).mpr high)
  have bound := linearSieve_prime_transition (band 0 top) (fun prime => 1 / (prime : ℝ)) upper
    (one_lt_exp_iff.mpr pos) (exp_le_exp.mpr order) heightPos (by positivity : 0 ≤ (1 + height) * error)
    (fun _ member => valid_weight (listed_iff.mp member).1) domain compare
  rw [window_eq, below_eq (exp_le_exp.mpr order) (exp_pos _), below_eq le_rfl (exp_pos _),
    log_exp, log_exp] at bound
  refine le_trans (le_of_eq ?_) bound
  unfold residual term
  congr 2
  apply sum_congr rfl
  intro prime member
  obtain ⟨isPrime, above, below⟩ := mem_band.mp member
  have primePos : 0 < (prime : ℝ) := by exact_mod_cast isPrime.pos
  have logPos := pos.trans_le above
  rw [below_eq ((log_lt_iff_lt_exp primePos).mp below).le primePos, childTerm, term, childHeight,
    sub_div, div_self logPos.ne', mul_assoc]

end Jacobsthal.Signed.Boundary.Linear
