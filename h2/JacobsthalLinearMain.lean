-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalTransition
public import JacobsthalStrongProduct

@[expose] public section

open Real Finset Filter AnalyticNumberTheory.SieveMethods

noncomputable section

namespace Jacobsthal.Signed.Boundary.Linear

theorem term_error (upper : Bool) (height : ℝ) {point error : ℝ}
    (bound : |strictProduct point - anchor point| ≤ error) :
    |term strictProduct upper height point - term anchor upper height point| ≤ error * cap := by
  obtain ⟨low, high⟩ := linearSieveProfile_bounds upper (height / point)
  rw [term, term, ← sub_mul, abs_mul, abs_of_nonneg low]
  exact mul_le_mul bound high low ((abs_nonneg _).trans bound)

theorem residual_error (upper : Bool) {height bottom top error : ℝ}
    (order : bottom ≤ top) (mass : ∑ prime ∈ band bottom top, 1 / (prime : ℝ) ≤ height)
    (uniform : ∀ point, bottom ≤ point → |strictProduct point - anchor point| ≤ error) :
    |residual strictProduct upper height bottom top - residual anchor upper height bottom top| ≤
      (2 + height) * (error * cap) := by
  have first := term_error upper height (uniform bottom le_rfl)
  have last := term_error upper height (uniform top order)
  have series :
      |(∑ prime ∈ band bottom top, childTerm strictProduct upper height prime) -
        ∑ prime ∈ band bottom top, childTerm anchor upper height prime| ≤ height * (error * cap) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right mass ((abs_nonneg _).trans first)))
    rw [sum_mul]
    apply sum_le_sum
    intro prime member
    have bound := term_error (!upper) (childHeight height prime)
      (uniform _ (mem_band.mp member).2.1)
    have positive := (valid_weight (mem_band.mp member).1).1
    rw [childTerm, childTerm, ← mul_sub, abs_mul, abs_of_nonneg positive]
    exact mul_le_mul_of_nonneg_left bound positive
  unfold residual
  rw [abs_le] at first last series ⊢
  constructor <;> linarith only [first, last, series]

theorem slab_mass {height bottom top : ℝ} (low : 16 ≤ bottom) (order : bottom ≤ top)
    (high : 2 * top ≤ height) (small : Mertens.allowance bottom ≤ 0.0001) :
    ∑ prime ∈ band bottom top, 1 / (prime : ℝ) ≤ height := by
  have bound := Mertens.primes_in_slab (primes := band bottom top) low
    (show bottom / 2 ≤ bottom by linarith) order
    (fun _ member => ⟨(mem_band.mp member).1, (mem_band.mp member).2.1,
      (mem_band.mp member).2.2.le⟩)
  linarith only [bound, log_nonneg (show 1 ≤ bottom by linarith),
    log_le_sub_one_of_pos (show 0 < top by linarith), low, order, high, small]

theorem main_bound (upper : Bool) {height bottom top error : ℝ}
    (low : 16 ≤ bottom) (order : bottom ≤ top) (high : 2 * top ≤ height)
    (small : Mertens.allowance bottom ≤ 0.0001) (nonneg : 0 ≤ error)
    (uniform : ∀ point, bottom ≤ point → |strictProduct point - anchor point| ≤ error) :
    |mainError profile upper height bottom top| ≤ 9 * cap * (height ^ 3 * error) := by
  have first := product_transition upper (by linarith : 1 ≤ bottom) order high nonneg uniform
  have second := residual_error upper order (slab_mass low order high small) uniform
  have residualBound : |residual anchor upper height bottom top| ≤
      (5 + 4 * height) * (error * cap) := by
    rw [abs_le] at first second ⊢
    constructor <;> linarith only [first, second]
  have relax := mul_le_mul_of_nonneg_right (show 5 + 4 * height ≤ 9 * height by linarith)
    (mul_nonneg nonneg cap_pos.le)
  rw [main_eq upper (by linarith : 0 < bottom) order high]
  refine (mul_le_mul_of_nonneg_left (residualBound.trans relax) (sq_nonneg height)).trans_eq ?_
  ring

theorem main_estimate : ∀ᶠ height : ℝ in atTop, ∀ top, floorLog height ≤ top → 2 * top ≤ height →
    ∀ upper, |mainError profile upper height (floorLog height) top| ≤
      9 * cap * height ^ (-1500 : ℝ) := by
  filter_upwards [eventually_floor, uniform_product, eventually_ge_atTop (1 : ℝ)]
    with height base uniform high
  intro top order fits upper
  have pos := zero_lt_one.trans_le high
  have bound := main_bound upper base.1 order fits base.2 (by positivity : 0 ≤ height ^ (-1510 : ℝ))
    uniform
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) cap_pos.le))
  rw [← Real.rpow_natCast, ← Real.rpow_add pos]
  exact Real.rpow_le_rpow_of_exponent_le high (by norm_num)

end Jacobsthal.Signed.Boundary.Linear
