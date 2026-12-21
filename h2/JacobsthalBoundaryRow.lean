-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBoundaryKernel
public import JacobsthalPrefix
public import JacobsthalAbel

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Classical

noncomputable section

namespace Jacobsthal.BoundaryRow

open Signed

def test (point : ℝ) := (1 + 1 / point) ^ 2 * exp (-1.01 * max point 3)

def location (height : ℝ) (prime : ℕ) := height / log prime - 1

theorem test_continuous {lower upper : ℝ} (far : 2 ≤ lower) :
    ContinuousOn test (Icc lower upper) := by
  intro point inside
  have positive : 0 < point := by linarith [inside.1]
  refine ContinuousAt.continuousWithinAt ?_
  unfold test
  fun_prop (disch := positivity)

theorem test_nonneg (point : ℝ) : 0 ≤ test point := by
  unfold test
  positivity

theorem test_decreasing {lower upper : ℝ} (far : 2 ≤ lower) : AntitoneOn test (Icc lower upper) := by
  intro first firstInside second _ ordered
  have positive : 0 < first := by linarith [firstInside.1]
  have secondPos := positive.trans_le ordered
  unfold test
  refine mul_le_mul ?_ (exp_le_exp.mpr ?_) (exp_pos _).le (sq_nonneg _)
  · exact pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (div_le_div_of_nonneg_left zero_le_one positive ordered)) _
  · exact mul_le_mul_of_nonpos_left (max_le_max ordered le_rfl) (by norm_num)

theorem test_left (scale : ℝ) :
    test (max 2 (scale - 1)) ≤ 20 * exp (-1.01 * max scale 3) := by
  let lower := max 2 (scale - 1)
  have far : 2 ≤ lower := le_max_left _ _
  have positive : 0 < lower := by linarith
  have ratio : (1 + 1 / lower) ^ 2 ≤ 3 := by
    have upper : 1 / lower ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) far
    exact (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl upper) 2).trans (by norm_num)
  have constant : exp 1.01 ≤ 4 := by
    have small := exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 0.01) (by norm_num)
    rw [show (1.01 : ℝ) = 1 + 0.01 by norm_num, exp_add]
    refine (mul_le_mul exp_one_lt_three.le small (exp_pos _).le (by norm_num)).trans ?_
    norm_num
  have compare : exp (-1.01 * max lower 3) ≤ exp 1.01 * exp (-1.01 * max scale 3) := by
    rw [← exp_add, exp_le_exp]
    have shift : lower + 1 = max scale 3 := BoundaryKernel.shifted scale
    linarith [le_max_left lower (3 : ℝ)]
  refine (mul_le_mul ratio compare (exp_pos _).le (by norm_num)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

theorem test_integral (scale upper : ℝ) (ordered : max 2 (scale - 1) ≤ upper) :
    (∫ point in max 2 (scale - 1)..upper, Node.logDensity point * test point) ≤
      0.995 * exp (-1.01 * max scale 3) := by
  let lower := max 2 (scale - 1)
  have far : 2 ≤ lower := le_max_left _ _
  have equality : EqOn (fun point => Node.logDensity point * test point)
      (BoundaryKernel.kernel 1.01) (Ioc lower upper) := by
    intro point inside
    have positive : 0 < point := by linarith [inside.1]
    change Node.logDensity point * test point = BoundaryKernel.kernel 1.01 point
    rw [Node.logDensity, test, BoundaryKernel.kernel, neg_mul]
    field_simp
    ring
  rw [intervalIntegral.integral_of_le ordered, setIntegral_congr_fun measurableSet_Ioc equality]
  have positive : 0 ≤ᵐ[volume.restrict (Ioi lower)] BoundaryKernel.kernel 1.01 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with point inside
    exact BoundaryKernel.nonnegative _ (by linarith [mem_Ioi.mp inside])
  refine (setIntegral_mono_set (s := Ioc lower upper) (BoundaryKernel.integrable_stronger far) positive
    (Eventually.of_forall fun _ member => member.1)).trans ?_
  simpa only [lower, BoundaryKernel.shifted, neg_mul] using BoundaryKernel.stronger_bound far

variable {height bottom top : ℝ} {primes : Finset ℕ}

theorem positions (big : 16 ≤ bottom) (margin : 2 * top ≤ height)
    (support : ∀ prime ∈ primes, prime ∈ band bottom top ∧ 2 ≤ location height prime) :
    ∀ prime ∈ primes, location height prime ∈ Icc (max 2 (height / top - 1)) (height / bottom) := by
  intro prime member
  obtain ⟨within, high⟩ := support prime member
  obtain ⟨_, above, below⟩ := mem_band.mp within
  have positive : 0 < height := by linarith
  have logPos : 0 < log prime := by linarith
  refine ⟨max_le high ?_, ?_⟩
  · exact sub_le_sub (div_le_div_of_nonneg_left positive.le logPos below.le) le_rfl
  · exact (sub_le_self _ zero_le_one).trans (div_le_div_of_nonneg_left positive.le (by linarith) above)

theorem prime_prefix (big : 16 ≤ bottom) (ordered : bottom ≤ top) (margin : 2 * top ≤ height)
    (support : ∀ prime ∈ primes, prime ∈ band bottom top ∧ 2 ≤ location height prime)
    (stop : ℝ) (inside : stop ∈ Icc (max 2 (height / top - 1)) (height / bottom)) :
    (∑ prime ∈ primes with location height prime ≤ stop, (1 : ℝ) / prime) ≤
      (∫ point in max 2 (height / top - 1)..stop, Node.logDensity point) + Mertens.allowance bottom := by
  let lower := max 2 (height / top - 1)
  have far : 2 ≤ lower := le_max_left _ _
  have stopBound : lower ≤ stop := inside.1
  have startPos : 0 < 1 + lower := by linarith
  have stopPos : 0 < 1 + stop := by linarith
  have heightPos : 0 < height := by linarith
  have bottomPos : 0 < bottom := by linarith
  have enough : bottom / 2 ≤ height / (1 + stop) := by
    rw [le_div_iff₀ stopPos]
    linarith [(le_div_iff₀ bottomPos).mp inside.2]
  have order := div_le_div_of_nonneg_left heightPos.le startPos (add_le_add_right stopBound 1)
  rw [Node.density_integral far stopBound, show log (1 + stop) - log (1 + lower) =
      log (height / (1 + lower)) - log (height / (1 + stop)) by
        rw [log_div heightPos.ne' startPos.ne', log_div heightPos.ne' stopPos.ne']; ring]
  apply Mertens.primes_in_slab big enough order
  intro prime member
  obtain ⟨listed, before⟩ := Finset.mem_filter.mp member
  obtain ⟨isPrime, above, _⟩ := mem_band.mp (support prime listed).1
  have logPos := bottomPos.trans_le above
  have after : lower ≤ location height prime := (positions big margin support prime listed).1
  unfold location at before after
  refine ⟨isPrime, (div_le_iff₀ stopPos).mpr ?_, (le_div_iff₀ startPos).mpr ?_⟩
  · have upper : height / log prime ≤ 1 + stop := by linarith
    linarith [(div_le_iff₀ logPos).mp upper]
  · have lowerBound : 1 + lower ≤ height / log prime := by linarith
    linarith [(le_div_iff₀ logPos).mp lowerBound]

theorem location_eq {prime : ℕ} (positive : 0 < log prime) :
    location height prime = childHeight height prime / log prime := by
  rw [location, childHeight, sub_div, div_self positive.ne']

theorem reweight {prime : ℕ} (big : 16 ≤ bottom) (margin : 2 * top ≤ height)
    (within : prime ∈ band bottom top) :
    weight height prime * exp (-1.01 * max (location height prime) 3) =
      1 / (prime : ℝ) * test (location height prime) := by
  obtain ⟨_, above, below⟩ := mem_band.mp within
  have logPos : 0 < log prime := by linarith
  have childPos : 0 < childHeight height prime := by unfold childHeight; linarith
  have ratio : 1 + 1 / location height prime = height / childHeight height prime := by
    rw [location_eq logPos, one_div, inv_div]
    field_simp
    unfold childHeight
    ring
  rw [test, ratio, weight]
  ring

theorem subset_bound (big : 16 ≤ bottom) (ordered : bottom ≤ top) (margin : 2 * top ≤ height)
    (small : Mertens.allowance bottom ≤ 0.0001)
    (support : ∀ prime ∈ primes, prime ∈ band bottom top ∧ 2 ≤ location height prime) :
    (∑ prime ∈ primes, weight height prime * exp (-1.01 * max (location height prime) 3)) ≤
      0.999 * exp (-1.01 * max (height / top) 3) := by
  have heightPos : 0 < height := by linarith
  have bottomPos : 0 < bottom := by linarith
  have orderedLimits : max 2 (height / top - 1) ≤ height / bottom := by
    refine max_le ((le_div_iff₀ bottomPos).mpr (by linarith)) ?_
    exact (sub_le_self _ zero_le_one).trans (div_le_div_of_nonneg_left heightPos.le bottomPos ordered)
  have far : 2 ≤ max 2 (height / top - 1) := le_max_left _ _
  have nonnegative : 0 ≤ Mertens.allowance bottom := by
    exact div_nonneg (by linarith [Mertens.constant_nonneg]) bottomPos.le
  have densityPos : ∀ point ∈ Icc (max 2 (height / top - 1)) (height / bottom),
      0 ≤ Node.logDensity point := by
    intro point member
    exact div_nonneg zero_le_one (by linarith [member.1])
  have estimate := Abel.weighted_le (weight := fun prime : ℕ => (1 : ℝ) / prime)
    orderedLimits (positions big margin support) (fun _ _ => by positivity) nonnegative
    (Node.density_continuous far) densityPos (test_continuous far) (fun point _ => test_nonneg point)
    (test_decreasing far) (prime_prefix big ordered margin support)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun prime member =>
    reweight big margin (support prime member).1)) (estimate.trans ?_)
  have error := mul_le_mul small (test_left (height / top)) (test_nonneg _) (by norm_num)
  have main := test_integral _ _ orderedLimits
  linarith only [error, main, exp_pos (-1.01 * max (height / top) 3)]

theorem weighted_le (big : 16 ≤ bottom) (ordered : bottom ≤ top) (margin : 2 * top ≤ height)
    (small : Mertens.allowance bottom ≤ 0.0001) :
    (∑ prime ∈ band bottom top with 2 ≤ height / log (prime : ℕ) - 1,
      weight height prime * exp (-1.01 * max (height / log prime - 1) 3)) ≤
      0.999 * exp (-1.01 * max (height / top) 3) := by
  apply subset_bound big ordered margin small
  exact fun _ member => Finset.mem_filter.mp member

theorem weighted_child (big : 16 ≤ bottom) (ordered : bottom ≤ top) (margin : 2 * top ≤ height)
    (small : Mertens.allowance bottom ≤ 0.0001) :
    (∑ prime ∈ band bottom top with 2 ≤ childHeight height prime / log prime,
      weight height prime * exp (-1.01 * max (childHeight height prime / log prime) 3)) ≤
      0.999 * exp (-1.01 * max (height / top) 3) := by
  let selected := (band bottom top).filter fun prime => 2 ≤ childHeight height prime / log prime
  have change (prime : ℕ) (member : prime ∈ selected) :
      location height prime = childHeight height prime / log prime := by
    have above := (mem_band.mp (Finset.mem_filter.mp member).1).2.1
    exact location_eq (by linarith)
  have support : ∀ prime ∈ selected, prime ∈ band bottom top ∧ 2 ≤ location height prime := by
    intro prime member
    rw [change prime member]
    exact Finset.mem_filter.mp member
  refine le_trans ?_ (subset_bound big ordered margin small support)
  exact le_of_eq (Finset.sum_congr rfl fun prime member => by rw [change prime member])

end Jacobsthal.BoundaryRow
