-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBonferroni
public import JacobsthalIntersection
public import JacobsthalProductTail
public import JacobsthalModuli
public import JacobsthalFrameError

@[expose] public section

open Finset Real Filter
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Buchstab

def density (height : ℝ) := ∏ prime ∈ pool height, (1 - 1 / (prime : ℝ))

def hits (frame : Frame) (subset : Finset ℕ) : ℝ :=
  ((range frame.width).filter fun point => ∀ prime ∈ subset,
    point % prime = frame.residue prime % prime).card

def fraction (subset : Finset ℕ) : ℝ := ∏ prime ∈ subset, 1 / (prime : ℝ)

variable {height : ℝ}

theorem density_unit (height : ℝ) : |density height| ≤ 1 := by
  have interval (prime) (inside : prime ∈ pool height) :
      |1 - 1 / (prime : ℝ)| ≤ 1 := by
    have lower : (1 : ℝ) ≤ prime := by exact_mod_cast (pool_mem.mp inside).1.pos
    have positive : 0 < (prime : ℝ) := by linarith
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one positive).mpr lower))]
    exact sub_le_self _ (by positivity)
  rw [density, Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) interval

theorem round_error (frame : Frame) {subset : Finset ℕ} (inside : subset ⊆ pool height) :
    |hits frame subset - frame.width * fraction subset| ≤ 1 := by
  have bound := intersection_bound subset frame.residue frame.width
    (fun prime member => (pool_mem.mp (inside member)).1)
  simpa only [hits, fraction, one_mul, prod_inv_distrib, div_eq_mul_inv] using bound

theorem sieve_count (frame : Frame) (height : ℝ) :
    ((range frame.width).filter fun point => ∀ prime ∈ pool height,
      ¬point % prime = frame.residue prime % prime).card = count frame (floorLog height) := by
  unfold count survivors
  congr 1
  apply filter_congr
  intro point _
  simp only [pool, mem_filter, mem_range, and_imp, ne_eq]
  exact ⟨fun bound prime isPrime small => bound prime small isPrime,
    fun bound prime small isPrime => bound prime isPrime small⟩

theorem truncated (frame : Frame) (high : 16 ≤ height) (positive : 1 ≤ depth height) :
    |(count frame (floorLog height) : ℝ) - frame.width * density height| ≤
      2 * exp (height / 2) + 2 * frame.width * remainder height := by
  let kept := (pool height).powerset.filter fun subset => subset.card < depth height
  let last := (pool height).powersetCard (depth height)
  let sign := fun subset : Finset ℕ => (-1 : ℝ) ^ subset.card
  have support (subset) (member : subset ∈ kept) : subset ⊆ pool height ∧ subset.card ≤ depth height :=
    ⟨mem_powerset.mp (mem_filter.mp member).1, (mem_filter.mp member).2.le⟩
  have supportLast (subset) (member : subset ∈ last) : subset ⊆ pool height ∧ subset.card ≤ depth height :=
    ⟨(mem_powersetCard.mp member).1, (mem_powersetCard.mp member).2.le⟩
  have lower (prime) (member : prime ∈ pool height) := (pool_mem.mp member).1.two_le
  have omitted : (∑ subset ∈ last, hits frame subset) ≤ frame.width * remainder height + exp (height / 2) := by
    have bound := mul_le_mul_of_nonneg_left (powersetCard_reciprocal_le (pool height) (depth height) lower)
      (Nat.cast_nonneg (α := ℝ) frame.width)
    refine le_trans ?_ (add_le_add bound (moduli high last supportLast))
    rw [mul_sum]
    have ones : (last.card : ℝ) = ∑ _ ∈ last, (1 : ℝ) := by simp
    rw [ones, ← sum_add_distrib]
    apply sum_le_sum
    intro subset member
    exact sub_le_iff_le_add'.mp (abs_le.mp (round_error frame (supportLast subset member).1)).2
  have countBound := Bonferroni.truncation (pool height) (range frame.width)
    (fun prime point => point % prime = frame.residue prime % prime) positive
  have first : |(∑ subset ∈ kept, sign subset * hits frame subset) - count frame (floorLog height)| ≤
      frame.width * remainder height + exp (height / 2) := by
    rw [← sieve_count]
    unfold hits at omitted ⊢
    convert (countBound.trans (show _ ≤ frame.width * remainder height + exp (height / 2) by
      convert omitted using 1; congr!)) using 1
    congr!
  have second : |(∑ subset ∈ kept, sign subset * hits frame subset) -
      frame.width * ∑ subset ∈ kept, sign subset * fraction subset| ≤ exp (height / 2) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (moduli high kept support))
    have ones : (kept.card : ℝ) = ∑ _ ∈ kept, (1 : ℝ) := by simp
    rw [ones]
    apply sum_le_sum
    intro subset member
    rw [mul_left_comm (frame.width : ℝ), ← mul_sub, abs_mul]
    simpa [sign] using (mul_le_mul_of_nonneg_left (round_error frame (support subset member).1)
      (abs_nonneg (sign subset)))
  have third : |frame.width * density height - frame.width *
      ∑ subset ∈ kept, sign subset * fraction subset| ≤ frame.width * remainder height := by
    rw [← mul_sub, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (product_tail_le _ _ lower) (Nat.cast_nonneg _)
  rw [abs_le] at first second third ⊢
  constructor <;> linarith only [first, second, third]

theorem far_count : ∀ᶠ height : ℝ in atTop, ∀ frame : Frame,
    |(count frame (floorLog height) : ℝ) - frame.width * density height| ≤
      2 * exp (height / 2) + 2 * frame.width * height ^ (-1700 : ℝ) := by
  filter_upwards [eventually_ge_atTop (16 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_remainder] with height high large small
  intro frame
  have positive : 1 ≤ depth height := (Nat.le_floor_iff (by positivity : 0 ≤ 500 * log height)).mpr
    (by push_cast; linarith)
  exact (truncated frame high positive).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left small (by positivity)))

theorem far_normalized : ∀ᶠ height : ℝ in atTop, ∀ {width : ℕ} {frame : Frame},
    frame.Valid width → height = log ((width : ℝ) / frame.divisor) →
    |pointCost height * count frame (floorLog height) - height ^ 2 * density height| ≤
      7 * height ^ (-1500 : ℝ) := by
  filter_upwards [eventually_ge_atTop (16 : ℝ), eventually_tiny, far_count]
    with height high tiny estimate
  intro width frame valid exactHeight
  exact normalize_count valid exactHeight high (density_unit height) tiny (estimate frame)

theorem data_of_product {profile balance : Profile} {size : ℝ} (large : 1 ≤ size)
    (smooth : Smooth profile balance size)
    (flat : ∀ state : ℝ, state ≤ 3 → profile true state = 2)
    (flatNeg : ∀ state : ℝ, state ≤ 2 → profile false state = 0)
    (growth : ∀ upper state, 2 ≤ state → |profile upper state| ≤ size * state)
    (product : ∀ᶠ height : ℝ in atTop, ∀ upper,
      |model profile upper height (floorLog height) - height ^ 2 * density height| ≤
        (size - 7) * height ^ (-1500 : ℝ))
    (main : ∀ᶠ height : ℝ in atTop, ∀ top, floorLog height ≤ top → 2 * top ≤ height → ∀ upper,
      |mainError profile upper height (floorLog height) top| ≤ size * height ^ (-1500 : ℝ)) :
    Data profile balance size := by
  refine ⟨large, smooth, flat, flatNeg, growth, ?_, main⟩
  filter_upwards [far_normalized, product] with height counted estimate
  intro width frame valid exactHeight upper
  have error := abs_le.mp (counted valid exactHeight)
  have comparison := abs_le.mp (estimate upper)
  cases upper <;> simp only [defect, polarity, Bool.false_eq_true, ite_false, ite_true] at * <;>
    linarith only [error, comparison]

end Jacobsthal.Signed.Boundary
