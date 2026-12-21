-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalScaleStep

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed

open Buchstab

abbrev Profile := Bool → ℝ → ℝ

def polarity (upper : Bool) : ℝ := if upper then 1 else -1

theorem flip (upper : Bool) : polarity (!upper) = -polarity upper := by
  cases upper <;> norm_num [polarity]

def band (bottom top : ℝ) := (Ico ⌈exp bottom⌉₊ ⌈exp top⌉₊).filter Nat.Prime

theorem mem_band {bottom top : ℝ} {prime : ℕ} : prime ∈ band bottom top ↔
    prime.Prime ∧ bottom ≤ log prime ∧ log prime < top := by
  have logarithmic (isPrime : prime.Prime) (bound : ℝ) :
      prime < ⌈exp bound⌉₊ ↔ log prime < bound := by
    rw [Nat.lt_ceil, log_lt_iff_lt_exp (by exact_mod_cast isPrime.pos)]
  rw [band, mem_filter, mem_Ico, and_comm]
  exact and_congr_right fun isPrime ↦ by
    rw [← not_lt, logarithmic isPrime, not_lt, logarithmic isPrime]

def count (frame : Frame) (top : ℝ) :=
  (survivors frame.width frame.residue ⌈exp top⌉₊).card

theorem count_band (frame : Frame) {bottom top : ℝ} (ordered : bottom ≤ top) :
    (count frame bottom : ℝ) = count frame top +
      ∑ prime ∈ band bottom top, (count (frame.step prime) (log prime) : ℝ) := by
  have bounds := Nat.ceil_mono (exp_le_exp.mpr ordered)
  have identity := first_hit frame.width frame.residue bounds
  have exactCount : count frame bottom = count frame top +
      ∑ prime ∈ band bottom top, count (frame.step prime) (log prime) := by
    unfold count band
    rw [identity, sum_filter]
    congr 1
    apply sum_congr rfl
    intro prime _
    by_cases isPrime : prime.Prime
    · rw [removed, ite_eq_left isPrime, ite_eq_left isPrime,
        exp_log (by exact_mod_cast isPrime.pos), Nat.ceil_natCast]
      rfl
    · simp [removed, isPrime]
  exact_mod_cast exactCount

def childHeight (height : ℝ) (prime : ℕ) := height - log prime

def ratio (height : ℝ) (prime : ℕ) := childHeight height prime / height

def weight (height : ℝ) (prime : ℕ) :=
  (height / childHeight height prime) ^ 2 / prime

theorem weight_nonneg (height : ℝ) (prime : ℕ) : 0 ≤ weight height prime := by
  unfold weight
  positivity

theorem weight_eq (height : ℝ) (prime : ℕ) :
    weight height prime = 1 / ((prime : ℝ) * ratio height prime ^ 2) := by
  rw [weight, ratio, div_mul_eq_div_div, div_right_comm, one_div, ← inv_pow, inv_div]

def pointCost (height : ℝ) := height ^ 2 / exp height

theorem weight_cost {height : ℝ} {prime : ℕ} (positive : 0 < prime)
    (smaller : log prime < height) :
    weight height prime * pointCost (childHeight height prime) = pointCost height := by
  have notZero := sub_ne_zero.mpr smaller.ne'
  unfold weight pointCost childHeight
  rw [exp_sub, exp_log (by exact_mod_cast positive)]
  field_simp

def model (profile : Profile) (upper : Bool) (height top : ℝ) :=
  height * profile upper (height / top)

def defect (profile : Profile) (upper : Bool) (frame : Frame) (height top : ℝ) :=
  polarity upper * (model profile upper height top - pointCost height * count frame top)

def mainError (profile : Profile) (upper : Bool) (height bottom top : ℝ) :=
  polarity upper * (model profile upper height top - model profile upper height bottom +
    ∑ prime ∈ band bottom top,
      weight height prime * model profile (!upper) (childHeight height prime) (log prime))

theorem transfer (profile : Profile) (upper : Bool) (frame : Frame) {height bottom top : ℝ}
    (ordered : bottom ≤ top) (ceiling : top ≤ height) :
    defect profile upper frame height top = defect profile upper frame height bottom +
      (∑ prime ∈ band bottom top, weight height prime *
        defect profile (!upper) (frame.step prime) (childHeight height prime) (log prime)) +
      mainError profile upper height bottom top := by
  have split :
      (∑ prime ∈ band bottom top, weight height prime *
        defect profile (!upper) (frame.step prime) (childHeight height prime) (log prime)) =
        polarity upper * (pointCost height *
          (∑ prime ∈ band bottom top, (count (frame.step prime) (log prime) : ℝ)) -
          ∑ prime ∈ band bottom top,
            weight height prime * model profile (!upper) (childHeight height prime) (log prime)) := by
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun prime present ↦ ?_
    obtain ⟨isPrime, _, below⟩ := mem_band.mp present
    rw [defect, flip, ← weight_cost isPrime.pos (below.trans_le ceiling)]
    ring
  rw [split, defect, defect, count_band frame ordered, mainError]
  ring

theorem main_error_bound (profile : Profile) (upper : Bool) (height bottom top : ℝ) :
    |mainError profile upper height bottom top| =
      |model profile upper height top - model profile upper height bottom +
        ∑ prime ∈ band bottom top,
          weight height prime * model profile (!upper) (childHeight height prime) (log prime)| := by
  rw [mainError, abs_mul]
  have unit : |polarity upper| = 1 := by cases upper <;> norm_num [polarity]
  rw [unit, one_mul]

theorem square_boundary (profile : Profile) (frame : Frame) {top : ℝ} (large : 16000 ≤ frame.width)
    (cut : √(frame.width : ℝ) ≤ exp top)
    (flat : profile true (log frame.width / top) = 2) :
    0 ≤ defect profile true frame (log frame.width) top := by
  have positive : 0 < (frame.width : ℝ) := by exact_mod_cast (show 0 < frame.width by omega)
  have high : 1 < (frame.width : ℝ) := by exact_mod_cast (show 1 < frame.width by omega)
  have sifted : (count frame top : ℝ) * log frame.width ≤ 2 * frame.width := by
    refine square_root_sieve (points := survivors frame.width frame.residue ⌈exp top⌉₊) large
      (filter_subset _ _) ?_
    intro prime isPrime below
    exact ⟨frame.residue prime, fun _ present ↦ (mem_filter.mp present).2 prime isPrime
      (Nat.lt_ceil.mpr (below.trans_le cut))⟩
  simp only [defect, polarity, model, pointCost, flat, exp_log positive, ite_true, one_mul]
  rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ positive]
  nlinarith only [mul_le_mul_of_nonneg_left sifted (log_pos high).le]

end Jacobsthal.Signed
