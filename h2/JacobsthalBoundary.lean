-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Rename the strong induction case.
module

public import JacobsthalBoundaryRow
public import JacobsthalNear
public import JacobsthalSmallBand
public import JacobsthalLocal

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Buchstab

def floorLog (height : ℝ) := height / (1000 * log height)

def rate (height top : ℝ) := exp (-1.01 * max (height / top) 3)

theorem floor_mono {small large : ℝ} (big : 16 ≤ small) (order : small ≤ large) :
    floorLog small ≤ floorLog large := by
  have pos : 0 < small := by linarith
  have longer := pos.trans_le order
  have high : 1 ≤ log small := (le_log_iff_exp_le pos).mpr (by linarith [exp_one_lt_three])
  have other := high.trans (log_le_log pos order)
  have step := log_le_sub_one_of_pos (div_pos longer pos)
  rw [log_div longer.ne' pos.ne'] at step
  have line := mul_le_mul_of_nonneg_right step pos.le
  rw [sub_mul (large / small), div_mul_cancel₀ _ pos.ne'] at line
  unfold floorLog
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [line, mul_nonneg (sub_nonneg.mpr order) (sub_nonneg.mpr high)]

theorem frame_step {width : ℕ} {frame : Frame} {height : ℝ} (valid : frame.Valid width)
    (height_eq : height = log ((width : ℝ) / frame.divisor)) (positive : 0 < height)
    {prime : ℕ} (isPrime : prime.Prime) :
    childHeight height prime = log ((width : ℝ) / (frame.step prime).divisor) := by
  have width_pos : 0 < width := by
    by_contra! short
    simp [Nat.eq_zero_of_le_zero short] at height_eq
    linarith
  have divisor_pos : 0 < frame.divisor := (Nat.zero_le _).trans_lt valid.reduced
  have prime_pos := isPrime.pos
  rw [childHeight, height_eq, Frame.step, Nat.cast_mul, ← div_div]
  exact (log_div (by positivity) (by positivity)).symm

structure Inputs (profile : Profile) (threshold constant : ℝ) : Prop where
  high : 16 ≤ threshold
  nonneg : 0 ≤ constant
  flat : ∀ state : ℝ, state ≤ 3 → profile true state = 2
  flatNeg : ∀ state : ℝ, state ≤ 2 → profile false state = 0
  start : ∀ {width : ℕ} {frame : Frame} {height top : ℝ}, frame.Valid width →
    height = log ((width : ℝ) / frame.divisor) → threshold ≤ height → height ≤ 2 * threshold →
    floorLog height ≤ top → 2 * top ≤ height → ∀ upper,
    -(constant * rate height top) ≤ defect profile upper frame height top
  scale : ∀ height : ℝ, 2 * threshold ≤ height →
    16 ≤ floorLog height ∧ Mertens.allowance (floorLog height) ≤ 0.0001
  tiny : ∀ height : ℝ, 2 * threshold ≤ height →
    height ^ 2 * exp (-height / 2) ≤ 0.0003 * constant * height ^ (-1500 : ℝ)
  far : ∀ {width : ℕ} {frame : Frame} {height : ℝ}, frame.Valid width →
    height = log ((width : ℝ) / frame.divisor) → 2 * threshold ≤ height → ∀ upper,
    -(0.0003 * constant * height ^ (-1500 : ℝ)) ≤ defect profile upper frame height (floorLog height)
  main : ∀ {height top : ℝ}, 2 * threshold ≤ height → floorLog height ≤ top → 2 * top ≤ height →
    ∀ upper, |mainError profile upper height (floorLog height) top| ≤
      0.0003 * constant * height ^ (-1500 : ℝ)

variable {profile : Profile} {threshold constant : ℝ} {width : ℕ} {frame : Frame} {height top : ℝ}

theorem rate_lower (high : 16 ≤ height) (ordered : floorLog height ≤ top) (positive : 0 < top) :
    height ^ (-1500 : ℝ) ≤ rate height top := by
  have pos : 0 < height := by linarith
  have large : 1 ≤ log height := (le_log_iff_exp_le pos).mpr (by linarith [exp_one_lt_three])
  have state : height / top ≤ 1000 * log height := by
    rw [div_le_iff₀ positive]
    rw [floorLog, div_le_iff₀ (by positivity)] at ordered
    linarith only [ordered]
  exact Tilt.decay_remainder (le_trans (by norm_num) (le_max_right _ _))
    (max_le state (by linarith))

theorem Inputs.lower (facts : Inputs profile threshold constant) (valid : frame.Valid width)
    (height_eq : height = log ((width : ℝ) / frame.divisor)) (high : threshold ≤ height)
    (ordered : floorLog height ≤ top) (margin : 2 * top ≤ height) (upper : Bool) :
    -(constant * rate height top) ≤ defect profile upper frame height top := by
  generalize rank_eq : ⌊height⌋₊ = rank
  induction rank using Nat.strong_induction_on generalizing height frame top upper with
  | h rank induction =>
    by_cases initial : height ≤ 2 * threshold
    · exact facts.start valid height_eq high initial ordered margin upper
    have long := (not_le.mp initial).le
    obtain ⟨big, small⟩ := facts.scale height long
    have enough := facts.high.trans high
    have positive : 0 < height := by linarith
    have bottom_pos : 0 < floorLog height := by linarith
    let primes := band (floorLog height) top
    let state := fun prime => childHeight height prime / log (prime : ℕ)
    let term := fun prime => weight height prime *
      defect profile (!upper) (frame.step prime) (childHeight height prime) (log prime)
    have child (prime : ℕ) (member : prime ∈ primes) :
        -(if 2 ≤ state prime then constant * rate (childHeight height prime) (log prime)
          else pointCost (childHeight height prime)) ≤
          defect profile (!upper) (frame.step prime) (childHeight height prime) (log prime) := by
      obtain ⟨isPrime, above, below⟩ := mem_band.mp member
      have pos := bottom_pos.trans_le above
      have thick : threshold ≤ childHeight height prime := by unfold childHeight; linarith
      have exactHeight := frame_step valid height_eq positive isPrime
      split
      next recurse =>
        have decrease : ⌊childHeight height prime⌋₊ < rank := by
          rw [← rank_eq]
          have le := Nat.floor_le (show 0 ≤ childHeight height prime by linarith [facts.high])
          have lt := Nat.lt_floor_add_one height
          exact_mod_cast (show (⌊childHeight height prime⌋₊ : ℝ) < ⌊height⌋₊ by
            unfold childHeight at le ⊢; linarith)
        have fits := (floor_mono (facts.high.trans thick)
          (show childHeight height prime ≤ height by unfold childHeight; linarith)).trans above
        exact induction _ decrease (valid.step isPrime.pos) exactHeight thick fits
          ((le_div_iff₀ pos).mp recurse) (!upper) rfl
      next boundary =>
        have close := (div_lt_iff₀ pos).mp (lt_of_not_ge boundary)
        exact near_bound profile (!upper) (valid.step isPrime.pos) exactHeight (facts.high.trans thick)
          pos close.le facts.flat facts.flatNeg
    have regular : -(constant * (0.999 * rate height top)) ≤
        ∑ prime ∈ primes with 2 ≤ state prime, term prime := by
      refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_left
        (BoundaryRow.weighted_child big ordered margin small) facts.nonneg)) ?_
      rw [mul_sum, ← sum_neg_distrib]
      apply sum_le_sum
      intro prime member
      obtain ⟨inBand, recurse⟩ := mem_filter.mp member
      have single := child prime inBand
      rw [ite_eq_left recurse] at single
      have weighted := mul_le_mul_of_nonneg_left single (weight_nonneg height prime)
      unfold term rate at *
      linarith only [weighted]
    have close : -(height ^ 2 * exp (-height / 2)) ≤
        ∑ prime ∈ primes with ¬2 ≤ state prime, term prime := by
      refine le_trans (neg_le_neg (small_band enough bottom_pos margin)) ?_
      simp only [not_le]
      rw [← sum_neg_distrib]
      apply sum_le_sum
      intro prime member
      obtain ⟨inBand, boundary⟩ := mem_filter.mp member
      have single := child prime inBand
      rw [ite_eq_right (not_le.mpr boundary)] at single
      simpa only [mul_neg] using mul_le_mul_of_nonneg_left single (weight_nonneg height prime)
    have split := sum_filter_add_sum_filter_not primes (fun prime => 2 ≤ state prime) term
    have compare := mul_le_mul_of_nonneg_left (rate_lower enough ordered (bottom_pos.trans_le ordered))
      facts.nonneg
    have errors := facts.tiny height long
    have main := (abs_le.mp (facts.main long ordered margin upper)).1
    have far := facts.far valid height_eq long upper
    rw [transfer profile upper frame ordered (by linarith)]
    change _ ≤ _ + (∑ prime ∈ primes, term prime) + _
    linarith only [regular, close, split, compare, errors, main, far,
      mul_nonneg facts.nonneg (show 0 ≤ rate height top from (exp_pos _).le)]

theorem main_split (profile : Profile) (upper : Bool) (height : ℝ) {first middle last : ℝ}
    (ordered : first ≤ middle) (fits : middle ≤ last) :
    mainError profile upper height middle last =
      mainError profile upper height first last - mainError profile upper height first middle := by
  have disjoint : Disjoint (band first middle) (band middle last) := by
    refine disjoint_left.mpr fun prime early late => ?_
    exact not_lt_of_ge (mem_band.mp late).2.1 (mem_band.mp early).2.2
  have combined : band first last = band first middle ∪ band middle last := by
    ext prime
    rw [mem_union, mem_band, mem_band, mem_band]
    constructor
    · rintro ⟨isPrime, lower, higher⟩
      rcases lt_or_ge (log (prime : ℕ)) middle with before | after
      · exact Or.inl ⟨isPrime, lower, before⟩
      · exact Or.inr ⟨isPrime, after, higher⟩
    · rintro (⟨isPrime, lower, higher⟩ | ⟨isPrime, lower, higher⟩)
      · exact ⟨isPrime, lower, higher.trans_le fits⟩
      · exact ⟨isPrime, ordered.trans lower, higher⟩
  unfold mainError
  rw [combined, sum_union disjoint]
  ring

theorem Inputs.local_estimates {bottom : ℝ} {balance : Profile}
    (facts : Inputs profile threshold constant) (mesh : Node.Mesh width bottom)
    (high : threshold ≤ bottom) (wide : floorLog (log width) ≤ bottom)
    (unit : ∀ state : ℝ, state ≤ 3 → balance true state = 1)
    (harmonic : ∀ node, Node.Valid width bottom node → ¬node.stopped →
      |Node.row bottom node (Node.value balance) - Node.value balance node| ≤
        constant * Node.noise bottom node) :
    Node.Estimates width bottom profile balance constant := by
  refine ⟨mesh, facts.nonneg, facts.flat, unit, harmonic, ?_, ?_⟩
  all_goals
    intro node valid active
    have large := high.trans (valid.top_le.trans valid.size)
    have cutoff := (floor_mono (facts.high.trans large) valid.height_le).trans wide
    have margin : 2 * bottom ≤ node.height := by linarith [valid.margin active, valid.top_le]
    have relax : rate node.height bottom ≤ Node.noise bottom node :=
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_max_left _ _) (by norm_num))
  · have long : 2 * threshold ≤ node.height := by linarith
    have expense := mul_le_mul_of_nonneg_left
      ((rate_lower (facts.high.trans large) cutoff mesh.positive).trans relax) facts.nonneg
    rw [main_split profile node.upper node.height cutoff valid.top_le]
    refine le_trans (abs_sub _ _) ?_
    linarith only [facts.main long (cutoff.trans valid.top_le) (valid.margin active) node.upper,
      facts.main long cutoff margin node.upper, expense,
      mul_nonneg facts.nonneg (show 0 ≤ Node.noise bottom node from (exp_pos _).le)]
  · exact (neg_le_neg (mul_le_mul_of_nonneg_left relax facts.nonneg)).trans
      (facts.lower valid.frame valid.height_eq large cutoff margin node.upper)

end Jacobsthal.Signed.Boundary
