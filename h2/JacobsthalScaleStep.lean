-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBuchstab

@[expose] public section

open Finset
open scoped Classical

namespace Jacobsthal.Buchstab

structure Frame where
  origin : ℕ
  divisor : ℕ
  width : ℕ
  residue : ℕ → ℕ

namespace Frame

def root (width : ℕ) (residue : ℕ → ℕ) : Frame := ⟨0, 1, width, residue⟩

noncomputable def step (frame : Frame) (prime : ℕ) : Frame :=
  ⟨frame.origin + frame.divisor * (frame.residue prime % prime), frame.divisor * prime,
    childWidth frame.width frame.residue prime, inherited frame.residue prime⟩

noncomputable def run (frame : Frame) (primes : List ℕ) : Frame := primes.foldl step frame

structure Valid (frame : Frame) (total : ℕ) : Prop where
  reduced : frame.origin < frame.divisor
  fits : ∀ point, point < frame.width ↔ frame.origin + frame.divisor * point < total

theorem root_valid (width : ℕ) (residue : ℕ → ℕ) : (root width residue).Valid width :=
  ⟨Nat.zero_lt_one, fun point => by simp [root]⟩

theorem step_coord (frame : Frame) (prime point : ℕ) :
    (frame.step prime).origin + (frame.step prime).divisor * point =
      frame.origin + frame.divisor * liftPoint frame.residue prime point := by
  simp only [step, liftPoint, mul_add, mul_assoc, add_assoc]

variable {frame : Frame} {total : ℕ}

theorem Valid.step (valid : frame.Valid total) {prime : ℕ} (positive : 0 < prime) :
    (frame.step prime).Valid total := by
  constructor
  · have next := Nat.mul_le_mul_left frame.divisor
      (show frame.residue prime % prime + 1 ≤ prime from Nat.mod_lt _ positive)
    rw [Nat.mul_succ] at next
    change frame.origin + frame.divisor * (frame.residue prime % prime) < frame.divisor * prime
    have reduced := valid.reduced
    omega
  · intro point
    rw [step_coord, ← valid.fits]
    exact child_fits frame.width frame.residue prime positive point

theorem run_cons (frame : Frame) (prime : ℕ) (primes : List ℕ) :
    frame.run (prime :: primes) = (frame.step prime).run primes := rfl

theorem run_divisor (frame : Frame) (primes : List ℕ) :
    (frame.run primes).divisor = frame.divisor * primes.prod := by
  induction primes generalizing frame with
  | nil => simp [run]
  | cons prime primes previous =>
    rw [run_cons, previous, List.prod_cons]
    exact Nat.mul_assoc _ _ _

theorem Valid.run (valid : frame.Valid total) {primes : List ℕ}
    (primality : ∀ prime ∈ primes, Nat.Prime prime) : (frame.run primes).Valid total := by
  induction primes generalizing frame with
  | nil => exact valid
  | cons prime primes previous =>
    rw [run_cons]
    exact previous (valid.step (primality prime List.mem_cons_self).pos)
      (fun other member => primality other (List.mem_cons_of_mem _ member))

theorem run_root (width : ℕ) (residue : ℕ → ℕ) {primes : List ℕ}
    (primality : ∀ prime ∈ primes, Nat.Prime prime) :
    ((root width residue).run primes).Valid width ∧
      ((root width residue).run primes).divisor = primes.prod := by
  exact ⟨(root_valid width residue).run primality, by rw [run_divisor]; simp [root]⟩

theorem Valid.width_bounds (valid : frame.Valid total) (positive : 0 < total) :
    (total - 1) / frame.divisor ≤ frame.width ∧
      frame.width ≤ (total - 1) / frame.divisor + 1 := by
  have divisorPos : 0 < frame.divisor := (Nat.zero_le _).trans_lt valid.reduced
  constructor
  · by_contra! short
    have inside := (Nat.le_div_iff_mul_le divisorPos).mp
      (show frame.width + 1 ≤ (total - 1) / frame.divisor from short)
    rw [Nat.succ_mul, Nat.mul_comm frame.width] at inside
    have outside := (valid.fits frame.width).not.mp (lt_irrefl _)
    have reduced := valid.reduced
    omega
  · let last := (total - 1) / frame.divisor + 1
    have beyond := (Nat.div_lt_iff_lt_mul divisorPos).mp
      (show (total - 1) / frame.divisor < last from Nat.lt_succ_self _)
    rw [Nat.mul_comm last] at beyond
    exact le_of_not_gt fun longer => by
      have inside := (valid.fits last).mp longer
      omega

end Frame

theorem survivors_mono {short long relaxed strict : ℕ} (residue : ℕ → ℕ)
    (fits : short ≤ long) (weaker : relaxed ≤ strict) :
    survivors short residue strict ⊆ survivors long residue relaxed := by
  intro point member
  obtain ⟨inside, avoids⟩ := mem_filter.mp member
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp inside).trans_le fits),
    fun small isPrime below => avoids small isPrime (below.trans_le weaker)⟩

theorem survivors_truncate {actual cut relaxed strict : ℕ} (residue : ℕ → ℕ)
    (near : actual ≤ cut + 1) (weaker : relaxed ≤ strict) :
    (survivors actual residue strict).card ≤ (survivors cut residue relaxed).card + 1 := by
  have included : survivors actual residue strict ⊆ insert cut (survivors cut residue relaxed) := by
    intro point member
    obtain ⟨inside, avoids⟩ := mem_filter.mp member
    have below := mem_range.mp inside
    by_cases same : point = cut
    · exact mem_insert.mpr (Or.inl same)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),
      fun small isPrime low => avoids small isPrime (low.trans_le weaker)⟩)
  exact (card_le_card included).trans (card_insert_le _ _)

theorem Frame.Valid.survivor_bounds {frame : Frame} {total relaxed strict : ℕ}
    (valid : frame.Valid total) (positive : 0 < total) (weaker : relaxed ≤ strict) :
    (survivors ((total - 1) / frame.divisor) frame.residue strict).card ≤
      (survivors frame.width frame.residue strict).card ∧
    (survivors frame.width frame.residue strict).card ≤
      (survivors ((total - 1) / frame.divisor) frame.residue relaxed).card + 1 := by
  obtain ⟨fits, near⟩ := valid.width_bounds positive
  exact ⟨card_le_card (survivors_mono _ fits le_rfl), survivors_truncate _ near weaker⟩

theorem Frame.run_truncate {width relaxed strict : ℕ} (residue : ℕ → ℕ) {primes : List ℕ}
    (positive : 0 < width) (primality : ∀ prime ∈ primes, Nat.Prime prime)
    (weaker : relaxed ≤ strict) :
    let frame := (root width residue).run primes
    let cut := (width - 1) / primes.prod
    cut ≤ frame.width ∧ frame.width ≤ cut + 1 ∧
      (survivors frame.width frame.residue strict).card ≤
        (survivors cut frame.residue relaxed).card + 1 := by
  obtain ⟨valid, product⟩ := run_root width residue primality
  have sizes := valid.width_bounds positive
  rw [product] at sizes
  exact ⟨sizes.1, sizes.2, survivors_truncate _ sizes.2 weaker⟩

end Jacobsthal.Buchstab
