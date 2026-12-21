-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPrimeWindow
public import JacobsthalBlockCount
public import JacobsthalCoefficient
public import H2ANT.PrimeDistribution.ArithmeticProgressions

@[expose] public section

open Finset Real H2ANT.PrimeDistribution
open scoped Classical

noncomputable section

namespace Jacobsthal.Page

def shift (side : Bool) (value : ℕ) : ℝ := if side then 1 / (value : ℝ) else 0

def lowerEdge (data : EndData) (width : ℕ) (side : Bool) (value : ℕ) :=
  max (floorPoint width) (data.plateLeft width side value - shift side value)

def upperEdge (data : EndData) (width : ℕ) (side : Bool) (value : ℕ) :=
  max (floorPoint width) (data.plateRight width side value - shift side value)

def logWeight (width tail : ℕ) := if floorPoint width < (tail : ℝ) then log tail else 0

theorem logWeight_nonneg (width tail : ℕ) : 0 ≤ logWeight width tail :=
  ite_nonneg (log_natCast_nonneg _) le_rfl

variable {data : EndData} {width value tail : ℕ} {side : Bool} {residue : ℕ → ℕ}
    {part : Finset ℕ}

theorem edge_order (data : EndData) (width : ℕ) (side : Bool) (value : ℕ) :
    lowerEdge data width side value ≤ upperEdge data width side value := by
  refine max_le_max le_rfl (sub_le_sub ?_ le_rfl)
  cases side <;> simp only [EndData.plateLeft, EndData.plateRight, Bool.false_eq_true, ↓reduceIte]
  all_goals
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith [show 0 ≤ (data.denominator : ℝ) * width by positivity]

theorem edge_iff (positive : 0 < data.denominator) (valPos : 0 < value) :
    lowerEdge data width side value < tail ∧ (tail : ℝ) ≤ upperEdge data width side value ↔
      floorPoint width < (tail : ℝ) ∧ inPlate data width side value tail := by
  have reduce (lower upper bottom entry : ℝ) :
      max bottom lower < entry ∧ entry ≤ max bottom upper ↔
        bottom < entry ∧ lower < entry ∧ entry ≤ upper := by
    rw [max_lt_iff, le_max_iff]
    grind
  rw [lowerEdge, upperEdge, reduce, and_congr_right_iff]
  intro _
  cases side with
  | false => simp [shift, inPlate]
  | true =>
    have realPos := Nat.cast_pos (α := ℝ) |>.mpr valPos
    rw [plate_iff positive valPos]
    simp only [EndData.plateLeft, EndData.plateRight, shift, oriented, ↓reduceIte,
      ← sub_div, div_lt_iff₀ realPos, le_div_iff₀ realPos]
    have lower : -(data.numerator : ℝ) - 1 < (tail : ℝ) * value ↔
        -data.numerator - 1 < (tail : ℤ) * value := by norm_cast
    have upper : (tail : ℝ) * value ≤ (data.denominator : ℝ) * width - data.numerator - 1 ↔
        (tail : ℤ) * value ≤ (data.denominator : ℤ) * width - data.numerator - 1 := by norm_cast
    rw [lower, upper, mul_comm (tail : ℤ)]
    omega

def apPrimes (endpoint : ℝ) (modulus number : ℕ) :=
  (Icc 1 ⌊endpoint⌋₊).filter fun prime => prime.Prime ∧ prime ≡ number [MOD modulus]

theorem apPrimes_mem {endpoint : ℝ} {modulus number : ℕ} (nonneg : 0 ≤ endpoint) :
    tail ∈ apPrimes endpoint modulus number ↔
      tail.Prime ∧ tail ≡ number [MOD modulus] ∧ (tail : ℝ) ≤ endpoint := by
  rw [apPrimes, mem_filter, mem_Icc, Nat.le_floor_iff nonneg]
  exact ⟨fun facts => ⟨facts.2.1, facts.2.2, facts.1.2⟩,
    fun facts => ⟨⟨facts.1.one_le, facts.2.2⟩, facts.1, facts.2.1⟩⟩

theorem prime_weight (side : Bool) (positive : 0 < data.denominator)
    (high : exp (90 / 100 * log width) ≤ floorPoint width)
    (member : value ∈ (law data width residue).samples)
    (inside : part ⊆ active data width residue value) :
    (∑ tail ∈ primeSet data width residue side value part, logWeight width tail) =
      thetaAP (upperEdge data width side value) (intersectionMod data part)
        (representative data residue side value part) -
      thetaAP (lowerEdge data width side value) (intersectionMod data part)
        (representative data residue side value part) := by
  let modulus := intersectionMod data part
  let number := representative data residue side value part
  let lower := lowerEdge data width side value
  let upper := upperEdge data width side value
  have first : 0 ≤ lower := (exp_pos _).le.trans (high.trans (le_max_left _ _))
  have order : lower ≤ upper := edge_order ..
  have subset : apPrimes lower modulus number ⊆ apPrimes upper modulus number := by
    intro tail present
    obtain ⟨prime, hits, below⟩ := (apPrimes_mem first).mp present
    exact (apPrimes_mem (first.trans order)).mpr ⟨prime, hits, below.trans order⟩
  have sets : (primeSet data width residue side value part).filter
      (fun tail : ℕ => floorPoint width < (tail : ℝ)) =
      apPrimes upper modulus number \ apPrimes lower modulus number := by
    ext tail
    have classEq : tail ≡ number [MOD modulus] ↔
        (tail : ZMod modulus) = residueClass modulus data residue side value := by
      rw [← ZMod.natCast_eq_natCast_iff]
      exact iff_of_eq (congrArg ((tail : ZMod modulus) = ·) (representative_hit side positive inside))
    have window : lower < tail ∧ (tail : ℝ) ≤ upper ↔
        floorPoint width < (tail : ℝ) ∧ inPlate data width side value tail :=
      edge_iff positive (Nat.pos_of_ne_zero (mem_filter.mp member).2.1)
    rw [mem_filter, mem_primeSet, mem_sdiff, apPrimes_mem (first.trans order),
      apPrimes_mem first, classEq]
    constructor
    · rintro ⟨⟨prime, _, plate, hits⟩, above⟩
      obtain ⟨left, right⟩ := window.mpr ⟨above, plate⟩
      exact ⟨⟨prime, hits, right⟩, fun bad => left.not_ge bad.2.2⟩
    · rintro ⟨⟨prime, hits, right⟩, excluded⟩
      have left : lower < tail := lt_of_not_ge fun bad => excluded ⟨prime, hits, bad⟩
      obtain ⟨above, plate⟩ := window.mp ⟨left, right⟩
      exact ⟨⟨prime, high.trans_lt above, plate, hits⟩, above⟩
  unfold logWeight
  rw [← sum_filter, sets, sum_sdiff_eq_sub subset]
  rfl

end Jacobsthal.Page
