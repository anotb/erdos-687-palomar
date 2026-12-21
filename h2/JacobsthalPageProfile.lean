-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPageChoice
public import JacobsthalPlate
public import JacobsthalLayerSplit

@[expose] public section

open Real Finset Filter H2ANT.DirichletLFunctions
open scoped Classical

noncomputable section

namespace Jacobsthal.Page

def limitAt (width : ℕ) := max 2 (exp (log width ^ (0.4 : ℝ)))

structure Family where
  radius : ℝ
  positive : 0 < radius
  small : radius ≤ 1 / 4
  key : ℕ → Source
  beta : ℕ → ℝ
  picked : ∀ width, Selection (limitAt width) radius (key width) (beta width)

theorem exists_family : Nonempty Family := by
  obtain ⟨radius, positive, small, all⟩ := choose
  have selection (width : ℕ) := all (limitAt width) (le_max_left ..)
  choose key beta picked using selection
  exact ⟨⟨radius, positive, small, key, beta, picked⟩⟩

def law (data : EndData) (width : ℕ) (residue : ℕ → ℕ) : Character.Law where
  pool := (Nat.primesLE data.low).filter fun prime => ¬ prime ∣ data.denominator ∧
    ¬ data.numerator ≡ (data.denominator : ℤ) * residue prime [ZMOD prime]
  primality := fun _ member => Nat.prime_of_mem_primesLE (mem_filter.mp member).1
  cutoff := ⌊exp (log width ^ (0.2 : ℝ))⌋₊

theorem pool_iff (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (prime : ℕ) :
    prime ∈ (law data width residue).pool ↔ prime.Prime ∧ prime ≤ data.low ∧
      ¬ prime ∣ data.denominator ∧
      ¬ data.numerator ≡ (data.denominator : ℤ) * residue prime [ZMOD prime] := by
  simp only [law, mem_filter, Nat.mem_primesLE]
  tauto

def base (data : EndData) (residue : ℕ → ℕ) :=
  Nat.chineseRemainderOfFinset residue id (Nat.primesLE data.low)
    (fun _ member => (Nat.prime_of_mem_primesLE member).ne_zero)
    (fun _ first _ second => (Nat.coprime_primes (Nat.prime_of_mem_primesLE first)
      (Nat.prime_of_mem_primesLE second)).mpr)

theorem base_hits {data : EndData} (residue : ℕ → ℕ) {prime : ℕ} (isPrime : prime.Prime)
    (small : prime ≤ data.low) : (base data residue).val ≡ residue prime [MOD prime] :=
  (base data residue).property prime (Nat.mem_primesLE.mpr ⟨small, isPrime⟩)

def argument (key : Source) (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value : ℕ) :
    ZMod key.1 :=
  (value : ZMod key.1)⁻¹ * (if side then 1 else -1) *
    (data.signedValue (base data residue).val : ZMod key.1)

theorem Family.beta_lt (family : Family) (width : ℕ) : family.beta width < 1 := by
  rcases (family.picked width).choice with none | mark
  · rw [none.2]
    exact zero_lt_one
  obtain ⟨_, _, _, _, _, _, _, upper, _⟩ := mark
  exact upper

def Family.profile (family : Family) (data : EndData) (width : ℕ) (residue : ℕ → ℕ) :
    Character.Profile where
  law := law data width residue
  denominator := data.denominator
  conductor := (family.key width).1
  positiveSign := fun side value => decide ((family.key width).2
    (argument (family.key width) data residue side value) = 1)
  proportion := data.proportions width
  proportion_nonneg := data.proportions_nonneg width
  proportion_sum := data.proportions_sum width
  rate := 1 - family.beta width
  logSize := log width
  exponent_nonneg := mul_nonneg (sub_nonneg.mpr (family.beta_lt width).le) (log_natCast_nonneg _)

theorem Family.gap (family : Family) : ∃ gap : ℝ, 0 < gap ∧
    ∀ (data : EndData) (width : ℕ) (residue : ℕ → ℕ),
      let profile := family.profile data width residue
      0 < profile.conductor → gap / (profile.conductor : ℝ) ^ 2 ≤ profile.rate := by
  obtain ⟨gap, positive, bound⟩ := universal_gap
  exact ⟨gap, positive, fun _ width _ => bound (family.picked width)⟩

theorem Family.params (family : Family) {data : EndData} {width : ℕ} (residue : ℕ → ℕ)
    (shape : data.Parameters width) (high : 16 ≤ log width) :
    data.LayerParams width residue (family.profile data width residue).law := by
  have one : 1 ≤ (width : ℝ) := by
    have pos : 0 < log width := by linarith
    exact (log_pos_iff (Nat.cast_nonneg _)).mp pos |>.le
  exact ⟨shape.toGeometry, shape.reduced, one, rfl, pool_iff data width residue, high⟩

theorem Family.sign_value (family : Family) (data : EndData) (width : ℕ)
    (residue : ℕ → ℕ) (side : Bool) (value : ℕ)
    (present : 0 < (family.key width).1)
    (unit : IsUnit (argument (family.key width) data residue side value)) :
    ((if (family.profile data width residue).positiveSign side value then 1 else -1) : ℂ) =
      (family.key width).2 (argument (family.key width) data residue side value) := by
  rcases (family.picked width).choice with none | mark
  · exact (present.ne' none.1).elim
  obtain ⟨_, _, _, _, real, _⟩ := mark
  have nonzero : (family.key width).2 (argument (family.key width) data residue side value) ≠ 0 :=
    MulChar.apply_ne_zero_iff.mpr unit
  rcases ((isReal_iff_apply_mem _).mp real _).resolve_left nonzero with plus | minus
  · simp [profile, plus]
  · norm_num [profile, minus]

end Jacobsthal.Page
