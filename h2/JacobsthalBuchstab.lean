-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalRoot

@[expose] public section

open Finset
open scoped Classical

namespace Jacobsthal.Buchstab

variable (width : ℕ) (residue : ℕ → ℕ) (prime : ℕ)

noncomputable def survivors (bound : ℕ) : Finset ℕ :=
  (range width).filter fun point ↦ ∀ small : ℕ, small.Prime → small < bound →
    point % small ≠ residue small % small

def childWidth : ℕ :=
  width / prime + if residue prime % prime < width % prime then 1 else 0

def liftPoint (point : ℕ) := residue prime % prime + prime * point

theorem child_fits (positive : 0 < prime) (point : ℕ) :
    point < childWidth width residue prime ↔ liftPoint residue prime point < width := by
  have split := Nat.div_add_mod width prime
  have reduced := Nat.mod_lt (residue prime) positive
  have remain := Nat.mod_lt width positive
  unfold childWidth liftPoint
  rcases lt_trichotomy point (width / prime) with before | equal | after
  · have earlier := Nat.mul_le_mul_left prime (show point + 1 ≤ width / prime from before)
    rw [Nat.mul_succ] at earlier
    split <;> omega
  · subst point
    split <;> omega
  · have later := Nat.mul_le_mul_left prime (show width / prime + 1 ≤ point from after)
    rw [Nat.mul_succ] at later
    split <;> omega

theorem lift_inverse (positive : 0 < prime) (point : ℕ) :
    liftPoint residue prime point / prime = point := by
  rw [liftPoint, Nat.add_mul_div_left _ _ positive,
    Nat.div_eq_of_lt (Nat.mod_lt _ positive), zero_add]

theorem inherited_exists (isPrime : prime.Prime) (small : ℕ) (smaller : small.Prime) (below : small < prime) :
    ∃ label, liftPoint residue prime label ≡ residue small [MOD small] := by
  let base := residue prime % prime
  have coprime := (Nat.coprime_primes isPrime smaller).mpr below.ne'
  obtain ⟨label, _, congruent⟩ := Nat.exists_mul_mod_eq_of_coprime
    (offset base small + residue small) coprime smaller.ne_zero
  have zero : small ∣ base + offset base small := (offset_spec smaller.pos).mp rfl
  have same : prime * label ≡ offset base small + residue small [MOD small] := congruent
  refine ⟨label, (same.add_left base).trans ?_⟩
  rw [← add_assoc]
  simpa only [zero_add] using zero.modEq_zero_nat.add_right (residue small)

noncomputable def inherited (small : ℕ) : ℕ :=
  if existsRoot : ∃ label, liftPoint residue prime label ≡ residue small [MOD small]
  then existsRoot.choose else 0

theorem inherited_iff (isPrime : prime.Prime) (small : ℕ) (smaller : small.Prime)
    (below : small < prime) (point : ℕ) :
    liftPoint residue prime point % small = residue small % small ↔
      point % small = inherited residue prime small % small := by
  have coprime := (Nat.coprime_primes smaller isPrime).mpr below.ne
  have existsRoot := inherited_exists residue prime isPrime small smaller below
  have root : liftPoint residue prime (inherited residue prime small) ≡ residue small [MOD small] := by
    rw [inherited, dite_eq_left existsRoot]
    exact existsRoot.choose_spec
  change liftPoint residue prime point ≡ residue small [MOD small] ↔
    point ≡ inherited residue prime small [MOD small]
  constructor
  · intro same
    exact Nat.ModEq.cancel_left_of_coprime coprime
      (Nat.ModEq.add_left_cancel' (residue prime % prime) (same.trans root.symm))
  · intro same
    exact ((same.mul_left prime).add_left _).trans root

theorem projection_eq (isPrime : prime.Prime) :
    fiberProjection (survivors width residue prime) residue prime =
      survivors (childWidth width residue prime) (inherited residue prime) prime := by
  ext point
  constructor
  · intro member
    obtain ⟨original, selected, rfl⟩ := mem_image.mp member
    obtain ⟨present, chosen⟩ := mem_filter.mp selected
    obtain ⟨inside, avoids⟩ := mem_filter.mp present
    have reconstruct : liftPoint residue prime (original / prime) = original := by
      rw [liftPoint, ← chosen, Nat.mod_add_div]
    refine mem_filter.mpr ⟨mem_range.mpr ((child_fits width residue prime isPrime.pos _).mpr
      (by rw [reconstruct]; exact mem_range.mp inside)), ?_⟩
    intro small smaller below hit
    have same := (inherited_iff residue prime isPrime small smaller below _).mpr hit
    rw [reconstruct] at same
    exact avoids small smaller below same
  · intro member
    obtain ⟨inside, avoids⟩ := mem_filter.mp member
    refine mem_image.mpr ⟨liftPoint residue prime point, mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((child_fits width residue prime isPrime.pos point).mp (mem_range.mp inside)),
      ?_⟩, ?_⟩, lift_inverse residue prime isPrime.pos point⟩
    · intro small smaller below hit
      exact avoids small smaller below ((inherited_iff residue prime isPrime small smaller below _).mp hit)
    · rw [liftPoint, Nat.add_mul_mod_self_left, Nat.mod_mod]

noncomputable def removed : ℕ := if prime.Prime then
    (survivors (childWidth width residue prime) (inherited residue prime) prime).card else 0

theorem increment : (survivors width residue (prime + 1)).card + removed width residue prime =
    (survivors width residue prime).card := by
  have next : survivors width residue (prime + 1) = (survivors width residue prime).filter
      (fun point ↦ ¬ (prime.Prime ∧ point % prime = residue prime % prime)) := by
    ext point
    simp only [survivors, mem_filter]
    constructor
    · rintro ⟨inside, avoids⟩
      exact ⟨⟨inside, fun small smaller below ↦ avoids small smaller (by omega)⟩,
        fun ⟨isPrime, hits⟩ ↦ avoids prime isPrime (by omega) hits⟩
    · rintro ⟨⟨inside, avoids⟩, extra⟩
      refine ⟨inside, fun small smaller below ↦ ?_⟩
      rcases (Nat.lt_succ_iff.mp below).eq_or_lt with same | before
      · subst small
        exact fun hits ↦ extra ⟨smaller, hits⟩
      · exact avoids small smaller before
  rw [next, removed]
  by_cases isPrime : prime.Prime
  · rw [ite_eq_left isPrime, ← projection_eq width residue prime isPrime, fiberProjection_card, add_comm]
    simp only [isPrime, true_and, forbiddenFiber]
    exact card_filter_add_card_filter_not ..
  · simp [isPrime]

theorem first_hit {lower upper : ℕ} (ordered : lower ≤ upper) :
    (survivors width residue lower).card = (survivors width residue upper).card +
      ∑ prime ∈ Ico lower upper, removed width residue prime := by
  induction upper, ordered using Nat.le_induction with
  | base => simp
  | succ upper ordered induction =>
    rw [induction, sum_Ico_succ_top ordered, ← increment width residue upper]
    omega

theorem at_root : rootSet width residue = survivors width residue ⌈√(width : ℝ)⌉₊ := by
  ext point
  simp only [rootSet, survivors, mem_filter, Nat.lt_ceil]

end Jacobsthal.Buchstab
