-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBase
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

namespace Jacobsthal

def EveryInterval (modulus width : ℕ) : Prop :=
  ∀ start : ℤ, ∃ point : ℕ, point < width ∧ Int.gcd (start + point) modulus = 1

noncomputable def gap (modulus : ℕ) := sInf {width | EveryInterval modulus width}

theorem everyInterval_iff {modulus width : ℕ} (nonzero : modulus ≠ 0) :
    EveryInterval modulus width ↔
      ∀ start : ℕ, ∃ point < width, Nat.Coprime (start + point) modulus := by
  constructor
  · intro every start
    obtain ⟨point, small, relativelyPrime⟩ := every start
    rw [← Int.natCast_add] at relativelyPrime
    exact ⟨point, small, relativelyPrime⟩
  intro every start
  let reduced := (start % (modulus : ℤ)).toNat
  obtain ⟨point, small, relativelyPrime⟩ := every reduced
  have same : (↑(reduced + point) : ℤ) ≡ start + point [ZMOD modulus] := by
    rw [Int.natCast_add]
    apply Int.ModEq.add_right
    unfold reduced
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast nonzero))]
    exact Int.mod_modEq _ _
  refine ⟨point, small, ?_⟩
  rw [← Int.gcd_emod, ← show (↑(reduced + point) : ℤ) % modulus = (start + point) % modulus from same,
    Int.gcd_emod]
  exact relativelyPrime

theorem gap_spec {modulus : ℕ} (nonzero : modulus ≠ 0) : EveryInterval modulus (gap modulus) := by
  have witness := elementary_upper modulus.primeFactors.card modulus nonzero le_rfl
  exact Nat.sInf_mem (s := {width | EveryInterval modulus width})
    ⟨_, (everyInterval_iff nonzero).mpr witness⟩

theorem gap_le_iff {modulus width : ℕ} (nonzero : modulus ≠ 0) :
    gap modulus ≤ width ↔ EveryInterval modulus width := by
  constructor
  · intro bound start
    obtain ⟨point, small, relativelyPrime⟩ := gap_spec nonzero start
    exact ⟨point, small.trans_le bound, relativelyPrime⟩
  · exact fun every ↦ Nat.sInf_le (s := {width | EveryInterval modulus width}) every

def gapValues (budget : ℕ) : Set ℕ :=
  {value | ∃ modulus : ℕ, modulus ≠ 0 ∧ modulus.primeFactors.card ≤ budget ∧ value = gap modulus}

theorem jacobsthal_max (budget : ℕ) : IsGreatest (gapValues budget) (jacobsthal budget) := by
  have upper : ∀ modulus : ℕ, modulus ≠ 0 → modulus.primeFactors.card ≤ budget →
      gap modulus ≤ jacobsthal budget := fun modulus nonzero size ↦
    (gap_le_iff nonzero).mpr ((everyInterval_iff nonzero).mpr
      (jacobsthal_spec budget modulus nonzero size))
  refine ⟨?_, ?_⟩
  · have positive : 0 < jacobsthal budget := by
      obtain ⟨point, small, _⟩ := jacobsthal_spec budget 1 one_ne_zero (by simp) 0
      omega
    have fails : ¬ Uniform budget (jacobsthal budget - 1) := fun every ↦
      (show jacobsthal budget - 1 < jacobsthal budget by omega).not_ge
        (jacobsthal_le_iff.mpr every)
    unfold Uniform at fails
    push Not at fails
    obtain ⟨modulus, nonzero, size, start, obstruction⟩ := fails
    refine ⟨modulus, nonzero, size, le_antisymm ?_ (upper modulus nonzero size)⟩
    by_contra! short
    obtain ⟨point, small, relativelyPrime⟩ := (everyInterval_iff nonzero).mp (gap_spec nonzero) start
    exact obstruction point (by omega) relativelyPrime
  · rintro value ⟨modulus, nonzero, size, rfl⟩
    exact upper modulus nonzero size

theorem jacobsthal_eq_sup (budget : ℕ) : jacobsthal budget = sSup (gapValues budget) :=
  (jacobsthal_max budget).csSup_eq.symm

end Jacobsthal
