-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCoefficient

@[expose] public section

open Finset H2ANT.DirichletLFunctions
open scoped Classical

namespace Jacobsthal.Page

private theorem recover_source {modulus : ℕ} {chi : DirichletCharacter ℂ modulus}
    {key : Source} (divides : key.1 ∣ modulus) (equal : source chi = key) :
    chi = key.2.changeLevel divides := by
  subst key
  exact chi.changeLevel_primitiveCharacter.symm

theorem Family.principal_ne (family : Family) (width : ℕ) (modulus : ℕ) [NeZero modulus] :
    source (1 : DirichletCharacter ℂ modulus) ≠ family.key width := by
  intro equal
  have one : (family.key width).1 = 1 := by
    rw [← equal]
    exact DirichletCharacter.conductor_one
  rcases (family.picked width).choice with empty | marked
  · exact Nat.zero_ne_one (empty.1.symm.trans one)
  · obtain ⟨_, large, _⟩ := marked
    omega

theorem Family.induced_sum (family : Family) (width : ℕ) {modulus number : ℕ} [NeZero modulus]
    (bounded : (modulus : ℝ) ≤ limitAt width) (coprime : Nat.Coprime number modulus) :
    (∑ chi : DirichletCharacter ℂ modulus, if source chi = family.key width then
      star (chi number) else 0) = (family.symbol width modulus number : ℂ) := by
  unfold Family.symbol
  by_cases divides : (family.key width).1 ∣ modulus
  · rw [ite_eq_left divides]
    rcases (family.picked width).choice with empty | marked
    · rw [empty.1] at divides
      exact (NeZero.ne modulus (Nat.eq_zero_of_zero_dvd divides)).elim
    obtain ⟨inst, _, _, _, real, nonprincipal, half, right, inside, zero⟩ := marked
    let lifted : DirichletCharacter ℂ modulus := (family.key width).2.changeLevel divides
    have nontrivial : lifted ≠ 1 := fun equal =>
      nonprincipal ((DirichletCharacter.changeLevel_eq_one_iff divides).mp equal)
    have transfer := (LFunction_changeLevel_strip_zero_order divides (family.key width).2
      (s := (family.beta width : ℂ)) (by simpa using
        (show 0 < family.beta width by linarith only [half])) right).1.mpr zero
    have matchKey := ((family.picked width).locate bounded nontrivial inside transfer).1
    have evaluation : lifted number = (family.key width).2 number := by
      simpa only [Int.cast_natCast] using (family.key width).2.changeLevel_eq_cast_of_dvd'
        divides (Nat.isCoprime_iff_coprime.mpr coprime)
    rw [sum_eq_single_of_mem lifted (mem_univ _)]
    · rw [ite_eq_left matchKey, evaluation]
      exact Complex.ext rfl (by simp [real (number : ZMod (family.key width).1)])
    · intro other _ different
      exact ite_eq_right (fun equal => different (recover_source divides equal))
  · rw [ite_eq_right divides, Complex.ofReal_zero]
    refine sum_eq_zero fun chi _ => ite_eq_right ?_
    intro equal
    apply divides
    rw [← equal]
    exact chi.conductor_dvd_level

end Jacobsthal.Page
