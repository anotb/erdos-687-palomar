-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalLinePaths

@[expose] public section

open Real

namespace Jacobsthal.Grid

theorem reduce_intercept {numerator : ℤ} {denom span root : ℕ}
    (pos : 0 < denom) (small : denom ≤ span) (bound : numerator.natAbs ≤ 2 * span * root) :
    ∃ center : ℚ, center.den ≤ span ∧ center.num.natAbs ≤ 2 * span * root ∧
      ∀ (prime value : ℕ), prime.Prime → span < prime →
        numerator ≡ (denom : ℤ) * value [ZMOD prime] →
        center.num ≡ (center.den : ℤ) * value [ZMOD prime] := by
  let center := Rat.divInt numerator (denom : ℤ)
  obtain ⟨factor, numEq, denEq⟩ := Rat.num_den_mk (q := center) (n := numerator)
    (Int.natCast_ne_zero.mpr pos.ne') rfl
  have size := congrArg Int.natAbs denEq
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at size
  have factorPos : 0 < factor.natAbs := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact pos.ne' (by rw [size, zero, Nat.zero_mul])
  have factorSmall : factor.natAbs ≤ denom := by
    rw [size]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero center.den_nz)
  refine ⟨center, ?_, ?_, ?_⟩
  · refine le_trans ?_ small
    rw [size]
    exact Nat.le_mul_of_pos_left _ factorPos
  · refine le_trans ?_ bound
    rw [numEq, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ factorPos
  · intro prime value isPrime large residue
    have coprime := Nat.coprime_of_lt_prime factorPos.ne'
      ((factorSmall.trans small).trans_lt large) isPrime
    rw [numEq, denEq, mul_assoc] at residue
    have reduced := Int.ModEq.cancel_left_div_gcd (Int.natCast_pos.mpr isPrime.pos) residue
    rw [Int.gcd_def, Int.natAbs_natCast, coprime.gcd_eq_one, Int.ofNat_one, Int.ediv_one] at reduced
    exact reduced

end Jacobsthal.Grid
