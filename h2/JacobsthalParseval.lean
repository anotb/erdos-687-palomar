-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPhase
public import JacobsthalClassEnergy

@[expose] public section

open Finset AnalyticNumberTheory.SieveMethods
open scoped ComplexConjugate

noncomputable section

namespace Jacobsthal.Spectrum

def poly (points : Finset ℕ) (weight : ℕ → ℝ) (prime freq : ℕ) :=
  ∑ point ∈ points, (weight point : ℂ) * e ((freq : ℝ) / prime * point)

private theorem poly_square (points : Finset ℕ) (weight : ℕ → ℝ) (prime freq : ℕ) :
    ((‖poly points weight prime freq‖ ^ 2 : ℝ) : ℂ) =
      ∑ left ∈ points, ∑ right ∈ points, ((weight left : ℂ) * weight right) *
        (e ((freq : ℝ) / prime * left) * star (e ((freq : ℝ) / prime * right))) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, poly, map_sum, sum_mul_sum]
  refine sum_congr rfl fun left _ => sum_congr rfl fun right _ => ?_
  rw [map_mul, Complex.conj_ofReal, Complex.star_def]
  ring

theorem parseval (points : Finset ℕ) (weight : ℕ → ℝ) {prime : ℕ} (pos : 0 < prime) :
    (∑ freq ∈ range prime, ‖poly points weight prime freq‖ ^ 2) =
      prime * collision points (fun point => point % prime) weight := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [poly_square]
  unfold collision
  rw [sum_comm, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun left _ => ?_
  rw [sum_comm, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun right _ => ?_
  rw [← mul_sum, e_orthogonal pos left right]
  split <;> simp [mul_comm]

private theorem split_zero {prime : ℕ} (isPrime : prime.Prime) :
    range prime = insert 0 ((range prime).filter fun freq => Nat.Coprime freq prime) := by
  ext freq
  rw [mem_insert, mem_filter, mem_range, Nat.coprime_comm, isPrime.coprime_iff_not_dvd]
  constructor
  · intro inside
    by_cases zero : freq = 0
    · exact Or.inl zero
    exact Or.inr ⟨inside, fun divides =>
      inside.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero zero) divides)⟩
  rintro (rfl | ⟨inside, _⟩)
  · exact isPrime.pos
  exact inside

theorem prime_parseval (points : Finset ℕ) (weight : ℕ → ℝ) {prime : ℕ} (isPrime : prime.Prime) :
    (prime : ℝ) * (∑ label ∈ range prime,
      centered points (fun point => point % prime) weight prime label ^ 2) =
      ∑ freq ∈ (range prime).filter (fun freq => Nat.Coprime freq prime),
        ‖poly points weight prime freq‖ ^ 2 := by
  have fresh : 0 ∉ (range prime).filter (fun freq => Nat.Coprime freq prime) := by
    intro member
    exact (isPrime.coprime_iff_not_dvd.mp (mem_filter.mp member).2.symm) (dvd_zero _)
  have dc : poly points weight prime 0 = ((∑ point ∈ points, weight point : ℝ) : ℂ) := by
    simp [poly, e_zero]
  have total := parseval points weight isPrime.pos
  rw [split_zero isPrime, sum_insert fresh, dc, Complex.norm_real, Real.norm_eq_abs, sq_abs] at total
  rw [variance weight isPrime.pos (fun point _ => Nat.mod_lt point isPrime.pos), ← total]
  ring

end Jacobsthal.Spectrum
