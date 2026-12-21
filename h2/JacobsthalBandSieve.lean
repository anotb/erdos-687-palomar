-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalParseval
public import JacobsthalFarey

@[expose] public section

open Finset AnalyticNumberTheory.SieveMethods

noncomputable section

namespace Jacobsthal.Spectrum

open Signed.Boundary

def along (origin step prime point : ℕ) := (origin + step * point) % prime

theorem same_class {prime step : ℕ} (unit : prime.Coprime step) (origin left right : ℕ) :
    along origin step prime left = along origin step prime right ↔
      (left + 1) % prime = (right + 1) % prime := by
  change origin + step * left ≡ origin + step * right [MOD prime] ↔
    left + 1 ≡ right + 1 [MOD prime]
  exact ⟨fun same => (Nat.ModEq.cancel_left_of_coprime unit
    (Nat.ModEq.add_left_cancel' origin same)).add_right 1,
    fun same => ((Nat.ModEq.add_right_cancel' 1 same).mul_left step).add_left origin⟩

theorem shift_sum {Scalar : Type} [AddCommMonoid Scalar] (length : ℕ) (test : ℕ → Scalar) :
    (∑ point ∈ Ioc 0 length, test point) = ∑ point ∈ range length, test (point + 1) := by
  symm
  refine sum_bij' (fun point _ => point + 1) (fun point _ => point - 1) ?_ ?_ ?_ ?_ ?_
  · intro point inside
    exact mem_Ioc.mpr ⟨Nat.succ_pos _, mem_range.mp inside⟩
  · intro point inside
    obtain ⟨low, high⟩ := mem_Ioc.mp inside
    exact mem_range.mpr (by omega)
  · exact fun _ _ => Nat.add_sub_cancel _ _
  · exact fun _ inside => Nat.sub_add_cancel (mem_Ioc.mp inside).1
  exact fun _ _ => rfl

def shifted (weight : ℕ → ℝ) (point : ℕ) : ℂ := weight (point - 1)

theorem shifted_energy (weight : ℕ → ℝ) (length : ℕ) :
    (∑ point ∈ Ioc 0 length, ‖shifted weight point‖ ^ 2) =
      ∑ point ∈ range length, weight point ^ 2 := by
  rw [shift_sum]
  simp only [shifted, Nat.add_sub_cancel, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem shifted_parseval (weight : ℕ → ℝ) (origin length : ℕ) {step prime : ℕ}
    (isPrime : prime.Prime) (unit : prime.Coprime step) :
    (prime : ℝ) * (∑ label ∈ range prime,
      centered (range length) (along origin step prime) weight prime label ^ 2) =
      ∑ freq ∈ (range prime).filter (fun freq => Nat.Coprime freq prime),
        ‖trigPoly (shifted weight) 0 length ((freq : ℝ) / prime)‖ ^ 2 := by
  let moved := fun point : ℕ => (point + 1) % prime
  have same (label : ℕ) :
      centered (range length) moved weight prime label =
      centered (Ioc 0 length) (fun point => point % prime) (fun point => weight (point - 1)) prime label := by
    simp only [centered, classSum, sum_filter, shift_sum, moved, Nat.add_sub_cancel]
  rw [variance_congr (points := range length) (coord := along origin step prime)
    (other := moved) weight isPrime.pos (fun _ _ => Nat.mod_lt _ isPrime.pos)
    (fun _ _ => Nat.mod_lt _ isPrime.pos) (fun left _ right _ => same_class unit origin left right)]
  simp_rw [same]
  rw [prime_parseval _ _ isPrime]
  simp only [poly, trigPoly, shifted, zero_add]

theorem affine_large_sieve (weight : ℕ → ℝ) (origin : ℕ) {step length start : ℕ}
    (positive : 0 < start) (short : length ≤ start ^ 2)
    (unit : ∀ prime ∈ block start, Nat.Coprime prime step) :
    (∑ prime ∈ block start, (prime : ℝ) * ∑ label ∈ range prime,
      centered (range length) (along origin step prime) weight prime label ^ 2) ≤
      (fareyFactor * (start : ℝ) ^ 2) * ∑ point ∈ range length, weight point ^ 2 := by
  rw [← shifted_energy]
  refine le_trans (le_of_eq ?_) (frequencies (shifted weight) positive short)
  exact sum_congr rfl fun prime member => shifted_parseval weight origin length
    (mem_block.mp member).2.2 (unit prime member)

end Jacobsthal.Spectrum
