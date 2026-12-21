-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalShortVector
public import JacobsthalDominant
public import JacobsthalGapScale
public import JacobsthalSpaced

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Grid

open Signed Signed.Boundary

def aligned (residue : ℕ → ℕ) (span divisor : ℕ) (center : ℚ) : Prop :=
  ∀ prime : ℕ, prime.Prime → span < prime → prime ∣ divisor →
    center.num ≡ (center.den : ℤ) * residue prime [ZMOD prime]

def compact (root span : ℕ) (center : ℚ) : Prop :=
  center.den ≤ span ∧ center.num.natAbs ≤ 2 * span * root

def toll (constant : ℝ) (root span : ℕ) :=
  constant * log root ^ 2 * (1 / (root : ℝ) ^ (0.9 : ℝ) + (1 + log (root + 1 : ℕ)) / span)

variable {paths : Samples} {root span : ℕ} {residue : ℕ → ℕ} {epsilon constant : ℝ}

def placed (located : Located paths root residue epsilon) (point : paths.Space) : Point :=
  (paths.value point, located.origin point)

theorem close_center (located : Located paths root residue epsilon)
    {line : ℝ × ℝ} {left right : paths.Space}
    (positive : 0 < span) (first : onGraph line (placed located left))
    (last : onGraph line (placed located right)) (order : paths.value left < paths.value right)
    (same : major line (placed located left) / span = major line (placed located right) / span) :
    ∃ center : ℚ, compact root span center ∧
      ∀ point, onGraph line (placed located point) → aligned residue span (paths.value point) center := by
  obtain ⟨horizontal, vertical⟩ := major_close positive first last same
  obtain ⟨center, low, high, congruent⟩ := short_vector first last order
    ((located.affine left).reduced.le.trans (located.fits left)) (located.fits left) horizontal vertical
  refine ⟨center, ⟨low, high⟩, fun point hit prime isPrime above divides => ?_⟩
  have original := (located.affine point).hits prime isPrime divides 0
  rw [mul_zero, add_zero] at original
  have lifted : (located.origin point : ℤ) ≡ (residue prime : ℤ) [ZMOD prime] :=
    Int.natCast_modEq_iff.mpr original
  exact (congruent _ hit prime isPrime above divides).trans (lifted.mul_left (center.den : ℤ))

theorem intercept (located : Located paths root residue epsilon)
    (positive : 0 < span) (rootPos : 0 < (root : ℝ)) (pos : 0 < constant)
    (unique : Function.Injective paths.value)
    (atoms : ∀ point, (root : ℝ) ^ (0.9 : ℝ) ≤ paths.value point ∧
      paths.law.weight point ≤ constant * log root ^ 2 / paths.value point)
    (line : ℝ × ℝ) :
    ∃ center : ℚ, compact root span center ∧
      paths.law.prob (fun point => onGraph line (placed located point) ∧
        ¬ aligned residue span (paths.value point) center) ≤ toll constant root span := by
  have cost : 0 ≤ toll constant root span := by
    have nonneg := log_nonneg (Nat.one_le_cast.mpr (Nat.succ_pos root) : (1 : ℝ) ≤ (root + 1 : ℕ))
    unfold toll
    positivity
  let active := fun point => onGraph line (placed located point)
  let points := univ.filter active
  let coord := fun point => major line (placed located point)
  by_cases separated : Set.InjOn (fun point => coord point / span) ↑points
  · refine ⟨0, ⟨by simpa using (show 1 ≤ span from positive), by simp⟩, ?_⟩
    have fits (point : paths.Space) (_inside : point ∈ points) :
        coord point ≤ paths.value point ∧ paths.value point ≤ root := by
      refine ⟨?_, located.fits point⟩
      unfold coord major placed
      split
      · exact le_rfl
      exact (located.affine point).reduced.le
    have small := spaced_sum points paths.value coord positive (rpow_pos_of_pos rootPos (0.9 : ℝ))
      (fun point _ => (atoms point).1) fits separated
    refine (paths.law.mono (right := active) (fun _ found => found.1)).trans ?_
    calc
      _ = ∑ point ∈ points, paths.law.weight point := by
        simp only [Paths.Law.prob, points, sum_filter]
      _ ≤ constant * log root ^ 2 * ∑ point ∈ points, 1 / (paths.value point : ℝ) := by
        rw [mul_sum]
        exact sum_le_sum fun point _ => by rw [mul_one_div]; exact (atoms point).2
      _ ≤ _ := mul_le_mul_of_nonneg_left small (by positivity)
  have close : ∃ center : ℚ, compact root span center ∧
      ∀ point, active point → aligned residue span (paths.value point) center := by
    by_contra absent
    apply separated
    intro left inside right within same
    have first := (mem_filter.mp inside).2
    have last := (mem_filter.mp within).2
    rcases lt_trichotomy (paths.value left) (paths.value right) with lower | equal | higher
    · exact False.elim (absent (close_center located positive first last lower same))
    · exact unique equal
    exact False.elim (absent (close_center located positive last first higher same.symm))
  obtain ⟨center, short, allHit⟩ := close
  refine ⟨center, short, le_trans ?_ cost⟩
  apply sum_nonpos
  intro point _
  split
  · rename_i failed
    exact False.elim (failed.2 (allHit point failed.1))
  exact le_rfl

theorem centers (located : Located paths root residue epsilon)
    (rootPos : 0 < (root : ℝ)) (pos : 0 < constant) (unique : Function.Injective paths.value)
    (atoms : ∀ point, (root : ℝ) ^ (0.9 : ℝ) ≤ paths.value point ∧
      paths.law.weight point ≤ constant * log root ^ 2 / paths.value point) :
    ∃ pool : Finset ℚ, (pool.card : ℝ) ≤ exp (exp (0.03 * log (log root))) ∧
      (∀ center ∈ pool, compact root (gapSpan root) center) ∧
      paths.law.prob (fun point =>
        ¬ ∃ center ∈ pool, aligned residue (gapSpan root) (paths.value point) center) <
        epsilon + gapCost constant root := by
  have positive : 0 < gapSpan root := (Denominator.expFloor_bounds (by positivity)).1
  choose candidate short payment using intercept located positive rootPos pos unique atoms
  let pool := located.lines.image candidate
  let failure := fun (line : ↥located.lines) (point : paths.Space) =>
    onGraph line.val (placed located point) ∧
      ¬ aligned residue (gapSpan root) (paths.value point) (candidate line.val)
  have missed : paths.law.prob (fun point => ∃ line, failure line point) ≤ gapCost constant root := by
    refine (paths.law.exists_le failure).trans ?_
    calc
      _ ≤ ∑ _line : ↥located.lines, toll constant root (gapSpan root) :=
        sum_le_sum fun line _ => payment line.val
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe]
        refine mul_le_mul_of_nonneg_right located.size ?_
        have nonneg := log_nonneg (Nat.one_le_cast.mpr (Nat.succ_pos root) : (1 : ℝ) ≤ (root + 1 : ℕ))
        unfold toll
        positivity
  refine ⟨pool, (Nat.cast_le.mpr card_image_le).trans located.size, ?_, ?_⟩
  · intro center member
    obtain ⟨line, _, rfl⟩ := mem_image.mp member
    exact short line
  refine lt_of_le_of_lt (paths.law.mono ?_) ((paths.law.union_le _ _).trans_lt
    (add_lt_add_of_lt_of_le located.missed missed))
  intro point absent
  by_cases covered : ∃ line ∈ located.lines, onGraph line (placed located point)
  · obtain ⟨line, member, hit⟩ := covered
    exact Or.inr ⟨⟨line, member⟩, hit, fun valid =>
      absent ⟨candidate line, mem_image_of_mem _ member, valid⟩⟩
  exact Or.inl covered

end Jacobsthal.Grid
