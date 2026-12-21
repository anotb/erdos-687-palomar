-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPageProfile
public import H2ANT.PrimeDistribution.CharacterSqrtLogRectangle

@[expose] public section

open Real Finset H2ANT.PrimeDistribution
open scoped Classical

noncomputable section

namespace Jacobsthal.Page

variable {limit radius beta cutoff height endpoint : ℝ} {key : Source}
    {modulus : ℕ} [NeZero modulus] {chi : DirichletCharacter ℂ modulus}

def exceptionalTerm (beta endpoint : ℝ) : ℝ := (endpoint ^ beta - 1) / beta

theorem Selection.of_source (picked : Selection limit radius key beta)
    (same : source chi = key) : Marked limit radius key beta := by
  rcases picked.choice with absent | marked
  · rw [← same] at absent
    exact (chi.conductor_ne_zero absent.1).elim
  · exact marked

theorem Selection.retained (picked : Selection limit radius key beta)
    (positive : 0 < radius) (large : 2 ≤ limit) (bounded : (modulus : ℝ) ≤ limit)
    (nonprincipal : chi ≠ 1) (top : 0 ≤ height)
    (threshold : 1 - radius / log ((limit + 2) * (height + 2)) ≤ cutoff)
    (above : 0 < endpoint) :
    rightmostPerronZeroSum chi endpoint cutoff height =
      if source chi = key ∧ cutoff ≤ beta then (exceptionalTerm beta endpoint : ℂ) else 0 := by
  have locate {point : ℂ} (member : point ∈ nonprincipalDensityFinset chi cutoff height) :
      source chi = key ∧ point = (beta : ℂ) ∧
        analyticOrderNatAt (DirichletCharacter.LFunction chi) point = 1 := by
    obtain ⟨_, zero, _, lower, _, upper⟩ := (mem_nonprincipalDensityFinset chi).mp member
    have first : 0 < limit + 2 := by linarith only [large]
    have one : 1 < (limit + 2) * (|point.im| + 2) := by
      nlinarith only [large, abs_nonneg point.im]
    have logs := log_le_log (zero_lt_one.trans one)
      (mul_le_mul_of_nonneg_left (add_le_add upper (le_refl 2)) first.le)
    apply picked.locate bounded nonprincipal _ zero
    exact (sub_le_sub_left (div_le_div_of_nonneg_left positive.le (log_pos one) logs) 1).trans
      (threshold.trans lower)
  split
  · rename_i present
    have marked := picked.of_source present.1
    obtain ⟨_, _, _, _, _, _, high, upper, inside, _⟩ := marked
    have pos : 0 < beta := by linarith only [high]
    have zero := (picked.zero_iff bounded nonprincipal inside).mpr ⟨present.1, rfl⟩
    have exactSet : nonprincipalDensityFinset chi cutoff height = {(beta : ℂ)} := by
      ext point
      rw [mem_singleton]
      refine ⟨fun member => (locate member).2.1, ?_⟩
      rintro rfl
      exact (mem_nonprincipalDensityFinset chi).mpr
        ⟨nonprincipal, zero, pos, present.2, upper,
          by simpa only [Complex.ofReal_im, abs_zero] using top⟩
    refine rightmostPerronZeroSum_of_singleton pos exactSet ?_ above
    simpa only [characterZeroMultiplicity, dite_eq_left (NeZero.ne modulus)]
      using (picked.locate bounded nonprincipal inside zero).2.2
  · rename_i absent
    have empty : nonprincipalDensityFinset chi cutoff height = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun point member => ?_
      obtain ⟨same, equal, _⟩ := locate member
      have lower := ((mem_nonprincipalDensityFinset chi).mp member).2.2.2.1
      rw [equal, Complex.ofReal_re] at lower
      exact absent ⟨same, lower⟩
    rw [rightmostPerronZeroSum, empty, sum_empty]

namespace Family

def speed (family : Family) := family.radius / 16

theorem speed_pos (family : Family) : 0 < family.speed := div_pos family.positive (by norm_num)

theorem speed_le (family : Family) : family.speed ≤ 1 / 2 := by
  unfold speed
  linarith only [family.small]

theorem retained (family : Family) {width : ℕ} {size : ℝ} (large : exp 1 ≤ size)
    (rangeBound : limitAt width ≤ exp (family.speed * √(log size)))
    (bounded : (modulus : ℝ) ≤ limitAt width)
    (nonprincipal : chi ≠ 1) (above : 0 < endpoint) :
    rightmostPerronZeroSum chi endpoint (1 - 2 * family.speed / √(log size))
      (exp (family.speed * √(log size))) =
      if source chi = family.key width ∧ 1 - 2 * family.speed / √(log size) ≤ family.beta width
        then (exceptionalTerm (family.beta width) endpoint : ℂ) else 0 := by
  have one : 1 ≤ log size :=
    (le_log_iff_exp_le ((exp_pos _).trans_le large)).mpr large
  have atLeast : 2 ≤ limitAt width := le_max_left _ _
  apply (family.picked width).retained family.positive atLeast bounded nonprincipal
    (exp_pos _).le _ above
  exact sqrtLog_zeroFreeThreshold family.speed_pos (by linarith only [family.speed_le])
    (by unfold speed; linarith) (one_le_sqrt.mpr one)
    (by linarith only [atLeast]) (by linarith only [rangeBound])

end Family
end Jacobsthal.Page
