-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalJoint
public import JacobsthalAmbiguous
public import JacobsthalBridgeCover

@[expose] public section

open Real Filter Finset
open scoped Classical

namespace Jacobsthal.Signed.Boundary

open Grid Paths

def Common (paths : Samples) (width : ℕ) (residue : ℕ → ℕ) (epsilon : ℝ) : Prop :=
  ∃ center : ℚ, Grid.short width center ∧
    paths.law.prob (fun point =>
      ¬ Grid.aligned residue (Grid.cutoff width) (paths.value point) center) < epsilon

private theorem inhabited_law {Space : Type} [Fintype Space] (law : Law Space) : Nonempty Space := by
  by_contra! empty
  have zero : (∑ point, law.weight point) = 0 := sum_eq_zero fun point _ => isEmptyElim point
  exact zero_ne_one (zero.symm.trans law.total)

noncomputable def syncRate (epsilon : ℝ) : ℝ :=
  min (1 / 2) (min (epsilon / 4) (epsilon / 4 * (bridgeRate * bridgeLawRate)))

theorem synchronize_explicit {coeff epsilon : ℝ} (pos : 0 < coeff) (third : coeff ≤ 1 / 3)
    (error : 0 < epsilon) :
    0 < syncRate epsilon ∧ ∀ᶠ width : ℕ in atTop, ∀ residue paths,
      Rooted coeff width residue paths → Covered paths width residue (syncRate epsilon) →
      Common paths width residue epsilon := by
  obtain ⟨ratePos, marks⟩ := joint_rate_explicit pos third
  obtain ⟨massPos, laws⟩ := bridge_law_explicit
  let scale := bridgeRate * bridgeLawRate
  have scalePos : 0 < scale := mul_pos ratePos massPos
  let delta := syncRate epsilon
  have deltaPos : 0 < delta := by unfold delta syncRate; positivity
  have tiny : delta ≤ 1 / 2 := min_le_left _ _
  have cost : delta ≤ epsilon / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have loss : delta / scale ≤ epsilon / 4 :=
    (div_le_iff₀ scalePos).mpr ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨deltaPos, ?_⟩
  filter_upwards [marks, laws, first_atoms, bridge_large, log_budget_limit.eventually_gt_atTop 0,
    ambiguous_mass (by norm_num : (0 : ℝ) < 2) deltaPos,
    ambiguous_mass (by positivity : 0 < 1 / bridgeLawRate) deltaPos]
    with width tag available upper large high roots bridges residue paths history cover
  obtain ⟨marked⟩ := tag residue paths history
  obtain ⟨law, normalized⟩ := available
  obtain ⟨_, atoms⟩ := upper
  obtain ⟨pool, count, compact, small⟩ := cover
  let rootHit := fun (prime : Choices width) (center : ↥pool) => hitsPrime residue prime.val center.val
  let bridgeHitAt := fun (prime : Bridges width) (center : ↥pool) => hitsPrime residue prime.val center.val
  let fits := fun (point : paths.Space) (center : ↥pool) =>
    Grid.aligned residue (Grid.cutoff width) (paths.value point) center.val
  have missed : paths.law.prob (fun point => ¬ ∃ center, fits point center) < delta := by
    refine lt_of_le_of_lt (paths.law.mono ?_) small
    rintro point fail ⟨center, member, good⟩
    exact fail ⟨⟨center, member⟩, good⟩
  have : Nonempty (↥pool) := by
    by_contra absent
    have none (point : paths.Space) : ¬ ∃ center, fits point center :=
      fun found => absent ⟨found.choose⟩
    simp only [Law.prob, ite_eq_left (none _), paths.law.total] at missed
    linarith only [missed, tiny]
  have : Nonempty (Bridges width) := inhabited_law law
  have first : paths.law.prob (fun point => ambiguous rootHit (marked.pick point)) < delta := by
    rw [marked.marginal (ambiguous rootHit)]
    refine roots residue pool count compact _ ?_ _ (fun prime => (atoms prime).2)
    intro prime member
    obtain ⟨isPrime, low, _⟩ := mem_band.mp (mem_filter.mp member).1
    exact ⟨isPrime, by linarith only [high, low]⟩
  have second : law.prob (ambiguous bridgeHitAt) < delta := by
    refine bridges residue pool count compact _ ?_ _ ?_
    · intro prime member
      obtain ⟨isPrime, low, _⟩ := mem_band.mp member
      exact ⟨isPrime, by linarith only [high, low]⟩
    · intro prime
      rw [div_right_comm, le_div_iff₀ massPos, mul_comm]
      exact normalized prime
  have joint (prime : Choices width) (bridge : Bridges width) :
      scale * law.weight bridge * paths.law.prob (fun point => marked.pick point = prime) ≤
      paths.law.prob (fun point => marked.pick point = prime ∧ marked.flag point bridge) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (paths.law.prob_nonneg _)) (marked.joint prime bridge)
    unfold scale
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (normalized bridge) ratePos.le).trans_eq (by ring)
  obtain ⟨center, bound⟩ := synchronize_flags paths.law law marked.pick rootHit bridgeHitAt fits
    marked.flag scalePos (fun point _ good => good _ (mem_band.mp
      (mem_filter.mp (marked.pick point).property).1).1 (large.1 _) (marked.divides point))
    marked.exclusive (fun point bridge _ hit good => good _ (mem_band.mp bridge.property).1
      (large.2 _) (marked.factor point bridge hit)) joint
  refine ⟨center.val, compact center.val center.property, bound.trans_lt ?_⟩
  unfold bridgeError
  have fourth := (div_le_div_of_nonneg_right missed.le scalePos.le).trans loss
  linarith only [first, second, missed, cost, fourth]

theorem synchronize_rooted {coeff epsilon : ℝ} (pos : 0 < coeff) (third : coeff ≤ 1 / 3)
    (error : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ᶠ width : ℕ in atTop, ∀ residue paths,
      Rooted coeff width residue paths → Covered paths width residue delta →
      Common paths width residue epsilon :=
  ⟨syncRate epsilon, synchronize_explicit pos third error⟩

end Jacobsthal.Signed.Boundary
