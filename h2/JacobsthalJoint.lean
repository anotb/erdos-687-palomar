-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalHistory
public import JacobsthalBridgeLaw

@[expose] public section

open Real Filter Finset
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Node Node.Envelope

theorem Played.expose {coeff base : ℝ} {width : ℕ} {table : ℕ → ℕ} {paths : Samples}
    (run : Played coeff base width table paths) (high : base ≤ log width) :
    ∃ (positive : 0 < returnMass (relativeCut coeff base width) width table)
      (child : Slots width (relativeCut coeff base width) table → Samples),
      paths = Samples.chain (returnLaw positive) (fun index => (endpoint index).frame.divisor) child ∧
      ∀ index, Played coeff base (cutWidth width (endpoint index))
        (endpoint index).frame.residue (child index) := by
  cases run with
  | stop short => exact (not_lt_of_ge high short).elim
  | step _ positive child follows => exact ⟨positive, child, rfl, follows⟩

structure Marked (width : ℕ) (paths : Samples) (rate : ℝ) where
  pick : paths.Space → Choices width
  flag : paths.Space → Bridges width → Prop
  positive : 0 < bandMass (log width)
  marginal : ∀ event, paths.law.prob (fun point => event (pick point)) =
    (firstLaw positive).prob event
  divides : ∀ point, (pick point).val ∣ paths.value point
  exclusive : ∀ point left right, flag point left → flag point right → left = right
  factor : ∀ point bridge, flag point bridge → bridge.val ∣ paths.value point
  joint : ∀ prime bridge, rate / (bridge.val : ℝ) * paths.law.prob (fun point => pick point = prime) ≤
    paths.law.prob (fun point => pick point = prime ∧ flag point bridge)

theorem joint_rate_explicit {coeff : ℝ} (pos : 0 < coeff) (third : coeff ≤ 1 / 3) :
    0 < bridgeRate ∧ ∀ᶠ width : ℕ in atTop, ∀ residue paths,
      Rooted coeff width residue paths → Nonempty (Marked width paths bridgeRate) := by
  obtain ⟨ratePos, bounds⟩ := bridge_rate_explicit pos third
  refine ⟨ratePos, ?_⟩
  filter_upwards [log_budget_limit.eventually_gt_atTop 0, bounds, first_high]
    with width high bound active residue paths rooted
  obtain ⟨positive, child, history, rfl⟩ := rooted
  have marks (prime : Choices width) :
      ∃ flag : (child prime).Space → Bridges width → Prop,
        (∀ point left right, flag point left → flag point right → left = right) ∧
        (∀ point bridge, flag point bridge → bridge.val ∣ (child prime).value point) ∧
        ∀ bridge : Bridges width, bridgeRate / bridge.val ≤
          (child prime).law.prob (fun point => flag point bridge) := by
    obtain ⟨mass, tail, equal, _⟩ := (history prime).expose (active prime)
    rw [equal]
    refine ⟨fun point => bridgeHit width (endpoint point.1).frame.divisor,
      fun _ _ _ first second => bridge_unique high first second, ?_, ?_⟩
    · rintro ⟨index, point⟩ bridge ⟨mate, _, product⟩
      change bridge.val ∣ (endpoint index).frame.divisor * (tail index).value point
      rw [product, mul_assoc]
      exact dvd_mul_right _ _
    · intro bridge
      refine (bound prime _ mass bridge).trans_eq ?_
      exact (Samples.chain_first _ _ _ (fun index =>
        bridgeHit width (endpoint index).frame.divisor bridge)).symm
  choose flag exclusive factor estimate using marks
  let law := firstLaw positive
  refine ⟨⟨fun point => point.1, fun point => flag point.1 point.2, positive,
    Samples.chain_first law Subtype.val child, fun _ => dvd_mul_right _ _,
    fun point => exclusive point.1 point.2,
    fun point bridge hit => dvd_mul_of_dvd_right (factor point.1 point.2 bridge hit) _, ?_⟩⟩
  intro prime bridge
  rw [Samples.chain_joint law Subtype.val child prime (fun other point => flag other point bridge),
    Samples.chain_first law Subtype.val child (fun other => other = prime)]
  have marginal : law.prob (fun other => other = prime) = law.weight prime := by
    rw [Paths.Law.prob, sum_eq_single_of_mem prime (mem_univ _)]
    · exact ite_eq_left rfl
    · exact fun _ _ different => ite_eq_right different
  rw [marginal, mul_comm]
  exact mul_le_mul_of_nonneg_left (estimate prime bridge) (law.nonneg prime)

theorem joint_rate {coeff : ℝ} (pos : 0 < coeff) (third : coeff ≤ 1 / 3) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ᶠ width : ℕ in atTop, ∀ residue paths,
      Rooted coeff width residue paths → Nonempty (Marked width paths rate) :=
  ⟨bridgeRate, joint_rate_explicit pos third⟩

end Jacobsthal.Signed.Boundary
