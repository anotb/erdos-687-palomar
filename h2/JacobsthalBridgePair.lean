-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalTwoLeaf
public import JacobsthalBridgeScale
public import JacobsthalBridgeMass
public import JacobsthalSlabMass

@[expose] public section

open Real Filter Finset
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Node Node.Envelope

private theorem point_le_event {Space : Type} [Fintype Space] (law : Paths.Law Space)
    (event : Space → Prop) (point : Space) (hit : event point) :
    law.weight point ≤ law.prob event := by
  unfold Paths.Law.prob
  refine le_trans ?_ (single_le_sum (fun other _ =>
    ite_nonneg (law.nonneg other) le_rfl) (mem_univ point))
  rw [ite_eq_left hit]

def bridgeBand (width : ℕ) := band (0.157 * log width) (0.160 * log width)

def mateBand (width : ℕ) := band (0.154 * log width) (0.156 * log width)

abbrev Bridges (width : ℕ) := ↥(bridgeBand width)

def bridgeHit (width divisor : ℕ) (prime : Bridges width) : Prop :=
  ∃ mate ∈ mateBand width, divisor = prime.val * mate

theorem bridge_unique {width divisor : ℕ} (high : 0 < log width) {left right : Bridges width}
    (first : bridgeHit width divisor left) (second : bridgeHit width divisor right) :
    left = right := by
  obtain ⟨mate, _, product⟩ := first
  obtain ⟨other, present, equal⟩ := second
  obtain ⟨isPrime, above, _⟩ := mem_band.mp left.property
  obtain ⟨isOther, _, below⟩ := mem_band.mp present
  have divides : left.val ∣ right.val * other :=
    equal ▸ (show left.val ∣ divisor from product.symm ▸ dvd_mul_right _ _)
  rcases isPrime.dvd_mul.mp divides with same | impossible
  · exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq isPrime (mem_band.mp right.property).1).mp same)
  have same := (Nat.prime_dvd_prime_iff_eq isPrime isOther).mp impossible
  rw [← same] at below
  linarith only [high, above, below]

def bridgeRate : ℝ := slabRate 0.154 0.156 / 200000000

theorem bridge_rate_explicit {coeff : ℝ} (pos : 0 < coeff) (third : coeff ≤ 1 / 3) :
    0 < bridgeRate ∧ ∀ᶠ width : ℕ in atTop, ∀ first : Choices width,
      let child := (width - 1) / first.val
      let bottom := relativeCut coeff (targetHeight width) child
      ∀ table, ∀ positive : 0 < returnMass bottom child table, ∀ prime : Bridges width,
        bridgeRate / prime.val ≤ (returnLaw positive).prob
          (fun index => bridgeHit width (endpoint index).frame.divisor prime) := by
  obtain ⟨massPos, plentiful⟩ := slab_rate (by norm_num : (0 : ℝ) < 0.154)
    (by norm_num : (0.154 : ℝ) < 0.156)
  obtain ⟨minimum, ceiling⟩ := eventually_atTop.mp (mass_ceiling pos third)
  refine ⟨div_pos massPos (by norm_num), ?_⟩
  filter_upwards [bridge_scale pos third, log_budget_limit.eventually plentiful,
    log_budget_limit.eventually_gt_atTop 0, targetHeight_grows.eventually_ge_atTop 1,
    targetHeight_grows.eventually_ge_atTop (minimum : ℝ)]
    with width scale enough high large tall first
  intro child bottom table positive prime
  obtain ⟨active, lower, upper, small⟩ := scale first
  have height : 0 < log child := (zero_lt_one.trans_le large).trans_le active
  have childPos := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg child)).mp height)
  have wide : minimum ≤ child := Nat.cast_le.mp
    ((tall.trans active).trans ((log_le_sub_one_of_pos childPos).trans (sub_le_self _ zero_le_one)))
  have bound := ceiling child wide _ large active table
  obtain ⟨_, room, fits⟩ := relative_bounds pos third large active
  have above := (mul_pos pos (zero_lt_one.trans_le large)).trans_le room
  obtain ⟨isPrime, starts, ends⟩ := mem_band.mp prime.property
  let events := fun (mate : ℕ) (index : Slots child bottom table) =>
    (endpoint index).frame.divisor = prime.val * mate
  have estimate (mate : ℕ) (present : mate ∈ mateBand width) :
      1 / (mate : ℝ) / 200000000 / prime.val ≤ (returnLaw positive).prob (events mate) := by
    obtain ⟨other, fromBelow, fromAbove⟩ := mem_band.mp present
    obtain ⟨index, _, product⟩ := two_slot (width := child) (bottom := bottom) table isPrime other
      (by unfold bottom child; linarith only [high, fromBelow, small])
      (by linarith only [high, starts, fromAbove])
      (by unfold child; linarith only [high, ends, lower])
      (by unfold child; linarith only [high, upper, starts, fromBelow])
    have atom := return_atom above fits positive bound index
    have hit : events mate index := product
    rw [product, Nat.cast_mul] at atom
    refine le_trans (le_trans (le_of_eq ?_) atom) ?_
    · ring
    · exact point_le_event _ _ _ hit
  have total := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right enough
    (by norm_num : (0 : ℝ) ≤ 200000000)) (Nat.cast_nonneg prime.val)
  rw [Finset.sum_div, Finset.sum_div] at total
  refine total.trans ((sum_le_sum estimate).trans
    ((returnLaw positive).disjoint_le (mateBand width) events _
      (fun mate present _ hit => ⟨mate, present, hit⟩) ?_))
  intro left _ right _ index one two
  unfold events at one two
  exact Nat.mul_left_cancel isPrime.pos (one.symm.trans two)

theorem bridge_rate {coeff : ℝ} (pos : 0 < coeff) (third : coeff ≤ 1 / 3) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ᶠ width : ℕ in atTop, ∀ first : Choices width,
      let child := (width - 1) / first.val
      let bottom := relativeCut coeff (targetHeight width) child
      ∀ table, ∀ positive : 0 < returnMass bottom child table, ∀ prime : Bridges width,
        rate / prime.val ≤ (returnLaw positive).prob
          (fun index => bridgeHit width (endpoint index).frame.divisor prime) :=
  ⟨bridgeRate, bridge_rate_explicit pos third⟩

end Jacobsthal.Signed.Boundary
