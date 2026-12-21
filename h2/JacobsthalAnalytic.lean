-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalScarcity
public import JacobsthalMass

@[expose] public section

open Finset Filter Real
open scoped Classical Topology

noncomputable section

namespace Jacobsthal

namespace EndData

variable (data : EndData) (width : ℕ)

structure Parameters : Prop extends data.Geometry width where
  reduced : Nat.Coprime data.denominator data.numerator.natAbs
  height : (data.denominator : ℝ) ≤ exp ((log width) ^ (0.04 : ℝ))
  intercept : |(data.numerator : ℝ)| ≤ data.denominator * (width : ℝ) * exp ((log width) ^ (0.04 : ℝ))
  low_eq : data.low = ⌊exp ((log width) ^ (0.1 : ℝ))⌋₊
  small_eq : data.small = ⌊exp (10 * √(log width))⌋₊
  large_eq : data.large = ⌈exp (55 / 100 * log width)⌉₊

def finish (residue : ℕ → ℕ) (profile : Character.Profile) (weight : ℕ → ℝ) : EndData :=
  { data with
    candidates := data.positive width residue profile
    scale := profile.rate * (width : ℝ)
    weight := weight }

structure FiberEstimates (residue : ℕ → ℕ) (constant : ℝ) : Prop where
  small_bound : ∀ prime : ℕ, prime.Prime → data.low < prime → prime ≤ data.small →
    ¬ data.numerator ≡ (data.denominator : ℤ) * residue prime [ZMOD prime] →
    ((forbiddenFiber data.candidates residue prime).card : ℝ) ≤ constant * data.scale / prime
  nonnegative : ∀ point ∈ range width, 0 ≤ data.weight point
  on_candidates : ∀ point ∈ data.candidates, data.weight point = 2
  total_bound : data.totalWeight width ≤ constant * data.scale
  middle_bound : ∀ prime : ℕ, prime.Prime → data.low < prime → data.small < prime →
    prime ≤ data.large → ¬ data.numerator ≡ (data.denominator : ℤ) * residue prime [ZMOD prime] →
    ∑ point ∈ forbiddenFiber (range width) residue prime, data.weight point ≤
      (data.totalWeight width + data.scale) / prime

theorem finish_bounds {data : EndData} {width : ℕ} {residue : ℕ → ℕ}
    {profile : Character.Profile} {weight : ℕ → ℝ} {constant : ℝ} {primes : Finset ℕ}
    (valid : ∀ prime ∈ primes, Nat.Prime prime) (large : 1 ≤ (width : ℝ))
    (shape : data.Geometry width) (positive : 0 < profile.rate * (width : ℝ))
    (estimates : (data.finish width residue profile weight).FiberEstimates width residue constant) :
    EndBounds primes residue width constant (data.finish width residue profile weight) := by
  refine ⟨valid, shape.center_pos, shape.center_pos.trans_le shape.ordered, positive,
    layer_inside (data := data) (select := fun side smooth ↦ profile.coefficient side smooth = 1),
    fun _ member prime listed ↦ layer_sifted (data := data)
      (select := fun side smooth ↦ profile.coefficient side smooth = 1) member prime (valid prime listed),
    fun _ member ↦ layer_divisors (data := data) (residue := residue)
      (select := fun side smooth ↦ profile.coefficient side smooth = 1) shape large member, ?_, estimates.nonnegative,
    estimates.on_candidates, estimates.total_bound, ?_⟩
  · intro prime member
    obtain ⟨mismatch, bound⟩ := mem_filter.mp member
    obtain ⟨listed, above, _, different⟩ := mem_filter.mp mismatch
    exact estimates.small_bound prime (valid prime listed) above bound different
  · intro prime member
    obtain ⟨mismatch, bound⟩ := mem_filter.mp member
    obtain ⟨listed, above, below, different⟩ := mem_filter.mp mismatch
    exact estimates.middle_bound prime (valid prime listed) above bound below different

end EndData

def Exceptional (profiles : ℕ → Character.Profile) : Prop :=
  Tendsto (fun index ↦ (profiles index).rate * (profiles index).logSize) atTop (𝓝 0) ∧
  Tendsto (fun index ↦ (profiles index).positiveMass) atTop (𝓝 1) ∧
  ∀ᶠ index in atTop, 0 < (profiles index).conductor ∧
    (profiles index).conductor ∣ 2 * (profiles index).denominator ∧
    ((profiles index).missing = 1 ∨ (profiles index).missing = 2 ∧ 2 ∣ (profiles index).denominator)

structure PrimeEstimates (width : ℕ → ℕ) (residue : ℕ → ℕ → ℕ) (data : ℕ → EndData)
    (profiles : ℕ → Character.Profile) : Prop where
  parameters : ∀ᶠ index in atTop, (profiles index).denominator = (data index).denominator ∧
    (profiles index).logSize = log (width index) ∧
    (profiles index).law.cutoff = ⌊exp ((log (width index)) ^ (0.2 : ℝ))⌋₊ ∧
    ∀ prime : ℕ, prime ∈ (profiles index).law.pool ↔ prime.Prime ∧ prime ≤ (data index).low ∧
      ¬ prime ∣ (data index).denominator ∧ ¬ (data index).numerator ≡
        ((data index).denominator : ℤ) * residue index prime [ZMOD prime]
  effective : ∃ constant : ℝ, 0 < constant ∧ ∀ᶠ index in atTop,
    0 < (profiles index).conductor → constant / ((profiles index).conductor : ℝ) ^ 2 ≤ (profiles index).rate
  expansion : Tendsto (fun index ↦
    (((data index).initial (width index) (residue index)).card : ℝ) /
    ((width index : ℝ) / log (width index)) -
    (1 - (profiles index).attenuation * (profiles index).expectation)) atTop (𝓝 0)
  positive_layer : Exceptional profiles →
    Tendsto (fun index ↦
      (((data index).positive (width index) (residue index) (profiles index)).card : ℝ) /
        ((profiles index).rate * (width index : ℝ)) - (profiles index).positiveMass) atTop (𝓝 0)
  weights : Exceptional profiles → ∃ (constant : ℝ) (weight : ℕ → ℕ → ℝ),
    0 ≤ constant ∧ ∀ᶠ index in atTop,
      ((data index).finish (width index) (residue index) (profiles index) (weight index)).FiberEstimates
        (width index) (residue index) constant

def AnalyticInput : Prop :=
  ∀ (width : ℕ → ℕ) (residue : ℕ → ℕ → ℕ) (data : ℕ → EndData), Tendsto width atTop atTop →
    (∀ᶠ index in atTop, (data index).Parameters (width index)) →
    ∃ profiles, PrimeEstimates width residue data profiles

theorem Obstruction.contradiction (seq : Obstruction) {data : ℕ → EndData}
    (shape : ∀ᶠ index in atTop, (data index).Parameters (seq.width index))
    (enough : ∀ᶠ index in atTop, exp (seq.centerExponent index) / 2 ≤ ((data index).center : ℝ))
    (synchronized : Tendsto (fun index ↦ (data index).rho (seq.primes index) (seq.residue index))
      atTop (𝓝 0)) (analytic : AnalyticInput) : False := by
  obtain ⟨profiles, estimates⟩ := analytic seq.width seq.residue data seq.width_limit shape
  have geometry := shape.mono fun _ bounds ↦ bounds.toGeometry
  have sparse := seq.scarce geometry enough synchronized
  obtain ⟨rate, mean, mass, conductor⟩ := Character.extract_character (profiles := profiles)
    sparse estimates.expansion
  have exceptional : Exceptional profiles := ⟨rate, mass, conductor⟩
  obtain ⟨constant, weight, nonnegative, fibers⟩ := estimates.weights exceptional
  obtain ⟨factor, positive, effective⟩ := estimates.effective
  have scale := seq.mass_lower (profiles := profiles) positive
    (mean.eventually_const_lt (show (1 : ℝ) / 2 < 1 by norm_num)) (by
      filter_upwards [conductor, shape, estimates.parameters, effective]
        with index realCharacter bounds matched phi
      refine ⟨?_, ?_, phi realCharacter.1⟩
      · rw [matched.1]; exact bounds.denominator_pos
      · rw [matched.1]; exact bounds.height)
  let finalData := fun index ↦ (data index).finish (seq.width index) (seq.residue index)
    (profiles index) (weight index)
  apply no_cover_of_end_estimates (primes := seq.primes) (residue := seq.residue)
    (width := seq.width) _ seq.cover
  refine ⟨constant, finalData, nonnegative, ?_, ?_, synchronized,
    seq.center_ratio (center := fun index ↦ (data index).center) enough,
    seq.large_ratio (large := fun index ↦ (data index).large)
      (scale := fun index ↦ (profiles index).rate * (seq.width index : ℝ))
      (geometry.mono fun _ bounds ↦ bounds.lower) scale⟩
  · filter_upwards [fibers, geometry, scale, seq.width_limit.eventually (eventually_ge_atTop 1)]
      with index estimate bounds lower large
    exact EndData.finish_bounds (seq.primality index) (by exact_mod_cast large) bounds
      ((exp_pos _).trans_le lower) estimate
  · have normalized := (estimates.positive_layer exceptional).add mass
    simp only [sub_add_cancel, zero_add] at normalized
    exact normalized

end Jacobsthal
