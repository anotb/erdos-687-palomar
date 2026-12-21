-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalInterior
public import JacobsthalSplitBand
public import JacobsthalEndShape

@[expose] public section

open Real Filter Finset
open scoped Classical Topology

noncomputable section

namespace Jacobsthal.Signed.Boundary

def disputed (seq : Obstruction) (index : ℕ) (center : ℚ) : Finset ℕ :=
  let data := endpointData seq index center
  (data.mismatches (seq.primes index) (seq.residue index)).filter (fun prime => prime ≤ data.center)

theorem disputed_spec {seq : Obstruction} {index prime : ℕ} {center : ℚ}
    (member : prime ∈ disputed seq index center) :
    prime.Prime ∧ Grid.cutoff (seq.width index) < prime ∧
      prime ≤ ⌈exp (seq.centerExponent index)⌉₊ ∧ ¬ Grid.hitsPrime (seq.residue index) prime center := by
  obtain ⟨inside, small⟩ := mem_filter.mp member
  obtain ⟨listed, large, _, different⟩ := mem_filter.mp inside
  exact ⟨seq.primality index prime listed, large, small, different⟩

theorem rho_limit {coeff bound : ℝ} (pos : 0 < coeff) (third : coeff ≤ 1 / 3)
    (seq : Obstruction) (paths : ℕ → Samples) (center : ℕ → ℚ)
    (runs : ∀ᶠ index in atTop, Routes coeff bound (seq.width index) (seq.residue index) (paths index))
    (small : Tendsto (fun index => (paths index).law.prob (fun point =>
      ¬ Grid.aligned (seq.residue index) (Grid.cutoff (seq.width index))
        ((paths index).value point) (center index))) atTop (𝓝 0))
    (first : Tendsto (fun index => firstMismatch (seq.width index) (seq.residue index) (center index))
      atTop (𝓝 0)) :
    Tendsto (fun index => (endpointData seq index (center index)).rho
      (seq.primes index) (seq.residue index)) atTop (𝓝 0) := by
  refine Paths.trim_tendsto small (Eventually.of_forall fun _ =>
    sum_nonneg fun _ _ => by positivity) (by norm_num : (0 : ℝ) < 0.01)
    (by norm_num : (0 : ℝ) < 20) ?_
  intro delta positive thin
  obtain ⟨rate, chance, ratePos, chancePos, control⟩ := interior_control pos third positive thin
  let bandAt (index : ℕ) := (disputed seq index (center index)).filter
    (fun prime : ℕ => log prime ≤ (0.25 - delta) * log (seq.width index))
  refine ⟨rate, chance, fun index => reciprocalMass (bandAt index), _, ratePos, chancePos, first, ?_⟩
  filter_upwards [runs, seq.width_limit.eventually control, seq.width_limit.eventually
    (split_band positive thin), endpoint_bound seq positive] with index run estimate split upper
  refine ⟨reciprocal_nonneg _, ?_, split (seq.residue index) (center index)
    (disputed seq index (center index)) ?_⟩
  · have test (prime : ℕ) (member : prime ∈ bandAt index) :
        prime.Prime ∧ log (seq.width index) ^ (0.1 : ℝ) ≤ log prime ∧
          log prime ≤ (0.25 - delta) * log (seq.width index) := by
      obtain ⟨listed, below⟩ := mem_filter.mp member
      obtain ⟨isPrime, above, _, _⟩ := disputed_spec listed
      exact ⟨isPrime, le_of_not_gt fun bad => (not_le_of_gt above)
        ((Denominator.expFloor_iff isPrime.pos _).mpr bad.le), below⟩
    have loss : touched (paths index) (bandAt index) ≤ (paths index).law.prob (fun point =>
        ¬ Grid.aligned (seq.residue index) (Grid.cutoff (seq.width index))
          ((paths index).value point) (center index)) := by
      apply (paths index).law.mono
      rintro point ⟨prime, present, divides⟩ aligned
      obtain ⟨isPrime, above, _, different⟩ := disputed_spec (mem_filter.mp present).1
      exact different (aligned prime isPrime above divides)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left loss chance) ratePos.le) (reciprocal_nonneg _)).trans
        ((estimate _ _ run.history (bandAt index) test).trans loss)
  · intro prime member
    obtain ⟨isPrime, _, cutoff, different⟩ := disputed_spec member
    exact ⟨isPrime, upper prime isPrime cutoff, different⟩

theorem Data.endpoint {profile balance : Profile} {size : ℝ} (data : Data profile balance size)
    (seq : Obstruction) :
    ∃ result : ℕ → EndData, (∀ᶠ index in atTop, (result index).Parameters (seq.width index)) ∧
      (∀ index, (result index).center = ⌈exp (seq.centerExponent index)⌉₊) ∧
      Tendsto (fun index => (result index).rho (seq.primes index) (seq.residue index))
        atTop (𝓝 0) := by
  obtain ⟨coeff, bound, pos, third, _, models⟩ := data.common_paths
  obtain ⟨paths, center, runs, small, first⟩ := models seq
  refine ⟨fun index => endpointData seq index (center index), ?_, fun _ => rfl,
    rho_limit pos third seq paths center (runs.mono fun _ both => both.1) small first⟩
  filter_upwards [runs, endpoint_shape seq] with index both shape
  exact shape _ both.2

theorem Data.target {profile balance : Profile} {size : ℝ} (data : Data profile balance size)
    (analytic : AnalyticInput) : Target := by
  apply target_iff.mpr
  refine ⟨fun seq => ?_⟩
  obtain ⟨result, shape, exactCut, small⟩ := data.endpoint seq
  refine seq.contradiction shape (Eventually.of_forall fun index => ?_) small analytic
  rw [exactCut]
  exact (half_le_self (exp_pos _).le).trans (Nat.le_ceil _)

end Jacobsthal.Signed.Boundary
