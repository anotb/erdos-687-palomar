-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalRho
public import EffectiveRoutes

@[expose] public section

open Real Filter Finset
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Boundary

def fixedEndpoint (width : ℕ) (height : ℝ) (center : ℚ) : EndData where
  candidates := ∅
  numerator := center.num
  denominator := center.den
  low := Grid.cutoff width
  small := ⌊exp (10 * √(log width))⌋₊
  center := ⌈exp height⌉₊
  large := ⌈exp (55 / 100 * log width)⌉₊
  scale := 0
  weight := fun _ => 0

private theorem fixed_ceil_exp {height : ℝ} (nonneg : 0 ≤ height) :
    (⌈exp height⌉₊ : ℝ) ≤ exp (height + 1) := by
  rw [exp_add]
  linarith only [Nat.ceil_lt_add_one (exp_pos height).le, one_le_exp_iff.mpr nonneg,
    mul_le_mul_of_nonneg_left exp_one_gt_two.le (exp_pos height).le]

private theorem fixed_geometry {delta : ℝ} (pos : 0 < delta) (thin : delta < 0.01) :
    ∀ᶠ width : ℕ in atTop, ∀ height : ℝ, log width / 2 ≤ height →
      height ≤ log width / 2 + log (log width) ^ 2 →
      (∀ center : ℚ, Grid.short width center → (fixedEndpoint width height center).Parameters width) ∧
      (∀ prime : ℕ, prime.Prime → prime ≤ ⌈exp height⌉₊ →
        log prime ≤ (0.5 + delta) * log width) := by
  filter_upwards [log_budget_limit.eventually_ge_atTop 20,
    log_budget_limit.eventually_ge_atTop (2 / delta),
    loglog_square_small.eventually_le_const (half_pos pos)]
    with width high large small height low upper
  have logPos : 0 < log width := by linarith only [high]
  have nonneg : 0 ≤ height := by linarith only [low, high]
  have limit : height + 1 ≤ (0.5 + delta) * log width := by
    linarith only [upper, (div_le_iff₀ logPos).mp small, (div_le_iff₀ pos).mp large]
  constructor
  · intro center short
    have below : center.den ≤ Grid.cutoff width := by
      unfold Grid.cutoff Denominator.expFloor
      apply (Nat.le_floor_iff (exp_pos _).le).mpr
      exact short.1.trans (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le
        (show 1 ≤ log width by linarith only [high]) (by norm_num)))
    have ordered : height ≤ 55 / 100 * log width := by
      linarith only [limit, high, mul_le_mul_of_nonneg_right thin.le logPos.le]
    have top : (⌈exp (55 / 100 * log width)⌉₊ : ℝ) ≤ exp (60 / 100 * log width) := by
      refine (fixed_ceil_exp (height := 55 / 100 * log width)
        (by linarith only [high])).trans (exp_le_exp.mpr ?_)
      linarith only [high]
    exact ⟨⟨center.den_pos, below, Nat.ceil_pos.mpr (exp_pos height),
      Nat.ceil_mono (exp_le_exp.mpr ordered), Nat.le_ceil _, top⟩,
      center.reduced.symm, short.1, short.2, rfl, rfl, rfl⟩
  · intro prime isPrime fits
    exact (log_le_iff_le_exp (Nat.cast_pos.mpr isPrime.pos)).mpr
      ((Nat.cast_le.mpr fits).trans ((fixed_ceil_exp nonneg).trans (exp_le_exp.mpr limit)))

private def fixedDisputed (width : ℕ) (height : ℝ) (center : ℚ)
    (primes : Finset ℕ) (residue : ℕ → ℕ) : Finset ℕ :=
  let endpoint := fixedEndpoint width height center
  (endpoint.mismatches primes residue).filter (fun prime => prime ≤ endpoint.center)

private theorem fixed_disputed_spec {width prime : ℕ} {height : ℝ} {center : ℚ}
    {primes : Finset ℕ} {residue : ℕ → ℕ} (valid : ∀ prime ∈ primes, Nat.Prime prime)
    (member : prime ∈ fixedDisputed width height center primes residue) :
    prime.Prime ∧ Grid.cutoff width < prime ∧ prime ≤ ⌈exp height⌉₊ ∧
      ¬ Grid.hitsPrime residue prime center := by
  obtain ⟨inside, small⟩ := mem_filter.mp member
  obtain ⟨listed, large, _, different⟩ := mem_filter.mp inside
  exact ⟨valid prime listed, large, small, different⟩

def trimTolerance : ℝ :=
  let chance := interiorChance (1 / 64000 / 80)
  min (chance / 2) (min (1 / 64000 / 4) (interiorRate * (chance / 2) * (1 / 64000 / 2)))

private theorem fixed_trim {coeff : ℝ} (pos : 0 < coeff) (third : coeff ≤ 1 / 3) :
    0 < trimTolerance ∧ ∀ᶠ width : ℕ in atTop, ∀ (primes : Finset ℕ)
      (residue : ℕ → ℕ) (height : ℝ) (paths : Samples),
      (∀ prime ∈ primes, Nat.Prime prime) →
      log width / 2 ≤ height → height ≤ log width / 2 + log (log width) ^ 2 →
      Rooted coeff width residue paths → Common paths width residue trimTolerance →
      ∃ center : ℚ, (fixedEndpoint width height center).Parameters width ∧
        (fixedEndpoint width height center).rho primes residue ≤ 1 / 64000 := by
  let delta : ℝ := 1 / 64000 / 80
  have positive : 0 < delta := by unfold delta; norm_num
  have thin : delta < 0.01 := by unfold delta; norm_num
  obtain ⟨ratePos, chancePos, control⟩ := interior_explicit pos third positive thin
  let rate := interiorRate
  let chance := interiorChance delta
  change 0 < rate at ratePos
  change 0 < chance at chancePos
  let epsilon := min (chance / 2) (min (1 / 64000 / 4) (rate * (chance / 2) * (1 / 64000 / 2)))
  have small : epsilon ≤ chance / 2 := min_le_left _ _
  have firstCost : epsilon ≤ 1 / 64000 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have bandCost : epsilon ≤ rate * (chance / 2) * (1 / 64000 / 2) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨show 0 < epsilon by unfold epsilon; positivity, ?_⟩
  filter_upwards [control, first_mismatch pos third, split_band positive thin,
    fixed_geometry positive thin]
    with width estimate first split geometry primes residue height paths valid low upper history common
  obtain ⟨center, short, missed⟩ := common
  obtain ⟨shape, limit⟩ := geometry height low upper
  refine ⟨center, shape center short, ?_⟩
  let disputedSet := fixedDisputed width height center primes residue
  let band := disputedSet.filter (fun prime : ℕ => log prime ≤ (0.25 - delta) * log width)
  have test (prime : ℕ) (member : prime ∈ band) :
      prime.Prime ∧ log width ^ (0.1 : ℝ) ≤ log prime ∧
        log prime ≤ (0.25 - delta) * log width := by
    obtain ⟨listed, below⟩ := mem_filter.mp member
    obtain ⟨isPrime, above, _, _⟩ := fixed_disputed_spec valid listed
    exact ⟨isPrime, le_of_not_gt fun bad => (not_le_of_gt above)
      ((Denominator.expFloor_iff isPrime.pos _).mpr bad.le), below⟩
  have loss : touched paths band ≤ epsilon := by
    refine le_trans ?_ missed.le
    apply paths.law.mono
    rintro point ⟨prime, present, divides⟩ aligned
    obtain ⟨isPrime, above, _, different⟩ := fixed_disputed_spec valid (mem_filter.mp present).1
    exact different (aligned prime isPrime above divides)
  have inside : reciprocalMass band ≤ 1 / 64000 / 2 := by
    refine le_of_mul_le_mul_left ?_ (show 0 < rate * (chance / 2) by positivity)
    have room : chance / 2 ≤ chance - touched paths band := by linarith only [loss, small]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left room ratePos.le)
      (reciprocal_nonneg band)).trans ((estimate _ _ history band test).trans (loss.trans bandCost))
  have initial : firstMismatch width residue center ≤ 1 / 64000 / 4 :=
    (first _ _ history center).trans (missed.le.trans firstCost)
  have divided : reciprocalMass disputedSet ≤ reciprocalMass band +
      firstMismatch width residue center + 20 * delta := by
    refine split residue center disputedSet ?_
    intro prime member
    obtain ⟨isPrime, _, fits, different⟩ := fixed_disputed_spec valid member
    exact ⟨isPrime, limit prime isPrime fits, different⟩
  change reciprocalMass disputedSet ≤ 1 / 64000
  refine divided.trans ?_
  unfold delta
  linarith only [inside, initial]

def CenterAt (tolerance : ℝ) (width : ℕ) : Prop :=
      ∀ (primes : Finset ℕ) (residue : ℕ → ℕ) (height : ℝ),
        (∀ prime ∈ primes, Nat.Prime prime) →
        log width / 2 ≤ height → height ≤ log width / 2 + log (log width) ^ 2 →
        ((rootSet width residue).card : ℝ) * log width ^ 2 / width ≤
          tolerance * log (log width) ^ 2 →
        ∃ center : ℚ, (fixedEndpoint width height center).Parameters width ∧
          (fixedEndpoint width height center).rho primes residue ≤ 1 / 64000

theorem fixed_center {profile balance : Profile} {threshold constant : ℝ}
    (facts : Inputs profile threshold constant) (smooth : Smooth profile balance constant) :
    0 < rootTolerance trimTolerance ∧
      ∀ᶠ width : ℕ in atTop, CenterAt (rootTolerance trimTolerance) width := by
  obtain ⟨coeff, pos, third, choosePaths⟩ := facts.fixed_common smooth
  obtain ⟨epsPos, trim⟩ := fixed_trim pos third
  obtain ⟨tolPos, models⟩ := choosePaths trimTolerance epsPos
  refine ⟨tolPos, ?_⟩
  filter_upwards [models, trim] with width build reduce primes residue height valid low upper small
  obtain ⟨paths, history, common⟩ := build residue small
  exact reduce primes residue height paths valid low upper history common

end Jacobsthal.Signed.Boundary
