-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPaths
public import JacobsthalEnd

@[expose] public section

open Finset Filter
open scoped Classical Topology

noncomputable section

namespace Jacobsthal

open Paths

structure PathModel where
  pathCount : ℕ
  bound : ℕ
  candidateCount : ℕ
  windowCount : ℕ
  horizon : ℕ
  law : Law (Fin pathCount)
  independent : Law (Fin (bound + 1))
  trace : Trace (Fin pathCount) (Fin (bound + 1))
  primality : ∀ path, ∀ prime ∈ trace.factors path, prime.val.Prime
  numerator : Fin (candidateCount + 1) → ℤ
  denominator : Fin (candidateCount + 1) → ℕ
  positive : ∀ candidate, 0 < denominator candidate
  window : Fin pathCount → Fin (horizon + 2) → Fin windowCount
  first : Fin pathCount → Fin (horizon + 2) → Option (Fin (bound + 1))
  rootStep : ∀ path, first path 0 = some (trace.root path)
  bridgeStep : ∀ path, first path (Fin.succ 0) = some (trace.bridge path)
  recorded : ∀ path step prime, first path step = some prime → prime ∈ trace.factors path
  eligible : ℝ → Fin windowCount → Fin (bound + 1) → Prop
  innerEnd : ℝ → ℕ
  rootStart : ℕ
  rootEnd : ℕ

namespace PathModel

variable (model : PathModel)

def aligned (residue : ℕ → ℕ) (prime : Fin (model.bound + 1))
    (candidate : Fin (model.candidateCount + 1)) : Prop :=
  model.numerator candidate ≡ (model.denominator candidate : ℤ) * residue prime.val
    [ZMOD prime.val]

def loss (residue : ℕ → ℕ) (candidate : Fin (model.candidateCount + 1)) : ℝ :=
  model.law.prob (mismatch model.trace (model.aligned residue) candidate)

def best (residue : ℕ → ℕ) : Fin (model.candidateCount + 1) :=
  (exists_min_image univ (model.loss residue) univ_nonempty).choose

theorem best_le (residue : ℕ → ℕ) (candidate : Fin (model.candidateCount + 1)) :
    model.loss residue (model.best residue) ≤ model.loss residue candidate :=
  (exists_min_image univ (model.loss residue) univ_nonempty).choose_spec.2 candidate
    (mem_univ candidate)

def selected (residue : ℕ → ℕ) (data : EndData) : Prop :=
  data.numerator = model.numerator (model.best residue) ∧
    data.denominator = model.denominator (model.best residue)

def pairs (scale : ℝ) : Prop :=
  ∀ root bridge, scale * model.independent.weight bridge *
      model.law.prob (fun path => model.trace.root path = root) ≤
    model.law.prob (fun path => model.trace.root path = root ∧ model.trace.bridge path = bridge)

def steps (delta : ℝ) : Steps (Fin model.pathCount) (Fin (model.bound + 1))
    (Fin model.windowCount) (model.horizon + 2) :=
  ⟨model.window, model.first, model.eligible delta⟩

def retained (delta : ℝ) (prime : ℕ) : Prop :=
  prime ≤ model.innerEnd delta ∨ (model.rootStart < prime ∧ prime ≤ model.rootEnd)

def scope (primes : Finset ℕ) (data : EndData) : Finset ℕ :=
  primes.filter fun prime => data.low < prime ∧ prime ≤ data.large ∧ prime ≤ data.center

def tests (primes : Finset ℕ) (data : EndData) (delta : ℝ) : Finset (Fin (model.bound + 1)) :=
  univ.filter fun prime => prime.val ∈ scope primes data ∧ model.retained delta prime.val

def disputed (primes : Finset ℕ) (residue : ℕ → ℕ) (data : EndData) (delta : ℝ) :
    Finset (Fin (model.bound + 1)) :=
  (model.tests primes data delta).filter fun prime => ¬model.aligned residue prime (model.best residue)

def reciprocal (prime : Fin (model.bound + 1)) : ℝ := (1 : ℝ) / prime.val

def interior (primes : Finset ℕ) (residue : ℕ → ℕ) (data : EndData) (delta : ℝ) : ℝ :=
  ∑ prime ∈ model.disputed primes residue data delta, model.reciprocal prime

def outside (primes : Finset ℕ) (data : EndData) (delta : ℝ) : ℝ :=
  ∑ prime ∈ scope primes data with ¬ model.retained delta prime, (1 : ℝ) / prime

theorem compare (primes : Finset ℕ) (residue : ℕ → ℕ) (data : EndData) (delta : ℝ)
    (chosen : model.selected residue data) (span : data.center ≤ model.bound) :
    data.rho primes residue ≤ model.interior primes residue data delta +
      model.outside primes data delta := by
  let targets := (data.mismatches primes residue).filter fun prime => prime ≤ data.center
  have within (prime : ℕ) (listed : prime ∈ targets) : prime ∈ scope primes data := by
    obtain ⟨mem, cap⟩ := mem_filter.mp listed
    obtain ⟨present, above, below, _⟩ := mem_filter.mp mem
    exact mem_filter.mpr ⟨present, above, below, cap⟩
  have included : targets.filter (model.retained delta) ⊆
      (model.disputed primes residue data delta).image Fin.val := by
    intro prime member
    obtain ⟨listed, kept⟩ := mem_filter.mp member
    obtain ⟨mem, cap⟩ := mem_filter.mp listed
    let label : Fin (model.bound + 1) := ⟨prime, Nat.lt_succ_of_le (cap.trans span)⟩
    refine mem_image.mpr ⟨label, mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _, within prime listed, kept⟩, ?_⟩, rfl⟩
    have different := (mem_filter.mp mem).2.2.2
    rw [chosen.1, chosen.2] at different
    exact different
  unfold EndData.rho
  rw [← sum_filter_add_sum_filter_not targets (model.retained delta)]
  apply add_le_add
  · refine (sum_le_sum_of_subset_of_nonneg included (fun prime _ _ => by positivity)).trans ?_
    rw [sum_image (Fin.val_injective.injOn)]
    exact le_rfl
  · exact sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (show targets ⊆ scope primes data from fun prime => within prime))
      (fun _ _ _ => by positivity)

structure Access (primes : Finset ℕ) (data : EndData) (delta rate chance : ℝ) : Prop where
  span : data.center ≤ model.bound
  atoms : (model.steps delta).atomBounds model.law (model.tests primes data delta)
    model.reciprocal rate
  visits : (model.steps delta).visits model.law (model.tests primes data delta) chance

theorem control {primes : Finset ℕ} (residue : ℕ → ℕ) {data : EndData} {delta rate chance : ℝ}
    (access : model.Access primes data delta rate chance) (positive : 0 < rate) :
    rate * (chance - model.loss residue (model.best residue)) *
      model.interior primes residue data delta ≤ model.loss residue (model.best residue) := by
  refine (model.steps delta).control model.law model.trace (model.aligned residue)
    (model.best residue) (model.disputed primes residue data delta) model.reciprocal
    (fun prime _ => by unfold reciprocal; positivity) positive.le ?_ ?_ ?_ ?_
  · exact fun prime listed => access.atoms prime (mem_filter.mp listed).1
  · exact fun prime listed => access.visits prime (mem_filter.mp listed).1
  · exact fun _ listed => (mem_filter.mp listed).2
  · exact fun path step prime _ => model.recorded path step prime

end PathModel

structure PathHypotheses (primes : ℕ → Finset ℕ) (residue : ℕ → ℕ → ℕ) (data : ℕ → EndData)
    (model : ℕ → PathModel) : Prop where
  joint : ∃ scale : ℝ, 0 < scale ∧ ∀ index, (model index).pairs scale
  coverage : Tendsto (fun index => (model index).law.prob
    (uncovered (model index).trace ((model index).aligned (residue index)))) atTop (𝓝 0)
  rootCollisions : Tendsto (fun index => (model index).law.prob (fun path =>
    ambiguous ((model index).aligned (residue index)) ((model index).trace.root path))) atTop (𝓝 0)
  bridgeCollisions : Tendsto (fun index => (model index).independent.prob
    (ambiguous ((model index).aligned (residue index)))) atTop (𝓝 0)
  selected : ∀ᶠ index in atTop, (model index).selected (residue index) (data index)
  bands : ∃ cutoff constant : ℝ, 0 < cutoff ∧ 0 < constant ∧
    ∀ delta : ℝ, 0 < delta → delta < cutoff →
      ∃ (rate chance : ℝ) (remainder : ℕ → ℝ),
        0 < rate ∧ 0 < chance ∧ Tendsto remainder atTop (𝓝 0) ∧
        ∀ᶠ index in atTop,
          (model index).Access (primes index) (data index) delta rate chance ∧
          (model index).outside (primes index) (data index) delta ≤ remainder index + constant * delta

def PathEvidence (primes : ℕ → Finset ℕ) (residue : ℕ → ℕ → ℕ) (data : ℕ → EndData) : Prop :=
  ∃ model : ℕ → PathModel, PathHypotheses primes residue data model

variable {primes : ℕ → Finset ℕ} {residue : ℕ → ℕ → ℕ} {data : ℕ → EndData}

theorem PathHypotheses.best_limit {model : ℕ → PathModel}
    (facts : PathHypotheses primes residue data model) :
    Tendsto (fun index => (model index).loss (residue index)
      ((model index).best (residue index))) atTop (𝓝 0) := by
  obtain ⟨scale, positive, pairs⟩ := facts.joint
  obtain ⟨candidate, small⟩ := synchronize_tendsto
    (Samples := fun index => Fin (model index).pathCount)
    (Labels := fun index => Fin ((model index).bound + 1))
    (Candidates := fun index => Fin ((model index).candidateCount + 1))
    (fun index => (model index).law) (fun index => (model index).independent)
    (fun index => (model index).trace) (fun index => (model index).aligned (residue index))
    positive pairs facts.coverage facts.rootCollisions facts.bridgeCollisions
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
    (fun index => (model index).law.prob_nonneg _)
    (fun index => (model index).best_le (residue index) (candidate index))

theorem PathEvidence.rho_limit (evidence : PathEvidence primes residue data) :
    Tendsto (fun index => (data index).rho (primes index) (residue index)) atTop (𝓝 0) := by
  obtain ⟨model, facts⟩ := evidence
  obtain ⟨cutoff, constant, cutoffPos, constantPos, bands⟩ := facts.bands
  refine trim_tendsto facts.best_limit ?_ cutoffPos constantPos ?_
  · exact Eventually.of_forall fun _ => sum_nonneg fun _ _ => by positivity
  intro delta deltaPos deltaSmall
  obtain ⟨rate, chance, remainder, ratePos, chancePos, small, estimates⟩ :=
    bands delta deltaPos deltaSmall
  refine ⟨rate, chance, fun index => (model index).interior (primes index) (residue index)
    (data index) delta, remainder, ratePos, chancePos, small, ?_⟩
  filter_upwards [facts.selected, estimates] with index chosen estimate
  refine ⟨sum_nonneg fun _ _ => by unfold PathModel.reciprocal; positivity,
    (model index).control (residue index) estimate.1 ratePos, ?_⟩
  rw [add_assoc]
  exact ((model index).compare (primes index) (residue index) (data index) delta chosen
    estimate.1.span).trans (add_le_add le_rfl estimate.2)

end Jacobsthal
