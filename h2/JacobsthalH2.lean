-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalAnalytic
public import JacobsthalCollision
public import JacobsthalIntervals
public import JacobsthalRoot

@[expose] public section

open Filter Real
open scoped Topology

namespace Jacobsthal

structure Windows (width : ℕ → ℕ) (primes : ℕ → Finset ℕ) (residue : ℕ → ℕ → ℕ)
    (data : ℕ → EndData) (model : ℕ → PathModel) : Prop where
  parameters : ∀ᶠ index in atTop, (data index).Parameters (width index)
  cutoff : ∀ᶠ index in atTop, (data index).center =
    ⌈exp (log (width index) / 2 + speed index * log (log (width index)) ^ 2)⌉₊
  joint : ∃ scale : ℝ, 0 < scale ∧ ∀ index, (model index).pairs scale
  collisions : CollisionEvidence model
  coverage : Tendsto (fun index ↦ (model index).law.prob
    (Paths.uncovered (model index).trace ((model index).aligned (residue index)))) atTop (𝓝 0)
  selected : ∀ᶠ index in atTop, (model index).selected (residue index) (data index)
  bands : ∃ cutoff constant : ℝ, 0 < cutoff ∧ 0 < constant ∧
    ∀ delta : ℝ, 0 < delta → delta < cutoff →
      ∃ (rate chance : ℝ) (remainder : ℕ → ℝ),
        0 < rate ∧ 0 < chance ∧ Tendsto remainder atTop (𝓝 0) ∧
        ∀ᶠ index in atTop,
          (model index).Access (primes index) (data index) delta rate chance ∧
          (model index).outside (primes index) (data index) delta ≤ remainder index + constant * delta

theorem Windows.evidence {width : ℕ → ℕ} {primes : ℕ → Finset ℕ} {residue : ℕ → ℕ → ℕ}
    {data : ℕ → EndData} {model : ℕ → PathModel} (facts : Windows width primes residue data model) :
    PathEvidence primes residue data := by
  obtain ⟨roots, bridges⟩ := facts.collisions.limits facts.joint residue
  exact ⟨model, facts.joint, facts.coverage, roots, bridges, facts.selected, facts.bands⟩

def WindowInput : Prop :=
  ∀ (width : ℕ → ℕ) (primes : ℕ → Finset ℕ) (residue : ℕ → ℕ → ℕ),
    Tendsto width atTop atTop → (∀ index, ∀ prime ∈ primes index, Nat.Prime prime) →
    Tendsto (fun index ↦ ((rootSet (width index) (residue index)).card : ℝ) * log (width index) ^ 2 /
      (width index) / log (log (width index)) ^ 2) atTop (𝓝 0) →
    ∃ data model, Windows width primes residue data model

theorem target_of_inputs (windows : WindowInput) (analytic : AnalyticInput) : Target := by
  apply target_iff.mpr
  refine ⟨fun seq ↦ ?_⟩
  obtain ⟨data, model, facts⟩ := windows seq.width seq.primes seq.residue seq.width_limit
    seq.primality seq.root_limit
  refine seq.contradiction facts.parameters ?_ facts.evidence.rho_limit analytic
  filter_upwards [facts.cutoff] with index equal
  rw [equal]
  exact (half_le_self (exp_pos (seq.centerExponent index)).le).trans (Nat.le_ceil _)

theorem supremum_of_inputs (windows : WindowInput) (analytic : AnalyticInput) :
    ∃ rate constant : ℝ, 0 < rate ∧ 0 < constant ∧ ∀ᶠ budget : ℕ in atTop,
      (sSup (gapValues budget) : ℕ) ≤ constant * ((budget : ℝ) ^ 2 *
        exp (-rate * log (log budget) ^ 2)) := by
  obtain ⟨rate, constant, ratePos, constantPos, bound⟩ := target_of_inputs windows analytic
  refine ⟨rate, constant, ratePos, constantPos, ?_⟩
  filter_upwards [bound] with budget upper
  rw [← jacobsthal_eq_sup]
  exact upper

end Jacobsthal
