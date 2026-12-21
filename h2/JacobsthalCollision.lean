-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBridge

@[expose] public section

open Finset Filter
open scoped Classical Topology

noncomputable section

namespace Jacobsthal

open Paths

theorem distinctFactors_le_log (number : ℕ) : number.primeFactors.card ≤ Nat.log 2 number := by
  by_cases zero : number = 0
  · simp [zero]
  apply Nat.le_log_of_pow_le (by decide)
  calc
    2 ^ number.primeFactors.card = ∏ _prime ∈ number.primeFactors, 2 := by rw [prod_const]
    _ ≤ ∏ prime ∈ number.primeFactors, prime :=
      prod_le_prod fun _ listed => (Nat.prime_of_mem_primeFactors listed).two_le
    _ ≤ number := Nat.le_of_dvd (Nat.pos_of_ne_zero zero) number.prod_primeFactors_dvd

namespace PathModel

variable (model : PathModel)

def fraction (candidate : Fin (model.candidateCount + 1)) : ℚ :=
  (model.numerator candidate : ℚ) / model.denominator candidate

def determinant (left right : Fin (model.candidateCount + 1)) : ℤ :=
  model.numerator left * model.denominator right - model.numerator right * model.denominator left

theorem determinant_ne (distinct : Function.Injective model.fraction)
    {left right : Fin (model.candidateCount + 1)} (different : left ≠ right) :
    model.determinant left right ≠ 0 := by
  intro zero
  apply different
  apply distinct
  have first : (model.denominator left : ℚ) ≠ 0 := by exact_mod_cast (model.positive left).ne'
  have second : (model.denominator right : ℚ) ≠ 0 := by exact_mod_cast (model.positive right).ne'
  unfold fraction
  rw [div_eq_div_iff first second]
  exact_mod_cast sub_eq_zero.mp zero

theorem divides_determinant {residue : ℕ → ℕ} {prime : Fin (model.bound + 1)}
    {left right : Fin (model.candidateCount + 1)} (first : model.aligned residue prime left)
    (second : model.aligned residue prime right) :
    prime.val ∣ (model.determinant left right).natAbs := by
  have leftCong := Int.ModEq.mul_right (model.denominator right : ℤ) first
  have rightCong := Int.ModEq.mul_right (model.denominator left : ℤ) second
  rw [show (model.denominator right : ℤ) * residue prime.val * model.denominator left =
      (model.denominator left : ℤ) * residue prime.val * model.denominator right by ring] at rightCong
  exact Int.natCast_dvd.mp (rightCong.trans leftCong.symm).dvd

def collisionPrimes : Finset ℕ :=
  (univ : Finset (Fin (model.candidateCount + 1) × Fin (model.candidateCount + 1))).biUnion
    fun pair => (model.determinant pair.1 pair.2).natAbs.primeFactors

theorem mem_collisionPrimes (distinct : Function.Injective model.fraction) {residue : ℕ → ℕ}
    {prime : Fin (model.bound + 1)} (primality : prime.val.Prime)
    (collision : ambiguous (model.aligned residue) prime) : prime.val ∈ model.collisionPrimes := by
  obtain ⟨left, right, first, second, different⟩ := collision
  exact mem_biUnion.mpr ⟨(left, right), mem_univ _,
    primality.mem_primeFactors (model.divides_determinant first second)
      (Int.natAbs_ne_zero.mpr (model.determinant_ne distinct different))⟩

theorem collisionPrimes_card {height : ℕ}
    (bounded : ∀ left right, (model.determinant left right).natAbs ≤ height) :
    model.collisionPrimes.card ≤ (model.candidateCount + 1) ^ 2 * Nat.log 2 height := by
  unfold collisionPrimes
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _pair : Fin (model.candidateCount + 1) × Fin (model.candidateCount + 1),
        Nat.log 2 height := sum_le_sum fun pair _ =>
      (distinctFactors_le_log _).trans (Nat.log_mono_right (bounded pair.1 pair.2))
    _ = _ := by simp [pow_two]

theorem independent_prime {scale : ℝ} (positive : 0 < scale) (joint : model.pairs scale)
    (prime : Fin (model.bound + 1)) (supported : 0 < model.independent.weight prime) :
    prime.val.Prime := by
  have lower := model.law.restrict model.trace.root (fun _ => True)
    (fun path => model.trace.bridge path = prime) (scale * model.independent.weight prime)
    (fun root _ => joint root prime)
  by_contra notPrime
  have absent (path : Fin model.pathCount) : model.trace.bridge path ≠ prime := by
    intro same
    exact notPrime (same ▸ model.primality path _ (model.trace.bridge_mem path))
  simp [Law.prob, absent, model.law.total] at lower
  exact (mul_pos positive supported).not_ge lower

def collisionBudget (height : ℕ) (atom : ℝ) : ℝ :=
  (((model.candidateCount + 1) ^ 2 * Nat.log 2 height : ℕ) : ℝ) * atom

theorem ambiguous_le {Sample : Type} [Fintype Sample] (law : Law Sample)
    (readout : Sample → Fin (model.bound + 1)) (residue : ℕ → ℕ)
    (support : ∀ sample, 0 < law.weight sample → (readout sample).val.Prime)
    (distinct : Function.Injective model.fraction) {height : ℕ} {atom : ℝ}
    (bounded : ∀ left right, (model.determinant left right).natAbs ≤ height)
    (atomPos : 0 ≤ atom) (small : ∀ prime, law.prob (fun sample => readout sample = prime) ≤ atom) :
    law.prob (fun sample => ambiguous (model.aligned residue) (readout sample)) ≤
      model.collisionBudget height atom := by
  let labels := (univ : Finset (Fin (model.bound + 1))).filter
    fun prime => prime.val ∈ model.collisionPrimes
  have count : labels.card ≤ model.collisionPrimes.card :=
    card_le_card_of_injOn Fin.val (fun _ mem => (mem_filter.mp mem).2) Fin.val_injective.injOn
  rw [law.fibers readout]
  calc
    _ ≤ ∑ prime : Fin (model.bound + 1),
        if prime.val ∈ model.collisionPrimes then atom else 0 := by
      apply sum_le_sum
      intro prime _
      split
      · exact (law.mono (fun _ event => event.1)).trans (small prime)
      · next absent =>
          apply sum_nonpos
          intro sample _
          split
          · next active =>
              exact le_of_not_gt fun positive => absent (active.1 ▸
                model.mem_collisionPrimes distinct (support sample positive) active.2)
          · exact le_rfl
    _ = (labels.card : ℝ) * atom := by rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast count.trans (model.collisionPrimes_card bounded)) atomPos

structure CollisionBounds (height : ℕ) (atom : ℝ) : Prop where
  distinct : Function.Injective model.fraction
  bounded : ∀ left right, (model.determinant left right).natAbs ≤ height
  atomPos : 0 ≤ atom
  roots : ∀ prime, model.law.prob (fun path => model.trace.root path = prime) ≤ atom
  bridges : ∀ prime, model.independent.weight prime ≤ atom

theorem collision_bounds {height : ℕ} {atom scale : ℝ} (bounds : model.CollisionBounds height atom)
    (positive : 0 < scale) (joint : model.pairs scale) (residue : ℕ → ℕ) :
    model.law.prob (fun path => ambiguous (model.aligned residue) (model.trace.root path)) ≤
      model.collisionBudget height atom ∧
    model.independent.prob (ambiguous (model.aligned residue)) ≤ model.collisionBudget height atom := by
  constructor
  · exact model.ambiguous_le model.law model.trace.root residue
      (fun path _ => model.primality path _ (model.trace.root_mem path))
      bounds.distinct bounds.bounded bounds.atomPos bounds.roots
  · refine model.ambiguous_le model.independent id residue (model.independent_prime positive joint)
      bounds.distinct bounds.bounded bounds.atomPos ?_
    intro prime
    unfold Law.prob
    rw [sum_eq_single_of_mem prime (mem_univ _)]
    · split
      · exact bounds.bridges prime
      · exact bounds.atomPos
    · exact fun _ _ other => ite_eq_right other

end PathModel

def CollisionEvidence (model : ℕ → PathModel) : Prop :=
  ∃ (height : ℕ → ℕ) (atom : ℕ → ℝ),
    (∀ᶠ index in atTop, (model index).CollisionBounds (height index) (atom index)) ∧
    Tendsto (fun index => (model index).collisionBudget (height index) (atom index)) atTop (𝓝 0)

theorem CollisionEvidence.limits {model : ℕ → PathModel} (evidence : CollisionEvidence model)
    (joint : ∃ scale : ℝ, 0 < scale ∧ ∀ index, (model index).pairs scale)
    (residue : ℕ → ℕ → ℕ) :
    Tendsto (fun index => (model index).law.prob (fun path =>
      ambiguous ((model index).aligned (residue index)) ((model index).trace.root path)))
      atTop (𝓝 0) ∧
    Tendsto (fun index => (model index).independent.prob
      (ambiguous ((model index).aligned (residue index)))) atTop (𝓝 0) := by
  obtain ⟨height, atom, hypotheses, vanishes⟩ := evidence
  obtain ⟨scale, positive, pairs⟩ := joint
  have bounds := hypotheses.mono fun index valid =>
    (model index).collision_bounds valid positive (pairs index) (residue index)
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds vanishes
      (Eventually.of_forall fun index => (model index).law.prob_nonneg _)
      (bounds.mono fun _ both => both.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds vanishes
      (Eventually.of_forall fun index => (model index).independent.prob_nonneg _)
      (bounds.mono fun _ both => both.2)⟩

end Jacobsthal
