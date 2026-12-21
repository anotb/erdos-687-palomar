-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Narrowed Mathlib imports for the Windows build.
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open Finset Filter
open scoped Classical Topology

noncomputable section

namespace Jacobsthal.Paths

structure Law (Sample : Type) [Fintype Sample] where
  weight : Sample → ℝ
  nonneg : ∀ sample, 0 ≤ weight sample
  total : ∑ sample, weight sample = 1

namespace Law

variable {Sample Index : Type} [Fintype Sample] (law : Law Sample)

def prob (event : Sample → Prop) : ℝ :=
  ∑ sample, if event sample then law.weight sample else 0

theorem prob_nonneg (event : Sample → Prop) : 0 ≤ law.prob event :=
  sum_nonneg fun sample _ => ite_nonneg (law.nonneg sample) le_rfl

theorem prob_le_one (event : Sample → Prop) : law.prob event ≤ 1 := by
  rw [← law.total]
  apply sum_le_sum
  intro sample _
  split
  · exact le_rfl
  · exact law.nonneg sample

theorem mono {left right : Sample → Prop} (implies : ∀ sample, left sample → right sample) :
    law.prob left ≤ law.prob right := by
  apply sum_le_sum
  intro sample _
  by_cases mem : left sample
  · simp [mem, implies sample mem]
  · simp only [ite_eq_right mem]
    exact ite_nonneg (law.nonneg sample) le_rfl

theorem union_le (left right : Sample → Prop) :
    law.prob (fun sample => left sample ∨ right sample) ≤ law.prob left + law.prob right := by
  unfold prob
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro sample _
  by_cases memLeft : left sample <;> by_cases memRight : right sample <;>
    simp [memLeft, memRight, law.nonneg sample]

theorem fibers [Fintype Index] (readout : Sample → Index) (event : Sample → Prop) :
    law.prob event = ∑ value, law.prob (fun sample => readout sample = value ∧ event sample) := by
  unfold prob
  rw [sum_comm (s := (univ : Finset Index))]
  apply sum_congr rfl
  intro sample _
  by_cases mem : event sample <;> simp [mem]

theorem restrict [Fintype Index] (readout : Sample → Index) (test : Index → Prop)
    (outcome : Sample → Prop) (scale : ℝ)
    (atoms : ∀ value, test value →
      scale * law.prob (fun sample => readout sample = value) ≤
        law.prob (fun sample => readout sample = value ∧ outcome sample)) :
    scale * law.prob (fun sample => test (readout sample)) ≤
      law.prob (fun sample => test (readout sample) ∧ outcome sample) := by
  rw [law.fibers readout (fun sample => test (readout sample)), mul_sum,
    law.fibers readout (fun sample => test (readout sample) ∧ outcome sample)]
  apply sum_le_sum
  intro value _
  have within (sample : Sample) :
      (readout sample = value ∧ test (readout sample)) ↔ (readout sample = value ∧ test value) :=
    and_congr_right fun eqv => by rw [eqv]
  simp only [← and_assoc, within]
  by_cases valid : test value
  · simpa only [valid, and_true] using atoms value valid
  · simp [prob, valid]

theorem exists_le [Fintype Index] (events : Index → Sample → Prop) :
    law.prob (fun sample => ∃ index, events index sample) ≤ ∑ index, law.prob (events index) := by
  unfold prob
  rw [sum_comm (s := (univ : Finset Index))]
  apply sum_le_sum
  intro sample _
  have pos (index : Index) (_ : index ∈ univ) :
      0 ≤ if events index sample then law.weight sample else 0 :=
    ite_nonneg (law.nonneg sample) le_rfl
  split
  · next found =>
      obtain ⟨index, valid⟩ := found
      simpa only [ite_eq_left valid] using single_le_sum pos (mem_univ index)
  · exact sum_nonneg pos

theorem disjoint_le (indices : Finset Index) (events : Index → Sample → Prop)
    (target : Sample → Prop) (covers : ∀ index ∈ indices, ∀ sample, events index sample → target sample)
    (exclusive : ∀ left ∈ indices, ∀ right ∈ indices, ∀ sample,
      events left sample → events right sample → left = right) :
    ∑ index ∈ indices, law.prob (events index) ≤ law.prob target := by
  unfold prob
  rw [sum_comm]
  apply sum_le_sum
  intro sample _
  by_cases found : ∃ index ∈ indices, events index sample
  · obtain ⟨index, present, valid⟩ := found
    rw [sum_eq_single_of_mem index present, ite_eq_left valid,
      ite_eq_left (covers index present sample valid)]
    intro other mem distinct
    exact ite_eq_right fun active => distinct (exclusive other mem index present sample active valid)
  · push Not at found
    rw [sum_eq_zero (fun index mem => ite_eq_right (found index mem))]
    exact ite_nonneg (law.nonneg sample) le_rfl

theorem exists_le_average [Nonempty Sample] (cost : Sample → ℝ) :
    ∃ sample, cost sample ≤ ∑ other, law.weight other * cost other := by
  obtain ⟨sample, _, minimal⟩ := exists_min_image univ cost univ_nonempty
  refine ⟨sample, ?_⟩
  calc
    cost sample = (∑ other, law.weight other) * cost sample := by rw [law.total, one_mul]
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum fun other present =>
        mul_le_mul_of_nonneg_left (minimal other present) (law.nonneg other)

theorem upper [Fintype Index] (readout : Sample → Index) (event : Sample → Prop)
    (bound : Index → ℝ) (atoms : ∀ value,
      law.prob (fun sample => readout sample = value ∧ event sample) ≤
        bound value * law.prob (fun sample => readout sample = value)) :
    law.prob event ≤ ∑ sample, bound (readout sample) * law.weight sample := by
  rw [law.fibers readout]
  refine (sum_le_sum (fun value _ => atoms value)).trans ?_
  unfold prob
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro sample _
  simp [mul_ite]

end Law

structure Trace (Path Prime : Type) where
  root : Path → Prime
  bridge : Path → Prime
  factors : Path → Finset Prime
  root_mem : ∀ path, root path ∈ factors path
  bridge_mem : ∀ path, bridge path ∈ factors path

variable {Path Prime Center : Type} [Fintype Path] [Fintype Prime]

def ambiguous (aligned : Prime → Center → Prop) (prime : Prime) : Prop :=
  ∃ left right, aligned prime left ∧ aligned prime right ∧ left ≠ right

def mismatch (trace : Trace Path Prime) (aligned : Prime → Center → Prop)
    (center : Center) (path : Path) : Prop :=
  ∃ prime ∈ trace.factors path, ¬aligned prime center

def uncovered (trace : Trace Path Prime) (aligned : Prime → Center → Prop) (path : Path) : Prop :=
  ∀ center, mismatch trace aligned center path

def bridgeError (coverage rootCollisions bridgeCollisions scale : ℝ) : ℝ :=
  coverage + rootCollisions + (coverage / scale + bridgeCollisions)

theorem synchronize [Nonempty Prime] [Nonempty Center]
    (law : Law Path) (independent : Law Prime) (trace : Trace Path Prime)
    (aligned : Prime → Center → Prop) {scale : ℝ} (positive : 0 < scale)
    (pairs : ∀ root bridge,
      scale * independent.weight bridge * law.prob (fun path => trace.root path = root) ≤
        law.prob (fun path => trace.root path = root ∧ trace.bridge path = bridge)) :
    ∃ center, law.prob (mismatch trace aligned center) ≤
      bridgeError (law.prob (uncovered trace aligned))
        (law.prob (fun path => ambiguous aligned (trace.root path)))
        (independent.prob (ambiguous aligned)) scale := by
  let decode (prime : Prime) : Center :=
    if found : ∃ center, aligned prime center then found.choose else Classical.arbitrary Center
  let cost (bridge : Prime) := law.prob (fun path => ¬aligned (trace.root path) (decode bridge))
  have perBridge (bridge : Prime) :
      scale * (independent.weight bridge * cost bridge) ≤
        law.prob (fun path => trace.bridge path = bridge ∧ uncovered trace aligned path) +
        scale * (if ambiguous aligned bridge then independent.weight bridge else 0) := by
    by_cases collision : ambiguous aligned bridge
    · rw [ite_eq_left collision]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (independent.nonneg bridge) (law.prob_le_one _)) positive.le).trans
        (le_add_of_nonneg_left (law.prob_nonneg _))
    rw [ite_eq_right collision, mul_zero, add_zero, ← mul_assoc]
    refine (law.restrict trace.root (fun root => ¬aligned root (decode bridge))
      (fun path => trace.bridge path = bridge) _ (fun root _ => pairs root bridge)).trans ?_
    apply law.mono
    rintro path ⟨miss, atBridge⟩
    refine ⟨atBridge, fun center => ?_⟩
    by_cases valid : aligned bridge center
    · have existsCenter : ∃ candidate, aligned bridge candidate := ⟨center, valid⟩
      have decoded : aligned bridge (decode bridge) := by
        simpa [decode, existsCenter] using existsCenter.choose_spec
      have same : center = decode bridge := by
        by_contra distinct
        exact collision ⟨center, decode bridge, valid, decoded, distinct⟩
      exact ⟨_, trace.root_mem path, same.symm ▸ miss⟩
    · exact ⟨_, trace.bridge_mem path, atBridge.symm ▸ valid⟩
  have averaged := sum_le_sum (s := univ) (fun bridge _ => perBridge bridge)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← law.fibers trace.bridge] at averaged
  obtain ⟨bridge, cheap⟩ := independent.exists_le_average cost
  have cheapBound : cost bridge ≤ law.prob (uncovered trace aligned) / scale +
      independent.prob (ambiguous aligned) := by
    apply cheap.trans
    rw [← mul_le_mul_iff_right₀ positive, mul_add, mul_div_cancel₀ _ positive.ne']
    exact averaged
  refine ⟨decode bridge, ?_⟩
  let collision := fun path => ambiguous aligned (trace.root path)
  let rootMiss := fun path => ¬aligned (trace.root path) (decode bridge)
  have inclusion (path : Path) (miss : mismatch trace aligned (decode bridge) path) :
      (uncovered trace aligned path ∨ collision path) ∨ rootMiss path := by
    by_cases rootBad : rootMiss path
    · exact Or.inr rootBad
    have rootGood : aligned (trace.root path) (decode bridge) := not_not.mp rootBad
    refine Or.inl (or_iff_not_imp_right.mpr fun unique center => ?_)
    by_cases valid : aligned (trace.root path) center
    · have same : center = decode bridge := by
        by_contra distinct
        exact unique ⟨center, decode bridge, valid, rootGood, distinct⟩
      exact same.symm ▸ miss
    · exact ⟨_, trace.root_mem path, valid⟩
  exact (law.mono inclusion).trans ((law.union_le _ rootMiss).trans
    (add_le_add (law.union_le _ collision) cheapBound))

structure Steps (Path Prime Window : Type) (horizon : ℕ) where
  window : Path → Fin horizon → Window
  first : Path → Fin horizon → Option Prime
  eligible : Window → Prime → Prop

namespace Steps

variable {Window : Type} {horizon : ℕ} (steps : Steps Path Prime Window horizon)

def history (step : Fin horizon) (path : Path) : Window × (Fin horizon → Option Prime) :=
  (steps.window path step, fun earlier => if earlier < step then steps.first path earlier else none)

def ready (bad : Finset Prime) (prime : Prime)
    (record : Window × (Fin horizon → Option Prime)) : Prop :=
  steps.eligible record.1 prime ∧ ∀ earlier, ∀ previous ∈ bad, record.2 earlier ≠ some previous

def success (bad : Finset Prime) (index : Prime × Fin horizon) (path : Path) : Prop :=
  steps.ready bad index.1 (steps.history index.2 path) ∧ steps.first path index.2 = some index.1

def hit (bad : Finset Prime) (path : Path) : Prop :=
  ∃ prime ∈ bad, ∃ step, steps.first path step = some prime

omit [Fintype Path] [Fintype Prime] in
theorem exclusive {bad : Finset Prime} {left right : Prime × Fin horizon} {path : Path}
    (leftBad : left.1 ∈ bad) (rightBad : right.1 ∈ bad)
    (leftWon : steps.success bad left path) (rightWon : steps.success bad right path) :
    left = right := by
  rcases lt_trichotomy left.2 right.2 with before | same | after
  · exact False.elim (rightWon.1.2 left.2 left.1 leftBad (by
      simpa only [history, ite_eq_left before] using leftWon.2))
  · exact Prod.ext (Option.some.inj (leftWon.2.symm.trans (same.symm ▸ rightWon.2))) same
  · exact False.elim (leftWon.1.2 right.2 right.1 rightBad (by
      simpa only [history, ite_eq_left after] using rightWon.2))

omit [Fintype Prime] in
theorem visit_le (law : Law Path) (bad : Finset Prime) (prime : Prime) :
    law.prob (fun path => ∃ step, steps.eligible (steps.window path step) prime) ≤
      law.prob (steps.hit bad) +
        ∑ step, law.prob (fun path => steps.ready bad prime (steps.history step path)) := by
  let attempt := fun step path => steps.ready bad prime (steps.history step path)
  refine le_trans ?_ (add_le_add le_rfl (law.exists_le attempt))
  refine le_trans ?_ (law.union_le _ _)
  apply law.mono
  rintro path ⟨step, valid⟩
  by_cases already : steps.hit bad path
  · exact Or.inl already
  refine Or.inr ⟨step, valid, ?_⟩
  intro earlier previous present
  by_cases before : earlier < step
  · simpa only [history, ite_eq_left before] using
      show steps.first path earlier ≠ some previous from
        fun successAt => already ⟨previous, present, earlier, successAt⟩
  · simp [history, before]

def atomBounds (law : Law Path) (bad : Finset Prime) (weight : Prime → ℝ) (rate : ℝ) : Prop :=
  ∀ prime ∈ bad, ∀ step record, steps.eligible record.1 prime →
    rate * weight prime * law.prob (fun path => steps.history step path = record) ≤
      law.prob (fun path => steps.history step path = record ∧ steps.first path step = some prime)

def visits (law : Law Path) (bad : Finset Prime) (chance : ℝ) : Prop :=
  ∀ prime ∈ bad, chance ≤
    law.prob (fun path => ∃ step, steps.eligible (steps.window path step) prime)

theorem firstMismatch [Fintype Window] (law : Law Path) (bad : Finset Prime)
    (weight : Prime → ℝ) (nonneg : ∀ prime ∈ bad, 0 ≤ weight prime)
    {rate chance : ℝ} (rateNonneg : 0 ≤ rate) (localBounds : steps.atomBounds law bad weight rate)
    (access : steps.visits law bad chance) :
    rate * (chance - law.prob (steps.hit bad)) * (∑ prime ∈ bad, weight prime) ≤
      law.prob (steps.hit bad) := by
  have perPrime (prime : Prime) (present : prime ∈ bad) :
      rate * (chance - law.prob (steps.hit bad)) * weight prime ≤
        ∑ step, law.prob (steps.success bad (prime, step)) := by
    have enough := (access prime present).trans (steps.visit_le law bad prime)
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr enough)
      (mul_nonneg rateNonneg (nonneg prime present))).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro step _
    exact law.restrict (steps.history step) (steps.ready bad prime)
      (fun path => steps.first path step = some prime) _
      (fun record valid => localBounds prime present step record valid.1)
  have single := law.disjoint_le (bad ×ˢ (univ : Finset (Fin horizon)))
    (steps.success bad) (steps.hit bad)
    (fun index mem _ won => ⟨index.1, (mem_product.mp mem).1, index.2, won.2⟩)
    (fun _ memLeft _ memRight _ => steps.exclusive
      (mem_product.mp memLeft).1 (mem_product.mp memRight).1)
  rw [sum_product] at single
  rw [mul_sum]
  exact (sum_le_sum perPrime).trans single

theorem control [Fintype Window] (law : Law Path) (trace : Trace Path Prime)
    (aligned : Prime → Center → Prop) (center : Center) (bad : Finset Prime)
    (weight : Prime → ℝ) (nonneg : ∀ prime ∈ bad, 0 ≤ weight prime)
    {rate chance : ℝ} (rateNonneg : 0 ≤ rate) (localBounds : steps.atomBounds law bad weight rate)
    (access : steps.visits law bad chance)
    (mismatched : ∀ prime ∈ bad, ¬aligned prime center)
    (recorded : ∀ path step, ∀ prime ∈ bad,
      steps.first path step = some prime → prime ∈ trace.factors path) :
    rate * (chance - law.prob (mismatch trace aligned center)) * (∑ prime ∈ bad, weight prime) ≤
      law.prob (mismatch trace aligned center) := by
  have contained : law.prob (steps.hit bad) ≤ law.prob (mismatch trace aligned center) := by
    apply law.mono
    rintro path ⟨prime, present, step, chosen⟩
    exact ⟨prime, recorded path step prime present chosen, mismatched prime present⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left contained chance) rateNonneg) (sum_nonneg nonneg)).trans
    ((steps.firstMismatch law bad weight nonneg rateNonneg localBounds access).trans contained)

end Steps

def potential (ratio progress : ℝ) : ℝ := if progress < 1 then ratio * progress else 1

theorem enterBand {Window : Type} [Fintype Window] (law : Law Path)
    (state : ℕ → Path → Window) (progress : Window → ℝ) (horizon : ℕ)
    {ratio budget edge : ℝ} (ratioPos : 0 ≤ ratio) (ratioSmall : ratio < 1)
    (budgetPos : 0 ≤ budget) (initial : ∀ path, progress (state 0 path) ≤ edge)
    (startPos : ∀ path, 0 ≤ progress (state 0 path))
    (finish : ∀ path, 1 ≤ progress (state horizon path))
    (grows : ∀ step, step < horizon → ∀ path,
      progress (state (step + 1) path) < 1 →
        progress (state step path) ≤ ratio * progress (state (step + 1) path))
    (tail : ∀ step, step < horizon → ∀ window, progress window < 1 →
      law.prob (fun path => state step path = window ∧ edge < progress (state (step + 1) path)) ≤
        budget * ((1 - ratio) * progress window) *
          law.prob (fun path => state step path = window)) :
    1 - budget ≤ law.prob (fun path => ∃ step ≤ horizon,
      1 ≤ progress (state step path) ∧ progress (state step path) ≤ edge) := by
  let entered := fun stop path => ∃ step ≤ stop,
    1 ≤ progress (state step path) ∧ progress (state step path) ≤ edge
  let missed := fun stop path => ¬entered stop path ∧ edge < progress (state stop path)
  let leap := fun step path => progress (state step path) < 1 ∧
    edge < progress (state (step + 1) path)
  let charge := fun window => if progress window < 1 then
    budget * ((1 - ratio) * progress window) else 0
  let credit := fun stop path => budget * potential ratio (progress (state stop path))
  have increment (step : ℕ) (within : step < horizon) (path : Path) :
      credit step path + charge (state step path) ≤ credit (step + 1) path := by
    dsimp [credit, charge, potential]
    by_cases small : progress (state step path) < 1
    · rw [ite_eq_left small, ite_eq_left small, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ budgetPos
      split
      · next below => linarith [grows step within path below]
      · linarith
    · have next : ¬progress (state (step + 1) path) < 1 := by
        intro below
        have := mul_le_mul_of_nonneg_left below.le ratioPos
        linarith [grows step within path below]
      rw [ite_eq_right small, ite_eq_right small, ite_eq_right next, add_zero]
  have paid (stop : ℕ) (within : stop ≤ horizon) :
      law.prob (missed stop) ≤ ∑ path, credit stop path * law.weight path := by
    induction stop with
    | zero =>
      have empty (path : Path) : ¬missed 0 path := fun failure => (initial path).not_gt failure.2
      simp only [Law.prob, ite_eq_right (empty _), sum_const_zero]
      apply sum_nonneg
      intro path _
      exact mul_nonneg (mul_nonneg budgetPos
        (ite_nonneg (mul_nonneg ratioPos (startPos path)) zero_le_one)) (law.nonneg path)
    | succ step inductionHyp =>
      have prev : step ≤ horizon := Nat.le_of_succ_le within
      have contains (path : Path) (failure : missed (step + 1) path) :
          missed step path ∨ leap step path := by
        have prior : ¬entered step path := by
          rintro ⟨time, early, good⟩
          exact failure.1 ⟨time, Nat.le_succ_of_le early, good⟩
        by_cases below : progress (state step path) < 1
        · exact Or.inr ⟨below, failure.2⟩
        exact Or.inl ⟨prior, lt_of_not_ge fun near =>
          prior ⟨step, le_rfl, not_lt.mp below, near⟩⟩
      have expense : law.prob (leap step) ≤ ∑ path, charge (state step path) * law.weight path := by
        apply law.upper (state step) _ charge
        intro window
        by_cases below : progress window < 1
        · unfold charge
          rw [ite_eq_left below]
          exact (law.mono (fun _ active => ⟨active.1, active.2.2⟩)).trans
            (tail step within window below)
        · have empty (path : Path) : ¬(state step path = window ∧ leap step path) := by
            rintro ⟨same, active, _⟩
            exact below (same ▸ active)
          simp [charge, below, Law.prob, empty]
      refine ((law.mono contains).trans (law.union_le _ _)).trans
        ((add_le_add (inductionHyp prev) expense).trans ?_)
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro path _
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (increment step within path) (law.nonneg path)
  have totalMiss : law.prob (missed horizon) ≤ budget := by
    refine (paid horizon le_rfl).trans ?_
    simp [credit, potential, (finish _).not_gt, ← mul_sum, law.total]
  have full : 1 ≤ law.prob (fun path => entered horizon path ∨ missed horizon path) := by
    have every (path : Path) : entered horizon path ∨ missed horizon path := by
      by_cases seen : entered horizon path
      · exact Or.inl seen
      exact Or.inr ⟨seen, lt_of_not_ge fun near => seen ⟨horizon, le_rfl, finish path, near⟩⟩
    simp [Law.prob, every, law.total]
  exact sub_le_iff_le_add.mpr
    ((full.trans (law.union_le _ _)).trans (add_le_add le_rfl totalMiss))

theorem synchronize_tendsto {Samples Labels Candidates : ℕ → Type}
    [∀ index, Fintype (Samples index)] [∀ index, Fintype (Labels index)]
    [∀ index, Nonempty (Labels index)] [∀ index, Nonempty (Candidates index)]
    (law : ∀ index, Law (Samples index)) (independent : ∀ index, Law (Labels index))
    (trace : ∀ index, Trace (Samples index) (Labels index))
    (aligned : ∀ index, Labels index → Candidates index → Prop)
    {scale : ℝ} (positive : 0 < scale)
    (pairs : ∀ index root bridge,
      scale * (independent index).weight bridge *
        (law index).prob (fun path => (trace index).root path = root) ≤
      (law index).prob (fun path =>
        (trace index).root path = root ∧ (trace index).bridge path = bridge))
    (coverage : Tendsto (fun index =>
      (law index).prob (uncovered (trace index) (aligned index))) atTop (𝓝 0))
    (rootCollisions : Tendsto (fun index => (law index).prob
      (fun path => ambiguous (aligned index) ((trace index).root path))) atTop (𝓝 0))
    (bridgeCollisions : Tendsto (fun index =>
      (independent index).prob (ambiguous (aligned index))) atTop (𝓝 0)) :
    ∃ center : ∀ index, Candidates index, Tendsto (fun index =>
      (law index).prob (mismatch (trace index) (aligned index) (center index))) atTop (𝓝 0) := by
  choose center estimate using fun index => synchronize (law index) (independent index)
    (trace index) (aligned index) positive (pairs index)
  refine ⟨center, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun index => (law index).prob_nonneg _) estimate⟩
  simpa only [bridgeError, zero_div, add_zero] using
    (coverage.add rootCollisions).add ((coverage.div_const scale).add bridgeCollisions)

theorem weight_tendsto {loss mass : ℕ → ℝ} {rate chance : ℝ}
    (ratePos : 0 < rate) (chancePos : 0 < chance)
    (small : Tendsto loss atTop (𝓝 0))
    (nonneg : ∀ᶠ index in atTop, 0 ≤ mass index)
    (control : ∀ᶠ index in atTop, rate * (chance - loss index) * mass index ≤ loss index) :
    Tendsto mass atTop (𝓝 0) := by
  have half : 0 < chance / 2 := half_pos chancePos
  have upper : Tendsto (fun index => loss index / (rate * (chance / 2))) atTop (𝓝 0) := by
    simpa only [zero_div] using small.div_const (rate * (chance / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper nonneg ?_
  filter_upwards [nonneg, control, small.eventually_lt_const half] with index pos bound tiny
  rw [le_div_iff₀ (mul_pos ratePos half), mul_comm]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show chance / 2 ≤ chance - loss index by linarith) ratePos.le)
    pos).trans bound

theorem trim_tendsto {loss total : ℕ → ℝ} {cutoff constant : ℝ}
    (small : Tendsto loss atTop (𝓝 0)) (nonneg : ∀ᶠ index in atTop, 0 ≤ total index)
    (cutoffPos : 0 < cutoff) (constantPos : 0 < constant)
    (trim : ∀ delta : ℝ, 0 < delta → delta < cutoff →
      ∃ (rate chance : ℝ) (interior remainder : ℕ → ℝ),
        0 < rate ∧ 0 < chance ∧ Tendsto remainder atTop (𝓝 0) ∧
        ∀ᶠ index in atTop, 0 ≤ interior index ∧
          rate * (chance - loss index) * interior index ≤ loss index ∧
          total index ≤ interior index + remainder index + constant * delta) :
    Tendsto total atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun lower neg => nonneg.mono fun _ pos => neg.trans_le pos, ?_⟩
  intro epsilon positive
  obtain ⟨delta, deltaPos, deltaSmall⟩ := exists_between
    (lt_min cutoffPos (div_pos positive constantPos))
  obtain ⟨rate, chance, interior, remainder, ratePos, chancePos, error, estimates⟩ :=
    trim delta deltaPos (lt_min_iff.mp deltaSmall).1
  have inner : Tendsto interior atTop (𝓝 0) := weight_tendsto ratePos chancePos small
    (estimates.mono fun _ facts => facts.1) (estimates.mono fun _ facts => facts.2.1)
  have deltaBound : constant * delta < epsilon := by
    rw [mul_comm]
    exact (lt_div_iff₀ constantPos).mp (lt_min_iff.mp deltaSmall).2
  have tiny := (inner.add error).eventually_lt_const
    (show (0 : ℝ) + 0 < epsilon - constant * delta by linarith)
  filter_upwards [estimates, tiny] with index facts bound
  exact facts.2.2.trans_lt (lt_sub_iff_add_lt.mp bound)

end Jacobsthal.Paths
