/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.CoreScale
public import OAI.NumberTheory.Jacobsthal.Estimates.RootCutoffSurvivors

@[expose] public section

namespace LogGain.Source
open Filter OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open SievePartition StoppedCountVertex StoppedCountAdapters LogarithmicBinPartition
open LargePrimeDeletion RootCutoffSurvivors
private theorem positive_board (Y k : ℕ) (a : ℕ → ℕ) :
    residueCandidates Y ∅ (cutoffPrimes k) a = LogGain.survivors k Y a := by
  ext m
  rw [mem_residueCandidates, LogGain.mem_survivors, Finset.mem_Icc]
  constructor
  · rintro ⟨hm1, hmY, _, havoid⟩
    refine ⟨⟨hm1,hmY⟩, fun p hp hprime => ?_⟩
    exact havoid p (mem_cutoffPrimes.mpr ⟨hprime,Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)⟩)
  · rintro ⟨⟨hm1,hmY⟩,havoid⟩
    refine ⟨hm1,hmY,by simp, fun p hp => ?_⟩
    obtain ⟨hprime,hbound⟩ := mem_cutoffPrimes.mp hp
    exact havoid p (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hbound)) hprime

theorem normalized_at_of_root
    (node : ℝ → PrimeHistories.Node) (euler : ℕ → ℝ) (c : ℝ)
    (hroot : ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
      c * ((lengthAt z : ℝ) * euler ⌊width z⌋₊ / (depth z)^2)
        ≤ countSurvivors (lengthAt z) (cutoffPrimes ⌊width z⌋₊) a
          (rootVertex (node z) ∅ (sourcePrimeSet (width z) z)
            ((lengthAt z : ℝ)*euler ⌊width z⌋₊))) : ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
      c * ((lengthAt z : ℝ) * euler ⌊width z⌋₊ / (depth z)^2)
        ≤ ((LogGain.survivors ⌊z⌋₊ (lengthAt z) a).card : ℝ) := by
  filter_upwards [hroot, (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (1:ℝ)), eventually_gt_atTop (1:ℝ)] with z hz hw hz1
  have hwt : width z ≤ z := by
    have hlog : 0 < Real.log z := Real.log_pos hz1
    have hl : 1 ≤ Real.log (Real.log z) := hw
    have h₁ : width z ≤ Real.log z := div_le_self hlog.le (by nlinarith)
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < z)]
  intro a
  have h := hz a
  unfold countSurvivors at h
  change _ ≤ ((SievePartition.survivors (residueCandidates (lengthAt z) ∅
    (cutoffPrimes ⌊width z⌋₊) a) (sourcePrimeSet (width z) z) (residueBad a)).card : ℝ) at h
  rw [residue_survivors_union, source_cutoff_union hwt, positive_board] at h
  exact h
end LogGain.Source
