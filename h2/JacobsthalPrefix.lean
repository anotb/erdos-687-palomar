-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalMertens
public import JacobsthalLive

@[expose] public section

open Real MeasureTheory
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Node

def logDensity (point : ℝ) := 1 / (1 + point)

theorem density_continuous {lower upper : ℝ} (fromTwo : 2 ≤ lower) :
    ContinuousOn logDensity (Set.Icc lower upper) := by
  refine continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_
  intro point membership
  change 1 + point ≠ 0
  linarith [membership.1]

theorem density_integral {lower upper : ℝ} (fromTwo : 2 ≤ lower) (ordered : lower ≤ upper) :
    (∫ point in lower..upper, logDensity point) = log (1 + upper) - log (1 + lower) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun point => log (1 + point))
  · intro point membership
    rw [Set.uIcc_of_le ordered] at membership
    exact ((hasDerivAt_id' point).const_add 1).log (by linarith [membership.1])
  · exact (density_continuous fromTwo).intervalIntegrable_of_Icc ordered

variable {width : ℕ} {bottom : ℝ} {node : Node}

theorem Valid.state_bounds (valid : Valid width bottom node) (active : ¬node.stopped) :
    2 ≤ node.height / node.top ∧ node.height / node.top ≤ node.height / bottom :=
  ⟨(le_div_iff₀ valid.top_pos).mpr (valid.margin active),
    div_le_div_of_nonneg_left valid.height_pos.le valid.bottom_pos valid.top_le⟩

theorem Valid.left_bound (valid : Valid width bottom node) (active : ¬node.stopped) :
    2 ≤ leftEnd node := by
  unfold leftEnd
  split
  next upper =>
    have state := (le_div_iff₀ valid.top_pos).mpr (valid.upper_margin active upper)
    linarith
  next => exact le_trans (by norm_num) (le_max_left _ _)

theorem live_prefix (valid : Valid width bottom node) (active : ¬node.stopped) (big : 16 ≤ bottom)
    {stop : ℝ} (inside : stop ∈ Set.Icc (leftEnd node) (node.height / bottom)) :
    (∑ prime ∈ liveSet bottom node with location node prime ≤ stop, (1 : ℝ) / prime) ≤
      (∫ point in leftEnd node..stop, logDensity point) + Mertens.allowance bottom := by
  have far := valid.left_bound active
  have heightPos := valid.height_pos
  have startPos : 0 < 1 + leftEnd node := by linarith
  have stopPos : 0 < 1 + stop := by linarith [inside.1]
  have enough : bottom / 2 ≤ node.height / (1 + stop) := by
    rw [le_div_iff₀ stopPos]
    linarith [(le_div_iff₀ valid.bottom_pos).mp inside.2, valid.top_le, valid.size]
  have order := div_le_div_of_nonneg_left heightPos.le startPos (add_le_add_right inside.1 1)
  rw [density_integral far inside.1, show log (1 + stop) - log (1 + leftEnd node) =
      log (node.height / (1 + leftEnd node)) - log (node.height / (1 + stop)) by
        rw [log_div heightPos.ne' startPos.ne', log_div heightPos.ne' stopPos.ne']; ring]
  apply Mertens.primes_in_slab big enough order
  intro prime member
  obtain ⟨inLive, small⟩ := Finset.mem_filter.mp member
  have fromStart := (live_location valid active inLive).1
  obtain ⟨isPrime, above, _⟩ := mem_band.mp (Finset.mem_filter.mp inLive).1
  have pos := valid.bottom_pos.trans_le above
  change (node.height - log prime) / log prime ≤ stop at small
  change leftEnd node ≤ (node.height - log prime) / log prime at fromStart
  refine ⟨isPrime, (div_le_iff₀ stopPos).mpr ?_, (le_div_iff₀ startPos).mpr ?_⟩
  · linarith [(div_le_iff₀ pos).mp small]
  · linarith [(le_div_iff₀ pos).mp fromStart]

end Jacobsthal.Signed.Node
