-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSparsePaths

@[expose] public section

open Real Finset

namespace Jacobsthal.Cartesian

open Denominator Signed Signed.Boundary

theorem Packet.bounds {ell : ℝ} {window : ℕ} {residue : ℕ → ℕ}
    (packet : Packet ell window residue) :
    packet.prime ≤ window ∧ packet.width ≤ window ∧ packet.start ≤ window ∧
      packet.group.1 ≤ window ∧ (∀ slot, packet.group.2 slot ≤ window) ∧
      (∀ slot pick, packet.draw.modulus slot pick ≤ window) := by
  have narrow : packet.width ≤ window := by
    rw [packet.child]
    exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have widthPos : 0 < (packet.width : ℝ) := Nat.cast_pos.mpr packet.positive
  have widthLog : 0 ≤ log packet.width := log_nonneg (Nat.one_le_cast.mpr packet.positive)
  have primeBound : packet.prime ≤ window := by
    obtain ⟨isPrime, _, below⟩ := mem_band.mp packet.panel
    have windowPos := widthPos.trans_le (Nat.cast_le.mpr narrow)
    exact Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr isPrime.pos) windowPos).mp
      (by linarith only [below, packet.large]))
  have large : 10 ≤ ell := by linarith only [packet.ready.1]
  have ellPos : 0 < ell := by linarith
  have startPos : 0 < (packet.start : ℝ) :=
    zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg packet.start)).mp
      ((sq_pos_of_pos ellPos).trans_le packet.high))
  have startLog : log packet.start ≤ log packet.width := by
    have lower := log_le_log startPos (show (packet.start : ℝ) ≤ 2 * packet.start by linarith)
    linarith only [lower, packet.upper, widthLog]
  have startBound := Nat.cast_le.mp ((log_le_log_iff startPos widthPos).mp startLog)
  obtain ⟨part, member, same⟩ := mem_image.mp packet.success.listed
  change part ∈ Square.retained (denominators ell packet.width packet.start) ell
    (log packet.width - log packet.start) at member
  have supplied := tuple_supply packet.eligible packet.ready.1 member
  have coreBound : packet.group.1 ≤ packet.width := by
    have small : gain ell ≤ log packet.start := by
      unfold gain
      linarith only [packet.high, sq_nonneg ell]
    apply Nat.cast_le (α := ℝ) |>.mp
    calc
      _ ≤ Square.size part := by
        rw [← same, ← original_size packet.eligible packet.ready.1 member]
        refine le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_prod₀ fun slot _ => ?_)
        exact Nat.one_le_cast.mpr (supply_mem (supplied slot)).1.one_le
      _ ≤ exp (log packet.width - log packet.start + gain ell) :=
        Square.active_bound packet.eligible (mem_filter.mp member).1
      _ ≤ exp (log packet.width) := exp_le_exp.mpr (by linarith only [small])
      _ = _ := exp_log widthPos
  have slots : 1 ≤ (Denominator.depth ell : ℝ) := Nat.one_le_cast.mpr packet.eligible.slots
  have level (slot : Fin (Denominator.depth ell)) :
      base (packet.group.2 slot) ≤ log packet.width / 100 := by
    have fits := (mem_arrangements.mp (tuple_fits packet.eligible packet.ready.1 member)).1 slot
    have short := (packet.eligible.primes _ (supplied slot)).2.2
    rw [← same]
    exact (mem_bin.mp fits).2.1.le.trans (short.trans
      (div_le_div_of_nonneg_left widthLog (by norm_num) (by linarith only [slots])))
  have reserve : 10 * gap ≤ log packet.width := by
    linarith only [packet.ready.2.1, mul_le_mul_of_nonneg_right large ellPos.le,
      packet.high, startLog]
  refine ⟨primeBound, narrow, startBound.trans narrow, coreBound.trans narrow, ?_, ?_⟩
  · intro slot
    have lower : (packet.group.2 slot : ℝ) ≤ base (packet.group.2 slot) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [gap_large] : 1 ≤ gap)
    have upper : (packet.group.2 slot : ℝ) ≤ packet.width := by
      linarith only [lower, level slot, widthLog, log_le_sub_one_of_pos widthPos]
    exact (Nat.cast_le.mp upper).trans narrow
  · intro slot pick
    obtain ⟨isPrime, _, upper⟩ := mem_bin.mp (packet.success.bins slot pick)
    have below : log (packet.draw.modulus slot pick) ≤ log packet.width := by
      linarith only [upper, level slot, reserve, widthLog]
    exact (Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr isPrime.pos) widthPos).mp below)).trans
      narrow

end Jacobsthal.Cartesian
