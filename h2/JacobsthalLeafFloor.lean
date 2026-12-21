-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalFirstLaw
public import JacobsthalScheduled

@[expose] public section

open Real

namespace Jacobsthal.Signed.Boundary

open Node

theorem leaf_large {width bound : ℕ} {bottom : ℝ} (big : log (↑bound + 1 : ℝ) < bottom)
    (fits : bottom ≤ log width / 3) (residue : ℕ → ℕ)
    (index : Envelope.Slots width bottom residue) :
    bound ≤ cutWidth width (Envelope.endpoint index) := by
  have positive : 0 < bottom :=
    (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg bound))).trans_lt big
  have valid : Valid width bottom (Envelope.endpoint index) :=
    ((valid_root residue positive fits).leaf (List.get_mem _ index)).1
  have widthPos : 0 < (width : ℝ) := Nat.cast_pos.mpr valid.width_pos
  have divisorPos : 0 < ((Envelope.endpoint index).frame.divisor : ℝ) :=
    Nat.cast_pos.mpr valid.divisor_pos
  have larger := big.trans_le (valid.top_le.trans valid.size)
  rw [valid.height_eq, log_lt_log_iff (by positivity) (div_pos widthPos divisorPos)] at larger
  have strict : bound * (Envelope.endpoint index).frame.divisor < width := by
    exact_mod_cast (lt_div_iff₀ divisorPos).mp
      ((lt_add_one (bound : ℝ)).trans larger)
  exact (Nat.le_div_iff_mul_le valid.divisor_pos).mpr (by omega)

theorem Inputs.leaf_floor {profile : Profile} {threshold constant : ℝ}
    (facts : Inputs profile threshold constant) {width : ℕ} {bottom : ℝ}
    (big : 2 * threshold + 16 ≤ bottom) (fits : bottom ≤ log width / 3)
    (residue : ℕ → ℕ) (index : Envelope.Slots width bottom residue) :
    1 ≤ endpointEnergy profile (constant + 1) width (Envelope.endpoint index) := by
  have round : log ((⌈exp (2 * threshold)⌉₊ : ℝ) + 1) < bottom := by
    refine lt_of_lt_of_le ?_ big
    rw [log_lt_iff_lt_exp (by positivity), exp_add]
    have allowance := mul_le_mul_of_nonneg_left (add_one_le_exp 16)
      (exp_pos (2 * threshold)).le
    linarith only [allowance, Nat.ceil_lt_add_one (exp_pos (2 * threshold)).le,
      add_one_le_exp (2 * threshold), facts.high]
  have large := leaf_large round fits residue index
  have enough := (Nat.le_ceil (exp (2 * threshold))).trans (Nat.cast_le.mpr large)
  exact facts.energy_one ((le_log_iff_exp_le ((exp_pos _).trans_le enough)).mpr enough) _

end Jacobsthal.Signed.Boundary
