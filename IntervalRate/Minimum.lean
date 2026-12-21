module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The deterministic interval minimum of Banks, Ford and Tao

The closed interval [0,y] has precisely floor(y) + 1 positions for y ≥ 0.
Working at this slightly larger integer length handles both endpoints
and the strict prime cutoff in the root estimate.
-/

open Filter Finset
open scoped Classical
noncomputable section

namespace BanksFordTao

def sifted (y : ℝ) (a : ℕ → ℕ) : Finset ℕ :=
  (Icc 0 ⌊y⌋₊).filter fun n =>
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.sqrt (y / Real.log y) → ¬ n ≡ a p [MOD p]

def W (y : ℝ) : ℕ :=
  sInf (Set.range fun a : ℕ → ℕ => (sifted y a).card)

theorem W_attained (y : ℝ) : ∃ a : ℕ → ℕ, (sifted y a).card = W y :=
  Nat.sInf_mem (s := Set.range fun a : ℕ → ℕ => (sifted y a).card) (Set.range_nonempty _)

theorem W_le (y : ℝ) (a : ℕ → ℕ) : W y ≤ (sifted y a).card :=
  Nat.sInf_le (s := Set.range fun f : ℕ → ℕ => (sifted y f).card) ⟨a, rfl⟩

def Rate : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop,
    c * y * (Real.log (Real.log y))^2 / (Real.log y)^2 ≤ (W y : ℝ)

private theorem candidates_subset {y : ℝ} (hy : 0 ≤ y) (hy' : 1 ≤ Real.log y)
    (a : ℕ → ℕ) :
    ((range (⌊y⌋₊ + 1)).filter fun n =>
       ∀ p : ℕ, p.Prime → (p : ℝ) < Real.sqrt ((⌊y⌋₊ + 1 : ℕ) : ℝ) →
         n % p ≠ a p % p) ⊆ sifted y a := by
  have hlt : y / Real.log y < ((⌊y⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact lt_of_le_of_lt (div_le_self hy hy') (Nat.lt_floor_add_one y)
  intro n hn
  obtain ⟨hn₀, hn₁⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_of_lt_succ
    (mem_range.mp hn₀)⟩, ?_⟩
  intro p hp hcut
  exact hn₁ p hp (hcut.trans_lt (Real.sqrt_lt_sqrt (div_nonneg hy (by linarith)) hlt))

private theorem round_bound {c y m : ℝ} (hc : 0 < c) (hy : 2 ≤ y)
    (hl : 1 ≤ Real.log y) (hm : y ≤ m) (hu : m ≤ y + 1) :
    c / 4 * y * (Real.log (Real.log y))^2 / (Real.log y)^2 ≤
      c * m * (Real.log (Real.log m))^2 / (Real.log m)^2 := by
  have hy₀ : 0 < y := by linarith
  have hlog₀ : 0 < Real.log y := by linarith
  have hlog := Real.log_le_log hy₀ hm
  have hlog₁ := hlog₀.trans_le hlog
  have hlog₂ := Real.log_le_log hlog₀ hlog
  have hs : (Real.log (Real.log y))^2 ≤ (Real.log (Real.log m))^2 :=
    pow_le_pow_left₀ (Real.log_nonneg hl) hlog₂ _
  have hcomp : m ≤ y^2 := by nlinarith
  have hmul : Real.log m ≤ 2 * Real.log y := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (hy₀.trans_le hm) hcomp
  calc
    _ = c * y * (Real.log (Real.log y))^2 / (2 * Real.log y)^2 := by ring
    _ ≤ c * y * (Real.log (Real.log y))^2 / (Real.log m)^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hlog₁.le hmul _)
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hm hc.le) hs (sq_nonneg _)
        (mul_nonneg hc.le (hy₀.le.trans hm))) (sq_nonneg _)

theorem of_integer_bound
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ a : ℕ → ℕ,
      c * (m : ℝ) * (Real.log (Real.log m))^2 / (Real.log m)^2 ≤
        (((range m).filter fun n =>
          ∀ p : ℕ, p.Prime → (p : ℝ) < Real.sqrt m → n % p ≠ a p % p).card : ℝ)) :
    Rate := by
  obtain ⟨c, hc, hlarge⟩ := h
  refine ⟨c / 4, by positivity, ?_⟩
  have ht : Tendsto (fun y : ℝ => ⌊y⌋₊ + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) (tendsto_nat_floor_atTop (α := ℝ))
  filter_upwards [ht.eventually hlarge, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with y hm hy hl
  have hy₀ : 0 ≤ y := by linarith
  obtain ⟨a, ha⟩ := W_attained y
  rw [← ha]
  have hm' : y ≤ ((⌊y⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one y).le
  exact (round_bound hc hy hl hm' (by
    push_cast
    exact add_le_add_left (Nat.floor_le hy₀) _)).trans
    ((hm a).trans (Nat.cast_le.mpr (card_le_card (candidates_subset hy₀ hl a))))

theorem tendsto_of_rate (h : Rate) :
    Tendsto (fun y : ℝ => (W y : ℝ) * Real.log y ^ 2 / (y * Real.log (Real.log y)))
      atTop atTop := by
  obtain ⟨c, hc, hlarge⟩ := h
  refine tendsto_atTop.2 fun K => ?_
  have hll := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hlarge, eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
    hll.eventually (eventually_ge_atTop (K / c))] with y hy hy₀ hl hk
  have hly : 0 < Real.log y := by linarith
  have hlly := Real.log_pos hl
  change K / c ≤ Real.log (Real.log y) at hk
  rw [le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hy
  calc
    _ ≤ (Real.log (Real.log y) * c) * (y * Real.log (Real.log y)) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hk) (by positivity)
    _ = c * y * Real.log (Real.log y) ^ 2 := by ring
    _ ≤ _ := hy

end BanksFordTao
