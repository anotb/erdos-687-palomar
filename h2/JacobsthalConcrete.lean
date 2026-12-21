-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalLinearSmooth
public import JacobsthalLinearMain

@[expose] public section

open Real Filter

noncomputable section

namespace Jacobsthal.Signed.Boundary.Linear

theorem product_estimate {constant : ℝ} (positive : 1 ≤ constant) (decay : Decay constant) :
    ∀ᶠ height : ℝ in atTop, ∀ upper,
      |model profile upper height (floorLog height) - height ^ 2 * density height| ≤
        (2 * constant + 1) * height ^ (-1500 : ℝ) := by
  filter_upwards [uniform_product, eventually_gt_atTop (1 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with height uniform high large
  intro upper
  have pos := zero_lt_one.trans high
  have logPos := log_pos high
  have state : height / floorLog height = 1000 * log height := by
    rw [floorLog]
    field_simp
  obtain ⟨count, enough, tiny⟩ := decay (height / floorLog height) (by rw [state]; linarith)
  have step := profile_error upper (state := height / floorLog height) count (by linarith)
  have profileBound : |model profile upper height (floorLog height) -
      height ^ 2 * anchor (floorLog height)| ≤ 2 * constant * height ^ (-1500 : ℝ) := by
    have changeVar : height ^ 2 * anchor (floorLog height) =
        height * (height / floorLog height * exp (-eulerMascheroniConstant)) := by
      unfold anchor
      ring
    rw [model, changeVar, ← mul_sub, abs_mul, abs_of_pos pos]
    refine (mul_le_mul_of_nonneg_left
      (step.trans (mul_le_mul_of_nonneg_left tiny (by norm_num : (0 : ℝ) ≤ 2))) pos.le).trans ?_
    rw [state, show -2 * (1000 * log height) = log height * (-2000) by ring,
      ← rpow_def_of_pos pos]
    calc
      _ = 2 * constant * (height ^ (1 : ℝ) * height ^ (-2000 : ℝ)) := by rw [rpow_one]; ring
      _ ≤ _ := by
        rw [← rpow_add pos]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le high.le (by norm_num))
          (by positivity)
  have productBound : |height ^ 2 * anchor (floorLog height) - height ^ 2 * density height| ≤
      height ^ (-1500 : ℝ) := by
    rw [density_eq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg height), abs_sub_comm]
    refine (mul_le_mul_of_nonneg_left (uniform _ le_rfl) (sq_nonneg height)).trans ?_
    rw [← rpow_two, ← rpow_add pos]
    exact rpow_le_rpow_of_exponent_le high.le (by norm_num)
  refine (abs_sub_le _ _ _).trans ((add_le_add profileBound productBound).trans_eq ?_)
  ring

theorem concrete : ∃ size : ℝ, Data profile balance size := by
  obtain ⟨constant, positive, decay⟩ := factorial_decay
  let size := 12 * constant + 9 * cap + 8
  have big : 12 * constant ≤ size := by unfold size; linarith [cap_pos]
  have enough : 9 * cap ≤ size := by unfold size; linarith
  have high : 2 * constant + 1 ≤ size - 7 := by unfold size; linarith [cap_pos]
  refine ⟨size, data_of_product (by linarith) (smooth positive decay big) flat flatNeg ?_ ?_ ?_⟩
  · intro upper state low
    exact (growth upper state (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  · filter_upwards [product_estimate positive decay, eventually_gt_atTop (0 : ℝ)]
      with height bound pos upper
    exact (bound upper).trans (mul_le_mul_of_nonneg_right high (by positivity))
  · filter_upwards [main_estimate, eventually_gt_atTop (0 : ℝ)]
      with height bound pos top order fits upper
    exact (bound top order fits upper).trans (mul_le_mul_of_nonneg_right enough (by positivity))

theorem endpoint (seq : Obstruction) :
    ∃ result : ℕ → EndData, (∀ᶠ index in atTop, (result index).Parameters (seq.width index)) ∧
      (∀ index, (result index).center = ⌈exp (seq.centerExponent index)⌉₊) ∧
      Tendsto (fun index => (result index).rho (seq.primes index) (seq.residue index))
        atTop (nhds 0) := by
  obtain ⟨_, data⟩ := concrete
  exact data.endpoint seq

end Jacobsthal.Signed.Boundary.Linear

namespace Jacobsthal

theorem target_of_analytic (analytic : AnalyticInput) : Target := by
  obtain ⟨_, data⟩ := Signed.Boundary.Linear.concrete
  exact data.target analytic

end Jacobsthal
