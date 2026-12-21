-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalAffine

@[expose] public section

open Real Finset Filter Jacobsthal.Return
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Node Node.Envelope

structure Samples where
  Space : Type
  finite : Fintype Space
  law : @Paths.Law Space finite
  value : Space → ℕ
  last : Space → ℕ
  table : Space → ℕ → ℕ

attribute [instance] Samples.finite

namespace Samples

def mean (paths : Samples) (pay : Payoff) :=
  ∑ point, paths.law.weight point * pay (paths.last point) (paths.table point)

variable {Index : Type} [Fintype Index]

def chain (law : Paths.Law Index) (factor : Index → ℕ) (child : Index → Samples) : Samples where
  Space := Σ index, (child index).Space
  finite := inferInstance
  law := {
    weight := fun point => law.weight point.1 * (child point.1).law.weight point.2
    nonneg := fun point => mul_nonneg (law.nonneg _) ((child point.1).law.nonneg _)
    total := by
      rw [Fintype.sum_sigma]
      refine Eq.trans ?_ law.total
      apply sum_congr rfl
      intro index _
      change (∑ point, law.weight index * (child index).law.weight point) = law.weight index
      rw [← mul_sum, (child index).law.total, mul_one] }
  value point := factor point.1 * (child point.1).value point.2
  last point := (child point.1).last point.2
  table point := (child point.1).table point.2

theorem chain_mean (law : Paths.Law Index) (factor : Index → ℕ) (child : Index → Samples) (pay : Payoff) :
    (chain law factor child).mean pay = ∑ index, law.weight index * (child index).mean pay := by
  unfold mean chain
  simp only [Fintype.sum_sigma, mul_sum, mul_assoc]

theorem chain_injective (law : Paths.Law Index) (factor : Index → ℕ) (child : Index → Samples)
    (positive : ∀ index, 0 < factor index) (unique : ∀ index, Function.Injective (child index).value)
    (decode : ∀ first second, ∀ left : (child first).Space, ∀ right : (child second).Space,
      factor first * (child first).value left = factor second * (child second).value right → first = second) :
    Function.Injective (chain law factor child).value := by
  rintro ⟨first, left⟩ ⟨second, right⟩ equal
  have same := decode first second left right equal
  subst second
  have point := unique first (Nat.mul_left_cancel (positive first) (show
    factor first * (child first).value left = factor first * (child first).value right from equal))
  subst right
  rfl

def single (width : ℕ) (residue : ℕ → ℕ) : Samples where
  Space := Unit
  finite := inferInstance
  law := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  value _ := 1
  last _ := width
  table _ := residue

theorem rounding {width factor value last : ℕ} (big : 2 ≤ factor)
    (prior : value * last ≤ (width - 1) / factor ∧ (width - 1) / factor + 2 ≤ value * (last + 2)) :
    factor * value * last ≤ width ∧ width + 2 ≤ factor * value * (last + 2) := by
  have pos : 0 < factor := by omega
  rw [mul_assoc, mul_assoc]
  constructor
  · rw [mul_comm]
    exact ((Nat.le_div_iff_mul_le pos).mp prior.1).trans (Nat.sub_le _ _)
  · refine le_trans ?_ (Nat.mul_le_mul_left factor prior.2)
    have remainder := Nat.mod_add_div (width - 1) factor
    have small := Nat.mod_lt (width - 1) pos
    rw [mul_add, mul_two]
    omega

structure Encodes (paths : Samples) (width : ℕ) (original : ℕ → ℕ) (coeff base : ℝ) (mean : Payoff → ℝ) : Prop where
  represents : ∀ pay, paths.mean pay = mean pay
  unique : Function.Injective paths.value
  positive : ∀ point, 0 < paths.value point
  window : ∀ point, coeff * base / 2 ≤ log (paths.last point) ∧ log (paths.last point) < base
  size : ∀ point, paths.value point * paths.last point ≤ width ∧
    width + 2 ≤ paths.value point * (paths.last point + 2)
  affine : ∀ point, ∃ origin, Affine original (paths.table point) origin (paths.value point)
    (log (paths.last point) / 3)

theorem Encodes.height {paths : Samples} {width : ℕ} {original : ℕ → ℕ} {coeff base : ℝ}
    {mean : Payoff → ℝ} (model : paths.Encodes width original coeff base mean)
    (room : 16 ≤ coeff * base) (point : paths.Space) : log (paths.last point) ≤ log width := by
  have high : 0 < log (paths.last point) := by linarith [(model.window point).1]
  have positive := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg _)).mp high)
  exact log_le_log positive (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ (model.positive point)).trans
    (model.size point).1))

theorem single_encodes {coeff base : ℝ} {width : ℕ} (residue : ℕ → ℕ)
    (terminal : coeff * base / 2 ≤ log width ∧ log width < base) :
    (single width residue).Encodes width residue coeff base (fun pay => pay width residue) ∧
    ∀ point, smallerFactors ((single width residue).value point) (log width / 3) := by
  refine ⟨⟨fun pay => ?_, fun _ _ _ => @Subsingleton.elim Unit _ _ _, fun _ => Nat.zero_lt_one,
    fun _ => terminal, fun _ => by simp [single], fun _ => ⟨0, Affine.identity residue _⟩⟩,
    fun _ _ prime divides => (prime.not_dvd_one divides).elim⟩
  change (∑ _ : Unit, (1 : ℝ) * pay width residue) = pay width residue
  simp

end Samples

theorem complete.encode {coeff base : ℝ} {width fuel : ℕ} {residue : ℕ → ℕ}
    (done : complete coeff base fuel width residue) (pos : 0 < coeff) (third : coeff ≤ 1 / 3)
    (large : 1 ≤ base) (room : 16 ≤ coeff * base) (cap : ℕ → ℝ)
    (last : ∀ width : ℕ, coeff * base / 2 ≤ log width → 1 ≤ cap width)
    (step : ∀ width : ℕ, base ≤ log width → ∀ residue,
      ∀ positive : 0 < returnMass (relativeCut coeff base width) width residue,
      ∀ index : Slots width (relativeCut coeff base width) residue,
        (returnLaw positive).weight index * (endpoint index).frame.divisor *
          cap (cutWidth width (endpoint index)) ≤ cap width) :
    ∃ paths : Samples, paths.Encodes width residue coeff base (fun pay => finish coeff base pay fuel width residue) ∧
      (∀ point, smallerFactors (paths.value point) (log width / 3)) ∧
      ∀ point, paths.law.weight point * paths.value point ≤ cap width := by
  induction fuel generalizing width residue with
  | zero =>
    have single := Samples.single_encodes residue done
    refine ⟨_, single.1, single.2, fun _ => ?_⟩
    simpa [Samples.single] using last width done.1
  | succ fuel prior =>
    by_cases active : base ≤ log width
    · simp only [complete, active, ite_true] at done
      simp only [finish, active, ite_true]
      choose child valid small bound using fun index => prior (done.2 index)
      let factor := fun index : Slots width (relativeCut coeff base width) residue =>
        (endpoint index).frame.divisor
      obtain ⟨_, cover, fits⟩ := relative_bounds pos third large active
      have big := room.trans cover
      have leaf (index : Slots width (relativeCut coeff base width) residue) :
          Valid width (relativeCut coeff base width) (endpoint index) ∧ (endpoint index).stopped :=
        (valid_root residue (by linarith) fits).leaf (List.get_mem _ index)
      have suffix (index) (point : (child index).Space) :
          smallerFactors ((child index).value point) (endpoint index).top := by
        apply (small index point).mono
        linarith [(leaf index).1.cut_height big, (leaf index).2.2.2]
      refine ⟨Samples.chain (returnLaw done.1) factor child, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro pay
        rw [Samples.chain_mean, advance_eq done.1]
        exact sum_congr rfl fun index _ => congrArg (_ * ·) ((valid index).represents pay)
      · exact Samples.chain_injective _ _ _ (fun index => (leaf index).1.divisor_pos)
          (fun index => (valid index).unique) (fun first second left right =>
            decode_slot (suffix first left) (suffix second right))
      · exact fun point => Nat.mul_pos (leaf point.1).1.divisor_pos ((valid point.1).positive point.2)
      · exact fun point => (valid point.1).window point.2
      · rintro ⟨index, point⟩
        have positive := (leaf index).1.divisor_pos
        have different := (leaf index).2.1
        exact Samples.rounding (width := width) (factor := (endpoint index).frame.divisor)
          (by omega) ((valid index).size point)
      · rintro ⟨index, point⟩
        obtain ⟨origin, affine⟩ := (valid index).affine point
        have initial := leaf_affine (node := root width residue) (bottom := relativeCut coeff base width)
          (endpoint := endpoint index) (Affine.identity residue _) (List.get_mem _ index)
        refine ⟨_, initial.compose affine (suffix index point) ?_⟩
        change log ((child index).last point) / 3 ≤ (endpoint index).top
        linarith [(valid index).height room point, (leaf index).1.cut_height big, (leaf index).2.2.2]
      · rintro ⟨index, point⟩
        obtain ⟨tail, product, bound⟩ := leaf_suffix (node := root width residue)
          (bottom := relativeCut coeff base width) (List.get_mem _ index) (suffix index point)
        change smallerFactors ((endpoint index).frame.divisor * (child index).value point) _
        change (endpoint index).frame.divisor * (child index).value point = 1 * tail at product
        rw [product, one_mul]
        exact bound
      · rintro ⟨index, point⟩
        change (returnLaw done.1).weight index * (child index).law.weight point *
          (↑(factor index * (child index).value point) : ℝ) ≤ _
        rw [Nat.cast_mul, mul_mul_mul_comm]
        exact (mul_le_mul_of_nonneg_left (bound index point)
          (mul_nonneg ((returnLaw done.1).nonneg index) (Nat.cast_nonneg _))).trans
          (step width active residue done.1 index)
    · simp only [complete, active, ite_false] at done
      simp only [finish, active, ite_false]
      have single := Samples.single_encodes residue done
      refine ⟨_, single.1, single.2, fun _ => ?_⟩
      simpa [Samples.single] using last width done.1

def credit (cost coeff base : ℝ) (width : ℕ) :=
  exp (4 * allowance cost coeff base width) * log width ^ 2

theorem StopRow.credit_step {pay : Payoff} {cost coeff base : ℝ} {width : ℕ} {residue : ℕ → ℕ}
    (row : StopRow pay cost coeff base width residue) (big : 16 ≤ relativeCut coeff base width)
    (fits : relativeCut coeff base width ≤ log width / 3)
    (index : Slots width (relativeCut coeff base width) residue) :
    (returnLaw row.positive).weight index * (endpoint index).frame.divisor *
      credit cost coeff base (cutWidth width (endpoint index)) ≤ credit cost coeff base width := by
  have valid : Valid width (relativeCut coeff base width) (endpoint index) :=
    ((valid_root residue (by linarith) fits).leaf (List.get_mem _ index)).1
  have height := valid.height_pos
  have large := height.trans_le valid.height_le
  have divisor : (0 : ℝ) < (endpoint index).frame.divisor := Nat.cast_pos.mpr valid.divisor_pos
  have childHigh : 0 ≤ log (cutWidth width (endpoint index)) :=
    (show 0 ≤ relativeCut coeff base width / 2 by linarith).trans (cut_lower big fits index)
  have shrink := pow_le_pow_left₀ childHigh (valid.cut_height big) 2
  have compensate : exp (4 * allowance cost coeff base (cutWidth width (endpoint index))) ≤
      exp (4 * allowance cost coeff base width) * returnMass (relativeCut coeff base width) width residue := by
    refine (le_mul_of_one_le_right (exp_pos _).le row.mass_cover).trans ?_
    rw [← mul_assoc, ← exp_add, ← mul_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (row.children index).2.2 (by norm_num))) row.positive.le
  unfold credit
  refine (mul_le_mul_of_nonneg_left (mul_le_mul compensate shrink (sq_nonneg _)
    (mul_nonneg (exp_pos _).le row.positive.le)) (mul_nonneg ((returnLaw row.positive).nonneg index)
      divisor.le)).trans_eq ?_
  simp only [returnLaw, density]
  have mass := row.positive
  field_simp

end Jacobsthal.Signed.Boundary
