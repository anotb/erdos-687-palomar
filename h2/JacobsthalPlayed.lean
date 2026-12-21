-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalHistory

@[expose] public section

open Real Finset Jacobsthal.Return
open scoped Classical

namespace Jacobsthal.Signed.Boundary

open Node Node.Envelope

theorem complete.play {coeff base : ℝ} {width fuel : ℕ} {residue : ℕ → ℕ}
    (done : complete coeff base fuel width residue) (pos : 0 < coeff) (third : coeff ≤ 1 / 3)
    (large : 1 ≤ base) (room : 16 ≤ coeff * base) (cap : ℕ → ℝ)
    (last : ∀ width : ℕ, coeff * base / 2 ≤ log width → 1 ≤ cap width)
    (step : ∀ width : ℕ, base ≤ log width → ∀ residue,
      ∀ positive : 0 < returnMass (relativeCut coeff base width) width residue,
      ∀ index : Slots width (relativeCut coeff base width) residue,
        (returnLaw positive).weight index * (endpoint index).frame.divisor *
          cap (cutWidth width (endpoint index)) ≤ cap width) :
    ∃ paths : Samples, Played coeff base width residue paths ∧
      paths.Encodes width residue coeff base (fun pay => finish coeff base pay fuel width residue) ∧
      (∀ point, smallerFactors (paths.value point) (log width / 3)) ∧
      ∀ point, paths.law.weight point * paths.value point ≤ cap width := by
  induction fuel generalizing width residue with
  | zero =>
    have single := Samples.single_encodes residue done
    refine ⟨Samples.single width residue, Played.stop done.2, single.1, single.2, fun _ => ?_⟩
    simpa [Samples.single] using last width done.1
  | succ fuel prior =>
    by_cases active : base ≤ log width
    · simp only [complete, active, ite_true] at done
      simp only [finish, active, ite_true]
      choose child follows valid small bound using fun index => prior (done.2 index)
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
      refine ⟨Samples.chain (returnLaw done.1) factor child, Played.step active done.1 child follows,
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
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
        obtain ⟨tail, product, limit⟩ := leaf_suffix (node := root width residue)
          (bottom := relativeCut coeff base width) (List.get_mem _ index) (suffix index point)
        change smallerFactors ((endpoint index).frame.divisor * (child index).value point) _
        change (endpoint index).frame.divisor * (child index).value point = 1 * tail at product
        rw [product, one_mul]
        exact limit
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
      refine ⟨Samples.single width residue, Played.stop done.2, single.1, single.2, fun _ => ?_⟩
      simpa [Samples.single] using last width done.1

theorem terminates.play {width : ℕ} {residue : ℕ → ℕ} {cost coeff : ℝ} {pay : Payoff}
    (done : terminates coeff width residue) (high : 0 < log width)
    (costPos : 0 ≤ cost) (pos : 0 < coeff) (third : coeff ≤ 1 / 3)
    (large : 1 ≤ targetHeight width) (room : 16 ≤ coeff * targetHeight width)
    (atoms : ∀ prime : Choices width, (firstLaw done.1).weight prime ≤ 2 / (prime.val : ℝ))
    (rows : ∀ child : ℕ, targetHeight width ≤ log child → ∀ table,
      StopRow pay cost coeff (targetHeight width) child table) :
    ∃ paths : Samples, Rooted coeff width residue paths ∧
      paths.Encodes width residue coeff (targetHeight width)
        (fun test => terminalMean coeff test width residue) ∧
      ∀ point, paths.law.weight point * paths.value point ≤
        2 * exp (4 * Schedule.total cost coeff) * log width ^ 2 := by
  let base := targetHeight width
  have last (child : ℕ) (low : coeff * base / 2 ≤ log child) : 1 ≤ credit cost coeff base child := by
    have height : 1 ≤ log child := by unfold base at low; linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr
      (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Schedule.reserve_nonneg _))))
      (one_le_pow₀ height)
  have step (child : ℕ) (active : base ≤ log child) (table : ℕ → ℕ)
      (positive : 0 < returnMass (relativeCut coeff base child) child table)
      (index : Slots child (relativeCut coeff base child) table) :
      (returnLaw positive).weight index * (endpoint index).frame.divisor *
        credit cost coeff base (cutWidth child (endpoint index)) ≤ credit cost coeff base child := by
    obtain ⟨_, cover, fits⟩ := relative_bounds pos third large active
    exact (rows child active table).credit_step (room.trans cover) fits index
  choose child follows valid small bound using fun prime => (done.2 prime).play pos third large room
    (credit cost coeff base) last step
  have primeFact (prime : Choices width) := (mem_band.mp (mem_filter.mp prime.property).1).1
  have tail (prime : Choices width) (point : (child prime).Space) :=
    (small prime point).mono (first_size high prime).2.2
  refine ⟨Samples.chain (firstLaw done.1) Subtype.val child, ⟨done.1, child, follows, rfl⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro test
    rw [Samples.chain_mean]
    simp only [terminalMean, firstAfter, rounds, stoppedPay]
    exact sum_congr rfl fun prime _ => congrArg ((firstLaw done.1).weight prime * ·)
      ((valid prime).represents test)
  · exact Samples.chain_injective _ _ _ (fun prime => (primeFact prime).pos)
      (fun prime => (valid prime).unique) (fun first second left right equal => Subtype.ext
        (same_largest (primeFact first) (primeFact second) (tail first left) (tail second right) equal))
  · exact fun point => Nat.mul_pos (primeFact point.1).pos ((valid point.1).positive point.2)
  · exact fun point => (valid point.1).window point.2
  · exact fun point => Samples.rounding (width := width) (primeFact point.1).two_le
      ((valid point.1).size point.2)
  · rintro ⟨prime, point⟩
    obtain ⟨origin, affine⟩ := (valid prime).affine point
    refine ⟨_, (Affine.prime_step residue (primeFact prime)).compose affine (tail prime point) ?_⟩
    exact (div_le_div_of_nonneg_right ((valid prime).height room point) (by norm_num : (0 : ℝ) ≤ 3)).trans
      (first_size high prime).2.2
  · rintro ⟨prime, point⟩
    change (firstLaw done.1).weight prime * (child prime).law.weight point *
      (↑(prime.val * (child prime).value point) : ℝ) ≤ _
    rw [Nat.cast_mul, mul_mul_mul_comm, mul_assoc (2 : ℝ)]
    have low := first_size high prime
    refine mul_le_mul ((le_div_iff₀ (Nat.cast_pos.mpr (primeFact prime).pos)).mp (atoms prime))
      ((bound prime point).trans ?_) (mul_nonneg ((child prime).law.nonneg _) (Nat.cast_nonneg _))
      (by norm_num)
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Schedule.budget_le costPos pos.le _)
      (by norm_num))) (pow_le_pow_left₀ low.1 low.2.1 2) (sq_nonneg _) (exp_pos _).le

end Jacobsthal.Signed.Boundary
