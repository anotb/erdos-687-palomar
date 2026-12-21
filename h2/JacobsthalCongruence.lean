-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalInactive
public import JacobsthalPlatePoints

@[expose] public section

open Finset

namespace Jacobsthal.Page

variable {data : EndData} {width point value tail : ℕ} {residue : ℕ → ℕ}
    {side : Bool} {part : Finset ℕ}

theorem base_iff (params : data.LayerParams width residue (law data width residue))
    (inside : part ⊆ active data width residue value) :
    (∀ prime ∈ part, point % prime = residue prime % prime) ↔
      point ≡ (base data residue).val [MOD ∏ prime ∈ part, prime] := by
  have coprime : ∀ first ∈ part, ∀ second ∈ part, first ≠ second → first.Coprime second :=
    fun _ left _ right => (Nat.coprime_primes (active_prime (inside left))
      (active_prime (inside right))).mpr
  have pairwise : part.toList.Pairwise Nat.Coprime :=
    part.nodup_toList.pairwise_of_forall_ne (by simpa only [mem_toList] using coprime)
  have combined := Nat.modEq_list_map_prod_iff (a := point) (b := (base data residue).val)
    (s := id) pairwise
  rw [prod_map_toList] at combined
  simp only [mem_toList, id_eq] at combined
  rw [combined]
  refine forall_congr' fun prime => forall_congr' fun included => ?_
  have hit := base_hits (data := data) residue (active_prime (inside included))
    (active_small params (inside included))
  change point ≡ residue prime [MOD prime] ↔ point ≡ (base data residue).val [MOD prime]
  exact ⟨fun congruent => congruent.trans hit.symm, fun congruent => congruent.trans hit⟩

theorem signed_congruence (positive : 0 < data.denominator) (start product : ℕ) :
    point ≡ start [MOD product] ↔
      data.signedValue point ≡ data.signedValue start [ZMOD ↑(data.denominator * product)] := by
  have nonzero : (data.denominator : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr positive.ne'
  rw [← Int.natCast_modEq_iff, Int.natCast_mul,
    ← Int.ModEq.mul_left_cancel_iff' nonzero]
  unfold EndData.signedValue
  exact ⟨fun congruent => congruent.sub_right _, fun congruent => by
    simpa only [sub_add_cancel] using congruent.add_right data.numerator⟩

theorem hit_iff (params : data.LayerParams width residue (law data width residue))
    (member : value ∈ (law data width residue).samples)
    (inside : part ⊆ active data width residue value)
    (identity : data.signedValue point = oriented side ((value : ℤ) * tail)) :
    (∀ prime ∈ part, point % prime = residue prime % prime) ↔
      (tail : ZMod (intersectionMod data part)) =
        residueClass (intersectionMod data part) data residue side value := by
  have positive := params.geometry.denominator_pos
  rw [base_iff params inside, signed_congruence positive, identity, intersectionMod,
    residueClass_iff data residue side (active_value positive member inside)]
  cases side with
  | true => rfl
  | false =>
    simp only [oriented, Bool.false_eq_true, ↓reduceIte]
    constructor <;> intro congruent <;> simpa only [neg_neg] using congruent.neg

theorem signed_injective (positive : 0 < data.denominator) : Function.Injective data.signedValue := by
  intro first second same
  have nonzero : (data.denominator : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr positive.ne'
  unfold EndData.signedValue at same
  exact_mod_cast (show (first : ℤ) = second from mul_left_cancel₀ nonzero (sub_left_inj.mp same))

theorem signed_split (member : value ∈ (law data width residue).samples)
    (prime : Nat.Prime tail) :
    ((data.signedValue point).natAbs = value * tail ∧ decide (0 < data.signedValue point) = side) ↔
      data.signedValue point = oriented side ((value : ℤ) * tail) := by
  have pos := Nat.mul_pos (Nat.pos_of_ne_zero (mem_filter.mp member).2.1) prime.pos
  rw [← Int.natCast_mul]
  cases side <;> simp only [oriented, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
    decide_eq_false_iff_not] <;> omega

end Jacobsthal.Page
