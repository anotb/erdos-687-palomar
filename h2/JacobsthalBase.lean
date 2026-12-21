-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset

namespace Jacobsthal

def Covers (primes : Finset ℕ) (residue : ℕ → ℕ) (width : ℕ) : Prop :=
  ∀ point < width, ∃ prime ∈ primes, point % prime = residue prime % prime

def Uniform (budget width : ℕ) : Prop :=
  ∀ modulus : ℕ, modulus ≠ 0 → modulus.primeFactors.card ≤ budget →
    ∀ start : ℕ, ∃ point < width, Nat.Coprime (start + point) modulus

noncomputable def jacobsthal (budget : ℕ) : ℕ := sInf {width | Uniform budget width}

def offset (start prime : ℕ) : ℕ := prime - start % prime

theorem offset_spec {start point prime : ℕ} (positive : 0 < prime) :
    point % prime = offset start prime % prime ↔ prime ∣ start + point := by
  have base : start + offset start prime ≡ 0 [MOD prime] := by
    have reduce : start ≡ start % prime [MOD prime] := (Nat.mod_modEq _ _).symm
    refine (reduce.add_right (offset start prime)).trans ?_
    rw [offset, Nat.add_sub_of_le (Nat.mod_lt start positive).le]
    exact (dvd_refl prime).modEq_zero_nat
  change point ≡ offset start prime [MOD prime] ↔ _
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun equal ↦ (equal.add_left start).trans base,
    fun equal ↦ Nat.ModEq.add_left_cancel' start (equal.trans base.symm)⟩

theorem prime_set_product {primes : Finset ℕ} (valid : ∀ prime ∈ primes, Nat.Prime prime) :
    (∏ prime ∈ primes, prime) ≠ 0 ∧ (∏ prime ∈ primes, prime).primeFactors = primes := by
  induction primes using Finset.induction_on with
  | empty => simp
  | @insert prime rest fresh hypothesis =>
    have isPrime := valid prime (mem_insert_self _ _)
    obtain ⟨nonzero, factors⟩ := hypothesis fun other present ↦
      valid other (mem_insert_of_mem present)
    rw [prod_insert fresh, Nat.primeFactors_mul isPrime.ne_zero nonzero,
      factors, isPrime.primeFactors, singleton_union]
    exact ⟨mul_ne_zero isPrime.ne_zero nonzero, rfl⟩

theorem uniform_iff_no_cover {budget width : ℕ} :
    Uniform budget width ↔ ∀ (primes : Finset ℕ) (residue : ℕ → ℕ),
      (∀ prime ∈ primes, Nat.Prime prime) → primes.card ≤ budget →
      ¬Covers primes residue width := by
  constructor
  · intro uniform primes residue valid size covered
    obtain ⟨nonzero, factors⟩ := prime_set_product valid
    obtain ⟨start, congruent⟩ := Nat.chineseRemainderOfFinset
      (fun prime ↦ offset (residue prime) prime) id primes
      (fun prime present ↦ (valid prime present).ne_zero)
      (fun left first right second different ↦
        (Nat.coprime_primes (valid left first) (valid right second)).mpr different)
    obtain ⟨point, small, coprime⟩ := uniform _ nonzero (by rw [factors]; exact size) start
    obtain ⟨prime, present, equal⟩ := covered point small
    have isPrime := valid prime present
    have divisible : prime ∣ residue prime + start :=
      (offset_spec isPrime.pos).mp (congruent prime present)
    have coincides : point ≡ residue prime [MOD prime] := equal
    have divides : prime ∣ start + point := by
      apply Nat.modEq_zero_iff_dvd.mp
      rw [add_comm]
      exact (coincides.add_right _).trans divisible.modEq_zero_nat
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨prime, isPrime, divides, dvd_prod_of_mem id present⟩ coprime
  · intro noCover modulus nonzero size start
    by_contra! failure
    apply noCover modulus.primeFactors (offset start) (fun _ present ↦
      Nat.prime_of_mem_primeFactors present) size
    intro point small
    obtain ⟨prime, isPrime, divides, divisor⟩ :=
      Nat.Prime.not_coprime_iff_dvd.mp (failure point small)
    exact ⟨prime, isPrime.mem_primeFactors divisor nonzero, (offset_spec isPrime.pos).mpr divides⟩

def elementaryBound : ℕ → ℕ
  | 0 => 1
  | budget + 1 => 2 * elementaryBound budget * elementaryBound budget

theorem elementaryBound_pos (budget : ℕ) : 0 < elementaryBound budget := by
  induction budget with
  | zero => exact Nat.zero_lt_one
  | succ budget induction => rw [elementaryBound]; positivity

private theorem step_cover {primes : Finset ℕ} {residue : ℕ → ℕ} {width start step : ℕ}
    (avoids : ∀ point < width, ∃ prime ∈ primes,
      (start + step * point) % prime = residue prime % prime)
    (unitStep : ∀ prime ∈ primes, Nat.Coprime prime step) :
    ∃ next : ℕ → ℕ, Covers primes next width := by
  classical
  let next (prime : ℕ) := if found : ∃ hit : ℕ,
      (start + step * hit) % prime = residue prime % prime then found.choose else 0
  refine ⟨next, ?_⟩
  intro point small
  obtain ⟨prime, present, hit⟩ := avoids point small
  have found : ∃ hit : ℕ, (start + step * hit) % prime = residue prime % prime := ⟨point, hit⟩
  refine ⟨prime, present, ?_⟩
  simp only [next, dite_eq_left found]
  have equal : start + step * point ≡ start + step * found.choose [MOD prime] :=
    hit.trans found.choose_spec.symm
  exact Nat.ModEq.cancel_left_of_coprime (unitStep prime present)
    (Nat.ModEq.add_left_cancel' start equal)

theorem elementary_upper (budget : ℕ) : Uniform budget (elementaryBound budget) := by
  induction budget with
  | zero =>
    apply uniform_iff_no_cover.mpr
    intro primes residue _ size covered
    obtain ⟨prime, present, _⟩ := covered 0 Nat.zero_lt_one
    exact (Nat.not_le_of_lt (card_pos.mpr ⟨prime, present⟩)) size
  | succ budget induction =>
    apply uniform_iff_no_cover.mpr
    intro primes residue valid size covered
    let width := elementaryBound budget
    have pos : 0 < width := elementaryBound_pos budget
    rw [elementaryBound] at covered
    obtain ⟨prime, present, _⟩ := covered 0 (by change 0 < 2 * width * width; positivity)
    have isPrime := valid prime present
    let rest := primes.erase prime
    have restValid : ∀ other ∈ rest, Nat.Prime other := fun other member ↦
      valid other (mem_erase.mp member).2
    have restSize : rest.card ≤ budget := by
      rw [show rest = primes.erase prime from rfl, card_erase_of_mem present]
      omega
    have avoid (start step : ℕ) (unitStep : ∀ other ∈ rest,
        Nat.Coprime other step) (fits : ∀ point < width, start + step * point < 2 * width * width) :
        ∃ point < width, (start + step * point) % prime = residue prime % prime := by
      by_contra! noHit
      have smaller : ∀ point < width, ∃ other ∈ rest,
          (start + step * point) % other = residue other % other := by
        intro point small
        obtain ⟨other, member, hit⟩ := covered _ (fits point small)
        refine ⟨other, mem_erase.mpr ⟨?_, member⟩, hit⟩
        exact fun equal ↦ noHit point small (equal ▸ hit)
      obtain ⟨next, all⟩ := step_cover smaller unitStep
      exact uniform_iff_no_cover.mp induction rest next restValid restSize all
    by_cases large : 2 * width ≤ prime
    · have bound : 2 * width ≤ 2 * width * width := Nat.le_mul_of_pos_right _ pos
      obtain ⟨first, before, hitLeft⟩ := avoid 0 1
        (fun _ _ ↦ Nat.coprime_one_right _) (by intro point small; simp; omega)
      obtain ⟨second, after, hitRight⟩ := avoid width 1
        (fun _ _ ↦ Nat.coprime_one_right _) (by intro point small; simp; omega)
      simp only [one_mul, zero_add, Nat.mod_eq_of_lt (show first < prime by omega)] at hitLeft
      simp only [one_mul, Nat.mod_eq_of_lt (show width + second < prime by omega)] at hitRight
      omega
    · let first := if residue prime % prime = 0 then 1 else 0
      have short : first < prime := by have := isPrime.two_le; unfold first; split <;> omega
      obtain ⟨point, small, hit⟩ := avoid first prime
        (fun other member ↦ (Nat.coprime_primes (restValid other member) isPrime).mpr
          (mem_erase.mp member).1) (by
          intro point small
          calc
            first + prime * point < prime * (point + 1) := by rw [Nat.mul_succ]; omega
            _ ≤ 2 * width * width := Nat.mul_le_mul (by omega) small)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt short] at hit
      unfold first at hit
      split at hit <;> omega

theorem jacobsthal_spec (budget : ℕ) : Uniform budget (jacobsthal budget) :=
  Nat.sInf_mem (s := {width | Uniform budget width}) ⟨_, elementary_upper budget⟩

theorem jacobsthal_le_iff {budget width : ℕ} : jacobsthal budget ≤ width ↔ Uniform budget width := by
  constructor
  · intro bound modulus nonzero size start
    obtain ⟨point, small, coprime⟩ := jacobsthal_spec budget modulus nonzero size start
    exact ⟨point, small.trans_le bound, coprime⟩
  · exact fun uniform ↦ Nat.sInf_le (s := {width | Uniform budget width}) uniform

theorem lt_jacobsthal_iff {budget width : ℕ} : width < jacobsthal budget ↔
    ∃ (primes : Finset ℕ) (residue : ℕ → ℕ), (∀ prime ∈ primes, Nat.Prime prime) ∧
      primes.card ≤ budget ∧ Covers primes residue width := by
  rw [← not_le, jacobsthal_le_iff, uniform_iff_no_cover]
  push Not
  rfl

end Jacobsthal
