-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalAtomMoment

@[expose] public section

open Real Finset

noncomputable section

namespace Jacobsthal.Character.Law

def credit (law : Law) (level : ℝ) :=
  ∑ value ∈ law.samples, law.mass value * max 0 (level - log value)

def extend (law : Law) {prime : ℕ} (isPrime : prime.Prime) : Law where
  pool := insert prime law.pool
  primality := by
    intro other member
    rcases mem_insert.mp member with rfl | inside
    · exact isPrime
    · exact law.primality other inside
  cutoff := law.cutoff

variable {law : Law} {prime value : ℕ}

theorem power_recovered (isPrime : prime.Prime) (fresh : prime ∉ law.pool)
    (member : value ∈ law.samples) (power : ℕ) :
    (value * prime ^ power).factorization prime = power := by
  obtain ⟨_, nonzero, smooth⟩ := mem_filter.mp member
  have misses : ¬prime ∣ value := fun divides =>
    fresh (smooth (Nat.mem_primeFactors.mpr ⟨isPrime, divides, nonzero⟩))
  rw [Nat.factorization_mul nonzero (pow_ne_zero _ isPrime.ne_zero), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd misses, zero_add, Nat.factorization_pow_self isPrime]

theorem extend_mass (isPrime : prime.Prime) (fresh : prime ∉ law.pool)
    (member : value ∈ law.samples) (power : ℕ) :
    (law.extend isPrime).mass (value * prime ^ power) = law.mass value * atom prime power := by
  change (∏ other ∈ insert prime law.pool, atom other ((value * prime ^ power).factorization other)) = _
  rw [prod_insert fresh, power_recovered isPrime fresh member, mul_comm]
  congr 1
  apply prod_congr rfl
  intro other inside
  have notDvd : ¬other ∣ prime ^ power := by
    intro divides
    have otherPrime := law.primality other inside
    have eq := (Nat.prime_dvd_prime_iff_eq otherPrime isPrime).mp (otherPrime.dvd_of_dvd_pow divides)
    exact fresh (eq ▸ inside)
  rw [Nat.factorization_mul (mem_filter.mp member).2.1 (pow_ne_zero _ isPrime.ne_zero),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd notDvd, add_zero]

theorem extend_member (isPrime : prime.Prime) (member : value ∈ law.samples)
    (power : ℕ) (small : value * prime ^ power ≤ law.cutoff) :
    value * prime ^ power ∈ (law.extend isPrime).samples := by
  obtain ⟨_, nonzero, smooth⟩ := mem_filter.mp member
  have prodPos := mul_ne_zero nonzero (pow_ne_zero power isPrime.ne_zero)
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le small), prodPos, ?_⟩
  intro other inside
  obtain ⟨otherPrime, divides, _⟩ := Nat.mem_primeFactors.mp inside
  apply mem_insert.mpr
  rcases otherPrime.dvd_mul.mp divides with left | right
  · exact Or.inr (smooth (Nat.mem_primeFactors.mpr ⟨otherPrime, left, nonzero⟩))
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq otherPrime isPrime).mp (otherPrime.dvd_of_dvd_pow right))

theorem credit_pairs (isPrime : prime.Prime) (fresh : prime ∉ law.pool)
    {level : ℝ} (cut : law.cutoff = ⌊exp level⌋₊) (count : ℕ) :
    (∑ value ∈ law.samples, law.mass value * ∑ power ∈ range (count + 1),
      atom prime power * max 0 (level - log value - (power : ℝ) * log prime)) ≤
      (law.extend isPrime).credit level := by
  let pairs := law.samples ×ˢ range (count + 1)
  let encode (pair : ℕ × ℕ) := pair.1 * prime ^ pair.2
  let kept := pairs.filter fun pair => encode pair ≤ law.cutoff
  let weight (pair : ℕ × ℕ) := (law.extend isPrime).mass (encode pair) *
    max 0 (level - log (encode pair))
  have reduced : (∑ pair ∈ pairs, weight pair) = ∑ pair ∈ kept, weight pair := by
    symm
    apply sum_subset (filter_subset _ _)
    intro pair inside outside
    have high : law.cutoff < encode pair :=
      lt_of_not_ge fun small => outside (mem_filter.mpr ⟨inside, small⟩)
    rw [cut, Nat.floor_lt (exp_pos _).le] at high
    have above := (lt_log_iff_exp_lt ((exp_pos _).trans high)).mpr high
    exact show (law.extend isPrime).mass (encode pair) *
      max 0 (level - log (encode pair)) = 0 by rw [max_eq_left (sub_nonpos.mpr above.le), mul_zero]
  have same : (∑ value ∈ law.samples, law.mass value * ∑ power ∈ range (count + 1),
      atom prime power * max 0 (level - log value - (power : ℝ) * log prime)) =
      ∑ pair ∈ pairs, weight pair := by
    rw [sum_product]
    refine sum_congr rfl fun value member => ?_
    rw [mul_sum]
    refine sum_congr rfl fun power _ => ?_
    have pos : (value : ℝ) ≠ 0 := by exact_mod_cast (mem_filter.mp member).2.1
    have primePos : (prime : ℝ) ≠ 0 := by exact_mod_cast isPrime.ne_zero
    dsimp only [weight, encode]
    rw [extend_mass isPrime fresh member, Nat.cast_mul, Nat.cast_pow,
      log_mul pos (pow_ne_zero _ primePos), log_pow, ← sub_sub, mul_assoc]
  rw [same, reduced, credit]
  refine sum_le_sum_of_injOn encode ?_ ?_ ?_ ?_
  · intro first firstMem second secondMem equality
    have left := (mem_product.mp (mem_filter.mp firstMem).1).1
    have right := (mem_product.mp (mem_filter.mp secondMem).1).1
    have powers : first.2 = second.2 := by
      rw [← power_recovered isPrime fresh left first.2, ← power_recovered isPrime fresh right second.2]
      exact congrArg (fun product : ℕ => product.factorization prime) equality
    refine Prod.ext ?_ powers
    unfold encode at equality
    rw [powers] at equality
    exact Nat.eq_of_mul_eq_mul_right (pow_pos isPrime.pos _) equality
  · intro product member
    obtain ⟨pair, inside, rfl⟩ := mem_image.mp member
    exact extend_member isPrime (mem_product.mp (mem_filter.mp inside).1).1 pair.2 (mem_filter.mp inside).2
  · exact fun _ _ => le_rfl
  · exact fun _ _ _ => mul_nonneg (mass_nonneg _ _) (le_max_left ..)

end Jacobsthal.Character.Law
