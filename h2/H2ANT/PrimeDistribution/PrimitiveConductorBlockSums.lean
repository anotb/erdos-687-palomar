-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import H2ANT.DirichletLFunctions.ZeroExpansion
public import H2ANT.PrimeDistribution.ArithmeticProgressions

@[expose] public section
noncomputable section
open Finset Real Complex
open scoped Classical
open H2ANT.DirichletLFunctions
namespace H2ANT.PrimeDistribution
def nonprincipalDensityFinset {q : ℕ} (χ : DirichletCharacter ℂ q) (σ T : ℝ) : Finset ℂ :=
  if h : q ≠ 0 then
    let : NeZero q := ⟨h⟩
    if χ = 1 then ∅ else (criticalStripZeroFinset χ (-T) T).filter (fun z => σ ≤ z.re)
  else ∅

/-- Membership in the family count for positive modulus. -/
@[simp] lemma mem_nonprincipalDensityFinset {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ T : ℝ} {z : ℂ} : z ∈ nonprincipalDensityFinset χ σ T ↔
      χ ≠ 1 ∧ DirichletCharacter.LFunction χ z = 0 ∧ 0 < z.re ∧ σ ≤ z.re ∧ z.re < 1 ∧ |z.im| ≤ T := by
  by_cases hχ : χ = 1
  · simp [nonprincipalDensityFinset,NeZero.ne q,hχ]
  · simp [nonprincipalDensityFinset,NeZero.ne q,hχ,abs_le]
    tauto

/-- Multiplicity of a zero of a Dirichlet L-function. The modulus-zero convention
lets one sum directly over a finite family indexed by arbitrary natural moduli. -/
def characterZeroMultiplicity {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ) : ℕ :=
  if h : q ≠ 0 then
    let : NeZero q := ⟨h⟩
    analyticOrderNatAt (DirichletCharacter.LFunction χ) z
  else 0
def characterStripZeros {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) : Finset ℂ :=
  if h : q≠0 then
    letI : NeZero q := ⟨h⟩
    criticalStripZeroFinset χ (-T) T
  else ∅
theorem mem_characterStripZeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ} {z : ℂ} :
    z∈characterStripZeros χ T ↔ 0<z.re ∧ z.re<1 ∧ -T≤z.im ∧ z.im≤T ∧ χ.LFunction z=0 := by
  rw [characterStripZeros,dif_pos (NeZero.ne q),mem_criticalStripZeroFinset]
def characterZeroWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) (w : ℂ→ℝ) : ℝ :=
  ∑z∈characterStripZeros χ T,(characterZeroMultiplicity χ z:ℝ)*w z
def PrimitivePsiExplicitBound : Prop :=
  ∃ C : ℝ,0<C ∧ ∀{x y : ℝ} {q : ℕ},4≤x → 0≤y → y≤x → 2≤q → (q:ℝ)≤2*Real.sqrt x →
    ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ‖psiChar y χ‖≤C*(Real.sqrt x*(1+Real.log ((q:ℝ)*x))^2+
        characterZeroWeight χ (Real.sqrt x) (fun z => x^z.re/(1+|z.im|)))
end H2ANT.PrimeDistribution
