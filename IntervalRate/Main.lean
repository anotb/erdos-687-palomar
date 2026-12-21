module

public import IntervalRate.Root
public import IntervalRate.Beyond
public import OAI.NumberTheory.DirichletL.Nonvanishing

@[expose] public section

/-!
# Uniform survivor counts for arbitrary residue tables

The proof uses the centre and layer estimates of the v2 Jacobsthal project
and OpenAI's seven-eighths nonvanishing theorem for Dirichlet L-functions.
-/

namespace IntervalRate

theorem real_zero_free : RealZeroFree := by
  intro q inst χ β hχ hβ
  exact OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re
    χ (s := (β : ℂ)) (by simpa using hβ) (fun h => hχ h.1)

theorem root_bound : RootBound := root_of_nonvanishing real_zero_free

theorem beyond_root_bound : BeyondRootBound := beyond_of_root root_bound

end IntervalRate
