# Changes from the Lean 4.34.1 H2 port

The 387-module inventory and internal imports are preserved. The port converted the 383 files that lacked a module header. It added a modification notice, `module`, public imports and `@[expose] public section`. Four H2Compat modules already used the module system.

The [compatibility patch](provenance/compatibility.patch) isolates the following additional edits.

* [DickmanFunction](AnalyticNumberTheory/SieveMethods/DickmanFunction.lean) and [BuchstabFunction](AnalyticNumberTheory/SieveMethods/BuchstabFunction.lean) each expose their normalization constant `c` in a separate namespace. Their two public functions use that constant in their definitions.
* [LinearSieveFunctions](AnalyticNumberTheory/SieveMethods/LinearSieveFunctions.lean) exposes `seed`, `stage` and `weighted`. These definitions implement the exposed public definition `linearSieveFunction`.
* [WeightedHilbertMatrix](Conjectures/Goldbach/MontgomeryVaughan1973ExplicitBrunTitchmarsh/WeightedHilbertMatrix.lean) exposes `poleDiagonal` and its dependency `poleSum`. The public theorem `weightedHilbertMatrix_square` mentions the diagonal in its statement.
* [SelbergDenominatorFinite](Conjectures/Goldbach/MontgomeryVaughan1973ExplicitBrunTitchmarsh/SelbergDenominatorFinite.lean) evaluates the totient in the squarefree branch using the product of `p - 1` over distinct prime factors. The prefix proof derives that identity from `Nat.totient_eq_div_primeFactors_mul` and `Nat.prod_primeFactors_of_squarefree`. This reduces the kernel's memory use while retaining the exact integer calculation, the same cutoff at 1,023, and `decide +kernel`.
* [GaussSums](H2ANT/DirichletLFunctions/GaussSums.lean) and the Dirichlet functional equation explicitly import `Mathlib.NumberTheory.MulChar.Lemmas` for the character conjugation instance and its identities.
* [FunctionalEquation](H2ANT/DirichletLFunctions/FunctionalEquation.lean) exposes `partialCharSum`, a definition used in the public statement of `LFunction_eq_mul_integral_of_zero_lt_re`.

The [header review](provenance/header-review.json) records differences in detected declaration headers. Earlier changes from the H2 archive are listed in the [4.34.1 notes](PROVENANCE.md#previous-port).
