# Dirichlet nonvanishing

The [root theorem](../OAI/NumberTheory/DirichletL/Nonvanishing.lean) and its import closure supply the analytic input to the [selection argument](../../IntervalRate/Selection.lean). The original sources were selected for [the earlier Lean 4.34.1 release](https://github.com/anotb/erdos-687-log-gain/tree/f2f0c90ef8c36b236fac19b05d9eff248c012b10/survivors/quantitative/dirichlet).

* [OpenAI](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/DirichletL) supplies 2,924 modules, ending at the nonvanishing theorem. See [license](OAI.LICENSE).
* [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/c39a751132c88b6e8080b74c74023fd95b3d8be0) supplies four modules by Alex Kontorovich and contributors, using [the OpenAI compatibility patch](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/patches/PrimeNumberTheoremAnd-lean4341.patch). See [license](PrimeNumberTheoremAnd.LICENSE).
* [RellichKondrachov](https://github.com/abenenson/rellich-kondrachov/tree/70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23) supplies 15 modules by Adam Benenson, using [the OpenAI compatibility patch](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/patches/rellich-kondrachov-lean4341.patch). The distribution adds a change notice to each adapted file. See [license](RellichKondrachov.LICENSE).

## Conversion to Lean 4.35.0-rc2

Each file gains `module`, public imports and `@[expose] public section`.
Some definitions, abbreviations and proof terms referenced by public declarations
must themselves be public. Formerly private anonymous instances receive names and
remain available to importing modules, as in the earlier build. Explicit imports
of `Mathlib.NumberTheory.MulChar.Lemmas` and `Mathlib.Algebra.FiniteSupport.Basic`
restore access to character conjugation and finite support of a product.
Parentheses around some multiline singleton elements
in `Ideal.span` disambiguate Lean's parser. One example is
`OAI.SecondPassArithmetic.actualSecondLabel_span`.
In `Reflection/SectorData.lean`, `ULift.ext h` uses Lean 4.35's implicit
endpoints in place of the earlier `ULift.ext x y h`.
`Detector/PhysicalCoefficient.lean` uses `MonoidHom.coe_ofClass` in place of its
deprecated alias `MonoidHom.coe_coe`. In `Moments/FirstSectors.lean` and
`Moments/CommonAllocationSum.lean`, an explicit
congruence for a finite sum retains the extensionality argument after a change
in the behavior of `congr 1`.

The [inventory](inventory.json) lists SHA-256 values of the earlier proof inputs, the files after header conversion and the current sources with modification notices. The earlier input column precedes the separate release notices on the 15 RellichKondrachov files. Hashes use LF newlines. Replace dots in a module name with slashes and append the Lean extension to find its source in the parent directory.

The [complete patch](compatibility.patch) starts after header conversion. The [proof edits](body.patch) exclude import and visibility changes, generated instance names and notices. The two earlier patches are linked above at their pinned revision. Only their relevant modules are included here. All changes are already applied in the tree.
