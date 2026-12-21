# Jacobsthal H2 source history

The 387 files in this directory are the dependencies of the interval counts. They include 281 H2 modules, 101 vendor modules and five Mathlib compatibility modules. They are ported to [Lean 4.35.0-rc2](https://github.com/leanprover/lean4/tree/11acb17ec6b07a8f9e9173e6845197929540936b) and [Mathlib 06535612](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55).

The [current inventory](provenance/manifest.json) gives the paths, imports and hashes. The [change list](CHANGES.md) describes the module system conversion and seven compatibility edits. The [direct patch](provenance/from-release.patch) takes normalized sources from the release archive to this version. The [incremental patch](provenance/from-434.patch) starts with our previous Lean 4.34.1 version. Hashes and patches refer to LF text without a leading byte order mark.

## Previous port

The documentation below concerns the intermediate [4.34.1 port](https://github.com/anotb/erdos-687-log-gain/tree/f2f0c90ef8c36b236fac19b05d9eff248c012b10/survivors/quantitative/h2). Its original inventory, notices and patches are retained. The proofs now in this directory include the further changes recorded above.

The files in this directory support a local proof on sifted intervals. They contain the selected dependencies of [xiao-qiu-qiu’s H2 v2 release](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/releases/tag/v2.0.0) and compatibility changes for Lean 4.34.1. Credit for the H2 mathematics and source proofs belongs to their authors. The source release contains its own [description of the proof](attribution/release/README.md) and [dependency history](attribution/release/Provenance.md).

### Source selection

The six entry modules are `JacobsthalRoot`, `JacobsthalScarcity`, `JacobsthalPageProfile`, `JacobsthalConcrete`, `EffectiveCenter` and `EffectiveLayer`. Their combined import closure uses 281 modules from `src/` and 101 modules from `vendor/` in `Jacobsthal-H2-effective-source.zip`. The prefix was removed in each case. The release archive SHA-256 is `3903ca5e74b4bc6df386f9435287b9af3d199f6686fb582a72dc40329331436f`.

The archive's checksum list was checked for every selected file. The 281 H2 source files also match the Git blobs of the [v2 commit](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/tree/48cf4ece9f334a68ddf817efcdada2e2bf14b989/lean/src) before editing. The [vendor checksums](attribution/release/vendor/modules.sha256) and [original upstream checksums](attribution/release/vendor/origins.sha256) come from the release. The vendor files retain the release's separation of `AnalyticNumberTheory` and `H2ANT`.

### Compatibility

| Component | H2 release | This port |
| --- | --- | --- |
| Lean | [4.36.0](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) | [4.34.1](https://github.com/leanprover/lean4/tree/5045d0056413266e57c625dcd7c365b10e377c52) |
| Mathlib | [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | [d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) |

Five files under [H2Compat](H2Compat/) adapt material from the release's pinned Mathlib revision. They supply the weak prime number theorem, its Wiener–Ikehara input, a Schwartz function construction, Chebyshev estimates and norm identities for primitive Dirichlet characters. The conjugation arguments from the same revision appear as private lemmas in [FunctionalEquation.lean](H2ANT/RiemannZeta/FunctionalEquation.lean) and [ZeroExpansion.lean](H2ANT/DirichletLFunctions/ZeroExpansion.lean). [Chebyshev.lean](H2ANT/PrimeDistribution/Chebyshev.lean) contains adaptations of the Gamma-function integral identities. The [source notices](attribution/Mathlib.notices.txt) identify the 15 Mathlib files involved. The module map and their normalized hashes are in [manifest.json](manifest.json).

Other edits narrow imports, replace missing lemma names with older equivalents and restate proof steps whose elaboration changed. In [PoleAndBounds.lean](H2ANT/RiemannZeta/PoleAndBounds.lean), the characterization of the trivial zeros follows directly from the functional equation, nonvanishing in the opposite half-plane and the zeros of the gamma factor. Modified Lean files carry a notice. [original.json](original.json) gives the original paths and both raw and normalized SHA-256 hashes. [manifest.json](manifest.json) gives the corresponding hashes after porting. Normalization removes a leading UTF-8 BOM if present and converts line endings to LF. [changes.patch](attribution/changes.patch) is a unified diff of normalized sources after removing the directory prefixes. The five backport modules appear as additions.

### Local verification on 20 December 2026

All 387 modules compiled incrementally on Windows with `-j1 -DautoImplicit=false -DrelaxedAutoImplicit=false` and the pinned Lean 4.34.1 Mathlib cache. Default warning handling was used. The 281 local H2 modules produced no warnings. The compiler reported warnings in 24 vendor modules and one compatibility module. These include linter suggestions and deprecated names.

The [eight axiom queries](attribution/entry-axioms.txt) each reported exactly `propext`, `Classical.choice` and `Quot.sound`. The audit covered the root-set and preliminary estimates, family selection, concrete sieve inputs, center estimate and layer estimate.

Of the 382 H2 release files, 306 are unchanged after normalization and 76 were edited. A textual comparison found all 1,860 detected original declaration headers in the edited files unchanged, with 18 added helper declarations. This comparison is a heuristic and does not compare elaborated types or proof terms. Applying the patch to the normalized release sources recovered all 387 normalized file hashes.

## Licenses and scope

The [H2 license](LICENSE) comes from the [release commit](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/blob/48cf4ece9f334a68ddf817efcdada2e2bf14b989/LICENSE). The archive includes the [AnalyticNumberTheory license](attribution/release/vendor/AnalyticNumberTheory.LICENSE) and [Mathlib license](attribution/release/vendor/Mathlib.LICENSE). The [Goldbach license](attribution/Goldbach.LICENSE) is from [the revision identified by H2](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/db8f5430ed530c5e27ef5c3cd4e66cd443203cff/LICENSE). H2, Goldbach and Mathlib use Apache-2.0. The separate AnalyticNumberTheory license modifies that text. Its own terms are preserved above. See the [additional credits and notices](../NOTICE).

Only the indicated source closure is included. The larger H2 release's audit and kernel replay concern its own targets, exact source files and toolchain. Those results do not certify this port or the surrounding interval proof. No executable, proof binary or build script from the release archive is used.
