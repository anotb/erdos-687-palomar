# A logarithmic gain for unrestricted prime coverings

Choose one residue class modulo each prime up to $x$. How long an interval can their union cover? If $Y(x)$ is the greatest possible length, we prove

$$Y(x)\ll \frac{x^2}{(\log x)^{2+1/8}}.$$

We also prove $h(k)\ll k^2/(\log k)^{1/8}$ for the maximal Jacobsthal function: the interval length needed to guarantee an integer coprime to any positive modulus with at most $k$ distinct prime factors. The order of growth asked for in Erdős problem 687 remains open.

## Contribution

Our transfer argument extends a sieve cutoff from $z$ to $z(\log z)^{1/16}$ while controlling the loss from every additional residue class. Evaluating the fourth loss term exactly, tightening the cost mass, and rebalancing the error budget yield the fixed logarithmic saving of $1/8$, and a second transfer carries the saving from primorials to arbitrary moduli.

Previously, [OpenAI](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026) proved $h(k)\ll k^2/(\log\log 3k)^2$. [H. J. van Veen](https://github.com/30k30/scholia/tree/b072c89c3edac06521868e32cc15b2bc91bd8533/erdos-687) used the Chinese remainder theorem to deduce $Y(x)\ll x^2/((\log x)^2(\log\log x)^2)$ and formalized $Y(x)=o(x^2)$ in Lean. Our transfer replaces the iterated-logarithm factor with a fixed power of $\log$.

The proof builds on OpenAI's quantitative survivor theorem, using the [progression sieve of Banks, Ford and Tao](https://doi.org/10.1007/s00222-023-01199-0) in the paper and [Arend Mellendijk's adjustable Selberg sieve](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/c39a751132c88b6e8080b74c74023fd95b3d8be0/PrimeNumberTheoremAnd/BrunTitchmarsh.lean) in Lean. Both bounds have complete Lean 4 proofs under the standard axioms.

## Read the work

- [Research note and original Lean proofs](https://github.com/anotb/erdos-687-log-gain/releases/tag/v0.2.1): the companion manuscript and Lean 4.34.1 release.
- [PALOMAR-2026-12-04-000091](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000091): the registered Palomar entry (pinned at commit `448df91`).
- Formal Conjectures: [`erdos_687.variants.logarithmic_gain`](https://github.com/google-deepmind/formal-conjectures/blob/1395422585c3a28bde1474d7229bac59fa253b0c/FormalConjectures/ErdosProblems/687.lean#L204-L211) and [`erdos_970.variants.logarithmic_gain`](https://github.com/google-deepmind/formal-conjectures/blob/1395422585c3a28bde1474d7229bac59fa253b0c/FormalConjectures/ErdosProblems/970.lean#L77-L85), with the formal proof linked to the Palomar entry.
- [Challenge.lean](Challenge.lean): both theorem statements and their Mathlib definitions.
- [Solution.lean](Solution.lean): the formal proof entry point.
- [Analytic dependencies](deps/README.md): the imported libraries and module-system port.
- [Project metadata](formalization.yaml): sources, authorship and tool use.

The paper and Lean proof use different intermediate numerical estimates and establish the same $1/8$ exponent.

## Build

From the repository root, with [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build Challenge Solution
lake comparator
```

The local Comparator command uses the Linux bubblewrap sandbox.

Rahil Banthia, with Codex, Claude and Gemini assistance. [Apache-2.0](LICENSE); third-party credit and licenses are preserved in [NOTICE](NOTICE).
