# A logarithmic gain for unrestricted prime coverings

Choose one residue class modulo each prime up to $x$. If $Y(x)$ is the greatest length of an interval covered by their union, then

$$Y(x)\ll \frac{x^2}{(\log x)^{2+1/8}}.$$

The same argument gives $h(k)\ll k^2/(\log k)^{1/8}$, where $h(k)$ is the least length that guarantees a coprime integer in every interval for every positive modulus with at most $k$ distinct prime factors. These are asymptotic upper bounds. The order of growth in Erdős problem 687 remains open. [Research note and original Lean proofs](https://github.com/anotb/erdos-687-log-gain/releases/tag/v0.2.0)

The proof starts from OpenAI’s survivor estimate at cutoff $z$ and bounds the survivors that each additional prime class can remove before the cutoff reaches $z(\log z)^{1/16}$. Summing these losses leaves an uncovered integer for every choice of the classes. The logarithmic saving for general moduli follows by estimating the contributions of the remaining large prime factors. [OpenAI’s Jacobsthal theorem](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026) · [Banks, Ford and Tao, §2.3](https://doi.org/10.1007/s00222-023-01199-0)

The [Challenge](Challenge.lean) gives both statements and their definitions using Mathlib. The [Solution](Solution.lean) instantiates the two proofs. The paper and the original Lean proof use different estimates for intermediate numerical constants and give the same exponent. The [project metadata](formalization.yaml) lists the mathematical sources and authorship.

Run these commands from the repository root:

```sh
lake exe cache get
lake build Challenge Solution
lake comparator          # needs bubblewrap; Palomar adds the NanoDa and con-ron kernels itself
```

The proof uses OpenAI's Jacobsthal development and three supporting libraries. Their
841-module import closure is vendored in [deps](deps/README.md), ported from the original
sources to the Lean module system; the port changes no theorem statement.

The proof code is distributed under the [Apache License, Version 2.0](LICENSE). The original notices and licenses apply to third-party material.
