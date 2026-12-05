# A logarithmic gain for unrestricted prime coverings

Choose one residue class modulo each prime up to $x$. How long an interval can their union cover? If $Y(x)$ is the greatest possible length, we prove

$$Y(x)\ll \frac{x^2}{(\log x)^{2+1/8}}.$$

We also prove $h(k)\ll k^2/(\log k)^{1/8}$ for the maximal Jacobsthal function: the interval length needed to guarantee an integer coprime to any positive modulus with at most $k$ distinct prime factors.

## Contribution

Our transfer argument extends a sieve cutoff from $z$ to $z(\log z)^{1/16}$ while controlling the loss from every additional residue class. Sharper estimates for the loss series and cost mass, together with a rebalanced error budget, give the logarithmic saving of $1/8$. A second transfer carries the saving from primorials to arbitrary moduli.

The argument builds on [OpenAI's survivor estimate](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026) and the [progression sieve of Banks, Ford and Tao](https://doi.org/10.1007/s00222-023-01199-0). Both resulting bounds have complete Lean proofs.

## Read the work

- [Research note and original Lean proofs](https://github.com/anotb/erdos-687-log-gain/releases/tag/v0.2.1).
- [Challenge.lean](Challenge.lean): the two statements and their definitions.
- [Solution.lean](Solution.lean): the formal proof entry point.
- [Analytic dependencies](deps/README.md): the imported libraries and module-system port.
- [Project metadata](formalization.yaml): sources, authorship and tool use.

The paper and original Lean proof use different intermediate numerical estimates and establish the same exponent.

## Build

From the repository root, with the pinned Lean toolchain installed:

```sh
lake exe cache get
lake build Challenge Solution
lake comparator
```

The local Comparator command uses the Linux bubblewrap sandbox.

Rahil Banthia, with Codex, Claude and Gemini assistance. [Apache-2.0](LICENSE); third-party credit and licenses are preserved in [NOTICE](NOTICE).
