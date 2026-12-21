# How many integers survive a choice of residue classes?

Rahil Banthia · [Paper](paper/rate.pdf) · [Lean statements](Challenge.lean) · [Proofs](Solution.lean) · [Provenance](formalization.yaml) · [Registered survivor bounds](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000097&version=1)

Choose a residue class for each prime. Even if you choose the classes to cover as many points as possible, how many integers must you miss?

For a real number $y\ge2$, let $W_y$ be the smallest number of integers in $[0,y]$ missed by the classes for $p\le\sqrt{y/\log y}$. We prove

$$W_y \gg y\frac{(\log\log y)^2}{(\log y)^2}.$$

The ratio to the lower scale in [Banks, Ford and Tao, (1.12)](https://arxiv.org/pdf/1908.08613#page=5) therefore tends to infinity. This improves the lower estimate in [their first question in §1.7](https://arxiv.org/pdf/1908.08613#page=8). The order of $W_y$ and the near-linear bound in [Erdős 687(iii)](https://github.com/google-deepmind/formal-conjectures/blob/1395422585c3a28bde1474d7229bac59fa253b0c/FormalConjectures/ErdosProblems/687.lean) remain open in this work.

## The stronger count

Let $k$ be sufficiently large. Choose **any** set of at most $k$ primes, with no upper bound on their sizes. There is a constant $c>0$ such that for every integer

$$m\ge k^2\exp(-c(\log\log k)^2),$$

at least $cm(\log\log m)^2/(\log m)^2$ integers in $[0,m)$ avoid the chosen classes. The same $c$ works for every sufficiently large $k$ and all the sets, lengths and assignments.

For example, to find a point coprime to a positive integer $n$ in an interval beginning at $a$, take the primes dividing $n$ and forbid $-a$ modulo each one. Each survivor $i$ gives a point $a+i$ coprime to $n$. This works for negative $a$ as well.

## From counts to lengths

Write $Y(x)$ for the longest interval covered by choosing one class per prime up to $x$. For each positive integer $n$ with at most $k$ distinct prime factors, every interval of $h(k)$ consecutive integers contains a point coprime to $n$. The same length works for all such $n$, and $h(k)$ is the least length with this property. For some $b>0$ and sufficiently large arguments,

$$Y(x)\le x^2\exp(-b(\log\log x)^2),\qquad h(k)\le k^2\exp(-b(\log\log k)^2).$$

The [deduction](PrimeCovering/Consequences.lean) takes $b=c/2$. The extra factor $\exp(b(\log\log k)^2)$ absorbs rounding the length down. The count is then positive. For $Y(x)$, take all primes up to $x$ and shift each forbidden class by $-1$ to work on an interval starting at one. For $h(k)$ use the coprimality argument above.

These bounds imply every fixed logarithmic saving because $b(\log\log k)^2>A\log\log k$ eventually for each fixed $A$. The argument preserves the two statements cited by Formal Conjectures for [687](https://github.com/google-deepmind/formal-conjectures/blob/1395422585c3a28bde1474d7229bac59fa253b0c/FormalConjectures/ErdosProblems/687.lean#L204-L211) and [970](https://github.com/google-deepmind/formal-conjectures/blob/1395422585c3a28bde1474d7229bac59fa253b0c/FormalConjectures/ErdosProblems/970.lean#L77-L85). The [first registered version](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000091&version=1) contains the earlier proof.

## The inputs and the deduction

The [December 15 Jacobsthal proof by xiao-qiu-qiu](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/releases/tag/v2.0.0) already gives the length scale. Its intermediate estimates approximate most forbidden classes in a sparse sieve and test that approximation using Dirichlet characters. We [count uncovered points in the test](IntervalRate/Partial.lean) and [apply it](IntervalRate/Initial.lean). Too few survivors would [force a real zero](IntervalRate/Selection.lean) excluded by [OpenAI’s Dirichlet nonvanishing theorem](dirichlet/OAI/NumberTheory/DirichletL/Nonvanishing.lean). The remaining steps [increase the prime cutoff](IntervalRate/Beyond.lean) and [allow arbitrary sets of primes](IntervalRate/Arbitrary.lean).

[Hoonseok Yoon](https://doi.org/10.5281/zenodo.25373124) obtained every fixed logarithmic saving and a uniform count. A [separate proof](https://github.com/anotb/erdos-687-log-gain/tree/f2f0c90ef8c36b236fac19b05d9eff248c012b10/survivors/direct) uses his sieve to prove divergence of the ratio without the additional nonvanishing theorem. We make no priority claim for the counts or the length scale.

## Comparison statements

The [root configuration](comparator.json) is unchanged from the [original registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000091&version=1). It selects the two earlier corollaries in the first row. The [survivor configuration](survivors/comparator.json) selects the [eight additional statements](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000097&version=1). Both use the same proof module. [Formal Conjectures PR #11070](https://github.com/google-deepmind/formal-conjectures/pull/11070) links the new length bounds for Erdős #687 and #970.

The interval description of `sifted` applies for $y\ge 2$, the range used in the paper. For negative $y$ the natural-number floor in [the definition](Challenge.lean#L74-L78) is zero, so the sieve starts with $\{0\}$. This convention affects neither asymptotic bound.

| Namespace | Declarations | Content |
| --- | --- | --- |
| PrimeCovering | `covering_bound`, `jacobsthal_bound` | Both statements from version 1, with the same names and definitions |
| PrimeCovering | `covering_rate`, `jacobsthal_rate` | The two stronger length estimates |
| BanksFordTao | `W_attained`, `W_le` | [The minimum](IntervalRate/Minimum.lean) is attained and bounds every assignment from below |
| BanksFordTao | `W_lower`, `tendsto_W` | The quantitative lower bound and the divergence of the ratio |
| BanksFordTao | `survivor_count` | The count in $[0,m)$ for every prime strictly below $\sqrt{m}\exp(\delta(\log\log m)^2)$ for some $\delta>0$ |
| IntervalRate | `arbitrary_primes` | The count for any set of at most $k$ primes |

[Challenge.lean](Challenge.lean) imports Mathlib alone. Its ten `by sorry` markers are the detached statements for comparison. [Solution.lean](Solution.lean) and its proof dependencies do not import the challenge. The [audit](Audit.lean) prints the definitions, types and axiom dependencies. See the [local verification record](verification/README.md).

## Build

Use elan and the pinned Lean 4.35.0-rc2 toolchain. The first build includes several thousand modules. The final command uses the Linux bubblewrap sandbox.

```sh
lake exe cache get
lake build Solution Challenge
lake env lean Audit.lean
lake comparator
lake comparator --config survivors/comparator.json
```

The [paper](paper/rate.pdf) accompanies the [original Lean 4.34.1 release](https://github.com/anotb/erdos-687-log-gain/tree/f2f0c90ef8c36b236fac19b05d9eff248c012b10/survivors/quantitative). This tree ports the proof and its dependencies to the module system and adds the length deductions above. See the [H2 port](h2/PROVENANCE.md) and [Dirichlet port](dirichlet/attribution/README.md).

Rahil Banthia directed the work. OpenAI GPT 6.3 Astra developed the deduction and wrote the new proofs and paper. Gemini 4 Neon reviewed the paper. See [NOTICE](NOTICE) for credits and third-party terms. The [license](LICENSE) applies to the project's own contributions.
