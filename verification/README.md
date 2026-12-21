# Local verification

Use Lean 4.35.0-rc2 and Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
The Linux build completed 7,731 jobs. The [input manifest](inputs.sha256)
covers 3,344 Lean files, the three build inputs and both comparison files.

```sh
sha256sum -c verification/inputs.sha256
lake exe cache get
lake build Solution Challenge
lake env lean Audit.lean
lake comparator
lake comparator --config survivors/comparator.json
```

The [root configuration](../comparator.json) selects the two statements
from the original registration. The [survivor configuration](../survivors/comparator.json)
selects eight further results. Both refer to the same [proof module](../Solution.lean).
The four earlier definitions and both fixed logarithmic statements are
unchanged from [the registered source](https://github.com/anotb/erdos-687-palomar/blob/448df91424da4b0908348bfaa4b92a6275d7cfb0/Challenge.lean).

The separate [statement module](../Challenge.lean) imports Mathlib alone.
Each of its ten `by sorry` lines marks a comparison target. The proof
does not import the statement module. The [full audit](audit.txt)
prints definitions, types and dependencies. The [short audit](axioms.txt)
shows that every target uses only the permitted axioms of propositional
extensionality, classical choice and quotient soundness.

We checked the union of the two target lists locally. We used Lean's
bundled exporter for the two modules and supplied the exports to
Comparator with con-ron and NanoDa added to the Lean kernel. The
[comparison log](comparator.txt) is a local check. It conveys no registry
status. The build also reported 58 warnings in the H2 dependencies and
ten in the detached challenge.

## Compared declarations

- `PrimeCovering.covering_bound`
- `PrimeCovering.jacobsthal_bound`
- `PrimeCovering.covering_rate`
- `PrimeCovering.jacobsthal_rate`
- `BanksFordTao.W_attained`
- `BanksFordTao.W_le`
- `BanksFordTao.W_lower`
- `BanksFordTao.tendsto_W`
- `BanksFordTao.survivor_count`
- `IntervalRate.arbitrary_primes`

## SHA-256

    ecba95a9db0bd1ab11e38f227bf4b2a69a357c732926daece34c5744780de3cb  Challenge.ndjson
    287c8e5ea303e085989c4bf35b16047a294569fb011078902d4ac49611376416  Solution.ndjson
    95e3468b72dadcb20216a98d47eb56ca9d3c71e20b6b1efc64e35f409788487c  Challenge.lean
    86344daea170b96b71fc3cd169083af42dfa7c56b0d28d694e975ac1de5f6ac8  Solution.lean
    63c3236609725745308a02687cec5222da956a26c2a9afb6925df753b91dcc73  comparator.json
    a3378afcfb81a63ffe59661a21972ef7002de5b6e24d882db42d88e6d64cb485  survivors/comparator.json
