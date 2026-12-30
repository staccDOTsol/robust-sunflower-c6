> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# Robust Sunflower Lemma and spread threshold

**V5 gives c ≤ 3.995484453094503844481789** for all k ≥ 1 and 0 < ε < 1.
The coefficient 3.90 also works when k/ε < 2 (1000000000000 / 479959897538)⁹.
The inequality in this second range is strict.

[Standalone proof](RobustSunflowerV5.lean) · [V5 statements and proof outline](NEXT_STEP_RESULT_V5.md) · [Local verification report](P0_FIX_RESULT.md)

Author: `@staccoverflow`

## Verify the checkout

Use Lean 4.37.1, Python 3.10 or newer and a `sha256sum` supporting `--strict`.
Run from the repository root.

```sh
python3 -I -B ci/verify.py
```

The [gate](ci/verify.py) checks [all file hashes](SHA256SUMS.txt) before and after the run.
It compiles all 13 Lean files with automatic implicits disabled and warnings fatal.
It compares the complete compiled inventory, including private and generated proofs,
against [fixed names and transitive axiom sets](ci/contract.json). The only permitted axioms
are `propext`, `Classical.choice` and `Quot.sound`. A change between two permitted sets fails.

The gate also runs the five version-specific verifiers, regenerates the independent
C6 certificate in a fresh directory, compares its bytes and runs the regression tests.
Every companion runs under isolated Python with bytecode writes disabled. Build products
are temporary. Historical reports include the checksums and transcripts of earlier revisions.

## Statement

For a nonempty q-spread family of sets of size at most k on a finite ground set X,
let Xₚ include each vertex independently with probability p. For 0 < q, ε < 1 and
0 ≤ p ≤ 1, the sufficient sampling condition and conclusion are

```text
p ≥ min(1, c q log₂(k/ε))  ⇒  Pr[∃ S in the family with S ⊆ Xₚ] > 1 − ε.
```

For 0 < γ < 1, at least max(2, (c log₂(k/ε) / γ)ᵏ) distinct sets of size at most k
suffice for the two-member robust sunflower conclusion. The Lean statements use exact
integer powers and Dedekind cuts. The [V5 discussion](NEXT_STEP_RESULT_V5.md#real-parameters)
explains their interpretation in the usual logarithm and probability notation.

| Standalone revision | Unrestricted coefficient | Named theorems |
|---|---:|---:|
| [V2](NEXT_STEP_RESULT_V2.md) | 9/2 | 216 |
| [V3](NEXT_STEP_RESULT_V3.md) | 4 | 222 |
| [V4](NEXT_STEP_RESULT_V4.md) | 3.995484529 | 236 |
| [V5](NEXT_STEP_RESULT_V5.md) | 3.995484453094503844481789 | 255 |

## Independent calculation at c = 6

The [original core](RobustSunflowerC6.lean) proves 11 results, including a rational
threshold for J ≥ 29 and an abstract product bound. The [eight supporting modules](NEXT_STEP_RESULT.md)
add 85 theorems, including bounds for a specified adaptive process.
The [numerical certificate](cert_robust_sf_c6.json) has its own moment estimate for J ≥ 28.
The standalone V2–V5 proofs do not use the certificate.

The [generator](certify_robust_sf_c6.py) encloses logarithms and exponentials with adjacent
60-digit decimals, checks square-root brackets, and rounds upper and lower operations
outward. It checks the singleton exponent and 1,396 finite boxes. For each exact k from
2 through 69, a budget of at least 80 triggers the global moment bound followed, if
needed, by rank-specific moment bounds. Otherwise, or if those fail, it tries up to 16
round counts for the cumulative distribution bound. The 23 dyadic ranges from 70 through
2²⁷ try the global moment bound followed by up to 10 round counts. At each remaining time
the lower-rank minimum precedes convolution with higher-rank delays. Each box needs one
sufficient witness and a strict endpoint check. A failed width can shrink. An unresolved
interval fails the run. The search makes no optimality claim.

See the [C6 report](REPORT.md) for parameters and proof boundaries, and the
[regression tests](test_certify_robust_sf_c6.py) for independent rational checks.

## License

MIT License (c) 2026 `@staccoverflow`.
