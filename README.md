> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# Explicit Constant `c <= 6` for the Robust Sunflower Lemma & Spread Threshold

Author: `@staccoverflow`

## Theorem

> **Theorem (`q`-Spread Threshold, explicit `c <= 6`).** Let `k >= 1` be an
> integer, `q in (0, 1)`, and `eps in (0, 1)`. Let `F` be a nonempty
> `q`-spread, `k`-bounded hypergraph on a finite ground set `X`, and let
> `p >= min(1, 6 * q * log2(k / eps))`. Then
>
> `Pr[exists S in F such that S subseteq X_p] > 1 - eps`.

> **Corollary (Explicit Robust Sunflower Lemma).** For all integers `k >= 1`,
> all `gamma in (0, 1)`, and **all `eps in (0, 1)`** (without restricting to
> `eps <= 1/2`), every family `F` of at least
>
> `(6 * log2(k / eps) / gamma)^k`
>
> finite sets of size at most `k` contains a `(gamma, eps)`-robust sunflower.

- Base-2 log constant: **`c <= 6`**
- Natural log equivalent: **`c_ln <= 8.6562`** (`6 / ln 2 <= 8.656170245`)
- Prior art: Anup Rao, *"The Story of Sunflowers"* (`arXiv:2509.14790`,
  Sep 2025, Lemma 2) states the Robust Sunflower Lemma with an unspecified
  universal constant `c > 1` for `eps <= 1/2`.

## Why `c = 6` Beats General Park-Pham (`K = 7`)

For any nonempty `q`-spread family `F`, every cover `U` satisfies
`|F| <= sum_{u in U} |F_u| <= |F| * sum_{u in U} q^{|u|}`, so
**`cost(F, q) >= 1.000`** (proved in `RobustSunflowerC6.lean::q_spread_cost_ge_one`),
double the general `not q-small` threshold `0.500`. That doubles the Markov
budget along every legal halving path from `0.500` to `1.000`.

## Contents

- `RobustSunflowerC6.lean` (`147L`, `5,689B`, standalone zero-import Lean
  `4.37.1`, `0` errors, **`0` warnings**, `0` `sorry`, `0` `native_decide`):
  **`10/11` theorems depend on ZERO axioms** (`q_spread_cost_ge_one`,
  `budget_split_exact`, `geom_tail_ratio_ok`, `rho_0_taylor_terms_lb`,
  `rho_0_taylor_lt`, `x_slack_positive_exact`, `log2_18_gt_11_13`,
  `x_slack_rational_exact`, `C_prod_log2_lt_13_4`, `halving_tree_dp_sound`);
  **`1/11` std-3** (`J0_tail_all_J_ge_29`).
- `certify_robust_sf_c6.py` (`623L`, zero-dependency, **zero-`float`**
  60-digit directed-rounding `Decimal` certificate, `AST_FLOAT_LITERALS: []`):
  runs **full Halving-Tree legal-path DP** across ALL cases (`Case 0: k = 1`,
  `Case 1: 2 <= k <= 69`, `Case 2: J = 7a..27` covering `[70, 2^27]`,
  `Case 3: J >= 28` covering `k > 2^27`), zero greedy-path assumptions,
  `841` certified boxes, `max_pr_over_eps = 0.99989066 < 1.0` at
  `J=7a [0.498028, 0.511862]`.
- `cert_robust_sf_c6.json`: certified output (`ok: true`, `float_free: true`).
- `REPORT.md`: full proof summary and parameter breakdown.
- `CHANGELOG.md`: per-commit change log.
- `SHA256SUMS.txt`: checksums for all files.

## Reproducing

```bash
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false RobustSunflowerC6.lean
python3 certify_robust_sf_c6.py
shasum -a 256 -c SHA256SUMS.txt
```

## License

MIT License (c) 2026 `@staccoverflow`.
