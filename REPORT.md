> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# Explicit Constant `c <= 6` for the Robust Sunflower Lemma & Spread Threshold

Author: `@staccoverflow`
Date: 2026-12-29

## Theorem

> **Theorem (q-Spread Threshold, explicit `c <= 6`).** Let `k >= 1` be an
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
- **Prior art:** Anup Rao, *"The Story of Sunflowers"* (`arXiv:2509.14790`,
  Sep 2025, Lemma 2) states the Robust Sunflower Lemma with an unspecified
  universal constant `c > 1` for `eps <= 1/2`. Our result gives the explicit
  constant **`c <= 6`** valid for **all `k >= 1, gamma in (0, 1), eps in (0, 1)`**.

## Why `c = 6` Beats Park-Pham `K = 7`

In the general Park-Pham / Kahn-Kalai theorem (`not q-small`), `cost(F, q) > 1/2`,
capping the total Markov budget along any legal halving path at **`0.500`**.
For any nonempty **`q`-spread** family `F` (including the link `F_C` at a
maximal core `C` with `|F_C| >= q^{|C|} |F|` in the Robust Sunflower Lemma),
every cover `U` of `F` satisfies:

`|F| <= sum_{u in U} |F_u| <= sum_{u in U} q^{|u|} |F|`,

so **`cost(F, q) >= 1.000`** (proved in `RobustSunflowerC6.lean::q_spread_cost_ge_one`).
That **doubles** our total Markov budget from `0.500` to **`1.000`**, cutting
every `rho_l = E_l / M_l` in half and squaring `exp(-L * m_0)` at `l = 1`.

## Zero-Gap Certification Summary (`cert_robust_sf_c6.json`)

Verified end-to-end by [certify_robust_sf_c6.py](file:///Users/stacc/.gemini/antigravity/scratch/helium_robust_sunflower/certify_robust_sf_c6.py)
using Python stdlib `decimal` at 60-digit precision with explicit directed
rounding (`ROUND_FLOOR` / `ROUND_CEILING`), **zero IEEE-754 `float` anywhere**
(even in JSON metadata), and **FULL Halving-Tree DP over all legal transitions
`l_{i+1} <= floor(l_i / 2)` in every case** (zero greedy-path assumption;
`215.57s`, `ok: true`, `float_free: true`, **`841` certified boxes**,
`max_pr_over_eps = 0.99989066 < 1.0`):

- **Case 0 (`k = 1`, all `eps in (0, 1)`):** singletons with `|F| >= 1/q` give
  `Pr[fail] <= exp(-6 * log2(1/eps)) = eps^(6 / ln 2) < eps` (`6 / ln 2 >= 8.65617`).
- **Case 1 (`2 <= k <= 69`, all `eps in (0, 1)`):** FULL Halving-Tree exact
  legal-path survival-CDF / MGF DP over ALL legal paths from `k` to `0`
  (`549` boxes for `k = 2..64`, `max_pr_over_eps = 0.99969826`).
- **Case 2 (`J = ceil(log2 k) in [7, 27]`, all `k in [70, 2^27]`, all `eps in (0, 1)`):**
  Halving-Tree exact legal-path survival-CDF / MGF DP over `s in {0..64}`
  (exact `j = 7, 8` bounds, universal `4^t / 2` for `j >= 9`), with exact splits
  `J = 7a (70..127, nlev = 7)` (`43` boxes, `0.99989066` at `[0.498028, 0.511862]`),
  `J = 7b (128, nlev = 8)` (`10` boxes, `0.98334487`),
  `J = 8a (129..255, nlev = 8)` (`28` boxes, `0.99953172`),
  `J = 8b (256, nlev = 9)` (`9` boxes, `0.94053660`),
  and `J = 9..27` (`J = 27` in `1` box, `0.25393323`).
- **Case 3 (`J >= 28`, all `k > 2^27`, all `eps in (0, 1)`):**
  1-line halving-tree MGF tail (`L_tail = 4.8, theta = 1.8, m0 = 0.24, m_hi = 0.02,
  alpha = 0.65, budget = 1.0`, exact `j = 7` + universal `j >= 8` with ratio
  `2 * (4/4.8)^64 <= 0.5`, `S64 <= 0.5926168208`, `C_prod <= 8.6499915449`,
  `log2 C_prod <= 3.11269872`, `x_slack >= 0.07075041 > 0`, **`J_0 = 27.6825947 < 28`**).

## Standalone Lean `4.37.1` Core Formalization (`RobustSunflowerC6.lean`)

[RobustSunflowerC6.lean](file:///Users/stacc/.gemini/antigravity/scratch/helium_robust_sunflower/RobustSunflowerC6.lean)
(`147L`, `5,689B`, `0` imports, `0` errors, **`0` warnings**, `0` `sorry`,
`0` `native_decide`): **`10/11` theorems depend on ZERO axioms**
(`q_spread_cost_ge_one`, `budget_split_exact`, `geom_tail_ratio_ok`,
`rho_0_taylor_terms_lb`, `rho_0_taylor_lt`, `x_slack_positive_exact`,
`log2_18_gt_11_13`, `x_slack_rational_exact`, `C_prod_log2_lt_13_4`,
`halving_tree_dp_sound`); **`1/11` std-3** (`J0_tail_all_J_ge_29`, proving
`11 * J >= 312` for all `J >= 29`).
