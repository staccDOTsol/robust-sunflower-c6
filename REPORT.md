> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# Coefficient-6 calculation and proof scope

The [V5 proof](RobustSunflowerV5.lean) gives **c ≤ 3.995484453094503844481789**.
See the [V5 result](NEXT_STEP_RESULT_V5.md) and the [local verification report](P0_FIX_RESULT.md).
This earlier calculation uses c = 6. Its Decimal certificate is independent of V2–V5.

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
> `max(2, (6 * log2(k / eps) / gamma)^k)`
>
> distinct finite sets of size at most `k` contains a `(gamma, eps)`-robust sunflower.

- Base-2 log constant: **`c <= 6`**
- Natural log equivalent: **`c_ln <= 8.6562`** (`6 / ln 2 <= 8.656170246`)
- **Prior art:** Anup Rao, *"The Story of Sunflowers"* (`arXiv:2509.14790`,
  Sep 2025, Lemma 2) states the Robust Sunflower Lemma with an unspecified
  universal constant `c > 1` for `eps <= 1/2`. Our result gives the explicit
  constant **`c <= 6`** valid for **all `k >= 1, gamma in (0, 1), eps in (0, 1)`**.

## Cover budget

In the general Park-Pham / Kahn-Kalai theorem (`not q-small`), `cost(F, q) > 1/2`,
capping the total Markov budget along any legal halving path at **`0.500`**.
For any nonempty **`q`-spread** family `F` (including the link `F_C` at a
maximal core `C` with `|F_C| >= q^{|C|} |F|` in the Robust Sunflower Lemma),
every cover `U` of `F` satisfies:

`|F| <= sum_{u in U} |F_u| <= sum_{u in U} q^{|u|} |F|`,

so **`cost(F, q) >= 1.000`**. The original `q_spread_cost_ge_one` proves the
cancellation step. [SpreadCover.lean](SpreadCover.lean) proves the incidence bound.
That **doubles** our total Markov budget from `0.500` to **`1.000`**, cutting
every `rho_l = E_l / M_l` in half and squaring `exp(-L * m_0)` at `l = 1`.

## Corrected numerical check at c = 6

[The Python certificate](certify_robust_sf_c6.py) uses 60-digit Decimal enclosures.
It checks 1,396 boxes, with a maximum failure-to-tolerance ratio below
0.998401 at J = 7a. [The saved output](cert_robust_sf_c6.json) gives the
full precision bounds and the worst box. The gate regenerates every box before comparing the summary.

- For k = 1 the exponential estimate applies to singletons. An empty edge succeeds immediately.
- For k = 2 through 69 the computation considers all permitted halving children.
- For J = 7 through 27 the calculation uses a pointwise minimum over lower ranks before adding high-rank delays. At J = 7 and 8 it separates the final power of two in each interval.
- For J ≥ 28 the moment bound uses L = 4.8, θ = 1.8, m₀ = 0.24 and a high-rank budget of 0.02. Directed bounds give S64 ≤ 0.5926168209, C_prod ≤ 8.6499915450, log₂ C_prod ≤ 3.11269873, x_slack ≥ 0.07075041 and S₀ ≤ 27.68259471.

## Standalone Lean `4.37.1` Core Formalization (`RobustSunflowerC6.lean`)

[RobustSunflowerC6.lean](RobustSunflowerC6.lean)
(`0` imports, `0` errors, **`0` warnings**, `0` `sorry`,
`0` `native_decide`): **`10/11` theorems depend on ZERO axioms**
(`q_spread_cost_ge_one`, `budget_split_exact`, `geom_tail_ratio_ok`,
`rho_0_taylor_terms_lb`, `rho_0_taylor_lt`, `x_slack_positive_exact`,
`log2_18_gt_11_13`, `x_slack_rational_exact`, `C_prod_log2_lt_13_4`,
`halving_tree_dp_sound`); **`1/11` std-3** (`J0_tail_all_J_ge_29`, proving
`11 * J >= 312` for all `J >= 29`).


The C6 core checks a rational inequality for J ≥ 29 and the logarithm comparison at
8.65. The numerical calculation derives J₀ = 28 from an upper bound on S₀.
The core does not replay the finite boxes or prove that transition. See the
[reproduction instructions](README.md#verify-the-checkout) for the separate checks.
