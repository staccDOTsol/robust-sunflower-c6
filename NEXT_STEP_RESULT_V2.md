# The robust sunflower threshold at 9/2

> Historical report. Its transcript, checksums and embedded patch refer to the original run. See the [current manifest](SHA256SUMS.txt) and [local gate](P0_FIX_RESULT.md).

**Lean 4.37.1 verified c ≤ 9/2 = 4.5 for the full q-spread threshold.** All 216 theorems passed, including 120 additions beyond V1. This includes every integer k ≥ 1, every 0 < ε < 1, and equality at the threshold. There is no cutoff on k/ε. The same coefficient gives the robust sunflower corollary with the family-size convention below.

[Standalone proof](RobustSunflowerV2.lean) · [Verifier](verify_next_step_v2.py) · [Corrected c = 6 calculation](cert_robust_sf_c6.json)

## The statements

Let X be finite and let H be a nonempty family of subsets of X of size at most k. For every set A, assume at most a fraction q^|A| of H contains A. For 0 < q, ε < 1 and 0 ≤ p ≤ 1, the bound is

```text
p ≥ min(1, (9/2) q log₂(k/ε))  ⇒  Pr[∃ S ∈ H, S ⊆ X_p] > 1 − ε.
```

Each vertex belongs to X_p independently with probability p. In Lean, the event being bounded is the complement, with **strict** failure probability below ε. Families can have repeated indices. Vertices within an edge and within the ground set are distinct.

For a family F of N distinct sets of size at most k, take 0 < γ, ε < 1. Under the two-member convention, the sufficient size is

```text
N ≥ max(2, ((9/2) log₂(k/ε) / γ)^k).
```

There is a core c such that the members of F containing c include two different sets, their intersection equals c, and the family of differences S ∖ c is hit by X_γ with probability greater than 1 − ε. The proof extracts a **single** core using the exact comparison of integer powers corresponding to q = N^(−1/k), including irrational roots. It uses the original k as a valid bound on the residual sizes.

**Why the 2 matters.** At k = 1, γ = 1/2, ε = 99/100, the bare expression is below one. A singleton input meets that numerical condition yet cannot supply two distinct members. If a one-member robust family is allowed, `robust_nonempty` covers that case too. Its link consists of the empty set and always succeeds. This convention has no effect on the spread threshold.

## Where to check the proof

The following names are in `RobustSunflowerC6.Bridge` unless qualified.

| Declaration | Guarantee |
|---|---|
| `legacy_tail`, `legacy_524` | The original adaptive bound and 5.24 schedule instantiated on arbitrary q-spread families |
| `Tail.fragment_moment_hit` in `RobustSunflowerC6` | The first moment, including the probability of an immediate hit |
| `charge_step`, `cheap_child` | Budget and cover invariant at every rank |
| `family_tail` | Failure at most k/2^(t+1) after spending t rounds at (9/2)q, k ≥ 2 |
| `at_round`, `spread_threshold` | All rational parameters, including k = 1, ε near one, and saturation |
| `real_threshold`, `success_iff`, `spread_450` | Real probabilities as cuts and a strict inequality for the failure cut |
| `powered_root_link` in `RobustSunflowerC6`, `rootCut` | Exact inverse-root spread and core extraction |
| `robust_sunflower`, `sunflower_450` | Indexed and distinct-set forms of the real corollary |

### Direct bridge to the previous proof

`Live` stores a current family, rank and lower bound on the cost of every cover. A round uses the actual product law on sublists W of X. At rate u/v its weight is u^|W| (v−u)^(|X|−|W|), with denominator D = v^|X|. `Policy.process` expands these integer weights into the equiprobable outcome lists of `Adaptive.Process`. The expansion is a mathematical construction. Running an enumeration of the full state space is unnecessary.

`legacy_budget` uses the previous reserves and spends. `step_mass` verifies the original caps from the discarded-cost bound and the singleton estimate. `wins_coupled` proves that the Bernoulli failure probability at t·u/v is at most (D^t − wins)/D^t, provided t·u ≤ v. Consequently `legacy_tail` applies `Tail.adaptive_tail` itself and proves the old (25/9) k 2^(−t) bound on the real sampling experiment at rational rates. `legacy_524` specializes the old floor schedule for k/ε ≥ 2²⁷. Full sampling handles saturation.

### Why the improved constant works

1. **Decode a fragment.** Fix the order of the current edges. For S in the family and a round W, choose the first edge E contained in W ∪ S and put Y = E ∖ W. Then Y ⊆ S. The same E is first inside Z = W ∪ Y. Given Z, it therefore suffices to consider sublists Y of one edge, with W recovered as Z ∖ Y. A future hit on Y certifies a hit on E in the union. The proof bounds the cost of the whole decoded list, including multiplicities.
2. **Keep the hit factor.** For L = 9/2, define j = 0 at ranks 2 and 3, and j = ⌊n/2⌋ above them. Let Eₙ be the sum over i > j of binom(n,i) L^(−i), and C the total q-cost of decoded fragments of size above j. For each removed vertex the ratio of product weights, including the cost q, contributes at most 1/L. Only Z containing an edge can contribute. Summing gives **𝔼 C ≤ Eₙ · Pr[hit]**. Thus the probability of a miss with C ≥ Eₙ is at most the probability of an immediate hit.
3. **Preserve the budget.** Spread gives initial cover cost at least one. Every cover of retained fragments together with the discarded ones covers the current family. On C < Eₙ the new family retains the required cover lower bound with strict slack. At cutoff zero this forces a hit. The kernel checks cumulative reserves through rank 71. From rank 72 the reserve is 1 − 1/(2n), and a two-step induction bounds Eₙ by 1/(2n).
4. **Contract.** At a hit the remaining failure is zero. A costly miss can use the current rank bound A. A cheap miss uses at most A/2 by induction. With hit probability h and costly-miss probability r ≤ h, the mixture is at most A(r + (1−h−r)/2) ≤ A/2. The proof integrates a pointwise version of this inequality. Independent union is dominated by the single sample at the combined rate. At t = 0 the bound k/2 is valid for k ≥ 2, yielding **Pr[fail] ≤ k/2^(t+1)**.
5. **Use the floor.** For t = ⌊log₂(k/ε)⌋ the bound is strictly below ε, even at powers of two. At k = 1 with t ≥ 1 the singleton estimate gives 4^(−t) ≤ 2^(−t−1). For k = 1 and ε > 1/2 a direct reciprocal bound and `log_linear` handle the fractional budget. No complete round is assumed there.

### Real parameters and interpretation

For q = a/b, p = P/Q and ε = e/f, the unsaturated price test is precisely (kf)^(9Qa) ≤ 2^(2Pb) e^(9Qa). All rational probability comparisons clear denominators. The standalone source defines real parameters in [0,1] by their rounded, downward-closed strict lower cuts on nonnegative rational numbers.

`RealPrice` asks that each rational P/Q strictly above p and below one admits a rational upper estimate for q and a positive rational lower estimate for ε that pass this power test. At p = 1 there are no such tests. In ordinary real notation this is the displayed price condition. Indeed every strict upper estimate gives room to move q up and ε down by continuity. Conversely the rational tests imply the price inequality by taking upper estimates down to p. `SpreadCut` tests every strict rational upper estimate of q below one.

`failureCut` takes the supremum of the exact failure probabilities at rational rates strictly above p, including the full sample. For a finite ground set the failure probability is a decreasing continuous polynomial, so the supremum equals the usual value at p. Lean proves a uniform rational margin below ε and the strict comparison of cuts. These explanations identify the cut definitions with ordinary real notation. There is no separate formal comparison to a library of real logarithms or measure theory.

## Corrected Python certificate

The independent coefficient-6 computation passed **1,396 boxes**. Its largest certified failure ratio is below **0.998401** at J = 7a. All seven regression tests passed. The revised search rechecks each selected endpoint and forms the pointwise lower-rank minimum before convolving with the higher-rank delays.

The previous JSON sliced strings, shrinking upper bounds. The updated writer preserves all digits. Neighboring decimal values enclose nearest-rounded logarithms, exponentials and square roots. Integer powers use directed multiplication. The moment factor rounds the numerator up and denominator down. The saved lower and upper bounds on ln 2 now differ.

| Quantity | Outward display bound |
|---|---:|
| C_prod | ≤ 8.6499915450 |
| S64 | ≤ 0.5926168209 |
| log₂ C_prod | ≤ 3.11269873 |
| x_slack | ≥ 0.07075041 |
| S₀ | ≤ 27.68259471 |
| J₀ | 28 |

The c = 4.5 proof uses no decimal computation or Python certificate.


## Verification and reproduction

The standalone source contains 144 public and 72 private theorems. The first nine sections retain all 96 V1 and release theorems. V2 adds 74 public and 46 private theorems. The audit also checks the 84 named definitions, abbreviations and structures. Lean reports 17 theorems with no axioms, 29 with only propext, 26 with propext and Quot.sound, 8 with propext and Classical.choice, and 136 with all three. No other axiom appears.

The V2 file has zero imports, zero custom axioms and zero uses of the excluded tactics. The verifier feeds the standalone source and all axiom queries into one Lean invocation with automatic implicits disabled and warnings as errors. This avoids on-disk build products. The temporary scripts, audit logs and patch replay fit below the 50 MB temporary disk limit. No external push was made.

```sh
python3 -B verify_next_step_v2.py
python3 -B certify_robust_sf_c6.py
python3 -B -m unittest -v test_certify_robust_sf_c6.py
shasum -a 256 -c SHA256SUMS.txt
```

### SHA-256

```text
abc17ca27127e14d57711a738b575c92f2d91557782be86a45e9cfed37f05143  RobustSunflowerV2.lean
f2563f89dbc0947aeaa574af19087a9dbe6ee5ed44cd64e1a676cdf1c811d70d  test_certify_robust_sf_c6.py
820da8060a767ead1ad50c4e075c67ca44967c5af1c340a1f0360a22847b4bea  verify_next_step_v2.py
e4d835d5873ba5b178597e44fdee058bb8d0a45835f1af5e9d4c5672929e1107  README.md
5bf42c39cf960bb9920bf18589aa3a10a3a138c266fb8a26a593117330dffe95  REPORT.md
308cb5c8c6e884c423ae9f2b6bddaca92edcca31e3356501ed748cfd9e9ccf12  SHA256SUMS.txt
e81e49efcc1d4b62df85d850386da06e209841e1a6a79a809a38d34e2069bc6b  cert_robust_sf_c6.json
2758235bba962955bd7d9ae773946af3a9dd54e28435f9ed1751082347d2a046  certify_robust_sf_c6.py
d23249b6feee64a2d88d31b9591235a708fad878b067dab56f6158de32678115  embedded implementation diff
```

<details>
<summary>Full Lean version, declaration audit and counts</summary>

```text
Lean (version 4.37.1, arm64-apple-darwin24.6.0, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)
SHA-256 abc17ca27127e14d57711a738b575c92f2d91557782be86a45e9cfed37f05143  RobustSunflowerV2.lean
'RobustSunflowerC6.fact' does not depend on any axioms
'RobustSunflowerC6.q_spread_cost_ge_one' does not depend on any axioms
'RobustSunflowerC6.budget_split_exact' does not depend on any axioms
'RobustSunflowerC6.geom_tail_ratio_ok' does not depend on any axioms
'RobustSunflowerC6.rho_0_taylor_terms_lb' does not depend on any axioms
'RobustSunflowerC6.rho_0_taylor_lt' does not depend on any axioms
'RobustSunflowerC6.x_slack_positive_exact' does not depend on any axioms
'RobustSunflowerC6.log2_18_gt_11_13' does not depend on any axioms
'RobustSunflowerC6.x_slack_rational_exact' does not depend on any axioms
'RobustSunflowerC6.C_prod_log2_lt_13_4' does not depend on any axioms
'RobustSunflowerC6.J0_tail_all_J_ge_29' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.isLegalPath' does not depend on any axioms
'RobustSunflowerC6.pathProd' does not depend on any axioms
'RobustSunflowerC6.halving_tree_dp_sound' does not depend on any axioms
'RobustSunflowerC6.degree' depends on axioms: [propext]
'RobustSunflowerC6.hits' depends on axioms: [propext]
'RobustSunflowerC6.QSpread' depends on axioms: [propext]
'RobustSunflowerC6.Covers' does not depend on any axioms
'RobustSunflowerC6.incidence_cons' depends on axioms: [propext]
'RobustSunflowerC6.incidence_sum' depends on axioms: [propext]
'RobustSunflowerC6.incidence_lower' depends on axioms: [propext]
'RobustSunflowerC6.incidence_upper' depends on axioms: [propext]
'RobustSunflowerC6.q_spread_multicover_cost' depends on axioms: [propext]
'RobustSunflowerC6.q_spread_cover_cost_ge_one' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.link' depends on axioms: [propext]
'RobustSunflowerC6.link_length' depends on axioms: [propext]
'RobustSunflowerC6.degree_nil' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.degree_link' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.link_edge' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.DenseCore' depends on axioms: [propext]
'RobustSunflowerC6.DenseCore.degree_pos' depends on axioms: [propext]
'RobustSunflowerC6.CoreCandidate' depends on axioms: [propext]
'RobustSunflowerC6.CoreCandidate.dense' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.CoreCandidate.nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.max_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.spread_of_max_candidate' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.QSpread.no_common' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.intersection_of_spread_link' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.exists_spread_link' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Adaptive.least' does not depend on any axioms
'RobustSunflowerC6.Adaptive.least_le' depends on axioms: [propext]
'RobustSunflowerC6.Adaptive.le_least' depends on axioms: [propext]
'RobustSunflowerC6.Adaptive.retry' does not depend on any axioms
'RobustSunflowerC6.Adaptive.advance' does not depend on any axioms
'RobustSunflowerC6.Adaptive.cdf' does not depend on any axioms
'RobustSunflowerC6.Adaptive.cdf_step' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Adaptive.retry_le' does not depend on any axioms
'RobustSunflowerC6.Adaptive.cdf_terminal' depends on axioms: [propext]
'_private._stdin.0.RobustSunflowerC6.Adaptive.step_bounds' depends on axioms: [propext]
'RobustSunflowerC6.Adaptive.cdf_bounds' depends on axioms: [propext]
'RobustSunflowerC6.Adaptive.cdf_mono_time' depends on axioms: [propext]
'RobustSunflowerC6.Adaptive.Process' does not depend on any axioms
'RobustSunflowerC6.Adaptive.score' does not depend on any axioms
'RobustSunflowerC6.Adaptive.wins' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Adaptive.sum_upper' does not depend on any axioms
'RobustSunflowerC6.Adaptive.wins_le' depends on axioms: [propext]
'_private._stdin.0.RobustSunflowerC6.Adaptive.sum_lower' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Adaptive.mix' depends on axioms: [propext]
'RobustSunflowerC6.Adaptive.cdf_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Adaptive.least_attained' depends on axioms: [propext]
'RobustSunflowerC6.Adaptive.cdf_complement' depends on axioms: [propext]
'RobustSunflowerC6.Adaptive.cdf_tail' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.Adaptive.wins_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.factorial' does not depend on any axioms
'RobustSunflowerC6.Tail.choose' does not depend on any axioms
'RobustSunflowerC6.Tail.loss' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Tail.factorial_pos' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Tail.choose_zero' depends on axioms: [propext]
'_private._stdin.0.RobustSunflowerC6.Tail.choose_self' depends on axioms: [propext]
'_private._stdin.0.RobustSunflowerC6.Tail.split_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.choose_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.pascal' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.map_sum_add' depends on axioms: [propext, Classical.choice]
'RobustSunflowerC6.Tail.choose_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.map_sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.weight_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.loss_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.scalar_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.scalar_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.loss_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.P4' does not depend on any axioms
'RobustSunflowerC6.Tail.P4_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.miss_mul_P4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.P4_double' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.terminal_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.reserveTable' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Tail.potentialTable' does not depend on any axioms
'RobustSunflowerC6.Tail.reserve' depends on axioms: [propext, Classical.choice]
'RobustSunflowerC6.Tail.potential' depends on axioms: [propext, Classical.choice]
'RobustSunflowerC6.Tail.spendNum' depends on axioms: [propext, Classical.choice]
'RobustSunflowerC6.Tail.spendDen' does not depend on any axioms
'RobustSunflowerC6.Tail.capNum' does not depend on any axioms
'RobustSunflowerC6.Tail.capDen' depends on axioms: [propext, Classical.choice]
'_private._stdin.0.RobustSunflowerC6.Tail.Row' depends on axioms: [propext, Classical.choice]
'_private._stdin.0.RobustSunflowerC6.Tail.rows' depends on axioms: [propext, Classical.choice]
'_private._stdin.0.RobustSunflowerC6.Tail.row' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.reserve_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.reserve_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.potential_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.potential_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.high_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.mix_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.potential_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.rates' depends on axioms: [propext, Classical.choice]
'RobustSunflowerC6.Tail.rates_le' depends on axioms: [propext, Classical.choice]
'RobustSunflowerC6.Tail.rates_terminal' depends on axioms: [propext, Classical.choice]
'RobustSunflowerC6.Tail.rates_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.mass_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.adaptive_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.charge' depends on axioms: [propext, Classical.choice]
'RobustSunflowerC6.Tail.pathCost' depends on axioms: [propext, Classical.choice]
'RobustSunflowerC6.Tail.Fits' depends on axioms: [propext, Classical.choice]
'_private._stdin.0.RobustSunflowerC6.Tail.gap_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.high_child' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.charge_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.path_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.path_budget_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.expensive' depends on axioms: [propext, Classical.choice]
'_private._stdin.0.RobustSunflowerC6.Tail.markov_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.markov_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.coverSum' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Tail.singleton_sum' depends on axioms: [propext]
'RobustSunflowerC6.Tail.singleton_supply' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.terminal_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.terminal_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.rounds' does not depend on any axioms
'RobustSunflowerC6.Tail.rounds_spec' depends on axioms: [propext]
'RobustSunflowerC6.Tail.rounds_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.tail_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.tail_524' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.tail_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.tail_variable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Sampling.subs' does not depend on any axioms
'RobustSunflowerC6.Sampling.wt' does not depend on any axioms
'RobustSunflowerC6.Sampling.avg' does not depend on any axioms
'RobustSunflowerC6.Sampling.repeatAvg' does not depend on any axioms
'RobustSunflowerC6.Sampling.subs_sublist' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.Sampling.sublist_subs' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.Sampling.subs_nodup' depends on axioms: [propext, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Sampling.sum_scale' depends on axioms: [propext]
'RobustSunflowerC6.Sampling.avg_nil' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.Sampling.avg_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Sampling.avg_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Sampling.avg_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Sampling.avg_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Sampling.avg_mul_left' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.Sampling.avg_mul' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.Sampling.avg_congr' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.Sampling.avg_mono' does not depend on any axioms
'RobustSunflowerC6.Sampling.miss' depends on axioms: [propext]
'RobustSunflowerC6.Sampling.miss_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Sampling.miss_one' depends on axioms: [propext, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Sampling.miss_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Sampling.miss_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Sampling.prepend_subset' depends on axioms: [propext]
'RobustSunflowerC6.Sampling.avg_union' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Sampling.avg_decreasing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Sampling.coupling_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.fail' depends on axioms: [propext]
'RobustSunflowerC6.Bridge.mass' does not depend on any axioms
'RobustSunflowerC6.Bridge.Rich' does not depend on any axioms
'RobustSunflowerC6.Bridge.Bounded' does not depend on any axioms
'RobustSunflowerC6.Bridge.reciprocal_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.split_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Bridge.contract_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.fail_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.fail_one' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.Bridge.fail_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Bridge.target_mass' depends on axioms: [propext]
'RobustSunflowerC6.Bridge.single_supply' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.single_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.single_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Bridge.bernoulli_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.log_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.single_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.lossAt' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Tail.codes' depends on axioms: [propext]
'_private._stdin.0.RobustSunflowerC6.Tail.dropSet' depends on axioms: [propext]
'RobustSunflowerC6.Tail.frags' depends on axioms: [propext]
'_private._stdin.0.RobustSunflowerC6.Tail.codes_spec' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.Tail.frags_spec' depends on axioms: [propext, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.recover_round' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.frags_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.bySize' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Tail.bySize_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.bySize_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.subs_bySize' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.codes_bySize' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.dropSet_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.weight_change' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.weight_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.avg_delta' depends on axioms: [propext, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.decoded_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.codes_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.avg_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.coded_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.bySize_loss' depends on axioms: [propext, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.cost_filter' depends on axioms: [propext]
'RobustSunflowerC6.Tail.fragment_moment_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.fragment_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.keep' does not depend on any axioms
'RobustSunflowerC6.Bridge.dropCost' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Bridge.pos_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.loss_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.lift_cost' depends on axioms: [propext]
'_private._stdin.0.RobustSunflowerC6.Bridge.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.cheap_child' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.cut' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Bridge.accrued' does not depend on any axioms
'RobustSunflowerC6.Bridge.num' depends on axioms: [propext, Classical.choice]
'RobustSunflowerC6.Bridge.den' does not depend on any axioms
'RobustSunflowerC6.Bridge.den_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Bridge.drop_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Bridge.envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Bridge.charge_loss_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Bridge.Entry' depends on axioms: [propext, Classical.choice]
'_private._stdin.0.RobustSunflowerC6.Bridge.entries' depends on axioms: [propext, Classical.choice]
'_private._stdin.0.RobustSunflowerC6.Bridge.entry' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Bridge.charge_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.charge_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.fail_le' depends on axioms: [propext]
'RobustSunflowerC6.Bridge.fail_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.fail_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.Contract' depends on axioms: [propext, Classical.choice]
'_private._stdin.0.RobustSunflowerC6.Bridge.cut_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Bridge.advance_round' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Bridge.branch' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Bridge.round_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Bridge.integrate' depends on axioms: [propext]
'RobustSunflowerC6.Bridge.contract_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.contract' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.spread_rich' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.Bridge.family_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.Price' does not depend on any axioms
'RobustSunflowerC6.Bridge.at_round' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.round_price' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.full_sample' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.spread_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.RootSpread' depends on axioms: [propext]
'_private._stdin.0.RobustSunflowerC6.RootCandidate' depends on axioms: [propext]
'_private._stdin.0.RobustSunflowerC6.root_dense' depends on axioms: [propext, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.root_max_spread' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.RootSpread.rational' depends on axioms: [propext, Classical.choice]
'_private._stdin.0.RobustSunflowerC6.root_intersection' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.powered_root_link' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.root_link' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.UnitCut' does not depend on any axioms
'RobustSunflowerC6.Bridge.UnitCut.upper' does not depend on any axioms
'RobustSunflowerC6.Bridge.UnitCut.separate' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Bridge.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.dyadic_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.near_one_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Bridge.near_one_payment' depends on axioms: [propext, Classical.choice]
'RobustSunflowerC6.Bridge.RealPrice' does not depend on any axioms
'RobustSunflowerC6.Bridge.SpreadCut' depends on axioms: [propext]
'RobustSunflowerC6.Bridge.RealSuccess' depends on axioms: [propext]
'_private._stdin.0.RobustSunflowerC6.Bridge.via_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.real_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.real_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.UnitCut.Less' does not depend on any axioms
'RobustSunflowerC6.Bridge.failureCut' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.success_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.legacyNum' depends on axioms: [propext, Classical.choice]
'RobustSunflowerC6.Bridge.legacyDen' does not depend on any axioms
'RobustSunflowerC6.Bridge.legacy_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.legacy_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Bridge.legacy_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.legacy_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.legacy_terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.Live' depends on axioms: [propext, Classical.choice]
'RobustSunflowerC6.Bridge.cost' depends on axioms: [propext, Classical.choice]
'RobustSunflowerC6.Bridge.child' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.step_legal' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Bridge.weighted_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.step_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.Policy' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Bridge.copies' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Bridge.copies_sum' depends on axioms: [propext, Classical.choice]
'_private._stdin.0.RobustSunflowerC6.Bridge.staying' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Bridge.moving' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Bridge.split_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.Policy.process' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.Policy.wins_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.policy' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Bridge.point_score' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.wins_coupled' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.initial' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.legacy_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.legacy_524' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.rootCut' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.root_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.robust_sunflower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.solo_link' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.robust_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.Simple' does not depend on any axioms
'RobustSunflowerC6.Bridge.distinct_originals' depends on axioms: [propext]
'RobustSunflowerC6.Bridge.spread_450' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Bridge.sunflower_450' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS 144 public + 72 private theorems, 300 declarations
136 theorems using Classical.choice, Quot.sound, propext
8 theorems using Classical.choice, propext
26 theorems using Quot.sound, propext
17 theorems using none
29 theorems using propext
```

</details>

## Complete implementation diff

The patch below includes all eight added or changed files relative to `5714615c43e39d9318388e7aadc936ab76c5baef`. It excludes this report to avoid a circular hash. All nine source and verifier hashes from the pre-existing `NEXT_STEP_RESULT.md` still match. V2 is self-contained, so the patch also works on the tracked baseline alone.

The patch was extracted from the report, applied to clean baseline files, and checked byte for byte against the working files. The SHA-256 of the patch includes its final newline.

<details>
<summary>Standalone Lean proof, verifier, corrected certificate, tests, documentation and manifest</summary>

```diff
diff --git a/README.md b/README.md
index 9d38d2216edd0d40e2ff04dde451f33e8b045b5f..46ec7ab2e9a72d8e71caba9adaf2ccb02e998417 100644
--- a/README.md
+++ b/README.md
@@ -1,6 +1,8 @@
 > Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol
 
-# Explicit Constant `c <= 6` for the Robust Sunflower Lemma & Spread Threshold
+# Robust Sunflower Lemma and spread threshold
+
+**V2 gives c ≤ 9/2 for all k ≥ 1 and 0 < ε < 1.** See the [standalone Lean proof](RobustSunflowerV2.lean) and [V2 result and verification](NEXT_STEP_RESULT_V2.md). For the two-member sunflower convention the input must have at least two distinct sets. The coefficient-6 calculation below remains available for comparison.
 
 Author: `@staccoverflow`
 
@@ -22,7 +24,7 @@ Author: `@staccoverflow`
 > finite sets of size at most `k` contains a `(gamma, eps)`-robust sunflower.
 
 - Base-2 log constant: **`c <= 6`**
-- Natural log equivalent: **`c_ln <= 8.6562`** (`6 / ln 2 <= 8.656170245`)
+- Natural log equivalent: **`c_ln <= 8.6562`** (`6 / ln 2 <= 8.656170246`)
 - Prior art: Anup Rao, *"The Story of Sunflowers"* (`arXiv:2509.14790`,
   Sep 2025, Lemma 2) states the Robust Sunflower Lemma with an unspecified
   universal constant `c > 1` for `eps <= 1/2`.
@@ -37,6 +39,8 @@ budget along every legal halving path from `0.500` to `1.000`.
 
 ## Contents
 
+- `RobustSunflowerV2.lean` proves the threshold and sunflower corollary using finite Bernoulli counts and real cuts. Run `python3 -B verify_next_step_v2.py` to check its proofs and dependencies.
+
 - `RobustSunflowerC6.lean` (`147L`, `5,689B`, standalone zero-import Lean
   `4.37.1`, `0` errors, **`0` warnings**, `0` `sorry`, `0` `native_decide`):
   **`10/11` theorems depend on ZERO axioms** (`q_spread_cost_ge_one`,
@@ -44,23 +48,24 @@ budget along every legal halving path from `0.500` to `1.000`.
   `rho_0_taylor_lt`, `x_slack_positive_exact`, `log2_18_gt_11_13`,
   `x_slack_rational_exact`, `C_prod_log2_lt_13_4`, `halving_tree_dp_sound`);
   **`1/11` std-3** (`J0_tail_all_J_ge_29`).
-- `certify_robust_sf_c6.py` (`623L`, zero-dependency, **zero-`float`**
+- `certify_robust_sf_c6.py` (zero-dependency, **zero-`float`**
   60-digit directed-rounding `Decimal` certificate, `AST_FLOAT_LITERALS: []`):
   runs **full Halving-Tree legal-path DP** across ALL cases (`Case 0: k = 1`,
   `Case 1: 2 <= k <= 69`, `Case 2: J = 7a..27` covering `[70, 2^27]`,
   `Case 3: J >= 28` covering `k > 2^27`), zero greedy-path assumptions,
-  `841` certified boxes, `max_pr_over_eps = 0.99989066 < 1.0` at
-  `J=7a [0.498028, 0.511862]`.
+  `1396` certified boxes, `max_pr_over_eps < 0.998401` at `J=7a`.
 - `cert_robust_sf_c6.json`: certified output (`ok: true`, `float_free: true`).
 - `REPORT.md`: full proof summary and parameter breakdown.
 - `CHANGELOG.md`: per-commit change log.
-- `SHA256SUMS.txt`: checksums for all files.
+- `SHA256SUMS.txt`: release and V2 source checksums.
 
 ## Reproducing
 
 ```bash
 elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false RobustSunflowerC6.lean
-python3 certify_robust_sf_c6.py
+python3 -B verify_next_step_v2.py
+python3 -B certify_robust_sf_c6.py
+python3 -B -m unittest test_certify_robust_sf_c6
 shasum -a 256 -c SHA256SUMS.txt
 ```
 
diff --git a/REPORT.md b/REPORT.md
index 1038fecfdde4e9155d775b1ef5b748805b1607f9..22329ed14ee95fc047f11e078015a4f69c0d3e44 100644
--- a/REPORT.md
+++ b/REPORT.md
@@ -1,6 +1,8 @@
 > Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol
 
-# Explicit Constant `c <= 6` for the Robust Sunflower Lemma & Spread Threshold
+# Robust Sunflower Lemma and spread threshold
+
+**V2 gives c ≤ 9/2 for all k ≥ 1 and 0 < ε < 1.** See the [standalone Lean proof](RobustSunflowerV2.lean) and [V2 result and verification](NEXT_STEP_RESULT_V2.md). For the two-member sunflower convention the input must have at least two distinct sets. The coefficient-6 calculation below remains available for comparison.
 
 Author: `@staccoverflow`
 Date: 2026-12-29
@@ -23,7 +25,7 @@ Date: 2026-12-29
 > finite sets of size at most `k` contains a `(gamma, eps)`-robust sunflower.
 
 - Base-2 log constant: **`c <= 6`**
-- Natural log equivalent: **`c_ln <= 8.6562`** (`6 / ln 2 <= 8.656170245`)
+- Natural log equivalent: **`c_ln <= 8.6562`** (`6 / ln 2 <= 8.656170246`)
 - **Prior art:** Anup Rao, *"The Story of Sunflowers"* (`arXiv:2509.14790`,
   Sep 2025, Lemma 2) states the Robust Sunflower Lemma with an unspecified
   universal constant `c > 1` for `eps <= 1/2`. Our result gives the explicit
@@ -43,38 +45,21 @@ so **`cost(F, q) >= 1.000`** (proved in `RobustSunflowerC6.lean::q_spread_cost_g
 That **doubles** our total Markov budget from `0.500` to **`1.000`**, cutting
 every `rho_l = E_l / M_l` in half and squaring `exp(-L * m_0)` at `l = 1`.
 
-## Zero-Gap Certification Summary (`cert_robust_sf_c6.json`)
-
-Verified end-to-end by [certify_robust_sf_c6.py](file:///Users/stacc/.gemini/antigravity/scratch/helium_robust_sunflower/certify_robust_sf_c6.py)
-using Python stdlib `decimal` at 60-digit precision with explicit directed
-rounding (`ROUND_FLOOR` / `ROUND_CEILING`), **zero IEEE-754 `float` anywhere**
-(even in JSON metadata), and **FULL Halving-Tree DP over all legal transitions
-`l_{i+1} <= floor(l_i / 2)` in every case** (zero greedy-path assumption;
-`215.57s`, `ok: true`, `float_free: true`, **`841` certified boxes**,
-`max_pr_over_eps = 0.99989066 < 1.0`):
-
-- **Case 0 (`k = 1`, all `eps in (0, 1)`):** singletons with `|F| >= 1/q` give
-  `Pr[fail] <= exp(-6 * log2(1/eps)) = eps^(6 / ln 2) < eps` (`6 / ln 2 >= 8.65617`).
-- **Case 1 (`2 <= k <= 69`, all `eps in (0, 1)`):** FULL Halving-Tree exact
-  legal-path survival-CDF / MGF DP over ALL legal paths from `k` to `0`
-  (`549` boxes for `k = 2..64`, `max_pr_over_eps = 0.99969826`).
-- **Case 2 (`J = ceil(log2 k) in [7, 27]`, all `k in [70, 2^27]`, all `eps in (0, 1)`):**
-  Halving-Tree exact legal-path survival-CDF / MGF DP over `s in {0..64}`
-  (exact `j = 7, 8` bounds, universal `4^t / 2` for `j >= 9`), with exact splits
-  `J = 7a (70..127, nlev = 7)` (`43` boxes, `0.99989066` at `[0.498028, 0.511862]`),
-  `J = 7b (128, nlev = 8)` (`10` boxes, `0.98334487`),
-  `J = 8a (129..255, nlev = 8)` (`28` boxes, `0.99953172`),
-  `J = 8b (256, nlev = 9)` (`9` boxes, `0.94053660`),
-  and `J = 9..27` (`J = 27` in `1` box, `0.25393323`).
-- **Case 3 (`J >= 28`, all `k > 2^27`, all `eps in (0, 1)`):**
-  1-line halving-tree MGF tail (`L_tail = 4.8, theta = 1.8, m0 = 0.24, m_hi = 0.02,
-  alpha = 0.65, budget = 1.0`, exact `j = 7` + universal `j >= 8` with ratio
-  `2 * (4/4.8)^64 <= 0.5`, `S64 <= 0.5926168208`, `C_prod <= 8.6499915449`,
-  `log2 C_prod <= 3.11269872`, `x_slack >= 0.07075041 > 0`, **`J_0 = 27.6825947 < 28`**).
+## Corrected numerical check at c = 6
+
+[The Python certificate](certify_robust_sf_c6.py) uses 60-digit Decimal enclosures.
+It checks 1,396 boxes, with a maximum failure-to-tolerance ratio below
+0.998401 at J = 7a. [The saved output](cert_robust_sf_c6.json) gives the
+full endpoints. The V2 Lean proof is independent of this computation.
+
+- For k = 1 the exponential estimate applies to singletons. An empty edge succeeds immediately.
+- For k = 2 through 69 the computation considers all permitted halving children.
+- For J = 7 through 27 the calculation uses a pointwise minimum over lower ranks before adding high-rank delays. At J = 7 and 8 it separates the final power of two in each interval.
+- For J ≥ 28 the moment bound uses L = 4.8, θ = 1.8, m₀ = 0.24 and a high-rank budget of 0.02. Directed bounds give S64 ≤ 0.5926168209, C_prod ≤ 8.6499915450, log₂ C_prod ≤ 3.11269873, x_slack ≥ 0.07075041 and S₀ ≤ 27.68259471.
 
 ## Standalone Lean `4.37.1` Core Formalization (`RobustSunflowerC6.lean`)
 
-[RobustSunflowerC6.lean](file:///Users/stacc/.gemini/antigravity/scratch/helium_robust_sunflower/RobustSunflowerC6.lean)
+[RobustSunflowerC6.lean](RobustSunflowerC6.lean)
 (`147L`, `5,689B`, `0` imports, `0` errors, **`0` warnings**, `0` `sorry`,
 `0` `native_decide`): **`10/11` theorems depend on ZERO axioms**
 (`q_spread_cost_ge_one`, `budget_split_exact`, `geom_tail_ratio_ok`,
diff --git a/SHA256SUMS.txt b/SHA256SUMS.txt
index 668cec0f9704d792efb38f17e76f67ec42e9d1f4..8099030702bb0bf75f2b8a45c1b88b141c321240 100644
--- a/SHA256SUMS.txt
+++ b/SHA256SUMS.txt
@@ -1,8 +1,11 @@
 2a04eb26d27c8fbfd311fc954638119205e07b6e3bb486a55cfce38dce4bfe51  .github/FUNDING.yml
 838648f0c9111f015306bbd3dca6e8dcc284b21fc5f06ddccd02767d8b32eed0  CHANGELOG.md
 4e2e157a5ec0f1975c8df9b371ae836ab732e1747d64b41c6f70fdae2c144227  LICENSE
-c5051549e54ca66754c6eb3f831bc1b2f373e921291b98b26b6aec25b46c7405  README.md
-034a79400991ded69a3a79ba55f96d86eb62bf384485175a4f342e7d729c5d37  REPORT.md
+e4d835d5873ba5b178597e44fdee058bb8d0a45835f1af5e9d4c5672929e1107  README.md
+5bf42c39cf960bb9920bf18589aa3a10a3a138c266fb8a26a593117330dffe95  REPORT.md
 ffe81d778f5df67a04db78eccb6245506d8f59b9c46eaf8e8694caf924e14c72  RobustSunflowerC6.lean
-c2525106a648be2e163baa6ee9a43f61cd3a7f2643b46162a257eb0b3d4856c6  cert_robust_sf_c6.json
-a6f3e26bc7c6e6d4d77b041607a9d079a8700f2ef17dc406c1ba6f7776f27e26  certify_robust_sf_c6.py
+e81e49efcc1d4b62df85d850386da06e209841e1a6a79a809a38d34e2069bc6b  cert_robust_sf_c6.json
+2758235bba962955bd7d9ae773946af3a9dd54e28435f9ed1751082347d2a046  certify_robust_sf_c6.py
+abc17ca27127e14d57711a738b575c92f2d91557782be86a45e9cfed37f05143  RobustSunflowerV2.lean
+f2563f89dbc0947aeaa574af19087a9dbe6ee5ed44cd64e1a676cdf1c811d70d  test_certify_robust_sf_c6.py
+820da8060a767ead1ad50c4e075c67ca44967c5af1c340a1f0360a22847b4bea  verify_next_step_v2.py
diff --git a/cert_robust_sf_c6.json b/cert_robust_sf_c6.json
index 2d117ecc32d3da173def32f120a62182981a2fc5..083fbb4170d759b14d24ab20c9c9cb975f207da7 100644
--- a/cert_robust_sf_c6.json
+++ b/cert_robust_sf_c6.json
@@ -1,22 +1,25 @@
 {
   "ok": true,
   "theorem": "robust_sunflower_lemma_and_q_spread_threshold",
+  "scope": "numerical_halving_bounds",
+  "ln2_lo": "0.693147180559945309417232121458176568075500134360255254120679",
+  "ln2_hi": "0.693147180559945309417232121458176568075500134360255254120681",
   "c": 6,
   "c_ln_upper": "8.6562",
   "budget": "1.0",
   "float_free": true,
   "precision_digits": 60,
-  "method": "halving_tree_legal_path_dp_plus_exact_geom_sum_cdf",
+  "method": "adaptive_halving_cdf_and_mgf",
   "L_tail": "4.8",
   "theta_tail": "1.8",
   "m0_tail": "0.24",
   "alpha_tail": "0.65",
-  "C_prod_hi": "8.6499915449",
-  "S64_tail_hi": "0.5926168208",
-  "log2_C_prod_hi": "3.11269872",
-  "x_slack_lo": "0.07075041",
+  "C_prod_hi": "8.64999154496998398526620134848789814171148671750077609028551",
+  "S64_tail_hi": "0.592616820899180544525703629175755879059394287819706267499758",
+  "log2_C_prod_hi": "3.11269872257180896467406121885125442813039456733679923791913",
+  "x_slack_lo": "0.07075041516062391722827185217777772469034280885655697285660",
   "J0": 28,
-  "S0_exact_hi": "27.6825947",
+  "S0_exact_hi": "27.6825947052914479692809783209616163517231762338109302027734",
   "exact_k_range": [
     2,
     69
@@ -25,13 +28,12 @@
     7,
     27
   ],
-  "total_boxes": 841,
-  "max_pr_over_eps": "0.99989066",
+  "total_boxes": 1396,
+  "max_pr_over_eps": "0.998400753958004202407587861866685919316024205236846700771867",
   "worst_box": [
     "J=7a",
-    "0.498028",
-    "0.511862",
-    "0.99989066"
-  ],
-  "elapsed_s": 262.23
+    "0.501189226479396267325172009553783761905175090978543532356301",
+    "0.521970867396209988336841343041043315995687585925342808210461",
+    "0.998400753958004202407587861866685919316024205236846700771867"
+  ]
 }
diff --git a/certify_robust_sf_c6.py b/certify_robust_sf_c6.py
index 08b766cf7289e2072073d84ead1c27c31eaf3bdd..e6fc9489230e6e0ff0b47dcb5832a343248b8d40 100644
--- a/certify_robust_sf_c6.py
+++ b/certify_robust_sf_c6.py
@@ -1,5 +1,5 @@
 """
-Zero-float, 60-digit directed-rounding Decimal interval certificate for:
+60-digit directed-rounding Decimal interval certificate for the numerical part of:
 
   Theorem (Explicit Constant c <= 6 for the Robust Sunflower Lemma & Spread Threshold):
     Let k >= 1 be an integer, gamma in (0, 1), and eps in (0, 1).
@@ -11,7 +11,7 @@ Zero-float, 60-digit directed-rounding Decimal interval certificate for:
       Every family F of at least (6 * log2(k / eps) / gamma)^k finite sets of size
       at most k contains a (gamma, eps)-robust sunflower (for ALL k >= 1, gamma in (0, 1),
       and ALL eps in (0, 1), without restricting to eps <= 1/2).
-      Natural log equivalent: c_ln <= 8.6562 (6 / ln 2 <= 8.656170245).
+      Natural log equivalent: c_ln <= 8.6562 (6 / ln 2 <= 8.656170246).
 
 Key observation (why c = 6 beats Park-Pham K = 7):
   For a q-spread (nonempty) family F, EVERY cover U of F satisfies
@@ -20,7 +20,7 @@ Key observation (why c = 6 beats Park-Pham K = 7):
   Thus our total Markov budget along any legal halving path is 1.000 instead of 0.500.
 
 Complete partition of (k, eps) for ALL integers k >= 1 and ALL reals eps in (0, 1):
-  - Case 0 (k = 1, all eps in (0, 1)): singletons with |F| >= 1/q give
+  - Case 0 (k = 1, all eps in (0, 1)), unless the empty set is an edge: singletons with |F| >= 1/q give
     Pr[fail] <= exp(-6 * log2(1/eps)) = eps^(6 / ln 2) < eps (6 / ln 2 >= 8.65617).
   - Case 1 (2 <= k <= 69, all eps in (0, 1)): FULL Halving-Tree exact legal-path
     survival-CDF / MGF DP over ALL legal transitions l_{i+1} <= floor(l_i / 2)
@@ -30,59 +30,154 @@ Complete partition of (k, eps) for ALL integers k >= 1 and ALL reals eps in (0,
   - Case 3 (J >= J0, all k > 2^(J0-1), all eps in (0, 1)):
     1-line halving-tree MGF tail (L_tail = 4.8, theta = 1.8, m0 = 0.24, m_hi = 0.02, budget = 1.0).
 
-Zero external dependencies AND zero IEEE-754 floating-point arithmetic anywhere.
+Zero external dependencies. No binary floats. This is a numerical check of
+the stated halving bounds. The combinatorial reduction is a separate obligation.
 """
 
-from decimal import Decimal, getcontext, ROUND_FLOOR, ROUND_CEILING
+from decimal import Context, Decimal, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN, Underflow
+from math import comb
 import json
 from pathlib import Path
-import time
 
-getcontext().prec = 60
-D = Decimal
 
-CF = getcontext().copy()
+# In optimized mode Python would remove the proof checks below.
+if not __debug__:
+    raise RuntimeError("Certificate requires Python assertions (disable -O)")
+
+D = Decimal
+# Large dyadic exponents can take a probability well below 10^-999999.
+CN = Context(prec=60, rounding=ROUND_HALF_EVEN, Emin=-100_000_000, Emax=100_000_000)
+CN.traps[Underflow] = True
+CF = CN.copy()
 CF.rounding = ROUND_FLOOR
-CC = getcontext().copy()
+CC = CN.copy()
 CC.rounding = ROUND_CEILING
-
-LN2_LO = CF.ln(D(2))
-LN2_HI = CC.ln(D(2))
 BUDGET = D("1.0")
 
 
+# Decimal.ln and Decimal.exp round to nearest, even in FLOOR/CEILING
+# contexts. Enclose them with adjacent representable values.
+# https://docs.python.org/3/library/decimal.html#decimal.Decimal.ln
+def ln_bounds(x: Decimal) -> tuple[Decimal, Decimal]:
+    assert x.is_finite() and x > 0
+    if x == 1:
+        return D(0), D(0)
+    y = CN.ln(x)
+    return CN.next_minus(y), CN.next_plus(y)
+
+
+def exp_lo(x: Decimal) -> Decimal:
+    return CN.next_minus(CN.exp(x))
+
+
+def exp_hi(x: Decimal) -> Decimal:
+    return CN.next_plus(CN.exp(x))
+
+
+LN2_LO, LN2_HI = ln_bounds(D(2))
+
+
 def log2_hi(x: Decimal) -> Decimal:
-    return CC.divide(CC.ln(x), LN2_LO) if x >= 1 else CC.divide(CC.ln(x), LN2_HI)
+    return CC.divide(ln_bounds(x)[1], LN2_LO if x >= 1 else LN2_HI)
 
 
 def log2_lo(x: Decimal) -> Decimal:
-    return CF.divide(CF.ln(x), LN2_HI) if x >= 1 else CF.divide(CF.ln(x), LN2_LO)
+    return CF.divide(ln_bounds(x)[0], LN2_HI if x >= 1 else LN2_LO)
+
+
+def weights(Es: list[Decimal], alpha: str) -> tuple[list[Decimal], list[Decimal]]:
+    # Each input is the computed upper bound, treated as an exact decimal
+    # when choosing weights. Lower weights are used to allocate mass, upper
+    # weights to bound the maximum path sum. Zeros have exactly zero mass.
+    ap = D(alpha)
+    assert ap > 0
+    lo, hi = [], []
+    for e in Es:
+        if not e:
+            l = h = D(0)
+        elif ap == D("0.5"):
+            w = CN.sqrt(e)
+            l, h = CN.next_minus(w), CN.next_plus(w)
+            assert 0 < l and CC.multiply(l, l) <= e <= CF.multiply(h, h)
+        else:
+            a, b = ln_bounds(e)
+            l, h = exp_lo(CF.multiply(ap, a)), exp_hi(CC.multiply(ap, b))
+        lo.append(l)
+        hi.append(h)
+    return lo, hi
+
+
+def pow_int(ctx: Context, x: Decimal, n: int) -> Decimal:
+    # Avoid relying on the C decimal module's nearly correctly rounded
+    # two-argument power. Multiplication is monotone for nonnegative inputs.
+    assert x >= 0 and n >= 0
+    y = D(1)
+    while n:
+        if n & 1:
+            y = ctx.multiply(y, x)
+        n >>= 1
+        if n:
+            x = ctx.multiply(x, x)
+    return y
 
 
 def E_exact_hi(l_cur: int, L_lo: Decimal) -> Decimal:
-    s = D(0)
-    comb = 1
+    assert l_cur >= 1 and L_lo > 0
     t_lo = l_cur // 2 + 1
-    for t in range(1, l_cur + 1):
-        comb = comb * (l_cur - t + 1) // t
-        if t >= t_lo:
-            s = CC.add(s, CC.divide(D(comb), CF.power(L_lo, t)))
+    denom = pow_int(CF, L_lo, t_lo)
+    count = comb(l_cur, t_lo)
+    s = CC.divide(D(count), denom)
+    for t in range(t_lo + 1, l_cur + 1):
+        count = count * (l_cur - t + 1) // t
+        denom = CF.multiply(denom, L_lo)
+        s = CC.add(s, CC.divide(D(count), denom))
     return s
 
 
+def E_rows_hi(limit: int, L_lo: Decimal) -> list[Decimal]:
+    """Outward Pascal recurrence for all finite ranks, with rows 0,1 unused.
+
+    With x=1/L, the tail E[n+1] is (1+x) E[n], plus the newly admitted
+    middle term C(n,r)x^(r+1) for n=2r, or minus C(n,r+1)x^(r+1)
+    for n=2r+1. Subtract a LOWER bound in the latter case.
+    """
+    x_lo = CF.divide(D(1), L_lo)
+    x_hi = CC.divide(D(1), L_lo)
+    scale = CC.add(D(1), x_hi)
+    lo = hi = D(1)
+    v = D(0)
+    rows = [D(0), D(0)]
+    for n in range(limit):
+        v = CC.multiply(scale, v)
+        count = D(comb(n, n // 2))
+        if n % 2 == 0:
+            lo = CF.multiply(lo, x_lo)
+            hi = CC.multiply(hi, x_hi)
+            v = CC.add(v, CC.multiply(count, hi))
+        else:
+            v = CC.subtract(v, CF.multiply(count, lo))
+        if n >= 1:
+            assert v > 0
+            rows.append(v)
+    return rows
+
+
 def E_high_level_hi(j: int, L_lo: Decimal) -> Decimal:
     assert j >= 7 and L_lo > D(4)
     q_hi = CC.divide(D(4), L_lo)
     exp_t = (1 << (j - 2)) + 1
-    num = CC.multiply(D("0.5"), CC.power(q_hi, exp_t))
+    num = CC.multiply(D("0.5"), pow_int(CC, q_hi, exp_t))
     den = CF.subtract(D(1), q_hi)
     return CC.divide(num, den)
 
 
 def mgf_factor_hi(rho_hi: Decimal, theta: Decimal) -> Decimal:
+    assert theta > 1 and rho_hi >= 0
     den = CF.subtract(D(1), CC.multiply(theta, rho_hi))
     assert den > 0, f"theta*rho_hi >= 1: theta={theta}, rho={rho_hi}"
-    return CC.divide(CF.subtract(D(1), rho_hi), den)
+    # (1-r)/(1-theta*r) is increasing in r. At the chosen upper
+    # endpoint, round the numerator UP and the denominator down.
+    return CC.divide(CC.subtract(D(1), rho_hi), den)
 
 
 def halving_tree_C_prod_hi(
@@ -95,14 +190,7 @@ def halving_tree_C_prod_hi(
     rem = CF.subtract(CF.subtract(BUDGET, m0), m_hi)
     assert rem > 0
     Es = [D(0), D(0)] + [E_exact_hi(l, L_lo) for l in range(2, 65)]
-    if alpha_str == "0.50":
-        ws_hi = [D(0), D(0)] + [CC.sqrt(Es[l]) for l in range(2, 65)]
-        ws_lo = [D(0), D(0)] + [CF.sqrt(Es[l]) for l in range(2, 65)]
-    else:
-        ap = D(alpha_str)
-        ws_hi = [D(0), D(0)] + [CC.exp(CC.multiply(ap, CC.ln(Es[l]))) for l in range(2, 65)]
-        ws_lo = [D(0), D(0)] + [CF.exp(CF.multiply(ap, CF.ln(Es[l]))) for l in range(2, 65)]
-
+    ws_lo, ws_hi = weights(Es, alpha_str)
     dp_s = [D(0)] * 65
     for l in range(2, 65):
         best = D(0)
@@ -113,7 +201,7 @@ def halving_tree_C_prod_hi(
         dp_s[l] = best
     S64_hi = max(dp_s)
 
-    r0_hi = CC.exp(-CF.multiply(L_lo, m0))
+    r0_hi = exp_hi(CF.multiply(L_lo, m0).copy_negate())
     f0_hi = mgf_factor_hi(r0_hi, theta)
     assert f0_hi >= D(1)
 
@@ -144,12 +232,49 @@ def halving_tree_C_prod_hi(
     e8 = E_high_level_hi(8, L_lo)
     rho8 = CC.divide(e8, M8)
     q4 = CC.divide(D(4), L_lo)
-    assert CC.multiply(D(2), CC.power(q4, 64)) <= D("0.5"), f"tail ratio > 0.5 at L={L_lo}"
+    assert CC.multiply(D(2), pow_int(CC, q4, 64)) <= D("0.5"), f"tail ratio > 0.5 at L={L_lo}"
     assert CC.multiply(theta, rho8) <= D("0.05"), f"theta*rho8 > 0.05 at L={L_lo}"
-    tail_factor = CC.multiply(f7, CC.exp(CC.multiply(CC.multiply(D(2), theta), rho8)))
+    # theta^2 rho <= 1 implies (1-rho)/(1-theta rho) <= 1+theta rho.
+    # The remaining rho sum is at most 2 rho8 by the geometric ratio.
+    assert CC.multiply(CC.multiply(theta, theta), rho8) <= 1
+    tail_factor = CC.multiply(f7, exp_hi(CC.multiply(CC.multiply(D(2), theta), rho8)))
     return CC.multiply(C_low, tail_factor), S64_hi
 
 
+def ranked_cdf_lo(Es: list[Decimal], ws_lo: list[Decimal], path_hi: Decimal,
+                  rem: Decimal, r0: Decimal, I: int) -> tuple[Decimal, list[Decimal]] | None:
+    """Last rank and pointwise minimum over all ranks. Store prefix minima."""
+    p0 = CF.subtract(D(1), r0)
+    cur = [D(0)]
+    for _ in range(I):
+        cur.append(CF.add(CF.multiply(r0, cur[-1]), p0))
+    prefix = [cur, cur]
+    for n in range(2, len(Es)):
+        M = CF.divide(CF.multiply(rem, ws_lo[n]), path_hi)
+        r = CC.divide(Es[n], M)
+        if r >= 1:
+            return None
+        p = CF.subtract(D(1), r)
+        child = prefix[n // 2]
+        cur = [D(0)]
+        for t in range(I):
+            cur.append(CF.add(CF.multiply(r, cur[-1]), CF.multiply(p, child[t])))
+        prefix.append([x if x < y else y for x, y in zip(prefix[-1], cur)])
+    return cur[-1], prefix[-1]
+
+
+def after_delays_lo(cdf: list[Decimal], rhos_hi: list[Decimal]) -> list[Decimal]:
+    """Prepend one geometric phase per level, including potentially skipped ones."""
+    for r in rhos_hi:
+        assert 0 <= r < 1
+        p_lo = CF.subtract(D(1), r)
+        cur = [D(0)] * len(cdf)
+        for t in range(1, len(cdf)):
+            cur[t] = CF.add(CF.multiply(r, cur[t - 1]), CF.multiply(p_lo, cdf[t - 1]))
+        cdf = cur
+    return cdf
+
+
 def exact_geom_sum_tail_hi(rhos_hi: list[Decimal], I: int) -> Decimal:
     m = len(rhos_hi)
     if I < m:
@@ -173,13 +298,7 @@ def exact_geom_sum_tail_hi(rhos_hi: list[Decimal], I: int) -> Decimal:
 def make_finite_rhos_from_Es(Es: list[Decimal], L_lo: Decimal, alpha_pow: str = "0.50") -> list[Decimal] | None:
     best_rhos = None
     best_sum = D("999999")
-    if alpha_pow == "0.50":
-        ws_lo = [CF.sqrt(e) for e in Es]
-        ws_hi = [CC.sqrt(e) for e in Es]
-    else:
-        ap = D(alpha_pow)
-        ws_lo = [CF.exp(CF.multiply(ap, CF.ln(e))) if e > 0 else D(0) for e in Es]
-        ws_hi = [CC.exp(CC.multiply(ap, CC.ln(e))) if e > 0 else D(0) for e in Es]
+    ws_lo, ws_hi = weights(Es, alpha_pow)
     sw_hi = D(0)
     for w in ws_hi:
         sw_hi = CC.add(sw_hi, w)
@@ -187,15 +306,17 @@ def make_finite_rhos_from_Es(Es: list[Decimal], L_lo: Decimal, alpha_pow: str =
         m0 = D(m0_str)
         rem = CF.subtract(BUDGET, m0)
         if sw_hi <= 0:
-            rr = [CC.exp(-CF.multiply(L_lo, m0))] + [D(0)] * len(Es)
+            rr = [exp_hi(CF.multiply(L_lo, m0).copy_negate())] + [D(0)] * len(Es)
         else:
             Ms_lo = [CF.divide(CF.multiply(rem, w), sw_hi) for w in ws_lo]
-            rr = [CC.exp(-CF.multiply(L_lo, m0))] + [
+            rr = [exp_hi(CF.multiply(L_lo, m0).copy_negate())] + [
                 CC.divide(Es[k], Ms_lo[k]) if Ms_lo[k] > 0 else D(0) for k in range(len(Es))
             ]
         if max(rr) >= D("0.98"):
             continue
-        es = sum(CC.divide(D(1), CF.subtract(D(1), r)) for r in rr)
+        es = D(0)
+        for r in rr:
+            es = CC.add(es, CC.divide(D(1), CF.subtract(D(1), r)))
         if es < best_sum:
             best_sum = es
             best_rhos = rr
@@ -203,7 +324,6 @@ def make_finite_rhos_from_Es(Es: list[Decimal], L_lo: Decimal, alpha_pow: str =
 
 
 def certify_robust_sf_c6() -> dict:
-    t0 = time.monotonic()
     K = D("6")
     L_tail = D("4.8")
     theta = D("1.8")
@@ -212,7 +332,7 @@ def certify_robust_sf_c6() -> dict:
 
     # Case 0 (k = 1): 6 / ln(2) > 8
     exp0 = CF.divide(D("6"), LN2_HI)
-    assert exp0 > D(8)
+    assert exp0 > D(8) and CC.divide(K, LN2_LO) <= D("8.656170246")
 
     C_prod, S64_tail = halving_tree_C_prod_hi(L_tail, theta, m0_tail, D("0.02"), alpha_tail)
     log2_theta_lo = log2_lo(theta)
@@ -225,8 +345,12 @@ def certify_robust_sf_c6() -> dict:
     S0_num = CC.add(CC.add(D(2), CC.divide(K, L_tail)), CC.divide(log2_C_hi, log2_theta_lo))
     S0_den = CF.subtract(x_coeff_lo, D(1))
     S0_hi = CC.divide(S0_num, S0_den)
+    # I=floor(B/L) > B/L-1 strictly, so equality in the sufficient
+    # tests B/L >= levels+1+log_theta(C)+x/log2(theta) is safe.
     J0 = int(CC.to_integral_value(S0_hi))
-    print(f"ROBUST-SF c=6 TAIL (4.8, 1.8, m0=0.24, a=0.65): C_prod={str(C_prod)[:10]}, log2(C)={str(log2_C_hi)[:8]}, S64={str(S64_tail)[:8]}, x_slack={str(x_slack)[:8]}, J0={J0} (exact {str(S0_hi)[:8]})")
+    assert J0 >= 9 and S0_hi <= J0
+    print(f"ROBUST-SF c=6 TAIL C_prod <= {C_prod}, log2(C) <= {log2_C_hi}, "
+          f"S64 <= {S64_tail}, x_slack >= {x_slack}, J0={J0} (S0 <= {S0_hi})")
 
     tree_mgf_table = []
     for L_try_str in ["4.8", "5.0", "5.2", "5.5"]:
@@ -245,34 +369,58 @@ def certify_robust_sf_c6() -> dict:
         return D(0) if r1 <= 0 else CC.divide(r1, x_slack)
 
     def try_tree_mgf_on_box(B_lo: Decimal, eps_lo: Decimal, num_levels: int) -> Decimal:
-        best = D("999")
+        best = D("Infinity")
         for L_try, th, Cp in tree_mgf_table:
             I = int(CF.to_integral_value(CF.divide(B_lo, L_try)))
             if I <= num_levels + 1:
                 continue
             exp_m = I - num_levels - 1
-            pr_hi = CC.divide(Cp, CF.power(th, exp_m))
+            pr_hi = CC.divide(Cp, pow_int(CF, th, exp_m))
             rat = CC.divide(pr_hi, eps_lo)
             if rat < best:
                 best = rat
         return best
 
-    def cert_exact_k_tree(label: str, k_val: int, log2_l_min_lo: Decimal, num_levels: int) -> tuple[bool, Decimal, tuple]:
+    def next_box(a: Decimal, x_tail: Decimal) -> Decimal:
+        # Aim for wider intervals as the available round budget increases.
+        width = CN.add(D("0.05"), CN.multiply(D("0.09"), a))
+        return min(x_tail, CN.add(a, width))
+
+    def certify_endpoint(a: Decimal, x_tail: Decimal, rat: Decimal, eps_lo: Decimal) -> tuple[Decimal, Decimal]:
+        # Every candidate uses the same B_lo at the left endpoint, so its
+        # failure bound holds at ANY right endpoint. Recover a conservative
+        # probability bound from the trial ratio. Pick an endpoint with
+        # slack, then independently check the strict ratio on that box.
+        assert rat.is_finite() and rat >= 0
+        pr = CC.multiply(rat, eps_lo)
+        b = x_tail
+        if pr > 0:
+            cap = log2_lo(CF.divide(D(1), pr))
+            slack = min(D("0.01"), CF.divide(CF.subtract(cap, a), D(10)))
+            b = min(x_tail, CF.subtract(cap, slack))
+        if b <= a and x_tail > a:
+            raise ArithmeticError(f"No positive certified width at x={a}, pr<={pr}")
+        eps_end = exp_lo(CC.multiply(b, LN2_HI).copy_negate())
+        final = CC.divide(pr, eps_end)
+        assert a <= b <= x_tail and final < D(1)
+        return b, final
+
+    def cert_exact_k_tree(label: str, k_val: int, log2_l_min_lo: Decimal, num_levels: int) -> tuple[int, Decimal, tuple]:
         """
         Certifies k = k_val over ALL legal halving paths l_0 = k_val, l_{i+1} <= floor(l_i / 2)
         using the FULL Halving-Tree DP (both survival-CDF and MGF). Zero greedy assumption!
         """
         x_tail = mgf_x_tail(log2_l_min_lo, num_levels)
-        stack = [(D(0), x_tail)]
+        a = D(0)
         local_boxes = 0
         local_max_rat = D(0)
         local_worst = None
-        while stack:
-            a, b = stack.pop()
+        while True:
+            b = next_box(a, x_tail)
             B_lo = CF.multiply(K, CF.add(log2_l_min_lo, a))
-            eps_lo = CF.exp(-CC.multiply(b, LN2_HI))
+            eps_lo = exp_lo(CC.multiply(b, LN2_HI).copy_negate())
             passed = False
-            best_rat = D("999")
+            best_rat = D("Infinity")
             I_lo = num_levels
             I_hi = max(I_lo, int(CF.to_integral_value(CF.divide(B_lo, D("3.2")))))
             if k_val == 2:
@@ -295,9 +443,8 @@ def certify_robust_sf_c6() -> dict:
                         if I_try <= num_levels:
                             continue
                         th = D(th_str)
-                        Es_all = [D(0), D(0)] + [E_exact_hi(lc, L_try) for lc in range(2, k_val + 1)]
-                        ws_hi = [D(0), D(0)] + [CC.sqrt(Es_all[lc]) for lc in range(2, k_val + 1)]
-                        ws_lo = [D(0), D(0)] + [CF.sqrt(Es_all[lc]) for lc in range(2, k_val + 1)]
+                        Es_all = E_rows_hi(k_val, L_try)
+                        ws_lo, ws_hi = weights(Es_all, "0.50")
                         dp_s = [D(0)] * (k_val + 1)
                         for lc in range(2, k_val + 1):
                             dp_s[lc] = max(CC.add(dp_s[nxt], ws_hi[lc]) for nxt in range(0, lc // 2 + 1))
@@ -305,7 +452,7 @@ def certify_robust_sf_c6() -> dict:
                         for m0_str in ["0.20", "0.24", "0.28", "0.32"]:
                             m0 = D(m0_str)
                             rem = CF.subtract(BUDGET, m0)
-                            r0_hi = CC.exp(-CF.multiply(L_try, m0))
+                            r0_hi = exp_hi(CF.multiply(L_try, m0).copy_negate())
                             if CC.multiply(th, r0_hi) >= D("0.98"):
                                 continue
                             f0_hi = mgf_factor_hi(r0_hi, th)
@@ -323,11 +470,11 @@ def certify_robust_sf_c6() -> dict:
                                 dp_f[lc] = max(CC.multiply(dp_f[nxt], f_hi) for nxt in range(0, lc // 2 + 1))
                             if skip:
                                 continue
-                            pr_hi = CC.divide(dp_f[k_val], CF.power(th, I_try - num_levels))
+                            pr_hi = CC.divide(dp_f[k_val], pow_int(CF, th, I_try - num_levels))
                             rat = CC.divide(pr_hi, eps_lo)
                             if rat < best_rat:
                                 best_rat = rat
-                            if pr_hi < eps_lo:
+                            if rat < D(1):
                                 passed = True
                                 break
                         if passed:
@@ -340,15 +487,9 @@ def certify_robust_sf_c6() -> dict:
                     L_lo = CF.divide(B_lo, D(I))
                     if L_lo <= D("2.2"):
                         continue
-                    Es_all = [D(0), D(0)] + [E_exact_hi(lc, L_lo) for lc in range(2, k_val + 1)]
+                    Es_all = E_rows_hi(k_val, L_lo)
                     for ap in ("0.50", "0.58"):
-                        if ap == "0.50":
-                            ws_hi = [D(0), D(0)] + [CC.sqrt(Es_all[lc]) for lc in range(2, k_val + 1)]
-                            ws_lo = [D(0), D(0)] + [CF.sqrt(Es_all[lc]) for lc in range(2, k_val + 1)]
-                        else:
-                            ap_d = D(ap)
-                            ws_hi = [D(0), D(0)] + [CC.exp(CC.multiply(ap_d, CC.ln(Es_all[lc]))) for lc in range(2, k_val + 1)]
-                            ws_lo = [D(0), D(0)] + [CF.exp(CF.multiply(ap_d, CF.ln(Es_all[lc]))) for lc in range(2, k_val + 1)]
+                        ws_lo, ws_hi = weights(Es_all, ap)
                         dp_s = [D(0)] * (k_val + 1)
                         for lc in range(2, k_val + 1):
                             dp_s[lc] = max(CC.add(dp_s[nxt], ws_hi[lc]) for nxt in range(0, lc // 2 + 1))
@@ -356,81 +497,55 @@ def certify_robust_sf_c6() -> dict:
                         for m0_str in ["0.16", "0.20", "0.24", "0.28", "0.32", "0.36", "0.40", "0.48", "0.56", "0.64"]:
                             m0 = D(m0_str)
                             rem = CF.subtract(BUDGET, m0)
-                            r0_hi = CC.exp(-CF.multiply(L_lo, m0))
+                            r0_hi = exp_hi(CF.multiply(L_lo, m0).copy_negate())
                             if r0_hi >= D("0.98"):
                                 continue
-                            p0_lo = CF.subtract(D(1), r0_hi)
-                            # cdf0[t] = Pr[Geom(1-r0) <= t] rounded DOWN
-                            cdf0 = [D(0)] * (I + 1)
-                            for t in range(1, I + 1):
-                                cdf0[t] = CF.add(CF.multiply(r0_hi, cdf0[t - 1]), p0_lo)
-                            cdfs = [None] * (k_val + 1)
-                            cdfs[0] = cdf0
-                            cdfs[1] = cdf0
-                            skip = False
-                            for lc in range(2, k_val + 1):
-                                M_lo = CF.divide(CF.multiply(rem, ws_lo[lc]), Sk_hi)
-                                r = CC.divide(Es_all[lc], M_lo)
-                                p_lo = CF.subtract(D(1), r)
-                                if p_lo <= 0:
-                                    skip = True
-                                    break
-                                min_prev = [D(0)] * (I + 1)
-                                for t in range(I + 1):
-                                    mv = cdfs[0][t]
-                                    for nxt in range(1, lc // 2 + 1):
-                                        if cdfs[nxt][t] < mv:
-                                            mv = cdfs[nxt][t]
-                                    min_prev[t] = mv
-                                cur = [D(0)] * (I + 1)
-                                for t in range(1, I + 1):
-                                    cur[t] = CF.add(CF.multiply(r, cur[t - 1]), CF.multiply(p_lo, min_prev[t - 1]))
-                                cdfs[lc] = cur
-                            if skip:
+                            cdf = ranked_cdf_lo(Es_all, ws_lo, Sk_hi, rem, r0_hi, I)
+                            if cdf is None:
                                 continue
-                            pr_hi = CC.subtract(D(1), cdfs[k_val][I])
+                            pr_hi = CC.subtract(D(1), cdf[0])
                             rat = CC.divide(pr_hi, eps_lo)
                             if rat < best_rat:
                                 best_rat = rat
-                            if pr_hi < eps_lo:
+                            if rat < D(1):
                                 passed = True
                                 break
                         if passed:
                             break
                     if passed:
                         break
-            if passed:
-                local_boxes += 1
-                if best_rat > local_max_rat:
-                    local_max_rat = best_rat
-                    local_worst = (label, str(a)[:8], str(b)[:8], str(best_rat)[:10])
-            else:
-                if b - a < D("0.0002"):
-                    print(f"FAIL {label}: [{str(a)[:8]}, {str(b)[:8]}] best_rat={str(best_rat)[:10]}")
-                    return False, best_rat, (label, str(a)[:8], str(b)[:8], str(best_rat)[:10])
-                mid = (a + b) / D(2)
-                stack.append((mid, b))
-                stack.append((a, mid))
-        return True, local_max_rat, (local_boxes, local_worst)
-
-    def cert_dyadic_J(label: str, J: int, l_min: int, num_levels: int) -> tuple[bool, Decimal, tuple]:
+            b, best_rat = certify_endpoint(a, x_tail, best_rat, eps_lo)
+            local_boxes += 1
+            if best_rat > local_max_rat:
+                local_max_rat = best_rat
+                local_worst = (label, str(a), str(b), str(best_rat))
+            if b == x_tail:
+                break
+            a = b
+        return local_boxes, local_max_rat, local_worst
+
+    def cert_dyadic_J(label: str, J: int, l_min: int, num_levels: int) -> tuple[int, Decimal, tuple]:
         log2_l_min_lo = log2_lo(D(l_min))
         x_tail = mgf_x_tail(log2_l_min_lo, num_levels)
-        stack = [(D(0), x_tail)]
+        a = D(0)
         local_boxes = 0
         local_max_rat = D(0)
         local_worst = None
 
-        while stack:
-            a, b = stack.pop()
+        while True:
+            b = next_box(a, x_tail)
             B_lo = CF.multiply(K, CF.add(log2_l_min_lo, a))
-            eps_lo = CF.exp(-CC.multiply(b, LN2_HI))
+            eps_lo = exp_lo(CC.multiply(b, LN2_HI).copy_negate())
             rat = try_tree_mgf_on_box(B_lo, eps_lo, num_levels)
             if rat < D(1):
+                b, rat = certify_endpoint(a, x_tail, rat, eps_lo)
                 local_boxes += 1
                 if rat > local_max_rat:
                     local_max_rat = rat
-                    local_worst = (label, str(a)[:8], str(b)[:8], str(rat)[:10])
+                    local_worst = (label, str(a), str(b), str(rat))
+                if b == x_tail:
+                    break
+                a = b
                 continue
             I_lo = num_levels
             I_hi = max(I_lo, int(CF.to_integral_value(CF.divide(B_lo, D("4.1")))))
@@ -442,11 +557,11 @@ def certify_robust_sf_c6() -> dict:
                 L_lo = CF.divide(B_lo, D(I))
                 if L_lo <= D("4.1"):
                     continue
-                Es_hi = [
-                    (max(E_exact_hi(l, L_lo) for l in range(65, 129)) if j == 7 else
-                     (max(E_exact_hi(l, L_lo) for l in range(129, 257)) if j == 8 else E_high_level_hi(j, L_lo)))
-                    for j in range(7, J + 1)
-                ]
+                rows = E_rows_hi(128 if J == 7 else 256, L_lo)
+                Es_hi = [max(rows[65:129])]
+                if J >= 8:
+                    Es_hi.append(max(rows[129:257]))
+                Es_hi.extend(E_high_level_hi(j, L_lo) for j in range(9, J + 1))
                 m_hi = D("0.004")
                 for mh_cand in (D("0.001"), D("0.002"), D("0.004"), D("0.015"), D("0.04")):
                     rhos_try = [CC.divide(Es_hi[idx], CF.divide(mh_cand, D(2 ** (idx + 1)))) for idx in range(len(Es_hi))]
@@ -456,15 +571,9 @@ def certify_robust_sf_c6() -> dict:
                         break
                 else:
                     continue
-                Es_low = [D(0), D(0)] + [E_exact_hi(lc, L_lo) for lc in range(2, 65)]
+                Es_low = rows[:65]
                 for ap in ("0.50", "0.58"):
-                    if ap == "0.50":
-                        ws_hi = [D(0), D(0)] + [CC.sqrt(Es_low[lc]) for lc in range(2, 65)]
-                        ws_lo = [D(0), D(0)] + [CF.sqrt(Es_low[lc]) for lc in range(2, 65)]
-                    else:
-                        ap_d = D(ap)
-                        ws_hi = [D(0), D(0)] + [CC.exp(CC.multiply(ap_d, CC.ln(Es_low[lc]))) for lc in range(2, 65)]
-                        ws_lo = [D(0), D(0)] + [CF.exp(CF.multiply(ap_d, CF.ln(Es_low[lc]))) for lc in range(2, 65)]
+                    ws_lo, ws_hi = weights(Es_low, ap)
                     dp_s = [D(0)] * 65
                     for lc in range(2, 65):
                         best_s = D(0)
@@ -480,76 +589,36 @@ def certify_robust_sf_c6() -> dict:
                         rem = CF.subtract(CF.subtract(BUDGET, m0), m_hi)
                         if rem <= 0:
                             continue
-                        r0_hi = CC.exp(-CF.multiply(L_lo, m0))
+                        r0_hi = exp_hi(CF.multiply(L_lo, m0).copy_negate())
                         if r0_hi >= D("0.98"):
                             continue
-                        base_pmf = [D(0)] * (I + 1)
-                        base_pmf[0] = D(1)
-                        skip = False
-                        for r in [r0_hi] + rhos_hi:
-                            p_lo = CF.subtract(D(1), r)
-                            if p_lo <= 0:
-                                skip = True
-                                break
-                            new_pmf = [D(0)] * (I + 1)
-                            for t in range(1, I + 1):
-                                new_pmf[t] = CF.add(CF.multiply(r, new_pmf[t - 1]), CF.multiply(p_lo, base_pmf[t - 1]))
-                            base_pmf = new_pmf
-                        if skip:
-                            continue
-                        cdf0 = [D(0)] * (I + 1)
-                        acc = D(0)
-                        for t in range(I + 1):
-                            acc = CF.add(acc, base_pmf[t])
-                            cdf0[t] = acc
-                        cdfs = [None] * 65
-                        cdfs[0] = cdf0
-                        cdfs[1] = cdf0
-                        for lc in range(2, 65):
-                            M_lo = CF.divide(CF.multiply(rem, ws_lo[lc]), S64_hi)
-                            r = CC.divide(Es_low[lc], M_lo)
-                            p_lo = CF.subtract(D(1), r)
-                            if p_lo <= 0:
-                                skip = True
-                                break
-                            min_prev = [D(0)] * (I + 1)
-                            for t in range(I + 1):
-                                mv = cdfs[0][t]
-                                for nxt in range(1, lc // 2 + 1):
-                                    if cdfs[nxt][t] < mv:
-                                        mv = cdfs[nxt][t]
-                                min_prev[t] = mv
-                            cur = [D(0)] * (I + 1)
-                            for t in range(1, I + 1):
-                                cur[t] = CF.add(CF.multiply(r, cur[t - 1]), CF.multiply(p_lo, min_prev[t - 1]))
-                            cdfs[lc] = cur
-                        if skip:
+                        cdf = ranked_cdf_lo(Es_low, ws_lo, S64_hi, rem, r0_hi, I)
+                        if cdf is None:
                             continue
-                        worst_surv_lo = min(cdfs[s][I] for s in range(65))
+                        # At exit from the high ranks, a child may depend
+                        # on the time remaining. Minimize pointwise before
+                        # convolving with the delay from the higher ranks.
+                        worst_surv_lo = after_delays_lo(cdf[1], rhos_hi)[I]
                         pr_hi = CC.subtract(D(1), worst_surv_lo)
                         rat_try = CC.divide(pr_hi, eps_lo)
                         if rat_try < best_rat:
                             best_rat = rat_try
-                        if pr_hi < eps_lo:
+                        if rat_try < D(1):
                             passed = True
                             break
                     if passed:
                         break
                 if passed:
                     break
-            if passed:
-                local_boxes += 1
-                if best_rat > local_max_rat:
-                    local_max_rat = best_rat
-                    local_worst = (label, str(a)[:8], str(b)[:8], str(best_rat)[:10])
-            else:
-                if b - a < D("0.0002"):
-                    print(f"FAIL {label}: [{str(a)[:8]}, {str(b)[:8]}] best_rat={str(best_rat)[:10]}")
-                    return False, best_rat, (label, str(a)[:8], str(b)[:8], str(best_rat)[:10])
-                mid = (a + b) / D(2)
-                stack.append((mid, b))
-                stack.append((a, mid))
-        return True, local_max_rat, (local_boxes, local_worst)
+            b, best_rat = certify_endpoint(a, x_tail, best_rat, eps_lo)
+            local_boxes += 1
+            if best_rat > local_max_rat:
+                local_max_rat = best_rat
+                local_worst = (label, str(a), str(b), str(best_rat))
+            if b == x_tail:
+                break
+            a = b
+        return local_boxes, local_max_rat, local_worst
 
     total_boxes = 0
     global_max_rat = D(0)
@@ -558,15 +627,13 @@ def certify_robust_sf_c6() -> dict:
     # Case 1: FULL Halving-Tree DP for exact k = 2..69 (ALL legal paths!)
     for l in range(2, 70):
         nlev = l.bit_length()
-        ok, mr, info = cert_exact_k_tree(f"k={l}", l, log2_lo(D(l)), nlev)
-        if not ok:
-            return {"ok": False, "failed_at": info, "elapsed_s": round(time.monotonic() - t0, 2)}
-        total_boxes += info[0]
+        count, mr, worst = cert_exact_k_tree(f"k={l}", l, log2_lo(D(l)), nlev)
+        total_boxes += count
         if mr > global_max_rat:
             global_max_rat = mr
-            global_worst = info[1]
+            global_worst = worst
         if l in (2, 16, 32, 64):
-            print(f"  full-tree k={l}: OK (cum boxes={total_boxes}, max_rat={str(global_max_rat)[:10]})")
+            print(f"  full-tree k={l}: OK (cum boxes={total_boxes}, max_rat={str(global_max_rat)})")
 
     # Case 2: J = 7..J0-1 (exact level splits at J=7 and J=8)
     j_cases = [
@@ -576,46 +643,46 @@ def certify_robust_sf_c6() -> dict:
         ("J=8b", 8, 256, 9),
     ] + [(f"J={J}", J, (1 << (J - 1)) + 1, J + 1) for J in range(9, J0)]
     for label, J, l_min, nlev in j_cases:
-        ok, mr, info = cert_dyadic_J(label, J, l_min, nlev)
-        if not ok:
-            return {"ok": False, "failed_at": info, "elapsed_s": round(time.monotonic() - t0, 2)}
-        total_boxes += info[0]
+        count, mr, worst = cert_dyadic_J(label, J, l_min, nlev)
+        total_boxes += count
         if mr > global_max_rat:
             global_max_rat = mr
-            global_worst = info[1]
+            global_worst = worst
         if J in (7, 8, 10, 12, 16, 20, 24, J0 - 1):
-            print(f"  {label} (k >= {l_min}, nlev={nlev}): OK ({info[0]} boxes, max_rat={str(mr)[:10]})")
+            print(f"  {label} (k >= {l_min}, nlev={nlev}): OK ({count} boxes, max_rat={str(mr)})")
 
-    elapsed = round(time.monotonic() - t0, 2)
+    assert total_boxes > 0 and global_max_rat < 1
     res = {
         "ok": True,
         "theorem": "robust_sunflower_lemma_and_q_spread_threshold",
+        "scope": "numerical_halving_bounds",
+        "ln2_lo": str(LN2_LO),
+        "ln2_hi": str(LN2_HI),
         "c": 6,
         "c_ln_upper": "8.6562",
         "budget": "1.0",
         "float_free": True,
         "precision_digits": 60,
-        "method": "halving_tree_legal_path_dp_plus_exact_geom_sum_cdf",
+        "method": "adaptive_halving_cdf_and_mgf",
         "L_tail": str(L_tail),
         "theta_tail": str(theta),
         "m0_tail": str(m0_tail),
         "alpha_tail": alpha_tail,
-        "C_prod_hi": str(C_prod)[:12],
-        "S64_tail_hi": str(S64_tail)[:12],
-        "log2_C_prod_hi": str(log2_C_hi)[:10],
-        "x_slack_lo": str(x_slack)[:10],
+        "C_prod_hi": str(C_prod),
+        "S64_tail_hi": str(S64_tail),
+        "log2_C_prod_hi": str(log2_C_hi),
+        "x_slack_lo": str(x_slack),
         "J0": J0,
-        "S0_exact_hi": str(S0_hi)[:10],
+        "S0_exact_hi": str(S0_hi),
         "exact_k_range": [2, 69],
         "dyadic_J_range": [7, J0 - 1],
         "total_boxes": total_boxes,
-        "max_pr_over_eps": str(global_max_rat)[:10],
+        "max_pr_over_eps": str(global_max_rat),
         "worst_box": global_worst,
-        "elapsed_s": elapsed,
     }
     out_path = Path(__file__).with_name("cert_robust_sf_c6.json")
     out_path.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
-    print("\nCERTIFIED ROBUST-SF c=6:", json.dumps(res, indent=2))
+    print("\nCERTIFIED HALVING BOUNDS c=6:", json.dumps(res, indent=2))
     return res
 
 
diff --git a/RobustSunflowerV2.lean b/RobustSunflowerV2.lean
new file mode 100644
index 0000000000000000000000000000000000000000..984ca27b9396a976967cd61d11d3ad4ca33dfb8c
--- /dev/null
+++ b/RobustSunflowerV2.lean
@@ -0,0 +1,4009 @@
+/-
+Robust Sunflower Lemma and q-spread threshold, c = 9/2.
+Standalone Lean 4.37.1. Every section runs in the same environment.
+
+Entry points in RobustSunflowerC6.Bridge
+  spread_450, sunflower_450  Real bounds with strict cut order and distinct sets
+  legacy_tail, legacy_524    The earlier adaptive bound on actual families
+  family_tail                The stronger hit-weighted halving bound
+  spread_threshold           The rational statement with exact powers
+  real_threshold             The Dedekind-cut statement
+  robust_sunflower           The inverse-root corollary with two indexed members
+  robust_nonempty            The one-member convention
+
+The first nine sections retain the proofs in the original release and V1.
+-/
+
+/- Section 1. RobustSunflowerC6 -/
+set_option autoImplicit false
+
+namespace RobustSunflowerC6
+
+/-- Factorial. -/
+def fact : Nat -> Nat
+  | 0 => 1
+  | n + 1 => (n + 1) * fact n
+
+/-- Theorem 1: Exact q-spread cost >= 1 lower bound (sum form)!
+    If F is nonempty and q-spread, and U covers F so that
+      |F| <= sum_{u in U} |F_u|
+    where each |F_u| * den_u <= num_u * |F| (i.e. |F_u| <= q^{|u|} * |F|),
+    then scaling by common denominator D with D_u * den_u = D yields
+      |F| * D <= (sum_{u in U} num_u * D_u) * |F|,
+    hence D <= sum_{u in U} num_u * D_u (i.e. cost(F, q) >= 1.000, double 1/2!). -/
+theorem q_spread_cost_ge_one (cardF D sumW : Nat)
+    (hpos : 0 < cardF)
+    (hcover : cardF * D <= sumW * cardF) :
+    D <= sumW := by
+  have h1 : D * cardF <= sumW * cardF := by
+    rw [Nat.mul_comm D cardF]
+    exact hcover
+  exact Nat.le_of_mul_le_mul_right h1 hpos
+
+/-- Theorem 2: Exact budget split m_0 + rem + m_hi = 1 (in units of 1/1000). -/
+theorem budget_split_exact :
+    240 + 740 + 20 = 1000 := by
+  decide
+
+/-- Theorem 3: Infinite geometric-tail ratio condition for L_tail = 4.8 = 24/5,
+    starting at j = 8 (level j = 7 is bounded by exact max over [65..128]):
+    4 / L_tail = 5/6, and 2 * (5/6)^64 <= 1/2 (i.e. 4 * 5^64 <= 6^64). -/
+theorem geom_tail_ratio_ok :
+    4 * 5 ^ 64 <= 6 ^ 64 := by
+  decide
+
+/-- Theorem 4: Exact rational upper bound on exp(-4.8 * 0.24) = exp(-1152/1000):
+    9-term Taylor lower bound for exp(1152/1000) strictly exceeds 10000/3161,
+    hence rho_0 = exp(-4.8 * 0.24) < 3161/10000.
+    Truncated lower bounds (in units of 10^-6):
+      t0 = 1000000, t1 = 1152000, t2 = 663552, t3 = 254803, t4 = 73383,
+      t5 = 16907,   t6 = 3246,    t7 = 534,    t8 = 76,     t9 = 9.
+    Sum = 3164510, and 3161 * 3164510 = 10003016110 > 10^10. -/
+theorem rho_0_taylor_terms_lb :
+    663552 * (1000 ^ 2 * fact 2) <= 1000000 * 1152 ^ 2 /\
+    254803 * (1000 ^ 3 * fact 3) <= 1000000 * 1152 ^ 3 /\
+    73383 * (1000 ^ 4 * fact 4) <= 1000000 * 1152 ^ 4 /\
+    16907 * (1000 ^ 5 * fact 5) <= 1000000 * 1152 ^ 5 /\
+    3246 * (1000 ^ 6 * fact 6) <= 1000000 * 1152 ^ 6 /\
+    534 * (1000 ^ 7 * fact 7) <= 1000000 * 1152 ^ 7 /\
+    76 * (1000 ^ 8 * fact 8) <= 1000000 * 1152 ^ 8 /\
+    9 * (1000 ^ 9 * fact 9) <= 1000000 * 1152 ^ 9 := by
+  decide
+
+theorem rho_0_taylor_lt :
+    3161 * (1000000 + 1152000 + 663552 + 254803 + 73383 + 16907 + 3246 + 534 + 76 + 9)
+      > 10000 * 1000000 := by
+  decide
+
+/-- Theorem 5: Exact `x_slack > 0` without any logarithm!
+    6 / 4.8 = 5/4 > 1 / log2(1.8) iff log2(1.8) > 4/5 iff 18^5 > 2^4 * 10^5. -/
+theorem x_slack_positive_exact :
+    2 ^ 4 * 10 ^ 5 < 18 ^ 5 := by
+  decide
+
+/-- Theorem 6: Tight rational lower bound log2(1.8) > 11/13 = 0.846153...
+    (since 18^13 > 2^11 * 10^13). -/
+theorem log2_18_gt_11_13 :
+    2 ^ 11 * 10 ^ 13 < 18 ^ 13 := by
+  decide
+
+/-- Theorem 7: Exact rational x_slack using log2(1.8) > 11/13:
+    5/4 - 13/11 = (5*11 - 4*13) / (4*11) = 3 / 44 > 0. -/
+theorem x_slack_rational_exact :
+    5 * 11 - 4 * 13 = 3 /\ 4 * 11 = 44 := by
+  decide
+
+/-- Theorem 8: Certified C_prod <= 8.65 satisfies log2(8.65) < 13/4 = 3.25
+    (since 865^4 < 2^13 * 100^4). -/
+theorem C_prod_log2_lt_13_4 :
+    865 ^ 4 < 2 ^ 13 * 100 ^ 4 := by
+  decide
+
+/-- Theorem 9: Exact rational J_0 threshold for ALL J >= 29 (using purely
+    rational log2(1.8) > 11/13 and log2(C_prod) < 13/4):
+    We need: (5/4 - 1) * J >= 2 + 5/4 + (13/4) / (11/13)
+    i.e.     (1/4) * J >= 13/4 + 169/44 = (143 + 169) / 44 = 312 / 44
+    i.e.     11 * J >= 312.
+    At J = 29: 11 * 29 = 319 >= 312. -/
+theorem J0_tail_all_J_ge_29 :
+    ∀ J : Nat, J >= 29 ->
+      (13 * 11 + 169) <= 11 * J := by
+  intro J hJ
+  omega
+
+/-- Theorem 10: General Halving-Tree DP soundness (self-contained). -/
+def isLegalPath : Nat -> List Nat -> Prop
+  | _, [] => True
+  | cur, nxt :: rest => 0 < cur /\ nxt <= cur / 2 /\ isLegalPath nxt rest
+
+def pathProd (f : Nat -> Nat) : Nat -> List Nat -> Nat
+  | cur, [] => f cur
+  | cur, nxt :: rest => f cur * pathProd f nxt rest
+
+theorem halving_tree_dp_sound (f dp : Nat -> Nat)
+    (hstep : ∀ cur nxt, 0 < cur -> nxt <= cur / 2 -> dp nxt * f cur <= dp cur)
+    (hbase : ∀ cur, f cur <= dp cur) :
+    ∀ rest cur, isLegalPath cur rest -> pathProd f cur rest <= dp cur := by
+  intro rest
+  induction rest with
+  | nil =>
+    intro cur _
+    exact hbase cur
+  | cons nxt rest ih =>
+    intro cur hleg
+    rcases hleg with ⟨hcur_pos, hnext, hrest⟩
+    have htail : pathProd f nxt rest <= dp nxt := ih nxt hrest
+    calc pathProd f cur (nxt :: rest)
+        = f cur * pathProd f nxt rest := rfl
+      _ <= f cur * dp nxt := Nat.mul_le_mul_left _ htail
+      _ = dp nxt * f cur := Nat.mul_comm _ _
+      _ <= dp cur := hstep cur nxt hcur_pos hnext
+
+end RobustSunflowerC6
+
+/- Section 2. SpreadCover -/
+/-
+The finite cover step for rational spread parameters, using only Lean core.
+
+The outer lists are indexed families, so repeated edges are allowed. A set
+queried in the spread inequality is a list without repeated vertices. All
+containment tests ignore order. The numerator and denominator of q = a/b
+are natural numbers. The cover inequalities even hold outside 0 < a < b.
+-/
+
+set_option autoImplicit false
+
+namespace RobustSunflowerC6
+
+variable {α : Type} [DecidableEq α]
+
+/-- Number of members of F containing u. -/
+def degree (F : List (List α)) (u : List α) : Nat :=
+  (F.filter fun s => decide (u ⊆ s)).length
+
+/-- Number of members of the cover contained in s. -/
+def hits (U : List (List α)) (s : List α) : Nat :=
+  (U.filter fun u => decide (u ⊆ s)).length
+
+/-- Pointwise spread with denominators cleared. -/
+def QSpread (a b : Nat) (F : List (List α)) : Prop :=
+  ∀ u : List α, u.Nodup → degree F u * b ^ u.length ≤ a ^ u.length * F.length
+
+def Covers (U F : List (List α)) : Prop :=
+  ∀ s ∈ F, ∃ u ∈ U, u ⊆ s
+
+/-- Adding one edge increases the column sum by its number of hits. -/
+theorem incidence_cons (F U : List (List α)) (s : List α) :
+    (U.map (degree (s :: F))).sum = (U.map (degree F)).sum + hits U s := by
+  induction U with
+  | nil => rfl
+  | cons u U ih =>
+    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
+    unfold degree hits
+    rw [← List.countP_eq_length_filter, List.countP_cons,
+      ← List.countP_eq_length_filter (l := u :: U), List.countP_cons,
+      List.countP_eq_length_filter, List.countP_eq_length_filter]
+    rw [Nat.add_add_add_comm]
+    exact congrArg (Nat.add _) (Nat.add_comm _ _)
+
+/-- Double counting the matrix with entries [u ⊆ s]. -/
+theorem incidence_sum (F U : List (List α)) :
+    (U.map (degree F)).sum = (F.map (hits U)).sum := by
+  induction F with
+  | nil =>
+    induction U with
+    | nil => rfl
+    | cons u U ih =>
+      rw [List.map_cons, List.sum_cons, ih]
+      rfl
+  | cons s F ih =>
+    rw [incidence_cons, ih, List.map_cons, List.sum_cons, Nat.add_comm]
+
+/-- The lower estimate for the incidence count, including r-fold covers. -/
+theorem incidence_lower (F U : List (List α)) (r : Nat)
+    (hc : ∀ s ∈ F, r ≤ hits U s) :
+    r * F.length ≤ (U.map (degree F)).sum := by
+  rw [incidence_sum]
+  induction F with
+  | nil => exact Nat.le_refl 0
+  | cons s F ih =>
+    rw [List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons, Nat.add_comm]
+    exact Nat.add_le_add (hc s List.mem_cons_self)
+      (ih fun t ht => hc t (List.mem_cons_of_mem s ht))
+
+/-- The upper estimate at the common denominator b^d. The exponent d
+only needs to bound the sizes of the covering sets. -/
+theorem incidence_upper (a b d : Nat) (F U : List (List α))
+    (hs : QSpread a b F) (hu : ∀ u ∈ U, u.Nodup ∧ u.length ≤ d) :
+    (U.map (degree F)).sum * b ^ d ≤
+      (U.map fun u => a ^ u.length * b ^ (d - u.length)).sum * F.length := by
+  induction U with
+  | nil =>
+    rw [List.map_nil, List.map_nil, List.sum_nil, Nat.zero_mul, Nat.zero_mul]
+    exact Nat.le_refl 0
+  | cons u U ih =>
+    obtain ⟨hnd, hle⟩ := hu u List.mem_cons_self
+    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.add_mul]
+    refine Nat.add_le_add ?_ (ih fun v hv => hu v (List.mem_cons_of_mem u hv))
+    calc
+      degree F u * b ^ d
+          = degree F u * b ^ u.length * b ^ (d - u.length) := by
+              rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hle]
+      _ ≤ a ^ u.length * F.length * b ^ (d - u.length) :=
+          Nat.mul_le_mul_right _ (hs u hnd)
+      _ = a ^ u.length * b ^ (d - u.length) * F.length := Nat.mul_right_comm _ _ _
+
+/-- Every r-fold cover has total q-cost at least r. -/
+theorem q_spread_multicover_cost (a b d r : Nat) (F U : List (List α))
+    (hF : 0 < F.length) (hs : QSpread a b F)
+    (hc : ∀ s ∈ F, r ≤ hits U s) (hu : ∀ u ∈ U, u.Nodup ∧ u.length ≤ d) :
+    r * b ^ d ≤ (U.map fun u => a ^ u.length * b ^ (d - u.length)).sum := by
+  apply Nat.le_of_mul_le_mul_right _ hF
+  rw [Nat.mul_right_comm r]
+  exact Nat.le_trans (Nat.mul_le_mul_right _ (incidence_lower F U r hc))
+    (incidence_upper a b d F U hs hu)
+
+/-- Every cover has total q-cost at least one, from the per-set inequalities
+and the actual containment witnesses. -/
+theorem q_spread_cover_cost_ge_one (a b d : Nat) (F U : List (List α))
+    (hF : 0 < F.length) (hs : QSpread a b F)
+    (hc : Covers U F) (hu : ∀ u ∈ U, u.Nodup ∧ u.length ≤ d) :
+    b ^ d ≤ (U.map fun u => a ^ u.length * b ^ (d - u.length)).sum := by
+  have hhit : ∀ s ∈ F, 1 ≤ hits U s := by
+    intro s hs'
+    obtain ⟨u, hu', hus⟩ := hc s hs'
+    exact List.length_filter_pos_iff.mpr ⟨u, hu', decide_eq_true hus⟩
+  have h := q_spread_multicover_cost a b d 1 F U hF hs hhit hu
+  rw [Nat.one_mul] at h
+  exact h
+
+/-! ## Extracting a dense core with a spread link -/
+
+/-- Keep the edges through c and remove the core from each of them. -/
+def link (F : List (List α)) (c : List α) : List (List α) :=
+  (F.filter fun s => decide (c ⊆ s)).map fun s => s.filter fun x => decide (x ∉ c)
+
+theorem link_length (F : List (List α)) (c : List α) :
+    (link F c).length = degree F c := List.length_map _
+
+theorem degree_nil (F : List (List α)) : degree F [] = F.length := by
+  unfold degree
+  rw [List.filter_eq_self.mpr (fun s _ => decide_eq_true (List.nil_subset s))]
+
+/-- Incidences in the link lift to incidences in F for queries outside c. -/
+theorem degree_link (F : List (List α)) (c u : List α) (hd : ∀ x ∈ u, x ∉ c) :
+    degree (link F c) u = degree F (c ++ u) := by
+  unfold degree link
+  rw [List.filter_map, List.length_map, List.filter_filter]
+  congr 2
+  funext s
+  have hu : u ⊆ (s.filter fun x => decide (x ∉ c)) ↔ u ⊆ s := by
+    constructor
+    · exact fun h _ hx => (List.mem_filter.mp (h hx)).1
+    · exact fun h x hx => List.mem_filter.mpr ⟨h hx, decide_eq_true (hd x hx)⟩
+  simp only [Function.comp_apply, hu, List.append_subset, Bool.decide_and, Bool.and_comm]
+
+/-- The core and each residual edge are disjoint subsets of an original edge. -/
+theorem link_edge (F : List (List α)) (c t : List α) (ht : t ∈ link F c) :
+    (∀ x ∈ t, x ∉ c) ∧ ∃ s ∈ F, c ++ t ⊆ s ∧ t.Sublist s := by
+  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
+  obtain ⟨hsF, hcs⟩ := List.mem_filter.mp hs
+  refine ⟨fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2, s, hsF,
+    List.append_subset.mpr ⟨of_decide_eq_true hcs, ?_⟩, List.filter_sublist⟩
+  exact fun _ hx => (List.mem_filter.mp hx).1
+
+/-- A dense core is a set occurring in at least a q^|c| fraction of edges. -/
+def DenseCore (a b : Nat) (F : List (List α)) (c : List α) : Prop :=
+  c.Nodup ∧ a ^ c.length * F.length ≤ degree F c * b ^ c.length
+
+theorem DenseCore.degree_pos {a b : Nat} {F : List (List α)} {c : List α}
+    (hc : DenseCore a b F c) (ha : 0 < a) (hF : 0 < F.length) :
+    0 < degree F c :=
+  Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos ha) hF) hc.2)
+
+/-- Always allow the empty core. Else insist on strict density so that
+equality in the original size bound cannot leave only one edge. -/
+def CoreCandidate (a b : Nat) (F : List (List α)) (c : List α) : Prop :=
+  c.Nodup ∧ (c = [] ∨ a ^ c.length * F.length < degree F c * b ^ c.length)
+
+theorem CoreCandidate.dense {a b : Nat} {F : List (List α)} {c : List α}
+    (hc : CoreCandidate a b F c) : DenseCore a b F c := by
+  refine ⟨hc.1, ?_⟩
+  rcases hc.2 with h | h
+  · subst c
+    rw [degree_nil, List.length_nil, Nat.pow_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
+    exact Nat.le_refl _
+  · exact Nat.le_of_lt h
+
+/-- Strict density keeps at least two indexed edges, even at |F| = q^(-k). -/
+theorem CoreCandidate.nontrivial {a b k : Nat} {F : List (List α)} {c : List α}
+    (hc : CoreCandidate a b F c) (ha : 0 < a) (hab : a < b) (hle : c.length ≤ k)
+    (hk : 0 < k) (hsize : b ^ k ≤ a ^ k * F.length) :
+    1 < (link F c).length := by
+  rw [link_length]
+  rcases hc.2 with h | h
+  · subst c
+    rw [degree_nil]
+    apply Nat.lt_of_mul_lt_mul_left (a := a ^ k)
+    rw [Nat.mul_one]
+    exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left hab (Nat.ne_of_gt hk)) hsize
+  · have hl : b ^ c.length ≤ a ^ c.length * F.length := by
+      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := k - c.length) ha)
+      calc
+        b ^ c.length * a ^ (k - c.length)
+            ≤ b ^ c.length * b ^ (k - c.length) :=
+              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hab) _)
+        _ = b ^ k := by rw [← Nat.pow_add, Nat.add_sub_of_le hle]
+        _ ≤ a ^ k * F.length := hsize
+        _ = a ^ c.length * F.length * a ^ (k - c.length) := by
+            rw [Nat.mul_right_comm (a ^ c.length), ← Nat.pow_add, Nat.add_sub_of_le hle]
+    apply Nat.lt_of_mul_lt_mul_right (a := b ^ c.length)
+    rw [Nat.one_mul]
+    exact Nat.lt_of_le_of_lt hl h
+
+omit [DecidableEq α] in
+/-- A nonempty bounded set of lengths has a greatest member. -/
+private theorem max_length {P : List α → Prop} (h0 : P []) (k : Nat)
+    (hb : ∀ u, P u → u.length ≤ k) :
+    ∃ c, P c ∧ ∀ u, P u → u.length ≤ c.length := by
+  induction k with
+  | zero => exact ⟨[], h0, hb⟩
+  | succ k ih =>
+    by_cases h : ∃ u, P u ∧ u.length = k + 1
+    · obtain ⟨u, hu, heq⟩ := h
+      exact ⟨u, hu, fun v hv => heq.symm ▸ hb v hv⟩
+    · apply ih
+      intro u hu
+      exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (hb u hu) (fun he => h ⟨u, hu, he⟩))
+
+/-- If a query violates spread in the link, appending it gives a longer
+strictly dense core. This proves spread for a longest candidate. -/
+theorem spread_of_max_candidate {a b : Nat} {F : List (List α)} {c : List α}
+    (hb : 0 < b) (hc : CoreCandidate a b F c)
+    (hmax : ∀ u, CoreCandidate a b F u → u.length ≤ c.length) :
+    QSpread a b (link F c) := by
+  intro u hu
+  by_cases he : u = []
+  · subst u
+    rw [degree_nil, List.length_nil, Nat.pow_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
+    exact Nat.le_refl _
+  apply Nat.le_of_not_gt
+  intro hv
+  have hpos : 0 < degree (link F c) u :=
+    Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hv)
+  obtain ⟨t, ht, hut⟩ := List.length_filter_pos_iff.mp hpos
+  have hd : ∀ x ∈ u, x ∉ c :=
+    fun x hx => (link_edge F c t ht).1 x (of_decide_eq_true hut hx)
+  rw [degree_link F c u hd, link_length] at hv
+  have hnew : CoreCandidate a b F (c ++ u) := by
+    refine ⟨List.nodup_append.mpr ⟨hc.1, hu, fun x hx y hy eq => hd y hy (eq ▸ hx)⟩, Or.inr ?_⟩
+    rw [List.length_append, Nat.pow_add, Nat.pow_add]
+    calc
+      a ^ c.length * a ^ u.length * F.length
+          = a ^ u.length * (a ^ c.length * F.length) := by
+            rw [Nat.mul_comm (a ^ c.length), Nat.mul_assoc]
+      _ ≤ a ^ u.length * (degree F c * b ^ c.length) := Nat.mul_le_mul_left _ hc.dense.2
+      _ = a ^ u.length * degree F c * b ^ c.length := (Nat.mul_assoc _ _ _).symm
+      _ < degree F (c ++ u) * b ^ u.length * b ^ c.length :=
+          Nat.mul_lt_mul_of_pos_right hv (Nat.pow_pos hb)
+      _ = degree F (c ++ u) * (b ^ c.length * b ^ u.length) := by
+          rw [Nat.mul_assoc, Nat.mul_comm (b ^ u.length)]
+  have hle := hmax _ hnew
+  rw [List.length_append] at hle
+  exact Nat.not_le_of_gt (Nat.add_lt_add_left (List.length_pos_iff.mpr he) c.length) hle
+
+/-- A nonempty spread family with q < 1 has no common vertex. -/
+theorem QSpread.no_common {a b : Nat} {F : List (List α)}
+    (hs : QSpread a b F) (hab : a < b) (hF : 0 < F.length) (x : α) :
+    ¬ (∀ s ∈ F, x ∈ s) := by
+  intro h
+  have hdeg : degree F [x] = F.length := by
+    unfold degree
+    apply List.length_filter_eq_length_iff.mpr
+    intro s hs'
+    apply decide_eq_true
+    intro y hy
+    rw [List.mem_singleton.mp hy]
+    exact h s hs'
+  have hle := hs [x] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
+  rw [hdeg, List.length_singleton, Nat.pow_one, Nat.pow_one, Nat.mul_comm F.length] at hle
+  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right hab hF) hle
+
+/-- The core is exactly the intersection of the original edges containing it. -/
+theorem intersection_of_spread_link {a b : Nat} {F : List (List α)} {c : List α}
+    (hs : QSpread a b (link F c)) (hab : a < b) (hp : 0 < (link F c).length)
+    (x : α) : x ∈ c ↔ ∀ s ∈ F, c ⊆ s → x ∈ s := by
+  constructor
+  · exact fun hx _ _ hcs => hcs hx
+  · intro h
+    by_cases hx : x ∈ c
+    · exact hx
+    · exfalso
+      apply hs.no_common hab hp x
+      intro t ht
+      obtain ⟨s, hs', rfl⟩ := List.mem_map.mp ht
+      obtain ⟨hm, hc⟩ := List.mem_filter.mp hs'
+      exact List.mem_filter.mpr ⟨h s hm (of_decide_eq_true hc), decide_eq_true hx⟩
+
+/-- A nonempty k-bounded family has a dense core whose link is nonempty,
+(k - |c|)-bounded and q-spread. Every cover of this link costs at least one.
+For k > 0 and |F| ≥ q^(-k), at least two indexed edges survive. -/
+theorem exists_spread_link (a b k : Nat) (F : List (List α))
+    (ha : 0 < a) (hab : a < b) (hF : 0 < F.length)
+    (hk : ∀ s ∈ F, s.Nodup ∧ s.length ≤ k) :
+    ∃ c, DenseCore a b F c ∧ c.length ≤ k ∧
+      (∀ x : α, x ∈ c ↔ ∀ s ∈ F, c ⊆ s → x ∈ s) ∧
+      0 < (link F c).length ∧
+      (0 < k → b ^ k ≤ a ^ k * F.length → 1 < (link F c).length) ∧
+      (∀ t ∈ link F c, t.Nodup ∧ t.length ≤ k - c.length) ∧
+      QSpread a b (link F c) ∧
+      ∀ (U : List (List α)) (d : Nat), Covers U (link F c) →
+        (∀ u ∈ U, u.Nodup ∧ u.length ≤ d) →
+        b ^ d ≤ (U.map fun u => a ^ u.length * b ^ (d - u.length)).sum := by
+  have h0 : CoreCandidate a b F [] := ⟨List.nodup_nil, Or.inl rfl⟩
+  have hb : ∀ u, CoreCandidate a b F u → u.length ≤ k := by
+    intro u hu
+    obtain ⟨s, hs, hus⟩ := List.length_filter_pos_iff.mp (hu.dense.degree_pos ha hF)
+    exact Nat.le_trans (hu.1.length_le_of_subset (of_decide_eq_true hus)) (hk s hs).2
+  obtain ⟨c, hc, hmax⟩ := max_length h0 k hb
+  have hs := spread_of_max_candidate (Nat.lt_trans ha hab) hc hmax
+  have hp : 0 < (link F c).length := by
+    rw [link_length]
+    exact hc.dense.degree_pos ha hF
+  refine ⟨c, hc.dense, hb c hc, intersection_of_spread_link hs hab hp, hp,
+    hc.nontrivial ha hab (hb c hc), ?_, hs,
+    fun U d => q_spread_cover_cost_ge_one a b d _ U hp hs⟩
+  intro t ht
+  obtain ⟨hd, s, hmem, hsub, hts⟩ := link_edge F c t ht
+  have htnd := hts.nodup (hk s hmem).1
+  have hnd : (c ++ t).Nodup :=
+    List.nodup_append.mpr ⟨hc.1, htnd, fun x hx y hy eq => hd y hy (eq ▸ hx)⟩
+  have hle := Nat.le_trans (hnd.length_le_of_subset hsub) (hk s hmem).2
+  rw [List.length_append, Nat.add_comm] at hle
+  exact ⟨htnd, Nat.le_sub_of_add_le hle⟩
+
+end RobustSunflowerC6
+
+/- Section 3. AdaptiveCDF -/
+/-
+Adaptive lower bound for the completion CDF in certify_robust_sf_c6.py.
+All arithmetic is exact. The DP uses scale d^t and the process uses D^t.
+-/
+set_option autoImplicit false
+
+namespace RobustSunflowerC6.Adaptive
+
+/-- Minimum over the complete interval [0,n], including both endpoints. -/
+def least (v : Nat → Nat) : Nat → Nat
+  | 0 => v 0
+  | n + 1 => min (least v n) (v (n + 1))
+
+theorem least_le {v : Nat → Nat} {i n : Nat} (h : i ≤ n) : least v n ≤ v i := by
+  induction n with
+  | zero =>
+    rw [Nat.eq_zero_of_le_zero h, least]
+    exact Nat.le_refl _
+  | succ n ih =>
+    rw [least]
+    rcases Nat.lt_or_eq_of_le h with hi | hi
+    · exact Nat.le_trans (Nat.min_le_left _ _) (ih (Nat.le_of_lt_succ hi))
+    · rw [hi]
+      exact Nat.min_le_right _ _
+
+theorem le_least {v : Nat → Nat} {a n : Nat} (h : ∀ i, i ≤ n → a ≤ v i) :
+    a ≤ least v n := by
+  induction n with
+  | zero => exact h 0 (Nat.le_refl _)
+  | succ n ih =>
+    exact Nat.le_min_of_le_of_le (ih fun i hi => h i (Nat.le_succ_of_le hi))
+      (h _ (Nat.le_refl _))
+
+/-- Levels 0 and 1 use the same final geometric phase. -/
+def retry (r : Nat → Nat) (l : Nat) : Nat := if l ≤ 1 then r 0 else r l
+
+/-- Lower bound after a successful step. The last phase finishes immediately. -/
+def advance (d t : Nat) (v : Nat → Nat) (l : Nat) : Nat :=
+  if l ≤ 1 then d ^ t else least v (l / 2)
+
+/-- Numerator of the worst completion probability by time t. -/
+def cdf (d : Nat) (r : Nat → Nat) : Nat → Nat → Nat
+  | 0 => fun _ => 0
+  | t + 1 => fun l =>
+    retry r l * cdf d r t l + (d - retry r l) * advance d t (cdf d r t) l
+
+theorem cdf_step (d : Nat) (r : Nat → Nat) (t l : Nat) :
+    cdf d r (t + 1) l = retry r l * cdf d r t l +
+      (d - retry r l) * advance d t (cdf d r t) l := rfl
+
+variable {d D : Nat} {r : Nat → Nat}
+
+private theorem retry_le (hr : ∀ l, r l ≤ d) (l : Nat) : retry r l ≤ d := by
+  unfold retry
+  split <;> exact hr _
+
+/-- Both final levels have CDF 1 - (r(0)/d)^t. -/
+theorem cdf_terminal (hr : r 0 ≤ d) (t : Nat) {l : Nat} (hl : l ≤ 1) :
+    cdf d r t l + r 0 ^ t = d ^ t := by
+  induction t with
+  | zero => rfl
+  | succ t ih =>
+    rw [cdf_step, retry, ite_eq_left hl, advance, ite_eq_left hl, Nat.pow_succ', Nat.pow_succ',
+        Nat.add_right_comm, ← Nat.mul_add, ih, ← Nat.add_mul, Nat.add_sub_of_le hr]
+
+private theorem step_bounds {t l : Nat} (hr : ∀ i, r i ≤ d)
+    (h : cdf d r t l ≤ advance d t (cdf d r t) l) :
+    d * cdf d r t l ≤ cdf d r (t + 1) l ∧
+    cdf d r (t + 1) l ≤ d * advance d t (cdf d r t) l := by
+  rw [cdf_step]
+  have eq (x : Nat) : retry r l * x + (d - retry r l) * x = d * x := by
+    rw [← Nat.add_mul, Nat.add_sub_of_le (retry_le hr l)]
+  exact ⟨Nat.le_trans (Nat.le_of_eq (eq _).symm) (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _),
+    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) (Nat.le_of_eq (eq _))⟩
+
+/-- Progress dominates retry even when the minimizing child changes with the horizon. -/
+theorem cdf_bounds (hr : ∀ i, r i ≤ d) (t : Nat) :
+    ∀ l, cdf d r t l ≤ advance d t (cdf d r t) l ∧
+      advance d t (cdf d r t) l ≤ d ^ t := by
+  induction t with
+  | zero =>
+    intro l
+    refine ⟨Nat.zero_le _, ?_⟩
+    unfold advance
+    split
+    · exact Nat.le_refl _
+    · exact Nat.le_trans (least_le (Nat.zero_le _)) (Nat.zero_le _)
+  | succ t ih =>
+    have step (i : Nat) := step_bounds hr (ih i).1
+    intro l
+    unfold advance
+    split
+    · rw [Nat.pow_succ']
+      exact ⟨Nat.le_trans (step l).2 (Nat.mul_le_mul_left _ (ih l).2), Nat.le_refl _⟩
+    · rename_i hl
+      constructor
+      · apply Nat.le_trans (step l).2
+        rw [advance, ite_eq_right hl]
+        exact le_least fun i hi =>
+          Nat.le_trans (Nat.mul_le_mul_left _ (least_le hi)) (step i).1
+      · rw [Nat.pow_succ']
+        exact Nat.le_trans (least_le (Nat.zero_le _))
+          (Nat.le_trans (step 0).2 (Nat.mul_le_mul_left _ (ih 0).2))
+
+theorem cdf_mono_time (hr : ∀ i, r i ≤ d) (t l : Nat) :
+    d * cdf d r t l ≤ cdf d r (t + 1) l :=
+  (step_bounds hr (cdf_bounds hr t l).1).1
+
+/-- Each state has D equiprobable outcomes, counted with multiplicity.
+    A retry can change the state but preserves its level. Progress can finish
+    (none), or choose any legal child. States may record the entire history. -/
+structure Process (σ : Type) (D d : Nat) (r : Nat → Nat) where
+  level : σ → Nat
+  stay : σ → List σ
+  go : σ → List (Option σ)
+  size : ∀ x, (stay x).length + (go x).length = D
+  mass : ∀ x, d * (stay x).length ≤ D * retry r (level x)
+  same : ∀ x y, y ∈ stay x → level y = level x
+  half : ∀ x y, some y ∈ go x → 1 < level x ∧ level y ≤ level x / 2
+
+variable {σ : Type}
+
+def score (D t : Nat) (w : σ → Nat) : Option σ → Nat
+  | none => D ^ t
+  | some y => w y
+
+/-- Number of D-ary outcome strings leading to completion by time t. -/
+def wins (p : Process σ D d r) : Nat → σ → Nat
+  | 0 => fun _ => 0
+  | t + 1 => fun x =>
+    ((p.stay x).map (wins p t)).sum + ((p.go x).map (score D t (wins p t))).sum
+
+private theorem sum_upper {α : Type} {f : α → Nat} {a : Nat} {xs : List α}
+    (h : ∀ y, f y ≤ a) : (xs.map f).sum ≤ xs.length * a := by
+  induction xs with
+  | nil => exact Nat.zero_le _
+  | cons x xs ih =>
+    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, List.map_cons, List.sum_cons]
+    exact Nat.add_le_add (h x) ih
+
+/-- The complement D^t - wins is an exact count. -/
+theorem wins_le (p : Process σ D d r) (t : Nat) : ∀ x, wins p t x ≤ D ^ t := by
+  induction t with
+  | zero => intro x; exact Nat.zero_le _
+  | succ t ih =>
+    intro x
+    have hg : ∀ y, score D t (wins p t) y ≤ D ^ t := by
+      intro y
+      cases y with
+      | none => exact Nat.le_refl _
+      | some y => exact ih y
+    apply Nat.le_trans (Nat.add_le_add
+      (sum_upper (xs := p.stay x) ih) (sum_upper (xs := p.go x) hg))
+    rw [← Nat.add_mul, p.size, Nat.pow_succ']
+    exact Nat.le_refl _
+
+private theorem sum_lower {α : Type} {f : α → Nat} {w a : Nat} {xs : List α}
+    (h : ∀ y ∈ xs, a ≤ w * f y) : xs.length * a ≤ w * (xs.map f).sum := by
+  induction xs with
+  | nil =>
+    rw [List.length_nil, Nat.zero_mul]
+    exact Nat.zero_le _
+  | cons x xs ih =>
+    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, List.map_cons, List.sum_cons, Nat.mul_add]
+    exact Nat.add_le_add (h x List.mem_cons_self)
+      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
+
+private theorem mix {b a x y : Nat} (hb : b ≤ d) (ha : a ≤ D)
+    (hm : d * a ≤ D * b) (hxy : x ≤ y) :
+    D * (b * x + (d - b) * y) ≤ d * (a * x + (D - a) * y) := by
+  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hxy
+  have eq {m n : Nat} (h : m ≤ n) :
+      m * x + (n - m) * (x + z) = n * x + (n - m) * z := by
+    rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le h]
+  rw [eq hb, eq ha, Nat.mul_add, Nat.mul_add d, Nat.mul_left_comm D d x]
+  apply Nat.add_le_add_left
+  rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_sub, Nat.mul_sub, Nat.mul_comm D d]
+  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hm _)
+
+/-- Soundness against arbitrary adaptive retry rates and child distributions.
+    For positive d,D this says cdf(t,l)/d^t ≤ wins(t,x)/D^t at l = level(x). -/
+theorem cdf_sound (hr : ∀ i, r i ≤ d) (p : Process σ D d r) (t : Nat) :
+    ∀ x, D ^ t * cdf d r t (p.level x) ≤ d ^ t * wins p t x := by
+  induction t with
+  | zero => intro x; exact Nat.le_refl _
+  | succ t ih =>
+    intro x
+    let l := p.level x
+    let v := cdf d r t
+    have stay_lb : (p.stay x).length * (D ^ t * v l) ≤
+        d ^ t * ((p.stay x).map (wins p t)).sum := by
+      apply sum_lower
+      intro y hy
+      have h := ih y
+      rw [p.same x y hy] at h
+      exact h
+    have go_lb : (p.go x).length * (D ^ t * advance d t v l) ≤
+        d ^ t * ((p.go x).map (score D t (wins p t))).sum := by
+      apply sum_lower
+      intro y hy
+      cases y with
+      | none =>
+        rw [score, Nat.mul_comm (d ^ t)]
+        exact Nat.mul_le_mul_left _ (cdf_bounds hr t l).2
+      | some y =>
+        obtain ⟨hl, hi⟩ := p.half x y hy
+        rw [advance, ite_eq_right (Nat.not_le_of_lt hl)]
+        exact Nat.le_trans (Nat.mul_le_mul_left _ (least_le hi)) (ih y)
+    have sz := p.size x
+    have ha : (p.stay x).length ≤ D := Nat.le.intro sz
+    have hm := mix (retry_le hr l) ha (p.mass x) (cdf_bounds hr t l).1
+    have sub : D - (p.stay x).length = (p.go x).length := Nat.sub_eq_of_eq_add' sz.symm
+    rw [sub] at hm
+    rw [Nat.pow_succ D, Nat.mul_assoc, cdf_step]
+    apply Nat.le_trans (Nat.mul_le_mul_left _ hm)
+    rw [Nat.mul_left_comm (D ^ t) d, Nat.mul_add (D ^ t),
+        Nat.mul_left_comm (D ^ t) (p.stay x).length,
+        Nat.mul_left_comm (D ^ t) (p.go x).length, Nat.pow_succ' (m := d),
+        Nat.mul_assoc d (d ^ t), wins]
+    change _ ≤ d * (d ^ t * (_ + _))
+    rw [Nat.mul_add (d ^ t)]
+    exact Nat.mul_le_mul_left _ (Nat.add_le_add stay_lb go_lb)
+
+theorem least_attained (v : Nat → Nat) (n : Nat) :
+    ∃ i, i ≤ n ∧ least v n = v i := by
+  induction n with
+  | zero => exact ⟨0, Nat.le_refl _, rfl⟩
+  | succ n ih =>
+    rw [least]
+    rcases Nat.le_total (least v n) (v (n+1)) with h | h
+    · obtain ⟨i, hi, hv⟩ := ih
+      exact ⟨i, Nat.le_succ_of_le hi, (Nat.min_eq_left h).trans hv⟩
+    · exact ⟨n + 1, Nat.le_refl _, Nat.min_eq_right h⟩
+
+/-- The complement has the same two weights, without truncated subtraction loss. -/
+theorem cdf_complement (hr : ∀ i, r i ≤ d) (t l : Nat) :
+    d ^ (t + 1) - cdf d r (t + 1) l =
+      retry r l * (d ^ t - cdf d r t l) +
+      (d - retry r l) * (d ^ t - advance d t (cdf d r t) l) := by
+  obtain ⟨h, h'⟩ := cdf_bounds hr t l
+  apply Nat.sub_eq_of_eq_add
+  rw [cdf_step, Nat.add_add_add_comm, ← Nat.mul_add, ← Nat.mul_add,
+      Nat.sub_add_cancel (Nat.le_trans h h'), Nat.sub_add_cancel h',
+      ← Nat.add_mul, Nat.add_sub_of_le (retry_le hr l), Nat.pow_succ']
+
+/-- A local potential inequality for every legal transition implies a global
+    2^(-t) bound on the complement of the adaptive CDF. -/
+theorem cdf_tail (hr : ∀ i, r i ≤ d) (P : Nat → Nat) (s : Nat)
+    (hp : ∀ n, s ≤ P n) (h0 : 2 * r 0 ≤ d)
+    (hstep : ∀ n, 2 ≤ n → ∀ m, m ≤ n / 2 →
+      2 * (r n * P n + (d - r n) * P m) ≤ d * P n) (t : Nat) :
+    ∀ l, 2 ^ t * s * (d ^ t - cdf d r t l) ≤ P l * d ^ t := by
+  induction t with
+  | zero =>
+    intro l
+    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_zero, Nat.mul_one, show cdf d r 0 l = 0 from rfl,
+        Nat.sub_zero, Nat.mul_one]
+    exact hp l
+  | succ t ih =>
+    intro l
+    have child : ∃ q, 2 ^ t * s * (d ^ t - advance d t (cdf d r t) l) ≤ q * d ^ t ∧
+        2 * (retry r l * P l + (d - retry r l) * q) ≤ d * P l := by
+      unfold retry advance
+      split
+      · refine ⟨0, ?_, ?_⟩
+        · rw [Nat.sub_self, Nat.mul_zero]
+          exact Nat.zero_le _
+        · rw [Nat.mul_zero, Nat.add_zero, ← Nat.mul_assoc]
+          exact Nat.mul_le_mul_right _ h0
+      · rename_i hl
+        obtain ⟨m, hm, hmin⟩ := least_attained (cdf d r t) (l / 2)
+        rw [hmin]
+        exact ⟨P m, ih m, hstep l (Nat.lt_of_not_ge hl) m hm⟩
+    obtain ⟨q, hq, hpot⟩ := child
+    rw [cdf_complement hr, Nat.pow_succ' (m := 2), Nat.mul_assoc 2 (2 ^ t) s, Nat.mul_assoc 2,
+        Nat.mul_add (2 ^ t * s), Nat.mul_left_comm (2 ^ t * s) (retry r l),
+        Nat.mul_left_comm (2 ^ t * s) (d - retry r l)]
+    apply Nat.le_trans (Nat.mul_le_mul_left 2
+      (Nat.add_le_add (Nat.mul_le_mul_left _ (ih l)) (Nat.mul_le_mul_left _ hq)))
+    rw [← Nat.mul_assoc (retry r l), ← Nat.mul_assoc (d - retry r l),
+        ← Nat.add_mul, ← Nat.mul_assoc, Nat.pow_succ', Nat.mul_left_comm (P l) d,
+        ← Nat.mul_assoc d]
+    exact Nat.mul_le_mul_right _ hpot
+
+/-- For positive D and s the adaptive process fails by time t with
+    probability at most P(level x)/(s * 2^t). -/
+theorem wins_tail (hd : 0 < d) (hr : ∀ i, r i ≤ d) (p : Process σ D d r)
+    (P : Nat → Nat) (s : Nat) (hp : ∀ n, s ≤ P n) (h0 : 2 * r 0 ≤ d)
+    (hstep : ∀ n, 2 ≤ n → ∀ m, m ≤ n / 2 →
+      2 * (r n * P n + (d - r n) * P m) ≤ d * P n)
+    (t : Nat) (x : σ) :
+    2 ^ t * s * (D ^ t - wins p t x) ≤ P (p.level x) * D ^ t := by
+  have hc : d ^ t * (D ^ t - wins p t x) ≤ D ^ t * (d ^ t - cdf d r t (p.level x)) := by
+    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm (d ^ t) (D ^ t)]
+    exact Nat.sub_le_sub_left (cdf_sound hr p t x) _
+  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hd (n := t))
+  rw [Nat.mul_assoc, Nat.mul_comm _ (d ^ t)]
+  apply Nat.le_trans (Nat.mul_le_mul_left _ hc)
+  rw [Nat.mul_left_comm, Nat.mul_right_comm (P (p.level x)), Nat.mul_comm _ (D ^ t)]
+  exact Nat.mul_le_mul_left _ (cdf_tail hr P s hp h0 hstep t (p.level x))
+
+end RobustSunflowerC6.Adaptive
+
+/- Section 4. BinomialTail -/
+/-
+  Binomial loss at L = 24/5, in units of 24^(-n).
+  All calculations are over natural numbers, including the two parity bases.
+-/
+
+set_option autoImplicit false
+
+namespace RobustSunflowerC6.Tail
+
+def factorial : Nat → Nat
+  | 0 => 1
+  | n + 1 => (n + 1) * factorial n
+
+def choose (n t : Nat) : Nat := factorial n / (factorial t * factorial (n - t))
+
+def loss (n : Nat) : Nat :=
+  ((List.range (n + 1)).map fun t =>
+    if n / 2 < t then choose n t * 5^t * 24^(n-t) else 0).sum
+
+private theorem factorial_pos (n : Nat) : 0 < factorial n := by
+  induction n with
+  | zero => decide
+  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih
+
+private theorem choose_zero (n : Nat) : choose n 0 = 1 := by
+  simp only [choose, factorial, Nat.sub_zero, Nat.one_mul, Nat.div_self (factorial_pos n)]
+
+private theorem choose_self (n : Nat) : choose n n = 1 := by
+  simp only [choose, Nat.sub_self, factorial, Nat.mul_one, Nat.div_self (factorial_pos n)]
+
+private theorem split_row (n t : Nat) (h : t < n)
+    (h₀ : factorial n = choose n t * (factorial t * factorial (n - t)))
+    (h₁ : factorial n = choose n (t+1) * (factorial (t+1) * factorial (n - (t+1)))) :
+    factorial (n+1) =
+      (choose n t + choose n (t+1)) * (factorial (t+1) * factorial (n+1 - (t+1))) := by
+  have hs : factorial (n-t) = (n-t) * factorial (n-(t+1)) := by
+    conv => lhs; rw [show n-t = n-(t+1)+1 by omega, factorial]
+    rw [show n-(t+1)+1 = n-t by omega]
+  calc
+    factorial (n+1) = (t+1) * factorial n + (n-t) * factorial n := by
+      rw [← Nat.add_mul, show t+1+(n-t) = n+1 by omega, factorial]
+    _ = _ := by
+      rw [Nat.add_mul (choose n t), Nat.succ_sub_succ_eq_sub]
+      congr 1
+      · rw [h₀, factorial]
+        ac_rfl
+      · rw [h₁, hs]
+        ac_rfl
+
+/-- The quotient defining each in-range binomial coefficient is exact. -/
+theorem choose_spec (n t : Nat) (h : t ≤ n) :
+    factorial n = choose n t * (factorial t * factorial (n - t)) := by
+  induction n generalizing t with
+  | zero =>
+    have : t = 0 := by omega
+    subst t
+    decide
+  | succ n ih =>
+    cases t with
+    | zero => simp only [choose_zero, factorial, Nat.sub_zero, Nat.one_mul]
+    | succ t =>
+      by_cases he : t = n
+      · subst t
+        simp only [choose_self, Nat.sub_self, factorial, Nat.mul_one, Nat.one_mul]
+      have ht : t < n := by omega
+      have hs := split_row n t ht (ih t (Nat.le_of_lt ht)) (ih (t+1) ht)
+      have hp := Nat.mul_pos (factorial_pos (t+1)) (factorial_pos (n+1-(t+1)))
+      have hc : choose (n+1) (t+1) = choose n t + choose n (t+1) :=
+        Nat.div_eq_of_eq_mul_left hp hs
+      rw [hc]
+      exact hs
+
+private theorem pascal (n t : Nat) (h : t < n) :
+    choose (n+1) (t+1) = choose n t + choose n (t+1) :=
+  Nat.div_eq_of_eq_mul_left
+    (Nat.mul_pos (factorial_pos _) (factorial_pos _))
+    (split_row n t h (choose_spec n t (Nat.le_of_lt h)) (choose_spec n (t+1) h))
+
+private theorem map_sum_add (xs : List Nat) (f g : Nat → Nat) :
+    (xs.map fun t => f t + g t).sum = (xs.map f).sum + (xs.map g).sum := by
+  induction xs with
+  | nil => rfl
+  | cons x xs ih =>
+    simp only [List.map_cons, List.sum_cons, ih]
+    ac_rfl
+
+theorem choose_sum (n : Nat) : ((List.range (n + 1)).map (choose n)).sum = 2^n := by
+  induction n with
+  | zero => decide
+  | succ n ih =>
+    have hlast := ih
+    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
+      List.sum_singleton, choose_self] at hlast
+    have hfirst := ih
+    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, choose_zero, List.map_map] at hfirst
+    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, choose_zero,
+      List.map_map, List.range_succ, List.map_append, List.sum_append,
+      List.map_singleton, List.sum_singleton, Function.comp_apply, choose_self]
+    have hm :
+        (List.range n).map (choose (n + 1) ∘ Nat.succ) =
+        (List.range n).map (fun t => choose n t + (choose n ∘ Nat.succ) t) :=
+      List.map_congr_left fun t ht => pascal n t (List.mem_range.mp ht)
+    rw [hm, map_sum_add, Nat.pow_succ]
+    omega
+
+private theorem map_sum_bound (xs : List Nat) (f g : Nat → Nat) (c : Nat)
+    (h : ∀ t ∈ xs, f t ≤ g t * c) :
+    (xs.map f).sum ≤ (xs.map g).sum * c := by
+  induction xs with
+  | nil => simp
+  | cons t ts ih =>
+    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
+    exact Nat.add_le_add (h t (List.mem_cons_self)) (ih fun u hu => h u (List.mem_cons_of_mem _ hu))
+
+/-- The weights decrease above the strict half-degree cutoff. -/
+private theorem weight_bound (s t n : Nat) (hs : s ≤ t) (ht : t ≤ n) :
+    5^t * 24^(n-t) ≤ 5^s * 24^(n-s) := by
+  calc
+    5^t * 24^(n-t) = 5^s * 5^(t-s) * 24^(n-t) := by
+      rw [← Nat.pow_add, Nat.add_sub_of_le hs]
+    _ ≤ 5^s * 24^(t-s) * 24^(n-t) :=
+      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
+    _ = _ := by
+      rw [Nat.mul_assoc, ← Nat.pow_add, show t-s+(n-t) = n-s by omega]
+
+theorem loss_bound (n : Nat) :
+    loss n ≤ 2^n * (5^(n/2+1) * 24^(n-(n/2+1))) := by
+  rw [← choose_sum]
+  apply map_sum_bound
+  intro t ht
+  split
+  · rename_i h
+    rw [Nat.mul_assoc]
+    exact Nat.mul_le_mul_left _ (weight_bound _ t n h (Nat.le_of_lt_succ (List.mem_range.mp ht)))
+  · exact Nat.zero_le _
+
+private theorem scalar_step (n : Nat) (h : 128 ≤ n)
+    (ih : 16 * n * n * 2^n * 5^(n/2+1) ≤ 24^(n/2+1)) :
+    16 * (n+2) * (n+2) * 2^(n+2) * 5^((n+2)/2+1) ≤ 24^((n+2)/2+1) := by
+  have hg : 20*(n+2)*(n+2) ≤ 24*n*n := by
+    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
+    grind
+  rw [show (n+2)/2+1 = (n/2+1)+1 by omega, Nat.pow_succ 24, Nat.pow_succ 5,
+    Nat.pow_add 2 n 2]
+  calc
+    _ = 20*(n+2)*(n+2) * (16 * 2^n * 5^(n/2+1)) := by
+      rw [show (20 : Nat) = 2^2 * 5 by decide]
+      ac_rfl
+    _ ≤ 24*n*n * (16 * 2^n * 5^(n/2+1)) := Nat.mul_le_mul_right _ hg
+    _ = 16 * n * n * 2^n * 5^(n/2+1) * 24 := by ac_rfl
+    _ ≤ _ := Nat.mul_le_mul_right _ ih
+
+private theorem scalar_bound (n : Nat) (h : 128 ≤ n) :
+    16 * n * n * 2^n * 5^(n/2+1) ≤ 24^(n/2+1) := by
+  induction n using Nat.strongRecOn with
+  | ind n ih =>
+    by_cases h₀ : n = 128
+    · subst n
+      decide
+    by_cases h₁ : n = 129
+    · subst n
+      decide
+    have hp : 128 ≤ n-2 := by omega
+    have hs := scalar_step (n-2) hp (ih (n-2) (by omega) hp)
+    rw [show n-2+2 = n by omega] at hs
+    exact hs
+
+/-- For every n ≥ 128, the exact binomial loss divided by 24^n
+    is at most 1/(16 n²). -/
+theorem loss_high (n : Nat) (h : 128 ≤ n) : 16 * n * n * loss n ≤ 24^n := by
+  calc
+    _ ≤ 16 * n * n * (2^n * (5^(n/2+1) * 24^(n-(n/2+1)))) :=
+      Nat.mul_le_mul_left _ (loss_bound n)
+    _ = 16 * n * n * 2^n * 5^(n/2+1) * 24^(n-(n/2+1)) := by
+      simp only [Nat.mul_assoc]
+    _ ≤ 24^(n/2+1) * 24^(n-(n/2+1)) := Nat.mul_le_mul_right _ (scalar_bound n h)
+    _ = _ := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
+
+end RobustSunflowerC6.Tail
+
+/- Section 5. TerminalHit -/
+/-
+Exact bound for missing m independent singletons with inclusion rate a/d.
+The integer polynomial argument uses no real exponentials or rounding.
+-/
+set_option autoImplicit false
+
+namespace RobustSunflowerC6.Tail
+
+/-- Homogeneous degree-four polynomial for 24 d^4 times the first five
+    terms of the exponential series at y/d. -/
+def P4 (y d : Nat) : Nat :=
+  24 * d ^ 4 + 24 * y * d ^ 3 + 12 * y ^ 2 * d ^ 2 + 4 * y ^ 3 * d + y ^ 4
+
+/-- One more independent miss is enough to pay for increasing y by a.
+    After moving the subtraction, the polynomial difference has
+    nonnegative coefficients in a, d and y. -/
+theorem P4_step (d y a : Nat) : (d - a) * P4 (y + a) d ≤ d * P4 y d := by
+  rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
+  unfold P4
+  grind only
+
+/-- On m trials with a hit outcomes and b miss outcomes out of d,
+    the b^m all-miss strings obey this exact weighted count. -/
+theorem miss_mul_P4 {d a b : Nat} (hab : a + b = d) (m : Nat) :
+    b ^ m * P4 (m * a) d ≤ d ^ m * P4 0 d := by
+  have hb : d - a = b := Nat.sub_eq_of_eq_add' hab.symm
+  rw [← hb]
+  induction m with
+  | zero =>
+    rw [Nat.zero_mul, Nat.pow_zero, Nat.pow_zero]
+    exact Nat.le_refl _
+  | succ n ih =>
+    rw [Nat.succ_mul, Nat.pow_succ (d - a), Nat.mul_assoc]
+    apply Nat.le_trans (Nat.mul_le_mul_left _ (P4_step d (n * a) a))
+    rw [Nat.mul_left_comm, Nat.pow_succ', Nat.mul_assoc]
+    exact Nat.mul_le_mul_left _ ih
+
+/-- At y/d ≥ 87/125 the gain is strictly greater than two.
+    Clear denominators by homogeneity before testing the endpoint. -/
+theorem P4_double {d y : Nat} (hd : 0 < d) (hy : 87 * d ≤ 125 * y) :
+    2 * P4 0 d < P4 y d := by
+  have scale (u v k : Nat) : P4 (u * k) (v * k) = P4 u v * k ^ 4 := by
+    unfold P4
+    grind only
+  have mono (u v k : Nat) (h : u ≤ v) : P4 u k ≤ P4 v k := by
+    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
+    unfold P4
+    grind only
+  have endpoint : 2 * P4 0 125 < P4 87 125 := by decide
+  apply Nat.lt_of_mul_lt_mul_right (a := 125 ^ 4)
+  calc
+    2 * P4 0 d * 125 ^ 4 = 2 * P4 0 125 * d ^ 4 := by unfold P4; grind only
+    _ < P4 87 125 * d ^ 4 := Nat.mul_lt_mul_of_pos_right endpoint (Nat.pow_pos hd)
+    _ = P4 (87 * d) (125 * d) := (scale _ _ _).symm
+    _ ≤ P4 (125 * y) (125 * d) := mono _ _ _ hy
+    _ = P4 y d * 125 ^ 4 := by rw [Nat.mul_comm 125 y, Nat.mul_comm 125 d, scale]
+
+/-- If m·(a/d) ≥ 87/125 then the independent all-miss probability is
+    strictly below 1/2. This includes the endpoint a = d. -/
+theorem terminal_hit {d a m : Nat} (hd : 0 < d) (ha : a ≤ d)
+    (h : 87 * d ≤ 125 * m * a) : 2 * (d - a) ^ m < d ^ m := by
+  rw [Nat.mul_assoc] at h
+  have gain := P4_double hd h
+  apply Nat.lt_of_mul_lt_mul_right (a := P4 (m * a) d)
+  calc
+    2 * (d - a) ^ m * P4 (m * a) d
+        = 2 * ((d - a) ^ m * P4 (m * a) d) := Nat.mul_assoc _ _ _
+    _ ≤ 2 * (d ^ m * P4 0 d) := Nat.mul_le_mul_left 2 (miss_mul_P4 (Nat.add_sub_of_le ha) m)
+    _ = d ^ m * (2 * P4 0 d) := Nat.mul_left_comm _ _ _
+    _ < d ^ m * P4 (m * a) d := Nat.mul_lt_mul_of_pos_left gain (Nat.pow_pos hd)
+
+end RobustSunflowerC6.Tail
+
+/- Section 6. HalvingTail -/
+/-!
+A rational tail certificate for the adaptive halving process at L = 24/5.
+All ranks are covered. The low-rank witnesses are cumulative budgets in
+millionths and potentials in units of 1/9000. Their construction is immaterial,
+since the kernel checks the inequalities directly from the binomial sum.
+-/
+set_option autoImplicit false
+
+namespace RobustSunflowerC6.Tail
+
+open Adaptive
+
+private def reserveTable : List Nat :=
+  [145000, 145000, 341599, 560428, 560439, 695310, 729419, 819887,
+   819887, 830608, 843929, 893802, 894215, 911041, 921083, 947217,
+   947554, 948154, 948154, 956665, 956665, 963890, 966848, 975383,
+   975631, 975631, 975631, 975631, 980131, 986724, 986759, 989598,
+   989599, 990927, 991117, 991122, 991122, 991122, 991122, 992700,
+   992700, 992700, 992700, 993172, 993172, 994108, 994126, 994798,
+   994798, 994831, 995554, 995554, 995554, 995559, 995559, 995559,
+   995559, 995559, 995559, 995559, 995559, 995717, 995721, 995822,
+   995822, 995826, 995864, 995999, 995999, 995999, 995999, 996000,
+   996000, 996000, 996000, 996000, 996000, 996000, 996000, 996000,
+   996000, 996000, 996000, 996000, 996000, 996000, 996000, 996000,
+   996000, 996000, 996000, 996000, 996000, 996000, 996000, 996000,
+   996000, 996000, 996000, 996000, 996000, 996000, 996000, 996000,
+   996000, 996000, 996000, 996000, 996000, 996000, 996000, 996000,
+   996000, 996000, 996000, 996000, 996000, 996000, 996000, 996000,
+   996000, 996000, 996000, 996000, 996000, 996000, 996000, 996000]
+
+private def potentialTable : List Nat :=
+  [9000, 9000, 25116, 36306, 63624, 83088, 93325, 121996,
+   141993, 173642, 195494, 232414, 232414, 243488, 283188, 334094,
+   334094, 355144, 374241, 411582, 415816, 448333, 502719, 549605,
+   549605, 549605, 549605, 555096, 595007, 625901, 710016, 761120,
+   761120, 761120, 761120, 768661, 770317, 796976, 847600, 874706,
+   874706, 874706, 917628, 941525, 1026360, 1048995, 1125647, 1154524,
+   1154524, 1154524, 1154524, 1154524, 1154524, 1154524, 1154524, 1154524,
+   1202526, 1216279, 1270837, 1292132, 1437737, 1456600, 1544747, 1568984,
+   1568984, 1568984, 1568984, 1568984, 1568984, 1568984, 1568984, 1568984,
+   1568984, 1568984, 1602947, 1612520, 1703061, 1711385, 1759308, 1769822,
+   1769822, 1769822, 1769822, 1769822, 1841037, 1847100, 1888755, 1894731,
+   2057843, 2063194, 2104453, 2111214, 2257064, 2263084, 2316673, 2324646,
+   2324646, 2324646, 2324646, 2324646, 2324646, 2332835, 2332835, 2332835,
+   2332835, 2332835, 2332835, 2332835, 2332835, 2332835, 2332835, 2332835,
+   2408908, 2412892, 2435779, 2439103, 2544455, 2547320, 2586601, 2589006,
+   2877623, 2879832, 2916007, 2918894, 3091990, 3094555, 3141257, 3144637]
+
+def reserve (n : Nat) : Nat := reserveTable.getD n 0
+
+def potential (n : Nat) : Nat :=
+  if n < 128 then potentialTable.getD n 0 else 25000 * n - 6300
+
+/-- At low ranks, spend (reserve n - reserve (n/2))/10^6.
+At high ranks spend 1/(4n). -/
+def spendNum (n : Nat) : Nat :=
+  if n < 128 then reserve n - reserve (n / 2) else 1
+
+def spendDen (n : Nat) : Nat := if n < 128 then 1000000 else 4 * n
+
+/-- The retry cap is E(n) divided by the spend. -/
+def capNum (n : Nat) : Nat := spendDen n * loss n
+
+def capDen (n : Nat) : Nat := spendNum n * 24 ^ n
+
+private abbrev Row (n : Nat) : Prop :=
+  145000 ≤ reserve n ∧ reserve n ≤ 996000 ∧
+  reserve (n - 1) ≤ reserve n ∧
+  9000 ≤ potential n ∧ potential n ≤ 25000 * max 1 n ∧
+  potential (n - 1) ≤ potential n ∧
+  (64 ≤ n → potential n + 6300 ≤ 25000 * n) ∧
+  (2 ≤ n →
+    0 < capDen n ∧
+    2 * potential (n / 2) ≤ potential n ∧
+    2 * (potential n - potential (n / 2)) * capNum n ≤
+      (potential n - 2 * potential (n / 2)) * capDen n)
+
+set_option maxRecDepth 4096 in
+set_option maxHeartbeats 4000000 in
+private theorem rows : (List.range 128).all (fun n => decide (Row n)) = true := by
+  decide +kernel
+
+private theorem row {n : Nat} (h : n < 128) : Row n :=
+  of_decide_eq_true (List.all_eq_true.mp rows n (List.mem_range.mpr h))
+
+theorem reserve_bounds (n : Nat) (h : n < 128) :
+    145000 ≤ reserve n ∧ reserve n ≤ 996000 :=
+  ⟨(row h).1, (row h).2.1⟩
+
+theorem reserve_mono {i j : Nat} (h : i ≤ j) (hj : j < 128) : reserve i ≤ reserve j := by
+  induction h with
+  | refl => exact Nat.le_refl _
+  | step _ ih => exact Nat.le_trans (ih (by omega)) (row hj).2.2.1
+
+theorem potential_bounds (n : Nat) :
+    9000 ≤ potential n ∧ potential n ≤ 25000 * max 1 n ∧
+    (64 ≤ n → potential n + 6300 ≤ 25000 * n) := by
+  by_cases h : n < 128
+  · obtain ⟨_, _, _, a, b, _, c, _⟩ := row h
+    exact ⟨a, b, c⟩
+  · rw [potential, ite_eq_right h]
+    omega
+
+theorem potential_mono {i j : Nat} (h : i ≤ j) : potential i ≤ potential j := by
+  induction h with
+  | refl => exact Nat.le_refl _
+  | @step j _ ih =>
+    apply Nat.le_trans ih
+    by_cases h : j + 1 < 128
+    · exact (row h).2.2.2.2.2.1
+    · have hj := (potential_bounds j).2.1
+      conv => rhs; rw [potential, ite_eq_right h]
+      omega
+
+private theorem high_gap {p q n : Nat} (hn : 128 ≤ n)
+    (hp : p = 25000 * n - 6300) (hq : q + 6300 ≤ 25000 * (n/2)) :
+    2 * q ≤ p ∧ 2 * (p - q) ≤ (p - 2 * q) * (4 * n) := by
+  have h1 : 6300 ≤ p - 2 * q := by omega
+  have h2 := Nat.mul_le_mul_right (4 * n - 1) h1
+  rw [Nat.mul_sub (p - 2 * q), Nat.mul_one] at h2
+  omega
+
+/-- The same local inequality at every rank, using the infinite binomial
+bound from 128 on. In particular the spend is strictly positive. -/
+theorem certificate (n : Nat) (hn : 2 ≤ n) :
+    0 < capDen n ∧
+    2 * potential (n / 2) ≤ potential n ∧
+    2 * (potential n - potential (n / 2)) * capNum n ≤
+      (potential n - 2 * potential (n / 2)) * capDen n := by
+  by_cases h : n < 128
+  · exact (row h).2.2.2.2.2.2.2 hn
+  have hi : 128 ≤ n := Nat.le_of_not_gt h
+  have hcap : (4 * n) * capNum n ≤ capDen n := by
+    rw [capNum, capDen, spendNum, spendDen, ite_eq_right h, ite_eq_right h, Nat.one_mul]
+    calc
+      4 * n * (4 * n * loss n) = 16 * n * n * loss n := by
+        change _ = 4 * 4 * n * n * loss n
+        ac_rfl
+      _ ≤ 24 ^ n := loss_high n hi
+  obtain ⟨h1,h2⟩ := high_gap hi (show potential n = _ by rw [potential, ite_eq_right h])
+    ((potential_bounds (n/2)).2.2 (by omega))
+  refine ⟨?_, h1, Nat.le_trans (Nat.mul_le_mul_right _ h2) ?_⟩
+  · rw [capDen, spendNum, ite_eq_right h, Nat.one_mul]
+    exact Nat.pow_pos (by decide)
+  · rw [Nat.mul_assoc]
+    exact Nat.mul_le_mul_left _ hcap
+
+private theorem mix_step {p q a b r d : Nat} (hb : 0 < b) (hpq : 2*q ≤ p)
+    (hc : 2 * (p - q) * a ≤ (p - 2 * q) * b)
+    (hr : r ≤ d) (h : r * b ≤ d * a) :
+    2 * (r * p + (d - r) * q) ≤ d * p := by
+  have hmain : 2 * (p - q) * r ≤ (p - 2 * q) * d := by
+    apply Nat.le_of_mul_le_mul_right _ hb
+    rw [Nat.mul_assoc, Nat.mul_right_comm _ d b]
+    apply Nat.le_trans (Nat.mul_le_mul_left _ h)
+    rw [Nat.mul_comm d, ← Nat.mul_assoc]
+    exact Nat.mul_le_mul_right _ hc
+  have hq := Nat.mul_le_mul_right q hr
+  have hq' := Nat.mul_le_mul_left r (show q ≤ p by omega)
+  have hp := Nat.mul_le_mul_left d hpq
+  rw [Nat.mul_left_comm] at hp
+  rw [Nat.mul_assoc, Nat.sub_mul, Nat.sub_mul, Nat.mul_assoc 2 q,
+    Nat.mul_comm p r, Nat.mul_comm q r, Nat.mul_comm p d, Nat.mul_comm q d] at hmain
+  rw [Nat.sub_mul]
+  omega
+
+theorem potential_step {d : Nat} {r : Nat → Nat} (hr : ∀ i, r i ≤ d)
+    (hcap : ∀ n, 2 ≤ n → r n * capDen n ≤ d * capNum n) :
+    ∀ n, 2 ≤ n → ∀ m, m ≤ n / 2 →
+      2 * (r n * potential n + (d - r n) * potential m) ≤ d * potential n := by
+  intro n hn m hm
+  obtain ⟨hb, hpq, hc⟩ := certificate n hn
+  exact Nat.le_trans
+    (Nat.mul_le_mul_left 2 (Nat.add_le_add_left
+      (Nat.mul_le_mul_left _ (potential_mono hm)) _))
+    (mix_step hb hpq hc (hr n) (hcap n hn))
+/-- Largest admissible number of retries among D equiprobable outcomes. -/
+def rates (D n : Nat) : Nat :=
+  if n ≤ 1 then D / 2 else min D (D * capNum n / capDen n)
+
+theorem rates_le (D n : Nat) : rates D n ≤ D := by
+  unfold rates
+  split
+  · exact Nat.div_le_self _ _
+  · exact Nat.min_le_left _ _
+
+theorem rates_terminal (D : Nat) : 2 * rates D 0 ≤ D := by
+  rw [rates, ite_eq_left (by decide), Nat.mul_comm]
+  exact Nat.div_mul_le_self _ _
+
+theorem rates_cap (D n : Nat) (hn : 2 ≤ n) :
+    rates D n * capDen n ≤ D * capNum n := by
+  rw [rates, ite_eq_right (by omega)]
+  exact (Nat.le_div_iff_mul_le (certificate n hn).1).mp (Nat.min_le_right _ _)
+
+/-- With d = D, the Process.mass field means exactly these local tests. -/
+theorem mass_iff {D n a : Nat} (hd : 0 < D) (ha : a ≤ D) :
+    D * a ≤ D * retry (rates D) n ↔
+      if n ≤ 1 then 2 * a ≤ D else a * capDen n ≤ D * capNum n := by
+  rw [show D * a ≤ D * retry (rates D) n ↔ a ≤ retry (rates D) n from
+    ⟨fun h => Nat.le_of_mul_le_mul_left h hd, Nat.mul_le_mul_left D⟩]
+  unfold retry
+  split
+  · rw [rates, ite_eq_left (by decide), Nat.le_div_iff_mul_le (by decide), Nat.mul_comm]
+  · rename_i hn
+    rw [rates, ite_eq_right hn]
+    have hp := (certificate n (by omega)).1
+    exact ⟨fun h => (Nat.le_div_iff_mul_le hp).mp (Nat.le_trans h (Nat.min_le_right _ _)),
+      fun h => Nat.le_min_of_le_of_le ha ((Nat.le_div_iff_mul_le hp).mpr h)⟩
+
+/-- Quantitative tail for all legal adaptive processes and all horizons.
+For k ≥ 1 the fraction of losing strings is at most (25/9)·k·2^(-t). -/
+theorem adaptive_tail {σ : Type} {D : Nat} (hd : 0 < D)
+    (p : Process σ D D (rates D)) (t : Nat) (x : σ) (hk : 1 ≤ p.level x) :
+    9 * 2 ^ t * (D ^ t - wins p t x) ≤ 25 * p.level x * D ^ t := by
+  have h := wins_tail hd (rates_le D) p potential 9000
+    (fun n => (potential_bounds n).1) (rates_terminal D)
+    (potential_step (rates_le D) (rates_cap D)) t x
+  have hu := (potential_bounds (p.level x)).2.1
+  rw [Nat.max_eq_right hk] at hu
+  have h' := Nat.le_trans h (Nat.mul_le_mul_right _ hu)
+  rw [Nat.mul_comm (2 ^ t), Nat.mul_assoc 9000, Nat.mul_assoc 25000] at h'
+  rw [Nat.mul_assoc 9, Nat.mul_assoc 25]
+  omega
+
+end RobustSunflowerC6.Tail
+
+/- Section 7. PathBudget -/
+/-!
+Budget for every halving path, using the reserves of the adaptive certificate.
+A pair (a,d) represents a/d. Denominators are multiplied without rounding.
+-/
+
+set_option autoImplicit false
+
+namespace RobustSunflowerC6.Tail
+
+/-- Prepend the nonterminal charge of rank n to a tail of cost a/d.
+For ranks 0 and 1 the reserve difference is zero. -/
+def charge (n : Nat) (cost : Nat × Nat) : Nat × Nat :=
+  (spendDen n * cost.1 + spendNum n * cost.2, spendDen n * cost.2)
+
+/-- Include the final reserve exactly once, even for a path ending 1 → 0
+or one that stops before reaching the final phase. -/
+def pathCost (cur : Nat) (rest : List Nat) : Nat × Nat :=
+  (cur :: rest).foldr charge (145000, 1000000)
+
+/-- The available budget is reserve(n)/10^6 below 128 and 1 - 1/(4n) above. -/
+def Fits (n : Nat) (cost : Nat × Nat) : Prop :=
+  0 < cost.2 ∧
+    if n < 128 then 1000000 * cost.1 ≤ reserve n * cost.2
+    else 4 * n * cost.1 + cost.2 ≤ 4 * n * cost.2
+
+private theorem gap_mono {a d u v : Nat} (hp : 0 < u) (h : u * a + d + d ≤ u * d) (huv : u ≤ v) :
+    v * a + d + d ≤ v * d := by
+  have had : a ≤ d :=
+    Nat.le_of_mul_le_mul_left (Nat.le_trans (by omega) h) hp
+  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le huv
+  rw [Nat.add_mul, Nat.add_mul]
+  have hw := Nat.mul_le_mul_left w had
+  omega
+
+private theorem high_child {n m a d : Nat} (hn : 128 ≤ n) (hm : m ≤ n / 2)
+    (h : Fits m (a, d)) : 4 * n * a + d + d ≤ 4 * n * d := by
+  obtain ⟨_, hc⟩ := h
+  by_cases hl : m < 128
+  · rw [ite_eq_left hl] at hc
+    have hb : 1000000 * a ≤ 996000 * d :=
+      Nat.le_trans hc (Nat.mul_le_mul_right _ (reserve_bounds m hl).2)
+    exact gap_mono (u := 512) (by decide) (by omega) (by omega)
+  · rw [ite_eq_right hl] at hc
+    change 4 * m * a + d ≤ 4 * m * d at hc
+    apply gap_mono (u := 2 * (4 * m)) (by omega) _ (by omega)
+    rw [Nat.mul_assoc, Nat.mul_assoc 2 (4 * m)]
+    omega
+
+private theorem charge_fits {n m : Nat} {cost : Nat × Nat} (hm : m ≤ n / 2)
+    (h : Fits m cost) : Fits n (charge n cost) := by
+  rcases cost with ⟨a, d⟩
+  have hd : 0 < d := h.1
+  by_cases hl : n < 128
+  · have hml : m < 128 := by omega
+    have hu := h.2
+    rw [ite_eq_left hml] at hu
+    have ha : 1000000 * a ≤ reserve (n / 2) * d :=
+      Nat.le_trans hu (Nat.mul_le_mul_right _ (reserve_mono hm (by omega)))
+    have hres := reserve_mono (show n / 2 ≤ n by omega) hl
+    rw [charge, spendDen, spendNum, ite_eq_left hl, ite_eq_left hl, Fits, ite_eq_left hl]
+    refine ⟨Nat.mul_pos (by decide) hd, ?_⟩
+    change 1000000 * (1000000 * a + (reserve n - reserve (n / 2)) * d)
+      ≤ reserve n * (1000000 * d)
+    rw [Nat.mul_left_comm (reserve n)]
+    apply Nat.mul_le_mul_left
+    apply Nat.le_trans (Nat.add_le_add_right ha _)
+    rw [← Nat.add_mul, Nat.add_sub_of_le hres]
+    exact Nat.le_refl _
+  · have hn : 128 ≤ n := by omega
+    have hb := high_child hn hm h
+    rw [charge, spendDen, spendNum, ite_eq_right hl, ite_eq_right hl, Nat.one_mul, Fits, ite_eq_right hl]
+    refine ⟨Nat.mul_pos (by omega) hd, ?_⟩
+    change 4 * n * (4 * n * a + d) + 4 * n * d ≤ 4 * n * (4 * n * d)
+    rw [← Nat.mul_add]
+    exact Nat.mul_le_mul_left _ hb
+
+theorem path_fits (cur : Nat) (rest : List Nat) (h : isLegalPath cur rest) :
+    Fits cur (pathCost cur rest) := by
+  induction rest generalizing cur with
+  | nil =>
+    apply charge_fits (m := 0) (Nat.zero_le _)
+    unfold Fits
+    decide
+  | cons nxt rest ih =>
+    obtain ⟨_, hn, hrest⟩ := h
+    exact charge_fits hn (ih nxt hrest)
+
+theorem path_budget_lt_one (cur : Nat) (rest : List Nat) (h : isLegalPath cur rest) :
+    (pathCost cur rest).1 < (pathCost cur rest).2 := by
+  obtain ⟨hd, hc⟩ := path_fits cur rest h
+  by_cases hl : cur < 128
+  · rw [ite_eq_left hl] at hc
+    have hu := Nat.le_trans hc (Nat.mul_le_mul_right _ (reserve_bounds cur hl).2)
+    omega
+  · rw [ite_eq_right hl] at hc
+    apply Nat.lt_of_not_ge
+    intro hge
+    have := Nat.mul_le_mul_left (4 * cur) hge
+    omega
+
+end RobustSunflowerC6.Tail
+
+/- Section 8. RoundBounds -/
+/-!
+From a one-round first moment to the retry cap, and from a cheap partial
+cover to a large supply of distinct singleton targets for the last round.
+-/
+set_option autoImplicit false
+
+namespace RobustSunflowerC6.Tail
+
+open Adaptive
+
+/-- Outcomes whose realized cost (in units 1/S) meets or exceeds the spend. -/
+def expensive (n S : Nat) (values : List Nat) : List Nat :=
+  values.filter fun z => decide (spendNum n * S ≤ spendDen n * z)
+
+private theorem markov_count (n S : Nat) (values : List Nat) :
+    (expensive n S values).length * (spendNum n * S) ≤ spendDen n * values.sum := by
+  induction values with
+  | nil => simp [expensive]
+  | cons x xs ih =>
+    unfold expensive at *
+    rw [List.filter_cons, List.sum_cons, Nat.mul_add]
+    split
+    · rename_i hx
+      rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
+      exact Nat.add_le_add (of_decide_eq_true hx) ih
+    · exact Nat.le_trans ih (Nat.le_add_left _ _)
+
+/-- One entry per equiprobable outcome. If mean cost is at most loss(n)/24^n,
+the number of expensive outcomes obeys the actual Process.mass field. -/
+theorem markov_mass {n S : Nat} (hn : 2 ≤ n) (hS : 0 < S) (values : List Nat)
+    (hd : 0 < values.length)
+    (he : 24^n * values.sum ≤ values.length * loss n * S) :
+    values.length * (expensive n S values).length ≤
+      values.length * retry (rates values.length) n := by
+  have hlen : (expensive n S values).length ≤ values.length := List.filter_sublist.length_le
+  apply (mass_iff hd hlen).mpr
+  rw [ite_eq_right (show ¬n ≤ 1 by omega), capDen, capNum]
+  apply Nat.le_of_mul_le_mul_right _ hS
+  calc
+    _ = 24^n * ((expensive n S values).length * (spendNum n * S)) := by ac_rfl
+    _ ≤ 24^n * (spendDen n * values.sum) := Nat.mul_le_mul_left _ (markov_count n S values)
+    _ = spendDen n * (24^n * values.sum) := Nat.mul_left_comm _ _ _
+    _ ≤ spendDen n * (values.length * loss n * S) := Nat.mul_le_mul_left _ he
+    _ = _ := by ac_rfl
+
+variable {α : Type}
+
+/-- Cost numerator with denominator b^(d+1), for sets of size at most d+1. -/
+def coverSum (a b d : Nat) (U : List (List α)) : Nat :=
+  (U.map fun u => a ^ u.length * b ^ (d + 1 - u.length)).sum
+
+private theorem singleton_sum (a b d : Nat) (U : List (List α)) (T : List α) :
+    coverSum a b d (U ++ T.map (fun x => [x])) =
+      coverSum a b d U + T.length * (a * b^d) := by
+  unfold coverSum
+  rw [List.map_append, List.sum_append]
+  apply congrArg (Nat.add _)
+  induction T with
+  | nil => simp
+  | cons x xs ih =>
+    rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.length_singleton,
+      Nat.pow_one, Nat.add_sub_cancel, List.length_cons, Nat.succ_mul, Nat.add_comm]
+
+variable [DecidableEq α]
+
+/-- If U together with singleton targets T covers F, and U has been paid
+from the path's nonterminal charges, the distinct targets have q-mass
+strictly greater than the terminal reserve 145000/1000000. -/
+theorem singleton_supply {a b d cur : Nat} {rest : List Nat}
+    {F U : List (List α)} {T : List α} (hb : 0 < b) (hF : 0 < F.length) (hs : QSpread a b F)
+    (hu : ∀ u ∈ U, u.Nodup ∧ u.length ≤ d+1)
+    (hc : Covers (U ++ T.map (fun x => [x])) F)
+    (hl : isLegalPath cur rest)
+    (hpay : (1000000 * coverSum a b d U + 145000 * b^(d+1)) * (pathCost cur rest).2 ≤
+      1000000 * b^(d+1) * (pathCost cur rest).1) :
+    145 * b < 1000 * T.eraseDups.length * a := by
+  have hc' : Covers (U ++ T.eraseDups.map (fun x => [x])) F := by
+    intro s h
+    obtain ⟨u, hm, hsub⟩ := hc s h
+    refine ⟨u, ?_, hsub⟩
+    simpa only [List.mem_append, List.mem_map, List.mem_eraseDups] using hm
+  have hu' : ∀ u ∈ U ++ T.eraseDups.map (fun x => [x]), u.Nodup ∧ u.length ≤ d+1 := by
+    intro u h
+    rcases List.mem_append.mp h with h | h
+    · exact hu _ h
+    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
+      simp
+  have hcov : b^(d+1) ≤ coverSum a b d (U ++ T.eraseDups.map (fun x => [x])) :=
+    q_spread_cover_cost_ge_one a b (d+1) F _ hF hs hc' hu'
+  rw [singleton_sum] at hcov
+  have strict := Nat.lt_of_le_of_lt hpay (Nat.mul_lt_mul_of_pos_left
+    (path_budget_lt_one cur rest hl) (Nat.mul_pos (by decide) (Nat.pow_pos hb)))
+  have hcheap := Nat.lt_of_mul_lt_mul_right strict
+  have h := Nat.lt_of_lt_of_le hcheap (Nat.mul_le_mul_left 1000000 hcov)
+  rw [Nat.mul_add, Nat.pow_succ' (m := b)] at h
+  have h' := Nat.lt_of_add_lt_add_left h
+  rw [← Nat.mul_assoc, ← Nat.mul_assoc 1000000, ← Nat.mul_assoc] at h'
+  have h'' := Nat.lt_of_mul_lt_mul_right h'
+  rw [Nat.mul_assoc 1000000] at h''
+  rw [Nat.mul_assoc 1000]
+  omega
+
+private theorem terminal_scale {a b m u v : Nat} (hm : 145 * b < 1000 * m * a)
+    (hv : 0 < v) (hp : 24 * a * v ≤ 5 * b * u) :
+    87 * v ≤ 125 * m * u := by
+  have h1 := Nat.mul_lt_mul_of_pos_right hm hv
+  have h2 := Nat.mul_le_mul_left m hp
+  rw [Nat.mul_assoc 145, Nat.mul_assoc 1000, Nat.mul_assoc 1000, Nat.mul_assoc m] at h1
+  rw [Nat.mul_assoc 24, Nat.mul_assoc 5, Nat.mul_left_comm m 24,
+    Nat.mul_left_comm m 5, Nat.mul_left_comm m b] at h2
+  apply Nat.le_of_lt
+  apply Nat.lt_of_mul_lt_mul_left (a := b)
+  rw [Nat.mul_left_comm b 87, Nat.mul_assoc 125, Nat.mul_left_comm b 125]
+  omega
+
+/-- Each distinct remaining singleton is sampled independently at u/v ≥
+(24/5)·(a/b). Fewer than half the outcome strings miss all targets. -/
+theorem terminal_miss {a b d cur u v : Nat} {rest : List Nat}
+    {F U : List (List α)} {T : List α}
+    (hb : 0 < b) (hF : 0 < F.length) (hs : QSpread a b F)
+    (hu : ∀ z ∈ U, z.Nodup ∧ z.length ≤ d+1)
+    (hc : Covers (U ++ T.map (fun x => [x])) F)
+    (hl : isLegalPath cur rest)
+    (hpay : (1000000 * coverSum a b d U + 145000 * b^(d+1)) * (pathCost cur rest).2 ≤
+      1000000 * b^(d+1) * (pathCost cur rest).1)
+    (hv : 0 < v) (huv : u ≤ v) (hp : 24 * a * v ≤ 5 * b * u) :
+    2 * (v - u) ^ T.eraseDups.length < v ^ T.eraseDups.length :=
+  terminal_hit hv huv (terminal_scale (singleton_supply hb hF hs hu hc hl hpay) hv hp)
+
+end RobustSunflowerC6.Tail
+
+/- Section 9. TailThreshold -/
+/-!
+Turn a rational error tolerance into an exact integer round count.
+The only logarithm here is Lean core's floor log₂ on natural numbers.
+-/
+set_option autoImplicit false
+
+namespace RobustSunflowerC6.Tail
+
+open Adaptive
+
+/-- floor((m/q) log₂(u/v)), for u ≥ v > 0, q > 0. -/
+def rounds (m q u v : Nat) : Nat := (u ^ m / v ^ m).log2 / q
+
+/-- Both sides of the floor, proved without any real arithmetic. -/
+theorem rounds_spec {m q u v : Nat} (hq : 0 < q) (hv : 0 < v) (hvu : v ≤ u) :
+    let t := rounds m q u v
+    (2^t)^q * v^m ≤ u^m ∧ u^m < (2^(t+1))^q * v^m := by
+  let w := u ^ m / v ^ m
+  have hden : 0 < v ^ m := Nat.pow_pos hv
+  have hw : 1 ≤ w := (Nat.le_div_iff_mul_le hden).mpr (by
+    rw [Nat.one_mul]
+    exact Nat.pow_le_pow_left hvu _)
+  dsimp only [rounds]
+  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.le_div_iff_mul_le hden,
+    ← Nat.div_lt_iff_lt_mul hden]
+  refine ⟨(Nat.le_log2 (Nat.ne_of_gt hw)).mp (Nat.div_mul_le_self _ _), ?_⟩
+  apply (Nat.log2_lt (Nat.ne_of_gt hw)).mp
+  exact (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
+
+/-- A single cutoff test covers the entire unbounded range u/v ≥ K.
+The factor 50 is twice 25 to absorb the possible lost round. -/
+theorem rounds_sufficient {q e K u v : Nat} (hq : 0 < q) (hv : 0 < v)
+    (hvu : v ≤ u) (hK : K * v ≤ u) (hc : 50^q ≤ 9^q * K^e) :
+    25 * u < 9 * 2 ^ rounds (q+e) q u v * v := by
+  let t := rounds (q+e) q u v
+  have hup : u^(q+e) < (2^(t+1))^q * v^(q+e) :=
+    (rounds_spec (m := q+e) hq hv hvu).2
+  apply Nat.lt_of_mul_lt_mul_left (a := 2)
+  apply (Nat.pow_lt_pow_iff_left (Nat.ne_of_gt hq)).mp
+  apply Nat.lt_of_mul_lt_mul_right (a := v^e)
+  calc
+    (2 * (25 * u))^q * v^e = 50^q * u^q * v^e := by
+      rw [← Nat.mul_assoc, Nat.mul_pow]
+    _ ≤ 9^q * K^e * u^q * v^e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
+    _ = 9^q * (u^q * (K*v)^e) := by rw [Nat.mul_pow]; ac_rfl
+    _ ≤ 9^q * (u^q * u^e) :=
+      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _))
+    _ = 9^q * u^(q+e) := by rw [Nat.pow_add]
+    _ < 9^q * ((2^(t+1))^q * v^(q+e)) :=
+      Nat.mul_lt_mul_of_pos_left hup (Nat.pow_pos (by decide))
+    _ = (2 * (9 * 2^t * v))^q * v^e := by
+      rw [Nat.pow_add v, Nat.pow_succ 2, Nat.mul_pow 2, Nat.mul_pow (9 * 2^t),
+        Nat.mul_pow 9, Nat.mul_pow (2^t)]
+      ac_rfl
+
+variable {σ : Type} {D a b : Nat}
+
+/-- Strict failure bound for ε = a/b. At price L = 24/5 per round the
+coefficient of log₂(k/ε) is (24/5)·(q+e)/q. -/
+theorem tail_threshold (hd : 0 < D) (p : Process σ D D (rates D)) (x : σ)
+    (hk : 1 ≤ p.level x) (ha : 0 < a) (hab : a < b)
+    {q e K : Nat} (hq : 0 < q) (hK : K * a ≤ p.level x * b)
+    (hc : 50^q ≤ 9^q * K^e) :
+    let t := rounds (q+e) q (p.level x * b) a
+    b * (D ^ t - wins p t x) < a * D ^ t := by
+  let t := rounds (q+e) q (p.level x * b) a
+  have hle : a ≤ p.level x * b :=
+    Nat.le_trans (Nat.le_of_lt hab) (Nat.le_mul_of_pos_left _ hk)
+  have hs := rounds_sufficient hq ha hle hK hc
+  apply Nat.lt_of_mul_lt_mul_left (a := 9 * 2^t)
+  calc
+    9 * 2^t * (b * (D^t - wins p t x)) =
+        b * (9 * 2^t * (D^t - wins p t x)) := Nat.mul_left_comm _ _ _
+    _ ≤ b * (25 * p.level x * D^t) := Nat.mul_le_mul_left _ (adaptive_tail hd p t x hk)
+    _ = 25 * (p.level x * b) * D^t := by ac_rfl
+    _ < 9 * 2^t * a * D^t := Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos hd)
+    _ = 9 * 2^t * (a * D^t) := Nat.mul_assoc _ _ _
+
+/-- For k/ε ≥ 2^27 the adaptive tail needs coefficient 131/25 = 5.24.
+Here (24/5)·(131/120) = 131/25. -/
+theorem tail_524 (hd : 0 < D) (p : Process σ D D (rates D)) (x : σ)
+    (hk : 1 ≤ p.level x) (ha : 0 < a) (hab : a < b)
+    (hK : 2^27 * a ≤ p.level x * b) :
+    let t := rounds 131 120 (p.level x * b) a
+    b * (D ^ t - wins p t x) < a * D ^ t :=
+  tail_threshold hd p x hk ha hab (q := 120) (e := 11) (by decide) hK (by decide)
+
+/-- At the original coefficient 6, k/ε ≥ 953 already suffices. -/
+theorem tail_six (hd : 0 < D) (p : Process σ D D (rates D)) (x : σ)
+    (hk : 1 ≤ p.level x) (ha : 0 < a) (hab : a < b)
+    (hK : 953 * a ≤ p.level x * b) :
+    let t := rounds 5 4 (p.level x * b) a
+    b * (D ^ t - wins p t x) < a * D ^ t :=
+  tail_threshold hd p x hk ha hab (q := 4) (e := 1) (by decide) hK (by decide)
+
+/-- An explicit family of coefficients tending to 24/5. For any positive
+integer q, at k/ε ≥ 6^q use (24/5)·(1+1/q) and the exact floor schedule. -/
+theorem tail_variable (hd : 0 < D) (p : Process σ D D (rates D)) (x : σ)
+    (hk : 1 ≤ p.level x) (ha : 0 < a) (hab : a < b)
+    {q : Nat} (hq : 0 < q) (hK : 6^q * a ≤ p.level x * b) :
+    let t := rounds (q+1) q (p.level x * b) a
+    b * (D ^ t - wins p t x) < a * D ^ t := by
+  apply tail_threshold hd p x hk ha hab hq hK
+  rw [Nat.pow_one, ← Nat.mul_pow]
+  exact Nat.pow_le_pow_left (by decide) _
+
+end RobustSunflowerC6.Tail
+
+/- Section 10. SampleBase -/
+set_option autoImplicit false
+
+namespace RobustSunflowerC6.Sampling
+
+variable {α : Type}
+
+def subs : List α → List (List α)
+  | [] => [[]]
+  | x :: xs => subs xs ++ (subs xs).map (x :: ·)
+
+def wt (u v : Nat) (X W : List α) : Nat :=
+  u ^ W.length * (v - u) ^ (X.length - W.length)
+
+def avg (u v : Nat) (X : List α) (f : List α → Nat) : Nat :=
+  ((subs X).map fun W => wt u v X W * f W).sum
+
+def repeatAvg (u v : Nat) (X : List α) : Nat → (List α → Nat) → Nat
+  | 0, f => f []
+  | t+1, f => avg u v X fun W => repeatAvg u v X t (fun U => f (W ++ U))
+
+end RobustSunflowerC6.Sampling
+
+/- Section 11. Sampling -/
+/- Exact Bernoulli product law on the sublists of the ground set. -/
+set_option autoImplicit false
+
+namespace RobustSunflowerC6.Sampling
+
+variable {α : Type}
+
+theorem subs_sublist {X W : List α} (h : W ∈ subs X) : W.Sublist X := by
+  induction X generalizing W with
+  | nil =>
+    rw [subs, List.mem_singleton] at h
+    exact h ▸ List.nil_sublist _
+  | cons x X ih =>
+    rw [subs, List.mem_append, List.mem_map] at h
+    rcases h with h | ⟨U, hu, rfl⟩
+    · exact (ih h).cons x
+    · exact (ih hu).cons_cons x
+
+theorem sublist_subs {X W : List α} (h : W.Sublist X) : W ∈ subs X := by
+  induction h with
+  | slnil => exact List.mem_cons_self
+  | cons x h ih => rw [subs]; exact List.mem_append.mpr (.inl ih)
+  | cons_cons x h ih =>
+    rw [subs]
+    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, ih, rfl⟩))
+
+theorem subs_nodup {X : List α} (hx : X.Nodup) : (subs X).Nodup := by
+  induction X with
+  | nil => simp [subs]
+  | cons x X ih =>
+    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hx
+    rw [subs, List.nodup_append]
+    refine ⟨ih ht, ?_, ?_⟩
+    · apply List.pairwise_map.mpr
+      exact List.Pairwise.imp (fun ne h => ne (List.cons.inj h).2) (ih ht)
+    · intro W hw Z hz
+      obtain ⟨U, _, rfl⟩ := List.mem_map.mp hz
+      intro h
+      subst W
+      exact hn ((subs_sublist hw).subset List.mem_cons_self)
+
+private theorem sum_scale {β : Type} (c : Nat) (xs : List β) (f : β → Nat) :
+    c * (xs.map f).sum = (xs.map fun x => c * f x).sum := by
+  induction xs with
+  | nil => simp
+  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
+
+theorem avg_nil (u v : Nat) (f : List α → Nat) : avg u v [] f = f [] := by
+  simp [avg, subs, wt]
+
+theorem avg_cons (u v : Nat) (x : α) (X : List α) (f : List α → Nat) :
+    avg u v (x :: X) f = (v - u) * avg u v X f + u * avg u v X (fun W => f (x :: W)) := by
+  unfold avg
+  rw [subs, List.map_append, List.sum_append, List.map_map, sum_scale, sum_scale]
+  congr 1
+  · apply congrArg List.sum
+    apply List.map_congr_left
+    intro W hw
+    have h := (subs_sublist hw).length_le
+    rw [wt, wt, List.length_cons, show X.length + 1 - W.length = X.length - W.length + 1 by omega,
+      Nat.pow_succ']
+    ac_rfl
+  · apply congrArg List.sum
+    apply List.map_congr_left
+    intro W _
+    rw [Function.comp_apply, wt, wt, List.length_cons, List.length_cons,
+      Nat.succ_sub_succ_eq_sub, Nat.pow_succ']
+    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
+
+theorem avg_const {u v : Nat} (hu : u ≤ v) (X : List α) (c : Nat) :
+    avg u v X (fun _ => c) = v ^ X.length * c := by
+  induction X with
+  | nil => simp [avg_nil]
+  | cons x X ih =>
+    rw [avg_cons, ih, ← Nat.add_mul, Nat.sub_add_cancel hu,
+      List.length_cons, Nat.pow_succ', Nat.mul_assoc]
+
+theorem avg_full (v : Nat) (X : List α) (f : List α → Nat) :
+    avg v v X f = v ^ X.length * f X := by
+  induction X generalizing f with
+  | nil => simp [avg_nil]
+  | cons x X ih =>
+    rw [avg_cons, Nat.sub_self, Nat.zero_mul, Nat.zero_add, ih,
+      List.length_cons, Nat.pow_succ', Nat.mul_assoc]
+
+theorem avg_add (u v : Nat) (X : List α) (f g : List α → Nat) :
+    avg u v X (fun W => f W + g W) = avg u v X f + avg u v X g := by
+  induction X generalizing f g with
+  | nil => simp [avg_nil]
+  | cons x X ih =>
+    rw [avg_cons, avg_cons u v x X f, avg_cons u v x X g, ih,
+      ih (fun W => f (x :: W)) (fun W => g (x :: W)), Nat.mul_add, Nat.mul_add,
+      Nat.add_add_add_comm]
+
+theorem avg_mul_left (u v : Nat) (X : List α) (c : Nat) (f : List α → Nat) :
+    avg u v X (fun W => c * f W) = c * avg u v X f := by
+  unfold avg
+  rw [sum_scale]
+  apply congrArg List.sum
+  exact List.map_congr_left fun W _ => Nat.mul_left_comm _ _ _
+
+theorem avg_mul (u v : Nat) (X : List α) (c : Nat) (f : List α → Nat) :
+    avg u v X (fun W => f W * c) = avg u v X f * c := by
+  rw [Nat.mul_comm _ c, ← avg_mul_left]
+  exact congrArg (avg u v X) (funext fun W => Nat.mul_comm _ _)
+
+theorem avg_congr {u v : Nat} {X : List α} {f g : List α → Nat}
+    (h : ∀ W ∈ subs X, f W = g W) : avg u v X f = avg u v X g := by
+  apply congrArg List.sum
+  exact List.map_congr_left fun W hw => congrArg (Nat.mul _) (h W hw)
+
+theorem avg_mono {u v : Nat} {X : List α} {f g : List α → Nat}
+    (h : ∀ W ∈ subs X, f W ≤ g W) : avg u v X f ≤ avg u v X g := by
+  unfold avg
+  generalize subs X = L at *
+  induction L with
+  | nil => exact Nat.le_refl _
+  | cons W L ih =>
+    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
+    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h W List.mem_cons_self))
+      (ih fun U hu => h U (List.mem_cons_of_mem W hu))
+
+def miss [DecidableEq α] (T W : List α) : Nat :=
+  if T.any fun x => decide (x ∈ W) then 0 else 1
+
+theorem miss_zero [DecidableEq α] {T W : List α} :
+    miss T W = 0 ↔ ∃ x ∈ T, x ∈ W := by
+  simp [miss, List.any_eq_true]
+
+theorem miss_one [DecidableEq α] {T W : List α} :
+    miss T W = 1 ↔ ∀ x ∈ T, x ∉ W := by
+  simp [miss, List.any_eq_true]
+
+private theorem miss_ext [DecidableEq α] {T W U Z : List α}
+    (h : (∃ x ∈ T, x ∈ W) ↔ (∃ x ∈ U, x ∈ Z)) : miss T W = miss U Z := by
+  by_cases e : ∃ x ∈ T, x ∈ W
+  · rw [miss_zero.mpr e, miss_zero.mpr (h.mp e)]
+  · have he : ¬∃ x ∈ U, x ∈ Z := fun w => e (h.mpr w)
+    rw [miss_one.mpr (fun x hx hxw => e ⟨x, hx, hxw⟩),
+      miss_one.mpr (fun x hx hxz => he ⟨x, hx, hxz⟩)]
+
+theorem miss_count [DecidableEq α] {u v : Nat} (hu : u ≤ v)
+    {X T : List α} (hx : X.Nodup) (ht : T.Nodup) (hs : T ⊆ X) :
+    avg u v X (miss T) = (v - u)^T.length * v^(X.length - T.length) := by
+  induction X generalizing T with
+  | nil =>
+    have he : T = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
+      (ht.length_le_of_subset hs))
+    rw [he, avg_nil]
+    simp [miss]
+  | cons x X ih =>
+    obtain ⟨hn, hx⟩ := List.nodup_cons.mp hx
+    rw [avg_cons, List.length_cons]
+    by_cases h : x ∈ T
+    · have hl : 0 < T.length := List.length_pos_of_mem h
+      have hs' : T.erase x ⊆ X := by
+        intro y hy
+        rcases List.mem_cons.mp (hs (List.mem_of_mem_erase hy)) with eq | mem
+        · subst y
+          exact False.elim (ht.not_mem_erase hy)
+        · exact mem
+      have hz : (fun W => miss T (x :: W)) = (fun _ => 0) := by
+        funext W
+        exact miss_zero.mpr ⟨x, h, List.mem_cons_self⟩
+      have he : avg u v X (miss T) = avg u v X (miss (T.erase x)) := by
+        apply avg_congr
+        intro W hw
+        have hnot : x ∉ W := fun hmem => hn ((subs_sublist hw).subset hmem)
+        apply miss_ext
+        constructor
+        · rintro ⟨y, hy, hyw⟩
+          refine ⟨y, (List.mem_erase_of_ne ?_).mpr hy, hyw⟩
+          intro eq
+          subst y
+          exact hnot hyw
+        · rintro ⟨y, hy, hyw⟩
+          exact ⟨y, List.mem_of_mem_erase hy, hyw⟩
+      rw [hz, avg_const hu X 0, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, he,
+        ih hx (ht.erase x) hs', List.length_erase_of_mem h,
+        show X.length - (T.length - 1) = X.length + 1 - T.length by omega,
+        ← Nat.mul_assoc, ← Nat.pow_succ', show (T.length - 1).succ = T.length by omega]
+    · have hs' : T ⊆ X := by
+        intro y hy
+        rcases List.mem_cons.mp (hs hy) with eq | mem
+        · subst y
+          exact False.elim (h hy)
+        · exact mem
+      have hl := ht.length_le_of_subset hs'
+      have he : (fun W => miss T (x :: W)) = miss T := by
+        funext W
+        apply miss_ext
+        constructor
+        · rintro ⟨y, hy, hm⟩
+          rcases List.mem_cons.mp hm with eq | mem
+          · subst y
+            exact False.elim (h hy)
+          · exact ⟨y, hy, mem⟩
+        · rintro ⟨y, hy, hm⟩
+          exact ⟨y, hy, List.mem_cons_of_mem x hm⟩
+      rw [he, ← Nat.add_mul, Nat.sub_add_cancel hu, ih hx ht hs',
+        show X.length + 1 - T.length = X.length - T.length + 1 by omega, Nat.pow_succ']
+      exact Nat.mul_left_comm _ _ _
+
+private theorem prepend_subset {A B : List α} {x : α} (h : A ⊆ B) :
+    x :: A ⊆ x :: B := by
+  intro y hy
+  rcases List.mem_cons.mp hy with eq | mem
+  · exact List.mem_cons.mpr (.inl eq)
+  · exact List.mem_cons.mpr (.inr (h mem))
+
+/-- The union of two independent product samples is again a product
+sample, with miss numerator (v-u)(z-w) at denominator vz. -/
+theorem avg_union {u v w z : Nat} (hu : u ≤ v) (hw : w ≤ z)
+    (X : List α) (f : List α → Nat)
+    (he : ∀ A B, A ⊆ B → B ⊆ A → f A = f B) :
+    avg u v X (fun W => avg w z X (fun U => f (W ++ U))) =
+      avg ((v-u)*w + u*z) (v*z) X f := by
+  induction X generalizing f with
+  | nil => simp [avg_nil]
+  | cons x X ih =>
+    let g := fun W : List α => f (x :: W)
+    have hg : ∀ A B, A ⊆ B → B ⊆ A → g A = g B := fun A B h1 h2 =>
+      he _ _ (prepend_subset h1) (prepend_subset h2)
+    have h1 (W U : List α) : f (W ++ x :: U) = f (x :: (W ++ U)) := by
+      apply he <;> intro y hy <;> simp only [List.mem_append, List.mem_cons] at * <;> grind
+    have h2 (W U : List α) : f (x :: (W ++ x :: U)) = f (x :: (W ++ U)) := by
+      apply he <;> intro y hy <;> simp only [List.mem_append, List.mem_cons] at * <;> grind
+    have hmiss : v*z - ((v-u)*w + u*z) = (v-u)*(z-w) := by
+      have ht : (v-u)*(z-w) + ((v-u)*w + u*z) = v*z := by
+        rw [← Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hw, ← Nat.add_mul,
+          Nat.sub_add_cancel hu]
+      exact Nat.sub_eq_of_eq_add ht.symm
+    simp only [avg_cons, List.cons_append, avg_add, avg_mul_left]
+    simp only [h1, h2]
+    rw [ih f he, ih (fun W => f (x :: W)) hg, hmiss]
+    rw [← Nat.add_mul, Nat.sub_add_cancel hu]
+    have hzw : z - w + w = z := Nat.sub_add_cancel hw
+    have huv : v - u + u = v := Nat.sub_add_cancel hu
+    grind only
+
+/-- Increasing the Bernoulli parameter reduces the mean of a decreasing
+function. The denominators on the two sides need not coincide. -/
+theorem avg_decreasing {u v P Q : Nat}
+    (hu : u ≤ v) (hP : P ≤ Q) (hp : u * Q ≤ P * v)
+    (X : List α) (f : List α → Nat) (hf : ∀ A B, A ⊆ B → f B ≤ f A) :
+    v^X.length * avg P Q X f ≤ Q^X.length * avg u v X f := by
+  induction X generalizing f with
+  | nil => simp [avg_nil]
+  | cons x X ih =>
+    let g := fun W : List α => f (x :: W)
+    have hg : ∀ A B, A ⊆ B → g B ≤ g A :=
+      fun A B h => hf _ _ (prepend_subset h)
+    have hle : avg u v X g ≤ avg u v X f :=
+      avg_mono fun W _ => hf _ _ (List.subset_cons_of_subset x (List.Subset.refl W))
+    have h1 : v * (Q-P) ≤ Q * (v-u) := by
+      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm v Q, Nat.mul_comm v P, Nat.mul_comm Q u]
+      exact Nat.sub_le_sub_left hp _
+    have h2 : v * ((Q-P) * avg u v X f + P * avg u v X g) ≤
+        Q * ((v-u) * avg u v X f + u * avg u v X g) := by
+      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
+      rw [hr, Nat.mul_add (Q-P), Nat.mul_add (v-u), Nat.add_right_comm, Nat.add_right_comm _ _ (u * _),
+        ← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel hu, Nat.sub_add_cancel hP,
+        Nat.mul_add, Nat.mul_add, Nat.mul_left_comm v Q, ← Nat.mul_assoc v (Q-P),
+        ← Nat.mul_assoc Q (v-u)]
+      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h1) _
+    rw [List.length_cons, Nat.pow_succ', Nat.pow_succ', avg_cons, avg_cons u v]
+    calc
+      _ = v * ((Q-P) * (v^X.length * avg P Q X f) + P * (v^X.length * avg P Q X g)) := by
+        rw [Nat.mul_assoc, Nat.mul_add (v ^ _), Nat.mul_left_comm (v ^ _) (Q-P),
+          Nat.mul_left_comm (v ^ _) P]
+      _ ≤ v * ((Q-P) * (Q^X.length * avg u v X f) + P * (Q^X.length * avg u v X g)) :=
+        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (ih f hf))
+          (Nat.mul_le_mul_left _ (ih g hg)))
+      _ = Q^X.length * (v * ((Q-P) * avg u v X f + P * avg u v X g)) := by
+        rw [Nat.mul_left_comm (Q-P), Nat.mul_left_comm P, ← Nat.mul_add,
+          Nat.mul_left_comm v]
+      _ ≤ Q^X.length * (Q * ((v-u) * avg u v X f + u * avg u v X g)) :=
+        Nat.mul_le_mul_left _ h2
+      _ = _ := by rw [Nat.mul_left_comm (Q ^ _) Q, Nat.mul_assoc]
+
+/-- Spend one round, then spend the residual budget on the remaining
+sample. Taking their union can only increase a decreasing event's count
+relative to a single sample at the combined rate, after normalization. -/
+theorem coupling_step {u v w z P Q : Nat} (hu : u ≤ v) (hw : w ≤ z)
+    (hP : P ≤ Q) (hp : (u*z + w*v)*Q ≤ P*(v*z))
+    (X : List α) (f : List α → Nat) (hf : ∀ A B, A ⊆ B → f B ≤ f A) :
+    v^X.length * z^X.length * avg P Q X f ≤
+      Q^X.length * avg u v X (fun W => avg w z X (fun U => f (W ++ U))) := by
+  rw [avg_union hu hw X f (fun A B h h' => Nat.le_antisymm (hf B A h') (hf A B h)),
+    ← Nat.mul_pow]
+  apply avg_decreasing _ hP _ X f hf
+  · apply Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _)
+    rw [← Nat.add_mul, Nat.sub_add_cancel hu]
+    exact Nat.le_refl _
+  · apply Nat.le_trans _ hp
+    apply Nat.mul_le_mul_right
+    rw [Nat.add_comm, Nat.mul_comm w]
+    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
+
+end RobustSunflowerC6.Sampling
+
+/- Section 12. BridgeBase -/
+set_option autoImplicit false
+namespace RobustSunflowerC6.Bridge
+
+open Sampling
+
+variable {α : Type} [DecidableEq α]
+
+def fail (H : List (List α)) (W : List α) : Nat :=
+  if H.any (fun E => decide (E ⊆ W)) then 0 else 1
+
+def mass (a b d : Nat) (U : List (List α)) : Nat :=
+  (U.map fun Y => a^Y.length * b^(d-Y.length)).sum
+
+def Rich (a b d w M : Nat) (H : List (List α)) : Prop :=
+  ∀ U : List (List α), Covers U H → (∀ Y ∈ U, Y.Nodup ∧ Y.length ≤ d) →
+    w * b^d ≤ M * mass a b d U
+
+def Bounded (X : List α) (H : List (List α)) (n : Nat) : Prop :=
+  ∀ S ∈ H, S.Nodup ∧ S.length ≤ n ∧ S ⊆ X
+
+end RobustSunflowerC6.Bridge
+
+/- Section 13. Single -/
+/- Singleton supply and the terminal phase for a rich family. -/
+set_option autoImplicit false
+
+namespace RobustSunflowerC6.Bridge
+
+open Sampling
+
+/-- An exact reciprocal bound on the all-miss probability. -/
+theorem reciprocal_miss {u v : Nat} (hu : u ≤ v) (m : Nat) :
+    (v + m*u) * (v-u)^m ≤ v * v^m := by
+  induction m with
+  | zero => simp
+  | succ m ih =>
+    have h : (v + m.succ*u) * (v-u) ≤ v * (v + m*u) := by
+      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_mul, Nat.mul_comm (v + m*u)]
+      have h' := Nat.mul_le_mul_left u (show v-u ≤ v + m*u by omega)
+      apply Nat.le_trans (Nat.add_le_add_left h' _)
+      rw [← Nat.add_mul, Nat.sub_add_cancel hu]
+      exact Nat.le_refl _
+    rw [Nat.pow_succ' (m := v-u), ← Nat.mul_assoc, Nat.pow_succ' (m := v)]
+    apply Nat.le_trans (Nat.mul_le_mul_right _ h)
+    rw [Nat.mul_assoc]
+    exact Nat.mul_le_mul_left _ ih
+
+/-- A single sample at rate t*u/v misses each target no more often
+than t independent samples at rate u/v. -/
+theorem split_miss {u v t : Nat} (hu : t*u ≤ v) :
+    (v-t*u) * v^t ≤ v * (v-u)^t := by
+  induction t with
+  | zero => simp
+  | succ t ih =>
+    rw [Nat.succ_mul] at hu ⊢
+    have h : (v-(t*u+u))*v ≤ (v-t*u)*(v-u) := by
+      rw [Nat.sub_mul, Nat.mul_sub, Nat.sub_mul, Nat.add_mul, Nat.sub_add_eq]
+      exact Nat.sub_le_sub_left (by rw [Nat.mul_comm u]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
+    rw [Nat.pow_succ' (m := v), ← Nat.mul_assoc, Nat.pow_succ]
+    apply Nat.le_trans (Nat.mul_le_mul_right _ h)
+    rw [Nat.mul_right_comm, ← Nat.mul_assoc v]
+    exact Nat.mul_le_mul_right _ (ih (by omega))
+
+private theorem contract_miss {u v m t g h : Nat} (hv : 0 < v)
+    (hu : t*u ≤ v) (_hg : h ≤ g) (hp : (g-h)*v ≤ h*m*u) :
+    g^t * (v-t*u)^m ≤ h^t * v^m := by
+  by_cases ht : t = 0
+  · simp [ht]
+  have hu' : u ≤ v := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < t)) hu
+  have hg' : g*v ≤ h*(v+m*u) := by
+    rw [Nat.sub_mul, Nat.mul_assoc] at hp
+    rw [Nat.mul_add]
+    omega
+  have hc : g*(v-u)^m ≤ h*v^m := by
+    apply Nat.le_of_mul_le_mul_left _ hv
+    rw [Nat.mul_left_comm v g, Nat.mul_left_comm v h, ← Nat.mul_assoc g]
+    apply Nat.le_trans (Nat.mul_le_mul_right _ hg')
+    rw [Nat.mul_assoc]
+    exact Nat.mul_le_mul_left _ (reciprocal_miss hu' _)
+  have hsplit := Nat.pow_le_pow_left (split_miss hu) m
+  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm t m, Nat.pow_mul v,
+    ← Nat.pow_mul (v-u), Nat.mul_comm t m, Nat.pow_mul (v-u)] at hsplit
+  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := t) (Nat.pow_pos (n := m) hv))
+  calc
+    _ = g^t * ((v-t*u)^m * (v^m)^t) := Nat.mul_assoc _ _ _
+    _ ≤ g^t * (v^m * ((v-u)^m)^t) := Nat.mul_le_mul_left _ hsplit
+    _ = (g * (v-u)^m)^t * v^m := by rw [Nat.mul_pow]; ac_rfl
+    _ ≤ (h*v^m)^t * v^m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
+    _ = _ := by rw [Nat.mul_pow]; ac_rfl
+
+variable {α : Type} [DecidableEq α]
+
+theorem fail_zero {H : List (List α)} {W : List α} :
+    fail H W = 0 ↔ ∃ S ∈ H, S ⊆ W := by
+  simp [fail, List.any_eq_true]
+
+theorem fail_one {H : List (List α)} {W : List α} :
+    fail H W = 1 ↔ ∀ S ∈ H, ¬ S ⊆ W := by
+  simp [fail, List.any_eq_true]
+
+theorem fail_mono (H : List (List α)) (A B : List α) (h : A ⊆ B) :
+    fail H B ≤ fail H A := by
+  by_cases ha : ∃ S ∈ H, S ⊆ A
+  · obtain ⟨S, hs, ht⟩ := ha
+    rw [fail_zero.mpr ⟨S, hs, ht.trans h⟩]
+    exact Nat.zero_le _
+  · rw [fail_one.mpr (fun S hs ht => ha ⟨S, hs, ht⟩)]
+    unfold fail
+    split <;> decide
+
+omit [DecidableEq α] in
+private theorem target_mass (a b d : Nat) (T : List α) :
+    mass a b d (T.map fun x => [x]) = T.length * (a*b^(d-1)) := by
+  induction T with
+  | nil => simp [mass]
+  | cons x xs ih =>
+    unfold mass at *
+    rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.length_singleton,
+      List.length_cons, Nat.pow_one, Nat.succ_mul, Nat.add_comm]
+
+theorem single_supply {a b d w M u v : Nat} {X : List α} {H : List (List α)}
+    (hx : X.Nodup) (hH : Bounded X H 1) (hr : Rich a b d w M H)
+    (hd : 0 < d) (hb : 0 < b) (hu : u ≤ v) :
+    avg u v X (fail H) = 0 ∨ ∃ m ≤ X.length,
+      w*b ≤ M*m*a ∧ avg u v X (fail H) = (v-u)^m * v^(X.length-m) := by
+  by_cases h0 : [] ∈ H
+  · left
+    have he : fail H = fun _ => 0 := funext fun _ => fail_zero.mpr ⟨[], h0, List.nil_subset _⟩
+    rw [he, avg_const hu, Nat.mul_zero]
+  have hs (S : List α) (h : S ∈ H) : ∃ x, S = [x] := by
+    have hne : S ≠ [] := fun he => h0 (he ▸ h)
+    have hpos := List.length_pos_iff.mpr hne
+    have hle := (hH S h).2.1
+    exact List.length_eq_one_iff.mp (by omega)
+  let T := X.filter fun x => decide ([x] ∈ H)
+  have ht : T.Sublist X := List.filter_sublist
+  have hmem (x : α) : x ∈ T ↔ [x] ∈ H := by
+    constructor
+    · exact fun h => of_decide_eq_true (List.mem_filter.mp h).2
+    · intro h
+      exact List.mem_filter.mpr ⟨(hH _ h).2.2 List.mem_cons_self, decide_eq_true h⟩
+  have he : fail H = miss T := by
+    funext W
+    by_cases h : ∃ S ∈ H, S ⊆ W
+    · obtain ⟨S, hS, hSW⟩ := h
+      obtain ⟨x, rfl⟩ := hs S hS
+      rw [fail_zero.mpr ⟨_, hS, hSW⟩, miss_zero.mpr ⟨x, (hmem _).mpr hS, hSW List.mem_cons_self⟩]
+    · rw [fail_one.mpr (fun S hS hSW => h ⟨S, hS, hSW⟩)]
+      exact (miss_one.mpr fun x hx hW => h ⟨[x], (hmem _).mp hx, List.cons_subset.mpr ⟨hW, List.nil_subset _⟩⟩).symm
+  refine Or.inr ⟨T.length, ht.length_le, ?_, by rw [he]; exact miss_count hu hx (ht.nodup hx) ht.subset⟩
+  have hc := hr (T.map fun x => [x]) (by
+    intro S hS
+    obtain ⟨x, rfl⟩ := hs S hS
+    exact ⟨[x], List.mem_map.mpr ⟨x, (hmem _).mpr hS, rfl⟩, List.Subset.refl _⟩) (by
+    intro S hS
+    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hS
+    simp
+    exact hd)
+  rw [target_mass, show b^d = b * b^(d-1) by
+    rw [← Nat.pow_succ', show (d-1).succ = d by omega]] at hc
+  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := d-1) hb)
+  simpa only [Nat.mul_assoc] using hc
+
+/-- Sufficient budget for geometric contraction in the terminal phase. -/
+theorem single_bound {a b d w M u v t g h : Nat} {X : List α} {H : List (List α)}
+    (hx : X.Nodup) (hH : Bounded X H 1) (hr : Rich a b d w M H)
+    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (hv : 0 < v)
+    (hu : t*u ≤ v) (_hh : 0 < h) (hg : h ≤ g) (hp : (g-h)*M*a*v ≤ h*w*b*u) :
+    g^t * avg (t*u) v X (fail H) ≤ h^t * v^X.length := by
+  rcases single_supply hx hH hr hd hb hu with he | ⟨m, hm, hs, he⟩
+  · rw [he, Nat.mul_zero]
+    exact Nat.zero_le _
+  have hscale : (g-h)*v ≤ h*m*u := by
+    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hM ha)
+    calc
+      _ = (g-h)*M*a*v := by ac_rfl
+      _ ≤ h*w*b*u := hp
+      _ = h*(w*b)*u := by rw [Nat.mul_assoc h w]
+      _ ≤ h*(M*m*a)*u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
+      _ = _ := by ac_rfl
+  rw [he, ← Nat.mul_assoc]
+  apply Nat.le_trans (Nat.mul_le_mul_right _ (contract_miss hv hu hg hscale))
+  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hm]
+  exact Nat.le_refl _
+
+/-- For error tolerances of at least one half, an arbitrarily small
+positive Bernoulli budget suffices as the tolerance approaches one. -/
+theorem single_small {a b d u v e f : Nat} {X : List α} {H : List (List α)}
+    (hx : X.Nodup) (hH : Bounded X H 1) (hr : Rich a b d 1 1 H)
+    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) (hu : u ≤ v)
+    (he : 0 < e) (hef : e < f) (hf : f ≤ 2*e) (hp : 3*(f-e)*a*v ≤ f*b*u) :
+    f * avg u v X (fail H) < e * v^X.length := by
+  rcases single_supply hx hH hr hd hb hu with hz | ⟨m, hm, hs, hz⟩
+  · rw [hz, Nat.mul_zero]
+    exact Nat.mul_pos he (Nat.pow_pos hv)
+  rw [Nat.one_mul, Nat.one_mul] at hs
+  have hscale : 3*((f-e)*v) ≤ 2*(e*(m*u)) := by
+    apply Nat.le_of_mul_le_mul_right _ ha
+    calc
+      _ = 3*(f-e)*a*v := by ac_rfl
+      _ ≤ f*b*u := hp
+      _ ≤ 2*e*(m*a)*u := Nat.mul_le_mul_right _ (Nat.mul_le_mul hf hs)
+      _ = _ := by ac_rfl
+  have h1 : f*v < e*(v+m*u) := by
+    have hle := Nat.mul_lt_mul_of_pos_right hef hv
+    rw [Nat.sub_mul] at hscale
+    rw [Nat.mul_add]
+    omega
+  have h2 : f*(v-u)^m < e*v^m := by
+    apply Nat.lt_of_mul_lt_mul_left (a := v+m*u)
+    calc
+      _ = f*((v+m*u)*(v-u)^m) := Nat.mul_left_comm _ _ _
+      _ ≤ f*(v*v^m) := Nat.mul_le_mul_left _ (reciprocal_miss hu m)
+      _ = f*v*v^m := (Nat.mul_assoc _ _ _).symm
+      _ < e*(v+m*u)*v^m := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos hv)
+      _ = _ := by ac_rfl
+  rw [hz, ← Nat.mul_assoc, show v^X.length = v^m * v^(X.length-m) by
+    rw [← Nat.pow_add, Nat.add_sub_of_le hm], ← Nat.mul_assoc]
+  exact Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos hv)
+
+private theorem bernoulli_lower {e f : Nat} (hef : e ≤ f) (r : Nat) :
+    (e + r*(f-e)) * e^r ≤ e * f^r := by
+  induction r with
+  | zero => simp
+  | succ r ih =>
+    have hs : (e + r.succ*(f-e)) * e ≤ (e + r*(f-e)) * f := by
+      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_mul, Nat.mul_comm (f-e)]
+      apply Nat.le_trans (Nat.add_le_add_left
+        (Nat.mul_le_mul_right (f-e) (Nat.le_add_right e (r*(f-e)))) _)
+      rw [← Nat.mul_add, Nat.add_sub_of_le hef]
+      exact Nat.le_refl _
+    rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.pow_succ]
+    apply Nat.le_trans (Nat.mul_le_mul_right _ hs)
+    rw [Nat.mul_right_comm, ← Nat.mul_assoc e]
+    exact Nat.mul_le_mul_right _ ih
+
+/-- Integer logarithmic comparison. If 2^m ≥ (f/e)^n then
+n*(f-e) ≤ m*f, including the range where floor(log₂(f/e)) vanishes. -/
+theorem log_linear {m n e f : Nat} (he : 0 < e) (hef : e < f)
+    (hl : 2^m * e^n ≥ f^n) : n*(f-e) ≤ m*f := by
+  let r := e/(f-e) + 1
+  have hr : e < r*(f-e) := (Nat.div_lt_iff_lt_mul (by omega : 0 < f-e)).mp (Nat.lt_succ_self _)
+  have hr' : r*(f-e) ≤ f := by
+    dsimp only [r]
+    rw [Nat.succ_mul]
+    have h := Nat.div_mul_le_self e (f-e)
+    omega
+  have hb : 2*e^r ≤ f^r := by
+    apply Nat.le_of_mul_le_mul_left _ he
+    rw [← Nat.mul_assoc]
+    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : e*2 ≤ e + r*(f-e)))
+      (bernoulli_lower (Nat.le_of_lt hef) r)
+  have hle : n ≤ m*r := by
+    apply Nat.le_of_not_gt
+    intro hn
+    have hk : 0 < n-m*r := by omega
+    have hp := Nat.pow_le_pow_left hb m
+    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm r m] at hp
+    apply Nat.not_lt_of_ge hl
+    calc
+      _ = 2^m * e^(m*r) * e^(n-m*r) := by
+        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hn)]
+      _ ≤ f^(m*r) * e^(n-m*r) := Nat.mul_le_mul_right _ hp
+      _ < f^(m*r) * f^(n-m*r) := Nat.mul_lt_mul_of_pos_left
+        (Nat.pow_lt_pow_left hef (Nat.ne_of_gt hk)) (Nat.pow_pos (Nat.lt_trans he hef))
+      _ = _ := by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hn)]
+  apply Nat.le_trans (Nat.mul_le_mul_right _ hle)
+  rw [Nat.mul_assoc]
+  exact Nat.mul_le_mul_left _ hr'
+
+theorem single_log {a b P Q e f : Nat} (he : 0 < e) (hef : e < f)
+    (hl : 2^(P*b*2) * e^(9*Q*a) ≥ f^(9*Q*a)) : 3*(f-e)*a*Q ≤ f*b*P := by
+  have h := log_linear he hef hl
+  rw [show 9*Q*a*(f-e) = 9*((f-e)*a*Q) by ac_rfl,
+    show P*b*2*f = 2*(f*b*P) by ac_rfl] at h
+  rw [Nat.mul_assoc 3, Nat.mul_assoc 3]
+  omega
+
+end RobustSunflowerC6.Bridge
+
+/- Section 14. Fragment -/
+/-
+Count fragments by decoding a pair (Z,Y) as the round W = Z minus Y.
+For a fixed Z only sublists of the first edge contained in Z are used.
+The first-edge rule is stable when unused vertices of Z are deleted.
+-/
+set_option autoImplicit false
+
+namespace RobustSunflowerC6.Tail
+
+open Sampling
+
+def lossAt (r s n j : Nat) : Nat :=
+  ((List.range (n+1)).map fun t =>
+    if j < t then choose n t * s^t * r^(n-t) else 0).sum
+
+variable {α : Type} [DecidableEq α]
+
+private def codes (Z : List α) : List (List α) → List (List α)
+  | [] => []
+  | E :: H => if E ⊆ Z then subs E else codes Z H
+
+private def dropSet (Z Y : List α) := Z.filter fun x => decide (x ∉ Y)
+
+def frags (X : List α) (H : List (List α)) (W : List α) : List (List α) :=
+  (subs X).flatMap fun Z => (codes Z H).filter fun Y => decide (dropSet Z Y = W)
+
+variable {X W Y Z : List α} {H : List (List α)} {n : Nat}
+
+private theorem codes_spec (h : Y ∈ codes Z H) : ∃ E ∈ H, E ⊆ Z ∧ Y.Sublist E := by
+  induction H with
+  | nil => simp [codes] at h
+  | cons E H ih =>
+    rw [codes] at h
+    split at h
+    · exact ⟨E, List.mem_cons_self, by assumption, subs_sublist h⟩
+    · obtain ⟨T, ht, htz, hyt⟩ := ih h
+      exact ⟨T, List.mem_cons_of_mem _ ht, htz, hyt⟩
+
+theorem frags_spec (hH : ∀ S ∈ H, S.Nodup ∧ S.length ≤ n ∧ S ⊆ X)
+    (hy : Y ∈ frags X H W) :
+    Y.Nodup ∧ Y.length ≤ n ∧ Y ⊆ X ∧ ∃ E ∈ H, E ⊆ W ++ Y := by
+  obtain ⟨Z, _, hm⟩ := List.mem_flatMap.mp hy
+  obtain ⟨hc, he⟩ := List.mem_filter.mp hm
+  obtain ⟨E, h, hez, hye⟩ := codes_spec hc
+  obtain ⟨hnd, hle, hsub⟩ := hH E h
+  refine ⟨hye.nodup hnd, Nat.le_trans hye.length_le hle,
+    fun _ hx => hsub (hye.subset hx), E, h, ?_⟩
+  rw [← of_decide_eq_true he]
+  intro x hx
+  apply List.mem_append.mpr
+  by_cases hxy : x ∈ Y
+  · exact Or.inr hxy
+  · exact Or.inl (List.mem_filter.mpr ⟨hez hx, decide_eq_true hxy⟩)
+
+private theorem recover_round (hx : X.Nodup) (hw : W ∈ subs X)
+    (hdis : ∀ x ∈ Y, x ∉ W) :
+    dropSet (X.filter fun x => decide (x ∈ W ++ Y)) Y = W := by
+  have hf : (X.filter fun x => decide (x ∈ W)) = W := by
+    have hsub : W.Sublist (X.filter fun x => decide (x ∈ W)) :=
+      List.sublist_filter_iff.mpr ⟨W, subs_sublist hw,
+        (List.filter_eq_self.mpr fun _ h => decide_eq_true h).symm⟩
+    exact (hsub.eq_of_length_le ((List.filter_sublist.nodup hx).length_le_of_subset
+      fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)).symm
+  refine Eq.trans ?_ hf
+  rw [dropSet, List.filter_filter]
+  apply List.filter_congr
+  intro x _
+  by_cases h : x ∈ Y
+  · simp [h, hdis x h]
+  · simp [h]
+
+/-- Given S, restrict the first edge in W ∪ S to its part outside W.
+It stays first on W ∪ Y, so Y occurs in the decoder. -/
+theorem frags_cover (hx : X.Nodup) (hH : ∀ S ∈ H, S.Nodup ∧ S.length ≤ n ∧ S ⊆ X)
+    (hw : W ∈ subs X) : Covers (frags X H W) H := by
+  intro S hs
+  induction H with
+  | nil => simp at hs
+  | cons E H ih =>
+    by_cases h : E ⊆ W ++ S
+    · let Y := dropSet E W
+      let Z := X.filter fun x => decide (x ∈ W ++ Y)
+      have hdis : ∀ x ∈ Y, x ∉ W :=
+        fun _ hy => of_decide_eq_true (List.mem_filter.mp hy).2
+      have he : E ⊆ Z := by
+        intro x hxe
+        refine List.mem_filter.mpr ⟨(hH E List.mem_cons_self).2.2 hxe, decide_eq_true ?_⟩
+        apply List.mem_append.mpr
+        by_cases hxw : x ∈ W
+        · exact Or.inl hxw
+        · exact Or.inr (List.mem_filter.mpr ⟨hxe, decide_eq_true hxw⟩)
+      refine ⟨Y, List.mem_flatMap.mpr ⟨Z, sublist_subs List.filter_sublist,
+        List.mem_filter.mpr ⟨?_, decide_eq_true (recover_round hx hw hdis)⟩⟩, ?_⟩
+      · rw [codes, ite_eq_left he]
+        exact sublist_subs List.filter_sublist
+      · intro x hy
+        exact (List.mem_append.mp (h (List.mem_filter.mp hy).1)).resolve_left (hdis x hy)
+    · have hs' : S ∈ H := (List.mem_cons.mp hs).resolve_left fun he =>
+        h (fun _ hm => List.mem_append.mpr (Or.inr (he.symm ▸ hm)))
+      obtain ⟨T, ht, hts⟩ := ih (fun _ hv => hH _ (List.mem_cons_of_mem _ hv)) hs'
+      obtain ⟨U, hu, hm⟩ := List.mem_flatMap.mp ht
+      obtain ⟨hc, he⟩ := List.mem_filter.mp hm
+      have hn : ¬ E ⊆ U := by
+        intro heu
+        apply h
+        intro x hxe
+        apply List.mem_append.mpr
+        by_cases hxt : x ∈ T
+        · exact Or.inr (hts hxt)
+        · left
+          rw [← of_decide_eq_true he]
+          exact List.mem_filter.mpr ⟨heu hxe, decide_eq_true hxt⟩
+      refine ⟨T, List.mem_flatMap.mpr ⟨U, hu, List.mem_filter.mpr ⟨?_, he⟩⟩, hts⟩
+      rw [codes, ite_eq_right hn]
+      exact hc
+
+/-- All sublists of an m-edge counted by their lengths. -/
+private def bySize (m : Nat) (f : Nat → Nat) :=
+  ((List.range (m+1)).map fun i => choose m i * f i).sum
+
+private theorem bySize_succ (m : Nat) (f : Nat → Nat) :
+    bySize (m+1) f = bySize m f + bySize m (fun i => f (i+1)) := by
+  have h₀ : bySize m f = f 0 +
+      ((List.range m).map fun i => choose m (i+1) * f (i+1)).sum := by
+    simp only [bySize, List.range_succ_eq_map (n := m), List.map_cons, List.sum_cons,
+      choose_zero, Nat.one_mul, List.map_map, Function.comp_def]
+  have h₁ : bySize m (fun i => f (i+1)) =
+      ((List.range m).map fun i => choose m i * f (i+1)).sum + f (m+1) := by
+    simp only [bySize, List.range_succ (n := m), List.map_append, List.sum_append,
+      List.map_singleton, List.sum_singleton, choose_self, Nat.one_mul]
+  rw [h₀, h₁, bySize, List.range_succ_eq_map, List.map_cons, List.sum_cons,
+    choose_zero, Nat.one_mul, List.map_map, List.range_succ, List.map_append,
+    List.sum_append, List.map_singleton, List.sum_singleton, Function.comp_apply,
+    choose_self, Nat.one_mul]
+  have h :
+      (List.range m).map ((fun i => choose (m+1) i * f i) ∘ Nat.succ) =
+      (List.range m).map (fun i => choose m i * f (i+1) + choose m (i+1) * f (i+1)) := by
+    apply List.map_congr_left
+    intro i hi
+    rw [Function.comp_apply, pascal m i (List.mem_range.mp hi), Nat.add_mul]
+  rw [h, map_sum_add]
+  rw [show m.succ = m+1 by rfl]
+  ac_rfl
+
+private theorem bySize_mono {m l : Nat} (h : m ≤ l) (f : Nat → Nat) :
+    bySize m f ≤ bySize l f := by
+  induction h with
+  | refl => exact Nat.le_refl _
+  | step _ ih =>
+    rw [bySize_succ]
+    exact Nat.le_trans ih (Nat.le_add_right _ _)
+
+omit [DecidableEq α] in
+private theorem subs_bySize (E : List α) (f : Nat → Nat) :
+    ((subs E).map fun Y => f Y.length).sum = bySize E.length f := by
+  induction E generalizing f with
+  | nil => simp [subs, bySize, choose_zero]
+  | cons e E ih =>
+    rw [subs, List.map_append, List.sum_append, List.map_map, List.length_cons,
+      bySize_succ, ih, ← ih (fun i => f (i+1))]
+    rfl
+
+private theorem codes_bySize (hH : ∀ S ∈ H, S.Nodup ∧ S.length ≤ n ∧ S ⊆ X)
+    (Z : List α) (f : Nat → Nat) :
+    ((codes Z H).map fun Y => f Y.length).sum ≤ bySize n f := by
+  induction H with
+  | nil => exact Nat.zero_le _
+  | cons E H ih =>
+    rw [codes]
+    split
+    · rw [subs_bySize]
+      exact bySize_mono (hH E List.mem_cons_self).2.1 f
+    · exact ih fun _ h => hH _ (List.mem_cons_of_mem _ h)
+
+variable {u v r s a b d : Nat}
+
+private theorem dropSet_length (hz : Z.Nodup) (hy : Y.Nodup) (hs : Y ⊆ Z) :
+    (dropSet Z Y).length + Y.length = Z.length := by
+  have hn : (dropSet Z Y ++ Y).Nodup := by
+    refine List.nodup_append.mpr ⟨List.filter_sublist.nodup hz, hy, ?_⟩
+    intro x hx y hy hxy
+    exact of_decide_eq_true (List.mem_filter.mp hx).2 (hxy.symm ▸ hy)
+  rw [← List.length_append]
+  apply Nat.le_antisymm
+  · apply hn.length_le_of_subset
+    intro x hx
+    rcases List.mem_append.mp hx with h | h
+    · exact (List.mem_filter.mp h).1
+    · exact hs h
+  · apply hz.length_le_of_subset
+    intro x hx
+    apply List.mem_append.mpr
+    by_cases h : x ∈ Y
+    · exact Or.inr h
+    · exact Or.inl (List.mem_filter.mpr ⟨hx, decide_eq_true h⟩)
+
+/-- Exact change of Bernoulli weight, with no division at p = 1. -/
+private theorem weight_change (hx : X.Nodup) (hz : Z ∈ subs X)
+    (hy : Y.Nodup) (hs : Y ⊆ Z) (u v : Nat) :
+    wt u v X (dropSet Z Y) * u ^ Y.length = wt u v X Z * (v-u) ^ Y.length := by
+  have h := dropSet_length ((subs_sublist hz).nodup hx) hy hs
+  have hzx := (subs_sublist hz).length_le
+  rw [wt, wt, Nat.mul_right_comm, ← Nat.pow_add, h, Nat.mul_assoc,
+    ← Nat.pow_add, show X.length - (dropSet Z Y).length = X.length - Z.length + Y.length by omega]
+
+private theorem weight_cost (hx : X.Nodup) (hz : Z ∈ subs X)
+    (hy : Y.Nodup) (hs : Y ⊆ Z) (hi : Y.length ≤ n) (hd : n ≤ d)
+    (hu : 0 < u) (hp : r*a*v ≤ s*b*u) :
+    r^n * (wt u v X (dropSet Z Y) * (a^Y.length * b^(d-Y.length))) ≤
+    wt u v X Z * ((s^Y.length * r^(n-Y.length)) * b^d) := by
+  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := Y.length) hu)
+  have h : (r*a*(v-u))^Y.length ≤ (s*b*u)^Y.length :=
+    Nat.pow_le_pow_left (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hp) _
+  calc
+    _ = (wt u v X (dropSet Z Y) * u^Y.length) * (r*a)^Y.length *
+        r^(n-Y.length) * b^(d-Y.length) := by
+      rw [Nat.mul_pow r, show r^n = r^Y.length * r^(n-Y.length) by
+        rw [← Nat.pow_add, Nat.add_sub_of_le hi]]
+      ac_rfl
+    _ = wt u v X Z * (r*a*(v-u))^Y.length * r^(n-Y.length) * b^(d-Y.length) := by
+      rw [weight_change hx hz hy hs, Nat.mul_pow (r*a), Nat.mul_right_comm _ ((v-u)^Y.length),
+        Nat.mul_assoc (wt u v X Z)]
+    _ ≤ wt u v X Z * (s*b*u)^Y.length * r^(n-Y.length) * b^(d-Y.length) :=
+      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
+    _ = _ := by
+      rw [Nat.mul_pow (s*b), Nat.mul_pow s, show b^d = b^Y.length * b^(d-Y.length) by
+        rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_trans hi hd)]]
+      ac_rfl
+
+private theorem avg_delta (hx : X.Nodup) (U : List α) (c : Nat) :
+    avg u v X (fun W => if U = W then c else 0) ≤ wt u v X U * c := by
+  simp only [avg]
+  have hs := subs_nodup hx
+  generalize subs X = L at *
+  induction L with
+  | nil => exact Nat.zero_le _
+  | cons Z L ih =>
+    obtain ⟨hne, hnd⟩ := List.nodup_cons.mp hs
+    rw [List.map_cons, List.sum_cons]
+    by_cases h : U = Z
+    · subst Z
+      have hzero :
+          (L.map fun W => wt u v X W * (if U = W then c else 0)) = L.map (fun _ => 0) := by
+        apply List.map_congr_left
+        intro W hw
+        rw [ite_eq_right (fun (he : U = W) => hne (he.symm ▸ hw)), Nat.mul_zero]
+      have hsum (M : List (List α)) : (M.map fun _ => (0 : Nat)).sum = 0 := by
+        induction M with
+        | nil => rfl
+        | cons _ _ ih => simp [ih]
+      rw [ite_eq_left rfl, hzero, hsum, Nat.add_zero]
+      exact Nat.le_refl _
+    · rw [ite_eq_right h, Nat.mul_zero, Nat.zero_add]
+      exact ih hnd
+
+private theorem decoded_sum (hx : X.Nodup) (huv : u ≤ v)
+    (C : List (List α)) (f : List α → Nat) (g : Nat → Nat) (c : Nat)
+    (h : ∀ Y ∈ C, c * (wt u v X (dropSet Z Y) * f Y) ≤ wt u v X Z * g Y.length) :
+    c * avg u v X (fun W =>
+      ((C.filter fun Y => decide (dropSet Z Y = W)).map f).sum) ≤
+    wt u v X Z * (C.map fun Y => g Y.length).sum := by
+  induction C with
+  | nil => simp [avg_const huv]
+  | cons Y C ih =>
+    have he (W : List α) :
+        (((Y :: C).filter fun Y => decide (dropSet Z Y = W)).map f).sum =
+        (if dropSet Z Y = W then f Y else 0) +
+        ((C.filter fun Y => decide (dropSet Z Y = W)).map f).sum := by
+      by_cases h : dropSet Z Y = W <;> simp [h]
+    simp only [he, avg_add, Nat.mul_add, List.map_cons, List.sum_cons]
+    exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left _ (avg_delta hx _ _))
+      (h Y List.mem_cons_self)) (ih fun _ hy => h _ (List.mem_cons_of_mem _ hy))
+
+private theorem codes_hit (hH : ∀ S ∈ H, S.Nodup ∧ S.length ≤ n ∧ S ⊆ X)
+    (Z : List α) (f : Nat → Nat) :
+    ((codes Z H).map fun Y => f Y.length).sum ≤ (1 - Bridge.fail H Z) * bySize n f := by
+  by_cases h : ∃ E ∈ H, E ⊆ Z
+  · have hh : Bridge.fail H Z = 0 := by simpa [Bridge.fail, List.any_eq_true] using h
+    rw [hh, Nat.sub_zero, Nat.one_mul]
+    exact codes_bySize hH Z f
+  · have hem : codes Z H = [] := by
+      cases he : codes Z H with
+      | nil => rfl
+      | cons Y C =>
+        obtain ⟨E, hm, hs, _⟩ := codes_spec (show Y ∈ codes Z H by rw [he]; exact List.mem_cons_self)
+        exact False.elim (h ⟨E, hm, hs⟩)
+    rw [hem]
+    exact Nat.zero_le _
+
+private theorem avg_hit (X : List α) (H : List (List α)) (huv : u ≤ v) :
+    avg u v X (fun Z => 1 - Bridge.fail H Z) = v^X.length - avg u v X (Bridge.fail H) := by
+  have he : (fun Z : List α => 1 - Bridge.fail H Z + Bridge.fail H Z) = (fun _ => 1) := by
+    funext Z
+    unfold Bridge.fail
+    split <;> rfl
+  have h := congrArg (avg u v X) he
+  rw [avg_add, avg_const huv, Nat.mul_one] at h
+  exact Nat.eq_sub_of_add_eq h
+
+private theorem coded_bound (hx : X.Nodup)
+    (hH : ∀ S ∈ H, S.Nodup ∧ S.length ≤ n ∧ S ⊆ X) (huv : u ≤ v)
+    (f : List α → Nat) (g : Nat → Nat) (c : Nat)
+    (h : ∀ Z ∈ subs X, ∀ Y ∈ codes Z H,
+      c * (wt u v X (dropSet Z Y) * f Y) ≤ wt u v X Z * g Y.length) :
+    c * avg u v X (fun W => ((frags X H W).map f).sum) ≤
+      (v^X.length - avg u v X (Bridge.fail H)) * bySize n g := by
+  rw [← avg_hit X H huv, ← avg_mul]
+  have hb (L : List (List α)) (hl : L ⊆ subs X) :
+      c * avg u v X (fun W => ((L.flatMap fun Z =>
+        (codes Z H).filter fun Y => decide (dropSet Z Y = W)).map f).sum) ≤
+      (L.map fun Z => wt u v X Z * ((1 - Bridge.fail H Z) * bySize n g)).sum := by
+    induction L with
+    | nil => simp [avg_const huv]
+    | cons Z L ih =>
+      simp only [List.flatMap_cons, List.map_append, List.sum_append, avg_add,
+        Nat.mul_add, List.map_cons, List.sum_cons]
+      refine Nat.add_le_add ?_ (ih fun _ hz => hl (List.mem_cons_of_mem _ hz))
+      exact Nat.le_trans (decoded_sum hx huv _ _ _ _ (h Z (hl List.mem_cons_self)))
+        (Nat.mul_le_mul_left _ (codes_hit hH Z g))
+  exact hb _ (fun _ hz => hz)
+
+private theorem bySize_loss (r s n j c : Nat) :
+    bySize n (fun i => if j < i then (s^i * r^(n-i)) * c else 0) =
+    lossAt r s n j * c := by
+  unfold bySize lossAt
+  generalize List.range (n + 1) = L
+  induction L with
+  | nil => simp
+  | cons i L ih =>
+    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.add_mul, ih]
+    by_cases h : j < i <;> simp [h, Nat.mul_assoc]
+
+omit [DecidableEq α] in
+private theorem cost_filter (L : List (List α)) (j a b d : Nat) :
+    ((L.filter fun Y => decide (j < Y.length)).map fun Y => a^Y.length * b^(d-Y.length)).sum =
+    (L.map fun Y => if j < Y.length then a^Y.length * b^(d-Y.length) else 0).sum := by
+  induction L with
+  | nil => rfl
+  | cons Y L ih =>
+    by_cases h : j < Y.length <;> simp [h, ih]
+
+/-- The discarded q-cost is charged only to samples Z containing an edge.
+This preserves the one-round hit probability as a multiplier on the right. -/
+theorem fragment_moment_hit (hx : X.Nodup)
+    (hH : ∀ S ∈ H, S.Nodup ∧ S.length ≤ n ∧ S ⊆ X)
+    (hd : n ≤ d) (hu : 0 < u) (huv : u ≤ v) (hp : r*a*v ≤ s*b*u) (j : Nat) :
+    r^n * avg u v X (fun W => (((frags X H W).filter (fun Y => decide (j < Y.length))).map
+      fun Y => a^Y.length * b^(d-Y.length)).sum) ≤
+      (v^X.length - avg u v X (Bridge.fail H)) * lossAt r s n j * b^d := by
+  simp only [cost_filter]
+  rw [Nat.mul_assoc (v^X.length - _), ← bySize_loss]
+  apply coded_bound hx hH huv
+  intro Z hz Y hy
+  obtain ⟨E, he, hs, he'⟩ := codes_spec hy
+  obtain ⟨hnd, hlen, _⟩ := hH E he
+  split
+  · exact weight_cost hx hz (he'.nodup hnd) (fun _ h => hs (he'.subset h))
+      (Nat.le_trans he'.length_le hlen) hd hu hp
+  · simp
+
+/-- First moment of the discarded q-cost, for every integer cutoff j
+and round price r/s with u/v ≥ (r/s)(a/b). -/
+theorem fragment_moment (hx : X.Nodup)
+    (hH : ∀ S ∈ H, S.Nodup ∧ S.length ≤ n ∧ S ⊆ X)
+    (hd : n ≤ d) (hu : 0 < u) (huv : u ≤ v) (hp : r*a*v ≤ s*b*u) (j : Nat) :
+    r^n * avg u v X (fun W => (((frags X H W).filter (fun Y => decide (j < Y.length))).map
+      fun Y => a^Y.length * b^(d-Y.length)).sum) ≤ v^X.length * lossAt r s n j * b^d := by
+  exact Nat.le_trans (fragment_moment_hit hx hH hd hu huv hp j)
+    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
+
+end RobustSunflowerC6.Tail
+
+/- Section 15. Funding -/
+/- Transferring a lower bound on the cost of every cover through a real round. -/
+set_option autoImplicit false
+
+namespace RobustSunflowerC6.Bridge
+
+open Sampling Tail
+
+variable {α : Type} [DecidableEq α]
+variable {X W : List α} {H : List (List α)}
+variable {n j a b d w M y N : Nat}
+
+def keep (j : Nat) (G : List (List α)) := G.filter fun Y => decide (Y.length ≤ j)
+def dropCost (a b d j : Nat) (G : List (List α)) :=
+  mass a b d (G.filter fun Y => decide (j < Y.length))
+
+private theorem pos_sum {L : List Nat} {x : Nat} (h : x ∈ L) (hx : 0 < x) : 0 < L.sum := by
+  induction L with
+  | nil => contradiction
+  | cons z L ih =>
+    rw [List.sum_cons]
+    rcases List.mem_cons.mp h with h | h
+    · omega
+    · have := ih h
+      omega
+
+theorem loss_pos (h : j < n) : 0 < lossAt 9 2 n j := by
+  unfold lossAt
+  apply pos_sum (List.mem_map.mpr ⟨n, List.mem_range.mpr (Nat.lt_succ_self n), rfl⟩)
+  rw [ite_eq_left h, choose_self]
+  exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
+
+omit [DecidableEq α] in
+/-- The removed sets plus any cover of the kept fragments cover the old family. -/
+theorem lift_cost {G U : List (List α)}
+    (hr : Rich a b d w M H) (hc : Covers G H)
+    (hg : ∀ Y ∈ G, Y.Nodup ∧ Y.length ≤ d)
+    (hu : Covers U (keep j G)) (hb : ∀ Y ∈ U, Y.Nodup ∧ Y.length ≤ d) :
+    w * b^d ≤ M * (dropCost a b d j G + mass a b d U) := by
+  let B := G.filter fun Y => decide (j < Y.length)
+  have h : Covers (B ++ U) H := by
+    intro S hs
+    obtain ⟨Y, hy, hys⟩ := hc _ hs
+    by_cases ht : j < Y.length
+    · exact ⟨Y, List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hy, decide_eq_true ht⟩)), hys⟩
+    obtain ⟨Z, hz, hzy⟩ := hu Y (List.mem_filter.mpr ⟨hy, decide_eq_true (Nat.le_of_not_gt ht)⟩)
+    exact ⟨Z, List.mem_append.mpr (.inr hz), hzy.trans hys⟩
+  have hc' := hr _ h (fun Y hY => (List.mem_append.mp hY).elim
+    (fun hy => hg Y (List.mem_filter.mp hy).1) (hb Y))
+  rw [mass, List.map_append, List.sum_append] at hc'
+  exact hc'
+
+/-- Strict savings give strict slack for every child cover, even the empty cover. -/
+private theorem transfer {R L B C U : Nat}
+    (hN : 0 < N)
+    (hbudget : (y * R + N * L) * M ≤ w * N * R)
+    (hcost : w * B ≤ M * (C + U)) (hcheap : R * C < L * B) (hM : 0 < M) :
+    y * B < N * U := by
+  have h : (y * B) * (R * M) + (L * B) * (N * M) ≤
+      (R * C) * (N * M) + (N * U) * (R * M) := by
+    calc
+      _ = (y * R + N * L) * M * B := by rw [Nat.add_mul, Nat.add_mul]; ac_rfl
+      _ ≤ w * N * R * B := Nat.mul_le_mul_right _ hbudget
+      _ = w * B * (N * R) := by ac_rfl
+      _ ≤ M * (C + U) * (N * R) := Nat.mul_le_mul_right _ hcost
+      _ = _ := by rw [Nat.mul_add, Nat.add_mul]; ac_rfl
+  have hh := Nat.mul_lt_mul_of_pos_right hcheap (Nat.mul_pos hN hM)
+  apply Nat.lt_of_mul_lt_mul_right (a := R * M)
+  omega
+
+theorem cheap_child {R L : Nat} (hx : X.Nodup) (hH : Bounded X H n) (hd : n ≤ d)
+    (hr : Rich a b d w M H) (hw : W ∈ subs X)
+    (hM : 0 < M) (hN : 0 < N)
+    (hbudget : (y * R + N * L) * M ≤ w * N * R)
+    (hcheap : R * dropCost a b d j (frags X H W) < L * b^d) :
+    let K := keep j (frags X H W)
+    Bounded X K j ∧ Rich a b d y N K ∧ ∃ Y ∈ K, ∃ E ∈ H, E ⊆ W ++ Y := by
+  let K := keep j (frags X H W)
+  have ht (U) (hu : Covers U K) (hb : ∀ Y ∈ U, Y.Nodup ∧ Y.length ≤ d) :
+      y * b^d < N * mass a b d U := by
+    apply transfer hN hbudget _ hcheap hM
+    apply lift_cost hr (frags_cover hx hH hw) _ hu hb
+    intro Y hy
+    obtain ⟨h1,h2,_⟩ := frags_spec hH hy
+    exact ⟨h1, Nat.le_trans h2 hd⟩
+  refine ⟨?_, fun U hu hb => Nat.le_of_lt (ht U hu hb), ?_⟩
+  · intro Y hy
+    obtain ⟨hm, hs⟩ := List.mem_filter.mp hy
+    obtain ⟨h1,_,h3,_⟩ := frags_spec hH hm
+    exact ⟨h1, of_decide_eq_true hs, h3⟩
+  · have hk : K ≠ [] := by
+      intro hk
+      have empty : Covers [] K := by rw [hk]; intro Y h; contradiction
+      have := ht [] empty (by intro Y h; contradiction)
+      simp [mass] at this
+    obtain ⟨Y, hy⟩ := List.exists_mem_of_ne_nil K hk
+    exact ⟨Y, hy, (frags_spec hH (List.mem_filter.mp hy).1).2.2.2⟩
+
+end RobustSunflowerC6.Bridge
+
+/- Section 16. Charges -/
+set_option autoImplicit false
+
+namespace RobustSunflowerC6.Bridge
+
+open Tail
+
+def cut (n : Nat) := if n < 4 then 0 else n/2
+
+private def accrued : List Nat :=
+  [0, 222223, 493828, 825789, 540163, 616303, 865741, 923392,
+   574103, 619580, 645086, 681829, 890191, 920352, 944216, 969254,
+   591887, 612848, 634807, 652470, 658155, 673117, 693070, 705798,
+   899878, 910745, 928714, 938021, 951446, 959437, 975514, 982391,
+   597314, 603244, 617559, 622681, 638900, 643332, 656030, 659869,
+   661254, 664584, 675817, 678709, 695424, 697939, 707852, 710040,
+   901672, 903577, 912312, 913973, 930084, 931533, 939219, 940484,
+   952494, 953599, 960355, 961320, 976318, 977162, 983096, 983834,
+   597932, 598578, 603786, 604352, 618034, 618530, 623098, 623533]
+
+def num (n : Nat) : Nat := if n < 72 then accrued.getD n 0 else 2*n-1
+
+def den (n : Nat) : Nat := if n = 0 then 1 else if n < 72 then 1000000 else 2*n
+
+theorem den_pos (n : Nat) : 0 < den n := by
+  unfold den
+  split
+  · decide
+  · split
+    · decide
+    · omega
+
+private theorem drop_weight (i t n : Nat) (hi : i ≤ t) (ht : t ≤ n) :
+    2^t * 9^(n-t) ≤ 2^i * 9^(n-i) := by
+  calc
+    2^t * 9^(n-t) = 2^i * 2^(t-i) * 9^(n-t) := by
+      rw [← Nat.pow_add, Nat.add_sub_of_le hi]
+    _ ≤ 2^i * 9^(t-i) * 9^(n-t) :=
+      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
+    _ = _ := by
+      rw [Nat.mul_assoc, ← Nat.pow_add, show t-i+(n-t) = n-i by omega]
+
+private theorem envelope (n : Nat) (h : 72 ≤ n) :
+    2*n * 2^n * 2^(n/2+1) ≤ 9^(n/2+1) := by
+  induction n using Nat.strongRecOn with
+  | ind n ih =>
+    by_cases h₀ : n = 72
+    · subst n
+      decide
+    by_cases h₁ : n = 73
+    · subst n
+      decide
+    have hp : 72 ≤ n-2 := by omega
+    have hprev := ih (n-2) (by omega) hp
+    let m := n-2
+    have hn : n = m+2 := by omega
+    rw [hn, show (m+2)/2+1 = m/2+1+1 by omega, Nat.pow_succ 9, Nat.pow_add 2 m 2,
+      Nat.pow_succ 2 (m/2+1)]
+    calc
+      _ = 2*(m+2) * 8 * (2^m * 2^(m/2+1)) := by
+        rw [show (8 : Nat) = 2^2 * 2 by decide]
+        ac_rfl
+      _ ≤ 2*m * 9 * (2^m * 2^(m/2+1)) := Nat.mul_le_mul_right _ (by omega)
+      _ = 2*m * 2^m * 2^(m/2+1) * 9 := by ac_rfl
+      _ ≤ _ := Nat.mul_le_mul_right _ hprev
+
+private theorem charge_loss_high (n : Nat) (h : 72 ≤ n) :
+    2*n * lossAt 9 2 n (cut n) ≤ 9^n := by
+  have hc : lossAt 9 2 n (cut n) ≤ 2^n * (2^(n/2+1) * 9^(n-(n/2+1))) := by
+    rw [cut, ite_eq_right (by omega), ← choose_sum]
+    apply map_sum_bound
+    intro t ht
+    split
+    · rename_i hi
+      rw [Nat.mul_assoc]
+      exact Nat.mul_le_mul_left _ (drop_weight _ t n hi (Nat.le_of_lt_succ (List.mem_range.mp ht)))
+    · exact Nat.zero_le _
+  calc
+    _ ≤ 2*n * (2^n * (2^(n/2+1) * 9^(n-(n/2+1)))) := Nat.mul_le_mul_left _ hc
+    _ = 2*n * 2^n * 2^(n/2+1) * 9^(n-(n/2+1)) := by simp only [Nat.mul_assoc]
+    _ ≤ 9^(n/2+1) * 9^(n-(n/2+1)) := Nat.mul_le_mul_right _ (envelope n h)
+    _ = _ := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
+
+private abbrev Entry (n : Nat) : Prop :=
+  1000 * num n ≤ 985 * den n ∧
+  (num (cut n) * 9^n + den (cut n) * lossAt 9 2 n (cut n)) * den n ≤
+    num n * den (cut n) * 9^n
+
+set_option maxRecDepth 8192 in
+set_option maxHeartbeats 6000000 in
+private theorem entries : (List.range 72).all (fun n => decide (Entry n)) = true := by
+  decide +kernel
+
+private theorem entry {n : Nat} (h : n < 72) : Entry n :=
+  of_decide_eq_true (List.all_eq_true.mp entries n (List.mem_range.mpr h))
+
+private theorem charge_gap (n : Nat) (hn : 72 ≤ n) :
+    num (cut n) * (2*n) + 2 * den (cut n) ≤ den (cut n) * (2*n) := by
+  have hcut : cut n = n/2 := by rw [cut, ite_eq_right (by omega)]
+  by_cases hl : cut n < 72
+  · have h := (entry hl).1
+    have h₁ := Nat.mul_le_mul_right (2*n) h
+    have h₂ := Nat.mul_le_mul_left (den (cut n)) (show 144 ≤ 2*n by omega)
+    rw [Nat.mul_assoc, Nat.mul_assoc 985] at h₁
+    rw [Nat.mul_comm _ 144] at h₂
+    omega
+  · have hnz : cut n ≠ 0 := by omega
+    rw [num, den, ite_eq_right hl, ite_eq_right hnz, ite_eq_right hl, Nat.sub_mul, Nat.one_mul]
+    have hp := Nat.le_mul_of_pos_left (2*n) (show 0 < 2*cut n by omega)
+    omega
+
+/-- Cumulative reserve at price 9/2. A single charge pays the full
+binomial loss, including the two terminal ranks 2 and 3. -/
+theorem charge_step (n : Nat) (_hn : 2 ≤ n) :
+    0 < den n ∧ num n ≤ den n ∧
+    (num (cut n) * 9^n + den (cut n) * lossAt 9 2 n (cut n)) * den n ≤
+      num n * den (cut n) * 9^n := by
+  refine ⟨den_pos n, ?_⟩
+  by_cases h : n < 72
+  · exact ⟨by have h₀ := (entry h).1; omega, (entry h).2⟩
+  have hi : 72 ≤ n := by omega
+  have hgap : num (cut n) * (2*n) + den (cut n) ≤ (2*n-1) * den (cut n) := by
+    have hg := charge_gap n hi
+    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm (2*n)]
+    omega
+  rw [num, den, ite_eq_right h, ite_eq_right (show n ≠ 0 by omega), ite_eq_right h]
+  refine ⟨by omega, ?_⟩
+  rw [Nat.add_mul, Nat.mul_right_comm (num (cut n)), Nat.mul_assoc (den (cut n)),
+    Nat.mul_comm (lossAt _ _ _ _)]
+  apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (charge_loss_high n hi)) _)
+  rw [← Nat.add_mul]
+  exact Nat.mul_le_mul_right _ hgap
+
+end RobustSunflowerC6.Bridge
+
+/- Section 17. FamilyTail -/
+/-
+On a miss, retry if the removed fragments are expensive, otherwise halve.
+The probability of retry is at most the probability of an immediate hit.
+We integrate the pointwise inequality directly against the Bernoulli law.
+-/
+set_option autoImplicit false
+
+namespace RobustSunflowerC6.Bridge
+
+open Sampling Tail
+
+variable {α : Type} [DecidableEq α]
+variable {X W : List α} {H : List (List α)} {a b d u v t n : Nat}
+
+theorem fail_le (H : List (List α)) (W : List α) : fail H W ≤ 1 := by
+  unfold fail
+  split <;> decide
+
+theorem fail_total (hu : u ≤ v) (X : List α) (H : List (List α)) :
+    avg u v X (fail H) ≤ v^X.length :=
+  Nat.le_trans (avg_mono (g := fun _ => 1) fun W _ => fail_le H W)
+    (by rw [avg_const hu, Nat.mul_one]; exact Nat.le_refl _)
+
+/-- A hit in the retained family certifies a hit in the union. -/
+theorem fail_lift (j : Nat) (hH : Bounded X H n) (W U : List α) :
+    fail H (W ++ U) ≤ fail (keep j (frags X H W)) U := by
+  by_cases h : fail (keep j (frags X H W)) U = 0
+  · obtain ⟨Y,hy,hyu⟩ := fail_zero.mp h
+    obtain ⟨E,he,hsub⟩ := (frags_spec hH (List.mem_filter.mp hy).1).2.2.2
+    rw [fail_zero.mpr (show ∃ E ∈ H, E ⊆ W ++ U from
+      ⟨E,he,fun _ hx => List.mem_append.mpr ((List.mem_append.mp (hsub hx)).imp_right
+        (fun h => hyu h))⟩)]
+    exact Nat.zero_le _
+  · exact Nat.le_trans (fail_le _ _) (Nat.pos_of_ne_zero h)
+
+def Contract (X : List α) (a b d u v t : Nat) : Prop :=
+  ∀ (n : Nat) (H : List (List α)), 2 ≤ n → n ≤ d → Bounded X H n →
+    Rich a b d (num n) (den n) H →
+    2 * 2^t * avg (t*u) v X (fail H) ≤ n * v^X.length
+
+private theorem cut_bounds (hn : 2 ≤ n) :
+    cut n < n ∧ 2 * cut n ≤ n ∧ (cut n = 0 ∨ 2 ≤ cut n) := by
+  unfold cut
+  split <;> omega
+
+/-- On a cheap miss, at least one fragment survives. As it cannot be
+empty, the cutoff is at least two and the inductive estimate applies. -/
+private theorem advance_round (hx : X.Nodup) (hH : Bounded X H n)
+    (hn : 2 ≤ n) (hd : n ≤ d) (hr : Rich a b d (num n) (den n) H)
+    (hw : W ∈ subs X) (hm : fail H W ≠ 0)
+    (hc : 9^n * dropCost a b d (cut n) (frags X H W) < lossAt 9 2 n (cut n) * b^d)
+    (ih : Contract X a b d u v t) :
+    2 * (2 * 2^t * avg (t*u) v X (fun U => fail H (W ++ U))) ≤ n * v^X.length := by
+  obtain ⟨hk,hr',Y,hy,E,he,hsub⟩ := cheap_child hx hH hd hr hw
+    (den_pos _) (den_pos _) (charge_step n hn).2.2 hc
+  obtain ⟨hlt,hle,hor⟩ := cut_bounds hn
+  have hcut : 2 ≤ cut n := by
+    rcases hor with hz | h
+    · have hy0 := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero
+        (Nat.le_trans (hk Y hy).2.1 (Nat.le_of_eq hz)))
+      rw [hy0, List.append_nil] at hsub
+      exact False.elim (hm (fail_zero.mpr ⟨E,he,hsub⟩))
+    · exact h
+  have h := ih _ _ hcut (Nat.le_trans (Nat.le_of_lt hlt) hd) hk hr'
+  have h' := Nat.le_trans (Nat.mul_le_mul_left _ (avg_mono fun U _ => fail_lift (cut n) hH W U)) h
+  apply Nat.le_trans (Nat.mul_le_mul_left _ h')
+  rw [← Nat.mul_assoc]
+  exact Nat.mul_le_mul_right _ hle
+
+private theorem branch {F A B C : Nat} (h : F ≤ A) (hc : C < B → 2 * F ≤ A) :
+    2 * F * B ≤ A * (1 * B + C) := by
+  rw [Nat.one_mul]
+  by_cases ht : C < B
+  · exact Nat.le_trans (Nat.mul_le_mul_right _ (hc ht)) (Nat.mul_le_mul_left _ (by omega))
+  · calc
+      _ ≤ 2 * A * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
+      _ = A * (2 * B) := by ac_rfl
+      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
+
+private theorem round_point (hx : X.Nodup) (hH : Bounded X H n)
+    (hn : 2 ≤ n) (hd : n ≤ d) (hr : Rich a b d (num n) (den n) H)
+    (hw : W ∈ subs X) (ht : t*u ≤ v)
+    (ih : Contract X a b d u v t) :
+    let B := lossAt 9 2 n (cut n) * b^d
+    2 * 2^(t+1) * avg (t*u) v X (fun U => fail H (W ++ U)) * B ≤
+      n * v^X.length * (fail H W * B + 9^n * dropCost a b d (cut n) (frags X H W)) := by
+  dsimp only
+  by_cases hm : fail H W = 0
+  · have h : avg (t*u) v X (fun U => fail H (W ++ U)) ≤ v^X.length * 0 := by
+      rw [← avg_const ht X 0]
+      exact avg_mono fun U _ => Nat.le_trans (fail_mono H W _ (fun _ ha =>
+        List.mem_append.mpr (.inl ha))) (Nat.le_of_eq hm)
+    rw [Nat.mul_zero] at h
+    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero, Nat.zero_mul]
+    exact Nat.zero_le _
+  have h1 := Nat.le_antisymm (fail_le H W) (Nat.pos_of_ne_zero hm)
+  rw [h1, Nat.pow_succ, ← Nat.mul_assoc 2, Nat.mul_comm (2 * 2^t) 2, Nat.mul_assoc 2 (2 * 2^t)]
+  apply branch
+  · apply Nat.le_trans _ (ih _ _ hn hd hH hr)
+    exact Nat.mul_le_mul_left _ (avg_mono fun U _ => fail_mono H U _ fun _ ha =>
+      List.mem_append.mpr (.inr ha))
+  · exact fun hc => advance_round hx hH hn hd hr hw hm hc ih
+
+private theorem integrate {F C A D B R S : Nat} (h : F * B ≤ A * (D * B + R))
+    (he : R ≤ (C - D) * B) (hd : D ≤ C) (hb : 0 < B) (hs : A * C = S) : F ≤ S := by
+  apply Nat.le_of_mul_le_mul_right _ hb
+  refine Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left he _)) ?_)
+  rw [← Nat.add_mul, Nat.add_sub_of_le hd, ← Nat.mul_assoc, hs]
+  exact Nat.le_refl _
+
+theorem contract_step (hx : X.Nodup) (hb : 0 < b) (hu : 0 < u)
+    (hp : 9*a*v ≤ 2*b*u) (ht : (t+1)*u ≤ v) (ih : Contract X a b d u v t) :
+    Contract X a b d u v (t+1) := by
+  intro n H hn hd hH hr
+  have hs := ht
+  rw [Nat.succ_mul] at hs
+  have htu : t*u ≤ v := by omega
+  have huv : u ≤ v := by omega
+  have hv := Nat.lt_of_lt_of_le hu huv
+  have hV : 0 < v^X.length := Nat.pow_pos hv
+  let F := fun W => avg (t*u) v X (fun U => fail H (W ++ U))
+  have hmix : v^X.length * avg ((t+1)*u) v X (fail H) ≤ avg u v X F := by
+    apply Nat.le_of_mul_le_mul_left _ hV
+    rw [← Nat.mul_assoc]
+    apply coupling_step huv htu ht _ X (fail H) (fail_mono H)
+    rw [← Nat.add_mul, Nat.add_comm, Nat.succ_mul, Nat.mul_assoc]
+    exact Nat.le_refl _
+  apply Nat.le_of_mul_le_mul_left _ hV
+  rw [Nat.mul_left_comm (v^X.length)]
+  refine Nat.le_trans (Nat.mul_le_mul_left _ hmix) ?_
+  let B := lossAt 9 2 n (cut n) * b^d
+  let C := fun W => dropCost a b d (cut n) (frags X H W)
+  have h : avg u v X (fun W => 2 * 2^(t+1) * F W * B) ≤
+      avg u v X (fun W => n * v^X.length * (fail H W * B + 9^n * C W)) :=
+    avg_mono fun _ hw => round_point hx hH hn hd hr hw htu ih
+  rw [avg_mul, avg_mul_left, avg_mul_left, avg_add, avg_mul, avg_mul_left] at h
+  have he : 9^n * avg u v X C ≤ (v^X.length - avg u v X (fail H)) * B := by
+    unfold B
+    rw [← Nat.mul_assoc]
+    exact fragment_moment_hit hx hH hd hu huv hp _
+  exact integrate h he (fail_total huv _ _)
+    (Nat.mul_pos (loss_pos (cut_bounds hn).1) (Nat.pow_pos hb)) (by ac_rfl)
+
+/-- A bound on the actual product measure for any family with the
+indicated cover lower bound. No stochastic process is an input. -/
+theorem contract (hx : X.Nodup) (hb : 0 < b) (hu : 0 < u)
+    (hp : 9*a*v ≤ 2*b*u) (ht : t*u ≤ v) : Contract X a b d u v t := by
+  induction t with
+  | zero =>
+    intro n H hn _ _ _
+    rw [Nat.pow_zero, Nat.mul_one]
+    exact Nat.mul_le_mul hn (fail_total ht _ _)
+  | succ t ih =>
+    exact contract_step hx hb hu hp ht (ih (by rw [Nat.succ_mul] at ht; omega))
+
+theorem spread_rich (n : Nat) (hF : 0 < H.length) (hs : QSpread a b H) :
+    Rich a b n 1 1 H := by
+  intro U hc hu
+  rw [Nat.one_mul, Nat.one_mul]
+  exact q_spread_cover_cost_ge_one a b n H U hF hs hc hu
+
+/-- The adaptive halving tail for arbitrary nonempty q-spread families.
+The price is (9/2)q per round. -/
+theorem family_tail (hx : X.Nodup) (hH : Bounded X H n)
+    (hF : 0 < H.length) (hs : QSpread a b H) (hn : 2 ≤ n)
+    (hb : 0 < b) (hu : 0 < u) (hp : 9*a*v ≤ 2*b*u) (ht : t*u ≤ v) :
+    2 * 2^t * avg (t*u) v X (fail H) ≤ n * v^X.length := by
+  apply contract hx hb hu hp ht n H hn (Nat.le_refl _) hH
+  intro U hc hd
+  exact Nat.mul_le_mul (charge_step n hn).2.1 (q_spread_cover_cost_ge_one a b n H U hF hs hc hd)
+
+end RobustSunflowerC6.Bridge
+
+/- Section 18. FamilyThreshold -/
+/- The logarithmic threshold expressed by exact inequalities on powers. -/
+set_option autoImplicit false
+namespace RobustSunflowerC6.Bridge
+open Sampling
+
+variable {α : Type} [DecidableEq α]
+variable {X : List α} {H : List (List α)} {k t a b P Q e f : Nat}
+
+/-- At rational parameters and P < Q this says
+P/Q ≥ (9/2) (a/b) log₂(k f/e). At saturation there is no lower test. -/
+def Price (k a b P Q e f : Nat) : Prop :=
+  P = Q ∨ (k*f)^(9*Q*a) ≤ 2^(P*b*2) * e^(9*Q*a)
+
+theorem at_round (hx : X.Nodup) (hH : Bounded X H k)
+    (hF : 0 < H.length) (hs : QSpread a b H) (hk : 1 ≤ k)
+    (ha : 0 < a) (hb : 0 < b) (hq : 0 < Q) (hp : P ≤ Q)
+    (ht : 1 ≤ t) (h : 9*t*a*Q ≤ 2*b*P) :
+    2 * 2^t * avg P Q X (fail H) ≤ k * Q^X.length := by
+  let u := 9*a
+  let v := 2*b
+  have hu : 0 < u := Nat.mul_pos (by decide) ha
+  have hv : 0 < v := Nat.mul_pos (by decide) hb
+  have hprice : t*u*Q ≤ P*v := by
+    calc
+      _ = 9*t*a*Q := by unfold u; ac_rfl
+      _ ≤ 2*b*P := h
+      _ = _ := Nat.mul_comm _ _
+  have htv : t*u ≤ v := Nat.le_of_mul_le_mul_right
+    (Nat.le_trans hprice (by rw [Nat.mul_comm v]; exact Nat.mul_le_mul_right _ hp)) hq
+  have hmain : 2 * 2^t * avg (t*u) v X (fail H) ≤ k * v^X.length := by
+    rcases Nat.eq_or_lt_of_le hk with he | hn
+    · subst k
+      have hs' := single_bound (g := 4) (h := 1) hx hH (spread_rich 1 hF hs)
+        (by decide) ha hb (by decide) hv htv (by decide) (by decide) (by
+          unfold u v
+          grind only)
+      rw [Nat.one_pow] at hs'
+      apply Nat.le_trans _ hs'
+      apply Nat.mul_le_mul_right
+      rw [show 4 = 2^2 by decide, ← Nat.pow_mul, ← Nat.pow_succ']
+      exact Nat.pow_le_pow_right (by decide) (by omega)
+    · exact family_tail hx hH hF hs hn hb hu (Nat.le_of_eq (Nat.mul_comm _ _)) htv
+  apply Nat.le_of_mul_le_mul_left _ (show 0 < v^X.length from Nat.pow_pos hv)
+  calc
+    _ = 2 * 2^t * (v^X.length * avg P Q X (fail H)) := Nat.mul_left_comm _ _ _
+    _ ≤ 2 * 2^t * (Q^X.length * avg (t*u) v X (fail H)) :=
+      Nat.mul_le_mul_left _ (avg_decreasing htv hp hprice X _ (fail_mono H))
+    _ = Q^X.length * (2 * 2^t * avg (t*u) v X (fail H)) := Nat.mul_left_comm _ _ _
+    _ ≤ Q^X.length * (k * v^X.length) := Nat.mul_le_mul_left _ hmain
+    _ = _ := by ac_rfl
+
+theorem round_price (he : 0 < e) (hl : 2^t * e ≤ k*f)
+    (h : (k*f)^(9*Q*a) ≤ 2^(P*b*2) * e^(9*Q*a)) : 9*t*a*Q ≤ 2*b*P := by
+  have hpow := Nat.le_trans (Nat.pow_le_pow_left hl _) h
+  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
+  have hex := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
+    (Nat.le_of_mul_le_mul_right hpow (Nat.pow_pos he))
+  rw [show 9*t*a*Q = t*(9*Q*a) by ac_rfl]
+  exact Nat.le_trans hex (Nat.le_of_eq (by ac_rfl))
+
+theorem full_sample (hH : Bounded X H k) (hF : 0 < H.length) (Q : Nat) :
+    avg Q Q X (fail H) = 0 := by
+  obtain ⟨E,he⟩ := List.exists_mem_of_ne_nil H (List.length_pos_iff.mp hF)
+  rw [avg_full, fail_zero.mpr ⟨E, he, (hH _ he).2.2⟩, Nat.mul_zero]
+
+/-- All k ≥ 1 and 0 < ε < 1. The count is the exact failure numerator
+under independent inclusion with probability P/Q on the whole ground set. -/
+theorem spread_threshold (hx : X.Nodup) (hH : Bounded X H k)
+    (hF : 0 < H.length) (hs : QSpread a b H) (hk : 1 ≤ k)
+    (ha : 0 < a) (hb : 0 < b) (hq : 0 < Q) (hp : P ≤ Q)
+    (he : 0 < e) (hef : e < f) (h : Price k a b P Q e f) :
+    f * avg P Q X (fail H) < e * Q^X.length := by
+  rcases h with h | h
+  · subst P
+    rw [full_sample hH hF, Nat.mul_zero]
+    exact Nat.mul_pos he (Nat.pow_pos hq)
+  by_cases hsmall : k*f < 2*e
+  · have hk1 : k = 1 := by
+      apply Classical.byContradiction
+      intro hz
+      have := Nat.mul_le_mul_right f (show 2 ≤ k by omega)
+      omega
+    subst k
+    rw [Nat.one_mul] at h hsmall
+    exact single_small hx hH (spread_rich 1 hF hs) (by decide) ha hb hq hp he hef
+      (Nat.le_of_lt hsmall) (single_log he hef h)
+  let t := (k*f/e).log2
+  have h2 : 2 ≤ k*f/e := (Nat.le_div_iff_mul_le he).mpr (by omega)
+  have hne : k*f/e ≠ 0 := by omega
+  have ht : 1 ≤ t := (Nat.le_log2 hne).mpr h2
+  have hlo := (Nat.le_div_iff_mul_le he).mp ((Nat.le_log2 hne).mp (Nat.le_refl t))
+  have hhi := (Nat.div_lt_iff_lt_mul he).mp ((Nat.log2_lt hne).mp (Nat.lt_succ_self t))
+  rw [Nat.pow_succ'] at hhi
+  have hh := at_round hx hH hF hs hk ha hb hq hp ht (round_price he hlo h)
+  apply Nat.lt_of_mul_lt_mul_left (a := 2 * 2^t)
+  calc
+    _ = f * (2 * 2^t * avg P Q X (fail H)) := Nat.mul_left_comm _ _ _
+    _ ≤ f * (k * Q^X.length) := Nat.mul_le_mul_left _ hh
+    _ = k*f * Q^X.length := by ac_rfl
+    _ < 2 * 2^t * e * Q^X.length := Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos hq)
+    _ = _ := Nat.mul_assoc _ _ _
+
+end RobustSunflowerC6.Bridge
+
+/- Section 19. RootLink -/
+/-
+Extract one core at q = |F|^(-1/k). The powered inequality is exact
+even for an irrational root. No approximation enters the choice of core.
+-/
+set_option autoImplicit false
+
+namespace RobustSunflowerC6
+
+variable {α : Type} [DecidableEq α] {k N : Nat} {F : List (List α)} {c : List α}
+
+def RootSpread (k N : Nat) (G : List (List α)) : Prop :=
+  ∀ u : List α, u.Nodup → degree G u ^ k * N ^ u.length ≤ G.length ^ k
+
+private def RootCandidate (k : Nat) (F : List (List α)) (c : List α) : Prop :=
+  c.Nodup ∧ (c = [] ∨ F.length ^ k < degree F c ^ k * F.length ^ c.length)
+
+private theorem root_dense (h : RootCandidate k F c) :
+    F.length ^ k ≤ degree F c ^ k * F.length ^ c.length := by
+  rcases h.2 with h | h
+  · subst c
+    rw [degree_nil, List.length_nil, Nat.pow_zero, Nat.mul_one]
+    exact Nat.le_refl _
+  · exact Nat.le_of_lt h
+
+private theorem root_max_spread (hk : 0 < k) (hF : 0 < F.length)
+    (hc : RootCandidate k F c)
+    (hmax : ∀ t, RootCandidate k F t → t.length ≤ c.length) :
+    RootSpread k F.length (link F c) := by
+  intro u hu
+  by_cases he : u = []
+  · subst u
+    rw [degree_nil, List.length_nil, Nat.pow_zero, Nat.mul_one]
+    exact Nat.le_refl _
+  apply Nat.le_of_not_gt
+  intro hv
+  have hp : 0 < degree (link F c) u := by
+    apply Nat.pos_of_ne_zero
+    intro h
+    rw [h, Nat.zero_pow hk, Nat.zero_mul] at hv
+    exact Nat.not_lt_zero _ hv
+  obtain ⟨t, ht, hut⟩ := List.length_filter_pos_iff.mp hp
+  have hd : ∀ x ∈ u, x ∉ c :=
+    fun x hx => (link_edge F c t ht).1 x (of_decide_eq_true hut hx)
+  rw [degree_link F c u hd, link_length] at hv
+  have hnew : RootCandidate k F (c ++ u) := by
+    refine ⟨List.nodup_append.mpr ⟨hc.1, hu, fun x hx y hy eq => hd y hy (eq ▸ hx)⟩, Or.inr ?_⟩
+    rw [List.length_append, Nat.pow_add, Nat.mul_comm (F.length ^ c.length), ← Nat.mul_assoc]
+    exact Nat.lt_of_le_of_lt (root_dense hc) (Nat.mul_lt_mul_of_pos_right hv (Nat.pow_pos hF))
+  have hle := hmax _ hnew
+  rw [List.length_append] at hle
+  exact Nat.not_le_of_gt (Nat.add_lt_add_left (List.length_pos_iff.mpr he) c.length) hle
+
+/-- Any rational parameter at least the inverse root works with this same link. -/
+theorem RootSpread.rational {a b : Nat} (hs : RootSpread k N F)
+    (hk : 0 < k) (hq : b^k ≤ N * a^k) : QSpread a b F := by
+  intro u hu
+  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hk)).mp
+  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul b, ← Nat.pow_mul a,
+    Nat.mul_comm u.length k, Nat.pow_mul b, Nat.pow_mul a]
+  calc
+    _ ≤ degree F u ^ k * (N * a^k) ^ u.length :=
+      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)
+    _ = (a^k)^u.length * (degree F u ^ k * N ^ u.length) := by
+      rw [Nat.mul_pow]
+      ac_rfl
+    _ ≤ _ := Nat.mul_le_mul_left _ (hs u hu)
+
+private theorem root_intersection (hF : 1 < F.length)
+    (hp : 1 < (link F c).length) (hs : RootSpread k F.length (link F c))
+    (x : α) : x ∈ c ↔ ∀ s ∈ F, c ⊆ s → x ∈ s := by
+  constructor
+  · exact fun hx _ _ hcs => hcs hx
+  · intro h
+    by_cases hx : x ∈ c
+    · exact hx
+    · exfalso
+      have hdeg : degree (link F c) [x] = (link F c).length := by
+        unfold degree
+        apply List.length_filter_eq_length_iff.mpr
+        intro t ht
+        obtain ⟨s, hs', rfl⟩ := List.mem_map.mp ht
+        obtain ⟨hm, hc⟩ := List.mem_filter.mp hs'
+        apply decide_eq_true
+        intro y hy
+        rw [List.mem_singleton.mp hy]
+        exact List.mem_filter.mpr ⟨h s hm (of_decide_eq_true hc), decide_eq_true hx⟩
+      have hle := hs [x] (by simp)
+      rw [hdeg, List.length_singleton, Nat.pow_one] at hle
+      have hlt := Nat.mul_lt_mul_of_pos_left hF (Nat.pow_pos (n := k)
+        (Nat.lt_trans (by decide : 0 < 1) hp))
+      rw [Nat.mul_one] at hlt
+      exact Nat.not_le_of_gt hlt hle
+
+/-- The literal link has relative degree at most |F|^(-|u|/k)
+for every query u, with at least two indexed members at equality. -/
+theorem powered_root_link (k : Nat) (F : List (List α)) (hk : 0 < k)
+    (hF : 1 < F.length) (hB : ∀ s ∈ F, s.Nodup ∧ s.length ≤ k) :
+    ∃ c, c.Nodup ∧ c.length ≤ k ∧
+      (∀ x : α, x ∈ c ↔ ∀ s ∈ F, c ⊆ s → x ∈ s) ∧
+      1 < (link F c).length ∧
+      (∀ t ∈ link F c, t.Nodup ∧ t.length ≤ k - c.length) ∧
+      RootSpread k F.length (link F c) := by
+  have hpos : 0 < F.length := by omega
+  have h0 : RootCandidate k F [] := ⟨List.nodup_nil, Or.inl rfl⟩
+  have hb : ∀ u, RootCandidate k F u → u.length ≤ k := by
+    intro u hu
+    have hd : 0 < degree F u := by
+      apply Nat.pos_of_ne_zero
+      intro h
+      have hle := root_dense hu
+      rw [h, Nat.zero_pow hk, Nat.zero_mul] at hle
+      exact Nat.not_le_of_gt (Nat.pow_pos hpos) hle
+    obtain ⟨s, hs, hus⟩ := List.length_filter_pos_iff.mp hd
+    exact Nat.le_trans (hu.1.length_le_of_subset (of_decide_eq_true hus)) (hB s hs).2
+  obtain ⟨c, hc, hmax⟩ := max_length h0 k hb
+  have hs := root_max_spread hk hpos hc hmax
+  have hp : 1 < (link F c).length := by
+    rw [link_length]
+    rcases hc.2 with h | h
+    · subst c
+      rw [degree_nil]
+      exact hF
+    · apply (Nat.pow_lt_pow_iff_left (Nat.ne_of_gt hk)).mp
+      rw [Nat.one_pow]
+      apply Nat.lt_of_mul_lt_mul_right (a := F.length ^ c.length)
+      rw [Nat.one_mul]
+      exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right hpos (hb _ hc)) h
+  refine ⟨c, hc.1, hb _ hc, root_intersection hF hp hs, hp, ?_, hs⟩
+  intro t ht
+  obtain ⟨hd, s, hmem, hsub, hts⟩ := link_edge F c t ht
+  have htnd := hts.nodup (hB s hmem).1
+  have hnd : (c ++ t).Nodup :=
+    List.nodup_append.mpr ⟨hc.1, htnd, fun x hx y hy eq => hd y hy (eq ▸ hx)⟩
+  have hle := Nat.le_trans (hnd.length_le_of_subset hsub) (hB s hmem).2
+  rw [List.length_append, Nat.add_comm] at hle
+  exact ⟨htnd, Nat.le_sub_of_add_le hle⟩
+
+theorem root_link (k : Nat) (F : List (List α)) (hk : 0 < k)
+    (hF : 1 < F.length) (hB : ∀ s ∈ F, s.Nodup ∧ s.length ≤ k) :
+    ∃ c, c.Nodup ∧ c.length ≤ k ∧
+      (∀ x : α, x ∈ c ↔ ∀ s ∈ F, c ⊆ s → x ∈ s) ∧
+      1 < (link F c).length ∧
+      (∀ t ∈ link F c, t.Nodup ∧ t.length ≤ k - c.length) ∧
+      (∀ a b : Nat, 0 < a → a < b → b^k < F.length * a^k → QSpread a b (link F c)) := by
+  obtain ⟨c, hc, hle, hi, hp, hb, hs⟩ := powered_root_link k F hk hF hB
+  exact ⟨c, hc, hle, hi, hp, hb, fun _ _ _ _ h => hs.rational hk (Nat.le_of_lt h)⟩
+
+end RobustSunflowerC6
+
+/- Section 20. RealThreshold -/
+/-
+Ratios are pairs of naturals with positive denominator. Real parameters
+in [0,1] are represented by their strict lower Dedekind cuts on these
+ratios. The empty cut is zero. The full cut below 1 is one.
+-/
+set_option autoImplicit false
+
+namespace RobustSunflowerC6.Bridge
+
+structure UnitCut where
+  lower : Nat → Nat → Prop
+  bounded : ∀ {a b}, lower a b → a < b
+  down : ∀ {a b c d}, lower a b → 0 < d → c*b ≤ a*d → lower c d
+  rounded : ∀ {a b}, lower a b → ∃ c d, lower c d ∧ a*d < c*b
+
+/-- x < a/b iff some rational c/d lies weakly above x and strictly
+below a/b. A ratio equal to x belongs to neither open cut. -/
+def UnitCut.upper (x : UnitCut) (a b : Nat) : Prop :=
+  0 < b ∧ ∃ c d, 0 < d ∧ c*b < a*d ∧ ¬x.lower c d
+
+theorem UnitCut.separate {x : UnitCut} {a b c d : Nat}
+    (hl : x.lower a b) (hd : 0 < d) (hn : ¬x.lower c d) : a*d < c*b :=
+  Nat.lt_of_not_ge (fun h => hn (x.down hl hd h))
+
+private theorem crossing {A : Nat → Prop} {n : Nat} (ha : A 0) (hn : ¬ A n) :
+    ∃ m, A m ∧ ¬ A (m+1) := by
+  induction n with
+  | zero => exact False.elim (hn ha)
+  | succ n ih =>
+    by_cases h : A n
+    · exact ⟨n, h, hn⟩
+    · exact ih h
+
+/-- A single dyadic boundary, chosen before any rational approximation
+to the sampling parameter. This includes equality at a power of two. -/
+theorem dyadic_margin {ε : UnitCut} {k : Nat}
+    (he : ε.lower 0 1) (hk : ¬ ε.lower k 2) :
+    ∃ t, 1 ≤ t ∧ ε.lower k (2*2^t) ∧ ¬ ε.lower k (2^t) := by
+  obtain ⟨u, v, huv, hu⟩ := ε.rounded he
+  rw [Nat.zero_mul, Nat.mul_one] at hu
+  have hb : ε.lower k (2*2^(k*v)) := by
+    apply ε.down huv (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
+    exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
+      (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (Nat.le_mul_of_pos_left _ hu))
+  obtain ⟨m, hm, hm'⟩ := crossing (A := fun n => ¬ε.lower k (2*2^n)) (n := k*v)
+    (by simpa only [Nat.pow_zero, Nat.mul_one] using hk) (fun h => h hb)
+  refine ⟨m+1, Nat.succ_pos _, Classical.byContradiction hm', ?_⟩
+  rw [Nat.pow_succ']
+  exact hm
+
+/-- For ε > 1/2, select m/n < ε with m/n ≥ 1/2 and
+1 - m/n ≤ (3/2) (1 - e/f) simultaneously for every e/f < ε.
+Use a mesh of width at most half the gap to one. -/
+theorem near_one_margin {ε : UnitCut} (he : ε.lower 0 1)
+    (ht : ε.upper 1 1) (hh : ε.lower 1 2) :
+    ∃ m n, 0 < m ∧ n ≤ 2*m ∧ ε.lower m n ∧
+      ∀ e f, ε.lower e f → 2*(n-m)*f ≤ 3*n*(f-e) := by
+  obtain ⟨_, c, d, hd, hc, hcut⟩ := ht
+  rw [Nat.mul_one, Nat.one_mul] at hc
+  have h0 : ε.lower 0 (2*d) := ε.down he (by omega) (by simp)
+  have htop : ¬ ε.lower (2*d) (2*d) := fun h => Nat.lt_irrefl _ (ε.bounded h)
+  obtain ⟨m, hm, hm'⟩ := crossing (A := fun j => ε.lower j (2*d)) h0 htop
+  have hhalf := UnitCut.separate hh (by omega : 0 < 2*d) hm'
+  rw [Nat.one_mul] at hhalf
+  refine ⟨m, 2*d, by omega, by omega, hm, ?_⟩
+  intro e f h
+  have h1 := UnitCut.separate h (by omega : 0 < 2*d) hm'
+  have h2 := UnitCut.separate h hd hcut
+  have h3 := Nat.mul_le_mul_right f hc
+  rw [Nat.mul_left_comm e, Nat.add_mul m 1, Nat.one_mul f, Nat.mul_comm e] at h1
+  rw [Nat.succ_mul] at h3
+  rw [Nat.mul_comm e] at h2
+  rw [Nat.mul_assoc, Nat.sub_mul, Nat.mul_assoc 2 d, Nat.mul_assoc 3, Nat.mul_assoc 2 d,
+    Nat.mul_sub d]
+  omega
+
+private theorem near_one_payment {a b P Q m n e f : Nat}
+    (hf : 0 < f) (h : 9*Q*a*(f-e) ≤ P*b*2*f)
+    (hm : 2*(n-m)*f ≤ 3*n*(f-e)) :
+    3*(n-m)*a*Q ≤ n*b*P := by
+  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0 < 2) hf)
+  calc
+    _ = 3*a*Q * (2*(n-m)*f) := by ac_rfl
+    _ ≤ 3*a*Q * (3*n*(f-e)) := Nat.mul_le_mul_left _ hm
+    _ = n * (9*Q*a*(f-e)) := by
+      rw [show (9 : Nat) = 3*3 by decide]
+      ac_rfl
+    _ ≤ n * (P*b*2*f) := Nat.mul_le_mul_left _ h
+    _ = _ := by ac_rfl
+
+/-- The real price comparison in cut form. Below saturation each
+strict rational upper estimate P/Q for p pays for some strict upper
+estimate a/b for q and strict lower estimate e/f for ε. Equivalently,
+p ≥ min(1, (9/2) q log₂(k/ε)) for 0 < q, ε < 1. -/
+def RealPrice (q p ε : UnitCut) (k : Nat) : Prop :=
+  ∀ P Q, P < Q → p.upper P Q →
+    ∃ a b e f, 0 < a ∧ a < b ∧ q.upper a b ∧ 0 < e ∧ ε.lower e f ∧
+      (k*f)^(9*Q*a) ≤ 2^(P*b*2)*e^(9*Q*a)
+
+open Sampling
+
+variable {α : Type} [DecidableEq α]
+
+/-- Every strict rational upper estimate for q below one is a valid
+spread parameter. -/
+def SpreadCut (q : UnitCut) (H : List (List α)) : Prop :=
+  ∀ a b, 0 < a → a < b → q.upper a b → QSpread a b H
+
+/-- A single rational m/n strictly below ε bounds the failure
+probability at every rational sample rate above p, including the full
+sample at 1. This encodes strict success at the real rate p by the
+right limit of the decreasing Bernoulli polynomial. -/
+def RealSuccess (p ε : UnitCut) (X : List α) (H : List (List α)) : Prop :=
+  ∃ m n, ε.lower m n ∧
+    ∀ P Q, 0 < Q → P ≤ Q → (p.upper P Q ∨ P = Q) →
+      n * avg P Q X (fail H) ≤ m * Q^X.length
+
+variable {X : List α} {H : List (List α)} {k : Nat} {q p ε : UnitCut}
+
+private theorem via_margin {m n : Nat} (hH : Bounded X H k) (hF : 0 < H.length)
+    (hm : ε.lower m n)
+    (h : ∀ P Q, P < Q → p.upper P Q → n * avg P Q X (fail H) ≤ m * Q^X.length) :
+    RealSuccess p ε X H := by
+  refine ⟨m, n, hm, ?_⟩
+  intro P Q _ hPQ hp
+  rcases Nat.lt_or_eq_of_le hPQ with hlt | rfl
+  · exact h P Q hlt (hp.resolve_right (Nat.ne_of_lt hlt))
+  · rw [full_sample hH hF, Nat.mul_zero]
+    exact Nat.zero_le _
+
+/-- The spread witness may depend on the rational upper estimate for
+the sampling rate. This also applies when q is specified by a root. -/
+theorem real_transfer (hx : X.Nodup) (hH : Bounded X H k) (hF : 0 < H.length)
+    (hk : 1 ≤ k) (he : ε.lower 0 1) (he' : ε.upper 1 1)
+    (ht : ∀ P Q, P < Q → p.upper P Q →
+      ∃ a b e f, 0 < a ∧ a < b ∧ QSpread a b H ∧ 0 < e ∧ ε.lower e f ∧
+        (k*f)^(9*Q*a) ≤ 2^(P*b*2)*e^(9*Q*a)) : RealSuccess p ε X H := by
+  by_cases h : ε.lower k 2
+  · have hk1 : k = 1 := by have := ε.bounded h; omega
+    subst k
+    obtain ⟨m, n, hm, hn, hl, hgap⟩ := near_one_margin he he' h
+    apply via_margin hH hF hl
+    intro P Q hPQ hp
+    obtain ⟨a,b,e,f,ha,hab,hq,he0,hef,hprice⟩ := ht P Q hPQ hp
+    rw [Nat.one_mul] at hprice
+    have hef' := ε.bounded hef
+    have hpay := near_one_payment (Nat.lt_trans he0 hef') (log_linear he0 hef' hprice)
+      (hgap e f hef)
+    exact Nat.le_of_lt (single_small hx hH (spread_rich 1 hF hq)
+      (by decide) ha (Nat.lt_trans ha hab) hp.1 (Nat.le_of_lt hPQ) hm (ε.bounded hl) hn hpay)
+  · obtain ⟨t, ht1, hl, hcut⟩ := dyadic_margin he h
+    apply via_margin hH hF hl
+    intro P Q hPQ hp
+    obtain ⟨a,b,e,f,ha,hab,hq,he0,hef,hprice⟩ := ht P Q hPQ hp
+    have hd := UnitCut.separate hef (Nat.pow_pos (by decide : 0 < 2)) hcut
+    rw [Nat.mul_comm e] at hd
+    exact at_round hx hH hF hq hk ha (Nat.lt_trans ha hab)
+      hp.1 (Nat.le_of_lt hPQ) ht1 (round_price he0 (Nat.le_of_lt hd) hprice)
+
+/-- Strict success for arbitrary real parameters. The selected error
+margin is independent of all the approximations in RealPrice. -/
+theorem real_threshold (hx : X.Nodup) (hH : Bounded X H k) (hF : 0 < H.length)
+    (hs : SpreadCut q H) (hk : 1 ≤ k) (he : ε.lower 0 1) (he' : ε.upper 1 1)
+    (ht : RealPrice q p ε k) : RealSuccess p ε X H := by
+  apply real_transfer hx hH hF hk he he'
+  intro P Q hPQ hp
+  obtain ⟨a,b,e,f,ha,hab,hq,hrest⟩ := ht P Q hPQ hp
+  exact ⟨a,b,e,f,ha,hab,hs a b ha hab hq,hrest⟩
+
+/-- Strict order of real numbers represented by cuts. -/
+def UnitCut.Less (x y : UnitCut) : Prop :=
+  ∃ a b, y.lower a b ∧ ¬x.lower a b
+
+/-- Failure probability at real p as a Dedekind cut. Take the supremum
+of the exact rational failure probabilities above p, with the endpoint
+p = 1 included. -/
+def failureCut (p : UnitCut) (X : List α) (H : List (List α)) : UnitCut where
+  lower m n := 0 < n ∧ ∃ P Q, 0 < Q ∧ P ≤ Q ∧ (p.upper P Q ∨ P = Q) ∧
+    m * Q^X.length < n * avg P Q X (fail H)
+  bounded := by
+    rintro m n ⟨_, P, Q, _, hp, _, h⟩
+    exact Nat.lt_of_mul_lt_mul_right
+      (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ (fail_total hp X H)))
+  down := by
+    rintro a b c d ⟨hb, P, Q, hQ, hp, hu, h⟩ hd hc
+    refine ⟨hd, P, Q, hQ, hp, hu, ?_⟩
+    apply Nat.lt_of_mul_lt_mul_left (a := b)
+    calc
+      _ = c*b*Q^X.length := by ac_rfl
+      _ ≤ a*d*Q^X.length := Nat.mul_le_mul_right _ hc
+      _ = d*(a*Q^X.length) := by ac_rfl
+      _ < d*(b*avg P Q X (fail H)) := Nat.mul_lt_mul_of_pos_left h hd
+      _ = _ := Nat.mul_left_comm _ _ _
+  rounded := by
+    rintro a b ⟨hb, P, Q, hQ, hp, hu, h⟩
+    refine ⟨a + avg P Q X (fail H), b + Q^X.length,
+      ⟨by omega, P, Q, hQ, hp, hu, ?_⟩, ?_⟩
+    · rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm (Q^X.length) (avg _ _ _ _)]
+      omega
+    · rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm (avg _ _ _ _) b]
+      omega
+
+theorem success_iff (p ε : UnitCut) (X : List α) (H : List (List α)) :
+    RealSuccess p ε X H ↔ (failureCut p X H).Less ε := by
+  constructor
+  · rintro ⟨m,n,h,hb⟩
+    refine ⟨m,n,h,?_⟩
+    rintro ⟨_,P,Q,hQ,hp,hu,hl⟩
+    exact Nat.not_lt_of_ge (hb P Q hQ hp hu) hl
+  · rintro ⟨m,n,h,hb⟩
+    refine ⟨m,n,h,?_⟩
+    intro P Q hQ hp hu
+    exact Nat.le_of_not_gt fun hl =>
+      hb ⟨Nat.lt_of_le_of_lt (Nat.zero_le m) (ε.bounded h), P,Q,hQ,hp,hu,hl⟩
+
+end RobustSunflowerC6.Bridge
+
+/- Section 21. LegacyBudget -/
+/-
+The earlier halving certificate as a local budget invariant. The singleton
+case uses the exact Bernoulli measure on the actual ambient set.
+-/
+set_option autoImplicit false
+
+namespace RobustSunflowerC6.Bridge
+
+open Tail Sampling
+
+def legacyNum (n : Nat) := if n < 128 then reserve n else 4*n-1
+
+def legacyDen (n : Nat) := if n < 128 then 1000000 else 4*n
+
+theorem legacy_pos (n : Nat) : 0 < legacyDen n := by
+  unfold legacyDen
+  split <;> omega
+
+theorem legacy_le (n : Nat) : legacyNum n ≤ legacyDen n := by
+  unfold legacyNum legacyDen
+  split
+  · rename_i h
+    have hh := (reserve_bounds n h).2
+    omega
+  · omega
+
+private theorem legacy_fits (n : Nat) : Fits n (legacyNum n, legacyDen n) := by
+  refine ⟨legacy_pos n, ?_⟩
+  by_cases h : n < 128
+  · simp only [legacyNum, legacyDen, ite_eq_left h, Nat.mul_comm 1000000, Nat.le_refl]
+  · simp only [legacyNum, legacyDen, ite_eq_right h]
+    rw [← Nat.mul_succ]
+    exact Nat.mul_le_mul_left _ (by omega)
+
+theorem legacy_budget (n : Nat) (_hn : 2 ≤ n) :
+    (legacyNum (n/2) * spendDen n + legacyDen (n/2) * spendNum n) * legacyDen n ≤
+      legacyNum n * legacyDen (n/2) * spendDen n := by
+  have h := (charge_fits (n := n) (Nat.le_refl _) (legacy_fits (n/2))).2
+  rw [charge] at h
+  rw [Nat.mul_comm (legacyNum (n/2)), Nat.mul_comm (legacyDen (n/2)),
+    Nat.mul_comm _ (legacyDen n), Nat.mul_assoc (legacyNum n),
+    Nat.mul_comm (legacyDen (n/2))]
+  by_cases hl : n < 128
+  · simp only [legacyNum, legacyDen, ite_eq_left hl] at h ⊢
+    exact h
+  · simp only [legacyNum, legacyDen, ite_eq_right hl] at h ⊢
+    rw [Nat.sub_mul, Nat.one_mul]
+    exact Nat.le_sub_of_add_le h
+
+variable {α : Type} [DecidableEq α] {X : List α} {H : List (List α)}
+variable {a b d u v : Nat}
+
+theorem legacy_terminal (hx : X.Nodup) (hH : Bounded X H 1)
+    (hr : Rich a b d (legacyNum 1) (legacyDen 1) H)
+    (hd : 0 < d) (hb : 0 < b) (hv : 0 < v) (hu : u ≤ v)
+    (hp : 24*a*v ≤ 5*b*u) : 2 * avg u v X (fail H) ≤ v^X.length := by
+  rcases single_supply hx hH hr hd hb hu with he | ⟨m, hm, hs, he⟩
+  · rw [he, Nat.mul_zero]
+    exact Nat.zero_le _
+  have hscale : 87 * v ≤ 125 * m * u := by
+    change 145000 * b ≤ 1000000 * m * a at hs
+    have h1 := Nat.mul_le_mul_right v hs
+    have h2 := Nat.mul_le_mul_left m hp
+    rw [Nat.mul_assoc 145000, Nat.mul_assoc 1000000, Nat.mul_assoc 1000000,
+      Nat.mul_assoc m] at h1
+    rw [Nat.mul_assoc 24, Nat.mul_assoc 5, Nat.mul_left_comm m 24,
+      Nat.mul_left_comm m 5, Nat.mul_left_comm m b] at h2
+    apply Nat.le_of_mul_le_mul_left _ hb
+    rw [Nat.mul_left_comm b 87, Nat.mul_assoc 125, Nat.mul_left_comm b 125]
+    omega
+  rw [he, ← Nat.mul_assoc]
+  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (terminal_hit hv hu hscale)))
+  rw [← Nat.pow_add, Nat.add_sub_of_le hm]
+  exact Nat.le_refl _
+
+end RobustSunflowerC6.Bridge
+
+/- Section 22. LegacyProcess -/
+/- Instantiate the earlier 24/5 process as well, with the original retry caps. -/
+set_option autoImplicit false
+namespace RobustSunflowerC6.Bridge
+
+open Adaptive Sampling Tail
+
+variable {α : Type} [DecidableEq α] {X : List α} {a b d u v t : Nat}
+
+structure Live (X : List α) (a b d : Nat) where
+  H : List (List α)
+  n : Nat
+  pos : 1 ≤ n
+  le : n ≤ d
+  small : Bounded X H n
+  rich : Rich a b d (legacyNum n) (legacyDen n) H
+
+def cost (x : Live X a b d) (W : List α) :=
+  dropCost a b d (x.n/2) (frags X x.H W)
+
+def child (hx : X.Nodup) (x : Live X a b d) (W : List α) (hw : W ∈ subs X)
+    (hn : 2 ≤ x.n) (hc : spendDen x.n * cost x W < spendNum x.n * b^d) : Live X a b d :=
+  let h := cheap_child hx x.small x.le x.rich hw
+    (legacy_pos _) (legacy_pos _) (legacy_budget x.n hn) hc
+  ⟨keep (x.n/2) (frags X x.H W), x.n/2, by omega, Nat.le_trans (by omega) x.le, h.1, h.2.1⟩
+
+def step (hx : X.Nodup) (x : Live X a b d) (W : List α) : Option (Live X a b d) :=
+  if hw : W ∈ subs X then
+    if hn : 2 ≤ x.n then
+      if hc : spendDen x.n * cost x W < spendNum x.n * b^d then
+        some (child hx x W hw hn hc)
+      else some x
+    else if fail x.H W = 0 then none else some x
+  else none
+
+theorem step_legal (hx : X.Nodup) (x : Live X a b d) (W : List α)
+    (y : Live X a b d) (h : step hx x W = some y) :
+    y.n = x.n ∨ (1 < x.n ∧ y.n ≤ x.n / 2) := by
+  unfold step at h
+  split at h
+  · split at h
+    · rename_i hn
+      split at h
+      · rw [← Option.some.inj h]
+        exact Or.inr ⟨hn, Nat.le_refl _⟩
+      · exact Or.inl (congrArg Live.n (Option.some.inj h).symm)
+    · split at h
+      · contradiction
+      · exact Or.inl (congrArg Live.n (Option.some.inj h).symm)
+  · contradiction
+
+private theorem weighted_cost (hx : X.Nodup) (x : Live X a b d)
+    (hn : 2 ≤ x.n) (W : List α) (hw : W ∈ subs X) :
+    (if (step hx x W).map Live.n = some x.n then 1 else 0) * (spendNum x.n * b^d) ≤
+      spendDen x.n * cost x W := by
+  rw [step, dite_eq_left hw, dite_eq_left hn]
+  split
+  · change (if some (x.n/2) = some x.n then 1 else 0) * _ ≤ _
+    rw [ite_eq_right (by intro h; have := Option.some.inj h; omega), Nat.zero_mul]
+    exact Nat.zero_le _
+  · rename_i h
+    rw [Option.map_some, ite_eq_left rfl, Nat.one_mul]
+    exact Nat.le_of_not_gt h
+
+theorem step_mass (hx : X.Nodup) (hb : 0 < b) (hu : 0 < u) (huv : u ≤ v)
+    (hp : 24*a*v ≤ 5*b*u) (x : Live X a b d) :
+    avg u v X (fun W => if (step hx x W).map Live.n = some x.n then 1 else 0)
+      ≤ retry (rates (v^X.length)) x.n := by
+  let I := fun W => if (step hx x W).map Live.n = some x.n then 1 else 0
+  have hv := Nat.lt_of_lt_of_le hu huv
+  have hD : 0 < v^X.length := Nat.pow_pos hv
+  have hI : avg u v X I ≤ v^X.length := by
+    calc
+      _ ≤ avg u v X (fun _ => 1) := avg_mono fun _ _ => by unfold I; split <;> decide
+      _ = _ := by rw [avg_const huv, Nat.mul_one]
+  apply Nat.le_of_mul_le_mul_left _ hD
+  apply (mass_iff hD hI).mpr
+  split
+  · rename_i hn
+    have he := Nat.le_antisymm hn x.pos
+    have h1 : Bounded X x.H 1 := he ▸ x.small
+    have h2 : Rich a b d (legacyNum 1) (legacyDen 1) x.H := he ▸ x.rich
+    apply Nat.le_trans _ (legacy_terminal hx h1 h2 (Nat.le_trans x.pos x.le) hb hv huv hp)
+    apply Nat.mul_le_mul_left
+    apply avg_mono
+    intro W hw
+    unfold I
+    rw [step, dite_eq_left hw, dite_eq_right (by omega)]
+    split
+    · simp
+    · rename_i h
+      exact Nat.le_trans (by split <;> decide) (Nat.pos_of_ne_zero h)
+  · rename_i hn
+    have hc : avg u v X (fun W => I W * (spendNum x.n * b^d)) ≤
+        avg u v X (fun W => spendDen x.n * cost x W) :=
+      avg_mono (weighted_cost hx x (by omega))
+    rw [avg_mul, avg_mul_left] at hc
+    have hm : 24^x.n * avg u v X (cost x) ≤ v^X.length * loss x.n * b^d :=
+      fragment_moment hx x.small x.le hu huv hp (x.n/2)
+    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^d from Nat.pow_pos hb)
+    unfold capDen capNum
+    calc
+      _ = 24^x.n * (avg u v X I * (spendNum x.n * b^d)) := by unfold I; ac_rfl
+      _ ≤ 24^x.n * (spendDen x.n * avg u v X (cost x)) := Nat.mul_le_mul_left _ hc
+      _ = spendDen x.n * (24^x.n * avg u v X (cost x)) := Nat.mul_left_comm _ _ _
+      _ ≤ spendDen x.n * (v^X.length * loss x.n * b^d) := Nat.mul_le_mul_left _ hm
+      _ = _ := by ac_rfl
+
+end RobustSunflowerC6.Bridge
+
+/- Section 23. KernelStep -/
+/- Exact expansion of a deterministic Bernoulli update into equiprobable
+outcome strings for the adaptive tail theorem. -/
+set_option autoImplicit false
+
+namespace RobustSunflowerC6.Bridge
+
+open Sampling Adaptive
+
+structure Policy (α σ : Type) (u v : Nat) (X : List α) (r : Nat → Nat) where
+  level : σ → Nat
+  step : σ → List α → Option σ
+  legal : ∀ x W y, step x W = some y →
+    level y = level x ∨ (1 < level x ∧ level y ≤ level x / 2)
+  mass : ∀ x, avg u v X (fun W => if (step x W).map level = some (level x) then 1 else 0)
+    ≤ retry r (level x)
+
+variable {α σ : Type} {u v : Nat} {X : List α} {r : Nat → Nat}
+
+private def copies (p : Policy α σ u v X r) (x : σ) : List (Option σ) :=
+  (subs X).flatMap fun W => List.replicate (wt u v X W) (p.step x W)
+
+private theorem copies_sum (p : Policy α σ u v X r) (x : σ) (f : Option σ → Nat) :
+    ((copies p x).map f).sum = avg u v X (fun W => f (p.step x W)) := by
+  unfold copies avg
+  generalize subs X = ws
+  induction ws with
+  | nil => rfl
+  | cons W ws ih =>
+    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
+      List.sum_replicate_nat, ih, List.map_cons, List.sum_cons]
+
+private def staying (l : σ → Nat) (n : Nat) (zs : List (Option σ)) : List σ :=
+  zs.filterMap fun z => if z.map l = some n then z else none
+
+private def moving (l : σ → Nat) (n : Nat) (zs : List (Option σ)) : List (Option σ) :=
+  zs.filter fun z => decide (z.map l ≠ some n)
+
+/-- The partition by rank preserves the total count, retry count and score. -/
+private theorem split_counts (l : σ → Nat) (n : Nat) (zs : List (Option σ))
+    (f : Option σ → Nat) :
+    (staying l n zs).length + (moving l n zs).length = (zs.map fun _ => 1).sum ∧
+    (staying l n zs).length = (zs.map fun z => if z.map l = some n then 1 else 0).sum ∧
+    ((staying l n zs).map fun y => f (some y)).sum +
+      ((moving l n zs).map f).sum = (zs.map f).sum := by
+  induction zs with
+  | nil => simp [staying, moving]
+  | cons z zs ih =>
+    cases z with
+    | none => simp [staying, moving] at *; omega
+    | some y =>
+      by_cases h : l y = n <;> simp [staying, moving, h] at * <;> omega
+
+/-- Each subset occurs with its exact integer Bernoulli multiplicity. -/
+def Policy.process (p : Policy α σ u v X r) (hu : u ≤ v) :
+    Process σ (v^X.length) (v^X.length) r where
+  level := p.level
+  stay x := staying p.level (p.level x) (copies p x)
+  go x := moving p.level (p.level x) (copies p x)
+  size x := by
+    rw [(split_counts _ _ _ (fun _ => 0)).1, copies_sum, avg_const hu, Nat.mul_one]
+  mass x := by
+    rw [(split_counts _ _ _ (fun _ => 0)).2.1, copies_sum]
+    exact Nat.mul_le_mul_left _ (p.mass x)
+  same x y hy := by
+    obtain ⟨z, _, hz⟩ := List.mem_filterMap.mp hy
+    split at hz
+    · rename_i h
+      rw [hz, Option.map_some] at h
+      exact Option.some.inj h
+    · contradiction
+  half x y hy := by
+    obtain ⟨hz, hn⟩ := List.mem_filter.mp hy
+    obtain ⟨W, _, hw⟩ := List.mem_flatMap.mp hz
+    exact (p.legal x W y (List.mem_replicate.mp hw).2.symm).resolve_left
+      (fun h => of_decide_eq_true hn (congrArg some h))
+
+theorem Policy.wins_step (p : Policy α σ u v X r) (hu : u ≤ v) (t : Nat) (x : σ) :
+    wins (p.process hu) (t+1) x =
+      avg u v X (fun W => score (v^X.length) t (wins (p.process hu) t) (p.step x W)) := by
+  let f := score (v^X.length) t (wins (p.process hu) t)
+  exact (split_counts p.level (p.level x) (copies p x) f).2.2.trans (copies_sum p x f)
+
+end RobustSunflowerC6.Bridge
+
+/- Section 24. LegacyCoupling -/
+/- Couple actual wins in the original process to Bernoulli hits. -/
+set_option autoImplicit false
+namespace RobustSunflowerC6.Bridge
+
+open Adaptive Sampling Tail
+
+variable {α : Type} [DecidableEq α] {X : List α} {a b d u v t : Nat}
+
+def policy (d : Nat) (hx : X.Nodup) (hb : 0 < b) (hu : 0 < u) (huv : u ≤ v)
+    (hp : 24*a*v ≤ 5*b*u) : Policy α (Live X a b d) u v X (rates (v^X.length)) :=
+  ⟨Live.n, step hx, step_legal hx, step_mass hx hb hu huv hp⟩
+
+private theorem point_score (hx : X.Nodup) (ht : t*u ≤ v)
+    (w : Live X a b d → Nat)
+    (ih : ∀ y, avg (t*u) v X (fail y.H) * (v^X.length)^t +
+       v^X.length * w y ≤ v^X.length * (v^X.length)^t)
+    (x : Live X a b d) (W : List α) (hw : W ∈ subs X) :
+    avg (t*u) v X (fun U => fail x.H (W ++ U)) * (v^X.length)^t +
+       v^X.length * score (v^X.length) t w (step hx x W) ≤ v^X.length * (v^X.length)^t := by
+  have hs (y : Live X a b d) (h : ∀ U, fail x.H (W ++ U) ≤ fail y.H U) :
+      avg (t*u) v X (fun U => fail x.H (W ++ U)) * (v^X.length)^t +
+       v^X.length * score (v^X.length) t w (some y) ≤ v^X.length * (v^X.length)^t :=
+    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
+        (avg_mono fun U _ => h U)) _) (ih y)
+  have retry := hs x (fun U => fail_mono x.H U _ fun _ h => List.mem_append.mpr (.inr h))
+  rw [step, dite_eq_left hw]
+  split
+  · split
+    · apply hs
+      exact fail_lift (x.n/2) x.small W
+    · exact retry
+  · split
+    · rename_i h
+      have hz : avg (t*u) v X (fun U => fail x.H (W ++ U)) = 0 := by
+        have he : (fun U => fail x.H (W ++ U)) = (fun _ : List α => 0) :=
+          funext fun _ => Nat.eq_zero_of_le_zero (Nat.le_trans (fail_mono _ W _
+            (fun _ ha => List.mem_append.mpr (.inl ha))) (Nat.le_of_eq h))
+        rw [he, avg_const ht, Nat.mul_zero]
+      rw [hz, Nat.zero_mul, Nat.zero_add, score]
+      exact Nat.le_refl _
+    · exact retry
+
+theorem wins_coupled (hx : X.Nodup) (hb : 0 < b) (hu : 0 < u) (huv : u ≤ v)
+    (hp : 24*a*v ≤ 5*b*u) (ht : t*u ≤ v) :
+    ∀ x : Live X a b d,
+    avg (t*u) v X (fail x.H) * (v^X.length)^t +
+      v^X.length * wins ((policy d hx hb hu huv hp).process huv) t x ≤
+      v^X.length * (v^X.length)^t := by
+  induction t with
+  | zero =>
+    intro x
+    rw [wins, Nat.mul_zero, Nat.add_zero]
+    exact Nat.mul_le_mul_right _ (fail_total ht _ _)
+  | succ t ih =>
+    intro x
+    let D := v^X.length
+    have hD : 0 < D := Nat.pow_pos (Nat.lt_of_lt_of_le hu huv)
+    have htu : t*u ≤ v := by rw [Nat.succ_mul] at ht; omega
+    let p := policy d hx hb hu huv hp
+    let w := wins (p.process huv) t
+    let F := fun W => avg (t*u) v X (fun U => fail x.H (W ++ U))
+    have h : avg u v X (fun W => F W * D^t + D * score D t w (p.step x W)) ≤
+        avg u v X (fun _ => D * D^t) :=
+      avg_mono (point_score hx htu w (ih htu) x)
+    rw [avg_add, avg_mul, avg_mul_left, ← Policy.wins_step p huv, avg_const huv] at h
+    have hm : D * avg ((t+1)*u) v X (fail x.H) ≤ avg u v X F := by
+      apply Nat.le_of_mul_le_mul_left _ hD
+      rw [← Nat.mul_assoc]
+      apply coupling_step huv htu ht _ X (fail x.H) (fail_mono _)
+      rw [← Nat.add_mul, Nat.add_comm u, Nat.succ_mul, Nat.mul_assoc]
+      exact Nat.le_refl _
+    rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm (avg _ _ _ _)]
+    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _) h
+
+variable {H : List (List α)} {k : Nat}
+
+def initial (hH : Bounded X H k) (hF : 0 < H.length)
+    (hs : QSpread a b H) (hk : 1 ≤ k) : Live X a b k :=
+  ⟨H, k, hk, Nat.le_refl _, hH, fun U hc hU =>
+    Nat.mul_le_mul (legacy_le _) (q_spread_cover_cost_ge_one a b k H U hF hs hc hU)⟩
+
+/-- Direct specialization of the original adaptive_tail, with no process
+hypothesis or probabilistic assumptions on the caller. -/
+theorem legacy_tail (hx : X.Nodup) (hH : Bounded X H k)
+    (hF : 0 < H.length) (hs : QSpread a b H) (hk : 1 ≤ k)
+    (hb : 0 < b) (hu : 0 < u) (huv : u ≤ v)
+    (hp : 24*a*v ≤ 5*b*u) (ht : t*u ≤ v) :
+    9 * 2^t * avg (t*u) v X (fail H) ≤ 25 * k * v^X.length := by
+  let D := v^X.length
+  have hd : 0 < D := Nat.pow_pos (Nat.lt_of_lt_of_le hu huv)
+  let x := initial hH hF hs hk
+  let p := (policy k hx hb hu huv hp).process huv
+  have hc := wins_coupled hx hb hu huv hp ht x
+  have h : avg (t*u) v X (fail H) * D^t ≤ D * (D^t - wins p t x) := by
+    rw [Nat.mul_sub]
+    exact Nat.le_sub_of_add_le hc
+  have htail : 9 * 2^t * (D^t - wins p t x) ≤ 25*k*D^t :=
+    adaptive_tail hd p t x hk
+  apply Nat.le_of_mul_le_mul_right _ (show 0 < D^t from Nat.pow_pos hd)
+  rw [Nat.mul_assoc]
+  refine Nat.le_trans (Nat.mul_le_mul_left _ h) ?_
+  rw [Nat.mul_left_comm]
+  exact Nat.le_trans (Nat.mul_le_mul_left _ htail) (Nat.le_of_eq (by unfold D; ac_rfl))
+
+theorem legacy_524 (hx : X.Nodup) (hH : Bounded X H k)
+    (hF : 0 < H.length) (hs : QSpread a b H) (hk : 1 ≤ k)
+    (hb : 0 < b) (hu : 0 < u) (huv : u ≤ v) (hp : 24*a*v ≤ 5*b*u)
+    {e f : Nat} (he : 0 < e) (hef : e < f) (hbig : 2^27*e ≤ k*f)
+    (ht : rounds 131 120 (k*f) e * u ≤ v) :
+    f * avg (rounds 131 120 (k*f) e * u) v X (fail H) < e * v^X.length := by
+  let t := rounds 131 120 (k*f) e
+  have hlt : 25 * (k*f) < 9 * 2^t * e :=
+    rounds_sufficient (q := 120) (e := 11) (by decide) he
+      (Nat.le_trans (Nat.le_of_lt hef) (Nat.le_mul_of_pos_left _ hk)) hbig (by decide)
+  apply Nat.lt_of_mul_lt_mul_left (a := 9 * 2^t)
+  calc
+    _ = f * (9 * 2^t * avg (t*u) v X (fail H)) := Nat.mul_left_comm _ _ _
+    _ ≤ f * (25 * k * v^X.length) :=
+      Nat.mul_le_mul_left _ (legacy_tail hx hH hF hs hk hb hu huv hp ht)
+    _ = 25 * (k*f) * v^X.length := by ac_rfl
+    _ < 9 * 2^t * e * v^X.length :=
+      Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (Nat.lt_of_lt_of_le hu huv))
+    _ = _ := Nat.mul_assoc _ _ _
+
+end RobustSunflowerC6.Bridge
+
+/- Section 25. Sunflower -/
+/- Real-parameter robust sunflower extraction at the inverse root of
+the family size. The same core works for all rational tests. -/
+set_option autoImplicit false
+
+namespace RobustSunflowerC6.Bridge
+
+open Sampling
+
+/-- For positive N and k, the cut of N^(-1/k). Its lower rationals
+are those strictly below some u/v ≤ 1 satisfying N (u/v)^k ≤ 1. -/
+def rootCut (N k : Nat) : UnitCut where
+  lower a b := 0 < b ∧ ∃ u v, u ≤ v ∧ 0 < v ∧ N*u^k ≤ v^k ∧ a*v < u*b
+  bounded := by
+    rintro a b ⟨_, u, v, huv, _, _, h⟩
+    apply Nat.lt_of_mul_lt_mul_right (a := v)
+    rw [Nat.mul_comm b v]
+    exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right _ huv)
+  down := by
+    rintro a b c d ⟨_, u, v, huv, hv, hq, h⟩ hd hc
+    refine ⟨hd, u, v, huv, hv, hq, ?_⟩
+    apply Nat.lt_of_mul_lt_mul_left (a := b)
+    calc
+      _ = c*b*v := by ac_rfl
+      _ ≤ a*d*v := Nat.mul_le_mul_right _ hc
+      _ = d*(a*v) := by ac_rfl
+      _ < d*(u*b) := Nat.mul_lt_mul_of_pos_left h hd
+      _ = _ := by ac_rfl
+  rounded := by
+    rintro a b ⟨hb, u, v, huv, hv, hq, h⟩
+    refine ⟨a+u, b+v, ⟨by omega, u, v, huv, hv, hq, ?_⟩, ?_⟩
+    · rw [Nat.add_mul, Nat.mul_add]
+      omega
+    · rw [Nat.mul_add, Nat.add_mul]
+      omega
+
+theorem root_upper {N k a b : Nat} (hab : a ≤ b)
+    (hq : (rootCut N k).upper a b) : b^k < N*a^k := by
+  obtain ⟨hb,c,d,hd,hcd,hn⟩ := hq
+  exact Nat.lt_of_not_ge fun h => hn ⟨hd, a, b, hab, hb, h, hcd⟩
+
+variable {α : Type} [DecidableEq α]
+variable {X : List α} {F : List (List α)} {k : Nat} {p ε : UnitCut}
+
+/-- At least two indexed members survive. The intersection of the
+selected edges is exactly c. Their literal link is hit with failure
+strictly below ε at the real Bernoulli rate p. -/
+theorem robust_sunflower (hx : X.Nodup) (hH : Bounded X F k)
+    (hF : 1 < F.length) (hk : 1 ≤ k) (he : ε.lower 0 1) (he' : ε.upper 1 1)
+    (ht : RealPrice (rootCut F.length k) p ε k) :
+    ∃ c, c.Nodup ∧ c.length ≤ k ∧
+      (∀ x : α, x ∈ c ↔ ∀ s ∈ F, c ⊆ s → x ∈ s) ∧
+      1 < (link F c).length ∧ RealSuccess p ε X (link F c) := by
+  obtain ⟨c, hc, hle, hi, hp, hb, hs⟩ := root_link k F hk hF
+    (fun s h => ⟨(hH s h).1, (hH s h).2.1⟩)
+  refine ⟨c, hc, hle, hi, hp, real_threshold hx ?_ (by omega) ?_ hk he he' ht⟩
+  · intro t h
+    obtain ⟨_, s, hm, _, ht'⟩ := link_edge F c t h
+    exact ⟨(hb t h).1, Nat.le_trans (hb t h).2 (Nat.sub_le _ _),
+      ht'.subset.trans (hH s hm).2.2⟩
+  · exact fun a b ha hab hq => hs a b ha hab (root_upper (Nat.le_of_lt hab) hq)
+
+/-- A singleton family has one residual edge, the empty set. -/
+theorem solo_link (S : List α) : link [S] S = [[]] := by
+  have h : (S.filter fun x => decide (x ∉ S)) = [] := by
+    apply List.eq_nil_iff_forall_not_mem.mpr
+    intro x hx
+    obtain ⟨hm, hn⟩ := List.mem_filter.mp hx
+    exact of_decide_eq_true hn hm
+  rw [link, List.filter_cons, ite_eq_left (decide_eq_true (List.Subset.refl S)),
+    List.filter_nil, List.map_singleton, h]
+
+/-- The nonempty-link convention also permits a one-member family.
+No lower bound on its sampling rate is needed in that case. -/
+theorem robust_nonempty (hx : X.Nodup) (hH : Bounded X F k)
+    (hF : 0 < F.length) (hk : 1 ≤ k) (he : ε.lower 0 1) (he' : ε.upper 1 1)
+    (ht : 1 < F.length → RealPrice (rootCut F.length k) p ε k) :
+    ∃ c, c.Nodup ∧ c.length ≤ k ∧
+      (∀ x : α, x ∈ c ↔ ∀ s ∈ F, c ⊆ s → x ∈ s) ∧
+      0 < (link F c).length ∧ RealSuccess p ε X (link F c) := by
+  by_cases h : 1 < F.length
+  · obtain ⟨c, hc, hle, hi, hp, hs⟩ := robust_sunflower hx hH h hk he he' (ht h)
+    exact ⟨c, hc, hle, hi, by omega, hs⟩
+  obtain ⟨S, rfl⟩ := List.length_eq_one_iff.mp (by omega : F.length = 1)
+  obtain ⟨hs, hle, _⟩ := hH S List.mem_cons_self
+  refine ⟨S, hs, hle, ?_, ?_⟩
+  · intro x
+    exact ⟨fun hx _ _ hsub => hsub hx,
+      fun hf => hf S List.mem_cons_self (List.Subset.refl _)⟩
+  rw [solo_link]
+  refine ⟨by simp, 0, 1, he, ?_⟩
+  intro P Q _ hp _
+  have hz : fail ([[]] : List (List α)) = fun _ => 0 :=
+    funext fun _ => fail_zero.mpr ⟨[], List.mem_cons_self, List.nil_subset _⟩
+  rw [hz, avg_const hp]
+  simp
+
+end RobustSunflowerC6.Bridge
+
+/- Section 26. Distinct sets and strict inequalities -/
+namespace RobustSunflowerC6.Bridge
+
+variable {α : Type} [DecidableEq α]
+variable {F : List (List α)} {X c : List α}
+
+/-- Different indices must denote different sets, regardless of vertex order. -/
+def Simple (F : List (List α)) : Prop :=
+  F.Pairwise fun S T => ¬(S ⊆ T ∧ T ⊆ S)
+
+theorem distinct_originals (hf : Simple F) (h : 1 < (link F c).length) :
+    ∃ S ∈ F, ∃ T ∈ F, c ⊆ S ∧ c ⊆ T ∧ ¬(S ⊆ T ∧ T ⊆ S) := by
+  let G := F.filter fun S => decide (c ⊆ S)
+  have hg : Simple G := List.Pairwise.sublist List.filter_sublist hf
+  have hm : ∀ S ∈ G, S ∈ F ∧ c ⊆ S := by
+    intro S hs
+    obtain ⟨h1, h2⟩ := List.mem_filter.mp hs
+    exact ⟨h1, of_decide_eq_true h2⟩
+  rw [link_length] at h
+  change 1 < G.length at h
+  generalize G = L at h hg hm
+  cases L with
+  | nil => contradiction
+  | cons S L =>
+    cases L with
+    | nil => contradiction
+    | cons T L =>
+      obtain ⟨hs, hcs⟩ := hm S List.mem_cons_self
+      obtain ⟨ht, hct⟩ := hm T (List.mem_cons_of_mem _ List.mem_cons_self)
+      exact ⟨S, hs, T, ht, hcs, hct, (List.pairwise_cons.mp hg).1 T List.mem_cons_self⟩
+
+/-- Real spread threshold in the strict order on cuts. -/
+theorem spread_450 {k : Nat} {q p ε : UnitCut}
+    (hx : X.Nodup) (hH : Bounded X F k) (hF : 0 < F.length)
+    (hs : SpreadCut q F) (hk : 1 ≤ k) (he : ε.lower 0 1) (he' : ε.upper 1 1)
+    (ht : RealPrice q p ε k) : (failureCut p X F).Less ε :=
+  (success_iff _ _ _ _).mp (real_threshold hx hH hF hs hk he he' ht)
+
+/-- For a family of sets, the subfamily containing c has two distinct
+original members, intersection c, and a link with failure below ε. -/
+theorem sunflower_450 {k : Nat} {γ ε : UnitCut}
+    (hx : X.Nodup) (hH : Bounded X F k) (hf : Simple F)
+    (hF : 1 < F.length) (hk : 1 ≤ k) (he : ε.lower 0 1) (he' : ε.upper 1 1)
+    (ht : RealPrice (rootCut F.length k) γ ε k) :
+    ∃ c, c.Nodup ∧ c.length ≤ k ∧
+      (∀ x : α, x ∈ c ↔ ∀ s ∈ F, c ⊆ s → x ∈ s) ∧
+      (∃ S ∈ F, ∃ T ∈ F, c ⊆ S ∧ c ⊆ T ∧ ¬(S ⊆ T ∧ T ⊆ S)) ∧
+      (failureCut γ X (link F c)).Less ε := by
+  obtain ⟨c, hc, hl, hi, hp, hs⟩ := robust_sunflower hx hH hF hk he he' ht
+  exact ⟨c, hc, hl, hi, distinct_originals hf hp, (success_iff _ _ _ _).mp hs⟩
+
+end RobustSunflowerC6.Bridge
diff --git a/test_certify_robust_sf_c6.py b/test_certify_robust_sf_c6.py
new file mode 100644
index 0000000000000000000000000000000000000000..01eaf177fb8ea287502e87cffe57df6be4b57859
--- /dev/null
+++ b/test_certify_robust_sf_c6.py
@@ -0,0 +1,126 @@
+"""Exact regression checks for the decimal bounds and the saved c=6 certificate."""
+
+import ast
+from decimal import Decimal as D, localcontext
+from fractions import Fraction as Q
+import json
+from math import comb, factorial
+from pathlib import Path
+import unittest
+
+import certify_robust_sf_c6 as cert
+
+
+class RoundingTests(unittest.TestCase):
+    def test_logs(self):
+        # ln(2) = 2 atanh(1/3). Subsequent terms have ratio below 1/9.
+        s = sum(Q(2, (2*i+1) * 3**(2*i+1)) for i in range(80))
+        self.assertLess(Q(cert.LN2_LO), s)
+        self.assertLess(s + Q(9, 8)*Q(2, 161 * 3**161), Q(cert.LN2_HI))
+        for x, k in [("0.125", -3), ("1", 0), ("2", 1), ("128", 7)]:
+            self.assertLessEqual(cert.log2_lo(D(x)), k)
+            self.assertGreaterEqual(cert.log2_hi(D(x)), k)
+
+    def test_exponentials(self):
+        # At the terminal argument 4.8 * 0.24, bound the Taylor remainder
+        # by twice its first term. Invert for the negative argument.
+        x = Q("1.152")
+        s = sum(x**i / factorial(i) for i in range(80))
+        h = s + 2*x**80 / factorial(80)
+        for arg, lo, hi in [("1.152", s, h), ("-1.152", 1/h, 1/s)]:
+            self.assertLess(Q(cert.exp_lo(D(arg))), lo)
+            self.assertLess(hi, Q(cert.exp_hi(D(arg))))
+
+    def test_powers_and_binomial_costs(self):
+        L = D("4.8")
+        costs = [D(0)]
+        for n in (2, 3, 64, 65, 128, 129, 256):
+            exact = sum(Q(comb(n, i)) / Q(L)**i for i in range(n//2 + 1, n+1))
+            costs.append(cert.E_exact_hi(n, L))
+            self.assertLessEqual(exact, Q(costs[-1]))
+            self.assertLessEqual(Q(cert.pow_int(cert.CF, L, n)), Q(L)**n)
+            self.assertGreaterEqual(Q(cert.pow_int(cert.CC, L, n)), Q(L)**n)
+        for a in ("0.50", "0.58", "0.65"):
+            i, j = Q(a).as_integer_ratio()
+            lo, hi = cert.weights(costs, a)
+            for x, l, h in zip(costs, lo, hi):
+                self.assertLessEqual(Q(l)**j, Q(x)**i)
+                self.assertLessEqual(Q(x)**i, Q(h)**j)
+        self.assertGreater(cert.E_high_level_hi(27, L), 0)
+
+    def test_pascal_rows(self):
+        for L in (D("3.2"), D("4.8"), D("5.5")):
+            rows = cert.E_rows_hi(256, L)
+            a, b = L.as_integer_ratio()
+            for n in range(2, 257):
+                total = sum(comb(n, i)*b**i*a**(n-i) for i in range(n//2+1, n+1))
+                self.assertLessEqual(Q(total, a**n), Q(rows[n]))
+
+    def test_cdf_prefix_minima(self):
+        # Compare against the literal rational minimum over every allowed child.
+        costs = cert.E_rows_hi(8, D("4.8"))
+        lo, hi = cert.weights(costs, "0.50")
+        dp = [D(0), D(0)]
+        for n in range(2, 9):
+            dp.append(cert.CC.add(hi[n], max(dp[:n//2+1])))
+        path_hi = max(dp)
+        rem = D("0.76")
+        r0 = cert.exp_hi(D("-1.152"))
+        val, low = cert.ranked_cdf_lo(costs, lo, path_hi, rem, r0, 8)
+        rows = [[1 - Q(r0)**t for t in range(9)]] * 2
+        for n in range(2, 9):
+            r = Q(costs[n])*Q(path_hi)/(Q(rem)*Q(lo[n]))
+            row = [Q(0)]
+            for t in range(8):
+                prev = min(v[t] for v in rows[:n//2+1])
+                row.append(r*row[-1] + (1-r)*prev)
+            rows.append(row)
+        self.assertLessEqual(Q(val), rows[-1][-1])
+        for t, value in enumerate(low):
+            self.assertLessEqual(Q(value), min(v[t] for v in rows))
+
+    def test_mgf_and_delay_bounds(self):
+        theta = D("1.8")
+        rhos = [cert.exp_hi(D("-1.152")), cert.CC.divide(cert.E_high_level_hi(8, D("4.8")), D("0.005"))]
+        for r in rhos:
+            exact = (1 - Q(r)) / (1 - Q(theta)*Q(r))
+            self.assertGreaterEqual(Q(cert.mgf_factor_hi(r, theta)), exact)
+        cdf = cert.after_delays_lo([D(1)] * 11, rhos)
+        r, s = map(Q, rhos)
+        for t, lo in enumerate(cdf):
+            exact = sum((1-r)*r**(i-1)*(1-s**(t-i)) for i in range(1, t))
+            self.assertLessEqual(Q(lo), exact)
+            self.assertGreaterEqual(Q(cert.exact_geom_sum_tail_hi(rhos, t)), 1-exact)
+
+    def test_saved_endpoints(self):
+        source = Path(cert.__file__)
+        tree = ast.parse(source.read_text())
+        self.assertFalse(any(isinstance(n, ast.Constant) and isinstance(n.value, float)
+                             for n in ast.walk(tree)))
+        def reject_float(token):
+            self.fail(f"Binary float in JSON: {token}")
+
+        data = json.loads(source.with_name("cert_robust_sf_c6.json").read_text(),
+                          parse_float=reject_float, parse_constant=reject_float)
+        self.assertTrue(data["ok"])
+        self.assertEqual(data["ln2_lo"], str(cert.LN2_LO))
+        self.assertEqual(data["ln2_hi"], str(cert.LN2_HI))
+        with localcontext() as ambient:
+            ambient.prec = 7
+            product, cost = cert.halving_tree_C_prod_hi(D("4.8"), D("1.8"), D("0.24"))
+        self.assertEqual(data["C_prod_hi"], str(product))
+        self.assertEqual(data["S64_tail_hi"], str(cost))
+        self.assertEqual(data["log2_C_prod_hi"], str(cert.log2_hi(product)))
+        rate = Q(data["c"]) / Q(data["L_tail"])
+        log_theta = Q(cert.log2_lo(D(data["theta_tail"])))
+        threshold = (2 + rate + Q(data["log2_C_prod_hi"])/log_theta)/(rate - 1)
+        self.assertLessEqual(threshold, Q(data["S0_exact_hi"]))
+        self.assertLessEqual(Q(data["S0_exact_hi"]), data["J0"])
+        self.assertLessEqual(Q(data["x_slack_lo"]), rate - 1/log_theta)
+        self.assertGreater(Q(data["x_slack_lo"]), 0)
+        self.assertLess(D(data["max_pr_over_eps"]), 1)
+        self.assertEqual(data["max_pr_over_eps"], data["worst_box"][-1])
+
+
+if __name__ == "__main__":
+    unittest.main()
diff --git a/verify_next_step_v2.py b/verify_next_step_v2.py
new file mode 100644
index 0000000000000000000000000000000000000000..bfce251da586875ef66407ca5cea49bf5872d604
--- /dev/null
+++ b/verify_next_step_v2.py
@@ -0,0 +1,78 @@
+"""Check the complete standalone V2 source and audit named declarations in memory."""
+
+from collections import Counter
+from hashlib import sha256
+from pathlib import Path
+import re
+import subprocess
+
+ROOT = Path(__file__).resolve().parent
+LEAN = ["elan", "run", "leanprover/lean4:v4.37.1", "lean"]
+ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
+ENTRY = {"legacy_tail", "legacy_524", "family_tail", "spread_threshold", "real_threshold",
+         "robust_sunflower", "robust_nonempty", "success_iff", "wins_coupled"}
+
+
+def declarations(source):
+    # This file uses one named namespace per section, without nesting.
+    ns = None
+    code = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
+    if re.search(r"\b(?:sorry|admit|native_decide|axiom|import|unsafe|opaque)\b", code):
+        raise SystemExit("Excluded keyword in Lean source")
+    for line in code.splitlines():
+        if line.startswith("namespace "):
+            if ns:
+                raise SystemExit("Unexpected nesting")
+            ns = line.split()[1]
+        if line.startswith("end "):
+            if ns != line.split()[1]:
+                raise SystemExit("Mismatched namespace")
+            ns = None
+        m = re.match(r"^(private )?(theorem|def|abbrev|structure) (\S+)", line)
+        if m:
+            if not ns:
+                raise SystemExit("Unscoped declaration")
+            yield ns + "." + m[3], m[2], bool(m[1])
+
+
+def main():
+    print(subprocess.check_output(LEAN + ["--version"], text=True).strip(), flush=True)
+    path = ROOT / "RobustSunflowerV2.lean"
+    data = path.read_bytes()
+    source = data.decode("utf-8")
+    items = list(declarations(source))
+    names = {name for name, _, _ in items}
+    if len(items) != len(names) or not all("RobustSunflowerC6.Bridge." + n in names for n in ENTRY):
+        raise SystemExit("Missing entry point or duplicate name")
+    counts = Counter()
+    proofs = Counter()
+    checks = "".join(f"#print axioms {name}\n" for name, _, _ in items)
+    print(f"SHA-256 {sha256(data).hexdigest()}  {path.name}", flush=True)
+    proc = subprocess.run(LEAN + ["-DautoImplicit=false", "-DwarningAsError=true",
+                                 "-j8", "-t0", "--stdin"], cwd=ROOT,
+                          input=source + "\n" + checks, text=True,
+                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
+    print(proc.stdout, end="")
+    lines = proc.stdout.splitlines()
+    if proc.returncode or len(lines) != len(items):
+        raise SystemExit("Build or declaration count failed")
+    for (name, kind, local), line in zip(items, lines):
+        printed, sep, result = line.partition("' ")
+        if not sep or printed.removeprefix("'_private._stdin.0.").removeprefix("'") != name:
+            raise SystemExit(f"Expected {name}, got {line}")
+        if result == "does not depend on any axioms":
+            deps = set()
+        else:
+            m = re.fullmatch(r"depends on axioms: \[(.+)\]", result)
+            if not m or not (deps := set(m[1].split(", "))) <= ALLOWED:
+                raise SystemExit(f"Unexpected dependency in {line}")
+        if kind == "theorem":
+            counts[local] += 1
+            proofs[", ".join(sorted(deps)) or "none"] += 1
+    print(f"PASS {counts[False]} public + {counts[True]} private theorems, {len(items)} declarations")
+    for name, n in sorted(proofs.items()):
+        print(f"{n} theorems using {name}")
+
+
+if __name__ == "__main__":
+    main()
```

</details>
