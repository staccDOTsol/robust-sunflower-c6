# V4 proves c ≤ 3.995484529 for the full q-spread threshold

Lean 4.37.1 verified the exact coefficient **3995484529 / 1000000000**. This lowers [V3’s bound](NEXT_STEP_RESULT_V3.md) by 0.004515471. The proof gives an upper bound. It does not establish optimality, 3.75 or 3.5.

[Standalone proof](RobustSunflowerV4.lean) · [Local verifier](verify_next_step_v4.py) · [SHA-256](#verification-and-sha-256)

## Statement

Let X be finite and H a nonempty indexed family of subsets of X of size at most k, where k ≥ 1. Suppose that for every A ⊆ X, the fraction of members containing A is at most q^|A|. Let Xₚ include each vertex independently with probability p. For all 0 < q, ε < 1 and 0 ≤ p ≤ 1, the result in conventional notation is

```text
p ≥ min(1, 3.995484529 q log₂(k/ε))  ⇒  Pr[∃ S ∈ H, S ⊆ Xₚ] > 1 − ε.
```

The threshold includes equality and full sampling. The success inequality is strict. Repeated indices are allowed. There is no cutoff on k/ε.

| Entry point in `RobustSunflowerC6.Bridge` | Conclusion |
|---|---|
| [`coefficient_lt_four`](RobustSunflowerV4.lean#L3306) | 3995484529 < 4 × 1000000000 |
| [`family_tail`](RobustSunflowerV4.lean#L3285) | Failure ≤ (k/2)(12/25)^(t+1) under the single sample at the combined rate for k ≥ 2 |
| [`spread_threshold`](RobustSunflowerV4.lean#L3454) | Exact rational threshold with failure < ε |
| [`spread_3995484529`](RobustSunflowerV4.lean#L4375) | The real failure cut is strictly below ε |
| [`sunflower_3995484529`](RobustSunflowerV4.lean#L4383) | A core with two distinct original members and link failure < ε |

For N distinct sets of size at most k and 0 < γ, ε < 1, the sufficient size for the two-member conclusion is

```text
N ≥ max(2, (3.995484529 log₂(k/ε) / γ)^k).
```

The selected subfamily consists of the members containing the core. Its intersection is exactly the core. Removing the core from each member gives the link sampled at rate γ. [`robust_nonempty`](RobustSunflowerV4.lean#L4318) covers the one-member convention.

## Why the coefficient decreases

V3 halves the failure bound per round at price 4q. V4 starts with a sample at (399/100)q. Each additional round at (13492/3189)q multiplies the bound by 12/25. The larger reduction per additional round compensates for its higher price.

Write g = 25/12 and r = 13492/3189. For k/ε ≥ 2, choose t ≥ 0 with

```text
2 g^t ≤ k/ε < 2 g^(t+1).
```

The proof uses integer powers. [`round_price`](RobustSunflowerV4.lean#L3373) checks the logarithm comparison by kernel reduction and applies it to the sampling budget. With c = 3995484529/1000000000,

```text
2^152702 · 12^144209 ≤ 25^144209
399/100 ≤ c                 and      r ≤ c · 152702/144209
399/100 + t r ≤ c log₂(k/ε).
```

For k ≥ 2 the failure bound at the combined rate is k/(2 g^(t+1)) < ε. The Bernoulli coupling and monotonicity transfer it to the requested rate. When k = 1 the singleton estimate handles complete rounds. The remaining case k/ε < 2 has k = 1 and ε > 1/2. There the proof uses the fractional budget directly. At p = 1, every nonempty family is hit.

### Two cutoffs and the reserve

At rank n, let j and ℓ be the smaller and wider cutoffs. Write Cᵢ for the q-cost of discarded fragments of size greater than i. For an additional round with immediate hit probability h, [`fragment_moment_hit`](RobustSunflowerV4.lean#L2541) gives

```text
Eᵢ = ∑_{u=i+1}^n binom(n,u) r^(−u)       𝔼[Cᵢ] ≤ h Eᵢ
x  = max(0, 25ℓ − 12n)
B  = (x Eⱼ + (13n − x) Eℓ) / (12n).
```

The reserve Rₙ is a lower bound required of every cover’s q-cost. Spread supplies an initial unit. [`charge_step`](RobustSunflowerV4.lean#L2986) proves max(Rⱼ, Rℓ) + B ≤ Rₙ ≤ 1. If Cᵢ < B, the kept family can continue at rank i. At cutoff zero this forces an immediate hit.

On a miss, [`branch`](RobustSunflowerV4.lean#L3151) bounds the next rank by j, ℓ or n according to which cost tests pass. The smaller cutoff satisfies 25j ≤ 12n. The wider cutoff needs at most x extra units, and a retry needs 13n. Both costs use the same sample. Their weighted expectation is at most 12n h B, which offsets the immediate hits in [`contract_step`](RobustSunflowerV4.lean#L3222).

- **Base round.** At ranks 2–4 the reserve is at least 31/50. A miss forces C₀ ≥ 31/50. [`contract_base`](RobustSunflowerV4.lean#L3056) uses the first moment at price 399/100 to give failure ≤ 12n/50. For n ≥ 5 this bound follows from failure ≤ 1.
- **Ranks 2–127.** The smaller cutoff is zero through rank 4, two at ranks 5–8 and ⌊12n/25⌋ thereafter. The table stores the wider cutoff and the reserve in millionths. [`low_entries`](RobustSunflowerV4.lean#L2913) checks both budgets and the cutoff bounds by kernel reduction. The largest reserve at ranks 4–127 is 0.938270 at rank 122. Rank 3 uses 0.964051.
- **Ranks ≥ 128.** Set s = ⌊log₂ n⌋ − 2, j = ⌊12n/25⌋, ℓ = j + s and Rₙ = 1 − s/n. [`tilted_mass`](RobustSunflowerV4.lean#L2723) bounds each mass of Binomial(n, 12/25) by 1/14, starting at n = 128 and inducting by Pascal’s identity. [`tilted_term`](RobustSunflowerV4.lean#L2693) and a geometric sum give [Eⱼ₊ᵈ ≤ 1/(9 · 3^d)](RobustSunflowerV4.lean#L2786). Since n ≤ 2 · 3^s, [`high_loss`](RobustSunflowerV4.lean#L2880) yields B ≤ (25s + 26)/(108n). [`high_gap`](RobustSunflowerV4.lean#L2939) verifies that either child leaves this much reserve.

## Exact real statement

For q = a/b, p = P/Q and ε = e/f, [`Price`](RobustSunflowerV4.lean#L3310) is

```text
P = Q  or  (k f)^(3995484529 Q a) ≤ 2^(1000000000 P b) e^(3995484529 Q a).
```

V4 keeps V3’s Dedekind cuts. [`RealPrice`](RobustSunflowerV4.lean#L3721) tests every rational rate strictly above p and below one using a strict upper approximation to q and a positive lower approximation to ε. [`geometric_margin`](RobustSunflowerV4.lean#L3666) chooses a single boundary before approximating p. [`real_threshold`](RobustSunflowerV4.lean#L3788) supplies a uniform rational bound below ε, including the endpoint sample at one.

[`failureCut`](RobustSunflowerV4.lean#L3803) represents the supremum of exact failure probabilities at those rates and at one. For a finite ground set, continuity and monotonicity of the failure polynomial identify this with failure at p. The usual logarithm notation above interprets the power comparisons by density and continuity. Lean proves the statements directly with cuts and powers, without a separate translation to an analysis library.

## Verification and SHA-256

**236/236 theorems passed** on Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`. The standalone file passed with automatic implicits disabled and warnings treated as errors. The verifier applied the two spread theorems and the sunflower corollary to the explicit power comparisons. It checked axiom dependencies for all 326 named declarations, including 154 public and 82 private theorems.

| Axiom dependencies | Theorems |
|---|---:|
| None | 19 |
| `propext` | 31 |
| `propext`, `Quot.sound` | 26 |
| `propext`, `Classical.choice` | 9 |
| All three | 151 |

The source has zero explicit imports, zero custom axioms and no uses of `sorry`, `admit` or `native_decide`. Both spread entry points and the distinct-set sunflower theorem depend on exactly `propext`, `Classical.choice` and `Quot.sound`. Temporary files stayed below 30 MB. The checks produced no on-disk Lean build products. Nothing was pushed externally.

```text
0693a1359a0f29c06d1b8880897ba2190f6af5d45a7ec0e6e546a307f79b112a  RobustSunflowerV4.lean
ac9f8b28d64d81443b6910420f3965882a297ff7bf1beeaaab5b35302bd9a715  verify_next_step_v4.py
```

Run from the repository root with the pinned Lean toolchain installed.

```sh
elan run leanprover/lean4:v4.37.1 lean -j8 -t0 -DwarningAsError=true -DautoImplicit=false RobustSunflowerV4.lean
python3 -I -B verify_next_step_v4.py
shasum -a 256 RobustSunflowerV4.lean verify_next_step_v4.py
```
