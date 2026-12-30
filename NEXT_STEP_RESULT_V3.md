# V3 proves the full q-spread threshold with c ≤ 4

**Lean 4.37.1 verified the improvement from 9/2 to 4.** The sufficient sampling rate drops by 1/9 before saturation. The proof applies to every integer k ≥ 1 and all 0 < q, ε < 1, including equality at the sampling threshold.

[Standalone Lean source](RobustSunflowerV3.lean) · [Local verifier](verify_next_step_v3.py) · [V2 comparison](NEXT_STEP_RESULT_V2.md)

## Statement

Let X be finite and H a nonempty family of subsets of X of size at most k. Suppose that for every A, the fraction of members containing A is at most q^|A|. Let Xₚ include each vertex independently with probability p ∈ [0,1]. Then

```text
p ≥ min(1, 4 q log₂(k/ε))   ⇒   Pr[∃ S ∈ H, S ⊆ Xₚ] > 1 − ε.
```

The proof allows repeated indices in H. There is no cutoff on k/ε. The inequality on the probability is strict. The result is an upper bound on the optimal constant.

| Entry point in `RobustSunflowerC6.Bridge` | What Lean proves |
|---|---|
| [`family_tail`](RobustSunflowerV3.lean#L3086) | For k ≥ 2, t rounds priced at 4q give failure ≤ k/2^(t+1) under the single Bernoulli sample at the combined rate when it is ≤ 1. |
| [`spread_threshold`](RobustSunflowerV3.lean#L3162) | Exact rational parameters, including saturation and k = 1. |
| [`spread_400`](RobustSunflowerV3.lean#L4096) | The real failure cut is strictly less than ε. |
| [`sunflower_400`](RobustSunflowerV3.lean#L4104) | The corresponding robust sunflower has two distinct original members. |

For N distinct sets of size at most k and 0 < γ, ε < 1, the sufficient size for the two-member version is

```text
N ≥ max(2, (4 log₂(k/ε) / γ)^k).
```

The selected subfamily consists of the sets containing a core c. Its intersection is c, and the family of differences S ∖ c is hit at rate γ with failure below ε. The requirement N ≥ 2 ensures that two distinct sets are available even when the numerical power is at most one. [`robust_nonempty`](RobustSunflowerV3.lean#L4039) also covers the one-member convention.

## Why two cutoffs suffice

In V2, a miss that was too expensive to halve the rank used the full retry bound. V3 first checks whether keeping slightly larger fragments still reduces the rank. The proof charges only the excess above half the rank in that case.

At rank n ≥ 2, let j be the smaller cutoff and ℓ the larger. For each cutoff i, write Cᵢ for the discarded q-cost of fragments of size greater than i. If the round has immediate hit probability h, [`fragment_moment_hit`](RobustSunflowerV3.lean#L2548) at price 4q gives

```text
Eᵢ = ∑_{r=i+1}^n binom(n,r) 4^(−r)
𝔼[Cᵢ] ≤ h Eᵢ
δ = max(0, 2ℓ − n) / n
B = δ Eⱼ + (1 − δ) Eℓ.
```

Both costs refer to the **same sample**. The reserve Rₙ satisfies Rₙ ≥ B + max(Rⱼ, Rℓ) and Rₙ ≤ 1. Spread supplies the initial unit of cover cost. When Cᵢ < B, every cover of the retained family has enough cost to continue at rank i. At cutoff zero this forces a hit.

Let F be the conditional failure probability after the current round and t further rounds, and A = n/2^(t+1) the inductive bound at the current rank. On a hit F vanishes. On a miss, [`branch`](RobustSunflowerV3.lean#L2955) uses the following three estimates.

| Condition on a miss | Bound on 2F/A |
|---|---|
| Cⱼ < B | 2j/n ≤ 1 |
| Cⱼ ≥ B and Cℓ < B | 2ℓ/n ≤ 1 + δ |
| Both costs ≥ B | 2 |

Thus 2F/A ≤ 𝟙[miss] + (δ Cⱼ + (1 − δ) Cℓ)/B. Its expectation is at most (1 − h) + h = 1. [`contract_step`](RobustSunflowerV3.lean#L3024) integrates this inequality with integer Bernoulli weights and couples the union of samples to the single sample at the combined rate. The induction starts at t = 0 with failure ≤ 1 ≤ n/2.

### Uniform reserves

| Rank n | j | ℓ |
|---|---:|---:|
| 2–3 | 0 | 0 |
| 4–5 | 2 | 2 |
| 6–7 | 2 | 4 |
| 8–127 | ⌊n/2⌋ | ⌊n/2⌋ + 1 |
| ≥ 128 | ⌊n/2⌋ | ⌊n/2⌋ + s, where s = ⌊log₂(n)/2⌋ + 1 |

For ranks 2–127, the table rounds max(Rⱼ, Rℓ) + B up to a millionth, starting with R₀ = 0. [`low_entries`](RobustSunflowerV3.lean#L2791) checks both inequalities by kernel reduction. The largest reserve for ranks 4–127 is 0.849822 at n = 81. Rank 3 has reserve 0.953125 and is skipped by the higher cutoffs.

For n ≥ 128, use Rₙ = 1 − 3s/n. The binomial sum bound gives Eⱼ ≤ 1/2 and Eℓ ≤ 1/(2·4^s) ≤ 1/(2n). Hence [`high_loss`](RobustSunflowerV3.lean#L2733) gives B ≤ (2s+1)/(2n). For each child i, we have 32i ≤ 17n and its span is at least s−1. Since s ≥ 4, the inequality 17(8s+1) ≤ 192(s−1) gives the needed reserve gap for high children. A child below 128 uses the 17/20 cap. [`charge_step`](RobustSunflowerV3.lean#L2858) proves the budget for all ranks.

## Exact threshold and real parameters

For q = a/b, p = P/Q and ε = e/f, [`Price`](RobustSunflowerV3.lean#L3107) says

```text
P = Q   or   (k f)^(4 Q a) ≤ 2^(P b) e^(4 Q a).
```

When t = ⌊log₂(k/ε)⌋ ≥ 1 this pays for t rounds, and k/2^(t+1) < ε. At k = 1 the singleton estimate handles complete rounds. For k = 1 and ε > 1/2 the reciprocal miss estimate and an integer logarithm inequality use the fractional budget directly. Full sampling hits a member of any nonempty family.

V3 retains V2's real-number representation. [`RealPrice`](RobustSunflowerV3.lean#L3442) tests every rational rate strictly above p and below one using a strict upper approximation to q and a positive lower approximation to ε. [`real_threshold`](RobustSunflowerV3.lean#L3509) produces a single rational margin below ε valid for all such rates and the endpoint one. [`failureCut`](RobustSunflowerV3.lean#L3524) represents the supremum of the exact failure probabilities at those rates.

In ordinary real notation the price tests express the displayed threshold by density and continuity. For finite X the Bernoulli failure polynomial is continuous and decreasing, so the supremum gives its value at p. Lean works directly with these cuts and exact powers. The identification with conventional real logarithms and probability notation is a mathematical interpretation, without a separate formal translation to a real-analysis library.

## Local verification and SHA-256

**222/222 theorems passed** on Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`. The standalone file passed directly with automatic implicits disabled and warnings treated as errors. The verifier also checked both spread entry points and the sunflower corollary against the explicit power comparisons for c = 4 and queried the axiom dependencies of all 311 named declarations, including 150 public theorems, 72 private theorems and 89 other declarations.

The source has zero explicit imports, zero custom axioms and zero uses of `sorry`, `admit` or `native_decide`. Both spread theorems and the distinct-set sunflower theorem use exactly `propext`, `Classical.choice` and `Quot.sound`.

| Axiom dependencies | Theorems |
|---|---:|
| None | 17 |
| `propext` | 29 |
| `propext`, `Quot.sound` | 26 |
| `propext`, `Classical.choice` | 9 |
| All three | 141 |

The checks ran locally without on-disk Lean build products. Temporary files stayed below 50 MB. No external push was made.

```text
ca076ddd47ff8b88484085cf71c40a93b40d8613664b65d0b3a4fbf067c10914  RobustSunflowerV3.lean
c76f4cf0aa6e29de7a880ef4989fda8b6f3c972737ed1d5a04cd37577df9ea58  verify_next_step_v3.py
```

Run from the repository root with the pinned Lean toolchain installed.

```sh
elan run leanprover/lean4:v4.37.1 lean -j8 -t0 -DwarningAsError=true -DautoImplicit=false RobustSunflowerV3.lean
python3 -I -B verify_next_step_v3.py
shasum -a 256 RobustSunflowerV3.lean verify_next_step_v3.py
```
