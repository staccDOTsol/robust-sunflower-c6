# V5 proves c ≤ 3.995484453094503844481789 for all k/ε

Lean 4.37.1 verified the exact coefficient **3995484453094503844481789 / 10²⁴**. This improves [V4](NEXT_STEP_RESULT_V4.md) by **0.000000075905496155518211**. The proof also gives **c ≤ 3.90** for the range below. The unrestricted 3.90 target remains open in this work.

| Range | Verified coefficient |
|---|---:|
| All k ≥ 1 and 0 < ε < 1 | 3.995484453094503844481789 |
| k/ε < 2 (1000000000000 / 479959897538)⁹ | 3.90 |

The second boundary is approximately 1479.740049137127. Its inequality is strict. The unrestricted result includes the boundary.

[Standalone Lean proof](RobustSunflowerV5.lean) · [Local verifier](verify_next_step_v5.py) · [SHA-256](#verification-and-sha-256)

## Statement

Let X be finite. Let H be a nonempty indexed family of subsets of X of size at most k. Assume that for each A ⊆ X the fraction of members containing A is at most q^|A|. Include each vertex in Xₚ independently with probability p. For 0 < q, ε < 1, 0 ≤ p ≤ 1 and either applicable coefficient c above, the conclusion in conventional notation is

```text
p ≥ min(1, c q log₂(k/ε))  ⇒  Pr[∃ S ∈ H, S ⊆ Xₚ] > 1 − ε.
```

Repeated indices are allowed. The sampling inequality includes equality and full sampling. The success inequality is strict.

For N distinct sets of size at most k and 0 < γ < 1, the corresponding sufficient condition for a robust sunflower is

```text
N ≥ max(2, (c log₂(k/ε) / γ)^k).
```

The members containing the selected core include two distinct original sets. Their intersection over the entire selected subfamily equals the core. After removing the core, the link has failure probability below ε at sampling rate γ.

| Entry points in `RobustSunflowerC6.Bridge` | Unrestricted | Below the ninth boundary |
|---|---|---|
| Rational spread | [`spread_threshold`](RobustSunflowerV5.lean#L3665) | [`spread_threshold_390`](RobustSunflowerV5.lean#L3675) |
| Real spread | [`spread_3995484453094503844481789`](RobustSunflowerV5.lean#L4623) | [`spread_390`](RobustSunflowerV5.lean#L4643) |
| Distinct-set sunflower | [`sunflower_3995484453094503844481789`](RobustSunflowerV5.lean#L4631) | [`sunflower_390`](RobustSunflowerV5.lean#L4651) |

## Contraction and sampling cost

Write α = A/B, g = B/A, r = R/S and λ = L/S. All four ratios use exact integers.

```text
A = 479959897538                 B = 1000000000000
R = 423127487813376909700454779  S = 100000000000000000000000000
L = 105901422663693397713402368  D = B − A = 520040102462
```

V5 reduces the contraction from 12/25 to **0.479959897538** and the initial cost from 3.99q to **3.09q**. [`family_tail`](RobustSunflowerV5.lean#L3445) proves that a single sample at rate (3.09 + t r)q, when at most one, has failure at most (k/2) α^(t+1) for every k ≥ 1. [`contraction_lt_v4`](RobustSunflowerV5.lean#L3465) and [`coefficient_lt_v4`](RobustSunflowerV5.lean#L3468) check both strict improvements by cross multiplication.

For k/ε ≥ 2, take t ≥ 0 with 2 g^t ≤ k/ε < 2 g^(t+1). The right inequality gives failure strictly below ε. The left inequality pays for the rounds using

```text
2^L A^S ≤ B^S,    hence λ ≤ log₂ g
3.09 + t r ≤ c (1 + t λ) ≤ c log₂(k/ε).
```

[`round_price`](RobustSunflowerV5.lean#L3550) proves the cost comparison for every t with the unrestricted coefficient. For 3.90, [`round_price_390`](RobustSunflowerV5.lean#L3566) proves it for t ≤ 8. The difference 3.90(1 + t λ) − (3.09 + t r) is positive at t = 8 and negative at t = 9. [`early_rounds`](RobustSunflowerV5.lean#L4008) shows that k/ε < 2 g⁹ suffices for t ≤ 8. For k/ε < 2, necessarily k = 1 and ε > 1/2. The fractional singleton argument covers this case for both coefficients.

## Cutoffs and reserves

The reserve at rank n is a lower bound on the q-cost of every cover. Spread supplies one unit initially. For the smaller cutoff j and wider cutoff ℓ, let Cᵢ be the discarded q-cost of fragments of size greater than i. At immediate hit probability h, [`fragment_moment_hit`](RobustSunflowerV5.lean#L2542) gives

```text
Eᵢ = ∑_{u=i+1}^n binom(n,u) r^(−u)       𝔼[Cᵢ] ≤ h Eᵢ
x  = max(0, Bℓ − An)
charge = (x Eⱼ + (Dn − x) Eℓ) / (An).
```

[`charge_step`](RobustSunflowerV5.lean#L3077) shows that the reserve covers the charge plus either child reserve. On a miss, [`branch`](RobustSunflowerV5.lean#L3311) uses the smaller cutoff when affordable, then the wider cutoff, then a retry. [`contract_step`](RobustSunflowerV5.lean#L3382) averages both cost tests over the same round.

- **Base sample.** Rank one can now occur as a child. Its reserve is 0.52. [`singleton_base`](RobustSunflowerV5.lean#L3224) uses sixteen equal parts and the bound (10/11)¹⁶. At ranks 2–4, [`half_base`](RobustSunflowerV5.lean#L3139) bounds the miss probability at price 309/200 using each rank’s own reserve. [`twice_fail`](RobustSunflowerV5.lean#L3183) squares this bound using two independent samples. At ranks ≥ 5 the base bound n α/2 is at least one.
- **Ranks 1–127.** The [table](RobustSunflowerV5.lean#L2927) stores both cutoffs and the reserve in millionths. [`low_entries`](RobustSunflowerV5.lean#L3007) checks every row by kernel reduction. The maximum reserve is 0.939912 at rank 83.
- **Ranks ≥ 128.** Put s = ⌊log₂ n⌋ − 2, j = ⌊α n⌋ and ℓ = j + s. The reserve is 1 − s/n. [`tilted_mass`](RobustSunflowerV5.lean#L2807) bounds every mass of Binomial(n, α) by 1/14. [`shifted_loss`](RobustSunflowerV5.lean#L2870) gives Eⱼ₊ᵈ ≤ 1/(9 · 3ᵈ). [`high_loss`](RobustSunflowerV5.lean#L2974) bounds the charge by (B s + 2D)/(9 A n), and [`high_gap`](RobustSunflowerV5.lean#L3029) checks the available reserve.

### Large powers

The binomial comparison in [`tilt_ratio`](RobustSunflowerV5.lean#L2769) uses B^B (D S)^A ≤ D^B (A R)^A. For a fixed α this comparison requires r ≥ α⁻¹ (1−α)^(−(1−α)/α). Dividing that price by log₂(1/α) at the V5 contraction gives approximately 3.995484453094504. This explains the small change in the unrestricted coefficient. It gives no lower bound on the optimal spread constant.

[`scaled_bound`](RobustSunflowerV5.lean#L2707) proves a one-sided comparison for products of two powers. It processes the exponents by repeated squaring with scale 10⁷⁰. Every division rounds down. A final integer at least the scale certifies that the exact product of ratios is at least one. Lean checks both the binomial and logarithm comparisons this way.

## Real parameters

For q = a/b, p = P/Q, ε = e/f and coefficient C/F, the rational price condition is

```text
P = Q  or  (k f)^(C Q a) ≤ 2^(F P b) e^(C Q a).
```

[`RealPrice`](RobustSunflowerV5.lean#L3919) and [`RealPrice390`](RobustSunflowerV5.lean#L3924) use Dedekind cuts. Each rational rate strictly above p and below one must pay for some strict upper approximation to q and positive lower approximation to ε. [`geometric_margin`](RobustSunflowerV5.lean#L3864) selects the crossing before those approximations. The proof gives a single rational failure bound below ε, including the endpoint one.

[`failureCut`](RobustSunflowerV5.lean#L4041) represents the supremum of the rational failure probabilities above p and at one. On a finite ground set, continuity and monotonicity of the Bernoulli failure polynomial identify this value with failure at p. The ordinary logarithm and probability notation interprets the formal cut and power statements. There is no separate formal translation to an analysis library.

## Verification and SHA-256

**255/255 theorems passed** on Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`. The standalone file passed with automatic implicits disabled and warnings treated as errors. The verifier checked the six entry points against literal power comparisons, checked the tail and both V4 comparisons, and audited all 348 named declarations. These include 161 public and 94 private theorems.

| Axiom dependencies | Theorems |
|---|---:|
| None | 21 |
| `propext` | 31 |
| `propext`, `Quot.sound` | 26 |
| `propext`, `Classical.choice` | 11 |
| All three | 166 |

All six entry points use exactly the three listed axioms. The standalone source has zero explicit imports, zero custom axioms and no uses of `sorry`, `admit` or `native_decide`. Temporary disk use stayed below 30 MB. No Lean build products were written. Nothing was pushed externally.

```text
c4c8e9ae596aa339b840e26052011273d576ebd645f54c1f7759db1763430859  RobustSunflowerV5.lean
11fd2181770dad39d324f9faac802c854f678e1a924a2502fbb60b0cb57ca6cb  verify_next_step_v5.py
```

Run locally from the repository root with the pinned toolchain installed.

```sh
elan run leanprover/lean4:v4.37.1 lean -j8 -t0 -DwarningAsError=true -DautoImplicit=false RobustSunflowerV5.lean
python3 -I -B verify_next_step_v5.py
shasum -a 256 RobustSunflowerV5.lean verify_next_step_v5.py
```
