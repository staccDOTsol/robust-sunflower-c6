# A verified 5.24 coefficient for the adaptive halving tail

> Historical report. Its transcript, checksums and embedded patch refer to the original run. See the [current manifest](SHA256SUMS.txt) and [local gate](P0_FIX_RESULT.md).

**Lean 4.37.1 verified 85 new theorems.** The main result is a bound on the fraction of losing outcome strings for an adaptive halving process. Its exact coefficient is **131/25 = 5.24** when **k/ε ≥ 2²⁷**. At the release coefficient **6**, the new tail proof applies already at **k/ε ≥ 953**.

**Scope.** The repository reports 6 for the full Robust Sunflower Lemma. That global bound remains unchanged. The new Lean results cover the adaptive probability calculation under explicit local hypotheses, dense-core extraction, cover counting, path budgets, and parts of the link to sampling. A global sunflower theorem with coefficient 5.24 would require additional arguments.

## Exact statement

Let `D > 0`, `k = p.level x ≥ 1` and `ε = a/b` for positive integers `a < b`. In `Adaptive.Process σ D D (rates D)` every state has D equiprobable outcomes, counted with multiplicity. States may encode the history. A retry preserves rank. Every other outcome finishes or moves from rank n ≥ 2 to any rank m ≤ ⌊n/2⌋. The local retry constraints are specified below.

For **every** integer horizon t ≥ 0, `Tail.adaptive_tail` proves

```text
9 · 2^t · (D^t − wins(p,t,x)) ≤ 25 · k · D^t.
```

Here `wins` counts successful strings, including every continuation after early success. `Adaptive.wins_le` proves the subtraction is exact. Equivalently, failure has probability at most `(25/9)·k·2^(−t)`. No fixed choice of a worst path is assumed.

| Lean theorem in `RobustSunflowerC6.Tail` | Required k/ε | Rounds t, rounded down | Coefficient at L = 24/5 |
|---|---:|---|---:|
| `tail_524` | ≥ 2²⁷ | (131/120) log₂(k/ε) | 131/25 |
| `tail_six` | ≥ 953 | (5/4) log₂(k/ε) | 6 |
| `tail_variable` | ≥ 6^q, integer q ≥ 1 | (1 + 1/q) log₂(k/ε) | (24/5)(1 + 1/q) |

Each row proves the **strict** inequality `b·(D^t − wins(p,t,x)) < a·D^t`. The labels in the last column multiply the exact round ratio by 24/5. For instance `(24/5)(131/120) = 131/25`. The tail coefficient decreases toward 24/5 as the cutoff grows.

```lean
theorem tail_524 (hd : 0 < D) (p : Process σ D D (rates D)) (x : σ)
    (hk : 1 ≤ p.level x) (ha : 0 < a) (hab : a < b)
    (hK : 2^27 * a ≤ p.level x * b) :
    let t := rounds 131 120 (p.level x * b) a
    b * (D ^ t - wins p t x) < a * D ^ t
```

`rounds m q u v` computes `(u^m / v^m).log2 / q` using natural division. `rounds_spec` proves both floor inequalities `(2^t)^q v^m ≤ u^m < (2^(t+1))^q v^m`. For `m=q+e` the cutoff test is `50^q ≤ 9^q K^e`. The factor two in 50 pays for losing a fractional round. Lean checks `50^120 ≤ 9^120 (2^27)^11` and `50^4 ≤ 9^4 · 953`. For the latter test 952 fails, since `6,246,072 < 6,250,000 ≤ 6,252,633`. This is a statement about that sufficient test only.

## What was checked

- **Combinatorial reduction.** `SpreadCover.lean` proves `q_spread_multicover_cost` by double counting actual incidences. For a nonempty a/b-spread family and an r-fold cover U whose members each list at most d vertices without repetition, `r b^d ≤ Σᵤ a^|u| b^(d−|u|)`. `exists_spread_link` extracts a dense core c, identifies it as the intersection of the selected original edges, and proves that the literal link is nonempty, (k−|c|)-bounded and a/b-spread. For `0 < a < b`, `k > 0` and `b^k ≤ a^k |F|` it has at least two indexed members, including at equality. The index lists permit repetitions. Distinct underlying sets require a family without repeated sets.
- **Adaptive recurrence.** `AdaptiveCDF.lean` proves monotonicity in time, the lower CDF bound against an arbitrary legal distribution of children, and contraction from a local potential inequality. The minimum ranges over every child from 0 through ⌊n/2⌋. The CDF scale and process denominator may differ.
- **Actual local hypotheses.** For n ≤ 1 the retry fraction is at most 1/2. For n ≥ 2 it is at most `E(n)/M(n)`, where `E(n)=Σ_{i>n/2} binom(n,i)(5/24)^i` with i ≤ n. `M(n)` is the cumulative reserve difference between n and ⌊n/2⌋ in millionths for n < 128, and `1/(4n)` for n ≥ 128. `mass_iff` gives the exact integer tests. `markov_mass` proves the nonterminal test for the expensive outcomes of any finite cost list satisfying the stated first-moment bound.
- **Numerical proof.** `BinomialTail.lean` proves exact factorial quotients, Pascal's identity, row sums, and `16 n² E(n) ≤ 1` for all n ≥ 128. `HalvingTail.lean` checks ranks 0 through 127 directly from the binomial sum with `decide +kernel`. The finite tables are integer witnesses found by numerical search. The search used floating-point estimates to propose reserves, then integer arithmetic to compute potentials. Only the checked inequalities enter the proof. From rank 128 onward the potential in units of 1/9000 is `25000 n − 6300`. The proof covers every rank and every legal child.
- **Budget and singletons.** `PathBudget.lean` proves total spend, including the terminal reserve 145000/1000000 exactly once, is strictly below one on every `isLegalPath`. `RoundBounds.lean` shows that when a paid partial cover plus singleton targets covers the family, the distinct targets have total q-mass greater than 0.145. With inclusion rate ≥ (24/5)q, `terminal_miss` proves that fewer than half the independent outcome strings miss all of them. `TerminalHit.lean` proves this by a fourth-degree integer polynomial inequality, without assuming a real exponential bound.

## Baseline and open obligations

The starting revision was `5714615c43e39d9318388e7aadc936ab76c5baef`. Its eleven Lean theorems include cancellation from an aggregated cover inequality, a rational J ≥ 29 check and a fixed-path product bound. The full coefficient 6 is stated in the release documents and Python certificate. The original files and all eight release checksums are unchanged.

A local call to the original `halving_tree_C_prod_hi` with the release parameters returned `8.649991544969983985…` and `0.592616820899180544…`. The JSON fields `8.6499915449` and `0.5926168208` are smaller because the writer slices the strings. Also, the two decimal contexts returned identical values for ln 2. Treat the displayed upper bounds with caution. This check does not refute 6. The Lean proofs are independent of the Python certificate.

**Remaining mathematical work.** Construct the actual random-fragment process for an arbitrary spread family. Prove its expected discarded cost satisfies the first-moment hypothesis of `markov_mass` and that its realized path satisfies the paid-cover hypothesis of `terminal_miss`. Couple successful strings to hits in the Bernoulli subset, and extend the parameter treatment to real probabilities. A uniform improvement to 5.24 would also require the smaller k/ε range. No global improvement is claimed here.

## Reproduction and axioms

From the repository root, with the installed Lean toolchain, run

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -B verify_next_step.py
```

The verifier builds actual modules in a temporary directory, uses `-DautoImplicit=false -DwarningAsError=true` and runs `#print axioms` with `-t0`. Private helpers are queried by appending commands to their defining source on standard input. Public declarations are queried from fresh imports. The verifier checks every named theorem against the allowlist. The executable Lean source has zero uses of `sorry`, `admit` or `native_decide` and zero custom axiom declarations. It removes temporary build products on exit. No packages were installed. No remote changes were made.

**96/96 passed** across the original and new modules, with 70 public and 26 private theorems. Of these, 15 use no axioms, 21 use only `propext`, 9 use `propext` and `Quot.sound`, 4 use `propext` and `Classical.choice`, and 47 use all three. No other axioms appeared.

<details>
<summary>Complete Lean build and axiom output</summary>

```text
Lean (version 4.37.1, arm64-apple-darwin24.6.0, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)
PASS RobustSunflowerC6.lean
PASS SpreadCover.lean
'_private._stdin.0.RobustSunflowerC6.max_length' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS AdaptiveCDF.lean
'_private._stdin.0.RobustSunflowerC6.Adaptive.retry_le' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Adaptive.step_bounds' depends on axioms: [propext]
'_private._stdin.0.RobustSunflowerC6.Adaptive.sum_upper' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Adaptive.sum_lower' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Adaptive.mix' depends on axioms: [propext]
PASS BinomialTail.lean
'_private._stdin.0.RobustSunflowerC6.Tail.factorial_pos' does not depend on any axioms
'_private._stdin.0.RobustSunflowerC6.Tail.choose_zero' depends on axioms: [propext]
'_private._stdin.0.RobustSunflowerC6.Tail.choose_self' depends on axioms: [propext]
'_private._stdin.0.RobustSunflowerC6.Tail.split_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.pascal' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.map_sum_add' depends on axioms: [propext, Classical.choice]
'_private._stdin.0.RobustSunflowerC6.Tail.map_sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.weight_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.scalar_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.scalar_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS TerminalHit.lean
PASS HalvingTail.lean
'_private._stdin.0.RobustSunflowerC6.Tail.rows' depends on axioms: [propext, Classical.choice]
'_private._stdin.0.RobustSunflowerC6.Tail.row' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.high_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.mix_step' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS PathBudget.lean
'_private._stdin.0.RobustSunflowerC6.Tail.gap_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.high_child' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.charge_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS RoundBounds.lean
'_private._stdin.0.RobustSunflowerC6.Tail.markov_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RobustSunflowerC6.Tail.singleton_sum' depends on axioms: [propext]
'_private._stdin.0.RobustSunflowerC6.Tail.terminal_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS TailThreshold.lean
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
'RobustSunflowerC6.halving_tree_dp_sound' does not depend on any axioms
'RobustSunflowerC6.incidence_cons' depends on axioms: [propext]
'RobustSunflowerC6.incidence_sum' depends on axioms: [propext]
'RobustSunflowerC6.incidence_lower' depends on axioms: [propext]
'RobustSunflowerC6.incidence_upper' depends on axioms: [propext]
'RobustSunflowerC6.q_spread_multicover_cost' depends on axioms: [propext]
'RobustSunflowerC6.q_spread_cover_cost_ge_one' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.link_length' depends on axioms: [propext]
'RobustSunflowerC6.degree_nil' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.degree_link' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.link_edge' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.DenseCore.degree_pos' depends on axioms: [propext]
'RobustSunflowerC6.CoreCandidate.dense' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.CoreCandidate.nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.spread_of_max_candidate' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.QSpread.no_common' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.intersection_of_spread_link' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.exists_spread_link' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Adaptive.least_le' depends on axioms: [propext]
'RobustSunflowerC6.Adaptive.le_least' depends on axioms: [propext]
'RobustSunflowerC6.Adaptive.cdf_step' does not depend on any axioms
'RobustSunflowerC6.Adaptive.cdf_terminal' depends on axioms: [propext]
'RobustSunflowerC6.Adaptive.cdf_bounds' depends on axioms: [propext]
'RobustSunflowerC6.Adaptive.cdf_mono_time' depends on axioms: [propext]
'RobustSunflowerC6.Adaptive.wins_le' depends on axioms: [propext]
'RobustSunflowerC6.Adaptive.cdf_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Adaptive.least_attained' depends on axioms: [propext]
'RobustSunflowerC6.Adaptive.cdf_complement' depends on axioms: [propext]
'RobustSunflowerC6.Adaptive.cdf_tail' depends on axioms: [propext, Quot.sound]
'RobustSunflowerC6.Adaptive.wins_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.choose_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.choose_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.loss_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.loss_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.P4_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.miss_mul_P4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.P4_double' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.terminal_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.reserve_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.reserve_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.potential_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.potential_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.potential_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.rates_le' depends on axioms: [propext, Classical.choice]
'RobustSunflowerC6.Tail.rates_terminal' depends on axioms: [propext, Classical.choice]
'RobustSunflowerC6.Tail.rates_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.mass_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.adaptive_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.path_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.path_budget_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.markov_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.singleton_supply' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.terminal_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.rounds_spec' depends on axioms: [propext]
'RobustSunflowerC6.Tail.rounds_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.tail_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.tail_524' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.tail_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustSunflowerC6.Tail.tail_variable' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS 70 public + 26 private theorems
```

</details>

<details>
<summary>SHA-256 of added sources and verifier</summary>

```text
5b585c0dc0400d9cfa765b0216a755da8889b97d91f126969cc81cdb75dd4e0e  AdaptiveCDF.lean
5994bfa8da1079122d02079af3b7be86c341f4edabb1a49214c63b849766f40c  BinomialTail.lean
f4a2a55c72e49e719a19986640faee79ad4640490291511da584a501634a5ea9  HalvingTail.lean
1273edb011cc0ece92b8779369928f4ec396b2a7df5f7004ec665fccbc0816d5  PathBudget.lean
52c6b15d8b5d11b8dd01fd3bc1784c28f6404263124ae142bb0d4d144805c00b  RoundBounds.lean
5b258a1279316e0f57d11ba7116d96fa3759b5b8d1b54e2897016354484921fd  SpreadCover.lean
7d8b92046169abfbca873739250509b1967f97e0781a06a63ee9ecd594ad8c03  TailThreshold.lean
5cf1ea32dbf9a265cd25b72a9317f1b29a0abd81bf439c396fc0db35b3176437  TerminalHit.lean
e32bb2a841ddd6b42dabb800cc390cefda61f89c8e5d5a47117668ac2de50511  verify_next_step.py
```

</details>

## Complete implementation diff

All nine additions relative to `5714615c43e39d9318388e7aadc936ab76c5baef` are included below. The patch was reapplied in a fresh temporary directory and matched all nine files byte for byte. It excludes this report itself. The original tracked files have no diff.

<details>
<summary>Eight Lean modules and the reproducible checker</summary>

```diff
diff --git a/AdaptiveCDF.lean b/AdaptiveCDF.lean
new file mode 100644
index 0000000000000000000000000000000000000000..14f3f0528e5a2761a028080bbc68e40c8f12ad3b
--- /dev/null
+++ b/AdaptiveCDF.lean
@@ -0,0 +1,302 @@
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
diff --git a/BinomialTail.lean b/BinomialTail.lean
new file mode 100644
index 0000000000000000000000000000000000000000..9378f64f21e6d2e04bb79ef6b703c3e1f443c3ea
--- /dev/null
+++ b/BinomialTail.lean
@@ -0,0 +1,179 @@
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
diff --git a/HalvingTail.lean b/HalvingTail.lean
new file mode 100644
index 0000000000000000000000000000000000000000..380092ec831fbb0ff77a372d2ce3ed0aee229143
--- /dev/null
+++ b/HalvingTail.lean
@@ -0,0 +1,229 @@
+import AdaptiveCDF
+import BinomialTail
+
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
diff --git a/PathBudget.lean b/PathBudget.lean
new file mode 100644
index 0000000000000000000000000000000000000000..8468fcf9a076d615c5e91441ec136ec7bf02e8eb
--- /dev/null
+++ b/PathBudget.lean
@@ -0,0 +1,104 @@
+import RobustSunflowerC6
+import HalvingTail
+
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
diff --git a/RoundBounds.lean b/RoundBounds.lean
new file mode 100644
index 0000000000000000000000000000000000000000..27a7beefe4baf91a301e759752c8892ab783cae8
--- /dev/null
+++ b/RoundBounds.lean
@@ -0,0 +1,134 @@
+import PathBudget
+import SpreadCover
+import TerminalHit
+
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
diff --git a/SpreadCover.lean b/SpreadCover.lean
new file mode 100644
index 0000000000000000000000000000000000000000..6d2e1890026232e86146615e291823e08dd130af
--- /dev/null
+++ b/SpreadCover.lean
@@ -0,0 +1,321 @@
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
diff --git a/TailThreshold.lean b/TailThreshold.lean
new file mode 100644
index 0000000000000000000000000000000000000000..bcfb34c81d07c9a97b5d60e1f83a8419d4e5cc88
--- /dev/null
+++ b/TailThreshold.lean
@@ -0,0 +1,109 @@
+import HalvingTail
+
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
diff --git a/TerminalHit.lean b/TerminalHit.lean
new file mode 100644
index 0000000000000000000000000000000000000000..9a42e57d0c8f83df83ceb6dec515aea5777e3f5d
--- /dev/null
+++ b/TerminalHit.lean
@@ -0,0 +1,72 @@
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
diff --git a/verify_next_step.py b/verify_next_step.py
new file mode 100644
index 0000000000000000000000000000000000000000..2319b69a9ab81a693fe470c60c1a44311de85b7f
--- /dev/null
+++ b/verify_next_step.py
@@ -0,0 +1,77 @@
+"""Build the local Lean proof from source and audit every named theorem."""
+
+import os
+from pathlib import Path
+import re
+import subprocess
+import tempfile
+
+ROOT = Path(__file__).resolve().parent
+LEAN = ["elan", "run", "leanprover/lean4:v4.37.1", "lean"]
+MODULES = [
+    "RobustSunflowerC6", "SpreadCover", "AdaptiveCDF", "BinomialTail",
+    "TerminalHit", "HalvingTail", "PathBudget", "RoundBounds", "TailThreshold",
+]
+ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
+
+
+def run(build, *args, source=None):
+    cmd = LEAN + ["-DautoImplicit=false", "-DwarningAsError=true", *args]
+    proc = subprocess.run(cmd, cwd=ROOT, env=dict(os.environ, LEAN_PATH=build),
+                          input=source, text=True, stdout=subprocess.PIPE,
+                          stderr=subprocess.STDOUT)
+    if proc.returncode:
+        raise SystemExit(proc.stdout or f"Lean exited with status {proc.returncode}")
+    return proc.stdout
+
+
+def audit(build, names, source):
+    checks = "".join(f"#print axioms {name}\n" for name in names)
+    output = run(build, "-t0", "--stdin", source=source + "\n" + checks)
+    lines = output.splitlines()
+    if len(lines) != len(names):
+        raise SystemExit(f"Unexpected audit output\n{output}")
+    for name, line in zip(names, lines):
+        printed, sep, result = line.partition("' ")
+        if not sep or printed.removeprefix("'_private._stdin.0.").removeprefix("'") != name:
+            raise SystemExit(f"Expected {name}, got {line}")
+        if result == "does not depend on any axioms":
+            continue
+        match = re.fullmatch(r"depends on axioms: \[(.+)\]", result)
+        if not match or not set(match[1].split(", ")) <= ALLOWED:
+            raise SystemExit(f"Axiom audit failed for {line}")
+    print(output, end="")
+
+
+def main():
+    print(subprocess.check_output(LEAN + ["--version"], text=True).strip())
+    public = []
+    private_count = 0
+    with tempfile.TemporaryDirectory(prefix="sunflower-lean-") as build:
+        for module in MODULES:
+            path = ROOT / (module + ".lean")
+            source = path.read_text(encoding="utf-8")
+            # The original release mentions excluded tactics in its opening comment.
+            code = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
+            if re.search(r"\b(sorry|admit|native_decide|axiom)\b", code):
+                raise SystemExit(f"Excluded declaration or tactic in {path.name}")
+            output = run(build, "-o", str(Path(build) / (module + ".olean")), path.name)
+            if output:
+                raise SystemExit(output)
+            print(f"PASS {path.name}", flush=True)
+            # Each source file has one namespace. Private names must be
+            # queried within their defining source, before the module closes.
+            [ns] = re.findall(r"^namespace (\S+)", code, re.M)
+            private = []
+            for local, name in re.findall(r"^(private )?theorem (\S+)", code, re.M):
+                (private if local else public).append(ns + "." + name)
+            if private:
+                audit(build, private, source)
+                private_count += len(private)
+        imports = "".join(f"import {module}\n" for module in MODULES)
+        audit(build, public, imports)
+    print(f"PASS {len(public)} public + {private_count} private theorems")
+
+
+if __name__ == "__main__":
+    main()
```

</details>
