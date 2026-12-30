# P0 verification for robust-sunflower-c6

**Local gate passed on 2026-12-30.** From the repository root, `python3 -I -B ci/verify.py`
exited 0 with Python 3.14.8 and Lean 4.37.1 on macOS arm64. The measured run took
101.18 seconds. The largest individual build occupied 9,261,835 bytes. Sampling all files
under the run's dedicated temporary directory every 40 ms found a peak allocation of
10,199,040 bytes, below 30 MB. The gate removed its temporary directories on exit.

Both strict SHA-256 checks passed for 36 files. Coverage includes hidden files and this report.
Only the manifest itself and Git metadata are excluded. Separate rejection checks caught
stale bytes, omitted, duplicate and malformed records, a hidden unlisted file, a symlink,
an altered permitted axiom set and a missing generated theorem. The gate and all seven
companions rejected optimization and extra arguments.

## Local scope

The gate pins Lean at commit `6be762c4573d467cf3159beda61a8e74cc269a36`.
The checkout started at `5714615c43e39d9318388e7aadc936ab76c5baef` with additional local work through V5.
The [manifest](SHA256SUMS.txt) identifies the working files, including this report.
The [workflow](.github/workflows/lean-and-companion-ci.yml) uses a self-hosted runner,
read-only contents permission and checkout without persisted credentials. Its toolchain
step selected the installed Lean 4.37.1 locally and skipped `apt-get`. YAML, shell syntax
and ShellCheck passed. The installation fallback was not exercised.
No external push or remote configuration change was made. GitHub Actions status, annotations,
runner isolation and fork approval settings remain unverified.

## Lean inventory

| Sources | Public | Private | Named | Compiled theorems | Other compiled declarations |
|---|---:|---:|---:|---:|---:|
| C6 and eight supporting modules | 70 | 26 | 96 | 189 | 80 |
| V2 | 144 | 72 | 216 | 474 | 176 |
| V3 | 150 | 72 | 222 | 507 | 181 |
| V4 | 154 | 82 | 236 | 554 | 182 |
| V5 | 161 | 94 | 255 | 569 | 211 |
| **All 13 modules** | **679** | **346** | **1,025** | **2,293** | **830** |

Each standalone revision repeats earlier results. Counts are per module and include those repetitions.
The [contract](ci/contract.json) records exact transitive axiom sets for each compiled declaration.
Among the 2,293 compiled theorems, 369 use no axioms, 203 use only `propext`,
166 use `propext` and `Quot.sound`, 132 use `propext` and `Classical.choice`, and 1,423 use all three.

[V5](RobustSunflowerV5.lean) retains its source digest
`c4c8e9ae596aa339b840e26052011273d576ebd645f54c1f7759db1763430859`.
Its standalone verifier checks 348 named declarations and ten literal comparisons, including the
rational spread, cut-based spread and distinct-set sunflower statements for each coefficient.
The unrestricted bound is **c ≤ 3.995484453094503844481789**.
The 3.90 result requires **k/ε < 2 (1000000000000 / 479959897538)⁹**.
The [V5 report](NEXT_STEP_RESULT_V5.md) explains how to interpret the integer powers and real cuts.
An identification with a separate real-analysis or probability library lies outside these proofs.

## Independent numerical replay

The corrected coefficient-6 calculation uses 60-digit outward enclosures.
The k = 1 check bounds the exponent. The 68 individual ranks from 2 to 69 account for
1,110 boxes. The 23 dyadic ranges from 70 through 2²⁷ account for 286 more.
The largest failure-to-tolerance upper bound is below 0.998401 at J = 7a.
The moment bound starts at J = 28. The original C6 Lean inequality starts at J = 29.
The numerical replay checks its own J = 28 transition and supplies no premise to V5.

The fresh JSON matched [the saved certificate](cert_robust_sf_c6.json) byte for byte
with SHA-256 `e81e49efcc1d4b62df85d850386da06e209841e1a6a79a809a38d34e2069bc6b`.
All eight regression tests passed with zero skips. The gate checks every range, the box totals,
the worst ratio and all seven companion output digests. The generator runs without a prior JSON
file in a temporary directory. Tests read that fresh result.
