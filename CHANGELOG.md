# Changelog

All notable changes to `staccDOTsol/robust-sunflower-c6` are recorded here in reverse chronological order.

## 2026-12-29T16:19Z - Initial release (`c <= 6`, full Halving-Tree DP)

- **Summary:** Published explicit constant `c <= 6` (`c_ln <= 8.6562`) for the Robust Sunflower Lemma (`arXiv:2509.14790` Lemma 2) and `q`-spread threshold theorem for all `k >= 1, gamma in (0, 1), eps in (0, 1)`.
- **Added:** `RobustSunflowerC6.lean` (`147L`, `5,689B`, zero-import Lean `4.37.1`, `0` errors, `0` warnings, `10/11` zero-axiom, `1/11` std-3), `certify_robust_sf_c6.py` (`28,002B`, zero-`float` 60-digit directed-rounding `Decimal`, full Halving-Tree legal-path DP across Cases 1, 2, 3, `841` boxes, `max_pr_over_eps = 0.99989066`), `cert_robust_sf_c6.json`, `REPORT.md`, `README.md` (with line-1 Sponsors banner), `.github/FUNDING.yml`, `LICENSE` (MIT), `CHANGELOG.md`, `SHA256SUMS.txt`.
- **Verification:** Independent zero-nit full-replay double-`PASS` (both auditors reproduced `ok: true`, `841` boxes, `max_pr_over_eps = 0.99989066`, `AST_FLOAT_LITERALS: []`, `RobustSunflowerC6.lean` `10/11` zero axioms).
