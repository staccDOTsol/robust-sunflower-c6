"""Exact regression checks for the decimal bounds and the saved c=6 certificate."""

import ast
from decimal import Decimal as D, DivisionByZero, Overflow, Underflow, localcontext
from fractions import Fraction as Q
import importlib.util
import json
from math import comb, factorial
from pathlib import Path
import sys
import unittest

# Load just this sibling so the isolated CLI needs no ambient import path.
spec = importlib.util.spec_from_file_location(
    "certify_robust_sf_c6", Path(__file__).resolve().with_name("certify_robust_sf_c6.py")
)
cert = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cert)


class RoundingTests(unittest.TestCase):
    def test_logs(self):
        # ln(2) = 2 atanh(1/3). Subsequent terms have ratio below 1/9.
        s = sum(Q(2, (2*i+1) * 3**(2*i+1)) for i in range(80))
        self.assertLess(Q(cert.LN2_LO), s)
        self.assertLess(s + Q(9, 8)*Q(2, 161 * 3**161), Q(cert.LN2_HI))
        for x, k in [("0.125", -3), ("1", 0), ("2", 1), ("128", 7)]:
            self.assertLessEqual(cert.log2_lo(D(x)), k)
            self.assertGreaterEqual(cert.log2_hi(D(x)), k)

    def test_exponentials(self):
        # At the terminal argument 4.8 * 0.24, bound the Taylor remainder
        # by twice its first term. Invert for the negative argument.
        x = Q("1.152")
        s = sum(x**i / factorial(i) for i in range(80))
        h = s + 2*x**80 / factorial(80)
        for arg, lo, hi in [("1.152", s, h), ("-1.152", 1/h, 1/s)]:
            self.assertLess(Q(cert.exp_lo(D(arg))), lo)
            self.assertLess(hi, Q(cert.exp_hi(D(arg))))

    def test_powers_and_binomial_costs(self):
        L = D("4.8")
        costs = [D(0)]
        for n in (2, 3, 64, 65, 128, 129, 256):
            exact = sum(Q(comb(n, i)) / Q(L)**i for i in range(n//2 + 1, n+1))
            costs.append(cert.E_exact_hi(n, L))
            self.assertLessEqual(exact, Q(costs[-1]))
            self.assertLessEqual(Q(cert.pow_int(cert.CF, L, n)), Q(L)**n)
            self.assertGreaterEqual(Q(cert.pow_int(cert.CC, L, n)), Q(L)**n)
        for a in ("0.50", "0.58", "0.65"):
            i, j = Q(a).as_integer_ratio()
            lo, hi = cert.weights(costs, a)
            for x, l, h in zip(costs, lo, hi):
                self.assertLessEqual(Q(l)**j, Q(x)**i)
                self.assertLessEqual(Q(x)**i, Q(h)**j)
        self.assertGreater(cert.E_high_level_hi(27, L), 0)

    def test_pascal_rows(self):
        for L in (D("3.2"), D("4.8"), D("5.5")):
            rows = cert.E_rows_hi(256, L)
            a, b = L.as_integer_ratio()
            for n in range(2, 257):
                total = sum(comb(n, i)*b**i*a**(n-i) for i in range(n//2+1, n+1))
                self.assertLessEqual(Q(total, a**n), Q(rows[n]))

    def test_cdf_prefix_minima(self):
        # Compare against the literal rational minimum over every allowed child.
        costs = cert.E_rows_hi(8, D("4.8"))
        lo, hi = cert.weights(costs, "0.50")
        dp = [D(0), D(0)]
        for n in range(2, 9):
            dp.append(cert.CC.add(hi[n], max(dp[:n//2+1])))
        path_hi = max(dp)
        rem = D("0.76")
        r0 = cert.exp_hi(D("-1.152"))
        val, low = cert.ranked_cdf_lo(costs, lo, path_hi, rem, r0, 8)
        rows = [[1 - Q(r0)**t for t in range(9)]] * 2
        for n in range(2, 9):
            r = Q(costs[n])*Q(path_hi)/(Q(rem)*Q(lo[n]))
            row = [Q(0)]
            for t in range(8):
                prev = min(v[t] for v in rows[:n//2+1])
                row.append(r*row[-1] + (1-r)*prev)
            rows.append(row)
        self.assertLessEqual(Q(val), rows[-1][-1])
        for t, value in enumerate(low):
            self.assertLessEqual(Q(value), min(v[t] for v in rows))

    def test_mgf_and_delay_bounds(self):
        theta = D("1.8")
        rhos = [cert.exp_hi(D("-1.152")), cert.CC.divide(cert.E_high_level_hi(8, D("4.8")), D("0.005"))]
        for r in rhos:
            exact = (1 - Q(r)) / (1 - Q(theta)*Q(r))
            self.assertGreaterEqual(Q(cert.mgf_factor_hi(r, theta)), exact)
        cdf = cert.after_delays_lo([D(1)] * 11, rhos)
        r, s = map(Q, rhos)
        for t, lo in enumerate(cdf):
            exact = sum((1-r)*r**(i-1)*(1-s**(t-i)) for i in range(1, t))
            self.assertLessEqual(Q(lo), exact)
            self.assertGreaterEqual(Q(cert.exact_geom_sum_tail_hi(rhos, t)), 1-exact)

    def test_invalid_bounds_rejected(self):
        with self.assertRaises(AssertionError):
            cert.mgf_factor_hi(D("0.5"), D(2))
        with self.assertRaises(AssertionError):
            cert.exact_geom_sum_tail_hi([D(1)], 3)
        for ctx in (cert.CN, cert.CF, cert.CC):
            with localcontext(ctx) as c:
                with self.assertRaises(DivisionByZero):
                    c.divide(D(1), D(0))
                with self.assertRaises(Overflow):
                    c.multiply(D(10), D(f"1e{c.Emax}"))
                with self.assertRaises(Underflow):
                    c.divide(D(f"1e{c.Emin}"), D(3))

    def test_saved_endpoints(self):
        source = Path(cert.__file__)
        tree = ast.parse(source.read_text())
        self.assertFalse(any(isinstance(n, ast.Constant) and isinstance(n.value, float)
                             for n in ast.walk(tree)))
        def reject_float(token):
            self.fail(f"Binary float in JSON: {token}")

        data = json.loads(source.with_name("cert_robust_sf_c6.json").read_text(),
                          parse_float=reject_float, parse_constant=reject_float)
        self.assertIs(data["ok"], True)
        self.assertIs(data["float_free"], True)
        self.assertEqual(data["scope"], "numerical_halving_bounds")
        self.assertEqual(data["method"], "adaptive_halving_cdf_and_mgf")
        self.assertEqual(data["precision_digits"], 60)
        self.assertEqual(data["c"], 6)
        self.assertEqual(Q(data["budget"]), 1)
        self.assertLessEqual(Q(6) / Q(cert.LN2_LO), Q(data["c_ln_upper"]))
        self.assertEqual(data["exact_k_range"], [2, 69])
        self.assertEqual(data["dyadic_J_range"], [7, 27])
        self.assertEqual(data["J0"], 28)
        self.assertEqual(data["total_boxes"], 1396)
        self.assertEqual(data["ln2_lo"], str(cert.LN2_LO))
        self.assertEqual(data["ln2_hi"], str(cert.LN2_HI))
        with localcontext() as ambient:
            ambient.prec = 7
            product, cost = cert.halving_tree_C_prod_hi(D("4.8"), D("1.8"), D("0.24"))
        self.assertEqual(data["C_prod_hi"], str(product))
        self.assertEqual(data["S64_tail_hi"], str(cost))
        self.assertEqual(data["log2_C_prod_hi"], str(cert.log2_hi(product)))
        rate = Q(data["c"]) / Q(data["L_tail"])
        log_theta = Q(cert.log2_lo(D(data["theta_tail"])))
        threshold = (2 + rate + Q(data["log2_C_prod_hi"])/log_theta)/(rate - 1)
        self.assertLessEqual(threshold, Q(data["S0_exact_hi"]))
        self.assertLessEqual(Q(data["S0_exact_hi"]), data["J0"])
        self.assertLessEqual(Q(data["x_slack_lo"]), rate - 1/log_theta)
        self.assertGreater(Q(data["x_slack_lo"]), 0)
        self.assertGreater(D(data["max_pr_over_eps"]), 0)
        self.assertLess(D(data["max_pr_over_eps"]), D("0.998401"))
        self.assertEqual(data["worst_box"][0], "J=7a")
        self.assertLess(D(data["worst_box"][1]), D(data["worst_box"][2]))
        self.assertEqual(data["max_pr_over_eps"], data["worst_box"][-1])


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("usage: python3 -I -B test_certify_robust_sf_c6.py")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(RoundingTests)
    names = [test.id().split(".")[-1] for test in suite]
    result = unittest.TestResult()
    suite.run(result)
    if (not result.wasSuccessful() or result.skipped or result.expectedFailures
            or result.testsRun != len(names) or len(names) != 8):
        for test, details in result.errors + result.failures + result.skipped + result.expectedFailures:
            print(test, details, file=sys.stderr)
        raise SystemExit(f"incomplete or failed certificate tests ({result.testsRun} run)")
    print(json.dumps({"tests": names, "tests_run": result.testsRun, "skipped": len(result.skipped)}))
