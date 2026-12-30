"""
60-digit directed-rounding Decimal interval certificate for the numerical part of:

  Theorem (Explicit Constant c <= 6 for the Robust Sunflower Lemma & Spread Threshold):
    Let k >= 1 be an integer, q in (0, 1), and eps in (0, 1).
    Let F be a nonempty q-spread, k-bounded hypergraph on a finite ground set X, and let
    p >= min(1, 6 * q * log2(k / eps)). Then:
      Pr[exists S in F such that S subseteq X_p] > 1 - eps.

    Corollary (Explicit Robust Sunflower Lemma, sharpening Rao 2025 arXiv:2509.14790 Lemma 2):
      Every family F of at least max(2, (6 * log2(k / eps) / gamma)^k) distinct sets of size
      at most k contains a (gamma, eps)-robust sunflower (for ALL k >= 1, gamma in (0, 1),
      and ALL eps in (0, 1), without restricting to eps <= 1/2).
      Natural log equivalent: c_ln <= 8.6562 (6 / ln 2 <= 8.656170246).

Key observation (why c = 6 beats Park-Pham K = 7):
  For a q-spread (nonempty) family F, EVERY cover U of F satisfies
    |F| <= sum_{U in U} |F_U| <= |F| * sum_{U in U} q^{|U|}
  so cost(F, q) >= 1.000 (EXACTLY DOUBLE the not-q-small threshold 0.500!).
  Thus our total Markov budget along any legal halving path is 1.000 instead of 0.500.

Complete partition of (k, eps) for ALL integers k >= 1 and ALL reals eps in (0, 1):
  - Case 0 (k = 1, all eps in (0, 1)), unless the empty set is an edge: singletons with |F| >= 1/q give
    Pr[fail] <= exp(-6 * log2(1/eps)) = eps^(6 / ln 2) < eps (6 / ln 2 >= 8.65617).
  - Case 1 (2 <= k <= 69, all eps in (0, 1)): FULL Halving-Tree exact legal-path
    survival-CDF / MGF DP over ALL legal transitions l_{i+1} <= floor(l_i / 2)
    (never assumes the greedy path k -> floor(k/2) -> ...!) (budget = 1.0).
  - Case 2 (J = ceil(log2 k) in [7, J0 - 1], all k in [70, 2^(J0-1)]):
    Halving-Tree exact legal-path survival-CDF / MGF DP over s in {0..64} (budget = 1.0).
  - Case 3 (J >= J0, all k > 2^(J0-1), all eps in (0, 1)):
    1-line halving-tree MGF tail (L_tail = 4.8, theta = 1.8, m0 = 0.24, m_hi = 0.02, budget = 1.0).

The finite search needs one sufficient witness per box. For exact ranks with
B >= 80 it tries the global MGF bound, then rank-specific MGF bounds. If those
do not suffice, or B < 80, it tries up to 16 CDF round counts. Dyadic blocks
try the global MGF bound then up to 10 CDF round counts. Each candidate bounds
failure for the left-end budget. A failed trial width may be shortened, but
every accepted endpoint is rechecked and the next interval starts there.
Zero external dependencies. No binary floats. This checks the numerical
halving bounds only. The combinatorial reduction is a separate obligation.
"""

from decimal import Context, Decimal, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN, Underflow
from math import comb
import json
from pathlib import Path
import sys


# In optimized mode Python would remove the proof checks below.
if not __debug__:
    raise RuntimeError("Certificate requires Python assertions (disable -O)")

D = Decimal
# Large dyadic exponents can take a probability well below 10^-999999.
CN = Context(prec=60, rounding=ROUND_HALF_EVEN, Emin=-100_000_000, Emax=100_000_000)
CN.traps[Underflow] = True
CF = CN.copy()
CF.rounding = ROUND_FLOOR
CC = CN.copy()
CC.rounding = ROUND_CEILING
BUDGET = D("1.0")


# Decimal.ln and Decimal.exp round to nearest, even in FLOOR/CEILING
# contexts. Enclose them with adjacent representable values.
# https://docs.python.org/3/library/decimal.html#decimal.Decimal.ln
def ln_bounds(x: Decimal) -> tuple[Decimal, Decimal]:
    assert x.is_finite() and x > 0
    if x == 1:
        return D(0), D(0)
    y = CN.ln(x)
    return CN.next_minus(y), CN.next_plus(y)


def exp_lo(x: Decimal) -> Decimal:
    return CN.next_minus(CN.exp(x))


def exp_hi(x: Decimal) -> Decimal:
    return CN.next_plus(CN.exp(x))


LN2_LO, LN2_HI = ln_bounds(D(2))


def log2_hi(x: Decimal) -> Decimal:
    return CC.divide(ln_bounds(x)[1], LN2_LO if x >= 1 else LN2_HI)


def log2_lo(x: Decimal) -> Decimal:
    return CF.divide(ln_bounds(x)[0], LN2_HI if x >= 1 else LN2_LO)


def weights(Es: list[Decimal], alpha: str) -> tuple[list[Decimal], list[Decimal]]:
    # Each input is the computed upper bound, treated as an exact decimal
    # when choosing weights. Lower weights are used to allocate mass, upper
    # weights to bound the maximum path sum. Zeros have exactly zero mass.
    ap = D(alpha)
    assert ap > 0
    lo, hi = [], []
    for e in Es:
        if not e:
            l = h = D(0)
        elif ap == D("0.5"):
            w = CN.sqrt(e)
            l, h = CN.next_minus(w), CN.next_plus(w)
            assert 0 < l and CC.multiply(l, l) <= e <= CF.multiply(h, h)
        else:
            a, b = ln_bounds(e)
            l, h = exp_lo(CF.multiply(ap, a)), exp_hi(CC.multiply(ap, b))
        lo.append(l)
        hi.append(h)
    return lo, hi


def pow_int(ctx: Context, x: Decimal, n: int) -> Decimal:
    # Avoid relying on the C decimal module's nearly correctly rounded
    # two-argument power. Multiplication is monotone for nonnegative inputs.
    assert x >= 0 and n >= 0
    y = D(1)
    while n:
        if n & 1:
            y = ctx.multiply(y, x)
        n >>= 1
        if n:
            x = ctx.multiply(x, x)
    return y


def E_exact_hi(l_cur: int, L_lo: Decimal) -> Decimal:
    assert l_cur >= 1 and L_lo > 0
    t_lo = l_cur // 2 + 1
    denom = pow_int(CF, L_lo, t_lo)
    count = comb(l_cur, t_lo)
    s = CC.divide(D(count), denom)
    for t in range(t_lo + 1, l_cur + 1):
        count = count * (l_cur - t + 1) // t
        denom = CF.multiply(denom, L_lo)
        s = CC.add(s, CC.divide(D(count), denom))
    return s


def E_rows_hi(limit: int, L_lo: Decimal) -> list[Decimal]:
    """Outward Pascal recurrence for all finite ranks, with rows 0,1 unused.

    With x=1/L, the tail E[n+1] is (1+x) E[n], plus the newly admitted
    middle term C(n,r)x^(r+1) for n=2r, or minus C(n,r+1)x^(r+1)
    for n=2r+1. Subtract a LOWER bound in the latter case.
    """
    x_lo = CF.divide(D(1), L_lo)
    x_hi = CC.divide(D(1), L_lo)
    scale = CC.add(D(1), x_hi)
    lo = hi = D(1)
    v = D(0)
    rows = [D(0), D(0)]
    for n in range(limit):
        v = CC.multiply(scale, v)
        count = D(comb(n, n // 2))
        if n % 2 == 0:
            lo = CF.multiply(lo, x_lo)
            hi = CC.multiply(hi, x_hi)
            v = CC.add(v, CC.multiply(count, hi))
        else:
            v = CC.subtract(v, CF.multiply(count, lo))
        if n >= 1:
            assert v > 0
            rows.append(v)
    return rows


def E_high_level_hi(j: int, L_lo: Decimal) -> Decimal:
    assert j >= 7 and L_lo > D(4)
    q_hi = CC.divide(D(4), L_lo)
    exp_t = (1 << (j - 2)) + 1
    num = CC.multiply(D("0.5"), pow_int(CC, q_hi, exp_t))
    den = CF.subtract(D(1), q_hi)
    return CC.divide(num, den)


def mgf_factor_hi(rho_hi: Decimal, theta: Decimal) -> Decimal:
    assert theta > 1 and rho_hi >= 0
    den = CF.subtract(D(1), CC.multiply(theta, rho_hi))
    assert den > 0, f"theta*rho_hi >= 1: theta={theta}, rho={rho_hi}"
    # (1-r)/(1-theta*r) is increasing in r. At the chosen upper
    # endpoint, round the numerator UP and the denominator down.
    return CC.divide(CC.subtract(D(1), rho_hi), den)


def halving_tree_C_prod_hi(
    L_lo: Decimal,
    theta: Decimal,
    m0: Decimal,
    m_hi: Decimal = D("0.02"),
    alpha_str: str = "0.65",
) -> tuple[Decimal, Decimal]:
    rem = CF.subtract(CF.subtract(BUDGET, m0), m_hi)
    assert rem > 0
    Es = [D(0), D(0)] + [E_exact_hi(l, L_lo) for l in range(2, 65)]
    ws_lo, ws_hi = weights(Es, alpha_str)
    dp_s = [D(0)] * 65
    for l in range(2, 65):
        best = D(0)
        for nxt in range(0, l // 2 + 1):
            v = CC.add(dp_s[nxt], ws_hi[l])
            if v > best:
                best = v
        dp_s[l] = best
    S64_hi = max(dp_s)

    r0_hi = exp_hi(CF.multiply(L_lo, m0).copy_negate())
    f0_hi = mgf_factor_hi(r0_hi, theta)
    assert f0_hi >= D(1)

    dp_f = [D(0)] * 65
    dp_f[0] = f0_hi
    dp_f[1] = f0_hi
    for l in range(2, 65):
        M_lo = CF.divide(CF.multiply(rem, ws_lo[l]), S64_hi)
        r_hi = CC.divide(Es[l], M_lo)
        f_hi = mgf_factor_hi(r_hi, theta)
        best = D(0)
        for nxt in range(0, l // 2 + 1):
            v = CC.multiply(dp_f[nxt], f_hi)
            if v > best:
                best = v
        dp_f[l] = best

    C_low = max(dp_f)

    # Level j = 7 (65..128): use exact max_{l in [65..128]} E_exact_hi(l, L_lo) (45x tighter than 4^t/2)
    M7 = CF.divide(m_hi, D(2))
    e7 = max(E_exact_hi(l, L_lo) for l in range(65, 129))
    rho7 = CC.divide(e7, M7)
    f7 = mgf_factor_hi(rho7, theta)

    # Infinite geometric tail for ALL j >= 8 (l_i >= 129) with budget M_j = (m_hi / 2) * 2^{-(j-7)}
    M8 = CF.divide(m_hi, D(4))
    e8 = E_high_level_hi(8, L_lo)
    rho8 = CC.divide(e8, M8)
    q4 = CC.divide(D(4), L_lo)
    assert CC.multiply(D(2), pow_int(CC, q4, 64)) <= D("0.5"), f"tail ratio > 0.5 at L={L_lo}"
    assert CC.multiply(theta, rho8) <= D("0.05"), f"theta*rho8 > 0.05 at L={L_lo}"
    # theta^2 rho <= 1 implies (1-rho)/(1-theta rho) <= 1+theta rho.
    # The remaining rho sum is at most 2 rho8 by the geometric ratio.
    assert CC.multiply(CC.multiply(theta, theta), rho8) <= 1
    tail_factor = CC.multiply(f7, exp_hi(CC.multiply(CC.multiply(D(2), theta), rho8)))
    return CC.multiply(C_low, tail_factor), S64_hi


def ranked_cdf_lo(Es: list[Decimal], ws_lo: list[Decimal], path_hi: Decimal,
                  rem: Decimal, r0: Decimal, I: int) -> tuple[Decimal, list[Decimal]] | None:
    """Last rank and pointwise minimum over all ranks. Store prefix minima."""
    p0 = CF.subtract(D(1), r0)
    cur = [D(0)]
    for _ in range(I):
        cur.append(CF.add(CF.multiply(r0, cur[-1]), p0))
    prefix = [cur, cur]
    for n in range(2, len(Es)):
        M = CF.divide(CF.multiply(rem, ws_lo[n]), path_hi)
        r = CC.divide(Es[n], M)
        if r >= 1:
            return None
        p = CF.subtract(D(1), r)
        child = prefix[n // 2]
        cur = [D(0)]
        for t in range(I):
            cur.append(CF.add(CF.multiply(r, cur[-1]), CF.multiply(p, child[t])))
        prefix.append([x if x < y else y for x, y in zip(prefix[-1], cur)])
    return cur[-1], prefix[-1]


def after_delays_lo(cdf: list[Decimal], rhos_hi: list[Decimal]) -> list[Decimal]:
    """Prepend one geometric phase per level, including potentially skipped ones."""
    for r in rhos_hi:
        assert 0 <= r < 1
        p_lo = CF.subtract(D(1), r)
        cur = [D(0)] * len(cdf)
        for t in range(1, len(cdf)):
            cur[t] = CF.add(CF.multiply(r, cur[t - 1]), CF.multiply(p_lo, cdf[t - 1]))
        cdf = cur
    return cdf


def exact_geom_sum_tail_hi(rhos_hi: list[Decimal], I: int) -> Decimal:
    assert I >= 0 and all(0 <= r < 1 for r in rhos_hi)
    m = len(rhos_hi)
    if I < m:
        return D(1)
    dp = [D(0)] * (I + 1)
    dp[0] = D(1)
    for r in rhos_hi:
        p_lo = CF.subtract(D(1), r)
        new = [D(0)] * (I + 1)
        for t in range(1, I + 1):
            new[t] = CF.add(CF.multiply(r, new[t - 1]), CF.multiply(p_lo, dp[t - 1]))
        dp = new
    tot_lo = D(0)
    for v in dp:
        tot_lo = CF.add(tot_lo, v)
    return CC.subtract(D(1), tot_lo)


def certify_robust_sf_c6() -> dict:
    K = D("6")
    L_tail = D("4.8")
    theta = D("1.8")
    m0_tail = D("0.24")
    alpha_tail = "0.65"

    # Case 0 (k = 1): 6 / ln(2) > 8
    exp0 = CF.divide(D("6"), LN2_HI)
    assert exp0 > D(8) and CC.divide(K, LN2_LO) <= D("8.656170246")

    C_prod, S64_tail = halving_tree_C_prod_hi(L_tail, theta, m0_tail, D("0.02"), alpha_tail)
    log2_theta_lo = log2_lo(theta)
    log2_C_hi = log2_hi(C_prod)
    x_coeff_lo = CF.divide(K, L_tail)
    x_need_hi = CC.divide(D(1), log2_theta_lo)
    x_slack = CF.subtract(x_coeff_lo, x_need_hi)
    assert x_slack > 0, f"x_slack={x_slack}"

    S0_num = CC.add(CC.add(D(2), CC.divide(K, L_tail)), CC.divide(log2_C_hi, log2_theta_lo))
    S0_den = CF.subtract(x_coeff_lo, D(1))
    S0_hi = CC.divide(S0_num, S0_den)
    # I=floor(B/L) > B/L-1 strictly, so equality in the sufficient
    # tests B/L >= levels+1+log_theta(C)+x/log2(theta) is safe.
    J0 = int(CC.to_integral_value(S0_hi))
    assert J0 == 28 and J0 - 1 < S0_hi <= J0
    print(f"ROBUST-SF c=6 TAIL C_prod <= {C_prod}, log2(C) <= {log2_C_hi}, "
          f"S64 <= {S64_tail}, x_slack >= {x_slack}, J0={J0} (S0 <= {S0_hi})")

    tree_mgf_table = []
    for L_try_str in ["4.8", "5.0", "5.2", "5.5"]:
        L_try = D(L_try_str)
        for th_str, m0_str, a_str in [("1.8", "0.24", "0.65"), ("1.7", "0.24", "0.65"), ("1.9", "0.24", "0.65")]:
            th = D(th_str)
            m0 = D(m0_str)
            Cp, _ = halving_tree_C_prod_hi(L_try, th, m0, D("0.02"), a_str)
            tree_mgf_table.append((L_try, th, Cp))
    assert len(tree_mgf_table) == 12

    def mgf_x_tail(log2_l_min_lo: Decimal, num_levels: int) -> Decimal:
        r1 = CC.subtract(CC.add(D(num_levels + 1), CC.divide(log2_C_hi, log2_theta_lo)), CF.multiply(x_coeff_lo, log2_l_min_lo))
        return D(0) if r1 <= 0 else CC.divide(r1, x_slack)

    def try_tree_mgf_on_box(B_lo: Decimal, eps_lo: Decimal, num_levels: int) -> Decimal:
        best = D("Infinity")
        for L_try, th, Cp in tree_mgf_table:
            I = int(CF.to_integral_value(CF.divide(B_lo, L_try)))
            if I <= num_levels + 1:
                continue
            exp_m = I - num_levels - 1
            pr_hi = CC.divide(Cp, pow_int(CF, th, exp_m))
            rat = CC.divide(pr_hi, eps_lo)
            if rat < best:
                best = rat
        return best

    def next_box(a: Decimal, x_tail: Decimal) -> Decimal:
        # Aim for wider intervals as the available round budget increases.
        width = CN.add(D("0.05"), CN.multiply(D("0.09"), a))
        return min(x_tail, CN.add(a, width))

    def certify_endpoint(a: Decimal, x_tail: Decimal, rat: Decimal, eps_lo: Decimal) -> tuple[Decimal, Decimal]:
        # Every candidate uses the same B_lo at the left endpoint, so its
        # failure bound holds at ANY right endpoint. Recover a conservative
        # probability bound from the trial ratio. Pick an endpoint with
        # slack, then independently check the strict ratio on that box.
        assert rat.is_finite() and rat >= 0
        pr = CC.multiply(rat, eps_lo)
        b = x_tail
        if pr > 0:
            cap = log2_lo(CF.divide(D(1), pr))
            slack = min(D("0.01"), CF.divide(CF.subtract(cap, a), D(10)))
            b = min(x_tail, CF.subtract(cap, slack))
        if b <= a and x_tail > a:
            raise ArithmeticError(f"No positive certified width at x={a}, pr<={pr}")
        eps_end = exp_lo(CC.multiply(b, LN2_HI).copy_negate())
        final = CC.divide(pr, eps_end)
        assert a <= b <= x_tail and 0 <= final < D(1)
        return b, final

    def cert_exact_k_tree(label: str, k_val: int, log2_l_min_lo: Decimal, num_levels: int) -> tuple[int, Decimal, tuple]:
        """
        Certifies k = k_val over ALL legal halving paths l_0 = k_val, l_{i+1} <= floor(l_i / 2)
        using the FULL Halving-Tree DP (both survival-CDF and MGF). Zero greedy assumption!
        """
        x_tail = mgf_x_tail(log2_l_min_lo, num_levels)
        a = D(0)
        local_boxes = 0
        local_max_rat = D(0)
        local_worst = None
        while True:
            b = next_box(a, x_tail)
            B_lo = CF.multiply(K, CF.add(log2_l_min_lo, a))
            eps_lo = exp_lo(CC.multiply(b, LN2_HI).copy_negate())
            passed = False
            best_rat = D("Infinity")
            I_lo = num_levels
            I_hi = max(I_lo, int(CF.to_integral_value(CF.divide(B_lo, D("3.2")))))
            if k_val == 2:
                I_hi = max(I_lo, int(CF.to_integral_value(CF.divide(B_lo, D("2.5")))))
                I_mid = max(I_lo, min(I_hi, int(CF.to_integral_value(CF.divide(B_lo, D("3.2"))))))
            else:
                I_mid = max(I_lo, min(I_hi, int(CF.to_integral_value(CF.divide(B_lo, D("4.5"))))))

            # 1) Full Halving-Tree MGF check for large B_lo (covers ALL legal paths!)
            if B_lo >= D(80):
                rat_t = try_tree_mgf_on_box(B_lo, eps_lo, num_levels)
                if rat_t < best_rat:
                    best_rat = rat_t
                if rat_t < D(1):
                    passed = True
                if not passed:
                    for L_try_str, th_str in [("4.8", "1.8"), ("5.2", "1.9"), ("4.0", "1.5"), ("3.2", "1.35")]:
                        L_try = D(L_try_str)
                        I_try = int(CF.to_integral_value(CF.divide(B_lo, L_try)))
                        if I_try <= num_levels:
                            continue
                        th = D(th_str)
                        Es_all = E_rows_hi(k_val, L_try)
                        ws_lo, ws_hi = weights(Es_all, "0.50")
                        dp_s = [D(0)] * (k_val + 1)
                        for lc in range(2, k_val + 1):
                            dp_s[lc] = max(CC.add(dp_s[nxt], ws_hi[lc]) for nxt in range(0, lc // 2 + 1))
                        Sk_hi = max(dp_s)
                        for m0_str in ["0.20", "0.24", "0.28", "0.32"]:
                            m0 = D(m0_str)
                            rem = CF.subtract(BUDGET, m0)
                            r0_hi = exp_hi(CF.multiply(L_try, m0).copy_negate())
                            if CC.multiply(th, r0_hi) >= D("0.98"):
                                continue
                            f0_hi = mgf_factor_hi(r0_hi, th)
                            dp_f = [D(0)] * (k_val + 1)
                            dp_f[0] = f0_hi
                            dp_f[1] = f0_hi
                            skip = False
                            for lc in range(2, k_val + 1):
                                M_lo = CF.divide(CF.multiply(rem, ws_lo[lc]), Sk_hi)
                                r_hi = CC.divide(Es_all[lc], M_lo)
                                if CC.multiply(th, r_hi) >= D("0.98"):
                                    skip = True
                                    break
                                f_hi = mgf_factor_hi(r_hi, th)
                                dp_f[lc] = max(CC.multiply(dp_f[nxt], f_hi) for nxt in range(0, lc // 2 + 1))
                            if skip:
                                continue
                            pr_hi = CC.divide(dp_f[k_val], pow_int(CF, th, I_try - num_levels))
                            rat = CC.divide(pr_hi, eps_lo)
                            if rat < best_rat:
                                best_rat = rat
                            if rat < D(1):
                                passed = True
                                break
                        if passed:
                            break

            # 2) Full Halving-Tree survival-CDF DP over ALL legal paths ending at 0 from k_val!
            if not passed:
                cands = sorted(range(I_lo, I_hi + 1), key=lambda z: abs(z - I_mid))
                for I in cands[:16]:
                    L_lo = CF.divide(B_lo, D(I))
                    if L_lo <= D("2.2"):
                        continue
                    Es_all = E_rows_hi(k_val, L_lo)
                    for ap in ("0.50", "0.58"):
                        ws_lo, ws_hi = weights(Es_all, ap)
                        dp_s = [D(0)] * (k_val + 1)
                        for lc in range(2, k_val + 1):
                            dp_s[lc] = max(CC.add(dp_s[nxt], ws_hi[lc]) for nxt in range(0, lc // 2 + 1))
                        Sk_hi = max(dp_s)
                        for m0_str in ["0.16", "0.20", "0.24", "0.28", "0.32", "0.36", "0.40", "0.48", "0.56", "0.64"]:
                            m0 = D(m0_str)
                            rem = CF.subtract(BUDGET, m0)
                            r0_hi = exp_hi(CF.multiply(L_lo, m0).copy_negate())
                            if r0_hi >= D("0.98"):
                                continue
                            cdf = ranked_cdf_lo(Es_all, ws_lo, Sk_hi, rem, r0_hi, I)
                            if cdf is None:
                                continue
                            pr_hi = CC.subtract(D(1), cdf[0])
                            rat = CC.divide(pr_hi, eps_lo)
                            if rat < best_rat:
                                best_rat = rat
                            if rat < D(1):
                                passed = True
                                break
                        if passed:
                            break
                    if passed:
                        break
            b, best_rat = certify_endpoint(a, x_tail, best_rat, eps_lo)
            local_boxes += 1
            if best_rat > local_max_rat:
                local_max_rat = best_rat
                local_worst = (label, str(a), str(b), str(best_rat))
            if b == x_tail:
                break
            a = b
        return local_boxes, local_max_rat, local_worst

    def cert_dyadic_J(label: str, J: int, l_min: int, num_levels: int) -> tuple[int, Decimal, tuple]:
        log2_l_min_lo = log2_lo(D(l_min))
        x_tail = mgf_x_tail(log2_l_min_lo, num_levels)
        a = D(0)
        local_boxes = 0
        local_max_rat = D(0)
        local_worst = None

        while True:
            b = next_box(a, x_tail)
            B_lo = CF.multiply(K, CF.add(log2_l_min_lo, a))
            eps_lo = exp_lo(CC.multiply(b, LN2_HI).copy_negate())
            rat = try_tree_mgf_on_box(B_lo, eps_lo, num_levels)
            if rat < D(1):
                b, rat = certify_endpoint(a, x_tail, rat, eps_lo)
                local_boxes += 1
                if rat > local_max_rat:
                    local_max_rat = rat
                    local_worst = (label, str(a), str(b), str(rat))
                if b == x_tail:
                    break
                a = b
                continue
            I_lo = num_levels
            I_hi = max(I_lo, int(CF.to_integral_value(CF.divide(B_lo, D("4.1")))))
            I_mid = max(I_lo, min(I_hi, int(CF.to_integral_value(CF.divide(B_lo, D("4.6"))))))
            cands = sorted(range(I_lo, I_hi + 1), key=lambda z: abs(z - I_mid))
            passed = False
            best_rat = rat
            for I in cands[:10]:
                L_lo = CF.divide(B_lo, D(I))
                if L_lo <= D("4.1"):
                    continue
                rows = E_rows_hi(128 if J == 7 else 256, L_lo)
                Es_hi = [max(rows[65:129])]
                if J >= 8:
                    Es_hi.append(max(rows[129:257]))
                Es_hi.extend(E_high_level_hi(j, L_lo) for j in range(9, J + 1))
                for mh_cand in (D("0.001"), D("0.002"), D("0.004"), D("0.015"), D("0.04")):
                    rhos_try = [CC.divide(Es_hi[idx], CF.divide(mh_cand, D(2 ** (idx + 1)))) for idx in range(len(Es_hi))]
                    if max(rhos_try) < D("0.15"):
                        m_hi = mh_cand
                        rhos_hi = rhos_try
                        break
                else:
                    continue
                Es_low = rows[:65]
                for ap in ("0.50", "0.58"):
                    ws_lo, ws_hi = weights(Es_low, ap)
                    dp_s = [D(0)] * 65
                    for lc in range(2, 65):
                        best_s = D(0)
                        for nxt in range(0, lc // 2 + 1):
                            v = CC.add(dp_s[nxt], ws_hi[lc])
                            if v > best_s:
                                best_s = v
                        dp_s[lc] = best_s
                    S64_hi = max(dp_s)

                    for m0_str in ["0.16", "0.20", "0.22", "0.24", "0.26", "0.28", "0.30", "0.32", "0.36"]:
                        m0 = D(m0_str)
                        rem = CF.subtract(CF.subtract(BUDGET, m0), m_hi)
                        assert rem > 0
                        r0_hi = exp_hi(CF.multiply(L_lo, m0).copy_negate())
                        if r0_hi >= D("0.98"):
                            continue
                        cdf = ranked_cdf_lo(Es_low, ws_lo, S64_hi, rem, r0_hi, I)
                        if cdf is None:
                            continue
                        # At exit from the high ranks, a child may depend
                        # on the time remaining. Minimize pointwise before
                        # convolving with the delay from the higher ranks.
                        worst_surv_lo = after_delays_lo(cdf[1], rhos_hi)[I]
                        pr_hi = CC.subtract(D(1), worst_surv_lo)
                        rat_try = CC.divide(pr_hi, eps_lo)
                        if rat_try < best_rat:
                            best_rat = rat_try
                        if rat_try < D(1):
                            passed = True
                            break
                    if passed:
                        break
                if passed:
                    break
            b, best_rat = certify_endpoint(a, x_tail, best_rat, eps_lo)
            local_boxes += 1
            if best_rat > local_max_rat:
                local_max_rat = best_rat
                local_worst = (label, str(a), str(b), str(best_rat))
            if b == x_tail:
                break
            a = b
        return local_boxes, local_max_rat, local_worst

    total_boxes = 0
    global_max_rat = D(0)
    global_worst = None

    # Case 1: FULL Halving-Tree DP for exact k = 2..69 (ALL legal paths!)
    next_k = 2
    for l in range(2, 70):
        assert l == next_k
        nlev = l.bit_length()
        count, mr, worst = cert_exact_k_tree(f"k={l}", l, log2_lo(D(l)), nlev)
        assert count > 0 and 0 < mr < 1 and worst[0] == f"k={l}"
        next_k = l + 1
        total_boxes += count
        if mr > global_max_rat:
            global_max_rat = mr
            global_worst = worst
        print(f"  k={l} ({count} boxes, max_rat={mr})")

    # Case 2: J = 7..J0-1 (exact level splits at J=7 and J=8)
    j_cases = [
        ("J=7a", 7, 70, 127),
        ("J=7b", 7, 128, 128),
        ("J=8a", 8, 129, 255),
        ("J=8b", 8, 256, 256),
    ] + [(f"J={J}", J, (1 << (J - 1)) + 1, 1 << J) for J in range(9, J0)]
    assert next_k == 70 and len(j_cases) == 23
    for label, J, l_min, l_max in j_cases:
        assert next_k == l_min and 1 << (J - 1) < l_min <= l_max <= 1 << J
        nlev = l_max.bit_length()
        count, mr, worst = cert_dyadic_J(label, J, l_min, nlev)
        assert count > 0 and 0 < mr < 1 and worst[0] == label
        next_k = l_max + 1
        total_boxes += count
        if mr > global_max_rat:
            global_max_rat = mr
            global_worst = worst
        print(f"  {label} k={l_min}..{l_max} ({count} boxes, max_rat={mr})")

    assert next_k == (1 << (J0 - 1)) + 1
    assert total_boxes == 1396 and 0 < global_max_rat < D("0.998401")
    assert global_worst[0] == "J=7a"
    res = {
        "ok": True,
        "theorem": "robust_sunflower_lemma_and_q_spread_threshold",
        "scope": "numerical_halving_bounds",
        "ln2_lo": str(LN2_LO),
        "ln2_hi": str(LN2_HI),
        "c": int(K),
        "c_ln_upper": "8.6562",
        "budget": str(BUDGET),
        "float_free": True,
        "precision_digits": CN.prec,
        "method": "adaptive_halving_cdf_and_mgf",
        "L_tail": str(L_tail),
        "theta_tail": str(theta),
        "m0_tail": str(m0_tail),
        "alpha_tail": alpha_tail,
        "C_prod_hi": str(C_prod),
        "S64_tail_hi": str(S64_tail),
        "log2_C_prod_hi": str(log2_C_hi),
        "x_slack_lo": str(x_slack),
        "J0": J0,
        "S0_exact_hi": str(S0_hi),
        "exact_k_range": [2, 69],
        "dyadic_J_range": [7, J0 - 1],
        "total_boxes": total_boxes,
        "max_pr_over_eps": str(global_max_rat),
        "worst_box": global_worst,
    }
    out_path = Path(__file__).with_name("cert_robust_sf_c6.json")
    out_path.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print("\nCERTIFIED HALVING BOUNDS c=6:", json.dumps(res, indent=2))
    return res


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("usage: python3 -I -B certify_robust_sf_c6.py")
    certify_robust_sf_c6()
