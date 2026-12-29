"""
Zero-float, 60-digit directed-rounding Decimal interval certificate for:

  Theorem (Explicit Constant c <= 6 for the Robust Sunflower Lemma & Spread Threshold):
    Let k >= 1 be an integer, gamma in (0, 1), and eps in (0, 1).
    Let F be a q-spread, k-bounded hypergraph on a finite ground set X, and let
    p >= min(1, 6 * q * log2(k / eps)). Then:
      Pr[exists S in F such that S subseteq X_p] > 1 - eps.

    Corollary (Explicit Robust Sunflower Lemma, sharpening Rao 2025 arXiv:2509.14790 Lemma 2):
      Every family F of at least (6 * log2(k / eps) / gamma)^k finite sets of size
      at most k contains a (gamma, eps)-robust sunflower (for ALL k >= 1, gamma in (0, 1),
      and ALL eps in (0, 1), without restricting to eps <= 1/2).
      Natural log equivalent: c_ln <= 8.6562 (6 / ln 2 <= 8.656170245).

Key observation (why c = 6 beats Park-Pham K = 7):
  For a q-spread (nonempty) family F, EVERY cover U of F satisfies
    |F| <= sum_{U in U} |F_U| <= |F| * sum_{U in U} q^{|U|}
  so cost(F, q) >= 1.000 (EXACTLY DOUBLE the not-q-small threshold 0.500!).
  Thus our total Markov budget along any legal halving path is 1.000 instead of 0.500.

Complete partition of (k, eps) for ALL integers k >= 1 and ALL reals eps in (0, 1):
  - Case 0 (k = 1, all eps in (0, 1)): singletons with |F| >= 1/q give
    Pr[fail] <= exp(-6 * log2(1/eps)) = eps^(6 / ln 2) < eps (6 / ln 2 >= 8.65617).
  - Case 1 (2 <= k <= 69, all eps in (0, 1)): FULL Halving-Tree exact legal-path
    survival-CDF / MGF DP over ALL legal transitions l_{i+1} <= floor(l_i / 2)
    (never assumes the greedy path k -> floor(k/2) -> ...!) (budget = 1.0).
  - Case 2 (J = ceil(log2 k) in [7, J0 - 1], all k in [70, 2^(J0-1)]):
    Halving-Tree exact legal-path survival-CDF / MGF DP over s in {0..64} (budget = 1.0).
  - Case 3 (J >= J0, all k > 2^(J0-1), all eps in (0, 1)):
    1-line halving-tree MGF tail (L_tail = 4.8, theta = 1.8, m0 = 0.24, m_hi = 0.02, budget = 1.0).

Zero external dependencies AND zero IEEE-754 floating-point arithmetic anywhere.
"""

from decimal import Decimal, getcontext, ROUND_FLOOR, ROUND_CEILING
import json
from pathlib import Path
import time

getcontext().prec = 60
D = Decimal

CF = getcontext().copy()
CF.rounding = ROUND_FLOOR
CC = getcontext().copy()
CC.rounding = ROUND_CEILING

LN2_LO = CF.ln(D(2))
LN2_HI = CC.ln(D(2))
BUDGET = D("1.0")


def log2_hi(x: Decimal) -> Decimal:
    return CC.divide(CC.ln(x), LN2_LO) if x >= 1 else CC.divide(CC.ln(x), LN2_HI)


def log2_lo(x: Decimal) -> Decimal:
    return CF.divide(CF.ln(x), LN2_HI) if x >= 1 else CF.divide(CF.ln(x), LN2_LO)


def E_exact_hi(l_cur: int, L_lo: Decimal) -> Decimal:
    s = D(0)
    comb = 1
    t_lo = l_cur // 2 + 1
    for t in range(1, l_cur + 1):
        comb = comb * (l_cur - t + 1) // t
        if t >= t_lo:
            s = CC.add(s, CC.divide(D(comb), CF.power(L_lo, t)))
    return s


def E_high_level_hi(j: int, L_lo: Decimal) -> Decimal:
    assert j >= 7 and L_lo > D(4)
    q_hi = CC.divide(D(4), L_lo)
    exp_t = (1 << (j - 2)) + 1
    num = CC.multiply(D("0.5"), CC.power(q_hi, exp_t))
    den = CF.subtract(D(1), q_hi)
    return CC.divide(num, den)


def mgf_factor_hi(rho_hi: Decimal, theta: Decimal) -> Decimal:
    den = CF.subtract(D(1), CC.multiply(theta, rho_hi))
    assert den > 0, f"theta*rho_hi >= 1: theta={theta}, rho={rho_hi}"
    return CC.divide(CF.subtract(D(1), rho_hi), den)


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
    if alpha_str == "0.50":
        ws_hi = [D(0), D(0)] + [CC.sqrt(Es[l]) for l in range(2, 65)]
        ws_lo = [D(0), D(0)] + [CF.sqrt(Es[l]) for l in range(2, 65)]
    else:
        ap = D(alpha_str)
        ws_hi = [D(0), D(0)] + [CC.exp(CC.multiply(ap, CC.ln(Es[l]))) for l in range(2, 65)]
        ws_lo = [D(0), D(0)] + [CF.exp(CF.multiply(ap, CF.ln(Es[l]))) for l in range(2, 65)]

    dp_s = [D(0)] * 65
    for l in range(2, 65):
        best = D(0)
        for nxt in range(0, l // 2 + 1):
            v = CC.add(dp_s[nxt], ws_hi[l])
            if v > best:
                best = v
        dp_s[l] = best
    S64_hi = max(dp_s)

    r0_hi = CC.exp(-CF.multiply(L_lo, m0))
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
    assert CC.multiply(D(2), CC.power(q4, 64)) <= D("0.5"), f"tail ratio > 0.5 at L={L_lo}"
    assert CC.multiply(theta, rho8) <= D("0.05"), f"theta*rho8 > 0.05 at L={L_lo}"
    tail_factor = CC.multiply(f7, CC.exp(CC.multiply(CC.multiply(D(2), theta), rho8)))
    return CC.multiply(C_low, tail_factor), S64_hi


def exact_geom_sum_tail_hi(rhos_hi: list[Decimal], I: int) -> Decimal:
    m = len(rhos_hi)
    if I < m:
        return D(1)
    dp = [D(0)] * (I + 1)
    dp[0] = D(1)
    for r in rhos_hi:
        p_lo = CF.subtract(D(1), r)
        if p_lo <= 0:
            return D(1)
        new = [D(0)] * (I + 1)
        for t in range(1, I + 1):
            new[t] = CF.add(CF.multiply(r, new[t - 1]), CF.multiply(p_lo, dp[t - 1]))
        dp = new
    tot_lo = D(0)
    for v in dp:
        tot_lo = CF.add(tot_lo, v)
    return CC.subtract(D(1), tot_lo)


def make_finite_rhos_from_Es(Es: list[Decimal], L_lo: Decimal, alpha_pow: str = "0.50") -> list[Decimal] | None:
    best_rhos = None
    best_sum = D("999999")
    if alpha_pow == "0.50":
        ws_lo = [CF.sqrt(e) for e in Es]
        ws_hi = [CC.sqrt(e) for e in Es]
    else:
        ap = D(alpha_pow)
        ws_lo = [CF.exp(CF.multiply(ap, CF.ln(e))) if e > 0 else D(0) for e in Es]
        ws_hi = [CC.exp(CC.multiply(ap, CC.ln(e))) if e > 0 else D(0) for e in Es]
    sw_hi = D(0)
    for w in ws_hi:
        sw_hi = CC.add(sw_hi, w)
    for m0_str in ["0.16", "0.20", "0.24", "0.28", "0.32", "0.36", "0.40", "0.48", "0.56", "0.64"]:
        m0 = D(m0_str)
        rem = CF.subtract(BUDGET, m0)
        if sw_hi <= 0:
            rr = [CC.exp(-CF.multiply(L_lo, m0))] + [D(0)] * len(Es)
        else:
            Ms_lo = [CF.divide(CF.multiply(rem, w), sw_hi) for w in ws_lo]
            rr = [CC.exp(-CF.multiply(L_lo, m0))] + [
                CC.divide(Es[k], Ms_lo[k]) if Ms_lo[k] > 0 else D(0) for k in range(len(Es))
            ]
        if max(rr) >= D("0.98"):
            continue
        es = sum(CC.divide(D(1), CF.subtract(D(1), r)) for r in rr)
        if es < best_sum:
            best_sum = es
            best_rhos = rr
    return best_rhos


def certify_robust_sf_c6() -> dict:
    t0 = time.monotonic()
    K = D("6")
    L_tail = D("4.8")
    theta = D("1.8")
    m0_tail = D("0.24")
    alpha_tail = "0.65"

    # Case 0 (k = 1): 6 / ln(2) > 8
    exp0 = CF.divide(D("6"), LN2_HI)
    assert exp0 > D(8)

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
    J0 = int(CC.to_integral_value(S0_hi))
    print(f"ROBUST-SF c=6 TAIL (4.8, 1.8, m0=0.24, a=0.65): C_prod={str(C_prod)[:10]}, log2(C)={str(log2_C_hi)[:8]}, S64={str(S64_tail)[:8]}, x_slack={str(x_slack)[:8]}, J0={J0} (exact {str(S0_hi)[:8]})")

    tree_mgf_table = []
    for L_try_str in ["4.8", "5.0", "5.2", "5.5"]:
        L_try = D(L_try_str)
        for th_str, m0_str, a_str in [("1.8", "0.24", "0.65"), ("1.7", "0.24", "0.65"), ("1.9", "0.24", "0.65")]:
            th = D(th_str)
            m0 = D(m0_str)
            try:
                Cp, _ = halving_tree_C_prod_hi(L_try, th, m0, D("0.02"), a_str)
                tree_mgf_table.append((L_try, th, Cp))
            except AssertionError:
                continue

    def mgf_x_tail(log2_l_min_lo: Decimal, num_levels: int) -> Decimal:
        r1 = CC.subtract(CC.add(D(num_levels + 1), CC.divide(log2_C_hi, log2_theta_lo)), CF.multiply(x_coeff_lo, log2_l_min_lo))
        return D(0) if r1 <= 0 else CC.divide(r1, x_slack)

    def try_tree_mgf_on_box(B_lo: Decimal, eps_lo: Decimal, num_levels: int) -> Decimal:
        best = D("999")
        for L_try, th, Cp in tree_mgf_table:
            I = int(CF.to_integral_value(CF.divide(B_lo, L_try)))
            if I <= num_levels + 1:
                continue
            exp_m = I - num_levels - 1
            pr_hi = CC.divide(Cp, CF.power(th, exp_m))
            rat = CC.divide(pr_hi, eps_lo)
            if rat < best:
                best = rat
        return best

    def cert_exact_k_tree(label: str, k_val: int, log2_l_min_lo: Decimal, num_levels: int) -> tuple[bool, Decimal, tuple]:
        """
        Certifies k = k_val over ALL legal halving paths l_0 = k_val, l_{i+1} <= floor(l_i / 2)
        using the FULL Halving-Tree DP (both survival-CDF and MGF). Zero greedy assumption!
        """
        x_tail = mgf_x_tail(log2_l_min_lo, num_levels)
        stack = [(D(0), x_tail)]
        local_boxes = 0
        local_max_rat = D(0)
        local_worst = None
        while stack:
            a, b = stack.pop()
            B_lo = CF.multiply(K, CF.add(log2_l_min_lo, a))
            eps_lo = CF.exp(-CC.multiply(b, LN2_HI))
            passed = False
            best_rat = D("999")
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
                        Es_all = [D(0), D(0)] + [E_exact_hi(lc, L_try) for lc in range(2, k_val + 1)]
                        ws_hi = [D(0), D(0)] + [CC.sqrt(Es_all[lc]) for lc in range(2, k_val + 1)]
                        ws_lo = [D(0), D(0)] + [CF.sqrt(Es_all[lc]) for lc in range(2, k_val + 1)]
                        dp_s = [D(0)] * (k_val + 1)
                        for lc in range(2, k_val + 1):
                            dp_s[lc] = max(CC.add(dp_s[nxt], ws_hi[lc]) for nxt in range(0, lc // 2 + 1))
                        Sk_hi = max(dp_s)
                        for m0_str in ["0.20", "0.24", "0.28", "0.32"]:
                            m0 = D(m0_str)
                            rem = CF.subtract(BUDGET, m0)
                            r0_hi = CC.exp(-CF.multiply(L_try, m0))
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
                            pr_hi = CC.divide(dp_f[k_val], CF.power(th, I_try - num_levels))
                            rat = CC.divide(pr_hi, eps_lo)
                            if rat < best_rat:
                                best_rat = rat
                            if pr_hi < eps_lo:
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
                    Es_all = [D(0), D(0)] + [E_exact_hi(lc, L_lo) for lc in range(2, k_val + 1)]
                    for ap in ("0.50", "0.58"):
                        if ap == "0.50":
                            ws_hi = [D(0), D(0)] + [CC.sqrt(Es_all[lc]) for lc in range(2, k_val + 1)]
                            ws_lo = [D(0), D(0)] + [CF.sqrt(Es_all[lc]) for lc in range(2, k_val + 1)]
                        else:
                            ap_d = D(ap)
                            ws_hi = [D(0), D(0)] + [CC.exp(CC.multiply(ap_d, CC.ln(Es_all[lc]))) for lc in range(2, k_val + 1)]
                            ws_lo = [D(0), D(0)] + [CF.exp(CF.multiply(ap_d, CF.ln(Es_all[lc]))) for lc in range(2, k_val + 1)]
                        dp_s = [D(0)] * (k_val + 1)
                        for lc in range(2, k_val + 1):
                            dp_s[lc] = max(CC.add(dp_s[nxt], ws_hi[lc]) for nxt in range(0, lc // 2 + 1))
                        Sk_hi = max(dp_s)
                        for m0_str in ["0.16", "0.20", "0.24", "0.28", "0.32", "0.36", "0.40", "0.48", "0.56", "0.64"]:
                            m0 = D(m0_str)
                            rem = CF.subtract(BUDGET, m0)
                            r0_hi = CC.exp(-CF.multiply(L_lo, m0))
                            if r0_hi >= D("0.98"):
                                continue
                            p0_lo = CF.subtract(D(1), r0_hi)
                            # cdf0[t] = Pr[Geom(1-r0) <= t] rounded DOWN
                            cdf0 = [D(0)] * (I + 1)
                            for t in range(1, I + 1):
                                cdf0[t] = CF.add(CF.multiply(r0_hi, cdf0[t - 1]), p0_lo)
                            cdfs = [None] * (k_val + 1)
                            cdfs[0] = cdf0
                            cdfs[1] = cdf0
                            skip = False
                            for lc in range(2, k_val + 1):
                                M_lo = CF.divide(CF.multiply(rem, ws_lo[lc]), Sk_hi)
                                r = CC.divide(Es_all[lc], M_lo)
                                p_lo = CF.subtract(D(1), r)
                                if p_lo <= 0:
                                    skip = True
                                    break
                                min_prev = [D(0)] * (I + 1)
                                for t in range(I + 1):
                                    mv = cdfs[0][t]
                                    for nxt in range(1, lc // 2 + 1):
                                        if cdfs[nxt][t] < mv:
                                            mv = cdfs[nxt][t]
                                    min_prev[t] = mv
                                cur = [D(0)] * (I + 1)
                                for t in range(1, I + 1):
                                    cur[t] = CF.add(CF.multiply(r, cur[t - 1]), CF.multiply(p_lo, min_prev[t - 1]))
                                cdfs[lc] = cur
                            if skip:
                                continue
                            pr_hi = CC.subtract(D(1), cdfs[k_val][I])
                            rat = CC.divide(pr_hi, eps_lo)
                            if rat < best_rat:
                                best_rat = rat
                            if pr_hi < eps_lo:
                                passed = True
                                break
                        if passed:
                            break
                    if passed:
                        break
            if passed:
                local_boxes += 1
                if best_rat > local_max_rat:
                    local_max_rat = best_rat
                    local_worst = (label, str(a)[:8], str(b)[:8], str(best_rat)[:10])
            else:
                if b - a < D("0.0002"):
                    print(f"FAIL {label}: [{str(a)[:8]}, {str(b)[:8]}] best_rat={str(best_rat)[:10]}")
                    return False, best_rat, (label, str(a)[:8], str(b)[:8], str(best_rat)[:10])
                mid = (a + b) / D(2)
                stack.append((mid, b))
                stack.append((a, mid))
        return True, local_max_rat, (local_boxes, local_worst)

    def cert_dyadic_J(label: str, J: int, l_min: int, num_levels: int) -> tuple[bool, Decimal, tuple]:
        log2_l_min_lo = log2_lo(D(l_min))
        x_tail = mgf_x_tail(log2_l_min_lo, num_levels)
        stack = [(D(0), x_tail)]
        local_boxes = 0
        local_max_rat = D(0)
        local_worst = None

        while stack:
            a, b = stack.pop()
            B_lo = CF.multiply(K, CF.add(log2_l_min_lo, a))
            eps_lo = CF.exp(-CC.multiply(b, LN2_HI))
            rat = try_tree_mgf_on_box(B_lo, eps_lo, num_levels)
            if rat < D(1):
                local_boxes += 1
                if rat > local_max_rat:
                    local_max_rat = rat
                    local_worst = (label, str(a)[:8], str(b)[:8], str(rat)[:10])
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
                Es_hi = [
                    (max(E_exact_hi(l, L_lo) for l in range(65, 129)) if j == 7 else
                     (max(E_exact_hi(l, L_lo) for l in range(129, 257)) if j == 8 else E_high_level_hi(j, L_lo)))
                    for j in range(7, J + 1)
                ]
                m_hi = D("0.004")
                for mh_cand in (D("0.001"), D("0.002"), D("0.004"), D("0.015"), D("0.04")):
                    rhos_try = [CC.divide(Es_hi[idx], CF.divide(mh_cand, D(2 ** (idx + 1)))) for idx in range(len(Es_hi))]
                    if max(rhos_try) < D("0.15"):
                        m_hi = mh_cand
                        rhos_hi = rhos_try
                        break
                else:
                    continue
                Es_low = [D(0), D(0)] + [E_exact_hi(lc, L_lo) for lc in range(2, 65)]
                for ap in ("0.50", "0.58"):
                    if ap == "0.50":
                        ws_hi = [D(0), D(0)] + [CC.sqrt(Es_low[lc]) for lc in range(2, 65)]
                        ws_lo = [D(0), D(0)] + [CF.sqrt(Es_low[lc]) for lc in range(2, 65)]
                    else:
                        ap_d = D(ap)
                        ws_hi = [D(0), D(0)] + [CC.exp(CC.multiply(ap_d, CC.ln(Es_low[lc]))) for lc in range(2, 65)]
                        ws_lo = [D(0), D(0)] + [CF.exp(CF.multiply(ap_d, CF.ln(Es_low[lc]))) for lc in range(2, 65)]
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
                        if rem <= 0:
                            continue
                        r0_hi = CC.exp(-CF.multiply(L_lo, m0))
                        if r0_hi >= D("0.98"):
                            continue
                        base_pmf = [D(0)] * (I + 1)
                        base_pmf[0] = D(1)
                        skip = False
                        for r in [r0_hi] + rhos_hi:
                            p_lo = CF.subtract(D(1), r)
                            if p_lo <= 0:
                                skip = True
                                break
                            new_pmf = [D(0)] * (I + 1)
                            for t in range(1, I + 1):
                                new_pmf[t] = CF.add(CF.multiply(r, new_pmf[t - 1]), CF.multiply(p_lo, base_pmf[t - 1]))
                            base_pmf = new_pmf
                        if skip:
                            continue
                        cdf0 = [D(0)] * (I + 1)
                        acc = D(0)
                        for t in range(I + 1):
                            acc = CF.add(acc, base_pmf[t])
                            cdf0[t] = acc
                        cdfs = [None] * 65
                        cdfs[0] = cdf0
                        cdfs[1] = cdf0
                        for lc in range(2, 65):
                            M_lo = CF.divide(CF.multiply(rem, ws_lo[lc]), S64_hi)
                            r = CC.divide(Es_low[lc], M_lo)
                            p_lo = CF.subtract(D(1), r)
                            if p_lo <= 0:
                                skip = True
                                break
                            min_prev = [D(0)] * (I + 1)
                            for t in range(I + 1):
                                mv = cdfs[0][t]
                                for nxt in range(1, lc // 2 + 1):
                                    if cdfs[nxt][t] < mv:
                                        mv = cdfs[nxt][t]
                                min_prev[t] = mv
                            cur = [D(0)] * (I + 1)
                            for t in range(1, I + 1):
                                cur[t] = CF.add(CF.multiply(r, cur[t - 1]), CF.multiply(p_lo, min_prev[t - 1]))
                            cdfs[lc] = cur
                        if skip:
                            continue
                        worst_surv_lo = min(cdfs[s][I] for s in range(65))
                        pr_hi = CC.subtract(D(1), worst_surv_lo)
                        rat_try = CC.divide(pr_hi, eps_lo)
                        if rat_try < best_rat:
                            best_rat = rat_try
                        if pr_hi < eps_lo:
                            passed = True
                            break
                    if passed:
                        break
                if passed:
                    break
            if passed:
                local_boxes += 1
                if best_rat > local_max_rat:
                    local_max_rat = best_rat
                    local_worst = (label, str(a)[:8], str(b)[:8], str(best_rat)[:10])
            else:
                if b - a < D("0.0002"):
                    print(f"FAIL {label}: [{str(a)[:8]}, {str(b)[:8]}] best_rat={str(best_rat)[:10]}")
                    return False, best_rat, (label, str(a)[:8], str(b)[:8], str(best_rat)[:10])
                mid = (a + b) / D(2)
                stack.append((mid, b))
                stack.append((a, mid))
        return True, local_max_rat, (local_boxes, local_worst)

    total_boxes = 0
    global_max_rat = D(0)
    global_worst = None

    # Case 1: FULL Halving-Tree DP for exact k = 2..69 (ALL legal paths!)
    for l in range(2, 70):
        nlev = l.bit_length()
        ok, mr, info = cert_exact_k_tree(f"k={l}", l, log2_lo(D(l)), nlev)
        if not ok:
            return {"ok": False, "failed_at": info, "elapsed_s": round(time.monotonic() - t0, 2)}
        total_boxes += info[0]
        if mr > global_max_rat:
            global_max_rat = mr
            global_worst = info[1]
        if l in (2, 16, 32, 64):
            print(f"  full-tree k={l}: OK (cum boxes={total_boxes}, max_rat={str(global_max_rat)[:10]})")

    # Case 2: J = 7..J0-1 (exact level splits at J=7 and J=8)
    j_cases = [
        ("J=7a", 7, 70, 7),
        ("J=7b", 7, 128, 8),
        ("J=8a", 8, 129, 8),
        ("J=8b", 8, 256, 9),
    ] + [(f"J={J}", J, (1 << (J - 1)) + 1, J + 1) for J in range(9, J0)]
    for label, J, l_min, nlev in j_cases:
        ok, mr, info = cert_dyadic_J(label, J, l_min, nlev)
        if not ok:
            return {"ok": False, "failed_at": info, "elapsed_s": round(time.monotonic() - t0, 2)}
        total_boxes += info[0]
        if mr > global_max_rat:
            global_max_rat = mr
            global_worst = info[1]
        if J in (7, 8, 10, 12, 16, 20, 24, J0 - 1):
            print(f"  {label} (k >= {l_min}, nlev={nlev}): OK ({info[0]} boxes, max_rat={str(mr)[:10]})")

    elapsed = round(time.monotonic() - t0, 2)
    res = {
        "ok": True,
        "theorem": "robust_sunflower_lemma_and_q_spread_threshold",
        "c": 6,
        "c_ln_upper": "8.6562",
        "budget": "1.0",
        "float_free": True,
        "precision_digits": 60,
        "method": "halving_tree_legal_path_dp_plus_exact_geom_sum_cdf",
        "L_tail": str(L_tail),
        "theta_tail": str(theta),
        "m0_tail": str(m0_tail),
        "alpha_tail": alpha_tail,
        "C_prod_hi": str(C_prod)[:12],
        "S64_tail_hi": str(S64_tail)[:12],
        "log2_C_prod_hi": str(log2_C_hi)[:10],
        "x_slack_lo": str(x_slack)[:10],
        "J0": J0,
        "S0_exact_hi": str(S0_hi)[:10],
        "exact_k_range": [2, 69],
        "dyadic_J_range": [7, J0 - 1],
        "total_boxes": total_boxes,
        "max_pr_over_eps": str(global_max_rat)[:10],
        "worst_box": global_worst,
        "elapsed_s": elapsed,
    }
    out_path = Path(__file__).with_name("cert_robust_sf_c6.json")
    out_path.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print("\nCERTIFIED ROBUST-SF c=6:", json.dumps(res, indent=2))
    return res


if __name__ == "__main__":
    certify_robust_sf_c6()
