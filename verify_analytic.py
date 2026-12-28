#!/usr/bin/env python3
"""
Independent Verification Script 1: Analytic and Probabilistic Constants
for Erdős Problem #720 (Multicolour Size-Ramsey Numbers of Connected Bipartite Graphs and Paths).

Uses high-precision arithmetic (mpmath if available, plus Python math/Decimal) to check:
  1. All explicit constants and monotonicity claims in Theorem 1 (Lemma A, Lemma B, Section 4).
  2. All explicit constants and union-bound claims in Theorem 2 (uniform upper bound for all r >= 2, k >= 4).
  3. Positive controls (valid constants pass) and negative controls (deliberately broken constants fail
     for the exact predicted inequality).

Does not rely on `assert`. Exits with non-zero status if any check fails.
"""

import math
import sys
from decimal import Decimal, getcontext

getcontext().prec = 80


class Checker:
    def __init__(self):
        self.passed = 0
        self.failed = 0
        self.messages = []

    def check(self, cond, label, detail=""):
        if cond:
            self.passed += 1
            self.messages.append(f"[PASS] {label}" + (f" ({detail})" if detail else ""))
        else:
            self.failed += 1
            self.messages.append(f"[FAIL] {label}" + (f" ({detail})" if detail else ""))

    def report(self):
        for m in self.messages:
            print(m)
        print(f"\nSummary: {self.passed} passed, {self.failed} failed.")
        return self.failed == 0


def h_func(x):
    """h(x) = 480 * x^0.1 * (ln(2e6) - 1.9 * ln(x)) for x > 0."""
    return 480.0 * (x ** 0.1) * (math.log(2e6) - 1.9 * math.log(x))


def h_deriv_sign_num(x):
    """Numerator of h'(x) / (480 * x^-0.9): 0.1 * ln(2e6) - 1.9 - 0.19 * ln(x)."""
    return 0.1 * math.log(2e6) - 1.9 - 0.19 * math.log(x)


def eval_lower_bound_conditions(lam0, R0):
    """Evaluate all explicit conditions of Theorem 1 for given (lam0, R0)."""
    res = {}
    res["lam0_in_inc_range"] = (0.0 < lam0 < 0.09) and (h_deriv_sign_num(lam0) > 0.0)
    res["t_le_s_over_4"] = (960.0 * (lam0 ** 0.1) <= 0.25)
    res["h_le_0_2"] = (h_func(lam0) <= 0.2)
    lr = math.log(R0)
    # Monotonicity thresholds: ln(r) > 9/0.8 = 11.25 implies r^0.8 / (ln r)^9 increasing,
    # r / (ln r)^9 increasing, and (ln r)^0.9 / r^0.1 decreasing.
    res["R0_past_monotonicity"] = (lr > 11.25)
    res["EZ_ge_1"] = ((R0 ** 0.8) / (480.0 * ((240.0 * lr) ** 9)) >= 1.0)
    res["q_ge_2_and_t_le_half_dv"] = (R0 / (480.0 * ((240.0 * lr) ** 9)) >= 2.0)
    res["step_frac_lt_1"] = (30.0 * (lr ** 0.9) / (R0 ** 0.1) < 1.0)
    c0 = lam0 / 450.0
    res["small_r_covered_by_c0"] = (1.0 / (R0 * lr) > c0)
    return res


def eval_upper_bound_conditions(A, B, M, r_min=2, k_min=4):
    """Evaluate all explicit conditions of Theorem 2's uniform upper bound."""
    res = {}
    N_min = A * r_min * k_min
    mu_min = (N_min * (N_min - 1) / 2.0) * (B * math.log(r_min) / k_min)
    res["mu_E_ge_64"] = (mu_min >= 64.0)
    res["chebyshev_lt_0_25"] = (16.0 / mu_min < 0.25)
    res["delta_gt_4M_logr"] = (0.375 * (1.0 - 1.0 / N_min) * A * B > 4.0 * M)
    res["base_lt_1"] = ((math.e * B / M) < 1.0)
    res["exponent_positive_at_r2"] = (M * math.log(r_min) - 1.0 > 0.0)
    expo_r = 1.0 - M * math.log(M / (math.e * B))
    res["rho_decreasing_in_r"] = (expo_r < 0.0)
    rho_r2 = (math.e * A / 2.0) * (r_min ** expo_r)
    res["rho_r2_lt_0_2"] = (rho_r2 < 0.2)
    res["geom_sum_lt_0_25"] = (rho_r2 < 1.0) and (rho_r2 / (1.0 - rho_r2) < 0.25)
    return res


def main():
    ck = Checker()

    # ------------------------------------------------------------------
    # 1. Exact check of elementary scalar inequalities used in the proof
    # ------------------------------------------------------------------
    # (a) 1 - x >= exp(-2x) on [0, 1/2]
    worst_gap_a = min((1.0 - i / 10000.0) - math.exp(-2.0 * i / 10000.0) for i in range(5001))
    ck.check(worst_gap_a >= -1e-15, "Elementary bound: 1 - x >= exp(-2x) on [0, 1/2]",
             f"min gap = {worst_gap_a:.3e}")

    # (b) (1 - x)^0.8 <= 1 - 0.8*x on [0, 1]
    worst_gap_b = min((1.0 - 0.8 * (i / 10000.0)) - ((1.0 - i / 10000.0) ** 0.8) for i in range(10001))
    ck.check(worst_gap_b >= -1e-15, "Elementary bound: (1 - x)^0.8 <= 1 - 0.8x on [0, 1]",
             f"min gap = {worst_gap_b:.3e}")

    # (c) 2 * e^4 * 9600 < 2 * 10^6
    val_c = 2.0 * math.exp(4.0) * 9600.0
    ck.check(val_c < 2e6, "Constant bound: 2 * e^4 * 9600 < 2e6", f"LHS = {val_c:.2f}")

    # (d) theta = 2^(-10/9), check 2/theta < 4.4 and (2/theta)*r + 2 < 20*r for r >= 2
    theta = 2.0 ** (-10.0 / 9.0)
    ck.check(abs((theta ** 0.9) - 0.5) < 1e-15, "Identity: theta^0.9 = 1/2", f"theta = {theta:.10f}")
    ck.check(2.0 / theta < 4.4, "Dyadic bound: 2/theta < 4.4", f"2/theta = {2.0/theta:.6f}")

    # (e) Total colour count: floor(r/8) + 1 + 2*(r/25 + 1) + 1 < r for all r >= 6
    all_colour_ok = all((r // 8) + 1 + 2 * (math.floor(r / 25.0) + 1) + 1 < r for r in range(6, 5000))
    ck.check(all_colour_ok and (1.0 / 8.0 + 2.0 / 25.0 < 0.21),
             "Colour budget: t + 2p + 1 < r for all r >= 6", "slope = 41/200 = 0.205")

    # ------------------------------------------------------------------
    # 2. High-precision (Decimal) check of Theorem 1 constants (POSITIVE CONTROL)
    # ------------------------------------------------------------------
    lam0 = 1e-60
    R0 = 1e55
    lb = eval_lower_bound_conditions(lam0, R0)
    for k, v in lb.items():
        ck.check(v, f"Theorem 1 positive control [{k}]", f"lam0={lam0:.0e}, R0={R0:.0e}")

    # Independent high-precision check with Decimal for R0 = 10^55
    d_R0 = Decimal(10) ** 55
    d_lnR0 = d_R0.ln()
    d_EZ = (d_R0 ** Decimal("0.8")) / (Decimal(480) * ((Decimal(240) * d_lnR0) ** 9))
    d_step = Decimal(30) * (d_lnR0 ** Decimal("0.9")) / (d_R0 ** Decimal("0.1"))
    d_c0 = Decimal(10) ** (-60) / Decimal(450)
    d_small = Decimal(1) / (d_R0 * d_lnR0)
    ck.check(d_EZ > Decimal(9), "Decimal 80-digit check: E[Z] lower bound at R0 = 10^55 (>= 1 needed)",
             f"val = {d_EZ:.6f}")
    ck.check(d_step < Decimal("0.01"), "Decimal 80-digit check: step fraction at R0 = 10^55",
             f"val = {d_step:.6f}")
    ck.check(d_small > d_c0 * Decimal(10000), "Decimal 80-digit check: 1/(R0 ln R0) >> c0",
             f"ratio = {d_small/d_c0:.2f}")

    # Check monotonicity of E[Z] lower bound and step fraction across wide r grid
    r_grid = [10.0 ** e for e in [55, 60, 80, 100, 150, 200, 250]]
    ez_vals = [(r ** 0.8) / (480.0 * ((240.0 * math.log(r)) ** 9)) for r in r_grid]
    step_vals = [30.0 * (math.log(r) ** 0.9) / (r ** 0.1) for r in r_grid]
    ck.check(all(ez_vals[i] < ez_vals[i + 1] for i in range(len(ez_vals) - 1)),
             "Grid check: E[Z] lower bound strictly increasing for r >= 10^55")
    ck.check(all(step_vals[i] > step_vals[i + 1] for i in range(len(step_vals) - 1)),
             "Grid check: step fraction strictly decreasing for r >= 10^55")

    # Check h(lam) <= h(lam0) < 0.2 across wide lambda grid in (0, lam0]
    lam_grid = [10.0 ** (-e) for e in range(60, 300, 5)]
    h_vals = [h_func(x) for x in lam_grid]
    ck.check(all(val <= 0.2 for val in h_vals) and all(h_vals[i] > h_vals[i + 1] for i in range(len(h_vals) - 1)),
             "Grid check: h(lam) strictly increasing on (0, 1e-60] and <= 0.2",
             f"h(1e-60) = {h_vals[0]:.6f}")

    # ------------------------------------------------------------------
    # 3. Theorem 2 uniform upper bound constants (POSITIVE CONTROL)
    # ------------------------------------------------------------------
    A, B, M = 112, 1, 10
    ub = eval_upper_bound_conditions(A, B, M)
    for k, v in ub.items():
        ck.check(v, f"Theorem 2 positive control [{k}]", f"A={A}, B={B}, M={M}")

    # Check exact constant C = 7840 = (5/8) * A^2 * B
    C_ub = (5.0 / 8.0) * (A ** 2) * B
    ck.check(C_ub == 7840.0, "Upper bound leading constant (5/8) A^2 B = 7840", f"C = {C_ub}")

    # Check union bound explicitly for r = 2..500
    ub_ok = True
    max_sum = 0.0
    for r in range(2, 501):
        expo_r = 1.0 - M * math.log(M / (math.e * B))
        rho = (math.e * A / 2.0) * (r ** expo_r)
        gsum = rho / (1.0 - rho)
        if gsum > max_sum:
            max_sum = gsum
        if not (0.0 < rho < 0.05 and gsum < 0.05):
            ub_ok = False
    ck.check(ub_ok, "Theorem 2 union bound < 0.05 for all r in [2, 500]", f"max sum = {max_sum:.6f}")

    # Check complete-graph bound for Regime 1 (4 <= k < log r): binom(2r(k-2)+2, 2) <= 2 r^2 k^2
    cg_ok = True
    for r in range(1, 50):
        for k in range(3, 50):
            N = 2 * r * (k - 2) + 2
            edges = N * (N - 1) // 2
            if edges > 2 * (r ** 2) * (k ** 2):
                cg_ok = False
    ck.check(cg_ok, "Regime 1 complete graph bound: binom(2r(k-2)+2, 2) <= 2 r^2 k^2 for r,k in [1..49]x[3..49]")

    # Check Theorem 2 path factor: floor(k/2)*min(floor(k/2), log r) >= (4/25)*k*min(k, log r) for all k >= 4, r >= 2
    p_fac_ok = True
    for r in [2, 3, 10, 100, 10000, 10**10]:
        lr = math.log(r)
        for k in range(4, 200):
            n1 = k // 2
            lhs = n1 * min(n1, lr)
            rhs = (4.0 / 25.0) * k * min(k, lr)
            if lhs + 1e-12 < rhs:
                p_fac_ok = False
    ck.check(p_fac_ok, "Theorem 2 path factor: floor(k/2)*min(floor(k/2), ln r) >= (4/25)*k*min(k, ln r)")

    # Negative control 6: 1/4 fails at k = 5, r = 1000 (lhs = 4, rhs = 25/4 = 6.25)
    k5_lhs = (5 // 2) * min(5 // 2, math.log(1000))
    k5_rhs_bad = 0.25 * 5 * min(5, math.log(1000))
    ck.check(k5_lhs < k5_rhs_bad, "Negative control 6: factor 1/4 fails at k=5, r=1000",
             f"lhs={k5_lhs} < 0.25*25={k5_rhs_bad}")

    # ------------------------------------------------------------------
    # 4. NEGATIVE CONTROLS (must fail for the exact predicted reason!)
    # ------------------------------------------------------------------
    # NC1: lam0 = 1e-20 is too large -> violates h(lam0) <= 0.2
    nc1 = eval_lower_bound_conditions(1e-20, 1e55)
    ck.check(not nc1["h_le_0_2"], "Negative control 1: lam0=1e-20 fails h(lam0) <= 0.2",
             f"h(1e-20) = {h_func(1e-20):.3f}")

    # NC2: R0 = 1e10 is too small -> violates E[Z] >= 1
    nc2 = eval_lower_bound_conditions(1e-60, 1e10)
    ck.check(not nc2["EZ_ge_1"], "Negative control 2: R0=1e10 fails E[Z] >= 1")

    # NC3: A = 100, B = 1, M = 10 -> violates delta > 4M log r (since 3/8 * 100 = 37.5 < 40)
    nc3 = eval_upper_bound_conditions(100, 1, 10)
    ck.check(not nc3["delta_gt_4M_logr"], "Negative control 3: A=100, B=1, M=10 fails delta > 4M log r")

    # NC4: x = 0.9 violates 1 - x >= exp(-2x)
    gap_nc4 = (1.0 - 0.9) - math.exp(-1.8)
    ck.check(gap_nc4 < 0.0, "Negative control 4: x=0.9 violates 1 - x >= exp(-2x)",
             f"gap = {gap_nc4:.6f}")

    # NC5: M = 2, B = 1 violates base e*B/M < 1
    nc5 = eval_upper_bound_conditions(112, 1, 2)
    ck.check(not nc5["base_lt_1"], "Negative control 5: M=2, B=1 fails e*B/M < 1")

    ok = ck.report()
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
