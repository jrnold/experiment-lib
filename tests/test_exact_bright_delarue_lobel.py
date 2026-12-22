# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "numpy", "scipy", "mpmath"]
# ///
"""Mirror of `ExperimentLib/Papers/BrightDelarueLobel/`.

Bright, Delarue & Lobel, "Reducing Marketplace Interference Bias Via Shadow Prices"
(arXiv:2205.02274v4). The Theorem 5 instance (finding 1) is checked in exact rational arithmetic
(`fractions.Fraction`): optimality, uniqueness, and nondegeneracy of the fluid primal and dual, and
the two limit variances. One seeded simulation checks that the variances at a large density are
close to those limits. The other findings are checked exactly where the formulas are rational, and
with mpmath where a Poisson mean is involved.

Lean names: `VarianceInstance.isOptimal_iff`, `isOptimalDual_iff`, `deltaVar_rct_lt_deltaVar_sp`
(`Variance.lean`); `exists_bias_sp_gt_bias_rct`, `witness_bias_sp_of_cond` (`Witness.lean`);
`rct_eq_delta_of_cond_of_nonpos`, `bias_spPlus_le_bias_rct` (`ShadowPrices.lean`).
"""

from __future__ import annotations

from fractions import Fraction as F

import mpmath as mp
import numpy as np
import pytest
from scipy.optimize import linprog

# ---------------------------------------------------------------------------------------------
# Theorem 5: the instance of `Variance.lean`
# ---------------------------------------------------------------------------------------------

RHO = F(1, 2)
V = [[F(1, 2), F(0), F(0)], [F(1, 50), F(51, 50), F(0)], [F(0), F(51, 50), F(1, 100)]]
LAM = [F(1, 2), F(1, 100), F(177, 20200)]
BETA = [F(1), F(0), F(1, 404)]
PI = [F(201, 200), F(1, 100), F(1)]
D = [lam + RHO * b for lam, b in zip(LAM, BETA, strict=True)]
T = [RHO * (lam + b) for lam, b in zip(LAM, BETA, strict=True)]
C = [(1 - RHO) * lam for lam in LAM]
A = [F(49, 100), F(1, 100), F(1, 100)]
B = [F(1, 100), F(101, 100), F(0)]
BASIS = [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)]


def flow(d, s):
    """The matching of `VarianceInstance.flow`."""
    x2a = s[0] - d[0]
    x2b = d[1] - x2a
    x3b = s[1] - x2b
    x3c = d[2] - x3b
    return [[d[0], 0, 0], [x2a, x2b, 0], [0, x3b, x3c]]


def type_values(d, s):
    x = flow(d, s)
    return [sum(V[i][j] * x[i][j] for j in range(3)) for i in range(3)]


def rank(rows):
    m = [[F(x) for x in r] for r in rows]
    rk = 0
    for col in range(len(m[0])):
        piv = next((r for r in range(rk, len(m)) if m[r][col] != 0), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        for r in range(len(m)):
            if r != rk and m[r][col] != 0:
                f = m[r][col] / m[rk][col]
                m[r] = [x - f * y for x, y in zip(m[r], m[rk], strict=True)]
        rk += 1
    return rk


def test_thm5_instance_is_an_experiment():
    assert D == [F(1), F(1, 100), F(1, 100)]
    assert all(lam > 0 for lam in LAM) and all(b >= 0 for b in BETA)  # Assumption 3
    assert all(t > 0 for t in T) and all(c > 0 for c in C)


def test_thm5_fluid_primal_dual_optimal_unique_nondegenerate():
    x = flow(D, PI)
    # primal and dual feasible, equal values: both optimal
    assert all(x[i][j] >= 0 for i in range(3) for j in range(3))
    rows = [sum(x[i]) for i in range(3)]
    cols = [sum(x[i][j] for i in range(3)) for j in range(3)]
    assert rows == D and cols[0] == PI[0] and cols[1] == PI[1] and cols[2] < PI[2]
    assert all(a >= 0 for a in A) and all(b >= 0 for b in B)
    rc = {(i, j): A[i] + B[j] - V[i][j] for i in range(3) for j in range(3)}
    assert all(r >= 0 for r in rc.values())
    primal = sum(type_values(D, PI))
    dual = sum(a * d for a, d in zip(A, D, strict=True))
    dual += sum(b * s for b, s in zip(B, PI, strict=True))
    assert primal == dual
    # strict complementarity on both sides
    assert all((x[i][j] > 0) == (rc[i, j] == 0) for i in range(3) for j in range(3))
    assert all((b > 0) == (col == s) for b, col, s in zip(B, cols, PI, strict=True))
    assert all(a > 0 for a in A)
    # the 5 positive flows and the slack of supply C form a basis of the 6 constraints, so the
    # primal is nondegenerate (dual unique) and, with positive reduced costs, unique
    columns = [[int(r == i) for r in range(3)] + [int(r == j) for r in range(3)] for i, j in BASIS]
    columns.append([0, 0, 0, 0, 0, 1])
    assert rank(columns) == 6
    assert all(rc[i, j] > 0 for i in range(3) for j in range(3) if (i, j) not in BASIS)
    assert min(x[i][j] for i, j in BASIS) == F(1, 200)


def jacobian():
    """Exact derivatives of the type values in (d1, d2, d3, sA, sB, sC); they are affine."""
    base = type_values(D, PI)
    jac = []
    for m in range(6):
        d, s = list(D), list(PI)
        (d if m < 3 else s)[m % 3] += 1
        jac.append([x - y for x, y in zip(type_values(d, s), base, strict=True)])
    return base, jac


def limit_variances():
    """Delta-method variances as sums over the 9 independent Poisson counts (T, C, S)."""
    val, jac = jacobian()
    w = [t / RHO - c / (1 - RHO) for t, c in zip(T, C, strict=True)]
    assert w == BETA
    rct = sp = F(0)
    for i in range(3):
        common = sum(jac[i][k] / D[k] * w[k] for k in range(3)) - val[i] / D[i] ** 2 * w[i]
        rct += T[i] * (common + val[i] / D[i] / RHO) ** 2
        rct += C[i] * (common - val[i] / D[i] / (1 - RHO)) ** 2
        sp += T[i] * (A[i] / RHO) ** 2 + C[i] * (A[i] / (1 - RHO)) ** 2
        rct += PI[i] * sum(jac[3 + i][k] / D[k] * w[k] for k in range(3)) ** 2
    return rct, sp


def tie_break_term():
    """Limit of tau E Var(RCT | D, S) when treated units are spread at random within a type."""
    x, val = flow(D, PI), type_values(D, PI)
    out = F(0)
    for i in range(3):
        mean = val[i] / D[i]
        spread = sum(x[i][j] * (V[i][j] - mean) ** 2 for j in range(3))
        out += (1 / RHO + 1 / (1 - RHO)) ** 2 * (T[i] / D[i]) * (C[i] / D[i]) * spread
    return out


def test_thm5_limit_variances():
    rct, sp = limit_variances()
    assert sp == F(120051, 125000)
    assert rct == F(14508853, 16160000)
    assert rct < sp
    with_ties = rct + tie_break_term()
    assert F(917, 1000) < with_ties < F(918, 1000) < sp


def test_thm5_printed_intermediate_formula_fails():
    """The proof's `sum vbar_i^2 zeta_i` is not the RCT variance; its SP analogue is right."""
    zeta = [t / RHO**2 + c / (1 - RHO) ** 2 for t, c in zip(T, C, strict=True)]
    vbar = [v / d for v, d in zip(type_values(D, PI), D, strict=True)]
    rct, sp = limit_variances()
    assert all(a <= v for a, v in zip(A, vbar, strict=True))  # the step a_i <= vbar_i holds
    assert sum(a * a * z for a, z in zip(A, zeta, strict=True)) == sp
    printed = sum(v * v * z for v, z in zip(vbar, zeta, strict=True))
    assert printed == F(1021425, 1000000) != rct


def test_thm5_closed_form():
    """sum vbar_i^2 q_i d_i + sum d_i G_i^2 + sum s_j H_j^2, as written in the note."""
    val, jac = jacobian()
    r = [b / d for b, d in zip(BETA, D, strict=True)]
    q = [(1 / RHO - x) * (x + 1 / (1 - RHO)) for x in r]
    g = [sum(r[k] * jac[m][k] for k in range(3)) for m in range(6)]
    rct = sum((val[i] / D[i]) ** 2 * q[i] * D[i] for i in range(3))
    rct += sum(D[i] * g[i] ** 2 + PI[i] * g[3 + i] ** 2 for i in range(3))
    sp = sum(A[i] ** 2 * D[i] * (q[i] + r[i] ** 2) for i in range(3))
    assert (rct, sp) == limit_variances()


def test_thm5_simulation():
    """Seeded simulation of the finite-density estimators (evidence for the limit, not a proof)."""
    rng = np.random.default_rng(20261221)
    tau, n = 4 * 10**8, 200_000
    t = np.stack([rng.poisson(float(x) * tau, n) for x in T])
    c = np.stack([rng.poisson(float(x) * tau, n) for x in C])
    s = np.stack([rng.poisson(float(x) * tau, n) for x in PI])
    d = t + c
    x = flow(d, s)
    assert min(x[i][j].min() for i, j in BASIS) > 0 and (s[2] - x[2][2]).min() > 0
    w = 2.0 * (t - c)
    vals = [sum(float(V[i][j]) * x[i][j] for j in range(3)) for i in range(3)]
    mean_rct = sum(vals[i] / d[i] * w[i] for i in range(3)) / tau
    sp = sum(float(A[i]) * w[i] for i in range(3)) / tau
    # raw estimator, treated units spread at random over the two supply types used
    treated = [float(V[0][0]) * t[0]]
    for i, (j, k) in ((1, (0, 1)), (2, (1, 2))):
        tj = rng.hypergeometric(t[i], c[i], x[i][j])
        treated.append(float(V[i][j]) * tj + float(V[i][k]) * (t[i] - tj))
    raw = 2.0 * (2 * sum(treated) - sum(vals)) / tau
    rct_lim, sp_lim = (float(v) for v in limit_variances())
    raw_lim = rct_lim + float(tie_break_term())
    tol = 5 * (2 / n) ** 0.5  # five standard errors of a sample variance, relative
    assert abs(tau * sp.var() / sp_lim - 1) < tol
    assert abs(tau * mean_rct.var() / rct_lim - 1) < tol
    assert abs(tau * raw.var() / raw_lim - 1) < tol
    assert sp.var() > raw.var() > mean_rct.var()


def test_thm5_holds_for_proportional_effects():
    """With beta = r d the order is the printed one: checked on the same market."""
    val, jac = jacobian()
    for r in (F(-1, 2), F(0), F(1, 2), F(1)):
        q = (1 / RHO - r) * (r + 1 / (1 - RHO))
        g = [r * sum(jac[m]) for m in range(6)]
        rct = sum(val[i] ** 2 / D[i] * q for i in range(3))
        rct += sum(D[i] * g[i] ** 2 + PI[i] * g[3 + i] ** 2 for i in range(3))
        assert sum(A[i] ** 2 * D[i] * (q + r * r) for i in range(3)) <= rct


# ---------------------------------------------------------------------------------------------
# One type, one supply node, value 1: Phi(d) = min(d, kappa)
# ---------------------------------------------------------------------------------------------


def one_type(kappa, lam, beta, rho):
    """Delta, RCT, SP at a nondegenerate experiment state, and the duals a0, a1."""
    d = lam + rho * beta
    assert d > 0 and d != kappa

    def price(x):
        return F(1) if x < kappa else F(0)

    delta = min(lam + beta, kappa) - min(lam, kappa)
    rct = min(d, kappa) / d * beta
    return delta, rct, price(d) * beta, price(lam) * beta, price(lam + beta) * beta


@pytest.mark.parametrize("k", [k for k in range(1, 100) if k != 50])
def test_prop7_every_asymmetric_share(k):
    rho = F(k, 100)
    lam, beta = (F(0), F(1)) if rho > F(1, 2) else (F(1), F(-1))
    delta, rct, sp, _, _ = one_type(F(1, 2), lam, beta, rho)
    assert abs(sp - delta) == F(1, 2) > abs(rct - delta)
    worst = (1 - rho) / rho if rho > F(1, 2) else rho / (1 - rho)
    assert abs(rct - delta) == worst / 2


def grid():
    for kappa in (F(1, 3), F(3, 4), F(5, 4)):
        for lam in (F(1, 5), F(1, 2), F(1), F(2)):
            for beta in (F(-2), F(-1), F(-1, 2), F(1, 2), F(1)):
                for rho in (F(1, 10), F(2, 5), F(1, 2), F(7, 10), F(9, 10)):
                    if lam + beta >= 0 and kappa not in (lam, lam + beta, lam + rho * beta):
                        yield rho, beta, one_type(kappa, lam, beta, rho)


def test_theorems_4_9_10_on_a_grid():
    held = 0
    for rho, beta, (delta, rct, sp, a0, a1) in grid():
        b_rct, b_sp = abs(rct - delta), abs(sp - delta)
        assert abs(rct) >= abs(delta)
        if (beta > 0 and rho <= F(1, 2)) or (beta < 0 and rho >= F(1, 2)):
            assert b_sp <= b_rct
        weight = 2 * rho if beta < 0 else 2 * (1 - rho)
        assert abs((1 - weight) * rct + weight * sp - delta) <= b_rct  # SP+ and its mirror
        assert b_sp <= a0 - a1
        if rct - a0 >= a0 - a1:  # condition (19)
            held += 1
            assert b_sp <= b_rct
            if beta < 0:
                assert rct == delta and a0 == a1
        if a1 - rct >= a0 - a1:  # its mirror
            assert b_sp <= b_rct
    assert held > 0


def test_theorem_10_conditions_satisfiable():
    delta, rct, sp, a0, a1 = one_type(F(1, 2), F(1), F(1), F(1, 2))
    assert rct - a0 >= a0 - a1 == 0 and sp == delta and rct - delta == F(1, 3)
    delta, rct, sp, a0, a1 = one_type(F(1, 2), F(2), F(-1), F(1, 2))
    assert a1 - rct >= a0 - a1 and delta - rct == F(1, 3)


def test_theorem_11b_not_nonzero():
    """lambda/pi -> infinity: RCT - Delta is 0 if beta = 0, and -> 0 if pi -> 0 with beta = 1."""
    for k in range(1, 8):
        pi = F(1, 10**k)
        delta, rct, sp, _, _ = one_type(pi, F(1), F(0), F(1, 2))
        assert rct == delta == sp == 0
        delta, rct, sp, _, _ = one_type(pi, F(1), F(1), F(1, 2))
        assert sp == delta == 0 and rct == pi * F(2, 3)
    # with supply fixed and beta > 0 the limit is positive, as the paper's proof says
    _, rct, _, _, _ = one_type(F(1), F(10**6), F(10**6), F(1, 2))
    assert rct == F(2, 3)


def test_theorem_1_duals_alternate_without_uniqueness():
    """One type, one supply node, lambda = pi: the dual (a, 1 - a) is optimal at the realization iff
    a D + (1 - a) S = min(D, S), so it is 1 or 0 according to the sign of S - D."""

    def optimal(d, s):
        return [a for a in (F(k, 10) for k in range(11)) if a * d + (1 - a) * s == min(d, s)]

    assert optimal(F(999, 1000), F(1001, 1000)) == [F(1)]
    assert optimal(F(1001, 1000), F(999, 1000)) == [F(0)]
    assert len(optimal(F(1), F(1))) == 11  # not unique in the fluid limit


# ---------------------------------------------------------------------------------------------
# Finite density
# ---------------------------------------------------------------------------------------------


def poisson_pmf(mean, n):
    return mp.e ** (-mean) * mp.mpf(mean) ** n / mp.factorial(n)


def test_theorem_6_needs_integer_capacity():
    """One type, one supply node, value 1, capacity 1/2, tau = 1, lambda = beta = pi = 1."""
    mp.mp.dps = 30
    rho, cap = mp.mpf(1) / 2, mp.mpf(1) / 2
    supply = 1 - mp.e**-1  # P(S >= 1)

    def psi(eta):
        return cap * (1 - mp.e ** (-(1 + eta))) * supply

    slope = mp.diff(psi, rho)
    assert slope > 0.07

    def mean_sp(price):
        # E[A(D) (T/rho - C/(1-rho)) | S >= 1] with E[T/rho - C/(1-rho) | D] = D beta/(lam+rho beta)
        d = 1 + rho
        return supply * mp.nsum(lambda n: poisson_pmf(d, int(n)) * price(int(n)) * n / d, [0, 60])

    # an optimal demand dual is 0 once D >= 1 > cap (slack demand constraint)
    assert mean_sp(lambda n: mp.mpf(0) if n >= 1 else mp.mpf(1)) == 0
    # the downward difference Phi(D) - Phi(D - 1) satisfies the identity at any capacity
    down = mean_sp(lambda n: min(n, cap) - min(n - 1, cap) if n >= 1 else mp.mpf(0))
    assert abs(down - slope) < mp.mpf(10) ** -12


def two_lp_bias(n, rho):
    delta = n * (mp.e ** (-mp.mpf(1) / n) - mp.e ** (-mp.mpf(2) / n))
    est = n * (mp.e ** (-(1 - rho) / n) - mp.e ** (-2 * rho / n))
    return abs(est - delta), delta


def test_proposition_4_holds_only_in_the_limit():
    """Supply m -> infinity, tau = 1: at n = 10 the bias is not Delta/2; it is as n grows."""
    mp.mp.dps = 30
    half = mp.mpf(1) / 2
    bias, delta = two_lp_bias(10, half)
    assert abs(bias - mp.mpf("0.3971")) < 1e-4 and abs(delta / 2 - mp.mpf("0.4305")) < 1e-4
    for rho, ratio in ((half, half), (mp.mpf(10) ** -9, 2), (1 - mp.mpf(10) ** -9, 1)):
        bias, delta = two_lp_bias(10**9, rho)
        assert abs(bias / delta - ratio) < 1e-7


def test_proposition_2_raw_estimator_under_assumption_1():
    """Give all m matches to the control arm with probability D^c/D, else to the treated arm: then
    E[Y^c | D, S] = (D^c/D) m, which is Assumption 1, but the RCT estimate stays random."""
    for scale in (1, 10, 1000):
        dc, dt, m = 10 * scale, 10 * scale, 5 * scale
        p = F(dc, dc + dt)
        all_control, all_treated = F(-2 * m, scale), F(2 * m, scale)
        mean = p * all_control + (1 - p) * all_treated
        var = p * (all_control - mean) ** 2 + (1 - p) * (all_treated - mean) ** 2
        assert (mean, var) == (0, 100)  # no concentration as the scale grows


def test_corollary_2_constant():
    """`integral |t - rho| dt = (rho^2 + (1 - rho)^2)/2 <= 1/2`."""
    for k in range(11):
        rho = F(k, 10)
        assert rho**2 / 2 + (1 - rho) ** 2 / 2 <= F(1, 2)


def test_lemma_5():
    mp.mp.dps = 30
    for lam in (mp.mpf(1) / 3, mp.mpf(2)):
        for f in (lambda n: (-1) ** n * (n + 2), lambda n: mp.mpf(1) / (n + 1)):
            left = mp.fsum(n * f(n) * poisson_pmf(lam, n) for n in range(80))
            right = lam * mp.fsum(f(n + 1) * poisson_pmf(lam, n) for n in range(80))
            assert abs(left - right) < mp.mpf(10) ** -20


def test_positive_cycle_breaks_path_form():
    """A cycle w1 -> w2 -> w1 of value 1 and capacity 1 gives Phi(0, s) > 0 in the edge form (2)."""
    # edges: s->w1 (0), w1->w2 (1), w2->w1 (0), w2->d (1); demand 0, supply 1
    res = linprog(
        [0, -1, 0, -1],
        A_ub=[[0, 0, 0, 1], [1, 0, 0, 0]],
        b_ub=[0, 1],
        A_eq=[[-1, 1, -1, 0], [0, -1, 1, 1]],
        b_eq=[0, 0],
        bounds=[(0, 1)] * 4,
        method="highs",
    )
    assert res.status == 0 and abs(res.fun + 1) < 1e-9  # every supply-to-demand path carries 0
