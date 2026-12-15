# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact mirror of `ExperimentLib/Papers/WongLewisWardrop/`.

Wong, Lewis & Wardrop (arXiv:1910.01305v2), linear-model treatment effects, and Wong, Forsell,
Lewis, Mao & Wardrop (arXiv:2102.11297v3), "You Only Compress Once" (YOCO). Exact `Fraction`
checks of every identity on small random datasets, plus the two counterexamples. The logistic
log-likelihood is checked in floating point.

Lean names, 1910.01305: `slopeOLS_eq_diffMeans`, `olsCoef_twoSample`, `score_diff_twoSample`,
`rss_twoSample`, `covHomo_twoSample`, `tStat_twoSample`, `covEHW_twoSample` (TwoSample);
`deltaScore_eq_sub`, `cateHat_eq_gavg`, `cateHat_eq_colMeans`, `ateHat_eq_cateHat_univ`,
`ateHat_eq_colMeans`, `Var_dot`, `E_dot`, `deltaM_add`, `colMeans_add`, `ateHat_add`,
`teVar_add`, `deltaM_int`, `colMeans_int`, `cateHat_int`, `teVar_int`, `printedVarInt_eq_iff`,
`printed_var_counterexample` (Counterfactual); `olsCoefMulti_col`, `residMulti_col`,
`olsCoefMulti_compress` (Multiresponse).

Lean names, 2102.11297: `sum_mul_comp`, `gram_compress`, `bread_compress`, `moment_compress`,
`normalEq_iff_wNormalEq`, `olsCoef_eq_wlsCoef`, `rss_compress`, `wss_compress`,
`covHomo_compress`, `meatEHW_compress`, `covEHW_compress`, `meatEHWw_compress`,
`wlsCoef_compress`, `logLikelihood_compress`, `logitInfo_compress`,
`logit_printed_counterexample` (YocoCompression); `meatNW_apply`, `meatNW_id`,
`meatNW_within_compress`, `meatNW_between_group`, `sum_K1`, `sum_K2`, `meatNW_static`,
`K1_inl_inl`, `K1_inl_inr`, `K1_mulVec_inl`, `K2_inl`, `kron_gram`, `panel_gram_inl_inr`,
`panel_gram_inr_inr`, `kron_score` (YocoCluster).
"""

from __future__ import annotations

import math
import random
from fractions import Fraction as F
from itertools import product

import pytest

# ---------------------------------------------------------------------------- linear algebra


def tr(A):
    return [list(r) for r in zip(*A)]


def mm(A, B):
    return [[sum(a * b for a, b in zip(r, c)) for c in zip(*B)] for r in A]


def mv(A, v):
    return [sum(a * b for a, b in zip(r, v)) for r in A]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def diag(d):
    return [[d[i] if i == j else F(0) for j in range(len(d))] for i in range(len(d))]


def outer(u, v):
    return [[a * b for b in v] for a in u]


def madd(A, B):
    return [[a + b for a, b in zip(r, s)] for r, s in zip(A, B)]


def mscale(c, A):
    return [[c * a for a in r] for r in A]


def inv(A):
    n = len(A)
    W = [list(map(F, r)) + [F(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for c in range(n):
        piv = next(r for r in range(c, n) if W[r][c] != 0)
        W[c], W[piv] = W[piv], W[c]
        W[c] = [x / W[c][c] for x in W[c]]
        for r in range(n):
            if r != c and W[r][c] != 0:
                W[r] = [x - W[r][c] * y for x, y in zip(W[r], W[c])]
    return [r[n:] for r in W]


def rank(A):
    W = [list(map(F, r)) for r in A]
    rk = 0
    for c in range(len(W[0])):
        piv = next((r for r in range(rk, len(W)) if W[r][c] != 0), None)
        if piv is None:
            continue
        W[rk], W[piv] = W[piv], W[rk]
        for r in range(rk + 1, len(W)):
            f = W[r][c] / W[rk][c]
            W[r] = [x - f * y for x, y in zip(W[r], W[rk])]
        rk += 1
    return rk


def gram(M):
    return mm(tr(M), M)


def ols(M, y):
    return mv(inv(gram(M)), mv(tr(M), y))


def resid(M, y, b):
    return [yi - fi for yi, fi in zip(y, mv(M, b))]


def rss(M, y, b):
    return sum(e * e for e in resid(M, y, b))


def cov_homo(M, y, b):
    return mscale(rss(M, y, b) / (len(M) - len(M[0])), inv(gram(M)))


def meat_ehw(M, y, b):
    return mm(mm(tr(M), diag([e * e for e in resid(M, y, b)])), M)


def sandwich(bread, meat):
    return mm(mm(bread, meat), bread)


def cov_ehw(M, y, b):
    return sandwich(inv(gram(M)), meat_ehw(M, y, b))


def meat_nw(M, cl, e):
    """Cluster-robust meat: sum over clusters of (M_c' e_c)(M_c' e_c)'."""
    p = len(M[0])
    out = [[F(0)] * p for _ in range(p)]
    for c in sorted(set(cl)):
        s = [sum(e[i] * M[i][k] for i in range(len(M)) if cl[i] == c) for k in range(p)]
        out = madd(out, outer(s, s))
    return out


# ---------------------------------------------------------------------------- compression


def compress(M, key=None):
    """Group rows by feature vector (and an optional extra key). Returns (grp, Mt)."""
    seen, grp, Mt = {}, [], []
    for i, row in enumerate(M):
        k = (tuple(row), None if key is None else key[i])
        if k not in seen:
            seen[k] = len(Mt)
            Mt.append(list(row))
        grp.append(seen[k])
    return grp, Mt


def gsum(grp, a, G):
    out = [F(0)] * G
    for g, x in zip(grp, a):
        out[g] += x
    return out


def random_data(rng, n, levels=(0, 1, 2), p_extra=1):
    """Rows (1, x, w...) with few distinct feature rows, full column rank."""
    while True:
        M = [[F(1), F(rng.randint(0, 1))] + [F(rng.choice(levels)) for _ in range(p_extra)]
             for _ in range(n)]
        if rank(M) == len(M[0]):
            break
    y = [F(rng.randint(-5, 5)) for _ in range(n)]
    return M, y


# ============================================================================ 1910.01305


@pytest.mark.parametrize("seed", range(5))
def test_claim_two_sample(seed):
    """`slopeOLS_eq_diffMeans`, `olsCoef_twoSample`, `score_diff_twoSample`, `rss_twoSample`,
    `covHomo_twoSample`, `tStat_twoSample`, `covEHW_twoSample`."""
    rng = random.Random(seed)
    n = 9
    x = [F(1)] * 4 + [F(0)] * 5
    rng.shuffle(x)
    y = [F(rng.randint(-6, 6)) for _ in range(n)]
    nT, nC = sum(x), n - sum(x)
    yT = [yi for xi, yi in zip(x, y) if xi == 1]
    yC = [yi for xi, yi in zip(x, y) if xi == 0]
    mT, mC = sum(yT) / nT, sum(yC) / nC
    # the printed slope, Cov(x, y) / Var(x)
    xb, yb = sum(x) / n, sum(y) / n
    slope = (dot(x, y) / n - xb * yb) / (dot(x, x) / n - xb**2)
    assert slope == mT - mC
    # matrix form
    M = [[F(1), xi] for xi in x]
    b = ols(M, y)
    assert b == [mC, mT - mC]
    assert (b[0] + b[1]) - b[0] == b[1]
    ssT = sum((v - mT) ** 2 for v in yT)
    ssC = sum((v - mC) ** 2 for v in yC)
    assert rss(M, y, b) == ssT + ssC
    # homoskedastic covariance: Student's pooled two-sample t
    sp2 = (ssT + ssC) / (nT + nC - 2)
    assert cov_homo(M, y, b)[1][1] == sp2 * (1 / nT + 1 / nC)
    # HC0: the unequal-variance form with divisors n_g
    hc0 = cov_ehw(M, y, b)[1][1]
    assert hc0 == ssT / nT**2 + ssC / nC**2
    welch = ssT / (nT * (nT - 1)) + ssC / (nC * (nC - 1))
    if ssT + ssC > 0:
        assert hc0 < welch
    # HC2 (not in Lean): leverage-corrected residuals give Welch exactly
    H = mm(mm(M, inv(gram(M))), tr(M))
    e = resid(M, y, b)
    meat2 = mm(mm(tr(M), diag([e[i] ** 2 / (1 - H[i][i]) for i in range(n)])), M)
    assert sandwich(inv(gram(M)), meat2)[1][1] == welch


def test_claim_pooled_differs_from_welch():
    """The Claim's "two-sample t-test" is the pooled one: an unbalanced example where the pooled,
    HC0 and Welch variances all differ."""
    x = [F(1)] * 2 + [F(0)] * 4
    y = [F(v) for v in (0, 4, 1, 1, 2, 2)]
    M = [[F(1), xi] for xi in x]
    b = ols(M, y)
    pooled = cov_homo(M, y, b)[1][1]
    hc0 = cov_ehw(M, y, b)[1][1]
    welch = F(8) / (2 * 1) + F(1) / (4 * 3)
    assert pooled == F(9, 4) * (F(1, 2) + F(1, 4))
    assert hc0 == F(8, 4) + F(1, 16)
    assert len({pooled, hc0, welch}) == 3


@pytest.mark.parametrize("seed", range(4))
def test_fundamental_equations(seed):
    """`deltaScore_eq_sub`, `cateHat_eq_gavg`, `cateHat_eq_colMeans`, `ateHat_eq_cateHat_univ`,
    `ateHat_eq_colMeans`: Eqs. (1)-(3) and the CATE for arbitrary model matrices."""
    rng = random.Random(100 + seed)
    n, p = 7, 4
    Mtr = [[F(rng.randint(-3, 3)) for _ in range(p)] for _ in range(n)]
    Mco = [[F(rng.randint(-3, 3)) for _ in range(p)] for _ in range(n)]
    beta = [F(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(p)]
    dM = [[a - b for a, b in zip(r, s)] for r, s in zip(Mtr, Mco)]
    dy = mv(dM, beta)
    assert dy == [a - b for a, b in zip(mv(Mtr, beta), mv(Mco, beta))]
    for g in ([0, 1, 2, 3, 4, 5, 6], [1, 4], [2], [0, 3, 5, 6]):
        S = [F(1, len(g)) if i in g else F(0) for i in range(n)]
        cate = dot(S, dy)
        assert cate == sum(dy[i] for i in g) / len(g)
        K = [sum(dM[i][k] for i in g) / len(g) for k in range(p)]
        assert K == mv(tr(dM), S)
        assert cate == dot(K, beta)
    assert sum(dy) / n == dot([sum(c) / n for c in zip(*dM)], beta)


def test_var_linear_functional():
    """`Var_dot`, `E_dot` (Eq. (4)): exact enumeration on a four-point probability space."""
    prob = [F(1, 2), F(1, 4), F(1, 8), F(1, 8)]
    b = [[F(1), F(0), F(2)], [F(-1), F(3), F(1)], [F(4), F(1), F(-2)], [F(0), F(-5), F(3)]]
    K = [F(2), F(-1, 3), F(5)]

    def E(f):
        return sum(pw * f(w) for pw, w in zip(prob, range(4)))

    mean = [E(lambda w, k=k: b[w][k]) for k in range(3)]
    cov = [[E(lambda w, j=j, k=k: (b[w][j] - mean[j]) * (b[w][k] - mean[k])) for k in range(3)]
           for j in range(3)]
    t = [dot(K, b[w]) for w in range(4)]
    Et = E(lambda w: t[w])
    assert Et == dot(K, mean)
    assert E(lambda w: (t[w] - Et) ** 2) == dot(K, mv(cov, K))


@pytest.mark.parametrize("seed", range(3))
def test_additive_model(seed):
    """`deltaM_add`, `colMeans_add`, `ateHat_add`, `teVar_add`: the fitted additive model."""
    rng = random.Random(200 + seed)
    M, y = random_data(rng, 10)
    b = ols(M, y)
    n = len(M)
    Mtr = [[F(1), F(1), r[2]] for r in M]
    Mco = [[F(1), F(0), r[2]] for r in M]
    dM = [[a - c for a, c in zip(r, s)] for r, s in zip(Mtr, Mco)]
    assert all(r == [0, 1, 0] for r in dM)
    K = [sum(c) / n for c in zip(*dM)]
    assert K == [0, 1, 0]
    assert sum(mv(dM, b)) / n == b[1]
    V = cov_homo(M, y, b)
    assert dot(K, mv(V, K)) == V[1][1]


@pytest.mark.parametrize("seed", range(3))
def test_interaction_model(seed):
    """`deltaM_int`, `colMeans_int`, `cateHat_int`, `teVar_int` and the printed variance of
    Section 3.1 on a fitted model."""
    rng = random.Random(300 + seed)
    while True:
        base, y = random_data(rng, 12, levels=(1, 2, 4))
        M = [r + [r[1] * r[2]] for r in base]
        if rank(M) == 4:
            break
    b = ols(M, y)
    n = len(M)
    w = [r[2] for r in M]
    dM = [[F(0), F(1), F(0), wi] for wi in w]
    assert dM == [[1 - 1, 1 - 0, wi - wi, wi - 0] for wi in w]
    V = cov_homo(M, y, b)
    for g in (list(range(n)), [0, 1, 2], [3, 7, 8, 11]):
        wbar = sum(w[i] for i in g) / len(g)
        K = [sum(dM[i][k] for i in g) / len(g) for k in range(4)]
        assert K == [0, 1, 0, wbar]
        assert sum(mv(dM, b)[i] for i in g) / len(g) == b[1] + wbar * b[3]
        correct = V[1][1] + wbar**2 * V[3][3] + 2 * wbar * V[1][3]
        assert dot(K, mv(V, K)) == correct
        printed = V[1][1] + wbar**2 * V[3][3] + 2 * wbar**2 * V[3][1]
        assert (printed == correct) == (wbar in (0, 1) or V[1][3] == 0)
        assert printed != correct


def test_printed_var_counterexample():
    """`printed_var_counterexample`, `printedVarInt_eq_iff`."""
    coef = {True: [F(0), F(1), F(0), F(-1)], False: [F(0), F(-1), F(0), F(1)]}
    K = [F(0), F(1), F(0), F(2)]

    def E(f):
        return F(1, 2) * f(True) + F(1, 2) * f(False)

    mean = [E(lambda w, k=k: coef[w][k]) for k in range(4)]
    cov = [[E(lambda w, j=j, k=k: (coef[w][j] - mean[j]) * (coef[w][k] - mean[k]))
            for k in range(4)] for j in range(4)]
    t = {w: dot(K, coef[w]) for w in (True, False)}
    var = E(lambda w: (t[w] - E(lambda v: t[v])) ** 2)
    assert var == 1 == dot(K, mv(cov, K))
    assert cov[1][1] + 4 * cov[3][3] + 2 * 4 * cov[3][1] == -3
    for m, s13 in product([F(0), F(1), F(2), F(-1, 2)], [F(0), F(1), F(-3, 4)]):
        correct = 1 + m**2 * 2 + 2 * m * s13
        printed = 1 + m**2 * 2 + 2 * m**2 * s13
        assert (printed == correct) == (m == 0 or m == 1 or s13 == 0)


def test_multiresponse():
    """`olsCoefMulti_col`, `residMulti_col`, `olsCoefMulti_compress`."""
    rng = random.Random(7)
    M, _ = random_data(rng, 11)
    Y = [[F(rng.randint(-4, 4)) for _ in range(3)] for _ in M]
    B = mm(inv(gram(M)), mm(tr(M), Y))
    R = [[y - f for y, f in zip(yr, fr)] for yr, fr in zip(Y, mm(M, B))]
    grp, Mt = compress(M)
    G = len(Mt)
    Ysum = tr([gsum(grp, [r[j] for r in Y], G) for j in range(3)])
    nt = gsum(grp, [F(1)] * len(M), G)
    assert B == mm(inv(mm(mm(tr(Mt), diag(nt)), Mt)), mm(tr(Mt), Ysum))
    for j in range(3):
        yj = [r[j] for r in Y]
        bj = ols(M, yj)
        assert [r[j] for r in B] == bj
        assert [r[j] for r in R] == resid(M, yj, bj)


# ============================================================================ 2102.11297 (YOCO)


@pytest.mark.parametrize("seed", range(5))
def test_yoco_ols_and_covariances(seed):
    """`sum_mul_comp`, `bread_compress`, `moment_compress`, `normalEq_iff_wNormalEq`,
    `olsCoef_eq_wlsCoef`, `rss_compress`, `covHomo_compress`, `meatEHW_compress`,
    `covEHW_compress`."""
    rng = random.Random(400 + seed)
    M, y = random_data(rng, 14, p_extra=2)
    n, p = len(M), len(M[0])
    grp, Mt = compress(M)
    G = len(Mt)
    assert G < n
    nt = gsum(grp, [F(1)] * n, G)
    y1 = gsum(grp, y, G)
    y2 = gsum(grp, [v * v for v in y], G)
    assert sum(nt) == n
    bread_c = mm(mm(tr(Mt), diag(nt)), Mt)
    assert gram(M) == bread_c
    assert mv(tr(M), y) == mv(tr(Mt), y1)
    b = ols(M, y)
    means = [s / c for s, c in zip(y1, nt)]
    wls = mv(inv(bread_c), mv(tr(Mt), [c * m for c, m in zip(nt, means)]))
    assert b == wls
    for beta in (b, [F(rng.randint(-2, 2)) for _ in range(p)]):
        fit = mv(Mt, beta)
        rss_g = [fit[g] ** 2 * nt[g] - 2 * fit[g] * y1[g] + y2[g] for g in range(G)]
        assert rss(M, y, beta) == sum(rss_g)
        assert meat_ehw(M, y, beta) == mm(mm(tr(Mt), diag(rss_g)), Mt)
        assert cov_homo(M, y, beta) == mscale(sum(rss_g) / (sum(nt) - p), inv(bread_c))
        assert cov_ehw(M, y, beta) == sandwich(inv(bread_c), mm(mm(tr(Mt), diag(rss_g)), Mt))
    # normal equations: the same solutions, also for a non-solution
    for beta in (b, [x + 1 for x in b]):
        full = mv(gram(M), beta) == mv(tr(M), y)
        comp = mv(bread_c, beta) == mv(tr(Mt), [c * m for c, m in zip(nt, means)])
        assert full == comp


def test_yoco_group_regression_variance_is_lossy():
    """Section 4: WLS on group means reproduces the coefficients but not the homoskedastic
    covariance, which needs the sums of squares."""
    M = [[F(1), F(x)] for x in (0, 0, 0, 1, 1, 2, 2, 2)]
    y = [F(v) for v in (1, 3, 2, 4, 8, 5, 9, 7)]
    grp, Mt = compress(M)
    nt = gsum(grp, [F(1)] * 8, 3)
    means = [s / c for s, c in zip(gsum(grp, y, 3), nt)]
    b = ols(M, y)
    bread = inv(mm(mm(tr(Mt), diag(nt)), Mt))
    assert b == mv(bread, mv(tr(Mt), [c * m for c, m in zip(nt, means)]))
    wrss = sum(c * (m - f) ** 2 for c, m, f in zip(nt, means, mv(Mt, b)))
    group_cov = mscale(wrss / (3 - 2), bread)
    assert group_cov != cov_homo(M, y, b)


@pytest.mark.parametrize("seed", range(3))
def test_yoco_weights(seed):
    """`wlsCoef_compress`, `wss_compress`, `meatEHWw_compress` (Section 7.2)."""
    rng = random.Random(500 + seed)
    M, y = random_data(rng, 12)
    n = len(M)
    w = [F(rng.randint(1, 5), rng.randint(1, 3)) for _ in range(n)]
    grp, Mt = compress(M)
    G = len(Mt)

    def stats(wt):
        return (gsum(grp, wt, G), gsum(grp, [a * v for a, v in zip(wt, y)], G),
                gsum(grp, [a * v * v for a, v in zip(wt, y)], G))

    wt, y1, y2 = stats(w)
    b = mv(inv(mm(mm(tr(M), diag(w)), M)), mv(tr(M), [a * v for a, v in zip(w, y)]))
    assert b == mv(inv(mm(mm(tr(Mt), diag(wt)), Mt)), mv(tr(Mt), y1))
    fit = mv(Mt, b)
    e = resid(M, y, b)
    assert sum(a * r * r for a, r in zip(w, e)) == sum(
        fit[g] ** 2 * wt[g] - 2 * fit[g] * y1[g] + y2[g] for g in range(G))
    wt2, y12, y22 = stats([a * a for a in w])
    wss2 = [fit[g] ** 2 * wt2[g] - 2 * fit[g] * y12[g] + y22[g] for g in range(G)]
    meat = mm(mm(tr(M), diag([a * a * r * r for a, r in zip(w, e)])), M)
    assert meat == mm(mm(tr(Mt), diag(wss2)), Mt)


def test_yoco_logistic():
    """`logLikelihood_compress`, `logitInfo_compress` (floats) and
    `logit_printed_counterexample` (exact)."""
    rng = random.Random(11)
    M, _ = random_data(rng, 15)
    y = [rng.randint(0, 1) for _ in M]
    beta = [0.3, -0.7, 0.2]
    grp, Mt = compress(M)
    G = len(Mt)
    nt = gsum(grp, [F(1)] * len(M), G)
    y1 = gsum(grp, [F(v) for v in y], G)

    def s(z):
        return 1 / (1 + math.exp(-z))

    full = sum(yi * math.log(s(dot(r, beta))) + (1 - yi) * math.log(1 - s(dot(r, beta)))
               for r, yi in zip(M, y))
    comp = sum(float(y1[g]) * math.log(s(dot(Mt[g], beta)))
               + float(nt[g] - y1[g]) * math.log(1 - s(dot(Mt[g], beta))) for g in range(G))
    assert full == pytest.approx(comp, rel=1e-12)
    info = [[sum(s(dot(r, beta)) * (1 - s(dot(r, beta))) * float(r[j] * r[k]) for r in M)
             for k in range(3)] for j in range(3)]
    info_c = [[sum(s(dot(Mt[g], beta)) * (1 - s(dot(Mt[g], beta))) * float(nt[g])
                   * float(Mt[g][j] * Mt[g][k]) for g in range(G)) for k in range(3)]
              for j in range(3)]
    for j, k in product(range(3), repeat=2):
        assert info[j][k] == pytest.approx(info_c[j][k], rel=1e-12)
    # intercept only, 8 observations, beta = 0: s = 1/2; printed "covariance" 2, inverse 1/2
    printed = F(1, 2) * (1 - F(1, 2)) * 8
    assert printed == 2 and 1 / printed == F(1, 2)


@pytest.mark.parametrize("seed", range(4))
def test_yoco_cluster_within(seed):
    """`meatNW_apply`, `meatNW_id`, `meatNW_within_compress` (Section 5.3.1)."""
    rng = random.Random(600 + seed)
    M, y = random_data(rng, 14)
    n = len(M)
    cl = [rng.randint(0, 3) for _ in range(n)]
    b = ols(M, y)
    e = resid(M, y, b)
    # matrix form M' diag(e) W W' diag(e) M
    W = [[F(int(cl[i] == c)) for c in range(4)] for i in range(n)]
    A = mm(mm(tr(M), diag(e)), W)
    meat = mm(A, tr(A))
    assert meat == meat_nw(M, cl, e)
    # one observation per cluster: the EHW meat, not sigma^2 M'M
    assert meat_nw(M, list(range(n)), e) == meat_ehw(M, y, b)
    assert meat_nw(M, list(range(n)), e) != mscale(rss(M, y, b) / (n - 3), gram(M))
    # compress within clusters
    grp, Mt = compress(M, key=cl)
    G = len(Mt)
    clg = [None] * G
    for g, c in zip(grp, cl):
        clg[g] = c
    nt = gsum(grp, [F(1)] * n, G)
    y1 = gsum(grp, y, G)
    fit = mv(Mt, b)
    e1 = [y1[g] - nt[g] * fit[g] for g in range(G)]
    assert meat == meat_nw(Mt, clg, e1)


def test_yoco_cluster_between():
    """`meatNW_between_group` (Section 5.3.2)."""
    rng = random.Random(21)
    T, p, nclus = 3, 2, 4
    Mg = [[F(1), F(t)] for t in range(T)]
    ys = [[F(rng.randint(-3, 3)) for _ in range(T)] for _ in range(nclus)]
    beta = [F(1, 2), F(-2, 3)]
    fit = mv(Mg, beta)
    lhs = [[F(0)] * p for _ in range(p)]
    for yc in ys:
        ec = [a - f for a, f in zip(yc, fit)]
        lhs = madd(lhs, mm(mm(tr(Mg), outer(ec, ec)), Mg))
    syy = [[sum(yc[a] * yc[b] for yc in ys) for b in range(T)] for a in range(T)]
    sy = [sum(yc[a] for yc in ys) for a in range(T)]
    mid = madd(madd(syy, mscale(F(-1), outer(sy, fit))),
               madd(mscale(F(-1), outer(fit, sy)), mscale(F(nclus), outer(fit, fit))))
    assert lhs == mm(mm(tr(Mg), mid), Mg)


@pytest.mark.parametrize("seed", range(3))
def test_yoco_static_features(seed):
    """`sum_K1`, `sum_K2`, `meatNW_static`, `K1_inl_inl`, `K1_inl_inr`, `K1_mulVec_inl`,
    `K2_inl` (Section 5.3.3)."""
    rng = random.Random(700 + seed)
    nclus, p1, p2 = 4, 2, 2
    sizes = [rng.randint(2, 4) for _ in range(nclus)]
    m1 = [[F(1), F(rng.randint(0, 1))] for _ in range(nclus)]
    M, cl = [], []
    for c in range(nclus):
        for t in range(sizes[c]):
            M.append(m1[c] + [F(t), F(rng.randint(-2, 2))])
            cl.append(c)
    n = len(M)
    y = [F(rng.randint(-4, 4)) for _ in range(n)]
    beta = [F(rng.randint(-3, 3), 2) for _ in range(p1 + p2)]
    e = resid(M, y, beta)

    def rows(c):
        return [i for i in range(n) if cl[i] == c]

    K1 = [gram([M[i] for i in rows(c)]) for c in range(nclus)]
    K2 = [mv(tr([M[i] for i in rows(c)]), [y[i] for i in rows(c)]) for c in range(nclus)]
    tot1 = [[sum(K1[c][j][k] for c in range(nclus)) for k in range(4)] for j in range(4)]
    assert tot1 == gram(M)
    assert [sum(K2[c][k] for c in range(nclus)) for k in range(4)] == mv(tr(M), y)
    meat = [[F(0)] * 4 for _ in range(4)]
    for c in range(nclus):
        s = [a - b for a, b in zip(K2[c], mv(K1[c], beta))]
        meat = madd(meat, outer(s, s))
    assert meat == meat_nw(M, cl, e)
    for c in range(nclus):
        nc = sizes[c]
        col2 = [sum(M[i][p1 + k] for i in rows(c)) for k in range(p2)]
        for j in range(p1):
            assert [K1[c][j][jj] for jj in range(p1)] == [nc * m1[c][j] * v for v in m1[c]]
            assert [K1[c][j][p1 + k] for k in range(p2)] == [m1[c][j] * v for v in col2]
            dyn = sum(dot(M[i][p1:], beta[p1:]) for i in rows(c))
            assert mv(K1[c], beta)[j] == m1[c][j] * (nc * dot(m1[c], beta[:p1]) + dyn)
            assert K2[c][j] == m1[c][j] * sum(y[i] for i in rows(c))


def test_yoco_balanced_panel():
    """`kron_gram`, `panel_gram_inl_inr`, `panel_gram_inr_inr`, `kron_score` (Section 5.3.3 and
    Appendix A), with the corrected (1,2) block."""
    rng = random.Random(31)
    nclus, T, p1, p2 = 4, 3, 2, 2
    A = [[F(1), F(rng.randint(0, 2))] for _ in range(nclus)]
    B = [[F(t), F(t * t)] for t in range(T)]
    idx = [(c, t) for c in range(nclus) for t in range(T)]
    M3 = [[A[c][j] * B[t][k] for j in range(p1) for k in range(p2)] for c, t in idx]
    AtA, BtB = gram(A), gram(B)
    kron = [[AtA[j][jj] * BtB[k][kk] for jj in range(p1) for kk in range(p2)]
            for j in range(p1) for k in range(p2)]
    assert gram(M3) == kron
    M = [A[c] + B[t] for c, t in idx]
    Gm = gram(M)
    colA = [sum(r[j] for r in A) for j in range(p1)]
    colB = [sum(r[k] for r in B) for k in range(p2)]
    assert [[Gm[j][p1 + k] for k in range(p2)] for j in range(p1)] == outer(colA, colB)
    assert [[Gm[p1 + k][p1 + kk] for kk in range(p2)] for k in range(p2)] == mscale(nclus, BtB)
    assert [[Gm[j][jj] for jj in range(p1)] for j in range(p1)] == mscale(T, AtA)
    # the printed block (1_C' M1)(M2' 1_C) needs T = C to multiply at all; here T != C
    assert len(B) != len(A)
    y = [F(rng.randint(-3, 3)) for _ in idx]
    W = [[F(int(c == cc)) for cc in range(nclus)] for c, _ in idx]
    score = mm(mm(tr(M3), diag(y)), W)
    for c in range(nclus):
        By = mv(tr(B), [y[idx.index((c, t))] for t in range(T)])
        expect = [A[c][j] * By[k] for j in range(p1) for k in range(p2)]
        assert [score[r][c] for r in range(p1 * p2)] == expect


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
