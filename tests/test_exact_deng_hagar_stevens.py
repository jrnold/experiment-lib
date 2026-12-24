# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact mirror of `ExperimentLib/Papers/DengHagarStevens/`.

Deng, Hagar, Stevens, Xifara, Yuan & Gandhi (arXiv:2312.02935v1), "From Augmentation to
Decomposition: A New Look at CUPED in 2023". Exact `Fraction` arithmetic; correlations are
compared through their squares and signs. Regressions are solved from their normal equations.

Lean names: `aug_var`, `thetaAug`, `aug_min`, `E_deltaPre`, `deltaPre_max_counterexample`,
`thetaOpt_p`, `thetaOpt_limit_counterexample`, `ancova2_better`, `ancova2_centred`,
`ancova2_printed`, `ancova1_eq`, `ancova2_uncentred_counterexample`, `Cov_mix`, `mse_eq`,
`thetaErr`, `thetaCorr`, `corr_quad_bound`, `thetaCorr_minimal`, `thetaCorr_counterexample`,
`bivmean`, `bayes_gap`, `bayes_eq_iff`, `bayes_strict_fails`.
"""

from __future__ import annotations

import random
from fractions import Fraction as F
from itertools import product

import pytest


def E(dist, f):
    return sum(p * f(u) for p, u in dist)


def var(dist, f):
    m = E(dist, f)
    return E(dist, lambda u: (f(u) - m) ** 2)


def cov(dist, f, g):
    mf, mg = E(dist, f), E(dist, g)
    return E(dist, lambda u: (f(u) - mf) * (g(u) - mg))


def iid(dist, n):
    out = []
    for combo in product(dist, repeat=n):
        p = F(1)
        for q, _ in combo:
            p *= q
        out.append((p, tuple(u for _, u in combo)))
    return out


# ---------------------------------------------------------------------------- §2.1


@pytest.mark.parametrize("seed", range(6))
def test_augmentation(seed):
    rng = random.Random(seed)
    D = [(F(rng.randint(1, 4)), (F(rng.randint(-3, 3)), F(rng.randint(-3, 3)))) for _ in range(4)]
    tot = sum(p for p, _ in D)
    D = [(p / tot, u) for p, u in D]
    d = lambda u: u[0]
    m0 = E(D, lambda u: u[1])
    d0 = lambda u: u[1] - m0  # mean zero
    assert E(D, lambda u: d(u) + d0(u)) == E(D, d)
    for th in [F(-1), F(1, 2), F(3)]:
        assert var(D, lambda u: d(u) + th * d0(u)) == var(D, d) + th**2 * var(D, d0) + 2 * th * cov(D, d, d0)
    if var(D, d0) > 0 and var(D, d) > 0:
        th = -cov(D, d0, d) / var(D, d0)
        vmin = var(D, lambda u: d(u) + th * d0(u))
        assert vmin == var(D, d) * (1 - cov(D, d0, d) ** 2 / (var(D, d) * var(D, d0)))
        for t in [th + 1, th - F(1, 3)]:
            assert vmin <= var(D, lambda u: d(u) + t * d0(u))


def pre_delta_mean(D, M, nt, nc):
    return E(iid(D, nt), M) - E(iid(D, nc), M)


def test_third_insight():
    coin = [(F(1, 2), 0), (F(1, 2), 1)]
    # sample maximum, arms 2 and 1: 3/4 - 1/2
    assert pre_delta_mean(coin, max, 2, 1) == F(1, 4)
    # equal arms: zero for any metric
    assert pre_delta_mean(coin, max, 2, 2) == 0
    # sample mean: zero for any arm sizes
    mean = lambda w: F(sum(w), len(w))
    assert pre_delta_mean(coin, mean, 3, 1) == 0
    # a sample median (lower median) of a skewed signal, arms 3 and 1
    skew = [(F(1, 2), 0), (F(1, 4), 1), (F(1, 4), 5)]
    lower_median = lambda w: sorted(w)[(len(w) - 1) // 2]
    assert pre_delta_mean(skew, lower_median, 3, 1) != 0
    # a ratio metric sum(x)/sum(m) with m in {1, 2}, arms 2 and 1
    rat = [(F(1, 2), (F(1), F(1))), (F(1, 2), (F(0), F(2)))]
    ratio = lambda w: sum(x for x, _ in w) / sum(m for _, m in w)
    assert pre_delta_mean(rat, ratio, 2, 1) != 0


def test_third_insight_unbiased_nonlinear_metric():
    """The sample variance with divisor n - 1 is not linear, yet its delta is mean zero with
    unequal arms: the condition is equal expectations, not linearity."""
    coin = [(F(1, 2), F(0)), (F(1, 2), F(1))]

    def s2(w):
        m = sum(w) / len(w)
        return sum((x - m) ** 2 for x in w) / (len(w) - 1)

    assert E(iid(coin, 2), s2) == E(iid(coin, 3), s2) == F(1, 4)
    assert pre_delta_mean(coin, s2, 3, 2) == 0


# ---------------------------------------------------------------------------- §2.2


@pytest.mark.parametrize("seed", range(6))
def test_theta_p_and_mixture(seed):
    rng = random.Random(seed)
    D = [(F(rng.randint(1, 4)), {k: F(rng.randint(-3, 3)) for k in ("y1", "y0", "x")}) for _ in range(4)]
    tot = sum(p for p, _ in D)
    D = [(p / tot, u) for p, u in D]
    nt, nc = 3, 1
    vx = var(D, lambda u: u["x"])
    if vx == 0:
        pytest.skip("degenerate")
    ct = cov(D, lambda u: u["y1"], lambda u: u["x"])
    cc = cov(D, lambda u: u["y0"], lambda u: u["x"])
    theta = (ct / nt + cc / nc) / (vx / nt + vx / nc)
    p = F(nt, nt + nc)
    assert theta == ((1 - p) * ct + p * cc) / vx
    # ANCOVA2's weights beat ANCOVA1's by the stated gap
    v = lambda th: (
        var(D, lambda u: u["y1"] - th * u["x"]) / nt + var(D, lambda u: u["y0"] - th * u["x"]) / nc
    )
    th1 = (p * ct + (1 - p) * cc) / vx
    assert v(th1) - v(theta) == (vx / nt + vx / nc) * ((1 - 2 * p) * (ct - cc) / vx) ** 2
    # pooled covariance of the mixture
    mix = [(p * q, (u["y1"], u["x"])) for q, u in D] + [((1 - p) * q, (u["y0"], u["x"])) for q, u in D]
    pooled = cov(mix, lambda z: z[0], lambda z: z[1])
    assert pooled == p * ct + (1 - p) * cc  # E X equal in both arms


def ols(X, y):
    """Least-squares coefficients from the normal equations, by Gauss-Jordan elimination."""
    k = len(X[0])
    M = [[sum(r[i] * r[j] for r in X) for j in range(k)] + [sum(r[i] * v for r, v in zip(X, y))] for i in range(k)]
    for i in range(k):
        piv = next(r for r in range(i, k) if M[r][i] != 0)
        M[i], M[piv] = M[piv], M[i]
        M[i] = [v / M[i][i] for v in M[i]]
        for r in range(k):
            if r != i:
                M[r] = [a - M[r][i] * b for a, b in zip(M[r], M[i])]
    return [row[k] for row in M]


def ancova1(A, x, y):
    return ols([[F(1), F(a), v] for a, v in zip(A, x)], y)[1]


def ancova2(A, x, y):
    return ols([[F(1), F(a), v, a * v] for a, v in zip(A, x)], y)[1]


def arm_stats(A, x, y, z):
    xs = [v for a, v in zip(A, x) if a == z]
    ys = [v for a, v in zip(A, y) if a == z]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    sxx = sum((v - mx) ** 2 for v in xs)
    sxy = sum((v - mx) * (w - my) for v, w in zip(xs, ys))
    return mx, my, sxx, sxy


@pytest.mark.parametrize("m", [1, 2, 5])
def test_ancova2_printed_does_not_estimate_ate(m):
    A = [1, 1, 0, 0] * m
    x = [F(v) for v in (0, 2, 0, 2)] * m
    y = [v if a else F(0) for a, v in zip(A, x)]  # Y(1) = X, Y(0) = 0
    assert sum(x) / len(x) == 1  # the average effect
    assert ancova2(A, x, y) == 0
    assert ancova2(A, [v - 1 for v in x], y) == 1


@pytest.mark.parametrize("seed", range(8))
def test_ancova_identities(seed):
    rng = random.Random(seed)
    A = [1, 1, 1, 0, 0, 0, 0]
    while True:
        x = [F(rng.randint(-4, 4)) for _ in A]
        if all(arm_stats(A, x, x, z)[2] > 0 for z in (0, 1)):
            break
    y = [F(rng.randint(-5, 5)) for _ in A]
    xt, yt, sxxt, sxyt = arm_stats(A, x, y, 1)
    xc, yc, sxxc, sxyc = arm_stats(A, x, y, 0)
    bt, bc, p, xbar = sxyt / sxxt, sxyc / sxxc, F(3, 7), sum(x) / len(x)
    centred = ancova2(A, [v - xbar for v in x], y)
    assert centred == (yt - yc) - ((1 - p) * bt + p * bc) * (xt - xc)
    assert ancova2(A, x, y) == centred - (bt - bc) * xbar
    pooled = (sxyt + sxyc) / (sxxt + sxxc)
    assert ancova1(A, x, y) == (yt - yc) - pooled * (xt - xc)
    assert ancova1(A, [v - xbar for v in x], y) == ancova1(A, x, y)


def test_ancovas_differ_in_finite_samples_at_half():
    """With p = 1/2 the two regressions weight the arm slopes 1/5 and 1/2."""
    A, x, y = [1, 1, 0, 0], [F(v) for v in (0, 1, 0, 2)], [F(v) for v in (0, 1, 0, 0)]
    # Delta(Y) = 1/2 and Delta(X) = -1/2, so the estimate is 1/2 + theta/2
    assert ancova1(A, x, y) == F(1, 2) + F(1, 5) / 2
    assert ancova2(A, [v - F(3, 4) for v in x], y) == F(1, 2) + F(1, 2) / 2


def test_printed_limit_of_theta():
    D = [(F(1, 2), F(-2)), (F(1, 2), F(2))]
    ident = lambda u: u
    c, vx = cov(D, ident, ident), var(D, ident)
    for nt, nc in [(1, 1), (3, 1), (10, 90)]:
        assert (c / nt + c / nc) / (vx / nt + vx / nc) == 1
        p = F(nt, nt + nc)
        assert (1 - p) * c + p * c == 4


# ---------------------------------------------------------------------------- §4.2 Theorem


def mse(L, S, th):
    return (1 - th) ** 2 * L[0][0] + S[1][1] + th**2 * S[0][0] + 2 * th * S[0][1]


def corr_parts(L, S, th):
    a, b = L[0][0] + L[0][1], L[0][1] + L[1][1]
    c = b + th * a
    q = (L[1][1] + S[1][1]) + 2 * th * (L[0][1] + S[0][1]) + th**2 * (L[0][0] + S[0][0])
    return c, q


def corr_key(L, S, th):
    """Signed squared correlation times var(delta): sign(c) c^2/q."""
    c, q = corr_parts(L, S, th)
    return (1 if c > 0 else -1 if c < 0 else 0) * c * c / q


def theta_corr(L, S):
    num = (L[0][1] + S[0][1]) * (L[0][1] + L[1][1]) - (L[0][0] + L[0][1]) * (L[1][1] + S[1][1])
    den = (L[0][1] + S[0][1]) * (L[0][0] + L[0][1]) - (L[0][1] + L[1][1]) * (L[0][0] + S[0][0])
    return num / den


def test_mse_formula_by_enumeration():
    # delta_1 = s, delta_2 = s + u, eps_1 = t + u', eps_2 = t: build an explicit model
    pts = [(F(1, 16), (s, u, t, v)) for s, u, t, v in product([-1, 1], repeat=4)]
    d0 = lambda z: F(z[0])
    d1 = lambda z: F(z[0] + z[1])
    e0 = lambda z: F(z[2] + z[3])
    e1 = lambda z: F(z[2])
    L = [[var(pts, d0), cov(pts, d0, d1)], [cov(pts, d0, d1), var(pts, d1)]]
    S = [[var(pts, e0), cov(pts, e0, e1)], [cov(pts, e0, e1), var(pts, e1)]]
    for th in [F(-1), F(0), F(2, 3)]:
        err = lambda z: d0(z) + d1(z) - (d1(z) + e1(z) + th * (d0(z) + e0(z)))
        assert E(pts, lambda z: err(z) ** 2) == mse(L, S, th)
        c, q = corr_parts(L, S, th)
        ana = lambda z: d1(z) + e1(z) + th * (d0(z) + e0(z))
        assert cov(pts, lambda z: d0(z) + d1(z), ana) == c
        assert var(pts, ana) == q


@pytest.mark.parametrize("seed", range(10))
def test_theorem_optima(seed):
    rng = random.Random(seed)
    while True:
        L = [[F(rng.randint(0, 5))], [F(0)]]
        l01 = F(rng.randint(-3, 3))
        L = [[L[0][0], l01], [l01, F(rng.randint(0, 6))]]
        s01 = F(rng.randint(-2, 2))
        S = [[F(rng.randint(1, 6)), s01], [s01, F(rng.randint(1, 6))]]
        B = [[L[i][j] + S[i][j] for j in range(2)] for i in range(2)]
        if B[0][0] > 0 and B[0][0] * B[1][1] - B[0][1] ** 2 > 0 and L[0][0] + 2 * l01 + L[1][1] > 0:
            break
    te = (L[0][0] - S[0][1]) / (L[0][0] + S[0][0])
    grid = [F(k, 7) for k in range(-50, 51)]
    assert all(mse(L, S, te) <= mse(L, S, t) for t in grid)
    a, b = L[0][0] + L[0][1], L[0][1] + L[1][1]
    k = b * B[0][0] - a * B[0][1]
    if k == 0:
        return
    tc = theta_corr(L, S)
    if k > 0:
        assert all(corr_key(L, S, tc) >= corr_key(L, S, t) for t in grid)
    else:
        assert all(corr_key(L, S, tc) <= corr_key(L, S, t) for t in grid)


def test_theta_corr_counterexample():
    # both matrices positive definite
    L = [[F(1), F(0)], [F(0), F(1, 10)]]
    S = [[F(2), F(1)], [F(1), F(1)]]
    for M in (L, S):
        assert M[0][0] > 0 and M[0][0] * M[1][1] - M[0][1] ** 2 > 0
    k = (L[0][1] + L[1][1]) * (L[0][0] + S[0][0]) - (L[0][0] + L[0][1]) * (L[0][1] + S[0][1])
    assert k == F(-7, 10)
    tc = theta_corr(L, S)
    assert tc == F(-10, 7)
    assert corr_parts(L, S, tc)[0] < 0 < corr_parts(L, S, F(1))[0]
    # the printed theta is the minimizer; the supremum a^2/B00 is approached and not attained
    grid = [F(j, 7) for j in range(-200, 201)] + [F(10) ** j for j in range(2, 8)]
    assert all(corr_key(L, S, tc) <= corr_key(L, S, t) for t in grid)
    sup = F(1) / 3
    assert all(corr_key(L, S, t) < sup for t in grid)
    assert sup - corr_key(L, S, F(10) ** 7) < F(1, 10**6)


def test_paper_estimates():
    # §5 estimates: k > 0, so (maxcorr) is the maximizer there
    L = [[F("0.576"), F("-0.896")], [F("-0.896"), F("4.329")]]
    S = [[F("4.020"), F("0.169")], [F("0.169"), F("0.811")]]
    B = [[L[i][j] + S[i][j] for j in range(2)] for i in range(2)]
    a, b = L[0][0] + L[0][1], L[0][1] + L[1][1]
    assert b * B[0][0] - a * B[0][1] > 0
    # Figure 3's ordering of the sampling variances: Delta_2 < ANA_corr < ANA_err.
    noise = lambda t: S[1][1] + 2 * t * S[0][1] + t**2 * S[0][0]
    tc, te = theta_corr(L, S), (L[0][0] - S[0][1]) / (L[0][0] + S[0][0])
    assert 0 < tc < te
    assert noise(F(0)) < noise(tc) < noise(te)


# ---------------------------------------------------------------------------- §4.1 Bayes


def inv2(B):
    det = B[0][0] * B[1][1] - B[0][1] * B[1][0]
    return [[B[1][1] / det, -B[0][1] / det], [-B[1][0] / det, B[0][0] / det]]


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def bayes(L, S):
    B = [[L[i][j] + S[i][j] for j in range(2)] for i in range(2)]
    Sh = mm(L, inv2(B))
    coef = [Sh[0][j] + Sh[1][j] for j in range(2)]
    IS = [[(1 if i == j else 0) - Sh[i][j] for j in range(2)] for i in range(2)]
    P = mm(IS, L)
    post = sum(P[i][j] for i in range(2) for j in range(2))
    lam = sum(L[i][j] for i in range(2) for j in range(2))
    sig = sum(S[i][j] for i in range(2) for j in range(2))
    uni = lam / (lam + sig) * sig
    return coef, post, uni


@pytest.mark.parametrize("seed", range(10))
def test_bayes(seed):
    rng = random.Random(seed)
    l11, l12, l22 = F(rng.randint(1, 5)), F(rng.randint(-1, 1)), F(rng.randint(1, 5))
    s11, s12, s22 = F(rng.randint(1, 5)), F(rng.randint(-1, 1)), F(rng.randint(1, 5))
    L = [[l11, l12], [l12, l22]]
    S = [[s11, s12], [s12, s22]]
    C = l11 * l22 + l11 * s22 + l22 * s11 + s11 * s22 - l12**2 - 2 * l12 * s12 - s12**2
    coef, post, uni = bayes(L, S)
    assert coef[0] == ((l11 + l12) * (l22 + s22) - (l12 + s12) * (l12 + l22)) / C
    assert coef[1] == ((l12 + l22) * (l11 + s11) - (l12 + s12) * (l11 + l12)) / C
    g = l11 * s12 + l11 * s22 - l12 * s11 + l12 * s22 - l22 * s11 - l22 * s12
    lam = l11 + 2 * l12 + l22
    sig = s11 + 2 * s12 + s22
    assert uni - post == g**2 / ((lam + sig) * C)
    assert (post == uni) == ((l11 + l12) * (s12 + s22) == (l12 + l22) * (s11 + s12))
    assert post <= uni


def test_bayes_strict_fails():
    I = [[F(1), F(0)], [F(0), F(1)]]
    _, post, uni = bayes(I, I)
    assert post == uni == 1
    # any Sigma proportional to Lambda gives equality
    L = [[F(2), F(1)], [F(1), F(3)]]
    S = [[F(6), F(3)], [F(3), F(9)]]
    _, post, uni = bayes(L, S)
    assert post == uni


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
