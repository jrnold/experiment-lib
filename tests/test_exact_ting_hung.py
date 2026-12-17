"""Exact-arithmetic mirror of ExperimentLib/Papers/TingHung.

Ting and Hung, "On the Limits of Regression Adjustment" (arXiv:2311.17858v1). With the
correlation matrix of (X, Y_pre, Y_post) written [[1, s, t], [s, 1, r], [t, r, 1]]
(sigma = s, tau = t, rho = r), Theorem 1 says (1 - t^2)/(1 - r^2) >= 1/(1 + r) when X is the best
covariate and t <= s. The tests check, with Fractions:

* the four-user population of Examples.lean has the stated moments;
* the test point used in `IsBestCorr.foc` is feasible and gives d^2 (K + c) <= 0;
* the printed Lagrangian gives rho = -sigma tau, the true one rho = sigma tau;
* Theorem 1 on a grid of best configurations, with equality at sigma = tau;
* the sign-free counterexample (sigma, tau, rho) = (-3/5, -4/5, 12/25), with a brute-force check
  that X maximizes the squared correlation but not the signed one;
* the 29% figure: 1 - 1/sqrt 2 > 0.29, and sigma = tau = 220/221 exceeds 29%.
"""

from fractions import Fraction as F
from itertools import product

import mpmath

E1 = [1, 1, -1, -1]
E2 = [1, -1, 1, -1]
E3 = [1, -1, -1, 1]


def mean(v):
    return F(sum(v), len(v))


def cov(u, v):
    mu, mv = mean(u), mean(v)
    return mean([(a - mu) * (b - mv) for a, b in zip(u, v)])


def population(t, s, sig, w):
    x = [t * a + s * b for a, b in zip(E1, E2)]
    pre = [sig * t * a + sig * s * b + w * c for a, b, c in zip(E1, E2, E3)]
    return x, pre, list(E1)


def quadvar(sig, a, b):
    return a * a + b * b + 2 * a * b * sig


def theorem_holds(t, r):
    return F(1) / (1 + r) <= (1 - t * t) / (1 - r * r)


def test_population_moments():
    for t, s, sig, w in [
        (F(3, 5), F(4, 5), F(3, 5), F(4, 5)),
        (F(-4, 5), F(3, 5), F(-3, 5), F(4, 5)),
        (F(220, 221), F(21, 221), F(220, 221), F(21, 221)),
    ]:
        x, pre, post = population(t, s, sig, w)
        assert cov(x, x) == 1 and cov(pre, pre) == 1 and cov(post, post) == 1
        assert cov(x, pre) == sig
        assert cov(x, post) == t
        assert cov(pre, post) == sig * t
        # var(aX + bY_pre) = quadVar(sigma, a, b) for unit variances
        for a, b in [(F(2), F(-3)), (F(1, 2), F(5, 7))]:
            z = [a * p + b * q for p, q in zip(x, pre)]
            assert cov(z, z) == quadvar(sig, a, b)


def test_foc_test_point():
    vals = [F(-3, 2), F(-1, 3), F(0), F(2, 5), F(1), F(7, 4)]
    for sig, t, r in product(vals, repeat=3):
        d = r - sig * t
        if d == 0:
            continue
        c = r * sig - t
        k = 1 + c * c + 4 * sig * sig * d * d
        e = k * k + 2 * sig * d * k + d * d
        assert e > 0 and k + c > 0
        a = (k * k - d * d) / e
        b = 2 * d * (k + sig * d) / e
        assert quadvar(sig, a, b) == 1
        # the objective at the test point exceeds tau by 2 d^2 (K + c)/E > 0
        assert a * t + b * r - t == 2 * d * d * (k + c) / e
        assert a * t + b * r > t


def test_lagrangian_signs():
    for sig, t in product([F(-1, 2), F(1, 3), F(3, 4)], [F(-2, 5), F(1, 2)]):
        lam = t / 2
        # printed: d/db [b r - lam (a^2 + b^2 - 2 a b sig - 1)] at (1, 0) = r + 2 sig lam
        assert -(2 * sig * lam) == -(sig * t)  # so r = -sig tau
        # true: d/db [b r - lam (a^2 + b^2 + 2 a b sig - 1)] at (1, 0) = r - 2 sig lam
        assert 2 * sig * lam == sig * t


def test_theorem_1_grid():
    grid = [F(i, 20) for i in range(0, 21)]
    for sig, t in product(grid, grid):
        if t > sig:
            continue
        r = sig * t
        if r >= 1:
            continue
        assert t * t <= r
        assert theorem_holds(t, r)
        if sig == t:
            assert (1 - t * t) / (1 - r * r) == F(1) / (1 + r)


def test_sign_counterexample():
    sig, t, r = F(-3, 5), F(-4, 5), F(12, 25)
    assert r == sig * t and t <= sig and 0 <= r < 1
    assert (1 - t * t) / (1 - r * r) == F(225, 481)
    assert F(1) / (1 + r) == F(25, 37)
    assert not theorem_holds(t, r)
    # first-order conditions hold with lambda = tau / 2, but tau^2 > sigma tau
    assert t * t > sig * t
    # X maximizes the squared correlation over the span, not the signed one
    coords = [F(i, 4) for i in range(-8, 9)]
    for a, b in product(coords, coords):
        q = quadvar(sig, a, b)
        if q <= 0:
            continue
        num = a * t + b * r
        assert num * num <= t * t * q
    assert quadvar(sig, -1, 0) == 1 and -t > t


def test_ci_width_29():
    bound = 1 - 1 / mpmath.sqrt(2)
    assert mpmath.mpf("0.29") < bound < mpmath.mpf("0.293")
    t = F(220, 221)
    r = t * t
    ratio = (1 - t * t) / (1 - r * r)
    assert ratio == F(1) / (1 + r)
    # sqrt(ratio) < 0.71, so the width falls by more than 29%
    assert ratio < F(71, 100) ** 2
    assert 1 - mpmath.sqrt(mpmath.mpf(ratio.numerator) / ratio.denominator) > mpmath.mpf("0.29")
