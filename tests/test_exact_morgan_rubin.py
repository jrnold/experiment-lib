"""Exact checks of Morgan and Rubin (2012), arXiv:1207.5625v1.

Mirrors of `ExperimentLib/Papers/MorganRubin/`: every assignment of a small population is
enumerated with `Fraction` arithmetic. The chi-squared identities are checked numerically.
"""

import random
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isclose

import mpmath as mp
import numpy as np
import pytest
from scipy import stats


def crd(n, k):
    return [tuple(int(i in s) for i in range(n)) for s in combinations(range(n), k)]


def mean(xs):
    xs = list(xs)
    return F(sum(xs)) / len(xs)


def cov(x, y):
    mx, my = mean(x), mean(y)
    return sum((a - mx) * (b - my) for a, b in zip(x, y, strict=True)) / F(len(x) - 1)


def est(y1, y0, w):
    return mean(a for a, t in zip(y1, w, strict=True) if t) - mean(
        b for b, t in zip(y0, w, strict=True) if not t
    )


def eff(n, k):
    return F(k * (n - k), n)


def solve2(s, d):
    """d' s^-1 d for a 2 by 2 matrix."""
    det = s[0][0] * s[1][1] - s[0][1] * s[1][0]
    return (s[1][1] * d[0] ** 2 - 2 * s[0][1] * d[0] * d[1] + s[0][0] * d[1] ** 2) / det


def distance(x, w):
    n, k = len(w), sum(w)
    s = [[cov(a, b) for b in x] for a in x]
    return eff(n, k) * solve2(s, [est(a, a, w) for a in x])


# --- Sections 1 and 2 ----------------------------------------------------------------------


def test_chance_of_an_imbalance():
    assert abs(1 - F(95, 100) ** 10 - F(4, 10)) < F(5, 1000)


def test_number_of_randomizations():
    assert [len(str(comb(n, n // 2))) - 1 for n in (30, 50, 100)] == [8, 14, 29]


def test_example_of_section_2_3():
    y1, y0, x = (1, 1, 0), (0, 0, 1), (0, 1, 2)
    ok = [w for w in product((0, 1), repeat=3) if 0 < sum(w) < 3 and est(x, x, w) == 0]
    assert ok == [(0, 1, 0), (1, 0, 1)]
    assert [est(y1, y0, w) for w in ok] == [F(1, 2), F(1, 2)]
    assert mean(y1) - mean(y0) == F(1, 3)


def test_theorem_2_1():
    rng = random.Random(1)
    for _ in range(20):
        x, y1, y0 = ([rng.randint(0, 5) for _ in range(6)] for _ in range(3))
        ok = [w for w in crd(6, 3) if abs(est(x, x, w)) <= 1]
        if ok:
            assert mean(est(y1, y0, w) for w in ok) == mean(y1) - mean(y0)


def test_one_half_is_not_enough():
    laws = [((1, 0, 0, 0), F(1, 4))]
    laws += [(w, F(1, 6)) for w in ((0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1))]
    laws += [(w, F(1, 12)) for w in ((1, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1))]
    assert sum(p for _, p in laws) == 1
    assert all(sum(p * w[i] for w, p in laws) == F(1, 2) for i in range(4))
    y = (1, 0, 0, 0)
    assert sum(p * est(y, y, w) for w, p in laws) == F(1, 12)


def test_merged_groups():
    """Three groups of two units, a symmetric criterion, and groups 0 and 1 merged."""
    x, y1, y0 = (0, 1, 3, 4, 6, 9), (2, 0, 1, 5, 3, 3), (1, 1, 0, 2, 7, 0)
    gs = [g for g in product(range(3), repeat=6) if all(g.count(k) == 2 for k in range(3))]

    def spread(g):
        ms = [mean(a for a, h in zip(x, g, strict=True) if h == k) for k in range(3)]
        return max(ms) - min(ms)

    ok = [g for g in gs if spread(g) <= 3]
    assert 0 < len(ok) < len(gs)
    got = mean(est(y1, y0, tuple(int(h < 2) for h in g)) for g in ok)
    assert got == mean(y1) - mean(y0)


@pytest.mark.parametrize("m", [1, 2, 3])
def test_additivity_is_not_conservative(m):
    n = 4 * m
    y1, y0 = [1 if i < 2 * m else -1 for i in range(n)], [0] * n
    actual = mean(est(y1, y0, w) ** 2 for w in crd(n, m))
    assert actual == F(3, n - 1)
    for w in crd(n, m):
        filled = [a if t else b for a, b, t in zip(y1, y0, w, strict=True)]
        assert cov(filled, filled) / eff(n, m) <= F(4, 9) * actual


def test_additivity_is_conservative_for_equal_groups():
    rng = random.Random(2)
    for _ in range(20):
        y1, y0 = ([rng.randint(-3, 3) for _ in range(6)] for _ in range(2))
        tau = mean(y1) - mean(y0)
        ws = crd(6, 3)
        actual = mean((est(y1, y0, w) - tau) ** 2 for w in ws)
        total = 0
        for w in ws:
            filled = [a - tau if t else b for a, b, t in zip(y1, y0, w, strict=True)]
            total += cov(filled, filled) / eff(6, 3)
        assert actual <= total / len(ws)


def pooled(y, w):
    n, k = len(y), sum(w)
    out = F(0)
    for arm in (0, 1):
        g = [a for a, t in zip(y, w, strict=True) if t == arm]
        out += sum((a - mean(g)) ** 2 for a in g)
    return out / (n - 2) / eff(n, k)


def test_estimated_standard_error():
    rng = random.Random(3)
    for _ in range(20):
        y, x = ([rng.randint(0, 6) for _ in range(6)] for _ in range(2))
        base = cov(y, y) / eff(6, 3)
        ws = crd(6, 3)
        assert mean(pooled(y, w) for w in ws) == base
        ok = [w for w in ws if abs(est(x, x, w)) <= 1]
        if ok:
            actual = mean(est(y, y, w) ** 2 for w in ok)
            expected = mean(pooled(y, w) for w in ok)
            assert expected == (5 * base - actual) / 4
            assert (expected > base) == (actual < base)


# --- Section 3 -----------------------------------------------------------------------------


def test_covariance_of_the_difference():
    x = ((0, 1, 3, 4, 9), (2, 2, 0, 1, 7))
    for k in (1, 2, 3):
        for a, b in product(x, x):
            got = mean(est(a, a, w) * est(b, b, w) for w in crd(5, k))
            assert got == cov(a, b) / eff(5, k)


def v(k, a):
    return stats.chi2.cdf(a, k + 2) / stats.chi2.cdf(a, k)


def test_factor():
    for k, a in product((1, 2, 5, 10), (0.1, 1.0, 7.5)):
        g = mp.gammainc(k / 2 + 1, 0, a / 2) / mp.gammainc(k / 2, 0, a / 2)
        assert isclose(v(k, a), 2 / k * g, rel_tol=1e-9)
        assert 0 < v(k, a) < 1
        f = lambda y, k=k: y ** (k / 2) * mp.exp(-y / 2) / 2 ** (k / 2) / mp.gamma(k / 2)
        m = float(mp.quad(f, [0, a / 8, a / 2, a])) / stats.chi2.cdf(a, k)
        assert isclose(m, k * v(k, a), rel_tol=1e-3)


def test_monotonicity():
    ps = np.linspace(0.01, 0.95, 20)
    grid = np.array([[v(k, stats.chi2.ppf(p, k)) for p in ps] for k in range(1, 12)])
    assert (np.diff(grid, axis=0) > 0).all()
    assert (np.diff(grid, axis=1) > 0).all()


def test_singular_covariance():
    """Three copies of one covariate: M is the square of a standard normal variable."""
    for a in (0.5, 1.0, 3.0):
        r = stats.norm.cdf(a**0.5) - stats.norm.cdf(-(a**0.5))
        second = 1 - 2 * a**0.5 * stats.norm.pdf(a**0.5) / r
        assert isclose(second, v(1, a), rel_tol=1e-9)
        assert v(3, a) < v(1, a)


@pytest.mark.parametrize(("n", "k"), [(6, 5), (6, 6), (8, 20), (10, 12)])
def test_pseudo_inverse_gives_a_constant_distance(n, k):
    """With covariates in general position and k >= n - 1, M = n - 1 for every assignment."""
    x = np.random.default_rng(1).normal(size=(n, k))
    pinv = np.linalg.pinv(np.cov(x, rowvar=False), rcond=1e-9)
    for m in (2, n // 2):
        for treated in combinations(range(n), m):
            w = np.isin(np.arange(n), treated)
            d = x[w].mean(axis=0) - x[~w].mean(axis=0)
            assert m * (n - m) / n * d @ pinv @ d == pytest.approx(n - 1, rel=1e-6)


def test_mahalanobis_can_increase_a_variance():
    x = ((1, 0, 0, -1), (1, -1, -1, 1))
    ws = crd(4, 2)
    ok = [w for w in ws if distance(x, w) <= 2]
    assert len(ok) == 4
    assert mean(est(x[0], x[0], w) for w in ok) == 0
    assert mean(est(x[0], x[0], w) ** 2 for w in ws) == F(2, 3)
    assert mean(est(x[0], x[0], w) ** 2 for w in ok) == 1


def test_regression_adjustment():
    """The variance factor of the adjusted estimator is 1 + M / (n - 1 - M)."""
    rng = np.random.default_rng(4)
    for _ in range(10):
        n, k = 12, 5
        x = rng.normal(size=(n, 2))
        w = np.zeros(n)
        w[rng.permutation(n)[:k]] = 1
        z = np.column_stack([np.ones(n), x, w])
        factor = np.linalg.inv(z.T @ z)[3, 3] * k * (n - k) / n
        d = x[w == 1].mean(axis=0) - x[w == 0].mean(axis=0)
        m = k * (n - k) / n * d @ np.linalg.solve(np.cov(x.T), d)
        assert isclose(factor, 1 + m / (n - 1 - m), rel_tol=1e-9)
        assert factor > 1 + m / n


# --- Sections 4 and 5, and the appendix ----------------------------------------------------


def test_calipers_can_increase_a_variance():
    x1, x2 = (2, 3, 2, 1), (4, 3, 4, 1)
    ws = crd(4, 2)
    pairs = [(est(x1, x1, w), est(x2, x2, w)) for w in ws]
    ok = [(a, b) for a, b in pairs if abs(a) <= F(1, 2) and abs(b) <= 2]
    assert mean((a - b) ** 2 for a, b in pairs) == F(4, 3)
    assert mean((a - b) ** 2 for a, b in ok) == 4
    assert sum(a - b for a, b in ok) == 0


def test_calipers_change_the_correlation():
    """Covariates (z0 + z1, z0), a bound on the second difference only."""
    for c in (0.25, 0.5, 1.0):
        p = 2 * stats.norm.cdf(c) - 1
        s = 1 - 2 * c * stats.norm.pdf(c) / p
        assert s < c**2
        assert s / (s + 1) < 1 / 2


def test_affine_invariance():
    x = ((0, 1, 3, 4, 9), (2, 2, 0, 1, 7))
    y = (
        [5 + 2 * a - b for a, b in zip(*x, strict=True)],
        [-1 + 3 * a + 4 * b for a, b in zip(*x, strict=True)],
    )
    assert all(distance(x, w) == distance(y, w) for w in crd(5, 2))


def test_two_group_statistics():
    rng = np.random.default_rng(5)
    n, k = 10, 4
    x = rng.normal(size=(n, 3))
    w = np.arange(n) < k
    d = x[w].mean(axis=0) - x[~w].mean(axis=0)
    q = k * (n - k) / n
    total = (n - 1) * np.cov(x.T)
    h = q * np.outer(d, d)
    e = total - h
    t = q * d @ np.linalg.solve(np.cov(x.T), d) / (n - 1)
    assert isclose(np.linalg.det(e) / np.linalg.det(total), 1 - t)
    assert isclose(np.trace(h @ np.linalg.inv(total)), t)
    assert isclose(np.trace(h @ np.linalg.inv(e)), t / (1 - t))
    assert isclose(max(np.linalg.eigvals(np.linalg.solve(e, h)).real), t / (1 - t))


def test_discarding_units():
    """10 treated and 30 control units: the bound on R^2 is 1/3."""
    m, size = 10, 30
    bound = F(size - m, 2 * size)
    assert bound == F(1, 3)
    full = 1 / F(m * size, m + size)
    small = stats.chi2.ppf(0.001, 1)
    for r2, better in ((0.40, True), (0.30, False)):
        after = (1 - (1 - v(1, small)) * r2) / (m / 2)
        assert (after < full) == better


def test_squares_are_negatively_correlated():
    """In the disc of radius sqrt(a), E[Z1^2 Z2^2] < E[Z1^2]^2."""
    for a in (0.5, 2.0, 6.0):
        p = stats.chi2.cdf(a, 2)
        m1 = mp.quad(lambda y: y * mp.exp(-y / 2) / 2, [0, a]) / p / 2
        m2 = mp.quad(lambda y: y**2 * mp.exp(-y / 2) / 2, [0, a]) / p / 8
        assert m2 < m1**2
