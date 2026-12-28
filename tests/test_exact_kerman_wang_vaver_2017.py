"""Exact checks for Kerman, Wang, and Vaver (2017), time-based regression for geo experiments.

Mirrors `ExperimentLib/Papers/KermanWangVaver/` and the findings in
`docs/notes/kerman-wang-vaver-2017-proof-check.md`. Arithmetic is exact (`Fraction`) except
where a square root is unavoidable; there squares are compared instead.
"""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction as F


def inv2(m):
    (a, b), (c, d) = m
    det = a * d - b * c
    return [[d / det, -b / det], [-c / det, a / det]]


def gram(x):
    n = len(x)
    return [[F(n), sum(x)], [sum(x), sum(v * v for v in x)]]


def closed_form_v(x):
    n = F(len(x))
    mean = sum(x) / n
    mean_sq = sum(v * v for v in x) / n
    var = mean_sq - mean**2
    k = 1 / (n * var)
    return [[k * mean_sq, -k * mean], [-k * mean, k]], mean, var


def quad(v, a):
    return v[0][0] + 2 * a * v[0][1] + v[1][1] * a * a


def rand_series(rng, n):
    return [F(rng.randint(-20, 40), rng.randint(1, 5)) for _ in range(n)]


def test_eq9_closed_form_and_prediction_identity():
    rng = random.Random(1)
    for _ in range(50):
        n = rng.randint(3, 9)
        x = rand_series(rng, n)
        v_direct = inv2(gram(x))
        v_closed, mean, var = closed_form_v(x)
        if var == 0:
            continue
        assert v_direct == v_closed
        a = F(rng.randint(-30, 30), 7)
        assert quad(v_direct, a) == (1 / F(n)) * (1 + (a - mean) ** 2 / var)
        assert quad(v_direct, a) >= 1 / F(n)


def test_eq5_eq6_rearrangement():
    rng = random.Random(2)
    for _ in range(50):
        v = [
            [F(rng.randint(1, 9)), F(rng.randint(-3, 3))],
            [None, F(rng.randint(1, 9))],
        ]
        v[1][0] = v[0][1]
        T = F(rng.randint(1, 12))
        sigma2 = F(rng.randint(1, 9), rng.randint(1, 4))
        xbar = F(rng.randint(-10, 10), 3)
        S = T * xbar
        eq5 = (
            T**2 * sigma2 * v[0][0]
            + sigma2 * v[1][1] * S**2
            + 2 * T * sigma2 * v[0][1] * S
            + T * sigma2
        )
        # (6) squared: T^2 sigma^2 (v_a + 2 xbar v_ab + v_b xbar^2 + 1/T)
        assert eq5 == T**2 * sigma2 * (quad(v, xbar) + 1 / T)


def test_eq5_against_exact_discrete_posterior():
    """Var(Delta) by enumeration for a discrete law with the moments of the reading."""
    # alpha, beta correlated two-point law; eps independent symmetric two-point.
    pts_ab = [((F(1), F(2)), F(1, 2)), ((F(3), F(5)), F(1, 2))]
    sigma = F(1, 2)
    T = 3
    x = [F(2), F(5), F(-1)]
    y = [F(7), F(1), F(4)]
    eps_vals = [(-sigma, F(1, 2)), (sigma, F(1, 2))]
    mean = 0
    second = 0
    for (a, b), pab in pts_ab:
        for eps in itertools.product(eps_vals, repeat=T):
            p = pab
            for _, pe in eps:
                p *= pe
            delta = sum(y[t] - (a + b * x[t] + eps[t][0]) for t in range(T))
            mean += p * delta
            second += p * delta * delta
    var = second - mean**2
    ea = sum(p * a for (a, _), p in pts_ab)
    eb = sum(p * b for (_, b), p in pts_ab)
    va = sum(p * (a - ea) ** 2 for (a, _), p in pts_ab)
    vb = sum(p * (b - eb) ** 2 for (_, b), p in pts_ab)
    cab = sum(p * (a - ea) * (b - eb) for (a, b), p in pts_ab)
    S = sum(x)
    assert mean == sum(y) - (T * ea + S * eb)  # Equation (3)
    assert mean == T * (sum(y) / T - ea - S / T * eb)  # Equation (4)
    assert var == T**2 * va + vb * S**2 + 2 * T * cab * S + T * sigma**2  # Equation (5)


def test_eq2_sign():
    # One test point with eps* = 1: printed form differs by 2 * sum(eps*).
    y, a, b, x, e = F(0), F(0), F(0), F(0), F(1)
    correct = y - (a + b * x + e)
    printed = y - (a + b * x) + e
    assert correct != printed


def test_eq10_excess_rate():
    rng = random.Random(3)
    for _ in range(30):
        n = rng.randint(4, 40)
        x = rand_series(rng, n)
        v, mean, var = closed_form_v(x)
        if var == 0:
            continue
        T = rng.randint(1, 10)
        a = F(rng.randint(-20, 20), 3)
        s, cbar = 1.7, 2.3
        q = float(quad(v, a))
        scale = s / cbar * math.sqrt(q + 1 / T)
        floor = s / (cbar * math.sqrt(T))
        bound = s / cbar * math.sqrt(T) * float((1 + (a - mean) ** 2 / var) / (2 * n))
        assert 0 <= scale - floor <= bound + 1e-12
        # Equation (10) identity
        alt = (
            s
            / (cbar * math.sqrt(T))
            * math.sqrt(1 + T / n * float(1 + (a - mean) ** 2 / var))
        )
        assert math.isclose(scale, alt, rel_tol=1e-12)


def test_eq12_grows_linearly_not_sqrt():
    rng = random.Random(4)
    x = rand_series(rng, 8)  # 8 pretest weeks, as in Section 4.3
    v, mean, var = closed_form_v(x)
    assert var != 0
    q = quad(v, mean)  # x_bar_T -> x_bar_n, the smallest Q
    assert q == F(1, 8)
    s, C = F(1), F(1)

    def scale12_sq(T):
        return (s * T / C) ** 2 * (q + F(1, T))

    # (12)^2 / T^2 -> (s/C)^2 Q > 0 (linear growth), (12)^2 / T -> infinity.
    for T in [10, 100, 1000, 10**6]:
        assert scale12_sq(T) / T**2 - (s / C) ** 2 * q == (s / C) ** 2 / T
        assert scale12_sq(T) / T == (s / C) ** 2 * (q * T + 1)
    # In the paper's example, T = 5 (4 + 1 weeks): T Q = 5/8 is not small.
    assert 5 * q == F(5, 8)


def ols_resid(x, y):
    v = inv2(gram(x))
    xty = [sum(y), sum(a * b for a, b in zip(x, y))]
    beta = [v[0][0] * xty[0] + v[0][1] * xty[1], v[1][0] * xty[0] + v[1][1] * xty[1]]
    return [yi - (beta[0] + beta[1] * xi) for xi, yi in zip(x, y)]


def test_section96_rescaling():
    rng = random.Random(5)
    for _ in range(30):
        n = rng.randint(4, 9)
        x = rand_series(rng, n)
        y = rand_series(rng, n)
        v, _, var = closed_form_v(x)
        if var == 0:
            continue
        k = F(rng.randint(1, 9), rng.randint(1, 9))
        xk = [k * xi for xi in x]
        vk = inv2(gram(xk))
        assert vk[0][0] == v[0][0]
        assert vk[0][1] == v[0][1] / k
        assert vk[1][1] == v[1][1] / k**2
        a = F(rng.randint(-9, 9), 2)
        assert quad(vk, k * a) == quad(v, a)
        assert ols_resid(xk, y) == ols_resid(x, y)
        ky = F(rng.randint(1, 9), 4)
        assert ols_resid(x, [ky * yi for yi in y]) == [ky * r for r in ols_resid(x, y)]


def test_section51_correlation_and_cv():
    """Exact moments under independent two-point laws for W, Z_i, Z_j."""
    cw, cz = F(3, 10), F(2, 5)
    m1, m2 = F(1, 3), F(2, 3)
    law_w = [(1 - cw, F(1, 2)), (1 + cw, F(1, 2))]
    law_z = [(1 - cz, F(1, 2)), (1 + cz, F(1, 2))]
    e1 = e2 = e11 = e22 = e12 = F(0)
    for (w, pw), (z1, p1), (z2, p2) in itertools.product(law_w, law_z, law_z):
        p = pw * p1 * p2
        y1 = m1 * (F(1, 2) * w + F(1, 2) * z1)
        y2 = m2 * (F(1, 2) * w + F(1, 2) * z2)
        e1 += p * y1
        e2 += p * y2
        e11 += p * y1 * y1
        e22 += p * y2 * y2
        e12 += p * y1 * y2
    var1, var2, cov = e11 - e1**2, e22 - e2**2, e12 - e1 * e2
    c2 = cw**2 + cz**2
    assert e1 == m1 and e2 == m2
    assert var1 == m1**2 * c2 / 4
    assert cov == m1 * m2 * cw**2 / 4
    assert cov**2 / (var1 * var2) == (cw**2 / c2) ** 2  # correlation, squared
    assert var1 / e1**2 == c2 / 4  # CV^2 = (c/2)^2, not c^2
    assert var1 / e1**2 != c2
    # cv facets 0.15, 0.25, 0.5 are actual CVs 0.075, 0.125, 0.25
    assert [c / 2 for c in (F(15, 100), F(25, 100), F(1, 2))] == [
        F(75, 1000),
        F(125, 1000),
        F(1, 4),
    ]


def window(T, N, i):
    return [(i + k) % T for k in range(N)]


def test_section41_windows():
    T, N = 10, 4
    seqs = [tuple(window(T, N, i)) for i in range(T)]
    assert len(set(seqs)) == T
    # D_{T-1} in 1-based days is {T-1, T, 1, ..., N-2}
    d = [v + 1 for v in window(T, N, T - 2)]
    assert d == [T - 1, T] + list(range(1, N - 1))
    # As day sets, all windows coincide when N >= T.
    for N2 in (T, T + 3):
        assert all(set(window(T, N2, i)) == set(range(T)) for i in range(T))


def test_section42_quantile_scaling():
    rng = random.Random(6)
    draws = [(F(rng.randint(1, 50)), F(rng.randint(1, 20))) for _ in range(200)]
    f = F(5, 2)
    for u in [F(1), F(2), F(7, 3)]:
        a = sum(1 for r, c in draws if r / c < u)
        b = sum(1 for r, c in draws if r / (f * c) < u / f)
        assert a == b


def test_section43_arithmetic():
    assert F(1, 2) * 22000 / 20000 == F(55, 100)
    assert 20000 * F(55, 100) == 11000
    assert 18273 * F(62, 100) == F(1132926, 100)
    ratio = 18273 * F(62, 100) / 11000
    assert F(1029, 1000) < ratio < F(103, 100)


def test_section42_scale_in_spend():
    """Equation (8) with f * cbar in place of cbar is (8) divided by f (squares compared)."""
    rng = random.Random(7)
    for _ in range(30):
        q = F(rng.randint(1, 9), rng.randint(1, 9))
        s, cbar, f, T = (F(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(4))
        assert (s / (f * cbar)) ** 2 * (q + 1 / T) == (s / cbar) ** 2 * (
            q + 1 / T
        ) / f**2


def test_section96_larger_treatment_group():
    """A larger treatment group raises (8) at fixed cost, and leaves it fixed at cost * k."""
    rng = random.Random(8)
    checked = 0
    for _ in range(30):
        n = rng.randint(4, 9)
        x, y = rand_series(rng, n), rand_series(rng, n)
        v, _, var = closed_form_v(x)
        if var == 0:
            continue
        a, T, cbar, k = F(rng.randint(-9, 9)), F(5), F(2), F(rng.randint(2, 9))

        def scale_sq(ys, c, x=x, n=n, v=v, a=a, T=T):
            s2 = sum(r * r for r in ols_resid(x, ys)) / (n - 2)
            return s2 / c**2 * (quad(v, a) + 1 / T)

        ky = [k * yi for yi in y]
        assert scale_sq(ky, cbar) == k**2 * scale_sq(y, cbar)
        assert scale_sq(ky, k * cbar) == scale_sq(y, cbar)
        if scale_sq(y, cbar) > 0:
            assert scale_sq(ky, cbar) > scale_sq(y, cbar)
            checked += 1
    assert checked > 10


def test_section95_width_can_fall_when_the_mean_moves():
    """(C/s)^2 (12)^2 = T^2 Q_T + T need not increase in T while x_bar_T moves."""
    x = [F(99), F(101)] * 4  # n = 8, mean 100, variance 1
    v, mean, var = closed_form_v(x)
    assert (mean, var) == (100, 1)
    test_period = [F(110), F(90)]

    def width_sq(T):
        return T**2 * quad(v, sum(test_period[:T]) / T) + T

    assert width_sq(1) == F(109, 8)  # 13.625
    assert width_sq(2) == F(5, 2)
    # With x_bar_T fixed it increases.
    fixed = [T**2 * quad(v, F(100)) + T for T in range(1, 9)]
    assert fixed == sorted(fixed)


def test_section97_deming_slope_free_of_the_correlation():
    """At d = Var(y)/Var(x) the Deming slope is sign(s_xy) (Var(y)/Var(x))^(1/2)."""
    rng = random.Random(9)
    for _ in range(50):
        # Var(x) = p^2 and Var(y) = q^2, so that every square root is rational.
        p, q = F(rng.randint(1, 9), 2), F(rng.randint(1, 9), 3)
        sxx, syy = p**2, q**2
        for rho in (F(9, 10), F(1, 2), F(1, 10**6), F(-1, 10**6), F(-1, 2)):
            sxy = rho * p * q
            d = syy / sxx
            assert syy - d * sxx == 0
            root = 2 * (q / p) * abs(sxy)
            assert root**2 == (syy - d * sxx) ** 2 + 4 * d * sxy**2
            slope = (syy - d * sxx + root) / (2 * sxy)
            assert slope == (q / p if rho > 0 else -q / p)


def test_section91_t_moments():
    """The second moment of t with n - 2 degrees of freedom: divergent at n = 4, finite at 5."""
    from scipy import integrate, stats

    def shell(nu, r):  # the integral of x^2 over r < x < 2r
        return integrate.quad(lambda u: u * u * stats.t.pdf(u, nu), r, 2 * r)[0]

    # nu = 2 (n = 4): each doubling adds the same amount, so the integral diverges like log r.
    assert math.isclose(shell(2, 1e4), shell(2, 1e3), rel_tol=1e-3)
    # nu = 3 (n = 5): each doubling adds half as much, a convergent geometric tail.
    assert math.isclose(shell(3, 2e3) / shell(3, 1e3), 0.5, rel_tol=1e-3)
    assert math.isclose(stats.t.var(3), 3.0)
