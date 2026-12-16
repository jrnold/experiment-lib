"""Exact-arithmetic mirror of Vaver and Koehler (2011), "Measuring Ad Effectiveness Using Geo
Experiments". See docs/notes/vaver-koehler-2011-proof-check.md.

Checks, with Fraction arithmetic:
- Equation (4) with unweighted means equals the (beta_2, beta_2) entry of (X^T W X)^{-1} for the
  design [1, y0, delta] when w_i = 1/y_{i,0};
- Equation (12): with those weights, the var(beta_2) and covariance entries match, the var(beta_1)
  entry does not (15/32 against 11/32), and the centered fit's beta_1 is the same estimator, whose
  exact variance is 15/32;
- with other weights, Equation (4) differs (46/39 against 20/17) and is never larger;
- Equations (8), (13), (14), (6), the rank-and-group assignment, and the Section 4 arithmetic.
"""

import itertools
import random
from fractions import Fraction as F


def inv(m):
    n = len(m)
    a = [[F(x) for x in row] + [F(int(i == j)) for j in range(n)] for i, row in enumerate(m)]
    for c in range(n):
        p = next(r for r in range(c, n) if a[r][c] != 0)
        a[c], a[p] = a[p], a[c]
        pv = a[c][c]
        a[c] = [x / pv for x in a[c]]
        for r in range(n):
            if r != c and a[r][c] != 0:
                f = a[r][c]
                a[r] = [x - f * y for x, y in zip(a[r], a[c])]
    return [row[n:] for row in a]


def gram(cols, w):
    return [[sum(wi * a * b for wi, a, b in zip(w, ca, cb)) for cb in cols] for ca in cols]


def mean(v):
    return F(sum(v), len(v))


def cross(w, a, b, ca, cb):
    return sum(wi * (ai - ca) * (bi - cb) for wi, ai, bi in zip(w, a, b))


def eq4(sigma2, w, y0, d):
    ya, da = mean(y0), mean(d)
    sxx, sdd, sxd = cross(w, y0, y0, ya, ya), cross(w, d, d, da, da), cross(w, y0, d, ya, da)
    rho2 = sxd**2 / (sxx * sdd)
    return sigma2 / ((1 - rho2) * sdd)


def full_inv(w, y0, d):
    return inv(gram([[1] * len(y0), y0, d], w))


def centered_inv(w, y0, d):
    ya, da = mean(y0), mean(d)
    return inv(gram([[v - ya for v in y0], [v - da for v in d]], w))


def wls_coef(cols, w, y):
    g = inv(gram(cols, w))
    xty = [sum(wi * c * yi for wi, c, yi in zip(w, col, y)) for col in cols]
    return [sum(g[r][k] * xty[k] for k in range(len(cols))) for r in range(len(cols))]


def wls_coef_weights(cols, w, row):
    """Coefficient vector c with beta_hat[row] = sum_i c_i y_i."""
    g = inv(gram(cols, w))
    n = len(w)
    return [sum(g[row][k] * w[i] * cols[k][i] for k in range(len(cols))) for i in range(n)]


Y0 = [F(1), F(1), F(2), F(4)]
D = [F(1), F(0), F(1), F(0)]


def random_instance(rng, n=6):
    y0 = [F(rng.randint(1, 40), rng.randint(1, 5)) for _ in range(n)]
    d = [F(rng.randint(-10, 10), rng.randint(1, 4)) if i < n // 2 else F(0) for i in range(n)]
    return y0, d


def test_eq4_exact_for_paper_weights():
    rng = random.Random(1)
    for _ in range(30):
        y0, d = random_instance(rng)
        if len(set(y0)) < 2:
            continue
        w = [1 / v for v in y0]
        assert eq4(F(1), w, y0, d) == full_inv(w, y0, d)[2][2]


def test_eq12_entries_paper_weights():
    w = [1 / v for v in Y0]
    full, cen = full_inv(w, Y0, D), centered_inv(w, Y0, D)
    assert full[2][2] == cen[1][1] == F(3, 2)
    assert full[1][2] == cen[0][1] == F(1, 8)
    assert full[1][1] == F(15, 32)
    assert cen[0][0] == F(11, 32)


def test_eq12_centered_fit_same_estimator():
    w = [1 / v for v in Y0]
    one = [F(1)] * 4
    ya, da = mean(Y0), mean(D)
    cen = [[v - ya for v in Y0], [v - da for v in D]]
    rng = random.Random(2)
    for _ in range(10):
        y1 = [F(rng.randint(-20, 20)) for _ in range(4)]
        y1c = [v - mean(y1) for v in y1]
        b_full = wls_coef([one, Y0, D], w, y1)
        b_cen = wls_coef(cen, w, y1c)
        assert b_full[1] == b_cen[0] and b_full[2] == b_cen[1]
    # beta_1 of the centered fit as a linear combination of y1 (centering included)
    c = wls_coef_weights(cen, w, 0)
    c_eff = [ci - sum(c) / 4 for ci in c]  # coefficient on y1_i of sum_k c_k (y1_k - ybar1)
    var = sum(ci**2 / wi for ci, wi in zip(c_eff, w))
    assert var == F(15, 32)


def test_eq4_general_weights():
    w = [F(1), F(1), F(1), F(2)]
    assert full_inv(w, Y0, D)[2][2] == F(46, 39)
    assert eq4(F(1), w, Y0, D) == F(20, 17)
    rng = random.Random(3)
    for _ in range(30):
        y0, d = random_instance(rng)
        if len(set(y0)) < 2:
            continue
        w = [F(rng.randint(1, 9), rng.randint(1, 3)) for _ in y0]
        assert eq4(F(1), w, y0, d) <= full_inv(w, y0, d)[2][2]


def test_eq8():
    rng = random.Random(4)
    y0 = [F(rng.randint(1, 9)) for _ in range(5)]
    d = [F(rng.randint(0, 3)) for _ in range(5)]
    eps = [F(rng.randint(-5, 5)) for _ in range(5)]
    b0, b1, b2 = F(2), F(3, 2), F(-1, 3)
    y1 = [b0 + b1 * a + b2 * b + e for a, b, e in zip(y0, d, eps)]
    for i in range(5):
        lhs = y1[i] - mean(y1)
        rhs = b1 * (y0[i] - mean(y0)) + b2 * (d[i] - mean(d))
        assert lhs == rhs + eps[i] - mean(eps)
    assert mean(eps) != 0


def test_eq13_eq14():
    w = [1 / v for v in Y0]
    ya, da = mean(Y0), mean(D)
    a = sum(wi * (v - ya) ** 2 for wi, v in zip(w, Y0))
    b = sum(wi * (v - da) ** 2 for wi, v in zip(w, D))
    c = sum(wi * (u - ya) * (v - da) for wi, u, v in zip(w, Y0, D))
    assert centered_inv(w, Y0, D)[1][1] == a / (a * b - c**2)
    rho2 = c**2 / (a * b)
    assert a * b * (1 - rho2) == a * b - c**2
    # printed (1 - rho)^2 at a = b = 1, rho = c = 1/2
    assert (1 - F(1, 2)) ** 2 != 1 - F(1, 4)


def test_eq6_allocation():
    y0 = [F(3), F(5), F(2), F(7)]
    t = {0, 2}
    delta = F(100)
    alloc = [delta * y0[i] / sum(y0[j] for j in t) if i in t else F(0) for i in range(4)]
    assert sum(alloc[i] for i in t) == delta
    alloc_all = [delta * y0[i] / sum(y0) if i in t else F(0) for i in range(4)]
    assert sum(alloc_all) != delta


def test_rank_group_assignment():
    groups, m = 3, 4
    choices = list(itertools.product(range(m), repeat=groups))
    for k in range(groups):
        for r in range(m):
            count = sum(1 for c in choices if c[k] == r)
            assert count * m == len(choices)
    assert all(len({(k, c[k]) for k in range(groups)}) * m == groups * m for c in choices)


def test_section4_arithmetic():
    cpic = 1 / F(1, 3)
    cpc = F(240, 100)
    assert cpic == 3
    assert (cpic - cpc) / cpic == F(1, 5)
    assert cpc / cpic == F(4, 5)
    spend = F(1000)
    assert (spend / cpic) / (spend / cpc) == cpc / cpic
