"""Exact checks for Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price Pacing
Equilibrium" (arXiv:2402.02303v6): the counterexamples and closed forms in
ExperimentLib/Papers/LiaoKroerBootstrap.
"""

import itertools
import math
import random
from fractions import Fraction as F

import pytest

HALF = F(1, 2)
BETA = (F(4, 5), F(4, 5))
BUDGET = (F(2, 5), F(3, 5))


def piecewise(f, knots, degree):
    """Integral over [knots[0], knots[-1]] of f, a polynomial of `degree` between knots."""
    total = F(0)
    for a, b in itertools.pairwise(sorted(set(knots))):
        xs = [a + (b - a) * F(i, degree) for i in range(degree + 1)]
        for i, xi in enumerate(xs):  # integrate the Lagrange interpolant
            poly = [F(1)]
            for j, xj in enumerate(xs):
                if j != i:
                    c = 1 / (xi - xj)
                    poly = [
                        c * ((poly[k - 1] if k else 0) - (xj * poly[k] if k < len(poly) else 0))
                        for k in range(len(poly) + 1)
                    ]
            total += f(xi) * sum(p * (b ** (k + 1) - a ** (k + 1)) / (k + 1) for k, p in enumerate(poly))
    return total


def second_diff(u, e):
    """The four-point cross difference of max(y1, 2 u y2) at BETA."""
    y1, y2 = BETA

    def f(s, t):
        return max(y1 + s * e, 2 * u * (y2 + t * e))

    return (f(1, 1) - f(1, -1) - f(-1, 1) + f(-1, -1)) / (4 * e * e)


def knots(e):
    y1, y2 = BETA
    ties = [(y1 + s * e) / (2 * (y2 + t * e)) for s in (1, -1) for t in (1, -1)]
    return [F(0), *ties, F(1)]


def moments(e):
    k = knots(e)
    return piecewise(lambda u: second_diff(u, e), k, 1), piecewise(
        lambda u: second_diff(u, e) ** 2, k, 2
    )


def mse(t, e):
    m1, m2 = moments(e)
    return (m1 + F(5, 8)) ** 2 + (m2 - m1**2) / t


def test_step_market_is_normalized_equilibrium():
    assert piecewise(lambda u: 2 * u, [F(0), F(1)], 1) == 1
    assert sum(BUDGET) == 1
    # buyer 1 wins below 1/2, buyer 2 above
    assert BETA[0] * HALF == BUDGET[0]
    assert piecewise(lambda u: BETA[1] * 2 * u, [HALF, F(1)], 1) == BUDGET[1]


@pytest.mark.parametrize("e", [F(1, 10), F(1, 20), F(1, 100)])
def test_mean_second_difference(e):
    assert moments(e)[0] == -F(2, 5) / (F(16, 25) - e**2)


@pytest.mark.parametrize("t", [1, 10, 10**4, 10**8])
@pytest.mark.parametrize("e", [F(1, 20), F(1, 50), F(1, 1000)])
def test_theorem_9_exact_order(t, e):
    rate = e**4 + 1 / (t * e)
    assert rate / 60 <= mse(t, e) <= 10 * rate
    assert mse(t, e) >= float(t) ** (-0.8) / 60


def test_printed_rate_and_step_fail():
    printed, steps = [], []
    for k in (8, 12, 16):
        t = 10**k
        e4, e5, e6 = (F(round(10 ** (k * (1 - q)) * 10**6), 10**6 * t) for q in (0.25, 0.2, 1 / 6))
        printed.append(float(mse(t, e4) / (e4**4 + 1 / (t * e4**2))))
        steps.append(float(mse(t, e5) / mse(t, e6)))
    assert printed == sorted(printed, reverse=True) and printed[-1] < 1e-3
    assert steps == sorted(steps, reverse=True)


def test_gradient_covariance():
    # buyer 1 wins half of the items at value one; one buyer with value 2 u
    assert HALF - HALF**2 == F(1, 4)
    assert piecewise(lambda u: 4 * u * u, [F(0), F(1)], 2) - 1 == F(1, 3)


def test_definition_6_two_equilibria():
    b, v, sigma = (HALF, HALF), ((1, 0), (1, 1)), HALF
    x1, p1 = ((1, 0), (0, 1)), (F(1), F(1))
    x2, p2 = ((F(2, 3), 0), (F(1, 3), 1)), (F(3, 2), HALF)

    def capped_value(i, p):  # fractional knapsack with 0 <= x <= 1
        money, value = b[i], F(0)
        for j in sorted(range(2), key=lambda j: -F(v[i][j]) / p[j]):
            if v[i][j]:
                q = min(F(1), money / (sigma * p[j]))
                money, value = money - sigma * q * p[j], value + q * v[i][j]
        return value

    betas = []
    for x, p in ((x1, p1), (x2, p2)):
        for j in range(2):
            assert sum(x[i][j] for i in range(2)) == 1
        for i in range(2):
            assert sigma * sum(x[i][j] * p[j] for j in range(2)) <= b[i]
            assert sum(x[i][j] * v[i][j] for j in range(2)) == capped_value(i, p)
        betas.append([b[i] / (sigma * sum(x[i][j] * v[i][j] for j in range(2))) for i in range(2)])
    assert betas == [[1, 1], [F(3, 2), F(3, 4)]]

    def dual(beta):
        top = sum(max(beta[i] * v[i][j] for i in range(2)) for j in range(2))
        return float(sigma * top) - sum(float(b[i]) * math.log(beta[i]) for i in range(2))

    assert dual(betas[0]) < dual(betas[1])


def test_claim_3_factor():
    for e in (1e-2, 1e-3):
        for q, lim in ((1.0, -0.5), (0.5, 0.0)):
            assert ((e - math.log1p(e)) - q * e * e) / e**2 == pytest.approx(lim, abs=e)


def solve(a, y):
    """Solve a linear system over the rationals."""
    n = len(a)
    m = [[F(c) for c in row] + [F(y[i])] for i, row in enumerate(a)]
    for i in range(n):
        piv = next(r for r in range(i, n) if m[r][i] != 0)
        m[i], m[piv] = m[piv], m[i]
        m[i] = [c / m[i][i] for c in m[i]]
        for r in range(n):
            if r != i:
                m[r] = [c - m[r][i] * d for c, d in zip(m[r], m[i], strict=True)]
    return [row[-1] for row in m]


def face(h, g, zero):
    free = [i for i in range(len(g)) if i not in zero]
    sol = solve([[h[i][j] for j in free] for i in free], [-g[i] for i in free]) if free else []
    out = [F(0)] * len(g)
    for i, s in zip(free, sol, strict=True):
        out[i] = s
    return out


def cone(h, g, weak):
    """Minimize g'x + x'Hx/2 subject to x_i <= 0 on `weak`: best feasible face."""

    def value(x):
        n = range(len(g))
        return sum(g[i] * x[i] for i in n) + HALF * sum(x[i] * h[i][j] * x[j] for i in n for j in n)

    faces = [face(h, g, set(s)) for r in range(len(weak) + 1) for s in itertools.combinations(weak, r)]
    return min((x for x in faces if all(x[i] <= 0 for i in weak)), key=value)


def test_examples_1_and_6():
    rng, hit = random.Random(0), set()
    for _ in range(300):
        a = [[rng.randint(-3, 3) for _ in range(3)] for _ in range(3)]
        h = [[sum(a[k][i] * a[k][j] for k in range(3)) + (i == j) for j in range(3)] for i in range(3)]
        g = [F(rng.randint(-6, 6)) for _ in range(3)]
        inv = [solve(h, [int(i == k) for i in range(3)]) for k in range(3)]
        y = [-sum(inv[i][j] * g[j] for j in range(3)) for i in range(3)]  # D Z

        def drop(a_, y=y, inv=inv):  # D_i (Z_i - rho_{ai} Z_a)
            return [y[i] - inv[a_][i] / inv[a_][a_] * y[a_] for i in range(3)]

        assert cone(h, g, (0,)) == (y if y[0] < 0 else drop(0))
        if y[0] < 0 and y[1] < 0:
            want, case = y, 0
        elif y[0] >= 0 and drop(0)[1] < 0:
            want, case = drop(0), 1
        elif y[1] >= 0 and drop(1)[0] < 0:
            want, case = drop(1), 2
        else:
            want, case = face(h, g, {0, 1}), 3
        hit.add(case)
        assert cone(h, g, (0, 1)) == want
    assert hit == {0, 1, 2, 3}


def test_equation_24_tie():
    h, g = [[1, 0], [0, 1]], [F(0), F(1)]
    faces = [face(h, g, set()), face(h, g, {0})]
    assert faces[0] == faces[1] == [0, -1]
    assert [sum(c) for c in zip(*faces, strict=True)] == [0, -2]


@pytest.mark.parametrize("t", [2, 3, 5])
def test_example_2_multinomial(t):
    draws = list(itertools.product(range(t), repeat=t))
    mean = F(sum(sum((d.count(j) - 1) ** 2 for j in range(t)) for d in draws), t * len(draws))
    assert mean == 1 - F(1, t)


def test_example_3_subsample():
    for t in (10, 100, 10**4):
        kept = t - t // 3
        w = F(t, kept)
        assert (kept * (w - 1) ** 2 + (t - kept)) / t == F(t - kept, kept)
    assert F(1, 3) / (1 - F(1, 3)) == HALF


def test_spike_weights():
    for r in (4, 10, 100):
        t, c = r * r, 2
        w = [F(1 + c * r)] + [1 - F(c * r, t - 1)] * (t - 1)
        assert min(w) >= 0 and sum(w) == t
        assert sum((x - 1) ** 2 for x in w) / t == c**2 * (1 + F(1, t - 1))
        assert w[0] ** 3 / t > c**3 * r  # third moment of one weight


def test_lemma_1_moving_dip():
    def dip(x):
        return F(int(x != 0))

    def moving(t, x):
        return min(F(1), t * abs(x - F(1, t)))

    for t in range(1, 50):
        assert moving(t, F(1, t)) == 0 == dip(F(0))
        assert all(dip(F(k, 200)) + moving(t, F(k, 200)) >= 1 for k in range(-200, 201))
        assert all(moving(t, F(-k, 50)) == 1 for k in range(51))  # the infimum over [-1, 0]


def test_support_covariance():
    # values (2, 0) and (0, 2), each on half of the items
    grads = [(2, 0), (0, 2)]
    cov = [[F(sum(g[i] * g[j] for g in grads), 2) - 1 for j in range(2)] for i in range(2)]
    assert cov == [[1, -1], [-1, 1]]


def multiplier(mean):
    return 1 / max(F(1), mean)


def test_one_buyer_multiplier_minimizes_dual():
    for mean in (F(-1, 2), F(0), F(1, 2), F(1), F(5, 4), F(3)):
        best = multiplier(mean)
        value = float(best * mean) - math.log(best)
        assert 0 < best <= 1
        for k in range(1, 401):
            y = F(k, 400)
            assert value <= float(y * mean) - math.log(y) + 1e-12


def test_one_buyer_scaled_error():
    # r (min(1, 1/m) - 1) = min(z, 0) / max(1, 1 - z / r) with z = r (1 - m)
    for r in (F(1, 2), F(3), F(20)):
        for k in range(-20, 41):
            m = F(k, 8)
            z = r * (1 - m)
            assert r * (multiplier(m) - 1) == min(z, F(0)) / max(F(1), 1 - z / r)


def test_joint_limit_is_not_a_product():
    grid = [F(k, 4) for k in range(-12, 13)]
    for z1, z2 in itertools.product(grid, grid):
        d = min(z1 + z2, F(0)) - min(z1, F(0))
        if z1 > 0:
            assert d <= 0
        if z1 < 0 < z2:
            assert d > 0


def ball_value(h, g, kappa):
    """Minus the minimum of g y + h y^2 / 2 over |y| <= kappa (None for the whole line)."""
    y = -g / h
    if kappa is not None:
        y = max(-kappa, min(kappa, y))
    return -(g * y + h * y * y / 2)


def test_theorem_10_dominance():
    for h in (F(1, 2), F(1), F(3)):
        for k in range(-20, 21):
            g = F(k, 4)
            free = ball_value(h, g, None)
            assert free == g * g / (2 * h)
            values = [ball_value(h, g, kappa) for kappa in (F(1, 4), F(1), F(5))]
            assert 0 <= values[0] <= values[1] <= values[2] <= free


def test_theorem_10_lagrangian_is_centered():
    # with b / beta - delta the mean gradient, the linear term is the centered gradient
    values, beta, budget = [F(1, 2), F(5, 4), F(3, 4)], F(1), F(2)
    mean_gradient, t = F(1), len(values)
    delta = budget / beta - mean_gradient  # leftover budget at beta = 1

    def linear_part(d):
        # t (L_t(beta + d, delta) - L_t(beta, delta)) without the curvature of the logarithm
        return sum(v * d for v in values) - t * budget * d / beta + t * delta * d

    for d in (F(1, 10), F(-2, 7)):
        assert linear_part(d) == d * sum(v - mean_gradient for v in values)


def test_theorem_1_weighted_multiplier():
    # one buyer with budget 1: the weighted dual y m - log y is minimized at 1 / m
    values = [F(1, 2), F(3, 2), F(2)]
    for w in ([1, 1, 1], [3, 0, 0], [0, 1, 2]):
        m = sum(F(a) * v for a, v in zip(w, values, strict=True)) / 3
        best = float(1 / m)
        value = best * float(m) - math.log(best)
        for k in range(1, 400):
            y = k / 50
            assert value <= y * float(m) - math.log(y) + 1e-12


def test_claim_3_with_half():
    # e h - log(1 + e h) - (e h)^2 / 2 is O(e^3), uniformly over |h| <= 1
    for e in (1e-1, 1e-2, 1e-3):
        for k in range(-10, 11):
            d = e * k / 10
            assert abs(d - math.log1p(d) - d * d / 2) <= e**3


def test_bias_of_the_recommended_step():
    # Section 4.4: the bias of the second difference divided by e^2 tends to -125/128
    for e in (F(1, 10), F(1, 100), F(1, 1000)):
        ratio = (moments(e)[0] + F(5, 8)) / e**2
        assert ratio == -F(5, 8) / (F(16, 25) - e**2)
        assert abs(ratio + F(125, 128)) <= 2 * e**2


def test_printed_rate_of_theorem_5():
    # root mean squared error at t^(-1/4) against the printed e^2 + 1 / (sqrt t e)
    ratios = []
    for k in (8, 12, 16):
        t, e = 10**k, F(1, 10 ** (k // 4))
        ratios.append(math.sqrt(mse(t, e)) / float(e**2 + 1 / (F(10 ** (k // 2)) * e)))
    assert ratios == sorted(ratios, reverse=True) and ratios[-1] < 0.02


def test_theorem_7_lipschitz_constant():
    # one buyer with budget 10 and value 0 or 10: the slope at beta* / 2 exceeds vbar + 2 sqrt n
    mean = F(1, 10) * 0 + F(9, 10) * 10
    beta = 10 / mean
    assert 0 - 10 / (beta / 2) == -18
    assert 18 > 10 + 2


def test_numerical_weights_can_be_negative():
    # 1 + e sqrt t (W - 1) averages one and is negative at W = 0 once e sqrt t > 1
    scale, weights = 2, (2, 0)
    numerical = [1 + scale * (w - 1) for w in weights]
    assert sum(numerical) == len(weights)
    assert min(numerical) < 0
