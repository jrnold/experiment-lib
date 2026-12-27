"""Exact checks for Gao and Kroer, "Infinite-Dimensional Fisher Markets and Tractable Fair Division"
(arXiv:2010.03025v5): the counterexamples and closed forms in ExperimentLib/Papers/GaoKroer.
"""

import itertools
import math
from fractions import Fraction as F

import pytest

HALF = F(1, 2)
GRID = [F(i, 4) for i in range(9)]  # intercepts in [0, 2]


def integral(c, d, a, b):
    """Integral of c * x + d over [a, b]."""
    return F(c) / 2 * (F(b) ** 2 - F(a) ** 2) + F(d) * (F(b) - F(a))


def cum(d, a):
    """Value of [0, a] for the normalized linear value with intercept d."""
    return integral(2 * (1 - F(d)), d, 0, a)


def conic_ok(d1, d2, s, t):
    """The constraints of Theorem 4 on one pair (s, t), with z and w substituted."""
    z = d1 * s + (1 - d1) * t
    w = -d2 * s - (1 - d2) * t
    return s * s <= t and 0 <= z <= 1 and -1 <= w <= 0 and z + w >= 0


def test_example_1():
    def mixed(k):
        return HALF * F(1, 3) + F(1, 10) * F(1, 3 + k)

    assert HALF**3 / 3 == F(1, 24)
    assert mixed(2) == F(14, 75)  # the stated allocation
    assert mixed(1) == F(23, 120)  # the printed number


def test_cut_formula():
    c, d, a, u = 1, 0, 0, HALF
    assert d * d - c * (c * a * a + 2 * d * a + 2 * u) == -1
    assert d * d + c * (c * a * a + 2 * d * a + 2 * u) == 1
    assert integral(c, d, 0, 1) == u


def test_lemma_6_counterexample():
    # v1 = 4 - 8x on [0, 1/2] and 0 after; v2 = 1; each buyer holds one half.
    assert integral(-8, 4, 0, HALF) == 1
    assert integral(0, 1, HALF, 1) == HALF
    # The first half goes to buyer 1 only if beta1 * v1 >= beta2 there; v1 tends to 0 at 1/2.
    for b1, b2 in itertools.product([F(1, 100), F(1, 3), F(5)], repeat=2):
        beta1, beta2 = b1 / 1, b2 / HALF
        x = HALF - beta2 / (16 * beta1)
        x = max(x, F(0))
        assert x < HALF
        assert beta1 * (4 - 8 * x) < beta2 or x == 0 and 4 * beta1 < beta2


def test_theorem_4_bounds():
    assert conic_ok(F(1), F(1), F(0), F(100))
    assert conic_ok(F(2), F(2), F(3, 2), F(5, 2))
    assert conic_ok(F(0), F(0), -HALF, HALF)
    for d1, d2 in itertools.product(GRID, repeat=2):
        if d1 <= d2:
            continue
        for i, j in itertools.product(range(-12, 25), range(41)):
            s, t = F(i, 8), F(j, 8)
            if conic_ok(d1, d2, s, t):
                assert 0 <= s <= 1 and 0 <= t <= 1


def test_theorem_4_cuts_give_a_representation():
    pts = [F(i, 6) for i in range(7)]
    for d1, d2 in itertools.product(GRID, repeat=2):
        if d1 < d2:
            continue
        for a in pts:
            assert conic_ok(d1, d2, a, a * a)
            assert cum(d1, a) == d1 * a + (1 - d1) * a * a
            assert integral(2 * (1 - d2), d2, a, 1) == 1 - cum(d2, a)


def test_example_2_hull():
    # (0, 1) meets the printed constraints 0 <= s, t <= 1, s^2 <= t but not t <= s, which holds on
    # the arc (a, a^2) and so on its convex hull.
    s, t = F(0), F(1)
    assert 0 <= s <= 1 and 0 <= t <= 1 and s * s <= t
    assert t > s
    assert all(F(i, 9) ** 2 <= F(i, 9) for i in range(10))


def test_theorem_5_normalization():
    for c, d, lo, hi in [(3, 1, F(1, 4), F(3, 4)), (-1, 2, F(0), HALF), (2, 0, HALF, F(1))]:
        lam = integral(c, d, lo, hi)
        c_hat = (hi - lo) ** 2 * c / lam
        d_hat = (hi - lo) * (c * lo + d) / lam
        assert c_hat / 2 + d_hat == 1
        assert 0 <= d_hat <= 2
        for x in [F(0), F(1, 3), F(1)]:
            theta = lo + (hi - lo) * x
            assert (hi - lo) * (c * theta + d) == lam * (c_hat * x + d_hat)


def ql_kkt(v, b, x, delta, p, beta):
    """The KKT residuals of one buyer with constants on [0, 1]; the last one is not printed."""
    printed = [p * (1 - x), delta * (1 - beta), (p - beta * v) * x]
    return printed, v * x + delta - b / beta


def test_theorem_10_counterexample():
    one = F(1)
    printed, missing = ql_kkt(one, one, one, one, one, one)
    assert printed == [0, 0, 0]
    assert missing != 0
    assert math.log(2) - 1 < 0  # delta = 1 is worse than delta = 0
    printed, missing = ql_kkt(one, one, one, F(0), one, one)
    assert printed == [0, 0, 0] and missing == 0


def test_qlme_needs_supply():
    v, b, p, x, width = F(2), F(1), F(1), F(2), HALF
    assert p * x * width == b  # affordable
    assert p * (1 - x * width) == 0  # "clears"
    assert (v - p) * x * width == (v - p) * b / p  # the best use of the budget
    assert x > 1


def test_section_6_bound():
    v, b, beta = F(10), F(1), F(1, 10)
    printed, missing = ql_kkt(v, b, F(1), F(0), F(1), beta)
    assert printed == [0, 0, 0] and missing == 0
    assert 1 + b < b / beta <= v + b


def step(b, g):
    return b / min(F(1), max(g, b))


def test_sda_step_minimizes():
    for b, g in itertools.product([F(1, 5), HALF, F(1)], [F(0), F(1, 3), F(1), F(3)]):
        beta = step(b, g)
        assert b <= beta <= 1
        if g > 0:
            assert beta == min(max(b, b / g), F(1))  # the printed projection

        def obj(y, b=b, g=g):
            return float(g * y) - float(b) * math.log(y)

        grid = [b + (1 - b) * F(i, 50) for i in range(51)]
        assert all(obj(beta) <= obj(y) + 1e-12 for y in grid)


def test_theorem_9_rates():
    harmonic = 0.0
    total = 0.0
    for t in range(1, 5000):
        # t is the paper's index; harmonic = H_{t-2}
        if t >= 3:
            harmonic += 1 / (t - 2)
        if t >= 2:
            assert (2 + harmonic) / (t - 1) <= (6 + math.log(t)) / t + 1e-12
        total += (6 + math.log(t)) / t
        assert total <= 6 * (1 + math.log(t)) + math.log(t) ** 2 / 2 + 1e-9


@pytest.mark.parametrize("start", [(HALF, HALF), (F(1), F(1))])
def test_theorem_9_exact_expectation(start):
    # Two items of mass 1/2, v1 = (1, 1), v2 = (0, 2), budgets 1/2. At the
    # optimum the KKT conditions hold with buyer 2 winning item 2 and buyer 1 winning
    # item 1: beta1 = (1/2) / (1/2) = 1 and beta2 = (1/2) / 1 = 1/2, where item 2 is tied.
    v = ((F(1), F(1)), (F(0), F(2)))
    b = (HALF, HALF)
    opt = (F(1), HALF)
    assert opt[0] * v[0][1] == opt[1] * v[1][1]
    g2 = (F(1) + F(4)) / 2
    sigma2 = F(1, 4)
    states = {(start, (F(0), F(0))): F(1)}
    for t in range(1, 11):
        mse = sum(p * sum((x - y) ** 2 for x, y in zip(beta, opt)) for (beta, _), p in states.items())
        assert float(mse) <= (6 + math.log(t)) / t * float(g2 / sigma2)
        new = {}
        for (beta, s), p in states.items():
            for j in range(2):
                r = [beta[i] * v[i][j] for i in range(2)]
                w = 0 if r[0] >= r[1] else 1
                s2 = tuple(s[i] + (v[i][j] if i == w else 0) for i in range(2))
                b2 = tuple(step(b[i], s2[i] / t) for i in range(2))
                new[(b2, s2)] = new.get((b2, s2), F(0)) + p / 2
        states = new
