"""Exact mirrors of `ExperimentLib/Papers/LiaoKroerInference` (Liao and Kroer 2024)."""

from fractions import Fraction as F
from itertools import permutations, product
from math import log, sqrt


def bids(beta, v):
    return [b * w for b, w in zip(beta, v, strict=True)]


def gap(beta, v):
    top, second, *_ = sorted([*bids(beta, v), F(0)], reverse=True)
    return top - second


def test_theorem_15_tie_below_the_top():
    beta, v = [F(1)] * 3, [F(2), F(1), F(1)]
    assert gap(beta, v) == 1
    assert bids(beta, v)[1] == bids(beta, v)[2]


def test_theorem_16_finite_inverse_gap_but_ties_nearby():
    one = [F(1), F(1)]
    total = F(0)
    for k in range(60):
        v = [1 + F(1, k + 1), F(1)]
        total += F(1, 2 ** (k + 1)) / gap(one, v)
        assert gap([F(1), 1 + F(1, k + 1)], v) == 0
    assert 2 - F(1, 2**50) < total < 2


def test_lemma_ec1_radius():
    v = [F(1), F(1)]
    b0, b1 = [F(2), F(1)], [F(1), F(2)]
    assert max(abs(x - y) for x, y in zip(b0, b1, strict=True)) == gap(b0, v)
    assert bids(b0, v).index(2) != bids(b1, v).index(2)


def triangle_mean(b1, b2):
    """`E max(b1 v1, b2 v2)` with density 2 on the two triangles.

    Over `{0 <= y <= x/2, x <= 1}` the integral of `max(a x, b y)` is `a/6` when the bidder on `x`
    always wins, and otherwise splits at `y = (a/b) x`.
    """

    def one(a, b):
        if b <= 2 * a:
            return a / 6
        return a**2 / (6 * b) + b / 24

    return 2 * (one(b1, b2) + one(b2, b1))


def test_example_ec2():
    for b1, b2 in [(F(1), F(4)), (F(1), F(2)), (F(1, 3), F(5))]:
        assert triangle_mean(b1, b2) == F(5, 12) * b2 + b1**2 / (3 * b2)
    assert triangle_mean(F(1), F(4)) == F(7, 4)
    printed = (F(5, 12) - F(1, 3) * F(1, 4)) * 1 + F(2 * 4, 3) * 4
    assert printed == 11
    assert triangle_mean(F(3), F(4)) == F(7, 3)


def test_example_ec2_matches_a_riemann_sum():
    n = 60
    b1, b2 = F(1), F(4)
    total = count = 0
    for i in range(n):
        for j in range(n):
            x, y = F(2 * i + 1, 2 * n), F(2 * j + 1, 2 * n)
            if y >= 2 * x or x >= 2 * y:
                total += max(b1 * x, b2 * y)
                count += 1
    assert abs(total / count - F(7, 4)) < F(1, 20)


def test_section_4_4_estimator():
    # one buyer, value 1, budget 1/2: the multiplier is 1/2 in every arm
    price = F(1, 2)
    for pi, t1, t0 in [(F(1, 4), 3, 9), (F(1, 3), 5, 2)]:
        rev1 = pi / t1 * t1 * price
        rev0 = (1 - pi) / t0 * t0 * price
        assert rev1 - rev0 == (2 * pi - 1) / 2 != 0
        assert rev1 / pi - rev0 / (1 - pi) == 0


def test_lemma_ec1_selection_bound():
    # 6 V^2 / gap bounds the change of the gradient, for every order of three values
    for v in permutations([F(1), F(1, 2), F(1, 4)]):
        b0 = [F(1), F(3, 4), F(1, 2)]
        for b1 in permutations([F(1), F(2, 3), F(1, 5)]):
            g0, g1 = gap(b0, v), gap(b1, v)
            if g0 == 0 or g1 == 0:
                continue
            i0 = max(range(3), key=lambda i: b0[i] * v[i])
            i1 = max(range(3), key=lambda i: b1[i] * v[i])
            change2 = 0 if i0 == i1 else v[i0] ** 2 + v[i1] ** 2
            dist2 = sum((x - y) ** 2 for x, y in zip(b0, b1, strict=True))
            assert change2 <= (6 / g0) ** 2 * dist2


def test_corollaries_1_and_2_need_a_second_condition():
    low = F(1, 10**4)
    assert (low + (2 - low)) / 2 == 1
    alpha, eps, vbar = 0.1, 1000, 2
    assert log(16 * (2 + vbar) / eps) + log(1 / alpha) < 0
    beta = 1 / low
    assert float(beta) - log(beta) > 1 + eps
    assert float(beta - 1) > sqrt(8 * eps)


def test_theorem_2_needs_the_normalization():
    for k in (1, 10, 1000):
        c = 1 / (100 * (1 + k))
        assert 2 * (2 * c) ** 2 * log(8) <= 1
        bound = k * 2 * c * (sqrt(log(1 + 2 * c)) + sqrt(log(2)))
        assert bound < min(log(3 / 2), log(4 / 3))


def test_theorem_9_revenue_error_does_not_shrink_with_the_budget():
    for t in (1, 3, 5):
        errors = [abs(F(sum(s), t) - F(1, 2)) for s in product((0, 1), repeat=t)]
        assert min(errors) == F(1, 2 * t)


def test_theorem_9_bound_for_one_buyer():
    values, budget, t = (F(1, 2), F(3, 2)), F(3, 4), 6
    beta = min(F(1), budget / (sum(values) / 2))
    mse = F(0)
    for s in product(values, repeat=t):
        mse += (min(F(1), budget / (sum(s) / t)) - beta) ** 2 / len(values) ** t
    assert mse <= max(values) ** 2 / (budget**2 * t)
