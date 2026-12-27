"""Exact mirrors of `ExperimentLib/Papers/LiaoKroerInference` (Liao and Kroer 2024)."""

from fractions import Fraction as F
from itertools import permutations, product
from math import comb, log, sqrt
from statistics import NormalDist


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


def test_theorem_15_worthless_items():
    # half of the items are worth (2, 1), the other half nothing
    beta = [F(1), F(1)]
    profiles = [[F(2), F(1)], [F(0), F(0)]]
    assert all(sum(v[i] for v in profiles) / 2 > 0 for i in range(2))
    assert [gap(beta, v) for v in profiles] == [1, 0]


def test_lemma_ec1_radius_on_a_set_of_items():
    # items (v1, v2) of the unit square with v1 > 0.9 and 0.6 < v2 < 0.8
    b0, b1 = [F(2), F(1)], [F(1), F(2)]
    for i, j in product(range(1, 20), repeat=2):
        v = [F(9, 10) + F(i, 200), F(6, 10) + F(j, 100)]
        assert gap(b0, v) >= 1
        assert bids(b0, v)[0] > bids(b0, v)[1]
        assert bids(b1, v)[1] > bids(b1, v)[0]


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


def binomial(n, k):
    return comb(n, k) * F(1, 2**n)


def paced_unit_buyer(sample, budget):
    """Multiplier and revenue of one buyer whose items have supply 1/t."""
    mean = sum(sample) / len(sample)
    beta = min(F(1), budget / mean)
    return beta, beta * mean


def test_theorem_14_printed_estimator_halves_the_effect():
    # budget 2, pi = 1/2, values 1/2 or 3/2 with treatment and 1/2 without: nobody is paced
    treated, control, pi = (F(1, 2), F(3, 2)), F(1, 2), F(1, 2)
    effect = F(1) - control
    for t1, t0 in [(1, 3), (2, 2), (4, 1)]:
        printed = repaired = F(0)
        for s in product(treated, repeat=t1):
            # the arm: budget pi b, supply pi / t1
            beta, average = paced_unit_buyer(s, F(2))
            assert beta == 1
            arm = pi * average
            printed += (arm - (1 - pi) * control) / 2**t1
            repaired += (arm / pi - control) / 2**t1
        assert repaired == effect
        assert printed == effect / 2


def test_theorem_14_variance_of_the_repaired_estimator():
    # sigma^2(1) / pi + sigma^2(0) / (1 - pi) = 1/2; the exact variance is E[1/T1] / 4
    t = 400
    inverse = sum(binomial(t, k) * F(1, k) for k in range(1, t + 1))
    assert abs(t * inverse / 4 - F(1, 2)) < F(1, 100)


def test_equation_29_printed_width_does_not_shrink():
    variance, z = 0.5, NormalDist().inv_cdf(0.975)
    for t in (100, 10_000):
        scale = sqrt(variance / t)
        cover = 2 * NormalDist().cdf(z * sqrt(variance / t) / scale) - 1
        assert abs(cover - 0.95) < 1e-12
        assert 2 * NormalDist().cdf(z * variance / scale) - 1 > 0.9999


def test_equation_29_printed_center():
    # budget 2, share 1/2, control value 1/2, treated value 1 - d or 1 + d
    z, share = NormalDist().inv_cdf(0.975), F(1, 2)
    revenue = {1: F(1), 0: F(1, 2)}
    effect = revenue[1] - revenue[0]
    bias = abs(share * revenue[1] - (1 - share) * revenue[0] - effect)
    assert bias == F(1, 4)

    def half_width(d):
        return z * float(d**2 / share)

    assert half_width(F(1, 2)) > bias > half_width(F(1, 5))
    # in the Lean market (d = 1/2) the half-width is z / 2, so the cases split at z = 1/2
    assert F(1, 2) ** 2 / share / 2 == bias


def test_equation_26_quantile_as_radius():
    # one paced buyer: the region covers when |Z| is at most the radius; q = 4 as in the Lean proof
    def cover(radius):
        return 2 * NormalDist().cdf(radius) - 1

    alpha = 1 - cover(sqrt(4))
    assert 0 < alpha < 1
    assert abs(cover(4) - (1 - alpha)) > 0.04


def test_equation_26_limit_variance_of_the_multiplier():
    # budget 1/2, values 1/2 or 3/2: beta = 1/2, Hessian b / beta^2 = 2, variance of the value 1/4
    values, budget = (F(1, 2), F(3, 2)), F(1, 2)
    beta = budget / (sum(values) / 2)
    hessian = budget / beta**2
    sigma2 = F(1, 4) / hessian**2
    assert (beta, hessian, sigma2) == (F(1, 2), F(2), F(1, 16))
    t = 2000
    mse = 0.0
    for k in range(t + 1):
        mean = F(1, 2) + F(k, t)
        mse += float(binomial(t, k) * (min(F(1), budget / mean) - beta) ** 2)
    assert abs(t * mse - float(sigma2)) < 0.002


def test_equation_25_sandwich_and_hessian_free_variance():
    # one unpaced buyer: the influence function of revenue is the centered price
    values = (F(1, 2), F(3, 2))
    mean = sum(values) / 2
    assert sum((x - mean) ** 2 for x in values) / 2 == F(1, 4)
    # one paced buyer spends the whole budget, so the influence function of revenue is zero
    beta, hessian = F(1, 2), F(2)
    for x in values:
        assert beta * (x - mean) + mean * (-(x - mean) / hessian) == 0


def test_lemma_ec13_second_difference_of_a_quadratic():
    # the linear part drops out of the symmetric second difference
    def psi(b, g):
        return b**2 + g * b

    for g, at, e in [(F(1, 2), F(1, 7), F(1, 3)), (F(3, 2), F(1, 50), F(1, 9))]:
        second = psi(at + 2 * e, g) - 2 * psi(at, g) + psi(at - 2 * e, g)
        assert second / (4 * e**2) == 2
