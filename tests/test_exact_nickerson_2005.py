# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact mirror of `ExperimentLib/Papers/Nickerson2005/`.

Nickerson, "Scalable Protocols Offer Efficient Design for Field Experiments" (Political Analysis
13(3), 2005). The variance comparisons are checked on a grid of exact fractions, the estimators by
enumerating complete randomization, and Section 7's power figures in floating point.
"""

import itertools
from fractions import Fraction as F
from statistics import NormalDist

import pytest

GRID = [F(k, 10) for k in range(1, 10)]


def var_tot(a, n, t, s2=F(1)):
    return s2 / (a**2 * n * t * (1 - t))


def var_s(p, a, n, t):
    return var_tot(p * a, n, t)


def var_r(p, a, n, t):
    return var_tot(a, n, p * t)


def var_m(p, a, n, t):
    return var_tot(a, p * n, t)


def var_c(p, nc, t):
    return var_tot(F(1), p * nc, t)


def test_printed_formulas():
    for p, a, t in itertools.product(GRID, repeat=3):
        n = F(1000)
        assert var_s(p, a, n, t) == 1 / (p**2 * a**2 * n * t * (1 - t))
        assert var_r(p, a, n, t) == 1 / (a**2 * n * p * t * (1 - p * t))
        assert var_r(p, a, n, t) == (1 - t) / (p * (1 - p * t)) / (a**2 * n * t * (1 - t))  # (A3)
        assert var_m(p, a, n, t) == 1 / (a**2 * p * n * t * (1 - t))
        assert var_c(p, a * n * t, t) == 1 / (p * a * n * t**2 * (1 - t))  # (A7)


def test_propositions_1_and_2():
    a = F(1, 2)
    for big, extra, x in itertools.product([10, 40, 100], [1, 7, 90, 400], GRID + [F(1)]):
        better = var_tot(a * x, F(big + extra), F(1, 3)) < var_tot(a, F(big), F(1, 3))
        assert better == (x**2 > F(big, big + extra))
    n = 40
    for t, m, x in itertools.product(range(1, n), range(-n, n), GRID + [F(1)]):
        if not 0 < t + m < n:
            continue
        better = var_tot(a * x, F(n), F(t + m, n)) < var_tot(a, F(n), F(t, n))
        assert better == (x**2 > F(t * (n - t), (t + m) * (n - t - m)))
    # As printed, a drop of 1/2 exceeds both thresholds, yet the variance falls.
    assert F(1, 2) ** 2 > F(100, 1000)
    assert var_tot(F(1, 2), F(1000), F(1, 2)) < var_tot(F(1), F(100), F(1, 2))
    assert F(1, 2) ** 2 > F(5 * 95, 50 * 50)
    assert var_tot(F(1, 2), F(100), F(1, 2)) < var_tot(F(1), F(100), F(1, 20))


def test_footnote_11():
    for t, c, m in itertools.product(range(1, 12), range(1, 12), range(1, 5)):
        base = var_tot(F(1, 3), F(t + c), F(t, t + c))
        assert var_tot(F(1, 3), F(t + c + m), F(t + m, t + c + m)) < base
        assert var_tot(F(1, 3), F(t + c + m), F(t, t + c + m)) < base


def test_propositions_3_to_6():
    n = F(1000)
    for p, a, t in itertools.product(GRID + [F(1)], GRID, GRID):
        s, r, m = var_s(p, a, n, t), var_r(p, a, n, t), var_m(p, a, n, t)
        c = var_c(p, a * n * t, t)
        if p < 1:
            assert r < m < s
        else:
            assert r == m == s
            assert (c == s) == (t == a)
        assert (c < s) == (t > p * a)
        assert (c < m) == (t > a)
        assert (c < r) == (a * (1 - p * t) < t * (1 - t))
        if a < t * (1 - t):
            assert c < min(s, r, m)


def test_rolling_variance_is_not_monotone_in_p():
    n, a = F(1000), F(1, 2)
    for t in GRID:
        ps = GRID + [F(1)]
        rises = all(var_r(q, a, n, t) < var_r(p, a, n, t) for p, q in itertools.pairwise(ps))
        assert rises == (t <= F(1, 2))
    assert var_r(F(5, 8), a, n, F(4, 5)) == F(16, 25) * var_r(F(1), a, n, F(4, 5))


def designs(n, n1):
    return list(itertools.combinations(range(n), n1))


def itt_and_rate(s, comply, y1, y0):
    n = len(y0)
    treated = sum(y1[i] if comply[i] else y0[i] for i in s) / F(len(s))
    control = sum(y0[i] for i in range(n) if i not in s) / F(n - len(s))
    return treated - control, F(sum(comply[i] for i in s), len(s))


def test_ratio_estimator_is_biased():
    comply, y = [1, 1, 0], [F(0), F(0), F(1)]
    draws = [itt_and_rate(s, comply, y, y) for s in designs(3, 2)]
    assert all(rate > 0 for _, rate in draws)
    assert sum(itt / rate for itt, rate in draws) / len(draws) == F(1, 3)


def test_known_rate_is_unbiased():
    comply = [1, 0, 1, 1, 0, 0, 1]
    y0 = [F(k) for k in (3, -1, 4, 1, -5, 9, 2)]
    y1 = [F(k) for k in (5, 6, 5, -3, 8, 9, 7)]
    tot = sum((a - b) * c for a, b, c in zip(y1, y0, comply, strict=True)) / F(sum(comply))
    for n1 in range(1, 7):
        draws = [itt_and_rate(s, comply, y1, y0) for s in designs(7, n1)]
        rate = sum(r for _, r in draws) / len(draws)
        assert rate == F(sum(comply), 7)
        assert sum(itt for itt, _ in draws) / len(draws) / rate == tot


def moments(law, f):
    """Variance of `f(y, d)` under a list of (probability, y, d)."""
    mean = sum(w * f(y, d) for w, y, d in law)
    return sum(w * (f(y, d) - mean) ** 2 for w, y, d in law)


def delta_method(law1, law0, n, t):
    """First-order variance of (4) with an estimated rate and nobody treated in the control group."""
    a = sum(w * d for w, _, d in law1)
    tot = (sum(w * y for w, y, _ in law1) - sum(w * y for w, y, _ in law0)) / a
    v1, v0 = moments(law1, lambda y, d: y - tot * d), moments(law0, lambda y, d: y)
    return (v1 / (n * t) + v0 / (n * (1 - t))) / a**2


def test_formula_5_with_an_estimated_rate():
    n, t = F(1000), F(2, 5)
    # A constant effect: formula (5) is right to first order, with the untreated variance.
    for effect, rate, base1, base0 in itertools.product([F(-2), F(3)], GRID, [F(0), F(4)], [F(1)]):
        law1 = [(rate, base1 + effect, 1), (1 - rate, base0, 0)]
        law0 = [(rate, base1, 0), (1 - rate, base0, 0)]
        s2 = moments(law0, lambda y, d: y)
        assert delta_method(law1, law0, n, t) == var_tot(rate, n, t, s2)
    # Varying effects: takers have untreated outcomes 0 and 2 and treated outcomes 2 and 0, so the
    # outcome variance is 1/2 in both groups and the average effect is 0. Formula (5) is right.
    q = F(1, 4)
    law0 = [(q, F(0), 0), (q, F(2), 0), (2 * q, F(1), 0)]
    law1 = [(q, F(2), 1), (q, F(0), 1), (2 * q, F(1), 0)]
    assert delta_method(law1, law0, n, t) == var_tot(F(1, 2), n, t, F(1, 2))
    # Takers go from 0 to 1, or stay at 1, and the rest are at 0 or 1: the outcome variance is 1/4
    # at an untreated mean of 1/2, and formula (5) no longer matches with either group's variance.
    law0 = [(q, F(0), 0), (q, F(1), 0), (q, F(0), 0), (q, F(1), 0)]
    law1 = [(q, F(1), 1), (q, F(1), 1), (q, F(0), 0), (q, F(1), 0)]
    exact = delta_method(law1, law0, n, t)
    assert all(exact != var_tot(F(1, 2), n, t, moments(m, lambda y, d: y)) for m in (law1, law0))


def completer_draws(n, n1, comply):
    for s in designs(n, n1):
        treated = [i for i in s if comply[i]]
        placebo = [i for i in range(n) if i not in s and comply[i]]
        if treated and placebo:
            yield treated, placebo


def test_placebo_comparison_is_unbiased_given_two_nonempty_groups():
    comply = [1, 0, 1, 1, 0, 0, 1]
    y0 = [F(k) for k in (3, -1, 4, 1, -5, 9, 2)]
    y1 = [F(k) for k in (5, 6, 5, -3, 8, 9, 7)]
    tot = sum((a - b) * c for a, b, c in zip(y1, y0, comply, strict=True)) / F(sum(comply))
    for n1 in range(1, 7):
        est = [
            sum(y1[i] for i in tr) / F(len(tr)) - sum(y0[i] for i in pl) / F(len(pl))
            for tr, pl in completer_draws(7, n1, comply)
        ]
        assert sum(est) / len(est) == tot


@pytest.mark.parametrize(
    ("protocol", "printed", "computed"),
    [("standard", 26, 26), ("matched", 57, 56), ("rolling", 75, 76), ("placebo", 72, 72)],
)
def test_section_7_power(protocol, printed, computed):
    """A = 0.33, N = 10000, T = 0.5, 10-point effect, one-tailed 5% test, P = 0.3.

    The outcome variance is not stated; 1/4 (a 50% base rate) comes within a point of each figure.
    """
    p, a, n, t = 0.3, 0.33, 10000, 0.5
    var = {
        "standard": var_tot(p * a, n, t, 0.25),
        "matched": var_tot(a, p * n, t, 0.25),
        "rolling": var_tot(a, n, p * t, 0.25),
        "placebo": var_tot(1, p * a * n * t, t, 0.25),
    }[protocol]
    z = NormalDist()
    power = 1 - z.cdf(z.inv_cdf(0.95) - 0.1 / var**0.5)
    assert round(100 * power) == computed
    assert abs(computed - printed) <= 1
