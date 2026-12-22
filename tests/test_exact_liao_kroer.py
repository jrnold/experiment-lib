"""Exact checks mirroring ``ExperimentLib/Papers/LiaoKroer`` (Liao and Kroer 2023, "Statistical
Inference and A/B Testing for First-Price Pacing Equilibria", arXiv:2301.02276v3).

Every market here is an observed FPPE checked against Definition 3 with ``fractions.Fraction``:

* Section 4 and Theorems 4 and 5: the printed estimators of the revenue, utility, and Nash social
  welfare effects against the effects, and the rescaled ones (``printedEstimator_ne_effect``,
  ``printedEstimator_ne_effect_half``, ``budgetSplit_estimator_eq_global``,
  ``budgetSplit_printed_estimator_eq``);
* Lemma 5: both displays, and the printed price of the second (``lemma5_printed_price_fails``).

These findings have no Lean proof, and are checked only here and by hand:

* Lemma 1: the printed tie set can hold every item;
* Corollary 1: the covariance ``Omega`` is not diagonal;
* Theorem 3: the limiting coverage of the printed confidence region for ``beta``;
* the confidence interval printed after Theorem 4 does not shrink with ``t``.
"""

from fractions import Fraction as F
from math import isclose, log, sqrt

import pytest
from scipy.stats import chi2, norm

HALF = F(1, 2)


def prices(v, beta):
    return [max(bi * vi[j] for bi, vi in zip(beta, v)) for j in range(len(v[0]))]


def is_observed_fppe(b, v, sigma, beta, p, x):
    """Definition 3, with ``v`` read for the misprinted ``x`` in the first-price condition."""
    n, m = len(v), len(v[0])
    top = prices(v, beta)
    spend = [sigma * sum(x[i][j] * p[j] for j in range(m)) for i in range(n)]
    won = [sum(x[i][j] for i in range(n)) for j in range(m)]
    return (
        all(0 <= bi <= 1 for bi in beta)
        and all(0 <= x[i][j] <= 1 for i in range(n) for j in range(m))
        and p == top
        and all(beta[i] * v[i][j] == top[j] for i in range(n) for j in range(m) if x[i][j] > 0)
        and all(spend[i] <= b[i] for i in range(n))
        and all(beta[i] == 1 for i in range(n) if spend[i] < b[i])
        and all(w <= 1 for w in won)
        and all(won[j] == 1 for j in range(m) if p[j] > 0)
    )


def one_buyer(a, b, share, m):
    """Multiplier, revenue, and utility of one buyer with budget ``share * b`` and ``m`` items of
    value ``a`` and supply ``share / m``."""
    beta = min(F(1), b / a)
    p = [beta * a] * m
    sigma = F(share) / m
    assert is_observed_fppe([share * b], [[a] * m], sigma, [beta], p, [[F(1)] * m])
    revenue = sigma * sum(p)
    assert revenue == share * min(a, b)
    utility = sigma * m * a + share * b - revenue
    assert utility == share * b / beta
    return beta, revenue, utility


@pytest.mark.parametrize("pi", [F(1, 10), F(1, 3), HALF, F(2, 3), F(3, 4)])
@pytest.mark.parametrize(("t1", "t0"), [(1, 1), (7, 13), (20, 3)])
@pytest.mark.parametrize(("a1", "a0"), [(F(1), F(1)), (F(1), F(1, 4)), (F(1, 3), F(2))])
def test_printed_estimators(pi, t1, t0, a1, a0):
    beta1, rev1, u1 = one_buyer(a1, HALF, pi, t1)
    beta0, rev0, u0 = one_buyer(a0, HALF, 1 - pi, t0)
    full1, full0 = one_buyer(a1, HALF, F(1), 5), one_buyer(a0, HALF, F(1), 5)
    # beta does not depend on the share, so its estimator is right.
    assert beta1 - beta0 == full1[0] - full0[0]
    for arm1, arm0, k in ((rev1, rev0, 1), (u1, u0, 2)):
        assert arm1 / pi - arm0 / (1 - pi) == full1[k] - full0[k]
        assert arm1 - arm0 == pi * full1[k] - (1 - pi) * full0[k]
    # Nash social welfare, with weights b as printed, is off by b log(pi / (1 - pi)).
    printed = 0.5 * log(u1) - 0.5 * log(u0)
    effect = 0.5 * log(full1[2]) - 0.5 * log(full0[2])
    assert isclose(printed - effect, 0.5 * log(pi / (1 - pi)), abs_tol=1e-12)


def test_section_4_counterexamples():
    for pi in (F(1, 3), F(3, 4)):
        printed = one_buyer(F(1), HALF, pi, 4)[1] - one_buyer(F(1), HALF, 1 - pi, 9)[1]
        assert printed == (2 * pi - 1) / 2 != 0
    half = one_buyer(F(1), HALF, HALF, 4)[1] - one_buyer(F(1, 4), HALF, HALF, 9)[1]
    assert half == F(1, 8) == HALF * F(1, 4)
    third = one_buyer(F(1), HALF, F(1, 3), 4)[1] - one_buyer(F(1, 4), HALF, F(2, 3), 9)[1]
    assert third == 0


@pytest.mark.parametrize("alpha", [F(1, 3), F(2), F(5)])
def test_lemma_5(alpha):
    b, v = [F(1), F(2)], [[F(2), F(0)], [HALF, F(1)]]
    beta, x, p = [HALF, F(1)], [[F(1), F(0)], [F(0), F(1)]], [F(1), F(1)]
    assert is_observed_fppe(b, v, F(1), beta, p, x)
    av, ap = [[alpha * c for c in row] for row in v], [alpha * c for c in p]
    assert is_observed_fppe([alpha * c for c in b], av, F(1), beta, ap, x)
    assert is_observed_fppe(b, av, 1 / alpha, beta, ap, x)
    assert not is_observed_fppe(b, av, 1 / alpha, beta, p, x)


def test_lemma_1_tie_set():
    """Buyers 2 and 3 tie on every item, below buyer 1, who wins them all. Near ``beta`` buyer 1
    keeps the top bid, so ``E max_i beta_i v_i = beta_1`` is smooth."""
    b, v = [HALF, F(1), F(1)], [[F(1)], [F(1, 4)], [F(1, 4)]]
    beta, x = [HALF, F(1), F(1)], [[F(1)], [F(0)], [F(0)]]
    assert is_observed_fppe(b, v, F(1), beta, [HALF], x)
    bids = [bi * vi[0] for bi, vi in zip(beta, v)]
    assert bids[1] == bids[2] < bids[0]


def test_corollary_1_covariance():
    """Two buyers each win half of the items, at value 1."""
    won = [(F(1), F(0)), (F(0), F(1))]
    mean = [sum(r[i] for r in won) / 2 for i in range(2)]
    cov = sum(r[0] * r[1] for r in won) / 2 - mean[0] * mean[1]
    assert cov == F(-1, 4)


def test_theorem_3_coverage():
    """One paced buyer: the region covers when ``|Z|`` is at most the printed radius."""
    q = chi2.ppf(0.9, df=1)
    assert isclose(2 * norm.cdf(q) - 1, 0.99318, abs_tol=1e-5)
    assert isclose(2 * norm.cdf(sqrt(q)) - 1, 0.9, abs_tol=1e-9)


def test_interval_after_theorem_4():
    """The printed half-width is free of ``t``, so its coverage under Theorem 4's own normal limit
    tends to 1; the half-width with the square root and ``1/sqrt(t)`` covers at 0.95."""
    z, variance = norm.ppf(0.975), 3.0
    coverage = [2 * norm.cdf(z * variance * sqrt(t / variance)) - 1 for t in (1, 10, 100)]
    assert 0.95 < coverage[0] < coverage[1] <= coverage[2]
    assert isclose(coverage[2], 1.0)
    assert isclose(2 * norm.cdf(z * sqrt(variance / 100) * sqrt(100 / variance)) - 1, 0.95)
