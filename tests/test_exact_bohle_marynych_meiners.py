# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "numpy"]
# ///
"""Exact mirror of `ExperimentLib/Papers/BohleMarynychMeiners/`.

Bohle, Marynych & Meiners (arXiv:2006.05786v1), hypothesis testing with finite inventory. Exact
`Fraction` checks of the chi-squared algebra, the covariance matrices and the ranking-experiment
numbers; float checks of the normal probabilities; seeded Monte Carlo runs of the walk that check
the variance in Theorem 3.9 for `c_inf > 0` and the regime boundary in Theorem 3.4 and (3.10).
Theorems 3.4 and 3.9 and Lemma 4.1 have no Lean counterpart; these tests are their only check here.

Lean names: `chiSq`, `chiSq_eq`, `chiInf`, `chiInf_eq`, `V1`, `var_W`, `mean_W`, `drift_eq`,
`power_event_iff`, `V1_eq_stepCov`, `mixVar_eq`, `mixVar_counterexample`,
`mixVar_counterexample_pos`, `Ranking.*`.
"""

from __future__ import annotations

import math
import random
from fractions import Fraction as F
from itertools import product

import numpy as np
import pytest


def phi(x: float) -> float:
    return 0.5 * (1 + math.erf(x / math.sqrt(2)))


Z975 = 1.959963984540054  # sqrt(q_{95%}) for chi^2_1


def chi_sq(n0, n1, l0, l1):
    n, l = n0 + n1, l0 + l1  # noqa: E741
    return (
        (l0 - l * n0 / n) ** 2 / (l * n0 / n)
        + (l1 - l * n1 / n) ** 2 / (l * n1 / n)
        + (n0 - l0 - (n - l) * n0 / n) ** 2 / ((n - l) * n0 / n)
        + (n1 - l1 - (n - l) * n1 / n) ** 2 / ((n - l) * n1 / n)
    )


@pytest.mark.parametrize("seed", range(30))
def test_chi_sq_eq(seed):
    rng = random.Random(seed)
    n0, n1 = F(rng.randint(5, 50)), F(rng.randint(5, 50))
    l0, l1 = F(rng.randint(1, int(n0) - 1)), F(rng.randint(1, int(n1) - 1))
    lhs = chi_sq(n0, n1, l0, l1)
    rhs = (n0 + n1) * (l0 * n1 - l1 * n0) ** 2 / (n0 * n1 * (l0 + l1) * (n0 + n1 - l0 - l1))
    assert lhs == rhs


def v1(p, pt):
    return [
        [p * (1 - p), p * (1 - p) * pt, -p * (1 - p) * pt],
        [p * (1 - p) * pt, pt * (1 - p) * (1 - pt * (1 - p)), -p * (1 - p) * pt**2],
        [-p * (1 - p) * pt, -p * (1 - p) * pt**2, p * pt * (1 - p * pt)],
    ]


@pytest.mark.parametrize("seed", range(20))
def test_chi_inf_and_variance(seed):
    rng = random.Random(100 + seed)
    p, pt = F(rng.randint(1, 9), 10), F(rng.randint(1, 19), 20)
    d2, d3, g1, g2, g3 = (F(rng.randint(-9, 9), rng.randint(1, 5)) for _ in range(5))
    s = d2 + d3 + g2 + g3
    lhs = (d2 + g2 - pt * g1 - (1 - p) * s) ** 2 / ((1 - pt) * pt * (1 - p)) + (
        d3 + g3 + pt * g1 - p * s
    ) ** 2 / ((1 - pt) * pt * p)
    w = p * (d2 + g2) - (1 - p) * (d3 + g3) - pt * g1
    assert lhs == w**2 / (p * (1 - p) * pt * (1 - pt))
    vec = [-pt, p, -(1 - p)]
    v = v1(p, pt)
    assert sum(vec[i] * v[i][j] * vec[j] for i in range(3) for j in range(3)) == p * (1 - p) * pt * (1 - pt)


@pytest.mark.parametrize(("p", "pt"), [(F(1, 2), F(1, 20)), (F(1, 3), F(2, 7)), (F(9, 10), F(1, 2))])
def test_v1_is_step_covariance(p, pt):
    def step(i, z):
        return [p - i, (1 - i) * z - (1 - p) * pt, i * z - p * pt]

    w = {(i, z): (p if i else 1 - p) * (pt if z else 1 - pt) for i, z in product((0, 1), repeat=2)}
    for a in range(3):
        assert sum(w[k] * step(*k)[a] for k in w) == 0
        for b in range(3):
            assert sum(w[k] * step(*k)[a] * step(*k)[b] for k in w) == v1(p, pt)[a][b]


def test_mixture_covariance():
    """C = p C1 + (1-p) C0 is false; the mixture adds p(1-p)(m1-m0)^2."""
    p = F(1, 2)
    # mu0 = delta_0, mu1 = delta_1 for eta
    var_mix = p * 1 - (p * 1) ** 2
    assert var_mix == F(1, 4)
    assert var_mix == p * 0 + (1 - p) * 0 + p * (1 - p) * (1 - 0) ** 2


def test_mixture_covariance_inside_a2():
    """`mixVar_counterexample_pos`: the same failure with both laws positive on {0,1}^2."""
    pts = list(product((0, 1), repeat=2))
    mu0 = {ab: F(1, 8) if ab[1] else F(3, 8) for ab in pts}
    mu1 = {ab: F(3, 8) if ab[1] else F(1, 8) for ab in pts}
    mix = {ab: (mu0[ab] + mu1[ab]) / 2 for ab in pts}

    def var(mu):
        return sum(w * b * b for (_, b), w in mu.items()) - sum(w * b for (_, b), w in mu.items()) ** 2

    assert min(mu0.values()) > 0 and min(mu1.values()) > 0
    assert sum(mu0.values()) == sum(mu1.values()) == 1
    assert var(mix) == F(1, 4)
    assert (var(mu0) + var(mu1)) / 2 == F(3, 16)


def test_ranking_numbers():
    mu0_buy1 = F(95, 100) * F(5, 100) + F(5, 100) * F(20, 100) * F(5, 100)
    mu0_buy2 = F(5, 100) * F(80, 100) * F(10, 100)
    assert (mu0_buy1, mu0_buy2) == (F(48, 1000), F(4, 1000))
    p0, p1, pt = mu0_buy1 + mu0_buy2, F(1, 100) + F(8, 100), F(1, 20)
    m_eta = F(1, 2) * F(8, 100) + F(1, 2) * F(4, 1000)
    assert (p0, p1, m_eta) == (F(52, 1000), F(9, 100), F(42, 1000))
    a = float(F(1, 2) * (p0 - p1) * F(1, 2)) / (float(m_eta) * math.sqrt(float(pt * (1 - pt))))
    assert math.isclose(a, -5 * math.sqrt(19) / 21, rel_tol=1e-12)
    rej = 1 - phi(Z975 + a) + phi(-Z975 + a)
    assert abs(rej - 0.1795898) < 1e-6
    # Example 3.6
    assert (p0 - pt) / F(4, 1000) == F(1, 2) == (p1 - pt) / F(8, 100)


def test_picky_customers():
    pt = F(99, 100) * F(1, 20)
    p0 = F(99, 100) * F(52, 1000) + F(1, 200)
    p1 = F(99, 100) * F(9, 100) + F(1, 200)
    m0 = F(99, 100) * F(4, 1000) + F(1, 200)
    m1 = F(99, 100) * F(8, 100) + F(1, 200)
    m = (m0 + m1) / 2
    assert m == F(99, 100) * F(42, 1000) + F(1, 200)
    assert F(1, 2) * (p0 - pt) / m0 == F(349, 896) and F(1, 2) * (p1 - pt) / m1 == F(223, 842)
    a = 0.5 * float(p1 - p0) * 0.5 / (float(m) * math.sqrt(float(pt * (1 - pt))))
    assert abs(a - 0.930852) < 1e-6
    rej = 1 - phi(Z975 - a) + phi(-Z975 - a)
    assert abs(rej - 0.1536348) < 1e-6
    # power: by `power_event_iff` the joint event is one Gaussian tail
    power = 1 - phi(Z975 + a)
    assert abs(power - 0.001933) < 1e-4
    for d in np.linspace(0.005, 1, 200):
        assert 1 - phi(Z975 + 2 * d * a) < 0.025


def test_power_event_iff_random():
    rng = random.Random(5)
    pt, q = 0.0495, Z975**2
    for _ in range(5000):
        d2, d3, g1, g2, g3 = (rng.gauss(0, 0.3) for _ in range(5))
        s = d2 + d3 + g2 + g3
        a = d2 + g2 - pt * g1 - s / 2
        b = d3 + g3 + pt * g1 - s / 2
        lhs = (a**2 + b**2 > 0.5 * (1 - pt) * pt * q) and (-2 * pt * g1 + d2 + g2 - d3 - g3 > 0)
        assert lhs == (a > 0.5 * math.sqrt((1 - pt) * pt * q))


def step_cov_V(p, pt, mu):
    states = []
    for i in (0, 1):
        for (xi, eta), w in mu[i].items():
            for th in (0, 1):
                pr = (p if i else 1 - p) * w * (pt if th else 1 - pt)
                conv = int(xi + eta > 0)
                v = np.array([conv * (i == 0), conv * (i == 1), i, xi, eta, th * (i == 0), th * (i == 1)], float)
                states.append((pr, v))
    mean = sum(pr * v for pr, v in states)
    return sum(pr * np.outer(v - mean, v - mean) for pr, v in states)


def thm_3_9_variances(p, pt, mu, cinf):
    """Variance at t = 1 of the L^(0) coordinate: (derived from the walk, printed in (3.9))."""
    p0 = 1 - mu[0][(0, 0)]
    m0, m1 = (sum(w * b for (_, b), w in mu[i].items()) for i in (0, 1))
    m = p * m1 + (1 - p) * m0
    v = step_cov_V(p, pt, mu)
    a = (1 - p) * (pt - p0)
    s = cinf / m
    w = np.zeros(7)
    w[0], w[4] = 1, a / m
    correct = s * w @ v @ w + (1 - s) * v[5, 5]
    r = math.sqrt(cinf)
    terms = [(r, 0, 1 / m), (r * a * m**1.5, 4, 1.0), (-r, 5, 1 / m), (1.0, 5, 1.0)]
    paper = sum(ci * cj * v[i, j] * min(ti, tj) for ci, i, ti in terms for cj, j, tj in terms)
    return correct, paper


def test_thm_3_9_variance_inside_a2():
    """The two variances still differ when every point of {0,1}^2 has positive mass, as (A2) asks."""
    mu = {0: {(0, 0): 0.899, (1, 0): 0.05, (0, 1): 0.05, (1, 1): 0.001},
          1: {(0, 0): 0.799, (1, 0): 0.05, (0, 1): 0.15, (1, 1): 0.001}}
    correct, paper = thm_3_9_variances(0.5, 0.05, mu, 0.04)
    assert paper - correct > 0.01


def test_thm_3_9_variance_mc():
    """Theorem 3.9 for 0 < c_inf < m_eta (here also < 1/m_eta): the printed limit of the L^(0)
    coordinate at t = 1 has variance 0.0429; the walk gives 0.0319 (Monte Carlo 0.032 +- 0.001).
    These laws put no mass on (1,1), so they violate (A2) as printed; the test above adds some."""
    p, pt = 0.5, 0.05
    mu = {0: {(0, 0): 0.9, (1, 0): 0.05, (0, 1): 0.05}, 1: {(0, 0): 0.8, (1, 0): 0.05, (0, 1): 0.15}}
    p0, m, cinf = 0.1, 0.1, 0.04
    correct, paper = thm_3_9_variances(p, pt, mu, cinf)
    assert abs(correct - 0.0319) < 1e-4 and abs(paper - 0.0429) < 1e-4
    rng = np.random.default_rng(1)
    n, reps = 20000, 3000
    c = int(cinf * n)
    out = np.empty(reps)
    for r in range(reps):
        treat = rng.random(n) < p
        u = rng.random(n)
        xi = (u < 0.05).astype(int)
        eta = ((u >= 0.05) & (u < np.where(treat, 0.20, 0.10))).astype(int)
        th = rng.random(n) < pt
        tau = int(np.searchsorted(np.cumsum(eta), c)) + 1
        conv = (xi + eta) > 0
        l0 = np.sum(conv[:tau] & ~treat[:tau]) + np.sum(th[tau:] & ~treat[tau:])
        out[r] = (l0 - (1 - p) * (p0 - pt) * c / m - n * (1 - p) * pt) / math.sqrt(n)
    mc = out.var()
    assert abs(mc - correct) < 0.004
    assert abs(mc - paper) > 0.007


def l0_rate(rng, n, c, etas, probs, p=0.5, p_xi=0.5):
    """L^(0)_n / n for theta = 0 and xi ~ Ber(p_xi) independent of eta (same laws in both arms), with
    q = 1, so the walk enters the boundary at the first k with eta_1 + ... + eta_k >= c."""
    control = rng.random(n) >= p
    xi = rng.random(n) < p_xi
    eta = rng.choice(etas, size=n, p=probs)
    tau = int(np.searchsorted(np.cumsum(eta), c))
    sold = (xi | (eta > 0)) & (np.arange(n) <= tau)
    return float(np.mean(sold & control))


def test_thm_3_4_regime_boundary():
    """Theorem 3.4's boundary 1/m_eta should be m_eta. (xi, eta) uniform on {0,1}^2 in both arms,
    p = 1/2, theta = 0, c_n = n + 1: c_inf = 1 < 1/m_eta = 2, but the good never sells out."""
    p, pt, m, cinf = F(1, 2), F(0), F(1, 2), F(1)
    p0 = 1 - F(1, 4)
    assert m < cinf < 1 / m
    printed = (1 - p) * pt + cinf * (1 - p) * (p0 - pt) / m
    truth = (1 - p) * p0  # eta <= 1, so T_n <= n < c_n and every step is (xi, eta)
    assert (printed, truth) == (F(3, 4), F(3, 8))
    assert printed > 1 - p  # impossible: L^(0) <= N^(0), and N^(0)/n -> 1 - p
    n = 200_000
    rate = l0_rate(np.random.default_rng(2), n, n + 1, [0, 1], [0.5, 0.5])
    assert abs(rate - 3 / 8) < 0.01


def test_eq_3_10_regime_boundary():
    """(3.10) and the second half of Theorem 3.4: eta in {0,1,3}, m_eta = 2, c_n = n. Then
    c_inf = 1 > 1/m_eta, but the good sells out near n/2."""
    probs = [F(1, 5), F(1, 5), F(3, 5)]
    m = probs[1] + 3 * probs[2]
    p0 = 1 - F(1, 2) * probs[0]
    assert m == 2 and p0 == F(9, 10)
    printed, truth = F(1, 2) * p0, F(1, 2) * p0 / m
    assert (printed, truth) == (F(9, 20), F(9, 40))
    n = 200_000
    rate = l0_rate(np.random.default_rng(3), n, n, [0, 1, 3], [float(x) for x in probs])
    assert abs(rate - 0.225) < 0.01


def test_lemma_4_1_needs_eta_one_when_q_is_zero():
    """At q = 0 a purchase larger than the remaining stock is dropped. With eta in {0,2} (excluded by
    (A2)) and c odd the walk never reaches c; once eta = 1 has positive probability it does."""

    def hits(etas, c, steps, rng):
        t = 0
        for _ in range(steps):
            e = rng.choice(etas)
            t += e if t + e <= c else 0
            if t == c:
                return True
        return False

    rng = random.Random(4)
    assert not hits([0, 2], 21, 5000, rng)
    assert all(hits([0, 1, 2], 21, 5000, rng) for _ in range(50))


def test_printed_V_matches_step_covariance():
    """Eq. (3.8): every printed entry of V matches the step covariance, except the xi/eta block,
    which the paper takes from C = p C1 + (1-p) C0 (missing the mixture term)."""
    p, pt = 0.3, 0.07
    mu = {0: {(0, 0): 0.7, (1, 0): 0.1, (0, 1): 0.1, (1, 1): 0.05, (2, 0): 0.05},
          1: {(0, 0): 0.6, (1, 0): 0.1, (0, 1): 0.2, (1, 1): 0.1}}
    v = step_cov_V(p, pt, mu)
    pi = {i: 1 - mu[i][(0, 0)] for i in (0, 1)}
    mx = {i: sum(w * a for (a, b), w in mu[i].items()) for i in (0, 1)}
    me = {i: sum(w * b for (a, b), w in mu[i].items()) for i in (0, 1)}
    p0, p1, m0x, m1x, m0e, m1e = pi[0], pi[1], mx[0], mx[1], me[0], me[1]
    mxi, meta = p * m1x + (1 - p) * m0x, p * m1e + (1 - p) * m0e
    q = 1 - p
    printed = {
        (0, 0): p0 * q * (1 - p0 * q), (0, 1): -p0 * p1 * p * q, (0, 2): -p0 * q * p,
        (0, 3): q * (m0x - mxi * p0), (0, 4): q * (m0e - meta * p0), (0, 5): p0 * q * p * pt,
        (0, 6): -p0 * p * q * pt, (1, 1): p * p1 * (1 - p * p1), (1, 2): p * p1 * q,
        (1, 3): p * (m1x - p1 * mxi), (1, 4): p * (m1e - p1 * meta), (1, 5): -p1 * p * q * pt,
        (1, 6): p * p1 * q * pt, (2, 2): p * q, (2, 3): p * (m1x - mxi), (2, 4): p * (m1e - meta),
        (2, 5): -p * q * pt, (2, 6): p * q * pt, (3, 5): q * pt * (m0x - mxi),
        (3, 6): p * pt * (m1x - mxi), (4, 5): q * pt * (m0e - meta), (4, 6): p * pt * (m1e - meta),
        (5, 5): pt * q * (1 - pt * q), (5, 6): -p * q * pt**2, (6, 6): p * pt * (1 - p * pt),
    }
    for (i, j), val in printed.items():
        assert math.isclose(v[i, j], val, abs_tol=1e-12), (i, j)
    # the eta variance: true value vs p C1 + (1-p) C0
    var_e = {i: sum(w * b * b for (a, b), w in mu[i].items()) - me[i] ** 2 for i in (0, 1)}
    printed_var = p * var_e[1] + q * var_e[0]
    assert math.isclose(v[4, 4], printed_var + p * q * (m1e - m0e) ** 2, abs_tol=1e-12)
    assert not math.isclose(v[4, 4], printed_var, abs_tol=1e-6)


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
