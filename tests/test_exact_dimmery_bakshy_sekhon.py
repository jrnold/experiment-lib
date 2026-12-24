# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "numpy", "scipy"]
# ///
"""Exact mirror of `ExperimentLib/Papers/DimmeryBakshySekhon/`.

Dimmery, Bakshy & Sekhon (arXiv:1904.12918v1), shrinkage estimators in online experiments.
Every algebraic check uses exact rational arithmetic (`fractions.Fraction`). The groups marked
numerical use quadrature or seeded Monte Carlo simulations as a sanity check; those are not proofs.

Lean names: `mbar`, `s2`, `xi`, `js` (Eq. (1)), `jsPlus` and `ppExcess` (canonical positive-part
estimator), `varMain` (Eq. (3)), `varApp` (Eq. (9)), `ebRaw` and `ebPos` (Appendix A), `hierVar`,
`armPost` and `truncGamma` (Appendix B's posterior), `mixPost` (the mixture view), `cxMu`,
`cxSig`, `cxRad` (the heteroscedastic counterexample).
"""

from __future__ import annotations

import math
import random
from fractions import Fraction as F

import numpy as np
import pytest
from scipy import integrate, stats

# ---------------------------------------------------------------------------------------------
# Eq. (1)


def mbar(m):
    return sum(m, F(0)) / len(m)


def s2(m):
    mb = mbar(m)
    return sum(((x - mb) ** 2 for x in m), F(0))


def xi(sig2, m, k):
    s = s2(m)
    num = sig2[k] * (len(m) - 3)
    val = num / s if s != 0 else F(0)  # Lean: x / 0 = 0
    return min(val, F(1))


def js(sig2, m, k):
    mb = mbar(m)
    return mb + (1 - xi(sig2, m, k)) * (m[k] - mb)


def rand_frac(rng, lo=-5, hi=5, den=7):
    return F(rng.randint(lo * den, hi * den), den)


@pytest.mark.parametrize("seed", range(40))
def test_step_bound(seed):
    """`sq_js_sub_le`: (m_k^JS - m_k)^2 <= sigma_k^2 (K - 3), K >= 3."""
    rng = random.Random(seed)
    K = rng.randint(3, 9)
    m = [rand_frac(rng) for _ in range(K)]
    sig2 = [F(rng.randint(0, 40), 9) for _ in range(K)]
    for k in range(K):
        assert (js(sig2, m, k) - m[k]) ** 2 <= sig2[k] * (K - 3)
        assert js(sig2, m, k) - m[k] == -(xi(sig2, m, k) * (m[k] - mbar(m)))


def test_loss_bound():
    """`integrable_js_loss`: (m_k^JS - mu_k)^2 <= 2 (m_k - mu_k)^2 + 2 sigma_k^2 (K - 3), K >= 3."""
    rng = random.Random(4)
    for _ in range(60):
        K = rng.randint(3, 9)
        m = [rand_frac(rng) for _ in range(K)]
        mu = [rand_frac(rng) for _ in range(K)]
        sig2 = [F(rng.randint(0, 40), 9) for _ in range(K)]
        for k in range(K):
            assert (js(sig2, m, k) - mu[k]) ** 2 <= 2 * (m[k] - mu[k]) ** 2 + 2 * sig2[k] * (K - 3)


def test_card_three_is_identity():
    """`js_eq_self_of_card_three`."""
    rng = random.Random(1)
    for _ in range(50):
        m = [rand_frac(rng) for _ in range(3)]
        sig2 = [F(rng.randint(1, 30), 7) for _ in range(3)]
        assert all(js(sig2, m, k) == m[k] for k in range(3))


def test_card_two_expands():
    """`xi_neg_of_card_lt_three`: K = 2 moves arms away from the mean."""
    m = [F(0), F(1)]
    sig2 = [F(1), F(1)]
    assert xi(sig2, m, 1) < 0
    assert js(sig2, m, 1) > m[1]


def test_xi_does_not_vanish():
    """`not_tendsto_xi_zero`: at equal means xi is the same positive number for every sigma."""
    x = [F(0), F(1), F(2), F(5)]
    vals = {xi([s**2] * 4, [F(3) + s * v for v in x], 0) for s in (F(1), F(1, 10), F(1, 10**9))}
    assert vals == {F(1, 14)}


def test_xi_scale_free():
    """`xi_scale_free`: equal means, common sigma -> xi does not depend on sigma."""
    rng = random.Random(2)
    x = [rand_frac(rng) for _ in range(6)]
    c = F(3, 2)
    base = [xi([F(1)] * 6, x, k) for k in range(6)]
    for sigma in (F(1, 10), F(1, 1000), F(7)):
        m = [c + sigma * xk for xk in x]
        assert [xi([sigma**2] * 6, m, k) for k in range(6)] == base


def test_s2_le_sum_sq():
    rng = random.Random(3)
    for _ in range(100):
        m = [rand_frac(rng) for _ in range(rng.randint(1, 8))]
        assert s2(m) <= sum(x * x for x in m)


# ---------------------------------------------------------------------------------------------
# Appendix A's estimators: Eq. (6) is not capped

CLOSE = [F(-1, 10), F(0), F(0), F(1, 10)]


def eb_xi(sigsq, m):
    s = s2(m)
    return sigsq * (len(m) - 3) / s if s != 0 else F(0)


def eb_raw(sigsq, m, k):
    return mbar(m) + (1 - eb_xi(sigsq, m)) * (m[k] - mbar(m))


def eb_pos(sigsq, m, k):
    return mbar(m) + (1 - min(eb_xi(sigsq, m), F(1))) * (m[k] - mbar(m))


def test_eq6_is_not_capped():
    """`ebRaw_ne_ebPos_example`, `ebPos_eq_js`, `ebRaw_eq_ebPos`."""
    assert (s2(CLOSE), eb_xi(F(1), CLOSE)) == (F(1, 50), 50)
    assert (eb_raw(F(1), CLOSE, 0), eb_pos(F(1), CLOSE, 0)) == (F(49, 10), 0)
    rng = random.Random(21)
    for _ in range(100):
        K = rng.randint(3, 9)
        m, sig = [rand_frac(rng) for _ in range(K)], F(rng.randint(1, 30), 7)
        for k in range(K):
            assert eb_pos(sig, m, k) == js([sig] * K, m, k)
            if eb_xi(sig, m) <= 1:
                assert eb_raw(sig, m, k) == eb_pos(sig, m, k)


# ---------------------------------------------------------------------------------------------
# Canonical positive part: `norm_jsPlus_sub_sq`


def dot(u, v):
    return sum((a * b for a, b in zip(u, v)), F(0))


@pytest.mark.parametrize("seed", range(40))
def test_positive_part_identity(seed):
    rng = random.Random(100 + seed)
    d = rng.randint(3, 6)
    c = F(d - 2)
    y = [rand_frac(rng, -2, 2) for _ in range(d)]
    th = [rand_frac(rng, -2, 2) for _ in range(d)]
    ny2 = dot(y, y)
    t = 1 - (c / ny2 if ny2 != 0 else F(0))
    a = max(F(0), (c / ny2 if ny2 != 0 else F(0)) - 1)
    jsv = [t * v for v in y]
    jsp = [max(F(0), t) * v for v in y]
    lhs = dot([p - q for p, q in zip(jsp, th)], [p - q for p, q in zip(jsp, th)])
    rjs = dot([p - q for p, q in zip(jsv, th)], [p - q for p, q in zip(jsv, th)])
    assert lhs == rjs - a * a * ny2 - 2 * a * dot(th, y)
    # `ppExcess_sq_mul_le`
    if ny2 != 0:
        assert a * a * ny2 <= c * c / ny2


def test_pdf_ratio_sign():
    """Sign lemma: ||y+th||^2 - ||y-th||^2 = 4 <th, y>."""
    rng = random.Random(5)
    for _ in range(50):
        y = [rand_frac(rng) for _ in range(4)]
        th = [rand_frac(rng) for _ in range(4)]
        yp = [a + b for a, b in zip(y, th)]
        ym = [a - b for a, b in zip(y, th)]
        assert dot(yp, yp) - dot(ym, ym) == 4 * dot(th, y)


# ---------------------------------------------------------------------------------------------
# Variance formulas


def var_app(sig2, K, xi_, d):
    return (1 - xi_) * sig2 + xi_ * sig2 / K + 2 * xi_**2 * d**2 / (K - 3)


def var_main(sig2, K, xi_, s2v, d):
    return (1 - xi_) * sig2 + xi_ * s2v / K + 2 * xi_**2 * d**2 / (K - 3)


def test_var_example():
    assert var_main(F(1), 10, F(1, 10), F(70), F(1)) == F(561, 350)
    assert var_app(F(1), 10, F(1, 10), F(1)) == F(639, 700)


def test_var_main_minus_app():
    rng = random.Random(6)
    for _ in range(100):
        sig2, K = F(rng.randint(1, 9), 4), rng.randint(4, 30)
        x, s, d = F(rng.randint(0, 10), 10), F(rng.randint(1, 99), 3), rand_frac(rng)
        assert var_main(sig2, K, x, s, d) - var_app(sig2, K, x, d) == x * (s - sig2) / K


def test_var_main_ge_unshrunk():
    """`varMain_ge`: with xi = sig2 (K-3)/s2 and s2 >= K sig2, Eq. (3) >= sig2."""
    rng = random.Random(7)
    for _ in range(200):
        K = rng.randint(4, 30)
        sig2 = F(rng.randint(1, 20), 5)
        s = K * sig2 + F(rng.randint(0, 200), 7)
        x = sig2 * (K - 3) / s
        assert x * s / K == sig2 * (K - 3) / K  # `varMain_middle`
        assert var_main(sig2, K, x, s, rand_frac(rng)) >= sig2


def test_posterior_moments():
    """Eqs. (10)-(11) with Gamma((K-3)/2, rate s2/2): mean a/r, variance a/r^2."""
    rng = random.Random(8)
    for _ in range(100):
        K = rng.randint(4, 30)
        sig2 = F(rng.randint(1, 20), 5)
        s = F(rng.randint(1, 300), 7)
        d = rand_frac(rng)
        a, r = F(K - 3, 2), s / 2
        mean, var = a / r, a / r**2
        x = sig2 * (K - 3) / s
        first = (1 - sig2 * mean) * sig2
        second = sig2**2 * (mean / K + d**2 * var)
        assert first == (1 - x) * sig2
        assert second == x * sig2 / K + 2 * x**2 * d**2 / (K - 3)
        assert first + second == var_app(sig2, K, x, d)


def test_eq3_too_small():
    """`var_collapse_example`: K = 4, sigma = 1, m = (-1/10, 0, 0, 1/10), xi capped at 1."""
    x = xi([F(1)] * 4, CLOSE, 0)
    s, d = s2(CLOSE), [v - mbar(CLOSE) for v in CLOSE]
    assert x == 1
    assert (var_main(F(1), 4, x, s, d[0]), var_app(F(1), 4, x, d[0])) == (F(1, 40), F(27, 100))
    assert (var_main(F(1), 4, x, s, d[1]), var_app(F(1), 4, x, d[1])) == (F(1, 200), F(1, 4))


def test_eq3_direction():
    """`varApp_le_varMain` (cap not binding, K >= 4), `varMain_lt_varApp` (s^2 < sigma^2), and
    `varMain_capped_le` (xi = 1)."""
    rng = random.Random(22)
    for _ in range(300):
        K, sig2, s = rng.randint(4, 30), F(rng.randint(1, 20), 5), F(rng.randint(1, 300), 9)
        d = rand_frac(rng)
        raw = sig2 * (K - 3) / s
        if raw <= 1:
            assert var_app(sig2, K, raw, d) <= var_main(sig2, K, raw, s, d)
        if s < sig2:
            for x in (raw, min(raw, F(1))):
                assert var_main(sig2, K, x, s, d) < var_app(sig2, K, x, d)
        if d * d <= s:
            assert var_main(sig2, K, F(1), s, d) <= s * (F(1, K) + F(2, K - 3))
            assert var_app(sig2, K, F(1), d) >= sig2 / K


def test_eq9_can_be_negative():
    """`varApp_neg_example`: K = 10, sigma^2 = s^2 = 1, d = 0, xi = 7."""
    assert var_app(F(1), 10, F(7), F(0)) == F(-53, 10)


# ---------------------------------------------------------------------------------------------
# Appendix B's posterior


def test_precision_form():
    """`precision_form`: the two lines of Eq. (4)."""
    rng = random.Random(23)
    for _ in range(100):
        sig2 = F(rng.randint(1, 20), 5)
        tau2 = sig2 + F(rng.randint(1, 50), 7)
        mu, mk = rand_frac(rng), rand_frac(rng)
        p, q = 1 / (tau2 - sig2), 1 / sig2
        assert (p * mu + q * mk) / (p + q) == mu + (1 - sig2 / tau2) * (mk - mu)
        assert 1 / (p + q) == (1 - sig2 / tau2) * sig2


def hier_var(sig2, K, d, e, v):
    return (1 - sig2 * e) * sig2 + sig2**2 * (e / K + d**2 * v)


@pytest.mark.parametrize("seed", range(30))
def test_hierarchical_variance(seed):
    """`armPost_mean`, `armPost_variance`, `variance_armMean`, exactly, for a law of l = 1/tau^2 on
    finitely many points of (0, 1/sigma^2]. Only the first two moments of the normal laws enter."""
    rng = random.Random(300 + seed)
    K, sig2 = rng.randint(4, 12), F(rng.randint(1, 9), 4)
    mb, mk = rand_frac(rng), rand_frac(rng)
    pts = [F(rng.randint(1, 20), 20) / sig2 for _ in range(4)]
    w = [F(rng.randint(1, 9)) for _ in pts]
    w = [x / sum(w) for x in w]
    first = second = cond_second = F(0)
    for p, ell in zip(w, pts):
        # E[mu_k | mu, l] = (1 - sig2 l) mk + sig2 l mu, with mu | l of mean mb, variance 1/(K l)
        a, b = (1 - sig2 * ell) * mk, sig2 * ell
        mean = a + b * mb
        sq = mean**2 + b**2 / (K * ell)
        first += p * mean
        cond_second += p * sq
        second += p * (sq + (1 - sig2 * ell) * sig2)
    e = sum(p * ell for p, ell in zip(w, pts))
    v = sum(p * ell**2 for p, ell in zip(w, pts)) - e**2
    d = mk - mb
    assert first == mk - sig2 * d * e
    assert cond_second - first**2 == sig2**2 * (e / K + d**2 * v)
    assert second - first**2 == hier_var(sig2, K, d, e, v)


@pytest.mark.parametrize("shift", [3, 1])
def test_hier_var_at_gamma_moments(shift):
    """`hierVar_gamma`: Eq. (9), and the alternative prior with K - 1 for K - 3."""
    rng = random.Random(24)
    for _ in range(100):
        K, sig2 = rng.randint(4, 30), F(rng.randint(1, 20), 5)
        s, d, N = F(rng.randint(1, 300), 7), rand_frac(rng), K - shift
        x = sig2 * N / s
        got = hier_var(sig2, K, d, N / s, 2 * N / s**2)
        assert got == (1 - x) * sig2 + x * sig2 / K + 2 * x**2 * d**2 / N
        if shift == 3:
            assert got == var_app(sig2, K, x, d)


def test_truncated_gamma_posterior_mc():
    """Numerical: `armPost_truncGamma`. Simulates tau^-2 from the truncated Gamma law, then mu, then
    mu_k, and compares the variance with the formula at the truncated moments (by quadrature)."""
    rng = np.random.default_rng(25)
    K, sig2, s, mb, mk = 6, 1.0, 4.0, 0.0, 1.5
    g = stats.gamma((K - 3) / 2, scale=2 / s)
    mass = g.cdf(1 / sig2)
    e, e2 = (
        integrate.quad(lambda x, j=j: x**j * g.pdf(x), 0, 1 / sig2)[0] / mass for j in (1, 2)
    )
    ell = g.ppf(rng.random(400_000) * mass)
    mu = mb + rng.standard_normal(ell.size) / np.sqrt(K * ell)
    arm = mu + (1 - sig2 * ell) * (mk - mu)
    arm = arm + rng.standard_normal(ell.size) * np.sqrt(np.maximum(1 - sig2 * ell, 0) * sig2)
    d = mk - mb
    assert abs(arm.mean() - (mk - sig2 * d * e)) < 0.01
    assert abs(arm.var() - hier_var(sig2, K, d, e, e2 - e**2)) < 0.01


@pytest.mark.parametrize("q", [0, 1])
@pytest.mark.parametrize("K", [4, 5, 9])
def test_flat_prior_posterior(K, q):
    """Numerical: `flat_posterior` (q = 0) and `inv_prior_posterior` (q = 1). The ratio of
    prior times likelihood to normal density times inverse-gamma density does not depend on
    (mu, tau^2)."""
    m = np.array([0.3 * k * k - k for k in range(K)])
    mb, s = m.mean(), ((m - m.mean()) ** 2).sum()
    ratios = []
    for mu in (-1.0, 0.2, 3.0):
        for t in (0.4, 1.0, 7.0):
            dens = np.prod(stats.norm.pdf(m, mu, math.sqrt(t))) * t**-q
            post = stats.norm.pdf(mu, mb, math.sqrt(t / K))
            post *= stats.invgamma.pdf(t, (K - 3) / 2 + q, scale=s / 2)
            ratios.append(dens / post)
    assert max(ratios) / min(ratios) - 1 < 1e-9


def test_flat_posterior_improper_at_three():
    """Numerical: `flat_posterior_improper`. At K = 3 the density of tau^2 is exp(-b/t)/t, whose
    integral over (c, T) grows like log T; at K = 4 it converges."""
    b, c = 0.7, 1.0
    # substitute t = exp(u)
    mass = [integrate.quad(lambda u: math.exp(-b * math.exp(-u)), math.log(c), U)[0]
            for U in (20, 40, 80)]
    assert abs((mass[1] - mass[0]) - 20) < 1e-6
    assert abs((mass[2] - mass[1]) - 40) < 1e-6
    four = [integrate.quad(lambda u: math.exp(-b * math.exp(-u) - u / 2), 0, U)[0]
            for U in (40, 80)]
    assert abs(four[1] - four[0]) < 1e-6


def test_mixture():
    """`mixPost_mean`, `mixPost_variance`: moments of the two-component normal mixture."""
    rng = random.Random(9)
    for _ in range(100):
        x, mk, mb = F(rng.randint(0, 10), 10), rand_frac(rng), rand_frac(rng)
        sig2, K = F(rng.randint(1, 9), 4), rng.randint(2, 20)
        mean = (1 - x) * mk + x * mb
        second = (1 - x) * (sig2 + mk**2) + x * (sig2 / K + mb**2)
        assert mean == mb + (1 - x) * (mk - mb)
        assert second - mean**2 == (
            (1 - x) * sig2 + sig2 * x / K + x * (1 - x) * (mk - mb) ** 2)


def test_mc_eq3_coverage():
    """Numerical, not in Lean: average coverage of m_JS +- 1.96 sqrt(V) at sigma = 1. Eq. (3) as
    printed stays above 95% in these cells, although s^2 < sigma^2 happens in a fifth of samples
    at K = 4 with equal means."""
    rng = np.random.default_rng(26)
    for mu in (np.zeros(4), np.linspace(-1, 1, 4), np.linspace(-1, 1, 5), np.zeros(20)):
        K = len(mu)
        m = mu + rng.standard_normal((100_000, K))
        mb = m.mean(1, keepdims=True)
        d = m - mb
        s = (d**2).sum(1, keepdims=True)
        x = np.minimum((K - 3) / s, 1)
        v3 = (1 - x) + x * s / K + 2 * x**2 * d**2 / (K - 3)
        cover = (np.abs(mb + (1 - x) * d - mu) <= 1.96 * np.sqrt(v3)).mean()
        assert cover > 0.95
        if K == 4 and not mu.any():
            assert abs((s < 1).mean() - 0.199) < 0.01


# ---------------------------------------------------------------------------------------------
# Appendix A: E[(K - 3)/s^2] = 1/tau^2


def inv_chi2_mean(d, n=40_000, umax=40.0):
    """E[1/chi^2_d] for d >= 3, by the midpoint rule after the substitution x = u^2:
    (2^(d/2) Gamma(d/2))^(-1) * int_0^inf 2 u^(d-3) exp(-u^2/2) du."""
    h = umax / n
    us = ((i + 0.5) * h for i in range(n))
    tot = sum(2 * u ** (d - 3) * math.exp(-u * u / 2) for u in us)
    return tot * h / (2 ** (d / 2) * math.gamma(d / 2))


def test_app_a_precision_fails_at_three():
    """`integral_K3_div_s2_card_three`: at K = 3 the variable (K - 3)/s^2 is zero for all data."""
    rng = random.Random(27)
    for _ in range(20):
        m = [rand_frac(rng) + F(k, 100) for k in range(3)]
        assert s2(m) == 0 or (len(m) - 3) / s2(m) == 0


@pytest.mark.parametrize("K", [4, 5, 6, 9, 14, 20])
def test_app_a_precision(K):
    """`integral_K3_div_s2` (numerical quadrature, not exact): with m_k ~ N(c, tau^2) i.i.d.,
    s^2 / tau^2 ~ chi^2_{K-1}, so (K - 3) E[tau^2 / s^2] = 1."""
    assert abs((K - 3) * inv_chi2_mean(K - 1) - 1) < 1e-6


# ---------------------------------------------------------------------------------------------
# Heteroscedastic counterexample

K_CX = 20
CX_MU = [F(2)] + [F(0)] * 19
CX_SIG = [F(1)] + [F(1, 10**6)] * 19
CX_RAD = [F(9, 4)] + [F(1, 100)] * 19


def test_cx_mle_risk():
    assert sum(CX_SIG) == 1 + F(19, 10**6)


def test_cx_bad_prob_and_bound():
    bad = sum(s / r for s, r in zip(CX_SIG, CX_RAD))
    assert bad == F(4, 9) + F(19, 10**4)
    lower = F(29, 10) * (1 - bad)
    assert lower > F(8, 5) > sum(CX_SIG)
    assert F(173, 100) ** 2 >= F(29, 10)


@pytest.mark.parametrize("seed", range(30))
def test_cx_pointwise(seed):
    """`cx_pointwise`: on the good event, (m_0^JS - 2)^2 >= 29/10 and xi_0 = 1."""
    rng = random.Random(200 + seed)
    m = [F(2) + F(rng.randint(-149, 149), 100)] + [F(rng.randint(-99, 99), 1000) for _ in range(19)]
    assert all((m[k] - CX_MU[k]) ** 2 < CX_RAD[k] for k in range(K_CX))
    assert xi(CX_SIG, m, 0) == 1
    assert (js(CX_SIG, m, 0) - 2) ** 2 >= F(29, 10)


# ---------------------------------------------------------------------------------------------
# Monte Carlo sanity checks (numerical, seeded)


def mc_risk(mu, sig, reps, seed):
    rng = random.Random(seed)
    K = len(mu)
    tot_js = tot_mle = 0.0
    for _ in range(reps):
        m = [mu[k] + math.sqrt(sig[k]) * rng.gauss(0, 1) for k in range(K)]
        mb = sum(m) / K
        s = sum((x - mb) ** 2 for x in m)
        for k in range(K):
            x = min(sig[k] * (K - 3) / s, 1.0) if s > 0 else 0.0
            e = mb + (1 - x) * (m[k] - mb)
            tot_js += (e - mu[k]) ** 2
            tot_mle += (m[k] - mu[k]) ** 2
    return tot_js / reps, tot_mle / reps


def test_mc_homoscedastic_dominates():
    js_r, mle_r = mc_risk([0.0, 0.5, 1.0, 3.0, -1.0], [1.0] * 5, 20000, 11)
    assert js_r < mle_r


def test_mc_counterexample():
    js_r, mle_r = mc_risk([2.0] + [0.0] * 19, [1.0] + [1e-6] * 19, 20000, 12)
    assert js_r > 1.6 > mle_r


def test_mc_milder_counterexample():
    """Not in Lean: the failure persists with a 10x (not 1000x) ratio of standard errors. Eq. (1)
    has about 3 times the sample means' compound MSE."""
    js_r, mle_r = mc_risk([2.0] + [0.0] * 19, [1.0] + [0.01] * 19, 20000, 13)
    assert js_r > 2.5 * mle_r


def test_mc_two_to_one_counterexample():
    """Not in Lean: ten arms, one with twice the standard error of the rest and a mean three of its
    standard errors away. Eq. (1) has about 1.7 times the sample means' compound MSE."""
    js_r, mle_r = mc_risk([3.0] + [0.0] * 9, [1.0] + [0.25] * 9, 20000, 16)
    assert abs(mle_r - 3.25) < 0.1
    assert js_r > 1.5 * mle_r


def test_mc_app_a_precision():
    """Seeded simulation of `integral_K3_div_s2` at K = 12, c = 1, tau = 3/2."""
    rng = random.Random(14)
    K, tau, reps = 12, 1.5, 20000
    tot = 0.0
    for _ in range(reps):
        m = [1.0 + tau * rng.gauss(0, 1) for _ in range(K)]
        mb = sum(m) / K
        tot += (K - 3) / sum((x - mb) ** 2 for x in m)
    assert abs(tot / reps * tau**2 - 1) < 0.03


# ---------------------------------------------------------------------------------------------
# Stein's unbiased risk estimate for Eq. (1) without the clip (the note's hand calculation)


def test_sure_threshold_algebra():
    """Not in Lean: with c = K - 3, (c^2 + 4c) x > 2c (K - 1)/K iff x > 2 (K - 1)/(K (K + 1))."""
    for K in range(4, 60):
        c = F(K - 3)
        assert (c * c + 4 * c) * F(2 * (K - 1), K * (K + 1)) == 2 * c * F(K - 1, K)


def test_mc_sure_heteroscedastic():
    """Not in Lean: the hand-derived risk formula for Eq. (1) without the clip, unequal sigma_k.

    With g_k = -c sigma_k^2 d_k / s^2, c = K - 3 and d_k = m_k - mbar, the excess loss over the
    sample means is sum g_k^2 + 2 sum (m_k - mu_k) g_k. Stein's identity gives its expectation as
    that of (c^2 + 4c) sum sigma_k^4 d_k^2 / s^4 - 2c ((K - 1)/K) sum sigma_k^4 / s^2. The
    simulation compares the two (paired, within four standard errors).
    """
    rng = random.Random(15)
    K, reps = 10, 40000
    c = K - 3
    mu = [3.0] + [0.0] * (K - 1)
    sig2 = [1.0] + [0.09] * (K - 1)
    diffs, direct_tot = [], 0.0
    for _ in range(reps):
        m = [mu[k] + math.sqrt(sig2[k]) * rng.gauss(0, 1) for k in range(K)]
        mb = sum(m) / K
        d = [x - mb for x in m]
        s = sum(x * x for x in d)
        g = [-c * sig2[k] * d[k] / s for k in range(K)]
        direct = sum(x * x for x in g) + 2 * sum((m[k] - mu[k]) * g[k] for k in range(K))
        first = (c * c + 4 * c) * sum(sig2[k] ** 2 * d[k] ** 2 for k in range(K)) / s**2
        second = 2 * c * (K - 1) / K * sum(v * v for v in sig2) / s
        diffs.append(direct - (first - second))
        direct_tot += direct
    mean = sum(diffs) / reps
    se = math.sqrt(sum((x - mean) ** 2 for x in diffs) / (reps - 1) / reps)
    assert abs(mean) < 4 * se
    assert direct_tot / reps > 5  # far worse than the sample means (risk 1.81) in this instance


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
