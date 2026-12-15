# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "scipy", "numpy"]
# ///
"""Exact-arithmetic mirror of `ExperimentLib/Papers/BergerHsu/`.

Berger & Hsu, "Bioequivalence trials, intersection-union tests and equivalence confidence sets"
(Statistical Science 11(4), 1996), with Theorems 1-2 from Berger (1982). The general results
(Theorems 1, 2, 4, 5, the TOST in the pivotal model, the intervals (8), (16), (18)-(19)) are checked
on finite probability spaces with rational atom weights (`fractions.Fraction`), as in the Lean
files. The distributional claims (Tables 1-2, the closed form of F(b), alpha*, Chow and Shao's
alpha_0, the size of the IUT in Section 6.2) use scipy in floating point.
"""

import itertools
import math
import random
from fractions import Fraction as F

import numpy as np
import pytest
from scipy import integrate, special, stats

RNG = random.Random(20261212)


# ---------------------------------------------------------------------------------------------
# finite probability spaces


def rand_weights(n):
    raw = [RNG.randint(1, 9) for _ in range(n)]
    s = sum(raw)
    return [F(r, s) for r in raw]


def prob(w, ev):
    return sum((w[x] for x in ev), F(0))


def rand_event(n):
    return {x for x in range(n) if RNG.random() < 0.6}


# ---------------------------------------------------------------------------------------------
# Theorems 1 and 2


def test_theorem_1_any_dependence():
    """IUT of tests with levels alpha_i is level max alpha_i on the union null."""
    for _ in range(300):
        n, k, npar = 8, 3, 5
        laws = [rand_weights(n) for _ in range(npar)]
        regions = [rand_event(n) for _ in range(k)]
        nulls = [{p for p in range(npar) if RNG.random() < 0.5} for _ in range(k)]
        levels = [
            max((prob(laws[p], regions[i]) for p in nulls[i]), default=F(0)) for i in range(k)
        ]
        inter = set(range(n))
        for r in regions:
            inter &= r
        for i in range(k):
            for p in nulls[i]:
                assert prob(laws[p], inter) <= max(levels)


def test_bonferroni_keep_one():
    """P(cap R_j) >= P(R_i) - sum_{j != i} (1 - P(R_j)) (`real_iInter_ge`)."""
    for _ in range(500):
        n, k = 9, 4
        w = rand_weights(n)
        regions = [rand_event(n) for _ in range(k)]
        inter = set(range(n))
        for r in regions:
            inter &= r
        for i in range(k):
            lower = prob(w, regions[i]) - sum(1 - prob(w, regions[j]) for j in range(k) if j != i)
            assert prob(w, inter) >= lower


def test_counterexample_limit_condition():
    """Two size-1/2 tests under the fair coin form an IUT of size 0 (`iut_size_counterexample`)."""
    w = [F(1, 2), F(1, 2)]
    r1, r2 = {0}, {1}
    assert prob(w, r1) == prob(w, r2) == F(1, 2)
    assert prob(w, r1 & r2) == 0


# ---------------------------------------------------------------------------------------------
# Theorems 4 and 5


def test_theorem_4():
    """Rejecting when C(X) misses Theta_0 is level alpha when C has coverage 1 - alpha."""
    for _ in range(200):
        n, npar = 6, 4
        laws = [rand_weights(n) for _ in range(npar)]
        conf = {x: {p for p in range(npar) if RNG.random() < 0.6} for x in range(n)}
        alpha = max(1 - prob(laws[p], {x for x in range(n) if p in conf[x]}) for p in range(npar))
        theta0 = {p for p in range(npar) if RNG.random() < 0.5}
        reject = {x for x in range(n) if not (conf[x] & theta0)}
        for p in theta0:
            assert prob(laws[p], reject) <= alpha


def test_theorem_5():
    for _ in range(300):
        n = 7
        w = rand_weights(n)
        g = F(RNG.randint(-5, 5), 2)
        up = [F(RNG.randint(-8, 8), 2) for _ in range(n)]
        lo = [F(RNG.randint(-8, 8), 2) for _ in range(n)]
        a1 = 1 - prob(w, {x for x in range(n) if g < up[x]})
        a2 = 1 - prob(w, {x for x in range(n) if lo[x] < g})
        both = prob(w, {x for x in range(n) if lo[x] < g < up[x]})
        assert both >= 1 - (a1 + a2)


# ---------------------------------------------------------------------------------------------
# the TOST in the pivotal model (finite pivot law)


def rand_pivot(n):
    w = rand_weights(n)
    zs = [F(RNG.randint(-12, 12), 4) for _ in range(n)]
    ws = [F(RNG.randint(1, 8), 4) for _ in range(n)]
    return w, zs, ws


def tost_reject(d, s, tl, tu, cl, cu):
    return cl < (d - tl) / s and (d - tu) / s < -cu


def test_tost_level_and_boundary():
    """Every null point has P(reject) <= the larger level; the boundary sequence approaches it."""
    for _ in range(100):
        n = 10
        w, zs, ws = rand_pivot(n)
        tl, tu = F(-1), F(1)
        cl, cu = F(RNG.randint(0, 6), 4), F(RNG.randint(0, 6), 4)
        a_lo = prob(w, {x for x in range(n) if cl < zs[x] / ws[x]})
        a_up = prob(w, {x for x in range(n) if zs[x] / ws[x] < -cu})
        top = max(a_lo, a_up)
        for delta in [F(-3), F(-1), F(1), F(2)]:
            for sigma in [F(1, 10), F(1), F(5)]:
                p = prob(
                    w,
                    {
                        x
                        for x in range(n)
                        if tost_reject(delta + sigma * zs[x], sigma * ws[x], tl, tu, cl, cu)
                    },
                )
                assert p <= top
        # boundary of the larger level, sigma small: rejection probability equals that level
        delta = tu if a_up >= a_lo else tl
        sigma = F(1, 10**6)
        p = prob(
            w,
            {x for x in range(n) if tost_reject(delta + sigma * zs[x], sigma * ws[x], tl, tu, cl, cu)},
        )
        assert p == top


# ---------------------------------------------------------------------------------------------
# equations (8), (16), (18)-(19)


def ci16(t, d, s):
    return (min(F(0), d - t * s), max(F(0), d + t * s))


def in_inv(t, d, s, th):
    return (th >= 0 and -t <= (d - th) / s) or (th < 0 and (d - th) / s <= t)


def rand_q(a=-20, b=20, den=4):
    return F(RNG.randint(a, b), den)


def test_eq_8_and_16():
    for _ in range(3000):
        t, d = rand_q(0, 12), rand_q()
        s = F(RNG.randint(1, 12), 4)
        tl, tu = -F(RNG.randint(1, 12), 4), F(RNG.randint(1, 12), 4)
        rej = tost_reject(d, s, tl, tu, t, t)
        assert rej == (tl < d - t * s and d + t * s < tu)
        lo, hi = ci16(t, d, s)
        assert rej == (tl < lo and hi < tu)


def test_eq_18_19_inversion():
    for _ in range(3000):
        t, d = rand_q(0, 12), rand_q()
        s = F(RNG.randint(1, 12), 4)
        th = rand_q()
        lo, hi = ci16(t, d, s)
        if th != 0:
            assert in_inv(t, d, s, th) == (lo <= th <= hi)
        else:
            assert in_inv(t, d, s, th) == (d + t * s >= 0)
            assert lo <= 0 <= hi


def coverage_16(w, zs, ws, t, sigma, delta):
    out = set()
    for x in range(len(w)):
        lo, hi = ci16(t, delta + sigma * zs[x], sigma * ws[x])
        if lo <= delta <= hi:
            out.add(x)
    return prob(w, out)


def coverage_inv(w, zs, ws, t, sigma, delta):
    return prob(
        w,
        {x for x in range(len(w)) if in_inv(t, delta + sigma * zs[x], sigma * ws[x], delta)},
    )


def test_eq_16_exact_coverage():
    for _ in range(200):
        n = 9
        w, zs, ws = rand_pivot(n)
        t = F(RNG.randint(0, 6), 4)
        sigma = F(RNG.randint(1, 8), 4)
        p_lo = prob(w, {x for x in range(n) if zs[x] / ws[x] < -t})
        p_hi = prob(w, {x for x in range(n) if t < zs[x] / ws[x]})
        for delta in [F(1, 3), F(2), F(7)]:
            assert coverage_16(w, zs, ws, t, sigma, delta) == 1 - p_lo
        for delta in [F(-1, 3), F(-2)]:
            assert coverage_16(w, zs, ws, t, sigma, delta) == 1 - p_hi
        assert coverage_16(w, zs, ws, t, sigma, F(0)) == 1
        assert coverage_inv(w, zs, ws, t, sigma, F(0)) == 1 - p_lo


# ---------------------------------------------------------------------------------------------
# Section 5.2, Section 4.3 and equation (26): algebra


def test_equal_tailed_unique():
    alpha = F(1, 20)
    for k in range(11):
        a1 = F(k, 100)
        a2 = 2 * alpha - a1
        assert (max(a1, a2) == alpha) == (a1 == alpha)


def test_t1star_identity():
    """T1*^2 = T1^2 (n + m d^2)/(n + m), exactly."""
    for _ in range(500):
        m, n = RNG.randint(1, 30), RNG.randint(1, 30)
        dl = F(RNG.randint(1, 20), 10)
        num, s = rand_q(), F(RNG.randint(1, 9), 3)
        t1sq = num**2 / (s**2 * (F(1, m) + dl**2 / n))
        t1starsq = num**2 / (s**2 * (F(1, m) + F(1, n)))
        assert t1starsq == t1sq * (n + m * dl**2) / (n + m)
    # m = n: the T2* size is P(T < -sqrt(2/(1 + dU^2)) t)
    m = n = 7
    du = F(5, 4)
    assert F(n + m, n + m * du**2) == F(2) / (1 + du**2)


def test_liu_chow_26():
    for a1, a2 in itertools.product([F(k, 20) for k in range(21)], repeat=2):
        assert max(a1, a2) <= 1 - (1 - a1) * (1 - a2)


def test_crossover_variance():
    """Var D = (sigma_T^2 + sigma_R^2)/4 (1/m + 1/n): D = (mean1 + mean2)/2 of independent
    intrasubject differences, each with variance sigma_T^2 + sigma_R^2."""
    for m, n in [(3, 5), (10, 10), (7, 2)]:
        st2, sr2 = F(3), F(5)
        var = F(1, 4) * ((st2 + sr2) / m + (st2 + sr2) / n)
        assert var == (sr2 + st2) / 4 * (F(1, m) + F(1, n))


# ---------------------------------------------------------------------------------------------
# Section 4.2: f(b), F(b) and alpha*


def fb(b, r):
    return special.gamma((r + 1) / 2) / (special.gamma(r / 2) * math.sqrt(math.pi)) * math.sin(b) ** (
        r - 1
    )


def F_closed(b, r):
    if r % 2:
        return b / math.pi - 1 / (2 * math.sqrt(math.pi)) * sum(
            math.sin(b) ** (2 * k - 1) * math.cos(b) * special.gamma(k) / special.gamma(k + 0.5)
            for k in range(1, (r - 1) // 2 + 1)
        )
    return 0.5 - 0.5 / math.sqrt(math.pi) * sum(
        math.sin(b) ** (2 * k - 2) * math.cos(b) * special.gamma(k - 0.5) / special.gamma(k)
        for k in range(1, r // 2 + 1)
    )


@pytest.mark.parametrize("r", [2, 3, 4, 5, 10, 11, 30])
def test_F_closed_form(r):
    assert integrate.quad(lambda x: fb(x, r), 0, math.pi)[0] == pytest.approx(1, abs=1e-10)
    for b in [0.3, 1.0, 2.0, 3 * math.pi / 4, 3.0]:
        assert integrate.quad(lambda x: fb(x, r), 0, b)[0] == pytest.approx(F_closed(b, r), abs=1e-10)


def test_alpha_star():
    a4 = 1 - F_closed(3 * math.pi / 4, 4)
    a5 = 1 - F_closed(3 * math.pi / 4, 5)
    assert a4 == pytest.approx(0.5 - 5 * math.sqrt(2) / 16, abs=1e-12)
    assert a5 == pytest.approx(0.25 - 2 / (3 * math.pi), abs=1e-12)
    assert a4 > 0.05 > a5
    # alpha* decreases in r, so 0.05 > alpha* exactly for r >= 5
    vals = [1 - F_closed(3 * math.pi / 4, r) for r in range(2, 61)]
    assert all(x > y for x, y in itertools.pairwise(vals))
    assert [r for r in range(2, 61) if vals[r - 2] < 0.05] == list(range(5, 61))


def test_polar_density_of_B():
    """(Z, chi_r) in polar coordinates around (1, 0): the angle has density prop. to sin^(r-1)."""
    r = 5
    rng = np.random.default_rng(1)
    z = rng.standard_normal(400_000)
    s = np.sqrt(rng.chisquare(r, 400_000))
    b = np.arccos(z / np.hypot(z, s))
    for q in [0.5, 1.5, 2.5]:
        assert np.mean(b <= q) == pytest.approx(F_closed(q, r), abs=4e-3)


# ---------------------------------------------------------------------------------------------
# Tables 1 and 2, Chow and Shao, Section 6.2


def tost_power(delta, sig, r=30, alpha=0.05):
    th = math.log(1.25)
    t = stats.t.ppf(1 - alpha, r)

    def f(u):
        se = sig * math.sqrt(u / r)
        hi = stats.norm.cdf((th - t * se - delta) / sig)
        lo = stats.norm.cdf((-th + t * se - delta) / sig)
        return max(0.0, hi - lo) * stats.chi2.pdf(u, r)

    return integrate.quad(f, 0, np.inf, limit=200)[0]


def test_table_1_tost_rows():
    th = math.log(1.25)
    sig = [0.04, 0.08, 0.12, 0.16, 0.20, 0.30]
    boundary = [0.050, 0.050, 0.031, 0.003, 0.000, 0.000]
    equal = [1.000, 0.720, 0.158, 0.007, 0.000, 0.000]
    for s, b, e in zip(sig, boundary, equal):
        assert round(tost_power(th, s), 3) == b
        assert round(tost_power(0.0, s), 3) == e


def test_table_2():
    printed = {5: 0.070, 10: 0.071, 15: 0.072, 20: 0.072, 30: 0.073, 10**6: 0.073}
    for n, v in printed.items():
        r = 2 * n - 2
        size = stats.t.cdf(-math.sqrt(2 / (1 + 1.25**2)) * stats.t.ppf(0.95, r), r)
        assert round(size, 3) == v


def test_chow_shao_alpha0():
    """The printed alpha_0 follow from alpha_0 = P(T_{n*-1} > sqrt(2 F_{0.10; 2, n*-2})). If TL is
    sqrt((n*-2)/(n*-1)) T_{n*-1}, as a one-sample Hotelling ellipse implies, the values are lower."""
    printed = {5: 0.017, 10: 0.017, 15: 0.017, 20: 0.016, 30: 0.016, 10**5: 0.016}
    for m, v in printed.items():
        ns = 2 * m
        f = stats.f.ppf(0.90, 2, ns - 2)
        assert round(stats.t.sf(math.sqrt(2 * f), ns - 1), 3) == v
        alt = stats.t.sf(math.sqrt(2 * f * (ns - 1) / (ns - 2)), ns - 1)
        assert alt <= stats.t.sf(math.sqrt(2 * f), ns - 1)
    assert round(stats.t.sf(math.sqrt(2 * stats.f.ppf(0.9, 2, 8) * 9 / 8), 9), 3) == 0.013


def test_section_6_2_size_below_alpha():
    """IUT of two size-alpha one-sided F tests of the variance ratio (fixed df): size < alpha.
    Combined with a TOST independent of it, the size is max(size_var, alpha * max power)."""
    alpha, d1, d2, kl, ku = 0.05, 50, 50, 0.6, 1 / 0.6
    fu, fl = stats.f.ppf(1 - alpha, d1, d2), stats.f.ppf(alpha, d1, d2)

    def rej(k):
        return max(0.0, stats.f.cdf(ku * fl / k, d1, d2) - stats.f.cdf(kl * fu / k, d1, d2))

    # each one-sided test has size alpha at its boundary
    assert stats.f.sf(fu, d1, d2) == pytest.approx(alpha)
    null = np.concatenate([np.geomspace(1e-3, kl, 4000), np.geomspace(ku, 1e3, 4000)])
    inside = np.geomspace(kl, ku, 4000)
    size_var = max(rej(k) for k in null)
    max_power = max(rej(k) for k in inside)
    assert size_var == pytest.approx(rej(kl))
    assert size_var < 0.024
    assert max(size_var, alpha * max_power) < alpha


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
