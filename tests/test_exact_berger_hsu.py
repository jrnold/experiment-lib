# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "scipy", "numpy"]
# ///
"""Exact-arithmetic mirror of `ExperimentLib/Papers/BergerHsu/`.

Berger & Hsu, "Bioequivalence trials, intersection-union tests and equivalence confidence sets"
(Statistical Science 11(4), 1996), with Theorems 1-2 from Berger (1982). The general results
(Theorems 1, 2, 4, 5, the TOST in the pivotal model, the intervals (8), (16), (18)-(19)) and the
algebra of (24) and (27) are checked with rational arithmetic (`fractions.Fraction`), as in the Lean
files. The distributional claims (Tables 1-2, the closed form of F(b), alpha*, Chow and Shao's
alpha', the sizes in (22) and Section 6.2, the region R2 of Section 4.2) use scipy in floating
point; one check of (22) is a seeded simulation.
"""

import itertools
import math
import random
from fractions import Fraction as F

import numpy as np
import pytest
from scipy import integrate, optimize, special, stats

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
    """Closed bounds, as printed (`coverage_interval_ge`)."""
    for _ in range(300):
        n = 7
        w = rand_weights(n)
        g = F(RNG.randint(-5, 5), 2)
        up = [F(RNG.randint(-8, 8), 2) for _ in range(n)]
        lo = [F(RNG.randint(-8, 8), 2) for _ in range(n)]
        a1 = 1 - prob(w, {x for x in range(n) if g <= up[x]})
        a2 = 1 - prob(w, {x for x in range(n) if lo[x] <= g})
        both = prob(w, {x for x in range(n) if lo[x] <= g <= up[x]})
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


def test_eq_21_interval():
    """Two critical values: the tests reject iff [d - t2 s, d + t1 s] is inside (thL, thU)."""
    for _ in range(3000):
        t1, t2, d = rand_q(0, 12), rand_q(0, 12), rand_q()
        s = F(RNG.randint(1, 12), 4)
        tl, tu = rand_q(-12, 0), rand_q(1, 12)
        assert tost_reject(d, s, tl, tu, t2, t1) == (tl < d - t2 * s and d + t1 * s < tu)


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


def test_eq_26_union_bound():
    """Independent tests: P(at least one rejects) <= 1 - (1 - a1)(1 - a2) (`liuChow_union_le`)."""
    grid = [F(k, 10) for k in range(11)]
    for p1, a1 in itertools.product(grid, repeat=2):
        for p2, a2 in itertools.product(grid, repeat=2):
            if p1 <= a1 and p2 <= a2:
                assert p1 + p2 - p1 * p2 <= 1 - (1 - a1) * (1 - a2)


def test_eq_24_inversion():
    """th'(m - th)/q > -t iff th'th/q < th'm/q + t (`mem_accept24_iff`)."""
    for _ in range(1000):
        th, m = [rand_q(), rand_q()], [rand_q(), rand_q()]
        q, t = F(RNG.randint(1, 20), 4), rand_q(0, 12)
        tm, tt = sum(a * b for a, b in zip(th, m)), sum(a * a for a in th)
        accept = sum(a * (b - a) for a, b in zip(th, m)) / q > -t
        assert accept == (tt / q < tm / q + t)


def test_eq_27_sign():
    """(27) as printed has the wrong sign. The slopes d/s are compared through their squares and
    signs: equal angles mean d_u and d_l have opposite signs and d_u^2 s_l^2 = d_l^2 s_u^2."""

    def printed(delta, v, du):
        return du * (v**2 - delta**2) / (v**2 + 2 * du * delta - delta**2)

    def height_sq(delta, v, d):
        return v**2 - (d - delta) ** 2

    assert printed(F(1), F(2), F(-1, 2)) == F(-3, 4)
    checked = 0
    for _ in range(2000):
        delta, v = F(RNG.randint(1, 12), 4), F(RNG.randint(1, 40), 4)
        du = -F(RNG.randint(1, 40), 4)
        su2 = height_sq(delta, v, du)
        if su2 <= 0:
            continue
        checked += 1
        dl = printed(delta, v, du)
        assert dl < 0
        assert height_sq(delta, v, -dl) > 0
        assert du**2 * height_sq(delta, v, -dl) == dl**2 * su2
    assert checked > 100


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


def test_chow_shao_alpha_prime():
    """The printed alpha' follow from P(T_{n*-1} > sqrt(2 F_{0.10; 2, n*-2})). With S about the
    sample mean T_L is sqrt((n*-2)/(n*-1)) T_{n*-1}, and the size is smaller (`chowShao_isSize`)."""
    printed = {5: 0.017, 10: 0.017, 15: 0.017, 20: 0.016, 30: 0.016, 10**5: 0.016}
    actual = {5: 0.0133, 10: 0.0148, 15: 0.0152, 20: 0.0154, 30: 0.0156, 10**5: 0.0159}
    for m, v in printed.items():
        ns = 2 * m
        c = math.sqrt(2 * stats.f.ppf(0.90, 2, ns - 2))
        k = math.sqrt((ns - 1) / (ns - 2))
        assert round(stats.t.sf(c, ns - 1), 3) == v
        assert round(stats.t.sf(c * k, ns - 1), 4) == actual[m]


def test_chow_shao_recommended_test():
    """The test with critical value t_{alpha,n*-1} (p. 298) has size below alpha; the critical value
    t_{alpha,n*-1} sqrt((n*-2)/(n*-1)) gives alpha. If S were pooled within sequences (n*-2 degrees
    of freedom) the recommended test would have size above alpha instead."""
    size = {5: 0.0419, 10: 0.0458, 15: 0.0472, 20: 0.0479, 30: 0.0486}
    for m, v in size.items():
        ns = 2 * m
        k = math.sqrt((ns - 1) / (ns - 2))
        t = stats.t.ppf(0.95, ns - 1)
        assert round(stats.t.sf(t * k, ns - 1), 4) == v
        assert stats.t.sf(t / k * k, ns - 1) == pytest.approx(0.05)
        assert stats.t.sf(t, ns - 2) > 0.05
    # simulation of T_L itself at n* = 10, l'mu = 0
    x = np.random.default_rng(5).standard_normal((400_000, 10))
    ss = ((x - x.mean(1, keepdims=True)) ** 2).sum(1)
    tl = x.mean(1) / np.sqrt(ss / (10 * 8))
    assert np.mean(tl > stats.t.ppf(0.95, 9)) == pytest.approx(0.0419, abs=1.5e-3)


def new_test_region(r, alpha, sign):
    """R2 of Section 4.2 and Appendix A.1 (alpha > alpha*), with (27) multiplied by `sign`."""
    dd = math.log(1.25)
    k = stats.t.ppf(1 - alpha, r) / math.sqrt(r)

    def cdf_b(b):
        return stats.beta.sf((1 + math.cos(b)) / 2, r / 2, r / 2)

    def inv_b(p):
        return math.acos(max(-1.0, min(1.0, 2 * stats.beta.isf(p, r / 2, r / 2) - 1)))

    b0 = math.atan2(dd / k, -dd)
    v0 = 2 * dd * math.sin(math.pi - b0)
    v1 = math.hypot(-(dd + v0 * math.cos(b0)) - dd, v0 * math.sin(b0))

    def arcs(v):
        if v <= v0:
            return [(b0, math.pi)]
        disc = math.sqrt(max(0.0, (2 * dd * k) ** 2 - (1 + k * k) * (4 * dd * dd - v * v)))
        hi, lo = (2 * dd * k + disc) / (1 + k * k), (2 * dd * k - disc) / (1 + k * k)
        b1 = math.atan2(hi, -2 * dd + k * hi)
        out, av = [], 0.0
        if v < 2 * dd:
            b2 = math.atan2(lo, -2 * dd + k * lo)
            av = 1 - cdf_b(b2)
            out.append((b2, math.pi))
        if v >= v1:

            def angle(d):
                return math.acos(max(-1.0, min(1.0, (d - dd) / v)))

            def dl(du):
                return sign * du * (v * v - dd * dd) / (v * v + 2 * du * dd - dd * dd)

            du = optimize.brentq(
                lambda d: cdf_b(angle(d)) - cdf_b(angle(dl(d))) - (alpha - av), dd - v + 1e-12, 0.0
            )
            if angle(du) >= b1:
                return [*out, (angle(dl(du)), angle(du))]
        return [*out, (inv_b(max(0.0, cdf_b(b1) - (alpha - av))), b1)]

    def in_r2(d, s):
        b = math.atan2(s, d - dd)
        return any(lo <= b <= hi for lo, hi in arcs(math.hypot(d - dd, s)))

    return in_r2


def test_new_test_table_1_and_r2():
    """With the sign of (27) restored, the construction gives the "New" rows of Table 1; as printed,
    the equation for d_u has no root. R2 alone is not unbiased for (6)."""
    dd, r = math.log(1.25), 30
    with pytest.raises(ValueError, match="different signs"):
        new_test_region(r, 0.05, 1)(0.0, 0.5)
    in_r2 = new_test_region(r, 0.05, -1)

    def edge(f, inside, outside):
        for _ in range(20):
            mid = (inside + outside) / 2
            inside, outside = (mid, outside) if f(mid) else (inside, mid)
        return inside

    grid = np.linspace(1e-4, 2.6, 131)
    lo2, hi2, half = np.zeros(131), np.zeros(131), np.zeros(131)
    for i, s in enumerate(grid):
        if in_r2(0.0, s):
            lo2[i] = edge(lambda d, s=s: in_r2(d, s), 0.0, -10.0)
            hi2[i] = edge(lambda d, s=s: in_r2(d, s), 0.0, 10.0)
            half[i] = edge(lambda d, s=s: in_r2(d, s) and in_r2(-d, s), 0.0, 10.0)
    # S*/sigma is chi with r degrees of freedom; D/sigma is normal
    q = (np.arange(4000) + 0.5) / 4000
    chi = np.sqrt(stats.chi2.ppf(q, r))

    def power(theta, sig, lo, hi):
        a, b = np.interp(sig * chi, grid, lo), np.interp(sig * chi, grid, hi)
        return np.mean(stats.norm.cdf((b - theta) / sig) - stats.norm.cdf((a - theta) / sig))

    boundary = {0.08: 0.050, 0.12: 0.047, 0.16: 0.049, 0.20: 0.050, 0.30: 0.050}
    equal = {0.08: 0.720, 0.12: 0.247, 0.16: 0.128, 0.20: 0.092, 0.30: 0.066}
    for sig, value in boundary.items():
        assert power(dd, sig, -half, half) == pytest.approx(value, abs=8e-4)
        assert power(0.0, sig, -half, half) == pytest.approx(equal[sig], abs=8e-4)
    # theta = -3 Delta is in the alternative of (6), theta < Delta
    assert power(dd, 0.12, lo2, hi2) == pytest.approx(0.05, abs=5e-4)
    assert power(-3 * dd, 0.08, lo2, hi2) < 1e-10
    assert power(-3 * dd, 0.30, lo2, hi2) < 0.01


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
