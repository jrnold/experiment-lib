# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact mirror of `ExperimentLib/Papers/LindonSandenShirikian/`.

Lindon, Sanden & Shirikian (arXiv:2205.14762v2, KDD '22), sequential tests of stochastic order
and equality in distribution from DKW confidence bands. The band algebra is checked in exact
rational arithmetic (`fractions.Fraction`) with rational radii; the radii of eqs. (6), (18) and
(19) involve logarithms and square roots, so the closed forms are checked in floating point
against a bisection for the root.

Lean names: `bandU`, `bandL`, `diffU`, `diffL`, `normLow` (corrected l), `normLowPrinted`,
`normUp`, `absLow` (the g of eq. (23)), `dkwEps`, `howardEps`, `howardRoot`, `printedSeq`,
`pValueOf`, `qUpper`, `qLower`, `ecdf`, `closedRoot`, `darlingRobbinsEps`.
"""

from __future__ import annotations

import math
import random
from fractions import Fraction as F
from itertools import combinations, pairwise

import pytest

INF = float("inf")


# ---------------------------------------------------------------------------- bands


def ecdf(sample: list, x) -> F:
    """F_n(x) = n^{-1} #{i : x_i <= x}; x = -inf gives 0."""
    return F(sum(1 for s in sample if s <= x), len(sample))


def band_u(g, eps):
    return min(F(1), g + eps)


def band_l(g, eps):
    return max(F(0), g - eps)


def grid(xs: list, ys: list) -> list:
    """Points where the step functions F_{n_a}, F_{n_b} take every value they take."""
    return [-INF] + sorted(set(xs) | set(ys))


def diffs(xs, ys, ea, eb):
    """(d^l(x), d^u(x)) over the grid, d = F_b - F_a, arm A = xs, arm B = ys."""
    out = []
    for x in grid(xs, ys):
        ga, gb = ecdf(xs, x), ecdf(ys, x)
        out.append((band_l(gb, eb) - band_u(ga, ea), band_u(gb, eb) - band_l(ga, ea)))
    return out


def norm_low(xs, ys, ea, eb):
    """Corrected l = max(0, sup d^l, -inf d^u)."""
    d = diffs(xs, ys, ea, eb)
    return max(F(0), max(dl for dl, _ in d), -min(du for _, du in d))


def norm_low_printed(xs, ys, ea, eb):
    """Printed l = max(|inf d^u|, |sup d^l|) of Corollary 3.3."""
    d = diffs(xs, ys, ea, eb)
    return max(abs(min(du for _, du in d)), abs(max(dl for dl, _ in d)))


def norm_up(xs, ys, ea, eb):
    """u = max(|inf d^l|, |sup d^u|)."""
    d = diffs(xs, ys, ea, eb)
    return max(abs(min(dl for dl, _ in d)), abs(max(du for _, du in d)))


def random_sample(rng: random.Random, n: int, lo: int = 0, hi: int = 40) -> list[F]:
    return [F(rng.randint(lo, hi)) for _ in range(n)]


def random_distinct(rng: random.Random, n: int) -> list[F]:
    return [F(v) for v in rng.sample(range(-50, 50), n)]


# ---------------------------------------------------------------------------- radii


def dkw_eps(n: float, alpha: float) -> float:
    return math.sqrt(math.log(2 / alpha) / (2 * n))


def howard_eps(n: float, alpha: float) -> float:
    return 0.85 * math.sqrt((math.log(math.log(math.e * n)) + 0.8 * math.log(1612 / alpha)) / n)


def root(radius, lo: float = 1e-300, hi: float = 4.0, iters: int = 200) -> float:
    """The level where the decreasing radius(alpha) crosses 0, by bisection in log(alpha) on
    [lo, hi]; returns lo or hi if there is no crossing inside."""
    if radius(hi) > 0:
        return hi
    if radius(lo) <= 0:
        return lo
    tl, th = math.log(lo), math.log(hi)
    for _ in range(iters):
        tm = (tl + th) / 2
        if radius(math.exp(tm)) > 0:
            tl = tm
        else:
            th = tm
    return math.exp(th)


# ---------------------------------------------------------------------------- eq. (6)


@pytest.mark.parametrize("n,alpha", [(1, 0.05), (8, 0.025), (100, 0.5), (1000, 1.9)])
def test_dkw_eps_spec(n, alpha):
    """`two_mul_exp_dkwEps`: 2 exp(-2 n eps^2) = alpha."""
    eps = dkw_eps(n, alpha)
    assert math.isclose(2 * math.exp(-2 * n * eps**2), alpha, rel_tol=1e-12)


# ---------------------------------------------------------------------------- Prop. 3.1, Cor. 3.3


def test_prop31_on_event():
    """`diffL_le_diff_le_diffU`: on the event |G - F| <= eps, d^l <= F_b - F_a <= d^u."""
    rng = random.Random(1)
    for _ in range(300):
        fa = sorted(F(rng.randint(0, 20), 20) for _ in range(5))
        fb = sorted(F(rng.randint(0, 20), 20) for _ in range(5))
        ea, eb = F(rng.randint(1, 6), 20), F(rng.randint(1, 6), 20)
        ga = [min(F(1), max(F(0), f + F(rng.randint(-20, 20), 20) * ea)) for f in fa]
        gb = [min(F(1), max(F(0), f + F(rng.randint(-20, 20), 20) * eb)) for f in fb]
        for a, b, ha, hb in zip(fa, fb, ga, gb):
            assert abs(ha - a) <= ea and abs(hb - b) <= eb
            dl = band_l(hb, eb) - band_u(ha, ea)
            du = band_u(hb, eb) - band_l(ha, ea)
            assert dl <= b - a <= du


def test_cor33_printed_identical_samples():
    """`min_le_normLowPrinted`, `supNorm_lt_normLowPrinted`: identical empirical distribution
    functions give printed l >= min(1, eps_a, eps_b) > 0 although ||d|| = 0; the corrected l is
    0."""
    rng = random.Random(2)
    for _ in range(200):
        xs = random_sample(rng, rng.randint(1, 8))
        ea, eb = F(rng.randint(1, 30), 20), F(rng.randint(1, 30), 20)
        assert norm_low_printed(xs, list(xs), ea, eb) >= min(F(1), ea, eb) > 0
        assert norm_low(xs, list(xs), ea, eb) == 0
        assert norm_up(xs, list(xs), ea, eb) >= 0


def test_cor33_printed_misses_null_for_continuous_data():
    """Not formalized beyond identical samples: with independent continuous samples from one
    distribution, the printed l is positive in every draw, so the printed interval misses
    ||d|| = 0; the corrected interval covers it whenever the test does not reject."""
    rng = random.Random(3)
    alpha = 0.05
    covered_printed = covered_corrected = 0
    reps = 300
    for _ in range(reps):
        n = 30
        xs = [rng.random() for _ in range(n)]
        ys = [rng.random() for _ in range(n)]
        e = F(dkw_eps(n, alpha / 2)).limit_denominator(10**9)
        xs_f = [F(v) for v in xs]
        ys_f = [F(v) for v in ys]
        covered_printed += norm_low_printed(xs_f, ys_f, e, e) == 0
        covered_corrected += norm_low(xs_f, ys_f, e, e) == 0
    assert covered_printed == 0
    assert covered_corrected >= (1 - alpha) * reps


# ---------------------------------------------------------------------------- §3.2.6 equivalences


def bands_disjoint_cdf(xs, ys, ea, eb) -> bool:
    for x in grid(xs, ys):
        ga, gb = ecdf(xs, x), ecdf(ys, x)
        if band_u(ga, ea) < band_l(gb, eb) or band_u(gb, eb) < band_l(ga, ea):
            return True
    return False


def test_sec326_bullets_1_to_4():
    """`normLow_pos_iff`, `sup_inf_iff_exists`, `reject_iff_bands_disjoint`: with the corrected l,
    l > 0 iff (sup d^l > 0 or inf d^u < 0) iff the band on d excludes 0 somewhere iff the CDF
    bands are disjoint somewhere."""
    rng = random.Random(4)
    for _ in range(400):
        xs = random_sample(rng, rng.randint(1, 7))
        ys = random_sample(rng, rng.randint(1, 7))
        ea, eb = F(rng.randint(1, 12), 20), F(rng.randint(1, 12), 20)
        d = diffs(xs, ys, ea, eb)
        b1 = norm_low(xs, ys, ea, eb) > 0
        b2 = max(dl for dl, _ in d) > 0 or min(du for _, du in d) < 0
        b3 = any(dl > 0 or du < 0 for dl, du in d)
        b4 = bands_disjoint_cdf(xs, ys, ea, eb)
        assert b1 == b2 == b3 == b4


def q_upper(sample_sorted: list, q) -> object:
    """Q_n(q) = sup {x : F_n(x) <= q} for distinct values."""
    n = len(sample_sorted)
    if q >= 1:
        return INF
    if q < 0:
        return -INF
    k = math.floor(q * n)  # F_n(x) <= q iff #{x_i <= x} <= floor(nq)
    return sample_sorted[k]


def q_lower(sample_sorted: list, q) -> object:
    """Q_n^->(q) = sup {x : F_n(x) < q} for q > 0, and -inf otherwise, for distinct values."""
    n = len(sample_sorted)
    if q <= 0:
        return -INF
    if q > 1:
        return INF
    k = math.ceil(q * n)  # F_n(x) < q iff #{x_i <= x} <= ceil(nq) - 1
    return sample_sorted[k - 1]


def test_order_statistics():
    """`empirical_quantiles_eq_orderStatistic`: Q_n(p) = x_(floor(np)+1) on [0,1) and
    Q_n^->(p) = x_(ceil(np)) on (0,1], checked against the sup definitions on a grid of x, for
    samples without ties and with them."""
    rng = random.Random(5)
    for rep in range(100):
        size = rng.randint(1, 8)
        xs = sorted(random_distinct(rng, size) if rep % 2 else random_sample(rng, size, hi=4))
        n = len(xs)
        pts = [F(v, 2) for v in range(-120, 121)]
        for num in range(3 * n + 1):
            p = F(num, 3 * n)
            if p < 1:
                le = [x for x in pts if ecdf(xs, x) <= p]
                assert max(le) < xs[math.floor(p * n)] <= min(x for x in pts if x not in le)
                assert q_upper(xs, p) == xs[math.floor(p * n)]
            if p > 0:
                lt = [x for x in pts if ecdf(xs, x) < p]
                assert max(lt) < xs[math.ceil(p * n) - 1]
                assert q_lower(xs, p) == xs[math.ceil(p * n) - 1]


def test_sec326_bullet_5_quantile_bands():
    """`quantile_bands_disjoint_ecdf_iff`: the CDF bands are disjoint at some x iff the quantile
    bands of eq. (7) are disjoint at some p in [0,1] (rational radii, every p where a quantile
    band can change plus the midpoints between them), for samples without ties and with them."""
    rng = random.Random(6)
    for rep in range(400):
        if rep % 2:
            xs = sorted(random_distinct(rng, rng.randint(1, 6)))
            ys = sorted(random_distinct(rng, rng.randint(1, 6)))
        else:
            xs = sorted(random_sample(rng, rng.randint(1, 6), hi=4))
            ys = sorted(random_sample(rng, rng.randint(1, 6), hi=4))
        ea, eb = F(rng.randint(1, 12), 24), F(rng.randint(1, 12), 24)
        crit = {F(0), F(1)}
        for n, e in ((len(xs), ea), (len(ys), eb)):
            for k in range(n + 1):
                for c in (F(k, n) - e, F(k, n) + e):
                    if 0 <= c <= 1:
                        crit.add(c)
        cs = sorted(crit)
        ps = cs + [(a + b) / 2 for a, b in pairwise(cs)]
        quant = False
        for p in ps:
            al, au = q_lower(xs, p - ea), q_upper(xs, p + ea)
            bl, bu = q_lower(ys, p - eb), q_upper(ys, p + eb)
            if au < bl or bu < al:
                quant = True
        assert quant == bands_disjoint_cdf(xs, ys, ea, eb)


# ---------------------------------------------------------------------------- eq. (7)


def test_quantile_band_on_event():
    """`quantile_band`, `quantileR_band`: on |G - F| <= eps, Q^->(p - eps) <= Q(p) <= Q_n(p + eps)
    for the left- and right-continuous quantiles of a discrete F."""
    rng = random.Random(7)
    for _ in range(150):
        n = rng.randint(1, 6)
        xs = sorted(random_distinct(rng, n))
        eps = F(rng.randint(1, 10), 20)
        # a true F with |F_n - F| <= eps: a step function on the same support with perturbed
        # heights, kept nondecreasing and in [0, 1]
        heights = []
        prev = F(0)
        for k in range(1, n + 1):
            h = min(F(1), max(prev, F(k, n) + F(rng.randint(-10, 10), 10) * eps))
            h = max(h, F(k, n) - eps)
            h = min(h, F(k, n) + eps, F(1))
            h = max(h, prev)
            heights.append(h)
            prev = h
        if any(abs(h - F(k + 1, n)) > eps for k, h in enumerate(heights)):
            continue
        if any(h > F(1) for h in heights):
            continue

        def big_f(x, xs=xs, heights=heights):
            j = sum(1 for s in xs if s <= x)
            return F(0) if j == 0 else heights[j - 1]

        pts = [F(v, 2) for v in range(-120, 121)]

        def q_left(p, pts=pts, big_f=big_f):
            s = [x for x in pts if p <= big_f(x)]
            return min(s) if s else INF

        def q_right(p, pts=pts, big_f=big_f):
            s = [x for x in pts if big_f(x) <= p]
            return max(s) if s else -INF

        for num in range(21):
            p = F(num, 20)
            lo, hi = q_lower(xs, p - eps), q_upper(xs, p + eps)
            for q in (q_left(p), q_right(p)):
                # the grid quantiles approximate the sup/inf to within the grid step 1/2
                if q not in (INF, -INF):
                    assert lo <= q + F(1, 2)
                    assert q - F(1, 2) <= hi


# ---------------------------------------------------------------------- Thm 3.4, eqs. (11)-(13)


@pytest.mark.parametrize("n,d", [(8, 1.0), (50, 0.3), (200, 0.2), (1000, 0.07)])
def test_eq12_root_is_four_exp(n, d):
    """`pValueOf_dkw_eq`, `printedPValue_mul_two`: with n_a = n_b = n the root of eq. (11) is
    4 exp(-n D^2 / 2); the printed eq. (12) is half of it."""
    r = root(lambda a: 2 * dkw_eps(n, a / 2) - d)
    four = 4 * math.exp(-n * d * d / 2)
    assert math.isclose(r, min(4.0, four), rel_tol=1e-9)
    printed = 2 * math.exp(-n * d * d / 2)
    assert math.isclose(printed * 2, four, rel_tol=1e-12)


def test_eq12_example_n8():
    """`printedPValue_false_rejection`: two completely separated samples of 8 (D = 1). The printed
    p-value 2e^{-4} = 0.037 is below 0.05, but the level-0.05 test does not reject:
    2 eps_8(0.025) = 1.047 > 1."""
    xs = [F(k) for k in range(10, 18)]
    ys = [F(k) for k in range(8)]
    big_d = max(ecdf(ys, x) - ecdf(xs, x) for x in grid(xs, ys))
    assert big_d == 1
    assert 2 * math.exp(-4) < 0.05 < 4 * math.exp(-4)
    assert 2 * dkw_eps(8, 0.025) > 1
    e = F(dkw_eps(8, 0.025)).limit_denominator(10**12)
    assert max(dl for dl, _ in diffs(xs, ys, e, e)) <= 0


def gk_tail(n: int, k: int) -> F:
    """P(D+ >= k/n) for two continuous samples of size n under the null (Gnedenko-Korolyuk)."""
    if k <= 0:
        return F(1)
    if k > n:
        return F(0)
    return F(math.comb(2 * n, n - k), math.comb(2 * n, n))


def test_gnedenko_korolyuk_by_enumeration():
    """The formula behind `test_eq12_printed_rule_size`: enumerate all interleavings of two samples
    of size n <= 6 and compare the law of n D+ with C(2n, n-k) / C(2n, n)."""
    for n in range(1, 7):
        counts: dict[int, int] = {}
        for pos_b in combinations(range(2 * n), n):
            in_b = set(pos_b)
            a = b = top = 0
            for i in range(2 * n):
                if i in in_b:
                    b += 1
                else:
                    a += 1
                top = max(top, b - a)
            counts[top] = counts.get(top, 0) + 1
        total = math.comb(2 * n, n)
        for k in range(1, n + 1):
            assert F(sum(v for m, v in counts.items() if m >= k), total) == gk_tail(n, k)


def test_eq12_printed_rule_size():
    """Not formalized: the printed eq. (12) rejects when D+ >= 2 eps_n(alpha), the correct rule
    at level 2 alpha. For continuous data with n_a = n_b = n <= 1000 its exact size at alpha =
    0.01, 0.05, 0.1 is still below (alpha/2)^2, because the DKW union-bound test is very
    conservative. That bound is not general: at alpha = 0.5, n = 9 (k = 5) the size is 0.06294 >
    0.0625."""
    for alpha in (0.01, 0.05, 0.1):
        worst = 0.0
        for n in range(1, 1001):
            k = math.ceil(math.sqrt(2 * n * math.log(2 / alpha)) - 1e-12)
            worst = max(worst, float(gk_tail(n, k)))
        assert worst <= (alpha / 2) ** 2
    k = math.ceil(math.sqrt(2 * 9 * math.log(2 / 0.5)))
    assert k == 5
    assert F(1, 16) < gk_tail(9, k) < F(1, 2)


def test_unequal_n_closed_form():
    """`dkwEps_add_closedRoot`, `pLE_eq_closedRoot`: for any n_a, n_b the root of eq. (11) is
    4 exp(-2 D^2 / (n_a^{-1/2} + n_b^{-1/2})^2), so it need not be found numerically."""
    rng = random.Random(11)
    for _ in range(200):
        na, nb, d = rng.randint(1, 2000), rng.randint(1, 2000), rng.uniform(0.01, 1.0)
        r = 4 * math.exp(-2 * d * d / (na**-0.5 + nb**-0.5) ** 2)
        if r > 1e-250:
            assert math.isclose(dkw_eps(na, r / 2) + dkw_eps(nb, r / 2), d, rel_tol=1e-9)
        assert math.isclose(
            4 * math.exp(-2 * d * d / (2 * na**-0.5) ** 2), 4 * math.exp(-na * d * d / 2),
            rel_tol=1e-9,
        )


def test_eq13_sandwich():
    """`pValueOf_sandwich_dkw`: for n_a != n_b the root lies between p_max and p_min."""
    rng = random.Random(8)
    for _ in range(200):
        na, nb = rng.randint(1, 300), rng.randint(1, 300)
        d = rng.uniform(0.05, 1.0)
        r = min(1.0, root(lambda a, na=na, nb=nb, d=d: dkw_eps(na, a / 2) + dkw_eps(nb, a / 2) - d))
        lo = min(1.0, 4 * math.exp(-max(na, nb) * d * d / 2))
        hi = min(1.0, 4 * math.exp(-min(na, nb) * d * d / 2))
        assert lo - 1e-9 <= r <= hi + 1e-9


def test_sec326_two_sided_closed_form():
    """`pValueOf_or`, `pValueOf_two_dkw`: min(p^<=, p^>=) = min(1, 4 exp(-n max(D+, D-)^2 / 2))."""
    rng = random.Random(9)
    for _ in range(100):
        n = rng.randint(1, 500)
        dp, dm = rng.uniform(0, 1), rng.uniform(0, 1)
        p_le = min(1.0, 4 * math.exp(-n * dp * dp / 2))
        p_ge = min(1.0, 4 * math.exp(-n * dm * dm / 2))
        assert math.isclose(min(p_le, p_ge), min(1.0, 4 * math.exp(-n * max(dp, dm) ** 2 / 2)))


def test_appendix_b_one_observation():
    """`appendixB_nonempty_false`, `never_rejects_one`, `exists_reject_dkw_iff`: with n_a = n_b = 1
    the radius at level 1 is 2 eps_1(1/2) = 1.665 > 1 >= D, so no level rejects; the root
    4 e^{-D^2/2} exceeds 1."""
    assert 2 * dkw_eps(1, 0.5) > 1.66
    for d in (0.1, 0.5, 1.0):
        assert 4 * math.exp(-d * d / 2) > 1
    xs, ys = [F(1)], [F(0)]
    e = F(dkw_eps(1, 0.5)).limit_denominator(10**12)
    assert max(dl for dl, _ in diffs(xs, ys, e, e)) <= 0


def test_eq15_sample_size():
    """`dkw_radius_eq`: n = 2 log(4/alpha) / r^2 gives 2 eps_n(alpha/2) = r."""
    for alpha in (0.01, 0.05, 0.2):
        for r in (0.01, 0.1, 0.3):
            n = 2 * math.log(4 / alpha) / r**2
            assert math.isclose(2 * dkw_eps(n, alpha / 2), r, rel_tol=1e-12)


def test_sec327_boundary():
    """Remark: the boundary of the strict inequality in `stops_of_band_lt`. With r = tau/2 a
    band can be [0, tau] at some x, so u = tau and the strict rule u < tau does not fire, and
    d^l = 0 does not reject."""
    r, tau = F(1, 10), F(1, 5)
    ea = eb = r / 2
    ga, gb = F(3, 10), F(3, 10) + r
    dl = band_l(gb, eb) - band_u(ga, ea)
    du = band_u(gb, eb) - band_l(ga, ea)
    assert dl == 0 and du == tau
    assert max(abs(dl), abs(du)) == tau


def test_sec333_sample_size():
    """`stops_of_sampleSize`, `exists_sampleSize_stops`: the smallest n with 4 eps_n(alpha/2) <
    tau for the radius of eq. (19) exists, and for random samples of at least that size each of
    the three tests of Table 1 has rejected or accepted."""
    rng = random.Random(12)
    alpha, tau = 0.05, 0.9
    n = next(k for k in range(1, 10**6) if 4 * howard_eps(k, alpha / 2) < tau)
    assert n > 1 and 4 * howard_eps(n - 1, alpha / 2) >= tau
    for _ in range(20):
        na, nb, shift = n + rng.randint(0, 5), n + rng.randint(0, 5), rng.choice([0, 0, 5, 20])
        xs, ys = random_sample(rng, na, hi=20), random_sample(rng, nb, lo=shift, hi=20 + shift)
        ea = F(howard_eps(na, alpha / 2)).limit_denominator(10**9)
        eb = F(howard_eps(nb, alpha / 2)).limit_denominator(10**9)
        d = diffs(xs, ys, ea, eb)
        rej_le, rej_ge = any(dl > 0 for dl, _ in d), any(du < 0 for _, du in d)
        assert rej_le or max(du for _, du in d) < tau
        assert rej_ge or min(dl for dl, _ in d) > -tau
        assert rej_le or rej_ge or norm_up(xs, ys, ea, eb) < tau


def test_quantile_band_integer_sample_space():
    """Remark, not formalized: the quantile definitions after eq. (7) need X = R. With X the
    integers and all 200 observations equal to 5, sup {x in X : F_n(x) <= p + eps} = 4 at p =
    1/2, below the true median 5; over R the supremum is 5."""
    xs = [F(5)] * 200
    eps = F(dkw_eps(200, 0.05)).limit_denominator(10**9)
    level = F(1, 2) + eps
    assert level < 1
    assert max(x for x in range(-10, 20) if ecdf(xs, x) <= level) == 4
    assert q_upper(xs, level) == 5


# ---------------------------------------------------------------------------- eq. (23)


def g_abs(x, y):
    """g of eq. (23): min(|x|, |y|) if sign(x) = sign(y), else 0."""

    def sign(v):
        return (v > 0) - (v < 0)

    return min(abs(x), abs(y)) if sign(x) == sign(y) else 0


def test_eq23_abs_band():
    """`absLow_le_abs_le`: d in [l, u] gives g(u, l) <= |d| <= max(|u|, |l|), and the bounds are
    the image of [l, u] under |.|."""
    vals = [F(k, 4) for k in range(-8, 9)]
    for lo in vals:
        for hi in vals:
            if lo > hi:
                continue
            image = [abs(d) for d in vals if lo <= d <= hi]
            assert min(image) == g_abs(hi, lo)
            assert max(image) == max(abs(hi), abs(lo))


# ---------------------------------------------------------------------------- eqs. (17)-(19)


def test_eq17_darling_robbins():
    """`darlingRobbins_term`, `darlingRobbins_band_fail_le`: for n* >= 2 the DKW failure bounds
    2 exp(-2 n eps_n^2) are at most alpha (n* - 1)(1/(n-1) - 1/n), which telescopes to alpha."""
    for m in (2, 3, 10, 100):
        for alpha in (0.05, 0.5, 1.0):
            total = 0.0
            for n in range(m, 5000):
                eps2 = (n + 1) * (2 * math.log(n) - math.log(alpha * (m - 1))) / n**2
                term = 2 * math.exp(-2 * n * eps2)
                assert eps2 > 0
                assert term <= alpha * (m - 1) * (1 / (n - 1) - 1 / n) * (1 + 1e-9)
                total += term
            assert total <= alpha


def test_eq19_not_tighter_for_small_n():
    """Not formalized: the paper calls (19) tighter than (18). It is wider exactly for n <= 186 at
    alpha = 0.05 and for n <= 198 at the per-arm level 0.025 (checked for n < 20000)."""

    def szorenyi_eps(n, alpha):
        return math.sqrt(math.log(math.pi**2 * n**2 / (3 * alpha)) / (2 * n))

    for alpha, last in ((0.05, 186), (0.025, 198), (0.01, 214), (0.005, 228)):
        for n in range(1, 20000):
            assert (howard_eps(n, alpha) > szorenyi_eps(n, alpha)) == (n <= last)
    assert howard_eps(10, 0.05) / szorenyi_eps(10, 0.05) > 1.24
    assert 1.03 < howard_eps(100, 0.05) / szorenyi_eps(100, 0.05) < 1.05


def test_eq18_szorenyi():
    """`szEps_eq`, `szorenyi_timeUniform`: eps_n at level 6 alpha / (pi^2 n^2) is
    sqrt(log(pi^2 n^2 / (3 alpha)) / (2n)), and the levels sum to alpha."""
    for n in (1, 2, 10, 1000):
        for alpha in (0.01, 0.05, 0.9):
            beta = 6 * alpha / (math.pi**2 * n**2)
            lhs = dkw_eps(n, beta)
            rhs = math.sqrt(math.log(math.pi**2 * n**2 / (3 * alpha)) / (2 * n))
            assert math.isclose(lhs, rhs, rel_tol=1e-12)
    partial = sum(6 / (math.pi**2 * n**2) for n in range(1, 200001))
    assert 1 - 1e-5 < partial < 1


def test_eq19_howard_range():
    """`howard_range_iff`: 0.8 log(1612/alpha) >= 7 iff alpha <= 1612 e^{-35/4} = 0.2554."""
    amax = 1612 * math.exp(-35 / 4)
    assert 0.2553 < amax < 0.2555
    for alpha in (0.01, 0.05, 0.25, 0.255, 0.256, 0.5, 1.0):
        assert (0.8 * math.log(1612 / alpha) >= 7) == (alpha <= amax)


def test_howard_eps_antitone():
    """`howardEps_anti`: the radius of eq. (19) is nonincreasing in n >= 1 for alpha <= 1."""
    for alpha in (0.001, 0.05, 0.5, 1.0):
        prev = INF
        for n in range(1, 3000):
            cur = howard_eps(n, alpha)
            assert cur <= prev + 1e-15
            prev = cur


@pytest.mark.parametrize("n,d", [(10, 1.0), (100, 0.5), (1000, 0.2), (5000, 0.08)])
def test_sec331_root_3224(n, d):
    """`pValueOf_howard_eq`, `printedSeq_eq`: with n_a = n_b = n the root of
    2 eps_n(alpha/2) = D for eq. (19) is 3224 exp(-X), X = (n((D/2)/0.85)^2 - loglog(en))/0.8;
    the printed 3624 exp(-X) is 3624/3224 = 1.124 times it."""
    x = (n * ((d / 2) / 0.85) ** 2 - math.log(math.log(math.e * n))) / 0.8
    r = root(lambda a: 2 * howard_eps(n, a / 2) - d, hi=1.0)
    true_root = 3224 * math.exp(-x)
    if true_root < 1:
        assert math.isclose(r, true_root, rel_tol=1e-9)
    printed = 3624 * math.exp(-x)
    assert math.isclose(printed / true_root, 3624 / 3224)


def test_sec331_printed_bracket_fails():
    """`howardRoot_lt_printedSeq`: with n_a = n_b the printed lower bracket p_max is the printed
    value itself, which is above the root, so the printed bracket excludes the root."""
    n, d = 1000, 0.2
    x = (n * ((d / 2) / 0.85) ** 2 - math.log(math.log(math.e * n))) / 0.8
    r = root(lambda a: 2 * howard_eps(n, a / 2) - d, hi=1.0)
    assert r < 1
    assert 3624 * math.exp(-x) > r * 1.12
    # also with unequal sizes: (n_a, n_b) = (1000, 1010), D = 0.2, the printed lower end
    # p_1010 = 0.00124 is above the root 0.00120
    na, nb = 1000, 1010
    r = root(lambda a: howard_eps(na, a / 2) + howard_eps(nb, a / 2) - d, hi=1.0)
    x_max = (nb * ((d / 2) / 0.85) ** 2 - math.log(math.log(math.e * nb))) / 0.8
    assert 3624 * math.exp(-x_max) > r > 3224 * math.exp(-x_max)


def test_sec331_sandwich():
    """`pValueOf_sandwich_howard`: for n_a != n_b the root lies between the n_max and n_min
    roots (with the corrected constant 3224)."""
    rng = random.Random(10)

    def p_n(n, d):
        x = (n * ((d / 2) / 0.85) ** 2 - math.log(math.log(math.e * n))) / 0.8
        return min(1.0, 3224 * math.exp(-x))

    for _ in range(100):
        na, nb = rng.randint(1, 5000), rng.randint(1, 5000)
        d = rng.uniform(0.05, 1.0)
        r = min(
            1.0,
            root(
                lambda a, na=na, nb=nb, d=d: howard_eps(na, a / 2) + howard_eps(nb, a / 2) - d,
                hi=1.0,
            ),
        )
        assert p_n(max(na, nb), d) - 1e-9 <= r <= p_n(min(na, nb), d) + 1e-9


# ---------------------------------------------------------------------------- witnesses


def test_ecdf_const():
    """`ecdf_const`: constant observations give the point-mass distribution function."""
    c = F(3)
    for n in range(1, 6):
        xs = [c] * n
        for x in (F(-1), F(2), F(3), F(4)):
            assert ecdf(xs, x) == (1 if c <= x else 0)


def test_printed_table1_rejects_constant_model():
    """`normLowPrinted_const_rejects`: point-mass data, true null A = B, printed l > 0 at every
    (n_a, n_b), while the corrected rule never rejects (`const_not_rejected`)."""
    c = F(3)
    for na in range(1, 6):
        for nb in range(1, 6):
            ea = F(howard_eps(na, 0.025)).limit_denominator(10**9)
            eb = F(howard_eps(nb, 0.025)).limit_denominator(10**9)
            xs, ys = [c] * na, [c] * nb
            assert norm_low_printed(xs, ys, ea, eb) > 0
            assert norm_low(xs, ys, ea, eb) == 0


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
