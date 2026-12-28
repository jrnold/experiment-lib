# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "scipy"]
# ///
"""Exact mirror of `ExperimentLib/Papers/DengKnoblichLu/`.

Deng, Knoblich & Lu (arXiv:1803.06336v4), "Applying the Delta Method in Metric Analytics".
Every check uses exact rational arithmetic (`fractions.Fraction`) except the square roots in
Fieller's interval and in the ranks of Section 4.2, and the Edgeworth checks, which use floats and
exact Gamma laws.

Lean names: `ratioW` (linearized ratio W), `ratio_sub_eq`, `ratio_sub_second_order`,
`fiellerCenter`/`fiellerHalf`/`printedCenter`, `biasAlg`/`biasText`, `variance_mean_ratioW`,
`E_second_order_term`, `variance_cluster_mean`, `weighted_eq_unweighted_counterexample`,
`orderStat`/`countLE`, `augmented_mean_eq`, `crossoverW`, `pestAlg_bias_example`,
`pestText_bias_example`, `printed_ranks_example`, `outerCI_ranks_iff`,
`crossover_common_cov_fails`.
"""

from __future__ import annotations

import math
import random
from fractions import Fraction as F
from itertools import product

import pytest

RNG = random.Random(20261212)


def rand_frac(lo: int = -9, hi: int = 9) -> F:
    return F(RNG.randint(lo, hi), RNG.randint(1, 7))


def ratio_w(mx: F, my: F, x: F, y: F) -> F:
    return (y - my / mx * x) / mx


# --- Section 2: exact ratio algebra -----------------------------------------------------------


@pytest.mark.parametrize("seed", range(20))
def test_ratio_identities(seed: int) -> None:
    mx, my, x, y = (rand_frac() for _ in range(4))
    if mx == 0 or x == 0:
        return
    w = ratio_w(mx, my, x, y)
    # eq. (3) right side is W
    assert (y - my) / mx - my / mx**2 * (x - mx) == w
    # ratio_sub_eq
    assert y / x - my / mx == mx / x * w
    # ratio_sub_second_order
    assert y / x - my / mx == w - w * (x - mx) / mx + w * (x - mx) ** 2 / (mx * x)


def test_bias_text_vs_algorithm() -> None:
    n, x, y, sx2, sxy = F(2), F(1), F(1), F(1), F(0)
    alg = y / x**3 * sx2 / n - 1 / x**2 * sxy / n
    text = (y * sx2 / x - sxy) / (n * x) ** 2
    assert (alg, text) == (F(1, 2), F(1, 4))
    assert text == alg / n


def test_bias_correction_sign() -> None:
    """Finding 1: `bc` estimates the bias of Ybar/Xbar, so it must be subtracted.

    X uniform on {1, 2}, Y identically 1, n = 2, enumerated exactly.
    """
    n = 2
    xs = [F(1), F(2)]
    mx = sum(xs) / 2
    sx2 = sum((x - mx) ** 2 for x in xs) / 2  # population variance
    r = 1 / mx
    draws = [(a + b) / n for a in xs for b in xs]
    bias = sum(1 / xb for xb in draws) / len(draws) - r
    bc = r * sx2 / (n * mx**2)  # (R sx^2 - sxy) / (n mx^2) with sxy = 0
    assert bias == F(1, 24)
    assert bc == F(1, 27)
    assert bias > 0 and bc > 0
    # Adding bc (the paper) moves the estimate away from R; subtracting moves it toward R.
    assert abs(bias + bc) > abs(bias) > abs(bias - bc)


def test_bias_of_printed_estimates() -> None:
    """Finding 1, `pestAlg_bias_example` and `pestText_bias_example`: the bias of the estimates with
    the sample moments (divisor n - 1), for the same two-point law."""
    n = F(2)

    def bias(correction, s: int) -> F:
        total = F(0)
        for a, b in product((F(1), F(2)), repeat=2):
            xb = (a + b) / 2
            sx2 = (a - xb) ** 2 + (b - xb) ** 2
            total += 1 / xb - 1 + s * correction(xb, sx2)
        return total / 4 - (F(2, 3) - 1)

    alg = lambda x, sx2: sx2 / (n * x**3)
    text = lambda x, sx2: (sx2 / x) / (n * x) ** 2
    assert bias(alg, 0) == F(1, 24)
    assert bias(alg, 1) == F(17, 216)
    assert bias(alg, -1) == F(1, 216)
    assert bias(text, 1) == F(13, 216)


def test_bias_exponential() -> None:
    """Finding 1: X ~ Exp(1), Y = 1, n = 20. E(1/Xbar) = n/(n - 1), so the bias is 1/19; the
    second-order term (R sx^2 - sxy)/(n mx^2) is 1/20."""
    from scipy import integrate, stats

    n = 20
    mean_inv = integrate.quad(lambda u: n / u * stats.gamma.pdf(u, n), 0, math.inf)[0]
    assert math.isclose(mean_inv - 1, 1 / 19, rel_tol=1e-8)


def fieller_roots(x, y, v11, v12, v22, t):
    a = x * x - t * t * v11
    b = x * y - t * t * v12
    c = y * y - t * t * v22
    disc = b * b - a * c
    r = math.sqrt(disc)
    return (b - r) / a, (b + r) / a


@pytest.mark.parametrize("seed", range(20))
def test_fieller_interval(seed: int) -> None:
    rng = random.Random(seed)
    x = rng.uniform(1, 3)
    y = rng.uniform(1, 3)
    v11 = rng.uniform(0.01, 0.1)
    v22 = rng.uniform(0.01, 0.1)
    v12 = rng.uniform(-1, 1) * math.sqrt(v11 * v22)
    t = 1.96
    g = t * t * v11 / x**2
    assert g < 1
    r = y / x
    q = v22 - 2 * r * v12 + r * r * v11 - g * (v22 - v12**2 / v11)
    center = (r - g * v12 / v11) / (1 - g)
    half = t / abs(x) * math.sqrt(q) / (1 - g)
    lo, hi = fieller_roots(x, y, v11, v12, v22, t)
    assert math.isclose(center - half, lo, rel_tol=1e-12)
    assert math.isclose(center + half, hi, rel_tol=1e-12)
    # eq. (2) as printed: centre of the percent-change interval
    printed = (r - 1 - g * v12 / v11) / (1 - g)
    assert math.isclose(printed, (center - 1) - g / (1 - g), rel_tol=1e-12)
    assert not math.isclose(printed, center - 1, rel_tol=1e-9)


def test_printed_g_grows_with_n() -> None:
    sx2, t, x = F(1), F(2), F(1)
    for n in (10, 100, 1000):
        correct = t**2 * (sx2 / n) / x**2
        printed = n * sx2 * t**2 / x**2
        assert printed == n**2 * correct
    assert 1000 * sx2 * t**2 / x**2 > 1  # printed g exceeds 1 for large n


# --- Section 2: exact variance of the linearization by enumeration ----------------------------

# a joint law of (X, Y) on four points
LAW = {(F(1), F(2)): F(1, 4), (F(2), F(1)): F(1, 4), (F(3), F(5)): F(1, 3), (F(2), F(4)): F(1, 6)}


def moments(law):
    ex = sum(p * x for (x, _), p in law.items())
    ey = sum(p * y for (_, y), p in law.items())
    vx = sum(p * (x - ex) ** 2 for (x, _), p in law.items())
    vy = sum(p * (y - ey) ** 2 for (_, y), p in law.items())
    cxy = sum(p * (x - ex) * (y - ey) for (x, y), p in law.items())
    return ex, ey, vx, vy, cxy


@pytest.mark.parametrize("n", [1, 2, 3])
def test_variance_mean_ratio_w(n: int) -> None:
    ex, ey, vx, vy, cxy = moments(LAW)
    r = ey / ex
    pts = list(LAW.items())
    e_w = e_w2 = e_sec = F(0)
    for draw in product(pts, repeat=n):
        p = math.prod((q for _, q in draw), start=F(1))
        xb = sum(xy[0] for xy, _ in draw) / n
        yb = sum(xy[1] for xy, _ in draw) / n
        w = ratio_w(ex, ey, xb, yb)
        e_w += p * w
        e_w2 += p * w * w
        e_sec += p * (-(w * (xb - ex) / ex))
    assert e_w == 0
    assert e_w2 == (vy - 2 * r * cxy + r * r * vx) / (n * ex**2)  # variance_mean_ratioW
    assert e_sec == (r * vx - cxy) / (n * ex**2)  # E_second_order_term


# --- Section 3: cluster randomization ---------------------------------------------------------


def test_donner_by_enumeration() -> None:
    """Y_ij = mu_i + e_ij with mu_i = +-tau, e_ij = +-sigma, all independent fair signs."""
    K, m = 2, 3
    tau, sig = F(2), F(1)
    n_signs = K + K * m
    vals = []
    for signs in product((-1, 1), repeat=n_signs):
        mu = [tau * signs[i] for i in range(K)]
        e = [[sig * signs[K + i * m + j] for j in range(m)] for i in range(K)]
        vals.append(sum(mu[i] + e[i][j] for i in range(K) for j in range(m)) / (K * m))
    p = F(1, 2**n_signs)
    mean = sum(vals) * p
    var = sum((v - mean) ** 2 for v in vals) * p
    s2, t2 = sig**2, tau**2
    rho = t2 / (s2 + t2)
    assert var == (s2 + m * t2) / (K * m)
    assert var == (s2 + t2) / (K * m) * (1 + (m - 1) * rho)  # eq. (5)
    # eq. (6) with constant size m: Var(S)/(K m^2), Var(S) = m s2 + m^2 t2
    assert var == (m * s2 + m**2 * t2) / (K * m**2)


def test_weighted_vs_unweighted_counterexample() -> None:
    N = [F(1), F(2), F(3)]
    mu = [F(0), F(1), F(0)]
    weighted = sum(n * u for n, u in zip(N, mu)) / sum(N)
    plain = sum(mu) / 3
    assert weighted == plain == F(1, 3)
    nb, ub = sum(N) / 3, sum(mu) / 3
    assert sum((n - nb) * (u - ub) for n, u in zip(N, mu)) == 0


def test_section_3_ground_truth() -> None:
    p = [F(1, 3), F(1, 2), F(1, 6)]
    en = [F(2), F(5), F(30)]
    mu = [F(3, 10), F(1, 2), F(4, 5)]
    truth = sum(a * b * c for a, b, c in zip(p, en, mu)) / sum(a * b for a, b in zip(p, en))
    assert truth == F(327, 490)
    assert round(float(truth), 3) == 0.667


# --- Section 4: order statistics and the outer interval ---------------------------------------


def count_le(x, q):
    return sum(1 for v in x if v <= q)


def order_stat(x, r):
    cands = [v for v in x if count_le(x, v) >= r]
    return min(cands)


@pytest.mark.parametrize("seed", range(30))
def test_order_stat_duality(seed: int) -> None:
    rng = random.Random(seed)
    n = rng.randint(1, 8)
    x = [F(rng.randint(0, 4)) for _ in range(n)]  # ties likely
    srt = sorted(x)
    for r in range(1, n + 1):
        assert order_stat(x, r) == srt[r - 1]
        for q in [F(k, 2) for k in range(-1, 11)]:
            assert (order_stat(x, r) <= q) == (r <= count_le(x, q))


# --- Section 5: augmentation and the cross-over GLS -------------------------------------------


def test_augmented_mean() -> None:
    users = range(10)
    present = {i: RNG.random() < 0.6 for i in users}
    present[0] = True
    x = {i: rand_frac(0, 9) for i in users}
    obs = [x[i] for i in users if present[i]]
    lhs = sum(obs) / len(obs)
    xs = sum(x[i] if present[i] else 0 for i in users) / len(users)
    i_bar = F(sum(1 for i in users if present[i]), len(users))
    assert lhs == xs / i_bar


def mat_inv(a):
    n = len(a)
    m = [row[:] + [F(int(i == j)) for j in range(n)] for i, row in enumerate(a)]
    for c in range(n):
        piv = next(r for r in range(c, n) if m[r][c] != 0)
        m[c], m[piv] = m[piv], m[c]
        pv = m[c][c]
        m[c] = [v / pv for v in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [vr - f * vc for vr, vc in zip(m[r], m[c])]
    return [row[n:] for row in m]


def matmul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))]
            for i in range(len(a))]


def transpose(a):
    return [list(r) for r in zip(*a)]


@pytest.mark.parametrize("abc", [(F(3), F(2), F(1)), (F(5), F(5), F(-2)), (F(4), F(1), F(1, 2))])
def test_crossover_gls(abc) -> None:
    a, b, c = abc
    z = F(0)
    sx = [[a, c, z, z], [c, b, z, z], [z, z, a, c], [z, z, c, b]]
    M = [[F(1), z, F(1)], [z, F(1), z], [F(1), z, z], [z, F(1), F(1)]]
    si = mat_inv(sx)
    fisher = matmul(matmul(transpose(M), si), M)
    finv = mat_inv(fisher)
    A = matmul(matmul(finv, transpose(M)), si)
    d = a + b + 2 * c
    w = [(b + c) / d, -(a + c) / d, -(b + c) / d, (a + c) / d]
    assert A[2] == w  # crossoverW is the GLS row for Delta
    assert matmul(A, M) == [[F(int(i == j)) for j in range(3)] for i in range(3)]  # gls_unbiased
    cov = matmul(matmul(A, sx), transpose(A))
    assert cov == finv  # gls_cov
    assert finv[2][2] == 2 * (a * b - c * c) / d  # crossover_var


# --- Section 2.2: the Edgeworth correction (numerical) ----------------------------------------


def gamma_cdf_int(k: int, x: float) -> float:
    """CDF of Gamma(k, 1) for integer k."""
    if x <= 0:
        return 0.0
    term, s = 1.0, 1.0
    for j in range(1, k):
        term *= x / j
        s += term
    return 1.0 - math.exp(-x) * s


def test_edgeworth_coefficient() -> None:
    """Mean of n Exp(1) draws: skewness 2. The one-term Edgeworth expansion is
    Phi(t) - kappa/(6 sqrt n) (t^2 - 1) phi(t); the paper prints 6 n^(-1/2) kappa."""
    n, kappa = 20, 2.0
    phi = lambda t: math.exp(-t * t / 2) / math.sqrt(2 * math.pi)
    Phi = lambda t: 0.5 * (1 + math.erf(t / math.sqrt(2)))
    for t in (-1.5, 1.5, 2.0):
        exact = gamma_cdf_int(n, n + t * math.sqrt(n))
        right = Phi(t) - kappa / (6 * math.sqrt(n)) * (t * t - 1) * phi(t)
        printed = Phi(t) - 6 * kappa / math.sqrt(n) * (t * t - 1) * phi(t)
        assert abs(right - exact) < abs(Phi(t) - exact)
        assert abs(printed - exact) > 10 * abs(right - exact)


def norm_pdf(t: float) -> float:
    return math.exp(-t * t / 2) / math.sqrt(2 * math.pi)


def norm_cdf(t: float) -> float:
    return 0.5 * math.erfc(-t / math.sqrt(2))


def test_edgeworth_printed_is_not_a_cdf() -> None:
    """Finding 2: F(0) = Phi(0) + 6 kappa/sqrt(n) phi(0) exceeds 1 for kappa = 2, n = 20."""
    assert round(norm_cdf(0) + 6 * 2 / math.sqrt(20) * norm_pdf(0), 2) == 1.57


@pytest.mark.parametrize(
    "n, normal, w_only, full",
    [(20, 0.0575, 0.0687, 0.0149), (50, 0.0361, 0.0428, 0.0061), (200, 0.0179, 0.0211, 0.0015),
     (2000, 0.0056, 0.0066, 0.0002)],
)
def test_edgeworth_misses_curvature(n: int, normal: float, w_only: float, full: float) -> None:
    """Finding 2: Y = 1, X ~ Exp(1), so sqrt(n)(1/Xbar - 1) has an exact Gamma law. The skewness of
    W = 1 - X is -2 and rho = Cov(W, X)/(mx sigma_w) = -1. Maximal CDF errors on [-2.5, 2.5]."""
    from scipy import stats

    kappa, rho, rn = -2, -1, math.sqrt(n)
    errs = [0.0, 0.0, 0.0]
    for i in range(101):
        t = -2.5 + 0.05 * i
        exact = stats.gamma.sf(n / (1 + t / rn), n)
        approx = (
            norm_cdf(t),
            norm_cdf(t) - kappa / (6 * rn) * (t * t - 1) * norm_pdf(t),
            norm_cdf(t) - norm_pdf(t) / rn * (-rho + (kappa / 6 - rho) * (t * t - 1)),
        )
        errs = [max(e, abs(a - exact)) for e, a in zip(errs, approx)]
    assert [round(e, 4) for e in errs] == [normal, w_only, full]


@pytest.mark.parametrize("n, printed, inverted", [(20, 0.9433, 0.95), (50, 0.9475, 0.95)])
def test_edgeworth_quantiles_not_inverted(n: int, printed: float, inverted: float) -> None:
    """Finding 2: mean of n Exp(1), sigma known, nu the exact law of T = sqrt(n)(Ybar - 1). The
    paper's interval is Ybar + nu_{a/2} se to Ybar + nu_{1-a/2} se."""
    from scipy import stats

    rn = math.sqrt(n)
    lo, hi = ((stats.gamma.ppf(p, n) - n) / rn for p in (0.025, 0.975))
    cdf = lambda t: stats.gamma.cdf(n + t * rn, n)
    assert round(cdf(-lo) - cdf(-hi), 4) == printed  # -hi <= T <= -lo
    assert round(cdf(hi) - cdf(lo), 4) == inverted


# --- Section 4.2: the ranks -------------------------------------------------------------------


@pytest.mark.parametrize("seed", range(20))
def test_outer_ranks(seed: int) -> None:
    """`outerCI_ranks_iff`: L = ceil(n(p - h)), U = floor(n(p + h)) + 1 cover q iff
    |count/n - p| <= h."""
    rng = random.Random(seed)
    n = rng.randint(5, 30)
    p = F(rng.randint(3, 7), 10)
    h = F(rng.randint(0, 19), 100)
    x = sorted(F(rng.randint(0, 9)) for _ in range(n))
    lower, upper = math.ceil(n * (p - h)), math.floor(n * (p + h)) + 1
    for q in [F(k, 2) for k in range(-1, 20)]:
        covers = x[lower - 1] <= q < x[upper - 1]
        assert covers == (abs(F(count_le(x, q), n) - p) <= h)


def test_step_5_ranks() -> None:
    """Finding 7, `printed_ranks_example`: n(p +- z sigma) at n = 10000, p = .95, z = 1.96."""
    n, p, z = 10000, 0.95, 1.96
    sigma = math.sqrt(p * (1 - p))
    assert (round(n * (p - z * sigma)), round(n * (p + z * sigma))) == (5228, 13772)
    half = z * sigma / math.sqrt(n)
    assert 9457 < n * (p - half) and n * (p + half) < 9543


# --- Section 5.2: a common covariance matrix, and Tables 3 and 4 ------------------------------


def test_common_covariance_fails() -> None:
    """Finding 9, `crossover_common_cov_fails`: Sigma_I = diag(2, 1), Sigma_II = diag(1, 2)."""
    a, b, c = F(2), F(1), F(0)
    d = a + b + 2 * c
    w = [(b + c) / d, -(a + c) / d, -(b + c) / d, (a + c) / d]
    assert 2 * (a * b - c * c) / d == F(4, 3)
    assert sum(v * u * u for v, u in zip((2, 1, 1, 2), w)) == F(5, 3)


def test_table_4_variance() -> None:
    """Finding 11: Table 3's standard error .1261 against Table 4's variance .00161."""
    assert round(0.1261**2, 4) == 0.0159
    assert 9.8 < 0.1261**2 / 0.00161 < 9.95
