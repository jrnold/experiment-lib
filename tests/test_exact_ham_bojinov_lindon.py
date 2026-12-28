# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "numpy", "scipy", "mpmath"]
# ///
"""Mirror of `ExperimentLib/Papers/HamBojinovLindon/`.

Ham, Lindon, Tingley & Bojinov (arXiv:2210.08639v4), design-based confidence sequences. The
two-point designs of Theorem 2.1, the AM-GM slip of Appendix B, the panel counterexample to
Theorem 4.3, the limsup counterexample to Theorem C.1, the error terms of eq. (15)'s counterexample
and the post-treatment covariate example of Section 5.1 are checked in exact rational arithmetic
(`fractions.Fraction`). The gamma mixture of Theorem 3.2, the Gaussian mixture of Theorem 4.1 and
the choice of eta in Appendix F involve exponentials and logarithms and are checked in floating
point (quadrature, power series, bisection, scipy's Lambert W). Eq. (14)'s coverage is also
simulated with a fixed seed.

Lean names: `SeqDesign.tauHat` (eq. (4)), `sigmaHatSq` (eq. (5)), `sigmaSq` (eq. (7)),
`condVar_tauHat`, `appB_amgm_slip`, `shift_tauHat` (eq. (9)), `shift_sigmaHatSq` (eq. (10)),
`condVar_proxy_le` (eq. (12)), `fanWidth`, `cm`, `fanPsi`, `fan_inequality`,
`gammaDensity`, `VFun`, `Vmir_counterexample`, `gammaMixture_limsup_counterexample`,
`fanWidth_limsup_counterexample`, `panel_coupled_var`, `panel_indep_var`,
`gauss_mixture_closed_form`, `gauss_boundary_iff`, `etaObj`, `etaObjDeriv`,
`etaObj_crit_iff`, `etaObj_deriv_at_printed`, `etaObj_printed_witness`, `etaObj_lambertW_isMin`,
`fanProc_limsup_counterexample`, `gauss_mixture_coverage`, `strongApprox_counterexample`,
`postTreatment_positivity_fails`, `postTreatment_proxy_biased`, `VFun_eq_kummerM`,
`not_bddBelow_VFun_ge`, `measure_gammaMix_interval`.
"""

from __future__ import annotations

import math
from fractions import Fraction as F
from itertools import pairwise, product

import mpmath as mp
import numpy as np
import pytest
from scipy.special import lambertw

# ---------------------------------------------------------------- Theorem 2.1 (exact)

PROPENSITIES = [F(1, 10), F(1, 4), F(1, 2), F(2, 3), F(9, 10)]
OUTCOMES = [F(-3), F(-1, 2), F(0), F(1), F(5, 2)]


def tau_hat(p: F, a: F, b: F, w: bool) -> F:
    """Eq. (4): a/p if treated, -b/(1 - p) otherwise."""
    return a / p if w else -b / (1 - p)


def sigma_hat_sq(p: F, a: F, b: F, w: bool) -> F:
    """Eq. (5)."""
    return a**2 / p**2 if w else b**2 / (1 - p) ** 2


def sigma_sq(p: F, a: F, b: F) -> F:
    """Eq. (7)."""
    return a**2 / p + b**2 / (1 - p)


def expect(p: F, g) -> F:
    return p * g(True) + (1 - p) * g(False)


@pytest.mark.parametrize("p,a,b", list(product(PROPENSITIES, OUTCOMES, OUTCOMES)))
def test_theorem_2_1(p: F, a: F, b: F) -> None:
    tau = a - b
    mean = expect(p, lambda w: tau_hat(p, a, b, w))
    assert mean == tau
    second = expect(p, lambda w: tau_hat(p, a, b, w) ** 2)
    var = second - tau**2
    # sigmaHatSq = tauHat^2, so E[sigmaHatSq] = sigma^2 and Var + tau^2 = sigma^2
    assert expect(p, lambda w: sigma_hat_sq(p, a, b, w)) == sigma_sq(p, a, b)
    assert var + tau**2 == sigma_sq(p, a, b)
    assert var == (a * (1 - p) + b * p) ** 2 / (p * (1 - p))
    assert var <= sigma_sq(p, a, b)


def test_appendix_b_amgm_slip() -> None:
    p1 = F(1, 10)
    p0 = 1 - p1
    y1, y0 = F(1), F(0)
    printed_bound = 2 * p0 * y1**2 / p1 + 2 * p1 * y0**2 / p0
    var = (y1 * p0 + y0 * p1) ** 2 / (p1 * p0)
    assert (printed_bound, sigma_sq(p1, y1, y0), var) == (18, 10, 9)
    # with a = Y(1), b = Y(0) the same step gives sigma^2
    for p, a, b in product(PROPENSITIES, OUTCOMES, OUTCOMES):
        q = 1 - p
        exact = a**2 * q / p + b**2 * p / q + 2 * a * b
        assert exact == (a * q + b * p) ** 2 / (p * q)
        assert exact + (a - b) ** 2 == sigma_sq(p, a, b)


def test_proxy_eqs_9_10_12() -> None:
    """Eqs. (9), (10), (12): Theorem 2.1 for the shifted outcomes `Y - h` (`condVar_proxy_le`)."""
    for p, a, b, h in product(PROPENSITIES, OUTCOMES, OUTCOMES, [F(-2), F(0), F(3, 4)]):
        tau = a - b

        def tau_x(w: bool, p=p, a=a, b=b, h=h) -> F:
            y = a if w else b
            return (y - h) / p if w else -(y - h) / (1 - p)

        def gamma_hat_sq(w: bool, p=p, a=a, b=b, h=h) -> F:
            y = a if w else b
            return (y - h) ** 2 / p**2 if w else (y - h) ** 2 / (1 - p) ** 2

        gamma_sq = (a - h) ** 2 / p + (b - h) ** 2 / (1 - p)
        assert all(tau_x(w) == tau_hat(p, a - h, b - h, w) for w in (True, False))
        assert expect(p, tau_x) == tau
        assert expect(p, gamma_hat_sq) == gamma_sq
        assert expect(p, lambda w, tau=tau: (tau_x(w) - tau) ** 2) <= gamma_sq


# ------------------------------------------------------- Theorem C.1 and eq. (13)


def fan_psi(lam: float) -> float:
    return lam + math.log(1 - lam)


def cm(m: float) -> float:
    return (m + 1) / m * math.log(1 + 1 / m) - 1 / m


def width_c1(m: float, alpha: float, s: float) -> float:
    return m * (m + 1) * math.log(2 / alpha) + s * cm(m)


@pytest.mark.parametrize("m", [0.5, 1.0, 2.0, 10.0])
def test_c1_constants(m: float) -> None:
    lam = 1 / (m + 1)
    assert math.isclose(fan_psi(lam), lam - math.log(1 + 1 / m), rel_tol=1e-12)
    assert cm(m) > 0
    # the printed supermartingale exponent equals lam*dev/m + psi(lam)*S/m^2
    for dev, s in [(0.3, 1.0), (-2.0, 5.0), (7.0, 0.0)]:
        printed = dev / (m * (m + 1)) + s / m**2 * (math.log(m / (m + 1)) + 1 / (m + 1))
        assert math.isclose(printed, lam * dev / m + fan_psi(lam) * s / m**2, abs_tol=1e-12)
    # thresholds: 2/alpha <= M_t  iff  width <= dev (one side), at lam = 1/(m+1)
    for alpha in [0.01, 0.05, 0.2]:
        for s in [0.0, 3.0]:
            dev = width_c1(m, alpha, s)
            assert math.isclose(lam * dev / m + fan_psi(lam) * s / m**2, math.log(2 / alpha))


def test_fan_inequality_grid() -> None:
    for i in range(200):
        lam = i / 200
        for j in range(401):
            kappa = -1 + j / 40
            lhs = math.exp(lam * kappa + kappa**2 * fan_psi(lam))
            assert lhs <= 1 + lam * kappa + 1e-12


@pytest.mark.parametrize("alpha", [F(1, 100), F(1, 20), F(1, 10), F(1, 4), F(2, 5)])
def test_c1_limsup_counterexample(alpha: F) -> None:
    # Y_1(1) = 0, Y_1(0) = 12/alpha, later outcomes 0, p = 1/2, M = 1, m = 2.
    p, a, b = F(1, 2), F(0), 12 / alpha
    assert (tau_hat(p, a, b, True), a - b, sigma_hat_sq(p, a, b, True)) == (0, -b, 0)
    half_width = 6 * math.log(2 / float(alpha))  # m(m + 1) log(2/alpha) + 0 * c_m
    assert half_width <= float(b)  # so the sequence misses at t = 1 when W_1 = 1
    assert p > alpha  # the miss probability 1/2 exceeds alpha


# --------------------------------------------------- Theorem 3.2 (gamma mixture)


def simpson(g, lo: float, hi: float, n: int = 4000) -> float:
    h = (hi - lo) / n
    total = g(lo) + g(hi)
    for k in range(1, n):
        total += (4 if k % 2 else 2) * g(lo + k * h)
    return total * h / 3


def gamma_lower_int(n: int) -> float:
    """gamma(n, n) for integer n: (n - 1)! (1 - e^{-n} sum_{k<n} n^k/k!)."""
    return math.factorial(n - 1) * (
        1 - math.exp(-n) * sum(n**k / math.factorial(k) for k in range(n))
    )


def gamma_density(delta: int, lam: float) -> float:
    if lam >= 1:
        return 0.0 if delta > 1 else math.exp(lam - 1) / gamma_lower_int(1)
    return (
        delta**delta
        * math.exp(-delta * (1 - lam))
        * (1 - lam) ** (delta - 1)
        / gamma_lower_int(delta)
    )


def kummer_1f1_one(b: float, z: float, terms: int = 400) -> float:
    """1F1(1; b; z) = sum_k z^k / (b)_k."""
    total, term = 0.0, 1.0
    for k in range(terms):
        total += term
        term *= z / (b + k)
    return total


@pytest.mark.parametrize("delta", [1, 2, 3])
def test_gamma_density_normalized(delta: int) -> None:
    assert math.isclose(simpson(lambda x: gamma_density(delta, x), 0, 1), 1, rel_tol=1e-9)
    numeric = simpson(lambda v: math.exp(-v) * v ** (delta - 1), 0, delta)
    assert math.isclose(numeric, gamma_lower_int(delta), rel_tol=1e-9)


@pytest.mark.parametrize(
    "delta,a_t,b_t", [(1, 0.5, 1.0), (2, -1.0, 2.0), (3, 2.5, 0.5), (1, 4.0, 3.0)]
)
def test_kummer_form(delta: int, a_t: float, b_t: float) -> None:
    def integrand(lam: float) -> float:
        if lam >= 1:
            return 0.0
        return gamma_density(delta, lam) * math.exp(lam * a_t + fan_psi(lam) * b_t)

    v = simpson(integrand, 0, 1)
    const = delta**delta * math.exp(-delta) / gamma_lower_int(delta)
    closed = const * kummer_1f1_one(b_t + delta + 1, a_t + b_t + delta) / (b_t + delta)
    assert math.isclose(v, closed, rel_tol=1e-7)


def v_fun(delta: int, m: float, sum_hat: float, s: float, t: int, c: float) -> float:
    def integrand(lam: float) -> float:
        if lam >= 1:
            return 0.0
        expo = lam * (sum_hat - t * c) / m + fan_psi(lam) * s / m**2
        return gamma_density(delta, lam) * math.exp(expo)

    return simpson(integrand, 0, 1)


def lower_limit(vf, alpha: float, lo: float, hi: float) -> float:
    """inf {c : V(c) < 2/alpha} for antitone V, by bisection."""
    assert vf(lo) >= 2 / alpha > vf(hi)
    for _ in range(60):
        mid = (lo + hi) / 2
        if vf(mid) < 2 / alpha:
            hi = mid
        else:
            lo = mid
    return hi


@pytest.mark.parametrize("t", [20, 50, 100])
def test_mirror_counterexample(t: int) -> None:
    # Y(1) = 1, Y(0) = -1, p = 1/2: tauHat = 2, sigmaHatSq = 4, m = 2, delta = 1.
    p, a, b = F(1, 2), F(1), F(-1)
    assert {tau_hat(p, a, b, w) for w in (True, False)} == {2}
    assert {sigma_hat_sq(p, a, b, w) for w in (True, False)} == {4}
    alpha = 0.05

    def vf(c: float) -> float:
        return v_fun(1, 2.0, 2.0 * t, 4.0 * t, t, c)

    # the Lean lower bound V_t(-1/2) >= e^{t/10}/25 and the true value V_t(2) <= 1
    assert vf(-0.5) >= math.exp(t / 10) / 25
    assert vf(2.0) <= 1
    lo = lower_limit(vf, alpha, -0.5, 2.0)  # corrected lower limit L'_t
    assert -0.5 <= lo <= 2
    printed_upper = 1 - lo  # Theorem 3.2's mirror tau -> 1 - tau
    assert printed_upper < 2  # misses the true running mean 2 on every path
    # the right mirror negates tauHat: V^-(c) = V(4 + c), so U_t = 4 - L'_t >= 2
    corrected_upper = 4 - lo
    assert corrected_upper >= 2


@pytest.mark.parametrize("alpha", [0.05, 0.1, 0.25, 0.4])
def test_thm_3_2_limsup_counterexample(alpha: float) -> None:
    big = 64 / alpha
    # V_1 at the truth: sumHat = 0, S = 0, t = 1, c = -B
    v = v_fun(1, 2.0, 0.0, 0.0, 1, -big)
    assert v >= math.exp(big / 4) / 8 >= 2 / alpha


# ------------------------------------------------------------ Theorem 4.3 (exact)


def test_panel_counterexample() -> None:
    p, a, b = F(1, 2), F(1), F(1)
    s2 = sigma_sq(p, a, b)
    assert s2 == 4
    coupled = [(F(1, 2), (w, w)) for w in (True, False)]
    indep = [(F(1, 4), (w1, w2)) for w1 in (True, False) for w2 in (True, False)]

    def var_sum(design) -> F:
        vals = [(q, tau_hat(p, a, b, w1) + tau_hat(p, a, b, w2)) for q, (w1, w2) in design]
        mean = sum(q * x for q, x in vals)
        assert mean == 0  # unbiased for tau_1 + tau_2 = 0
        return sum(q * (x - mean) ** 2 for q, x in vals)

    assert var_sum(coupled) == 16 > 2 * s2 == 8
    assert var_sum(indep) == 8
    # stacked propensity of unit 2 given unit 1 treated
    assert sum(q for q, (w1, w2) in coupled if w1 and w2) / sum(
        q for q, (w1, _) in coupled if w1
    ) == 1


# ------------------------------------------------- Theorem 4.1, Step 1 and eq. (14)


@pytest.mark.parametrize("v,eta2,ell", [(1.0, 1.0, 0.5), (4.0, 0.25, -3.0), (10.0, 2.0, 2.0)])
def test_gaussian_mixture_closed_form(v: float, eta2: float, ell: float) -> None:
    sd = math.sqrt(eta2)

    def integrand(lam: float) -> float:
        dens = math.exp(-(lam**2) / (2 * eta2)) / math.sqrt(2 * math.pi * eta2)
        return math.exp(lam * ell - lam**2 * v / 2) * dens

    numeric = simpson(integrand, -12 * sd, 12 * sd, 20000)
    a = 1 + eta2 * v
    closed = math.sqrt(1 / a) * math.exp(eta2 * ell**2 / (2 * a))
    assert math.isclose(numeric, closed, rel_tol=1e-8)


def test_gaussian_boundary() -> None:
    for v, eta2, alpha, t in product([0.0, 1.0, 7.5], [0.1, 1.0, 3.0], [0.05, 0.2], [1, 4, 30]):
        a = 1 + eta2 * v
        for ell in [x / 4 for x in range(-80, 81)]:
            lhs = math.sqrt(1 / a) * math.exp(eta2 * ell**2 / (2 * a)) < 1 / alpha
            rhs = (ell / t) ** 2 < a / (t**2 * eta2) * math.log(a / alpha**2)
            margin = abs(math.log(math.sqrt(1 / a)) + eta2 * ell**2 / (2 * a) + math.log(alpha))
            if margin > 1e-9:
                assert lhs == rhs


# ----------------------------------------------------------------- Appendix F


def eta_obj(t: float, alpha: float, x: float) -> float:
    return (t * x + 1) / (t**2 * x) * math.log((t * x + 1) / alpha**2)


def eta_obj_deriv(t: float, alpha: float, x: float) -> float:
    return -1 / (t**2 * x**2) * math.log((t * x + 1) / alpha**2) + 1 / (t * x)


def solve_u(rhs: float) -> float:
    """The root u > 1 of u e^{-u} = rhs (the W_{-1} branch), by bisection."""
    lo, hi = 1.0, 200.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if mid * math.exp(-mid) > rhs:
            lo = mid
        else:
            hi = mid
    return lo


def test_appendix_f() -> None:
    t, alpha = 10.0, 0.05
    for x in [0.05, 0.3, 2.0]:
        h = 1e-6
        fd = (eta_obj(t, alpha, x + h) - eta_obj(t, alpha, x - h)) / (2 * h)
        assert math.isclose(fd, eta_obj_deriv(t, alpha, x), rel_tol=1e-5)
    u_right = solve_u(alpha**2 * math.exp(-1))
    u_printed = solve_u(alpha**2 * math.exp(1))
    assert round(u_right, 2) == 9.21 and round(u_printed, 2) == 6.93
    x_right, x_printed = (u_right - 1) / t, (u_printed - 1) / t
    assert abs(eta_obj_deriv(t, alpha, x_right)) < 1e-9
    assert math.isclose(eta_obj_deriv(t, alpha, x_printed), -2 / (t**2 * x_printed**2))
    # the right critical point is the minimizer on a grid
    best = min(eta_obj(t, alpha, k / 1000) for k in range(1, 20000))
    assert eta_obj(t, alpha, x_right) <= best + 1e-12
    # the printed eta is about 0.85 of the right one
    assert round(math.sqrt(x_printed / x_right), 2) == 0.85


def test_appendix_f_witness() -> None:
    alpha = math.sqrt(2 * math.exp(-3))
    assert 0 < alpha < 1
    assert math.isclose(2 * math.exp(-2), alpha**2 * math.exp(1))
    assert math.isclose(eta_obj_deriv(1.0, alpha, 1.0), -2.0)


@pytest.mark.parametrize("alpha", [0.01, 0.05, 0.3, 0.9])
@pytest.mark.parametrize("t", [1.0, 10.0, 500.0])
def test_appendix_f_lambert_w(t: float, alpha: float) -> None:
    """x* = (-W_{-1}(-alpha^2/e) - 1)/t is positive, critical, and the minimizer on a grid."""
    x_star = (-lambertw(-(alpha**2) * math.exp(-1), -1).real - 1) / t
    assert x_star > 0
    scale = 1 / (t * x_star)
    assert abs(eta_obj_deriv(t, alpha, x_star)) < 1e-9 * scale
    f_star = eta_obj(t, alpha, x_star)
    for k in range(-400, 401):
        if k != 0:
            assert f_star < eta_obj(t, alpha, x_star * math.exp(k / 50))


# ------------------------------------------------ Eq. (13) under the limsup bound


@pytest.mark.parametrize("lam", [F(1, 100), F(1, 4), F(1, 2), F(99, 100)])
def test_eq_13_limsup_counterexample(lam: F) -> None:
    """p = 1/2, m = 2, Y_1(1) = 0, Y_1(0) = 4/lam: E M_1 >= e^2/2 > 1 = M_0."""
    p, m, b = F(1, 2), F(2), 4 / lam

    def exponent(w: bool) -> tuple[F, F]:
        dev = tau_hat(p, F(0), b, w) - (0 - b)
        return lam * dev / m, sigma_hat_sq(p, F(0), b, w) / m**2

    assert exponent(True) == (2, 0)  # exact: M_1 = e^2 when the first unit is treated
    lin, quad = exponent(False)
    m1_control = math.exp(float(lin) + fan_psi(float(lam)) * float(quad))
    assert (math.exp(2) + m1_control) / 2 >= math.exp(2) / 2 > 3


# ------------------------------------------------ Theorem 3.2: printed formula and limits


@pytest.mark.parametrize("delta", ["0.5", "1", "2.7"])
@pytest.mark.parametrize("a_t,b_t", [("-3", "0"), ("1.5", "2"), ("8", "10.25")])
def test_printed_formula(delta: str, a_t: str, b_t: str) -> None:
    """The mixture integral equals the printed 1F1 formula, for non-integer delta too."""
    d, a, b = mp.mpf(delta), mp.mpf(a_t), mp.mpf(b_t)
    norm = mp.gamma(d) - mp.gammainc(d, d)

    def integrand(u: mp.mpf) -> mp.mpf:  # u = 1 - lambda
        lam = 1 - u
        f = d**d * mp.exp(-d * u) * u ** (d - 1) / norm
        return f * mp.exp(lam * a + (lam + mp.log(u)) * b)

    printed = d**d * mp.exp(-d) / norm / (b + d) * mp.hyp1f1(1, b + d + 1, a + b + d)
    assert mp.almosteq(mp.quad(integrand, [0, 0.01, 0.1, 0.5, 1]), printed, rel_eps=1e-6)


@pytest.mark.parametrize("m,sum_hat,s,t", [(2.0, 4.0, 8.0, 2), (5.0, -7.0, 40.0, 3)])
def test_literal_lower_limit_is_minus_infinity(m: float, sum_hat: float, s: float, t: int) -> None:
    """V_t(c) grows without bound as c -> -infinity, so {c : V_t(c) >= K} has no lower bound."""
    values = [v_fun(1, m, sum_hat, s, t, -c) for c in (0.0, 10.0, 20.0, 40.0, 80.0)]
    assert all(x < y for x, y in pairwise(values))
    assert values[-1] > 1e6


# ------------------------------------------------ Eq. (14): time-uniform coverage


def test_eq_14_coverage_simulation() -> None:
    """Simulation (seed 714): the miss rate over t <= 2000 is at most alpha, with predictable
    standard deviations that depend on the past."""
    rng = np.random.default_rng(714)
    paths, horizon, eta2, alpha = 4000, 2000, 1.0, 0.1
    total, var = np.zeros(paths), np.zeros(paths)
    missed = np.zeros(paths, dtype=bool)
    for t in range(1, horizon + 1):
        sd = np.where(total > 0, 2.0, 0.5)
        total += sd * rng.standard_normal(paths)
        var += sd**2
        a = var * eta2 + 1
        half = np.sqrt(2 * a / (t**2 * eta2) * np.log(np.sqrt(a) / alpha))
        missed |= np.abs(total / t) >= half
    assert missed.mean() <= alpha


# ------------------------------------------------ Eq. (15) as printed


def test_eq_15_counterexample() -> None:
    p, a, b = F(1, 2), F(1), F(-1)
    for w in (True, False):
        assert tau_hat(p, a, b, w) - (a - b) == 0  # u_j = 0 on both arms
    assert sigma_sq(p, a, b) == 4  # the bound, against a true variance of 0
    # the rate allowed by (15), over the sqrt(t) scale of the Gaussian sum, tends to 0
    ratios = [(4 * t) ** 0.375 * math.log(4 * t) / math.sqrt(t) for t in (1e10, 1e20, 1e40, 1e80)]
    assert all(x > y for x, y in pairwise(ratios))
    assert ratios[-1] < 1e-6


# ------------------------------------------------ Section 5.1: post-treatment covariates


def test_post_treatment_covariate() -> None:
    """X_{t+1} = W_t with a fair coin: the propensity given X_{1:T} is 0 or 1, and the proxy
    estimator with proxy X_{t+1} and Y = 0 has mean -1 while tau = 0."""
    p = F(1, 2)
    for x in (0, 1):
        joint = sum((p for w in (0, 1) if w == x and w == 1), F(0))
        marginal = sum((p for w in (0, 1) if w == x), F(0))
        assert joint / marginal == x
    mean = expect(p, lambda w: tau_hat(p, 0 - F(int(w)), 0 - F(int(w)), w))
    assert mean == -1


# ------------------------------------------------ Theorem 4.3: the first stacked interval


@pytest.mark.parametrize("eta2", [1.0, 0.821])
def test_stacked_first_interval_misses(eta2: float) -> None:
    """Ten units, one coin, Y = 1, p = 1/2, alpha = 0.05: |sum tauhat| = 20 on both outcomes of the
    coin, above the unscaled half-width, so the t = 1 interval misses with probability one."""
    n, p = 10, F(1, 2)
    for w in (True, False):
        assert abs(n * tau_hat(p, F(1), F(1), w)) == 20
        s = float(n * sigma_hat_sq(p, F(1), F(1), w))
        assert s == 40
        half = math.sqrt((s * eta2 + 1) / eta2 * math.log((s * eta2 + 1) / 0.05**2))
        assert half < 20
