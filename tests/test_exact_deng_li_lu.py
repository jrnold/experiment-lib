# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "scipy", "numpy"]
# ///
"""Mirror of `ExperimentLib/Papers/DengLiLu/`.

Deng, Li & Lu (arXiv:1910.03788v2), post-selection inference in A/B tests. The model is
Delta | mu ~ Normal(mu, v), v = sigma^2/N, with a prior on mu. Conjugate-Gaussian quantities and
the Eq. (13) counterexample are checked in exact `Fraction` arithmetic; everything involving
Gaussian tail integrals (truncated moments, the Laplace posterior, Tweedie's formula for
non-Gaussian priors) is checked against numerical quadrature.

Lean names: `like`, `marg`, `postE`, `postMean`, `postVar` (Model), `tweedie_mean`, `tweedie_var`
(Tweedie), `postMeanG`, `postVarG`, `postMean_gaussianReal` (Conjugate), `integral_Ioi_sub_mul_like`, `remark_1`,
`selBias_abs_gt_eq` (WinnersCurse), `postMean_null_mixture`, `postVar_null_mixture`, `eq_13_counterexample`, `postOdds_gt_printed_sbb_bound`, `postMean_and_postVar_ghidorah`,
`varBound_not_mono`, `adjP`, `adjP_ge`, `adjP_gt_one` (ColdStart), `postMean_le_iff_deriv_nonpos`
(Tweedie), `lapMean`, `lap_cancel` (Laplace), `split_mean`, `split_second_moment` (Splitting),
`cmle_equation`, `selection_illustration` (Cmle), `postMean_laplace`, `postVar_laplace`,
`lapWeight_le`, `postMean_laplace_correction` (LaplacePosterior), `postMean_mem_of_symmetric`,
`eq12_counterexample` (Symmetric), `plugIn_counterexample` (PlugIn), `infoGain_eq`,
`postVarBoth_isLeast`, `relatedMetrics_counterexample` (RelatedMetrics).

The paper's released R code (github.com/lycbest1-yicheng/ghidorah, commit 851227c) is mirrored in
`r_local_h1_bound`, to check that it computes the corrected Eq. (13) and the Sellke-Bayarri-Berger
bound in its right direction, not the printed displays.
"""

from __future__ import annotations

import math
from fractions import Fraction as F

import numpy as np
import pytest
from scipy import integrate, stats

SQ2 = math.sqrt(2.0)


def phi(x: float, m: float, v: float) -> float:
    return math.exp(-((x - m) ** 2) / (2 * v)) / math.sqrt(2 * math.pi * v)


def quad(f, a=-math.inf, b=math.inf) -> float:
    return integrate.quad(f, a, b, limit=400, epsabs=1e-13, epsrel=1e-11)[0]


# ------------------------------------------------------------------ posterior by quadrature


def laplace_density(nu: float):
    lam = SQ2 / nu
    return lambda mu: math.exp(-lam * abs(mu)) * lam / 2


def post_moments(prior, v: float, d: float, atoms=()):
    """Posterior (marginal, mean, variance) for a prior density plus weighted atoms."""
    m = quad(lambda mu: prior(mu) * phi(d, mu, v)) if prior else 0.0
    m1 = quad(lambda mu: mu * prior(mu) * phi(d, mu, v)) if prior else 0.0
    m2 = quad(lambda mu: mu * mu * prior(mu) * phi(d, mu, v)) if prior else 0.0
    for w, a in atoms:
        m += w * phi(d, a, v)
        m1 += w * a * phi(d, a, v)
        m2 += w * a * a * phi(d, a, v)
    mean = m1 / m
    return m, mean, m2 / m - mean**2


# ------------------------------------------------------------------ winner's curse


@pytest.mark.parametrize("mu,v,c", [(0.0, 1.0, 1.0), (0.3, 0.5, -1.0), (-1.0, 2.0, 0.7)])
def test_truncated_first_moment(mu, v, c):
    """`integral_Ioi_sub_mul_like` and `integral_Iio_sub_mul_like`."""
    up = quad(lambda x: (x - mu) * phi(x, mu, v), c, math.inf)
    lo = quad(lambda x: (x - mu) * phi(x, mu, v), -math.inf, c)
    assert up == pytest.approx(v * phi(c, mu, v), rel=1e-9)
    assert lo == pytest.approx(-v * phi(c, mu, v), rel=1e-9)


@pytest.mark.parametrize("mu", [-0.8, -0.1, 0.0, 0.2, 1.5])
def test_eq_1_and_sign(mu):
    """Eq. (1) (with sigma = sd of Delta) equals E(Delta - mu | |Delta| > K); positive iff mu > 0."""
    v, K = 0.7, 1.1
    s = math.sqrt(v)
    num = quad(lambda x: (x - mu) * phi(x, mu, v), K, math.inf) + quad(
        lambda x: (x - mu) * phi(x, mu, v), -math.inf, -K
    )
    den = stats.norm.cdf((-K - mu) / s) + 1 - stats.norm.cdf((K - mu) / s)
    paper = s * (stats.norm.pdf((K - mu) / s) - stats.norm.pdf((-K - mu) / s)) / den
    assert num / den == pytest.approx(paper, rel=1e-8)
    assert num == pytest.approx(v * (phi(K, mu, v) - phi(-K, mu, v)), rel=1e-8, abs=1e-14)
    assert (paper > 0) == (mu > 0)


@pytest.mark.parametrize("d", [-2.0, 1.2, 1.5, 3.0])
def test_eq_1_is_the_conditional_score_equation(d):
    """Eq. (1): its root in mu maximizes the likelihood of Delta given |Delta| > K."""
    from scipy import optimize

    v, K = 0.7, 1.1
    s = math.sqrt(v)

    def sel(mu):
        return stats.norm.cdf((-K - mu) / s) + stats.norm.sf((K - mu) / s)

    def negloglike(mu):
        return -(stats.norm.logpdf(d, mu, s) - math.log(sel(mu)))

    def eq1(mu):
        rhs = s * (stats.norm.pdf((K - mu) / s) - stats.norm.pdf((-K - mu) / s)) / sel(mu)
        return d - mu - rhs

    cmle = optimize.minimize_scalar(negloglike, bounds=(-10, 10), method="bounded", options={"xatol": 1e-12}).x
    assert eq1(cmle) == pytest.approx(0.0, abs=1e-5)
    assert abs(cmle) < abs(d)  # the CMLE shrinks the selected estimate toward zero


def test_selection_bias_positive_one_sided():
    """`selBias_Ioi`: E(Delta - mu | Delta > c) > 0 for every threshold."""
    for c in np.linspace(-3, 3, 13):
        assert stats.truncnorm.mean(c, np.inf) > 0


def test_expected_max():
    """`integral_sup'_ge`: E max(Z1, Z2) = 1/sqrt(pi) > 0 = max E Zj for iid N(0, 1)."""
    emax = quad(lambda x: 2 * x * stats.norm.pdf(x) * stats.norm.cdf(x))
    assert emax == pytest.approx(1 / math.sqrt(math.pi), rel=1e-9)


# ------------------------------------------------------------------ Gaussian prior, Eq. (3)


def post_mean_g(m0: F, tau: F, v: F, d: F) -> F:
    return (tau * d + v * m0) / (tau + v)


def post_var_g(tau: F, v: F) -> F:
    return tau * v / (tau + v)


@pytest.mark.parametrize("m0,tau,v,d", [(0.0, 3.0, 1.0, 4.0), (2.0, 1.0, 1.0, 1.0), (-0.5, 0.2, 0.7, 0.3)])
def test_conjugate(m0, tau, v, d):
    """`postMean_gauss`, `postVar_gauss`, `marg_gauss` against quadrature."""
    m, mean, var = post_moments(lambda mu: phi(mu, m0, tau), v, d)
    assert m == pytest.approx(phi(d, m0, tau + v), rel=1e-9)
    assert mean == pytest.approx(float(post_mean_g(F(m0), F(tau), F(v), F(d))), rel=1e-9)
    assert var == pytest.approx(float(post_var_g(F(tau), F(v))), rel=1e-8)


def test_eq_3_and_shifted_counterexample():
    """`postMean_gaussianReal`; `postMean_gt_of_shifted`: Normal(2, 1) prior, v = 1, Delta = 1 gives 3/2 > 1."""
    tau, v, d = F(3), F(1), F(4)
    assert post_mean_g(F(0), tau, v, d) == tau / (v + tau) * d
    assert post_mean_g(F(2), F(1), F(1), F(1)) == F(3, 2)


# ------------------------------------------------------------------ Tweedie, Eq. (2)


@pytest.mark.parametrize("d", [-2.0, 0.3, 1.7, 4.0])
def test_tweedie_laplace_prior(d):
    """`tweedie_mean`, `tweedie_var` for a Laplace prior, derivatives by finite differences."""
    v, nu = 0.5, 1.3
    prior = laplace_density(nu)

    def logm(x):
        return math.log(post_moments(prior, v, x)[0])

    h = 1e-3
    l1 = (logm(d + h) - logm(d - h)) / (2 * h)
    l2 = (logm(d + h) - 2 * logm(d) + logm(d - h)) / h**2
    _, mean, var = post_moments(prior, v, d)
    assert mean == pytest.approx(d + v * l1, abs=1e-5)
    assert var == pytest.approx(v * (1 + v * l2), abs=1e-4)
    # Section 4.2: the Laplace prior is log-concave, so Var(mu | Delta) <= v.
    assert var <= v + 1e-12
    # `postMean_le_iff_deriv_nonpos`: E(mu | Delta) <= Delta exactly when l'(Delta) <= 0, which
    # for this symmetric unimodal prior means Delta >= 0.
    assert (mean <= d) == (l1 <= 0) == (d >= 0)


def test_mean_bound_needs_centring():
    """Section 4.3: a log-concave prior off zero has l'(Delta) > 0 and E(mu | Delta) > Delta."""
    v, d = 1.0, 1.0
    for prior in (lambda mu: phi(mu, 2.0, 1.0), lambda mu: laplace_density(1.0)(mu - 2.0)):
        _, mean, var = post_moments(prior, v, d)
        assert mean > d
        assert var <= v + 1e-12  # the variance half of the claim needs log-concavity only


@pytest.mark.parametrize("a,b", [(F(1, 2), F(1, 2)), (F(7, 8), F(1, 8)), (F(1, 1000), F(999, 1000))])
def test_eq_12_counterexample(a, b):
    """`eq12_counterexample`: Normal(2, 1) alternative, v = 1, Delta = 1: E(mu | Delta) = 3w/2 > w."""
    m1 = post_mean_g(F(2), F(1), F(1), F(1))
    assert m1 == F(3, 2)
    # exact in units of the ratio B = marg1/marg0 > 0: w = b B/(a + b B), so 3w/2 > w for any B
    for bf in [F(1, 100), F(1), F(100)]:
        w = b * bf / (a + b * bf)
        assert w * m1 == F(3, 2) * w > w * 1
    # quadrature, at the actual Bayes factor
    _, mean, _ = post_moments(lambda mu: float(b) * phi(mu, 2.0, 1.0), 1.0, 1.0, atoms=[(float(a), 0.0)])
    bf = phi(1, 2, 2) / phi(1, 0, 1)
    w = float(b) * bf / (float(a) + float(b) * bf)
    assert mean == pytest.approx(1.5 * w, rel=1e-8)
    assert mean > w


@pytest.mark.parametrize("d", [0.0, 0.4, 1.5, 4.0])
@pytest.mark.parametrize(
    "prior",
    [
        lambda mu: phi(mu, 0.0, 3.0),
        laplace_density(1.3),
        lambda mu: 1 / 5 if abs(mu) <= 2.5 else 0.0,
        lambda mu: math.exp(-(mu**4) / 4) / 2.5636939453,
    ],
)
def test_symmetric_log_concave_repairs(prior, d):
    """`postMean_mem_of_symmetric` and the repaired Eqs. (12), (13), symmetric log-concave priors."""
    v = 0.8
    m, m1, v1 = (
        [quad(lambda mu: mu**j * prior(mu) * phi(d, mu, v), -2.5, 2.5) for j in range(3)]
        if prior(2.6) == 0
        else [quad(lambda mu: mu**j * prior(mu) * phi(d, mu, v)) for j in range(3)]
    )
    m1, v1 = m1 / m, v1 / m - (m1 / m) ** 2
    assert -1e-10 <= m1 <= d + 1e-10
    assert v1 <= v + 1e-10
    m0 = phi(d, 0, v)
    for p in [0.1, 0.5, 0.875]:
        w = (1 - p) * m / (p * m0 + (1 - p) * m)
        assert w * m1 <= w * d + 1e-10
        assert w * v1 + w * (1 - w) * m1**2 <= w * v + w * (1 - w) * d**2 + 1e-10


# ------------------------------------------------------------------ Section 3.4, related metrics


def info_gain(r: F, rho: F) -> F:
    """Var(mu1 | D1) - Var(mu1 | D1, D2), unit variances, by exact 2x2 linear algebra."""
    a, b = F(2), r + rho
    det = a * a - b * b
    c1, c2 = F(1), r
    one = 1 - c1 * c1 / a
    both = 1 - (c1 * (a * c1 - b * c2) + c2 * (a * c2 - b * c1)) / det
    return one - both


def test_related_metrics():
    """`infoGain_eq`, `relatedMetrics_counterexample`, and the repair region, exactly."""
    grid = [F(i, 10) for i in range(-9, 10)]
    for r in grid:
        for rho in grid:
            assert info_gain(r, rho) == (r - rho) ** 2 / (8 - 2 * (r + rho) ** 2)
    assert info_gain(F(0), F(1, 2)) == F(1, 30)
    assert info_gain(F(1, 2), F(1, 2)) == 0
    assert info_gain(F(0), F(9, 10)) == F(81, 638)
    assert info_gain(F(0), F(0)) == 0
    # on this grid both halves of the claim hold while r >= rho
    h = F(1, 10)
    for r in grid:
        for rho in grid:
            if r >= rho and r + h < 1:
                assert info_gain(r + h, rho) > info_gain(r, rho)
            if r >= rho and rho - h > -1:
                assert info_gain(r, rho - h) > info_gain(r, rho)


def test_related_metrics_best_linear_predictor():
    """`postVarBoth_isLeast`: the conditional variance is the least linear-prediction error."""
    for r, rho in [(F(0), F(1, 2)), (F(1, 2), F(9, 10)), (F(-3, 10), F(2, 5))]:
        s = r + rho
        mse = lambda a, b: 1 - 2 * (a + b * r) + 2 * a * a + 2 * b * b + 2 * a * b * s
        dd = 4 - s * s
        a, b = (2 - r * s) / dd, (2 * r - s) / dd
        assert mse(a, b) == F(1, 2) - info_gain(r, rho)
        for da in [F(-1, 3), F(0), F(1, 7)]:
            for db in [F(-1, 5), F(0), F(1, 2)]:
                assert mse(a + da, b + db) >= mse(a, b)


# ------------------------------------------------------------------ Laplace prior, Eqs. (4)-(8)


def laplace_closed_form(d: float, v: float, nu: float):
    s = math.sqrt(v)
    b = SQ2 * v / nu

    def Fn(x):
        return math.exp(SQ2 * x / nu) * stats.norm.cdf((-x - b) / s)

    def fn(x):
        return nu / (s * SQ2) * math.exp(SQ2 * x / nu) * stats.norm.pdf((-x - b) / s)

    w = Fn(d) / (Fn(d) + Fn(-d))
    mean = w * (d + b) + (1 - w) * (d - b)
    G = Fn(d) + Fn(-d)
    var = v - 4 * v**2 / nu**2 * (G * fn(d) - 2 * Fn(d) * Fn(-d)) / G**2
    return mean, var, b


@pytest.mark.parametrize("d", [-3.0, -0.4, 0.0, 0.25, 1.0, 2.5])
@pytest.mark.parametrize("v,nu", [(1.0, 1.0), (0.3, 2.0), (2.0, 0.5)])
def test_eq_4_5(d, v, nu):
    """`postMean_laplace`, `postVar_laplace`: Eqs. (4)-(5); and |E - Delta| <= b."""
    mean, var, b = laplace_closed_form(d, v, nu)
    _, qmean, qvar = post_moments(laplace_density(nu), v, d)
    assert mean == pytest.approx(qmean, abs=1e-8)
    assert var == pytest.approx(qvar, abs=1e-8)
    assert abs(mean - d) <= b + 1e-12


def test_lap_cancel():
    """`lap_cancel`: e^{lam D} phi((D + b)/s) = e^{-lam D} phi((D - b)/s) with b = lam s^2."""
    lam, s = 1.7, 0.6
    b = lam * s * s
    for d in [-2.0, 0.0, 0.9, 3.1]:
        lhs = math.exp(lam * d) * stats.norm.pdf((d + b) / s)
        rhs = math.exp(-lam * d) * stats.norm.pdf((d - b) / s)
        assert lhs == pytest.approx(rhs, rel=1e-12)


def test_laplace_asymptote():
    """Section 3.2, `postMean_laplace_correction`: E(mu | Delta) - Delta -> -b, +b at the two ends."""
    v, nu = 1.0, 1.0
    mean, _, b = laplace_closed_form(8.0, v, nu)
    assert mean - 8.0 == pytest.approx(-b, abs=1e-6)
    mean, _, b = laplace_closed_form(-8.0, v, nu)
    assert mean + 8.0 == pytest.approx(b, abs=1e-6)


@pytest.mark.parametrize("v,nu", [(1.0, 1.0), (0.3, 2.0), (2.0, 0.5)])
def test_laplace_weight_bound(v, nu):
    """`lapWeight_le`: 0 <= w(Delta) <= exp(-(Delta - b)^2 / (2v)) for Delta >= b."""
    b = SQ2 * v / nu
    for t in [0.0, 0.5, 1.0, 2.0, 3.0]:
        d = b + t * math.sqrt(v)
        mean, _, _ = laplace_closed_form(d, v, nu)
        w = (mean - (d - b)) / (2 * b)
        assert -1e-12 <= w <= math.exp(-((d - b) ** 2) / (2 * v)) + 1e-12


# ------------------------------------------------------------------ zero-inflated priors


def test_eq_9_10_ghidorah():
    """`postMean_and_postVar_ghidorah`: mixture mean and variance from the component posteriors."""
    v, d, nu, tau = 0.8, 1.3, 1.5, 0.6
    a, c, dd = 0.6, 0.25, 0.15  # zero, Gaussian, Laplace prior weights
    lap = laplace_density(nu)
    _, mean, var = post_moments(lambda mu: c * phi(mu, 0, tau) + dd * lap(mu), v, d, atoms=[(a, 0.0)])
    mg, meang, varg = post_moments(lambda mu: phi(mu, 0, tau), v, d)
    ml, meanl, varl = post_moments(lap, v, d)
    m0 = phi(d, 0, v)
    tot = a * m0 + c * mg + dd * ml
    pg, pl = c * mg / tot, dd * ml / tot
    assert mean == pytest.approx(pg * meang + pl * meanl, rel=1e-9)
    assert var == pytest.approx(pg * varg + pl * varl + pg * meang**2 + pl * meanl**2 - mean**2, rel=1e-8)


def test_eq_13_counterexample_exact():
    """`eq_13_counterexample`: w = 1/2, m1 = 3, V1 = 3/4, v = 1, Delta = 4."""
    w, v, d = F(1, 2), F(1), F(4)
    m1, v1 = post_mean_g(F(0), F(3), v, d), post_var_g(F(3), v)
    assert (m1, v1) == (F(3), F(3, 4))
    var = w * v1 + w * (1 - w) * m1**2
    printed = w * v + w**3 * (1 - w) * d**2
    corrected = w * v + w * (1 - w) * d**2
    assert var == F(21, 8)
    assert printed == F(3, 2)
    assert printed < var <= corrected


def test_eq_13_printed_bound_fails_at_paper_prior_odds():
    """With the paper's empirical prior odds 1:7 the printed bound still fails for some Delta."""
    v, tau = 1.0, 3.0
    p1 = 1 / 8
    fails = []
    for d in np.linspace(0.5, 6, 56):
        m0, m1 = phi(d, 0, v), phi(d, 0, tau + v)
        w = p1 * m1 / ((1 - p1) * m0 + p1 * m1)
        k = tau / (tau + v)
        var = w * k * v + w * (1 - w) * (k * d) ** 2
        _, _, qvar = post_moments(lambda mu: p1 * phi(mu, 0, tau), v, d, atoms=[(1 - p1, 0.0)])
        assert var == pytest.approx(qvar, rel=1e-7)
        printed = w * v + w**3 * (1 - w) * d * d
        corrected = w * v + w * (1 - w) * d * d
        assert var <= corrected + 1e-12
        fails.append(var > printed)
    assert any(fails)


def test_eq_14_inverted():
    """`postOdds_gt_printed_sbb_bound`: equal prior odds, Normal(0, 3) alternative, v = 1, Delta = 4."""
    odds = phi(4, 0, 4) / phi(4, 0, 1)
    assert odds == pytest.approx(math.exp(6) / 2, rel=1e-12)
    z = 2 * stats.norm.sf(4)
    printed = -math.e * z * math.log(z)
    assert printed < 1 < odds
    # The Sellke-Bayarri-Berger direction, odds <= prior odds / (-e z log z), holds here.
    assert odds <= 1 / printed
    # -e z log z <= 1 on [0, 1] (`neg_e_mul_log_le_one`), with equality at z = 1/e.
    zs = np.linspace(1e-9, 1, 10001)
    assert np.all(-math.e * zs * np.log(zs) <= 1 + 1e-12)


def sbb(z: float) -> float:
    """The Sellke-Bayarri-Berger calibration -e z log z (a lower bound for B01 when z < 1/e)."""
    return -math.e * z * math.log(z)


def r_local_h1_bound(d: float, v: float, prior_odds: float):
    """`localH1Bound$predict` of the authors' `methods/BFBound/bfbound.R`, with scale = 1."""
    z = 2 * stats.norm.sf(abs(d) / math.sqrt(v))
    bf10 = 1 / sbb(z) if z <= math.exp(-1) else math.exp(-1) / z
    post_odds = bf10 * prior_odds
    w = post_odds / (1 + post_odds)
    var = w * v + w * d * d - w * w * d * d
    return w, d * w, min(var, v)


def test_r_code_uses_corrected_displays():
    """The R code computes w v + w(1 - w) Delta^2 and prior odds / (-e z log z)."""
    d, v, odds = 4.0, 1.0, 1.0
    w, fit, var = r_local_h1_bound(d, v, odds)
    z = 2 * stats.norm.sf(4)
    assert w / (1 - w) == pytest.approx(odds / sbb(z), rel=1e-12)  # not odds * sbb(z)
    assert w > 0.99  # the printed Eq. (14) would give w <= 1/2
    assert fit == pytest.approx(w * d)
    corrected = w * v + w * (1 - w) * d * d
    printed = w * v + w**3 * (1 - w) * d * d
    assert min(corrected, v) == pytest.approx(var, rel=1e-12)
    assert printed != pytest.approx(corrected, rel=1e-6)


def test_plug_in_variance_is_not_a_bound():
    """Section 4.3: an upper bound on P(H1 | Delta) plugged into Eq. (13) does not bound Var.

    Alternative Normal(0, 999999) (centred, log-concave), v = 1, Delta = 4, prior odds 1. The true
    w = 0.749 and Var(mu | Delta) = 3.76; the Sellke-Bayarri-Berger bound gives w_bar = 0.998 and
    the corrected Eq. (13) at w_bar is 1.02. Lean: `plugIn_counterexample` (Var > 2.8, the four
    plug-in values < 1.3); `varBound_not_mono` is the w_bar = 1 case.
    """
    v, d, tau = 1.0, 4.0, 999999.0
    bf10 = phi(d, 0, tau + v) / phi(d, 0, v)
    assert 1.04 < bf10 < 2.99
    w = bf10 / (1 + bf10)
    k = tau / (tau + v)
    var = w * k * v + w * (1 - w) * (k * d) ** 2
    z = 2 * stats.norm.sf(d)
    q = sbb(z)
    assert 0 < z <= math.exp(-8) and 0 < q < 0.01
    assert bf10 <= 1 / q  # the bound on the odds itself holds here
    assert 1 / q == pytest.approx(600.8, abs=0.1)
    wbar = (1 / q) / (1 + 1 / q)
    assert w <= wbar
    assert w * d <= wbar * d  # the mean bound, Eq. (12), is monotone in w
    plug_in = wbar * v + wbar * (1 - wbar) * d * d
    assert (w, var, wbar, plug_in) == pytest.approx((0.7488, 3.758, 0.99834, 1.0249), rel=1e-3)
    # repaired and printed Eq. (13), at the weight from Eq. (14) the right way up and as printed
    for u in [wbar, q / (1 + q)]:
        for plug in [u * v + u * (1 - u) * d * d, u * v + u**3 * (1 - u) * d * d]:
            assert plug < 1.3 < 2.8 < var
    # exact: g(w) = w v + w (1 - w) D^2 peaks at w = 1/2 + v/(2 D^2), then decreases
    g = lambda x: x * F(1) + x * (1 - x) * F(16)
    assert g(F(1)) == 1 < F(21, 8) < g(F(1, 2)) == F(9, 2)


def test_sbb_calibration_is_not_a_bound_for_uniform_alternatives():
    """Eq. (14), right way up, still fails for some log-concave alternatives.

    For a Uniform(-K, K) alternative (symmetric, unimodal, log-concave) and z = 0.01 the Bayes
    factor B01 falls to 0.1229, below -e z log z = 0.1252. Normal alternatives respect it.
    """
    z = 0.01
    t = stats.norm.isf(z / 2)
    b01_unif = min(
        stats.norm.pdf(t) / ((stats.norm.cdf(t + K) - stats.norm.cdf(t - K)) / (2 * K))
        for K in np.linspace(3.0, 4.2, 121)
    )
    assert b01_unif == pytest.approx(0.1229, abs=2e-4)
    assert b01_unif < sbb(z) == pytest.approx(0.12518, abs=1e-5)
    # Normal(0, tau) alternatives: min over tau of B01 is t exp(-(t^2 - 1)/2), at tau = t^2 - 1.
    for zz in [0.1, 0.05, 0.01, 1e-3, 1e-4]:
        tt = stats.norm.isf(zz / 2)
        assert tt * math.exp(-(tt * tt - 1) / 2) >= sbb(zz)


def test_sbb_calibration_fails_for_a_smooth_local_alternative():
    """Eq. (14), right way up, fails for a density that is unimodal at 0 with both tails decaying.

    Density proportional to exp(-|mu/3.6|^20): smooth, positive everywhere, symmetric, log-concave.
    At z = 0.01, B01 = 0.12389 < -e z log z = 0.12518. High-precision quadrature.
    """
    from mpmath import erfinv, exp, mp, mpf, npdf, sqrt
    from mpmath import quad as mpquad

    with mp.workdps(20):
        t = sqrt(2) * erfinv(1 - mpf("0.01"))
        c = mpf("3.6")
        g = lambda m: exp(-((m / c) ** 20))
        cuts = [-6, -4.2, -3.6, -3, 0, 3, 3.6, 4.2, 6]
        b01 = npdf(t) * mpquad(g, cuts) / mpquad(lambda m: g(m) * npdf(t - m), cuts)
    assert float(b01) == pytest.approx(0.123889, abs=2e-6)
    assert float(b01) < 0.99 * sbb(0.01)


def test_r_code_large_p_branch_is_not_a_bound():
    """`bfbound.R` returns e^-1/p for p > 1/e, below one near p = 1.

    At Delta = 0 (p = 1) it returns 0.37, but the Bayes factor for H1 = Normal(0, 1/100) is 0.995.
    """
    assert r_local_h1_bound(0.0, 1.0, 1.0)[0] == pytest.approx(math.exp(-1) / (1 + math.exp(-1)))
    assert phi(0, 0, 1.01) / phi(0, 0, 1) > 0.99 > math.exp(-1)


def test_adjusted_p_value_exceeds_one():
    """`adjP_gt_one`: prior (1/2) delta_0 + (1/2) Normal(0, 3), v = 1, Delta = 0."""
    # exact: m1(0)/m0(0) = sqrt(1/4) = 1/2, so P(H1 | 0) = 1/3; the alternative's posterior is
    # symmetric, so P(mu >= 0 | 0) = P(mu <= 0 | 0) = 2/3 + (1/3)(1/2) = 5/6.
    w = F(1, 2) * F(1, 2) / (F(1, 2) + F(1, 2) * F(1, 2))
    assert w == F(1, 3)
    adj = 2 * ((1 - w) + w * F(1, 2))
    assert adj == F(5, 3) >= 2 * (1 - w) == F(4, 3) > 1
    # quadrature
    assert phi(0, 0, 4) / phi(0, 0, 1) == pytest.approx(0.5, rel=1e-12)
    m0, m1 = 0.5 * phi(0, 0, 1), 0.5 * phi(0, 0, 4)
    up = 0.5 * quad(lambda mu: phi(mu, 0, 3) * phi(0, mu, 1), 0, math.inf)
    lo = 0.5 * quad(lambda mu: phi(mu, 0, 3) * phi(0, mu, 1), -math.inf, 0)
    p_ge, p_le = (m0 + up) / (m0 + m1), (m0 + lo) / (m0 + m1)
    assert 2 * min(p_ge, p_le) == pytest.approx(5 / 3, rel=1e-9)


def test_tail_probability_illustration():
    """Section 1.2, `selection_illustration`: P(Delta > mu + 1.65 sd) = 4.947%, the paper's "5%"."""
    assert 0.0494 < stats.norm.sf(1.65) < 0.0495


# ------------------------------------------------------------------ experiment splitting


def test_split_second_moment_mc():
    """`split_mean`, `split_second_moment` by simulation, conditioning on bins of Delta_A."""
    rng = np.random.default_rng(1)
    n = 400_000
    mu = rng.laplace(0, 1, n)
    da = mu + rng.normal(0, 1, n)
    eb = rng.normal(0, 0.7, n)
    db = mu + eb
    mask = (da > 1.0) & (da < 1.2)
    assert db[mask].mean() == pytest.approx(mu[mask].mean(), abs=0.02)
    assert (db[mask] ** 2).mean() == pytest.approx((mu[mask] ** 2).mean() + 0.49, abs=0.04)


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
