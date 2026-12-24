# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "mpmath"]
# ///
"""Exact and high-precision mirror of `ExperimentLib/Papers/LindonHamTingley/`.

Lindon, Ham, Tingley & Bojinov, "Anytime-Valid Inference in Linear Models and
Regression-Adjusted Causal Inference" (arXiv:2210.08589v5). Rational identities use exact
`Fraction` arithmetic; identities with square roots, powers, logs, or integrals use mpmath at
50 digits.

Lean names: `bf_closedForm`, `bayesFactor_eq_tDens_ratio`, `margAlt_div_margNull_eq_bayesFactor`
(Theorem 4.1), `bayesFactor_le_inv_iff` (Corollary 4.3), `printedQuad_counterexample`,
`sq_mul_correctedGram_eq_classicalQuad`, `printed_counterexample`, `bayesFactor_lt_bfSup`
(Corollary 4.4), `shift_eq_iff`, `printed_shift_counterexample`, `corrected_shift` (the point null
after Corollary 4.4), `gPriorBF_eq_bayesFactor`, `gPrior_cs_iff`, `log_bayesFactor_sub_gPriorBF_zero`
(Theorem 4.6, eq. (18)), `gram_inv_zero_zero_eq_inv_norm_sq` (Proposition 4.7),
`gaussMixE_eq_normalMixLR` (Lemma 5.1), `radius_gap_endpoint_pos`, `gaussRadius_lt_tRadius`
(Theorem 5.5), `popEx_lsResStar_sq_le`, `lsResStar_orthogonal` (Lemmas 6.1 and 6.2),
`lrStat_eq_one_add_fStat_pow`, `printed_lrStat_counterexample` (Theorem A.1), `fConfSet_coverage`
(Corollary A.2), `norm_sub_sub_smul_sq_eq` (Lemma B.1), `rpow_sub_rpow_one_sub_le` (Lemma C.3).
"""

from __future__ import annotations

import random
from fractions import Fraction as F

import mpmath as mp
import pytest

mp.mp.dps = 50


# ---------------------------------------------------------------- exact linear algebra


def transpose(A):
    return [list(r) for r in zip(*A)]


def matmul(A, B):
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*B)] for row in A]


def inv(A):
    n = len(A)
    M = [list(map(F, r)) + [F(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        piv = M[c][c]
        M[c] = [x / piv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]


def col(v):
    return [[x] for x in v]


def resid(A, y):
    """Residual of the columns of `y` (n x k) on the column space of `A` (n x p)."""
    At = transpose(A)
    P = matmul(A, matmul(inv(matmul(At, A)), At))
    n = len(A)
    IminusP = [[F(int(i == j)) - P[i][j] for j in range(n)] for i in range(n)]
    return matmul(IminusP, y)


def rand_matrix(rng, n, k, lo=-5, hi=5):
    return [[F(rng.randint(lo, hi)) for _ in range(k)] for _ in range(n)]


def sqnorm(v):
    return sum(x * x for x in v)


# ---------------------------------------------------------------- Theorem 4.1


def bayes_factor(phi, m, nu, xi):
    phi, m, nu, xi = map(mp.mpf, (phi, m, nu, xi))
    e = -(nu + 1) / 2
    a1 = 1 + xi**2 * (m - m * m / (phi + m)) / nu
    a0 = 1 + xi**2 * m / nu
    return mp.sqrt(phi / (phi + m)) * a1**e / a0**e


@pytest.mark.parametrize(
    ("phi", "m", "nu", "dh", "rss"),
    [(1, 4, 5, "0.7", 3), ("0.3", 10, 2, -1, "0.5"), (5, "0.8", 7, "2.5", 9)],
)
def test_thm_4_1_closed_form_matches_integrals(phi, m, nu, dh, rss):
    with mp.workdps(20):
        _check_closed_form(phi, m, nu, dh, rss)


def _check_closed_form(phi, m, nu, dh, rss):
    phi, m, nu, dh, rss = map(mp.mpf, (phi, m, nu, dh, rss))
    a = (nu + 1) / 2

    def prior(t, d):
        return mp.sqrt(phi / (2 * mp.pi * t)) * mp.exp(-phi * d**2 / (2 * t))

    def inner(t):
        def f(d):
            return mp.exp(-(m * (dh - d) ** 2 + rss) / (2 * t)) * prior(t, d)

        return t ** (-a) * mp.quad(f, [-mp.inf, dh, mp.inf]) / t

    num = mp.quad(inner, [0, 1, mp.inf])
    den = mp.quad(lambda t: t ** (-a) * mp.exp(-(m * dh**2 + rss) / (2 * t)) / t, [0, 1, mp.inf])
    xi = dh / mp.sqrt(rss / nu)
    assert num / den == pytest.approx(bayes_factor(phi, m, nu, xi), rel=1e-10)


def test_thm_4_1_sigma_integral_is_gamma():
    for a in [mp.mpf("0.5"), mp.mpf(3), mp.mpf("4.5")]:
        j = mp.quad(lambda t, a=a: t ** (-a) * mp.exp(-1 / (2 * t)) / t, [0, 1, mp.inf])
        assert j == pytest.approx(2**a * mp.gamma(a), rel=1e-20)


def t_dens(nu, v, x):
    nu, v, x = map(mp.mpf, (nu, v, x))
    c = mp.gamma((nu + 1) / 2) / (mp.gamma(nu / 2) * mp.sqrt(nu * mp.pi * v))
    return c * (1 + x**2 / (nu * v)) ** (-(nu + 1) / 2)


def test_thm_4_1_eq_10_t_density_ratio():
    for phi, m, nu, xi in [(1, 4, 5, "0.7"), ("0.3", 10, 2, -3), (5, "0.8", 7, "2.5")]:
        phi, m = mp.mpf(phi), mp.mpf(m)
        ratio = t_dens(nu, 1 / phi + 1 / m, xi) / t_dens(nu, 1 / m, xi)
        assert ratio == pytest.approx(bayes_factor(phi, m, nu, xi), rel=1e-40)


def test_lemma_B_1_decomposition_exact():
    rng = random.Random(1)
    n, p = 7, 2
    X = rand_matrix(rng, n, p)
    Z = rand_matrix(rng, n, 1)
    Y = rand_matrix(rng, n, 1)
    ry = [r[0] for r in resid(X, Y)]
    rz = [r[0] for r in resid(X, Z)]
    m = sqnorm(rz)
    dh = sum(a * b for a, b in zip(ry, rz)) / m
    W = [xr + zr for xr, zr in zip(X, Z)]
    rss = sqnorm([r[0] for r in resid(W, Y)])
    assert rss == sqnorm([a - dh * b for a, b in zip(ry, rz)])
    for beta, delta in [((F(1), F(-2)), F(3, 2)), ((F(0), F(5)), F(-1))]:
        lhs = sqnorm(
            [Y[i][0] - sum(X[i][j] * beta[j] for j in range(p)) - delta * Z[i][0] for i in range(n)]
        )
        proj = [Y[i][0] - ry[i] - delta * (Z[i][0] - rz[i]) for i in range(n)]
        fit = [sum(X[i][j] * beta[j] for j in range(p)) for i in range(n)]
        rhs = sqnorm([a - b for a, b in zip(proj, fit)]) + m * (dh - delta) ** 2 + rss
        assert lhs == rhs


# ---------------------------------------------------------------- Corollary 4.3, Theorem 4.6, eq. (18)


def cs_level(alpha, phi, m, nu):
    alpha, phi, m, nu = map(mp.mpf, (alpha, phi, m, nu))
    return (alpha**2 * phi / (phi + m)) ** (1 / (nu + 1))


def test_cor_4_3_closed_form():
    phi, m, nu, alpha, s, dh = 2, 9, 6, mp.mpf("0.05"), mp.mpf("1.3"), mp.mpf("0.4")
    c = cs_level(alpha, phi, m, nu)
    A = (c - 1) * m + m * m / (phi + m)
    for k in range(-60, 61):
        d = dh + mp.mpf(k) / 10
        lhs = bayes_factor(phi, m, nu, (dh - d) / s) <= 1 / alpha
        rhs = (d - dh) ** 2 * A <= nu * s**2 * (1 - c)
        assert lhs == rhs


def g_prior_bf(g, n, nu, f):
    g, n, nu, f = map(mp.mpf, (g, n, nu, f))
    u = g / (g + n)
    return u ** mp.mpf("0.5") * ((1 + u * f / nu) / (1 + f / nu)) ** (-(nu + 1) / 2)


def test_eq_17_is_bayes_factor_with_g_prior():
    for g, n, m, nu, xi in [(1, 50, 12, 47, "0.3"), (100, 20, 5, 17, -2), ("0.5", 9, 3, 6, 1)]:
        g, n, m = mp.mpf(g), mp.mpf(n), mp.mpf(m)
        lhs = g_prior_bf(g, n, nu, mp.mpf(xi) ** 2 * m)
        assert lhs == pytest.approx(bayes_factor(g / n * m, m, nu, xi), rel=1e-40)


def radius(g, n, alpha, nu, r=1):
    g, n, alpha, nu = map(mp.mpf, (g, n, alpha, nu))
    c = (alpha ** (mp.mpf(2) / r) * g / (n + g)) ** (mp.mpf(r) / (nu + r))
    den = max(mp.mpf(0), c - g / (n + g))
    return mp.inf if den == 0 else nu / r * (1 - c) / den


def test_eq_18_radius():
    g, n, nu, alpha = 10, 40, 38, mp.mpf("0.05")
    R = radius(g, n, alpha, nu)
    for f in [R * mp.mpf("0.999"), R * mp.mpf("1.001")]:
        assert (g_prior_bf(g, n, nu, f) <= 1 / alpha) == (f <= R)


def test_section_5_1_delayed_start():
    def first_n(g):
        n = 2
        while radius(g, n, mp.mpf("0.05"), n - 1) == mp.inf:
            n += 1
        return n

    assert first_n(10**4) == 247
    assert first_n(10**2) == 27


def test_thm_4_6_remainder_is_second_order():
    """The approximation error minus the printed leading terms is about (R/omega)^2/4, not O(R/n)."""
    g, omega, xi = mp.mpf(5), mp.mpf("0.25"), mp.mpf("0.3")
    for n in [10**5, 10**7]:
        nu = n - 3
        for R in [mp.mpf("1e-2"), mp.mpf("1e-3")]:
            m = n * (omega - R)
            diff = mp.log(bayes_factor(g * omega, m, nu, xi)) - mp.log(g_prior_bf(g, n, nu, xi**2 * m))
            lead = R / (2 * omega) - g / 2 * xi**2 * R
            resid_ = diff - lead
            assert resid_ / (R / omega) ** 2 == pytest.approx(mp.mpf(1) / 4, rel=0.25)
            assert resid_ > 100 * R / n


def test_thm_4_6_xi_zero_exact():
    g, n, omega, R, nu = mp.mpf(3), mp.mpf(40), mp.mpf(2), mp.mpf("0.5"), 30
    x = n * R / ((g + n) * omega)
    diff = mp.log(bayes_factor(g * omega, n * (omega - R), nu, 0)) - mp.log(g_prior_bf(g, n, nu, 0))
    assert diff == pytest.approx(-mp.log(1 - x) / 2, rel=1e-40)
    assert diff >= x / 2 + x**2 / 4


# ---------------------------------------------------------------- Theorem 5.5 and Lemma C.3


def test_thm_5_5_radius_dominates_gaussian_radius():
    worst = mp.inf
    for r in [1, 2, 5]:
        for k in [r, r + 3]:
            for alpha in ["0.001", "0.05", "0.5", "0.95"]:
                for g in ["0.01", 1, 100, 10**4]:
                    for n in list(range(k + 1, k + 40)) + [10**3, 10**6]:
                        R = radius(g, n, alpha, n - k, r)
                        if R == mp.inf:
                            continue
                        g_, n_, a_ = mp.mpf(g), mp.mpf(n), mp.mpf(alpha)
                        RG = (g_ + n_) / n_ * mp.log((g_ + n_) / (a_ ** (mp.mpf(2) / r) * g_))
                        worst = min(worst, R - RG)
    assert worst > 0


def test_thm_5_5_missing_step_F1_nonnegative():
    """The step the paper asserts, F(1) >= 0 (`radius_gap_endpoint_pos`), is f(v, lam) >= 0 on (0, 1)^2; it holds on a grid."""
    vals = []
    for i in range(1, 100):
        lam = mp.mpf(i) / 100
        for j in range(1, 100):
            v = mp.mpf(j) / 100
            f = (1 - lam) * (1 - v**lam) * (1 - v) + lam * (v**lam - v) * mp.log(v)
            vals.append(f)
    assert min(vals) > 0


def test_lemma_C_3():
    for i in range(1, 50):
        lam = mp.mpf(i) / 50
        for j in range(1, 50):
            v = mp.mpf(j) / 50
            assert v**lam - v ** (1 - lam) <= (1 - lam) * (1 - v)
            # the Lean proof: Bernoulli v^lam <= 1 + lam (v - 1), and v <= v^(1 - lam)
            assert v**lam <= 1 + lam * (v - 1)
            assert v <= v ** (1 - lam)


def test_lemma_C_3_printed_curvature_is_swapped():
    """f(v) = v^lam - v^(1-lam) - (1-lam)(1-v) is concave for lam < 1/2 (the printed proof says
    convex) and convex for lam > 1/2 (the printed proof says concave)."""

    def f2(v, lam):
        return lam * (1 - lam) * (v ** (-lam - 1) - v ** (lam - 2))

    for j in range(1, 50):
        v = mp.mpf(j) / 50
        assert f2(v, mp.mpf("0.2")) < 0
        assert f2(v, mp.mpf("0.8")) > 0


# ---------------------------------------------------------------- Corollary 4.4


def bil(M, e, x):
    return sum(e[i] * M[i][j] * x[j] for i in range(2) for j in range(2))


def classical_quad(M, e, d):
    Minv = inv(M)
    return sum(a * b for a, b in zip(e, d)) ** 2 / bil(Minv, e, e)


def test_cor_4_4_printed_counterexample():
    M = [[F(2), F(1)], [F(1), F(1)]]
    e, dh = (F(1), F(0)), (F(0), F(1))
    est = bil(M, e, dh) / bil(M, e, e)
    assert est**2 * bil(M, e, e) == F(1, 2)
    assert classical_quad(M, e, dh) == 0
    # mean of the printed estimator under the null E delta = 0 with delta = (0, 1)
    assert bil(M, e, (F(0), F(1))) / bil(M, e, e) == F(1, 2)


def test_cor_4_4_corrected_identity():
    rng = random.Random(3)
    for _ in range(50):
        A = rand_matrix(rng, 4, 2)
        M = matmul(transpose(A), A)
        if M[0][0] * M[1][1] - M[0][1] ** 2 == 0:
            continue
        e = (F(rng.randint(-4, 4)), F(rng.randint(-4, 4)))
        if e == (0, 0):
            continue
        nvec = (-e[1], e[0])
        gram = bil(M, e, e) - bil(M, e, nvec) ** 2 / bil(M, nvec, nvec)
        d = (F(rng.randint(-5, 5)), F(rng.randint(-5, 5)))
        v = (e[0] * d[0] + e[1] * d[1]) / (e[0] ** 2 + e[1] ** 2)
        assert v**2 * gram == classical_quad(M, e, d)


def test_cor_4_4_corrected_gram_is_fwl_residual():
    rng = random.Random(4)
    n = 6
    X = rand_matrix(rng, n, 1)
    Z = rand_matrix(rng, n, 2)
    e = (F(2), F(-1))
    ze = [[Z[i][0] * e[0] + Z[i][1] * e[1]] for i in range(n)]
    zn = [[-Z[i][0] * e[1] + Z[i][1] * e[0]] for i in range(n)]
    Xdag = [X[i] + zn[i] for i in range(n)]
    w = [r[0] for r in resid(Xdag, ze)]
    rz = resid(X, Z)
    M = matmul(transpose(rz), rz)
    nvec = (-e[1], e[0])
    gram = bil(M, e, e) - bil(M, e, nvec) ** 2 / bil(M, nvec, nvec)
    assert sqnorm(w) == gram
    # the printed claim (I - P_{X^dagger}) Z E' = (I - P_X) Z E' fails here
    assert w != [r[0] for r in resid(X, ze)]


def test_cor_4_4_printed_test_over_rejects():
    """Monte Carlo at one n: under the null E delta = 0 with a large nuisance coefficient the
    printed statistic exceeds 1/alpha far more often than alpha (Ville would forbid this)."""
    rng = random.Random(5)
    n, alpha, phi, reps, rejections = 40, 0.05, 1.0, 200, 0
    for _ in range(reps):
        z1 = [rng.gauss(0, 1) for _ in range(n)]
        z2 = [0.8 * a + 0.6 * rng.gauss(0, 1) for a in z1]
        y = [1.0 + 3.0 * b + rng.gauss(0, 1) for b in z2]  # delta = (0, 3): E delta = 0
        r1 = [a - sum(z1) / n for a in z1]
        r2 = [b - sum(z2) / n for b in z2]
        ry = [c - sum(y) / n for c in y]
        g11 = sum(a * a for a in r1)
        g12 = sum(a * b for a, b in zip(r1, r2))
        g22 = sum(b * b for b in r2)
        c1 = sum(a * c for a, c in zip(r1, ry))
        c2 = sum(b * c for b, c in zip(r2, ry))
        det = g11 * g22 - g12 * g12
        d1 = (g22 * c1 - g12 * c2) / det
        d2 = (g11 * c2 - g12 * c1) / det
        rss = sum((c - d1 * a - d2 * b) ** 2 for a, b, c in zip(r1, r2, ry))
        nu = n - 1 - 2
        s = (rss / nu) ** 0.5
        printed_est = c1 / g11  # (E M E')^{-1} E Z~' Y with E = (1, 0)
        if float(bayes_factor(phi, g11, nu, printed_est / s)) >= 1 / alpha:
            rejections += 1
    assert rejections / reps > 0.5


# ---------------------------------------------------------------- Proposition 4.7


def test_prop_4_7_general_blocks():
    rng = random.Random(6)
    n = 8
    X = rand_matrix(rng, n, 2)
    Z = rand_matrix(rng, n, 3)
    Zt = resid(X, Z)
    G = inv(matmul(transpose(Zt), Zt))
    Z1 = [[r[0], r[1]] for r in Z]
    Z2 = [[r[2]] for r in Z]
    Xstar = [X[i] + Z2[i] for i in range(n)]
    Z1s = resid(Xstar, Z1)
    H = inv(matmul(transpose(Z1s), Z1s))
    assert [[G[i][j] for j in range(2)] for i in range(2)] == H


# ---------------------------------------------------------------- Lemma 5.1


def test_lemma_5_1_is_normal_mixture():
    g, s2, mu = mp.mpf(4), mp.mpf("2.5"), mp.mpf("0.3")
    for n in [1, 5, 40]:
        for s in [mp.mpf("-1"), mp.mpf("0.9")]:
            q = n * (s - mu) ** 2 / s2
            lhs = (g / (g + n)) ** mp.mpf("0.5") * mp.exp(mp.mpf(1) / 2 * n / (g + n) * q)
            tau2 = s2 / g
            rhs = mp.sqrt(s2 / (s2 + n * tau2)) * mp.exp(
                n**2 * tau2 * (s - mu) ** 2 / (2 * s2 * (s2 + n * tau2))
            )
            assert lhs == pytest.approx(rhs, rel=1e-40)


# ---------------------------------------------------------------- Lemma 6.1


def test_lemma_6_1_population_least_squares():
    """Finite population, T independent of (m, y0, y1): the normal equations hold at the
    printed coefficients."""
    rho = F(1, 3)
    units = [(F(-1), F(2), F(5)), (F(0), F(-1), F(1)), (F(2), F(4), F(3)), (F(3), F(0), F(7))]
    wts = [F(1, 4)] * 4
    mu = sum(w * u[0] for w, u in zip(wts, units))
    om = sum(w * (u[0] - mu) ** 2 for w, u in zip(wts, units))
    Ey0 = sum(w * u[1] for w, u in zip(wts, units))
    Ey1 = sum(w * u[2] for w, u in zip(wts, units))
    C0 = sum(w * (u[0] - mu) * u[1] for w, u in zip(wts, units))
    C1 = sum(w * (u[0] - mu) * u[2] for w, u in zip(wts, units))
    alpha = rho * Ey1 + (1 - rho) * Ey0
    zeta, tau, eta = C0 / om, Ey1 - Ey0, (C1 - C0) / om
    for k in range(4):  # E[w_k (y - w' gamma)] = 0
        tot = F(0)
        for wu, (mi, y0, y1) in zip(wts, units):
            for t, pt in [(1, rho), (0, 1 - rho)]:
                y = y1 if t else y0
                w = [F(1), mi - mu, t - rho, t * (mi - mu)]
                fit = alpha * w[0] + zeta * w[1] + tau * w[2] + eta * w[3]
                tot += wu * pt * w[k] * (y - fit)
        assert tot == 0


# ---------------------------------------------------------------- Theorem A.1


def test_thm_A_1_counterexample():
    n, d, nu = 4, 1, 2
    s0, s1, diff = F(2), F(1), F(1)  # Y = e1 + e2, X = e0, Z = e1
    f = (diff / d) / (s1 / nu)
    lam = (s0 / s1) ** (n // 2)
    assert lam == 4
    assert 1 + F(d, nu) * f == 2


def test_thm_A_1_corrected_exact():
    rng = random.Random(7)
    n, p, d = 9, 2, 2
    X = rand_matrix(rng, n, p)
    Z = rand_matrix(rng, n, d)
    Y = rand_matrix(rng, n, 1)
    W = [X[i] + Z[i] for i in range(n)]
    s0 = sqnorm([r[0] for r in resid(X, Y)])
    s1 = sqnorm([r[0] for r in resid(W, Y)])
    r0 = [r[0] for r in resid(X, Y)]
    r1 = [r[0] for r in resid(W, Y)]
    nu = n - p - d
    f = (sqnorm([a - b for a, b in zip(r0, r1)]) / d) / (s1 / nu)
    assert s0 / s1 == 1 + F(d, nu) * f


# ---------------------------------------------------------------- findings of the 2026-12-24 review


def test_contrast_point_null_counterexample_and_repair():
    """`Y - Z E' e0` keeps a true null only if `E E' e0 = e0`; `Y - Z E'(EE')^-1 e0` always does."""
    # E = 2, e0 = 1, true delta = 1/2
    assert 2 * (F(1, 2) - 2 * 1) == -3
    assert 2 * (F(1, 2) - 2 * F(1, 4) * 1) == 0
    rng = random.Random(11)
    for _ in range(20):
        E = rand_matrix(rng, 2, 3)
        EEt = matmul(E, transpose(E))
        if EEt[0][0] * EEt[1][1] - EEt[0][1] ** 2 == 0:
            continue
        delta = rand_matrix(rng, 3, 1)
        e0 = matmul(E, delta)  # the null E delta = e0 is true
        fixed = matmul(transpose(E), matmul(inv(EEt), e0))
        left = matmul(E, [[d[0] - f[0]] for d, f in zip(delta, fixed)])
        assert left == [[0], [0]]
        printed = matmul(transpose(E), e0)
        left = matmul(E, [[d[0] - f[0]] for d, f in zip(delta, printed)])
        assert (left == [[0], [0]]) == (matmul(EEt, e0) == e0)


def _regression():
    rng = random.Random(3)
    n = 12
    W = [[F(1), F(i % 2), F(rng.randint(-4, 4))] for i in range(n)]
    y = [[F(rng.randint(-9, 9))] for _ in range(n)]
    G = matmul(transpose(W), W)
    gam = matmul(inv(G), matmul(transpose(W), y))
    e = [y[i][0] - sum(W[i][j] * gam[j][0] for j in range(3)) for i in range(n)]
    return n, W, G, gam, e, n - 3


def _q_over_r(n, G, gam, Sigma, j=1):
    """Q_n of Theorem 5.4 (with `gamma = 0`) for the single coefficient `j`."""
    Oinv = [[n * x for x in row] for row in inv(G)]
    V = matmul(matmul(Oinv, Sigma), Oinv)
    return n * gam[j][0] ** 2 / V[j][j]


def test_section_5_homoskedastic_plug_in_has_a_spurious_n():
    n, _, G, gam, e, nu = _regression()
    s2 = sum(x * x for x in e) / nu
    f = gam[1][0] ** 2 / (s2 * inv(G)[1][1])
    correct = [[s2 * x / n for x in row] for row in G]  # s^2 * Omega-hat
    printed = [[n * x for x in row] for row in correct]
    assert f != 0
    assert _q_over_r(n, G, gam, correct) == f
    assert _q_over_r(n, G, gam, printed) == f / n


def test_section_7_standard_errors():
    """se^2 = s^2 [(W'W)^-1]_jj, not s^2 ([(W'W)^-1]_jj)^2; the rse^2 that agrees with Q_n is
    n [(W'W)^-1 Sigma-hat (W'W)^-1]_jj."""
    n, W, G, gam, e, nu = _regression()
    s2, g = sum(x * x for x in e) / nu, inv(G)[1][1]
    assert (s2 * g**2) != s2 * g
    assert gam[1][0] ** 2 / (s2 * g) == _q_over_r(n, G, gam, [[s2 * x / n for x in r] for r in G])
    Sigma = [
        [sum(e[i] ** 2 * W[i][a] * W[i][b] for i in range(n)) / nu for b in range(3)]
        for a in range(3)
    ]
    rse2 = n * matmul(matmul(inv(G), Sigma), inv(G))[1][1]
    assert gam[1][0] ** 2 / rse2 == _q_over_r(n, G, gam, Sigma)
    # the printed product W' Sigma-hat W does not conform: W' is 3 x n, Sigma-hat is 3 x 3
    assert len(W) != len(Sigma)


def test_thm_5_5_key_step_is_the_sinh_inequality():
    """With v = exp(-2a), F(1) > 0 is S(a) S(l a) > S((1 - l) a), S(x) = sinh(x)/x."""

    def S(x):
        return mp.sinh(x) / x

    for i in range(1, 20):
        lam = mp.mpf(i) / 20
        for a in ["0.001", "0.1", 1, 5, 40]:
            a = mp.mpf(a)
            v = mp.exp(-2 * a)
            f1 = (1 - lam) * (1 - v**lam) * (1 - v) + lam * (v**lam - v) * mp.log(v)
            gap = S(a) * S(lam * a) - S((1 - lam) * a)
            assert gap > 0
            scaled = 4 * lam * (1 - lam) * a**2 * mp.exp(-(1 + lam) * a) * gap
            assert f1 == pytest.approx(scaled, rel=1e-25)


def test_cor_4_4_printed_process_limit():
    """The design of `printed_counterexample`: as the nuisance coefficient grows, the mean of the
    printed statistic tends to bfSup, which exceeds one and grows with n."""

    def bf_sup(phi, m, nu):
        return (mp.mpf(phi) / (phi + m)) ** (-mp.mpf(nu) / 2)

    sups = []
    for n in [4, 5]:
        X = [[F(1)] for _ in range(n)]
        z1 = [[F({0: 1, 1: -1}.get(i, 0))] for i in range(n)]
        z2 = [[F({0: 1, 2: -1}.get(i, 0))] for i in range(n)]
        r1, r2 = resid(X, z1), resid(X, z2)
        assert sum(a[0] * b[0] for a, b in zip(r1, r2)) == 1  # not orthogonal
        m, nu = sqnorm([r[0] for r in r1]), n - 3
        assert m == 2
        sup = bf_sup(1, m, nu)
        assert bayes_factor(1, m, nu, 10**20) == pytest.approx(sup, rel=1e-20)
        assert all(bayes_factor(1, m, nu, x) < sup for x in [0, 1, 10, 1000])
        sups.append(sup)
    assert 1 < sups[0] < sups[1]


def test_thm_4_5_second_moment_and_limit():
    """E[(Z + a)^4] = a^4 + 6 a^2 + 3 (the proof prints + 4), and the exact maximizer of
    E[log E_n], the root of E[X/(1+X)] = 1/(nu + 1), tends to 1/xi^2."""
    integrate = pytest.importorskip("scipy.integrate")
    optimize = pytest.importorskip("scipy.optimize")
    stats = pytest.importorskip("scipy.stats")
    moments = [1, 0, 1, 0, 3]
    for a in [F(1, 2), F(2), F(-3)]:
        binom = [1, 4, 6, 4, 1]
        assert sum(c * a ** (4 - k) * m for k, (c, m) in enumerate(zip(binom, moments))) == (
            a**4 + 6 * a**2 + 3
        )
    xi, errs = 0.4, []
    for n in [100, 1000]:
        nu, m = n - 2, float(n)
        t = stats.nct(nu, xi * m**0.5)
        lo, hi = t.ppf(1e-12), t.ppf(1 - 1e-12)

        def foc(phi, nu=nu, m=m, t=t, lo=lo, hi=hi):
            a = phi / (phi + m)
            val = integrate.quad(
                lambda x, a=a: a * x * x / (nu + a * x * x) * t.pdf(x), lo, hi, limit=200
            )[0]
            return (nu + 1) * val - 1

        errs.append(abs(optimize.brentq(foc, 1, 40) - xi**-2))
    assert errs[1] < errs[0] < 0.2
    assert errs[1] < 0.02


def test_cor_A_2_confidence_set_is_the_inverted_test():
    """delta is in the classical set exactly when f(Y - Z delta) is at most the cutoff (d = 2)."""
    rng = random.Random(8)
    n, d = 9, 2
    X = [[F(1), F(i)] for i in range(n)]
    Z = rand_matrix(rng, n, d)
    Y = rand_matrix(rng, n, 1)
    Zt = resid(X, Z)
    G = matmul(transpose(Zt), Zt)
    dh = matmul(inv(G), matmul(transpose(Zt), Y))
    W = [x + z for x, z in zip(X, Z)]
    nu = n - 4
    s2 = sqnorm([r[0] for r in resid(W, Y)]) / nu
    for _ in range(10):
        delta = rand_matrix(rng, d, 1)
        Ys = [[Y[i][0] - sum(Z[i][j] * delta[j][0] for j in range(d))] for i in range(n)]
        r0, r1 = resid(X, Ys), resid(W, Ys)
        f = (sqnorm([a[0] - b[0] for a, b in zip(r0, r1)]) / d) / (sqnorm([r[0] for r in r1]) / nu)
        diff = [[a[0] - b[0]] for a, b in zip(dh, delta)]
        assert matmul(transpose(diff), matmul(G, diff))[0][0] / (d * s2) == f


def test_section_6_sample_centering_gives_zero_standard_error():
    """y(1) = m, y(0) = 0: centering the covariate at its sample mean makes the interacted
    regression fit exactly, so tau-hat is the sample mean of m and every residual is zero."""
    m = [F(x) for x in (3, -1, 4, 1, -5, 9, 2, -6)]
    T = [1, 0, 1, 1, 0, 1, 0, 0]
    n, mbar = len(m), sum(m) / len(m)
    W = [[F(1), a - mbar, F(t) - F(1, 2), t * (a - mbar)] for a, t in zip(m, T)]
    y = [[t * a] for a, t in zip(m, T)]
    gam = matmul(inv(matmul(transpose(W), W)), matmul(transpose(W), y))
    assert gam[2][0] == mbar
    assert resid(W, y) == [[0]] * n
