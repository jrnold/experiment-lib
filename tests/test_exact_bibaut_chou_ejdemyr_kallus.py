# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/BibautChouEjdemyrKallus/`.

Bibaut, Chou, Ejdemyr & Kallus (arXiv:2402.17637v2), covariance of treatment effects across many
weak experiments. Every check is exact rational arithmetic (`fractions.Fraction`).

Design (Section 2.1): K experiments, n = 2m units each, m per arm, units independent given the
assignment. Unit (t, a, j) draws its pair (X, Y) = (metric g, metric h) from a small discrete
joint distribution that depends on its cell (t, a). Expectations enumerate every outcome.

Lean names: `tauHat`, `sigmaHat` (naive, Section 4.1), `tcHat` (Section 4.4), `lam2Hat` and
`jkHat` (Section 4.2, Proposition 2), `cfHat` with `wfold` (split-sample), `theta1`, `covK`,
`inside_counterexample`, `uncentred_lead_counterexample`, `altModel_jk`,
`jk_theta1_inconsistent`, `lam2HatC`, `jkHatC`, `isTheta2_nearSingular`,
`centred_lead_negative_weight`.
"""

from __future__ import annotations

import random
from fractions import Fraction as F
from itertools import product

import pytest

# ---------------------------------------------------------------------------- model


def cell_dist(t: int, a: int) -> list[tuple[F, tuple[F, F]]]:
    """A two-point joint law of (X, Y) for cell (t, a), with uncentred means and correlation."""
    base = [F(1), F(3), F(-2), F(5)]
    shift = F(t + 1, 2) + F(a, 3) * (t + 2)
    return [
        (F(1, 3), (base[0] + shift, base[1] - shift)),
        (F(2, 3), (base[2] + 2 * shift + t, base[3] + a)),
    ]


def moments(t: int, a: int) -> tuple[F, F, F]:
    """(E X, E Y, Cov(X, Y)) of cell (t, a)."""
    d = cell_dist(t, a)
    mx = sum(p * x for p, (x, _) in d)
    my = sum(p * y for p, (_, y) in d)
    cxy = sum(p * x * y for p, (x, y) in d) - mx * my
    return mx, my, cxy


def units(K: int, m: int) -> list[tuple[int, int, int]]:
    return [(t, a, j) for t in range(K) for a in (1, 0) for j in range(m)]


def expect(K: int, m: int, stat) -> F:
    """E[stat] by enumerating every outcome of every unit."""
    us = units(K, m)
    laws = [cell_dist(t, a) for (t, a, _) in us]
    total = F(0)
    for choice in product(*[range(len(law)) for law in laws]):
        p = F(1)
        data = {}
        for u, law, c in zip(us, laws, choice):
            p *= law[c][0]
            data[u] = law[c][1]
        total += p * stat(data)
    return total


def tau_hat(data, t: int, m: int, k: int) -> F:
    """Difference in arm means of coordinate k (0 = X, 1 = Y) in experiment t."""
    s1 = sum(data[(t, 1, j)][k] for j in range(m))
    s0 = sum(data[(t, 0, j)][k] for j in range(m))
    return (s1 - s0) / m


def tau_true(t: int) -> tuple[F, F]:
    m1, m0 = moments(t, 1), moments(t, 0)
    return m1[0] - m0[0], m1[1] - m0[1]


def cov_k(f: list[F], g: list[F]) -> F:
    K = len(f)
    return sum(a * b for a, b in zip(f, g)) / K - (sum(f) / K) * (sum(g) / K)


def lam_K(K: int) -> F:
    tx = [tau_true(t)[0] for t in range(K)]
    ty = [tau_true(t)[1] for t in range(K)]
    return cov_k(tx, ty)


def vbar(t: int, m: int) -> F:
    """(4/n) Omega-bar_t = (Omega_{t,1} + Omega_{t,0}) / m."""
    return (moments(t, 1)[2] + moments(t, 0)[2]) / m


# ---------------------------------------------------------------------------- estimators


def sigma_hat(data, K: int, m: int) -> F:
    tx = [tau_hat(data, t, m, 0) for t in range(K)]
    ty = [tau_hat(data, t, m, 1) for t in range(K)]
    return cov_k(tx, ty)


def lam2_hat(data, t: int, m: int) -> F:
    """Lambda-hat_2(t)[g, h] = n^-1 sum_i tau-hat_{-i,g}(t) D-tilde_{i,h}."""
    n = 2 * m
    idx = [(a, j) for a in (1, 0) for j in range(m)]

    def dt(i, k):
        a, j = i
        return 2 * (2 * a - 1) * data[(t, a, j)][k]

    total = F(0)
    for i in idx:
        loo = sum(dt(jx, 0) for jx in idx if jx != i) / (n - 1)
        total += loo * dt(i, 1)
    return total / n


def jk_hat(data, K: int, m: int) -> F:
    tx = [tau_hat(data, t, m, 0) for t in range(K)]
    ty = [tau_hat(data, t, m, 1) for t in range(K)]
    return sum(lam2_hat(data, t, m) for t in range(K)) / K - (sum(tx) / K) * (sum(ty) / K)


def fold_tau(data, t: int, r: int, k: int, fold: int) -> F:
    js = range(r) if fold == 0 else range(r, 2 * r)
    s1 = sum(data[(t, 1, j)][k] for j in js)
    s0 = sum(data[(t, 0, j)][k] for j in js)
    return (s1 - s0) / r


def cf_hat(data, K: int, r: int) -> F:
    m = 2 * r
    first = sum(fold_tau(data, t, r, 0, 0) * fold_tau(data, t, r, 1, 1) for t in range(K)) / K
    tx = [tau_hat(data, t, m, 0) for t in range(K)]
    ty = [tau_hat(data, t, m, 1) for t in range(K)]
    cross = sum(tx[s] * ty[t] for s in range(K) for t in range(K) if s != t)
    return (1 - F(1, K)) * first - cross / (K * K)


# ---------------------------------------------------------------------------- Section 4


@pytest.mark.parametrize("K,m", [(1, 1), (2, 1), (2, 2), (3, 1)])
def test_tau_hat_second_moment(K, m):
    """`integral_tauHat_mul`: E[tau_g(t) tau_h(s)] = tau tau + 1{s = t} (4/n) Omega-bar_t."""
    for t in range(K):
        for s in range(K):
            got = expect(K, m, lambda d: tau_hat(d, t, m, 0) * tau_hat(d, s, m, 1))
            want = tau_true(t)[0] * tau_true(s)[1] + (vbar(t, m) if s == t else 0)
            assert got == want


@pytest.mark.parametrize("K,m", [(1, 1), (2, 1), (2, 2), (3, 1)])
def test_naive_bias_has_factor_one_minus_one_over_K(K, m):
    """`integral_sigmaHat`: E Sigma-hat = Lambda + (1 - 1/K)(4/n) Omega-bar, not + (4/n) Omega-bar."""
    got = expect(K, m, lambda d: sigma_hat(d, K, m))
    noise = sum(vbar(t, m) for t in range(K)) / K
    assert got == lam_K(K) + (1 - F(1, K)) * noise
    assert got != lam_K(K) + noise  # the printed formula


def test_tc_bias_homoskedastic():
    """`integral_tcHat`: E[Sigma-hat - (4/n) Omega] = Lambda - (4/N) Omega under homoskedasticity."""
    K, m = 2, 2
    omega = F(3, 2)
    # a homoskedastic model: X = mu_x(t,a) + e1, Y = mu_y(t,a) + e2 with a fixed noise law
    noise = [(F(1, 2), (F(1), F(2))), (F(1, 2), (F(-1), F(-1)))]  # Cov = 3/2
    mus = {(t, a): (F(t + 2 * a), F(3 * t - a + 1)) for t in range(K) for a in (0, 1)}
    us = units(K, m)

    def exp(stat):
        total = F(0)
        for choice in product(range(2), repeat=len(us)):
            p = F(1)
            data = {}
            for u, c in zip(us, choice):
                p *= noise[c][0]
                mx, my = mus[(u[0], u[1])]
                data[u] = (mx + noise[c][1][0], my + noise[c][1][1])
            total += p * stat(data)
        return total

    tx = [mus[(t, 1)][0] - mus[(t, 0)][0] for t in range(K)]
    ty = [mus[(t, 1)][1] - mus[(t, 0)][1] for t in range(K)]
    lam = cov_k(tx, ty)
    n, N = 2 * m, 2 * m * K
    tc = exp(lambda d: sigma_hat(d, K, m)) - F(4, n) * omega
    assert tc == lam - F(4, N) * omega
    assert tc + (F(1, K) * F(4, n)) * omega == lam  # the repaired TC is unbiased


@pytest.mark.parametrize("K,m", [(1, 1), (2, 1), (1, 2), (2, 2)])
def test_jackknife_second_moment_bias(K, m):
    """`integral_lam2Hat`: E Lambda-hat_2(t) = tau tau - (mu_1 + mu_0)_g (mu_1 + mu_0)_h / (n - 1)."""
    n = 2 * m
    for t in range(K):
        got = expect(K, m, lambda d: lam2_hat(d, t, m))
        (x1, y1, _), (x0, y0, _) = moments(t, 1), moments(t, 0)
        tx, ty = tau_true(t)
        assert got == tx * ty - (x1 + x0) * (y1 + y0) / (n - 1)
        assert got != tx * ty  # the paper's "unbiased" claim fails here


@pytest.mark.parametrize("K,m", [(1, 1), (2, 1), (2, 2)])
def test_jk_expectation_prop2(K, m):
    """`integral_jkHat`: the exact expectation of Lambda-hat^JK."""
    n = 2 * m
    got = expect(K, m, lambda d: jk_hat(d, K, m))
    lev = sum(
        (moments(t, 1)[0] + moments(t, 0)[0]) * (moments(t, 1)[1] + moments(t, 0)[1])
        for t in range(K)
    )
    want = lam_K(K) - sum(vbar(t, m) for t in range(K)) / (K * K) - lev / (K * (n - 1))
    assert got == want


@pytest.mark.parametrize("K,m,c", [(1, 1, F(1)), (3, 2, F(2)), (5, 4, F(-3, 2))])
def test_jk_counterexample_constant(K, m, c):
    """`jk_counterexample`: constant outcomes c give Lambda = 0 but E Lambda-hat^JK = -4c^2/(n-1)."""
    data = {u: (c, c) for u in units(K, m)}
    assert jk_hat(data, K, m) == -4 * c * c / (2 * m - 1)


def alt_theta1(K: int, m: int) -> tuple[F, F, F, F]:
    """(Lambda^JK_SS, Lambda^JK_SY, Lambda_SS, Lambda_SY) in the noiseless alternating model."""
    n = 2 * m

    def s(t, a):
        return F(2) if a == 1 and t % 2 == 1 else F(1)

    def entry(f, g):
        # no unit-level noise, so sums over j != i follow from the cell values
        second = F(0)
        for t in range(K):
            df = {a: 2 * (2 * a - 1) * f(t, a) for a in (0, 1)}
            dg = {a: 2 * (2 * a - 1) * g(t, a) for a in (0, 1)}
            tot = m * (df[0] + df[1])
            second += sum(m * (tot - df[a]) / (n - 1) * dg[a] for a in (0, 1)) / n
        tf = [f(t, 1) - f(t, 0) for t in range(K)]
        tg = [g(t, 1) - g(t, 0) for t in range(K)]
        return second / K - (sum(tf) / K) * (sum(tg) / K), cov_k(tf, tg)

    ss, lss = entry(s, s)
    sy, lsy = entry(s, lambda t, a: F(1))
    return ss, sy, lss, lsy


@pytest.mark.parametrize("K", [2, 4, 50])
def test_jk_theta1_inconsistent(K):
    """`jk_theta1_inconsistent`: beta = 0, Lambda_SS = 1/4, theta_1(Lambda^JK) = -20/73, n = 100."""
    ss, sy, lss, lsy = alt_theta1(K, 50)
    assert (lss, lsy) == (F(1, 4), 0)
    assert (ss, sy) == (F(73, 396), F(-5, 99))
    assert sy / ss == F(-20, 73)


@pytest.mark.parametrize("K,m", [(2, 1), (2, 2), (4, 3)])
def test_alt_model_general_n(K, m):
    """`altModel_jk`: the closed form, against the estimator applied to unit-level data."""
    n = 2 * m
    ss, sy, _, _ = alt_theta1(K, m)
    assert ss == F(1, 4) - F(13, 2 * (n - 1)) and sy == F(-5, n - 1)
    assert sy / ss == F(-20, n - 27)
    sval = {u: F(2) if u[1] == 1 and u[0] % 2 == 1 else F(1) for u in units(K, m)}
    assert jk_hat({u: (v, v) for u, v in sval.items()}, K, m) == ss
    assert jk_hat({u: (v, F(1)) for u, v in sval.items()}, K, m) == sy


def test_lam2_counterexample():
    """`lam2_counterexample`: means 2 and 1, n = 100, give E Lambda-hat_2 = 10/11, tau^2 = 1."""
    data = {(1, a, j): (F(1 + a), F(1 + a)) for a in (0, 1) for j in range(50)}
    assert lam2_hat(data, 1, 50) == F(10, 11)


def centred(data, K: int, m: int):
    """Outcomes minus the pooled sample mean of their experiment."""
    means = {
        t: [sum(data[(t, a, j)][k] for a in (0, 1) for j in range(m)) / (2 * m) for k in (0, 1)]
        for t in range(K)
    }
    return {u: (x - means[u[0]][0], y - means[u[0]][1]) for u, (x, y) in data.items()}


@pytest.mark.parametrize("K,m", [(1, 1), (1, 2), (1, 3), (2, 2)])
def test_sample_mean_centring(K, m):
    """`integral_lam2HatC`, `integral_jkHatC`: the bias left by pooled-sample-mean centring."""
    n = 2 * m
    for t in range(K):
        got = expect(K, m, lambda d: lam2_hat(centred(d, K, m), t, m))
        tx, ty = tau_true(t)
        assert got == tx * ty + vbar(t, m) / (n - 1)
    got = expect(K, m, lambda d: jk_hat(centred(d, K, m), K, m))
    noise = sum(vbar(t, m) for t in range(K)) / K
    assert got == lam_K(K) - noise / K + noise / (n - 1)


def test_jackknife_covariance_under_bernoulli():
    """Independent Bernoulli(1/2) assignment, K = 1: E Lambda^JK - Lambda
    = -n^-1 [4 Omega-bar + (mu_1 + mu_0)(mu_1 + mu_0)'], so a bound in Omega alone still fails."""
    n, t = 3, 0
    laws = {a: cell_dist(t, a) for a in (0, 1)}
    (x1, y1, c1), (x0, y0, c0) = moments(t, 1), moments(t, 0)
    second = F(0)  # E[tau-hat_g tau-hat_h] with tau-hat = n^-1 sum D-tilde
    for arms in product((0, 1), repeat=n):
        for choice in product(range(2), repeat=n):
            p = F(1, 2**n)
            sx = sy = F(0)
            for a, c in zip(arms, choice):
                p *= laws[a][c][0]
                x, y = laws[a][c][1]
                sx += 2 * (2 * a - 1) * x
                sy += 2 * (2 * a - 1) * y
            second += p * sx * sy / n**2
    # K = 1: Lambda = 0 and E Lambda-hat_2 = tau tau', so the bias is tau tau' - second
    bias = (x1 - x0) * (y1 - y0) - second
    assert bias == -(2 * (c1 + c0) + (x1 + x0) * (y1 + y0)) / n


def test_jackknife_unbiased_under_bernoulli():
    """Under iid Bernoulli(1/2) assignment the jackknifed second moment is unbiased (remark)."""
    n, t = 3, 0
    laws = {a: cell_dist(t, a) for a in (0, 1)}
    (x1, y1, _), (x0, y0, _) = moments(t, 1), moments(t, 0)
    total = F(0)
    for arms in product((0, 1), repeat=n):
        for choice in product(range(2), repeat=n):
            p = F(1, 2**n)
            dts = []
            for a, c in zip(arms, choice):
                p *= laws[a][c][0]
                x, y = laws[a][c][1]
                dts.append((2 * (2 * a - 1) * x, 2 * (2 * a - 1) * y))
            val = F(0)
            for i in range(n):
                loo = sum(dts[j][0] for j in range(n) if j != i) / (n - 1)
                val += loo * dts[i][1]
            total += p * val / n
    assert total == (x1 - x0) * (y1 - y0)


@pytest.mark.parametrize("K,r", [(1, 1), (2, 1), (3, 1)])
def test_split_sample_unbiased(K, r):
    """`integral_cfHat_cell`: the split-sample covariance is exactly unbiased for Lambda_K."""
    got = expect(K, 2 * r, lambda d: cf_hat(d, K, r))
    assert got == lam_K(K)


# ---------------------------------------------------------------------------- k-class identity


def _mat_ops(D, T, A, n):
    """Return (N Sigma-hat, W_T, W_TA) for one coordinate pair, as 2x2 lists."""
    N = len(D)
    Dt = [[2 * (2 * a - 1) * v for v in row] for row, a in zip(D, A)]
    mean = [sum(r[k] for r in Dt) / N for k in range(2)]
    D0 = [[r[k] - mean[k] for k in range(2)] for r in Dt]

    def proj_mean(rows, groups):
        out = []
        for i, g in enumerate(groups):
            members = [j for j in range(N) if groups[j] == g]
            out.append([sum(rows[j][k] for j in members) / len(members) for k in range(2)])
        return out

    PT = proj_mean(D0, T)
    MT = [[D0[i][k] - PT[i][k] for k in range(2)] for i in range(N)]
    TA = [(t, a) for t, a in zip(T, A)]
    PTA = proj_mean(D0, TA)
    MTA = [[D0[i][k] - PTA[i][k] for k in range(2)] for i in range(N)]

    def gram(L, R):
        return [[sum(L[i][p] * R[i][q] for i in range(N)) for q in range(2)] for p in range(2)]

    return gram(D0, PT), gram(D0, MT), gram(D0, MTA)


def _theta1(S):
    """theta_1 with Y in coordinate 0 and the one secondary metric in coordinate 1."""
    return S[1][0] / S[1][1]


def test_k_class_identity_needs_d_tilde_covariance():
    """Section 4.4: the k-class form matches TC only if Omega-hat is the within-experiment
    covariance of D-tilde; with the within-cell covariance of D it differs, and adding a
    constant to every outcome changes the k-class estimate but not the TC estimate."""
    rng = random.Random(7)
    K, m = 3, 2
    n, N = 2 * m, 2 * m * K
    T = [t for t in range(K) for _ in range(2 * m)]
    A = [a for t in range(K) for a in (1, 0) for _ in range(m)]
    D = [[F(rng.randint(-9, 9), 4), F(rng.randint(-9, 9), 4)] for _ in range(N)]

    def estimates(D):
        G_P, G_MT, G_MTA = _mat_ops(D, T, A, n)
        # k-class with k = 1 + 4/n: D0'(I - k M_T)D0 = D0' P_T D0 - (4/n) D0' M_T D0
        kclass = [[G_P[p][q] - F(4, n) * G_MT[p][q] for q in range(2)] for p in range(2)]
        # TC with Omega-hat = within-cell covariance of D (divisor N): D0' M_TA D0 = 4 N Omega-hat
        tc = [[G_P[p][q] / N - F(4, n) * G_MTA[p][q] / (4 * N) for q in range(2)] for p in range(2)]
        # corrected projection form
        fixed = [[G_P[p][q] - G_MTA[p][q] / n for q in range(2)] for p in range(2)]
        return _theta1(kclass), _theta1(tc), _theta1(fixed)

    k1, tc1, fx1 = estimates(D)
    assert tc1 == fx1  # N Lambda-hat^TC = D0'(P_T - M_TA / n) D0
    assert k1 != tc1  # the printed k-class identity fails for the natural Omega-hat
    shifted = [[v + 5 for v in row] for row in D]
    k2, tc2, _ = estimates(shifted)
    assert tc2 == tc1  # TC is invariant to the outcome level
    assert k2 != k1  # the k-class form is not


# ---------------------------------------------------------------------------- Section 3


def test_inside_counterexample():
    """`inside_counterexample`: pi_Y' Pi_S = 0 but theta_1 = beta - 1."""
    beta = F(7, 3)
    ts = [F(1), F(2), F(3)]
    py = [F(2), F(-1), F(0)]
    assert sum(a * b for a, b in zip(ts, py)) == 0
    ty = [s * beta + p for s, p in zip(ts, py)]
    assert cov_k(ts, py) == F(-2, 3)
    assert cov_k(ts, ty) / cov_k(ts, ts) == beta - 1


def test_no_direct_effects_ols_and_tls():
    """`theta1_eq_of_linear`, `lam_kernel_witness` with two secondary metrics."""
    beta = [F(2), F(-1, 2)]
    ts = [[F(1), F(0)], [F(0), F(2)], [F(3), F(1)], [F(-1), F(4)]]
    ty = [s[0] * beta[0] + s[1] * beta[1] for s in ts]
    col = lambda i: [s[i] for s in ts]  # noqa: E731
    lss = [[cov_k(col(i), col(j)) for j in range(2)] for i in range(2)]
    lsy = [cov_k(col(i), ty) for i in range(2)]
    det = lss[0][0] * lss[1][1] - lss[0][1] * lss[1][0]
    th = [
        (lss[1][1] * lsy[0] - lss[0][1] * lsy[1]) / det,
        (-lss[1][0] * lsy[0] + lss[0][0] * lsy[1]) / det,
    ]
    assert th == beta
    lyy = cov_k(ty, ty)
    gamma = [F(1), -beta[0], -beta[1]]
    row0 = lyy * gamma[0] + lsy[0] * gamma[1] + lsy[1] * gamma[2]
    rows = [lsy[i] * gamma[0] + lss[i][0] * gamma[1] + lss[i][1] * gamma[2] for i in range(2)]
    assert row0 == 0 and rows == [0, 0]


def test_printed_inside_and_mediated_effect():
    """`mediated_counterexample`: under the printed INSIDE condition tau_S theta_1 = beta - 1 but
    the natural indirect effect is beta (new experiment with first-stage effect 1)."""
    beta, ts, py = F(7, 3), [F(1), F(2), F(3)], [F(2), F(-1), F(0)]
    # repeating the three experiments leaves the divisor-K covariances, and so theta_1, unchanged
    for reps in (1, 4):
        s, p = ts * reps, py * reps
        y = [a * beta + b for a, b in zip(s, p)]
        assert sum(a * b for a, b in zip(s, p)) == 0
        assert cov_k(s, y) / cov_k(s, s) == beta - 1


@pytest.mark.parametrize("a,uy", [(0, F(-2)), (1, F(3))])
def test_structural_model_identities(a, uy):
    """`tauS_eq`, `tauY_eq`, `natural_indirect_effect` on a two-point confounder."""
    muS, piS, muY, piY, beta, gam = F(1), F(3), F(2), F(5), F(-1, 2), F(4)
    us = [(F(1, 4), F(3)), (F(3, 4), F(-1))]

    def s(arm, u):
        return muS + piS * arm + gam * u

    def y(arm, sval, u):
        return muY + piY * arm + sval * beta + uy * u

    tau_s = sum(p * (s(1, u) - s(0, u)) for p, u in us)
    tau_y = sum(p * (y(1, s(1, u), u) - y(0, s(0, u), u)) for p, u in us)
    nie = sum(p * (y(a, s(1, u), u) - y(a, s(0, u), u)) for p, u in us)
    assert tau_s == piS and tau_y == piS * beta + piY and nie == piS * beta


def _theta2_2x2(lam, eigs, nonneg):
    """-gamma_S / gamma_Y at the smallest eigenvalue (>= 0 if `nonneg`), Psi = I."""
    (a, b), (_, d) = lam
    for k in eigs:
        assert (a - k) * (d - k) - b * b == 0
    k = min(k for k in eigs if k >= 0 or not nonneg)
    return (a - k) / b  # row 1: (a - k) gamma_Y + b gamma_S = 0


@pytest.mark.parametrize("u", [F(10, 9), F(1001, 1000), F(1), F(9, 10), F(999, 1000)])
def test_theta2_smallest_nonneg_kappa_jumps(u):
    """`isTheta2_nearSingular`: 1/u for u <= 1 and -u for u > 1. Without the sign restriction the
    value is 1/u throughout, which is continuous at u = 1."""
    lam = ((1 - (u - 1 / u), F(1)), (F(1), F(1)))
    eigs = (1 - u, 1 + 1 / u)
    assert _theta2_2x2(lam, eigs, nonneg=True) == (1 / u if u <= 1 else -u)
    assert _theta2_2x2(lam, eigs, nonneg=False) == 1 / u


@pytest.mark.parametrize("eps", [F(1), F(1, 100), F(-1, 7)])
def test_centred_lead_negative_weight(eps):
    """`centred_lead_negative_weight`: gradients 1 and 0, centred leading term -1."""
    mu, pi = [F(1), F(0)], [eps, 2 * eps]
    ty = [(m + p) ** 2 / 2 - m**2 / 2 for m, p in zip(mu, pi)]
    assert cov_k(pi, [p * m for p, m in zip(pi, mu)]) / cov_k(pi, pi) == -1
    assert cov_k(pi, ty) / cov_k(pi, pi) == -1 + 3 * eps / 2


@pytest.mark.parametrize("eps", [F(1), F(1, 10), F(1, 1000), F(-4, 5)])
def test_prop1_counterexample(eps):
    """`uncentred_lead_counterexample`: theta_1 = 2 + 3 eps/2, the paper's leading term is 4/5."""
    h = lambda s: s * s / 2  # noqa: E731
    mu = [F(0), F(1)]
    pi = [eps, 2 * eps]
    ty = [h(mu[t] + pi[t]) - h(mu[t]) for t in range(2)]
    theta1 = cov_k(pi, ty) / cov_k(pi, pi)
    lead = sum(p * p * g for p, g in zip(pi, mu)) / sum(p * p for p in pi)
    assert theta1 == 2 + 3 * eps / 2
    assert lead == F(4, 5)
    # the gap tends to 6/5 as eps -> 0, but is 0 at eps = -4/5
    assert theta1 - lead == F(6, 5) + 3 * eps / 2
    # the centred leading term is within M |eps| / c, here c = Var(pi)/eps^2 = 1/4
    lead_c = cov_k(pi, [p * g for p, g in zip(pi, mu)]) / cov_k(pi, pi)
    assert abs(theta1 - lead_c) <= 1 * abs(eps) / F(1, 4)


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
