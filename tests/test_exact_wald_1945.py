# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "scipy", "numpy", "mpmath"]
# ///
"""Numerical mirror of `ExperimentLib/Papers/Wald1945/`.

Wald, "Sequential tests of statistical hypotheses" (Ann. Math. Statist. 16(2), 1945). The exact
results are checked on Bernoulli SPRTs, whose error probabilities, OC and expected sample size
are computed exactly by dynamic programming over (n, number of successes) with mpmath at 50
digits; the tail mass left after the horizon is below 1e-30. The normal-theory results and
Tables 1-3 are recomputed with scipy from Wald's formulas and compared with the printed values.
"""

import math

import mpmath as mp
import numpy as np
import pytest
from scipy import optimize, stats

mp.mp.dps = 50


# ---------------------------------------------------------------------------------------------
# exact Bernoulli SPRT by dynamic programming


def bernoulli_sprt(p0, p1, log_a, log_b, p, horizon=4000):
    """Run Wald's SPRT for Bernoulli(p0) vs Bernoulli(p1) with continuation (log_b, log_a)
    when the true success probability is p. Returns a dict with the probabilities of accepting
    H0 and H1, E N, E[Z_N; accept H0], E[Z_N; accept H1], the leftover mass, and a function
    giving E[g(Z_N); accept Hi]."""
    p0, p1, p = mp.mpf(p0), mp.mpf(p1), mp.mpf(p)
    g1 = mp.log(p1 / p0)
    g0 = mp.log((1 - p1) / (1 - p0))
    alive = {0: mp.mpf(1)}  # successes -> probability, still running at time n
    out = {"acc0": [], "acc1": []}  # (n, Z_N, prob)
    en = mp.mpf(0)
    for n in range(horizon):
        new = {}
        for s, w in alive.items():
            en += w  # P(N > n)
            for succ, q in ((1, p), (0, 1 - p)):
                s2 = s + succ
                z = s2 * g1 + (n + 1 - s2) * g0
                if z >= log_a:
                    out["acc1"].append((n + 1, z, w * q))
                elif z <= log_b:
                    out["acc0"].append((n + 1, z, w * q))
                else:
                    new[s2] = new.get(s2, 0) + w * q
        alive = new
        if not alive:
            break
    left = sum(alive.values(), mp.mpf(0))
    res = {
        "P0": sum(w for _, _, w in out["acc0"]),
        "P1": sum(w for _, _, w in out["acc1"]),
        "EN": en,
        "EZ0": sum(z * w for _, z, w in out["acc0"]),
        "EZ1": sum(z * w for _, z, w in out["acc1"]),
        "left": left,
        "g1": g1,
        "g0": g0,
        "out": out,
    }
    return res


CASES = [
    # p0, p1, alpha, beta
    (0.1, 0.2, 0.05, 0.10),
    (0.3, 0.5, 0.01, 0.05),
    (0.5, 0.7, 0.10, 0.10),
    (0.05, 0.15, 0.05, 0.05),
    (0.4, 0.55, 0.02, 0.02),
]


def wald_thresholds(alpha, beta):
    return mp.log((1 - beta) / alpha), mp.log(beta / (1 - alpha))


@pytest.mark.parametrize("p0,p1,alpha,beta", CASES)
def test_error_bounds_3_12_to_3_30(p0, p1, alpha, beta):
    log_a, log_b = wald_thresholds(alpha, beta)
    r0 = bernoulli_sprt(p0, p1, log_a, log_b, p0)
    r1 = bernoulli_sprt(p0, p1, log_a, log_b, p1)
    assert r0["left"] < 1e-30 and r1["left"] < 1e-30  # (3.11): termination
    a_err, b_err = r0["P1"], r1["P0"]  # alpha', beta'
    A, B = mp.e ** log_a, mp.e ** log_b
    # (3.12), (3.13)
    assert A * r0["P1"] <= r1["P1"] * (1 + mp.mpf(10) ** -40)
    assert r1["P0"] <= B * r0["P0"] * (1 + mp.mpf(10) ** -40)
    # (3.16), (3.17)
    assert A * a_err <= 1 - b_err
    assert b_err <= B * (1 - a_err)
    # (3.28), (3.29), (3.30)
    assert a_err <= alpha / (1 - beta)
    assert b_err <= beta / (1 - alpha)
    assert a_err + b_err <= alpha + beta


@pytest.mark.parametrize("p0,p1,alpha,beta", CASES)
def test_wald_identity_and_asn_4_4_to_4_14(p0, p1, alpha, beta):
    log_a, log_b = wald_thresholds(alpha, beta)
    for p in (p0, p1, (p0 + p1) / 2):
        r = bernoulli_sprt(p0, p1, log_a, log_b, p)
        ez = p * r["g1"] + (1 - p) * r["g0"]
        # (4.4), (4.6): E N E z = E Z_N = E[Z_N; acc0] + E[Z_N; acc1]
        assert abs(r["EN"] * ez - (r["EZ0"] + r["EZ1"])) < mp.mpf(10) ** -12
        # one-sided brackets and the bounded-increment bounds (4.11), (4.12)
        assert r["EZ0"] <= log_b * r["P0"]
        assert r["EZ1"] >= log_a * r["P1"]
        assert r["EZ1"] <= (log_a + r["g1"]) * r["P1"]
        assert r["EZ0"] >= (log_b + r["g0"]) * r["P0"]


@pytest.mark.parametrize("p0,p1,alpha,beta", CASES)
def test_lower_bound_theorem_4_80_4_81(p0, p1, alpha, beta):
    log_a, log_b = wald_thresholds(alpha, beta)
    r0 = bernoulli_sprt(p0, p1, log_a, log_b, p0)
    r1 = bernoulli_sprt(p0, p1, log_a, log_b, p1)
    a, b = r0["P1"], r1["P0"]
    e0z = p0 * r0["g1"] + (1 - p0) * r0["g0"]
    e1z = p1 * r1["g1"] + (1 - p1) * r1["g0"]
    lb0 = ((1 - a) * mp.log(b / (1 - a)) + a * mp.log((1 - b) / a)) / e0z
    lb1 = (b * mp.log(b / (1 - a)) + (1 - b) * mp.log((1 - b) / a)) / e1z
    assert r0["EN"] >= lb0
    assert r1["EN"] >= lb1
    # the bound is not trivial: the SPRT is within a factor 2 of it
    assert r0["EN"] <= 2 * lb0 and r1["EN"] <= 2 * lb1


def oc_root(p0, p1, p):
    """The nonzero root h of p (p1/p0)^h + q (q1/q0)^h = 1, (5.12)."""
    f = lambda h: p * (p1 / p0) ** h + (1 - p) * ((1 - p1) / (1 - p0)) ** h - 1  # noqa: E731
    ez = p * math.log(p1 / p0) + (1 - p) * math.log((1 - p1) / (1 - p0))
    # h > 0 when E z < 0
    lo, hi = (1e-9, 60.0) if ez < 0 else (-60.0, -1e-9)
    return optimize.brentq(f, lo, hi, xtol=1e-15)


@pytest.mark.parametrize("p0,p1,alpha,beta", CASES)
def test_oc_identity_and_bounds_3_33_to_3_44(p0, p1, alpha, beta):
    log_a, log_b = wald_thresholds(alpha, beta)
    # h = 1 under p0 and h = -1 under p1 exactly
    assert oc_root(p0, p1, p0) == pytest.approx(1.0, abs=1e-9)
    assert oc_root(p0, p1, p1) == pytest.approx(-1.0, abs=1e-9)
    for p in (p0, 0.75 * p0 + 0.25 * p1, 0.25 * p0 + 0.75 * p1):
        h = mp.mpf(oc_root(p0, p1, p))
        r = bernoulli_sprt(p0, p1, log_a, log_b, p)
        i0 = sum(mp.e ** (h * z) * w for _, z, w in r["out"]["acc0"])
        i1 = sum(mp.e ** (h * z) * w for _, z, w in r["out"]["acc1"])
        assert abs(i0 + i1 - 1) < mp.mpf(10) ** -10  # (3.32)/(3.33)
        gamma = r["P1"]
        e0, e1 = i0 / r["P0"], i1 / r["P1"]
        Ah, Bh = mp.e ** (h * log_a), mp.e ** (h * log_b)
        if h > 0:
            # (3.40), (3.41) brackets with Wald's binomial delta, eta (3.49)-(3.50)
            delta = (p1 / p0) ** h
            eta = ((1 - p1) / (1 - p0)) ** h
            assert eta * Bh <= e0 * (1 + 1e-12) and e0 <= Bh * (1 + 1e-12)
            assert Ah <= e1 * (1 + 1e-12) and e1 <= delta * Ah * (1 + 1e-12)
            # (3.42)
            lo = (1 - Bh) / (delta * Ah - Bh)
            hi = (1 - eta * Bh) / (Ah - eta * Bh)
            assert lo - 1e-12 <= gamma <= hi + 1e-12
        else:
            # h < 0: (3.51)-(3.52) and the bound (3.44) on 1 - gamma
            delta = ((1 - p1) / (1 - p0)) ** h
            eta = (p1 / p0) ** h
            assert Bh <= e0 * (1 + 1e-12) and e0 <= delta * Bh * (1 + 1e-12)
            assert eta * Ah <= e1 * (1 + 1e-12) and e1 <= Ah * (1 + 1e-12)
            lo = (1 - Ah) / (delta * Bh - Ah)
            hi = (1 - eta * Ah) / (Bh - eta * Ah)
            assert lo - 1e-12 <= 1 - gamma <= hi + 1e-12


def test_binomial_oc_parametrization_5_13():
    p0, p1 = 0.1, 0.3
    for h in (-3.0, -1.0, -0.2, 0.3, 1.0, 2.5):
        d, e = (p1 / p0) ** h, ((1 - p1) / (1 - p0)) ** h
        p = (1 - e) / (d - e)
        assert p * d + (1 - p) * e == pytest.approx(1.0, abs=1e-12)
        assert oc_root(p0, p1, p) == pytest.approx(h, abs=1e-7)


@pytest.mark.parametrize("p0,p1,alpha,beta", CASES[:3])
def test_truncation_4_63_to_4_66(p0, p1, alpha, beta):
    log_a, log_b = wald_thresholds(alpha, beta)
    p0m, p1m = mp.mpf(p0), mp.mpf(p1)
    g1, g0 = mp.log(p1m / p0m), mp.log((1 - p1m) / (1 - p0m))
    for n0 in (5, 20, 60):
        for p, which in ((p0, 1), (p1, 0)):
            r = bernoulli_sprt(p0, p1, log_a, log_b, p)
            # truncated decision: SPRT decision if N <= n0, else sign of Z_{n0}
            stopped1 = sum(w for n, _, w in r["out"]["acc1"] if n <= n0)
            stopped0 = sum(w for n, _, w in r["out"]["acc0"] if n <= n0)
            run = bernoulli_sprt(p0, p1, log_a, log_b, p, horizon=n0)
            # survivors at n0: recompute the distribution of Z_{n0} among the running paths
            pm = mp.mpf(p)
            alive = {0: mp.mpf(1)}
            for n in range(n0):
                new = {}
                for s, w in alive.items():
                    for succ, q in ((1, pm), (0, 1 - pm)):
                        s2 = s + succ
                        z = s2 * g1 + (n + 1 - s2) * g0
                        if log_b < z < log_a:
                            new[s2] = new.get(s2, 0) + w * q
                alive = new
            zs = {s: s * g1 + (n0 - s) * g0 for s in alive}
            assert abs(run["left"] - sum(alive.values(), mp.mpf(0))) < mp.mpf(10) ** -30
            pos = sum(w for s, w in alive.items() if zs[s] > 0)
            nonpos = sum(w for s, w in alive.items() if zs[s] <= 0)
            # unconditional P(0 < Z_{n0} < log A) and P(log B < Z_{n0} <= 0)
            dist = {s: mp.binomial(n0, s) * pm**s * (1 - pm) ** (n0 - s) for s in range(n0 + 1)}
            zz = {s: s * g1 + (n0 - s) * g0 for s in dist}
            rho1 = sum(dist[s] for s in dist if 0 < zz[s] < log_a)
            rho0 = sum(dist[s] for s in dist if log_b < zz[s] <= 0)
            if which == 1:  # under H0: alpha(n0) <= alpha' + rho
                alpha_n0 = stopped1 + pos
                assert alpha_n0 <= r["P1"] + rho1
            else:  # under H1: beta(n0) <= beta' + rho
                beta_n0 = stopped0 + nonpos
                assert beta_n0 <= r["P0"] + rho0


def test_discrete_thresholds_3_24_3_25():
    """For a Bernoulli SPRT the error probability alpha' jumps as log A varies: some (alpha,
    beta) pairs are not attained by any thresholds (the remark on (3.24)-(3.25))."""
    p0, p1 = 0.2, 0.6
    log_b = mp.log(mp.mpf(0.1))
    vals = []
    for la in np.linspace(0.5, 4.0, 400):
        r = bernoulli_sprt(p0, p1, mp.mpf(la), log_b, p0)
        vals.append(float(r["P1"]))
    jumps = np.abs(np.diff(vals))
    assert jumps.max() > 0.005  # alpha' is a step function of log A


# ---------------------------------------------------------------------------------------------
# counterexample to the bound used for (4.3)


def test_overshoot_counterexample_4_3():
    z = [0.5, 10.0]
    log_a, log_b = 1.0, -1.0
    walk = np.cumsum(z)
    n = next(i + 1 for i, s in enumerate(walk) if s >= log_a or s <= log_b)
    assert n == 2
    big_n = 1
    assert abs(walk[big_n - 1] - walk[n - 1]) == 10.0 > 2 * (log_a + abs(log_b))


# ---------------------------------------------------------------------------------------------
# normal theory


def G(x):
    """Wald's G(x) = P(Z > x)."""
    return stats.norm.sf(x)


def test_normal_mgf_root_3_56_3_57_5_37():
    rng = np.random.default_rng(7)
    for _ in range(20):
        t0, t1, theta = rng.normal(size=3)
        v = rng.uniform(0.3, 3.0)
        h = (t1 + t0 - 2 * theta) / (t1 - t0)
        # E exp(h z) with z = ((t1-t0) x - (t1^2-t0^2)/2)/v, x ~ N(theta, v)
        m = h * ((t1 - t0) * theta - (t1**2 - t0**2) / 2) / v + h**2 * (t1 - t0) ** 2 / (2 * v)
        assert m == pytest.approx(0.0, abs=1e-10)
        xs = np.linspace(theta - 12 * math.sqrt(v), theta + 12 * math.sqrt(v), 200001)
        zz = ((t1 - t0) * xs - (t1**2 - t0**2) / 2) / v
        dens = stats.norm.pdf(xs, theta, math.sqrt(v))
        if abs(h) < 3:
            val = np.trapezoid(np.exp(h * zz) * dens, xs)
            assert val == pytest.approx(1.0, rel=1e-6)


def test_birnbaum_mills_ratio_3_70_3_71():
    for u in np.linspace(-8, 8, 2001):
        r = stats.norm.pdf(u) / G(u)
        assert r < (u + math.sqrt(u * u + 4)) / 2 + 1e-12  # (3.71)
        # (3.70): d/du (phi/G) <= 1
        dr = r * r - u * r
        assert dr <= 1 + 1e-9


@pytest.mark.parametrize("lam", [0.1, 0.5, 1.0, 2.0])
def test_delta_normal_3_66_3_77(lam):
    def chi(u):
        return math.exp(-2 * lam * u) * G(u - lam) / G(u + lam)

    grid = np.linspace(0, 10, 4001)
    best = max(chi(u) for u in grid)
    assert best == pytest.approx(G(-lam) / G(lam), rel=1e-12)  # maximum at u = 0
    assert all(np.diff([chi(u) for u in grid]) <= 1e-15)  # (3.67) monotone


@pytest.mark.parametrize("lam", [0.2, 1.0])
def test_normal_overshoot_4_18_4_20(lam):
    """E(z - r | z >= r) for z = 2 lam x, x ~ N(-lam, 1), is decreasing in r and equals the
    closed form at r = 0."""
    delta = lam  # b = r/(2 lam) + lam with theta = -lam: t = x - theta, x >= r/(2 lam)

    def cond(r):
        b = r / (2 * lam) + lam
        return 2 * lam * (stats.norm.pdf(b) / G(b) - b) + 2 * lam * (b - delta) - r + 2 * lam * (
            -lam
        ) + 2 * lam * delta

    # direct: z = 2 lam x, so E(z - r | z >= r) = 2 lam E(x | x >= r/(2 lam)) - r
    def direct(r):
        c = r / (2 * lam)
        ex = -lam + stats.norm.pdf(c + lam) / G(c + lam)
        return 2 * lam * ex - r

    rs = np.linspace(0, 5, 51)
    vals = [direct(r) for r in rs]
    assert all(np.diff(vals) < 0)
    # (4.20): xi = 2 lam [phi(lam)/G(lam) - lam] at r = 0
    assert direct(0.0) == pytest.approx(2 * lam * (stats.norm.pdf(lam) / G(lam) - lam), rel=1e-12)
    del cond


def current_n(alpha, beta, theta=1.0):
    lam0 = stats.norm.isf(alpha)  # G(lam0) = alpha
    lam1 = stats.norm.isf(1 - beta)  # G(lam1) = 1 - beta
    return (lam1 - lam0) ** 2 / theta**2  # (4.30)


def test_table_1_savings():
    """Panel A of Table 1, 100(1 - E1(n)/n(alpha, beta)), from (4.30)-(4.32)."""
    printed = {
        0.01: [58, 60, 61, 62, 63],
        0.02: [54, 56, 57, 58, 59],
        0.03: [51, 53, 54, 55, 56],
        0.04: [49, 50, 51, 52, 53],
        0.05: [47, 49, 50, 50, 51],
    }
    alphas = [0.01, 0.02, 0.03, 0.04, 0.05]
    for beta, row in printed.items():
        for alpha, val in zip(alphas, row):
            a_star = math.log((1 - beta) / alpha)
            b_star = math.log(beta / (1 - alpha))
            n = current_n(alpha, beta)
            e1z = 0.5  # (4.33) with theta1 - theta0 = 1
            e1n = (beta * b_star + (1 - beta) * a_star) / e1z  # (4.32)
            saving = 100 * (1 - e1n / n)
            assert round(saving) == pytest.approx(val, abs=1), (alpha, beta, saving)
    # panel B is panel A with alpha and beta interchanged (symmetry of the normal)
    alpha, beta = 0.01, 0.05
    a_star, b_star = math.log((1 - beta) / alpha), math.log(beta / (1 - alpha))
    e0n = ((1 - alpha) * b_star + alpha * a_star) / (-0.5)
    a2, b2 = math.log((1 - alpha) / beta), math.log(alpha / (1 - beta))
    e1n_swapped = (alpha * b2 + (1 - alpha) * a2) / 0.5
    assert e0n == pytest.approx(e1n_swapped)


def normal_setup(alpha, beta):
    theta = math.sqrt(current_n(alpha, beta) / 1000.0)  # n(alpha, beta) = 1000
    log_a = math.log((1 - beta) / alpha)
    log_b = math.log(beta / (1 - alpha))
    return theta, log_a, log_b


def test_table_2_termination():
    """Table 2 row n0 = 1000 from (4.57)-(4.60): P1 = G(lam1(n0)), P0 = 1 - G(lam0(n0))."""
    printed = {(0.01, 0.01): (0.910, 0.910), (0.01, 0.05): (0.799, 0.891), (0.05, 0.05): (0.773, 0.773)}
    n0 = 1000
    for (alpha, beta), (alt, null) in printed.items():
        theta, log_a, log_b = normal_setup(alpha, beta)
        e1z, e0z, sd = theta**2 / 2, -(theta**2) / 2, theta
        lam1 = (log_a - n0 * e1z) / (math.sqrt(n0) * sd)
        lam0 = (log_b - n0 * e0z) / (math.sqrt(n0) * sd)
        assert G(lam1) == pytest.approx(alt, abs=0.0015)
        assert 1 - G(lam0) == pytest.approx(null, abs=0.0015)


def test_table_3_truncation():
    """Table 3 row n0 = 1000 from (4.67)-(4.70)."""
    printed = {(0.01, 0.01): (0.020, 0.020), (0.05, 0.05): (0.095, 0.095)}
    n0 = 1000
    for (alpha, beta), (a_eff, b_eff) in printed.items():
        theta, log_a, log_b = normal_setup(alpha, beta)
        e0z, e1z, sd = -(theta**2) / 2, theta**2 / 2, theta
        nu1 = -n0 * e0z / (math.sqrt(n0) * sd)
        nu2 = (log_a - n0 * e0z) / (math.sqrt(n0) * sd)
        nu3 = (log_b - n0 * e1z) / (math.sqrt(n0) * sd)
        nu4 = -n0 * e1z / (math.sqrt(n0) * sd)
        assert alpha + G(nu1) - G(nu2) == pytest.approx(a_eff, abs=0.0015)
        assert beta + G(nu3) - G(nu4) == pytest.approx(b_eff, abs=0.0015)


def test_characteristic_function_4_41_4_43():
    """(4.41)-(4.43) solve the linear system (4.36)-(4.37)."""
    A, B = 19.0, 1 / 19.0
    for _ in range(5):
        t1, t2, gamma = np.random.default_rng(3).uniform(0.1, 1.5, size=3)
        t2 = -t2
        psi1 = (B**t2 - B**t1) / (A**t1 * B**t2 - A**t2 * B**t1)
        psi0 = (A**t1 - A**t2) / (A**t1 * B**t2 - A**t2 * B**t1)
        # gamma psi1 A^t + (1-gamma) psi0 B^t = 1 at t = t1, t2 with gamma psi1 -> psi1 etc.
        for t in (t1, t2):
            assert psi1 * A**t + psi0 * B**t == pytest.approx(1.0, rel=1e-12)
        del gamma


def test_two_point_ratio_6_15():
    rng = np.random.default_rng(11)
    for _ in range(50):
        n = int(rng.integers(1, 20))
        d = rng.uniform(0.1, 2)
        xs = rng.normal(size=n)
        S, Q = xs.sum(), (xs**2).sum()
        lhs = (np.exp(-np.sum((xs - d) ** 2) / 2) + np.exp(-np.sum((xs + d) ** 2) / 2)) / (
            2 * np.exp(-Q / 2)
        )
        assert lhs == pytest.approx(np.exp(-n * d * d / 2) * np.cosh(d * S), rel=1e-10)


def test_sequential_t_homogeneous_6_25():
    """The limit ratio (6.25) is homogeneous of degree zero in the observations."""
    from scipy import integrate

    def ratio(xs, d=0.5):
        n = len(xs)

        def num(s):
            return s ** (-(n + 1)) * 0.5 * (
                np.exp(-np.sum((xs - d * s) ** 2) / (2 * s * s))
                + np.exp(-np.sum((xs + d * s) ** 2) / (2 * s * s))
            )

        def den(s):
            return s ** (-(n + 1)) * np.exp(-np.sum(xs**2) / (2 * s * s))

        a = integrate.quad(num, 0, np.inf, limit=400)[0]
        b = integrate.quad(den, 0, np.inf, limit=400)[0]
        return a / b

    xs = np.array([0.3, -0.2, 1.1, 0.7])
    r1 = ratio(xs)
    assert ratio(2.5 * xs) == pytest.approx(r1, rel=1e-6)
    assert ratio(0.4 * xs) == pytest.approx(r1, rel=1e-6)
    # sign symmetry: depends on |sum x| only through the sign-invariant cosh form
    assert ratio(-xs) == pytest.approx(r1, rel=1e-6)
