# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/DengXuKohaviWalker/`.

Deng, Xu, Kohavi & Walker (WSDM 2013), CUPED. Users are independent draws from a small finite
superpopulation; every check enumerates all samples and computes in exact rational arithmetic
(`fractions.Fraction`).

Lean names, in `Population.lean`: `variance_sub_mul`, `cvCoef`, `variance_cvMean_cvCoef` (eqs.
(4)-(5)), `cvMean` (eq. (3)), `deltaCv` (eq. (7)), `integral_deltaCv`, `variance_deltaCv`,
`cvCoef_delta`, `variance_deltaCv_opt`, `variance_deltaCv_equal`, `variance_deltaCv_balanced`,
`adjMean_optimal` (eq. (6)), `cvCoef_linear_comb` (eq. (8)); in `PopulationStrata.lean`:
`variance_eq_within_add_between`, `stratMean` (eq. (2)), `variance_stratMean_prop`; in
`Sampling.lean`: `common_theta_counterexample`, `pooled_theta_counterexample`; in
`Stratification.lean`: `appA_cv_eq_strat`, `appA_binary_theta`.
"""

from __future__ import annotations

import random
from fractions import Fraction as F
from itertools import product

import pytest

# ---------------------------------------------------------------------------- helpers


def E(dist, f):
    """Expectation of f under dist = [(prob, point)]."""
    return sum(p * f(u) for p, u in dist)


def var(dist, f):
    m = E(dist, f)
    return E(dist, lambda u: (f(u) - m) ** 2)


def cov(dist, f, g):
    mf, mg = E(dist, f), E(dist, g)
    return E(dist, lambda u: (f(u) - mf) * (g(u) - mg))


def iid(dist, n):
    """Distribution of n independent draws."""
    out = []
    for combo in product(dist, repeat=n):
        p = F(1)
        for q, _ in combo:
            p *= q
        out.append((p, tuple(u for _, u in combo)))
    return out


def rand_pop(rng, k=3, lo=-3, hi=4):
    """A random population of k types with rational weights; points are dicts."""
    w = [F(rng.randint(1, 5)) for _ in range(k)]
    s = sum(w)
    pts = []
    for i in range(k):
        pts.append(
            (
                w[i] / s,
                {
                    "y1": F(rng.randint(lo, hi)),
                    "y0": F(rng.randint(lo, hi)),
                    "x": F(rng.randint(lo, hi)),
                    "x1": F(rng.randint(lo, hi)),
                    "s": i % 2,
                },
            )
        )
    return pts


SEEDS = range(8)

# ---------------------------------------------------------------------------- eqs. (3)-(5)


@pytest.mark.parametrize("seed", SEEDS)
def test_var_cv_expansion_and_optimum(seed):
    rng = random.Random(seed)
    D = rand_pop(rng)
    Y = lambda u: u["y0"]
    X = lambda u: u["x"]
    vy, vx, c = var(D, Y), var(D, X), cov(D, Y, X)
    for th in [F(-2), F(0), F(1, 3), F(5, 2)]:
        lhs = var(D, lambda u: Y(u) - th * X(u))
        assert lhs == vy - 2 * th * c + th**2 * vx
        # variance_sub_mul_lt_iff
        assert (lhs < vy) == (th * (th * vx - 2 * c) < 0)
    if vx > 0 and vy > 0:
        ts = c / vx
        vmin = var(D, lambda u: Y(u) - ts * X(u))
        assert vmin == vy - c**2 / vx
        assert vmin == vy * (1 - c**2 / (vy * vx))  # 1 - rho^2
        for th in [ts - 1, ts + F(1, 7), F(0)]:
            assert vmin <= var(D, lambda u: Y(u) - th * X(u))


@pytest.mark.parametrize("seed", SEEDS)
def test_ycv_one_sample(seed):
    rng = random.Random(seed)
    D = rand_pop(rng)
    n = 3
    S = iid(D, n)
    muX = E(D, lambda u: u["x"])
    for th in [F(0), F(1, 2), F(-3, 2)]:
        ycv = lambda w: sum(u["y0"] for u in w) / n - th * sum(u["x"] for u in w) / n + th * muX
        assert E(S, ycv) == E(D, lambda u: u["y0"])
        assert var(S, ycv) == var(D, lambda u: u["y0"] - th * u["x"]) / n


# ---------------------------------------------------------------------------- eq. (7)


def two_arm(D, nt, nc):
    """Distribution of (treatment draws, control draws)."""
    return [(p, (w[:nt], w[nt:])) for p, w in iid(D, nt + nc)]


def delta_cv(w, th, ykey1="y1", ykey0="y0", xkey1="x", xkey0="x"):
    t, c = w
    mt = lambda k: sum(u[k] for u in t) / len(t)
    mc = lambda k: sum(u[k] for u in c) / len(c)
    return (mt(ykey1) - th * mt(xkey1)) - (mc(ykey0) - th * mc(xkey0))


@pytest.mark.parametrize("seed", SEEDS)
def test_delta_cv_mean_and_variance(seed):
    rng = random.Random(seed)
    D = rand_pop(rng)
    nt, nc = 2, 1
    S = two_arm(D, nt, nc)
    for th in [F(0), F(2, 3), F(-1)]:
        # pre-experiment covariate: unbiased
        d = lambda w: delta_cv(w, th)
        delta = E(D, lambda u: u["y1"]) - E(D, lambda u: u["y0"])
        assert E(S, d) == delta
        assert var(S, d) == var(D, lambda u: u["y1"] - th * u["x"]) / nt + var(
            D, lambda u: u["y0"] - th * u["x"]
        ) / nc
        # covariate affected by treatment: bias -theta (E X1 - E X0)
        d2 = lambda w: delta_cv(w, th, xkey1="x1", xkey0="x")
        assert E(S, d2) == delta - th * (E(D, lambda u: u["x1"]) - E(D, lambda u: u["x"]))


@pytest.mark.parametrize("seed", SEEDS)
def test_best_common_theta_and_rho_delta(seed):
    rng = random.Random(seed)
    D = rand_pop(rng)
    nt, nc = 2, 1
    S = two_arm(D, nt, nc)
    A = lambda w: delta_cv(w, 0, xkey1="x1")
    B = lambda w: sum(u["x1"] for u in w[0]) / nt - sum(u["x"] for u in w[1]) / nc
    vB = var(S, B)
    if vB == 0 or var(S, A) == 0:
        pytest.skip("degenerate")
    ts = cov(S, A, B) / vB
    best = (cov(D, lambda u: u["y1"], lambda u: u["x1"]) / nt + cov(D, lambda u: u["y0"], lambda u: u["x"]) / nc) / (
        var(D, lambda u: u["x1"]) / nt + var(D, lambda u: u["x"]) / nc
    )
    assert ts == best
    vmin = var(S, lambda w: A(w) - ts * B(w))
    rho2 = cov(S, A, B) ** 2 / (var(S, A) * vB)
    assert vmin == var(S, A) * (1 - rho2)


def test_common_theta_counterexample():
    coin = [(F(1, 2), {"x": F(1)}), (F(1, 2), {"x": F(-1)})]
    for u in (p[1] for p in coin):
        u["y0"] = u["x"]
        u["y1"] = 2 * u["x"]
    rho2 = lambda k: cov(coin, lambda u: u[k], lambda u: u["x"]) ** 2 / (
        var(coin, lambda u: u[k]) * var(coin, lambda u: u["x"])
    )
    assert rho2("y1") == 1 and rho2("y0") == 1
    S = two_arm(coin, 1, 1)
    assert var(S, lambda w: delta_cv(w, 0)) == 5
    # the paper's claim with the per-arm rho would give 5 * (1 - 1) = 0
    best = None
    for k in range(-40, 41):
        th = F(k, 8)
        v = var(S, lambda w: delta_cv(w, th))
        assert v == (2 - th) ** 2 + (1 - th) ** 2
        assert v >= F(1, 2)
        best = v if best is None else min(best, v)
    assert best == F(1, 2)  # attained at theta = 3/2
    # with theta and rho from the pooled arms the claim is exact here (nt = nc)
    th, rho2_pooled = pooled_theta_rho2(coin, F(1, 2))
    assert (th, rho2_pooled) == (F(3, 2), F(9, 10))
    assert 5 * (1 - rho2_pooled) == F(1, 2)


def pooled_theta_rho2(D, share):
    """theta and rho^2 in the pooled population, a treated user having probability `share`."""
    P = [(share * p, (u["y1"], u["x"])) for p, u in D]
    P += [((1 - share) * p, (u["y0"], u["x"])) for p, u in D]
    c = cov(P, lambda z: z[0], lambda z: z[1])
    vy, vx = var(P, lambda z: z[0]), var(P, lambda z: z[1])
    return c / vx, c**2 / (vy * vx)


def test_unbalanced_pooled_counterexample():
    """`pooled_theta_counterexample`: Y1 = 5X, Y0 = X, nt = 9, nc = 1."""
    coin = [(F(1, 2), {"x": s, "y0": s, "y1": 5 * s}) for s in (F(1), F(-1))]
    th, rho2 = pooled_theta_rho2(coin, F(9, 10))
    assert (th, rho2) == (F(23, 5), F(529, 565))
    S = two_arm(coin, 9, 1)
    v0 = var(S, lambda w: delta_cv(w, F(0)))
    vp = var(S, lambda w: delta_cv(w, th))
    assert v0 == F(34, 9) and vp == F(584, 45) and vp > v0
    best = var(S, lambda w: delta_cv(w, F(7, 5)))
    assert best == F(8, 5) > v0 * (1 - rho2) == F(136, 565)


@pytest.mark.parametrize("seed", SEEDS)
def test_balanced_arms_within_arm_rho(seed):
    """`variance_deltaCv_balanced`: exact at nt = nc with within-arm moments averaged. The pooled
    population has the same theta, but its rho^2 also counts the mean difference."""
    rng = random.Random(seed)
    D = rand_pop(rng)
    y1, y0, x = (lambda u: u["y1"]), (lambda u: u["y0"]), (lambda u: u["x"])
    c = (cov(D, y1, x) + cov(D, y0, x)) / 2
    vy, vx = (var(D, y1) + var(D, y0)) / 2, var(D, x)
    if vy == 0 or vx == 0:
        pytest.skip("degenerate")
    S = two_arm(D, 2, 2)
    v0 = var(S, lambda w: delta_cv(w, F(0)))
    vmin = var(S, lambda w: delta_cv(w, c / vx))
    assert vmin == v0 * (1 - c**2 / (vy * vx))
    for th in (c / vx - 1, c / vx + F(1, 3)):
        assert vmin <= var(S, lambda w: delta_cv(w, th))
    th_pool, rho2_pool = pooled_theta_rho2(D, F(1, 2))
    delta = E(D, y1) - E(D, y0)
    assert th_pool == c / vx
    assert rho2_pool == c**2 / ((vy + delta**2 / 4) * vx)


def test_estimated_common_theta_is_biased():
    """A theta estimated from the pooled sample and shared by both arms is not enough for exact
    unbiasedness: Y1 = X^2, Y0 = 0, X uniform on {-1, 0, 2}, nt = nc = 2."""
    D = [(F(1, 3), {"x": F(v), "y1": F(v * v), "y0": F(0)}) for v in (-1, 0, 2)]

    def est(w):
        t, c = w
        obs = [(u["y1"], u["x"]) for u in t] + [(u["y0"], u["x"]) for u in c]
        my, mx = sum(y for y, _ in obs) / 4, sum(v for _, v in obs) / 4
        vx = sum((v - mx) ** 2 for _, v in obs)
        th = sum((y - my) * (v - mx) for y, v in obs) / vx if vx else F(0)
        return delta_cv(w, th)

    assert E(two_arm(D, 2, 2), est) - F(5, 3) == F(-9608, 13851)


def test_equal_moments_claim_holds():
    # treatment shifts Y by a constant: same var Y and cov(Y, X)
    D = [(F(1, 3), {"x": F(0), "y0": F(1)}), (F(1, 3), {"x": F(1), "y0": F(1)}), (F(1, 3), {"x": F(2), "y0": F(4)})]
    for _, u in D:
        u["y1"] = u["y0"] + 3
    S = two_arm(D, 2, 1)
    vy, vx, c = var(D, lambda u: u["y0"]), var(D, lambda u: u["x"]), cov(D, lambda u: u["y0"], lambda u: u["x"])
    ts = c / vx
    lhs = var(S, lambda w: delta_cv(w, ts))
    assert lhs == var(S, lambda w: delta_cv(w, 0)) * (1 - c**2 / (vy * vx))


# ---------------------------------------------------------------------------- eq. (6)


@pytest.mark.parametrize("seed", SEEDS)
def test_cond_mean_optimal(seed):
    rng = random.Random(seed)
    D = rand_pop(rng, k=5)
    for _, u in D:
        u["v"] = int(u["x"]) % 3
    vals = sorted({u["v"] for _, u in D})
    m = {}
    for v in vals:
        pv = sum(p for p, u in D if u["v"] == v)
        m[v] = sum(p * u["y0"] for p, u in D if u["v"] == v) / pv
    base = var(D, lambda u: u["y0"] - m[u["v"]])
    for _ in range(10):
        f = {v: F(rng.randint(-5, 5), rng.randint(1, 3)) for v in vals}
        tot = var(D, lambda u: u["y0"] - f[u["v"]])
        assert tot == base + var(D, lambda u: m[u["v"]] - f[u["v"]])
        assert base <= tot


# ---------------------------------------------------------------------------- §3.1, eq. (2)


def strata_pop():
    # two strata of weight 1/2 each; within-stratum values
    return [
        (F(1, 4), {"s": 0, "y": F(0)}),
        (F(1, 4), {"s": 0, "y": F(2)}),
        (F(1, 4), {"s": 1, "y": F(5)}),
        (F(1, 4), {"s": 1, "y": F(9)}),
    ]


def strata_moments(D):
    w, mu, wsig = {}, {}, {}
    for k in {u["s"] for _, u in D}:
        w[k] = sum(p for p, u in D if u["s"] == k)
        mu[k] = sum(p * u["y"] for p, u in D if u["s"] == k) / w[k]
        wsig[k] = sum(p * (u["y"] - mu[k]) ** 2 for p, u in D if u["s"] == k)
    return w, mu, wsig


def test_total_variance_and_stratified_sampling():
    D = strata_pop()
    w, mu, wsig = strata_moments(D)
    m = E(D, lambda u: u["y"])
    vY = var(D, lambda u: u["y"])
    assert vY == sum(wsig.values()) + sum(w[k] * (mu[k] - m) ** 2 for k in w)
    n = 4
    nk = {k: int(n * w[k]) for k in w}
    cond = {k: [(p / w[k], u) for p, u in D if u["s"] == k] for k in w}
    # enumerate stratified samples: nk[k] draws from each stratum
    samples = [(F(1), ())]
    for k in sorted(w):
        samples = [(p * q, s + (k, ws)) for p, s in samples for q, ws in iid(cond[k], nk[k])]

    def ystrat(s):
        parts = dict(zip(s[0::2], s[1::2]))
        return sum(w[k] * sum(u["y"] for u in parts[k]) / nk[k] for k in w)

    assert E(samples, ystrat) == m
    vs = var(samples, ystrat)
    assert vs == sum(wsig.values()) / n
    assert vs <= vY / n
    assert vY / n == sum(wsig[k] / n for k in w) + sum(w[k] / n * (mu[k] - m) ** 2 for k in w)


def test_post_stratification_is_only_asymptotic():
    """§3.1.2: with random stratum counts the estimator is undefined with positive probability
    and, conditional on all strata non-empty, its variance differs from sum_k w_k sigma_k^2 / n.
    With the two equal weights used here it is larger once the counts can differ from n w_k."""
    D = strata_pop()
    w, mu, wsig = strata_moments(D)
    target = sum(wsig.values())
    for n in [2, 3, 4, 6]:
        S = iid(D, n)
        ok = [(p, s) for p, s in S if {u["s"] for u in s} == set(w)]
        p_ok = sum(p for p, _ in ok)
        assert p_ok < 1  # some stratum empty with positive probability
        cond = [(p / p_ok, s) for p, s in ok]

        def post(s):
            return sum(w[k] * sum(u["y"] for u in s if u["s"] == k) / sum(1 for u in s if u["s"] == k) for k in w)

        assert E(cond, post) == E(D, lambda u: u["y"])  # unbiased given non-empty strata
        if n == 2:
            assert var(cond, post) == target / n  # counts forced to n_k = n w_k = 1
        else:
            assert var(cond, post) > target / n


def test_post_stratified_variance_can_be_smaller():
    """w = (1/4, 3/4), sigma = (1, 0), n = 2: non-empty strata force the counts (1, 1)."""
    D = [(F(1, 8), {"s": 0, "y": F(1)}), (F(1, 8), {"s": 0, "y": F(-1)}), (F(3, 4), {"s": 1, "y": F(0)})]
    w, _, wsig = strata_moments(D)
    ok = [(p, s) for p, s in iid(D, 2) if {u["s"] for u in s} == {0, 1}]
    tot = sum(p for p, _ in ok)
    cond = [(p / tot, s) for p, s in ok]
    assert var(cond, lambda s: sum(w[u["s"]] * u["y"] for u in s)) == F(1, 16)
    assert sum(wsig.values()) / 2 == F(1, 8)


# ---------------------------------------------------------------------------- Appendix A


@pytest.mark.parametrize("seed", SEEDS)
def test_appendix_a_identity(seed):
    rng = random.Random(seed)
    K = 3
    n = 9
    S = [i % K for i in range(n)]
    rng.shuffle(S)
    Y = [F(rng.randint(-5, 5)) for _ in range(n)]
    wts = [F(rng.randint(1, 4)) for _ in range(K)]
    wts = [x / sum(wts) for x in wts]
    nk = [sum(1 for s in S if s == k) for k in range(K)]
    yb = [sum(Y[i] for i in range(n) if S[i] == k) / nk[k] for k in range(K)]
    phat = [F(nk[k], n) for k in range(K)]
    ybar = sum(Y) / n
    theta = [yb[k] - yb[0] for k in range(K)]
    ycv = ybar - sum(theta[k] * (phat[k] - wts[k]) for k in range(K))
    assert ycv == sum(wts[k] * yb[k] for k in range(K))
    # normal equations
    for k in range(K):
        assert sum(Y[i] - yb[S[i]] for i in range(n) if S[i] == k) == 0
    # binary covariate: cov/var = ybar1 - ybar0
    X = [F(1) if s == 1 else F(0) for s in S]
    xb = sum(X) / n
    c = sum((Y[i] - ybar) * (X[i] - xb) for i in range(n)) / n
    v = sum((X[i] - xb) ** 2 for i in range(n)) / n
    others = [Y[i] for i in range(n) if S[i] != 1]
    assert c / v == yb[1] - sum(others) / len(others)


def test_appendix_a_pooled_theta_differs():
    """With a pooled theta (as §3.2.2 recommends) Delta_cv != Delta_strat in general."""
    # treatment arm and control arm samples: (stratum, y)
    t = [(0, F(1)), (0, F(2)), (1, F(7))]
    c = [(0, F(0)), (1, F(3)), (1, F(5))]
    w = F(1, 2)  # known P(X = 1)

    def arm_stats(a):
        y1 = [y for s, y in a if s == 1]
        y0 = [y for s, y in a if s == 0]
        return sum(y1) / len(y1), sum(y0) / len(y0), F(len(y1), len(a)), sum(y for _, y in a) / len(a)

    m1t, m0t, pt, yt = arm_stats(t)
    m1c, m0c, pc, yc = arm_stats(c)
    d_strat = (w * m1t + (1 - w) * m0t) - (w * m1c + (1 - w) * m0c)
    pooled = t + c
    yb = sum(y for _, y in pooled) / len(pooled)
    xb = F(sum(s for s, _ in pooled), len(pooled))
    cv = sum((y - yb) * (s - xb) for s, y in pooled) / len(pooled)
    vx = sum((s - xb) ** 2 for s, _ in pooled) / len(pooled)
    th = cv / vx
    d_cv = (yt - th * pt) - (yc - th * pc)
    assert d_cv != d_strat
    # per-arm coefficients do reproduce Delta_strat
    d_cv_arm = (yt - (m1t - m0t) * (pt - w)) - (yc - (m1c - m0c) * (pc - w))
    assert d_cv_arm == d_strat


# ---------------------------------------------------------------------------- Appendix B


@pytest.mark.parametrize("seed", SEEDS)
def test_appendix_b_theta(seed):
    rng = random.Random(seed)
    D = [(F(rng.randint(1, 4)), tuple(F(rng.randint(-3, 3)) for _ in range(4))) for _ in range(5)]
    tot = sum(p for p, _ in D)
    D = [(p / tot, z) for p, z in D]
    b1 = [F(rng.randint(-2, 2)) for _ in range(4)]
    b2 = [F(rng.randint(-2, 2)) for _ in range(4)]
    Sig = [[cov(D, lambda z, i=i: z[i], lambda z, j=j: z[j]) for j in range(4)] for i in range(4)]
    A = lambda z: sum(b1[i] * z[i] for i in range(4))
    B = lambda z: sum(b2[i] * z[i] for i in range(4))
    num = sum(b1[i] * b2[j] * Sig[i][j] for i in range(4) for j in range(4))
    den = sum(b2[i] * b2[j] * Sig[i][j] for i in range(4) for j in range(4))
    assert cov(D, A, B) == num and var(D, B) == den


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
