# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Mirror of `ExperimentLib/Papers/FeitBerman/`.

Feit & Berman, "Test & Roll: Profit-Maximizing A/B Tests" (arXiv:1811.00457v2). Exact rational
checks (`fractions.Fraction`) where the formulas are rational: the first-order condition of Eq.
(10), the Eq. (9) counterexample, the Beta-Binomial Proposition B.1 and the incumbent/challenger
relations. The Gaussian formulas (Proposition A.1, Corollary A.3, the website example) are
checked in floating point, by quadrature or by seeded simulation.

Lean names: `info`, `profitSym`, `rollGainPrinted`, `nStar`, `regret`, `nHT`, `nFPC`,
`relRegret`, `incN₁`/`incN₂` (`SampleSize.lean`); `rollValue`, `appendixA1`, `prop_A1`,
`prop_A4_pi` (`Gaussian.lean`).
"""

from __future__ import annotations

import math
import random
from fractions import Fraction as F

import pytest

SQPI = math.sqrt(math.pi)


def phi(x: float) -> float:
    return math.exp(-x * x / 2) / math.sqrt(2 * math.pi)


def Phi(x: float) -> float:
    return 0.5 * (1 + math.erf(x / math.sqrt(2)))


def zq(p: float) -> float:
    """Standard normal quantile by bisection."""
    lo, hi = -10.0, 10.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if Phi(mid) < p:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


# ------------------------------------------------------------------ symmetric closed forms


def info(sig, s, n):
    return sig**4 * n / (n * sig**2 + s**2)


def profit_sym(mu, sig, s, N, n1, n2):
    return N * mu + (N - n1 - n2) * math.sqrt(info(sig, s, n1) + info(sig, s, n2)) / math.sqrt(
        2 * math.pi
    )


def n_star(sig, s, N):
    r = (s / sig) ** 2
    return math.sqrt(N / 4 * r + (3 / 4 * r) ** 2) - 3 / 4 * r


def regret(mu, sig, s, N, n):
    return N * (mu + sig / SQPI) - profit_sym(mu, sig, s, N, n, n)


def gain_printed(sig, s, n1, n2):
    return math.sqrt(2) * sig**2 / (SQPI * math.sqrt(2 * sig**2 + (n1 + n2) / (n1 * n2) * s**2))


def test_foc_exact():
    """sigma = s = 1, N = 10: sqrt(9 + 4N) = 7, n* = 1, and 4 n^2 + 6 n = N."""
    sig, s, N = F(1), F(1), F(10)
    n = (F(7) - 3 * s**2) / (4 * sig**2)
    assert n == 1
    assert 4 * n**2 * sig**2 + 6 * n * s**2 == N * s**2
    assert 6 * n < N


@pytest.mark.parametrize("sig,s,N", [(0.03, 0.466, 100_000), (1.0, 1.0, 10.0), (0.5, 2.0, 50.0)])
def test_nstar_global_max(sig, s, N):
    """Grid search over (n1, n2): the maximum is on the diagonal at n*."""
    k = n_star(sig, s, N)
    best = profit_sym(0.0, sig, s, N, k, k)
    for i in range(1, 60):
        for j in range(1, 60):
            n1, n2 = N / 2 * i / 60, N / 2 * j / 60
            if n1 + n2 <= N:
                assert profit_sym(0.0, sig, s, N, n1, n2) <= best + 1e-9 * abs(best)
    # equalizing never hurts
    rng = random.Random(1)
    for _ in range(200):
        n1, n2 = rng.uniform(0, N / 2), rng.uniform(0, N / 2)
        m = (n1 + n2) / 2
        assert profit_sym(0.0, sig, s, N, n1, n2) <= profit_sym(0.0, sig, s, N, m, m) + 1e-12
    assert k <= math.sqrt(N) * s / (2 * sig) + 1e-12
    assert 6 * k < N


def test_eq9_unequal_counterexample_exact():
    """sigma = s = 1, n1 = 1, n2 = 3: 2 pi * printed^2 = 6/5 < 5/4 = 2 pi * true^2."""
    sig, s, n1, n2 = F(1), F(1), F(1), F(3)
    printed_sq_2pi = 4 * sig**4 / (2 * sig**2 + (n1 + n2) / (n1 * n2) * s**2)
    true_sq_2pi = sig**4 * n1 / (n1 * sig**2 + s**2) + sig**4 * n2 / (n2 * sig**2 + s**2)
    assert printed_sq_2pi == F(6, 5)
    assert true_sq_2pi == F(5, 4)
    assert printed_sq_2pi < true_sq_2pi


def simulate_roll(mu1, mu2, sig1, sig2, tau1, tau2, rule, reps=400_000, seed=7):
    rng = random.Random(seed)
    b1 = sig1**2 / (sig1**2 + tau1**2)
    b2 = sig2**2 / (sig2**2 + tau2**2)
    tot = 0.0
    for _ in range(reps):
        m1 = rng.gauss(mu1, sig1)
        m2 = rng.gauss(mu2, sig2)
        y1 = m1 + rng.gauss(0, tau1)
        y2 = m2 + rng.gauss(0, tau2)
        if rule == "posterior":
            pick1 = mu2 + b2 * (y2 - mu2) < mu1 + b1 * (y1 - mu1)
        else:
            pick1 = y2 < y1
        tot += m1 if pick1 else m2
    return tot / reps


def roll_value(mu1, mu2, v):
    e = mu2 - mu1
    return mu1 + v * phi(e / v) + e * Phi(e / v)


def test_prop_A1_eq18_simulation():
    mu1, mu2, sig1, sig2, tau1, tau2 = 1.0, 1.3, 0.8, 1.2, 0.7, 1.5
    v = math.sqrt(sig1**4 / (sig1**2 + tau1**2) + sig2**4 / (sig2**2 + tau2**2))
    sim = simulate_roll(mu1, mu2, sig1, sig2, tau1, tau2, "posterior")
    assert abs(sim - roll_value(mu1, mu2, v)) < 0.01
    # the appendix statement drops mu2
    e = mu1 - mu2
    appendix = v * phi(e / v) + e * Phi(e / v)
    assert abs(appendix - (roll_value(mu1, mu2, v) - mu2)) < 1e-12


def test_eq9_is_pick_the_winner():
    """With n1 != n2 under symmetric priors, Eq. (9) matches pick-the-winner, not rule (8)."""
    mu, sig, s, n1, n2 = 0.0, 1.0, 1.0, 1.0, 3.0
    t1, t2 = s / math.sqrt(n1), s / math.sqrt(n2)
    post = simulate_roll(mu, mu, sig, sig, t1, t2, "posterior")
    ptw = simulate_roll(mu, mu, sig, sig, t1, t2, "winner")
    true_gain = math.sqrt(info(sig, s, n1) + info(sig, s, n2)) / math.sqrt(2 * math.pi)
    printed = gain_printed(sig, s, n1, n2)
    assert abs(post - true_gain) < 0.006
    assert abs(ptw - printed) < 0.006
    assert true_gain - printed > 0.009


def test_pi_value():
    rng = random.Random(3)
    mu, sig = 2.0, 1.5
    reps = 400_000
    sim = sum(max(rng.gauss(mu, sig), rng.gauss(mu, sig)) for _ in range(reps)) / reps
    assert abs(sim - (mu + sig / SQPI)) < 0.01


# ------------------------------------------------------------------ error rate (Corollary A.3)


def err_joint_quadrature(sig, s, n1, n2, steps=200_000):
    """P(delta = 1, m1 < m2) = int_{-inf}^0 Phi(m / (s sqrt(1/n1 + 1/n2))) N(m; 0, 2 sigma^2) dm."""
    a = s * math.sqrt(1 / n1 + 1 / n2)
    sd = math.sqrt(2) * sig
    lo = -12 * sd
    h = -lo / steps
    tot = 0.0
    for i in range(steps):
        m = lo + (i + 0.5) * h
        tot += Phi(m / a) * phi(m / sd) / sd
    return tot * h


@pytest.mark.parametrize("sig,s,n", [(1.0, 1.0, 1.0), (0.03, 0.466, 2284.0), (0.5, 2.0, 10.0)])
def test_cor_A3_is_joint_not_conditional(sig, s, n):
    formula = 0.25 - math.atan(math.sqrt(2) * sig / s * math.sqrt(n * n / (2 * n))) / (2 * math.pi)
    joint = err_joint_quadrature(sig, s, n, n)
    assert abs(joint - formula) < 1e-6
    # the conditional error rate P(delta = 1 | m1 < m2) is twice the printed value
    assert abs(joint / 0.5 - 2 * formula) < 1e-5


# ------------------------------------------------------------------ website example (Table 1)

MU, SIG, N_WEB = 0.68, 0.03, 100_000
S_WEB = math.sqrt(MU * (1 - MU))


def total_error(n):
    return 2 * (0.25 - math.atan(math.sqrt(2) * SIG / S_WEB * math.sqrt(n / 2)) / (2 * math.pi))


def test_website_table():
    k = n_star(SIG, S_WEB, N_WEB)
    assert round(k) == 2284
    n = 2284
    assert round(2 * n * MU) == 3106
    roll = (N_WEB - 2 * n) * (MU + SIG**2 / (SQPI * math.sqrt(SIG**2 + S_WEB**2 / n)))
    assert round(roll) == 66430
    assert round(100 * total_error(n), 1) == 10.0
    z = zq(0.975) + zq(0.8)
    d = 0.68 * 0.02
    n_ht = z**2 * 2 * S_WEB**2 / d**2
    assert round(n_ht) == 18468
    n_fpc = 2 * N_WEB * z**2 * S_WEB**2 / ((N_WEB - 1) * d**2 + 4 * S_WEB**2 * z**2)
    assert round(n_fpc) == 13487
    assert round(100 * total_error(18468), 1) == 3.6
    assert round(100 * total_error(13487), 1) == 4.2
    # d is the 25.1%-tile of |m1 - m2| ~ half-normal(sqrt 2 sigma)
    assert round(100 * (2 * Phi(d / (math.sqrt(2) * SIG)) - 1), 1) == 25.1


# ------------------------------------------------------------------ regret (Proposition A.4)


@pytest.mark.parametrize("sig", [0.001, 0.03, 0.3, 3.0])
@pytest.mark.parametrize("N", [1.0, 10.0, 1e3, 1e6])
def test_regret_bound_all_N(sig, N):
    s = 0.466
    k = n_star(sig, s, N)
    r = regret(0.68, sig, s, N, k)
    paper = N * sig / SQPI * (1 - sig / math.sqrt(sig**2 + s**2 / k)) + 2 * k * sig**2 / (
        SQPI * math.sqrt(sig**2 + s**2 / k)
    )
    assert abs(r - paper) < 1e-9 * max(1.0, abs(r))
    assert r <= 3 * s * math.sqrt(N) / SQPI + 1e-9


def test_regret_HT_lower_bound():
    sig, s, z, d = 0.03, 0.466, 2.8, 0.0136
    for N in [1e5, 1e6, 1e7]:
        n = z**2 * 2 * s**2 / d**2
        assert regret(0.68, sig, s, N, n) > N * sig / SQPI * d**2 / (4 * z**2 * sig**2 + 2 * d**2)
        n_fpc = 2 * N * z**2 * s**2 / ((N - 1) * d**2 + 4 * s**2 * z**2)
        lb = N * sig / SQPI / (2 * (4 * z**2 * sig**2 / d**2 + 1))
        assert regret(0.68, sig, s, N, n_fpc) > lb


def rel_regret(mu, sig, s, N):
    return regret(mu, sig, s, N, n_star(sig, s, N)) / (N * (mu + sig / SQPI))


def test_cor_A5_fails_at_mu_zero():
    s, N = 0.466, 1e4
    vals = [rel_regret(0.0, sig, s, N) for sig in [1e-1, 1e-2, 1e-3, 1e-4]]
    assert all(v < 1 for v in vals)
    assert vals == sorted(vals)  # increasing as sigma decreases
    assert vals[-1] > 0.99
    for sig in [1e-1, 1e-2, 1e-3]:
        assert rel_regret(0.0, sig, s, N) >= 1 - sig * math.sqrt(N) / s
    # with mu > 0 the limit at sigma -> 0 is 0
    assert rel_regret(0.68, 1e-6, s, N) < 1e-4


# ------------------------------------------------------------------ Beta-Binomial (Proposition B.1)


def beta_fn(a: int, b: int) -> F:
    return F(math.factorial(a - 1) * math.factorial(b - 1), math.factorial(a + b - 1))


def prior_pred(n, y, a, b) -> F:
    return math.comb(n, y) * beta_fn(a + y, b + n - y) / beta_fn(a, b)


def bb_true_roll(n1, n2, a, b, v1, v2) -> F:
    """Exact E[delta p1 v1 + (1 - delta) p2 v2] per roll customer, ties to treatment 1."""
    tot = F(0)
    for y1 in range(n1 + 1):
        for y2 in range(n2 + 1):
            pm1 = v1 * F(a + y1, a + b + n1)
            pm2 = v2 * F(a + y2, a + b + n2)
            # E[p1 1{y1}] = C(n1,y1) B(a+y1+1, b+n1-y1)/B(a,b), independent of arm 2
            e1 = math.comb(n1, y1) * beta_fn(a + y1 + 1, b + n1 - y1) / beta_fn(a, b)
            e2 = math.comb(n2, y2) * beta_fn(a + y2 + 1, b + n2 - y2) / beta_fn(a, b)
            p1 = prior_pred(n1, y1, a, b)
            p2 = prior_pred(n2, y2, a, b)
            if pm1 >= pm2:
                tot += v1 * e1 * p2
            else:
                tot += v2 * e2 * p1
    return tot


def bb_paper_roll(n1, n2, a, b, v1, v2, start: int) -> F:
    """Proposition B.1's display; the paper's outer sum starts at y2 = 1 (start = 1)."""
    tot = F(0)
    for y2 in range(start, n2 + 1):
        ratio = F(v2, v1) * F(a + b + n1, a + b + n2)
        yt = a * (ratio - 1) + y2 * ratio
        lo = max(0, math.ceil(yt))
        inner = F(0)
        for y1 in range(lo, n1 + 1):
            inner += prior_pred(n1, y1, a, b) * v1 * F(a + y1, a + b + n1)
        for y1 in range(0, min(lo, n1 + 1)):
            inner += prior_pred(n1, y1, a, b) * v2 * F(a + y2, a + b + n2)
        tot += prior_pred(n2, y2, a, b) * inner
    return tot


@pytest.mark.parametrize("n1,n2,a,b,v1,v2", [(3, 4, 2, 3, 1, 1), (5, 2, 1, 1, 2, 3), (4, 4, 3, 2, 1, 1)])
def test_prop_B1_outer_sum_must_start_at_zero(n1, n2, a, b, v1, v2):
    true = bb_true_roll(n1, n2, a, b, v1, v2)
    assert bb_paper_roll(n1, n2, a, b, v1, v2, start=0) == true
    assert bb_paper_roll(n1, n2, a, b, v1, v2, start=1) < true
    # test-stage profit (n1 v1 + n2 v2) a/(a+b)
    tst = sum(
        prior_pred(n1, y, a, b) * v1 * y for y in range(n1 + 1)
    ) + sum(prior_pred(n2, y, a, b) * v2 * y for y in range(n2 + 1))
    assert tst == (n1 * v1 + n2 * v2) * F(a, a + b)


# ------------------------------------------------------------------ incumbent/challenger (Prop C.1)


def inc_n(N, s, c, s1):
    R = math.sqrt(2 * c**2 * (c**2 + 1) * N * s1**2 + (2 * c**4 + 5 * c**2 + 2) * s**2)
    n1 = s * (R - c * s * (1 + 2 * c**2)) / (2 * (c**3 + c) * s1**2)
    n2 = s * (c * R - (c**2 + 2) * s) / (2 * c**2 * (c**2 + 1) * s1**2)
    return n1, n2


def inc_obj(N, s, c, s1, n1, n2):
    v = math.sqrt(s1**4 / (s1**2 + s**2 / n1) + c**4 * s1**4 / (c**2 * s1**2 + s**2 / n2))
    return (N - n1 - n2) * v / math.sqrt(2 * math.pi)


@pytest.mark.parametrize("N,s,c,s1", [(500, 1.0, 1.5, 0.3), (1000, 2.0, 2.0, 0.5), (200, 0.5, 1.2, 0.1)])
def test_prop_C1(N, s, c, s1):
    n1, n2 = inc_n(N, s, c, s1)
    assert n1 > 0 and n2 > n1
    assert abs((n2 - n1) - (c**2 - 1) * s**2 / (c**2 * s1**2)) < 1e-9
    h = 1e-5
    g1 = (inc_obj(N, s, c, s1, n1 + h, n2) - inc_obj(N, s, c, s1, n1 - h, n2)) / (2 * h)
    g2 = (inc_obj(N, s, c, s1, n1, n2 + h) - inc_obj(N, s, c, s1, n1, n2 - h)) / (2 * h)
    assert abs(g1) < 1e-6 and abs(g2) < 1e-6
    # global max on a grid
    best = inc_obj(N, s, c, s1, n1, n2)
    for i in range(1, 40):
        for j in range(1, 40):
            a, b = N / 2 * i / 40, N / 2 * j / 40
            if a + b < N:
                assert inc_obj(N, s, c, s1, a, b) <= best + 1e-12


def test_prop_C1_threshold():
    s, c, s1 = 1.0, 1.5, 0.3
    thr = (2 * c**4 - c**2 - 1) * s**2 / (c**2 * s1**2)
    assert inc_n(thr * 0.99, s, c, s1)[0] < 0 < inc_n(thr * 1.01, s, c, s1)[0]
    assert inc_n(thr * 0.5, s, c, s1)[1] > 0


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
