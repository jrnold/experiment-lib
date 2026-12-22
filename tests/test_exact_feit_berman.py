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
`prop_A4_pi` (`Gaussian.lean`); `incCorner`, `nFPC_spec`, `popVar`, `diffVar` (`Optimality.lean`);
`postMean`, `printedPost`, `corrPost`, `errorPrinted`, `mean_abs_diff`, `pricing_not_indep`
(`RollStage.lean`).
"""

from __future__ import annotations

import math
import random
from fractions import Fraction as F
from itertools import permutations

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


def test_prop_C1_item1_fails_below_threshold():
    """c = 2, s = sigma_1 = 1, threshold 27/4: at N = 4 the printed n1* < 0 and the optimum is the
    corner (0, incCorner); at N = 1/10 the printed n2* exceeds N."""
    s, c, s1, N = 1.0, 2.0, 1.0, 4.0
    assert F(2 * 2**4 - 2**2 - 1, 2**2) == F(27, 4)
    n1, n2 = inc_n(N, s, c, s1)
    corner = s * (math.sqrt(8 * c**2 * s1**2 * N + 9 * s**2) - 3 * s) / (4 * c**2 * s1**2)
    assert abs(corner - (math.sqrt(137) - 3) / 16) < 1e-12
    assert n1 < -0.16 and abs(n2 - corner) > 0.03

    def val(a, b):
        return (N - a - b) * math.sqrt(info(s1, s, a) + info(c * s1, s, b))

    best = val(0, corner)
    assert val(0, n2) < best
    for i in range(81):
        for j in range(81 - i):
            assert val(N * i / 80, N * j / 80) <= best + 1e-12
    assert inc_n(0.1, s, c, s1)[1] > 0.1


# ------------------------------------------------------------------ footnote 2 (n_FPC)


def test_fpc_variance_exact():
    """{0,0,1,1}, one unit per arm: Var(difference) = 2/3 = 2 S^2/n over all 12 ordered pairs."""
    y = [F(0), F(0), F(1), F(1)]
    N = 4
    d = [y[i] - y[j] for i, j in permutations(range(N), 2)]
    var = sum(x * x for x in d) / len(d) - (sum(d) / len(d)) ** 2
    ss = sum((v - F(1, 2)) ** 2 for v in y)
    factor = F(N - 2, N - 1)
    assert var == F(2, 3) == 2 * ss / (N - 1)
    assert 2 * ss / N * factor == F(1, 3)  # s^2 with divisor N, the one n_FPC's factor goes with
    assert 2 * ss / (N - 1) * factor == F(4, 9)
    # n_FPC = 1 at d = 1 with z^2 = 3 (s^2 = 1/4) or z^2 = 9/4 (s^2 = 1/3), but z^2 Var != d^2
    for s2, z2 in [(F(1, 4), F(3)), (F(1, 3), F(9, 4))]:
        assert 2 * N * z2 * s2 / ((N - 1) + 4 * s2 * z2) == 1
        assert z2 * var != 1


@pytest.mark.parametrize("n", [1, 2, 3])
def test_fpc_variance_general_n(n):
    """Var(difference) = 2 S^2/n for other n too (all disjoint samples, constant effect)."""
    from itertools import combinations

    y = [F(v) for v in (0, 1, 1, 3, 7, 8)]
    N = len(y)
    mean = sum(y) / N
    S2 = sum((v - mean) ** 2 for v in y) / (N - 1)
    ds = []
    for a in combinations(range(N), n):
        rest = [i for i in range(N) if i not in a]
        for b in combinations(rest, n):
            ds.append(sum(y[i] for i in a) / n - sum(y[i] for i in b) / n)
    assert sum(ds) == 0
    assert sum(x * x for x in ds) / len(ds) == 2 * S2 / n


def test_fpc_power():
    """Power of the Eq. (1) test at the paper's n_FPC, when Var(difference) = 2 s^2/n."""

    def power(n, d, s):
        return Phi(d / math.sqrt(2 * s**2 / n) - zq(0.975))

    z = zq(0.975) + zq(0.8)
    assert abs(power(18468, 0.0136, S_WEB) - 0.80) < 0.001
    assert abs(power(13487, 0.0136, S_WEB) - 0.67) < 0.005
    # display example: s = 103.77, d from the paper's n_HT = 4,782,433
    d = z * 103.77 * math.sqrt(2 / 4_782_433)
    assert abs(d - 0.188) < 0.0005
    assert abs(power(452_673, d, 103.77) - 0.14) < 0.005


# ------------------------------------------------------------------ Eq. (8), Section 3, Section 4


def test_eq8_printed_rule_deploys_wrong_arm():
    """sigma = s = mu = 1, n = (1, 3), both test means 2."""

    def post(n, y):
        return (1 + n * y) / (1 + F(n))

    def printed(n, y):
        return (1 + y) / (1 + F(n))

    assert (post(1, 2), post(3, 2)) == (F(3, 2), F(7, 4))
    assert (printed(1, 2), printed(3, 2)) == (F(3, 2), F(3, 4))


def test_mean_abs_difference():
    """E|m1 - m2| = 2 sigma/sqrt(pi); the paper prints sqrt(2/pi) sigma (Section 5.1: 0.023)."""
    rng = random.Random(11)
    reps = 400_000
    sim = sum(abs(rng.gauss(0, 1) - rng.gauss(0, 1)) for _ in range(reps)) / reps
    assert abs(sim - 2 / SQPI) < 0.006
    assert round(2 * 0.03 / SQPI, 3) == 0.034
    assert round(math.sqrt(2 / math.pi) * 0.03, 3) in (0.023, 0.024)


def test_error_rate_unequal_arms():
    """Rule (8) at sigma = s = 1, n = (1, 3): 0.2098, below twice the printed value, 0.2180."""
    v = math.sqrt(info(1, 1, 1) + info(1, 1, 3))
    rate = 0.5 - math.asin(v / math.sqrt(2)) / math.pi
    doubled = 2 * (0.25 - math.atan(math.sqrt(2) * math.sqrt(3 / 4)) / (2 * math.pi))
    assert abs(rate - 0.2098) < 5e-5 and abs(doubled - 0.2180) < 5e-5
    # pick the winner attains the doubled value (quadrature)
    assert abs(2 * err_joint_quadrature(1.0, 1.0, 1.0, 3.0) - doubled) < 1e-5
    rng = random.Random(5)
    reps, bad8, badw = 400_000, 0, 0
    for _ in range(reps):
        m1, m2 = rng.gauss(0, 1), rng.gauss(0, 1)
        y1, y2 = m1 + rng.gauss(0, 1), m2 + rng.gauss(0, 1) / math.sqrt(3)
        bad8 += (y1 / 2 > 3 * y2 / 4) != (m1 > m2)
        badw += (y1 > y2) != (m1 > m2)
    assert abs(bad8 / reps - rate) < 0.003
    assert abs(badw / reps - doubled) < 0.003
    assert bad8 < badw


def test_pricing_covariance():
    """Arm means p a - p^2 m share m: Cov^2 = Var Var, so the correlation is 1."""
    p1, p2, var_m = F(2), F(3), F(1, 5)
    v1, v2, cov = p1**4 * var_m, p2**4 * var_m, p1**2 * p2**2 * var_m
    assert cov > 0 and cov**2 == v1 * v2


@pytest.mark.parametrize("s1,s2,mu2,expect", [(10.0, 1.0, 0.0, (39, 13)), (1.0, 1.0, -2.0, (22, 5))])
def test_section_4_1_challenger_not_always_larger(s1, s2, mu2, expect):
    """sigma = (1, 1.5), N = 1000: without mu1 = mu2 and s1 = s2 the incumbent can get more."""
    N, g1, g2 = 1000, 1.0, 1.5

    def total(n1, n2):
        v = math.sqrt(info(g1, s1, n1) + info(g2, s2, n2))
        return mu2 * n2 + (N - n1 - n2) * roll_value(0.0, mu2, v)

    best = max((total(a, b), a, b) for a in range(1, 121) for b in range(1, 121))
    assert best[1:] == expect


# ------------------------------------------------------------------ Bernoulli s and application numbers


def test_bernoulli_s():
    """s = mu(1 - mu) is the variance; s <= 1/2, so s = 0.25 is not conservative."""
    assert round(n_star(SIG, MU * (1 - MU), N_WEB)) == 1108
    assert round(n_star(SIG, 0.25, N_WEB)) == 1267
    assert round(n_star(SIG, 0.5, N_WEB)) == 2435


def test_display_numbers():
    s = 103.77
    assert abs(n_star(4.40, s, 1e6) - 11_391) < 25
    assert abs(n_star(2.20, s, 1e7) - 72_929) < 1  # the paper prints 234,361
    assert abs(n_star(2.20, s, 1e8) - 234_178) < 1


def test_catalog_share():
    """P(lift < 0.80): 34.6% with independent priors; 23.2% uses one arm's s.d. only."""
    lift = 30.06 - 19.39
    assert round(100 * Phi((0.80 - lift) / math.hypot(13.48, 20.97)), 1) == 34.6
    assert round(100 * Phi((0.80 - lift) / 13.48), 1) == 23.2


def test_catalog_response_sd_assignment():
    """With s = 87.69 for the control arm the optimum, from the rounded inputs, is about (574, 1922),
    near the text's (588 control, 1,884 treated); with Table 3's caption it is about (1142, 992)."""

    def total(n1, n2, s1, s2):
        v = math.sqrt(info(20.97, s1, n1) + info(13.48, s2, n2))
        return 19.39 * n1 + 30.06 * n2 + (1e5 - n1 - n2) * roll_value(19.39, 30.06, v)

    grid = [(a, b) for a in range(400, 2400, 20) for b in range(400, 2400, 20)]
    a, b = max(grid, key=lambda t: total(*t, 87.69, 179.36))
    assert abs(a - 574) <= 20 and abs(b - 1922) <= 20
    a, b = max(grid, key=lambda t: total(*t, 179.36, 87.69))
    assert abs(a - 1142) <= 20 and abs(b - 992) <= 20


def test_cor_A5_mu_positive_and_negative():
    """mu > 0: interior maximum on a grid; mu < 0: unbounded as sigma decreases to -mu sqrt(pi)."""
    s, N = 0.466, 1e4
    vals = [rel_regret(0.68, 10 ** (k / 10), s, N) for k in range(-60, 41)]
    top = max(range(len(vals)), key=vals.__getitem__)
    assert 0 < top < len(vals) - 1 and vals[0] < vals[top] / 10 and vals[-1] < vals[top] / 10
    mu = -0.5
    near = [rel_regret(mu, -mu * SQPI * (1 + 10.0**-k), s, N) for k in (2, 4, 6)]
    assert near[0] < near[1] < near[2] and near[2] > 1e3


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
