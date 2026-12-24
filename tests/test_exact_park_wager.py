# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-arithmetic mirror of `ExperimentLib/Papers/ParkWager/` and
`ExperimentLib/Statistics/DesignBased/AnonymousInterference/`.

Park & Wager, "Treatment effect estimation under convergent network interference"
(arXiv:2603.25032v2). Every check enumerates the Bernoulli(pi) design on a small graph in exact
rational arithmetic (`fractions.Fraction`), or evaluates closed-form moments.

Conventions follow the Lean files: `R_i = (treated neighbors of i) / max(1, deg i)`; HT is
`(1/n) sum_i (W_i/pi - (1 - W_i)/(1 - pi)) f_i(W_i, R_i)`; the ADE is
`(1/n) sum_i E[f_i(1, R_i) - f_i(0, R_i)]`; the linear term is `(1/n) sum_i psi_i (W_i - pi)` with
`psi_i = f_i(1, pi)/pi + f_i(0, pi)/(1 - pi) + sum_{j ~ i} (f_j'(1, pi) - f_j'(0, pi))/deg_j`.
"""

import itertools
import math
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------------------------
# graphs, the design and the estimators


def complete(n):
    return [[j for j in range(n) if j != i] for i in range(n)]


def half_graph(n):
    # i ~ j iff i + j >= n - 1 and i != j (0-based), as in `Gaps.halfGraph`
    return [[j for j in range(n) if j != i and i + j >= n - 1] for i in range(n)]


def random_graph(rng, n, p=F(1, 2)):
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < p:
                adj[i].add(j)
                adj[j].add(i)
    return [sorted(a) for a in adj]


def degc(N, i):
    return max(1, len(N[i]))


def share(N, z, i):
    return F(sum(z[j] for j in N[i]), degc(N, i))


def law(n, pi):
    for z in itertools.product((0, 1), repeat=n):
        w = F(1)
        for b in z:
            w *= pi if b else 1 - pi
        yield z, w


def E(n, pi, g):
    return sum(w * g(z) for z, w in law(n, pi))


def ht(N, f, pi, z):
    n = len(N)
    return sum((F(z[i]) / pi - F(1 - z[i]) / (1 - pi)) * f(i, z[i], share(N, z, i)) for i in range(n)) / n


def ade(N, f, pi):
    n = len(N)
    return E(n, pi, lambda z: sum(f(i, 1, share(N, z, i)) - f(i, 0, share(N, z, i)) for i in range(n)) / n)


def psi(N, f, df, pi, i):
    r = f(i, 1, pi) / pi + f(i, 0, pi) / (1 - pi)
    q = sum((df(j, 1, pi) - df(j, 0, pi)) / degc(N, j) for j in N[i])
    return r + q


def lin(N, f, df, pi, z):
    n = len(N)
    return sum(psi(N, f, df, pi, i) * (z[i] - pi) for i in range(n)) / n


# quadratic outcome functions: f_i(w, x) = a_iw + b_iw x + c_iw x^2 (class F on [0, 1])
def quad_outcomes(rng, n, with_coefs=False):
    co = {(i, w): [F(rng.randint(-3, 3), rng.randint(1, 3)) for _ in range(3)] for i in range(n) for w in (0, 1)}

    def f(i, w, x):
        a, b, c = co[(i, w)]
        return a + b * x + c * x * x

    def df(i, w, x):
        _, b, c = co[(i, w)]
        return b + 2 * c * x

    return (f, df, co) if with_coefs else (f, df)


# ---------------------------------------------------------------------------------------------
# unbiasedness and the exact decomposition (Setting.lean, Linearization.lean)


@pytest.mark.parametrize("seed", range(6))
def test_ht_unbiased(seed):
    """`htPW_unbiased`: E[HT] = ADE under Bernoulli(pi) with no self-loops."""
    rng = random.Random(seed)
    n = rng.randint(2, 6)
    N = random_graph(rng, n)
    f, _ = quad_outcomes(rng, n)
    pi = F(rng.randint(1, 4), 5)
    assert E(n, pi, lambda z: ht(N, f, pi, z)) == ade(N, f, pi)


def test_loop_ht_bias():
    """`loop_ht_bias`: with self-loops (Lemma 2 from L = 1) and f(w, x) = x, E[HT] = 1/n, ADE = 0."""
    for n in range(1, 6):
        for pi in (F(1, 3), F(1, 2), F(3, 4)):
            N = [list(range(n)) for _ in range(n)]  # every unit linked to every unit, itself included

            def sh(z, i, N=N):
                return F(sum(z[j] for j in N[i]), n)

            est = E(n, pi, lambda z, sh=sh: sum((F(z[i]) / pi - F(1 - z[i]) / (1 - pi)) * sh(z, i) for i in range(n)) / n)
            assert est == F(1, n)


@pytest.mark.parametrize("n", (2, 3, 5))
def test_loop_estimands(n):
    """Finding 2: with every self-loop and f(w, x) = x, the displayed estimand (share held fixed) is 0,
    while toggling W_i inside the share as well gives 1/n, which is E[HT]."""
    pi = F(1, 3)

    def sh(z):
        return F(sum(z), n)

    def f(w, x):
        return x

    displayed = sum(E(n, pi, lambda z: f(1, sh(z)) - f(0, sh(z))) for _ in range(n)) / n
    toggled = (
        sum(E(n, pi, lambda z, i=i: sh((*z[:i], 1, *z[i + 1 :])) - sh((*z[:i], 0, *z[i + 1 :]))) for i in range(n)) / n
    )
    est = E(n, pi, lambda z: sum((F(z[i]) / pi - F(1 - z[i]) / (1 - pi)) * f(z[i], sh(z)) for i in range(n)) / n)
    assert (displayed, toggled, est) == (0, F(1, n), F(1, n))


@pytest.mark.parametrize("seed", range(6))
def test_linear_term_mean_and_variance(seed):
    """`E_centeredLin`, `E_sq_lin`: E[lin] = 0, n E[lin^2] = pi(1 - pi)(1/n) sum psi^2."""
    rng = random.Random(100 + seed)
    n = rng.randint(2, 6)
    N = random_graph(rng, n)
    f, df = quad_outcomes(rng, n)
    pi = F(rng.randint(1, 4), 5)
    assert E(n, pi, lambda z: lin(N, f, df, pi, z)) == 0
    p = [psi(N, f, df, pi, i) for i in range(n)]
    assert n * E(n, pi, lambda z: lin(N, f, df, pi, z) ** 2) == pi * (1 - pi) * sum(x * x for x in p) / n


@pytest.mark.parametrize("seed", range(4))
def test_remainder_bound(seed):
    """`E_remHT_sq_le`: E[(HT - ADE - lin)^2] is at most the Efron-Stein bound."""
    rng = random.Random(200 + seed)
    n = rng.randint(3, 7)
    N = complete(n) if seed % 2 == 0 else random_graph(rng, n, F(3, 4))
    if any(len(a) == 0 for a in N):
        N = complete(n)
    f, df, coefs = quad_outcomes(rng, n, with_coefs=True)
    pi = F(rng.randint(1, 4), 5)
    tau = ade(N, f, pi)
    rem2 = E(n, pi, lambda z: (ht(N, f, pi, z) - tau - lin(N, f, df, pi, z)) ** 2)
    # ClassF constant: |f|, |f'|, |f''| <= C on [0, 1]; for a + b x + c x^2 take |a|+|b|+|c|, |b|+2|c|
    C = max(max(abs(a) + abs(b) + abs(c), abs(b) + 2 * abs(c)) for (a, b, c) in coefs.values())
    W = 1 / pi + 1 / (1 - pi)
    A = C * W
    K = C
    delta = min(len(a) for a in N)
    bound = F(4, n * n) * sum(
        (A * A + 4 * W * W * K * K) / delta + A * A * len(N[k]) / delta**2 + 10 * W * W * K * K * len(N[k]) ** 2 / delta**3
        for k in range(n)
    )
    assert rem2 <= bound


def test_witness_complete_graph():
    """`psi_complete_shareOutcome`, `tendstoInDistribution_htPW_complete`: on K_n with f(1, x) = x, f(0, x) = 0, pi = 1/2,
    psi_i = 2 and pi(1 - pi)(1/n) sum psi^2 = 1; n E[remainder^2] shrinks with n."""
    pi = F(1, 2)

    def f(i, w, x):
        return x if w else F(0)

    def df(i, w, x):
        return F(1) if w else F(0)

    prev = None
    for n in range(2, 10):
        N = complete(n)
        assert all(psi(N, f, df, pi, i) == 2 for i in range(n))
        assert pi * (1 - pi) * sum(psi(N, f, df, pi, i) ** 2 for i in range(n)) / n == 1
        tau = ade(N, f, pi)
        assert tau == F(1, 2)
        nrem = n * E(n, pi, lambda z, N=N, tau=tau: (ht(N, f, pi, z) - tau - lin(N, f, df, pi, z)) ** 2)
        if prev is not None and n >= 4:
            assert nrem < prev
        prev = nrem


# ---------------------------------------------------------------------------------------------
# degree conditions (Degrees.lean, Gaps.lean)


@pytest.mark.parametrize("n", range(2, 9))
def test_half_graph_degrees(n):
    """`halfGraph_first`, `halfGraph_last`: min degree 1, max degree n - 1, so Condition 3(b) fails."""
    N = half_graph(n)
    assert len(N[0]) == 1
    assert len(N[n - 1]) == n - 1
    assert all(i in N[j] for i in range(n) for j in N[i])


@pytest.mark.parametrize("seed", range(6))
def test_lemma10_moments(seed):
    """`sum_sq_le_of_sum_pow_four_le`, `sum_le_of_sum_pow_four_le` (Lemma 10 (d), (e)): sum d^4 <= C' n^5 rho^4 gives sum d^2 <= sqrt(C') n^3 rho^2 and
    sum d <= C'^(1/4) n^2 rho. Checked with C' = sum d^4 / (n^5 rho^4) (squared to stay rational)."""
    rng = random.Random(300 + seed)
    n = rng.randint(2, 9)
    N = random_graph(rng, n)
    d = [len(a) for a in N]
    rho = F(rng.randint(1, 4), 4)
    s4 = sum(F(x) ** 4 for x in d)
    Cp = s4 / (n**5 * rho**4)
    s2 = sum(F(x) ** 2 for x in d)
    s1 = sum(F(x) for x in d)
    assert s2**2 <= Cp * (n**3 * rho**2) ** 2
    assert s1**4 <= Cp * (n**2 * rho) ** 4


def test_eq_useful_is_an_equality():
    """`sum_gamma_eq`: sum_ij gamma_ij = sum_k deg_k^2, where the paper prints an inequality."""
    rng = random.Random(5)
    graphs = [[[1], [0, 2], [1]]] + [random_graph(rng, rng.randint(1, 8)) for _ in range(20)]
    for N in graphs:
        n = len(N)
        gamma = sum(len((set(N[i]) & set(N[j])) - {i, j}) for i in range(n) for j in range(n))
        assert gamma == sum(len(a) ** 2 for a in N)


def test_lemma10_clamped_degrees():
    """`interpret_of_conditions` (b), (c): once c n rho >= 1, Condition 3(b) makes max(1, deg) = deg.
    Below that size the clamp matters: an edgeless graph has clamped degrees 1."""
    for n in range(2, 12):
        N = complete(n)
        assert F(1, 2) * n >= 1
        assert [degc(N, i) for i in range(n)] == [len(a) for a in N]
        assert sum(degc(N, i) ** 4 for i in range(n)) <= n**5
    assert degc([[], []], 0) == 1


# ---------------------------------------------------------------------------------------------
# the cut norm (CutNorm.lean, Kernel.lean)


def subsets(n):
    return [[i for i in range(n) if m >> i & 1] for m in range(2**n)]


def cut_norm(M):
    n = len(M)
    best = F(0)
    for S in subsets(n):
        # for fixed S the best T takes the positive or the negative column sums
        col = [sum((M[i][j] for i in S), F(0)) for j in range(n)]
        best = max(best, sum(c for c in col if c > 0), -sum(c for c in col if c < 0))
    return best / n**2


def test_cut_norm_step_function():
    """`kernelCutNorm_stepFn`: sets that cut through cells, given by the shares s_i, t_j of the cells
    they cover, never beat unions of cells."""
    rng = random.Random(17)
    for _ in range(30):
        n = rng.randint(1, 5)
        M = [[F(rng.randint(-4, 4)) for _ in range(n)] for _ in range(n)]
        c = cut_norm(M)
        for _ in range(20):
            s = [F(rng.randint(0, 4), 4) for _ in range(n)]
            t = [F(rng.randint(0, 4), 4) for _ in range(n)]
            assert abs(sum(s[i] * t[j] * M[i][j] for i in range(n) for j in range(n))) / n**2 <= c


@pytest.mark.parametrize("n", range(2, 9))
def test_isolated_vertex_keeps_cut_norm_convergence(n):
    """`isolateFirst_breaks_minDeg`: K_n with one vertex isolated is within 1/n + 2(n - 1)/n^2 of the
    constant 1 in cut norm (Lemma 4 with k = n - 1), and has minimum degree 0."""
    M = [[F(int(i != j and i != 0 and j != 0)) - 1 for j in range(n)] for i in range(n)]
    assert cut_norm(M) <= F(1, n) + F(2 * (n - 1), n * n)


def test_dense_condition_3a():
    """Dense case: deg <= n gives sum deg^4 <= n^5 (Condition 3(a) with rho = 1, C' = 1)."""
    rng = random.Random(7)
    for _ in range(20):
        n = rng.randint(1, 9)
        N = random_graph(rng, n)
        assert sum(len(a) ** 4 for a in N) <= n**5


# ---------------------------------------------------------------------------------------------
# the limiting variances and the simulation (LimitVariance.lean, Section 5)


def test_vht_vhaj_comparison():
    """`vHT_sub_vHaj`, `vHaj_le_vHT_iff` on random finite laws, and `vHT_lt_vHaj_witness`."""
    rng = random.Random(11)
    for _ in range(50):
        k = rng.randint(1, 5)
        w = [F(rng.randint(1, 5)) for _ in range(k)]
        w = [x / sum(w) for x in w]
        R = [F(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(k)]
        Q = [F(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(k)]
        pi = F(rng.randint(1, 4), 5)
        ex = sum(p * (r + q) for p, r, q in zip(w, R, Q))
        eq = sum(p * q for p, q in zip(w, Q))
        vht = pi * (1 - pi) * sum(p * (r + q) ** 2 for p, r, q in zip(w, R, Q))
        var = sum(p * (r + q - ex) ** 2 for p, r, q in zip(w, R, Q))
        vhaj = pi * (1 - pi) * (var + eq**2)
        assert vht - vhaj == pi * (1 - pi) * (ex**2 - eq**2)
        assert (vhaj <= vht) == (eq**2 <= ex**2)
    # L = 1 and ell(t, w, x) = w (x - 1) at pi = 1/2: R = ell(1)/pi + ell(0)/(1 - pi), Q = ell'(1) - ell'(0)
    pi = F(1, 2)
    R, Q = (pi - 1) / pi + F(0) / (1 - pi), F(1) - F(0)
    assert (R, Q) == (-1, 1)
    assert pi * (1 - pi) * (R + Q) ** 2 == 0
    assert pi * (1 - pi) * (0 + Q**2) == F(1, 4)


def test_simulation_variances():
    """Section 5: R = 16U + 15, Q = -4 log(1 - U), U ~ Uniform(0, 1), pi = 1/2.
    Moments: E[U^k] = 1/(k+1), E[(-log(1-U))^k] = k!, E[U (-log(1-U))] = 3/4."""
    EU, EU2 = F(1, 2), F(1, 3)
    EL, EL2 = F(1), F(math.factorial(2))
    EUL = F(3, 4)
    ER = 16 * EU + 15
    EQ = 4 * EL
    ER2 = 256 * EU2 + 2 * 16 * 15 * EU + 225
    EQ2 = 16 * EL2
    ERQ = 4 * (16 * EUL + 15 * EL)
    assert ER + EQ == 27
    ES2 = ER2 + 2 * ERQ + EQ2
    assert ES2 - (ER + EQ) ** 2 == F(208, 3)
    assert ES2 == F(2395, 3)
    pi = F(1, 2)
    vht = pi * (1 - pi) * ES2
    vhaj = pi * (1 - pi) * (ES2 - (ER + EQ) ** 2 + EQ**2)
    assert vht == F(2395, 12)
    assert vhaj == F(64, 3)
    # the paper's table divides by n = 1000: HT is 0.19958..., printed as 0.199 (rounds to 0.200)
    assert round(float(vht / 1000), 3) == 0.200
    assert vht / 1000 == F(479, 2400)
    assert math.floor(vht / 1000 * 1000) == 199  # so 0.199 is also the truncation
    assert round(float(vhaj / 1000), 3) == 0.021
    # Cov(U, -log(1-U)) = 1/4
    assert EUL - EU * EL == F(1, 4)


def test_neg_log_moment_closed_form():
    """E[(-log(1-U))^k] = k! via the Gamma integral; check E[U L] = 3/4 by the series
    E[U L] = sum_{m>=1} 1/(m (m+2)) = 3/4 (telescoping)."""
    s = sum(F(1, m * (m + 2)) for m in range(1, 2000))
    assert abs(float(s) - 0.75) < 1e-3
    # exact telescoping: sum_{m=1}^M 1/(m(m+2)) = 3/4 - (2M+3)/(2(M+1)(M+2))
    for M in (1, 5, 40):
        assert sum(F(1, m * (m + 2)) for m in range(1, M + 1)) == F(3, 4) - F(2 * M + 3, 2 * (M + 1) * (M + 2))
