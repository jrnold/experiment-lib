# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/BojinovSimchiLeviZhao/`.

Bojinov, Simchi-Levi & Zhao (arXiv:2009.00148v4), design and analysis of switchback experiments.
Every check enumerates the assignment paths of a regular switchback design and computes in exact
rational arithmetic (`fractions.Fraction`).

Indexing follows the Lean files: periods are 0-indexed (`0, ..., T-1`; the paper's period `t` is
`t-1` here) and a regular switchback design is a set `R` of randomization points with `0 in R`.
`f(t) = max{u in R : u <= t}` is the determining randomization point and `W_t = coin[f(t)]`.
Potential outcomes satisfy `m`-carryover: `Y_t(w)` depends only on `w[t-m .. t]` (truncated at 0).

The Lean files are `Setting`, `Variance`, `Minimax`, `Optimal`, `Optimality`, `Counterexamples`,
`RandomizationTest`, and `CLT`.

Lean names: `pts` (the paper's `f^m_T(t)`), `tauHat`, `tau`, `covTerm` (Lemmas EC.3-EC.4 in one
formula), `phi` (`(T-m)^2` times the worst-case risk at fair coins, `B = 1`), `fStar` (Theorem 2).
"""

from __future__ import annotations

import random
from fractions import Fraction as F
from itertools import combinations, product

import pytest

# ---------------------------------------------------------------------------- designs


def f_of(R, T):
    out, cur = [], 0
    for t in range(T):
        if t in R:
            cur = t
        out.append(cur)
    return out


def paths(R, T, q):
    """All (probability, assignment path) pairs of the regular switchback design (R, q)."""
    pts = sorted(R)
    f = f_of(R, T)
    out = []
    for coins in product([0, 1], repeat=len(pts)):
        c = dict(zip(pts, coins))
        pr = F(1)
        for u in pts:
            pr *= q[u] if c[u] else 1 - q[u]
        out.append((pr, tuple(c[f[t]] for t in range(T))))
    return out


def window(t, p):
    return range(max(0, t - p), t + 1)


def pts_of(R, T, p, t):
    f = f_of(R, T)
    return frozenset(f[s] for s in window(t, p))


def prob_all(R, T, q, p, t, a):
    out = F(1)
    for u in pts_of(R, T, p, t):
        out *= q[u] if a else 1 - q[u]
    return out


# ---------------------------------------------------------------------------- outcomes


def random_outcomes(T, m, rng, B=10):
    """Potential outcomes Y[t][w] obeying m-carryover: a table on the window w[t-m..t]."""
    tables = []
    for t in range(T):
        L = len(window(t, m))
        tables.append({w: F(rng.randint(-B, B)) for w in product([0, 1], repeat=L)})

    def Y(t, w):
        return tables[t][tuple(w[s] for s in window(t, m))]

    return Y


def const_path(a, T):
    return tuple([a] * T)


def tau_hat(R, T, q, p, Y, w):
    tot = F(0)
    for t in range(p, T):
        win = [w[s] for s in window(t, p)]
        if all(x == 1 for x in win):
            tot += Y(t, w) / prob_all(R, T, q, p, t, 1)
        if all(x == 0 for x in win):
            tot -= Y(t, w) / prob_all(R, T, q, p, t, 0)
    return tot / (T - p)


def tau(T, p, Y):
    return sum(Y(t, const_path(1, T)) - Y(t, const_path(0, T)) for t in range(p, T)) / F(T - p)


def mean(R, T, q, g):
    return sum(pr * g(w) for pr, w in paths(R, T, q))


def risk(R, T, q, p, Y):
    tv = tau(T, p, Y)
    return mean(R, T, q, lambda w: (tau_hat(R, T, q, p, Y, w) - tv) ** 2)


def random_design(T, rng):
    R = {0} | {u for u in range(1, T) if rng.random() < 0.4}
    q = {u: F(rng.randint(1, 9), 10) for u in range(T)}
    return R, q


# ---------------------------------------------------------------------------- Lemmas EC.3-EC.4


def prod_q(S, q, a):
    out = F(1)
    for u in S:
        out *= q[u] if a else 1 - q[u]
    return out


def cov_term(R, T, q, p, t, t2, Y1, Y0):
    O = pts_of(R, T, p, t) & pts_of(R, T, p, t2)
    c1 = 1 / prod_q(O, q, 1) - 1
    c0 = 1 / prod_q(O, q, 0) - 1
    cross = (Y1[t] * Y0[t2] + Y0[t] * Y1[t2]) if O else 0
    return c1 * Y1[t] * Y1[t2] + c0 * Y0[t] * Y0[t2] + cross


def risk_formula(R, T, q, p, Y1, Y0):
    s = sum(cov_term(R, T, q, p, t, u, Y1, Y0) for t in range(p, T) for u in range(p, T))
    return s / F(T - p) ** 2


def g(j):
    return 0 if j == 0 else 2 ** (j + 1)


def phi(R, T, m):
    P = {t: pts_of(R, T, m, t) for t in range(T)}
    return sum(g(len(P[t] & P[u])) for t in range(m, T) for u in range(m, T))


def all_designs(T):
    for r in range(T):
        for c in combinations(range(1, T), r):
            yield frozenset((0,) + c)


def f_star_points(n, m):
    return frozenset([0] + [j * m for j in range(2, n - 1)])


# ============================================================================ tests


@pytest.mark.parametrize("seed", range(6))
def test_prop_1_unbiased(seed):
    """Proposition 1: E tauHat_p = tau_p for p >= m (p = m and p > m)."""
    rng = random.Random(seed)
    T, m = 5, rng.randint(0, 2)
    R, q = random_design(T, rng)
    Y = random_outcomes(T, m, rng)
    for p in range(m, T):
        assert mean(R, T, q, lambda w: tau_hat(R, T, q, p, Y, w)) == tau(T, p, Y)


def test_prop_1_fails_below_m():
    """Section 4.3: with p < m the HT estimator is biased for tau_p (p = 0, m = 1)."""
    T, m, p = 2, 1, 0
    R, q = frozenset({0, 1}), {0: F(1, 2), 1: F(1, 2)}

    def Y(t, w):
        return F(w[0]) if t == 1 else F(0)  # Y_2 depends only on the lagged treatment

    assert mean(R, T, q, lambda w: tau_hat(R, T, q, p, Y, w)) != tau(T, p, Y)


@pytest.mark.parametrize("seed", range(6))
def test_lemma_ec3_ec4_variance(seed):
    """Lemmas EC.3-EC.4 combined: (T-p)^2 Var tauHat = sum over (t,t') of covTerm."""
    rng = random.Random(100 + seed)
    T, m = 5, rng.randint(0, 2)
    R, q = random_design(T, rng)
    Y = random_outcomes(T, m, rng)
    Y1 = {t: Y(t, const_path(1, T)) for t in range(T)}
    Y0 = {t: Y(t, const_path(0, T)) for t in range(T)}
    assert risk(R, T, q, m, Y) == risk_formula(R, T, q, m, Y1, Y0)


@pytest.mark.parametrize("seed", range(6))
def test_lemma_1_adversary(seed):
    """Lemma 1: r(Y) <= r(Y+) for |Y| <= B."""
    rng = random.Random(200 + seed)
    T, m = 5, rng.randint(0, 2)
    R, q = random_design(T, rng)
    B = 3
    Yp = {t: F(B) for t in range(T)}
    top = risk_formula(R, T, q, m, Yp, Yp)
    Ym = {t: F(-B) for t in range(T)}
    assert risk_formula(R, T, q, m, Ym, Ym) == top
    for _ in range(20):
        Y1 = {t: F(rng.randint(-B, B)) for t in range(T)}
        Y0 = {t: F(rng.randint(-B, B)) for t in range(T)}
        assert risk_formula(R, T, q, m, Y1, Y0) <= top


@pytest.mark.parametrize("sign", [1, -1])
def test_lemma_ec5_ec6_pairs(sign):
    """Lemmas EC.5-EC.6: E[I_t I_t'] at Y = +-B by enumeration, for each pair t, t' >= m."""
    rng = random.Random(21)
    T, m, B = 5, 1, 3
    for fair in [False, True]:
        R, q = random_design(T, rng)
        if fair:
            q = {u: F(1, 2) for u in range(T)}

        def centred(t, w, R=R, q=q):
            win = [w[s] for s in window(t, m)]
            one = 1 / prob_all(R, T, q, m, t, 1) if all(win) else F(0)
            zero = 1 / prob_all(R, T, q, m, t, 0) if not any(win) else F(0)
            return sign * B * ((one - 1) - (zero - 1))

        for t in range(m, T):
            for u in range(m, T):
                O = pts_of(R, T, m, t) & pts_of(R, T, m, u)
                val = mean(R, T, q, lambda w: centred(t, w) * centred(u, w))
                want = (1 / prod_q(O, q, 1) + 1 / prod_q(O, q, 0)) * B**2 if O else 0
                assert val == want
                if fair:
                    assert val == g(len(O)) * B**2


def test_lemma_1_strictness_fails_m0():
    """Lemma 1's 'only two dominating strategies' fails for m = 0: T = 2, R = {0, 1}."""
    T, m = 2, 0
    R, q = frozenset({0, 1}), {0: F(1, 2), 1: F(1, 2)}
    Yp = {0: F(1), 1: F(1)}
    Yalt = {0: F(1), 1: F(-1)}  # neither Y+ nor Y-
    assert risk_formula(R, T, q, m, Yalt, Yalt) == risk_formula(R, T, q, m, Yp, Yp) == 2


def test_lemma_ec2():
    """Lemma EC.2: 1/prod q + 1/prod (1-q) >= 2^(n+1), equality iff all q = 1/2."""
    rng = random.Random(7)
    for _ in range(200):
        n = rng.randint(1, 4)
        qs = [F(rng.randint(1, 9), 10) for _ in range(n)]
        a = F(1)
        b = F(1)
        for x in qs:
            a *= x
            b *= 1 - x
        val = 1 / a + 1 / b
        assert val >= 2 ** (n + 1)
        assert (val == 2 ** (n + 1)) == all(x == F(1, 2) for x in qs)


@pytest.mark.parametrize("seed", range(6))
def test_theorem_1_fair_coins(seed):
    """Theorem 1: at Y+, the risk with any q is at least the risk with q = 1/2."""
    rng = random.Random(300 + seed)
    T, m = 6, rng.randint(0, 2)
    R, q = random_design(T, rng)
    half = {u: F(1, 2) for u in range(T)}
    Yp = {t: F(1) for t in range(T)}
    r_q = risk_formula(R, T, q, m, Yp, Yp)
    r_h = risk_formula(R, T, half, m, Yp, Yp)
    assert r_q >= r_h
    assert (r_q == r_h) == all(q[u] == F(1, 2) for u in R)
    assert r_h * (T - m) ** 2 == phi(R, T, m)


@pytest.mark.parametrize("m", [0, 1, 2, 3])
def test_theorem_2_lower_bound(m):
    """Theorem 2 (our proof): phi(R) >= 16 m (T - 2m) for every design, any T."""
    for T in range(m + 1, 13):
        best = min(phi(R, T, m) for R in all_designs(T))
        assert best >= 16 * m * (T - 2 * m)
        assert best >= 4 * (T - m)


@pytest.mark.parametrize("m,n", [(1, 4), (1, 7), (2, 4), (2, 5), (2, 6), (3, 4)])
def test_theorem_2_closed_form(m, n):
    """Theorem 2: for T = n m, n >= 4, T* = {1, 2m+1, ..., (n-2)m+1} is the unique optimum."""
    T = n * m
    star = f_star_points(n, m)
    assert phi(star, T, m) == 16 * m * (T - 2 * m) == 16 * m * m * (n - 2)
    vals = {R: phi(R, T, m) for R in all_designs(T)}
    best = min(vals.values())
    assert [R for R in vals if vals[R] == best] == [star]


def test_theorem_2_m0():
    """Theorem 2, m = 0: T* = {1, ..., T} with phi = 4T."""
    for T in range(1, 10):
        vals = {R: phi(R, T, 0) for R in all_designs(T)}
        assert min(vals.values()) == 4 * T == vals[frozenset(range(T))]


def test_example_8_little_carryover():
    """Example 8: for m = 1 the optimum is {1, 3, 4, ..., T-1}."""
    for T in range(4, 11):
        vals = {R: phi(R, T, 1) for R in all_designs(T)}
        best = min(vals.values())
        assert [sorted(x + 1 for x in R) for R in vals if vals[R] == best] == [
            [1] + list(range(3, T))
        ]


def subset_objective(R, T, m):
    t = [x + 1 for x in sorted(R)] + [T + 1]
    K = len(t) - 2
    s = 4 * sum((t[k + 1] - t[k]) ** 2 for k in range(K + 1))
    s += 8 * m * (t[K] - t[1]) + 4 * m * m * K - 4 * m * m
    s += 4 * sum(max(m - t[k + 1] + t[k], 0) ** 2 for k in range(1, K))
    return s


def structured(R, T, m):
    t = [x + 1 for x in sorted(R)] + [T + 1]
    K = len(t) - 2
    return t[1] >= m + 2 and t[K] <= T - m and all(t[k + 1] - t[k - 1] >= m for k in range(1, K + 1))


def test_lemma_ec9_risk_function():
    """Lemma EC.9: the closed-form risk holds on every structured design (T <= 12)."""
    count = 0
    for m in range(0, 4):
        for T in range(m + 2, 13):
            for R in all_designs(T):
                if len(R) >= 2 and structured(R, T, m):
                    assert subset_objective(R, T, m) == phi(R, T, m)
                    count += 1
    assert count > 1000


def test_lemma_ec7_theorem_2_short_horizon():
    """Lemma EC.7 and Theorem 2's subset-selection claim fail for T = 6, m = 2 with K >= 1."""
    T, m = 6, 2
    k_ge_1 = [R for R in all_designs(T) if len(R) >= 2]
    sat = [R for R in k_ge_1 if structured(R, T, m)]
    assert sat == [frozenset({0, 3})]  # {1, 4}: the only design satisfying EC.7
    assert phi(frozenset({0, 1}), T, m) == 68 < 72 == phi(frozenset({0, 3}), T, m)
    assert min(phi(R, T, m) for R in k_ge_1) == 68
    assert phi(frozenset({0}), T, m) == 64  # the excluded single-coin design is better still


def balanced(R, T):
    """The conclusion of Lemma EC.10."""
    t = sorted(R) + [T]
    d = [b - a for a, b in zip(t, t[1:])]
    inner = d[1:-1]
    return abs(d[0] - d[-1]) <= 1 and (not inner or max(inner) - min(inner) <= 1)


def test_lemma_ec10_short_horizon():
    """Lemma EC.10 fails at T = 6, m = 2 (K >= 1): every balanced design has phi >= 72 > 68."""
    vals = {R: phi(R, 6, 2) for R in all_designs(6) if len(R) >= 2}
    best = min(vals.values())
    assert sorted(sorted(R) for R in vals if vals[R] == best) == [[0, 1], [0, 5]]
    assert not any(balanced(R, 6) for R in vals if vals[R] == best)
    assert min(vals[R] for R in vals if balanced(R, 6)) == 72


def test_theorem_2_program_7_selects_the_wrong_design():
    """Theorem 2: at T = 6, m = 2, program (7) has the single minimizer {1, 4}, not optimal."""
    vals = {R: subset_objective(R, 6, 2) for R in all_designs(6) if len(R) >= 2}
    best = min(vals.values())
    assert best == 72 and [R for R in vals if vals[R] == best] == [frozenset({0, 3})]


def selected(T, m, max_k):
    """Program (7)'s minimizers with 1 <= K <= max_k."""
    ds = [frozenset((0,) + c) for r in range(1, max_k + 1) for c in combinations(range(1, T), r)]
    obj = {R: subset_objective(R, T, m) for R in ds}
    best = min(obj.values())
    return [R for R in ds if obj[R] == best]


def test_theorem_2_short_horizon_range():
    """Where program (7) fails: beyond 3m + 1, and not at 4m in the cases searched (K <= 3)."""
    for m in range(1, 8):
        for T in range(m + 2, 4 * m + 1):
            assert phi(frozenset({0, 1}), T, m) == 4 * (T - m) ** 2 + 4
    # m = 6, T = 20 = 3m + 2: {1, 2} beats the selected {1, 11}, 788 against 800
    assert selected(20, 6, 3) == [frozenset({0, 10})]
    assert phi(frozenset({0, 10}), 20, 6) == 800 > 788 == phi(frozenset({0, 1}), 20, 6)
    # the loss can be large: m = 5, T = 8
    ds = [R for R in all_designs(8) if len(R) >= 2]
    assert min(phi(R, 8, 5) for R in ds) == 40
    assert {phi(R, 8, 5) for R in selected(8, 5, 7)} == {72}


def test_theorem_2_program_7_from_4m():
    """For 4m <= T <= 12, every minimizer of program (7) over K >= 1 is optimal."""
    for m in range(1, 4):
        for T in range(4 * m, 13):
            ds = [R for R in all_designs(T) if len(R) >= 2]
            best = min(phi(R, T, m) for R in ds)
            obj = {R: subset_objective(R, T, m) for R in ds}
            low = min(obj.values())
            assert all(phi(R, T, m) == best for R in ds if obj[R] == low)


def test_lemma_ec8_middle_structure():
    """Lemma EC.8: every optimal design with K >= 1 has t_{k+1} - t_{k-1} >= m."""
    for m in range(1, 5):
        for T in range(m + 1, 12):
            vals = {R: phi(R, T, m) for R in all_designs(T) if len(R) >= 2}
            best = min(vals.values())
            for R in vals:
                if vals[R] == best:
                    t = sorted(R) + [T]
                    assert all(t[k + 1] - t[k - 1] >= m for k in range(1, len(R))), (m, T, R)


# ---------------------------------------------------------------------------- Section 4.2


def block_sums(T, m, n, Y1, Y0):
    A = [sum(Y1[t] for t in range((k + 1) * m, (k + 2) * m)) for k in range(n - 1)]
    Bs = [sum(Y0[t] for t in range((k + 1) * m, (k + 2) * m)) for k in range(n - 1)]
    return A, Bs


@pytest.mark.parametrize("m,n,seed", [(1, 4, 0), (1, 6, 1), (2, 4, 2), (2, 5, 3)])
def test_lemma_2_variance_and_corollary_1(m, n, seed):
    """Lemma 2 (exact variance under T*) and Corollary 1 (bound and unbiased estimator)."""
    rng = random.Random(400 + seed)
    T = n * m
    R = f_star_points(n, m)
    half = {u: F(1, 2) for u in range(T)}
    Y = random_outcomes(T, m, rng)
    Y1 = {t: Y(t, const_path(1, T)) for t in range(T)}
    Y0 = {t: Y(t, const_path(0, T)) for t in range(T)}
    A, Bs = block_sums(T, m, n, Y1, Y0)
    S = [A[k] + Bs[k] for k in range(n - 1)]
    v = (A[0] + Bs[0]) ** 2 + (A[n - 2] + Bs[n - 2]) ** 2
    v += sum(3 * A[k] ** 2 + 3 * Bs[k] ** 2 + 2 * A[k] * Bs[k] for k in range(1, n - 2))
    v += sum(2 * S[k] * S[k + 1] for k in range(n - 2))
    var = risk(R, T, half, m, Y)
    assert var == v / F(T - m) ** 2
    vu2 = 4 * (A[0] ** 2 + Bs[0] ** 2) + 4 * (A[n - 2] ** 2 + Bs[n - 2] ** 2)
    vu2 += sum(8 * (A[k] ** 2 + Bs[k] ** 2) for k in range(1, n - 2))
    assert var <= vu2 / F(T - m) ** 2

    def sigma2(w):
        ob = [sum(Y(t, w) for t in range((k + 1) * m, (k + 2) * m)) for k in range(n - 1)]
        s = 8 * ob[0] ** 2 + 8 * ob[n - 2] ** 2
        for k in range(1, n - 2):
            if w[k * m] == w[(k + 1) * m]:  # paper: W_{km+1} = W_{(k+1)m+1}
                s += 32 * ob[k] ** 2
        return s / F(T - m) ** 2

    assert mean(R, T, half, sigma2) == vu2 / F(T - m) ** 2


def variance_bounds(m, n, Y1, Y0):
    """(T-m)^2 times Var, V^U1 as printed, V^U1 with last coefficient 3, and V^U2."""
    A, Bs = block_sums(n * m, m, n, Y1, Y0)
    q = [A[k] ** 2 + Bs[k] ** 2 for k in range(n - 1)]
    S = [A[k] + Bs[k] for k in range(n - 1)]
    var = S[0] ** 2 + S[n - 2] ** 2
    var += sum(3 * q[k] + 2 * A[k] * Bs[k] for k in range(1, n - 2))
    var += sum(2 * S[k] * S[k + 1] for k in range(n - 2))
    cross = sum(2 * (A[k] * A[k + 1] + Bs[k] * Bs[k + 1]) for k in range(n - 2))
    u1 = 3 * q[0] + 6 * sum(q[1 : n - 2]) + 4 * q[n - 2] + cross
    u2 = 4 * q[0] + 8 * sum(q[1 : n - 2]) + 4 * q[n - 2]
    return var, u1, u1 - q[n - 2], u2


def test_corollary_1_printed_u1_exceeds_u2():
    """Corollary 1 proof: V^U1 <= V^U2 is false as printed (last coefficient 4 instead of 3)."""
    ones = {t: F(1) for t in range(4)}
    assert variance_bounds(1, 4, ones, ones) == (32, 34, 32, 32)
    rng = random.Random(11)
    for m, n in [(1, 4), (1, 7), (2, 5), (3, 4)]:
        for _ in range(200):
            Y1 = {t: F(rng.randint(-5, 5)) for t in range(n * m)}
            Y0 = {t: F(rng.randint(-5, 5)) for t in range(n * m)}
            var, u1, u1_fixed, u2 = variance_bounds(m, n, Y1, Y0)
            assert var <= u1_fixed <= u2  # the chain with coefficient 3
            assert var <= u1  # the printed V^U1 is still an upper bound


def test_theorem_3_summand_bound():
    """Theorem 3 proof: |X_{n,i}| can reach 4B/(n-1), not B/(n-1) (middle block, both coins 1)."""
    m, B, n = 1, F(1), 6
    # middle block k: Ibar_k = 3 Ybar(1) + Ybar(0) when both coins are 1; with Y = B this is 4 m B
    ibar = 3 * m * B + m * B
    assert ibar / ((n - 1) * m) == 4 * B / (n - 1)


@pytest.mark.parametrize("n", [4, 5, 7])
def test_theorem_3_unbounded_outcomes(n):
    """Theorem 3 without Assumption 3: with Y = n - 1 in period 2 only (m = 1), the estimator is
    +-2 with variance 4 >= 4/n, so the standardized estimator is +-1 for every n."""
    T, m = n, 1
    R = f_star_points(n, m)
    half = {u: F(1, 2) for u in range(T)}

    def Y(t, w):
        return F(n - 1) if t == 1 else F(0)

    assert tau(T, m, Y) == 0
    law = {}
    for pr, w in paths(R, T, half):
        v = tau_hat(R, T, half, m, Y, w)
        law[v] = law.get(v, 0) + pr
    assert law == {2: F(1, 2), -2: F(1, 2)}
    assert risk(R, T, half, m, Y) == 4


@pytest.mark.parametrize("m", [1, 2])
def test_theorem_3_fixed_factorial_sequence(m):
    """The same failure along one fixed sequence, Y_t = t!: the last block's share of the variance
    tends to 1, so the estimator tends to a random sign."""
    shares = []
    for n in range(4, 10):
        T = n * m
        Y = {}
        f = 1
        for t in range(T):
            f *= t + 1
            Y[t] = F(f)
        A, _ = block_sums(T, m, n, Y, Y)
        var = variance_bounds(m, n, Y, Y)[0]
        shares.append(4 * A[n - 2] ** 2 / var)
    assert all(a < b < 1 for a, b in zip(shares, shares[1:]))
    assert shares[-1] > F(3, 4)


# ---------------------------------------------------------------------------- Section 4.1


def fisher_rejection(R, T, m, y, level, strict):
    """Exact rejection probability of Algorithm 1 as I -> infinity, outcomes y fixed (sharp null)."""
    half = {u: F(1, 2) for u in range(T)}
    taus = [abs(tau_hat(R, T, half, m, lambda t, w: y[t], w)) for _, w in paths(R, T, half)]
    N = len(taus)
    ps = [F(sum(a > b if strict else a >= b for a in taus), N) for b in taus]
    return F(sum(p <= level for p in ps), N)


def test_algorithm_1_strict_inequality():
    """Algorithm 1: with '>' the test over-rejects a true sharp null; with '>=' it is valid."""
    rng = random.Random(1)
    for n, prob in [(4, F(1, 2)), (6, F(1, 8)), (8, F(1, 16))]:
        y = [F(rng.randint(1, 10**6), 1000) for _ in range(n)]
        R = f_star_points(n, 1)
        assert fisher_rejection(R, n, 1, y, F(1, 20), strict=True) == prob
        for level in [F(1, 20), F(1, 10), F(1, 4), F(1, 2), F(3, 4)]:
            assert fisher_rejection(R, n, 1, y, level, strict=False) <= level
    R = f_star_points(4, 1)
    # the Lean counterexample (Y = 1) and zero outcomes
    assert fisher_rejection(R, 4, 1, [F(1)] * 4, F(1, 20), strict=True) == F(1, 2)
    assert fisher_rejection(R, 4, 1, [F(0)] * 4, F(0), strict=True) == 1
    assert fisher_rejection(R, 4, 1, [F(0)] * 4, F(1, 20), strict=False) == 0


# ---------------------------------------------------------------------------- Section 4.3


def test_section_4_3_tau_p_ne_tau_m():
    """Section 4.3 and Corollary 2 proof: for p > m, tau_p = tau_m is false (m = 0, p = 1)."""
    T = 2

    def Y(t, w):
        return F(w[t]) * (1 if t == 0 else 2)

    assert tau(T, 0, Y) == F(3, 2)
    assert tau(T, 1, Y) == 2


def test_example_ec2_and_prop_ec1():
    """Example EC.2 (T = 4, m = 2, p = 1, R = {1, 3}) and Proposition EC.1's displays."""
    rng = random.Random(9)
    T, m, p = 4, 2, 1
    R, q = frozenset({0, 2}), {0: F(1, 2), 1: F(1, 2), 2: F(1, 2), 3: F(1, 2)}
    Y = random_outcomes(T, m, rng)

    def ht_t(t, w):
        win = [w[s] for s in window(t, p)]
        out = F(0)
        if all(x == 1 for x in win):
            out += Y(t, w) / prob_all(R, T, q, p, t, 1)
        if all(x == 0 for x in win):
            out -= Y(t, w) / prob_all(R, T, q, p, t, 0)
        return out

    # paper periods 2, 3, 4 are indices 1, 2, 3
    assert mean(R, T, q, lambda w: ht_t(1, w)) == Y(1, (1, 1, 0, 0)) - Y(1, (0, 0, 0, 0))
    assert mean(R, T, q, lambda w: ht_t(2, w)) == Y(2, (1, 1, 1, 0)) - Y(2, (0, 0, 0, 0))
    expect = F(1, 2) * (Y(3, (0, 1, 1, 1)) + Y(3, (0, 0, 1, 1)) - Y(3, (0, 0, 0, 0)) - Y(3, (0, 1, 0, 0)))
    assert mean(R, T, q, lambda w: ht_t(3, w)) == expect


def test_prop_ec1_not_conditionally_unbiased_for_tau_pm():
    """Proposition EC.1, the statement's words: E[HT_t | W_{t-m:t-p-1}] != tau^(m)_p term. The
    displays condition on W_{t-m:f(t-p)-1} instead and are right.

    Paper periods 1..5, R = {1, 3}, m = 3, p = 1, t = 5 (index 4). Given W_3 = 0 (index 2) the
    treated HT term is 0, but tau^(m)_p asks for Y_5(w_2, 0, 1, 1), a path the design never runs.
    """
    T, m, p, t = 5, 3, 1, 4
    R, q = frozenset({0, 2}), {u: F(1, 2) for u in range(T)}

    def Y(tt, w):
        # Y_5 = 7 if (w_3, w_4, w_5) = (0, 1, 1), else 0; other periods 0
        if tt != 4:
            return F(0)
        return F(7) if (w[2], w[3], w[4]) == (0, 1, 1) else F(0)

    cond = [(pr, w) for pr, w in paths(R, T, q) if (w[1], w[2]) == (1, 0)]
    tot = sum(pr for pr, _ in cond)

    def ht(w):
        win = [w[s] for s in window(t, p)]
        out = F(0)
        if all(x == 1 for x in win):
            out += Y(t, w) / prob_all(R, T, q, p, t, 1)
        if all(x == 0 for x in win):
            out -= Y(t, w) / prob_all(R, T, q, p, t, 0)
        return out

    cond_mean = sum(pr * ht(w) for pr, w in cond) / tot
    target = Y(t, (1, 1, 0, 1, 1)) - Y(t, (1, 1, 0, 0, 0))
    assert cond_mean == 0 and target == 7


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
