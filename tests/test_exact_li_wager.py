# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-arithmetic mirror of `ExperimentLib/Papers/LiWager/`.

Li & Wager, "Random graph asymptotics for treatment effect estimation under network interference"
(arXiv:2007.13302v6). Every check enumerates the Bernoulli(pi) design on a small graph in exact
rational arithmetic (`fractions.Fraction`), or evaluates a closed form.

Conventions follow the Lean files: `M_i` counts the treated neighbors of `i`, `N_i` is its degree
and `M_i / N_i` is `0` when `N_i = 0`; outcomes are `Y_i = f_i(W_i, M_i / N_i)` (Assumption 3).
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


def path3():
    return [[1], [0, 2], [1]]


def random_graph(rng, n, p=0.5, min_deg=0):
    while True:
        adj = [set() for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p:
                    adj[i].add(j)
                    adj[j].add(i)
        if all(len(a) >= min_deg for a in adj):
            return [sorted(a) for a in adj]


def assignments(n, pi):
    for w in itertools.product((0, 1), repeat=n):
        prob = F(1)
        for wi in w:
            prob *= pi if wi else 1 - pi
        yield w, prob


def E(n, pi, stat):
    return sum(prob * stat(w) for w, prob in assignments(n, pi))


def var(n, pi, stat):
    m = E(n, pi, stat)
    return E(n, pi, lambda w: (stat(w) - m) ** 2)


def M(N, w, i):
    return sum(w[j] for j in N[i])


def frac(N, w, i):
    return F(M(N, w, i), len(N[i])) if N[i] else F(0)


def u_ind(N, pi, y, w):
    n = len(N)
    return F(1, n) * sum(
        y(i, w) * (F(M(N, w, i)) / pi - F(len(N[i]) - M(N, w, i)) / (1 - pi)) for i in range(n)
    )


def u_tot(N, pi, y, w):
    n = len(N)
    return F(1, n) * sum(
        y(i, w)
        * (F(M(N, w, i) + w[i]) / pi - F(len(N[i]) - M(N, w, i) + 1 - w[i]) / (1 - pi))
        for i in range(n)
    )


def ht(N, pi, y, w):
    n = len(N)
    return F(1, n) * sum(y(i, w) * (F(w[i]) / pi - F(1 - w[i]) / (1 - pi)) for i in range(n))


def anon(N, f):
    return lambda i, w: f(i, w[i], frac(N, w, i))


def nbr_sum(N, b, i):
    return sum(b[j] for j in N[i])


# ---------------------------------------------------------------------------------------------
# Proposition 5 (`prop:unbiased_rate`)


def test_prop5_path_counterexample():
    """`lw_unbiased_rate_counterexample`: true 8/9, the proof's weight 16/9, the display 4/9."""
    N, pi, b = path3(), F(1, 2), [F(0), F(1), F(0)]
    v = var(3, pi, lambda w: u_ind(N, pi, lambda i, _w: b[i], w))
    assert v == F(8, 9)
    bn = [b[i] * len(N[i]) for i in range(3)]
    assert sum(x * x for x in bn) / (9 * pi * (1 - pi)) == F(16, 9)
    assert sum(x * x for x in bn) / 9 == F(4, 9)
    A = [nbr_sum(N, b, i) for i in range(3)]
    assert A == [1, 0, 1]
    assert v == sum(a * a for a in A) / (9 * pi * (1 - pi))


@pytest.mark.parametrize("pi", [F(1, 2), F(1, 3)])
@pytest.mark.parametrize("n", [2, 3, 4, 5, 6])
def test_prop5_complete_constant(n, pi):
    """`lw_var_uInd_complete`: Var = c^2 (n - 1)^2 / (n pi (1 - pi)) on K_n with Y = c."""
    c = F(3, 2)
    N = complete(n)
    v = var(n, pi, lambda w: u_ind(N, pi, lambda i, _w: c, w))
    assert v == c**2 * (n - 1) ** 2 / (n * pi * (1 - pi))


def test_prop5_complete_limit_differs():
    """`lw_unbiased_rate_complete_tendsto`, `lw_unbiased_rate_ne`: Var/n -> c^2/(pi(1-pi)) != c^2."""
    c, pi = F(1), F(1, 2)
    vals = [c**2 * (n - 1) ** 2 / (n * pi * (1 - pi)) / n for n in (10, 100, 10_000)]
    assert abs(float(vals[-1]) - float(c**2 / (pi * (1 - pi)))) < 1e-3
    assert c**2 / (pi * (1 - pi)) == 4 != c**2


@pytest.mark.parametrize("seed", range(5))
def test_prop5_relabel_and_linear_variance(seed):
    """`lw_sum_mul_nbrDev`, `lw_var_uInd_const`, `E_sq_sum_nbrDev_mul_eq`."""
    rng = random.Random(seed)
    n = 5
    N = random_graph(rng, n)
    pi = F(rng.choice([1, 2]), 3)
    b = [F(rng.randint(-3, 3)) for _ in range(n)]
    A = [nbr_sum(N, b, i) for i in range(n)]
    for w, _ in assignments(n, pi):
        lhs = sum(b[i] * (M(N, w, i) - pi * len(N[i])) for i in range(n))
        rhs = sum(A[i] * (w[i] - pi) for i in range(n))
        assert lhs == rhs
    v = var(n, pi, lambda w: u_ind(N, pi, lambda i, _w: b[i], w))
    assert v == sum(a * a for a in A) / (n * n * pi * (1 - pi))
    second = E(n, pi, lambda w: sum((M(N, w, i) - pi * len(N[i])) * b[i] for i in range(n)) ** 2)
    assert second == pi * (1 - pi) * sum(a * a for a in A)


# ---------------------------------------------------------------------------------------------
# §4.1 and eq. HT_unb


def poly_f(rng, n):
    coef = [[[F(rng.randint(-2, 2)) for _ in range(3)] for _ in range(2)] for _ in range(n)]
    return lambda i, wi, x: sum(coef[i][wi][k] * x**k for k in range(3))


@pytest.mark.parametrize("seed", range(4))
def test_sec41_unbiased(seed):
    """`lw_uTot_eq_ht_add_uInd`, `lw_ht_dir_unbiased`, `lw_unbiased_anon`."""
    rng = random.Random(seed)
    n = 5
    N = random_graph(rng, n)
    pi = F(1, 3)
    f = poly_f(rng, n)
    y = anon(N, f)
    for w, _ in assignments(n, pi):
        assert u_tot(N, pi, y, w) == ht(N, pi, y, w) + u_ind(N, pi, y, w)
    # direct effect: (1/n) sum_i E[f_i(1, M_i/N_i) - f_i(0, M_i/N_i)]
    tau_dir = F(1, n) * sum(
        E(n, pi, lambda w, i=i: f(i, 1, frac(N, w, i)) - f(i, 0, frac(N, w, i))) for i in range(n)
    )
    assert E(n, pi, lambda w: ht(N, pi, y, w)) == tau_dir

    # indirect effect: (1/n) sum_i sum_{j in N_i} E[Y_j(W_i = 1) - Y_j(W_i = 0)]
    def flip(w, i, v):
        w = list(w)
        w[i] = v
        return tuple(w)

    tau_ind = F(1, n) * sum(
        E(n, pi, lambda w, i=i, j=j: y(j, flip(w, i, 1)) - y(j, flip(w, i, 0)))
        for i in range(n)
        for j in N[i]
    )
    assert E(n, pi, lambda w: u_ind(N, pi, y, w)) == tau_ind


# ---------------------------------------------------------------------------------------------
# Lemma 2 and Theorem 4 (HT)


def lin_coef(N, f, df, pi, i):
    r = f(i, 1, pi) / pi + f(i, 0, pi) / (1 - pi)
    q = sum((df(j, 1, pi) - df(j, 0, pi)) / len(N[j]) for j in N[i])
    return r + q


@pytest.mark.parametrize("seed", range(4))
def test_lemma2_ht_bound(seed):
    """`E_htEst_remainder_sq_le`: E[(HT - tau - lin)^2] <= 4((A^2 + 4W^2C^2)/(n d) + (A^2 + 10W^2C^2) S/(n^2 d^3))."""
    rng = random.Random(seed)
    n = 6
    N = random_graph(rng, n, p=0.7, min_deg=1)
    pi = F(1, 2)
    a = [F(rng.randint(-2, 2), 2) for _ in range(n)]

    # f_i(1, x) = a_i x^2 / 2, f_i(0, x) = a_i x / 2: values, first and second derivatives <= 1/2
    def f(i, wi, x):
        return a[i] * x * x / 2 if wi else a[i] * x / 2

    def df(i, wi, x):
        return a[i] * x if wi else a[i] / 2

    C = F(1)
    y = anon(N, f)
    tau = F(1, n) * sum(
        E(n, pi, lambda w, i=i: f(i, 1, frac(N, w, i)) - f(i, 0, frac(N, w, i))) for i in range(n)
    )
    psi = [lin_coef(N, f, df, pi, i) for i in range(n)]

    def rem(w):
        lin = F(1, n) * sum(psi[i] * (w[i] - pi) for i in range(n))
        return ht(N, pi, y, w) - tau - lin

    lhs = E(n, pi, lambda w: rem(w) ** 2)
    W = 1 / pi + 1 / (1 - pi)
    A = C * W
    d = min(len(x) for x in N)
    S = sum(len(x) ** 2 for x in N)  # sum_{ij} gamma_ij
    bound = 4 * ((A**2 + 4 * W**2 * C**2) / (n * d) + (A**2 + 10 * W**2 * C**2) * S / (n**2 * d**3))
    assert lhs <= bound


@pytest.mark.parametrize("n", [3, 4, 5])
def test_theorem4_witness_psi(n):
    """`witness_htEst_clt`: on K_n, f(1, x) = x, f(0, x) = 0, pi = 1/2, R + Q = 2 and V = 1."""
    N, pi = complete(n), F(1, 2)

    def f(i, wi, x):
        return x if wi else F(0)

    def df(i, wi, x):
        return F(1) if wi else F(0)

    psi = [lin_coef(N, f, df, pi, i) for i in range(n)]
    assert psi == [2] * n
    assert pi * (1 - pi) * F(1, n) * sum(p * p for p in psi) == 1


# ---------------------------------------------------------------------------------------------
# Theorem 4's variance algebra, eq. CS_bound, Proposition 32


@pytest.mark.parametrize("seed", range(5))
def test_variance_algebra(seed):
    """`lw_hajek_var_eq`, `lw_hajek_le_ht_iff`, `lw_cs_bound`, `lw_var_identity`."""
    rng = random.Random(seed)
    m = 6
    R = [F(rng.randint(-5, 5)) for _ in range(m)]
    Q = [F(rng.randint(-5, 5)) for _ in range(m)]

    def mean(x):
        return sum(x) / m

    def v(x):
        mu = mean(x)
        return mean([(t - mu) ** 2 for t in x])

    def cov(x, z):
        return mean([(a - mean(x)) * (b - mean(z)) for a, b in zip(x, z)])

    RQ = [r + q for r, q in zip(R, Q)]
    haj = v(RQ) + mean(Q) ** 2
    assert haj == v(R) + 2 * cov(R, Q) + mean([q * q for q in Q])
    htv = mean([t * t for t in RQ])
    assert (haj <= htv) == (mean(Q) ** 2 <= mean(RQ) ** 2)
    V0, EQ2 = v(R), mean([q * q for q in Q])
    assert float(haj) <= float(V0) + 2 * math.sqrt(float(V0 * EQ2)) + float(EQ2) + 1e-12
    pi = F(rng.randint(1, 4), 5)
    f1 = [F(rng.randint(-5, 5)) for _ in range(m)]
    f0 = [F(rng.randint(-5, 5)) for _ in range(m)]
    lhs = pi * (1 - pi) * v([a / pi + b / (1 - pi) for a, b in zip(f1, f0)])
    lhs += v([a - b for a, b in zip(f1, f0)])
    assert lhs == v(f1) / pi + v(f0) / (1 - pi)


# ---------------------------------------------------------------------------------------------
# Examples 2 and 3


def ex_q(p, a0, a, com, phi):
    m = len(p)

    def G(c, d):
        return a0[c] * a0[d] + (a[c] * a[d] if com[c] == com[d] else 0)

    g = [sum(p[e] * G(d, e) for e in range(m)) for d in range(m)]
    return [sum(p[d] * G(c, d) * phi[d] / g[d] if g[d] else 0 for d in range(m)) for c in range(m)]


def ex_rhs(p, a0, a, com, phi):
    m = len(p)
    b0 = sum(p[e] * a0[e] for e in range(m))
    bk = {k: sum(p[e] * a[e] for e in range(m) if com[e] == k) for k in set(com)}
    phik = {k: sum(p[e] * phi[e] for e in range(m) if com[e] == k) for k in set(com)}
    t0 = sum(p[c] * a0[c] ** 2 for c in range(m)) / b0**2 * sum(p[d] * phi[d] for d in range(m)) ** 2
    t1 = sum(p[c] * a[c] ** 2 / bk[com[c]] ** 2 * phik[com[c]] ** 2 for c in range(m))
    return t0 + t1


def test_example2_counterexample():
    """`exQ_sq_bound_fails_of_neg_phi`: 1/2 E[Q^2] = 1/2 against a right-hand side of 0."""
    p, a0, a, com, phi = [F(1, 2)] * 2, [F(1), F(0)], [F(0), F(1)], [0, 0], [F(1), F(-1)]
    Q = ex_q(p, a0, a, com, phi)
    assert Q == [1, -1]
    assert F(1, 2) * sum(pc * q * q for pc, q in zip(p, Q)) == F(1, 2)
    assert ex_rhs(p, a0, a, com, phi) == 0


@pytest.mark.parametrize("seed", range(20))
def test_example2_bound_nonnegative_phi(seed):
    """`half_E_exQ_sq_le`: with phi >= 0 the bound holds."""
    rng = random.Random(seed)
    m = 5
    p = [F(rng.randint(1, 4)) for _ in range(m)]
    s = sum(p)
    p = [x / s for x in p]
    a0 = [F(rng.randint(1, 4), 4) for _ in range(m)]
    a = [F(rng.randint(1, 4), 4) for _ in range(m)]
    com = [rng.randint(0, 1) for _ in range(m)]
    phi = [F(rng.randint(0, 4)) for _ in range(m)]
    Q = ex_q(p, a0, a, com, phi)
    assert F(1, 2) * sum(pc * q * q for pc, q in zip(p, Q)) <= ex_rhs(p, a0, a, com, phi)


def test_example2_mixed_sign_fails_often():
    """Without phi >= 0 the bound fails on random positive loadings too."""
    rng = random.Random(0)
    fails = 0
    for _ in range(200):
        m = 4
        p = [F(1, m)] * m
        a0 = [F(rng.randint(1, 4), 4) for _ in range(m)]
        a = [F(rng.randint(1, 4), 4) for _ in range(m)]
        com = [0, 0, 1, 1]
        phi = [F(rng.randint(-4, 4)) for _ in range(m)]
        Q = ex_q(p, a0, a, com, phi)
        if F(1, 2) * sum(pc * q * q for pc, q in zip(p, Q)) > ex_rhs(p, a0, a, com, phi):
            fails += 1
    assert fails > 0


def star_q(eta, phi, u):
    """Example 3: G(u, v) = 1 if min(u, v) <= eta; Q(u) for phi constant on [0, eta] and (eta, 1]."""
    p_lo, p_hi = phi
    int_lo = eta * p_lo  # int_0^eta phi
    int_hi = (1 - eta) * p_hi  # int_eta^1 phi
    # g(v) = 1 for v <= eta, eta for v > eta
    return int_lo + int_hi / eta if u <= eta else int_lo


@pytest.mark.parametrize("phi", [(F(1), F(1)), (F(2), F(-1)), (F(0), F(3))])
def test_example3_star(phi):
    """Example 3: eta E[Q^2] -> (E phi)^2 as eta -> 0."""
    for eta in (F(1, 10**3), F(1, 10**5)):
        q_lo = star_q(eta, phi, eta / 2)
        q_hi = star_q(eta, phi, 1 - eta / 2)
        eq2 = eta * q_lo**2 + (1 - eta) * q_hi**2
        e_phi = eta * phi[0] + (1 - eta) * phi[1]
        assert abs(float(eta * eq2 - e_phi**2)) < 20 * float(eta) * (1 + float(e_phi) ** 2 + 10)


# ---------------------------------------------------------------------------------------------
# The sensitivity analysis (§5)


def test_sensitivity_constants():
    """eq. hyp_quant: 0.0098, 0.0129, 0.0042 with V0 = 4 * 473 * 0.099^2 (not 0.99^2)."""
    n, se = 473, 0.099
    V0 = 4 * n * se**2
    c0 = 0.25 * V0 / n
    c1 = 0.25 * 2 * math.sqrt(8 * V0) / n
    c2 = 0.25 * 8 / n
    assert round(c0, 4) == 0.0098
    assert round(c1, 4) == 0.0129
    assert round(c2, 4) == 0.0042
    # with the printed 0.99 the constants would be 100 times and 10 times larger
    assert round(0.25 * 4 * n * 0.99**2 / n, 4) == 0.9801


def test_sensitivity_interval():
    """The interference-robust interval (0.015, 0.464) and the Gaussian one (0.017, 0.405)."""
    tau, z, n, se = 0.211, 1.959963984540054, 473, 0.099
    V0 = 4 * n * se**2
    c0, c1, c2 = se**2, 0.5 * math.sqrt(8 * V0) / n, 2 / n

    def reject(t0):
        return (tau - t0) ** 2 >= z**2 * (c0 + c1 * abs(t0) + c2 * t0**2)

    def root(lo, hi):
        for _ in range(200):
            mid = (lo + hi) / 2
            if reject(lo) != reject(mid):
                hi = mid
            else:
                lo = mid
        return (lo + hi) / 2

    lower, upper = root(-1.0, tau), root(tau, 2.0)
    assert round(lower, 3) == 0.015
    assert round(upper, 3) == 0.464
    assert (round(tau - z * se, 3), round(tau + z * se, 3)) == (0.017, 0.405)


# ---------------------------------------------------------------------------------------------
# Proposition 14: the variance of the leading term


@pytest.mark.parametrize("seed", range(4))
def test_prop14_bilinear_variance(seed):
    """Var of pi_bar sum_{i<j} E_ij (W_i - pi)(W_j - pi)(al_i + al_j) + sum_i (W_i - pi) sum_j E_ij eta_j.

    Exact: pi_bar^2 sum_{i<j} E_ij (al_i + al_j)^2 + pi_bar sum_i (sum_j E_ij eta_j)^2, cross terms 0,
    with pi_bar = pi(1 - pi) and the bilinear form scaled by 1/pi_bar.
    """
    rng = random.Random(seed)
    n = 5
    N = random_graph(rng, n)
    pi = F(1, 3)
    pb = pi * (1 - pi)
    al = [F(rng.randint(-3, 3)) for _ in range(n)]
    et = [F(rng.randint(-3, 3)) for _ in range(n)]

    def stat(w):
        bil = sum(
            (w[i] - pi) * (w[j] - pi) * (al[i] + al[j]) for i in range(n) for j in N[i] if i < j
        )
        lin = sum((w[i] - pi) * sum(et[j] for j in N[i]) for i in range(n))
        return bil + lin

    v = var(n, pi, stat)
    expect = pb**2 * sum((al[i] + al[j]) ** 2 for i in range(n) for j in N[i] if i < j)
    expect += pb * sum(sum(et[j] for j in N[i]) ** 2 for i in range(n))
    assert v == expect


# ---------------------------------------------------------------------------------------------
# The proof of Theorem 4: the degree-fluctuation term (finding 3)
#
# With g(u) = E[G(u, U)] and phi = 1, the proof bounds the second moment of
#     T_1 = sum_{j != 1} E_1j (N_j - (n - 1) g(U_j)) / ((n - 1) g(U_j) N_j)
# by C B^2 / (n^2 rho^2). Witness: rho = 1, G(u, v) = a(u) a(v), a = 2/5 and 4/5 on the two halves
# of [0, 1], f(1, x) = x, f(0, x) = 0.


def degree_term_brute(n, a):
    """E[T_1^2] by enumerating the types and the graph."""
    pairs = list(itertools.combinations(range(n), 2))
    abar = sum(a) / 2
    total = F(0)
    for types in itertools.product((0, 1), repeat=n):
        g = [a[t] * abar for t in types]
        for edges in itertools.product((0, 1), repeat=len(pairs)):
            prob = F(1, 2**n)
            deg = [0] * n
            nb1 = []
            for (i, j), e in zip(pairs, edges):
                p = a[types[i]] * a[types[j]]
                prob *= p if e else 1 - p
                if e:
                    deg[i] += 1
                    deg[j] += 1
                    if i == 0:
                        nb1.append(j)
            t = sum((deg[j] - (n - 1) * g[j]) / ((n - 1) * g[j] * deg[j]) for j in nb1)
            total += prob * t * t
    return total


def convolve(p, q):
    out = [0 * p[0]] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return out


def binom_pmf(m, p):
    return [math.comb(m, k) * p**k * (1 - p) ** (m - k) for k in range(m + 1)]


def degree_term(n, a):
    """E[T_1^2] by conditioning on the types: units 1, 2, 3 and K, the number of the other n - 3
    units of the second type. Given the types, N_2 = 1 + E_23 + (independent sums)."""
    one = a[0] / a[0]
    abar = (a[0] + a[1]) / 2
    m = n - 3
    diag = cross = 0 * one
    for K in range(m + 1):
        pK = math.comb(m, K) * (one / 2) ** m
        pmf = [convolve(binom_pmf(m - K, a[t] * a[0]), binom_pmf(K, a[t] * a[1])) for t in (0, 1)]

        def w(t, e, power, pmf=pmf):
            g = a[t] * abar
            return sum(
                p * ((k + 1 + e - (n - 1) * g) / ((n - 1) * g * (k + 1 + e))) ** power
                for k, p in enumerate(pmf[t])
            )

        w1 = {(t, e): w(t, e, 1) for t in (0, 1) for e in (0, 1)}
        w2 = {(t, e): w(t, e, 2) for t in (0, 1) for e in (0, 1)}
        for i, j, k in itertools.product((0, 1), repeat=3):
            for e in (0, 1):
                pe = a[j] * a[k] if e else 1 - a[j] * a[k]
                base = pK / 8 * pe * a[i] * a[j]
                diag += base * w2[j, e]
                cross += base * a[i] * a[k] * w1[j, e] * w1[k, e]
    return (n - 1) * diag + (n - 1) * (n - 2) * cross


def degree_term_float(n, a):
    """`degree_term` in floating point, for large n."""
    np = pytest.importorskip("numpy")
    stats = pytest.importorskip("scipy.stats")
    a = np.array(a, dtype=float)
    g = a * a.mean()
    m = n - 3
    pK = stats.binom.pmf(np.arange(m + 1), m, 0.5)
    total = 0.0
    for K in np.flatnonzero(pK > 1e-13):
        w1, w2 = np.zeros((2, 2)), np.zeros((2, 2))
        for t in (0, 1):
            pmf = np.convolve(
                stats.binom.pmf(np.arange(m - K + 1), m - K, a[t] * a[0]),
                stats.binom.pmf(np.arange(K + 1), K, a[t] * a[1]),
            )
            for e in (0, 1):
                deg = np.arange(m + 1) + 1 + e
                x = (deg - (n - 1) * g[t]) / ((n - 1) * g[t] * deg)
                w1[t, e], w2[t, e] = pmf @ x, pmf @ x**2
        for i, j, k, e in itertools.product((0, 1), repeat=4):
            pe = a[j] * a[k] if e else 1 - a[j] * a[k]
            base = pK[K] / 8 * pe * a[i] * a[j]
            total += (n - 1) * base * w2[j, e]
            total += (n - 1) * (n - 2) * base * a[i] * a[k] * w1[j, e] * w1[k, e]
    return total


def test_theorem4_degree_term_formula():
    """The conditional formula agrees with enumerating every type vector and graph (exact)."""
    a = (F(2, 5), F(4, 5))
    assert degree_term(4, a) == degree_term_brute(4, a)
    assert abs(degree_term_float(12, (0.4, 0.8)) - float(degree_term(12, a))) < 1e-12


def test_theorem4_degree_term_is_order_one_over_n():
    """n E[T_1^2] -> E[a^2] Var(a) / abar^4 = 10/81, so E[T_1^2] is not O(1/n^2) as printed."""
    a = (F(2, 5), F(4, 5))
    ea, ea2 = sum(a) / 2, (a[0] ** 2 + a[1] ** 2) / 2
    limit = ea2 * (ea2 - ea**2) / ea**4
    assert limit == F(10, 81)
    vals = {n: n * degree_term_float(n, (0.4, 0.8)) for n in (200, 400, 800)}
    # the gap to the limit halves when n doubles
    gaps = [vals[n] - float(limit) for n in (200, 400, 800)]
    assert all(0 < g < 0.06 for g in gaps)
    assert 1.8 < gaps[0] / gaps[1] < 2.2 and 1.8 < gaps[1] / gaps[2] < 2.2
    # with a constant graphon the types do not matter and the printed order 1/n^2 holds
    flat = [n**2 * degree_term_float(n, (0.6, 0.6)) for n in (200, 400, 800)]
    assert max(flat) / min(flat) < 1.1


# ---------------------------------------------------------------------------------------------
# The proof of Lemma 2: the sixth summand (finding 5)


def common(N, i, j):
    return len(set(N[i]) & set(N[j]))


@pytest.mark.parametrize("m", [2, 5, 20])
def test_lemma2_sixth_term_chain(m):
    """K_{m,m} plus a disjoint edge: sum gamma^2 / min N^4 is m times sum gamma / min N^3, so no
    constant repairs the printed step; the termwise bound with N_i^2 N_j^2 holds."""
    N = [list(range(m, 2 * m))] * m + [list(range(m))] * m + [[2 * m + 1], [2 * m]]
    n = len(N)
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    mn = min(map(len, N))
    lhs = F(sum(common(N, i, j) ** 2 for i, j in pairs), mn**4)
    rhs = F(sum(common(N, i, j) for i, j in pairs), mn**3)
    assert mn == 1 and lhs == m * rhs
    good = sum(F(common(N, i, j) ** 2, len(N[i]) ** 2 * len(N[j]) ** 2) for i, j in pairs)
    assert good <= rhs


# ---------------------------------------------------------------------------------------------
# Proposition 5 for the total effect


@pytest.mark.parametrize("pi", [F(1, 2), F(1, 3)])
@pytest.mark.parametrize("n", [1, 2, 3, 5])
def test_prop5_total_complete_constant(n, pi):
    """`lw_unbiased_rate_complete_total_tendsto`: Var(tau^U_TOT) / n = c^2 / (pi(1 - pi)) on K_n."""
    c = F(3, 2)
    N = complete(n)
    v = var(n, pi, lambda w: u_tot(N, pi, lambda i, _w: c, w))
    assert v / n == c**2 / (pi * (1 - pi))
