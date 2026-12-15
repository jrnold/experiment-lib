"""Exact mirror of the Lean checks for Cai, Zhang & Airoldi (arXiv:2312.04026v1).

Lean: ExperimentLib/Papers/CaiZhangAiroldi/. Note: docs/notes/cai-zhang-airoldi-proof-check.md.

Exact Fraction arithmetic throughout, except the Theorem 1 tail probabilities at n = 1000, which
use floating point.
"""

from __future__ import annotations

import itertools
import math
from fractions import Fraction as F

# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def mean(xs):
    return sum(xs, F(0)) / len(xs)


def pvar(xs):
    m = mean(xs)
    return sum(((x - m) ** 2 for x in xs), F(0)) / len(xs)


def pcov(xs, ys):
    mx, my = mean(xs), mean(ys)
    return sum(((x - mx) * (y - my) for x, y in zip(xs, ys)), F(0)) / len(xs)


def svar(xs):
    m = mean(xs)
    return sum(((x - m) ** 2 for x in xs), F(0)) / (len(xs) - 1)


def crd(n):
    """All assignments of exactly n/2 treated among n units (uniform)."""
    return [
        tuple(1 if i in s else 0 for i in range(n))
        for s in itertools.combinations(range(n), n // 2)
    ]


def solve(a, b):
    """Solve a x = b exactly by Gauss-Jordan; a square list of lists of Fractions."""
    n = len(a)
    m = [list(map(F, row)) + [F(v)] for row, v in zip(a, b)]
    for c in range(n):
        p = next(r for r in range(c, n) if m[r][c] != 0)
        m[c], m[p] = m[p], m[c]
        pv = m[c][c]
        m[c] = [x / pv for x in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return [m[r][n] for r in range(n)]


def det(a):
    n = len(a)
    if n == 1:
        return F(a[0][0])
    return sum(
        ((-1) ** j) * F(a[0][j]) * det([row[:j] + row[j + 1 :] for row in a[1:]])
        for j in range(n)
    )


def gram(x):
    k = len(x[0])
    return [[sum((r[i] * r[j] for r in x), F(0)) for j in range(k)] for i in range(k)]


def ols(x, y):
    xty = [sum((r[i] * yi for r, yi in zip(x, y)), F(0)) for i in range(len(x[0]))]
    return solve(gram(x), xty)


# ---------------------------------------------------------------------------
# Section 2.2 and the remark after (2): rho_I = Gamma Z_A
# ---------------------------------------------------------------------------

# a small graph: independent set {0, 1, 2}, auxiliary {3, 4, 5}
EDGES = {(0, 3), (0, 4), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4)}
NB = {i: {j for (a, b) in EDGES for j in (a, b) if i in (a, b) and j != i} for i in range(6)}
VI = [0, 1, 2]
VA = [3, 4, 5]


def rho(z, i):
    return F(sum(z[j] for j in NB[i]), len(NB[i])) if NB[i] else F(0)


def test_rho_eq_gamma_za():
    gamma = [[F(1, len(NB[i])) if j in NB[i] else F(0) for j in VA] for i in VI]
    for z in itertools.product((0, 1), repeat=6):
        za = [z[j] for j in VA]
        for row, i in zip(gamma, VI):
            assert rho(z, i) == sum((g * v for g, v in zip(row, za)), F(0))


def test_remark_eq_2():
    ones = [1] * 6
    zeros = [0] * 6
    assert all(rho(ones, i) == 1 for i in VI)
    assert all(rho(zeros, i) == 0 for i in VI)


# ---------------------------------------------------------------------------
# Theorem 2: direct effects under complete randomization of half of V_I
# ---------------------------------------------------------------------------


def tau_hat(y1, y0, z):
    n = len(z)
    return F(2, n) * sum(a * zi for a, zi in zip(y1, z)) - F(2, n) * sum(
        b * (1 - zi) for b, zi in zip(y0, z)
    )


def test_thm2_exact_mean_variance_and_bounds():
    n = 4
    rr = [F(0), F(1, 3), F(1, 2), F(1)]  # realized interference rho_I
    rho0 = F(1, 2)
    L = F(3)
    # Lipschitz outcomes: Y_i(z, r) = a(i, z) + L * c(i, z) * r with |c(i, z)| <= 1
    a1, a0 = [F(1), F(-2), F(5), F(0)], [F(2), F(0), F(1), F(-1)]
    c1, c0 = [F(1), F(-1), F(1, 2), F(0)], [F(-1, 3), F(1), F(1), F(-1)]

    def y(z, i, r):
        return (a1[i] + L * c1[i] * r) if z == 1 else (a0[i] + L * c0[i] * r)

    y1r = [y(1, i, rr[i]) for i in range(n)]
    y0r = [y(0, i, rr[i]) for i in range(n)]
    vals = [tau_hat(y1r, y0r, z) for z in crd(n)]
    e = mean(vals)
    v = mean([(t - e) ** 2 for t in vals])
    # exact mean and variance (E_tauHat, Var_tauHat)
    assert e == mean([a - b for a, b in zip(y1r, y0r)])
    assert v == svar([a + b for a, b in zip(y1r, y0r)]) / n
    # bias bound over V_I (direct_bias_le)
    d = sum(abs(r - rho0) for r in rr)
    tau_bar_i = mean([y(1, i, rho0) - y(0, i, rho0) for i in range(n)])
    assert abs(e - tau_bar_i) <= 2 * L / n * d
    # variance bound (direct_variance_le) with M = Y_max
    b = [y(1, i, rho0) + y(0, i, rho0) for i in range(n)]
    ymax = max(abs(x - mean(b)) for x in b)
    lhs = abs(v - svar(b) / n)
    rhs = F(4, n * (n - 1)) * (L * ymax * d + L**2 * d**2)
    assert lhs <= rhs


def test_thm2_population_counterexample():
    # path 0 - 1 - 2, V_I = {0, 2}, Z_1 = 0, target rho = 0, so Delta = 0
    y = {(i, b): (1 if (i == 1 and b == 0) else 0) for i in range(3) for b in (0, 1)}
    y1 = [F(y[(0, 1)]), F(y[(2, 1)])]
    y0 = [F(y[(0, 0)]), F(y[(2, 0)])]
    e = mean([tau_hat(y1, y0, z) for z in crd(2)])
    tau_pop = mean([F(y[(i, 1)] - y[(i, 0)]) for i in range(3)])
    assert e - tau_pop == F(1, 3)


# ---------------------------------------------------------------------------
# Theorems 3 and 4: OLS with fixed design and homoskedastic errors
# ---------------------------------------------------------------------------


def contrast_weights(x, v):
    """Weights c with v . beta_hat(y) = c . y, and Var = sigma^2 * |c|^2."""
    w = solve(gram(x), v)
    return [sum((r[k] * w[k] for k in range(len(w))), F(0)) for r in x]


def test_thm3_formula():
    rho_i = [F(0), F(1, 4), F(1, 2), F(1), F(1, 3)]
    n = len(rho_i)
    x = [[F(1), r] for r in rho_i]
    c = contrast_weights(x, [0, 1])
    # gammaHat_eq
    assert c == [(r - mean(rho_i)) / (n * pvar(rho_i)) for r in rho_i]
    # unbiased: c . (X b) = gamma
    alpha, gamma = F(7, 3), F(-2)
    assert sum((ci * (alpha + gamma * r) for ci, r in zip(c, rho_i)), F(0)) == gamma
    # Var / sigma^2 = |c|^2 = 1 / (n Var rho)
    assert sum((ci**2 for ci in c), F(0)) == 1 / (n * pvar(rho_i))


def test_thm3_given_outcomes_counterexample():
    for a, g in [(F(0), F(0)), (F(3), F(-1, 2))]:
        rho_i, eps = [F(0), F(1)], [F(0), F(1)]
        y = [a + g * r + e for r, e in zip(rho_i, eps)]
        assert ols([[F(1), r] for r in rho_i], y)[1] == g + 1


def test_thm3_constant_z_singular():
    x = [[F(1), F(1), r] for r in [F(0), F(1, 2), F(1)]]
    assert det(gram(x)) == 0


def thm4_var_ratio(z, r):
    s = pvar(z) * pvar(r) - pcov(z, r) ** 2
    return pvar([a - b for a, b in zip(z, r)]) / s


def test_thm4_formula_and_bound():
    cases = [
        ([0, 1, 0, 1, 1], [F(0), F(1, 4), F(1, 2), F(1), F(1, 3)]),
        ([1, 0, 1, 0], [F(1, 2), F(1, 2), F(0), F(1)]),
        ([0, 0, 1], [F(0), F(1, 2), F(1)]),
    ]
    for z, r in cases:
        z = [F(v) for v in z]
        n = len(z)
        x = [[F(1), a, b] for a, b in zip(z, r)]
        c = contrast_weights(x, [0, 1, 1])
        # tauTotalHat_eq
        s = pvar(z) * pvar(r) - pcov(z, r) ** 2
        mz, mr = mean(z), mean(r)
        assert c == [
            ((pvar(r) - pcov(z, r)) * (a - mz) + (pvar(z) - pcov(z, r)) * (b - mr)) / (n * s)
            for a, b in zip(z, r)
        ]
        # unbiased for beta + gamma
        al, be, ga = F(1), F(2), F(-5, 7)
        assert sum((ci * (al + be * a + ga * b) for ci, a, b in zip(c, z, r)), F(0)) == be + ga
        # variance formula and lower bound
        var = sum((ci**2 for ci in c), F(0))
        assert var == thm4_var_ratio(z, r) / n
        assert var >= 1 / (n * pvar(r))


def test_thm4_given_outcomes_counterexample():
    z, r, eps = [F(0), F(0), F(1)], [F(0), F(1, 2), F(1)], [F(0), F(0), F(1)]
    al, be, ga = F(2), F(-1), F(3)
    y = [al + be * a + ga * b + e for a, b, e in zip(z, r, eps)]
    est = ols([[F(1), a, b] for a, b in zip(z, r)], y)
    assert est[1] + est[2] == be + ga + 1


def test_thm4_bound_attained_binary():
    z, r = [F(0), F(0), F(1)], [F(0), F(1, 2), F(1)]
    assert (pvar(z), pvar(r), pcov(z, r)) == (F(2, 9), F(1, 6), F(1, 6))
    assert thm4_var_ratio(z, r) == 1 / pvar(r) == 6


def test_thm4_z_eq_rho_singular():
    r = [F(0), F(1, 2), F(1)]
    assert det(gram([[F(1), b, b] for b in r])) == 0


# ---------------------------------------------------------------------------
# Remark after (4): the objective is at most n_I / 4
# ---------------------------------------------------------------------------


def test_remark_eq_4():
    grid = [F(0), F(1, 3), F(1, 2), F(1)]
    for n in (2, 3, 4):
        best = max(n * pvar(list(x)) for x in itertools.product(grid, repeat=n))
        assert best <= F(n, 4)
        if n % 2 == 0:
            assert best == F(n, 4)
    assert 2 * pvar([F(0), F(0)]) == 0 < F(2, 4)
    # centering quadratic form equals the sum of squared deviations
    x = [F(1), F(1, 3), F(0), F(1, 2)]
    n = len(x)
    cx = [xi - sum(x, F(0)) / n for xi in x]
    assert sum((a * b for a, b in zip(x, cx)), F(0)) == n * pvar(x)


# ---------------------------------------------------------------------------
# Theorem 1: the greedy independent set on G(n, p)
# ---------------------------------------------------------------------------


def greedy_size_law_exact(n, p):
    """Exact law of |V_I| from Algorithm 1 on G(n, p), all graphs and choice sequences."""
    pairs = list(itertools.combinations(range(n), 2))
    law: dict[int, F] = {}

    def run(adj, remaining, prob, size):
        if not remaining:
            law[size] = law.get(size, F(0)) + prob
            return
        for i in remaining:
            nxt = frozenset(j for j in remaining if j != i and j not in adj[i])
            run(adj, nxt, prob / len(remaining), size + 1)

    for mask in range(1 << len(pairs)):
        adj = {i: set() for i in range(n)}
        k = 0
        for b, (i, j) in enumerate(pairs):
            if mask >> b & 1:
                adj[i].add(j)
                adj[j].add(i)
                k += 1
        run(adj, frozenset(range(n)), p**k * (1 - p) ** (len(pairs) - k), 0)
    return law


def chain_size_law_exact(n, p):
    """Law of the hitting time of 0 for X_{t+1} ~ Bin(X_t - 1, 1 - p), X_0 = n."""
    q = 1 - p
    law: dict[int, F] = {}
    states = {n: F(1)}
    t = 0
    while states:
        t += 1
        nxt: dict[int, F] = {}
        for x, pr in states.items():
            for k in range(x):
                w = pr * math.comb(x - 1, k) * q**k * p ** (x - 1 - k)
                if k == 0:
                    law[t] = law.get(t, F(0)) + w
                else:
                    nxt[k] = nxt.get(k, F(0)) + w
        states = nxt
    return law


def test_thm1_greedy_is_binomial_chain():
    for n, p in [(3, F(1, 3)), (4, F(2, 5))]:
        assert greedy_size_law_exact(n, p) == chain_size_law_exact(n, p)


def chain_tail(n, s, k):
    """P(T >= k) for the chain with p = s/n, in floating point."""
    q = 1 - s / n
    dist = [0.0] * (n + 1)
    dist[n] = 1.0
    for _ in range(k - 1):
        new = [0.0] * (n + 1)
        for x in range(1, n + 1):
            if dist[x] == 0.0:
                continue
            m = x - 1
            # binomial(m, q) pmf by recursion in log space
            for j in range(m + 1):
                lp = (
                    math.lgamma(m + 1)
                    - math.lgamma(j + 1)
                    - math.lgamma(m - j + 1)
                    + (j * math.log(q) if j else 0.0)
                    + ((m - j) * math.log1p(-q) if m - j else 0.0)
                )
                new[j] += dist[x] * math.exp(lp)
        dist = new
    return sum(dist[1:])


def test_thm1_fails_for_s_n_over_log_n():
    n = 1000
    s = n / math.log(n)
    k = math.ceil(n * math.log(s) / s)
    tail = chain_tail(n, s, k)
    # P(|V_I| >= n log s / s) is about 0.14 at n = 1000 and falls with n (note, finding 1)
    assert tail < 0.2
