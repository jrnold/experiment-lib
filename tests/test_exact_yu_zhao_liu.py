"""Exact mirror of the Lean formalization of Yu, Zhao, and Liu (arXiv:2609.23284v1).

Every expectation is an exact finite sum over assignments z in {0,1}^n (Bernoulli(r)) and, where
a split is random, over fold labels s in {0,..,K-1}^n (unit-level splitting), in Fraction
arithmetic. Checks:

* Theorem 1 and Algorithm 1: neighborhood-excluded cross-fitting is unbiased for the direct,
  indirect, and global effects with an arbitrary nonlinear fit (`adjEst_unbiased`,
  `necf_unbiased`), while standard cross-fitting is biased (`standard_crossfit_biased`).
* Section 3.2: cluster-level splitting on the interference clusters needs no exclusion
  (`cluster_unbiased`).
* Theorem 4: the displayed coefficients are stationary points and minimizers of the exact
  variance, with no harm (`theorem_4_dir`, `theorem_4_ind`).
* Section 4.2: the CI-length-optimal direct coefficient minimizes E V_dense (`ci_optimal_dir`).
* Section 4.1: retention probabilities (1 - 1/K)^(n_i + 1) and (1 - 1/K)^(n~_i + 1).
* Section 3.2: the excluded-fraction bound C/(C+1) fails for C = 1/2 and holds for C >= 1.
"""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------- setting


def make_network(n, edges):
    """In-neighborhoods: N[i] = {j : j's treatment affects i}."""
    N = [set() for _ in range(n)]
    for j, i in edges:
        N[i].add(j)
    return N


def M(N, i):
    return {i} | N[i]


def out_nbhd(N, i):
    return {j for j in range(len(N)) if i in N[j]}


def second(N, i):
    return {j for j in range(len(N)) if j != i and M(N, i) & M(N, j)}


def make_outcomes(N, seed):
    """Potential outcomes satisfying neighborhood interference: Y_i is a table on z_{M_i}."""
    rng = random.Random(seed)
    tables = []
    for i in range(len(N)):
        Mi = sorted(M(N, i))
        tables.append(
            (
                Mi,
                {
                    k: F(rng.randint(-9, 9), rng.randint(1, 4))
                    for k in itertools.product((0, 1), repeat=len(Mi))
                },
            )
        )

    def y(i, z):
        Mi, t = tables[i]
        return t[tuple(z[j] for j in Mi)]

    return y


def bern_p(z, r):
    p = F(1)
    for b in z:
        p *= r if b else 1 - r
    return p


def assignments(n):
    return list(itertools.product((0, 1), repeat=n))


def E(fn, n, r):
    return sum(bern_p(z, r) * fn(z) for z in assignments(n))


def psi(z, j, r):
    return F(z[j]) / r - F(1 - z[j]) / (1 - r)


def omega(est, N, i, z, r):
    if est == "dir":
        return psi(z, i, r)
    if est == "ind":
        return sum(psi(z, j, r) for j in N[i])
    Mi = M(N, i)
    pt = r ** len(Mi)
    pc = (1 - r) ** len(Mi)
    return F(int(all(z[j] == 1 for j in Mi))) / pt - F(int(all(z[j] == 0 for j in Mi))) / pc


def cond_E(y, i, j, b, n, r):
    num = E(lambda z: F(int(z[j] == b)) * y(i, z), n, r)
    den = E(lambda z: F(int(z[j] == b)), n, r)
    return num / den


def tau(est, N, y, n, r):
    if est == "dir":
        return sum(cond_E(y, i, i, 1, n, r) - cond_E(y, i, i, 0, n, r) for i in range(n)) / n
    if est == "ind":
        return (
            sum(cond_E(y, i, j, 1, n, r) - cond_E(y, i, j, 0, n, r) for i in range(n) for j in N[i])
            / n
        )
    return sum(y(i, (1,) * n) - y(i, (0,) * n) for i in range(n)) / n


def excl(est, N, fold):
    out = set()
    for i in fold:
        out |= {i} | (out_nbhd(N, i) if est == "dir" else second(N, i))
    return out


def fit(train, N, y, z, x):
    """An arbitrary nonlinear fit using only training outcomes and their assignments."""
    if not train:
        return F(0)
    s = sum(y(i, z) for i in train)
    t = sum(z[j] for i in train for j in M(N, i))
    return (s * s + t) / (len(train) + 1) * x + s / 3


def adj_est(est, N, y, xs, s, z, r, K, train_rule):
    n = len(N)
    total = F(0)
    for k in range(K):
        fold = {i for i in range(n) if s[i] == k}
        train = train_rule(est, N, fold, s, k)
        for i in fold:
            total += omega(est, N, i, z, r) * (y(i, z) - fit(train, N, y, z, xs[i]))
    return total / n


def necf_rule(est, N, fold, s, k):
    return set(range(len(N))) - excl(est, N, fold)


def standard_rule(est, N, fold, s, k):
    return set(range(len(N))) - fold


def joint_E(est, N, y, xs, r, K, rule, splits):
    n = len(N)
    w = F(1, len(splits))
    return sum(w * E(lambda z, s=s: adj_est(est, N, y, xs, s, z, r, K, rule), n, r) for s in splits)


NET = make_network(5, [(0, 1), (1, 2), (3, 2), (2, 4), (4, 3)])
XS = [F(1), F(-2), F(3, 2), F(0), F(5)]
R = F(1, 3)


@pytest.mark.parametrize("est", ["dir", "ind", "gate"])
def test_theorem_1_necf_unbiased(est):
    n = len(NET)
    y = make_outcomes(NET, 7)
    splits = list(itertools.product(range(2), repeat=n))
    assert joint_E(est, NET, y, XS, R, 2, necf_rule, splits) == tau(est, NET, y, n, R)


@pytest.mark.parametrize("est", ["dir", "ind", "gate"])
def test_standard_crossfit_biased(est):
    n = len(NET)
    y = make_outcomes(NET, 7)
    splits = list(itertools.product(range(2), repeat=n))
    assert joint_E(est, NET, y, XS, R, 2, standard_rule, splits) != tau(est, NET, y, n, R)


def test_lean_counterexample_bias():
    N = make_network(2, [(0, 1)])

    def y(i, z):
        return F(int(i == 1 and z[0] == 1))

    def rule(est, N, fold, s, k):
        return {0, 1} - fold

    def fit_sum(train, z):
        return sum(y(i, z) for i in train)

    r = F(1, 2)
    s = (0, 1)
    val = E(
        lambda z: (
            sum(
                omega("dir", N, i, z, r) * (y(i, z) - fit_sum(rule("dir", N, {i}, s, s[i]), z))
                for i in range(2)
            )
            / 2
        ),
        2,
        r,
    )
    assert val == tau("dir", N, y, 2, r) - F(1, 2)


def test_cluster_split_partial_interference():
    # two clusters {0,1}, {2,3}; all edges within clusters
    N = make_network(4, [(0, 1), (1, 0), (2, 3)])
    y = make_outcomes(N, 3)
    xs = [F(1), F(2), F(-1), F(1, 2)]
    clus = [0, 0, 1, 1]
    splits = [tuple(sig[c] for c in clus) for sig in itertools.product(range(2), repeat=2)]
    for est in ("dir", "ind", "gate"):
        assert joint_E(est, N, y, xs, R, 2, standard_rule, splits) == tau(est, N, y, 4, R)


# ---------------------------------------------------------------------------- Theorem 4


def solve(A, b):
    """Exact Gaussian elimination."""
    m = len(A)
    Mx = [row[:] + [bi] for row, bi in zip(A, b, strict=True)]
    for c in range(m):
        p = next(i for i in range(c, m) if Mx[i][c] != 0)
        Mx[c], Mx[p] = Mx[p], Mx[c]
        for i in range(m):
            if i != c and Mx[i][c] != 0:
                f = Mx[i][c] / Mx[c][c]
                Mx[i] = [a - f * bb for a, bb in zip(Mx[i], Mx[c], strict=True)]
    return [Mx[i][m] / Mx[i][i] for i in range(m)]


def var(fn, n, r):
    mu = E(fn, n, r)
    return E(lambda z: (fn(z) - mu) ** 2, n, r)


XMAT = [[F(1), F(2)], [F(1), F(-1)], [F(1), F(0)], [F(1), F(3)], [F(1), F(1, 2)]]


def lr_var(est, N, y, beta, r):
    n = len(N)

    def fn(z):
        return (
            sum(
                omega(est, N, i, z, r)
                * (y(i, z) - sum(a * b for a, b in zip(XMAT[i], beta, strict=True)))
                for i in range(n)
            )
            / n
        )

    return var(fn, n, r)


def beta_v(est, N, y, r):
    n, d = len(N), len(XMAT[0])
    A = [[F(int(j in N[i])) for j in range(n)] for i in range(n)]
    if est == "dir":
        G = [[F(int(i == j)) for j in range(n)] for i in range(n)]
        coef = A
    else:
        G = [[sum(A[i][k] * A[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
        coef = [[F(int(j in second(N, i))) for j in range(n)] for i in range(n)]
    k = 1 / (r * (1 - r))
    Mm = [
        [
            k * sum(XMAT[i][a] * G[i][j] * XMAT[j][b] for i in range(n) for j in range(n))
            for b in range(d)
        ]
        for a in range(d)
    ]
    b = [F(0)] * d
    for i in range(n):
        e2 = E(lambda z, i=i: omega(est, N, i, z, r) ** 2 * y(i, z), n, r)
        for a in range(d):
            b[a] += e2 * XMAT[i][a]
        for j in range(n):
            if coef[i][j]:
                e = E(
                    lambda z, i=i, j=j: omega(est, N, i, z, r) * omega(est, N, j, z, r) * y(i, z),
                    n,
                    r,
                )
                for a in range(d):
                    b[a] += e * XMAT[j][a]
    return solve(Mm, b)


@pytest.mark.parametrize("est", ["dir", "ind"])
def test_theorem_4(est):
    y = make_outcomes(NET, 11)
    bs = beta_v(est, NET, y, R)
    v0 = lr_var(est, NET, y, bs, R)
    for e in ([F(1), F(0)], [F(0), F(1)], [F(1), F(-2)]):
        plus = lr_var(est, NET, y, [a + b for a, b in zip(bs, e, strict=True)], R)
        minus = lr_var(est, NET, y, [a - b for a, b in zip(bs, e, strict=True)], R)
        assert plus == minus  # gradient zero
        assert plus > v0  # strict minimum
    assert v0 <= lr_var(est, NET, y, [F(0), F(0)], R)  # no harm


def test_ci_optimal_dir():
    n = len(NET)
    y = make_outcomes(NET, 5)
    r = R

    def ev(beta):
        def fn(z):
            return (
                sum(
                    (y(i, z) - sum(a * b for a, b in zip(XMAT[i], beta, strict=True))) ** 2
                    * (F(z[i]) / r**2 + F(1 - z[i]) / (1 - r) ** 2)
                    for i in range(n)
                )
                / n**2
            )

        return E(fn, n, r)

    d = 2
    XtX = [[sum(XMAT[i][a] * XMAT[i][b] for i in range(n)) for b in range(d)] for a in range(d)]
    rhs = [
        sum(
            E(lambda z, i=i: ((1 - r) / r * z[i] + r / (1 - r) * (1 - z[i])) * y(i, z), n, r)
            * XMAT[i][a]
            for i in range(n)
        )
        for a in range(d)
    ]
    bs = solve(XtX, rhs)
    v0 = ev(bs)
    for e in ([F(1), F(0)], [F(0), F(1)]):
        p = ev([a + b for a, b in zip(bs, e, strict=True)])
        m = ev([a - b for a, b in zip(bs, e, strict=True)])
        assert p == m and p > v0


# ---------------------------------------------------------------------------- splitting


@pytest.mark.parametrize("K", [2, 3])
def test_retention(K):
    n = len(NET)
    splits = list(itertools.product(range(K), repeat=n))
    for est, deg in (("dir", lambda i: len(NET[i])), ("ind", lambda i: len(second(NET, i)))):
        for i in range(n):
            kept = sum(
                1 for s in splits if i not in excl(est, NET, {j for j in range(n) if s[j] == 0})
            )
            assert F(kept, len(splits)) == (1 - F(1, K)) ** (deg(i) + 1)


def excluded_fraction_enum(N, K, k=0):
    """Expected excluded fraction for the direct effect, by enumerating all unit-level splits."""
    n = len(N)
    splits = list(itertools.product(range(K), repeat=n))
    tot = sum(F(len(excl("dir", N, {j for j in range(n) if s[j] == k})), n) for s in splits)
    return tot / len(splits)


def test_choice_of_K_counterexample_and_repair():
    # edgeless graphs, C = 1/2: n rho_n = 0, K = max(2, ceil(1.5)) = 2, fraction 1/2 > 1/3
    C = F(1, 2)
    assert max(2, math.ceil((C + 1) * 1)) == 2
    for n in (1, 2, 3):
        N = make_network(n, [])
        assert excluded_fraction_enum(N, 2) == F(1, 2) > C / (C + 1)
    # with an edge, n rho_n is the average in-degree, so (iv) forces C >= 1
    n = len(NET)
    avg = F(sum(len(NET[i]) for i in range(n)), n)
    mx = max(len(NET[i]) for i in range(n))
    C_min = mx / avg
    assert avg > 0 and C_min >= 1
    # and the bound holds with the paper's K for the smallest admissible C
    for C in (C_min, C_min + 1):
        K = max(2, math.ceil((C + 1) * (1 + avg)))
        exact = sum(1 - (1 - F(1, K)) ** (len(NET[i]) + 1) for i in range(n)) / n
        assert exact <= C / (C + 1)
    assert (
        excluded_fraction_enum(NET, 3)
        == sum(1 - (1 - F(1, 3)) ** (len(NET[i]) + 1) for i in range(n)) / n
    )
