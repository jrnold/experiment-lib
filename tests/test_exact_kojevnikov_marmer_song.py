# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact mirror of the finite claims in `ExperimentLib/Papers/KojevnikovMarmerSong/`.

Kojevnikov, Marmer & Song (arXiv:1903.01059v6). Network counts are enumerated exactly on small
graphs (integers and `fractions.Fraction`).

Lean names: `ball`, `shell`, `outer`, `deltaShell`, `bigDelta`, `shellCount`, `dist3`, `dist4`,
`sumTriple_le` (triple count, factor 2), `sumQuad_le` (|H(s,m)| <= 4 sum outer^2),
`shellCount_le_cn` (Hoelder step, checked at alpha = 2), `deltaShell_zero_le_one`,
and the exponent examples behind the added CLT hypothesis `h2` of `clt` (4 < p < 6 only).

Checked here and by hand but not in Lean: that `h2` follows from Assumption 3.4 for p >= 6 (power
rates only), the need for the factor 2 in the triple count, and the disconnected-network
counterexample to Theorem 3.1 and Proposition 3.1 as printed.
"""

from __future__ import annotations

import random
from collections import deque
from fractions import Fraction as F
from itertools import product

import pytest


def distances(n: int, edges: list[tuple[int, int]]) -> list[list[int]]:
    """Shortest-path distances; disconnected pairs get distance n (larger than any path)."""
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    d = [[n] * n for _ in range(n)]
    for s in range(n):
        d[s][s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if d[s][v] == n:
                    d[s][v] = d[s][u] + 1
                    q.append(v)
    return d


def path(n):
    return [(i, i + 1) for i in range(n - 1)]


def ring(n):
    return [(i, (i + 1) % n) for i in range(n)]


def star(n):
    return [(0, i) for i in range(1, n)]


def random_graph(n, p, seed):
    rng = random.Random(seed)
    return [(a, b) for a in range(n) for b in range(a + 1, n) if rng.random() < p]


GRAPHS = [
    ("path6", 6, path(6)),
    ("ring7", 7, ring(7)),
    ("star6", 6, star(6)),
    ("rand8a", 8, random_graph(8, 0.3, 1)),
    ("rand8b", 8, random_graph(8, 0.45, 2)),
    ("rand7c", 7, random_graph(7, 0.2, 3)),
]


def ball(d, m, i):
    return [j for j in range(len(d)) if d[i][j] <= m]


def shell(d, s, i):
    return [k for k in range(len(d)) if d[i][k] == s]


def outer(d, m, s, i, k):
    """|N(i;m) minus N(k;s-1)| = #{j : d(i,j) <= m, d(k,j) >= s}."""
    return sum(1 for j in ball(d, m, i) if s <= d[k][j])


def shell_count(d, m, s, q):
    return sum(outer(d, m, s, i, k) ** q for i in range(len(d)) for k in shell(d, s, i))


def delta_shell(d, s, q):
    n = len(d)
    return F(sum(len(shell(d, s, i)) ** q for i in range(n)), n)


def big_delta(d, s, m, q):
    n = len(d)
    tot = 0
    for i in range(n):
        sh = shell(d, s, i)
        mx = max((outer(d, m, s, i, k) for k in sh), default=0)
        tot += mx**q
    return F(tot, n)


def triple_count(d, m, s):
    """#{(i,j,k) : j, k in N(i;m), d(k,{i,j}) = s} (the A_{n,2} sum of Lemma A.2)."""
    n = len(d)
    return sum(
        1
        for i in range(n)
        for j in ball(d, m, i)
        for k in ball(d, m, i)
        if min(d[i][k], d[j][k]) == s
    )


def quad_count(d, m, s):
    """|H_n(s,m)| = #{(i,j,k,l) : j in N(i;m), l in N(k;m), d({i,j},{k,l}) = s} (eq. (A.12))."""
    n = len(d)
    return sum(
        1
        for i in range(n)
        for j in ball(d, m, i)
        for k in range(n)
        for l in ball(d, m, k)
        if min(d[i][k], d[i][l], d[j][k], d[j][l]) == s
    )


CASES = [
    pytest.param(n, e, m, id=f"{name}-m{m}") for (name, n, e) in GRAPHS for m in (1, 2)
]
GRAPH_PARAMS = [pytest.param(n, e, id=name) for (name, n, e) in GRAPHS]


@pytest.mark.parametrize(("n", "edges", "m"), CASES)
def test_triple_count_with_factor_two(n, edges, m):
    """`sumTriple_le`: triple count <= 2 * sum_i sum_{k in shell} outer."""
    d = distances(n, edges)
    for s in range(n + 1):
        assert triple_count(d, m, s) <= 2 * shell_count(d, m, s, 1)


def test_triple_count_needs_factor_two():
    """The paper's display (no factor 2) undercounts the triples on some small graph."""
    found = []
    for name, n, edges in GRAPHS:
        d = distances(n, edges)
        for m in (1, 2):
            for s in range(n + 1):
                if triple_count(d, m, s) > shell_count(d, m, s, 1):
                    found.append((name, m, s))
    assert found, "expected a graph where the printed triple bound fails"
    # Path on 3 nodes, m = 2, s = 1: 10 triples, but the printed count gives 8.
    d = distances(3, path(3))
    assert triple_count(d, 2, 1) == 10
    assert shell_count(d, 2, 1, 1) == 8


@pytest.mark.parametrize(("n", "edges", "m"), CASES)
def test_quad_count(n, edges, m):
    """the count behind `sumQuad_le` / eq. (A.13): |H(s,m)| <= 4 sum_i sum_{k in shell} outer^2."""
    d = distances(n, edges)
    for s in range(n + 1):
        assert quad_count(d, m, s) <= 4 * shell_count(d, m, s, 2)


@pytest.mark.parametrize(("n", "edges", "m"), CASES)
def test_holder_step_alpha_two(n, edges, m):
    """`shellCount_le_cn` at alpha = 2, squared: SC^2 <= n^2 Delta(s,m;2q) delta(s;2)."""
    d = distances(n, edges)
    for s in range(n + 1):
        for q in (1, 2):
            sc = shell_count(d, m, s, q)
            assert F(sc) ** 2 <= n**2 * big_delta(d, s, m, 2 * q) * delta_shell(d, s, 2)


@pytest.mark.parametrize(("n", "edges"), GRAPH_PARAMS)
def test_delta_shell_zero(n, edges):
    """`deltaShell_zero_le_one`: a metric has delta(0) = 1."""
    d = distances(n, edges)
    assert delta_shell(d, 0, 1) == 1


@pytest.mark.parametrize("n", [3, 5, 8, 11])
def test_star_shell_sizes(n):
    """Section 3.1: for the star, delta(1) = 2(n-1)/n, delta(2) = (n-2)(n-1)/n, 0 beyond."""
    d = distances(n, star(n))
    assert delta_shell(d, 1, 1) == F(2 * (n - 1), n)
    assert delta_shell(d, 2, 1) == F((n - 2) * (n - 1), n)
    for s in range(3, n):
        assert delta_shell(d, s, 1) == 0


@pytest.mark.parametrize("n", [5, 6, 9, 12])
def test_ring_shell_sizes(n):
    """Section 3.1: for the ring, delta(s) <= 2."""
    d = distances(n, ring(n))
    for s in range(1, n):
        assert delta_shell(d, s, 1) <= 2


def test_lln_variance_bound_counts():
    """Theorem 3.1 proof: sum over ordered pairs at distance s >= 1 equals n * delta(s)."""
    for _, n, edges in GRAPHS:
        d = distances(n, edges)
        for s in range(1, n + 1):
            pairs = sum(1 for i, j in product(range(n), repeat=2) if d[i][j] == s)
            assert pairs == n * delta_shell(d, s, 1)


def test_added_clt_hypothesis_exponents():
    """Added hypothesis of `clt`: with p = 5, theta_m = n^-a, sigma = n^b, Assumption 3.4's
    n^2 theta^(1-1/p) / sigma -> 0 holds while the R_{n,2} term n^2 theta^(1-2/p) / sigma^2
    diverges (a = 43/20, b = 17/50). Exponents are compared exactly."""
    p, a, b = F(5), F(43, 20), F(17, 50)
    e1 = 2 - a * (1 - 1 / p) - b  # exponent of n^2 theta^(1-1/p) / sigma
    e2 = 2 - a * (1 - 2 / p) - 2 * b  # exponent of n^2 theta^(1-2/p) / sigma^2
    assert e1 < 0
    assert e2 > 0
    # With sigma >= c sqrt(n) (assumed in the text after Assumption 3.4, beside Condition ND, which
    # says nothing about sigma), e1 < 0 forces e2 < 0 for every p > 4:
    # e2 = e1 - b + a/p and a > (2 - b) / (1 - 1/p); check on a grid of exact rationals.
    for p in (F(9, 2), F(5), F(6), F(10)):
        for b in (F(1, 2), F(3, 5), F(1)):
            for k in range(1, 200):
                a = F(k, 20)
                e1 = 2 - a * (1 - 1 / p) - b
                e2 = 2 - a * (1 - 2 / p) - 2 * b
                if e1 < 0:
                    assert e2 < 0


def test_added_clt_hypothesis_only_needed_below_six():
    """With theta_m = n^-a and sigma = n^b, the k = 1, s = 0 term of Assumption 3.4 is at least
    n / sigma^3, so b > 1/3. For p >= 6, e1 < 0 then forces e2 < 0; for 4 < p < 6 it does not."""
    bs = [F(1, 3) + F(j, 300) for j in range(1, 100)]
    exps = [F(k, 40) for k in range(1, 200)]
    checked = 0
    for p in (F(6), F(13, 2), F(8), F(20)):
        for b in bs:
            for a in exps:
                e1 = 2 - a * (1 - 1 / p) - b
                if e1 < 0:
                    checked += 1
                    assert 2 - a * (1 - 2 / p) - 2 * b < 0
    assert checked > 0
    # Below 6, any b in (1/3, 2/p) leaves an interval of a with e1 < 0 < e2.
    for p in (F(41, 10), F(9, 2), F(5), F(11, 2), F(59, 10)):
        b = (F(1, 3) + 2 / p) / 2
        lo, hi = (2 - b) / (1 - 1 / p), (2 - 2 * b) / (1 - 2 / p)
        assert lo < hi
        a = (lo + hi) / 2
        assert 2 - a * (1 - 1 / p) - b < 0 < 2 - a * (1 - 2 / p) - 2 * b


def test_missing_rate_identity():
    """n^2 theta^(1-2/p) / sigma^2 = B^((p-2)/(p-1)) (n^2/sigma^p)^(1/(p-1)) with
    B = n^2 theta^(1-1/p) / sigma: compare the exponents of n, theta and sigma."""
    for p in (F(9, 2), F(5), F(6), F(10)):
        u, v = (p - 2) / (p - 1), 1 / (p - 1)
        assert 2 * u + 2 * v == 2
        assert (1 - 1 / p) * u == 1 - 2 / p
        assert -u - p * v == -2


@pytest.mark.parametrize("n", [1, 2, 5, 50])
def test_disconnected_network_counterexample(n):
    """Theorem 3.1 and Proposition 3.1 as printed, with d = infinity between disconnected nodes.

    Empty graph, Y_i = V for all i with V = +-1 with probability 1/2, theta = 1, C = 1. The shells
    at s >= 1 are empty, so the sum in Assumption 3.2 is 0, but the mean does not converge."""
    inf = float("inf")
    d = [[0 if i == j else inf for j in range(n)] for i in range(n)]
    assert all(d[i][k] != s for s in range(1, n + 1) for i in range(n) for k in range(n))
    means = [F(sum([v] * n), n) for v in (1, -1)]
    assert sum(means) == 0
    assert F(1, 2) * sum(abs(x) for x in means) == 1  # E|mean - E mean|
    assert F(1, 2) * sum(x**2 for x in means) == 1  # Var(mean of g(Y_i)), g = clip to [-1, 1]
    # psi-dependence: |Cov(f(V), g(V))| = |f(1)-f(-1)| |g(1)-g(-1)| / 4 <= |f|_inf |g|_inf.
    vals = [F(k, 3) for k in range(-3, 4)]
    for f1, f2, g1, g2 in product(vals, repeat=4):
        cov = (f1 * g1 + f2 * g2) / 2 - (f1 + f2) / 2 * (g1 + g2) / 2
        assert abs(cov) <= max(abs(f1), abs(f2)) * max(abs(g1), abs(g2))
