# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact checks for JRN-717 finding 3d: Ugander & Yin's paired design, ties uniformly at random.

Every ranking of each component and every order of equal-size clusters is enumerated, in rational
arithmetic. A = d_max + 1, b = max |B_2|, w_j = 2^-|S_j| 1[two clusters of S_j are paired].
"""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import factorial

import pytest


def ball(adj, i, r):
    b = {i}
    for _ in range(r):
        b |= {v for u in b for v in adj[u]}
    return b


@cache
def comp_law(n, edges):
    """Law of (cluster sizes, clusters met by each closed neighbourhood) of one component."""
    adj = {u: {u} for u in range(n)}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    law = {}
    for r in permutations(range(n)):
        lab = [max(adj[u], key=lambda v: r[v]) for u in range(n)]
        ls = sorted(set(lab))
        key = (tuple(lab.count(k) for k in ls),
               tuple(tuple(sorted({ls.index(lab[v]) for v in adj[u]})) for u in range(n)))
        law[key] = law.get(key, 0) + F(1, factorial(n))
    return adj, law


def orders(sizes):
    """All cluster orders, largest first, ties in uniformly random order."""
    blocks = [[c for c in range(len(sizes)) if sizes[c] == s]
              for s in sorted(set(sizes), reverse=True)]
    for ch in product(*(permutations(b) for b in blocks)):
        yield [c for b in ch for c in b]


def analyse(comps):
    n = sum(c[0] for c in comps)
    adj, off = {}, 0
    for k, e in comps:
        a, _ = comp_law(k, e)
        adj.update({u + off: {v + off for v in a[u]} for u in range(k)})
        off += k
    pi, ew, eu = [F(0)] * n, [F(0)] * n, [F(0)] * n
    joint = [[F(0)] * n for _ in range(n)]
    big_a = max(len(adj[u]) for u in range(n))
    b2 = max(len(ball(adj, u, 2)) for u in range(n))
    worst_w = F(0)
    for combo in product(*(comp_law(*c)[1].items() for c in comps)):
        w, sizes, s = F(1), [], []
        for (sz, met), pr in combo:
            w *= pr
            s += [{c + len(sizes) for c in m} for m in met]
            sizes += sz
        ords = list(orders(sizes))
        cond = F(0)
        for o in ords:
            q = w / len(ords)
            pairs = [{o[t], o[t + 1]} for t in range(0, len(o) - 1, 2)]

            def ok(x):
                return not any(p <= x for p in pairs)  # noqa: B023

            for i in range(n):
                u = F(1, 2 ** len(s[i]))
                eu[i] += q * u
                if ok(s[i]):
                    pi[i] += q * u
                else:
                    ew[i] += q * u
                    cond += u / len(ords)
                for j in range(n):
                    if ok(s[i] | s[j]):
                        joint[i][j] += q * F(1, 2 ** len(s[i] | s[j]))
        worst_w = max(worst_w, cond)
    return n, adj, big_a, b2, pi, ew, eu, joint, worst_w


PATH3 = (3, ((0, 1), (0, 2)))
EDGE = (2, ((0, 1),))
UNIT = (1, ())
PAW = (4, ((0, 1), (1, 2), (1, 3), (2, 3)))
PATH4 = (4, ((0, 1), (1, 2), (2, 3)))
STAR3 = (4, ((0, 1), (0, 2), (0, 3)))
CASES = [
    (PATH3, PATH3), (PATH3, PATH3, EDGE), (PATH3, PATH3, UNIT), (PAW, PATH3), (PAW, PAW),
    (PATH4, PATH3), (PATH4, PATH4), (STAR3, PATH3), (PAW, EDGE, UNIT), (PATH3, PATH3, PATH3),
    (PATH4, EDGE, EDGE),
]


@pytest.mark.parametrize("comps", CASES)
def test_bound(comps):
    n, adj, a, b, pi, ew, eu, joint, worst_w = analyse(comps)
    # step 2: given the clustering, sum_j E w_j <= (2A - 1) b / 4
    assert worst_w <= F((2 * a - 1) * b, 4)
    e = [ew[i] / pi[i] for i in range(n)]
    eps = F(a * b * b, n)
    assert sum(e) <= n * eps
    far = F(0)
    for i, j in product(range(n), repeat=2):
        assert pi[i] >= F(1, 2 * len(ball(adj, i, 2)))
        if j not in ball(adj, i, 4):
            # step 1: pi_ij <= E u_i E u_j = pi_i pi_j (1 + e_i)(1 + e_j)
            assert joint[i][j] <= eu[i] * eu[j]
            assert eu[i] * eu[j] == pi[i] * pi[j] * (1 + e[i]) * (1 + e[j])
            far += max(F(0), joint[i][j] / (pi[i] * pi[j]) - 1)
    printed = sum(F(len(ball(adj, i, 4))) / pi[i] for i in range(n)) / n**2
    # the largest variance over responses in {0, 1}^n (the variance is convex in y)
    best = F(0)
    for bits in range(1, 2**n):
        y = [i for i in range(n) if bits >> i & 1]
        v = sum(joint[i][j] / (pi[i] * pi[j]) - 1 for i in y for j in y) / n**2
        best = max(best, v)
    assert best <= printed + 2 * eps + eps * eps
    assert far <= n * n * (2 * eps + eps * eps)
    # the bound as printed also holds on every one of these small graphs
    assert best <= printed


@pytest.mark.parametrize("length", range(2, 8))
@pytest.mark.parametrize("offset", [0, 1])
def test_pair_probabilities(length, offset):
    """In a block of L equal clusters in uniform order: P(e paired) <= 1/(L - 1) <= 2/L, and
    P(e, e' both paired) <= 3/(L - 1)^2 for disjoint e, e'."""
    one = two = 0
    for o in permutations(range(length)):
        ps = [{o[t], o[t + 1]} for t in range(offset, length - 1, 2)]
        one += {0, 1} in ps
        two += {0, 1} in ps and {2, 3} in ps
    assert F(one, factorial(length)) <= F(1, length - 1) <= F(2, length)
    assert F(two, factorial(length)) <= F(3, (length - 1) ** 2)


def test_weight_constant():
    """2^-a C(a, 2) a_k-share: 2^-a (a - 1) <= 1/4 for every a >= 2, and a pair costs <= 1/4."""
    assert max(F(a - 1, 2**a) for a in range(2, 60)) == F(1, 4)


@pytest.mark.parametrize("a", range(2, 40))
def test_threshold(a):
    """At n = 4 A^18 (and beyond) the far excess is at most n, with b <= A^2, |B_4| <= A^4."""
    root = 2 * a**9
    for r in (root, 2 * root, 10 * root):
        excess = F(3, 2) * a**9 * r + F(9, 4) * a**10 + F(5, 2) * a**11
        assert excess <= r * r


def gadget_edges(x, h, quarter):
    """The gadget of finding 3d: z = 0, J = 1..g (J1 first), P after it; `quarter[p]` lists J_p."""
    g = 2 * x + h
    e = [(u, v) for u, v in combinations(range(1, g + 1), 2)]
    e += [(0, u) for u in range(1, x + 1)] + [(0, g + 1 + p) for p in range(h)]
    e += [(g + 1 + p, u) for p in range(h) for u in quarter[p]]
    return 1 + g + h, tuple(e)


@pytest.mark.parametrize("quarter", [((1, 4), (2, 5)), ((1,), (3,)), ((2, 3), (3, 6))])
def test_gadget_active(quarter):
    """x = 2, h = 2 (nine units, all 9! rankings): if z has the top draw and J's top beats P's,
    the clusters have sizes x + h + 1 and x + h and every unit of J meets both; and the event has
    probability (1/N)(g/(g + h))."""
    x, h, g = 2, 2, 6
    n, edges = gadget_edges(x, h, quarter)
    adj = {u: {u} for u in range(n)}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    count = 0
    # z on top; enumerate the ranks of the other units
    for r in permutations(range(n - 1)):
        rank = (n, *r)
        if max(rank[1 : g + 1]) < max(rank[g + 1 :]):
            continue
        count += 1
        lab = [max(adj[u], key=rank.__getitem__) for u in range(n)]
        assert sorted(lab.count(k) for k in set(lab)) == [x + h, x + h + 1]
        assert all(len({lab[v] for v in adj[j]}) == 2 for j in range(1, g + 1))
    assert F(count, factorial(n)) == F(1, n) * F(g, g + h)
