"""Exact checks for Liu, Hu & Zhang (arXiv:2605.00534), the ego-cluster design.

Mirrors ExperimentLib/Papers/LiuHuZhang: the design moments behind Theorem 2's variances, the
Section 4.2 update formulas, the bounds in the text, and the Figure 1 example. All arithmetic is
exact (`Fraction`); design expectations enumerate every ego assignment.

Run: uv run -q --with pytest pytest tests/test_exact_liu_hu_zhang_ego_cluster.py -q
"""

from __future__ import annotations

import itertools
import random
from fractions import Fraction

import pytest

# ---------------------------------------------------------------- setting


def random_graph(n: int, rng: random.Random, p: float = 0.45) -> list[set[int]]:
    """A random graph on n units in which every unit has a neighbour."""
    while True:
        nbrs = [set() for _ in range(n)]
        for i, j in itertools.combinations(range(n), 2):
            if rng.random() < p:
                nbrs[i].add(j)
                nbrs[j].add(i)
        if all(nbrs):
            return nbrs


def random_partition(n: int, rng: random.Random) -> list[int]:
    k = rng.randint(1, n)
    e = [rng.randrange(k) for _ in range(n)]
    labels = sorted(set(e))
    return [labels.index(c) for c in e]


def ego_partition(nbrs: list[set[int]], rng: random.Random) -> tuple[list[int], list[int]]:
    """Algorithm-1-style partition: egos taken in random order with their unassigned neighbours."""
    n = len(nbrs)
    e = [-1] * n
    egos = []
    for u in rng.sample(range(n), n):
        if e[u] != -1:
            continue
        k = len(egos)
        egos.append(u)
        e[u] = k
        for v in nbrs[u]:
            if e[v] == -1 and rng.random() < 0.7:
                e[v] = k
    return e, egos


def R(nbrs, e, i, k):
    return Fraction(sum(1 for j in nbrs[i] if e[j] == k), len(nbrs[i]))


def n_clusters(e):
    return max(e) + 1


def loss(nbrs, e, i):
    return 1 - R(nbrs, e, i, e[i])


def rbar(nbrs, e):
    n = len(nbrs)
    return sum(loss(nbrs, e, i) for i in range(n)) / n


def q_out(nbrs, e, i):
    return sum(R(nbrs, e, i, k) ** 2 for k in range(n_clusters(e)) if k != e[i])


def b_n(nbrs, e):
    n = len(nbrs)
    rb = rbar(nbrs, e)
    return (sum(q_out(nbrs, e, i) for i in range(n)) / n
            + sum((loss(nbrs, e, i) - rb) ** 2 for i in range(n)) / n)


def rho(nbrs, e, z, i):
    return Fraction(sum(z[e[j]] for j in nbrs[i]), len(nbrs[i]))


def kset(nbrs, e, i):
    return {e[j] for j in nbrs[i] | {i}}


def dep_set(nbrs, e, i):
    return {j for j in range(len(nbrs)) if kset(nbrs, e, i) & kset(nbrs, e, j)}


def ball(nbrs, i, r):
    out = {i}
    for _ in range(r):
        out = out | {v for u in out for v in nbrs[u]}
    return out


CASES = []
_rng = random.Random(20261215)
for _ in range(60):
    _n = _rng.randint(2, 7)
    _g = random_graph(_n, _rng)
    CASES.append((_g, random_partition(_n, _rng)))
    CASES.append((_g, ego_partition(_g, _rng)[0]))

# ---------------------------------------------------------------- Theorem 2 variance algebra


def moments(nbrs, e):
    """Design limits m_TT, m_Trho, m_rhorho of the centred sample moments (Moments.lean)."""
    n = len(nbrs)
    K = n_clusters(e)
    assigns = list(itertools.product([0, 1], repeat=K))
    w = Fraction(1, len(assigns))

    def E(f):
        return sum(f(z) for z in assigns) * w

    ET = [E(lambda z, i=i: z[e[i]]) for i in range(n)]
    ER = [E(lambda z, i=i: rho(nbrs, e, z, i)) for i in range(n)]
    ETT = [E(lambda z, i=i: z[e[i]] ** 2) for i in range(n)]
    ETR = [E(lambda z, i=i: z[e[i]] * rho(nbrs, e, z, i)) for i in range(n)]
    ERR = [E(lambda z, i=i: rho(nbrs, e, z, i) ** 2) for i in range(n)]
    avg = lambda xs: sum(xs) / n  # noqa: E731
    mTT = avg(ETT) - avg(ET) ** 2
    mTR = avg(ETR) - avg(ET) * avg(ER)
    mRR = avg(ERR) - avg(ER) ** 2
    return mTT, mTR, mRR, ET, ER, ETR, ERR


@pytest.mark.parametrize("nbrs,e", CASES)
def test_unit_moments(nbrs, e):
    _, _, _, ET, ER, ETR, ERR = moments(nbrs, e)
    for i in range(len(nbrs)):
        r = loss(nbrs, e, i)
        assert ET[i] == Fraction(1, 2)
        assert ER[i] == Fraction(1, 2)
        assert ETR[i] == (1 - r) / 2 + r / 4
        s = sum(R(nbrs, e, i, k) ** 2 for k in range(n_clusters(e)))
        assert ERR[i] == s / 4 + Fraction(1, 4)


@pytest.mark.parametrize("nbrs,e", CASES)
def test_theorem_2_variances(nbrs, e):
    mTT, mTR, mRR, *_ = moments(nbrs, e)
    b = b_n(nbrs, e)
    rb = rbar(nbrs, e)
    assert mTT == Fraction(1, 4)
    assert mTR == (1 - rb) / 4
    det = mTT * mRR - mTR ** 2
    assert det == b / 16
    if b != 0:
        inv = [[mRR / det, -mTR / det], [-mTR / det, mTT / det]]
        assert inv[1][1] == 4 / b                                   # sigma_gamma^2 / sigma^2
        assert inv[0][0] + inv[0][1] + inv[1][0] + inv[1][1] == 4 * (rb ** 2 / b + 1)


# ---------------------------------------------------------------- bounds in the text


@pytest.mark.parametrize("nbrs,e", CASES)
def test_text_bounds(nbrs, e):
    n = len(nbrs)
    b = b_n(nbrs, e)
    rb = rbar(nbrs, e)
    rs = [loss(nbrs, e, i) for i in range(n)]
    assert all(0 <= r <= 1 for r in rs)
    var = sum((r - rb) ** 2 for r in rs) / n
    assert b <= sum(r * r for r in rs) / n + var
    assert b <= rb * (2 - rb) <= 2 * rb
    for i in range(n):
        assert rs[i] ** 2 <= (len(kset(nbrs, e, i)) - 1) * q_out(nbrs, e, i)
        assert q_out(nbrs, e, i) <= rs[i] ** 2


@pytest.mark.parametrize("nbrs,e", CASES[::2])
def test_complete_randomization(nbrs, e):
    n = len(nbrs)
    ident = list(range(n))
    assert all(loss(nbrs, ident, i) == 1 for i in range(n))
    assert b_n(nbrs, ident) == sum(Fraction(1, len(nbrs[i])) for i in range(n)) / n
    for i in range(n):
        for j in range(n):
            if i != j:
                common = any(j in nbrs[k] for k in nbrs[i])
                assert (j in dep_set(nbrs, ident, i)) == (j in nbrs[i] or common)


def test_dependency_sets():
    rng = random.Random(7)
    for _ in range(80):
        n = rng.randint(2, 9)
        nbrs = random_graph(n, rng, 0.35)
        e, _ = ego_partition(nbrs, rng)
        for i in range(n):
            d = dep_set(nbrs, e, i)
            assert i in d
            assert ball(nbrs, i, 2) <= d <= ball(nbrs, i, 4)


# ---------------------------------------------------------------- Section 4.2 updates


def test_alter_reassignment_formulas():
    rng = random.Random(11)
    checked = 0
    for _ in range(300):
        n = rng.randint(3, 8)
        nbrs = random_graph(n, rng)
        e = random_partition(n, rng)
        K = n_clusters(e)
        if K < 2:
            continue
        m = rng.randrange(n)
        k1 = e[m]
        k2 = rng.choice([k for k in range(K) if k != k1])
        e2 = list(e)
        e2[m] = k2
        for h in range(n):
            for k in range(K):
                expected = R(nbrs, e, h, k)
                if h in nbrs[m] and k == k1:
                    expected -= Fraction(1, len(nbrs[h]))
                if h in nbrs[m] and k == k2:
                    expected += Fraction(1, len(nbrs[h]))
                assert R(nbrs, e2, h, k) == expected
            if h in nbrs[m] and e[h] == k1:
                assert loss(nbrs, e2, h) == loss(nbrs, e, h) + Fraction(1, len(nbrs[h]))
            if h in nbrs[m] and e[h] == k2:
                assert loss(nbrs, e2, h) == loss(nbrs, e, h) - Fraction(1, len(nbrs[h]))
        Dm = len(nbrs[m])
        c1 = sum(1 for j in nbrs[m] if e[j] == k1)
        c2 = sum(1 for j in nbrs[m] if e[j] == k2)
        assert loss(nbrs, e2, m) == loss(nbrs, e, m) + Fraction(c1 - c2, Dm)
        rb, rb2 = rbar(nbrs, e), rbar(nbrs, e2)
        s1 = sum(Fraction(1, len(nbrs[h])) for h in nbrs[m] if e[h] == k1)
        s2 = sum(Fraction(1, len(nbrs[h])) for h in nbrs[m] if e[h] == k2)
        assert rb2 == rb + (s1 - s2 + Fraction(c1 - c2, Dm)) / n
        bsum = sum(Fraction(1, len(nbrs[h]) ** 2)
                   - (R(nbrs, e, h, k1) - R(nbrs, e, h, k2)) / len(nbrs[h])
                   for h in nbrs[m])
        assert b_n(nbrs, e2) == b_n(nbrs, e) + 2 * bsum / n + (1 - rb) ** 2 - (1 - rb2) ** 2
        checked += 1
    assert checked > 100


# ---------------------------------------------------------------- Figure 1

FIG1_EDGES = [(1, 2), (1, 3), (2, 3), (1, 4), (4, 5), (5, 6), (5, 7), (5, 8), (7, 10), (8, 9),
              (8, 11), (8, 12), (9, 12), (11, 12), (10, 13), (10, 14), (10, 15)]
FIG1_CLUSTERS = {1: [1, 2, 3], 2: [4, 5, 6, 7], 3: [8, 9, 11, 12], 4: [10, 13, 14, 15]}


def fig1():
    nbrs = [set() for _ in range(15)]
    for a, b in FIG1_EDGES:
        nbrs[a - 1].add(b - 1)
        nbrs[b - 1].add(a - 1)
    e = [0] * 15
    for k, units in FIG1_CLUSTERS.items():
        for u in units:
            e[u - 1] = k - 1
    return nbrs, e


def test_figure_1():
    nbrs, e = fig1()
    assert {k + 1 for k in kset(nbrs, e, 6)} == {2, 4}
    n1 = {j + 1 for j in dep_set(nbrs, e, 0)}
    assert n1 == {1, 2, 3, 4, 5, 6, 7, 8, 10}
    assert n1 - {1} == {2, 3, 4, 5, 6, 7, 8, 10}       # the printed N_1 omits unit 1
    assert b_n(nbrs, e) > 0
    # Each alter is a neighbour of its ego (egos 1, 5, 8, 10).
    egos = {0: 0, 1: 4, 2: 7, 3: 9}
    assert all(u == egos[e[u]] or u in nbrs[egos[e[u]]] for u in range(15))
