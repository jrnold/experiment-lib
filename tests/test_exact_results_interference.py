"""Exact checks for `TwoArmInterference.lean` and `DecayingInterference.lean` in `Results/`.

Every cluster assignment is enumerated in rational arithmetic. The formulas are written out here
again from the Lean statements, so a mistake in transcribing either one shows up.
"""

import itertools
import random
from fractions import Fraction as F

import pytest

PS = [F(1, 2), F(1, 3), F(3, 4)]


def design(K, p):
    for w in itertools.product((0, 1), repeat=K):
        pr = F(1)
        for x in w:
            pr *= p if x else 1 - p
        yield w, pr


def tau_hat(y, clus, w, p):
    n = len(clus)
    d = [w[c] for c in clus]
    return sum((y(i, d) / p if d[i] else -y(i, d) / (1 - p)) for i in range(n)) / n


def moments(y, clus, p):
    K = max(clus) + 1
    pairs = [(tau_hat(y, clus, w, p), pr) for w, pr in design(K, p)]
    m = sum(t * pr for t, pr in pairs)
    return m, sum((t - m) ** 2 * pr for t, pr in pairs)


def gate(y, n):
    return sum(y(i, [1] * n) - y(i, [0] * n) for i in range(n)) / F(n)


@pytest.mark.parametrize("p", PS)
@pytest.mark.parametrize("seed", range(3))
def test_two_arm_bias_and_variance(p, seed):
    rng = random.Random(seed)
    clus = [0, 0, 1, 1, 2, 3, 3]
    n, K = len(clus), 4

    def r():
        return F(rng.randint(-3, 3))

    a, t = [r() for _ in range(n)], [r() for _ in range(n)]
    B1 = [[r() for _ in range(n)] for _ in range(n)]
    B0 = [[r() for _ in range(n)] for _ in range(n)]

    def y(i, d):
        B = B1 if d[i] else B0
        return a[i] + t[i] * d[i] + sum(B[i][j] * d[j] for j in range(n))

    def cut(B, i):
        return sum(B[i][j] for j in range(n) if clus[j] != clus[i])

    def own(B, i):
        return sum(B[i][j] for j in range(n) if clus[j] == clus[i])

    mean, var = moments(y, clus, p)
    assert (
        mean - gate(y, n)
        == -sum((1 - p) * cut(B1, i) + p * cut(B0, i) for i in range(n)) / n
    )

    m1 = [a[i] + t[i] + own(B1, i) + p * cut(B1, i) for i in range(n)]
    m0 = [a[i] + p * cut(B0, i) for i in range(n)]
    first = F(0)
    for c in range(K):
        level = sum(m1[i] / p + m0[i] / (1 - p) for i in range(n) if clus[i] == c)
        spill = sum(
            B1[i][j] - B0[i][j]
            for j in range(n)
            for i in range(n)
            if clus[j] == c and clus[i] != c
        )
        first += (level + spill) ** 2

    def agg(k, m):
        return sum(
            B1[i][j] / p + B0[i][j] / (1 - p)
            for i in range(n)
            for j in range(n)
            if (clus[i], clus[j]) == (k, m)
        )

    pairs = sum(
        (agg(k, m) + agg(m, k)) ** 2 for k in range(K) for m in range(K) if k != m
    )
    s2 = p * (1 - p)
    assert var == (s2 * first + s2**2 * pairs / 2) / n**2


@pytest.mark.parametrize("seed", range(3))
def test_equal_weights_half(seed):
    """`var_linTwoArm_half`: the no-interference variance plus the pair term."""
    rng = random.Random(seed)
    clus = [0, 0, 1, 2, 2]
    n, p = len(clus), F(1, 2)
    a, t = ([F(rng.randint(-3, 3)) for _ in range(n)] for _ in range(2))
    B = [[F(rng.randint(-3, 3)) for _ in range(n)] for _ in range(n)]

    def y(i, d):
        return a[i] + t[i] * d[i] + sum(B[i][j] * d[j] for j in range(n))

    def y_none(i, d):
        return y(i, [d[i]] * n)

    def agg(k, m):
        return sum(
            4 * B[i][j]
            for i in range(n)
            for j in range(n)
            if (clus[i], clus[j]) == (k, m)
        )

    pairs = sum(
        (agg(k, m) + agg(m, k)) ** 2 for k in range(3) for m in range(3) if k != m
    )
    gap = moments(y, clus, p)[1] - moments(y_none, clus, p)[1]
    assert gap == pairs / 32 / n**2


def reach(dist, g, i, b, d):
    return max((g(dist[i][j]) for j in range(len(d)) if d[j] != b), default=F(0))


@pytest.mark.parametrize("p", PS)
@pytest.mark.parametrize("seed", range(3))
def test_decay_worst_case_attained(p, seed):
    """The least favorable outcome has GATE 0 and bias equal to the sorted closed form."""
    rng = random.Random(seed)
    clus = [0, 0, 1, 2, 2, 3]
    n = len(clus)
    pts = [rng.sample(range(40), 1)[0] for _ in range(n)]
    dist = [[abs(x - z) for z in pts] for x in pts]  # ties and zeros allowed

    def g(s):
        return F(1, 1 + s)

    def y(i, d):
        return -reach(dist, g, i, 1, d) if d[i] else reach(dist, g, i, 0, d)

    closed = F(0)
    for i in range(n):
        near = sorted(
            min(dist[i][j] for j in range(n) if clus[j] == c)
            for c in set(clus) - {clus[i]}
        )
        closed += sum(
            g(s) * ((1 - p) * p**k + p * (1 - p) ** k) for k, s in enumerate(near)
        )
    mean, _ = moments(y, clus, p)
    assert gate(y, n) == 0
    assert abs(mean) == closed / n

    # the outcome is in the class: same own arm, equal treatments nearer than s
    for d in itertools.product((0, 1), repeat=n):
        for e in itertools.product((0, 1), repeat=n):
            for i in range(n):
                if d[i] == e[i] and d != e:
                    s = min(dist[i][j] for j in range(n) if d[j] != e[j])
                    assert abs(y(i, d) - y(i, e)) <= g(s)


@pytest.mark.parametrize("p", PS)
def test_one_hop_star(p):
    """Star with four leaves, one in another cluster: 2/5 against b_n = 1/4 at any p."""
    nbrs = {0: [1, 2, 3, 4], 1: [0], 2: [0], 3: [0], 4: [0]}
    clus = [0, 0, 0, 0, 1]

    def y(i, d):
        hit = any(d[j] != d[i] for j in nbrs[i])
        return F(-1 if d[i] else 1) * hit

    m = [len({clus[j] for j in nbrs[i]} - {clus[i]}) for i in range(5)]
    closed = sum(2 - p**k - (1 - p) ** k for k in m) / 5
    mean, _ = moments(y, clus, p)
    assert abs(mean) == closed == F(2, 5)
    bn = (
        sum(F(sum(clus[j] != clus[i] for j in nbrs[i]), len(nbrs[i])) for i in range(5))
        / 5
    )
    assert bn == F(1, 4)


def test_variance_witness():
    mean, var = moments(lambda i, d: F(d[1 - i]), [0, 1], F(1, 2))
    assert (mean, var) == (0, F(3, 2))
    assert moments(lambda i, d: F(d[i]), [0, 1], F(1, 2))[1] == F(1, 2)
