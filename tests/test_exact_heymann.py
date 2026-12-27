"""Exact checks of Heymann (2025), arXiv:2509.04038v1.

Mirrors of `ExperimentLib/Papers/Heymann/`: the counterexample to Theorem 5.2 and Corollary 5.3, the
corrected bound on small random systems, and the two smaller claims.
"""

from fractions import Fraction as F
from itertools import combinations, permutations
from math import e, exp, floor
from random import Random

import pytest


def sequential(f, order, b):
    s = [F(0)] * len(b)
    for ev in order:
        x = f(ev, frozenset(c for c in range(len(b)) if s[c] < b[c]))
        s = [u + w for u, w in zip(s, x, strict=True)]
    return s


def parallel(f, order, b):
    """All final spends of Algorithm 2 over the ways of breaking ties."""
    n_events, k = len(order), len(b)

    def go(n, act, s):
        if n >= n_events or not act:
            return [s]
        rest = [f(ev, act) for ev in order[n:]]
        mean = [sum(x[c] for x in rest) / len(rest) for c in range(k)]
        ratio = {c: (b[c] - s[c]) / mean[c] for c in act if mean[c] > 0}
        if not ratio:
            return [[s[c] + sum(x[c] for x in rest) for c in range(k)]]
        low, out = min(ratio.values()), []
        for c in (c for c in ratio if ratio[c] == low):
            m = min(max(floor(low), 0), len(rest))
            out += go(n + m, act - {c}, [s[j] + sum(x[j] for x in rest[:m]) for j in range(k)])
        return out

    return go(0, frozenset(range(k)), [F(0)] * k)


def subsets(k):
    return [frozenset(a) for r in range(k + 1) for a in combinations(range(k), r)]


def rule(n):
    u = F(1, n)
    return lambda _, a: [
        u if 0 in a else F(0),
        u if {0, 1} <= a else F(0),
        u if {1, 2} <= a and 0 not in a else F(0),
    ]


@pytest.mark.parametrize("m", [1, 2, 5, 50])
def test_counterexample(m):
    n, f = 2 * m, rule(2 * m)
    b = [(m - F(1, 2)) / n, (m - F(1, 4)) / n, F(2)]
    assert sequential(f, [0] * n, b)[2] == 0
    runs = parallel(f, [0] * n, b)
    assert runs and all(s[2] == F(m + 1, n) > F(1, 2) for s in runs)
    for a in subsets(3):
        for c in a:
            for d in {0, 1, 2} - {c}:
                assert f(0, a - {c})[d] - f(0, a)[d] <= f(0, a)[c]  # Assumption 3.3, gamma = 1


def test_two_sided_smoothness_fails_there():
    f = rule(10)
    # campaign 2 stops without having spent, and campaign 3 loses everything
    assert f(0, frozenset({1, 2}))[1] == 0
    assert f(0, frozenset({2}))[2] - f(0, frozenset({1, 2}))[2] == -F(1, 10)


@pytest.mark.parametrize(("k", "m"), [(1, 1), (2, 3), (4, 10)])
def test_two_sided_counterexample(k, m):
    """Campaign 0 is affected, 1 stops first, and 2, ..., k + 1 stay just short of their budgets."""
    n, g, eps = 2 * m, F(1, k + 2), F(1, k)

    def f(_, a):
        stopped = sum(j not in a for j in range(2, k + 2))
        mid = [g / n if {1, j} <= a else F(0) for j in range(2, k + 2)]
        return [stopped * eps / n if 0 in a else F(0), F(1, n) if 1 in a else F(0), *mid]

    b = [F(2), (m - F(1, 2)) / n] + [g * (m - F(1, 4)) / n] * k
    for a in subsets(k + 2):
        x = f(0, a)
        assert max(x) <= F(1, n)
        for c in range(k + 2):
            y = f(0, a - {c})
            for d in set(range(k + 2)) - {c}:
                assert all(q * abs(y[d] - x[d]) <= g * q * x[c] + eps for q in range(n + 1))
    assert sequential(f, [0] * n, b)[0] == F(1, 2)
    assert [s[0] for s in parallel(f, [0] * n, b)] == [0]


def test_printed_numbers():
    n, t, eps = 20000, 0.02, 1 / 200
    assert 1 - 0.1 - 6 * exp(-2 * n * t**2 / 4) > 0.7
    assert 8 * (2 / n + t + 2 * eps) < 0.5
    assert e**3 * (2 / n + 0.009 + 2 * eps) < 0.5


def corrected_bound(k, g, eps, kappa, t):
    big = (1 + g) ** k
    return 2 * (1 + big * g) ** k * (2 * (kappa + t) + big * (2 * k + 1) * k * eps)


@pytest.mark.parametrize("seed", range(6))
def test_corrected_bound(seed):
    """The bound for a fixed order, with the smallest t and eps that the order satisfies."""
    r = Random(seed)
    k, n, g = 2, 8, F(1, 4)
    val = {(i, a): [F(r.randint(6, 10), 10 * n) if c in a else F(0) for c in range(k)]
           for i in range(n) for a in subsets(k)}
    f = lambda i, a: val[i, a]  # noqa: E731
    order = list(range(n))
    r.shuffle(order)
    b = [F(r.randint(2, 7), 10) for _ in range(k)]
    block = lambda a, i, j, c: sum((f(x, a)[c] for x in order[i:j]), F(0))  # noqa: E731
    ivals = [(i, j) for i in range(n) for j in range(i + 1, n + 1)]
    eps = max([F(0)] + [abs(block(a - {c}, i, j, d) - block(a, i, j, d)) - g * block(a, i, j, c)
              for a in subsets(k) for c in range(k) for d in range(k) if d != c for i, j in ivals])
    t = max(abs(block(a, i, j, c) - F(j - i, n - i) * block(a, i, n, c))
            for a in subsets(k) for c in range(k) for i, j in ivals)
    kappa = max(max(x) for x in val.values())
    s = sequential(f, order, b)
    for q in parallel(f, order, b):
        assert max(abs(u - w) for u, w in zip(s, q, strict=True)) <= corrected_bound(
            k, g, eps, kappa, t)


def test_concentration_lemma():
    x, n = [F(1, 5), F(0), F(1, 5), F(1, 10), F(0)], 5
    mean = sum(x) / n
    perms = list(permutations(x))
    for m in range(1, n + 1):
        for t in (F(1, 10), F(1, 5), F(3, 10)):
            p = F(sum(abs(sum(q[:m]) - m * mean) >= t for q in perms), len(perms))
            assert p <= 2 * exp(-2 * n * t**2)  # C = 1


def test_negative_step():
    """The printed floor can be negative: a campaign can be past its budget when a block starts."""
    # one block: campaign 1 stops after 2 of 4 events; campaign 2 spent early and is past its budget
    f = lambda i, a: [F(1, 4) if 0 in a else F(0), F([1, 1, 0, 1][i], 4) if 1 in a else F(0)]  # noqa: E731
    b = [F(1, 2), F(49, 128)]
    rest = [sum(f(i, frozenset({0, 1}))[1] for i in range(4)) / 4]
    assert b[1] / rest[0] > 2 == b[0] / F(1, 4)  # campaign 1 is removed first
    s2 = sum(f(i, frozenset({0, 1}))[1] for i in range(2))
    later = sum(f(i, frozenset({1}))[1] for i in (2, 3)) / 2
    assert s2 > b[1] and floor((b[1] - s2) / later) == -1


def test_trivial_algorithm():
    r = Random(0)
    for _ in range(50):
        x, cap = [F(r.randint(1, 9)) for _ in range(6)], F(r.randint(0, 40))
        s = [F(0)]
        for v in x:
            s.append(min(s[-1] + v, cap))
        assert all(s[k] == min(cap, sum(x[:k])) for k in range(7))
    assert min(F(5), F(1)) == 1 != min(F(5), F(2))


def test_variational_inequality():
    grid = [F(i, 4) for i in range(5)]
    for p in grid:
        for g in (F(-1), F(0), F(1)):
            comp = g <= 0 and (1 - p) * g == 0
            vi = all(g * (q - p) >= 0 for q in grid)
            assert comp == vi or (p == 0 and g > 0 and vi)
