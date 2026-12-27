"""Exact checks of Kroer, Peysakhovich, Sodomka, and Stier-Moses (2021), arXiv:1901.06230v2.

Mirrors of `ExperimentLib/Papers/KroerEtAl/`. Markets are small, with `Fraction` data. Demands are
solved exactly: a buyer's problem is a fractional knapsack.
"""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

import pytest


def dot(a, b):
    return sum((F(x) * y for x, y in zip(a, b, strict=True)), F(0))


def best(v, p, budget, s, q=0):
    """Max of v.y + q (budget - p.y) over 0 <= y <= s with p.y <= budget (fractional knapsack)."""
    gain = [F(vj) - q * F(pj) for vj, pj in zip(v, p, strict=True)]
    left, total = F(budget), q * F(budget)
    items = [j for j in range(len(v)) if gain[j] > 0]
    items.sort(key=lambda j: (0, 0) if p[j] == 0 else (1, -gain[j] / p[j]))
    for j in items:
        amount = F(s[j]) if p[j] == 0 else min(F(s[j]), left / p[j])
        left -= amount * p[j]
        total += amount * gain[j]
    return total


def util(v, budget, p, y, q=0):
    return dot(v, y) + q * (budget - dot(p, y))


def is_eq(v, budgets, s, p, x, q=0):
    """Definition 2, supply-aware; q = 1 is the quasi-linear variant."""
    full = all(sum(row[j] for row in x) == s[j] for j in range(len(s)))
    ok = all(0 <= x[i][j] <= s[j] for i in range(len(v)) for j in range(len(s)))
    afford = all(dot(p, x[i]) <= budgets[i] for i in range(len(v)))
    opt = all(
        util(v[i], budgets[i], p, x[i], q) == best(v[i], p, budgets[i], s, q)
        for i in range(len(v))
    )
    return full and ok and afford and opt


def row(v, vh, i):
    return sum(abs(F(a) - b) for a, b in zip(v[i], vh[i], strict=True))


def norm(v, vh):
    return max(row(v, vh, i) for i in range(len(v)))


def regret(v, budgets, s, p, x, i):
    return best(v[i], p, budgets[i], s) - dot(v[i], x[i])


def envy(v, x, i):
    return max(dot(v[i], y) for y in x) - dot(v[i], x[i])


def mms_gap(v, s, x, i):
    return max(F(0), dot(v[i], s) / len(v) - dot(v[i], x[i]))


def nsw(v, x):
    return prod(dot(v[i], x[i]) for i in range(len(v)))


H = F(1, 2)


# --- Theorems 1 and 3 ------------------------------------------------------------------------


def rand_alloc(rng, n, m):
    x = [[F(rng.randint(0, 6)) for _ in range(m)] for _ in range(n)]
    tot = [max(F(1), sum(r[j] for r in x)) for j in range(m)]
    return [[r[j] / tot[j] for j in range(m)] for r in x]


def test_per_buyer_bound():
    """Theorem 1: the per-buyer error is at most max(1, l1 + l2) |dv_i|_1."""
    rng = Random(1)
    for _ in range(400):
        n, m = rng.randint(1, 3), rng.randint(1, 3)
        v = [[F(rng.randint(0, 5)) for _ in range(m)] for _ in range(n)]
        vh = [[F(rng.randint(0, 5)) for _ in range(m)] for _ in range(n)]
        x, y = rand_alloc(rng, n, m), rand_alloc(rng, n, m)
        l1, l2 = F(rng.randint(0, 4), 2), F(rng.randint(0, 4), 2)
        for i in range(n):
            def slack(w, i=i):
                return (dot(w[i], x[i]) - l1 * max(dot(w[i], a) for a in x)
                        - l2 * min(dot(w[i], a) for a in y))
            assert slack(v) >= slack(vh) - max(1, l1 + l2) * row(v, vh, i)


def test_global_printed_index():
    """Theorem 1, second display: the weight `w_1` on the right must be `w_i`."""
    v, x, y, w = [[1], [3]], [[1], [0]], [[H], [H]], [1, 0]
    lhs = sum(w[i] * dot(v[i], x[i]) for i in range(2))
    assert lhs >= sum(w[i] * dot(v[i], y[i]) for i in range(2))
    assert lhs < sum(w[0] * dot(v[i], y[i]) for i in range(2))


@pytest.mark.parametrize("q", [0, 1])
def test_unequal_budgets(q):
    """Theorem 3 (q = 0) and Theorem 7 (q = 1): envy and MMS need equal budgets."""
    v, budgets, s, p, x = [[6], [6]], [2, 1], [1], [3], [[F(2, 3)], [F(1, 3)]]
    assert is_eq(v, budgets, s, p, x, q)
    own = util(v[1], 1, p, x[1], q)
    assert util(v[1], 1, p, x[0], q) > own
    assert util(v[1], 1, p, [H], q) > own  # both bundles of the split (1/2, 1/2)


# --- Section 4.3 -----------------------------------------------------------------------------


def test_supply_aware_equilibrium_not_pareto():
    v, x = [[1, 0], [0, 1]], [[1, H], [0, H]]
    assert is_eq(v, [1, 1], [1, 1], [0, 2], x)
    y = [[1, 0], [0, 1]]
    assert dot(v[0], y[0]) == dot(v[0], x[0]) and dot(v[1], y[1]) > dot(v[1], x[1])
    assert nsw(v, x) == H < nsw(v, y) == 1


def test_nsw_true_values():
    """Theorem 5 with NSW at the true values: 0 on the right, 1 on the left."""
    v, vh = [[1, 0], [0, 1]], [[H, 1], [1, H]]
    xstar, xhat = [[1, 0], [0, 1]], [[0, 1], [1, 0]]
    assert is_eq(vh, [1, 1], [1, 1], [1, 1], xhat)
    assert is_eq(v, [1, 1], [1, 1], [1, 1], xstar)
    factor = prod(1 + row(v, vh, i) / dot(vh[i], xstar[i]) for i in range(2))
    assert nsw(v, xstar) == 1 and nsw(v, xhat) == 0
    assert nsw(v, xstar) <= factor * nsw(vh, xhat)


def test_nsw_unequal_budgets():
    v, vh = [[1, 0], [0, 1]], [[1, 1], [1, 1]]
    budgets, p = [15, 1], [8, 8]
    xhat = [[F(15, 16)] * 2, [F(1, 16)] * 2]
    xstar = [[1, 0], [0, 1]]
    assert is_eq(vh, budgets, [1, 1], p, xhat)
    assert is_eq(v, budgets, [1, 1], [15, 1], xstar)
    factor = prod(1 + row(v, vh, i) / dot(vh[i], xstar[i]) for i in range(2))
    assert factor * nsw(vh, xhat) == F(15, 16) < nsw(v, xstar) == 1


@pytest.mark.parametrize("e", [F(1, 100), F(1, 4), H])
def test_pareto_gap_example(e):
    v, vh = [[1, e, e], [0, 1, e]], [[1, e, 0], [0, 1, e]]
    x = [[1, H, 0], [0, H, 1]]
    assert norm(v, vh) == e
    assert is_eq(vh, [1, 1], [1, 1, 1], [0, 2, 0], x)
    # A second equilibrium, the Eisenberg-Gale one: the printed "unique" is wrong.
    p2, x2 = [1, 1 / (1 + e), e / (1 + e)], [[1, 0, 0], [0, 1, 1]]
    assert is_eq(vh, [1, 1], [1, 1, 1], p2, x2)
    y = [[1, 0, H], [0, 1, H]]
    gains = [dot(v[i], y[i]) - dot(v[i], x[i]) for i in range(2)]
    assert min(gains) >= 0 and sum(gains) == H - e / 2


# --- Example 1 -------------------------------------------------------------------------------


@pytest.mark.parametrize("n,m,e", list(product([2, 3, 4], [1, 2], [F(1, 10), F(2)])))
def test_tightness(n, m, e):
    items = [(k, a) for k in range(n) for a in range(m)]
    v = [[1 + e if k == i else F(1) for k, _ in items] for i in range(n)]
    vh = [[F(1)] * (n * m) for _ in range(n)]
    x = [[F(int(k == (i + 1) % n)) for k, _ in items] for i in range(n)]
    s, p, budgets = [1] * (n * m), [1] * (n * m), [m] * n
    assert norm(v, vh) == m * e and is_eq(vh, budgets, s, p, x)
    for i in range(n):
        assert envy(v, x, i) == regret(v, budgets, s, p, x, i) == m * e
        own = [F(int(k == i)) for k, _ in items]
        assert dot(v[i], own) - dot(v[i], x[i]) == m * e


# --- Section 5 -------------------------------------------------------------------------------


def test_lift_of_supply_aware_equilibrium():
    """Two identical buyers as one representative: the lift is not an equilibrium."""
    v = [[2, 1], [2, 1]]
    assert is_eq([[2, 1]], [2], [1, 1], [1, 1], [[1, 1]])
    lift = [[H, H], [H, H]]
    assert not is_eq(v, [1, 1], [1, 1], [1, 1], lift)
    assert regret(v, [1, 1], [1, 1], [1, 1], lift, 0) == H
    p = [F(4, 3), F(2, 3)]  # the Eisenberg-Gale prices do lift
    assert is_eq([[2, 1]], [2], [1, 1], p, [[1, 1]]) and is_eq(v, [1, 1], [1, 1], p, lift)


def test_rrme_budgets():
    """One item, budgets 2 and 1: the printed program and the local equilibrium differ."""
    v, budgets = [[1], [1]], [2, 1]
    market, program = [[F(2, 3)], [F(1, 3)]], [[H], [H]]
    assert is_eq(v, budgets, [1], [3], market)
    assert nsw(v, program) == F(1, 4) > nsw(v, market) == F(2, 9)
    assert dot(v[0], program[0]) < F(2, 3)  # below the proportional share


@pytest.mark.parametrize("e", [F(1, 10), F(1, 3), F(1)])
def test_envy_example(e):
    a = F(3, 2)
    v = [[a, a, 0, 0], [a, a, 0, 0], [0, 0, 1 + e, 1 - e], [0, 0, 1 - e, 1 + e],
         [a, a, 1 + e, 1 - e]]
    t = F(1, 3)
    c1 = [t, t, F(0), F(0)]
    lift = [c1, c1, [0, 0, H, H], [0, 0, H, H], c1]
    assert is_eq([[a, a, 0, 0], [0, 0, a, a]], [3, 2], [1] * 4, [a, a, 1, 1],
                 [[1, 1, 0, 0], [0, 0, 1, 1]])
    assert all(envy(v, lift, i) == 0 for i in range(5))
    rr = [c1, c1, [0, 0, 1, 0], [0, 0, 0, 1], c1]
    assert is_eq([v[2], v[3]], [1, 1], [0, 0, 1, 1], [0, 0, 1, 1], [rr[2], rr[3]])
    assert is_eq([v[0], v[1], v[4]], [1, 1, 1], [1, 1, 0, 0], [a, a, 0, 0], [c1, c1, c1])
    assert envy(v, rr, 4) == e



@pytest.mark.parametrize("d", [F(1), F(1, 10), F(1, 10**6)])
def test_allocation_jumps(d):
    """Remark 1: nearby values, swapped equilibrium allocations, each the only one of its market."""
    diag, off = [[1 + d, 1], [1, 1 + d]], [[1, 1 + d], [1 + d, 1]]
    same, swap = [[1, 0], [0, 1]], [[0, 1], [1, 0]]
    assert norm(diag, off) == 2 * d
    assert is_eq(diag, [1, 1], [1, 1], [1, 1], same) and is_eq(off, [1, 1], [1, 1], [1, 1], swap)
    grid = [F(k, 8) for k in range(9)]
    for a, b in product(grid, grid):  # buyer 1 gets (a, b), buyer 2 the rest
        x = [[a, b], [1 - a, 1 - b]]
        assert x == same or nsw(diag, x) < nsw(diag, same)
        assert x == swap or nsw(off, x) < nsw(off, swap)


# --- Appendix --------------------------------------------------------------------------------


def test_equitability_error():
    """Appendix A.1: equitability moves by 2 |dV|, with constraint matrix of sum 0."""
    e = F(1, 10)
    v, vh, x = [[1 - e, 0], [0, 1 + e]], [[1, 0], [0, 1]], [[1, 0], [0, 1]]
    a = [[1, 0], [0, -1]]

    def lhs(w):
        return sum(a[i][k] * dot(w[i], x[k]) for i in range(2) for k in range(2))

    assert lhs(vh) == 0 and lhs(v) == -2 * e and norm(v, vh) == e


def test_gradient_lipschitz():
    """Appendix A.4: two buyers, one item. The gradient of -log on [1/2, 1] is not 2-Lipschitz."""
    x, y = H, F(3, 4)
    assert abs(1 / x - 1 / y) > 2 * abs(x - y)
    assert abs(1 / x - 1 / y) <= 4 * abs(x - y)
