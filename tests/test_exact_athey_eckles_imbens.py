"""Exact checks of Athey, Eckles, and Imbens (2015), arXiv:1506.02084v1.

Mirrors of `ExperimentLib/Papers/AtheyEcklesImbens/`: every assignment of a small population is
enumerated with `Fraction` arithmetic, except for normal tail probabilities.
"""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, erfc, factorial, sqrt

import pytest

HALF = F(1, 2)


def crd(n, m):
    """All assignments of n units with m treated."""
    return [tuple(int(i in s) for i in range(n)) for s in combinations(range(n), m)]


def mean(xs):
    xs = list(xs)
    return F(sum(xs)) / len(xs)


def graphs(n):
    pairs = list(combinations(range(n), 2))
    for bits in product([0, 1], repeat=len(pairs)):
        nb = [set() for _ in range(n)]
        for (i, j), b in zip(pairs, bits, strict=True):
            if b:
                nb[i].add(j)
                nb[j].add(i)
        yield nb


# --- the artificial experiment -------------------------------------------------------------


def hyp_relations(nb):
    """The relation on assignments in each null hypothesis, for unit i."""
    deg = lambda w, i: sum(w[j] for j in nb[i])  # noqa: E731
    same = lambda w, v, i: all(w[j] == v[j] for j in nb[i])  # noqa: E731
    return {
        "no effects": lambda i, w, v: True,
        "no spillovers": lambda i, w, v: w[i] == v[i],
        "no second order": lambda i, w, v: w[i] == v[i] and same(w, v, i),
        "no heterogeneity": lambda i, w, v: deg(w, i) == deg(v, i),
        "threshold": lambda i, w, v: (deg(w, i) > 0) == (deg(v, i) > 0),
    }


PATH4 = [{1}, {0, 2}, {1, 3}, {2}]


@pytest.mark.parametrize("name", list(hyp_relations(PATH4)))
@pytest.mark.parametrize("focal", [(0,), (0, 3), (1, 2)])
def test_strata_partition_and_validity(name, focal):
    rel = hyp_relations(PATH4)[name]
    space = list(product([0, 1], repeat=4))
    p = {w: F(1 + sum((i + 1) * x for i, x in enumerate(w))) for w in space}
    total = sum(p.values())
    p = {w: q / total for w, q in p.items()}
    stratum = {w: frozenset(v for v in space if all(rel(i, w, v) for i in focal)) for w in space}
    parts = set(stratum.values())
    assert sum(len(s) for s in parts) == len(space)
    assert all(w in stratum[w] for w in space)

    # outcomes that satisfy the null hypothesis: a function of the class of the assignment
    def outcome(i, w):
        cls = min(v for v in space if rel(i, w, v))
        return (7 * i + sum((k + 2) * x for k, x in enumerate(cls))) % 5

    def stat(w, y):
        return abs(sum(y[i] * (2 * w[(i + 1) % 4] - 1) for i in focal))

    pval = {}
    for w in space:
        y = {i: outcome(i, w) for i in focal}
        s = stratum[w]
        obs = stat(w, y)
        pval[w] = sum(p[v] for v in s if stat(v, y) >= obs) / sum(p[v] for v in s)
    for a in set(pval.values()):
        assert sum(p[w] for w in space if pval[w] <= a) <= a
        for s in parts:
            assert sum(p[w] for w in s if pval[w] <= a) <= a * sum(p[w] for w in s)


def test_restricted_assignments_complete_randomization():
    n, m, focal = 6, 3, (0, 2, 4)
    ws = crd(n, m)
    for w0 in ws:
        s = [w for w in ws if all(w[i] == w0[i] for i in focal)]
        assert len(s) == comb(n - len(focal), m - sum(w0[i] for i in focal))


def test_three_units():
    nb = [{1}, {0}, set()]
    rel = hyp_relations(nb)["no second order"]
    got = {v for v in product([0, 1], repeat=3) if rel(0, (0, 0, 0), v)}
    assert got == {(0, 0, 0), (0, 0, 1)}


# --- the statistics ------------------------------------------------------------------------


def cov(xs, ys):
    mx, my = mean(xs), mean(ys)
    return mean((x - mx) * (y - my) for x, y in zip(xs, ys, strict=True))


def test_dyad_statistics():
    """Units 0..k-1 are focal, and i + k is the other unit of the dyad of i."""
    k = 4
    printed_fails = 0
    for w in product([0, 1], repeat=2 * k):
        own, alt = w[:k], w[k:]
        y = [F(v) for v in (3, 1, 4, 7)]
        if 0 < sum(alt) < k:
            n1, n0 = sum(alt), k - sum(alt)
            lhs = mean(a * (v - mean(y)) for a, v in zip(alt, y, strict=True))
            diff = mean(v for a, v in zip(alt, y, strict=True) if a) - mean(
                v for a, v in zip(alt, y, strict=True) if not a
            )
            assert lhs == F(n1 * n0, k * k) * diff
            printed_fails += lhs != F(n1, n0) * diff
        if 0 < sum(own) < k:
            arm = [mean(v for o, v in zip(own, y, strict=True) if o == a) for a in (0, 1)]
            res = [v - arm[o] for o, v in zip(own, y, strict=True)]
            assert cov(res, alt) == mean(r * a for r, a in zip(res, alt, strict=True))
    assert printed_fails > 0


def test_endogenous_score():
    """Appendix B on a triangle with a tail: every unit has a neighbor."""
    nb = [{1, 2}, {0, 2}, {0, 1, 3}, {2}]
    y = [F(v) for v in (2, 5, 1, 9)]
    for w in product([0, 1], repeat=4):
        if not 0 < sum(w) < 4:
            continue
        arm = [mean(v for o, v in zip(w, y, strict=True) if o == a) for a in (0, 1)]
        res = [v - arm[o] for o, v in zip(w, y, strict=True)]
        frac = [mean(w[j] for j in nb[i]) for i in range(4)]
        score = mean(r * ((1 - f) * arm[0] + f * arm[1]) for r, f in zip(res, frac, strict=True))
        assert score == (arm[1] - arm[0]) * cov(res, frac)


def test_endogenous_score_needs_neighbors():
    """With an isolated focal unit the residuals of the others need not average to zero."""
    nb = [{1}, {0, 2}, {1}, set()]
    y, w = [F(v) for v in (2, 5, 1, 9)], (1, 0, 1, 0)
    arm = [mean(v for o, v in zip(w, y, strict=True) if o == a) for a in (0, 1)]
    res = [v - arm[o] for o, v in zip(w, y, strict=True)]
    keep = [i for i in range(4) if nb[i]]
    assert mean(res[i] for i in keep) != 0
    frac = [mean(w[j] for j in nb[i]) for i in keep]
    score = mean(res[i] * ((1 - f) * arm[0] + f * arm[1]) for i, f in zip(keep, frac, strict=True))
    assert score != (arm[1] - arm[0]) * cov([res[i] for i in keep], frac)


def endog_loglik(nb, focal, y, w, alpha, taud, tau):
    """Log-density of the focal outcomes for Y = alpha + taud w + tau G Y + N(0, 1) errors."""
    import numpy as np

    n = len(nb)
    g = np.array([[1 / len(nb[i]) if j in nb[i] else 0.0 for j in range(n)] for i in range(n)])
    inv = np.linalg.inv(np.eye(n) - tau * g)
    f = list(focal)
    r = (np.array(y, float) - inv @ (alpha + taud * np.array(w, float)))[f]
    c = (inv @ inv.T)[np.ix_(f, f)]
    return -0.5 * np.log(np.linalg.det(c)) - 0.5 * r @ np.linalg.solve(c, r)


@pytest.mark.parametrize(
    ("nb", "focal"),
    [([{1}, {0}, {3}, {2}], (0, 1, 2, 3)), ([{1, 3}, {0, 2}, {1, 3}, {2, 0}], (0, 1, 2)),
     ([{1}, {0, 2}, {1, 3}, {2, 4}, {3, 5}, {4}], (0, 2, 4))],
)  # fmt: skip
def test_likelihood_score_of_the_endogenous_model(nb, focal):
    n = len(nb)
    y, w = [2, 0, 0, 0, 5, 3][:n], [1, 1, 0, 0, 1, 0][:n]
    arm = [mean(y[i] for i in focal if w[i] == a) for a in (0, 1)]
    res = {i: y[i] - arm[w[i]] for i in focal}
    frac = {i: mean(w[j] for j in nb[i]) for i in focal}
    first = (arm[1] - arm[0]) * sum(res[i] * frac[i] for i in focal)
    second = sum(res[i] * res[j] / len(nb[i]) for i in focal for j in focal if j in nb[i])
    a, d, h = float(arm[0]), float(arm[1] - arm[0]), 1e-5
    ll = [endog_loglik(nb, focal, y, w, a, d, t) for t in (-h, h)]
    assert abs((ll[1] - ll[0]) / (2 * h) - float(first + second)) < 1e-5
    if n == 4 and len(focal) == 4:
        assert (first, second) == (0, -2)
    if n == 6:
        assert second == 0


# --- focal units ---------------------------------------------------------------------------


def edge_count(nb, f):
    return sum(len(nb[i] - f) for i in f)


def second(nb, i):
    return set().union(*(nb[j] for j in nb[i])) - nb[i] - {i} if nb[i] else set()


def aux(nb, f):
    return {j for j in range(len(nb)) if j not in f and not nb[j] & f}


@pytest.mark.parametrize("n", [2, 3, 4])
def test_edge_gains(n):
    for nb in graphs(n):
        h = [second(nb, i) for i in range(n)]
        for r in range(n):
            for f in map(set, combinations(range(n), r)):
                a = aux(nb, f)
                for i in set(range(n)) - f:
                    g = f | {i}
                    gain = len(nb[i] - f) - len(nb[i] & f)
                    assert edge_count(nb, g) - edge_count(nb, f) == gain
                    b = aux(nb, g)
                    old = sum(len(h[k] & a) for k in f)
                    new = sum(len(h[k] & b) for k in g)
                    lost = sum(len(h[k] & a & nb[i]) for k in f)
                    lost += sum(i in h[k] for k in f) if i in a else 0
                    assert new - old == len(h[i] & a) - lost


def is_max_indep(nb, f):
    return all(not nb[i] & f for i in f) and all(nb[j] & f for j in range(len(nb)) if j not in f)


def greedy_runs(nb, f=frozenset()):
    """All runs of the fractional rule, for every way to break ties."""
    n = len(nb)
    score = {i: F(len(nb[i] - f) - len(nb[i] & f), len(nb[i])) for i in range(n) if i not in f}
    best = max(score.values(), default=F(0))
    if best <= 0:
        yield [f]
        return
    for i, s in score.items():
        if s == best:
            for rest in greedy_runs(nb, f | {i}):
                yield [f, *rest]


@pytest.mark.parametrize("n", [2, 3, 4, 5])
def test_fractional_rule_starts_with_a_maximal_independent_set(n):
    for nb in graphs(n):
        if all(nb):
            for run in greedy_runs(nb):
                assert any(is_max_indep(nb, set(f)) for f in run)


def test_seed_algorithm_and_nets():
    for nb in graphs(4):
        for order in permutations(range(4)):
            f = set()
            for i in order:
                if not nb[i] & f:
                    f.add(i)
            assert is_max_indep(nb, f)
    path = [{1}, {0, 2}, {1}]
    assert 2 in second(path, 0)  # {0} covers the path within two hops
    assert not is_max_indep(path, {0})  # but it is not maximal


# --- Appendix A ----------------------------------------------------------------------------


def bond(w, y, n):
    """Units k and k + n are paired."""
    partner = lambda i: (i + n) % (2 * n)  # noqa: E731
    t = mean(y[i] for i in range(2 * n) if w[partner(i)])
    return t - mean(y[i] for i in range(2 * n) if not w[partner(i)])


@pytest.mark.parametrize("n", [1, 2, 3, 4, 5])
def test_pairs_example(n):
    ws = crd(2 * n, n)
    m = [sum(w[k] * w[k + n] for k in range(n)) for w in ws]
    t = [bond(w, w, n) for w in ws]
    assert all(v == 4 * (F(b, n) - F(1, 4)) for v, b in zip(t, m, strict=True))
    assert mean(m) == F(n * (n - 1), 2 * (2 * n - 1))
    assert (mean(m) == F(n * (n - 1), 4 * n)) == (n == 1)
    assert mean(t) == F(-1, 2 * n - 1) != 0
    # with the outcomes fixed at the first assignment
    y = ws[0]
    ybar = [mean(y[i] for i in range(2 * n) if w[(i + n) % (2 * n)]) for w in ws]
    assert all(bond(w, y, n) == 2 * v - 1 for w, v in zip(ws, ybar, strict=True))
    assert mean(ybar) == HALF
    s2 = F(2 * n, 2 * n - 1) * F(1, 4)
    assert mean((v - HALF) ** 2 for v in ybar) == s2 / n * (1 - F(n, 2 * n))


def test_p_value_with_two_pairs():
    ws = crd(4, 2)
    for w in ws:
        obs = abs(bond(w, w, 2))
        assert mean(int(abs(bond(v, w, 2)) >= obs) for v in ws) == F(1, 3)


def test_p_values_can_be_too_large():
    """Own effects -2, 0 in the first pair and 0, 1 in the second; units k and k + 2 are paired."""
    eff = (-2, 0, 0, 1)
    ws = crd(4, 2)
    ys = {w: tuple(a * b for a, b in zip(w, eff, strict=True)) for w in ws}
    true = {w: abs(bond(w, ys[w], 2)) for w in ws}
    for w in ws:
        assert all(abs(bond(v, ys[w], 2)) >= true[w] for v in ws)
    exact = [mean(int(true[v] >= true[w]) for v in ws) for w in ws]
    assert min(exact) == F(1, 3)


def test_joint_limit_covariance():
    """One pair with independent fair coins: covariances of the three indicators, and of the two
    combinations."""
    cells = list(product([0, 1], repeat=2))
    x = [[int(a + b == s) for a, b in cells] for s in (0, 1, 2)]
    got = [[16 * cov(x[r], x[s]) for s in range(3)] for r in range(3)]
    assert got == [[3, -2, -1], [-2, 4, -2], [-1, -2, 3]]
    second_comb = [2 * a + b for a, b in zip(x[2], x[1], strict=True)]
    assert mean(second_comb) == 1
    assert 16 * cov(second_comb, second_comb) == 8
    assert 16 * cov(x[2], second_comb) == 4
    # conditional variance 3/16 - (4/16)^2 / (8/16) = 1/16
    assert F(3, 16) - F(4, 16) ** 2 / F(8, 16) == F(1, 16)


def rejection_rate(n, alpha):
    """Exact, from the laws of M and of the statistic with the outcomes fixed."""
    tot = comb(2 * n, n)
    law = {
        b: F(factorial(n) * 2 ** (n - 2 * b), factorial(b) ** 2 * factorial(n - 2 * b) * tot)
        for b in range(n // 2 + 1)
    }
    assert sum(law.values()) == 1
    tail = lambda s: sum(  # noqa: E731
        F(comb(n, k) ** 2, tot) for k in range(n + 1) if abs(F(2 * k, n) - 1) >= s
    )
    return sum(q for b, q in law.items() if tail(abs(F(4 * b, n) - 1)) <= alpha)


def test_rejection_rate():
    two_tail = lambda x: erfc(x / sqrt(2))  # noqa: E731
    assert 0.165 < two_tail(1.959964 / sqrt(2)) < 0.167
    assert abs(two_tail(sqrt(2)) - 0.157) < 5e-4
    assert abs(float(rejection_rate(10, F(1, 20))) - 0.1998) < 1e-4
    # the statistic is discrete, so the rate approaches 0.166 slowly
    rates = [float(rejection_rate(n, F(1, 20))) for n in range(380, 400)]
    assert 0.13 < sum(rates) / len(rates) < 0.18
