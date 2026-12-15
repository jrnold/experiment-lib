"""Exact checks for Su & Duan (2024), "Improving Ego-Cluster for Network Effect Measurement".

Mirrors ExperimentLib/Papers/SuDuan (see docs/notes/su-duan-proof-check.md). All arithmetic is
exact (`Fraction`); designs and outcome distributions are enumerated in full.
"""

from __future__ import annotations

import itertools
import random
from fractions import Fraction as F

# ---------------------------------------------------------------- clustering (Eqs. 14-16)


def agg(e, z, j, b):
    return sum(e[j][i] for i in range(len(z)) if z[i] == b)


def is_majority(e, z, x):
    return all(agg(e, z, j, not x[j]) <= agg(e, z, j, x[j]) for j in range(len(x)))


def misaligned(e, z, x, i):
    return sum(e[j][i] for j in range(len(x)) if x[j] != z[i])


def ego_weight(e, i):
    return sum(row[i] for row in e)


def ego_loss_rate(e, z, x, i):
    w = ego_weight(e, i)
    return F(0) if w == 0 else F(misaligned(e, z, x, i)) / w


def loss_rate(e, z, x):
    return sum(ego_loss_rate(e, z, x, i) for i in range(len(z))) / len(z)


def total_loss(e, z, x):
    return sum(misaligned(e, z, x, i) for i in range(len(z)))


def normalize(e):
    return [
        [F(e[j][i]) / ego_weight(e, i) if ego_weight(e, i) else F(0) for i in range(len(e[0]))]
        for j in range(len(e))
    ]


def assignments(n):
    return [list(t) for t in itertools.product([False, True], repeat=n)]


def test_lemma_a1_counterexample():
    e = [[2, 1], [98, 0]]
    z = [True, False]
    maj = [True, True]
    other = [False, True]
    assert is_majority(e, z, maj)
    assert all(agg(e, z, j, not maj[j]) < agg(e, z, j, maj[j]) for j in range(2))
    assert loss_rate(e, z, maj) == F(1, 2)
    assert loss_rate(e, z, other) == F(1, 100)
    best = min(loss_rate(e, z, x) for x in assignments(2))
    assert best == F(1, 100) < loss_rate(e, z, maj)


def test_lemma_a1_random_instances():
    rng = random.Random(20261215)
    rate_failures = 0
    for _ in range(300):
        na, ng = rng.randint(1, 4), rng.randint(1, 4)
        e = [[rng.randint(0, 6) for _ in range(ng)] for _ in range(na)]
        z = [rng.random() < 0.5 for _ in range(ng)]
        xs = assignments(na)
        min_total = min(total_loss(e, z, x) for x in xs)
        min_rate = min(loss_rate(e, z, x) for x in xs)
        for x in xs:
            if is_majority(e, z, x):
                assert total_loss(e, z, x) == min_total
                if loss_rate(e, z, x) > min_rate:
                    rate_failures += 1
            if is_majority(normalize(e), z, x):
                assert loss_rate(e, z, x) == min_rate
    assert rate_failures > 0  # the raw majority rule often misses the minimum of (16)


def test_figure3():
    e = [[2, 2, 2, 6, 5]]
    z = [True, True, True, False, False]
    assert agg(e, z, 0, True) == 6 and agg(e, z, 0, False) == 11
    assert is_majority(e, z, [False]) and not is_majority(e, z, [True])


def fig4():
    e = []
    for j in range(8):
        e.append([1, 1 if j < 3 else 0, 1 if 3 <= j < 6 else 0])
    return e, [True, True, False]


def test_figure4():
    e, z = fig4()
    # text definition: alters connected to some ego of the other variant
    num = sum(
        e[j][0] for j in range(8)
        if sum(e[j][i] for i in range(3) if z[i] != z[0]) > 0
    )
    assert F(num, ego_weight(e, 0)) == F(3, 8)
    all_t = [True] * 8
    def_c = [not (3 <= j < 6) for j in range(8)]
    assert is_majority(e, z, all_t) and is_majority(e, z, def_c)
    assert ego_loss_rate(e, z, all_t, 0) == 0
    assert ego_loss_rate(e, z, def_c, 0) == F(3, 8)


def test_figure4_random_ties():
    # Step 3 breaks the ties of D, E, F uniformly at random: ego A's expected rate (15) is 3/16.
    e, z = fig4()
    rates = []
    for bits in itertools.product([False, True], repeat=3):
        x = [True] * 8
        for k, b in enumerate(bits):
            x[3 + k] = b
        assert is_majority(e, z, x)
        rates.append(ego_loss_rate(e, z, x, 0))
    assert mean(rates) == F(3, 16)


# ---------------------------------------------------------------- Eqs. (8), (9)


def mean(v):
    return F(sum(v), len(v))


def test_eq8_unbiased():
    y_e = [F(3), F(-1), F(4), F(0), F(2)]
    y_l = [F(1), F(5), F(-2), F(7)]
    n_e, n_1 = len(y_e), len(y_l)
    w = F(n_e, n_e + n_1)
    for m in range(1, n_e + 1):
        for k in range(1, n_1 + 1):
            pairs = [
                (s, t)
                for s in itertools.combinations(range(n_e), m)
                for t in itertools.combinations(range(n_1), k)
            ]
            est = sum(
                w * mean([y_e[i] for i in s]) + (1 - w) * mean([y_l[i] for i in t])
                for s, t in pairs
            ) / len(pairs)
            assert est == mean(y_e + y_l)


def test_literal_n1_reading_biased():
    # E (P^2): two units with outcome 1; P^1: two units with outcome 0; reserve of size 1.
    y_e, y_p1, n_r = [1, 1], [0, 0], 1
    n_e = len(y_e)
    n_1 = len(y_p1) + n_r  # literal: n_1 includes the reserve
    w = F(n_e, n_e + n_1)
    vals = []
    for r in itertools.combinations(range(n_e), n_r):
        left = y_p1 + [y_e[i] for i in r]  # leftover mean over P^1 and P^R
        for t in itertools.combinations(range(len(left)), 1):  # treated leftover unit
            vals.append(w * mean([y_e[i] for i in r]) + (1 - w) * mean([left[i] for i in t]))
    assert mean(vals) == F(3, 5)
    assert mean(y_e + y_p1) == F(1, 2)


# ---------------------------------------------------------------- Eqs. (11)-(13)


def exact_var_post_strat(w, n_r, n_l, dist_r, dist_l):
    """Exact variance of w*mean(R) + (1-w)*mean(L) for iid outcomes from finite dists."""
    m1 = m2 = F(0)
    for vr in itertools.product(dist_r, repeat=n_r):
        for vl in itertools.product(dist_l, repeat=n_l):
            p = F(1)
            for v, q in vr + vl:
                p *= q
            val = w * mean([v for v, _ in vr]) + (1 - w) * mean([v for v, _ in vl])
            m1 += p * val
            m2 += p * val * val
    return m2 - m1 * m1


def dist_var(d):
    mu = sum(v * q for v, q in d)
    return sum(q * (v - mu) ** 2 for v, q in d)


def test_eq11_13_variance():
    dist_r = [(F(0), F(1, 3)), (F(3), F(2, 3))]
    dist_l = [(F(1), F(1, 2)), (F(2), F(1, 2))]
    s_r, s_l = dist_var(dist_r), dist_var(dist_l)
    for w in (F(1, 2), F(1, 5)):
        for n_r, n_l in ((1, 1), (1, 3), (2, 2), (2, 3)):
            v = exact_var_post_strat(w, n_r, n_l, dist_r, dist_l)
            true = w**2 * s_r / n_r + (1 - w) ** 2 * s_l / n_l  # varPS
            assert v == true
            # Eq (11) under reading (a): variances of the stratum means
            assert v == w**2 * (s_r / n_r) + (1 - w) ** 2 * (s_l / n_l)
            # Eq (11)/(13) under reading (b): unit-level variances over n_T
            printed = (w**2 * s_r + (1 - w) ** 2 * s_l) / (n_r + n_l)
            assert printed < true


def test_eq13_witness_half():
    w, n = F(1, 2), 5
    true = w**2 / n + (1 - w) ** 2 / n
    printed = (w**2 + (1 - w) ** 2) / (2 * n)
    assert printed == true / 2


def test_eq13_variance_of_mean_reading():
    vt, vc, nt, nc, mt, mc = F(2), F(3), 10, 12, F(5), F(4)
    printed = vt / (mc**2 * nt) + mt**2 * vc / (mc**4 * nc)
    true = vt / mc**2 + mt**2 * vc / mc**4
    assert printed < true
