"""Exact mirror of the Lean formalization of Saint-Jacques, Varshney, Simpson, and Xu (2019),
"Using Ego-Clusters to Measure Network Effects at LinkedIn" (arXiv:1903.08755).

Lean: ExperimentLib/Papers/SaintJacquesVarshneySimpsonXu/. Note:
docs/notes/saint-jacques-varshney-simpson-xu-proof-check.md.

Every check uses exact Fraction arithmetic and enumerates the finite designs.
"""

from __future__ import annotations

import itertools
import random
import statistics
from fractions import Fraction as F
from math import comb

import pytest

# ---------------------------------------------------------------------------
# Ego clusterings and Algorithm 1
# ---------------------------------------------------------------------------


def assign(egos, owner, ego_z, coins, rest):
    """The ego-cluster assignment (Lean `EgoClustering.assign`).

    egos: dict ego index -> unit; owner: dict unit -> ego index (cluster alters);
    ego_z, coins: dict ego index -> bool; rest: dict unit -> bool.
    """
    unit_of_ego = {u: k for k, u in egos.items()}

    def z(v):
        if v in unit_of_ego:
            return ego_z[unit_of_ego[v]]
        if v in owner:
            return coins[owner[v]]
        return rest[v]

    return z


def peer_share(nbrs, z, i):
    return F(sum(1 for j in nbrs[i] if z(j)), len(nbrs[i]))


def loss_rate(nbrs, owner, egos, k):
    n = nbrs[egos[k]]
    kept = sum(1 for j in n if owner.get(j) == k)
    return 1 - F(kept, len(n))


# ---------------------------------------------------------------------------
# §2: the one-out display versus neighborhood interference (oneOutDisplay_not_nia)
# ---------------------------------------------------------------------------


def test_one_out_display_weaker_than_nia():
    nbrs = {0: {1}, 1: set(), 2: set()}

    def mu(i, z):  # z is a tuple of three bools
        return 1 if (i == 0 and not z[1] and z[2]) else 0

    # The display holds: whenever all of i's neighbours are treated, outcome = all-treated one.
    for i in range(3):
        for z in itertools.product([False, True], repeat=3):
            if all(z[j] for j in nbrs[i]):
                full = tuple(z[i] if v == i else True for v in range(3))
                assert mu(i, z) == mu(i, full)
    # Neighborhood interference fails: same own and neighbour treatment, different outcomes.
    z, zp = (False, False, False), (False, False, True)
    assert z[0] == zp[0] and z[1] == zp[1]
    assert mu(0, z) != mu(0, zp)


# ---------------------------------------------------------------------------
# Algorithm 2 as printed (printedLossRate_eq_one_sub, printedLossRate_ne_lossRateOf)
# ---------------------------------------------------------------------------


def test_printed_loss_rate_is_retention():
    for total in range(1, 8):
        for kept in range(total + 1):
            printed = F(kept, total)  # len(clusters[memberId]) / len(alters)
            alpha = 1 - F(kept, total)
            assert printed == 1 - alpha
    assert F(2, 2) == 1 and 1 - F(2, 2) == 0


def mock_clustering(nbrs, order, use_printed_ratio, slice_last):
    """Algorithm 2 with the given loss line and slice; returns the number of egos selected."""
    already, loss_rates, clusters = set(), [0], {}
    it = iter(order)
    while True:
        window = loss_rates[-20:] if slice_last else loss_rates[:-20]
        if statistics.mean(window) >= F(1, 4):
            break
        try:
            m = next(it)
        except StopIteration:
            break
        if m in already:
            continue
        already.add(m)
        clusters[m] = []
        for a in nbrs[m]:
            if a in already:
                continue
            clusters[m].append(a)
            already.add(a)
        ratio = F(len(clusters[m]), len(nbrs[m]))
        loss_rates.append(ratio if use_printed_ratio else 1 - ratio)
    return len(clusters)


def test_algorithm_2_as_printed_does_not_run():
    # A 12-cycle.
    n = 12
    nbrs = {i: [(i - 1) % n, (i + 1) % n] for i in range(n)}
    order = list(range(0, n, 3)) + list(range(n))
    # lossRates[:-20] of the initial [0] is empty: the printed loop cannot even start.
    with pytest.raises(statistics.StatisticsError):
        mock_clustering(nbrs, order, use_printed_ratio=True, slice_last=False)
    # With the intended slice but the printed ratio, the first ego (retention 1) stops it.
    assert mock_clustering(nbrs, order, use_printed_ratio=True, slice_last=True) == 1
    # With both repaired, it collects several egos before the average loss reaches 25%.
    assert mock_clustering(nbrs, order, use_printed_ratio=False, slice_last=True) > 1


# ---------------------------------------------------------------------------
# §3.3 expected exposure (expectedExposure_counterexample, E_peerShare, E_peerShare_of_prob)
# ---------------------------------------------------------------------------


def test_expected_exposure_counterexample():
    nbrs = {0: [1, 2], 1: [0, 3], 2: [0], 3: [1]}
    egos = {0: 0, 1: 1}
    owner = {2: 0, 3: 1}
    alpha = loss_rate(nbrs, owner, egos, 0)
    assert alpha == F(1, 2)
    exp = {}
    for c in (True, False):
        total = F(0)
        for other in (True, False):  # ego 1's fair coin
            z = assign(egos, owner, {0: True, 1: True}, {0: c, 1: other}, {})
            total += F(1, 2) * peer_share(nbrs, z, 0)
        exp[c] = total
    p = F(1, 2)
    assert exp[True] == 1 and exp[False] == F(1, 2)
    assert (1 - alpha) + p * alpha == F(3, 4) and p * alpha == F(1, 4)
    assert exp[True] + exp[False] != 1  # the claimed symmetry fails too


def random_instance(rng, n_egos, n_units):
    """A random ego clustering where egos are never anyone's original alter."""
    units = list(range(n_units))
    ego_units = units[:n_egos]
    others = units[n_egos:]
    egos = dict(enumerate(ego_units))
    nbrs = {u: [] for u in units}
    owner = {}
    for k, e in egos.items():
        nbrs[e] = rng.sample(others, rng.randint(1, min(4, len(others))))
    for v in others:
        claimants = [k for k, e in egos.items() if v in nbrs[e]]
        if claimants and rng.random() < 0.8:
            owner[v] = rng.choice(claimants)
    for v in others:  # alters' own neighbourhoods are irrelevant here
        nbrs[v] = [egos[0]]
    return egos, nbrs, owner


@pytest.mark.parametrize("seed", range(40))
def test_expected_exposure_formula(seed):
    rng = random.Random(seed)
    egos, nbrs, owner = random_instance(rng, 3, 9)
    p = F(rng.randint(1, 4), 5)
    free = [v for v in nbrs if v not in owner and v not in egos.values()]
    k = 0
    alpha = loss_rate(nbrs, owner, egos, k)
    others = [kk for kk in egos if kk != k]
    for c in (True, False):
        total = F(0)
        # Other clusters' coins and free units: independent Bernoulli(p).
        for bits in itertools.product([True, False], repeat=len(others) + len(free)):
            w = F(1)
            for b in bits:
                w *= p if b else 1 - p
            coins = {k: c, **dict(zip(others, bits[: len(others)]))}
            rest = dict(zip(free, bits[len(others):]))
            z = assign(egos, owner, {kk: True for kk in egos}, coins, rest)
            share = peer_share(nbrs, z, egos[k])
            # Exposure decomposition in every realization.
            lost = [j for j in nbrs[egos[k]] if owner.get(j) != k]
            q = F(sum(1 for j in lost if z(j)), len(lost)) if lost else F(0)
            assert share == (1 - alpha) * (1 if c else 0) + alpha * q
            total += w * share
        assert total == (1 - alpha) * (1 if c else 0) + p * alpha


# ---------------------------------------------------------------------------
# Equations (1), (2) and conservativeness
# ---------------------------------------------------------------------------


def arm_contrast(f, alpha, law):
    """E f((1-α) + α q) - E f(α q) for a finite law [(prob, q)]."""
    return sum(w * f((1 - alpha) + alpha * q) for w, q in law) - sum(
        w * f(alpha * q) for w, q in law
    )


def feasible(f, alpha, p):
    return f(1 - alpha * (1 - p)) - f(alpha * p)


def test_equation_2_counterexample():
    def f(x):
        return x**3

    law = [(F(1, 2), F(1)), (F(1, 2), F(0))]
    assert sum(w * q for w, q in law) == F(1, 2)
    assert arm_contrast(f, F(1, 2), law) == F(1, 2)
    assert feasible(f, F(1, 2), F(1, 2)) == F(13, 32)


@pytest.mark.parametrize("seed", range(30))
def test_equation_2_affine(seed):
    rng = random.Random(seed)
    a, b = F(rng.randint(-5, 5)), F(rng.randint(-5, 5))
    alpha = F(rng.randint(0, 10), 10)
    qs = [F(rng.randint(0, 6), 6) for _ in range(4)]
    ws = [F(rng.randint(1, 5)) for _ in range(4)]
    ws = [w / sum(ws) for w in ws]
    law = list(zip(ws, qs))
    p = sum(w * q for w, q in law)
    assert arm_contrast(lambda x: a + b * x, alpha, law) == feasible(lambda x: a + b * x, alpha, p)


def random_monotone(rng):
    """A random nondecreasing step function on [0, 1] with rational jumps."""
    cuts = sorted(F(rng.randint(0, 20), 20) for _ in range(4))
    jumps = [F(rng.randint(0, 5)) for _ in cuts]

    def f(x):
        return sum(j for c, j in zip(cuts, jumps) if x >= c)

    return f


@pytest.mark.parametrize("seed", range(60))
def test_conservativeness(seed):
    rng = random.Random(seed)
    f = random_monotone(rng)
    ideal = f(F(1)) - f(F(0))
    alpha = F(rng.randint(0, 10), 10)
    p = F(rng.randint(0, 10), 10)
    fe = feasible(f, alpha, p)
    assert 0 <= fe <= ideal  # abs_feasibleEffect_le_abs_idealEffect
    qs = [F(rng.randint(0, 6), 6) for _ in range(3)]
    ws = [F(rng.randint(1, 5)) for _ in range(3)]
    ws = [w / sum(ws) for w in ws]
    ac = arm_contrast(f, alpha, list(zip(ws, qs)))
    assert 0 <= ac <= ideal  # armContrast_mem_Icc


def test_strict_and_zero_loss():
    def f(x):
        return x**3

    for alpha in [F(1, 10), F(1, 2), F(1)]:
        for p in [F(0), F(1, 2), F(1)]:
            assert abs(feasible(f, alpha, p)) < abs(f(F(1)) - f(F(0)))
    assert feasible(f, F(0), F(1, 3)) == f(F(1)) - f(F(0))


# ---------------------------------------------------------------------------
# §2: the ego-level comparison is unbiased (E_egoDiffInMeans)
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("seed", range(10))
def test_ego_diff_in_means_unbiased(seed):
    rng = random.Random(seed)
    n_egos = 4
    # Disjoint zero-loss ego networks: ego k at unit 3k with alters 3k+1, 3k+2.
    egos = {k: 3 * k for k in range(n_egos)}
    nbrs = {3 * k: [3 * k + 1, 3 * k + 2] for k in range(n_egos)}
    owner = {3 * k + d: k for k in range(n_egos) for d in (1, 2)}
    # Outcomes under neighborhood interference: a table in (own, alter bits).
    table = {
        k: {key: F(rng.randint(-9, 9)) for key in itertools.product([False, True], repeat=3)}
        for k in range(n_egos)
    }

    def mu(k, z):
        e = egos[k]
        return table[k][(z(e), z(e + 1), z(e + 2))]

    n1 = 2
    sets = list(itertools.combinations(range(n_egos), n1))
    assert len(sets) == comb(n_egos, n1)
    expect = F(0)
    for s in sets:
        coins = {k: (k in s) for k in range(n_egos)}
        z = assign(egos, owner, {k: True for k in range(n_egos)}, coins, {})
        t = sum(mu(k, z) for k in s) / n1
        c = sum(mu(k, z) for k in range(n_egos) if k not in s) / (n_egos - n1)
        expect += F(1, len(sets)) * (t - c)
    pure = [table[k][(True, True, True)] - table[k][(True, False, False)] for k in range(n_egos)]
    assert expect == sum(pure) / n_egos
