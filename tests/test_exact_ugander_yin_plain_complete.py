# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact mirror of `ExperimentLib/Papers/UganderYin/UganderYinPlainComplete.lean`.

Ugander & Yin, "Randomized graph cluster randomization" (arXiv:2009.02297), Theorems 4.6-4.9
under *plain* complete randomization at p = 1/2: given the K clusters of 1-hop-max, a fair coin
picks t = floor(K/2) or ceil(K/2) and a uniformly random t-subset of the clusters is treated.
All arithmetic is in `fractions.Fraction`.

Checks: the subset-probability formulas (`Pr_subDesign_subset`, `Pr_subDesign_disjoint`) by
brute force; the 1/2 marginals (`halfDesign_marginal`); the factor bounds
(`two_pow_avoid_bounds`, `halfSub_bounds`); `card_univ_le_labels`; the whole pipeline against
brute-force enumeration of rankings, coins and subsets on small graphs; the far-pair bound
(`pcr_far_pair`) and the variance bound (`var_hatY_pcr_le`) on a 39-unit graph.
"""

import itertools
import random
from fractions import Fraction as F
from math import comb

import pytest

HALF = F(1, 2)

# ---------------------------------------------------------------------------------------------
# the cluster stage


def t_of(K, b):
    return K // 2 if b else (K + 1) // 2


def p_sub(K, t, a, x):
    """Pr(all of a fixed a-subset of the K clusters in arm x) for a uniform t-subset T."""
    if x:  # S subset of T
        return F(comb(K - a, K - t), comb(K, t))
    return F(comb(K - a, t), comb(K, t))  # S disjoint from T


def p_half(K, a, x):
    return (p_sub(K, t_of(K, True), a, x) + p_sub(K, t_of(K, False), a, x)) / 2


def brute_sub(K, t, S, x):
    tot = F(0)
    for T in itertools.combinations(range(K), t):
        T = set(T)
        if all((k in T) == x for k in S):
            tot += F(1, comb(K, t))
    return tot


def test_subset_formulas_bruteforce():
    for K in range(1, 9):
        for t in range(K + 1):
            for a in range(K + 1):
                S = list(range(a))
                for x in (True, False):
                    assert p_sub(K, t, a, x) == brute_sub(K, t, S, x)


def test_half_marginal():
    for K in range(1, 60):
        for x in (True, False):
            assert p_half(K, 1, x) == HALF


def test_two_pow_bounds():
    """halfSub_bounds: (1-beta)^a <= 2^a P <= (1+beta)^a for a <= M < K, beta = M/(K-M) <= 1."""
    checked = 0
    for K in range(2, 70):
        for M in range(1, K):
            beta = F(M, K - M)
            if beta > 1:
                continue
            for a in range(M + 1):
                for x in (True, False):
                    v = 2**a * p_half(K, a, x)
                    assert (1 - beta) ** a <= v <= (1 + beta) ** a
                    checked += 1
                    for b in (True, False):  # each coin branch separately
                        v1 = 2**a * p_sub(K, t_of(K, b), a, x)
                        assert (1 - beta) ** a <= v1 <= (1 + beta) ** a
    assert checked > 10000


# ---------------------------------------------------------------------------------------------
# 1-hop-max on small graphs


def cnbhd(adj, i):
    return {i} | adj[i]


def hop_max(adj, rank):
    """rank[u] = position (0 = top). Each unit joins its closed neighborhood's top unit."""
    return {u: min(cnbhd(adj, u), key=lambda v: rank[v]) for u in adj}


def clus_set(adj, lab, i):
    return frozenset(lab[u] for u in cnbhd(adj, i))


def rand_graph(rng, n, pe):
    adj = {u: set() for u in range(n)}
    for u, v in itertools.combinations(range(n), 2):
        if rng.random() < pe:
            adj[u].add(v)
            adj[v].add(u)
    return adj


def test_card_labels():
    """card_univ_le_labels: n <= K (d_max + 1) for every ranking."""
    rng = random.Random(1)
    for _ in range(60):
        n = rng.randint(1, 7)
        adj = rand_graph(rng, n, rng.choice([0.2, 0.4, 0.7]))
        dmax = max(len(adj[u]) for u in adj)
        for perm in itertools.permutations(range(n)):
            rank = {u: perm.index(u) for u in range(n)}
            lab = hop_max(adj, rank)
            assert n <= len(set(lab.values())) * (dmax + 1)


def brute_probs(adj, x):
    """pi_i and pi_ij by enumerating rankings, the coin and the treated subset."""
    n = len(adj)
    perms = list(itertools.permutations(range(n)))
    pi = [F(0)] * n
    pij = [[F(0)] * n for _ in range(n)]
    for perm in perms:
        rank = {u: perm.index(u) for u in range(n)}
        lab = hop_max(adj, rank)
        L = sorted(set(lab.values()))
        K = len(L)
        for b in (True, False):
            t = t_of(K, b)
            w = F(1, len(perms)) / 2 / comb(K, t)
            for T in itertools.combinations(L, t):
                T = set(T)
                z = {u: (lab[u] in T) for u in adj}
                ex = [all(z[v] == x for v in cnbhd(adj, u)) for u in range(n)]
                for i in range(n):
                    if ex[i]:
                        pi[i] += w
                        for j in range(n):
                            if ex[j]:
                                pij[i][j] += w
    return pi, pij


def formula_probs(adj, x):
    """The same through Pr(E | ranking) = p_half(K, |S|, x) (pcr_cond_exp, pcr_cond_joint)."""
    n = len(adj)
    perms = list(itertools.permutations(range(n)))
    pi = [F(0)] * n
    pij = [[F(0)] * n for _ in range(n)]
    for perm in perms:
        rank = {u: perm.index(u) for u in range(n)}
        lab = hop_max(adj, rank)
        K = len(set(lab.values()))
        S = [clus_set(adj, lab, i) for i in range(n)]
        for i in range(n):
            pi[i] += p_half(K, len(S[i]), x) / len(perms)
            for j in range(n):
                pij[i][j] += p_half(K, len(S[i] | S[j]), x) / len(perms)
    return pi, pij


def test_pipeline_bruteforce():
    rng = random.Random(7)
    for _ in range(12):
        n = rng.randint(2, 6)
        adj = rand_graph(rng, n, 0.4)
        for x in (True, False):
            assert brute_probs(adj, x) == formula_probs(adj, x)


def test_theorem_4_2_pcr():
    """pcr_expProb_ge: pi_i >= (1/2)/|B_2(i)|."""
    rng = random.Random(3)
    for _ in range(20):
        n = rng.randint(2, 6)
        adj = rand_graph(rng, n, 0.5)
        for x in (True, False):
            pi, _ = formula_probs(adj, x)
            for i in range(n):
                b2 = set().union(*(cnbhd(adj, v) for v in cnbhd(adj, i)))
                assert pi[i] >= HALF / len(b2)


# ---------------------------------------------------------------------------------------------
# a 39-unit graph with n > 4 (d_max + 1)^2: 13 disjoint paths a - b - c (d_max = 2, A = 3)


def path_outcomes():
    """Each ranking of one path: (K_c, clusSet of a, b, c) with label names local to the path."""
    adj = {0: {1}, 1: {0, 2}, 2: {1}}
    outs = []
    for perm in itertools.permutations(range(3)):
        rank = {u: perm.index(u) for u in range(3)}
        lab = hop_max(adj, rank)
        outs.append((len(set(lab.values())), [clus_set(adj, lab, i) for i in range(3)]))
    return outs  # each with probability 1/6


def k_dist(m, outs):
    """Distribution of the total number of clusters of m independent paths."""
    d = {0: F(1)}
    for _ in range(m):
        nd = {}
        for k, pk in d.items():
            for kc, _ in outs:
                nd[k + kc] = nd.get(k + kc, F(0)) + pk / len(outs)
        d = nd
    return d


def paths_probs(m, x):
    """pi_u and pi_uv for the units u = (path, position), exactly."""
    outs = path_outcomes()
    rest1 = k_dist(m - 1, outs)
    rest2 = k_dist(m - 2, outs)
    pi = {}
    for pos in range(3):
        pi[pos] = sum(
            pk * p_half(kc + k, len(S[pos]), x) / len(outs)
            for kc, S in outs
            for k, pk in rest1.items()
        )
    same = {}
    for p1, p2 in itertools.product(range(3), repeat=2):
        same[(p1, p2)] = sum(
            pk * p_half(kc + k, len(S[p1] | S[p2]), x) / len(outs)
            for kc, S in outs
            for k, pk in rest1.items()
        )
    cross = {}
    for p1, p2 in itertools.product(range(3), repeat=2):
        cross[(p1, p2)] = sum(
            pk * p_half(k1 + k2 + k, len(S1[p1]) + len(S2[p2]), x) / len(outs) ** 2
            for k1, S1 in outs
            for k2, S2 in outs
            for k, pk in rest2.items()
        )
    return pi, same, cross


@pytest.mark.parametrize("x", [True, False])
def test_far_pair_bound(x):
    m, A = 13, 3
    n = 3 * m
    assert n > 4 * A * A
    pi, _, cross = paths_probs(m, x)
    rho = F(n, n - 4 * A * A) ** (2 * A)
    ratios = []
    for (p1, p2), v in cross.items():
        assert v <= rho * pi[p1] * pi[p2]
        ratios.append(v / (pi[p1] * pi[p2]))
    # on this graph Lemma B.6 itself holds: far pairs are negatively correlated
    assert max(ratios) < 1
    assert min(ratios) > F(4, 5)


@pytest.mark.parametrize("x", [True, False])
def test_theorem_4_6_pcr_bound(x):
    """Var Y_hat <= (1/n^2) sum Ybar^2 |B_4(i)| / pi_i + gamma Ybar^2 (responses in [0, 1])."""
    m, A = 13, 3
    n = 3 * m
    pi, same, cross = paths_probs(m, x)
    gamma = F(n, n - 4 * A * A) ** (2 * A) - 1
    rng = random.Random(11)
    for trial in range(4):
        # responses depend on the position in the path (and are random per position)
        y = [F(rng.randint(0, 4), 4) for _ in range(3)] if trial else [F(1)] * 3
        var = F(0)
        for p1 in range(3):
            for p2 in range(3):
                # pairs within one path (m of them per position pair) and across paths
                c_same = same[(p1, p2)] / (pi[p1] * pi[p2]) - 1
                c_cross = cross[(p1, p2)] / (pi[p1] * pi[p2]) - 1
                var += m * c_same * y[p1] * y[p2] + m * (m - 1) * c_cross * y[p1] * y[p2]
        var /= n * n
        bound = sum(F(3) / pi[p] for p in range(3)) * m / (n * n) + gamma  # |B_4| = 3
        assert 0 <= var <= bound


# ---------------------------------------------------------------------------------------------
# Lemma B.6 (pi_ij <= pi_i pi_j) for plain complete randomization: exact evidence, not formalized


@pytest.mark.parametrize("x", [True, False])
def test_lemma_B_6_conditional(x):
    """Given the clustering, disjoint cluster sets of sizes a and b are negatively dependent
    under `halfSub` (coin averaged in): Pr(both in arm) <= Pr(first) Pr(second)."""
    worst = F(0)
    for K in range(2, 60):
        for a in range(1, 8):
            for b in range(1, 8):
                if a + b > K:
                    continue
                joint = p_half(K, a + b, x)
                prod = p_half(K, a, x) * p_half(K, b, x)
                assert joint <= prod
                if prod:
                    worst = max(worst, joint / prod)
    assert worst <= 1
    assert worst < F(99, 100)


def comp_dists(adj):
    """For each unit of a component: the law of (clusters in the component, |S_i|)."""
    n = len(adj)
    perms = list(itertools.permutations(range(n)))
    out = [dict() for _ in range(n)]
    for rank in perms:
        lab = hop_max(adj, rank)
        k = len(set(lab.values()))
        for i in range(n):
            key = (k, len(clus_set(adj, lab, i)))
            out[i][key] = out[i].get(key, F(0)) + F(1, len(perms))
    return out


def all_graphs(n):
    edges = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        adj = {u: set() for u in range(n)}
        for e, (u, v) in enumerate(edges):
            if mask >> e & 1:
                adj[u].add(v)
                adj[v].add(u)
        yield adj


def test_lemma_B_6_two_components():
    """Unconditionally, for i and j in different components (every graph on at most 3 units
    each), pi_ij <= pi_i pi_j under RGCR with plain complete randomization. The cluster count
    K = K_1 + K_2 is shared by both units, which is why the conditional inequality alone does not
    prove this. (On components of up to 4 units the largest ratio is 6/7.)"""
    dists = [comp_dists(adj) for n in range(1, 4) for adj in all_graphs(n)]
    worst = F(0)
    for d1, d2 in itertools.combinations_with_replacement(dists, 2):
        for di in d1:
            for dj in d2:
                for x in (True, False):
                    pi = pj = pij = F(0)
                    for (k1, a), p in di.items():
                        for (k2, b), q in dj.items():
                            pi += p * q * p_half(k1 + k2, a, x)
                            pj += p * q * p_half(k1 + k2, b, x)
                            pij += p * q * p_half(k1 + k2, a + b, x)
                    worst = max(worst, pij / (pi * pj))
    assert worst <= F(4, 5)


@pytest.mark.parametrize("x", [True, False])
def test_lemma_B_6_needs_law_of_K(x):
    """The conditional inequality and the independence of |S_i| and |S_j| do not imply Lemma
    B.6 by themselves: with |S_i| = |S_j| = 4 and a cluster count K equal to 8 or 100 with
    probability 1/2 each (a law independent of the two sizes), E h(K, 8) > E h(K, 4)^2. A proof
    must use how 1-hop-max distributes K. No graph is known to produce this law."""
    law = {8: F(1, 2), 100: F(1, 2)}
    pij = sum(p * p_half(k, 8, x) for k, p in law.items())
    pi = sum(p * p_half(k, 4, x) for k, p in law.items())
    assert pij / pi**2 == F(170636027100, 157664887069)
    assert pij / pi**2 > F(108, 100)


def star_k_law(leaves):
    """Law of the number of 1-hop-max clusters of a star with `leaves` leaves: if r leaves rank
    above the center, K = 1 (r = 0), r + 1 (0 < r < leaves) or leaves (r = leaves)."""
    law = {}
    for r in range(leaves + 1):
        k = 1 if r == 0 else (r + 1 if r < leaves else leaves)
        law[k] = law.get(k, F(0)) + F(1, leaves + 1)
    return law


def test_star_k_law_bruteforce():
    for leaves in range(1, 6):
        adj = {0: set(range(1, leaves + 1))}
        adj.update({v: {0} for v in range(1, leaves + 1)})
        counts = {}
        perms = list(itertools.permutations(range(leaves + 1)))
        for rank in perms:
            k = len(set(hop_max(adj, rank).values()))
            counts[k] = counts.get(k, F(0)) + F(1, len(perms))
        assert counts == star_k_law(leaves)


def test_lemma_B_6_with_star_reservoir():
    """A star component makes K nearly uniform, the most spread-out cluster count found. With i
    and j in components on at most 3 units and a star with up to 12 leaves as a third component,
    pi_ij <= pi_i pi_j still holds, for both arms."""
    dists = [comp_dists(adj) for n in range(1, 4) for adj in all_graphs(n)]
    marks = [di for d in dists for di in d]
    # keep one copy of each distinct law
    uniq = []
    for di in marks:
        if di not in uniq:
            uniq.append(di)
    worst = F(0)
    for leaves in (1, 2, 4, 8, 12):
        res = star_k_law(leaves)
        for di, dj in itertools.combinations_with_replacement(uniq, 2):
            for x in (True, False):
                pi = pj = pij = F(0)
                for (k1, a), p in di.items():
                    for (k2, b), q in dj.items():
                        for k3, r in res.items():
                            k, w = k1 + k2 + k3, p * q * r
                            pi += w * p_half(k, a, x)
                            pj += w * p_half(k, b, x)
                            pij += w * p_half(k, a + b, x)
                worst = max(worst, pij / (pi * pj))
    assert worst == F(9071708, 9954945)  # about 0.911
