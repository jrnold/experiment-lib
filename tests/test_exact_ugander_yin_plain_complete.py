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
(`pcr_far_pair`) and the variance bound (`var_hatY_pcr_le`) on a 39-unit graph. For
`UganderYinPlainSharp.lean`: the coin-averaged bounds, the additive far-pair bound, and a
counterexample to Lemma B.6 for this design.
"""

import itertools
import random
from fractions import Fraction as F
from math import comb, lcm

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
# Lemma B.6 (pi_ij <= pi_i pi_j) for plain complete randomization: small cases where it holds. It is
# false in general (test_lemma_B_6_fails_plain_complete below)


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
    probability 1/2 each (a law independent of the two sizes), E h(K, 8) > E h(K, 4)^2. No graph is
    known to produce this law; the counterexample below uses a |S_i| that depends on K."""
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


# ---------------------------------------------------------------------------------------------
# UganderYinPlainSharp.lean: the coin-averaged bounds, the additive far-pair bound, and the
# counterexample to Lemma B.6 for plain complete randomization (JRN-716)


def test_avoid_avg_bounds():
    """two_pow_avoidAvg_le_one, one_sub_le_two_pow_avoidAvg, mul_pred_le_two_pow."""
    for K in range(1, 90):
        for a in range(K + 1):
            v = p_half(K, a, True)
            assert v == p_half(K, a, False)
            assert 1 - F(a * (a - 1), K) <= 2**a * v <= 1
    assert max(F(a * (a - 1), 2**a) for a in range(60)) == F(3, 4)


@pytest.mark.parametrize("x", [True, False])
def test_far_pair_add(x):
    """pcr_far_pair_add on disjoint three-unit paths, including n <= 4A^2 (m = 3, 12)."""
    for m in (3, 12, 13):
        pi, _, cross = paths_probs(m, x)
        delta = F(3 * 3, 4 * 3 * m)
        for (p1, p2), v in cross.items():
            assert v <= (pi[p1] + delta) * (pi[p2] + delta)


def weighted_law(adj, w, i):
    """Law of (|S_i|, K) by enumeration, ranks drawn with probability proportional to weight."""
    law = {}
    for perm in itertools.permutations(adj):
        p, rest = F(1), sum(w.values())
        for v in perm:
            p *= F(w[v], rest)
            rest -= w[v]
        pos = {v: k for k, v in enumerate(perm)}
        lab = {v: min(adj[v] | {v}, key=pos.get) for v in adj}
        key = (len({lab[v] for v in adj[i] | {i}}), len(set(lab.values())))
        law[key] = law.get(key, F(0)) + p
    return law


def graph(edges):
    adj = {v: set() for e in edges for v in e}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def hub_law(leaves, w1, w):
    """Law of (|S_i|, K) for the edges i-y, i-u, y-u, u-c and c-(each leaf), with weight `w1` on
    i and u and `w` on y, c and the leaves. Units are drawn in rank order until c is drawn."""
    law = {}
    states = {("iuy", 0): F(1)}  # (units of the triangle not yet drawn, extra label u)
    wt = {"i": w1, "u": w1, "y": w}
    for r in range(leaves + 1):  # r leaves drawn so far
        nxt = {}
        for size in (3, 2, 1, 0):
            for (rem, extra), p in [s for s in states.items() if len(s[0][0]) == size]:
                total = w * (leaves - r + 1) + sum(wt[v] for v in rem)
                seen = size < 3  # the triangle's lowest unit comes before c
                k = 1 + r + (r < leaves or not seen) + extra
                key = (1 if seen else 2, k)
                law[key] = law.get(key, F(0)) + p * F(w, total)
                if r < leaves:
                    q = p * F(w * (leaves - r), total)
                    nxt[(rem, extra)] = nxt.get((rem, extra), F(0)) + q
                for v in rem:
                    e = 1 if (v == "u" and seen and r == 0) else extra
                    s = (rem.replace(v, ""), e)
                    states[s] = states.get(s, F(0)) + p * F(wt[v], total)
        states = nxt
    return law


def star_center_law(leaves, w):
    """Law of (|S_j|, K) for a star's center j of weight 1 with leaves of weight `w`."""
    law, p = {}, F(1)
    for r in range(leaves + 1):
        total = 1 + w * (leaves - r)
        k = r + (r < leaves)
        law[(k, k)] = law.get((k, k), F(0)) + p * F(1, total)
        p *= F(w * (leaves - r), total)
    return law


def test_counterexample_laws_bruteforce():
    core = [("i", "y"), ("i", "u"), ("y", "u"), ("u", "c")]
    for leaves in (1, 2, 3):
        adj = graph(core + [("c", k) for k in range(leaves)])
        w = {v: 1 if v in ("i", "u") else 5 for v in adj}
        assert weighted_law(adj, w, "i") == hub_law(leaves, 1, 5)
    for leaves in (1, 2, 4):
        adj = graph([("j", k) for k in range(leaves)])
        w = {v: 1 if v == "j" else 3 for v in adj}
        assert weighted_law(adj, w, "j") == star_center_law(leaves, 3)


def test_integer_weights_are_unit_weight_cliques():
    """Replacing a unit of weight w by w units with the same closed neighborhood keeps the law of
    (|S_i|, K), so an integer-weight counterexample gives an unweighted one."""
    adj = graph([("j", "a"), ("j", "b")])
    w = {"j": 1, "a": 2, "b": 3}
    blow = graph(
        [("j", (s, k)) for s in "ab" for k in range(w[s])]
        + [((s, k), (s, m)) for s in "ab" for k in range(w[s]) for m in range(k)]
    )
    assert weighted_law(adj, w, "j") == weighted_law(blow, dict.fromkeys(blow, 1), "j")


def test_lemma_B_6_fails_plain_complete():
    """Lemma B.6 is false for plain complete randomization: 504 units around i, 57 around j,
    integer weights, i and j in different components, and 1.05 < pi_ij / (pi_i pi_j) < 1.051.
    `p_half` does not depend on the arm (test_avoid_avg_bounds), so this covers both arms."""
    hub, star = 500, 56
    law_i, law_j = hub_law(hub, 1, 1000), star_center_law(star, 2**66)
    assert sum(law_i.values()) == sum(law_j.values()) == 1
    # integer numerators over common denominators, grouped by the total cluster count
    di = lcm(*(p.denominator for p in law_i.values()))
    dj = lcm(*(q.denominator for q in law_j.values()))
    num_j = {key: int(q * dj) for key, q in law_j.items()}
    joint = {}
    for (a, k1), p in law_i.items():
        pn = int(p * di)
        for (b, k2), qn in num_j.items():
            key = (k1 + k2, a, b)
            joint[key] = joint.get(key, 0) + pn * qn
    pi = pj = pij = F(0)
    for (k, a, b), v in joint.items():
        pi += v * p_half(k, a, True)
        pj += v * p_half(k, b, True)
        pij += v * p_half(k, a + b, True)
    pi, pj, pij = (z / (di * dj) for z in (pi, pj, pij))
    # booleans first: pytest cannot print fractions this long
    violated, close = pij > F(105, 100) * pi * pj, pij < F(1051, 1000) * pi * pj
    assert violated and close
    # the repaired bound allows it: pi_ij <= (pi_i + delta)(pi_j + delta)
    delta = F(3 * (hub + 2), 4 * (hub + 4 + star + 1))
    repaired = pij <= (pi + delta) * (pj + delta)
    assert repaired
