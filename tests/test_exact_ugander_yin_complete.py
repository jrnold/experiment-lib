# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact checks mirroring Lean M18h (``UganderYinComplete.lean``): Ugander & Yin (2023),
arXiv:2009.02297, Lemma B.6 under complete randomization.

The paper's complete randomization (§3, p = 1/2) sorts the 1-hop-max clusters by size, pairs the
first with the second, the third with the fourth, and so on, and treats one cluster of each pair
by a fair coin (an odd cluster out gets its own coin). On the 22-unit graph of
``lemma_B_6_complete_counterexample`` (the path 1 - 0 - 2, two K4s, and two K5s joined through the
hub 11), units 0 and 11 are in different components but Pr(E_0 and E_11) = 1/66 >
Pr(E_0) Pr(E_11) = (2/11)(1/22). Plain complete randomization (a uniformly random half of the
clusters) on the same graph gives a ratio well below one. See
``docs/notes/ugander-yin-proof-check.md`` (finding 3).
"""

import itertools
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------------------------
# graphs


def graph(n, edges):
    nbrs = [set() for _ in range(n)]
    for i, j in edges:
        nbrs[i].add(j)
        nbrs[j].add(i)
    return nbrs


def closed(nbrs, u):
    return nbrs[u] | {u}


def ball(nbrs, r, v):
    s = {v}
    for _ in range(r):
        s = s | {w for u in s for w in closed(nbrs, u)}
    return s


def cex_graph():
    """The Lean graph: path 1 - 0 - 2, K4 on 3..6, K4 on 7..10, hub 11 joined to the K5s
    12..16 and 17..21."""
    edges = [(0, 1), (0, 2)]
    for blk in ([3, 4, 5, 6], [7, 8, 9, 10], list(range(12, 17)), list(range(17, 22))):
        edges += list(itertools.combinations(blk, 2))
    edges += [(11, v) for v in range(12, 22)]
    return graph(22, edges)


CEX = cex_graph()

# ---------------------------------------------------------------------------------------------
# designs: exposure probabilities given a clustering (labels), exact


def paired_exposures(nbrs, lab, x, tie=lambda k: k, p_odd=F(1, 2)):
    """P[E_u and E_v | clustering] for all u, v under the paper's design.

    Clusters are sorted by size (largest first), ties by ``tie``; positions 2m, 2m+1 form pair m;
    the first of a pair gets the pair's coin and the second the other arm. An odd cluster out is
    treated with probability ``p_odd``."""
    n = len(nbrs)
    clusters = sorted(set(lab))
    size = {k: lab.count(k) for k in clusters}
    order = sorted(clusters, key=lambda k: (-size[k], tie(k)))
    pos = {k: t for t, k in enumerate(order)}
    odd = len(order) % 2 == 1
    S = [{lab[v] for v in closed(nbrs, u)} for u in range(n)]
    npairs = (len(order) + 1) // 2
    P = [[F(0)] * n for _ in range(n)]
    for bits in itertools.product([0, 1], repeat=npairs):
        w = F(1, 2**npairs)
        if odd:  # the last coin is the odd cluster's arm: reweight it to p_odd
            w = w * 2 * (p_odd if bits[-1] == 1 else 1 - p_odd)
        z = {k: bits[pos[k] // 2] ^ (pos[k] % 2) for k in clusters}
        e = [all(z[k] == x for k in S[u]) for u in range(n)]
        for u in range(n):
            if e[u]:
                for v in range(n):
                    if e[v]:
                        P[u][v] += w
    return P


def falling(m, a):
    r = 1
    for t in range(a):
        r *= m - t
    return r


def plain_cr_exposures(nbrs, lab, x, rounding="random"):
    """P[E_u and E_v | clustering] under plain complete randomization: a uniformly random set of
    T clusters is treated, T = K/2 for even K, and for odd K either (K +- 1)/2 with probability 1/2
    each (``random``) or floor(K/2) (``floor``)."""
    n = len(nbrs)
    K = len(set(lab))
    if K % 2 == 0:
        Ts = [(K // 2, F(1))]
    elif rounding == "random":
        Ts = [(K // 2, F(1, 2)), (K // 2 + 1, F(1, 2))]
    else:
        Ts = [(K // 2, F(1))]
    S = [{lab[v] for v in closed(nbrs, u)} for u in range(n)]
    P = [[F(0)] * n for _ in range(n)]
    for u in range(n):
        for v in range(n):
            a = len(S[u] | S[v])
            for T, w in Ts:
                m = T if x == 1 else K - T
                P[u][v] += w * F(falling(m, a), falling(K, a))
    return P


def hop_max(nbrs, score):
    return [max(closed(nbrs, u), key=lambda v: score[v]) for u in range(len(nbrs))]


def brute_probs(nbrs, x, exposures, **kw):
    """Average the conditional probabilities over every ranking of the units."""
    n = len(nbrs)
    PI = [[F(0)] * n for _ in range(n)]
    perms = list(itertools.permutations(range(n)))
    for perm in perms:
        P = exposures(nbrs, hop_max(nbrs, perm), x, **kw)
        for u in range(n):
            for v in range(n):
                PI[u][v] += P[u][v]
    return [[p / len(perms) for p in row] for row in PI]


# ---------------------------------------------------------------------------------------------
# the counterexample graph's clusterings, exactly


def cex_clusterings():
    """Every 1-hop-max clustering of ``CEX`` with its exact probability.

    The clustering depends on the ranking only through the order within each component. The
    path's order is enumerated (6 orders); each K4 is always one cluster; in the hub component
    the hub's label is the top unit t of the component (probability 1/11 each), units sharing
    t's blob join t, and the other blob's units take the top of that blob plus the hub, which
    given t is uniform over its six units. ``test_hub_component_reduction`` checks this against
    every ranking on smaller hub components."""
    A, C = list(range(12, 17)), list(range(17, 22))
    hub_cases = [(F(1, 11), dict.fromkeys([11, *A, *C], 11))]
    for blob, other in ((A, C), (C, A)):
        for t in blob:
            for m in [11, *other]:
                lab = dict.fromkeys([11, *blob], t)
                lab.update(dict.fromkeys(other, m))
                hub_cases.append((F(1, 66), lab))
    for perm in itertools.permutations(range(3)):
        lab_p = {u: max(closed(CEX, u), key=lambda v: perm[v]) for u in range(3)}
        for w, lab_h in hub_cases:
            lab = [0] * 22
            for u in range(22):
                if u < 3:
                    lab[u] = lab_p[u]
                elif u < 7:
                    lab[u] = 3
                elif u < 11:
                    lab[u] = 7
                else:
                    lab[u] = lab_h[u]
            yield F(1, 6) * w, lab


def cex_probs(x, exposures, **kw):
    PI = [[F(0)] * 22 for _ in range(22)]
    for w, lab in cex_clusterings():
        P = exposures(CEX, lab, x, **kw)
        for u in range(22):
            for v in range(22):
                PI[u][v] += w * P[u][v]
    return PI


# ---------------------------------------------------------------------------------------------
# tests


@pytest.mark.parametrize("s", [2, 3])
def test_hub_component_reduction(s):
    """On the hub component with blobs of size s, every ranking gives: one cluster when the hub
    is on top (probability 1/(2s+1)), else clusters of sizes s+1 (the top's blob and the hub) and
    s, with the hub's S = both clusters (cex_clusterings uses s = 5)."""
    n = 2 * s + 1
    blob_a, blob_c = list(range(1, s + 1)), list(range(s + 1, n))
    edges = [(0, v) for v in range(1, n)]
    edges += list(itertools.combinations(blob_a, 2)) + list(itertools.combinations(blob_c, 2))
    nbrs = graph(n, edges)
    counts = {}
    perms = list(itertools.permutations(range(n)))
    for perm in perms:
        lab = hop_max(nbrs, perm)
        top = max(range(n), key=lambda v: perm[v])
        sizes = tuple(sorted((lab.count(k) for k in set(lab)), reverse=True))
        hub_S = len({lab[v] for v in closed(nbrs, 0)})
        assert hub_S == len(sizes)
        if top == 0:
            assert sizes == (n,)
        else:
            assert sizes == (s + 1, s)
            other = blob_c if top in blob_a else blob_a
            m = lab[other[0]]
            assert all(lab[v] == m for v in other)
            assert m == max([0, *other], key=lambda v: perm[v])
        counts[sizes] = counts.get(sizes, 0) + 1
    assert F(counts[(n,)], len(perms)) == F(1, n)


@pytest.mark.parametrize(
    ("n", "edges"),
    [
        (5, [(0, 1), (0, 2), (3, 4)]),  # path + edge
        (6, [(0, 1), (0, 2), (3, 4), (4, 5)]),  # two paths
        (6, [(0, 1), (0, 2), (3, 4), (3, 5), (4, 5)]),  # path + triangle
    ],
)
def test_exposure_code_matches_full_enumeration(n, edges):
    """The exposure code agrees with an independent count over rankings, tie orders and coins
    on small graphs (ties are broken uniformly at random here, by enumeration)."""
    nbrs = graph(n, edges)
    for x in (0, 1):
        perms = list(itertools.permutations(range(n)))
        tot = [[F(0)] * n for _ in range(n)]
        for perm in perms:
            lab = hop_max(nbrs, perm)
            clusters = sorted(set(lab))
            size = {k: lab.count(k) for k in clusters}
            levels = sorted(set(size.values()), reverse=True)
            groups = [[k for k in clusters if size[k] == s] for s in levels]
            orders = list(itertools.product(*[itertools.permutations(g) for g in groups]))
            S = [{lab[v] for v in closed(nbrs, u)} for u in range(n)]
            for o in orders:
                seq = [k for g in o for k in g]
                for bits in itertools.product([0, 1], repeat=(len(seq) + 1) // 2):
                    z = {k: bits[t // 2] ^ (t % 2) for t, k in enumerate(seq)}
                    e = [all(z[k] == x for k in S[u]) for u in range(n)]
                    w = F(1, len(perms) * len(orders) * 2 ** ((len(seq) + 1) // 2))
                    for u in range(n):
                        for v in range(n):
                            tot[u][v] += w * (e[u] and e[v])
        # average of the exposure code over all tie orders = random tie-breaking
        code = [[F(0)] * n for _ in range(n)]
        for perm in perms:
            lab = hop_max(nbrs, perm)
            clusters = sorted(set(lab))
            ties = list(itertools.permutations(clusters))
            for rk in ties:
                rank = {k: t for t, k in enumerate(rk)}
                P = paired_exposures(nbrs, lab, x, tie=rank.__getitem__)
                for u in range(n):
                    for v in range(n):
                        code[u][v] += P[u][v] / (len(perms) * len(ties))
        assert code == tot


def test_lemma_B_6_complete_counterexample():
    """lemma_B_6_complete_counterexample: dist(0, 11) > 4, and for both arms
    Pr(E_0) = 2/11, Pr(E_11) = 1/22, Pr(E_0 and E_11) = 1/66 > 1/121."""
    assert 11 not in ball(CEX, 4, 0)
    for x in (0, 1):
        for tie in (lambda k: k, lambda k: -k):  # the only tie (the two K4s) never matters
            PI = cex_probs(x, paired_exposures, tie=tie)
            assert (PI[0][0], PI[11][11], PI[0][11]) == (F(2, 11), F(1, 22), F(1, 66))
            assert PI[0][11] / (PI[0][0] * PI[11][11]) == F(11, 6)


@pytest.mark.parametrize("p_odd", [F(0), F(1, 4), F(1, 2), F(1)])
def test_counterexample_any_odd_cluster_rule(p_odd):
    """The counterexample holds whatever is done with an odd cluster out: treating it with any
    probability q gives ratio (1/6 + q/3) / ((1/6 + q/3)/11 + 10q/33) > 1 for the treated arm."""
    PI = cex_probs(1, paired_exposures, p_odd=p_odd)
    ratio = PI[0][11] / (PI[0][0] * PI[11][11])
    q = p_odd
    assert ratio == (F(1, 6) + q / 3) / ((F(1, 6) + q / 3) / 11 + 10 * q / 33)
    assert ratio > 1


@pytest.mark.parametrize(
    ("rounding", "x", "ratio"),
    [("random", 1, F(46, 135)), ("floor", 1, F(550, 5481)), ("floor", 0, F(4510, 9657))],
)
def test_plain_complete_randomization_on_counterexample(rounding, x, ratio):
    """Plain complete randomization (a uniformly random half of the clusters) has no parity
    effect, and on the same graph the pair is strongly negatively dependent."""
    PI = cex_probs(x, plain_cr_exposures, rounding=rounding)
    assert PI[0][11] / (PI[0][0] * PI[11][11]) == ratio < 1


def test_theorem_4_6_bound_still_holds_on_counterexample():
    """Theorem 4.6's bound loses its proof but holds on this graph: the largest Var(Y-hat) over
    responses in {0, 1} (the variance is convex in y, and units with the same closed
    neighborhood have identical exposures, so whole classes suffice) is 0.461 < 1.536."""
    for x in (0, 1):
        PI = cex_probs(x, paired_exposures)
        pi = [PI[u][u] for u in range(22)]
        M = [[PI[u][v] / (pi[u] * pi[v]) - 1 for v in range(22)] for u in range(22)]
        bound = sum(F(len(ball(CEX, 4, u))) / pi[u] for u in range(22)) / 22**2
        classes = [
            [0],
            [1],
            [2],
            list(range(3, 7)),
            list(range(7, 11)),
            [11],
            list(range(12, 17)),
            list(range(17, 22)),
        ]
        worst = F(0)
        for pick in itertools.product([0, 1], repeat=len(classes)):
            y = [0] * 22
            for c, p in zip(classes, pick, strict=True):
                for u in c:
                    y[u] = p
            var = sum(M[u][v] * y[u] * y[v] for u in range(22) for v in range(22)) / 22**2
            worst = max(worst, var)
        assert worst < bound
        assert abs(float(worst) - 0.4608) < 1e-4 and abs(float(bound) - 1.5360) < 1e-4


def test_counterexample_monte_carlo_whole_graph():
    """An independent whole-graph simulation (uniform draws for all 22 units, 1-hop-max, random
    tie order, exact coin average) agrees with the exact values."""
    rng = random.Random(20261129)
    N = 20000
    acc = [0.0, 0.0, 0.0]
    for _ in range(N):
        xs = [rng.random() for _ in range(22)]
        lab = hop_max(CEX, xs)
        r = {k: rng.random() for k in set(lab)}
        P = paired_exposures(CEX, lab, 1, tie=r.__getitem__)
        acc[0] += float(P[0][0])
        acc[1] += float(P[11][11])
        acc[2] += float(P[0][11])
    pi, pj, pij = (a / N for a in acc)
    # standard errors are below 0.002, 0.0015 and 0.001
    assert abs(pi - 2 / 11) < 0.01
    assert abs(pj - 1 / 22) < 0.008
    assert abs(pij - 1 / 66) < 0.005
    assert pij > pi * pj
