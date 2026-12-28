"""Exact-enumeration checks mirroring ``ExperimentLib/Papers/DifferencesInNeighbors``: Peng, Ye &
Zheng, "Differences-in-Neighbors for Network Interference in Experiments" (arXiv:2503.02271).

Everything is exact (``fractions.Fraction``): Bernoulli designs are explicit probability tables
over all assignments of 2-6 units (or clusters), potential outcomes are arbitrary tables
satisfying neighborhood interference, and the expectations of the estimators are computed by
summing over every assignment. See ``docs/notes/differences-in-neighbors-proof-check.md``.
"""

import itertools
import math
import random
from fractions import Fraction as F

# ---------------------------------------------------------------------------------------------
# designs, graphs, outcomes


def allocs(n):
    return list(itertools.product([0, 1], repeat=n))


def upd(z, i, b):
    z = list(z)
    z[i] = b
    return tuple(z)


def bern(pi):
    """Bernoulli design with unit probabilities ``pi`` (any reals: a signed weighting)."""
    D = {}
    for z in allocs(len(pi)):
        w = F(1)
        for i, p in enumerate(pi):
            w *= p if z[i] else 1 - p
        D[z] = w
    return D


def E(D, f):
    return sum(w * f(z) for z, w in D.items())


def bern_poly(pi, f):
    return E(bern(pi), f)


def marg(pi, f, k):
    """``margEffect``: the partial derivative of the Bernoulli polynomial in coordinate k."""
    return bern_poly(pi, lambda z: f(upd(z, k, 1))) - bern_poly(pi, lambda z: f(upd(z, k, 0)))


def random_graph(n, rng, prob=F(1, 2)):
    nb = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < prob:
                nb[i].add(j)
                nb[j].add(i)
    return [sorted(s) for s in nb]


def nia_outcome(G, rng, lo=-5, hi=5):
    """Random outcomes satisfying neighborhood interference: y_i depends on z_i and z_{N_i}."""
    tabs = [
        {
            (zi, w): F(rng.randint(lo, hi))
            for zi in (0, 1)
            for w in itertools.product([0, 1], repeat=len(nbrs))
        }
        for nbrs in G
    ]

    def y(i, z):
        return tabs[i][(z[i], tuple(z[j] for j in G[i]))]

    return y


def eta(p, b):
    return 1 / p if b else -1 / (1 - p)


def xi(p, b):
    return (1 - p) / p if b else p / (1 - p)


def gate(y, n):
    return sum(y(i, (1,) * n) - y(i, (0,) * n) for i in range(n)) / F(n)


def cond_out(y, i, b):
    """The paper's f_i^b, as a function of the full assignment (own coordinate overwritten)."""
    return lambda z: y(i, upd(z, i, b))


def sdiff(h, j, k, z):
    """Second finite difference Delta_jk h(z) (the paper's definition)."""
    return (
        h(upd(upd(z, j, 1), k, 1))
        - h(upd(upd(z, j, 0), k, 1))
        - h(upd(upd(z, j, 1), k, 0))
        + h(upd(upd(z, j, 0), k, 0))
    )


def smooth_eps(y, G, i):
    """The smallest eps for which both f_i^0 and f_i^1 are eps-smooth on pairs in N_i."""
    n = len(G)
    best = F(0)
    for b in (0, 1):
        h = cond_out(y, i, b)
        for j in G[i]:
            for k in G[i]:
                if j != k:
                    for z in allocs(n):
                        best = max(best, abs(sdiff(h, j, k, z)))
    return best


# ---------------------------------------------------------------------------------------------
# the estimators


def dn(G, p, y, z):
    """eq. (DN-assignment-view): credit assignment."""
    n = len(G)
    return (
        sum(
            (eta(p, z[i]) + xi(p, z[i]) * sum(eta(p, z[j]) for j in G[i])) * y(i, z)
            for i in range(n)
        )
        / n
    )


def dn_neighbor_form(G, p, y, z):
    """eq. (DN-p-probability)."""
    n = len(G)
    return (
        sum(eta(p, z[i]) * (sum(y(j, z) * xi(p, z[j]) for j in G[i]) + y(i, z)) for i in range(n))
        / n
    )


def dn_half_form(G, y, z):
    """eq. (DN-equal-probability), p = 1/2."""
    n = len(G)
    p = F(1, 2)
    return sum(eta(p, z[i]) * sum(y(j, z) for j in [i, *G[i]]) for i in range(n)) / n


def ht_printed(G, p, y, z):
    n = len(G)
    tot = F(0)
    for i in range(n):
        t = math.prod((F(z[j]) / p for j in G[i]), start=F(1))
        c = math.prod((F(1 - z[j]) / (1 - p) for j in G[i]), start=F(1))
        tot += (t - c) * y(i, z)
    return tot / n


def ht_closed(G, p, y, z):
    n = len(G)
    tot = F(0)
    for i in range(n):
        S = [i, *G[i]]
        t = math.prod((F(z[j]) / p for j in S), start=F(1))
        c = math.prod((F(1 - z[j]) / (1 - p) for j in S), start=F(1))
        tot += (t - c) * y(i, z)
    return tot / n


def E_dn_formula(G, p, y):
    """Target 3: (1/N) sum_i [F^1 - F^0 + (1-p) sum_j d_j F^1 + p sum_j d_j F^0]."""
    n = len(G)
    pv = [p] * n
    tot = F(0)
    for i in range(n):
        f1, f0 = cond_out(y, i, 1), cond_out(y, i, 0)
        tot += bern_poly(pv, f1) - bern_poly(pv, f0)
        tot += sum((1 - p) * marg(pv, f1, j) + p * marg(pv, f0, j) for j in G[i])
    return tot / n


# ---------------------------------------------------------------------------------------------
# the exact multilinear remainder (rem2) of the Lean file


def pvl(a, p, lst, n):
    return [a if u in lst else p for u in range(n)]


def tel1(a, p, g, lst, n):
    if not lst:
        return F(0)
    j, rest = lst[0], lst[1:]
    return marg(pvl(a, p, rest, n), g, j) + tel1(a, p, g, rest, n)


def fdiff(g, k):
    return lambda z: g(upd(z, k, 1)) - g(upd(z, k, 0))


def rem2(a, p, f, lst, n):
    if not lst:
        return F(0)
    k, rest = lst[0], lst[1:]
    return tel1(a, p, fdiff(f, k), rest, n) + rem2(a, p, f, rest, n)


# ---------------------------------------------------------------------------------------------
# Target 1: moments


def test_moments():
    for p in [F(1, 10), F(1, 3), F(1, 2), F(7, 9)]:

        def coin(h, p=p):
            return p * h(1) + (1 - p) * h(0)

        assert coin(lambda b: eta(p, b)) == 0
        assert coin(lambda b: abs(eta(p, b))) == 2
        assert coin(lambda b: xi(p, b)) == 1
        assert coin(lambda b: eta(p, b) ** 2) == 1 / (p * (1 - p))
        assert coin(lambda b: xi(p, b) ** 2) == (3 * p**2 - 3 * p + 1) / (p * (1 - p))
        assert coin(lambda b: eta(p, b) * xi(p, b)) == (1 - 2 * p) / (p * (1 - p))
        assert coin(lambda b: xi(p, b) * abs(eta(p, b))) == (2 * p**2 - 2 * p + 1) / (p * (1 - p))
        for b in (0, 1):
            assert xi(p, b) == p * (1 - p) * eta(p, b) ** 2
            assert eta(p, b) == (b - p) / (p * (1 - p))
    assert xi(F(1, 2), 0) == xi(F(1, 2), 1) == 1


# ---------------------------------------------------------------------------------------------
# Target 2: the three forms


def test_forms_and_half():
    rng = random.Random(2)
    for _ in range(5):
        n = rng.randint(2, 5)
        G = random_graph(n, rng)
        y = nia_outcome(G, rng)
        for p in [F(1, 3), F(1, 2), F(3, 4)]:
            for z in allocs(n):
                assert dn(G, p, y, z) == dn_neighbor_form(G, p, y, z)
        for z in allocs(n):
            half = dn(G, F(1, 2), y, z)
            assert half == dn_half_form(G, y, z)
            # = HT direct (Causalean htEst) + neighbor-sum HT AIE (htAIE)
            ht = sum(eta(F(1, 2), z[i]) * y(i, z) for i in range(n)) / n
            aie = sum(eta(F(1, 2), z[i]) * y(j, z) for i in range(n) for j in G[i]) / n
            assert half == ht + aie


def test_half_unbiased_for_aoe():
    """E[DN] at p = 1/2 is Hu-Li-Wager's AOE = ADE + AIE."""
    rng = random.Random(3)
    for _ in range(4):
        n = rng.randint(2, 5)
        G = random_graph(n, rng)
        y = nia_outcome(G, rng)
        D = bern([F(1, 2)] * n)
        aoe = sum(
            E(D, lambda z, i=i, j=j: y(j, upd(z, i, 1)) - y(j, upd(z, i, 0)))
            for i in range(n)
            for j in range(n)
        ) / F(n)
        assert E(D, lambda z: dn(G, F(1, 2), y, z)) == aoe


# ---------------------------------------------------------------------------------------------
# Target 3: exact first-order expectation (no NIA needed)


def test_E_dn_formula_any_outcomes():
    rng = random.Random(4)
    for _ in range(5):
        n = rng.randint(2, 4)
        G = random_graph(n, rng)
        tab = {(j, z): F(rng.randint(-5, 5)) for j in range(n) for z in allocs(n)}
        y = lambda j, z: tab[(j, z)]  # noqa: E731  (arbitrary, not NIA)
        for p in [F(1, 4), F(1, 2), F(2, 3)]:
            assert E(bern([p] * n), lambda z: dn(G, p, y, z)) == E_dn_formula(G, p, y)


# ---------------------------------------------------------------------------------------------
# Target 4: Theorem 1, exact remainder, sharp constant, tightness


def test_bias_exact_remainder_and_bound():
    rng = random.Random(5)
    for _ in range(6):
        n = rng.randint(2, 5)
        G = random_graph(n, rng, F(2, 3))
        y = nia_outcome(G, rng)
        for p in [F(1, 5), F(1, 2), F(3, 5)]:
            bias = gate(y, n) - E(bern([p] * n), lambda z: dn(G, p, y, z))
            rem = sum(
                (1 - p) ** 2 * rem2(F(1), p, cond_out(y, i, 1), G[i], n)
                - p**2 * rem2(F(0), p, cond_out(y, i, 0), G[i], n)
                for i in range(n)
            ) / F(n)
            assert bias == rem
            eps = [smooth_eps(y, G, i) for i in range(n)]
            sharp = sum(
                ((1 - p) ** 2 + p**2) * F(len(G[i]) * (len(G[i]) - 1), 2) * eps[i] for i in range(n)
            ) / F(n)
            assert abs(bias) <= sharp
            d = max(len(s) for s in G)
            assert sharp <= d**2 * max(eps)


def test_bias_bound_tight():
    """f^1 = eps sum_{j<k} z_j z_k, f^0 = -f^1 attains ((1-p)^2+p^2) C(d,2) eps."""
    n = 4
    G = [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]]  # K4, d = 3
    eps = F(1)

    def y(i, z):
        s = sum(z[j] * z[k] for j in G[i] for k in G[i] if j < k)
        return eps * s if z[i] else -eps * s

    for p in [F(1, 3), F(1, 2)]:
        bias = gate(y, n) - E(bern([p] * n), lambda z: dn(G, p, y, z))
        assert bias == ((1 - p) ** 2 + p**2) * 3 * eps
        assert all(smooth_eps(y, G, i) == eps for i in range(n))
    # at p = 1/2 the sharp bound d(d-1)/4 eps is 4d/(d-1) = 6 times smaller than d^2 eps
    assert F(3 * 2, 4) * 6 == 9


# ---------------------------------------------------------------------------------------------
# Target 5: cluster DN, block lemma, cluster bias, main-text definition


def block_diff(h, A, B, z):
    def setv(w, S, b):
        return tuple(b if u in S else w[u] for u in range(len(w)))

    return (
        h(setv(setv(z, B, 1), A, 1))
        - h(setv(setv(z, B, 1), A, 0))
        - h(setv(setv(z, B, 0), A, 1))
        + h(setv(setv(z, B, 0), A, 0))
    )


def test_block_lemma():
    rng = random.Random(6)
    n = 5
    for _ in range(20):
        tab = {z: F(rng.randint(-6, 6)) for z in allocs(n)}
        h = lambda z: tab[z]  # noqa: E731
        eps = max(abs(sdiff(h, j, k, z)) for j in range(n) for k in range(n) for z in allocs(n))
        A, B = [0, 1], [2, 3, 4]
        for z in allocs(n):
            assert abs(block_diff(h, A, B, z)) <= len(A) * len(B) * eps


def dn_cluster(G, clus, p, y, Z, main_text=False):
    n = len(G)
    z = tuple(Z[clus[u]] for u in range(n))
    tot = F(0)
    for i in range(n):
        nc = {clus[j] for j in G[i]}
        if not main_text:
            nc.discard(clus[i])
        w = eta(p, Z[clus[i]]) + xi(p, Z[clus[i]]) * sum(eta(p, Z[c]) for c in nc)
        tot += w * y(i, z)
    return tot / n


def test_cluster_bias_bound():
    rng = random.Random(7)
    for _ in range(6):
        n = rng.randint(3, 6)
        G = random_graph(n, rng, F(2, 3))
        k = rng.randint(1, n)
        clus = [rng.randrange(k) for _ in range(n)]
        y = nia_outcome(G, rng)
        for p in [F(1, 3), F(1, 2)]:
            D = bern([p] * k)
            bias = gate(y, n) - E(D, lambda Z: dn_cluster(G, clus, p, y, Z))
            bound = F(0)
            paper = F(0)
            for i in range(n):
                eps = smooth_eps(y, G, i)
                m = {}
                for j in G[i]:
                    if clus[j] != clus[i]:
                        m[clus[j]] = m.get(clus[j], 0) + 1
                cut = sum(m.values())
                e2 = F(cut**2 - sum(v**2 for v in m.values()), 2)
                bound += ((1 - p) ** 2 + p**2) * e2 * eps
                paper += cut**2 * eps
                assert e2 <= F(cut * (cut - 1), 2)
            assert abs(bias) <= bound / n <= paper / n


def test_cluster_main_text_counterexample():
    """Two adjacent units in one cluster, y_i = z_i: the main-text N_i^C gives bias (1-p)/p."""
    G = [[1], [0]]
    clus = [0, 0]
    y = lambda i, z: F(z[i])  # noqa: E731  (no interference: eps = 0)
    for p in [F(1, 4), F(1, 2), F(2, 3)]:
        D = bern([p])
        assert E(D, lambda Z: dn_cluster(G, clus, p, y, Z)) == 1 == gate(y, 2)
        main = E(D, lambda Z: dn_cluster(G, clus, p, y, Z, main_text=True))
        assert main == 1 / p
        assert main - gate(y, 2) == (1 - p) / p


# ---------------------------------------------------------------------------------------------
# Target 6: Horvitz-Thompson


def test_ht_printed_biased_closed_unbiased():
    G = [[1], [0]]
    y = lambda i, z: F(z[i])  # noqa: E731
    for p in [F(1, 3), F(1, 2)]:
        D = bern([p, p])
        assert E(D, lambda z: ht_printed(G, p, y, z)) == 0
        assert gate(y, 2) == 1
    rng = random.Random(8)
    for _ in range(5):
        n = rng.randint(2, 5)
        G = random_graph(n, rng)
        y = nia_outcome(G, rng)
        for p in [F(1, 3), F(1, 2)]:
            assert E(bern([p] * n), lambda z: ht_closed(G, p, y, z)) == gate(y, n)


# ---------------------------------------------------------------------------------------------
# Target 7: multiplicative model


def test_multiplicative_second_difference():
    rng = random.Random(9)
    n = 5
    S = [0, 1, 2, 3, 4]
    for _ in range(5):
        c0 = F(rng.randint(-3, 3))
        a = [F(rng.randint(-4, 4), 7) for _ in range(n)]

        def h(z, c0=c0, a=a):
            return c0 * math.prod((1 + a[u] * z[u] for u in S), start=F(1))

        for j in S:
            for k in S:
                if j == k:
                    continue
                for z in allocs(n):
                    rest = math.prod((1 + a[u] * z[u] for u in S if u not in (j, k)), start=F(1))
                    assert sdiff(h, j, k, z) == c0 * a[j] * a[k] * rest


def test_multiplicative_eps_scales_as_delta_sq_over_d_sq():
    """With a_l = (delta/d) c_l, eps = O(delta^2/d^2), so d^2 eps does not grow with d."""
    delta, cm = F(1, 2), F(1)
    for d in range(2, 7):
        a = delta * cm / d
        eps = a**2 * (1 + a) ** (d - 2)  # |c0| = 1, every c_l = cm: the worst case
        assert eps <= (delta * cm / d) ** 2 * F(math.exp(float(delta * cm)) + 1e-12)
        assert d * (d - 1) / 2 * eps <= delta**2 * cm**2 * F(math.exp(float(delta * cm))) / 2


# ---------------------------------------------------------------------------------------------
# Review of 2026-12-24: variance claims (findings 6, 9, 11), directed graphs (10), section 6 (12)

H = F(1, 2)


def var(D, f):
    return E(D, lambda z: f(z) ** 2) - E(D, f) ** 2


def sgn(b):
    return 1 if b else -1


def hub(m):
    """Cluster 0 = {h_1..h_m}; leaf cluster l = 1..m has m units, all adjacent to h_l."""
    units = [(0, l) for l in range(m)] + [(l + 1, j) for l in range(m) for j in range(m)]
    idx = {u: i for i, u in enumerate(units)}
    G = [[] for _ in units]
    for l in range(m):
        for j in range(m):
            a, b = idx[(0, l)], idx[(l + 1, j)]
            G[a].append(b)
            G[b].append(a)
    return G, [u[0] for u in units]


def nbr_clusters(G, clus, i):
    return {clus[j] for j in G[i]} - {clus[i]}


def max_exposure(G, clus):
    """n*: the most units whose closed cluster neighborhood contains one cluster."""
    return max(
        sum(c in nbr_clusters(G, clus, i) | {clus[i]} for i in range(len(G))) for c in set(clus)
    )


def one(_i, _z):
    return F(1)


def test_theorem_4_hub_counterexample():
    """d_C = 1, equal clusters, Y = 1, p = 1/2: variance 4 + 4/m, printed bound K * 5/(m + 1)."""
    ratios = []
    for m in (1, 2, 3, 4, 6):
        G, clus = hub(m)
        assert all(len(nbr_clusters(G, clus, i)) == 1 for i in range(len(G)))
        assert all(clus.count(c) == m for c in range(m + 1))
        D = bern([H] * (m + 1))
        for main_text in (False, True):  # no within-cluster edges: both definitions agree
            v = var(D, lambda Z, t=main_text: dn_cluster(G, clus, H, one, Z, main_text=t))
            assert v == 4 + F(4, m)
        ratios.append(v / F(5, m + 1))
    assert ratios == sorted(ratios)
    assert ratios[-1] > 6


def test_theorem_4_misses_a_term_in_p():
    """Two adjacent singleton clusters, Y = 1: the ratio to the printed bound grows like 1/p."""
    ratios = []
    for p in (F(1, 10), F(1, 100), F(1, 1000)):
        v = var(bern([p, p]), lambda Z, p=p: dn_cluster([[1], [0]], [0, 1], p, one, Z))
        ratios.append(v / (F(1, 2) * (1 + 1 / (p * (1 - p)))))
    assert ratios[0] > 16
    assert ratios[1] > 190
    assert ratios[2] > 1990


def dm_cluster(clus, p, y, Z):
    n = len(clus)
    z = tuple(Z[c] for c in clus)
    return sum(eta(p, Z[clus[i]]) * y(i, z) for i in range(n)) / F(n)


def ht_cluster(G, clus, p, y, Z):
    n = len(G)
    z = tuple(Z[c] for c in clus)
    tot = F(0)
    for i in range(n):
        S = nbr_clusters(G, clus, i) | {clus[i]}
        t = math.prod((F(Z[c]) / p for c in S), start=F(1))
        c0 = math.prod((F(1 - Z[c]) / (1 - p) for c in S), start=F(1))
        tot += (t - c0) * y(i, z)
    return tot / n


def test_repaired_variance_bounds():
    """The Lean bounds var_dm_le, var_dn_le_sq, var_htClosed_le and their cluster versions."""
    rng = random.Random(10)
    for _ in range(6):
        n = rng.randint(3, 6)
        G = random_graph(n, rng)
        k = rng.randint(1, n)
        clus = [rng.randrange(k) for _ in range(n)]
        y = nia_outcome(G, rng, -1, 1)
        d = max(len(s) for s in G)
        dc = max(len(nbr_clusters(G, clus, i)) for i in range(n))
        ns = max_exposure(G, clus)
        for p in (F(1, 5), H):
            q = 1 / (p * (1 - p))
            D, DC = bern([p] * n), bern([p] * k)
            pw = lambda e, p=p: (1 / p) ** e + (1 / (1 - p)) ** e  # noqa: E731
            unit = list(range(n))
            assert var(D, lambda z: dm_cluster(unit, p, y, z)) <= (d + 1) ** 2 * q / n
            assert var(D, lambda z: dn(G, p, y, z)) <= (d + 1) ** 4 * q**2 / n
            assert var(D, lambda z: ht_closed(G, p, y, z)) <= (d + 1) ** 2 * pw(d + 1) / n
            r = F(ns, n)
            assert var(DC, lambda Z: dm_cluster(clus, p, y, Z)) <= (dc + 1) * q * r
            assert var(DC, lambda Z: dn_cluster(G, clus, p, y, Z)) <= (dc + 1) ** 3 * q**2 * r
            assert var(DC, lambda Z: ht_cluster(G, clus, p, y, Z)) <= (dc + 1) * pw(dc + 1) * r


def test_dm_variance_lacks_a_degree_factor():
    """Section 5: Var(DM) <= Y^2/(N p (1-p)) = 4/N at p = 1/2 is false."""

    def var_dm(n, y):
        return var(bern([H] * n), lambda z: dm_cluster(list(range(n)), H, y, z))

    # one edge, y_1 = s_2, y_2 = s_1
    assert var_dm(2, lambda i, z: sgn(z[1 - i])) == 4 > F(4, 2)
    # complete graphs, y_i = prod_{j != i} s_j: 4 for every N
    for n in (2, 3, 4, 6):
        y = lambda i, z: math.prod(sgn(z[j]) for j in range(len(z)) if j != i)  # noqa: E731
        assert var_dm(n, y) == 4
    # rings of even length (small world, d = 2, no rewiring), units matched in pairs
    for n in (4, 6, 8):
        assert var_dm(n, lambda i, z: sgn(z[i ^ 1])) == F(8, n) > F(4, n)
    # stars: hub 0, y_leaf = s_leaf s_hub, y_hub = 0: factor d^2/(d+1)
    for d in (2, 4, 6):
        v = var_dm(d + 1, lambda i, z: sgn(z[i]) * sgn(z[0]) if i else 0)
        assert v == F(4 * d**2, (d + 1) ** 2)


def test_table_entries_that_fail():
    # HT on the complete graph on d + 1 units, Y = 1, p = 1/2: 4 * 2^d, against order 2^d/N
    for n in (1, 2, 4, 6):
        G = [[j for j in range(n) if j != i] for i in range(n)]
        assert var(bern([H] * n), lambda z, G=G: ht_closed(G, H, one, z)) == 2 ** (n + 1)
    # cluster DM and HT without edges: half the units in one cluster, the rest singletons
    for m in (2, 5, 9):
        clus = [0] * m + list(range(1, m + 1))
        G = [[] for _ in clus]
        D = bern([H] * (m + 1))
        for est in (
            lambda Z, c=clus: dm_cluster(c, H, one, Z),
            lambda Z, c=clus, G=G: ht_cluster(G, c, H, one, Z),
        ):
            assert var(D, est) == 1 + F(1, m)  # does not vanish as |C| = m + 1 grows


def test_cluster_bias_zero_with_one_neighbor_cluster():
    """Table 2, DN bias: zero on the hub graph although every cut degree is positive."""
    rng = random.Random(11)
    G, clus = hub(2)
    for _ in range(3):
        y = nia_outcome(G, rng)
        for p in (F(1, 3), H):
            assert E(bern([p] * 3), lambda Z: dn_cluster(G, clus, p, y, Z)) == gate(y, len(G))


def test_theorem_2_degree_zero():
    """No edges, y_i = z_i: the variance is (1-p)/(pN), and the printed bound is 0 at d = 0."""
    for n in (1, 3):
        for p in (F(1, 3), H):
            G = [[] for _ in range(n)]
            v = var(bern([p] * n), lambda z: dn(G, p, lambda i, w: F(w[i]), z))
            assert v == (1 - p) / (p * n) > 0


def test_adjacent_covariance():
    """The main-text sketch: adjacent units without a common neighbor are correlated."""
    G = [[1], [0]]
    for p, want in ((H, 3), (F(1, 3), 8)):
        D = bern([p, p])
        t = [
            lambda z, i=i, p=p: (eta(p, z[i]) + xi(p, z[i]) * eta(p, z[G[i][0]])) * z[i]
            for i in (0, 1)
        ]
        assert E(D, lambda z: t[0](z) * t[1](z)) - E(D, t[0]) * E(D, t[1]) == want


def test_appendix_case_bounds_of_theorem_2():
    # a common neighbor of an adjacent pair contributes q + 4, not 8
    for p in (H, F(1, 10)):
        q = 1 / (p * (1 - p))
        D = bern([p] * 3)
        e2 = E(D, lambda z: xi(p, z[0]) * xi(p, z[1]) * eta(p, z[2]) ** 2)
        e1 = E(D, lambda z: xi(p, z[0]) * abs(eta(p, z[2])))
        assert e2 + e1 * e1 == q + 4 >= 8
    # the final polynomial is below the sum of the paper's own case bounds by q d (q - 1)
    for d in range(1, 7):
        for q in (4, 11, 100):
            diag = q + 5 * d * q + 4 * d**2 * q - 8 * d**2 + 8 * d + d * q**2
            adj = d * (8 * d**2 + 4 * q * d + q**2 - 6 * q + 16)
            two = (d**2 - d) * (8 * d**2 + 16 * d + 8 + (q + 4) * d)
            final = 8 * d**4 + q * d**3 + 20 * d**3 + 7 * q * d**2 - 20 * d**2
            final += q**2 * d + 16 * d + q
            assert diag + adj + two - final == q * d * (q - 1)


def test_directed_graph_reading():
    """Edge 0 -> 1, Y_0 = 0, Y_1 = z_0, ATE = 1/2."""
    in_nbrs, out_nbrs = [[], [0]], [[1], []]
    y = lambda i, z: F(z[0]) if i == 1 else F(0)  # noqa: E731
    for p in (H, F(1, 3)):
        D = bern([p, p])
        assert gate(y, 2) == H
        assert E(D, lambda z: dn_neighbor_form(in_nbrs, p, y, z)) == 0  # as printed
        assert E(D, lambda z: dn_neighbor_form(out_nbrs, p, y, z)) == H  # out-neighbors
        assert E(D, lambda z: dn(in_nbrs, p, y, z)) == H  # credit assignment
    # Theorem 2 with d the largest in-degree: unit 0 affects all others, d = 1, Y = 1
    got = []
    for n in (4, 8, 12):
        G = [[]] + [[0]] * (n - 1)
        got.append(var(bern([H] * n), lambda z, G=G: dn(G, H, one, z)))
    assert got == [F(19, 4), F(71, 16), F(155, 36)]


def test_section_6_second_difference():
    """|N_i| = 3, all treated, c_1 = 1, c_2 = 1/5: 36/625, not c_2^2 = 1/25."""
    c0, c1, c2 = F(1), F(1), F(1, 5)

    def f(z):
        return c0 * sum(F(z[0] * b, 3) for b in z) + c1 * math.prod(1 + c2 * b for b in z)

    got = sdiff(f, 1, 2, (1, 1, 1, 1))
    assert got == F(36, 625) == c1 * c2**2 * (1 + c2) ** 2 != c2**2


def test_corollary_1_attained_in_delta():
    """g(x) = +-L sum_{j<k} x_j x_k on K4 has mixed partials L and bias ((1-p)^2+p^2) 3 L delta^2."""
    G = [[j for j in range(4) if j != i] for i in range(4)]
    lip, delta = F(2), F(1, 3)

    def y(i, z):
        x = [delta * b for b in z]
        s = sum(x[j] * x[k] for j in G[i] for k in G[i] if j < k)
        return lip * s if z[i] else -lip * s

    for p in (F(1, 3), H):
        bias = gate(y, 4) - E(bern([p] * 4), lambda z: dn(G, p, y, z))
        assert bias == ((1 - p) ** 2 + p**2) * 3 * lip * delta**2


def test_multiplicative_model_needs_L_a_quarter():
    """Two neighbors, unit coefficients: Delta f = delta^2/4, so any valid L is at least 1/4."""
    for delta in (F(1), F(1, 10), F(1, 1000)):
        f = lambda z, a=delta / 2: (1 + a * z[0]) * (1 + a * z[1])  # noqa: E731
        assert sdiff(f, 0, 1, (0, 0)) == delta**2 / 4
