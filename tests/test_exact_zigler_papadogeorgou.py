# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/ZiglerPapadogeorgou/`.

Zigler & Papadogeorgou (arXiv:1807.08660v1), bipartite causal inference with interference.
Every check enumerates a finite assignment law over the interventional units and computes in
exact rational arithmetic (`fractions.Fraction`).

Model: interventional units 0..P-1, outcome units with interference sets S[j] (sorted tuples).
Under structured SUTVA outcome j depends on the local assignment z[S[j]] only, so Y[j] maps a
tuple aligned with S[j] to a value. An allocation strategy pi(j, i, a, s) weights the assignment
s of S[j] minus {i}. A design is a dict assignment -> probability.
Paper numbering: equations (1)-(16), Assumptions 1-2.
"""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------- basics


def bits(n):
    return list(itertools.product((0, 1), repeat=n))


def bernoulli(n: int, p) -> dict:
    return {z: math.prod((p if b else 1 - p) for b in z) for z in bits(n)}


def loc(z, s):
    return tuple(z[i] for i in s)


def pi1(design, s, v):
    return sum(pr for z, pr in design.items() if loc(z, s) == v)


def ins(s, i, a, rest):
    """Local assignment on s with unit i at a and the others (in order) from rest."""
    out, it = [], iter(rest)
    for k in s:
        out.append(a if k == i else next(it))
    return tuple(out)


def drop(s, i, v):
    return tuple(b for k, b in zip(s, v) if k != i)


def bern_alloc(alpha):
    return lambda j, i, a, rest: (
        math.prod((alpha if b else 1 - alpha) for b in rest) * F(1)
    )


def Yi(Y, S, pi, j, i, a):  # eq. (2)
    return sum(Y[j][ins(S[j], i, a, r)] * pi(j, i, a, r) for r in bits(len(S[j]) - 1))


def DEij(Y, S, pi, j, i):  # eq. (3)
    return Yi(Y, S, pi, j, i, 1) - Yi(Y, S, pi, j, i, 0)


def IEij(Y, S, pi, pi2, j, i, a):  # eq. (4)
    return Yi(Y, S, pi, j, i, a) - Yi(Y, S, pi2, j, i, a)


def g(S, pi, j, i, a, v):  # gAt
    return pi(j, i, a, drop(S[j], i, v)) if v[S[j].index(i)] == a else F(0)


def rand_Y(S, rng):
    return [{v: F(rng.randint(-9, 9)) for v in bits(len(s))} for s in S]


def rand_design(n, rng, zeros=0):
    w = [F(rng.randint(1, 7)) for _ in range(2**n)]
    for k in rng.sample(range(2**n), zeros):
        w[k] = F(0)
    tot = sum(w)
    return {z: x / tot for z, x in zip(bits(n), w)}


def E(design, f):
    return sum(pr * f(z) for z, pr in design.items() if pr)


# ---------------------------------------------------------------------------- §3.2, Figure 1

TA = [(1, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
TB = [(1, 1, 0), (1, 1, 0), (0, 0, 1), (0, 0, 1)]
TC = [(1, 1, 0), (1, 1, 0), (0, 1, 0), (0, 1, 1)]


def iset(T, j):
    return tuple(i for i, t in enumerate(T[j]) if t)


def eq_or_disjoint(T):
    sets = [set(iset(T, j)) for j in range(len(T))]
    return all(a == b or not (a & b) for a in sets for b in sets)


def test_fig1_partial_structure():
    assert eq_or_disjoint(TA) and eq_or_disjoint(TB) and not eq_or_disjoint(TC)
    assert all(len(iset(TA, j)) == 1 for j in range(4))
    assert iset(TC, 0) == (0, 1)
    assert [j for j in range(4) if TC[j][1]] == [0, 1, 2, 3]  # downwind set of p_2


def test_block_map_characterization_random():
    rng = random.Random(1)
    for _ in range(300):
        P, M = rng.randint(1, 4), rng.randint(1, 4)
        T = [tuple(rng.randint(0, 1) for _ in range(P)) for _ in range(M)]
        if any(sum(r) == 0 for r in T):
            continue
        # block map with clusters labelled by the row sets
        cP = {}
        for j in range(M):
            for i in iset(T, j):
                cP.setdefault(i, frozenset(iset(T, j)))
        is_block = all(
            T[j][i] == int(cP.get(i, frozenset()) == frozenset(iset(T, j)))
            for j in range(M)
            for i in range(P)
        )
        assert is_block == eq_or_disjoint(T)


def test_single_unit_reduction():
    rng = random.Random(2)
    S = [iset(TA, j) for j in range(4)]
    Y = rand_Y(S, rng)
    for alpha in (F(1, 3), F(1, 2)):
        pi = bern_alloc(alpha)
        for j in range(4):
            i = S[j][0]
            assert Yi(Y, S, pi, j, i, 1) == Y[j][(1,)]
            assert DEij(Y, S, pi, j, i) == Y[j][(1,)] - Y[j][(0,)]
            assert IEij(Y, S, pi, bern_alloc(F(3, 4)), j, i, 0) == 0


# ---------------------------------------------------------------------------- §4


def test_eq2_bernoulli_is_full_design_with_unit_fixed():
    """Eq. (2) with the §6 allocation equals E over Bernoulli(alpha) on all plants, A_i := a."""
    rng = random.Random(3)
    S = [iset(TC, j) for j in range(4)]
    Y = rand_Y(S, rng)
    for alpha in (F(1, 3), F(2, 5)):
        D = bernoulli(3, alpha)
        for j in range(4):
            for i in S[j]:
                for a in (0, 1):

                    def f(z, i=i, a=a, j=j):
                        z = list(z)
                        z[i] = a
                        return Y[j][loc(z, S[j])]

                    assert Yi(Y, S, bern_alloc(alpha), j, i, a) == E(D, f)


def test_eq6_eq7_averages():
    rng = random.Random(4)
    S = [iset(TC, j) for j in range(4)]
    Y = rand_Y(S, rng)
    pi, pi2 = bern_alloc(F(1, 3)), bern_alloc(F(3, 5))
    for j in range(4):
        n = len(S[j])

        def YM(a, p, j=j, n=n):
            return sum(Yi(Y, S, p, j, i, a) for i in S[j]) / n

        assert YM(1, pi) - YM(0, pi) == sum(DEij(Y, S, pi, j, i) for i in S[j]) / n
        assert (
            YM(0, pi) - YM(0, pi2)
            == sum(IEij(Y, S, pi, pi2, j, i, 0) for i in S[j]) / n
        )


def test_double_counting_M_vs_P():
    rng = random.Random(5)
    S = [iset(TC, j) for j in range(4)]
    Y = rand_Y(S, rng)
    pi = bern_alloc(F(1, 2))
    de = {(j, i): DEij(Y, S, pi, j, i) for j in range(4) for i in S[j]}
    DEj = [sum(de[j, i] for i in S[j]) / len(S[j]) for j in range(4)]
    down = {i: [j for j in range(4) if i in S[j]] for i in range(3)}
    DEi = [sum(de[j, i] for j in down[i]) / len(down[i]) for i in range(3)]
    assert sum(len(S[j]) * DEj[j] for j in range(4)) == sum(
        len(down[i]) * DEi[i] for i in range(3)
    )
    # Figure 1(c) is not biregular: the two population averages differ in general
    assert sum(DEj) / 4 != sum(DEi) / 3
    # a biregular mapping (each zip 2 plants, each plant 2 zips): they agree
    Sb = [(0, 1), (1, 2), (0, 2)]
    Yb = rand_Y(Sb, rng)
    deb = {(j, i): DEij(Yb, Sb, pi, j, i) for j in range(3) for i in Sb[j]}
    DEjb = [sum(deb[j, i] for i in Sb[j]) / 2 for j in range(3)]
    downb = {i: [j for j in range(3) if i in Sb[j]] for i in range(3)}
    DEib = [sum(deb[j, i] for j in downb[i]) / 2 for i in range(3)]
    assert sum(DEjb) / 3 == sum(DEib) / 3


# ---------------------------------------------------------------------------- §5 clusters

# Witness `Clustered`: plants {0,1} | zips {0,1}; plant {2} | zip {2}; key(j) = j.
CS = [(0, 1), (0, 1), (2,)]
CM = [0, 0, 1]
CKEY = [0, 1, 2]


def Ybark(Y, S, pi, key, cM, a, k):  # eq. (10)
    js = [j for j in range(len(S)) if cM[j] == k]
    return sum(Yi(Y, S, pi, j, key[j], a) for j in js) / len(js)


def hatYk(D, Y, S, pi, key, cM, a, k, z):  # eq. (15)
    js = [j for j in range(len(S)) if cM[j] == k]
    tot = F(0)
    for j in js:
        v = loc(z, S[j])
        w = g(S, pi, j, key[j], a, v)
        if w:
            tot += w * Y[j][v] / pi1(D, S[j], v)
    return tot / len(js)


def hatYpop(D, Y, S, pi, key, cM, a, z, K):  # eq. (16)
    return sum(hatYk(D, Y, S, pi, key, cM, a, k, z) for k in range(K)) / K


@pytest.mark.parametrize("seed", range(6))
def test_cluster_estimator_unbiased_correlated_design(seed):
    """Eqs. (15)-(16) are unbiased under any design with positive cluster propensities,
    including dependence within and across clusters and keys that differ within a cluster."""
    rng = random.Random(seed)
    D = rand_design(3, rng)
    Y = rand_Y(CS, rng)
    pi = bern_alloc(F(rng.randint(1, 4), 5))
    for a in (0, 1):
        for k in (0, 1):
            assert E(
                D, lambda z, a=a, k=k: hatYk(D, Y, CS, pi, CKEY, CM, a, k, z)
            ) == Ybark(Y, CS, pi, CKEY, CM, a, k)


def test_positivity_only_where_weight_nonzero():
    """Assumption 1 is stronger than needed: zero propensity where g = 0 is harmless,
    zero propensity where g != 0 biases the estimator."""
    S, key = [(0, 1)], [0]
    rng = random.Random(7)
    Y = rand_Y(S, rng)
    pi = bern_alloc(F(1, 3))
    a = 1
    # vectors with A_0 = 0 impossible: g = 0 there for a = 1
    D = {(0, 0): F(0), (0, 1): F(0), (1, 0): F(1, 4), (1, 1): F(3, 4)}
    est = lambda z: hatYk(D, Y, S, pi, key, [0], a, 0, z)
    assert E(D, est) == Ybark(Y, S, pi, key, [0], a, 0)
    # (1, 1) impossible though g(1,1) != 0: biased
    D2 = {(0, 0): F(1, 4), (0, 1): F(1, 4), (1, 0): F(1, 2), (1, 1): F(0)}
    est2 = lambda z: hatYk(D2, Y, S, pi, key, [0], a, 0, z)
    Y[0][(1, 1)] = F(5)
    assert E(D2, est2) != Ybark(Y, S, pi, key, [0], a, 0)


def test_eq13_is_not_eq8_counterexample():
    """Witness: DE_{(i*,j)} = (1, 1, 0): eq. (8) gives 2/3, eq. (13) gives 1/2."""
    c = [F(1), F(1), F(0)]
    Y = [
        {v: (c[j] if v[CS[j].index(CKEY[j])] else F(0)) for v in bits(len(CS[j]))}
        for j in range(3)
    ]
    pi = bern_alloc(F(1, 2))
    de = [DEij(Y, CS, pi, j, CKEY[j]) for j in range(3)]
    assert de == c
    DEstar = sum(de) / 3
    DEk = [
        Ybark(Y, CS, pi, CKEY, CM, 1, k) - Ybark(Y, CS, pi, CKEY, CM, 0, k)
        for k in (0, 1)
    ]
    assert DEstar == F(2, 3) and sum(DEk) / 2 == F(1, 2)
    # the estimator (16) targets eq. (13)
    D = bernoulli(3, F(1, 2))
    est = E(
        D,
        lambda z: (
            hatYpop(D, Y, CS, pi, CKEY, CM, 1, z, 2)
            - hatYpop(D, Y, CS, pi, CKEY, CM, 0, z, 2)
        ),
    )
    assert est == F(1, 2)


def test_eq14_is_not_eq9_counterexample():
    """Mirror of `Clustered.IEstar_ne_IEstarK`: outcomes respond only to the non-key plant.

    With alpha = 1/2 and alpha' = 1/4, eq. (9) is 1/6 and eq. (14) is 1/8.
    """
    other = [1, 0, None]
    Y = [
        {
            v: (F(0) if other[j] is None else F(v[CS[j].index(other[j])]))
            for v in bits(len(CS[j]))
        }
        for j in range(3)
    ]
    pi, pi2 = bern_alloc(F(1, 2)), bern_alloc(F(1, 4))
    for a in (0, 1):
        ie = [IEij(Y, CS, pi, pi2, j, CKEY[j], a) for j in range(3)]
        assert ie == [F(1, 4), F(1, 4), 0]
        IEk = [
            Ybark(Y, CS, pi, CKEY, CM, a, k) - Ybark(Y, CS, pi2, CKEY, CM, a, k)
            for k in (0, 1)
        ]
        assert sum(ie) / 3 == F(1, 6)
        assert sum(IEk) / 2 == F(1, 8)
        # the size-weighted repair recovers eq. (9)
        assert F(2, 3) * IEk[0] + F(1, 3) * IEk[1] == F(1, 6)


def test_section6_sign_against_eq4():
    """Under eq. (4), IE(a1, a2) = mean at a1 - mean at a2, so a fall of the outcome mean when the
    allocation moves from a1 to a2 is a positive IE(a1, a2) (section 6 reads it as negative)."""
    S = [(0, 1)]
    Y = [{v: F(-v[1]) for v in bits(2)}]  # treating the non-key plant lowers the outcome
    a1, a2 = F(1, 10), F(458, 1000)
    lo, hi = bern_alloc(a1), bern_alloc(a2)
    change = Yi(Y, S, hi, 0, 0, 0) - Yi(Y, S, lo, 0, 0, 0)
    assert change == a1 - a2 < 0  # fewer events after the move from a1 to a2
    assert IEij(Y, S, lo, hi, 0, 0, 0) == -change > 0


def test_eq1_direct_effect_orientation():
    """Eq. (1) is Y(a) - Y(a'), so a = 0, a' = 1 is not treating minus treating."""
    Y = {0: F(0), 1: F(1)}  # treating raises the outcome by one

    def eq1(a, a2):
        return Y[a] - Y[a2]

    assert eq1(0, 1) == -1  # the text's choice
    assert eq1(1, 0) == 1  # "treating (vs. not treating)"


def test_block_map_same_and_different_clusters():
    """Mirror of `blockMap_same_diff`: equal sets within a cluster, disjoint sets across."""
    for cP in itertools.product(range(2), repeat=3):
        for cM in itertools.product(range(2), repeat=3):
            sets = [{i for i in range(3) if cP[i] == cM[j]} for j in range(3)]
            for j, k in itertools.product(range(3), repeat=2):
                if cM[j] == cM[k]:
                    assert sets[j] == sets[k]
                else:
                    assert not sets[j] & sets[k]


def test_general_covariate_identification():
    """Mirror of `GeneralSuper.integral_gIPW` with the witness propensity (1 + x)/3, x uniform on
    [0, 1]: for every x the propensity-weighted average of eq. (15) is eq. (10), so the identity
    holds under any law of x. Also the witness's floor 1/9."""
    rng = random.Random(23)
    S, key = [(0, 1), (0, 1)], [0, 1]
    pi = bern_alloc(F(1, 2))
    for _ in range(30):
        x = F(rng.randint(0, 1000), 1000)
        f = bernoulli(2, (1 + x) / 3)
        assert sum(f.values()) == 1 and min(f.values()) >= F(1, 9)
        Y = rand_Y(S, rng)
        for a in (0, 1):
            lhs = sum(
                f[z] * sum(g(S, pi, j, key[j], a, z) * Y[j][z] for j in range(2)) / 2 / f[z]
                for z in bits(2)
            )
            assert lhs == sum(Yi(Y, S, pi, j, key[j], a) for j in range(2)) / 2


def test_weighted_identity_random_clusters():
    rng = random.Random(8)
    for _ in range(50):
        K = rng.randint(1, 4)
        sizes = [rng.randint(1, 4) for _ in range(K)]
        d = [[F(rng.randint(-9, 9)) for _ in range(s)] for s in sizes]
        Mtot = sum(sizes)
        unit_avg = sum(sum(x) for x in d) / Mtot
        clus = [sum(x) / len(x) for x in d]
        assert unit_avg == sum(F(sizes[k], Mtot) * clus[k] for k in range(K))
        if len(set(sizes)) == 1:
            assert unit_avg == sum(clus) / K


def test_eq8_estimated_by_unit_average():
    """The 2025 estimator M^-1 sum_j g Y / pi1 is unbiased for eq. (8)."""
    rng = random.Random(9)
    D = rand_design(3, rng)
    Y = rand_Y(CS, rng)
    pi = bern_alloc(F(1, 3))

    def hatY(a, z):
        return (
            sum(
                g(CS, pi, j, CKEY[j], a, loc(z, CS[j]))
                * Y[j][loc(z, CS[j])]
                / pi1(D, CS[j], loc(z, CS[j]))
                for j in range(3)
            )
            / 3
        )

    target = sum(DEij(Y, CS, pi, j, CKEY[j]) for j in range(3)) / 3
    assert E(D, lambda z: hatY(1, z) - hatY(0, z)) == target


def test_DEbarM_estimable_general_mapping():
    """The M-indexed DE (no estimator in the paper) is unbiasedly estimable on Figure 1(c)."""
    rng = random.Random(10)
    S = [iset(TC, j) for j in range(4)]
    D = rand_design(3, rng)
    Y = rand_Y(S, rng)
    pi = bern_alloc(F(2, 5))

    def gavg(j, a, v):
        return sum(g(S, pi, j, i, a, v) for i in S[j]) / len(S[j])

    def hatY(a, z):
        return (
            sum(
                gavg(j, a, loc(z, S[j]))
                * Y[j][loc(z, S[j])]
                / pi1(D, S[j], loc(z, S[j]))
                for j in range(4)
            )
            / 4
        )

    DEbarM = (
        sum(sum(DEij(Y, S, pi, j, i) for i in S[j]) / len(S[j]) for j in range(4)) / 4
    )
    assert E(D, lambda z: hatY(1, z) - hatY(0, z)) == DEbarM


def test_key_allocations_not_implementable():
    """m_0 fixes p_0 at a; m_1 randomizes p_0 with Bernoulli(alpha): the A_0 marginals differ."""
    alpha = F(1, 2)
    pi = bern_alloc(alpha)
    S = CS
    for a in (0, 1):
        h = [{v: g(S, pi, j, CKEY[j], a, v) for v in bits(len(S[j]))} for j in range(2)]
        m0 = sum(w for v, w in h[0].items() if v[0] == a)
        m1 = sum(w for v, w in h[1].items() if v[0] == a)
        assert m0 == 1 and m1 == alpha


# ---------------------------------------------------------------------------- Assumptions 1-2


def test_observational_identification():
    """Joint law mu(omega) e(c(omega))(z): ignorable; IPW with the covariate propensity
    identifies E[Ybar^k]. A kernel that depends on the outcome type breaks it."""
    rng = random.Random(11)
    S = [(0, 1), (0, 1)]
    key = [0, 1]
    pi = bern_alloc(F(1, 2))
    types = list(range(4))
    cov = {0: 0, 1: 0, 2: 1, 3: 1}
    mu = {t: F(rng.randint(1, 5)) for t in types}
    tot = sum(mu.values())
    mu = {t: x / tot for t, x in mu.items()}
    e = {0: bernoulli(2, F(1, 3)), 1: bernoulli(2, F(2, 3))}
    Ys = {t: rand_Y(S, rng) for t in types}
    joint = {(t, z): mu[t] * e[cov[t]][z] for t in types for z in bits(2)}
    # ignorability as conditional independence
    pC = {x: sum(mu[t] for t in types if cov[t] == x) for x in (0, 1)}
    pCZ = {
        (x, z): sum(joint[t, z] for t in types if cov[t] == x)
        for x in (0, 1)
        for z in bits(2)
    }
    for (t, z), p in joint.items():
        assert p * pC[cov[t]] == mu[t] * pCZ[cov[t], z]
    prop = {(x, z): pCZ[x, z] / pC[x] for x in (0, 1) for z in bits(2)}

    def est(t, z, a):
        return (
            sum(g(S, pi, j, key[j], a, z) * Ys[t][j][z] for j in range(2))
            / 2
            / prop[cov[t], z]
        )

    def target(t, a):
        return sum(Yi(Ys[t], S, pi, j, key[j], a) for j in range(2)) / 2

    for a in (0, 1):
        lhs = sum(p * est(t, z, a) for (t, z), p in joint.items())
        rhs = sum(mu[t] * target(t, a) for t in types)
        assert lhs == rhs
    # violate ignorability: within covariate 0, the type with larger outcomes is treated more
    Ys[0] = [{v: F(0) for v in bits(2)} for _ in S]
    Ys[1] = [{v: F(10) for v in bits(2)} for _ in S]
    bad = {0: bernoulli(2, F(1, 5)), 1: bernoulli(2, F(4, 5)), 2: e[1], 3: e[1]}
    joint2 = {(t, z): mu[t] * bad[t][z] for t in types for z in bits(2)}
    pC2 = {x: sum(mu[t] for t in types if cov[t] == x) for x in (0, 1)}
    pCZ2 = {
        (x, z): sum(joint2[t, z] for t in types if cov[t] == x)
        for x in (0, 1)
        for z in bits(2)
    }
    prop2 = {(x, z): pCZ2[x, z] / pC2[x] for x in (0, 1) for z in bits(2)}

    def est2(t, z, a):
        return (
            sum(g(S, pi, j, key[j], a, z) * Ys[t][j][z] for j in range(2))
            / 2
            / prop2[cov[t], z]
        )

    lhs = sum(p * est2(t, z, 1) for (t, z), p in joint2.items())
    rhs = sum(mu[t] * target(t, 1) for t in types)
    assert lhs != rhs


# ---------------------------------------------------------------------------- §5.2 asymptotics
#
# `DesignCLT.lean` and `Superpopulation.lean`. A cluster of size n has n plants and n zip codes,
# every zip code is affected by every plant (T_j = P^k) and the key plant of zip j is plant j.


def full_cluster(n):
    return [tuple(range(n)) for _ in range(n)]


def ipwk(D, Y, n, pi, a, z):
    """Eq. (15) for one full cluster of size n with cluster propensity D[z]."""
    S = full_cluster(n)
    return sum(g(S, pi, j, j, a, z) * Y[j][z] for j in range(n)) / n / D[z]


def ybark(Y, n, pi, a):
    S = full_cluster(n)
    return sum(Yi(Y, S, pi, j, j, a) for j in range(n)) / n


def var(design, f):
    m = E(design, f)
    return E(design, lambda z: (f(z) - m) ** 2)


@pytest.mark.parametrize("seed", range(4))
def test_cluster_variance_formula(seed):
    """Var Y_hat^k = sum_z (sum_j g_j(z) Y_j(z))^2 / (n^2 f(z)) - Ybar^k(a)^2 (exact)."""
    rng = random.Random(100 + seed)
    for n in (1, 2, 3):
        D = rand_design(n, rng)
        Y = rand_Y(full_cluster(n), rng)
        pi = bern_alloc(F(1, 3))
        S = full_cluster(n)
        for a in (0, 1):
            direct = var(D, lambda z: ipwk(D, Y, n, pi, a, z))
            closed = (
                sum(
                    sum(g(S, pi, j, j, a, z) * Y[j][z] for j in range(n)) ** 2
                    / (n * n * D[z])
                    for z in bits(n)
                )
                - ybark(Y, n, pi, a) ** 2
            )
            assert direct == closed


def product(designs):
    """Product design over clusters: assignments are tuples of per-cluster tuples."""
    out = {(): F(1)}
    for D in designs:
        out = {w + (z,): p * q for w, p in out.items() for z, q in D.items()}
    return out


def cluster_population(sizes, ps, rng):
    designs = [bernoulli(n, p) for n, p in zip(sizes, ps)]
    Ys = [rand_Y(full_cluster(n), rng) for n in sizes]
    return designs, Ys


@pytest.mark.parametrize("seed", range(3))
def test_var_clusterAvg_and_unbiased(seed):
    """`Var_clusterAvg`, `E_ipwAvg`: under independent cluster designs,
    Var Y_hat = K^-2 sum_k Var Y_hat^k and E Y_hat = K^-1 sum_k Ybar^k."""
    rng = random.Random(200 + seed)
    sizes, ps = [1, 2, 2, 1], [F(1, 2), F(1, 3), F(2, 5), F(1, 4)]
    designs, Ys = cluster_population(sizes, ps, rng)
    pi = bern_alloc(F(1, 2))
    K = len(sizes)
    P = product(designs)

    def y_hat(w):
        return sum(ipwk(designs[k], Ys[k], sizes[k], pi, 1, w[k]) for k in range(K)) / K

    var_k = [
        var(designs[k], lambda z, k=k: ipwk(designs[k], Ys[k], sizes[k], pi, 1, z))
        for k in range(K)
    ]
    assert var(P, y_hat) == sum(var_k) / K**2
    assert E(P, y_hat) == sum(ybark(Ys[k], sizes[k], pi, 1) for k in range(K)) / K


def Phi(x):
    return 0.5 * (1 + math.erf(x / math.sqrt(2)))


def rinott_err(k, N, B):
    """Mirrors `ExperimentLib.Probability.rinottErr` (ExperimentLib/Probability/RinottError.lean):
    Rinott's Kolmogorov bound for N summands with dependency-neighbourhood size k and
    |summand|/sd <= B."""
    return (
        k * B / math.sqrt(2 * math.pi)
        + 16 * math.sqrt(N) * k**1.5 * B**2
        + 10 * N * k**2 * B**3
    )


def kolmogorov(P, f, mean, sd):
    """sup_s |Pr[(f - mean)/sd <= s] - Phi(s)| for a finite law, checked at every atom from
    both sides (the supremum is attained there)."""
    atoms = {}
    for w, p in P.items():
        t = float((f(w) - mean)) / sd
        atoms[t] = atoms.get(t, 0.0) + float(p)
    cdf, worst = 0.0, 0.0
    for t in sorted(atoms):
        worst = max(worst, abs(cdf - Phi(t)))
        cdf += atoms[t]
        worst = max(worst, abs(cdf - Phi(t)))
    return worst


@pytest.mark.parametrize("K", [2, 4, 6])
def test_design_kolmogorov_bound_sanity(K):
    """Sanity check of `indep_kolmogorov` / `design_kolmogorov` on the exact distribution at
    small K. The meaningful assertion is the per-cluster deviation bound `dev <= 2 B_Y / rho`
    (`abs_ipwk_sub_le`). The Rinott comparison is vacuous here: at these K the bound is about
    110-380 against exact distances 0.05-0.21, so it only checks that the formula is wired up.
    `test_design_kolmogorov_rate` checks the 1/sqrt K scaling."""
    rng = random.Random(300 + K)
    sizes = [1 + (k % 2) for k in range(K)]
    ps = [F(1, 2) if n == 1 else F(1, 3) for n in sizes]
    designs, Ys = cluster_population(sizes, ps, rng)
    pi = bern_alloc(F(1, 2))
    P = product(designs)

    def y_hat(w):
        return sum(ipwk(designs[k], Ys[k], sizes[k], pi, 1, w[k]) for k in range(K)) / K

    mean = E(P, y_hat)
    V = var(P, y_hat)
    assert V > 0
    sd = math.sqrt(V)
    # the actual per-cluster deviation bound, and the paper-level one 2 G B_Y / rho
    dev = max(
        abs(ipwk(designs[k], Ys[k], sizes[k], pi, 1, z) - ybark(Ys[k], sizes[k], pi, 1))
        for k in range(K)
        for z in designs[k]
    )
    BY = max(abs(y) for Y in Ys for Yj in Y for y in Yj.values())
    rho = min(p for D in designs for p in D.values())
    assert dev <= 2 * BY / rho
    dist = kolmogorov(P, y_hat, mean, sd)
    assert dist <= rinott_err(1, K, float(dev) / (K * sd))
    assert dist <= rinott_err(1, K, float(2 * BY / rho) / (K * sd))


def test_rinott_rate_vanishes():
    """`tendsto_rinottErr_one`: rinottErr(1, K, B/sqrt(cK)) = O(1/sqrt K) -> 0."""
    B, c = 3.0, 0.5
    vals = [rinott_err(1, K, B / math.sqrt(c * K)) for K in (10, 10**3, 10**5, 10**7)]
    assert all(x > y for x, y in zip(vals, vals[1:]))
    assert math.isclose(vals[0] / vals[-1], 1000)
    # exactly C/sqrt(K) with C = B/sqrt(2 pi c) + 16 B^2/c + 10 B^3/c^1.5
    C = B / math.sqrt(2 * math.pi * c) + 16 * B**2 / c + 10 * B**3 / c**1.5
    for K in (10, 1000):
        assert math.isclose(rinott_err(1, K, B / math.sqrt(c * K)), C / math.sqrt(K))


# Witness `Asym.Super`: size class s ~ coin(1/2) (n = 1 + s), type omega ~ coin(1/2) is the
# covariate, treatment ~ Bernoulli(1/3) if omega else Bernoulli(2/3).


def superpop_law(Ys):
    law = {}
    for s in (0, 1):
        n = 1 + s
        for om in (0, 1):
            e = bernoulli(n, F(1, 3) if om else F(2, 3))
            for z, pz in e.items():
                law[s, om, z] = F(1, 2) * F(1, 2) * pz
    return law


def superpop_stat(Ys, pi, a, o):
    s, om, z = o
    n = 1 + s
    e = bernoulli(n, F(1, 3) if om else F(2, 3))
    return ipwk(e, Ys[s][om], n, pi, a, z)


def superpop_target(Ys, pi, a, o):
    s, om, _ = o
    return ybark(Ys[s][om], 1 + s, pi, a)


def test_superpop_identification_two_sizes():
    """`E_clusterIPW`: under the mixture law, E[eq. (15)] = E[Ybar^k] (exact), for a and for the
    DE contrast; with Y = 1 the variance is positive (`Asym.Super.var_pos`)."""
    rng = random.Random(400)
    Ys = {s: {om: rand_Y(full_cluster(1 + s), rng) for om in (0, 1)} for s in (0, 1)}
    pi = bern_alloc(F(1, 2))
    law = superpop_law(Ys)
    assert sum(law.values()) == 1
    for a in (0, 1):
        assert E(law, lambda o: superpop_stat(Ys, pi, a, o)) == E(
            law, lambda o: superpop_target(Ys, pi, a, o)
        )
    ones = {
        s: {om: [{v: F(1) for v in bits(1 + s)} for _ in range(1 + s)] for om in (0, 1)}
        for s in (0, 1)
    }
    assert var(law, lambda o: superpop_stat(ones, pi, 1, o)) > 0


def test_superpop_monte_carlo_clt():
    """`sec_5_2_consistent`, `sec_5_2_asymp_normal` by simulation on the witness law: the sample
    mean is close to E[Ybar^k] and the standardized mean has about 95% two-sided coverage."""
    rng = random.Random(401)
    Ys = {s: {om: rand_Y(full_cluster(1 + s), rng) for om in (0, 1)} for s in (0, 1)}
    pi = bern_alloc(F(1, 2))
    law = superpop_law(Ys)
    atoms = list(law)
    weights = [float(law[o]) for o in atoms]
    vals = [float(superpop_stat(Ys, pi, 1, o)) for o in atoms]
    mu = float(E(law, lambda o: superpop_target(Ys, pi, 1, o)))
    sd = math.sqrt(float(var(law, lambda o: superpop_stat(Ys, pi, 1, o))))
    K, reps, hits = 400, 400, 0
    means = []
    for _ in range(reps):
        draw = rng.choices(range(len(atoms)), weights=weights, k=K)
        m = sum(vals[i] for i in draw) / K
        means.append(m)
        hits += abs(math.sqrt(K) * (m - mu) / sd) <= 1.959964
    assert abs(sum(means) / reps - mu) < 3 * sd / math.sqrt(K * reps)
    assert 0.92 <= hits / reps <= 0.98


def test_counterexample_partial_sums():
    """`Counterexample`: Pr(X = n) = q_n = 2^-(n+1), e(n) = q_n. Mass sums to 1, the IPW mean
    sum_n q_n^2 2^(n+1) = sum_n q_n -> 1, the second moment sum_n q_n^2 4^(n+1) = N diverges."""
    for N in (5, 20, 60):
        q = [F(1, 2 ** (n + 1)) for n in range(N)]
        mass = sum(qn * (1 - qn) + qn * qn for qn in q)
        mean = sum(qn * qn * 2 ** (n + 1) for n, qn in enumerate(q))
        second = sum(qn * qn * 4 ** (n + 1) for n, qn in enumerate(q))
        assert mass == mean == 1 - F(1, 2**N)
        assert second == N


def binom_kolmogorov(K, p, y):
    """Exact Kolmogorov distance of the standardized eq. (16) for K identical one-unit clusters
    with Bernoulli(p) assignment and Y(1) = y, Y(0) = 0: Y_hat = (y/p) Bin(K, p)/K."""
    mean, sd = y, math.sqrt(K * p * (1 - p)) * y / p / K
    pmf = [
        math.exp(
            math.lgamma(K + 1) - math.lgamma(m + 1) - math.lgamma(K - m + 1)
            + m * math.log(p) + (K - m) * math.log(1 - p)
        )
        for m in range(K + 1)
    ]
    cdf, worst = 0.0, 0.0
    for m in range(K + 1):
        t = (y / p * m / K - mean) / sd
        worst = max(worst, abs(cdf - Phi(t)))
        cdf += pmf[m]
        worst = max(worst, abs(cdf - Phi(t)))
    return worst, sd


def binom_kolmogorov_window(K, p, y, width=12.0):
    """`binom_kolmogorov` for large K: the pmf on the window mean +- `width` sd, by the ratio
    recursion pmf(m+1)/pmf(m) = (K-m)p/((m+1)(1-p)) from the mode, normalized on the window.
    Hoeffding bounds the mass outside by 2 exp(-2 width^2 p(1-p)) (< 1e-27 for width 12,
    p = 1/3), so the error in every CDF value is below 1e-12 after the float sums. Returns the
    distance, the sd and the largest atom."""
    mean, sd = y, math.sqrt(K * p * (1 - p)) * y / p / K
    bsd = math.sqrt(K * p * (1 - p))
    mode = int((K + 1) * p)
    lo, hi = max(0, int(K * p - width * bsd)), min(K, int(K * p + width * bsd) + 1)
    w = {mode: 1.0}
    for m in range(mode, hi):
        w[m + 1] = w[m] * (K - m) * p / ((m + 1) * (1 - p))
    for m in range(mode, lo, -1):
        w[m - 1] = w[m] * m * (1 - p) / ((K - m + 1) * p)
    tot = sum(w.values())
    cdf, worst = 0.0, 0.0
    for m in range(lo, hi + 1):
        t = (y / p * m / K - mean) / sd
        worst = max(worst, abs(cdf - Phi(t)))
        cdf += w[m] / tot
        worst = max(worst, abs(cdf - Phi(t)))
    return worst, sd, max(w.values()) / tot


def test_design_kolmogorov_rate():
    """`design_kolmogorov` on a closed-form law: K identical one-unit clusters, Bernoulli(1/3),
    Y = 1, B = 2 B_Y / rho. The Rinott bound exceeds 1 (and so says nothing) until K is about
    10^7; at K = 10^7 and 10^8 it is 0.33 and 0.11, so `dist <= bound` is a real check there.
    The exact distance is checked against two facts that hold whatever the lattice phase: it is
    at least half the largest atom (Phi is continuous, so a jump h forces a gap h/2), and
    dist * sqrt K stays below 1 (Berry-Esseen). The bound's exact 1/sqrt K scaling is a property
    of the formula, checked separately."""
    p, y = 1 / 3, 1.0
    rho = min(p, 1 - p)
    bounds = {}
    for K in (100, 1600, 10**7, 10**8):
        if K <= 1600:
            dist, sd = binom_kolmogorov(K, p, y)
            atom = max(
                math.exp(
                    math.lgamma(K + 1) - math.lgamma(m + 1) - math.lgamma(K - m + 1)
                    + m * math.log(p) + (K - m) * math.log(1 - p)
                )
                for m in range(K + 1)
            )
        else:
            dist, sd, atom = binom_kolmogorov_window(K, p, y)
        bound = rinott_err(1, K, 2 * y / rho / (K * sd))
        bounds[K] = bound
        assert dist <= bound
        assert atom / 2 <= dist + 1e-12
        assert dist * math.sqrt(K) < 1.0
        if K >= 10**7:
            assert bound < 1  # the comparison is informative only from here
    # formula scaling: every Rinott term is proportional to 1/sqrt K here
    assert math.isclose(bounds[100] / bounds[1600], 4)
    assert math.isclose(bounds[10**7] / bounds[10**8], math.sqrt(10))


@pytest.mark.parametrize("seed", range(4))
def test_DE_weight_constant(seed):
    """`sec_5_2_design_DE_kolmogorov`: g^1 and g^0 have disjoint supports, so |g^1 - g^0| <= 1
    (not 2), and the per-cluster DE deviation is at most 2 B_Y / rho."""
    rng = random.Random(500 + seed)
    for n in (1, 2, 3):
        S = full_cluster(n)
        pi = bern_alloc(F(rng.randint(1, 4), 5))
        for j in range(n):
            for v in bits(n):
                g1, g0 = g(S, pi, j, j, 1, v), g(S, pi, j, j, 0, v)
                assert g1 * g0 == 0
                assert abs(g1 - g0) <= 1
        D = rand_design(n, rng)
        Y = rand_Y(S, rng)
        BY = max(abs(y) for Yj in Y for y in Yj.values())
        rho = min(D.values())

        def de(z):
            return ipwk(D, Y, n, pi, 1, z) - ipwk(D, Y, n, pi, 0, z)

        target = ybark(Y, n, pi, 1) - ybark(Y, n, pi, 0)
        assert E(D, de) == target
        assert max(abs(de(z) - target) for z in D) <= 2 * BY / rho


# ---------------------------------------------------------------- §5.2 estimated propensity
#
# `EstimatedPropensity.lean`: intercept-only logistic propensity on a binary cluster treatment A,
# stacked score psi = (s_b, g_b - tau), s_b = A(1 + e^-b) - 1, g_b = N (A(1 + e^-b) + (1-A)(1 + e^b)).
# At b0 = logit(pbar): e^-b0 = (1-pbar)/pbar and e^b0 = pbar/(1-pbar), so everything is rational.


def logit_instance(law):
    """law: dict (A, N) -> prob. Returns pbar, tau0, G, the exact influence-function variance
    `logit_tau_influence`, the sandwich V[tau, tau] and the known-propensity variance."""
    pb = sum(p for (a, _), p in law.items() if a)
    u, v = (1 - pb) / pb, pb / (1 - pb)

    def g(a, n):
        return n * (a * (1 + u) + (1 - a) * (1 + v))

    def s(a, n):
        return a * (1 + u) - 1

    def gp(a, n):  # d/db g at b0
        return n * (-a * u + (1 - a) * v)

    def sp(a, n):  # d/db s at b0
        return -a * u

    def Ex(f):
        return sum(p * f(a, n) for (a, n), p in law.items())

    tau = Ex(g)
    A, G = Ex(sp), Ex(gp)
    # Jacobian rows (s, g - tau), columns (b, tau); M = E[psi psi^T]
    J = [[A, F(0)], [G, F(-1)]]
    M = [
        [Ex(lambda a, n: s(a, n) ** 2), Ex(lambda a, n: s(a, n) * (g(a, n) - tau))],
        [Ex(lambda a, n: s(a, n) * (g(a, n) - tau)), Ex(lambda a, n: (g(a, n) - tau) ** 2)],
    ]
    det = J[0][0] * J[1][1] - J[0][1] * J[1][0]
    Ji = [[J[1][1] / det, -J[0][1] / det], [-J[1][0] / det, J[0][0] / det]]
    row = Ji[1]  # tau row of J^{-1}
    sandwich = sum(row[i] * M[i][j] * row[j] for i in range(2) for j in range(2))
    k = G / (1 - pb)
    infl_var = Ex(lambda a, n: (g(a, n) - tau + k * s(a, n)) ** 2)
    known = M[1][1]
    return pb, tau, A, G, infl_var, sandwich, known


def rand_logit_law(rng):
    atoms = [(a, F(rng.randint(-5, 9))) for a in (0, 1) for _ in range(3)]
    w = [F(rng.randint(1, 6)) for _ in atoms]
    tot = sum(w)
    law = {}
    for at, x in zip(atoms, w):
        law[at] = law.get(at, F(0)) + x / tot
    return law


@pytest.mark.parametrize("seed", range(6))
def test_logit_sandwich_and_variance_reduction(seed):
    """`Aj_eq`, `logit_tau_influence`, `sandwich_variance`, `logit_variance_reduction`: the
    jacobian entry is -(1 - pbar); the tau entry of J^-1 M J^-T equals the influence-function
    variance E[(g - tau + G s/(1-pbar))^2], which equals Var g - G^2/(pbar(1-pbar)) <= Var g."""
    pb, tau, A, G, infl_var, sandwich, known = logit_instance(rand_logit_law(random.Random(600 + seed)))
    assert A == -(1 - pb)
    assert sandwich == infl_var
    assert infl_var == known - G**2 / (pb * (1 - pb))
    assert infl_var <= known


def test_logit_witness_values():
    """`Wit`: plant treated w.p. 1/3, Y(1) = 2 or 1 by a fair-coin type, numerator N = A Y
    (a = 1, one plant, so the weight is 1 when treated and 0 otherwise). Then tau0 = E[Y(1)] = 3/2,
    and estimating the propensity strictly reduces the variance (G != 0)."""
    law = {(1, F(2)): F(1, 6), (1, F(1)): F(1, 6), (0, F(0)): F(2, 3)}
    pb, tau, A, G, infl_var, sandwich, known = logit_instance(law)
    assert pb == F(1, 3) and tau == F(3, 2)
    assert G != 0 and infl_var < known
    # infl_var = Var(Y(1))/pbar for this Hajek-type form: Var Y(1) = 1/4
    assert infl_var == F(1, 4) / pb


def test_logit_monte_carlo():
    """`logit_asymp_normal` by simulation: tau_hat = (1+e^-b)mean(NA) + (1+e^b)mean(N(1-A)) at
    b = logit(Abar); K * Var(tau_hat) is near the sandwich variance, not the known-score one."""
    law = {(1, F(2)): F(1, 6), (1, F(1)): F(1, 6), (0, F(0)): F(2, 3)}
    pb, tau, A, G, infl_var, sandwich, known = logit_instance(law)
    rng = random.Random(700)
    atoms = list(law)
    weights = [float(law[o]) for o in atoms]
    K, reps, ests = 400, 1500, []
    for _ in range(reps):
        draw = [atoms[i] for i in rng.choices(range(len(atoms)), weights=weights, k=K)]
        abar = sum(a for a, _ in draw) / K
        if not 0 < abar < 1:
            continue
        m1 = sum(float(n) * a for a, n in draw) / K
        m0 = sum(float(n) * (1 - a) for a, n in draw) / K
        ests.append((1 + (1 - abar) / abar) * m1 + (1 + abar / (1 - abar)) * m0)
    mean = sum(ests) / len(ests)
    kvar = K * sum((x - mean) ** 2 for x in ests) / (len(ests) - 1)
    assert abs(mean - float(tau)) < 0.02
    assert abs(kvar / float(infl_var) - 1) < 0.12
    assert kvar < float(known)


@pytest.mark.parametrize("seed", range(4))
def test_logit_influence_score_choice(seed):
    """The Lean instance uses s = A/sigma(b) - 1 (Jacobian -(1 - pbar)), not the likelihood score
    s* = A - sigma(b) (Jacobian -pbar(1 - pbar)). Both have the root sigma(b) = Abar, and the
    tau influence functions g - tau - (G/J) s agree pointwise, so the sandwich is the same."""
    law = rand_logit_law(random.Random(800 + seed))
    pb = sum(p for (a, _), p in law.items() if a)
    u, v = (1 - pb) / pb, pb / (1 - pb)
    tau = sum(p * n * (a * (1 + u) + (1 - a) * (1 + v)) for (a, n), p in law.items())
    G = sum(p * n * (-a * u + (1 - a) * v) for (a, n), p in law.items())
    J1, J2 = -(1 - pb), -pb * (1 - pb)
    for a, n in law:
        g = n * (a * (1 + u) + (1 - a) * (1 + v))
        if1 = g - tau - G / J1 * (a * (1 + u) - 1)
        if2 = g - tau - G / J2 * (a - pb)
        assert if1 == if2


def sat_sandwich(law):
    """Saturated logistic model, `EstimatedSaturated.lean`. law: dict (cell, A, N) -> prob.
    Builds the stacked score (s_{b_c} e_c, g - tau) at theta_0, its Jacobian V and meat M, and
    returns the tau entry of V^-1 M V^-T, the influence-function variance of `sat_tau_influence`,
    the closed form of `sat_variance_reduction` and the known-propensity variance."""
    cells = sorted({c for c, _, _ in law})
    q = {c: sum(p for (c2, _, _), p in law.items() if c2 == c) for c in cells}
    m = {c: sum(p for (c2, a, _), p in law.items() if c2 == c and a) for c in cells}
    pc = {c: m[c] / q[c] for c in cells}
    u = {c: (1 - pc[c]) / pc[c] for c in cells}
    v = {c: pc[c] / (1 - pc[c]) for c in cells}

    def g(c, a, n):
        return n * (a * (1 + u[c]) + (1 - a) * (1 + v[c]))

    def s(c, a, n):
        return a * (1 + u[c]) - 1

    tau = sum(p * g(*o) for o, p in law.items())
    A = {c: sum(p * (-a * u[c]) for (c2, a, n), p in law.items() if c2 == c) for c in cells}
    G = {c: sum(p * n * (-a * u[c] + (1 - a) * v[c]) for (c2, a, n), p in law.items() if c2 == c)
         for c in cells}
    k = len(cells)
    # psi coordinates: cells 0..k-1, then tau at index k
    def psi(o):
        c, a, n = o
        out = [F(0)] * (k + 1)
        out[cells.index(c)] = s(*o)
        out[k] = g(*o) - tau
        return out
    Mx = [[sum(p * psi(o)[i] * psi(o)[j] for o, p in law.items()) for j in range(k + 1)]
          for i in range(k + 1)]
    # tau row of V^-1: V = diag(A) in the cell block, row tau = (G_c, -1)
    row = [G[c] / A[c] for c in cells] + [F(-1)]
    sandwich = sum(row[i] * Mx[i][j] * row[j] for i in range(k + 1) for j in range(k + 1))
    infl = sum(p * (g(*o) - tau + G[o[0]] / (q[o[0]] * (1 - pc[o[0]])) * s(*o)) ** 2
               for o, p in law.items())
    known = sum(p * (g(*o) - tau) ** 2 for o, p in law.items())
    closed = known - sum(G[c] ** 2 / (q[c] * pc[c] * (1 - pc[c])) for c in cells)
    return A, q, pc, sandwich, infl, closed, known


@pytest.mark.parametrize("seed", range(6))
def test_sat_sandwich_and_variance_reduction(seed):
    """`AS_eq`, `sat_tau_influence`, `sat_variance_reduction`, `sat_variance_le`: random finite laws
    with three cells, each with both treatments (exact rationals)."""
    rng = random.Random(900 + seed)
    law = {}
    for c in range(3):
        for a in (0, 1):
            for _ in range(2):
                o = (c, a, F(rng.randint(-4, 8)))
                law[o] = law.get(o, F(0)) + F(rng.randint(1, 5))
    tot = sum(law.values())
    law = {o: p / tot for o, p in law.items()}
    A, q, pc, sandwich, infl, closed, known = sat_sandwich(law)
    for c in A:
        assert A[c] == -q[c] * (1 - pc[c])
    assert sandwich == infl == closed
    assert closed <= known
