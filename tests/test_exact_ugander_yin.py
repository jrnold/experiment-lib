# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration checks mirroring Lean M18 (``MixtureDesign.lean``, ``RandomRanking.lean``,
``UganderYin.lean``, ``UganderYinVariance.lean``, ``UganderYinBias.lean``): Ugander & Yin (2023),
"Randomized graph cluster randomization" (J. Causal Inference 11(1); arXiv:2009.02297).

The 1-hop-max clustering depends only on how the uniform draws are ordered, so it is enumerated
exactly over all rankings of the units (weighted: of their tokens, ``w_i`` per unit). Cluster
assignments are enumerated too, so probabilities, means and variances are exact rationals. See
``docs/notes/ugander-yin-proof-check.md``.
"""

import itertools
import math
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------------------------
# graphs and balls


def graph(n, edges):
    nbrs = [set() for _ in range(n)]
    for i, j in edges:
        nbrs[i].add(j)
        nbrs[j].add(i)
    return nbrs


def ball(nbrs, r, i):
    s = {i}
    for _ in range(r):
        s = s | {k for j in s for k in nbrs[j]}
    return s


PATH3 = graph(3, [(0, 1), (1, 2)])
PATH5 = graph(5, [(k, k + 1) for k in range(4)])
PATH6 = graph(6, [(k, k + 1) for k in range(5)])
STAR3 = graph(4, [(0, 1), (0, 2), (0, 3)])
HOUSE = graph(5, [(0, 1), (1, 2), (2, 3), (3, 0), (2, 4), (3, 4)])
BOWTIE = graph(5, [(0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (2, 4)])
SMALL = [PATH5, STAR3, HOUSE, BOWTIE]


def kappa(nbrs):
    """Smallest restricted-growth constant: max |B_{r+1}|/|B_r| over r >= 1."""
    n = len(nbrs)
    return max(
        F(len(ball(nbrs, r + 1, v)), len(ball(nbrs, r, v)))
        for v in range(n)
        for r in range(1, n + 1)
    )


# ---------------------------------------------------------------------------------------------
# 1-hop-max and RGCR


def rankings(nbrs, w=None):
    """All rankings of the tokens. Yields each unit's score (its best token's rank)."""
    n = len(nbrs)
    w = w or [1] * n
    owner = [i for i in range(n) for _ in range(w[i])]
    for perm in itertools.permutations(range(len(owner))):
        score = [-1] * n
        for t, r in enumerate(perm):
            score[owner[t]] = max(score[owner[t]], r)
        yield score


def hop_max(nbrs, score):
    return [max(ball(nbrs, 1, i), key=lambda j: score[j]) for i in range(len(nbrs))]


def clus_set(nbrs, c, i):
    return frozenset(c[j] for j in ball(nbrs, 1, i))


def arm(p, x):
    return p if x else 1 - p


def rgcr_probs(nbrs, p, x, w=None):
    """Exact pi_i and pi_ij under RGCR (1-hop-max + independent cluster randomization)."""
    n = len(nbrs)
    q = arm(p, x)
    rks = list(rankings(nbrs, w))
    pi = [F(0)] * n
    pij = [[F(0)] * n for _ in range(n)]
    for score in rks:
        c = hop_max(nbrs, score)
        S = [clus_set(nbrs, c, i) for i in range(n)]
        for i in range(n):
            pi[i] += q ** len(S[i])
            for j in range(n):
                pij[i][j] += q ** len(S[i] | S[j])
    m = len(rks)
    return [v / m for v in pi], [[v / m for v in row] for row in pij]


def var_hat(pi, pij, y):
    """var_hatY (all-pairs form)."""
    n = len(y)
    return sum(
        (pij[i][j] / (pi[i] * pi[j]) - 1) * y[i] * y[j] for i in range(n) for j in range(n)
    ) / F(n * n)


# ---------------------------------------------------------------------------------------------
# RandomRanking.lean


@pytest.mark.parametrize("m", [3, 4, 5])
def test_uniform_ranks_Pr_above(m):
    """Pr_above: each element of S holds each rank within S with probability 1/|S|."""
    S = list(range(m))
    perms = list(itertools.permutations(range(m + 1)))  # one extra element outside S
    for t in S:
        for k in range(m):
            cnt = sum(1 for th in perms if sum(1 for s in S if th[t] < th[s]) == k)
            assert F(cnt, len(perms)) == F(1, m)


def test_Pr_top_owner_weighted():
    """Lemma B.7 / Pr_top_owner: unit i owns the top token of A with probability w_i/sum_A w."""
    w = [1, 2, 3, 1]
    owner = [i for i in range(4) for _ in range(w[i])]
    A = [0, 1, 2]
    perms = list(itertools.permutations(range(len(owner))))
    for i in A:
        cnt = 0
        for th in perms:
            top = max((t for t in range(len(owner)) if owner[t] in A), key=lambda t: th[t])
            cnt += owner[top] == i
        assert F(cnt, len(perms)) == F(w[i], sum(w[j] for j in A))


def test_block_independence():
    """E_mul_of_orderLocal: statistics of the order on disjoint A, B are independent."""
    rng = random.Random(0)
    A, B = [0, 1, 2], [3, 4]
    patternsA = list(itertools.permutations(A))
    patternsB = list(itertools.permutations(B))
    f = {pat: F(rng.randint(-3, 5)) for pat in patternsA}
    g = {pat: F(rng.randint(-3, 5)) for pat in patternsB}
    perms = list(itertools.permutations(range(6)))  # unit 5 is outside both blocks
    n = len(perms)

    def order(th, blk):
        return tuple(sorted(blk, key=lambda t: th[t]))

    Ef = sum(f[order(th, A)] for th in perms) / n
    Eg = sum(g[order(th, B)] for th in perms) / n
    Efg = sum(f[order(th, A)] * g[order(th, B)] for th in perms) / n
    assert Efg == Ef * Eg


# ---------------------------------------------------------------------------------------------
# MixtureDesign.lean


def test_mixture_eq_3_1_and_jensen():
    """expProb_mixDesign (eq. 3.1) by brute force, and sum_div_expProb_mixDesign_le."""
    nbrs = HOUSE
    n = len(nbrs)
    p = F(1, 2)
    rks = list(rankings(nbrs))
    for x in (True, False):
        pi, _ = rgcr_probs(nbrs, p, x)
        # brute force over cluster assignments of the labels
        brute = [F(0)] * n
        for score in rks:
            c = hop_max(nbrs, score)
            for z in itertools.product([False, True], repeat=n):
                wz = math.prod(arm(p, b) for b in z)
                for i in range(n):
                    if all(z[c[j]] == x for j in ball(nbrs, 1, i)):
                        brute[i] += wz / len(rks)
        assert brute == pi
        # Jensen: sum_i c_i/pi_i <= E_theta sum_i c_i/pi_i(theta)
        cvec = [F(1), F(2), F(0), F(3), F(1)]
        lhs = sum(ci / pii for ci, pii in zip(cvec, pi, strict=True))
        rhs = 0
        for score in rks:
            c = hop_max(nbrs, score)
            rhs += sum(
                ci / arm(p, x) ** len(clus_set(nbrs, c, i)) for i, ci in enumerate(cvec)
            ) / len(rks)
        assert lhs <= rhs


def test_figure_1_arithmetic():
    """Figure 1: fixed clusterings contribute 2 + 2^5 = 34; the even mixture 128/17 ~ 7.5."""
    fixed = 1 / F(1, 2) + 1 / F(1, 32)
    mixed = 2 / ((F(1, 2) + F(1, 32)) / 2)
    assert fixed == 34 and mixed == F(128, 17) and abs(float(mixed) - 7.53) < 0.01


def test_mixture_can_raise_variance():
    """var_mixDesign_ge / E_hatY_mixDesign_cond: mixing a clustering where every unit is lucky
    with one where every unit is unlucky gives Var >= Var_theta E[hatY | theta] = 1/9 for any
    number m of disjoint edges, while each fixed clustering has variance 2/n or 6/n (n = 2m)."""
    for m in (1, 3, 5, 10, 19, 20):
        n = 2 * m
        # pair clustering: pi = 1/2, joint 1/2 within an edge; singletons: pi = 1/4, joint 1/4
        pi = F(3, 8)
        within = (F(1, 2) + F(1, 4)) / 2
        across = (F(1, 4) + F(1, 16)) / 2
        var_mix = (
            n * (1 / pi - 1) + n * (within / pi**2 - 1) + n * (n - 2) * (across / pi**2 - 1)
        ) / F(n * n)
        var_pair = (n * (1 / F(1, 2) - 1) + n * (F(1, 2) / F(1, 4) - 1)) / F(n * n)
        var_single = (n * (1 / F(1, 4) - 1) + n * (F(1, 4) / F(1, 16) - 1)) / F(n * n)
        assert var_pair == F(2, n) and var_single == F(6, n)
        cond = [F(1, 2) / pi, F(1, 4) / pi]  # E[hatY | theta] = pi(theta)/pi
        assert cond == [F(4, 3), F(2, 3)] and sum(cond) / 2 == 1
        between = sum((v - 1) ** 2 for v in cond) / 2
        assert between == F(1, 9)
        assert var_mix >= between
        assert (var_mix > (var_pair + var_single) / 2) == (n > 8)
        if m <= 5:  # brute force: the two clusterings each w.p. 1/2, all cluster assignments
            nbrs = graph(n, [(2 * e, 2 * e + 1) for e in range(m)])
            cl = [[2 * (i // 2) for i in range(n)], list(range(n))]
            out = []
            for c in cl:
                for z in itertools.product([False, True], repeat=n):
                    exposed = [all(z[c[j]] for j in ball(nbrs, 1, i)) for i in range(n)]
                    out.append((F(1, 2 ** (n + 1)), exposed))
            assert all(sum(wt for wt, e in out if e[i]) == pi for i in range(n))  # eq. (3.1)
            est = [(wt, sum(F(int(x)) for x in e) / pi / n) for wt, e in out]
            mean = sum(wt * v for wt, v in est)
            assert mean == 1
            assert sum(wt * (v - mean) ** 2 for wt, v in est) == var_mix


# ---------------------------------------------------------------------------------------------
# UganderYin.lean: exposure lower bounds


@pytest.mark.parametrize("nbrs", SMALL)
@pytest.mark.parametrize("x", [True, False])
def test_thm_4_2_and_positivity(nbrs, x):
    p = F(1, 3)
    pi, _ = rgcr_probs(nbrs, p, x)
    dmax = max(len(s) for s in nbrs)
    k = kappa(nbrs)
    for i in range(len(nbrs)):
        b2 = len(ball(nbrs, 2, i))
        assert pi[i] >= arm(p, x) / b2 >= arm(p, x) / ((1 + dmax) * k)
        assert pi[i] > 0


def test_thm_4_11_and_4_13_weighted():
    """Weighted 1-hop-max: pi_i >= q w_i/sum_{B2(i)} w; with sum_{B2} w <= lam w_i, pi >= q/lam."""
    nbrs = STAR3
    w = [2, 1, 1, 1]
    p = F(1, 2)
    for x in (True, False):
        pi, _ = rgcr_probs(nbrs, p, x, w)
        sums = [sum(w[j] for j in ball(nbrs, 2, i)) for i in range(4)]
        lam = max(F(s, w[i]) for i, s in enumerate(sums))
        for i in range(4):
            assert pi[i] >= arm(p, x) * F(w[i], sums[i])
            assert pi[i] >= arm(p, x) / lam


@pytest.mark.parametrize("nbrs", SMALL)
@pytest.mark.parametrize("p", [F(1, 10), F(1, 3), F(1, 2), F(4, 5)])
def test_thm_4_3(nbrs, p):
    """expProb_rgcr_unit_ge_geom, _treat and the corrected _control."""
    for x in (True, False):
        q = arm(p, x)
        pi, _ = rgcr_probs(nbrs, p, x)
        for i in range(len(nbrs)):
            m, d = len(ball(nbrs, 2, i)), len(nbrs[i])
            general = q / m * ((1 - q**d) / (1 - q) + q**d * (m - d))
            assert general == sum(q ** min(k + 1, d + 1) for k in range(m)) / m  # sum_pow_min
            assert pi[i] >= general
            if m - d >= 1 / (1 - q):  # treatment: q = p; corrected control: q = 1 - p
                assert pi[i] >= F(1, m) * q / (1 - q)


def test_thm_4_3_control_counterexample():
    """thm_4_3_control_counterexample: on the path 0-1-2 at p = 1/10 the paper's condition
    |B2(0)| - d_0 >= 1/(1-p) holds but its control bound is 3 > 1 >= pi^0_0."""
    p = F(1, 10)
    m, d = len(ball(PATH3, 2, 0)), len(PATH3[0])
    assert (m, d) == (3, 1) and m - d >= 1 / (1 - p)
    claimed = F(1, m) * (1 - p) / p
    pi, _ = rgcr_probs(PATH3, p, False)
    assert claimed == 3 and pi[0] < 1 < claimed
    assert not (m - d >= 1 / p)  # the corrected condition fails here


def three_net(nbrs, w, perm):
    """Algorithms 1/4 (greedySeeds, threeNetOf): tokens from the top rank down; an unmarked
    owner becomes a seed and marks B2; every unit joins a nearest seed (ties: smallest label)."""
    n = len(nbrs)
    owner = [i for i in range(n) for _ in range(w[i])]
    seeds, marked = [], set()
    for t in sorted(range(len(owner)), key=lambda t: -perm[t]):
        v = owner[t]
        if v not in marked:
            seeds.append(v)
            marked |= ball(nbrs, 2, v)
    for a in seeds:
        for b in seeds:
            assert a == b or b not in ball(nbrs, 2, a)  # greedySeeds_sep
    assert marked == set(range(n))  # greedySeeds_cover

    def dist(i, s):
        return next(r for r in range(n + 1) if s in ball(nbrs, r, i))

    return [min(seeds, key=lambda s: (dist(i, s), s)) for i in range(n)]


@pytest.mark.parametrize(("nbrs", "w"), [(PATH5, None), (HOUSE, None), (STAR3, [2, 1, 1, 1])])
def test_thm_4_2_and_4_11_three_net(nbrs, w):
    """expProb_rgcr3_unit_ge / _4_11_threeNet: pi_i >= q w_i/sum_{B2(i)} w."""
    n = len(nbrs)
    w = w or [1] * n
    p = F(1, 3)
    perms = list(itertools.permutations(range(sum(w))))
    for x in (True, False):
        q = arm(p, x)
        pi = [F(0)] * n
        for perm in perms:
            c = three_net(nbrs, w, perm)
            for i in range(n):
                if c[i] == i:  # a center's closed neighborhood is its cluster
                    assert all(c[j] == i for j in ball(nbrs, 1, i))
                pi[i] += q ** len(clus_set(nbrs, c, i)) / len(perms)
        for i in range(n):
            assert pi[i] >= q * F(w[i], sum(w[j] for j in ball(nbrs, 2, i)))


# ---------------------------------------------------------------------------------------------
# UganderYinVariance.lean


def test_lemma_B_6_independent():
    """jointProb_rgcr_eq_mul_of_far: units more than four hops apart are exposed independently."""
    p = F(1, 3)
    for x in (True, False):
        pi, pij = rgcr_probs(PATH6, p, x)
        assert pij[0][5] == pi[0] * pi[5]
        assert pij[0][4] != pi[0] * pi[4]  # at distance 4 they need not be


def test_lemma_4_1_local():
    """hopMax_local: the clusters of B1(0) on PATH6 depend only on the order within B2(0)."""
    seen = {}
    for perm in itertools.permutations(range(6)):
        c = hop_max(PATH6, perm)
        key = tuple(sorted(ball(PATH6, 2, 0), key=lambda t: perm[t]))
        val = tuple(c[j] for j in sorted(ball(PATH6, 1, 0)))
        assert seen.setdefault(key, val) == val


@pytest.mark.parametrize("nbrs", [PATH5, PATH6, HOUSE])
def test_thm_4_6_4_7_4_8(nbrs):
    n = len(nbrs)
    p = F(1, 2)
    rng = random.Random(n)
    ybar = F(3)
    y1 = [F(rng.randint(0, 3)) for _ in range(n)]
    y0 = [F(rng.randint(0, 3)) for _ in range(n)]
    dmax = max(len(s) for s in nbrs)
    k = kappa(nbrs)
    (pi1, j11), (pi0, j00) = rgcr_probs(nbrs, p, True), rgcr_probs(nbrs, p, False)
    v1, v0 = var_hat(pi1, j11, y1), var_hat(pi0, j00, y0)
    for v, pi in ((v1, pi1), (v0, pi0)):
        bound46 = sum(ybar**2 * len(ball(nbrs, 4, i)) / pi[i] for i in range(n)) / n**2
        assert v <= bound46
        assert bound46 <= ybar**2 * (dmax + 1) ** 2 * k**4 / p / n  # q = p = 1 - p here
    # Var tau-hat <= 2 Var Y1 + 2 Var Y0 <= Theorem 4.8's bound
    assert 2 * v1 + 2 * v0 <= 2 * ybar**2 * (dmax + 1) ** 2 * k**4 * (1 / p + 1 / (1 - p)) / n


def test_thm_4_5_monte_carlo():
    """var_condProb_le and the Theorem 4.5 bound |B2(i)|/(Kp) (MSE = Var_theta/(K pi^2))."""
    nbrs = HOUSE
    p = F(1, 3)
    rks = list(rankings(nbrs))
    for x in (True, False):
        pi, _ = rgcr_probs(nbrs, p, x)
        for i in range(len(nbrs)):
            vals = [arm(p, x) ** len(clus_set(nbrs, hop_max(nbrs, s), i)) for s in rks]
            var = sum(v * v for v in vals) / len(vals) - pi[i] ** 2
            assert var <= pi[i] * (1 - pi[i])
            for K in (1, 5, 20):
                mse = var / K / pi[i] ** 2
                assert (
                    mse <= (1 - pi[i]) / (K * pi[i]) <= F(len(ball(nbrs, 2, i))) / (K * arm(p, x))
                )


def test_thm_4_16_amgm():
    rng = random.Random(4)
    p = F(1, 2)
    for nbrs in SMALL:
        n = len(nbrs)
        uniform = sum(len(ball(nbrs, 2, i)) for i in range(n)) / p
        for _ in range(20):
            w = [F(rng.randint(1, 9)) for _ in range(n)]
            h = sum(sum(w[j] for j in ball(nbrs, 2, i)) / w[i] for i in range(n)) / p
            assert h >= uniform


# ---------------------------------------------------------------------------------------------
# UganderYinBias.lean: Hajek (Theorem 4.17) and the linear model (M12)


def rgcr_outcomes(nbrs, p):
    """All (probability, clustering, cluster assignment) triples of RGCR."""
    n = len(nbrs)
    rks = list(rankings(nbrs))
    for score in rks:
        c = hop_max(nbrs, score)
        for z in itertools.product([False, True], repeat=n):
            yield F(1, len(rks)) * math.prod(arm(p, b) for b in z), c, z


def test_thm_4_17_hajek():
    """hajek_constant_effect(_cond), rgcr_hajek_bias, rgcr_Pr_noExposure_pos."""
    nbrs = PATH5
    n = len(nbrs)
    p = F(1, 2)
    y0 = [F(1), F(4), F(0), F(2), F(7)]
    tau = F(3)
    pi1, _ = rgcr_probs(nbrs, p, True)
    pi0, _ = rgcr_probs(nbrs, p, False)
    assert pi1 == pi0
    E = Eboth = Pboth = P1 = F(0)
    for wt, c, z in rgcr_outcomes(nbrs, p):
        e1 = [all(z[c[j]] for j in ball(nbrs, 1, i)) for i in range(n)]
        e0 = [all(not z[c[j]] for j in ball(nbrs, 1, i)) for i in range(n)]
        W1 = sum(F(int(e)) / pi1[i] for i, e in enumerate(e1))
        W0 = sum(F(int(e)) / pi0[i] for i, e in enumerate(e0))
        h1 = sum(F(int(e)) / pi1[i] * (y0[i] + tau) for i, e in enumerate(e1)) / W1 if W1 else 0
        h0 = sum(F(int(e)) / pi0[i] * y0[i] for i, e in enumerate(e0)) / W0 if W0 else 0
        E += wt * (h1 - h0)
        P1 += wt * (W1 != 0)
        if W1 and W0:
            Eboth += wt * (h1 - h0)
            Pboth += wt
    assert tau * P1 == E
    assert Eboth == tau * Pboth
    assert 1 - P1 >= (1 - p) ** n > 0 and tau != E


def lin_b(a, B, z):
    n = len(a)
    return [a[i] + sum(B[i][j] * z[j] for j in range(n)) for i in range(n)]


def test_linear_model_rgcr():
    """exposureSpec_linB / rgcr_unbiased_linB; bias_mix_linB, E_cutMass, hopMax_Pr_ne_le and
    rgcr_naive_bias_bounds for M12's unit-level HT estimator."""
    nbrs = HOUSE
    n = len(nbrs)
    p = F(1, 3)
    rng = random.Random(7)
    a = [F(rng.randint(-2, 2)) for _ in range(n)]
    B = [
        [F(rng.randint(0, 3)) if (j in nbrs[i] or j == i) else F(0) for j in range(n)]
        for i in range(n)
    ]
    gate = sum(sum(row) for row in B) / F(n)
    pi1, _ = rgcr_probs(nbrs, p, True)
    pi0, _ = rgcr_probs(nbrs, p, False)
    rks = list(rankings(nbrs))
    Eexp = Enaive = F(0)
    pne = [[F(0)] * n for _ in range(n)]
    for wt, c, z in rgcr_outcomes(nbrs, p):
        zu = [int(z[c[i]]) for i in range(n)]
        y = lin_b(a, B, zu)
        e1 = [all(zu[j] for j in ball(nbrs, 1, i)) for i in range(n)]
        e0 = [all(not zu[j] for j in ball(nbrs, 1, i)) for i in range(n)]
        Eexp += (
            wt * sum((F(int(e1[i])) / pi1[i] - F(int(e0[i])) / pi0[i]) * y[i] for i in range(n)) / n
        )
        Enaive += wt * sum((zu[i] / p - (1 - zu[i]) / (1 - p)) * y[i] for i in range(n)) / n
    for score in rks:
        c = hop_max(nbrs, score)
        for i in range(n):
            for j in range(n):
                pne[i][j] += F(int(c[i] != c[j]), len(rks))
    assert Eexp == gate
    bias = Enaive - gate
    assert bias == -sum(B[i][j] * pne[i][j] for i in range(n) for j in range(n)) / n
    frac = [1 - F(1, len(ball(nbrs, 2, i))) for i in range(n)]
    for i in range(n):
        for j in nbrs[i]:
            assert pne[i][j] <= frac[i]
    lower = -sum(frac[i] * sum(B[i][j] for j in nbrs[i]) for i in range(n)) / n
    indep = -sum(B[i][j] for i in range(n) for j in nbrs[i]) / n
    assert indep < lower <= bias <= 0
