# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/YuAiroldiBorgsChayes/`.

Yu, Airoldi, Borgs & Chayes, "Estimating Total Treatment Effect in Randomized Experiments with
Unknown Network Structure" (PNAS 2022, arXiv:2205.12803v2). Every check enumerates the design
and computes in exact rational arithmetic (`fractions.Fraction`).

A design is a list of `(probability, z)` pairs with `z` a 0/1 tuple. Parameters are
`al[i]`, `be[i]` and `ga[k][i]` (the effect of `k`'s treatment on `i`'s outcome), with
`ga[i][i] = 0`. The tests cover the paper's unbiasedness results (Theorem 1, the bias formula,
Theorem 2 and its sign error, the Corollary, the ATE and AIE theorems), the variance formulas of
Section 8, the bound on the variance of the influences, and the appendix formulas: the general
complete-randomization variance (missing factor 2), the cluster formula and the cluster-stratified
decomposition.
"""

import itertools
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------------------------
# designs, model and estimators


def crd(n, k):
    subsets = list(itertools.combinations(range(n), k))
    w = F(1, len(subsets))
    return [(w, tuple(1 if i in s else 0 for i in range(n))) for s in subsets]


def bernoulli(n, p):
    out = []
    for z in itertools.product((0, 1), repeat=n):
        w = F(1)
        for b in z:
            w *= p if b else 1 - p
        out.append((w, z))
    return out


def cluster_crd(pi, n_clusters, k):
    n = len(pi)
    subsets = list(itertools.combinations(range(n_clusters), k))
    w = F(1, len(subsets))
    return [(w, tuple(1 if pi[i] in s else 0 for i in range(n))) for s in subsets]


def stratified(blocks, ks, n):
    per = [list(itertools.combinations(b, k)) for b, k in zip(blocks, ks, strict=True)]
    total = 1
    for c in per:
        total *= len(c)
    out = []
    for choice in itertools.product(*per):
        treated = set().union(*choice)
        out.append((F(1, total), tuple(1 if i in treated else 0 for i in range(n))))
    return out


def E(D, f):
    return sum(w * f(z) for w, z in D)


def Var(D, f):
    m = E(D, f)
    return E(D, lambda z: (f(z) - m) ** 2)


def Cov(D, f, g):
    mf, mg = E(D, f), E(D, g)
    return E(D, lambda z: (f(z) - mf) * (g(z) - mg))


def rnd(rng):
    return F(rng.randint(-5, 5), rng.randint(1, 3))


def rand_params(rng, n, density=0.6):
    al = [rnd(rng) for _ in range(n)]
    be = [rnd(rng) for _ in range(n)]
    ga = [
        [rnd(rng) if (k != i and rng.random() < density) else F(0) for i in range(n)]
        for k in range(n)
    ]
    return al, be, ga


def Y(al, be, ga, i, z):
    return al[i] + be[i] * z[i] + sum(ga[k][i] * z[k] for k in range(len(z)))


def tte(be, ga):
    n = len(be)
    return (sum(be) + sum(ga[k][i] for k in range(n) for i in range(n))) / n


def ate(be):
    return F(sum(be), len(be))


def aie(ga):
    n = len(ga)
    return F(sum(ga[k][i] for k in range(n) for i in range(n)), n)


def lin_est(w, v, al, be, ga, z, adjust=False):
    n = len(z)
    return sum(
        (w[i] * z[i] + v[i] * (1 - z[i])) * (Y(al, be, ga, i, z) - (al[i] if adjust else 0))
        for i in range(n)
    )


def marg(D, i):
    return E(D, lambda z: z[i])


def joint(D, i, k):
    return E(D, lambda z: z[i] * z[k])


def ht_weights(D, n):
    w = [1 / (n * marg(D, i)) for i in range(n)]
    v = [-1 / (n * (1 - marg(D, i))) for i in range(n)]
    return w, v


# ---------------------------------------------------------------------------------------------
# Theorem 1 and the bias formula


def test_theorem1_bias_formula():
    """`E[TTÊ] − TTE = (1/n) Σ_{(k,i)} (Cov(z_i, z_k)/Var(z_i) − 1) γ_{ki}` (`bias_HT`)."""
    rng = random.Random(1)
    n = 5
    for D in (crd(n, 2), bernoulli(n, F(1, 3)), cluster_crd([0, 0, 1, 1, 2], 3, 1)):
        al, be, ga = rand_params(rng, n)
        w, v = ht_weights(D, n)
        bias = E(D, lambda z: lin_est(w, v, al, be, ga, z)) - tte(be, ga)
        p = [marg(D, i) for i in range(n)]
        formula = F(1, n) * sum(
            ((joint(D, i, k) - p[i] * p[k]) / (p[i] * (1 - p[i])) - 1) * ga[k][i]
            for k in range(n)
            for i in range(n)
            if k != i
        )
        assert bias == formula


def test_theorem1_component_cluster_unbiased():
    """Clusters = connected components gives an unbiased HT estimator (`thm_TTE`)."""
    rng = random.Random(2)
    pi = [0, 0, 1, 1, 2]
    al, be, ga = rand_params(rng, 5, density=0)
    ga[0][1], ga[1][0], ga[2][3] = F(2), F(-1), F(3)
    D = cluster_crd(pi, 3, 1)
    w, v = ht_weights(D, 5)
    assert E(D, lambda z: lin_est(w, v, al, be, ga, z)) == tte(be, ga)


def test_theorem1_fully_connected_counterexample():
    """All-or-nothing is unbiased on the complete graph (`thm_TTE_last_sentence_false`)."""
    rng = random.Random(3)
    n, p = 4, F(1, 3)
    D = [(p, (1,) * n), (1 - p, (0,) * n)]
    al, be, ga = rand_params(rng, n, density=1.0)
    w, v = ht_weights(D, n)
    assert E(D, lambda z: lin_est(w, v, al, be, ga, z)) == tte(be, ga)


# ---------------------------------------------------------------------------------------------
# Theorem 2 (sign error) and the Corollary


def test_theorem2_printed_sign_biased_and_corrected_unbiased():
    """Two units, Bernoulli(1/2), one edge 0 → 1: the printed estimator has mean 0, not 1/2."""
    n, p = 2, F(1, 2)
    D = bernoulli(n, p)
    al, be, ga = [F(0)] * n, [F(0)] * n, [[F(0), F(1)], [F(0), F(0)]]
    rho = [(1 - p) / p] * n

    def est(sign):
        w = [1 / (n * p)] * n
        v = [sign * rho[i] / (n * (1 - p)) for i in range(n)]
        return E(D, lambda z: lin_est(w, v, al, be, ga, z, adjust=True))

    assert tte(be, ga) == F(1, 2)
    assert est(-1) == 0
    assert est(+1) == F(1, 2)


def test_theorem2_corrected_unbiased_general():
    """Corrected Theorem 2 under complete randomization, where `ρ_i = (1 − p)/p`."""
    rng = random.Random(4)
    n, k = 5, 2
    D = crd(n, k)
    p = F(k, n)
    for _ in range(3):
        al, be, ga = rand_params(rng, n)
        rho = [(p - joint(D, 0, 1)) * (1 - p) / (p * (p - joint(D, 0, 1)))] * n
        assert rho[0] == (1 - p) / p
        w = [1 / (n * p)] * n
        v = [rho[i] / (n * (1 - p)) for i in range(n)]
        assert E(D, lambda z: lin_est(w, v, al, be, ga, z, adjust=True)) == tte(be, ga)


def test_corollary_simple_estimator():
    """Equal marginals: `(1/p)(mean Y − mean α)` is unbiased (`thm_TTE_corr`)."""
    rng = random.Random(5)
    n = 6
    for D in (crd(n, 2), bernoulli(n, F(2, 5)), cluster_crd([0, 0, 1, 1, 2, 2], 3, 1)):
        p = marg(D, 0)
        al, be, ga = rand_params(rng, n)
        est = E(D, lambda z: (sum(Y(al, be, ga, i, z) for i in range(n)) - sum(al)) / (n * p))
        assert est == tte(be, ga)


def test_section7_bias_unequal_marginals():
    """`E[TTÊ_{−α}] − TTE = (1/n) Σ_{k,i} (p_k/p_i − 1) γ_{ki}`."""
    rng = random.Random(6)
    n = 4
    p = [F(1, 2), F(1, 3), F(2, 3), F(1, 4)]
    D = []
    for z in itertools.product((0, 1), repeat=n):
        w = F(1)
        for i, b in enumerate(z):
            w *= p[i] if b else 1 - p[i]
        D.append((w, z))
    al, be, ga = rand_params(rng, n)
    est = E(D, lambda z: sum((Y(al, be, ga, i, z) - al[i]) / p[i] for i in range(n)) / n)
    formula = F(1, n) * sum((p[k] / p[i] - 1) * ga[k][i] for k in range(n) for i in range(n))
    assert est - tte(be, ga) == formula


# ---------------------------------------------------------------------------------------------
# ATE and AIE (appendix B and C)


def test_ate_bernoulli_ht_unbiased():
    rng = random.Random(7)
    n = 4
    D = bernoulli(n, F(1, 3))
    al, be, ga = rand_params(rng, n, density=1.0)
    w, v = ht_weights(D, n)
    assert E(D, lambda z: lin_est(w, v, al, be, ga, z)) == ate(be)


def test_ate2_crd():
    """Theorem ATE_2 under CRD, `ρ_i = (pn − 1)/(n − 1)`."""
    rng = random.Random(8)
    n, k = 5, 2
    D = crd(n, k)
    p, rho = F(k, n), F(k - 1, n - 1)
    al, be, ga = rand_params(rng, n)
    w = [1 / (n * p)] * n
    v = [-rho / (n * p * (1 - rho))] * n
    assert E(D, lambda z: lin_est(w, v, al, be, ga, z, adjust=True)) == ate(be)


def test_aie2_crd():
    """Theorem AIE_2 under CRD, `ρ_i = pn/(n − 1)`."""
    rng = random.Random(9)
    n, k = 5, 2
    D = crd(n, k)
    p, rho = F(k, n), F(k, n - 1)
    al, be, ga = rand_params(rng, n)
    w = [F(0)] * n
    v = [1 / (n * rho * (1 - p))] * n
    assert E(D, lambda z: lin_est(w, v, al, be, ga, z, adjust=True)) == aie(ga)


def test_aie_empty_network_counterexample():
    """With no edges, zero weights are unbiased for AIE = 0 (`thm_AIE_empty`)."""
    rng = random.Random(10)
    n = 3
    D = crd(n, 1)
    al, be, ga = rand_params(rng, n, density=0)
    zero = [F(0)] * n
    assert aie(ga) == 0
    assert E(D, lambda z: lin_est(zero, zero, al, be, ga, z)) == 0


# ---------------------------------------------------------------------------------------------
# Section 8 variances


def influence(be, ga, p):
    n = len(be)
    return [be[i] + sum(p[i] * ga[i][k] / p[k] for k in range(n)) for i in range(n)]


def popvar(xs):
    m = F(sum(xs), len(xs))
    return F(sum(x * x for x in xs), len(xs)) - m * m


def simple_est(al, be, ga, p, z):
    n = len(z)
    return sum((Y(al, be, ga, i, z) - al[i]) / p[i] for i in range(n)) / n


@pytest.mark.parametrize("n,k", [(5, 2), (6, 3), (6, 1)])
def test_variance_crd(n, k):
    rng = random.Random(n * 10 + k)
    D = crd(n, k)
    p = F(k, n)
    al, be, ga = rand_params(rng, n)
    L = influence(be, ga, [p] * n)
    assert tte(be, ga) == F(sum(L), n)
    got = Var(D, lambda z: simple_est(al, be, ga, [p] * n, z))
    assert got == (1 - p) / (p * (n - 1)) * popvar(L)


def test_variance_bound_counterexample():
    """No edges (`d_max = 0`), `β = ±B`: the population variance of `L` is `B²`, not `≤ B² d²`."""
    B = F(3)
    L = influence([B, -B], [[F(0)] * 2 for _ in range(2)], [F(1, 2)] * 2)
    assert popvar(L) == B * B


def test_variance_cluster():
    rng = random.Random(11)
    pi = [0, 0, 1, 1, 2, 2, 3, 3]
    n, T, k = 8, 4, 2
    D = cluster_crd(pi, T, k)
    p = F(k, T)
    al, be, ga = rand_params(rng, n)
    L = influence(be, ga, [p] * n)
    Lp = [F(T, n) * sum(L[i] for i in range(n) if pi[i] == t) for t in range(T)]
    got = Var(D, lambda z: simple_est(al, be, ga, [p] * n, z))
    assert got == (1 - p) / (p * (T - 1)) * popvar(Lp)


@pytest.mark.parametrize("ks", [(2, 1), (1, 1)])
def test_variance_saturation(ks):
    rng = random.Random(12)
    blocks = [[0, 1, 2, 3], [4, 5]]
    n = 6
    D = stratified(blocks, ks, n)
    pt = [F(k, len(b)) for k, b in zip(ks, blocks, strict=True)]
    p = [pt[0]] * 4 + [pt[1]] * 2
    al, be, ga = rand_params(rng, n)
    L = influence(be, ga, p)
    got = Var(D, lambda z: simple_est(al, be, ga, p, z))
    formula = sum(
        (1 - pt[t]) * len(b) ** 2 / (pt[t] * n * n * (len(b) - 1)) * popvar([L[i] for i in b])
        for t, b in enumerate(blocks)
    )
    assert got == formula


# ---------------------------------------------------------------------------------------------
# Appendix D: general linear estimators


def LH_terms(w, v, al, be, ga):
    n = len(al)
    L = [
        (w[i] - v[i]) * al[i] + w[i] * be[i] + sum(v[k] * ga[i][k] for k in range(n))
        for i in range(n)
    ]
    H = {
        (i, j): (w[i] - v[i]) * ga[j][i] + (w[j] - v[j]) * ga[i][j]
        for i, j in itertools.combinations(range(n), 2)
    }
    return L, H


def crd_general(n, p, L, H, lh_factor):
    q, r, s = (n * p - 1) / (n - 1), (n * p - 2) / (n - 2), (n * p - 3) / (n - 3)
    sL = sum(L)
    S = sum(H.values())
    Q = sum(x * x for x in H.values())
    Dd = [sum(H[min(i, j), max(i, j)] for j in range(n) if j != i) for i in range(n)]
    LH = sum((L[j] + L[k]) * H[j, k] for j, k in H)
    return (
        (1 - p) * p * F(n * n, n - 1) * popvar(L)
        + lh_factor * (1 - p) * p * (n * p - 1) / ((n - 1) * (n - 2)) * (n * LH - 2 * sL * S)
        + p * q * (r * s - p * q) * S**2
        + n * p * (1 - p) * (n * p - 1) * (n * p - 2) / ((n - 1) * (n - 2) * (n - 3))
        * sum(x * x for x in Dd)
        + n * p * (1 - p) * (n * p - 1) / ((n - 1) * (n - 2)) * (1 - (n * p - 2) / (n - 3)) * Q
    )


def test_general_decomposition():
    rng = random.Random(13)
    n = 5
    al, be, ga = rand_params(rng, n)
    w = [rnd(rng) for _ in range(n)]
    v = [rnd(rng) for _ in range(n)]
    L, H = LH_terms(w, v, al, be, ga)
    for z in itertools.product((0, 1), repeat=n):
        rhs = (
            sum(v[i] * al[i] for i in range(n))
            + sum(L[i] * z[i] for i in range(n))
            + sum(H[i, j] * z[i] * z[j] for i, j in H)
        )
        assert lin_est(w, v, al, be, ga, z) == rhs


@pytest.mark.parametrize("n,k,seed", [(6, 3, 1), (7, 3, 2), (6, 2, 3)])
def test_general_crd_variance_missing_factor_two(n, k, seed):
    rng = random.Random(seed)
    al, be, ga = rand_params(rng, n)
    w = [rnd(rng) for _ in range(n)]
    v = [rnd(rng) for _ in range(n)]
    L, H = LH_terms(w, v, al, be, ga)
    D = crd(n, k)
    true = Var(D, lambda z: lin_est(w, v, al, be, ga, z))
    p = F(k, n)
    assert crd_general(n, p, L, H, 2) == true
    assert crd_general(n, p, L, H, 1) != true


def test_cluster_reduces_to_crd_on_clusters():
    rng = random.Random(14)
    n, T, k = 10, 5, 2
    pi = [i // 2 for i in range(n)]
    al, be, ga = rand_params(rng, n)
    w = [rnd(rng) for _ in range(n)]
    v = [rnd(rng) for _ in range(n)]
    L, H = LH_terms(w, v, al, be, ga)
    D = cluster_crd(pi, T, k)
    true = Var(D, lambda z: lin_est(w, v, al, be, ga, z))
    Lt = [
        sum(L[i] for i in range(n) if pi[i] == t)
        + sum(H[i, j] for i, j in H if pi[i] == pi[j] == t)
        for t in range(T)
    ]
    Ht = {
        (t, u): sum(H[i, j] for i, j in H if {pi[i], pi[j]} == {t, u})
        for t, u in itertools.combinations(range(T), 2)
    }
    assert crd_general(T, F(k, T), Lt, Ht, 2) == true


def test_stratified_decomposition_missing_factor_two():
    """Two blocks: the decomposition needs the factor 2 on `Cov(A, B)` (no `Cov(B, B)` term here)."""
    rng = random.Random(11)
    n = 8
    pi = [0, 0, 0, 0, 1, 1, 1, 1]
    blocks = [[0, 1, 2, 3], [4, 5, 6, 7]]
    al, be, ga = rand_params(rng, n)
    w = [rnd(rng) for _ in range(n)]
    v = [rnd(rng) for _ in range(n)]
    L, H = LH_terms(w, v, al, be, ga)
    D = stratified(blocks, [2, 2], n)
    true = Var(D, lambda z: lin_est(w, v, al, be, ga, z))

    def A(t):
        return lambda z: sum(L[i] * z[i] for i in blocks[t]) + sum(
            H[i, j] * z[i] * z[j] for i, j in H if pi[i] == pi[j] == t
        )

    def B(z):
        return sum(H[i, j] * z[i] * z[j] for i, j in H if pi[i] != pi[j])

    var_a = Var(D, A(0)) + Var(D, A(1))
    cov_ab = Cov(D, A(0), B) + Cov(D, A(1), B)
    assert var_a + 2 * cov_ab + Var(D, B) == true
    assert cov_ab != 0
    assert var_a + cov_ab + Var(D, B) != true


# ---------------------------------------------------------------------------------------------
# Review additions: negative directions, tightness, unequal marginals and cluster sizes


def product_design(q):
    out = []
    for z in itertools.product((0, 1), repeat=len(q)):
        w = F(1)
        for i, b in enumerate(z):
            w *= q[i] if b else 1 - q[i]
        out.append((w, z))
    return out


def test_theorem1_crd_with_edge_biased():
    """`thm_TTE`, other direction: an edge across units that CRD can split makes HT biased."""
    n = 3
    D = crd(n, 1)
    al, be = [F(0)] * n, [F(0)] * n
    ga = [[F(0)] * n for _ in range(n)]
    ga[0][1] = F(1)
    w, v = ht_weights(D, n)
    assert E(D, lambda z: lin_est(w, v, al, be, ga, z)) != tte(be, ga)


def test_theorem1_connected_needs_all_or_nothing():
    """`thm_TTE_connected`: on a connected network a cluster design that splits it is biased."""
    n = 4
    D = cluster_crd([0, 0, 1, 1], 2, 1)
    al, be = [F(0)] * n, [F(0)] * n
    ga = [[F(0)] * n for _ in range(n)]
    ga[1][2] = F(1)  # the only edge joining the two clusters
    w, v = ht_weights(D, n)
    assert E(D, lambda z: lin_est(w, v, al, be, ga, z)) != tte(be, ga)


def test_theorem2_crd_printed_and_corrected():
    """`thm_TTE_2_printed_biased` mirror: CRD 1 of 2, edge 0 → 1; printed −1/2, corrected 1/2."""
    n = 2
    D = crd(n, 1)
    p = F(1, 2)
    al, be, ga = [F(0)] * n, [F(0)] * n, [[F(0), F(1)], [F(0), F(0)]]
    # P(z_0 = 0 | z_1 = 1) / P(z_0 = 1 | z_1 = 0) = 1 / 1
    rho = [F(1)] * n

    def est(sign):
        w = [1 / (n * p)] * n
        v = [sign * rho[i] / (n * (1 - p)) for i in range(n)]
        return E(D, lambda z: lin_est(w, v, al, be, ga, z, adjust=True))

    assert est(-1) == F(-1, 2)
    assert est(+1) == F(1, 2) == tte(be, ga)


def test_theorem2_unequal_marginals():
    """Corrected Theorem 2, independent assignment with unequal marginals.

    Here `ρ_i = (1 − q_k)/q_k` for each in-neighbour `k`, so the condition holds when every
    in-neighbour of `i` has the same marginal; unit `i`'s own marginal is free.
    """
    rng = random.Random(15)
    q = [F(1, 2), F(1, 3), F(1, 3), F(3, 4)]
    n = len(q)
    D = product_design(q)
    al, be, _ = rand_params(rng, n)
    ga = [[F(0)] * n for _ in range(n)]
    ga[1][0], ga[2][0] = F(2), F(-1)  # into 0 from q = 1/3: ρ_0 = 2
    ga[1][3], ga[2][3] = F(3), F(1)  # into 3 from q = 1/3: ρ_3 = 2
    ga[3][1] = F(-2)  # into 1 from q = 3/4: ρ_1 = 1/3
    ga[0][2] = F(4)  # into 2 from q = 1/2: ρ_2 = 1
    rho = [F(2), F(1, 3), F(1), F(2)]
    w = [1 / (n * q[i]) for i in range(n)]
    v = [rho[i] / (n * (1 - q[i])) for i in range(n)]
    assert E(D, lambda z: lin_est(w, v, al, be, ga, z, adjust=True)) == tte(be, ga)


def test_corollary_equal_only_on_edges():
    """`thm_TTE_corr` needs equal marginals only across edges."""
    rng = random.Random(16)
    q = [F(1, 3), F(1, 3), F(3, 4), F(3, 4)]
    n = len(q)
    D = product_design(q)
    al, be, _ = rand_params(rng, n)
    ga = [[F(0)] * n for _ in range(n)]
    ga[0][1], ga[1][0], ga[2][3] = F(2), F(-3), F(5)
    est = E(D, lambda z: sum((Y(al, be, ga, i, z) - al[i]) / q[i] for i in range(n)) / n)
    assert est == tte(be, ga)
    ga[1][2] = F(1)  # an edge across unequal marginals breaks it
    est = E(D, lambda z: sum((Y(al, be, ga, i, z) - al[i]) / q[i] for i in range(n)) / n)
    assert est != tte(be, ga)


def test_ate_crd_biased_with_edge():
    """`thm_ATE`, other direction: CRD makes edge pairs dependent, so HT is biased for ATE."""
    n = 3
    D = crd(n, 1)
    al, be = [F(0)] * n, [F(1)] * n
    ga = [[F(0)] * n for _ in range(n)]
    ga[0][1] = F(1)
    w, v = ht_weights(D, n)
    assert E(D, lambda z: lin_est(w, v, al, be, ga, z)) != ate(be)


def test_variance_bound_tight_d1():
    """`popVar L ≤ B²(d+1)²` is attained at `d = 1`, which also refutes the paper's `B² d²`."""
    B = F(2)
    be = [B, -B]
    ga = [[F(0), B], [-B, F(0)]]
    L = influence(be, ga, [F(1, 2)] * 2)
    assert L == [2 * B, -2 * B]
    assert popvar(L) == B * B * (1 + 1) ** 2
    assert popvar(L) > B * B * 1**2


def test_variance_cluster_unequal_sizes():
    """`var_simpleEst_clusterRD` allows unequal cluster sizes."""
    rng = random.Random(17)
    pi = [0, 0, 0, 1, 2, 2]
    n, T, k = 6, 3, 1
    D = cluster_crd(pi, T, k)
    p = F(k, T)
    al, be, ga = rand_params(rng, n)
    L = influence(be, ga, [p] * n)
    Lp = [F(T, n) * sum(L[i] for i in range(n) if pi[i] == t) for t in range(T)]
    got = Var(D, lambda z: simple_est(al, be, ga, [p] * n, z))
    assert got == (1 - p) / (p * (T - 1)) * popvar(Lp)


def test_variance_saturation_uniform_form_and_unbiased():
    """`var_simpleEst_satRD_uniform`, `simpleEst_satRD_unbiased`."""
    rng = random.Random(18)
    blocks = [[0, 1, 2, 3], [4, 5]]
    n = 6
    D = stratified(blocks, (2, 1), n)
    p = F(1, 2)
    al, be, ga = rand_params(rng, n)
    L = influence(be, ga, [p] * n)
    assert E(D, lambda z: simple_est(al, be, ga, [p] * n, z)) == tte(be, ga)
    got = Var(D, lambda z: simple_est(al, be, ga, [p] * n, z))
    formula = (1 - p) / (p * n) * sum(
        F(len(b) ** 2, n * (len(b) - 1)) * popvar([L[i] for i in b]) for b in blocks
    )
    assert got == formula


# ---------------------------------------------------------------------------------------------
# Second review additions: appendix counterexample instance, cluster display, three blocks


def test_paper_crd_var_ne_instance():
    """`paperCRDVar_ne`: n = 4, k = 2, w = 1, v = 0, α = e₀, one edge 1 → 0."""
    n, k = 4, 2
    al, be = [F(1), F(0), F(0), F(0)], [F(0)] * n
    ga = [[F(0)] * n for _ in range(n)]
    ga[1][0] = F(1)
    w, v = [F(1)] * n, [F(0)] * n
    L, H = LH_terms(w, v, al, be, ga)
    true = Var(crd(n, k), lambda z: lin_est(w, v, al, be, ga, z))
    p = F(k, n)
    assert true == F(5, 9)
    assert crd_general(n, p, L, H, 2) == true
    assert crd_general(n, p, L, H, 1) == F(17, 36)


@pytest.mark.parametrize("n,k,seed", [(6, 3, 21), (5, 1, 22), (7, 2, 23)])
def test_paper_crd_var_sub_identity(n, k, seed):
    """`paperCRDVar_sub`: printed − true = −(1−p)p(np−1)/((n−1)(n−2)) · (n·LH − 2ΣL·S)."""
    rng = random.Random(seed)
    al, be, ga = rand_params(rng, n)
    w = [rnd(rng) for _ in range(n)]
    v = [rnd(rng) for _ in range(n)]
    L, H = LH_terms(w, v, al, be, ga)
    p = F(k, n)
    true = Var(crd(n, k), lambda z: lin_est(w, v, al, be, ga, z))
    assert crd_general(n, p, L, H, 2) == true
    LH = sum((L[j] + L[kk]) * H[j, kk] for j, kk in H)
    term = (1 - p) * p * (n * p - 1) / ((n - 1) * (n - 2)) * (n * LH - 2 * sum(L) * sum(H.values()))
    assert crd_general(n, p, L, H, 1) - true == -term


@pytest.mark.parametrize("fac", [1, 2])
def test_paper_cluster_display_wrong_both_readings(fac):
    """The printed cluster display fails with `H'_ττ' + H'_τ'τ` read as `H̃` (fac 1) or `2H̃` (fac 2)."""
    rng = random.Random(3)
    n, T, m = 10, 5, 2
    pi = [i // 2 for i in range(n)]
    al, be, ga = rand_params(rng, n)
    w = [rnd(rng) for _ in range(n)]
    v = [rnd(rng) for _ in range(n)]
    L, H = LH_terms(w, v, al, be, ga)
    true = Var(cluster_crd(pi, T, m), lambda z: lin_est(w, v, al, be, ga, z))
    p = F(m, T)
    Lp = [sum(L[i] for i in range(n) if pi[i] == t) for t in range(T)]
    Htt = [sum(H[i, j] for i, j in H if pi[i] == pi[j] == t) for t in range(T)]
    Lt = [Lp[t] + Htt[t] for t in range(T)]
    G = {
        (a, b): fac * sum(H[i, j] for i, j in H if {pi[i], pi[j]} == {a, b})
        for a, b in itertools.combinations(range(T), 2)
    }

    def g(a, b):
        return G[min(a, b), max(a, b)]

    q, r, s = (T * p - 1) / (T - 1), (T * p - 2) / (T - 2), (T * p - 3) / (T - 3)
    c = (1 - p) * p * (T * p - 1) / ((T - 1) * (T - 2))
    printed = (
        (1 - p) * p * F(T * T, T - 1) * (sum(x * x for x in Lt) / T - (sum(Lp) / T) ** 2)
        + T * c * sum((Lt[a] + Lt[b]) * G[a, b] for a, b in G)
        - 2 * c * sum(Lt) * sum(G.values())
        + p * q * (r * s - p * q) * sum(G.values()) ** 2
        + T * p * (1 - p) * (T * p - 1) * (T * p - 2) / ((T - 1) * (T - 2) * (T - 3))
        * sum(sum(g(a, b) for b in range(T) if b != a) ** 2 for a in range(T))
        + T * p * (1 - p) * (T * p - 1) / ((T - 1) * (T - 2)) * (1 - (T * p - 2) / (T - 3))
        * sum(x * x for x in G.values())
    )
    assert printed != true


def test_stratified_three_blocks():
    """Three blocks, so `Cov(B_ττ', B_ττ'')` is nonempty: the decomposition holds with the
    factor 2 on `Σ Cov(A_τ, B_ττ')` and fails without it."""
    rng = random.Random(24)
    blocks = [[0, 1, 2], [3, 4, 5], [6, 7]]
    n = 8
    pi = [0, 0, 0, 1, 1, 1, 2, 2]
    al, be, ga = rand_params(rng, n)
    w = [rnd(rng) for _ in range(n)]
    v = [rnd(rng) for _ in range(n)]
    L, H = LH_terms(w, v, al, be, ga)
    D = stratified(blocks, [1, 2, 1], n)
    true = Var(D, lambda z: lin_est(w, v, al, be, ga, z))

    def A(t):
        return lambda z: sum(L[i] * z[i] for i in blocks[t]) + sum(
            H[i, j] * z[i] * z[j] for i, j in H if pi[i] == pi[j] == t
        )

    def B(t, u):
        return lambda z: sum(
            H[i, j] * z[i] * z[j] for i, j in H if {pi[i], pi[j]} == {t, u} and t != u
        )

    pairs = list(itertools.combinations(range(3), 2))
    var_a = sum(Var(D, A(t)) for t in range(3))
    cov_ab = sum(Cov(D, A(t), B(*pr)) for t in range(3) for pr in pairs if t in pr)
    var_b = sum(Var(D, B(*pr)) for pr in pairs)
    cov_bb = sum(
        Cov(D, B(*p1), B(*p2))
        for p1 in pairs
        for p2 in pairs
        if p1 != p2 and set(p1) & set(p2)
    )
    assert var_a + 2 * cov_ab + var_b + cov_bb == true
    assert cov_ab != 0
    assert var_a + cov_ab + var_b + cov_bb != true
