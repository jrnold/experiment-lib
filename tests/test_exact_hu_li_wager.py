"""Exact-enumeration checks for Hu, Li & Wager, "Average direct and indirect causal effects under
interference", Biometrika 109(4):1165-1172, 2022 (arXiv:2104.03802v4).

They mirror the Lean in ``ExperimentLib/Papers/HuLiWager/``, ``ExperimentLib/Core/Model/``
(``DirectIndirect.lean``, ``DirectIndirectBernoulli.lean``), and
``ExperimentLib/Core/Design/BernoulliPoly.lean``.

Everything is exact (``fractions.Fraction``): designs are explicit probability tables over all
assignments of 2-6 units, potential outcomes are arbitrary tables ``y[j][z]``, and derivatives of
the Bernoulli expectation are taken on its exact polynomial. See
``docs/notes/hu-li-wager-proof-check.md``.
"""

import itertools
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------------------------
# designs, outcomes and the estimands


def allocs(n):
    return list(itertools.product([0, 1], repeat=n))


def upd(z, i, b):
    z = list(z)
    z[i] = b
    return tuple(z)


def bern(pi):
    """Bernoulli design with unit probabilities ``pi`` (any reals: a signed weighting)."""
    n = len(pi)
    D = {}
    for z in allocs(n):
        w = F(1)
        for i in range(n):
            w *= pi[i] if z[i] else 1 - pi[i]
        D[z] = w
    return D


def E(D, f):
    return sum(p * f(z) for z, p in D.items())


def pair_effect(y, i, j, z):
    """Effect of unit i's treatment on unit j's outcome, others held at z."""
    return y(j, upd(z, i, 1)) - y(j, upd(z, i, 0))


def ade(D, y, n):
    return sum(E(D, lambda z, i=i: pair_effect(y, i, i, z)) for i in range(n)) / n


def aie(D, y, n):
    return (
        sum(
            E(D, lambda z, i=i, j=j: pair_effect(y, i, j, z))
            for i in range(n)
            for j in range(n)
            if j != i
        )
        / n
    )


def aoe(D, y, n):
    return ade(D, y, n) + aie(D, y, n)


def random_table(n, rng, lo=-5, hi=5):
    tab = {(j, z): F(rng.randint(lo, hi)) for j in range(n) for z in allocs(n)}
    return lambda j, z: tab[(j, z)]


def random_pi(n, rng):
    return [F(rng.randint(1, 9), 10) for _ in range(n)]


# ---------------------------------------------------------------------------------------------
# exact polynomials in one variable (coefficient lists)


def poly_add(a, b):
    m = max(len(a), len(b))
    return [(a[k] if k < len(a) else 0) + (b[k] if k < len(b) else 0) for k in range(m)]


def pmul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, yv in enumerate(b):
            out[i + j] += x * yv
    return out


def pscale(c, a):
    return [c * x for x in a]


def peval(a, t):
    return sum(c * t**k for k, c in enumerate(a))


def pderiv(a):
    return [k * a[k] for k in range(1, len(a))]


def mean_outcome_poly(y, n, line):
    """E_{pi(t)}[(1/n) sum_i Y_i] as a polynomial in t, where pi_i(t) = line[i] = (a_i, b_i)
    means pi_i = a_i + b_i t."""
    total = [F(0)]
    for z in allocs(n):
        w = [F(1)]
        for i in range(n):
            a, b = line[i]
            w = pmul(w, [a, b] if z[i] else [1 - a, -b])
        ybar = sum(y(i, z) for i in range(n)) / n
        total = poly_add(total, pscale(ybar, w))
    return total


# ---------------------------------------------------------------------------------------------
# Definitions: AOE = ADE + AIE, no-interference sanity checks (§2)


def test_no_interference_aie_zero_ade_ate():
    rng = random.Random(1)
    n = 4
    y0 = [F(rng.randint(-5, 5)) for _ in range(n)]
    y1 = [F(rng.randint(-5, 5)) for _ in range(n)]
    y = lambda j, z: y1[j] if z[j] else y0[j]  # noqa: E731
    D = bern(random_pi(n, rng))
    assert aie(D, y, n) == 0
    assert ade(D, y, n) == sum(y1[i] - y0[i] for i in range(n)) / n


# ---------------------------------------------------------------------------------------------
# Theorem 1: AOE(pi) = sum_k d/dpi_k E_pi[Ybar], and its constant-pi form


@pytest.mark.parametrize("seed", range(6))
def test_theorem1_partials(seed):
    rng = random.Random(seed)
    n = 4
    y = random_table(n, rng)
    pi = random_pi(n, rng)
    inf = F(0)
    for k in range(n):
        line = [(pi[i], F(0)) if i != k else (F(0), F(1)) for i in range(n)]
        poly = mean_outcome_poly(y, n, line)
        assert all(c == 0 for c in poly[2:])  # affine in pi_k
        inf += peval(pderiv(poly), pi[k])
    assert inf == aoe(bern(pi), y, n)


@pytest.mark.parametrize("seed", range(4))
def test_theorem1_constant_pi(seed):
    rng = random.Random(100 + seed)
    n = 4
    y = random_table(n, rng)
    poly = mean_outcome_poly(y, n, [(F(0), F(1))] * n)
    for t in [F(1, 10), F(1, 3), F(1, 2), F(4, 5)]:
        assert peval(pderiv(poly), t) == aoe(bern([t] * n), y, n)


def test_theorem1_any_real_pi():
    """The identity is polynomial, so it holds off [0, 1] too (signed weights)."""
    rng = random.Random(7)
    n = 3
    y = random_table(n, rng)
    pi = [F(-1, 2), F(3, 2), F(2)]
    inf = F(0)
    for k in range(n):
        line = [(pi[i], F(0)) if i != k else (F(0), F(1)) for i in range(n)]
        inf += peval(pderiv(mean_outcome_poly(y, n, line)), pi[k])
    assert inf == aoe(bern(pi), y, n)


# ---------------------------------------------------------------------------------------------
# Appendix A: HT estimators of ADE (Savje et al.) and AIE (Theorem 2) are unbiased


def graph_outcomes(n, Eg, rng):
    """Random outcomes respecting the interference graph: y_j depends on z_i only if
    i == j or Eg[i][j] (i -> j)."""
    tabs = []
    for j in range(n):
        rel = [i for i in range(n) if i == j or Eg[i][j]]
        tab = {
            key: F(rng.randint(-5, 5))
            for key in itertools.product([0, 1], repeat=len(rel))
        }
        tabs.append((rel, tab))
    return lambda j, z: tabs[j][1][tuple(z[i] for i in tabs[j][0])]


def ht_ade(pi, y, n, z):
    return (
        sum(
            z[i] * y(i, z) / pi[i] - (1 - z[i]) * y(i, z) / (1 - pi[i])
            for i in range(n)
        )
        / n
    )


def ht_aie(pi, Eg, y, n, z):
    return (
        sum(
            z[i] * y(j, z) / pi[i] - (1 - z[i]) * y(j, z) / (1 - pi[i])
            for i in range(n)
            for j in range(n)
            if j != i and Eg[i][j]
        )
        / n
    )


@pytest.mark.parametrize("seed", range(6))
def test_theorem2_ht_aie_unbiased(seed):
    rng = random.Random(200 + seed)
    n = 4
    Eg = [[int(i != j and rng.random() < 0.5) for j in range(n)] for i in range(n)]
    y = graph_outcomes(n, Eg, rng)
    pi = random_pi(n, rng)
    D = bern(pi)
    assert E(D, lambda z: ht_aie(pi, Eg, y, n, z)) == aie(D, y, n)
    assert E(D, lambda z: ht_ade(pi, y, n, z)) == ade(D, y, n)


def test_theorem2_needs_graph_condition():
    """Without (A.2) the graph-restricted HT estimator is biased: y_1 depends on z_0 but the
    analyst's graph has no edge 0 -> 1."""
    n = 2
    y = lambda j, z: F(z[0]) if j == 1 else F(0)  # noqa: E731
    Eg = [[0, 0], [0, 0]]
    pi = [F(1, 2), F(1, 2)]
    D = bern(pi)
    assert E(D, lambda z: ht_aie(pi, Eg, y, n, z)) == 0
    assert aie(D, y, n) == F(1, 2)


# ---------------------------------------------------------------------------------------------
# §3: Hudgens-Halloran direct effect


def hh_de(D, y, n):
    out = F(0)
    for i in range(n):
        p1 = E(D, lambda z: z[i])
        out += E(D, lambda z: z[i] * y(i, z)) / p1 - E(
            D, lambda z: (1 - z[i]) * y(i, z)
        ) / (1 - p1)
    return out / n


@pytest.mark.parametrize("seed", range(4))
def test_hh_equals_ade_bernoulli(seed):
    rng = random.Random(300 + seed)
    n = 3
    y = random_table(n, rng)
    D = bern(random_pi(n, rng))
    assert hh_de(D, y, n) == ade(D, y, n)


def test_hh_crd_counterexample():
    """Two units, exactly one treated; y_0 = z_1, y_1 = 0: no direct effects, HH = -1/2."""
    n = 2
    D = {(1, 0): F(1, 2), (0, 1): F(1, 2), (0, 0): F(0), (1, 1): F(0)}
    y = lambda j, z: F(z[1]) if j == 0 else F(0)  # noqa: E731
    assert all(pair_effect(y, i, i, z) == 0 for i in range(n) for z in allocs(n))
    assert ade(D, y, n) == 0
    assert hh_de(D, y, n) == F(-1, 2)


def test_ie_corrected_and_printed():
    """tau_IE(pi, pi') as printed compares E_pi with E_pi, so it is identically zero; the
    intended contrast compares E_pi with E_pi'."""
    n = 3
    y = lambda _j, z: F(sum(z))  # noqa: E731
    pi, pi2 = [F(1, 4)] * n, [F(3, 4)] * n

    def ie(Da, Db):
        return (
            sum(
                E(Da, lambda z, i=i: y(i, upd(z, i, 0)))
                - E(Db, lambda z, i=i: y(i, upd(z, i, 0)))
                for i in range(n)
            )
            / n
        )

    assert ie(bern(pi), bern(pi)) == 0
    assert ie(bern(pi), bern(pi2)) == F(-1)

    # hhIE_bernoulli: the conditional means E[Y_i | W_i = 0] of two Bernoulli trials give the same
    def cond0(D, i, y):
        return E(D, lambda z: (1 - z[i]) * y(i, z)) / E(D, lambda z: 1 - z[i])

    rng = random.Random(11)
    y = random_table(n, rng)
    Da, Db = bern(random_pi(n, rng)), bern(random_pi(n, rng))
    assert ie(Da, Db) == sum(cond0(Da, i, y) - cond0(Db, i, y) for i in range(n)) / n


def test_amr_normalization_breaks_theorem1():
    """Normalizing the AIE by the number of summands, as tau_AMR does, breaks AOE = INF."""
    n = 3
    y = lambda j, z: F(sum(z[k] for k in range(n) if k != j))  # noqa: E731
    D = bern([F(1, 2)] * n)
    norm = sum(
        E(D, lambda z, i=i, j=j: pair_effect(y, i, j, z))
        for i in range(n)
        for j in range(n)
        if j != i
    ) / (n * (n - 1))
    assert aie(D, y, n) == 2 and norm == 1
    assert ade(D, y, n) + norm != aoe(D, y, n)


def test_remark_scaling():
    """Y_i(w) = (sum w - n pi)/sqrt(n pi (1-pi)): AIE = (n-1)/sqrt(n pi(1-pi)), not sqrt(n).
    At n = 4, pi = 1/2 the scale is 1 and AIE = 3 != 2."""
    n = 4
    y = lambda _j, z: F(sum(z)) - 2  # noqa: E731
    D = bern([F(1, 2)] * n)
    assert aie(D, y, n) == 3
    assert ade(D, y, n) == 1


def test_remark_scaling_squares():
    """AIE^2 = (n-1)^2/(n pi(1-pi)) by enumeration of the unscaled outcome; the printed value has
    square n. On this grid they agree only at n = 2, pi = 1/2, and AIE^2/n -> 1/(pi(1-pi)) >= 4."""
    agree = []
    for n in range(2, 7):
        for p in [F(1, 4), F(1, 3), F(1, 2), F(2, 3)]:
            unscaled = lambda _j, z, n=n, p=p: F(sum(z)) - n * p  # noqa: E731
            sq = aie(bern([p] * n), unscaled, n) ** 2 / (n * p * (1 - p))
            assert sq == F((n - 1) ** 2) / (n * p * (1 - p))
            if sq == n:
                agree.append((n, p))
    assert agree == [(2, F(1, 2))]
    for p in [F(1, 4), F(1, 2)]:
        lim, big = 1 / (p * (1 - p)), 10**6
        assert lim >= 4
        assert abs(F(big - 1, big) ** 2 * lim - lim) < F(1, 10**4)


# ---------------------------------------------------------------------------------------------
# §4 Examples 1 and 2 (linear models), on any design


def random_design(n, rng):
    w = {z: F(rng.randint(0, 4)) for z in allocs(n)}
    s = sum(w.values())
    return {z: v / s for z, v in w.items()}


@pytest.mark.parametrize("seed", range(4))
def test_example2_saturated(seed):
    rng = random.Random(400 + seed)
    n = 4
    a = [F(rng.randint(-3, 3)) for _ in range(n)]
    B = [[F(rng.randint(-3, 3)) for _ in range(n)] for _ in range(n)]  # B[i][j]: j -> i
    y = lambda i, z: a[i] + sum(B[i][j] * z[j] for j in range(n))  # noqa: E731
    D = random_design(n, rng)
    assert ade(D, y, n) == sum(B[i][i] for i in range(n)) / n
    assert (
        aie(D, y, n) == sum(B[i][j] for i in range(n) for j in range(n) if j != i) / n
    )
    for i, j, z in itertools.product(range(n), range(n), allocs(n)):
        assert pair_effect(y, i, j, z) == B[j][i]  # nu_ji, not the printed nu_ij
    # AOE = GATE for linear outcomes
    gate = sum(y(i, (1,) * n) - y(i, (0,) * n) for i in range(n)) / n
    assert aoe(D, y, n) == gate


def lim_outcome(Eg, b1, b2, b3, eps):
    n = len(Eg)

    def y(i, z):
        d = sum(Eg[i][j] for j in range(n) if j != i)
        treated = F(sum(Eg[i][j] * z[j] for j in range(n) if j != i))
        share = treated / d if d else F(0)
        return b1 + b2 * z[i] + b3 * share + eps[i]

    return y


@pytest.mark.parametrize("seed", range(4))
def test_example1_linear_in_means(seed):
    rng = random.Random(500 + seed)
    n = 4
    while True:  # directed graph, every unit has an out-neighbour in E_i.
        Eg = [[int(i != j and rng.random() < 0.5) for j in range(n)] for i in range(n)]
        if all(sum(r) > 0 for r in Eg):
            break
    eps = [F(rng.randint(-3, 3)) for _ in range(n)]
    y = lim_outcome(Eg, F(1), F(2), F(-3), eps)
    D = random_design(n, rng)
    assert ade(D, y, n) == 2
    assert aie(D, y, n) == -3


def test_example2_printed_pair_effect():
    """Appendix B writes nu_ij for the effect of i on j. With nu_01 = 1 and nu_10 = 0, unit 0 has
    no effect on unit 1 (the printed value is 1); the double sum is the same either way."""
    nu = [[0, 1], [0, 0]]
    y = lambda i, z: F(sum(nu[i][j] * z[j] for j in range(2)))  # noqa: E731
    assert all(pair_effect(y, 0, 1, z) == 0 for z in allocs(2))
    assert nu[0][1] == 1
    assert aie(bern([F(1, 2)] * 2), y, 2) == F(1, 2)


def test_example1_printed_pair_effect():
    """Appendix B writes beta3 E_ij / sum_{j != i} E_ij for the effect of i on j; the model gives
    beta3 E_ji / d_j. On the path 0 - 1 - 2 the effect of 0 on 1 is beta3/2 and the printed value
    is beta3; the double sums agree."""
    Eg = [[0, 1, 0], [1, 0, 1], [0, 1, 0]]
    n, b3 = 3, F(1)
    y = lim_outcome(Eg, F(0), F(0), b3, [F(0)] * n)
    deg = [sum(r) for r in Eg]
    assert all(pair_effect(y, 0, 1, z) == b3 / 2 for z in allocs(n))
    assert b3 * Eg[0][1] / deg[0] == b3
    printed = sum(b3 * Eg[i][j] / deg[i] for i in range(n) for j in range(n) if j != i)
    assert aie(bern([F(1, 2)] * n), y, n) == printed / n == b3


def test_edge_direction_conventions():
    """Example 1 has E_ij = 1 when j affects i, Appendix A when i affects j. On a directed 3-cycle
    the graph HT estimator fed Example 1's matrix has mean 0; fed its transpose, the AIE."""
    n = 3
    Eg = [[int(j == (i + 1) % n) for j in range(n)] for i in range(n)]
    y = lim_outcome(Eg, F(0), F(0), F(1), [F(0)] * n)
    pi = [F(1, 2)] * n
    D = bern(pi)
    Et = [[Eg[j][i] for j in range(n)] for i in range(n)]
    assert aie(D, y, n) == 1
    assert E(D, lambda z: ht_aie(pi, Eg, y, n, z)) == 0
    assert E(D, lambda z: ht_aie(pi, Et, y, n, z)) == 1


def test_example1_isolated_unit():
    """With an isolated unit the share is 0/0; reading it as 0, AIE = beta3 * (#non-isolated)/n."""
    Eg = [[0, 1, 0], [1, 0, 0], [0, 0, 0]]
    y = lim_outcome(Eg, F(0), F(1), F(3), [F(0)] * 3)
    D = bern([F(1, 2)] * 3)
    assert aie(D, y, 3) == 2  # = 3 * 2/3, not beta3 = 3


# ---------------------------------------------------------------------------------------------
# §4 Example 3: household exposure, two-stage design


def two_stage_design(K, m, R):
    """K clusters of size m (units c*m .. c*m+m-1); R clusters treated by complete
    randomization; one uniformly chosen unit treated in each treated cluster."""
    n = K * m
    D = {z: F(0) for z in allocs(n)}
    subsets = list(itertools.combinations(range(K), R))
    for S in subsets:
        for choice in itertools.product(range(m), repeat=R):
            z = [0] * n
            for c, k in zip(S, choice):
                z[c * m + k] = 1
            D[tuple(z)] += F(1, len(subsets) * m**R)
    return D


def exposure_outcome(tab, m):
    """tab[i] = (Y11, Y10, Y01, Y00): treated & exposed, treated, exposed, none."""

    def y(i, z):
        c = i // m
        nbr = any(z[k] for k in range(c * m, c * m + m) if k != i)
        Y11, Y10, Y01, Y00 = tab[i]
        if z[i]:
            return Y11 if nbr else Y10
        return Y01 if nbr else Y00

    return y


@pytest.mark.parametrize("K,m,R", [(2, 2, 1), (2, 3, 1), (3, 2, 2), (3, 2, 1)])
def test_example3_formulas(K, m, R):
    rng = random.Random(K * 100 + m * 10 + R)
    n = K * m
    D = two_stage_design(K, m, R)
    assert sum(D.values()) == 1
    rho = F(R, K)
    # the design's two properties used by the general Lean theorem
    for z, p in D.items():
        if p:
            for c in range(K):
                assert sum(z[c * m : c * m + m]) <= 1
    for k in range(n):
        assert E(D, lambda z: z[k]) == rho / m
    tab = [tuple(F(rng.randint(-5, 5)) for _ in range(4)) for _ in range(n)]
    y = exposure_outcome(tab, m)
    self1 = sum(t[0] - t[2] for t in tab) / n
    self0 = sum(t[1] - t[3] for t in tab) / n
    spill1 = sum(t[0] - t[1] for t in tab) / n
    spill0 = sum(t[2] - t[3] for t in tab) / n
    assert ade(D, y, n) == (rho - rho / m) * self1 + (1 - rho + rho / m) * self0
    assert aie(D, y, n) == (m - 1) * (rho / m * spill1 + (1 - rho + rho / m) * spill0)


def test_example3_printed_intermediate_line():
    """The printed middle line of the AIE derivation has SPILL0 coefficient
    (m-1) P(C_i=1) + P(W_i=0 & C_i=1) = (m-1) rho + rho (m-1)/m. It equals the final (correct)
    (m-1)(1 - rho + rho/m) only at rho = 1/2 (Lean ``printed_spill_coef_eq_iff`` and
    ``twoStage_spill_coef``); the exact design enumeration agrees with the final line, not the
    printed one. With P(C_i=0) in place of P(C_i=1) the line is right."""
    for m in [2, 3, 4]:
        for rho in [F(1, 4), F(1, 3), F(1, 2), F(2, 3)]:
            printed = (m - 1) * rho + rho * (m - 1) / m
            final = (m - 1) * (1 - rho + rho / m)
            assert (printed == final) == (rho == F(1, 2))
    # K = 3 clusters of size 3, R = 1 treated (rho = 1/3): the enumerated SPILL0 weight is final
    K, m, R = 3, 3, 1
    n = K * m
    D = two_stage_design(K, m, R)
    tab = [(F(0), F(0), F(1), F(0)) for _ in range(n)]  # only SPILL0 = 1
    y = exposure_outcome(tab, m)
    rho = F(R, K)
    assert aie(D, y, n) == (m - 1) * (1 - rho + rho / m)
    assert aie(D, y, n) != (m - 1) * rho + rho * (m - 1) / m
    assert aie(D, y, n) == F(14, 9) and (m - 1) * rho + rho * (m - 1) / m == F(8, 9)
    # the probabilities in the line, from the design itself
    for i in range(n):
        c = i // m
        cl = lambda z, c=c: int(any(z[c * m : c * m + m]))  # noqa: E731
        p_c1 = E(D, cl)
        p_w0c1 = E(D, lambda z, i=i, cl=cl: (1 - z[i]) * cl(z))
        assert p_c1 == rho and p_w0c1 == rho * (m - 1) / m
        assert (m - 1) * (1 - p_c1) + p_w0c1 == aie(D, y, n)
        assert (m - 1) * p_c1 + p_w0c1 == F(8, 9)


def test_example3_large_clusters():
    """The large-m sentence: tau_ADE and tau_AIE/(m-1) differ from their approximations by rho/m
    times a fixed contrast. Printed with tau_ADE for tau_AIE/(m-1), the second one fails: with an
    own effect of 1 and no spillover, tau_ADE = 1 for every m while tau_SPILL0 = 0."""
    rng = random.Random(12)
    for K, m, R in [(2, 2, 1), (2, 3, 1), (2, 4, 1), (3, 2, 2)]:
        n, rho = K * m, F(R, K)
        D = two_stage_design(K, m, R)
        tab = [tuple(F(rng.randint(-5, 5)) for _ in range(4)) for _ in range(n)]
        y = exposure_outcome(tab, m)
        self1, self0, spill1, spill0 = (
            sum(t[a] - t[b] for t in tab) / n
            for a, b in [(0, 2), (1, 3), (0, 1), (2, 3)]
        )
        err_ade = ade(D, y, n) - (rho * self1 + (1 - rho) * self0)
        assert err_ade == rho / m * (self0 - self1)
        assert aie(D, y, n) / (m - 1) - (1 - rho) * spill0 == rho / m * (
            spill1 + spill0
        )
        own = exposure_outcome([(F(1), F(1), F(0), F(0))] * n, m)
        assert ade(D, own, n) == 1


# ---------------------------------------------------------------------------------------------
# Bridge to the linear exposure model (Viviano et al., Example 1; ``Results/LinearExposure.lean``)


def project_linear_outcome(N, alpha, td, phi1, phi0):
    """Undirected graph N (neighbour lists), clamped degree max(1, |N_i|)."""

    def y(i, z):
        d = max(1, len(N[i]))
        s = F(sum(z[k] for k in N[i]), d)
        D = z[i]
        return alpha[i] + td * D + phi1 * D * s + phi0 * (1 - D) * s

    return y


def cluster_design(clus, p):
    n = len(clus)
    labels = sorted(set(clus))
    D = {z: F(0) for z in allocs(n)}
    for zc in itertools.product([0, 1], repeat=len(labels)):
        w = F(1)
        for b in zc:
            w *= p if b else 1 - p
        z = tuple(zc[labels.index(clus[i])] for i in range(n))
        D[z] += w
    return D


GRAPHS = {
    "path4": [[1], [0, 2], [1, 3], [2]],
    "star_iso": [[1, 2, 3], [0], [0], [0], []],
    "cycle5": [[4, 1], [0, 2], [1, 3], [2, 4], [3, 0]],
}


@pytest.mark.parametrize("name", list(GRAPHS))
def test_bridge_linear_exposure(name):
    N = GRAPHS[name]
    n = len(N)
    rng = random.Random(len(name))
    alpha = [F(rng.randint(-3, 3)) for _ in range(n)]
    td, phi1, phi0 = F(2), F(3), F(-1)
    y = project_linear_outcome(N, alpha, td, phi1, phi0)
    share = F(sum(1 for i in range(n) if N[i]), n)  # non-isolated share
    clus = [i // 2 for i in range(n)]
    cut = [sum(1 for k in N[i] if clus[k] != clus[i]) for i in range(n)]
    bn = sum(F(cut[i], max(1, len(N[i]))) for i in range(n)) / n
    gate = sum(y(i, (1,) * n) - y(i, (0,) * n) for i in range(n)) / n
    for p in [F(1, 4), F(1, 2), F(2, 3)]:
        for D in [bern([p] * n), cluster_design(clus, p)]:
            assert ade(D, y, n) == td + (phi1 - phi0) * p * share
            assert aie(D, y, n) == (phi1 * p + phi0 * (1 - p)) * share
            cross = (
                sum(
                    E(D, lambda z, i=i, j=j: pair_effect(y, i, j, z))
                    for i in range(n)
                    for j in range(n)
                    if j != i and clus[i] != clus[j]
                )
                / n
            )
            assert cross == (phi1 * p + phi0 * (1 - p)) * bn
        # aoe_linearOutcome_sub_gate: AOE - GATE = (phi1 - phi0)(2p - 1) s
        a = aoe(bern([p] * n), y, n)
        assert a - gate == (phi1 - phi0) * (2 * p - 1) * share
        assert (a == gate) == (p == F(1, 2))
        # bias_linearOutcome_eq_aieCross: HT bias = -AIE_cross - (phi1 - phi0)(1 - 2p) b_n
        Dc = cluster_design(clus, p)
        ht = E(
            Dc,
            lambda z: (
                sum((z[i] / p - (1 - z[i]) / (1 - p)) * y(i, z) for i in range(n)) / n
            ),
        )
        assert ht - gate == -(phi1 * (1 - p) + phi0 * p) * bn
        assert (
            ht - gate
            == -(phi1 * p + phi0 * (1 - p)) * bn - (phi1 - phi0) * (1 - 2 * p) * bn
        )


def test_bridge_linB_bias_is_cross_aie():
    """Under Y_i = a_i + sum_j B_ij z_j the cluster HT bias is minus the cross-cluster AIE."""
    rng = random.Random(9)
    n = 4
    a = [F(rng.randint(-3, 3)) for _ in range(n)]
    B = [[F(rng.randint(-3, 3)) for _ in range(n)] for _ in range(n)]
    y = lambda i, z: a[i] + sum(B[i][j] * z[j] for j in range(n))  # noqa: E731
    clus = [0, 0, 1, 1]
    p = F(1, 3)
    Dc = cluster_design(clus, p)
    gate = sum(y(i, (1,) * n) - y(i, (0,) * n) for i in range(n)) / n
    ht = E(
        Dc,
        lambda z: (
            sum((z[i] / p - (1 - z[i]) / (1 - p)) * y(i, z) for i in range(n)) / n
        ),
    )
    cross = (
        sum(
            E(Dc, lambda z, i=i, j=j: pair_effect(y, i, j, z))
            for i in range(n)
            for j in range(n)
            if clus[i] != clus[j]
        )
        / n
    )
    assert ht - gate == -cross
    assert ht == ade(Dc, y, n) + aie(Dc, y, n) - cross
