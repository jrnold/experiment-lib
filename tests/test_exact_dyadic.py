"""Exact-enumeration checks mirroring ``ExperimentLib/Core/Dyadic/``,
``ExperimentLib/Papers/DengLi/`` and ``ExperimentLib/Papers/LiMiao/``: the finite-sample results
of two papers on dyadic outcomes, arXiv:2402.12653 and arXiv:2505.20780.

A pair outcome is a table ``Y[i, j][a, b]``, the interaction from ``i`` to ``j`` when ``z_i =
a`` and ``z_j = b`` (``i != j``). Designs are explicit probability tables and everything is a
``fractions.Fraction``, so every equality below is exact. Each test names the Lean theorem it
mirrors. See ``docs/notes/deng-li-proof-check.md`` and
``docs/notes/dyadic-proof-check.md``."""

import itertools
import random
from fractions import Fraction as F

import pytest

HALF = F(1, 2)

# ---------------------------------------------------------------------------------------------
# designs


def allocs(n):
    return list(itertools.product([0, 1], repeat=n))


def bern(p):
    D = {}
    for z in allocs(len(p)):
        w = F(1)
        for pi, zi in zip(p, z, strict=True):
            w *= pi if zi else 1 - pi
        D[z] = w
    return D


def fixed_size(n, m):
    """Uniform over the assignments with exactly m ones (complete randomization)."""
    S = [z for z in allocs(n) if sum(z) == m]
    return {z: F(1, len(S)) for z in S}


def by_cluster(D, clus):
    """Lift a design on clusters to units."""
    out = {}
    for z, w in D.items():
        u = tuple(z[c] for c in clus)
        out[u] = out.get(u, F(0)) + w
    return out


def E(D, f):
    return sum(w * f(z) for z, w in D.items() if w != 0)


def var(D, f):
    m = E(D, f)
    return E(D, lambda z: (f(z) - m) ** 2)


# ---------------------------------------------------------------------------------------------
# pair outcomes, estimands, estimators


def pairs(n):
    return [(i, j) for i in range(n) for j in range(n) if i != j]


def random_outcome(n, rng, lo=-5, hi=5):
    return {
        ij: {ab: F(rng.randint(lo, hi)) for ab in itertools.product([0, 1], repeat=2)}
        for ij in pairs(n)
    }


def linear_outcome(n, alpha, beta, gamma, zeta):
    """``alpha + beta z_i + gamma z_j + zeta z_i z_j`` (eq. (7) of 2402.12653)."""
    return {
        (i, j): {
            (a, b): F(alpha(i, j) + beta(i, j) * a + gamma(i, j) * b + zeta(i, j) * a * b)
            for a in (0, 1)
            for b in (0, 1)
        }
        for i, j in pairs(n)
    }


def random_p(n, rng):
    return [F(rng.randint(1, 9), 10) for _ in range(n)]


def n_of(Y):
    return 1 + max(i for i, _ in Y)


def mean_pairs(Y, f):
    n = n_of(Y)
    return sum((f(i, j) for i, j in pairs(n)), F(0)) / n


def beta(Y, i, j):
    return Y[i, j][1, 0] - Y[i, j][0, 0]


def gamma(Y, i, j):
    return Y[i, j][0, 1] - Y[i, j][0, 0]


def zeta(Y, i, j):
    return Y[i, j][1, 1] - Y[i, j][1, 0] - Y[i, j][0, 1] + Y[i, j][0, 0]


def tau(Y):
    return mean_pairs(Y, lambda i, j: Y[i, j][1, 1] - Y[i, j][0, 0])


def inter(Y):
    return mean_pairs(Y, lambda i, j: zeta(Y, i, j))


def recv(Y, j, z):
    return sum(Y[i, j][z[i], z[j]] for i in range(len(z)) if i != j)


def sent(Y, i, z):
    return sum(Y[i, j][z[i], z[j]] for j in range(len(z)) if j != i)


def contrast(v, a, b, z):
    """``(1/n) sum_i (z_i/a_i - (1 - z_i)/b_i) v_i``."""
    n = len(z)
    return sum(v[i] / a[i] if z[i] else -v[i] / b[i] for i in range(n)) / n


def recv_ht(Y, a, b, z):
    return contrast([recv(Y, i, z) for i in range(len(z))], a, b, z)


def sent_ht(Y, a, b, z):
    return contrast([sent(Y, i, z) for i in range(len(z))], a, b, z)


def sum_ht(Y, a, b, z):
    return recv_ht(Y, a, b, z) + sent_ht(Y, a, b, z)


def q_of(p):
    return [1 - x for x in p]


def pair_ht(Y, p11, p00, z):
    """``(1/n) sum_{i != j} (z_i z_j / p11_ij - (1 - z_i)(1 - z_j) / p00_ij) Y_ij``."""
    return mean_pairs(
        Y,
        lambda i, j: (
            Y[i, j][z[i], z[j]]
            * (F(z[i] * z[j]) / p11(i, j) - F((1 - z[i]) * (1 - z[j])) / p00(i, j))
        ),
    )


def pair_ht_bern(Y, p, z):
    return pair_ht(Y, lambda i, j: p[i] * p[j], lambda i, j: (1 - p[i]) * (1 - p[j]), z)


def cell_w(p, i, j, a, b):
    """Signed inverse-probability weight of cell (a, b) in the HT interaction estimator."""
    pr = (p[i] if a else 1 - p[i]) * (p[j] if b else 1 - p[j])
    return (1 if a == b else -1) / pr


def inter_ht(Y, p, z):
    return mean_pairs(Y, lambda i, j: cell_w(p, i, j, z[i], z[j]) * Y[i, j][z[i], z[j]])


# ---------------------------------------------------------------------------------------------
# 1a. The received, sent and summed contrasts under Bernoulli(p_i)


@pytest.mark.parametrize("seed", range(8))
def test_contrasts_heterogeneous_p(seed):
    """``E_recvHT``, ``E_sentHT``, ``E_sumHT``."""
    rng = random.Random(seed)
    n = rng.choice([2, 3, 4, 5])
    Y, p = random_outcome(n, rng), random_p(n, rng)
    D, q = bern(p), q_of(p)
    er = mean_pairs(Y, lambda i, j: gamma(Y, i, j) + p[i] * zeta(Y, i, j))
    es = mean_pairs(Y, lambda i, j: beta(Y, i, j) + p[j] * zeta(Y, i, j))
    assert E(D, lambda z: recv_ht(Y, p, q, z)) == er
    assert E(D, lambda z: sent_ht(Y, p, q, z)) == es
    bias = mean_pairs(Y, lambda i, j: (p[i] + p[j] - 1) * zeta(Y, i, j))
    assert E(D, lambda z: sum_ht(Y, p, q, z)) == tau(Y) + bias


@pytest.mark.parametrize("seed", range(6))
def test_contrasts_common_p(seed):
    """``E_recvHT_common``, ``E_sentHT_common`` (the four potential outcomes), ``E_sumHT_common``
    (``tau + (2p - 1) I``), ``sumHT_unbiased_half``, and 2402.12653's Props. 1-2 and Theorem 1."""
    rng = random.Random(100 + seed)
    n = rng.choice([3, 4, 5])
    Y = random_outcome(n, rng)
    for p in (F(1, 5), HALF, F(7, 10)):
        P, Q, D = [p] * n, [1 - p] * n, bern([p] * n)
        er, es = E(D, lambda z: recv_ht(Y, P, Q, z)), E(D, lambda z: sent_ht(Y, P, Q, z))
        assert er == mean_pairs(
            Y,
            lambda i, j: (
                p * (Y[i, j][1, 1] - Y[i, j][1, 0]) + (1 - p) * (Y[i, j][0, 1] - Y[i, j][0, 0])
            ),
        )
        assert es == mean_pairs(
            Y,
            lambda i, j: (
                p * (Y[i, j][1, 1] - Y[i, j][0, 1]) + (1 - p) * (Y[i, j][1, 0] - Y[i, j][0, 0])
            ),
        )
        assert er + es == tau(Y) + (2 * p - 1) * inter(Y)
        # the paper's parametrization
        assert er == mean_pairs(Y, lambda i, j: gamma(Y, i, j) + p * zeta(Y, i, j))
        assert es == mean_pairs(Y, lambda i, j: beta(Y, i, j) + p * zeta(Y, i, j))
        if p == HALF:
            assert er + es == tau(Y)


# ---------------------------------------------------------------------------------------------
# 1b. The route through ADE, AIE and f'(p) (M22)


def upd(z, i, b):
    z = list(z)
    z[i] = b
    return tuple(z)


@pytest.mark.parametrize("seed", range(5))
def test_contrasts_are_ade_and_aie_of_received(seed):
    """``E_recvHT_eq_ade``, ``E_sentHT_eq_aie``, ``aoe_recv``: on the received metric, the received
    contrast targets the ADE and the sent contrast the AIE; their sum is ``f'(p)``."""
    rng = random.Random(200 + seed)
    n = 4
    Y, p = random_outcome(n, rng), random_p(n, rng)
    D, q = bern(p), q_of(p)

    def eff(i, j):
        return E(D, lambda z: recv(Y, j, upd(z, i, 1)) - recv(Y, j, upd(z, i, 0)))

    ade = sum(eff(i, i) for i in range(n)) / n
    aie = sum(eff(i, j) for i, j in pairs(n)) / n
    assert ade == E(D, lambda z: recv_ht(Y, p, q, z))
    assert aie == E(D, lambda z: sent_ht(Y, p, q, z))


@pytest.mark.parametrize("seed", range(5))
def test_mean_received_is_quadratic(seed):
    """``bernPoly_mean_recv``, ``deriv_bernPoly_mean_recv``: ``f(t) = f(0) +
    t(B + G) + t^2 I``, so ``f'(p) = tau + (2p - 1) I`` and the midpoint slope is ``tau``."""
    rng = random.Random(300 + seed)
    n = 4
    Y = random_outcome(n, rng)

    def f(t):  # any real t: a signed weighting off [0, 1]
        return E(bern([t] * n), lambda z: sum(recv(Y, j, z) for j in range(n)) / n)

    B = mean_pairs(Y, lambda i, j: beta(Y, i, j))
    G = mean_pairs(Y, lambda i, j: gamma(Y, i, j))
    f0 = mean_pairs(Y, lambda i, j: Y[i, j][0, 0])
    for t in (F(-1), F(0), F(1, 3), HALF, F(1), F(2)):
        assert f(t) == f0 + t * (B + G) + t**2 * inter(Y)
    assert f(1) - f(0) == tau(Y)
    h = F(1, 7)  # a central difference is the exact derivative of a quadratic
    for p in (F(1, 5), HALF, F(4, 5)):
        assert (f(p + h) - f(p - h)) / (2 * h) == tau(Y) + (2 * p - 1) * inter(Y)


# ---------------------------------------------------------------------------------------------
# 1c. Partial enrollment, any enrollment design


def enrolled_expectation(DV, pi, f):
    """``E f(V, W)`` with ``V ~ DV`` and ``W_i = V_i * coin_i``, coins Bernoulli(pi)."""
    n = len(next(iter(DV)))
    coins = bern([pi] * n)
    total = F(0)
    for v, w in DV.items():
        for c, u in coins.items():
            total += w * u * f(v, tuple(vi * ci for vi, ci in zip(v, c, strict=True)))
    return total


def enroll_contrast(v_out, v, w, e, pi):
    n = len(v)
    return (
        sum(
            v_out[i] * (F(v[i] * w[i]) / (e * pi) - F(v[i] * (1 - w[i])) / (e * (1 - pi)))
            for i in range(n)
        )
        / n
    )


def enroll_recv(Y, v, w, e, pi):
    return enroll_contrast([recv(Y, i, w) for i in range(len(w))], v, w, e, pi)


def enroll_sent(Y, v, w, e, pi):
    return enroll_contrast([sent(Y, i, w) for i in range(len(w))], v, w, e, pi)


def joint(DV, i, j):
    return E(DV, lambda v: F(v[i] * v[j]))


def enrollment_designs():
    """(name, design on 4 units, marginal enrollment probability)"""
    clus = [0, 0, 1, 2]
    return [
        ("unit coins", bern([F(1, 5)] * 4), F(1, 5)),
        ("everyone", bern([F(1)] * 4), F(1)),
        ("3 of 4 users", fixed_size(4, 3), F(3, 4)),
        ("cluster coins", by_cluster(bern([F(1, 5)] * 3), clus), F(1, 5)),
        ("2 of 3 clusters", by_cluster(fixed_size(3, 2), clus), F(2, 3)),
    ]


@pytest.mark.parametrize("k", range(5))
@pytest.mark.parametrize("pi", [F(1, 3), HALF])
def test_enrollment_any_design(k, pi):
    """``E_enrollRecv``, ``E_enrollSent``, ``E_enrollSum``: with ``P(V_i = 1) = e`` for all ``i``,
    the interaction enters with weight ``pi * P(V_i = V_j = 1) / e``."""
    name, DV, e = enrollment_designs()[k]
    Y = random_outcome(4, random.Random(400 + k))
    assert all(E(DV, lambda v, i=i: F(v[i])) == e for i in range(4)), name

    def r(i, j):
        return pi * joint(DV, i, j) / e

    er = enrolled_expectation(DV, pi, lambda v, w: enroll_recv(Y, v, w, e, pi))
    es = enrolled_expectation(DV, pi, lambda v, w: enroll_sent(Y, v, w, e, pi))
    assert er == mean_pairs(Y, lambda i, j: gamma(Y, i, j) + r(i, j) * zeta(Y, i, j))
    assert es == mean_pairs(Y, lambda i, j: beta(Y, i, j) + r(i, j) * zeta(Y, i, j))
    bias = er + es - tau(Y)
    assert bias == -mean_pairs(Y, lambda i, j: (1 - 2 * r(i, j)) * zeta(Y, i, j))
    if name in ("unit coins", "everyone"):
        # ``dl_theorem2`` (and Theorem 1 at e = 1)
        assert bias == -(1 - 2 * e * pi) * inter(Y)
        assert er == mean_pairs(Y, lambda i, j: gamma(Y, i, j) + e * pi * zeta(Y, i, j))
        assert es == mean_pairs(Y, lambda i, j: beta(Y, i, j) + e * pi * zeta(Y, i, j))
    if name == "3 of 4 users":
        # drawing a fixed number of users: the joint probability is (n1 - 1)/(n - 1) times e
        assert bias == -(1 - 2 * pi * F(2, 3)) * inter(Y)


# ---------------------------------------------------------------------------------------------
# 2a. The pair HT estimator


@pytest.mark.parametrize("seed", range(6))
def test_pair_ht_unbiased(seed):
    """``E_pairHT_bernoulli`` (heterogeneous p) and ``E_pairHT`` (any design whose pairs have both
    endpoints in either arm with positive probability), e.g. complete randomization."""
    rng = random.Random(500 + seed)
    n = rng.choice([4, 5])
    Y, p = random_outcome(n, rng), random_p(n, rng)
    assert E(bern(p), lambda z: pair_ht_bern(Y, p, z)) == tau(Y)
    D = fixed_size(n, 2)
    p11 = lambda i, j: E(D, lambda z: F(z[i] * z[j]))  # noqa: E731
    p00 = lambda i, j: E(D, lambda z: F((1 - z[i]) * (1 - z[j])))  # noqa: E731
    assert p11(0, 1) == F(2, n * (n - 1))
    assert E(D, lambda z: pair_ht(Y, p11, p00, z)) == tau(Y)


def test_mixed_ht_unbiased():
    """``lm_mixHT``: with unit outcomes ``Y_ii(z_i)`` (Discussion of 2505.20780)."""
    rng = random.Random(7)
    n = 4
    Y, p = random_outcome(n, rng), random_p(n, rng)
    s = [(F(rng.randint(-4, 4)), F(rng.randint(-4, 4))) for _ in range(n)]
    est = E(
        bern(p),
        lambda z: pair_ht_bern(Y, p, z) + contrast([s[i][z[i]] for i in range(n)], p, q_of(p), z),
    )
    assert est == tau(Y) + sum(s1 - s0 for s0, s1 in s) / n


# ---------------------------------------------------------------------------------------------
# 2b. Received + sent - (2p - 1) I-hat is the pair estimator, on every assignment


@pytest.mark.parametrize("seed", range(5))
def test_pointwise_identity(seed):
    """``sumHT_sub_interHT_eq_pairHT`` (heterogeneous p: the correction is ``p_i + p_j - 1`` pair by
    pair) and ``sumHT_sub_interHT_common``."""
    rng = random.Random(600 + seed)
    n = 4
    Y, p = random_outcome(n, rng), random_p(n, rng)
    q = q_of(p)
    c = F(3, 10)
    for z in allocs(n):
        corr = mean_pairs(
            Y,
            lambda i, j: (p[i] + p[j] - 1) * cell_w(p, i, j, z[i], z[j]) * Y[i, j][z[i], z[j]],
        )
        assert sum_ht(Y, p, q, z) - corr == pair_ht_bern(Y, p, z)
        lhs = sum_ht(Y, [c] * n, [1 - c] * n, z) - (2 * c - 1) * inter_ht(Y, [c] * n, z)
        tt = sum(Y[ij][1, 1] for ij in pairs(n) if z[ij[0]] and z[ij[1]])
        cc = sum(Y[ij][0, 0] for ij in pairs(n) if not z[ij[0]] and not z[ij[1]])
        assert lhs == (tt / c**2 - cc / (1 - c) ** 2) / n


@pytest.mark.parametrize("k", range(5))
def test_pair_ht_on_enrolled_pairs(k):
    """``E_pairEnroll``: pairs enrolled together, weighted by their joint enrollment probability,
    are unbiased for the whole population's effect under every enrollment design."""
    _, DV, _ = enrollment_designs()[k]
    Y, pi = random_outcome(4, random.Random(550 + k)), F(2, 5)

    def est(v, w):
        return mean_pairs(
            Y,
            lambda i, j: (
                Y[i, j][w[i], w[j]]
                * v[i]
                * v[j]
                * (F(w[i] * w[j]) / pi**2 - F((1 - w[i]) * (1 - w[j])) / (1 - pi) ** 2)
                / joint(DV, i, j)
            ),
        )

    assert enrolled_expectation(DV, pi, est) == tau(Y)


def test_inter_ht_unbiased():
    """``E_interHT``."""
    rng = random.Random(8)
    Y, p = random_outcome(4, rng), random_p(4, rng)
    assert E(bern(p), lambda z: inter_ht(Y, p, z)) == inter(Y)


# ---------------------------------------------------------------------------------------------
# 3. Variance of the pair estimator and the plug-in estimators


def S(Y, i, j, b):
    return Y[i, j][b, b] + Y[j, i][b, b]


def T(Y, i, j):
    return S(Y, i, j, 1) - S(Y, i, j, 0)


def triples(n):
    return [(i, j, k) for i in range(n) for j in range(n) for k in range(n) if len({i, j, k}) == 3]


def sigma2_display(Y, p):
    """Equation ``eq:vartau`` of 2505.20780, with the last product inside the sum over k."""
    n, q = n_of(Y), q_of(p)
    d = sum(
        S(Y, i, j, 1) ** 2 / (p[i] * p[j]) + S(Y, i, j, 0) ** 2 / (q[i] * q[j]) - T(Y, i, j) ** 2
        for i, j in pairs(n)
    )
    t = sum(
        S(Y, i, j, 1) * S(Y, i, k, 1) / p[i]
        + S(Y, i, j, 0) * S(Y, i, k, 0) / q[i]
        - T(Y, i, j) * T(Y, i, k)
        for i, j, k in triples(n)
    )
    return (d / 2 + t) / n**2


def sigma2_hoeffding(Y, p):
    """``var_pairHTb_hoeffding``: main effects of single coins plus pair products."""
    n, q = n_of(Y), q_of(p)
    main = sum(
        sum(q[i] * S(Y, i, j, 1) + p[i] * S(Y, i, j, 0) for j in range(n) if j != i) ** 2
        / (p[i] * q[i])
        for i in range(n)
    )
    prod = sum(
        (q[i] * q[j] * S(Y, i, j, 1) - p[i] * p[j] * S(Y, i, j, 0)) ** 2
        / (p[i] * q[i] * p[j] * q[j])
        for i, j in pairs(n)
    )
    return (main + prod / 2) / n**2


def sigma2_hat(Y, p, z, delta=None):
    """``eq:varest`` (``delta=None``) and ``eq:varest2`` of 2505.20780, from the observed data."""
    n, q = n_of(Y), q_of(p)
    obs = {(i, j): Y[i, j][z[i], z[j]] + Y[j, i][z[j], z[i]] for i, j in pairs(n)}
    total = F(0)
    for i, j in pairs(n):
        tt, cc = z[i] * z[j], (1 - z[i]) * (1 - z[j])
        pij, qij = p[i] * p[j], q[i] * q[j]
        total += (tt / pij**2 + cc / qij**2) * obs[i, j] ** 2 / 2
        if delta is not None:
            total += delta * (tt / pij + cc / qij) * obs[i, j] ** 2
    for i, j, k in triples(n):
        ttt, ccc = z[i] * z[j] * z[k], (1 - z[i]) * (1 - z[j]) * (1 - z[k])
        u, w = (F(1), F(1)) if delta is None else (q[i], p[i])
        total += (
            (u * ttt / (p[i] * p[j] * p[i] * p[k]) + w * ccc / (q[i] * q[j] * q[i] * q[k]))
            * obs[i, j]
            * obs[i, k]
        )
    return total / n**2


def deg(Y, i, b):
    """Number of partners with ``S_ij(b, b) != 0``."""
    return sum(1 for j in range(n_of(Y)) if j != i and S(Y, i, j, b) != 0)


def nbr(Y, i, b):
    """The paper's ``|N_i(b)|``: partners with ``Y_ij(b, b) != 0`` or ``Y_ji(b, b) != 0``."""
    return sum(1 for j in range(n_of(Y)) if j != i and (Y[i, j][b, b] != 0 or Y[j, i][b, b] != 0))


def sparse_outcome(n, rng, density=0.5):
    Y = random_outcome(n, rng)
    for ij in pairs(n):
        for ab in Y[ij]:
            if rng.random() > density:
                Y[ij][ab] = F(0)
    return Y


@pytest.mark.parametrize("seed", range(6))
def test_variance_display(seed):
    """``var_pairHTb`` (the paper's display) and ``var_pairHTb_hoeffding``."""
    rng = random.Random(700 + seed)
    n = rng.choice([2, 3, 4, 5])
    Y, p = random_outcome(n, rng), random_p(n, rng)
    v = var(bern(p), lambda z: pair_ht_bern(Y, p, z))
    assert v == sigma2_display(Y, p) == sigma2_hoeffding(Y, p)


@pytest.mark.parametrize("seed", range(6))
def test_plugin_bias_is_exact(seed):
    """``bias_varHat``, ``lm_theorem5_exact``: ``E sigma2_hat - sigma2`` is the paper's bias term at
    every n."""
    rng = random.Random(800 + seed)
    n = rng.choice([2, 3, 4])
    Y, p = random_outcome(n, rng), random_p(n, rng)
    bias = E(bern(p), lambda z: sigma2_hat(Y, p, z)) - sigma2_display(Y, p)
    rhs = sum(T(Y, i, j) ** 2 for i, j in pairs(n)) / 2
    rhs += sum(T(Y, i, j) * T(Y, i, k) for i, j, k in triples(n))
    assert bias == rhs / n**2
    # ``bias_varHat_total``
    tot = [sum(T(Y, i, j) for j in range(n) if j != i) for i in range(n)]
    assert bias == (sum(t**2 for t in tot) - sum(T(Y, i, j) ** 2 for i, j in pairs(n)) / 2) / n**2


@pytest.mark.parametrize("seed", range(6))
def test_plugin_conservative_for_same_sign_effects(seed):
    """``varHat_conservative_of_nonneg``."""
    rng = random.Random(850 + seed)
    n = 4
    Y, p = random_outcome(n, rng), random_p(n, rng)
    for ij in pairs(n):
        Y[ij][1, 1] = Y[ij][0, 0] + rng.randint(0, 3)
    assert E(bern(p), lambda z: sigma2_hat(Y, p, z)) >= sigma2_display(Y, p)


@pytest.mark.parametrize("seed", range(10))
def test_adjusted_bias_and_conservativeness(seed):
    """``bias_varHatAdj`` (exact for every ``Delta``), ``varHatAdj_conservative`` (the geometric
    mean of the two partner counts is enough), and its corollary with the paper's condition."""
    rng = random.Random(900 + seed)
    n = rng.choice([3, 4])
    Y, p = sparse_outcome(n, rng), random_p(n, rng)
    sig = sigma2_display(Y, p)

    def excess(delta):
        return E(bern(p), lambda z: sigma2_hat(Y, p, z, delta)) - sig

    for delta in (F(0), F(1, 3), F(2)):
        rhs = sum(
            T(Y, i, j) ** 2 / 2 + delta * (S(Y, i, j, 1) ** 2 + S(Y, i, j, 0) ** 2)
            for i, j in pairs(n)
        )
        rhs -= sum(
            S(Y, i, j, 1) * S(Y, i, k, 0) + S(Y, i, j, 0) * S(Y, i, k, 1) for i, j, k in triples(n)
        )
        assert excess(delta) == rhs / n**2
    dmax = max(max(deg(Y, i, 0), deg(Y, i, 1)) for i in range(n))
    assert dmax <= max(max(nbr(Y, i, 0), nbr(Y, i, 1)) for i in range(n))
    half_sq = sum(T(Y, i, j) ** 2 for i, j in pairs(n)) / (2 * n**2)
    assert excess(F(dmax)) >= half_sq  # ``varHatAdj_excess_ge``
    prod = max(deg(Y, i, 0) * deg(Y, i, 1) for i in range(n))
    delta = next(F(k, 16) for k in range(16 * n) if F(k, 16) ** 2 >= prod)
    assert excess(delta) >= half_sq


def ring_outcome(n, s1, s0):
    """Symmetric pair outcomes with ``S_{i,i+1}(1,1) = s1(i)`` and ``S_{i,i+1}(0,0) = s0(i)``,
    carried by the pair ``(i, i+1)`` alone."""
    Y = {ij: {ab: F(0) for ab in itertools.product([0, 1], repeat=2)} for ij in pairs(n)}
    for i in range(n):
        Y[i, (i + 1) % n][1, 1] = F(s1(i))
        Y[i, (i + 1) % n][0, 0] = F(s0(i))
    return Y


def test_plugin_too_small_four_cycle():
    """``varHat_anticonservative_witness``: variance 1/4, ``E sigma2_hat = 0``. The estimate is -4
    when everyone is treated."""
    Y, p = ring_outcome(4, lambda i: (-1) ** i, lambda i: 0), [HALF] * 4
    D = bern(p)
    assert var(D, lambda z: pair_ht_bern(Y, p, z)) == F(1, 4)
    assert E(D, lambda z: sigma2_hat(Y, p, z)) == 0
    assert sigma2_hat(Y, p, (1, 1, 1, 1)) == -4  # ``varHat_negative_witness``
    assert E(D, lambda z: sigma2_hat(Y, p, z, F(2))) == F(3, 2)  # with Delta = degree = 2
    # ``varHatAdj_zero_conservative``: the control outcomes are zero, so Delta = 0 is enough
    assert E(D, lambda z: sigma2_hat(Y, p, z, F(0))) == HALF


def test_adjusted_bound_is_tight_and_supplement_constant():
    """``supplement_lower_bound_counterexample``: alternating edges of the 4-cycle carry ``S(1,1) =
    1`` and ``S(0,0) = 1``. With ``Delta = 1``, the maximum degree, the excess is ``1/4 = (1/2) sum
    T^2 / n^2``, half the lower bound printed in v1's supplement."""
    Y, p = ring_outcome(4, lambda i: 1 - i % 2, lambda i: i % 2), [HALF] * 4
    assert all(nbr(Y, i, b) == 1 for i in range(4) for b in (0, 1))
    excess = E(bern(p), lambda z: sigma2_hat(Y, p, z, F(1))) - sigma2_display(Y, p)
    full_sq = sum(T(Y, i, j) ** 2 for i, j in pairs(4)) / F(16)
    assert excess == F(1, 4)
    assert full_sq == HALF
    # below the degree minus one half the expectation is too small (p-free, by ``bias_varHatAdj``)
    assert E(bern(p), lambda z: sigma2_hat(Y, p, z, F(1, 4))) < sigma2_display(Y, p)


def test_adjusted_estimate_can_be_negative():
    """Python only: ``Delta >= degree`` makes the expectation large enough, but a single
    estimate can still be negative when p is small."""
    Y, p = ring_outcome(4, lambda i: (-1) ** i, lambda i: 0), [F(1, 10)] * 4
    assert sigma2_hat(Y, p, (1, 1, 1, 1), F(2)) < 0
    assert E(bern(p), lambda z: sigma2_hat(Y, p, z, F(2))) >= sigma2_display(Y, p)


@pytest.mark.parametrize("seed", range(5))
def test_dhat_upper_bound(seed):
    """``lm_dHat_ge``: the plug-in maximum degree has expectation at least ``|N_i(1)| +
    |N_i(0)|`` for every i, hence at least the maximum counterfactual degree."""
    rng = random.Random(950 + seed)
    n = 4
    Y, p = sparse_outcome(n, rng), random_p(n, rng)
    q = q_of(p)

    def dhat(z):
        return max(
            sum(
                (F(z[i] * z[j]) / (p[i] * p[j]) + F((1 - z[i]) * (1 - z[j])) / (q[i] * q[j]))
                * (Y[i, j][z[i], z[j]] != 0 or Y[j, i][z[j], z[i]] != 0)
                for j in range(n)
                if j != i
            )
            for i in range(n)
        )

    assert E(bern(p), dhat) >= max(nbr(Y, i, 1) + nbr(Y, i, 0) for i in range(n))


# ---------------------------------------------------------------------------------------------
# 4a. "The absolute bias of the sum is smaller than that of the received contrast"


def const_effects(n, b, g, c):
    """Constant totals: each unit sends to the next one only, so ``B, G, I`` are ``b, g, c``."""
    on = lambda i, j: int(j == (i + 1) % n)  # noqa: E731
    return linear_outcome(
        n,
        lambda i, j: 0,
        lambda i, j: b * on(i, j),
        lambda i, j: g * on(i, j),
        lambda i, j: c * on(i, j),
    )


def enroll_biases(Y, e, pi):
    DV = bern([e] * n_of(Y))
    er = enrolled_expectation(DV, pi, lambda v, w: enroll_recv(Y, v, w, e, pi))
    es = enrolled_expectation(DV, pi, lambda v, w: enroll_sent(Y, v, w, e, pi))
    return er - tau(Y), er + es - tau(Y)


def test_remark_after_theorem2_is_false():
    """``remark_theorem2_counterexample``: bias 0 for received and -0.9 for the sum."""
    Y = const_effects(2, F(-95, 100), F(1), F(1))
    assert tau(Y) == F(105, 100)
    assert enroll_biases(Y, F(1, 10), HALF) == (0, F(-9, 10))


@pytest.mark.parametrize("seed", range(20))
def test_remark_after_theorem2_iff(seed):
    """``abs_bias_sum_le_iff``: ``|bias sum| <= |bias received|`` iff ``(B + r I)(B + (2 - 3 r)
    I) >= 0`` with ``r = e pi``; ``abs_bias_sum_le_of_same_sign`` (``B I >= 0`` and ``r <=
    2/3``). The displayed difference has the wrong sign (``remark_difference_sign``)."""
    rng = random.Random(1000 + seed)
    Y = random_outcome(3, rng)
    e, pi = F(rng.randint(1, 10), 10), F(rng.randint(1, 9), 10)
    r = e * pi
    br, bs = enroll_biases(Y, e, pi)
    B, inter_ = mean_pairs(Y, lambda i, j: beta(Y, i, j)), inter(Y)
    assert (abs(bs) <= abs(br)) == ((B + r * inter_) * (B + (2 - 3 * r) * inter_) >= 0)
    if B * inter_ >= 0 and r <= F(2, 3):
        assert abs(bs) <= abs(br)
    assert br - bs == -(B + r * inter_)  # the paper prints +(B + r I)


def test_same_sign_is_not_enough_past_two_thirds():
    """``abs_bias_sum_gt_of_large_share``: no main effects, everyone enrolled, ``pi = 4/5``."""
    br, bs = enroll_biases(const_effects(2, 0, 0, 1), F(1), F(4, 5))
    assert (br, bs) == (F(-1, 5), F(3, 5))


def test_subset_experiment_can_be_unbiased():
    """``remarkPair_enrollSum_unbiased``: the text after Theorem 3.2 says the sum is biased when
    ``p < 1`` and ``I != 0``; at ``e pi = 1/2`` it is not."""
    for Y in (const_effects(2, F(-95, 100), F(1), F(1)), const_effects(3, 0, 0, 1)):
        assert inter(Y) == 1
        assert enroll_biases(Y, F(4, 5), F(5, 8))[1] == 0


@pytest.mark.parametrize("seed", range(5))
def test_self_pair_condition(seed):
    """Not in Lean: with self-pairs at ``pi = 1/2`` the received contrast has bias ``-(B + I/2)``
    and the sum the mean self effect, with interactions present."""
    rng = random.Random(1050 + seed)
    n = 3
    Y, h, D = random_outcome(n, rng), [HALF] * n, bern([HALF] * n)
    s = [(F(rng.randint(-9, 9)), F(rng.randint(-9, 9))) for _ in range(n)]
    mean_self = sum(s1 - s0 for s0, s1 in s) / n

    def own(z):
        return contrast([s[i][z[i]] for i in range(n)], h, h, z)

    er = E(D, lambda z: recv_ht(Y, h, h, z) + own(z))
    es = E(D, lambda z: sent_ht(Y, h, h, z) + own(z))
    t = tau(Y) + mean_self
    assert er - t == -(mean_pairs(Y, lambda i, j: beta(Y, i, j)) + inter(Y) / 2)
    assert er + es - t == mean_self


def test_self_pair_remark_is_false():
    """``dl_selfPair_bias_half``, ``selfPair_counterexample``: with self-pairs the sum's bias at
    1/2 is the mean self effect (as the paper says), which is not always an improvement on the
    received contrast."""
    rng = random.Random(9)
    n = 3
    Y = random_outcome(n, rng)
    s = [(F(rng.randint(-4, 4)), F(rng.randint(-4, 4))) for _ in range(n)]
    h, D = [HALF] * n, bern([HALF] * n)

    def biases(Y, s):
        t = tau(Y) + sum(s1 - s0 for s0, s1 in s) / n
        r = lambda z: [recv(Y, i, z) + s[i][z[i]] for i in range(n)]  # noqa: E731
        d = lambda z: [sent(Y, i, z) + s[i][z[i]] for i in range(n)]  # noqa: E731
        er = E(D, lambda z: contrast(r(z), h, h, z))
        return er - t, er + E(D, lambda z: contrast(d(z), h, h, z)) - t

    assert biases(Y, s)[1] == sum(s1 - s0 for s0, s1 in s) / n
    zero = {ij: {ab: F(0) for ab in Y[ij]} for ij in Y}
    assert biases(zero, [(F(0), F(1))] * n) == (0, 1)


# ---------------------------------------------------------------------------------------------
# 4b, 4c. Theorem 3: whole clusters enrolled, users randomized inside them


def cluster_bias(Y, clus, e, pi, DC=None):
    DV = by_cluster(DC or bern([e] * (max(clus) + 1)), clus)
    n = len(clus)
    er = enrolled_expectation(DV, pi, lambda v, w: enroll_recv(Y, v, w, e, pi))
    es = enrolled_expectation(DV, pi, lambda v, w: enroll_sent(Y, v, w, e, pi))
    assert n == n_of(Y)
    return er - tau(Y), es + er - tau(Y)


def inter_within(Y, clus):
    return mean_pairs(Y, lambda i, j: zeta(Y, i, j) * (clus[i] == clus[j]))


def stated_bias(sigma, e, pi, inter_):
    return -(1 - 2 * e * pi) * (1 - sigma) * inter_


def stated_expectation_bias(sigma, e, pi, inter_):
    return -(1 - 2 * pi * (sigma + (1 - sigma) * e)) * inter_


@pytest.mark.parametrize("seed", range(5))
def test_theorem3_exact(seed):
    """``dl_theorem3_corrected``: the bias is ``-(1 - 2 pi) I_in - (1 - 2 e pi) I_out``, i.e. the
    paper's stated expectation with the interaction's within-cluster share for ``sigma_bar``."""
    rng = random.Random(1100 + seed)
    clus = [0, 0, 1, 1] if seed % 2 else [0, 1, 1, 2]
    Y = random_outcome(4, rng)
    e, pi = F(rng.randint(1, 9), 10), F(rng.randint(1, 9), 10)
    _, bs = cluster_bias(Y, clus, e, pi)
    inn, tot = inter_within(Y, clus), inter(Y)
    assert bs == -(1 - 2 * pi) * inn - (1 - 2 * e * pi) * (tot - inn)
    if tot != 0:
        share = inn / tot
        assert bs == stated_expectation_bias(share, e, pi, tot)
        # ``dl_theorem3_expectation_iff``: the stated expectation needs sigma_bar = that share
        for s in (share, share + F(1, 7)):
            assert (bs == stated_expectation_bias(s, e, pi, tot)) == (s == share)
    # ``cluster_enrollment_gain``: enrolling clusters instead of users moves the mean by this much
    simple = -(1 - 2 * e * pi) * tot
    assert bs - simple == 2 * pi * (1 - e) * inn


@pytest.mark.parametrize("seed", range(5))
def test_theorem3_fixed_number_of_clusters(seed):
    """``E_enrollSum`` at a fixed number of enrolled clusters: across clusters the joint
    probability is ``e (K1 - 1)/(K - 1)`` instead of ``e^2``."""
    Y, clus, pi = random_outcome(4, random.Random(1200 + seed)), [0, 0, 1, 2], F(2, 5)
    e = F(2, 3)
    _, bs = cluster_bias(Y, clus, e, pi, DC=fixed_size(3, 2))
    inn = inter_within(Y, clus)
    assert bs == -(1 - 2 * pi) * inn - (1 - 2 * pi * HALF) * (inter(Y) - inn)


def test_theorem3_stated_bias_disagrees_with_stated_expectation():
    """``dl_theorem3_internal_iff``: the two displays agree iff ``pi = 1/2``, ``sigma_bar = 0`` or
    ``I = 0``."""
    vals = [F(0), F(1, 5), HALF, F(4, 5), F(1)]
    for pi, sigma, e, i_ in itertools.product(vals, vals, vals, [F(0), F(1), F(-2)]):
        same = stated_bias(sigma, e, pi, i_) == stated_expectation_bias(sigma, e, pi, i_)
        assert same == (pi == HALF or sigma == 0 or i_ == 0)


def test_theorem3_counterexample():
    """``dl_theorem3_counterexample``: 4 users, 2 clusters of 2, the interaction within clusters and
    main effects on every ordered pair, ``pi = 1/2``, ``e = 1/5``. Every pair is a contact, since
    the paper sets ``z_ij = 0`` off the edge set, ``sigma_bar = 1/3``, the true bias is 0 and the
    paper's is -8/15. The literal display, which counts ``i`` itself among its cluster-mates, gives
    ``sigma_bar = 2/3`` and -4/15."""
    clus = [0, 0, 1, 1]
    Y = linear_outcome(
        4,
        lambda i, j: 1,
        lambda i, j: 1,
        lambda i, j: 1,
        lambda i, j: int(clus[i] == clus[j]),
    )
    assert all(Y[ij][ab] != 0 for ij in Y for ab in Y[ij])
    sigma = sum(F(sum(1 for j in range(4) if j != i and clus[j] == clus[i]), 3) for i in range(4))
    sigma /= 4
    e, pi = F(1, 5), HALF
    assert sigma == F(1, 3)
    assert inter(Y) == inter_within(Y, clus) == 1
    assert cluster_bias(Y, clus, e, pi)[1] == 0
    assert stated_bias(sigma, e, pi, inter(Y)) == F(-8, 15)
    assert stated_expectation_bias(sigma, e, pi, inter(Y)) == F(-8, 15)
    assert stated_bias(F(2, 3), e, pi, inter(Y)) == F(-4, 15)


def test_props_3_5_and_3_6_counterexample():
    """``statedRecvSentCluster_counterexample``: in the instance above both contrasts have mean 7/2
    and Propositions 3.5 and 3.6 print 97/30."""
    clus, e, pi, s = [0, 0, 1, 1], F(1, 5), HALF, F(1, 3)
    one = lambda i, j: 1  # noqa: E731
    Y = linear_outcome(4, one, one, one, lambda i, j: int(clus[i] == clus[j]))
    DV = by_cluster(bern([e] * 2), clus)
    for est, main in ((enroll_recv, gamma), (enroll_sent, beta)):
        mean = enrolled_expectation(DV, pi, lambda v, w, est=est: est(Y, v, w, e, pi))
        total = mean_pairs(Y, lambda i, j, main=main: main(Y, i, j))
        assert mean == F(7, 2)
        assert total + (s * pi + (1 - s) * e * pi) * inter(Y) == F(97, 30)


def test_theorem3_everyone_enrolled():
    """Not in Lean: at ``e = 1`` the true bias is Theorem 3.1's, not Theorem 3.3's printed one."""
    zeros = lambda i, j: 0  # noqa: E731
    Y = linear_outcome(4, zeros, zeros, zeros, lambda i, j: 1)
    pi = F(3, 10)
    assert cluster_bias(Y, [0, 0, 1, 1], F(1), pi)[1] == -(1 - 2 * pi) * inter(Y) == F(-6, 5)
    assert stated_bias(F(1, 3), F(1), pi, inter(Y)) == F(-4, 5)


def test_theorem3_regular_expectation():
    """``E_enrollSum_eq_statedExpCluster_of_regular``: on the 4-cycle with a constant interaction
    the printed expectation holds with ``sigma_bar = 1/2`` away from ``pi = 1/2``, and the
    printed bias does not."""
    zeros = lambda i, j: 0  # noqa: E731
    Y = linear_outcome(4, zeros, zeros, zeros, lambda i, j: 3 * int((i - j) % 4 in (1, 3)))
    for e, pi in ((F(1, 5), F(1, 4)), (F(2, 3), F(4, 5))):
        true = cluster_bias(Y, [0, 0, 1, 1], e, pi)[1]
        assert true == stated_expectation_bias(HALF, e, pi, inter(Y))
        assert true != stated_bias(HALF, e, pi, inter(Y))


def test_theorem3_constant_interaction():
    """``sigmaBar_mul_inter_of_regular``: with a constant interaction on the edges of a regular
    graph, ``sigma_bar`` is the right share. ``path_counterexample``: on the path 0-1-2-3 cut in
    the middle it is not (3/4 against 2/3), so equal effects are not enough."""

    def setup(edges, n, clus):
        N = {i: {j for j in range(n) if (i, j) in edges or (j, i) in edges} for i in range(n)}
        zeros = lambda i, j: 0  # noqa: E731
        Y = linear_outcome(n, zeros, zeros, zeros, lambda i, j: int(j in N[i]))
        sigma = sum(F(sum(clus[j] == clus[i] for j in N[i]), len(N[i])) for i in range(n)) / n
        return Y, sigma, inter_within(Y, clus) / inter(Y)

    clus = [0, 0, 1, 1]
    _, s, share = setup({(0, 1), (1, 2), (2, 3), (3, 0)}, 4, clus)
    assert s == share == HALF
    Y, s, share = setup({(0, 1), (1, 2), (2, 3)}, 4, clus)
    assert (s, share) == (F(3, 4), F(2, 3))
    e, pi = F(1, 5), HALF
    true = cluster_bias(Y, clus, e, pi)[1]
    assert true == F(-2, 5)
    assert stated_bias(s, e, pi, inter(Y)) == F(-3, 10)


def test_cluster_enrollment_can_raise_absolute_bias():
    """``cluster_enrollment_abs_bias_le`` needs interactions of one sign and ``pi <= 1/2``;
    ``cluster_enrollment_counterexample``: with opposite signs, enrolling users at random is
    unbiased and enrolling clusters is not."""
    clus = [0, 0, 1, 1]
    zeros = lambda i, j: 0  # noqa: E731
    # each user has one partner inside its cluster and two outside
    Y = linear_outcome(
        4, zeros, zeros, zeros, lambda i, j: F(1) if clus[i] == clus[j] else F(-1, 2)
    )
    e, pi = F(1, 5), HALF
    assert inter(Y) == 0
    assert enroll_biases(Y, e, pi)[1] == 0
    assert cluster_bias(Y, clus, e, pi)[1] == F(4, 5)
    rng = random.Random(11)
    for _ in range(5):
        Y = linear_outcome(4, zeros, zeros, zeros, lambda i, j: rng.randint(0, 3))
        pi = F(rng.randint(1, 5), 10)
        assert abs(cluster_bias(Y, clus, e, pi)[1]) <= abs(enroll_biases(Y, e, pi)[1])


def test_cluster_enrollment_needs_pi_at_most_half():
    """Not in Lean: one-signed interaction, all inside clusters, ``e = 1/10``, ``pi = 19/20``."""
    clus, zeros = [0, 0, 1, 1], lambda i, j: 0
    Y = linear_outcome(4, zeros, zeros, zeros, lambda i, j: int(clus[i] == clus[j]))
    e, pi = F(1, 10), F(19, 20)
    assert abs(enroll_biases(Y, e, pi)[1]) == F(81, 100)
    assert abs(cluster_bias(Y, clus, e, pi)[1]) == F(9, 10)


def enrolled_moments(DV, Y, e, pi):
    """Mean and variance of the sum estimator."""

    def est(v, w):
        return enroll_recv(Y, v, w, e, pi) + enroll_sent(Y, v, w, e, pi)

    m = enrolled_expectation(DV, pi, est)
    return m, enrolled_expectation(DV, pi, lambda v, w: (est(v, w) - m) ** 2)


def test_two_stage_enrollment_can_raise_the_variance():
    """``two_stage_variance_counterexample`` (``e = 1/5``; ``e = 1/2`` is not in Lean): with
    ``Y_ij = z_j`` both designs are unbiased and enrolling clusters has the larger variance. With
    outcomes that do not depend on treatment the variances are equal."""
    zeros, one = lambda i, j: 0, lambda i, j: 1
    Y = linear_outcome(4, zeros, zeros, one, zeros)
    null = linear_outcome(4, one, zeros, zeros, zeros)
    assert tau(Y) == 3
    for e, users, clusters in ((F(1, 5), F(273, 10), F(93, 2)), (HALF, F(57, 4), F(39, 2))):
        DU, DC = bern([e] * 4), by_cluster(bern([e] * 2), [0, 0, 1, 1])
        assert enrolled_moments(DU, Y, e, HALF) == (3, users)
        assert enrolled_moments(DC, Y, e, HALF) == (3, clusters)
        assert enrolled_moments(DU, null, e, HALF) == enrolled_moments(DC, null, e, HALF)


def test_table_1_columns_do_not_add_up():
    """Table 1 of 2402.12653 (percentages as printed): eq. (13) makes the third estimate the sum of
    the first two, and a standard deviation of a sum is at least the difference of the two."""
    for t1, h1, t2, h2, t, h in (
        ("-0.605", "0.255", "3.498", "1.198", "0.621", "0.5"),
        ("-0.712", "0.349", "3.381", "1.171", "0.678", "0.5"),
    ):
        assert F(t1) + F(t2) > 3 * F(t)
        assert F(h2) - F(h1) > F(h)


# ---------------------------------------------------------------------------------------------
# 4d. 2505.20780, Theorem 1: unit-level weights


def unit_cells(D, a, b, i, j, kind):
    """Coefficient of ``Y_ij(s, t)`` in ``n E[estimator]``, for s, t in {0, 1}."""

    def w(i, z):
        return 1 / a[i] if z[i] else -1 / b[i]

    def weight(z):
        return (w(i, z) if kind != "U" else 0) + (w(j, z) if kind != "D" else 0)

    return {
        (s, t): E(D, lambda z, s=s, t=t: weight(z) if (z[i], z[j]) == (s, t) else F(0))
        for s in (0, 1)
        for t in (0, 1)
    }


TARGET = {(1, 1): F(1), (0, 0): F(-1), (1, 0): F(0), (0, 1): F(0)}


def unbiased_for_all(D, a, b, n, kind="Y"):
    """Unbiased for every pair outcome: compare coefficients (``sumHT_unbiased_iff``)."""
    return all(unit_cells(D, a, b, i, j, kind) == TARGET for i, j in pairs(n))


def test_theorem1_cells_are_the_coefficients():
    """``sumHT_unbiased_iff``, ``recvHT_unbiased_iff``: the expectation is the cell sum, so unbiased
    for all outcomes means the cell conditions."""
    rng = random.Random(12)
    n = 4
    Y, p, a, b = random_outcome(n, rng), random_p(n, rng), random_p(n, rng), random_p(n, rng)
    for D in (bern(p), fixed_size(n, 2)):
        for kind, est in (("Y", sum_ht), ("U", recv_ht), ("D", sent_ht)):
            cells = mean_pairs(
                Y,
                lambda i, j: sum(
                    v * Y[i, j][st] for st, v in unit_cells(D, a, b, i, j, kind).items()
                ),
            )
            assert E(D, lambda z: est(Y, a, b, z)) == cells


def test_theorem1_ii_iff_three_units():
    """``lm_theorem1_ii``: with n >= 3 and independent assignment, only ``p = a = b = 1/2``. On a
    grid containing the n = 2 solution, every other choice fails."""
    grid = [F(3, 10), HALF, F(7, 10)]
    wgrid = [F(42, 100), HALF]
    hits = []
    for p in itertools.product(grid, repeat=3):
        D = bern(p)
        hits += [
            (p, a, b)
            for a in itertools.product(wgrid, repeat=3)
            for b in itertools.product(wgrid, repeat=3)
            if unbiased_for_all(D, a, b, 3)
        ]
    assert hits == [((HALF,) * 3, (HALF,) * 3, (HALF,) * 3)]


def test_theorem1_ii_fails_for_two_units():
    """``lm_theorem1_ii_two_units``: ``p = (0.3, 0.7)``, ``a = b = 0.42``; in general ``p_1 +
    p_2 = 1``, ``a_1 = b_2``, ``a_2 = b_1`` and ``1/a_1 + 1/a_2 = 1/(p_1 p_2)``
    (``lm_theorem1_ii_two_iff``)."""
    w = [F(42, 100)] * 2
    assert unbiased_for_all(bern([F(3, 10), F(7, 10)]), w, w, 2)
    p = [F(2, 5), F(3, 5)]
    a1 = HALF
    a2 = 1 / (1 / (p[0] * p[1]) - 1 / a1)
    assert 0 < a2 < 1 and a1 != a2
    assert unbiased_for_all(bern(p), [a1, a2], [a2, a1], 2)
    assert not unbiased_for_all(bern(p), [a1, a2], [a1, a2], 2)


def test_theorem1_ii_needs_independence():
    """``E_sumHT_half_completeRandomization``: under complete randomization of half the units
    with ``a = b = 1/2``, the mean is ``tau (n - 2)/(n - 1)``, and the estimator is the
    difference in means (``contrast_half_eq_dm``). ``completeRandomization_unbiased``: with ``a
    = b = (n - 2)/(2(n - 1))`` it is unbiased for every outcome, so ``a = b = 1/2`` is not
    necessary either."""
    rng = random.Random(13)
    for n in (4, 6):
        Y, D, h = random_outcome(n, rng), fixed_size(n, n // 2), [HALF] * n
        shrink = F(n - 2, n - 1)
        assert E(D, lambda z: sum_ht(Y, h, h, z)) == shrink * tau(Y)
        for z in D:
            v = [recv(Y, i, z) + sent(Y, i, z) for i in range(n)]
            dm = sum(v[i] for i in range(n) if z[i]) / F(n // 2)
            dm -= sum(v[i] for i in range(n) if not z[i]) / F(n // 2)
            assert dm == sum_ht(Y, h, h, z)
        c = [shrink / 2] * n
        assert unbiased_for_all(D, c, c, n)
        assert E(D, lambda z: sum_ht(Y, c, c, z)) == tau(Y)


def test_theorem1_ii_general_design():
    """``sumHT_unbiased_iff_of_mixed``: for n >= 3 and every pair split with positive probability,
    unbiased iff ``a = b = c`` (one constant), ``p_i = 1/2`` and ``P(z_i = z_j = 1) = c/2``. Checked
    on a design that is neither independent nor complete randomization."""
    n = 4
    mix = {}
    for D, w in ((bern([HALF] * n), F(1, 3)), (fixed_size(n, 2), F(2, 3))):
        for z, pr in D.items():
            mix[z] = mix.get(z, F(0)) + w * pr
    p11 = E(mix, lambda z: F(z[0] * z[1]))
    assert p11 == F(1, 3) / 4 + F(2, 3) / 6
    c = [2 * p11] * n
    assert unbiased_for_all(mix, c, c, n)
    assert not unbiased_for_all(mix, [HALF] * n, [HALF] * n, n)
    assert E(mix, lambda z: F(z[0])) == HALF


def test_theorem1_i():
    """``lm_theorem1_i``: under independent assignment with p in (0, 1), no weights make the
    received-only or sent-only estimator unbiased for all outcomes. ``lm_theorem1_i_one_arm``:
    if the design treats everyone or no one, ``a = p``, ``b = 1 - p`` is unbiased, so (i) as
    printed needs a condition on the design."""
    D = bern([F(3, 10), HALF, F(7, 10)])
    for i, j in pairs(3):
        for a in (F(3, 10), HALF):
            # P(z_i = 1, z_j = 0) > 0 gives Y_ij(1, 0) a nonzero coefficient
            assert unit_cells(D, [a] * 3, [a] * 3, i, j, "U")[1, 0] != 0
            assert unit_cells(D, [a] * 3, [a] * 3, i, j, "D")[1, 0] != 0
    p = F(3, 10)
    together = {(1, 1, 1): p, (0, 0, 0): 1 - p}
    a, b = [p] * 3, [1 - p] * 3
    assert unbiased_for_all(together, a, b, 3, "U")
    assert unbiased_for_all(together, a, b, 3, "D")
    assert not unbiased_for_all(together, a, b, 3, "Y")


# ---------------------------------------------------------------------------------------------
# Lean witness


def test_lean_witness_values():
    """Numbers in ``Witness/Dyadic.lean``: 3 units, ``Y_ij = 1 + z_i + 2 z_j + 3 z_i z_j`` on every
    ordered pair; ``p = (1/4, 1/2, 1/2)`` or a common value; clusters {0, 1} | {2}."""
    Y = linear_outcome(3, lambda i, j: 1, lambda i, j: 1, lambda i, j: 2, lambda i, j: 3)
    p, clus = [F(1, 4), HALF, HALF], [0, 0, 1]
    D, q = bern(p), q_of(p)
    assert (tau(Y), inter(Y), inter_within(Y, clus)) == (12, 6, 2)
    assert E(D, lambda z: recv_ht(Y, p, q, z)) == F(13, 2)
    assert E(D, lambda z: sent_ht(Y, p, q, z)) == F(9, 2)
    assert E(D, lambda z: sum_ht(Y, p, q, z)) == 11
    P = [F(1, 4)] * 3
    assert E(bern(P), lambda z: sum_ht(Y, P, q_of(P), z)) == 9
    z = (1, 1, 0)
    assert sum_ht(Y, P, q_of(P), z) + HALF * inter_ht(Y, P, z) == F(224, 3)
    assert E(D, lambda z: pair_ht_bern(Y, p, z)) == 12
    assert enroll_biases(Y, F(1, 5), HALF) == (F(-37, 5), F(-24, 5))
    assert enroll_biases(Y, F(1, 5), F(1, 4))[1] == F(-27, 5)
    assert cluster_bias(Y, clus, F(1, 5), F(1, 4))[1] == F(-23, 5)
    assert stated_expectation_bias(F(1, 3), F(1, 5), F(1, 4), inter(Y)) == F(-23, 5)
    v = var(D, lambda z: pair_ht_bern(Y, p, z))
    assert v == sigma2_display(Y, p) == F(5840, 9)
    assert E(D, lambda z: sigma2_hat(Y, p, z)) - v == 144
    assert E(D, lambda z: sigma2_hat(Y, p, z, F(2))) - v == F(832, 3)
