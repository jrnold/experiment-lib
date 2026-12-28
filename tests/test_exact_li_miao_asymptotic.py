# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-arithmetic mirror of the asymptotic files of `ExperimentLib/Papers/LiMiao/`.

Li, Deng, Wang & Miao, "Causal inference with dyadic data in randomized experiments"
(arXiv:2505.20780v2), Theorems 2(ii) to 6. Every check enumerates the Bernoulli design on a small
population in `fractions.Fraction`, or evaluates a closed form that an enumeration checks first.

Conventions follow the Lean files: `Y[i][j][a][b]` is the outcome of the ordered pair `(i, j)` when
`z_i = a` and `z_j = b`; zero codes "no interaction"; `nbrD(i, b)` counts the partners `j` with
`Y_ij(b, b) != 0` or `Y_ji(b, b) != 0`.
"""

import itertools
import math
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------------------------
# design, estimators and degrees


def assignments(p):
    """All assignments with their Bernoulli probabilities."""
    n = len(p)
    for z in itertools.product((0, 1), repeat=n):
        w = F(1)
        for i in range(n):
            w *= p[i] if z[i] else 1 - p[i]
        yield z, w


def pair_ht(p, Y, z):
    n = len(p)
    s = F(0)
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            t = F(z[i] * z[j]) / (p[i] * p[j]) - F((1 - z[i]) * (1 - z[j])) / (
                (1 - p[i]) * (1 - p[j])
            )
            s += t * Y[i][j][z[i]][z[j]]
    return s / n


def tau(Y):
    n = len(Y)
    return sum(Y[i][j][1][1] - Y[i][j][0][0] for i in range(n) for j in range(n) if i != j) / F(n)


def pair_r(p, Y, i, j, z):
    t = F(z[i] * z[j]) / (p[i] * p[j]) - F((1 - z[i]) * (1 - z[j])) / ((1 - p[i]) * (1 - p[j]))
    return t * Y[i][j][z[i]][z[j]] - (Y[i][j][1][1] - Y[i][j][0][0])


def moments(p, f):
    e = sum(w * f(z) for z, w in assignments(p))
    v = sum(w * (f(z) - e) ** 2 for z, w in assignments(p))
    return e, v


def nbr_d(Y, i, b):
    n = len(Y)
    return sum(1 for j in range(n) if j != i and (Y[i][j][b][b] != 0 or Y[j][i][b][b] != 0))


def avg_deg(Y, b):
    n = len(Y)
    return F(sum(nbr_d(Y, i, b) for i in range(n)), n)


def sq_deg(Y, b):
    n = len(Y)
    return F(sum(nbr_d(Y, i, b) ** 2 for i in range(n)), n)


def rate_sq(Y, P1, P0):
    n = len(Y)
    m = max(avg_deg(Y, 1) / P1**2, sq_deg(Y, 1) / P1, avg_deg(Y, 0) / P0**2, sq_deg(Y, 0) / P0)
    return m / n


def random_outcome(rng, n, K=3, density=0.5):
    Y = [[[[F(0)] * 2 for _ in range(2)] for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            for a in range(2):
                for b in range(2):
                    if rng.random() < density:
                        Y[i][j][a][b] = F(rng.randint(-K, K))
    return Y


def random_probs(rng, n):
    return [F(rng.randint(1, 9), 10) for _ in range(n)]


# ---------------------------------------------------------------------------------------------
# Theorem 2(ii) and Theorem 3: `lm_var_le`, `lm_var_le_rateSq`, `var_pairHTb_le_sqDeg`


@pytest.mark.parametrize("seed", range(30))
def test_var_le(seed):
    rng = random.Random(seed)
    n = rng.randint(2, 5)
    K = 3
    p = random_probs(rng, n)
    Y = random_outcome(rng, n, K, density=rng.choice([0.2, 0.5, 0.9]))
    e, v = moments(p, lambda z: pair_ht(p, Y, z))
    assert e == tau(Y)  # Theorem 2(i)
    P1 = min(p)
    P0 = min(1 - x for x in p)
    four = sq_deg(Y, 1) / P1 + sq_deg(Y, 0) / P0 + avg_deg(Y, 1) / P1**2 + avg_deg(Y, 0) / P0**2
    bound = F(8 * K**2, n) * four
    assert v <= bound
    assert bound <= 32 * K**2 * rate_sq(Y, P1, P0)
    # Theorem 3 with c = min(P1, P0)
    c = min(P1, P0)
    assert v <= F(32 * K**2) / c**2 * max(sq_deg(Y, 1), sq_deg(Y, 0)) / n


def test_rate_tail_complete_graph():
    """Chebyshev tail `Pr(|err| >= M r_n) <= 32K^2/M^2` (Pr_pairHTb_dev_ge_le_rateSq), checked exactly."""
    n, K = 4, 1
    p = [F(1, 3), F(1, 2), F(2, 3), F(1, 2)]
    Y = [[[[F(1) if i != j else F(0)] * 2 for _ in range(2)] for j in range(n)] for i in range(n)]
    t = tau(Y)
    r2 = rate_sq(Y, min(p), min(1 - x for x in p))
    for M in (1, 2, 4):
        # compare squares to stay rational: |err| >= M r  <=>  err^2 >= M^2 r^2
        pr = sum(w for z, w in assignments(p) if (pair_ht(p, Y, z) - t) ** 2 >= M**2 * r2)
        assert pr <= F(32 * K**2, M**2)


# ---------------------------------------------------------------------------------------------
# Theorem 4: the pair terms (`pairHTb_sub_tauP_eq`, `pairR_eq_zero`, `E_pairR`, `abs_pairR_le`)


@pytest.mark.parametrize("seed", range(15))
def test_pair_terms(seed):
    rng = random.Random(100 + seed)
    n = rng.randint(2, 5)
    p = [F(rng.randint(2, 8), 10) for _ in range(n)]
    Y = random_outcome(rng, n, 3, 0.5)
    c = min(min(p), min(1 - x for x in p))
    t = tau(Y)
    for z, _ in assignments(p):
        tot = sum(pair_r(p, Y, i, j, z) for i in range(n) for j in range(n) if i != j)
        assert pair_ht(p, Y, z) - t == tot / n
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                assert abs(pair_r(p, Y, i, j, z)) <= F(3) / c**2 + 2 * 3
                if Y[i][j][1][1] == 0 and Y[i][j][0][0] == 0:
                    assert pair_r(p, Y, i, j, z) == 0
    for i in range(n):
        for j in range(n):
            if i != j:
                assert moments(p, lambda z: pair_r(p, Y, i, j, z))[0] == 0


def test_edge_and_touch_counts():
    """`card_touch_le` and `card_edge_le` on random outcomes."""
    rng = random.Random(7)
    for _ in range(20):
        n = rng.randint(2, 7)
        Y = random_outcome(rng, n, 2, rng.choice([0.1, 0.3, 0.7]))
        edges = [
            (i, j)
            for i in range(n)
            for j in range(n)
            if i != j and (Y[i][j][1][1] != 0 or Y[i][j][0][0] != 0)
        ]

        def nbr_all(u):
            return {
                v
                for v in range(n)
                if v != u
                and (Y[u][v][1][1] or Y[v][u][1][1] or Y[u][v][0][0] or Y[v][u][0][0])
            }

        D = max(len(nbr_all(u)) for u in range(n))
        assert len(edges) <= n * D
        for u in range(n):
            touch = [e for e in edges if u in e]
            assert len(touch) <= 2 * len(nbr_all(u))
            assert len(nbr_all(u)) <= nbr_d(Y, u, 1) + nbr_d(Y, u, 0)
        for e in edges:
            nb = [f for f in edges if set(e) & set(f)]
            assert len(nb) <= 4 * D


@pytest.mark.parametrize("seed", range(25))
def test_card_nbhd_le(seed):
    """`card_nbhd_le`: in the pair dependency graph (edges adjacent when they share an endpoint,
    each edge adjacent to itself), every closed neighbourhood has at most `4D` edges, where `D` is
    the largest number of partners of a unit in either regime."""
    rng = random.Random(500 + seed)
    n = rng.randint(2, 9)
    Y = random_outcome(rng, n, 1, rng.choice([0.05, 0.2, 0.5, 1.0]))
    edges = [
        (i, j)
        for i in range(n)
        for j in range(n)
        if i != j and (Y[i][j][1][1] != 0 or Y[i][j][0][0] != 0)
    ]
    D = max(
        sum(
            1
            for v in range(n)
            if v != u and (Y[u][v][1][1] or Y[v][u][1][1] or Y[u][v][0][0] or Y[v][u][0][0])
        )
        for u in range(n)
    )
    for e in edges:
        assert len([f for f in edges if set(e) & set(f)]) <= 4 * D


@pytest.mark.parametrize("seed", range(20))
def test_lm_theorem3_var(seed):
    """`var_pairHTb_le_sqDeg`: with `c <= p_i <= 1 - c`,
    `Var(pairHTb) <= (32 K^2/c^2) max_b d_2(b)/n`, for `c` below the extreme probabilities."""
    rng = random.Random(700 + seed)
    n = rng.randint(2, 5)
    K = rng.randint(1, 3)
    p = [F(rng.randint(2, 8), 10) for _ in range(n)]
    Y = random_outcome(rng, n, K, rng.choice([0.3, 0.7]))
    _, v = moments(p, lambda z: pair_ht(p, Y, z))
    cmax = min(min(p), min(1 - x for x in p))
    for c in (cmax, cmax / 2, F(1, 10)):
        assert v <= F(32 * K**2) / c**2 * max(sq_deg(Y, 1), sq_deg(Y, 0)) / n


def test_clt_witness_variance():
    """The complete graph with all outcomes 1 at p = 1/2: `Var >= 16 (n - 1)^2 / n`."""
    for n in (2, 3, 4, 5):
        p = [F(1, 2)] * n
        Y = [[[[F(1) if i != j else F(0)] * 2 for _ in range(2)] for j in range(n)] for i in range(n)]
        _, v = moments(p, lambda z: pair_ht(p, Y, z))
        assert v >= F(16 * (n - 1) ** 2, n)
        # in fact equal: the pair-product part vanishes because S(1) = S(0)
        assert v == F(16 * (n - 1) ** 2, n)


# ---------------------------------------------------------------------------------------------
# Theorem 6 as printed fails: complete graph, p = 1/2, Y_ij(1,1) = Y_ij(0,0) = 1, Delta = n - 1


def var_hat_adj(p, delta, Y, z):
    """`varHatAdj` of `Core/Dyadic/DyadicVariance.lean` (eq. (8) of v2)."""
    n = len(p)

    def S(i, j):
        return Y[i][j][z[i]][z[j]] + Y[j][i][z[j]][z[i]]

    tot = F(0)
    for i in range(n):
        for j in range(n):
            if j == i:
                continue
            bt = z[i] * z[j]
            bc = (1 - z[i]) * (1 - z[j])
            qi, qj = 1 - p[i], 1 - p[j]
            tot += F(1, 2) * (F(bt) / (p[i] * p[j]) ** 2 + F(bc) / (qi * qj) ** 2) * S(i, j) ** 2
            tot += delta * (F(bt) / (p[i] * p[j]) + F(bc) / (qi * qj)) * S(i, j) ** 2
            for k in range(n):
                if k in (i, j):
                    continue
                qk = 1 - p[k]
                tt = z[i] * z[j] * z[k]
                tc = (1 - z[i]) * (1 - z[j]) * (1 - z[k])
                tot += (
                    qi * tt / (p[i] * p[j] * (p[i] * p[k])) + p[i] * tc / (qi * qj * (qi * qk))
                ) * (S(i, j) * S(i, k))
    return tot / n**2


def complete_adj_closed(n, t):
    """`varHatAdj` on the complete graph at p = 1/2, outcomes 1, Delta = n - 1, with t treated."""
    s = n - t
    f = t * (t - 1) + s * (s - 1)
    g = t * (t - 1) * (t - 2) + s * (s - 1) * (s - 2)
    return F(4, n**2) * (8 * f + 4 * (n - 1) * f + 8 * g)


def test_theorem6_closed_form_matches():
    for n in (3, 4, 5, 6):
        p = [F(1, 2)] * n
        Y = [[[[F(1) if i != j else F(0)] * 2 for _ in range(2)] for j in range(n)] for i in range(n)]
        for z, _ in assignments(p):
            assert var_hat_adj(p, n - 1, Y, z) == complete_adj_closed(n, sum(z))
        _, v = moments(p, lambda z: pair_ht(p, Y, z))
        assert v == F(16 * (n - 1) ** 2, n)


def test_theorem6_threshold():
    """`varHatAdj >= Var` iff `(16n - 20) u^2 >= 3n^2 - 4n` with `u = t - n/2`, which gives the
    limit `Pr(|Z| >= sqrt(3)/2)`."""
    for n in range(3, 60):
        sig2 = F(16 * (n - 1) ** 2, n)
        for t in range(n + 1):
            u = F(t) - F(n, 2)
            assert complete_adj_closed(n, t) - sig2 == F(8, n**2) * (
                (16 * n - 20) * u**2 - 3 * n**2 + 4 * n
            )


def prob_conservative(n):
    """`Pr(varHatAdj >= Var)` on the complete graph, exactly (binomial weights)."""
    sig2 = F(16 * (n - 1) ** 2, n)
    num = sum(math.comb(n, t) for t in range(n + 1) if complete_adj_closed(n, t) >= sig2)
    return F(num, 2**n)


def test_theorem6_counterexample():
    """Theorem 6 says `Pr(varHatAdj >= Var) -> 1`; here every hypothesis holds (Delta = d_inf,
    Assumption 5 is `1/sqrt(n) -> 0`) and the probability converges to
    `2(1 - Phi(sqrt(3)/2)) = 0.38648`, with a lattice error of order `1/sqrt(n)`."""
    limit = 2 * (1 - 0.5 * (1 + math.erf(math.sqrt(3) / 2 / math.sqrt(2))))
    assert abs(limit - 0.386476) < 1e-6
    for n in (100, 300, 1000, 3000, 6000):
        pr = float(prob_conservative(n))
        assert abs(pr - limit) <= 0.3 / math.sqrt(n), (n, pr)
    assert abs(float(prob_conservative(6000)) - limit) < 0.005
    # the expected excess is 8(n - 1)/n < 8 while Var grows like 16 n
    for n in (4, 10, 50):
        e = sum(F(math.comb(n, t), 2**n) * complete_adj_closed(n, t) for t in range(n + 1))
        assert e - F(16 * (n - 1) ** 2, n) == F(8 * (n - 1), n)


# ---------------------------------------------------------------------------------------------
# Theorem 5 as printed: the normalization `max_b n/d_2(b)` uses the smaller degree


def theorem5_normalized_variance(n, m):
    """Perfect matching on n units (n even), p = 1/2, Y_ij(1,1) = 1 on every matched pair (both
    directions) and Y_ij(0,0) = 1 on m of the pairs. With degree one there are no triads, so
    `varHat` is n^-2 times a sum of independent pair terms; return the variance of
    `(max_b n/d_2(b)) * varHat`, from the exact per-pair variance."""
    p = F(1, 2)
    # one matched pair {i, j}: both ordered pairs contribute (1/2)(Z_ij/p_ij^2 S^2 + ...), with
    # S = Y_ij + Y_ji = 2 on an observed cell

    def pair_var(with_control):
        vals = []
        for zi in (0, 1):
            for zj in (0, 1):
                bt, bc = zi * zj, (1 - zi) * (1 - zj)
                s1, s0 = F(2), F(2) if with_control else F(0)
                term = 2 * F(1, 2) * (bt / (p * p) ** 2 * s1**2 + bc / ((1 - p) ** 2) ** 2 * s0**2)
                vals.append(term)
        mean = sum(vals) / 4
        return sum((x - mean) ** 2 for x in vals) / 4

    var = (m * pair_var(True) + (n // 2 - m) * pair_var(False)) / F(n) ** 4
    d2_1 = F(1)  # every unit has one partner when everyone is treated
    d2_0 = F(2 * m, n)  # 2m units have one partner when everyone is in control
    scale = max(n / d2_1, n / d2_0)
    return scale**2 * var, (n / max(d2_1, d2_0)) ** 2 * var


def test_theorem5_matching_pair_variance_by_enumeration():
    """The per-pair variance used above, checked against enumeration of `varHat` on n = 4."""
    n, m = 4, 1
    p = [F(1, 2)] * n
    Y = [[[[F(0)] * 2 for _ in range(2)] for _ in range(n)] for _ in range(n)]
    for i, j in ((0, 1), (2, 3)):
        Y[i][j][1][1] = Y[j][i][1][1] = F(1)
    Y[0][1][0][0] = Y[1][0][0][0] = F(1)
    _, v = moments(p, lambda z: var_hat(p, Y, z))
    printed, _ = theorem5_normalized_variance(n, m)
    d2_0 = F(2 * m, n)
    assert printed == (n / d2_0) ** 2 * v


def var_hat(p, Y, z):
    """`varHat` of `Core/Dyadic/DyadicVariance.lean` (eq. (7) of v2)."""
    n = len(p)

    def S(i, j):
        return Y[i][j][z[i]][z[j]] + Y[j][i][z[j]][z[i]]

    tot = F(0)
    for i in range(n):
        for j in range(n):
            if j == i:
                continue
            bt = z[i] * z[j]
            bc = (1 - z[i]) * (1 - z[j])
            qi, qj = 1 - p[i], 1 - p[j]
            tot += F(1, 2) * (F(bt) / (p[i] * p[j]) ** 2 + F(bc) / (qi * qj) ** 2) * S(i, j) ** 2
            for k in range(n):
                if k in (i, j):
                    continue
                qk = 1 - p[k]
                tt = z[i] * z[j] * z[k]
                tc = (1 - z[i]) * (1 - z[j]) * (1 - z[k])
                tot += (tt / (p[i] * p[j] * (p[i] * p[k])) + tc / (qi * qj * (qi * qk))) * (
                    S(i, j) * S(i, k)
                )
    return tot / n**2


def test_theorem5_normalization_counterexample():
    """With m = n^(1/4) control pairs, Assumption 5 holds (its value is 1/sqrt(2m) -> 0), the
    variance under the printed normalization diverges and under `n/max_b d_2(b)` it vanishes."""
    prev = 0
    for n in (2**8, 2**12, 2**16, 2**20):
        m = round(n**0.25)
        printed, corrected = theorem5_normalized_variance(n, m)
        assert printed > prev
        prev = printed
        assert corrected <= F(400, n)
    assert prev > 1000


# ---------------------------------------------------------------------------------------------
# Theorem 5 at the printed scale: the scaled error itself does not go to 0 in probability


def matching_tail(n, m, M):
    """`Pr(|max_b (n/d_2(b)) (varHat - Var - bias)| <= M)` on the matching of Theorem 5, exactly.

    `varHat - Var - bias = varHat - E varHat` (`bias_varHat`). On the matching
    `varHat = 64 W/n^2`, where `W` counts the matched pairs with both units treated plus the
    control pairs with both units in control, so `W = Bin(n/2 - m, 1/4) + Bin(m, 1/2)` with
    independent parts (checked against enumeration below). The printed scale is `n^2/(2m)`, so
    the event is `|W - E W| <= M m/32`."""
    N = n // 2 - m
    mean = F(N, 4) + F(m, 2)
    r = F(M * m, 32)
    lo, hi = math.ceil(mean - r), math.floor(mean + r)
    cm = [math.comb(m, j) for j in range(m + 1)]
    tot = 0
    for w in range(lo, hi + 1):
        for j in range(m + 1):
            a = w - j
            if 0 <= a <= N:
                tot += math.comb(N, a) * 3 ** (N - a) * cm[j]
    return F(tot, 4**N * 2**m)


def matching_outcome(n, m):
    Y = [[[[F(0)] * 2 for _ in range(2)] for _ in range(n)] for _ in range(n)]
    for k in range(n // 2):
        i, j = 2 * k, 2 * k + 1
        Y[i][j][1][1] = Y[j][i][1][1] = F(1)
        if k < m:
            Y[i][j][0][0] = Y[j][i][0][0] = F(1)
    return Y


@pytest.mark.parametrize(("n", "m"), [(4, 1), (6, 1), (8, 2), (8, 1)])
def test_matching_representation(n, m):
    """`varHat = 64 W/n^2` on the matching, by enumeration of the design."""
    p = [F(1, 2)] * n
    Y = matching_outcome(n, m)
    for z, _ in assignments(p):
        w = sum(
            1
            for k in range(n // 2)
            if (z[2 * k] and z[2 * k + 1]) or (k < m and not z[2 * k] and not z[2 * k + 1])
        )
        assert var_hat(p, Y, z) == F(64 * w, n**2)


def test_theorem5_not_op1():
    """The printed claim fails directly: with `m = n^(1/4)`, `Pr(|scaled error| <= 8)` falls by
    about half each time `n` grows 16-fold (it is of order `m/sqrt(n)`), so the scaled error is
    not `o_p(1)`. Checked exactly for `n = 2^8, 2^12, 2^16`."""
    probs = [matching_tail(2**e, 2 ** (e // 4), 8) for e in (8, 12, 16)]
    for a, b in zip(probs, probs[1:]):
        assert b < F(6, 10) * a
    assert probs[-1] < F(5, 100)
    # the tail at the threshold 1 is smaller still
    assert matching_tail(2**16, 16, 1) <= probs[-1]


# ---------------------------------------------------------------------------------------------
# The corrected scale `n/max_b d_2(b)`: closed forms on the complete graph and the matching


def complete_hat_closed(n, t):
    """`varHat` on the complete graph at p = 1/2 with outcomes 1 and t treated."""
    s = n - t
    f = t * (t - 1) + s * (s - 1)
    g = t * (t - 1) * (t - 2) + s * (s - 1) * (s - 2)
    return F(32 * f + 64 * g, n**2)


def test_complete_hat_closed_form():
    for n in (3, 4, 5, 6):
        p = [F(1, 2)] * n
        Y = [[[[F(1) if i != j else F(0)] * 2 for _ in range(2)] for j in range(n)] for i in range(n)]
        for z, _ in assignments(p):
            assert var_hat(p, Y, z) == complete_hat_closed(n, sum(z))


def binom_var(n, f):
    w = [F(math.comb(n, t), 2**n) for t in range(n + 1)]
    vals = [f(n, t) for t in range(n + 1)]
    e = sum(a * v for a, v in zip(w, vals))
    return sum(a * (v - e) ** 2 for a, v in zip(w, vals))


def test_corrected_scale_complete_graph():
    """On the complete graph `d_2 = (n - 1)^2`, so the corrected scale is `n/(n - 1)^2`. Both
    `Var(varHat)` and `Var(varHatAdj(n - 1))` stay bounded, so the scaled variance goes to 0 like
    `1/n^2`. The bound `Var(varHat) <= C max d_2 d_inf^2 / n^3` (`var_varHat_le`) is of order `n`
    here, so it holds with room."""
    prev = None
    for n in (10, 40, 160, 640):
        s2 = F(n, (n - 1) ** 2) ** 2
        for f in (complete_hat_closed, complete_adj_closed):
            v = binom_var(n, f)
            assert v <= 2**14  # bounded in n
            assert s2 * v <= F(2**14 * 4, n**2)
        cur = s2 * binom_var(n, complete_adj_closed)
        if prev is not None:
            assert cur < prev
        prev = cur


def test_corrected_scale_matching():
    """The matching of the Lean witness (`WitnessMatching.lean`): `varHat` and `varHatAdj(1)` are
    `C/N^2` times a sum of `N/2` independent indicators of probability 1/2, so
    `N^2 Var = C^2/(8N)` exactly."""
    for n in (4, 6, 8):
        p = [F(1, 2)] * n
        Y = matching_outcome(n, n // 2)
        for est, C in ((lambda z: var_hat(p, Y, z), 64), (lambda z: var_hat_adj(p, 1, Y, z), 96)):
            _, v = moments(p, est)
            assert n**2 * v == F(C**2, 8 * n)


# ---------------------------------------------------------------------------------------------
# The degree bound on the variance of the variance estimators (`LiMiaoVarianceBound.lean`)


def max_deg(Y, b):
    return max(nbr_d(Y, i, b) for i in range(len(Y)))


def coordinate_bound(p, Y, delta, K):
    """The change of `n^2 varHatAdj` when unit `u` flips is at most
    `sum_b (8K^2/c^4)(2 d_inf(b) + delta) |N_u(b)|` (`arm_change_le`)."""
    c = min(min(p), min(1 - x for x in p))
    return [
        sum(8 * F(K) ** 2 / c**4 * (2 * max_deg(Y, b) + delta) * nbr_d(Y, u, b) for b in (0, 1))
        for u in range(len(p))
    ]


@pytest.mark.parametrize("seed", range(16))
def test_variance_bound(seed):
    """`var_varHat_le` and `var_varHatAdj_le`, with the one-unit changes behind them."""
    rng = random.Random(900 + seed)
    n = rng.randint(2, 5)
    K = rng.randint(1, 3)
    p = [F(rng.randint(2, 8), 10) for _ in range(n)]
    c = min(min(p), min(1 - x for x in p))
    Y = random_outcome(rng, n, K, rng.choice([0.2, 0.5, 0.9]))
    top = max(max_deg(Y, 0), max_deg(Y, 1))
    ests = [(0, lambda z: var_hat(p, Y, z)), (top, lambda z: var_hat_adj(p, top, Y, z))]
    for delta, est in ests:
        table = {z: est(z) for z, _ in assignments(p)}
        change = coordinate_bound(p, Y, delta, K)
        for z in table:
            for u in range(n):
                flipped = z[:u] + (1 - z[u],) + z[u + 1 :]
                assert n**2 * abs(table[z] - table[flipped]) <= change[u]
        _, v = moments(p, lambda z: table[z])
        assert v <= sum(x**2 for x in change) / F(n) ** 4
        assert v <= F(128 * K**4) / (c**8 * n**3) * sum(
            (2 * max_deg(Y, b) + delta) ** 2 * sq_deg(Y, b) for b in (0, 1)
        )


@pytest.mark.parametrize("seed", range(6))
def test_adjusted_estimator_is_monotone_in_delta(seed):
    """`varHatAdj_mono`: nondecreasing in `Delta` on every assignment, so Theorem 6 needs no upper
    bound on `Delta`."""
    rng = random.Random(1000 + seed)
    n = rng.randint(2, 4)
    p = random_probs(rng, n)
    Y = random_outcome(rng, n, 2, 0.6)
    for z, _ in assignments(p):
        vals = [var_hat_adj(p, d, Y, z) for d in (-1, 0, F(1, 2), 3)]
        assert vals == sorted(vals)


# ---------------------------------------------------------------------------------------------
# Section 4: nonnegative effects do not make `varHat` asymptotically conservative


def test_section4_identities():
    """On the complete graph with outcomes 1 and `T^2 = (2t - n)^2/n`:
    `varHat - Var = 16(3n - 5)(T^2 - 1)/n` and
    `varHatAdj(n - 1) - Var = 8((4n - 5) T^2 - (3n - 4))/n`."""
    for n in range(3, 60):
        sig2 = F(16 * (n - 1) ** 2, n)
        for t in range(n + 1):
            t2 = F((2 * t - n) ** 2, n)
            assert complete_hat_closed(n, t) - sig2 == F(16 * (3 * n - 5), n) * (t2 - 1)
            assert complete_adj_closed(n, t) - sig2 == F(8, n) * ((4 * n - 5) * t2 - (3 * n - 4))


def test_section4_counterexample():
    """Every pair effect is 0, so the paper's sentence applies, but `Pr(varHat >= Var)` tends to
    `2(1 - Phi(1)) = 0.3173`, not 1. In expectation `varHat` is exactly unbiased here."""
    limit = 1 - math.erf(1 / math.sqrt(2))
    assert abs(limit - 0.317311) < 1e-6
    for n in (100, 300, 1000, 3000, 6000):
        sig2 = F(16 * (n - 1) ** 2, n)
        num = sum(math.comb(n, t) for t in range(n + 1) if complete_hat_closed(n, t) >= sig2)
        pr = float(F(num, 2**n))
        assert abs(pr - limit) <= 1 / math.sqrt(n), (n, pr)
    for n in (4, 10, 50):
        e = sum(F(math.comb(n, t), 2**n) * complete_hat_closed(n, t) for t in range(n + 1))
        assert e == F(16 * (n - 1) ** 2, n)


@pytest.mark.parametrize("seed", range(6))
def test_section4_nonnegative_effects_in_expectation(seed):
    """`varHat_conservative_of_nonneg`: nonnegative effects give `E varHat >= Var`."""
    rng = random.Random(1100 + seed)
    n = rng.randint(2, 4)
    p = random_probs(rng, n)
    Y = random_outcome(rng, n, 2, 0.6)
    for i in range(n):
        for j in range(n):
            Y[i][j][1][1] = max(Y[i][j][1][1], Y[i][j][0][0])
    _, v = moments(p, lambda z: pair_ht(p, Y, z))
    assert moments(p, lambda z: var_hat(p, Y, z))[0] >= v


# ---------------------------------------------------------------------------------------------
# Theorem 5, the Lean counterexample: control outcomes -1 on m pairs


@pytest.mark.parametrize(("pairs", "m"), [(1, 1), (2, 1), (3, 1), (4, 2), (4, 1)])
def test_sparse_matching(pairs, m):
    """`varHat = (8/n) tauhat` (`varHat_sparseY`), `Var(tauhat) >= 6/n` (`var_sparseY_ge`), and the
    degrees `d_2(1) = 1`, `d_2(0) = m/pairs`."""
    n = 2 * pairs
    p = [F(1, 2)] * n
    Y = matching_outcome(n, m)
    for k in range(m):
        i, j = 2 * k, 2 * k + 1
        Y[i][j][0][0] = Y[j][i][0][0] = F(-1)
    for z, _ in assignments(p):
        assert var_hat(p, Y, z) == F(8, n) * pair_ht(p, Y, z)
    _, v = moments(p, lambda z: pair_ht(p, Y, z))
    assert v == F(6 * (n - 2 * m) + 8 * 2 * m, n**2)
    assert v >= F(6, n)
    assert sq_deg(Y, 1) == 1 and sq_deg(Y, 0) == F(m, pairs)
    assert max_deg(Y, 1) == max_deg(Y, 0) == 1


# ---------------------------------------------------------------------------------------------
# The plug-in degree: a mean above the maximum degree is not a probability statement


def test_plug_in_degree_can_miss_the_maximum():
    """A ring with outcomes in both arms, plus a hub with `L` control-only partners. Whenever the
    hub is treated the plug-in degree is at most `2/p^2`, below `d_inf(0) >= L`, although its mean
    is at least `L`."""
    n, L = 11, 9
    p = [F(1, 2)] * n
    Y = [[[[F(0)] * 2 for _ in range(2)] for _ in range(n)] for _ in range(n)]
    for i in range(n):
        j = (i + 1) % n
        Y[i][j][1][1] = Y[i][j][0][0] = F(1)
    for j in range(1, L + 1):
        Y[0][j][0][0] = F(1)
    assert max_deg(Y, 0) == L + 1

    def d_hat(z):
        return max(
            sum(
                4
                for j in range(n)
                if j != i
                and z[i] == z[j]
                and (Y[i][j][z[i]][z[j]] != 0 or Y[j][i][z[j]][z[i]] != 0)
            )
            for i in range(n)
        )

    mean = F(0)
    for z, w in assignments(p):
        d = d_hat(z)
        mean += w * d
        if z[0]:
            assert d <= 8 < L
    assert mean >= max_deg(Y, 0)
