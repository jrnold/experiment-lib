"""Exact mirror of the findings on Jia, Kallus and Yu (arXiv:2312.15574v6).

All values are `Fraction`s. Rounds are 0-indexed, `blk(t) = t // l`, and the exposure window is
`[max(t - r, 0), t]`. The state is the copy chain: a unit keeps its state with probability `rho`
and otherwise copies its own treatment, so rapid mixing holds with `exp(-1/t_mix) = rho`. The
outcome is `Y_it = S_it W_it`, plus noise where a test says so.
"""

from fractions import Fraction as F
from itertools import product
from math import log

import pytest

HALF = F(1, 2)


def window(t, r):
    return range(max(t - r, 0), t + 1)


def blocks(t, l, r):
    return {s // l for s in window(t, r)}


def p_min(T, l, r, degree=1):
    return min(HALF ** (degree * len(blocks(t, l, r))) for t in range(T))


def geometric_radius_ok(rho, r):
    """`r >= t_mix`, that is `rho^r <= 1/e`; no instance here is near equality."""
    return r >= -1 / log(rho)


def state_probs(w, rho, start):
    out, q = [], start
    for x in w:
        q = rho * q + (1 - rho) * x
        out.append(q)
    return out


def moments(N, T, l, r, rho, start, one_cluster, shared=False, noise=F(0)):
    """Mean, variance and MSE of the truncated HT estimator, by enumeration of the assignments.

    `one_cluster`: every unit is in one cluster and is a neighbour of every other; otherwise
    clusters are singletons without interference. `shared`: all units start in one common state.
    `noise`: the variance of uncorrelated mean-zero noise.
    """
    n_blocks = -(-T // l)
    K = 1 if one_cluster else N
    prob = [HALF ** len(blocks(t, l, r)) for t in range(T)]

    def conditional(A, init):
        total = var = F(0)
        for i in range(N):
            a = A[0 if one_cluster else i]
            w = [a[t // l] for t in range(T)]
            p = state_probs(w, rho, init)
            g = []
            for t in range(T):
                seen = {w[s] for s in window(t, r)}
                g.append((1 if seen == {1} else -1 if seen == {0} else 0) / prob[t])
            gw = [g[t] * w[t] for t in range(T)]
            total += sum(gw[t] * p[t] for t in range(T))
            for t in range(T):
                var += gw[t] ** 2 * p[t] * (1 - p[t]) + g[t] ** 2 * noise
                for u in range(t + 1, T):
                    var += 2 * gw[t] * gw[u] * p[t] * (1 - p[t]) * rho ** (u - t)
        return total, var

    mean = second = inner = F(0)
    for bits in product((0, 1), repeat=K * n_blocks):
        A = [bits[k * n_blocks : (k + 1) * n_blocks] for k in range(K)]
        if shared:
            (a0, v0), (a1, v1) = conditional(A, F(0)), conditional(A, F(1))
            m = start * a1 + (1 - start) * a0
            v = start * v1 + (1 - start) * v0 + start * (1 - start) * (a1 - a0) ** 2
        else:
            m, v = conditional(A, start)
        weight = HALF ** (K * n_blocks)
        mean += weight * m
        second += weight * m * m
        inner += weight * v
    var = (inner + second - mean**2) / F(N * T) ** 2
    mean /= N * T
    gate = sum(state_probs([1] * T, rho, start), F(0)) / T
    return mean - gate, var, var + (mean - gate) ** 2


def printed_var_bound(N, T, l, r, one_cluster, sigma2=F(0)):
    pairs = N * N if one_cluster else N
    return 8 * (1 + sigma2) * F(r + l, T) * F(pairs, N * N) / p_min(T, l, r)


def cov_pair(T, l, r, rho, t, u, start=F(0)):
    """Covariance of the HT terms of one unit at rounds `t < u`, and its conditional-mean part."""
    n_blocks = -(-T // l)
    e_t = e_u = e_tu = e_means = F(0)
    for A in product((0, 1), repeat=n_blocks):
        w = [A[s // l] for s in range(T)]
        p = state_probs(w, rho, start)

        def g(s, w=w):
            seen = {w[x] for x in window(s, r)}
            return (1 if seen == {1} else -1 if seen == {0} else 0) / HALF ** len(
                blocks(s, l, r)
            )

        weight = HALF**n_blocks
        a, b = g(t) * w[t], g(u) * w[u]
        e_t += weight * a * p[t]
        e_u += weight * b * p[u]
        e_tu += weight * a * b * p[t] * (p[u] + (1 - p[t]) * rho ** (u - t))
        e_means += weight * a * b * p[t] * p[u]
    return e_tu - e_t * e_u, e_means - e_t * e_u


# Theorem 1, Propositions 2 and 3


def instances():
    for N, T, l, r in product((1, 2), range(1, 7), (1, 2, 3), (1, 2, 3, 4)):
        if N == 2 and T > 4:
            continue
        for rho in (F(1, 10), F(1, 4), F(1, 2), F(3, 4)):
            if geometric_radius_ok(rho, r):
                yield N, T, l, r, rho


@pytest.mark.parametrize("one_cluster", [False, True])
@pytest.mark.parametrize("start", [F(0), HALF, F(1)])
def test_printed_bounds_hold_with_independent_starts(one_cluster, start):
    count = 0
    for N, T, l, r, rho in instances():
        for noise in (F(0), F(1)):
            bias, var, mse = moments(N, T, l, r, rho, start, one_cluster, noise=noise)
            bound = printed_var_bound(N, T, l, r, one_cluster, noise)
            assert abs(bias) <= 2 * rho**r
            assert var <= bound
            assert mse <= 4 * rho ** (2 * r) + bound
            count += 1
    assert count > 100


def test_absorption_step():
    """The step that turns the near and far terms into the printed constant (`Printed.lean`)."""
    for r, l in product(range(1, 40), range(1, 20)):
        # rho^r <= 1/e < 3/8 and rho/(1 - rho) <= t_mix <= r, so 24 rho^(r+1)/(1-rho) <= 9 r.
        assert 9 * r <= 4 * (8 * (r + l) - 4 * (r + l) - 2)
    for r, rho in product(
        range(1, 30), (F(1, 10), F(1, 4), F(1, 2), F(3, 4), F(9, 10))
    ):
        if geometric_radius_ok(rho, r):
            assert 24 * rho ** (r + 1) / (1 - rho) <= 9 * r


def test_p_min_at_most_quarter_beyond_one_block():
    for l, r in product(range(1, 7), range(1, 10)):
        for T in range(l + 1, 25):
            assert p_min(T, l, r) <= F(1, 4)


def test_near_round_count():
    """Up to `2(r + l) + 1` rounds lie within `r + l` of a round; the paper counts `r + l`."""
    for c in range(1, 8):
        T = 4 * c + 1
        counts = [sum(abs(t - u) <= c for u in range(T)) for t in range(T)]
        assert max(counts) == 2 * c + 1


def test_shared_start_shows_independence_is_needed():
    for N, r in product((2, 3, 4), (2, 5)):
        bias, var, mse = moments(N, 1, 1, r, HALF, HALF, False, shared=True)
        assert bias == 0
        assert var == mse == F(1, 16) + F(14, 16) / N
    # Var of a sum of N exchangeable terms: the cross-unit covariance is 1/16.
    v = {N: moments(N, 1, 1, 2, HALF, HALF, False, shared=True)[1] for N in (1, 2)}
    assert (4 * v[2] - 2 * v[1]) / 2 == F(1, 16)
    v = {N: moments(N, 1, 1, 2, HALF, HALF, False)[1] for N in (1, 2)}
    assert (4 * v[2] - 2 * v[1]) / 2 == 0


def test_shared_start_thresholds():
    def first(bound):
        return next(N for N in range(1, 10**6) if F(1, 16) + F(14, 16) / N > bound(N))

    assert first(lambda N: F(48, N)) == 755
    expected = {4: 1689, 5: 1624, 6: 1807, 10: 2803}
    for r, n in expected.items():
        assert first(lambda N, r=r: 4 * HALF ** (2 * r) + F(16 * (r + 1), N)) == n
    # r = 4 with the formula 2^-(1 + r) in place of the true minimum 1/2.
    assert first(lambda N: 4 * HALF**8 + F(8 * 5 * 32, N)) == 27289
    # At r = 2 and 3 the squared-bias term alone covers the limit 1/16.
    assert 4 * HALF**4 > F(1, 16) and 4 * HALF**6 == F(1, 16)


# Equation (p_min)


def test_p_min_formula():
    for l, r in product(range(1, 7), range(13)):
        exponent = 1 + -(-r // l)
        for T in range(1, 30):
            assert p_min(T, l, r) >= HALF**exponent
            if T >= r + l:
                assert p_min(T, l, r) == HALF**exponent
    assert p_min(1, 1, 1) == HALF
    # It can also fail when the window fits in the horizon: r + 1 <= T < r + l.
    assert p_min(2, 2, 1) == HALF


# Lemmas 4, 6 and 7


def test_lemma_6_shared_block():
    """One state, `Y_t = W_t`, two rounds in one block."""
    e = [HALF * sum(w**k for w in (0, 1)) for k in (1, 2)]
    assert e[1] - e[0] ** 2 == F(1, 4) > F(1, 8)


def test_lemma_6_diagonal():
    """One state, noise +-2: the variance given `W` is 4 and the bound at `t = t'` is `rho^0 = 1`."""
    for w in (0, 1):
        y = [w + e for e in (-2, 2)]
        mean = F(sum(y), 2)
        assert F(sum(v * v for v in y), 2) - mean**2 == 4


def test_lemma_7():
    cov, means = cov_pair(9, 7, 0, HALF, 0, 8)
    assert (cov, means) == (F(129, 2048), F(127, 2048))
    assert 8 * HALF**8 == F(64, 2048)
    # The same with r = 2 >= t_mix.
    cov, _ = cov_pair(14, 10, 2, HALF, 0, 13)
    assert cov == F(1025, 65536) > 8 * HALF**13 == F(64, 65536)


def test_lemma_7_repaired_and_lemma_4_halved():
    for l, r, rho in product((1, 2, 3, 5), (0, 1, 2), (F(1, 4), HALF, F(3, 4))):
        T = 2 * l + r + 3
        for t in range(T):
            for u in range(t + 1, T):
                cov, _ = cov_pair(T, l, r, rho, t, u, HALF)
                if u >= t + l + r:
                    assert abs(cov) <= 4 * rho ** (u - t) + 8 * rho ** (u - t - l)
                pp = HALF ** (len(blocks(t, l, r)) + len(blocks(u, l, r)))
                assert cov**2 * pp <= 4


# Proposition 1


def test_initial_law_moves_gate_without_factor_one_over_n():
    for rho, T in product((F(1, 4), HALF, F(3, 4)), range(1, 9)):
        effect = {}
        for s in (0, 1):
            treated = sum(state_probs([1] * T, rho, F(s)), F(0)) / T
            effect[s] = treated  # the control outcome is S * 0 = 0
        gap = effect[1] - effect[0]
        assert gap == rho * (1 - rho**T) / ((1 - rho) * T)
        if T == 1:
            assert gap == rho
        # part 1, round by round (paper's round t + 1)
        p0, p1 = (state_probs([1] * T, rho, F(s)) for s in (0, 1))
        assert all(p1[t] - p0[t] == rho ** (t + 1) for t in range(T))


def test_squared_initial_effect_can_exceed_the_mse_rate():
    """The squared effect is of order `(t_mix/T)^2`, larger than `t_mix/(N T)` for `N > T/t_mix`."""
    T, N = 10, 1000
    gap = (1 - HALF**T) / T
    assert gap**2 > F(3, 2) / (N * T)  # t_mix = 1/ln 2 < 3/2
    assert 1 / log(2) < 1.5


# Corollary 4 and the simulation


def test_dependent_pair_count():
    def dependent(nbhd, cluster):
        met = [{cluster[j] for j in nb} for nb in nbhd]
        return met, [sum(bool(a & b) for b in met) for a in met]

    # No interference: the printed count D * d * N_c is 0, but a unit depends on itself.
    _, counts = dependent([{i} for i in range(4)], list(range(4)))
    assert counts == [1] * 4
    for n, size in product((6, 9, 12), (1, 2, 3)):
        cluster = [i // size for i in range(n)]
        path = [{j for j in (i - 1, i, i + 1) if 0 <= j < n} for i in range(n)]
        cycle = [{(i - 1) % n, i, (i + 1) % n} for i in range(n)]
        for nbhd in (path, cycle):
            met, counts = dependent(nbhd, cluster)
            assert all(c <= len(m) * size * 3 for m, c in zip(met, counts, strict=True))


def test_printed_competition_term_is_constant():
    xs = [F(k, 20) for k in range(21)]
    assert {min(F(1, 4), max(F(3, 4), x)) for x in xs} == {F(1, 4)}
    assert len({max(F(1, 4), min(F(3, 4), x)) for x in xs}) > 1


# The Lean witnesses


def test_witness():
    """`W.M`: two units in one cluster, T = 4, l = 2, rho = 1/2, start 0, noise +-1/2."""
    p = state_probs([1] * 4, HALF, F(0))
    assert p[0] * (1 - p[0]) * HALF == F(1, 8)
    assert sum(p) / 4 >= HALF
    for r in range(5):
        bias, var, mse = moments(2, 4, 2, r, HALF, F(0), True, noise=F(1, 4))
        assert abs(bias) <= 2 * HALF**r
        if r >= 2:
            bound = printed_var_bound(2, 4, 2, r, True, F(1, 4))
            assert var <= bound and mse <= 4 * HALF ** (2 * r) + bound
