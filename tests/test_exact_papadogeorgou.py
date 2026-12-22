# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/PapadogeorgouSongImbensMealli/`.

Papadogeorgou, Song, Imbens & Mealli (arXiv:2507.20231v1), causal inference when intervention
units and outcome units differ. Every check enumerates a finite design over assignments of the
intervention units and computes in exact rational arithmetic (`fractions.Fraction`).

Model: intervention units 0..N-1, outcome units with intervention sets S[m]. Under B-SUTVA
outcome m depends on the local assignment w[S[m]] only. A design is a dict assignment -> prob.
Paper numbering (separate counters): Theorems 1-5, Propositions 1-3, Corollary 1.
"""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------- designs


def bernoulli(n: int, p: F) -> dict[tuple[int, ...], F]:
    return {
        w: math.prod((p if b else 1 - p) for b in w)
        for w in itertools.product((0, 1), repeat=n)
    }


def crd(n: int, nt: int) -> dict[tuple[int, ...], F]:
    ws = [w for w in itertools.product((0, 1), repeat=n) if sum(w) == nt]
    return {w: F(1, len(ws)) for w in ws}


def loc(w, s):
    return tuple(w[n] for n in s)


def locs(s):
    return list(itertools.product((0, 1), repeat=len(s)))


def pi1(d, s, v):
    return sum(p for w, p in d.items() if loc(w, s) == v)


def pi2(d, s, t, v, u):
    return sum(p for w, p in d.items() if loc(w, s) == v and loc(w, t) == u)


def E(d, f):
    return sum(p * f(w) for w, p in d.items())


def Var(d, f):
    mu = E(d, f)
    return E(d, lambda w: (f(w) - mu) ** 2)


def rand_y(rng, S, lo=-5, hi=5):
    return [{v: F(rng.randint(lo, hi), rng.randint(1, 3)) for v in locs(s)} for s in S]


# ---------------------------------------------------------------------------- estimators


def hat_y(d, S, g, Y):
    """IPW estimator M^-1 sum_m g_m(W)/pi_m(W) Y_m(W) for weights g."""
    M = len(S)
    p1 = [{v: pi1(d, s, v) for v in locs(s)} for s in S]

    def f(w):
        tot = F(0)
        for m, s in enumerate(S):
            v = loc(w, s)
            if g[m][v] != 0:
                tot += g[m][v] * Y[m][v] / p1[m][v]
        return tot / M

    return f


def bar_y(S, h, Y):
    return sum(sum(h[m][v] * Y[m][v] for v in locs(s)) for m, s in enumerate(S)) / len(S)


def pt(S, a):
    return [{v: F(int(v == (a,) * len(s))) for v in locs(s)} for s in S]


def bern_h(S, q):
    return [{v: math.prod(q if b else 1 - q for b in v) for v in locs(s)} for s in S]


def vhat(d, S, g, Y, keep=("A", "B", "C", "D")):
    """M^2 V-hat of Proposition 3 for weights g (h for Prop 2, point mass for Prop 1)."""
    M = len(S)
    p1 = [{v: pi1(d, s, v) for v in locs(s)} for s in S]
    p2 = {
        (m, k): {(v, u): pi2(d, S[m], S[k], v, u) for v in locs(S[m]) for u in locs(S[k])}
        for m in range(M)
        for k in range(M)
        if m != k
    }
    lam = {
        (m, k): {
            v: sum(abs(g[k][u]) for u in locs(S[k]) if p2[(m, k)][(v, u)] == 0)
            for v in locs(S[m])
        }
        for (m, k) in p2
    }

    def f(w):
        tot = F(0)
        for m, s in enumerate(S):
            v = loc(w, s)
            if g[m][v] == 0:
                continue
            if "A" in keep:
                tot += (1 - p1[m][v]) * (Y[m][v] * g[m][v] / p1[m][v]) ** 2
            if "B" in keep:
                tot += (
                    Y[m][v] ** 2 * abs(g[m][v]) / p1[m][v]
                    * sum(abs(g[m][u]) for u in locs(s) if u != v)
                )
        for (m, k), j in p2.items():
            v, u = loc(w, S[m]), loc(w, S[k])
            if "C" in keep and g[m][v] != 0 and g[k][u] != 0:
                r = j[(v, u)] / (p1[m][v] * p1[k][u])
                tot += g[m][v] * g[k][u] / j[(v, u)] * (r - 1) * Y[m][v] * Y[k][u]
            if "D" in keep:
                if g[m][v] != 0:
                    tot += abs(g[m][v]) / (2 * p1[m][v]) * lam[(m, k)][v] * Y[m][v] ** 2
                if g[k][u] != 0:
                    tot += abs(g[k][u]) / (2 * p1[k][u]) * lam[(k, m)][u] * Y[k][u] ** 2
        return tot / M**2

    return f


# ---------------------------------------------------------------------------- fixtures

WIT_S = [(0, 1), (1, 2)]
WIT_D = bernoulli(3, F(1, 2))


# ---------------------------------------------------------------------------- Theorem 1


@pytest.mark.parametrize("seed", range(5))
def test_thm1_unbiased_and_variance(seed):
    rng = random.Random(seed)
    for d, S in [(WIT_D, WIT_S), (bernoulli(4, F(1, 3)), [(0, 1), (1, 2), (3,)])]:
        Y = rand_y(rng, S)
        M = len(S)
        for a in (0, 1):
            g = pt(S, a)
            est = hat_y(d, S, g, Y)
            assert E(d, est) == bar_y(S, g, Y)
            # printed variance: c_mm' = pi_union(a) - pi pi'; c_mm = pi(1 - pi)
            ya = [Y[m][(a,) * len(s)] for m, s in enumerate(S)]
            pa = [pi1(d, s, (a,) * len(s)) for s in S]
            tot = F(0)
            for m in range(M):
                for k in range(M):
                    if m == k:
                        c = pa[m] * (1 - pa[m])
                    else:
                        un = sorted(set(S[m]) | set(S[k]))
                        c = pi1(d, tuple(un), (a,) * len(un)) - pa[m] * pa[k]
                    tot += c * ya[m] * ya[k] / (pa[m] * pa[k])
            assert Var(d, est) == tot / M**2


def test_witness_correlation_and_kappa():
    for a in (0, 1):
        assert pi2(WIT_D, *WIT_S, (a, a), (a, a)) == F(1, 8)
        assert pi1(WIT_D, WIT_S[0], (a, a)) * pi1(WIT_D, WIT_S[1], (a, a)) == F(1, 16)


# ---------------------------------------------------------------------------- Proposition 1


@pytest.mark.parametrize("seed", range(5))
def test_prop1_conservative_and_equality(seed):
    rng = random.Random(seed)
    # Bernoulli: every pi_union(a) > 0, so equality
    Y = rand_y(rng, WIT_S)
    for a in (0, 1):
        g = pt(WIT_S, a)
        assert E(WIT_D, vhat(WIT_D, WIT_S, g, Y)) == Var(WIT_D, hat_y(WIT_D, WIT_S, g, Y))
    # CRD with 2 treated of 3: pi_union(1) = 0 for the overlapping pair, strictly conservative
    d = crd(3, 2)
    S = [(0, 1), (1, 2)]
    Y = rand_y(rng, S, 1, 5)
    g = pt(S, 1)  # pi_m(0) = 0 for 2-unit sets under 2-of-3 treated
    assert pi2(d, *S, (1, 1), (1, 1)) == 0
    v_est = E(d, vhat(d, S, g, Y))
    v_true = Var(d, hat_y(d, S, g, Y))
    assert v_est > v_true


# ---------------------------------------------------------------------------- Theorem 3, Props 2-3


@pytest.mark.parametrize("seed", range(5))
def test_thm3_props_2_3(seed):
    rng = random.Random(seed)
    S = WIT_S
    # positivity: every local vector must be possible, which rules out the small CRDs here
    for d in (WIT_D, bernoulli(3, F(1, 4)), bernoulli(3, F(3, 5))):
        Y = rand_y(rng, S)
        h = bern_h(S, F(1, 3))
        h2 = bern_h(S, F(2, 3))
        assert E(d, hat_y(d, S, h, Y)) == bar_y(S, h, Y)
        assert E(d, vhat(d, S, h, Y)) >= Var(d, hat_y(d, S, h, Y))
        g = [{v: h2[m][v] - h[m][v] for v in locs(s)} for m, s in enumerate(S)]
        tau = hat_y(d, S, g, Y)
        assert E(d, tau) == bar_y(S, h2, Y) - bar_y(S, h, Y)
        assert E(d, vhat(d, S, g, Y)) >= Var(d, tau)


def test_prop3_terms_needed():
    # (i) one outcome unit, one intervention unit, Bernoulli(1/2), g = d1 - d0, Y = 1
    d = bernoulli(1, F(1, 2))
    S = [(0,)]
    g = [{(1,): F(1), (0,): F(-1)}]
    Y = [{(1,): F(1), (0,): F(1)}]
    assert Var(d, hat_y(d, S, g, Y)) == 4
    assert E(d, vhat(d, S, g, Y, keep=("A", "C"))) == 2
    assert E(d, vhat(d, S, g, Y)) >= 4
    # (ii) two outcome units sharing the unit: keeping B but dropping D is anticonservative
    S2 = [(0,), (0,)]
    g2, Y2 = g * 2, Y * 2
    var = Var(d, hat_y(d, S2, g2, Y2))
    no_d = E(d, vhat(d, S2, g2, Y2, keep=("A", "B", "C")))
    assert no_d - var < 0
    assert E(d, vhat(d, S2, g2, Y2)) >= var


# ---------------------------------------------------------------------------- Theorem 4


def test_thm4_step_counterexample():
    d = bernoulli(1, F(1, 2))
    S = [(0,), (0,)]
    h = [{(1,): F(1), (0,): F(0)}, {(1,): F(0), (0,): F(1)}]
    p1 = {v: pi1(d, (0,), v) for v in locs((0,))}
    gamma = F(0)
    lhs = F(0)
    for v in locs((0,)):
        for u in locs((0,)):
            j = pi2(d, (0,), (0,), v, u)
            r = j / (p1[v] * p1[u])
            gamma += j * abs(r - 1) * h[0][v] * h[1][u] / (p1[v] * p1[u])
            lhs += abs(r - 1) * h[0][v] * h[1][u]
    assert gamma == 0 and lhs == 1
    X0 = lambda w: h[0][loc(w, (0,))] / p1[loc(w, (0,))]
    X1 = lambda w: h[1][loc(w, (0,))] / p1[loc(w, (0,))]
    cov = E(d, lambda w: X0(w) * X1(w)) - E(d, X0) * E(d, X1)
    assert cov == -1


@pytest.mark.parametrize("seed", range(5))
def test_thm4_corrected_bound(seed):
    rng = random.Random(seed)
    S = [(0, 1), (1, 2), (2, 3), (0,)]
    for d in (bernoulli(4, F(1, 3)), crd(4, 2)):
        Y = rand_y(rng, S)
        B = max(abs(y) for ym in Y for y in ym.values())
        h = bern_h(S, F(1, 2))
        M = len(S)
        p1 = [{v: pi1(d, s, v) for v in locs(s)} for s in S]
        delta = max(sum(h[m][v] ** 2 / p1[m][v] for v in locs(s)) for m, s in enumerate(S))
        kappa, gstar = 0, F(0)
        for m in range(M):
            for k in range(M):
                if m == k:
                    continue
                dep = any(
                    pi2(d, S[m], S[k], v, u) != p1[m][v] * p1[k][u]
                    for v in locs(S[m])
                    for u in locs(S[k])
                )
                if dep:
                    kappa += 1
                    gam = sum(
                        pi2(d, S[m], S[k], v, u)
                        * abs(pi2(d, S[m], S[k], v, u) / (p1[m][v] * p1[k][u]) - 1)
                        * h[m][v] * h[k][u] / (p1[m][v] * p1[k][u])
                        for v in locs(S[m])
                        for u in locs(S[k])
                    )
                    gstar = max(gstar, gam)
        assert Var(d, hat_y(d, S, h, Y)) <= 2 * B**2 * (M * delta + kappa * gstar) / M**2


def test_thm4_remark_point_mass():
    # Gamma for the point mass is r|r-1|, not |r-1|
    d, S = WIT_D, WIT_S
    p = pi1(d, S[0], (1, 1)) * pi1(d, S[1], (1, 1))
    r = pi2(d, S[0], S[1], (1, 1), (1, 1)) / p
    assert r == 2
    gamma = pi2(d, S[0], S[1], (1, 1), (1, 1)) * abs(r - 1) / p
    assert gamma == r * abs(r - 1) == 2 and abs(r - 1) == 1


# ---------------------------------------------------------------------------- Theorem 5 (+K)


def plus_k_truth(d, S, Y, K):
    M = len(S)

    def f(w):
        ctrl = [n for n in range(len(w)) if w[n] == 0]
        tot = F(0)
        subsets = list(itertools.combinations(ctrl, K))
        for T in subsets:
            w2 = tuple(1 if (w[n] or n in T) else 0 for n in range(len(w)))
            tot += sum(Y[m][loc(w2, s)] for m, s in enumerate(S))
        return tot / len(subsets) / M

    return E(d, f)


def rho(d, s, nc, K, v, corrected):
    p = pi1(d, s, v)
    tot = F(0)
    for u in locs(s):
        if all(a <= b for a, b in zip(u, v)):
            k = sum(b - a for a, b in zip(u, v))
            if k <= K:
                cnt = u.count(0) if corrected else v.count(0)
                tot += math.comb(nc - cnt, K - k) * pi1(d, s, u)
    return tot / (math.comb(nc, K) * p)


def plus_k_est(d, S, Y, K, corrected):
    nc = len(next(iter(d))) - sum(next(iter(d)))
    M = len(S)
    return E(
        d,
        lambda w: sum(
            rho(d, s, nc, K, loc(w, s), corrected) * Y[m][loc(w, s)] for m, s in enumerate(S)
        )
        / M,
    )


def test_thm5_counterexample_k2():
    d = crd(3, 1)
    S = [(0,)]
    Y = [{(1,): F(7), (0,): F(3)}]
    assert plus_k_truth(d, S, Y, 2) == 7
    assert plus_k_est(d, S, Y, 2, corrected=True) == 7
    assert plus_k_est(d, S, Y, 2, corrected=False) == F(5, 3) * 7
    # the four-unit example: CRD 2 of 4, S = {0, 1}, Y = 1
    d4 = crd(4, 2)
    S4 = [(0, 1)]
    Y1 = [{v: F(1) for v in locs((0, 1))}]
    assert plus_k_truth(d4, S4, Y1, 2) == 1
    assert plus_k_est(d4, S4, Y1, 2, corrected=False) == 2
    assert rho(d4, (0, 1), 2, 2, (1, 1), False) == 10
    assert rho(d4, (0, 1), 2, 2, (1, 1), True) == 6


@pytest.mark.parametrize("seed", range(4))
def test_thm5_corrected_unbiased(seed):
    rng = random.Random(seed)
    # positivity of Theorem 5 holds when every intervention set has at most N^t units
    for n, nt, S in [(5, 2, [(0, 1), (1, 2), (4,)]), (6, 3, [(0, 1), (1, 2, 3), (4,)])]:
        d = crd(n, nt)
        Y = rand_y(rng, S)
        for K in range(1, n - nt + 1):
            truth = plus_k_truth(d, S, Y, K)
            assert plus_k_est(d, S, Y, K, corrected=True) == truth
            printed = plus_k_est(d, S, Y, K, corrected=False)
            if K == 1:
                assert printed == truth
            elif K == 2:
                assert printed != truth


def test_special_case_12_crd_k1():
    # CRD: rho = (1/Nc)(Nc - Nc_m + Nt_m (Nc - Nc_m)/(Nt - Nt_m + 1))
    n, nt = 6, 2
    d = crd(n, nt)
    nc = n - nt
    s = (0, 1, 2)
    for v in locs(s):
        if pi1(d, s, v) == 0:
            continue
        ncm, ntm = v.count(0), v.count(1)
        formula = F(1, nc) * (nc - ncm + ntm * F(nc - ncm, nt - ntm + 1))
        assert rho(d, s, nc, 1, v, corrected=False) == formula


# ---------------------------------------------------------------------------- 2026-12-21 review


def test_special_case_11_closed_form():
    # rho_m(v) = (1/Nc) [Nc - Nc_m + sum_{v*1} pi(v*1) / pi(v)], for equal and unequal designs
    rng = random.Random(11)
    base = [w for w in itertools.product((0, 1), repeat=5) if sum(w) == 2]
    raw = [F(rng.randint(1, 9)) for _ in base]
    unequal = {w: q / sum(raw) for w, q in zip(base, raw)}
    for d, nc in ((crd(5, 2), 3), (crd(6, 3), 3), (unequal, 3)):
        for s in ((0,), (0, 1), (1, 2, 4)):
            for v in locs(s):
                if pi1(d, s, v) == 0:
                    continue
                fewer = [v[:i] + (0,) + v[i + 1 :] for i in range(len(v)) if v[i] == 1]
                closed = F(1, nc) * (
                    nc - v.count(0) + sum(pi1(d, s, u) for u in fewer) / pi1(d, s, v)
                )
                assert rho(d, s, nc, 1, v, corrected=False) == closed


def test_thm3c_variance_formula():
    rng = random.Random(3)
    d, S = bernoulli(3, F(1, 3)), WIT_S
    Y = rand_y(rng, S)
    h, h2 = bern_h(S, F(1, 4)), bern_h(S, F(3, 5))
    g = [{v: h2[m][v] - h[m][v] for v in locs(s)} for m, s in enumerate(S)]
    M = len(S)
    p1 = [{v: pi1(d, s, v) for v in locs(s)} for s in S]
    tot = F(0)
    for m in range(M):
        for v in locs(S[m]):
            tot += p1[m][v] * (1 - p1[m][v]) * (Y[m][v] * g[m][v] / p1[m][v]) ** 2
            for u in locs(S[m]):
                if u != v:
                    tot -= Y[m][v] * Y[m][u] * g[m][v] * g[m][u]
        for k in range(M):
            if k == m:
                continue
            for v in locs(S[m]):
                for u in locs(S[k]):
                    r = pi2(d, S[m], S[k], v, u) / (p1[m][v] * p1[k][u])
                    tot += (r - 1) * Y[m][v] * Y[k][u] * g[m][v] * g[k][u]
    e1, e2 = hat_y(d, S, h, Y), hat_y(d, S, h2, Y)
    assert Var(d, lambda w: e2(w) - e1(w)) == tot / M**2


def test_remark1_independent_sets_drop_out():
    # Bernoulli, disjoint sets: pi(0,1) = pi(0) pi(1). Complete randomization: disjoint sets are
    # not independent, and the term does not vanish.
    S = [(0, 1), (2,)]
    d = bernoulli(3, F(2, 5))
    assert pi2(d, *S, (0, 0), (1,)) == pi1(d, S[0], (0, 0)) * pi1(d, S[1], (1,))
    c = crd(4, 2)
    assert pi2(c, *S, (0, 0), (1,)) != pi1(c, S[0], (0, 0)) * pi1(c, S[1], (1,))


@pytest.mark.parametrize("seed", range(3))
def test_same_sign_trimmed_is_sharper(seed):
    rng = random.Random(seed)
    for d, S, g in (
        (crd(3, 2), [(0, 1), (1, 2)], pt([(0, 1), (1, 2)], 1)),
        (WIT_D, WIT_S, bern_h(WIT_S, F(1, 3))),
    ):
        Y = rand_y(rng, S, 1, 5)
        trimmed = E(d, vhat(d, S, g, Y, keep=("A", "C")))
        assert Var(d, hat_y(d, S, g, Y)) <= trimmed < E(d, vhat(d, S, g, Y))


def test_prop3_each_term_needed_same_experiment():
    # Lean: vhat_terms_needed. Var = E vhat = 4, and 3 without any one of the four pieces
    d, S = bernoulli(1, F(1, 2)), [(0,), (0,)]
    g = [{(1,): F(1), (0,): F(-1)}] * 2
    Y = [{(1,): F(1), (0,): F(1)}] * 2
    assert Var(d, hat_y(d, S, g, Y)) == E(d, vhat(d, S, g, Y)) == 4
    for drop in "ABCD":
        assert E(d, vhat(d, S, g, Y, keep=tuple(k for k in "ABCD" if k != drop))) == 3


def point_mass_measures(d, S):
    """(1/gamma, sum over correlated pairs, gamma*, Gamma*) for the all-treated arm."""
    p = [pi1(d, s, (1,) * len(s)) for s in S]
    kappa, small, big = 0, F(0), F(0)
    for m, k in itertools.permutations(range(len(S)), 2):
        j = pi2(d, S[m], S[k], (1,) * len(S[m]), (1,) * len(S[k]))
        if j != p[m] * p[k]:
            r = j / (p[m] * p[k])
            kappa += 1
            small, big = max(small, abs(r - 1)), max(big, r * abs(r - 1))
    return 1 / min(p), kappa, small, big


def test_point_mass_conditions_twins():
    # Theorem 2's condition holds, Theorem 4's fails. Enumeration at t = 2 checks the closed forms:
    # 1/gamma = t, kappa = M = 2t^2, gamma* = t - 1, Gamma* = t(t - 1)
    t = 2
    S = [(i,) for i in range(t * t) for _ in range(2)]
    assert point_mass_measures(bernoulli(t * t, F(1, t)), S) == (t, 2 * t * t, t - 1, t * (t - 1))
    # one pair is enough to see the values for other t
    for t in (3, 5):
        assert point_mass_measures(bernoulli(1, F(1, t)), [(0,), (0,)]) == (
            t, 2, t - 1, t * (t - 1)
        )
    t = 10**6
    M = kappa = 2 * t * t
    assert F(t, M) < F(1, 10**6) and F(kappa * (t - 1), M**2) < F(1, 10**6)
    assert F(kappa * t * (t - 1), M**2) > F(49, 100)


def test_point_mass_conditions_one_out():
    # Theorem 4's condition holds, Theorem 2's fails: one untreated unit among n = 2t, singletons
    # plus the two halves
    for t in (2, 3, 6):
        n = 2 * t
        S = [(i,) for i in range(n)] + [tuple(range(t)), tuple(range(t, n))]
        inv_gamma, kappa, small, big = point_mass_measures(crd(n, n - 1), S)
        M = n + 2
        assert inv_gamma == 2 and small == 1
        assert big == F(n, (n - 1) ** 2) <= F(2, n - 1)
        assert kappa >= n * (n - 1) and F(kappa, M**2) * small >= F(1, 3)


def test_thm4_needs_positivity():
    # one unit that the design never treats, h the point mass at treatment, Y(1) = 1: every
    # quantity in Theorem 4's conditions is 0 (0/0 read as 0), the estimator is 0, the target 1
    d, S = {(0,): F(1)}, [(0,)]
    h, Y = pt(S, 1), [{(1,): F(1), (0,): F(0)}]
    est = sum(p * (h[0][w] / pi1(d, S[0], w)) * Y[0][w] for w, p in d.items())
    delta = sum(p * (h[0][w] / pi1(d, S[0], w)) ** 2 for w, p in d.items())
    assert est == 0 and delta == 0 and bar_y(S, h, Y) == 1


def test_remark3_rate_needs_covering():
    # M singletons and N = M^2 intervention units: d_o = 1 while N/(M log M) = M/log M grows
    ratios = [M / math.log(M) for M in (10, 100, 1000)]
    assert ratios == sorted(ratios) and ratios[-1] > 100


def test_upward_closure_not_necessary_for_k2():
    # N_m = {0,1}, W in {0011, 1100}: the support {00, 11} is not upward closed, but both the
    # realized and the +2 counterfactual vectors are possible, and the corrected estimator is
    # unbiased
    d = {(0, 0, 1, 1): F(1, 2), (1, 1, 0, 0): F(1, 2)}
    S = [(0, 1)]
    assert pi1(d, S[0], (1, 0)) == 0 < pi1(d, S[0], (0, 0))
    for vals in ((1, 2, 3, 5), (7, -1, 4, 9)):
        Y = [dict(zip(locs(S[0]), map(F, vals)))]

        def est(w, Y=Y):
            v = loc(w, S[0])
            return rho(d, S[0], 2, 2, v, True) * Y[0][v]

        assert E(d, est) == plus_k_truth(d, S, Y, 2)
