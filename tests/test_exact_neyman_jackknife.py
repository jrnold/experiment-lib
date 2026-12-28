# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "numpy"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/NeymanJackknife/`.

Park & Wager (arXiv:2604.24017v2), "Neyman Jackknife: Design-Based Variance Estimation for
Causal Inference under Interference". Identities are checked in exact rational arithmetic
(`fractions.Fraction`); spectral gaps of Gibbs rerandomization are checked numerically
(`numpy.linalg.eigvalsh` on the symmetrized kernel), since the paper's values are eigenvalues.

Notation: a design is a list of (assignment, probability); a subset-sampling rule is
`mu(w, A)`; Gibbs rerandomization draws S ~ mu(W, .) and redraws W_S from its conditional law
given W_{-S}. The Neyman Jackknife is V = (m/s_eff) sum_A mu(W, A) (f(W) - g(A, W_{-A}))^2 with
s_eff = m * (spectral gap).
"""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction as F

import numpy as np
import pytest

# ---------------------------------------------------------------------------- designs


def subsets(m: int) -> list[frozenset[int]]:
    return [frozenset(c) for r in range(m + 1) for c in itertools.combinations(range(m), r)]


def bernoulli_design(ps: list[F]) -> list[tuple[tuple[int, ...], F]]:
    out = []
    for w in itertools.product((0, 1), repeat=len(ps)):
        pr = F(1)
        for wj, pj in zip(w, ps):
            pr *= pj if wj else 1 - pj
        out.append((w, pr))
    return out


def crd_design(n: int, n1: int) -> list[tuple[tuple[int, ...], F]]:
    tot = math.comb(n, n1)
    return [
        (tuple(1 if j in T else 0 for j in range(n)), F(1, tot))
        for T in itertools.combinations(range(n), n1)
    ]


def agree_off(w, v, A) -> bool:
    return all(w[j] == v[j] for j in range(len(w)) if j not in A)


def mask(w, A):
    return tuple(None if j in A else w[j] for j in range(len(w)))


def gibbs_kernel(design, mu, m):
    """Gibbs rerandomization kernel P[w, w'] (floats) and the support probabilities."""
    ws = [w for w, p in design]
    ps = [float(p) for w, p in design]
    idx = {w: i for i, w in enumerate(ws)}
    P = np.zeros((len(ws), len(ws)))
    for w in ws:
        for A in subsets(m):
            a = float(mu(w, A))
            if a == 0:
                continue
            # W' ~ law of W given (S, W_{-S}) = (A, w_{-A}) under the joint p(v) mu(v, A)
            fib = [v for v in ws if agree_off(w, v, A)]
            wt = {v: ps[idx[v]] * float(mu(v, A)) for v in fib}
            mass = sum(wt.values())
            for v in fib:
                P[idx[w], idx[v]] += a * wt[v] / mass
    return np.array(ps), P


def spectral_gap(design, mu, m) -> float:
    """1 - second largest eigenvalue of the (reversible) Gibbs kernel."""
    p, P = gibbs_kernel(design, mu, m)
    keep = p > 0
    p, P = p[keep], P[np.ix_(keep, keep)]
    d = np.sqrt(p)
    S = (d[:, None] * P) / d[None, :]
    S = (S + S.T) / 2
    ev = np.sort(np.linalg.eigvalsh(S))[::-1]
    assert abs(ev[0] - 1) < 1e-9
    return 1 - ev[1]


def E(design, h) -> F:
    return sum((p * h(w) for w, p in design), F(0))


def Var(design, h) -> F:
    mu_ = E(design, h)
    return E(design, lambda w: (h(w) - mu_) ** 2)


# ---------------------------------------------------------------------------- Theorems 1/5/11


def test_seff_zero_counterexample():
    """`nj_seff_zero_counterexample`: a fair coin and the rule S = {} give s_eff = 0. With the
    computable proxy g({}, W) = f(W) (g = 0 otherwise), V = (m/s_eff) sum_A mu(W, A)(f - g)^2 is
    0 under m/0 = 0 (Lean's convention), while Var f = 1/4."""
    m = 1
    design = bernoulli_design([F(1, 2)])

    def mu(w, A):
        return F(1) if A == frozenset() else F(0)

    s_eff = m * spectral_gap(design, mu, m)
    assert s_eff == pytest.approx(0.0, abs=1e-12)
    f = lambda w: F(w[0])  # noqa: E731

    def g(A, w):
        return f(w) if A == frozenset() else F(0)

    # g({}, .) may read all of W, since W_{-{}} = W: it is computable
    def nj_sum(w):
        return sum((mu(w, A) * (f(w) - g(A, w)) ** 2 for A in subsets(m)), F(0))

    def v_hat(w):
        factor = F(0) if s_eff == 0 else F(m) / F(s_eff)  # Lean: m / 0 = 0
        return factor * nj_sum(w)

    assert all(nj_sum(w) == 0 for w, _ in design)
    assert E(design, v_hat) == 0 < Var(design, f) == F(1, 4)


@pytest.mark.parametrize("seed", range(4))
def test_theorem5_conservative_random(seed):
    """Theorem 5: E V >= Var f for a random rule, random f and a random computable proxy."""
    rng = random.Random(seed)
    m = 3
    design = crd_design(m + 1, 2) if seed % 2 else bernoulli_design([F(1, 3), F(1, 2), F(2, 5)])
    m = len(design[0][0])
    subs = [A for A in subsets(m) if A]
    table = {}
    for w, _ in design:
        wts = [rng.randint(0, 3) for _ in subs]
        if sum(wts) == 0:
            wts[0] = 1
        tot = sum(wts)
        for A, x in zip(subs, wts):
            table[(w, A)] = F(x, tot)

    def mu(w, A):
        return table.get((w, A), F(0))

    lam = spectral_gap(design, mu, m)
    assert lam > 1e-9
    fv = {w: F(rng.randint(-5, 5)) for w, _ in design}
    gv = {}

    def g(A, w):
        key = (A, mask(w, A))
        if key not in gv:
            gv[key] = F(rng.randint(-5, 5))
        return gv[key]

    ev = sum(
        float(p) * sum(float(mu(w, A)) * float(fv[w] - g(A, w)) ** 2 for A in subs)
        for w, p in design
    )
    assert ev / lam >= float(Var(design, lambda w: fv[w])) - 1e-9


# ---------------------------------------------------------------------------- Lemma 6


@pytest.mark.parametrize("seed", range(3))
def test_lemma6_independent_rule_gap(seed):
    """Lemma 6: under a product design with S independent of W, the gap is min_j Pr(j in S)."""
    rng = random.Random(seed)
    m = 3
    design = bernoulli_design([F(rng.randint(1, 9), 10) for _ in range(m)])
    subs = subsets(m)
    wts = [rng.randint(0, 4) for _ in subs]
    wts[-1] += 1
    q = {A: F(x, sum(wts)) for A, x in zip(subs, wts)}
    mu = lambda w, A: q[A]  # noqa: E731
    incl = min(sum((q[A] for A in subs if j in A), F(0)) for j in range(m))
    assert spectral_gap(design, mu, m) == pytest.approx(float(incl), abs=1e-9)


# ---------------------------------------------------------------------------- Props 7, 8, S1


def crd_rule(n, n1, s1, s0):
    tot = math.comb(n1, s1) * math.comb(n - n1, s0)

    def mu(w, A):
        t = sum(1 for j in A if w[j] == 1)
        c = sum(1 for j in A if w[j] == 0)
        return F(1, tot) if (t, c) == (s1, s0) else F(0)

    return mu


@pytest.mark.parametrize(
    "n,n1,s1,s0", [(4, 2, 1, 1), (5, 2, 1, 2), (5, 2, 2, 1), (6, 3, 1, 2), (6, 2, 1, 3)]
)
def test_prop7_crd_gap(n, n1, s1, s0):
    """Prop 7: gap = (1/n1 + 1/n0)/(1/s1 + 1/s0), so s_eff = m (1/n1+1/n0)/(1/s1+1/s0).
    The Lean proof (`CRD.lean`) only has the upper bound; this checks equality."""
    n0 = n - n1
    lam = (1 / n1 + 1 / n0) / (1 / s1 + 1 / s0)
    assert spectral_gap(crd_design(n, n1), crd_rule(n, n1, s1, s0), n) == pytest.approx(lam)


def test_prop7_gap_witness_W_j():
    """The upper-bound witness f = W_j: Dirichlet form s1 s0/(m(s1+s0)), Var = n1 n0/m^2."""
    n, n1, s1, s0 = 5, 2, 1, 2
    n0 = n - n1
    design = crd_design(n, n1)
    mu = crd_rule(n, n1, s1, s0)
    dirichlet = F(0)
    for w, p in design:
        for A in subsets(n):
            a = mu(w, A)
            if a == 0:
                continue
            fib = [(v, q * mu(v, A)) for v, q in design if agree_off(w, v, A)]
            mass = sum(q for _, q in fib)
            cond = sum(q * v[0] for v, q in fib) / mass
            dirichlet += p * a * (w[0] - cond) ** 2
    assert dirichlet == F(s1 * s0, n * (s1 + s0))
    assert Var(design, lambda w: F(w[0])) == F(n1 * n0, n * n)
    assert dirichlet / Var(design, lambda w: F(w[0])) == (F(1, n1) + F(1, n0)) / (
        F(1, s1) + F(1, s0)
    )


def test_prop8_stratified_gap():
    """Prop 8: pick stratum h w.p. c_h^{-1}/c, then a CRD subset; gap = 1/c (s_eff = m/c)."""
    strata = [(3, 1, 1, 1), (4, 2, 1, 2)]  # (n_h, n_1h, s_1h, s_0h)
    sizes = [h[0] for h in strata]
    offs = [sum(sizes[:i]) for i in range(len(strata))]
    m = sum(sizes)
    designs = [crd_design(nh, n1h) for nh, n1h, _, _ in strata]
    design = []
    for combo in itertools.product(*designs):
        w = tuple(x for d, _ in combo for x in d)
        p = math.prod((q for _, q in combo), start=F(1))
        design.append((w, p))
    ch = [
        (F(1, n1h) + F(1, nh - n1h)) / (F(1, s1h) + F(1, s0h)) for nh, n1h, s1h, s0h in strata
    ]
    c = sum(1 / x for x in ch)

    def mu(w, A):
        for h, (nh, n1h, s1h, s0h) in enumerate(strata):
            Ih = set(range(offs[h], offs[h] + nh))
            if A <= Ih and A:
                t = sum(1 for j in A if w[j] == 1)
                if (t, len(A) - t) == (s1h, s0h):
                    return (1 / ch[h]) / c / (math.comb(n1h, s1h) * math.comb(nh - n1h, s0h))
                return F(0)
        return F(0)

    assert sum(mu(design[0][0], A) for A in subsets(m)) == 1
    assert spectral_gap(design, mu, m) == pytest.approx(float(1 / c))
    # eq. (stratified_est): (m/s_eff) q_h / (C(n1h,s1h) C(n0h,s0h)) = ((s1h+s0h)/nh)/(...)
    for h, (nh, n1h, s1h, s0h) in enumerate(strata):
        lhs = c * ((1 / ch[h]) / c) / (math.comb(n1h, s1h) * math.comb(nh - n1h, s0h))
        rhs = F(s1h + s0h, nh) / (math.comb(n1h - 1, s1h - 1) * math.comb(nh - n1h - 1, s0h - 1))
        assert lhs == rhs


def test_gap_of_rule_mixture_sanity():
    """Sanity check of the kernel code on a mixture of two CRD subset rules (the setting of
    Lemma S1, which is not checked here): the Dirichlet form is linear in mu, so the gap of the
    mixture is at least the mixture of the gaps, and at most 1."""
    n, n1 = 5, 2
    rules = [(F(1, 2), crd_rule(n, n1, 1, 1)), (F(1, 2), crd_rule(n, n1, 1, 2))]
    mu = lambda w, A: sum(a * r(w, A) for a, r in rules)  # noqa: E731
    lam = spectral_gap(crd_design(n, n1), mu, n)
    lams = [spectral_gap(crd_design(n, n1), r, n) for _, r in rules]
    # Dirichlet forms are linear in mu, so the gap of the mixture is at least the mixture of gaps
    assert lam >= sum(float(a) * x for (a, _), x in zip(rules, lams)) - 1e-9
    assert lam <= 1 + 1e-9


# ---------------------------------------------------------------------------- Prop 9, S3


def sample_var(xs: list[F]) -> F:
    mbar = sum(xs, F(0)) / len(xs)
    return sum(((x - mbar) ** 2 for x in xs), F(0)) / (len(xs) - 1)


@pytest.mark.parametrize("n,n1,s1,s0", [(5, 2, 1, 1), (6, 3, 2, 1), (7, 3, 1, 2), (8, 4, 2, 2)])
def test_prop9_neyman_connection(n, n1, s1, s0):
    """Prop 9: eq. (crd_est) with the SUTVA drop-and-recompute proxy equals
    alpha S_T^2/n1 + beta S_C^2/n0; the proportional case is n/(n-s1-s0) V_Neyman."""
    rng = random.Random(n * 100 + s1 * 10 + s0)
    n0 = n - n1
    Y = [F(rng.randint(-9, 9)) for _ in range(n)]
    T = list(range(n1))
    C = list(range(n1, n))
    tau = sum((Y[i] for i in T), F(0)) / n1 - sum((Y[i] for i in C), F(0)) / n0
    tot = F(0)
    for A in itertools.combinations(T, s1):
        for B in itertools.combinations(C, s0):
            g = sum((Y[i] for i in T if i not in A), F(0)) / (n1 - s1) - sum(
                (Y[i] for i in C if i not in B), F(0)
            ) / (n0 - s0)
            tot += (tau - g) ** 2
    v_hat = F(s1 + s0, n) / (math.comb(n1 - 1, s1 - 1) * math.comb(n0 - 1, s0 - 1)) * tot
    # the same number from the framework: (m/s_eff) * sum_A mu(A) (...)^2
    s_eff = n * (F(1, n1) + F(1, n0)) / (F(1, s1) + F(1, s0))
    assert v_hat == (n / s_eff) * tot / (math.comb(n1, s1) * math.comb(n0, s0))
    st = sample_var([Y[i] for i in T])
    sc = sample_var([Y[i] for i in C])
    alpha = F(s1 + s0, s0) * F(n0, n) * F(n1, n1 - s1)
    beta = F(s1 + s0, s1) * F(n1, n) * F(n0, n0 - s0)
    assert v_hat == alpha * st / n1 + beta * sc / n0
    # remark after Prop S3
    assert F(n0, n) / alpha + F(n1, n) / beta == 1 - s_eff / n
    if s1 * n0 == s0 * n1:
        v_ney = st / n1 + sc / n0
        assert s_eff == s1 + s0
        assert v_hat == F(n, n - s1 - s0) * v_ney
        assert (1 - s_eff / n) * v_hat == v_ney


def crd_moments(Y1: list[F], Y0: list[F], n1: int, a: F, b: F) -> tuple[F, F]:
    """(E V(a, b), Var tau_hat) by enumerating the CRD."""
    n = len(Y1)
    n0 = n - n1
    vals, vhats = [], []
    for T in itertools.combinations(range(n), n1):
        C = [i for i in range(n) if i not in T]
        t1 = [Y1[i] for i in T]
        t0 = [Y0[i] for i in C]
        vals.append(sum(t1, F(0)) / n1 - sum(t0, F(0)) / n0)
        vhats.append(a * sample_var(t1) / n1 + b * sample_var(t0) / n0)
    k = len(vals)
    mean = sum(vals, F(0)) / k
    return sum(vhats, F(0)) / k, sum(((v - mean) ** 2 for v in vals), F(0)) / k


def test_prop_s3_conservative_iff():
    """Prop S3 (i): E V(a,b) >= Var for all tables iff p0/a + p1/b <= 1; the extremal tables
    are positively collinear, Y(1) = u z, Y(0) = v z."""
    n, n1 = 5, 2
    p0, p1 = F(n - n1, n), F(n1, n)
    z = [F(x) for x in (-2, -1, 0, 1, 2)]
    # boundary: p0/a + p1/b = 1 is conservative on every collinear table, and exact on one
    a = F(2)
    b = p1 / (1 - p0 / a)
    assert p0 / a + p1 / b == 1
    for u, v in [(1, 0), (0, 1), (1, 1), (2, 3), (3, 1)]:
        ev, var = crd_moments([u * x for x in z], [v * x for x in z], n1, a, b)
        assert ev >= var
    # x = u/v at the vertex 1/A of A x^2 - 2x + B: A = (a - p0)/p1
    A = (a - p0) / p1
    ev, var = crd_moments([x / A for x in z], z, n1, a, b)
    assert ev == var
    # just inside the region fails: shrink b slightly
    b2 = b * F(99, 100)
    assert p0 / a + p1 / b2 > 1
    ev, var = crd_moments([x / A for x in z], z, n1, a, b2)
    assert ev < var


def test_prop_s3_bias_formula():
    """n (E V(a,b) - Var tau_hat) = (a-p0)/p1 S1^2 + (b-p1)/p0 S0^2 - 2 S10."""
    rng = random.Random(7)
    n, n1 = 6, 2
    p0, p1 = F(n - n1, n), F(n1, n)
    Y1 = [F(rng.randint(-5, 5)) for _ in range(n)]
    Y0 = [F(rng.randint(-5, 5)) for _ in range(n)]
    a, b = F(3, 2), F(5, 4)
    ev, var = crd_moments(Y1, Y0, n1, a, b)
    m1, m0 = sum(Y1, F(0)) / n, sum(Y0, F(0)) / n
    S1 = sum(((y - m1) ** 2 for y in Y1), F(0)) / (n - 1)
    S0 = sum(((y - m0) ** 2 for y in Y0), F(0)) / (n - 1)
    S10 = sum(((x - m1) * (y - m0) for x, y in zip(Y1, Y0)), F(0)) / (n - 1)
    assert n * (ev - var) == (a - p0) / p1 * S1 + (b - p1) / p0 * S0 - 2 * S10


# ---------------------------------------------------------------------------- Prop 10, S4


def cyc_d(j: int, k: int, n: int) -> int:
    d = abs(j - k) % n
    return min(d, n - d)


def nw_pair(n: int, s: int, M: int, psi: list[F]) -> tuple[F, F]:
    """(V_hat from eq. NW_start, (L/s)(n/(n-L))^2 V_NW)."""
    L = s + 2 * M
    tau = sum(psi, F(0)) / n
    vhat = F(0)
    for i in range(n):
        D = {(i - M + t) % n for t in range(L)}
        g = sum((psi[j] for j in range(n) if j not in D), F(0)) / (n - len(D))
        vhat += (tau - g) ** 2
    vhat /= s
    x = [p - tau for p in psi]
    vnw = (
        sum(
            (
                max(F(0), 1 - F(cyc_d(j, k, n), L)) * x[j] * x[k]
                for j in range(n)
                for k in range(n)
            ),
            F(0),
        )
        / n**2
    )
    return vhat, F(L, s) * F(n, n - L) ** 2 * vnw


@pytest.mark.parametrize("n,s,M", [(6, 1, 1), (8, 2, 1), (10, 3, 1), (12, 2, 2), (9, 4, 0)])
def test_prop10_newey_west(n, s, M):
    """Prop 10: V = (L/s)(n/(n-L))^2 V_NW when L = s + 2M <= n/2."""
    assert 2 * (s + 2 * M) <= n
    rng = random.Random(n + 10 * s + 100 * M)
    psi = [F(rng.randint(-9, 9)) for _ in range(n)]
    lhs, rhs = nw_pair(n, s, M, psi)
    assert lhs == rhs


def test_prop10_needs_bandwidth_condition():
    """`nw_relation_counterexample`: n = 4, s = M = 1 (L = 3 > n/2), psi = (1, 0, -1, 0) gives
    V = 2 but (L/s)(n/(n-L))^2 V_NW = 4. A second case: n = 5, s = 2, M = 1 (L = 4)."""
    lhs, rhs = nw_pair(4, 1, 1, [F(1), F(0), F(-1), F(0)])
    assert (lhs, rhs) == (F(2), F(4))
    lhs, rhs = nw_pair(5, 2, 1, [F(1), F(0), F(0), F(0), F(0)])
    assert lhs != rhs


def test_prop10_seff_is_s():
    """Lemma 6 on the cycle: Pr(j in S) = s/n for blocks of length s, so s_eff = s."""
    n, s = 7, 3
    blocks = [{(i + t) % n for t in range(s)} for i in range(n)]
    for j in range(n):
        assert F(sum(1 for B in blocks if j in B), n) == F(s, n)


def graph_dist(adj: list[set[int]], src: int) -> list[float]:
    n = len(adj)
    dist = [math.inf] * n
    dist[src] = 0
    frontier = [src]
    while frontier:
        nxt = []
        for u in frontier:
            for v in adj[u]:
                if dist[v] == math.inf:
                    dist[v] = dist[u] + 1
                    nxt.append(v)
        frontier = nxt
    return dist


@pytest.mark.parametrize("seed", range(4))
def test_prop_s4_mhop(seed):
    """Prop S4: halo of B_r(l) under N_i = B_M(i) is B_{r+M}(l), s_eff = min_l |B_r(l)|, and
    V = (1/min |B_r|) x'Kx."""
    rng = random.Random(seed)
    n, r, M = 9, 1, 1
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < 0.22:
                adj[i].add(j)
                adj[j].add(i)
    dist = [graph_dist(adj, i) for i in range(n)]
    ball = lambda c, rad: {j for j in range(n) if dist[c][j] <= rad}  # noqa: E731
    N = [ball(i, M) for i in range(n)]
    for ell in range(n):
        S = ball(ell, r)
        halo = {i for i in range(n) if N[i] & S}
        assert halo == ball(ell, r + M)
    if any(len(ball(ell, r + M)) == n for ell in range(n)):
        pytest.skip("a ball covers every unit; the proxy divides by zero")
    s_eff = min(len(ball(ell, r)) for ell in range(n))
    assert s_eff == n * min(F(len(ball(j, r)), n) for j in range(n))
    psi = [F(rng.randint(-9, 9)) for _ in range(n)]
    tau = sum(psi, F(0)) / n
    vhat = F(0)
    for ell in range(n):
        D = ball(ell, r + M)
        g = sum((psi[i] for i in range(n) if i not in D), F(0)) / (n - len(D))
        vhat += (tau - g) ** 2
    vhat /= s_eff
    x = [p - tau for p in psi]
    K = [
        [
            sum(
                (
                    F(1, (n - len(ball(ell, r + M))) ** 2)
                    for ell in range(n)
                    if i in ball(ell, r + M) and j in ball(ell, r + M)
                ),
                F(0),
            )
            for j in range(n)
        ]
        for i in range(n)
    ]
    assert vhat == sum((K[i][j] * x[i] * x[j] for i in range(n) for j in range(n)), F(0)) / s_eff


def test_prop_s4_common_size_remark():
    """Remark after Prop S4: with common ball size b, K_ij = |B(i) & B(j)|/(n - b)^2 (cycle)."""
    n, rad = 9, 2
    ball = lambda c: {j for j in range(n) if cyc_d(c, j, n) <= rad}  # noqa: E731
    b = len(ball(0))
    for i in range(n):
        for j in range(n):
            K = sum(
                (F(1, (n - b) ** 2) for ell in range(n) if i in ball(ell) and j in ball(ell)),
                F(0),
            )
            assert K == F(len(ball(i) & ball(j)), (n - b) ** 2)


# ---------------------------------------------------------------------------- Lemma 12, Props 15-16


def cond_exp_off(design_ps: list[F], h, A: frozenset[int], m: int):
    """E[h | W_{-A}] under an independent Bernoulli design, as a function of w."""

    def out(w):
        tot = F(0)
        for wa in itertools.product((0, 1), repeat=len(A)):
            v = list(w)
            pr = F(1)
            for j, x in zip(sorted(A), wa):
                v[j] = x
                pr *= design_ps[j] if x else 1 - design_ps[j]
            tot += pr * h(tuple(v))
        return tot

    return out


def local_setting(seed: int):
    """Cycle of m = 6 coordinates and units, N_i = {i-1, i, i+1}, parts of size 2, IPW psi."""
    rng = random.Random(seed)
    m = 6
    ps = [F(1, 2)] * m
    design = bernoulli_design(ps)
    N = [frozenset({(i - 1) % m, i, (i + 1) % m}) for i in range(m)]
    parts = [frozenset({0, 1}), frozenset({2, 3}), frozenset({4, 5})]
    Y1 = [F(rng.randint(-3, 3)) for _ in range(m)]
    Y0 = [F(rng.randint(-3, 3)) for _ in range(m)]

    # exposure T_i = all neighbours treated, C_i = all control (T_i C_i = 0, p_i = q_i = 1/8)
    def psi(i):
        def h(w):
            t = all(w[j] == 1 for j in N[i])
            c = all(w[j] == 0 for j in N[i])
            return (8 * Y1[i] if t else F(0)) - (8 * Y0[i] if c else F(0))

        return h

    return m, ps, design, N, parts, Y1, Y0, [psi(i) for i in range(m)]


@pytest.mark.parametrize("seed", range(3))
def test_prop15_oracle_bias_and_ipw_mean(seed):
    """IPW: E psi_i = Y_i(1) - Y_i(0). Prop 15: 0 <= UB - Var <= C^2 h*/n^2 sum_i (nu_i - 1)."""
    m, ps, design, N, parts, Y1, Y0, psi = local_setting(seed)
    for i in range(m):
        assert E(design, psi[i]) == Y1[i] - Y0[i]
    f = lambda w: sum((h(w) for h in psi), F(0)) / m  # noqa: E731
    UB = F(0)
    for V in parts:
        ce = cond_exp_off(ps, f, V, m)
        UB += E(design, lambda w: (f(w) - ce(w)) ** 2)
    var = Var(design, f)
    C = max(abs(h(w)) for h in psi for w, _ in design)
    nu = [sum(1 for V in parts if N[i] & V) for i in range(m)]
    hstar = max(sum(1 for i in range(m) if j in N[i]) for j in range(m))
    assert 0 <= UB - var <= C**2 * hstar / m**2 * sum(x - 1 for x in nu)


@pytest.mark.parametrize("seed", range(3))
def test_lemma12_bias(seed):
    """Lemma 12 bias: with D_k the halo of V_k and the drop proxy,
    0 <= E V - Var - H_P <= C^2 h*/n^2 (sum_i (nu_i - 1) + sum_k |D_k|^2/(n - |D_k|))."""
    m, ps, design, N, parts, Y1, Y0, psi = local_setting(seed)
    n = m
    tau_i = [Y1[i] - Y0[i] for i in range(n)]
    tau = sum(tau_i, F(0)) / n
    f = lambda w: sum((h(w) for h in psi), F(0)) / n  # noqa: E731
    Ds = [frozenset(i for i in range(n) if N[i] & V) for V in parts]
    assert all(len(D) < n for D in Ds)

    def proxy(D):
        return lambda w: sum((psi[i](w) for i in range(n) if i not in D), F(0)) / (n - len(D))

    EV = sum((E(design, lambda w, D=D: (f(w) - proxy(D)(w)) ** 2) for D in Ds), F(0))
    var = Var(design, f)
    HP = F(0)
    HP2 = F(0)
    for D in Ds:
        tbar = sum((tau_i[i] for i in range(n) if i not in D), F(0)) / (n - len(D))
        HP += (tbar - tau) ** 2
        HP2 += sum((tau_i[i] - tbar for i in D), F(0)) ** 2 / n**2
    assert HP == HP2
    C = max(abs(h(w)) for h in psi for w, _ in design)
    nu = [sum(1 for V in parts if N[i] & V) for i in range(n)]
    hstar = max(sum(1 for i in range(n) if j in N[i]) for j in range(m))
    bound = (
        C**2
        * hstar
        / n**2
        * (sum(x - 1 for x in nu) + sum(F(len(D) ** 2, n - len(D)) for D in Ds))
    )
    assert 0 <= EV - var - HP <= bound


def test_prop15_empty_exposure_counterexample():
    """With N_i empty (psi_i constant), nu_i - 1 = -1 makes the printed bound negative while
    UB - Var = 0. One coordinate, two units: psi_0 = W_0 (N_0 = {0}), psi_1 = 0 (N_1 = {})."""
    ps = [F(1, 2)]
    design = bernoulli_design(ps)
    f = lambda w: F(w[0]) / 2  # noqa: E731
    ce = cond_exp_off(ps, f, frozenset({0}), 1)
    UB = E(design, lambda w: (f(w) - ce(w)) ** 2)
    var = Var(design, f)
    nu = [1, 0]
    C, hstar, n = F(1), 1, 2
    bound = C**2 * hstar / n**2 * sum(x - 1 for x in nu)
    assert UB - var == 0
    assert bound < 0 <= UB - var


# ---------------------------------------------------------------------------- Lemma S5


def test_lemma_s5_finite_bound():
    """Lemma S5, finite form: sqrt E(f - G)^2 >= sqrt(lam Var f) - sqrt E(G - E[G|S,W_{-S}])^2
    for a G that is not computable from (S, W_{-S})."""
    rng = random.Random(3)
    m = 3
    ps = [F(1, 2)] * m
    design = bernoulli_design(ps)
    q = {A: F(1, m) for A in subsets(m) if len(A) == 1}
    lam = min(sum((q[A] for A in q if j in A), F(0)) for j in range(m))
    fv = {w: F(rng.randint(-4, 4)) for w, _ in design}
    Gv = {(A, w): fv[w] + F(rng.randint(-1, 1), 4) for A in q for w, _ in design}
    lhs = 0.0
    err = 0.0
    for A, qa in q.items():
        ce = cond_exp_off(ps, lambda w, A=A: Gv[(A, w)], A, m)
        for w, p in design:
            lhs += float(qa * p * (fv[w] - Gv[(A, w)]) ** 2)
            err += float(qa * p * (Gv[(A, w)] - ce(w)) ** 2)
    var = float(Var(design, lambda w: fv[w]))
    assert math.sqrt(lhs) >= math.sqrt(float(lam) * var) - math.sqrt(err) - 1e-12


# ---------------------------------------------------------------------------- findings of the
# 2026-12-23 review: exposure sets, the CRD gap level by level, Prop 10's range, Prop 14


def balls(n: int):
    """Closed 1-balls and 2-balls of every graph on n labeled vertices."""
    edges = list(itertools.combinations(range(n), 2))
    for bits in itertools.product((0, 1), repeat=len(edges)):
        B1 = [{i} for i in range(n)]
        for b, (i, j) in zip(bits, edges):
            if b:
                B1[i].add(j)
                B1[j].add(i)
        yield B1, [set().union(*(B1[j] for j in B1[i])) for i in range(n)]


@pytest.mark.parametrize("n", [3, 4])
def test_example2_cgd_exposure_sets(n):
    """Example 2 (CGD, importance order = index): T_i = 1 forces Z = 1 on B_1(i) and C_i = 1
    forces Z = 0 there, on every graph and every W, with T_i, C_i read off {j in B_2(i), j <= i}.
    """
    for B1, B2 in balls(n):
        for W in itertools.product((0, 1, 2), repeat=n):  # e_0, e_1, *
            free = [all(W[j] == 2 for j in B2[i] if j < i) for i in range(n)]
            Z = set().union(*(B1[i] for i in range(n) if W[i] == 1 and free[i]))
            for i in range(n):
                if W[i] == 1 and free[i]:
                    assert B1[i] <= Z
                if W[i] == 0 and free[i]:
                    assert not B1[i] & Z


@pytest.mark.parametrize("n", [3, 4, 5])
def test_example3_requester_exposure_sets(n):
    """Example 3 (requester design): W_i = e_1 forces Z = 1 on B_1(i); W = * on B_2(i) forces
    Z = 0 there. On every graph and every W."""
    for B1, B2 in balls(n):
        for W in itertools.product((0, 1), repeat=n):
            Z = set().union(*(B1[i] for i in range(n) if W[i]))
            for i in range(n):
                if W[i]:
                    assert B1[i] <= Z
                if not any(W[j] for j in B2[i]):
                    assert not B1[i] & Z


def test_prop7_gap_every_level():
    """Prop 7 and Lemma S1, exactly, for every CRD with n <= 8: the eigenvalue theta_d of the
    Gibbs kernel on level d of the Johnson scheme (read off chi_d) has 1 - theta_1 equal to the
    paper's gap, and theta_1 = max_d theta_d. Lean has only the upper bound on the gap."""
    for n in range(2, 9):
        for k in range(1, n):
            w = frozenset(range(k))
            pts = [frozenset(c) for c in itertools.combinations(range(n), k)]
            for s1, s0 in itertools.product(range(1, k + 1), range(1, n - k + 1)):
                tot = math.comb(k, s1) * math.comb(n - k, s0) * math.comb(s1 + s0, s1)
                row = []
                for v in pts:
                    t = len(w - v)
                    ways = (
                        math.comb(k - t, s1 - t) * math.comb(n - k - t, s0 - t)
                        if t <= min(s1, s0)
                        else 0
                    )
                    row.append((v, F(ways, tot)))
                assert sum(p for _, p in row) == 1
                theta = [
                    sum(p * math.prod((i in v) - (k + i in v) for i in range(d)) for v, p in row)
                    for d in range(1, min(k, n - k) + 1)
                ]
                assert 1 - theta[0] == (F(1, k) + F(1, n - k)) / (F(1, s1) + F(1, s0))
                assert max(theta) == theta[0]


def test_prop10_exact_bandwidth_range():
    """For L = s + 2M < n the identity of Prop 10 holds for every psi iff 2L <= n + 1. Both
    sides are quadratic forms, so it is checked on the basis vectors and their pairwise sums."""
    for n in range(2, 10):
        basis = [[F(int(i == j)) for i in range(n)] for j in range(n)]
        psis = basis + [[a + b for a, b in zip(x, y)] for x in basis for y in basis]
        for s in range(1, n):
            for M in range((n - 1 - s) // 2 + 1):
                L = s + 2 * M
                holds = all(lhs == rhs for lhs, rhs in (nw_pair(n, s, M, p) for p in psis))
                assert holds == (2 * L <= n + 1), (n, s, M)


@pytest.mark.parametrize("K", [10, 30, 100])
def test_prop14_ratio_to_variance_diverges(K):
    """Prop 14 uses V/E V -> 1 and E V >= Var, not V/Var -> 1. With n = K^2 units, N_i = {i},
    psi_i = tau_i + eps_i (eps_i = +-1), tau_i = 1 on the first half and -1 on the second, and
    consecutive parts of size K, H_P/Var = K n^2/(n - K)^2 >= K, so E V/Var is unbounded."""
    n = K * K
    tau = [1 if i < n // 2 else -1 for i in range(n)]
    HP = sum(F(-sum(tau[k * K : (k + 1) * K]), n - K) ** 2 for k in range(K))
    assert sum(tau) == 0
    assert HP / F(1, n) == K * F(n, n - K) ** 2
