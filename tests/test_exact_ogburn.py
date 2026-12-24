# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-arithmetic mirror of `ExperimentLib/Papers/Ogburn/`.

Ogburn, Sofrygin, Diaz & van der Laan, "Causal inference for social network data"
(arXiv:1705.08527v6). Every check enumerates a finite law in exact rational arithmetic
(`fractions.Fraction`), except the Lemma 3 illustration, which evaluates the normal CDF in floating
point.

Conventions follow the Lean files: a law is a list of `(omega, probability)` pairs; `V_i`, `V*_i`
and `W_i` are functions of `omega`; `h_i(v, w) = P(V_i = v, W_i = w)`,
`q_i(v, w) = E[Y_i 1{V_i = v, W_i = w}]`, `h_bar` and `q_bar` are their unit averages and the
pooled regression is `m = q_bar / h_bar`.
"""

import itertools
import math
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------------------------
# finite laws and the identification functionals


def E(law, f):
    return sum(p * f(w) for w, p in law)


def Pr(law, ev):
    return sum(p for w, p in law if ev(w))


def var(law, f):
    m = E(law, f)
    return E(law, lambda w: (f(w) - m) ** 2)


def cov(law, f, g):
    mf, mg = E(law, f), E(law, g)
    return E(law, lambda w: (f(w) - mf) * (g(w) - mg))


def product_law(laws):
    out = []
    for combo in itertools.product(*laws):
        w = tuple(x for x, _ in combo)
        p = F(1)
        for _, q in combo:
            p *= q
        out.append((w, p))
    return out


COIN = [(False, F(1, 2)), (True, F(1, 2))]
SIGN = [(-1, F(1, 2)), (1, F(1, 2))]


def h_joint(law, V, W, i, v, w):
    return Pr(law, lambda o: V(i, o) == v and W(i, o) == w)


def q_joint(law, Y, V, W, i, v, w):
    return E(law, lambda o: Y(i, o) if (V(i, o) == v and W(i, o) == w) else 0)


def h_bar(law, units, V, W, v, w):
    return sum(h_joint(law, V, W, i, v, w) for i in units) / F(len(units))


def q_bar(law, units, Y, V, W, v, w):
    return sum(q_joint(law, Y, V, W, i, v, w) for i in units) / F(len(units))


def m_pool(law, units, Y, V, W, v, w):
    hb = h_bar(law, units, V, W, v, w)
    return q_bar(law, units, Y, V, W, v, w) / hb if hb else F(0)


def psi_pool(law, units, Y, V, Vs, W, vs, ws):
    return sum(
        h_bar(law, units, Vs, W, v, w) * m_pool(law, units, Y, V, W, v, w) for v in vs for w in ws
    )


def m_unit(law, Y, V, W, i, v, w):
    h = h_joint(law, V, W, i, v, w)
    return q_joint(law, Y, V, W, i, v, w) / h if h else F(0)


# ---------------------------------------------------------------------------------------------
# Eq. 2 / Eq. 3 / §4.1: the common m needs homogeneity (`pooled_counterexample`)


def test_pooled_counterexample():
    # omega = epsilon_X of unit True (a fair coin); unit False is always treated.
    law = COIN
    units = [False, True]
    V = lambda i, a: a if i else True  # noqa: E731
    Vs = lambda i, a: True  # noqa: E731
    W = lambda i, a: ()  # noqa: E731
    f = lambda i, v: (3 if i else 1) if v else 0  # noqa: E731
    Y = lambda i, a: f(i, V(i, a))  # noqa: E731
    target = E(law, lambda a: sum(f(i, Vs(i, a)) for i in units) / F(len(units)))
    assert target == 2
    assert psi_pool(law, units, Y, V, Vs, W, [False, True], [()]) == F(5, 3)
    # per-unit regressions recover the target (`gFormula`, `pooled_counterexample_unit`)
    per_unit = sum(
        h_joint(law, Vs, W, i, v, ()) * m_unit(law, Y, V, W, i, v, ())
        for i in units
        for v in [False, True]
    ) / F(len(units))
    assert per_unit == 2


def test_pooled_ok_under_homogeneity():
    # same design, homogeneous outcome f(v) = 2 v: pooled and causal agree (`gFormula_pooled`)
    law = COIN
    units = [False, True]
    V = lambda i, a: a if i else True  # noqa: E731
    Vs = lambda i, a: True  # noqa: E731
    W = lambda i, a: ()  # noqa: E731
    Y = lambda i, a: 2 if V(i, a) else 0  # noqa: E731
    assert psi_pool(law, units, Y, V, Vs, W, [False, True], [()]) == 2


# ---------------------------------------------------------------------------------------------
# (A1) is needed (`gFormula_ne_of_shared_latent`)


def test_a1_counterexample():
    law = [((False, False), F(1, 2)), ((True, True), F(1, 2))]  # eps_Y = eps_X
    Y = lambda i, o: 1 if o[1] else 0  # noqa: E731
    V = lambda i, o: o[0]  # noqa: E731
    W = lambda i, o: ()  # noqa: E731
    assert E(law, lambda o: Y(0, o)) == F(1, 2)  # no treatment effect: E[Y*] = E[eps_Y]
    assert m_unit(law, Y, V, W, 0, True, ()) == 1


# ---------------------------------------------------------------------------------------------
# Eq. 5: the influence function and the printed clever covariate


def eif_mean(law, units, Y, V, Vs, W, mprime, H, psi):
    return E(
        law,
        lambda o: (
            sum(
                mprime(Vs(i, o), W(i, o)) - psi + H(i, o) * (Y(i, o) - mprime(V(i, o), W(i, o)))
                for i in units
            )
            / F(len(units))
        ),
    )


def test_printed_clever_counterexample():
    law = COIN
    units = [0]
    V = lambda i, a: a  # noqa: E731
    Vs = lambda i, a: True  # noqa: E731
    W = lambda i, a: ()  # noqa: E731
    Y = lambda i, a: 1 if a else 0  # noqa: E731
    vs, ws = [False, True], [()]
    psi = psi_pool(law, units, Y, V, Vs, W, vs, ws)
    assert psi == 1
    hb = lambda VV, v, w: h_bar(law, units, VV, W, v, w)  # noqa: E731
    mprime = lambda v, w: 1  # noqa: E731
    clever = lambda i, o: hb(Vs, V(i, o), W(i, o)) / hb(V, V(i, o), W(i, o))  # noqa: E731
    printed = lambda i, o: hb(Vs, Vs(i, o), W(i, o)) / hb(V, V(i, o), W(i, o))  # noqa: E731
    assert eif_mean(law, units, Y, V, Vs, W, mprime, clever, psi) == 0
    assert eif_mean(law, units, Y, V, Vs, W, mprime, printed, psi) == -1


@pytest.mark.parametrize("seed", range(20))
def test_E_eif_identity(seed):
    rng = random.Random(seed)
    omegas = list(range(6))
    weights = [rng.randint(1, 9) for _ in omegas]
    law = [(o, F(wt, sum(weights))) for o, wt in zip(omegas, weights)]
    units = [0, 1, 2]
    vs, ws = [0, 1], [0, 1]
    tbl = {k: {(i, o): rng.choice(vs) for i in units for o in omegas} for k in ("V", "Vs", "W")}
    ytbl = {(i, o): F(rng.randint(-5, 5)) for i in units for o in omegas}
    V = lambda i, o: tbl["V"][(i, o)]  # noqa: E731
    Vs = lambda i, o: tbl["Vs"][(i, o)]  # noqa: E731
    W = lambda i, o: tbl["W"][(i, o)]  # noqa: E731
    Y = lambda i, o: ytbl[(i, o)]  # noqa: E731
    mp = {(v, w): F(rng.randint(-3, 3)) for v in vs for w in ws}
    Hc = {(v, w): F(rng.randint(-3, 3)) for v in vs for w in ws}
    psi = F(rng.randint(-3, 3))
    lhs = eif_mean(
        law, units, Y, V, Vs, W, lambda v, w: mp[(v, w)], lambda i, o: Hc[(V(i, o), W(i, o))], psi
    )
    rhs = (
        sum(h_bar(law, units, Vs, W, v, w) * mp[(v, w)] for v in vs for w in ws)
        - psi
        + sum(
            Hc[(v, w)]
            * (q_bar(law, units, Y, V, W, v, w) - h_bar(law, units, V, W, v, w) * mp[(v, w)])
            for v in vs
            for w in ws
        )
    )
    assert lhs == rhs
    # double robustness in h: with the true clever covariate the mean is psi_pool - psi
    clever = {
        (v, w): (h_bar(law, units, Vs, W, v, w) / h_bar(law, units, V, W, v, w))
        if h_bar(law, units, V, W, v, w)
        else F(0)
        for v in vs
        for w in ws
    }
    positive = all(
        h_bar(law, units, V, W, v, w) > 0
        for v in vs
        for w in ws
        if h_bar(law, units, Vs, W, v, w) > 0
    )
    if positive:
        dr = eif_mean(
            law,
            units,
            Y,
            V,
            Vs,
            W,
            lambda v, w: mp[(v, w)],
            lambda i, o: clever[(V(i, o), W(i, o))],
            psi,
        )
        assert dr == psi_pool(law, units, Y, V, Vs, W, vs, ws) - psi


# ---------------------------------------------------------------------------------------------
# Lemma 1: telescoping summands on the cycle (`telescope_clt_counterexample`)


@pytest.mark.parametrize("n", [3, 4, 5, 6, 8])
def test_lemma1_counterexample(n):
    law = product_law([SIGN] * n)

    def U(k, w):
        return w[k] - w[(k + 1) % n] + (w[0] if k == 0 else 0)

    total = lambda w: sum(U(k, w) for k in range(n))  # noqa: E731
    assert all(total(w) == w[0] for w, _ in law)
    assert all(abs(U(k, w)) <= 3 for k in range(n) for w, _ in law)
    assert all(E(law, lambda w, k=k: U(k, w)) == 0 for k in range(n))
    assert var(law, total) == 1
    assert Pr(law, lambda w: total(w) <= F(-1, 2)) == F(1, 2)
    # U_k depends on signs within one hop; dependency neighbourhoods B_2(k) have 5 <= 9 units
    # and K^2/n = 4/n -> 0, yet the standardized sum is a single sign.


def test_c5_ball_two():
    n = 5
    nbr = lambda i: {(i - 1) % n, (i + 1) % n}  # noqa: E731
    ball1 = {0} | nbr(0)
    ball2 = set().union(*({j} | nbr(j) for j in ball1))
    K = len(ball1)  # the paper's K counts the unit (A_ii = 1)
    assert K == 3 and len(ball2) == 5 <= K**2  # though 5 > 2^2, the number of ties squared


def test_phi_neg_half():
    phi = 0.5 * (1 + math.erf(-0.5 / math.sqrt(2)))
    assert 0 < phi < 0.5


# ---------------------------------------------------------------------------------------------
# Radius four: stochastic intervention and latent dependence on the path 0-1-2-3-4


def path5_cnbhd(i):
    return [j for j in range(5) if abs(i - j) <= 1]


def test_radius_counterexample():
    law = product_law([COIN] * 5)
    bit = lambda b: 1 if b else 0  # noqa: E731

    def fC(i, w):
        return sum(F(bit(w[l]), 3) for k in path5_cnbhd(i) for l in path5_cnbhd(k))

    assert cov(law, lambda w: fC(0, w), lambda w: fC(4, w)) == F(1, 36)


def test_latent_radius_counterexample():
    law = product_law([COIN] * 5)
    idx = [0, 1, 2, 1, 4]
    C = lambda j, w: 1 if w[idx[j]] else 0  # noqa: E731
    Wsum = lambda i, w: sum(C(l, w) for l in path5_cnbhd(i))  # noqa: E731
    assert cov(law, lambda w: Wsum(0, w), lambda w: Wsum(4, w)) == F(1, 4)
    # units sharing an error are within two hops
    for i in range(5):
        for j in range(5):
            if idx[i] == idx[j]:
                assert abs(i - j) <= 2


# ---------------------------------------------------------------------------------------------
# (A2b)/(A3b): pairwise independence without a CLT (`farPairIndep_counterexample`)


@pytest.mark.parametrize("k", [2, 3, 4])
def test_subset_products(k):
    law = product_law([SIGN] * k)
    subsets = [S for r in range(1, k + 1) for S in itertools.combinations(range(k), r)]

    def eps(S, w):
        out = 1
        for i in S:
            out *= w[i]
        return out

    for S in subsets:
        assert E(law, lambda w, S=S: eps(S, w)) == 0
        assert Pr(law, lambda w, S=S: eps(S, w) == 1) == F(1, 2)
    for S, T in itertools.combinations(subsets, 2):
        for a in (-1, 1):
            for b in (-1, 1):
                joint = Pr(law, lambda w, S=S, T=T: eps(S, w) == a and eps(T, w) == b)
                assert joint == F(1, 4)
    total = lambda w: sum(eps(S, w) for S in subsets)  # noqa: E731
    for w, _ in law:
        assert total(w) == (2**k - 1 if all(x == 1 for x in w) else -1)
    assert E(law, total) == 0
    assert E(law, lambda w: total(w) ** 2) == 2**k - 1
    if k >= 3:
        # standardized value is -1/sqrt(2^k - 1) > -1/2, or positive
        assert Pr(law, lambda w: total(w) < 0 and 4 * total(w) ** 2 >= 2**k - 1) == 0


def test_a2b_printed_vacuous():
    # all units share one coin: Var of the sample mean is 1/4 for every n
    for n in (2, 5, 10):
        assert var(COIN, lambda b: sum(1 if b else 0 for _ in range(n)) / F(n)) == F(1, 4)


# ---------------------------------------------------------------------------------------------
# Variance bounds (`var_sum_le_dep`, `var_sum_le_ball`)


@pytest.mark.parametrize("seed", range(10))
def test_var_sum_le_ball(seed):
    rng = random.Random(seed)
    n = 5
    law = product_law([SIGN] * n)
    coef = [[F(rng.randint(-2, 2)) for _ in range(3)] for _ in range(n)]

    def U(k, w):
        return sum(c * w[(k + d - 1) % n] for c, d in zip(coef[k], range(3)))

    B = max(abs(U(k, w)) for k in range(n) for w, _ in law)
    v = var(law, lambda w: sum(U(k, w) for k in range(n)))
    # radius-one dependence on the cycle: |B_2(i)| = 5, so Var <= B^2 * n * 5 <= B^2 n (K+1)^2
    assert v <= B**2 * n * 5 <= B**2 * n * 9


# ---------------------------------------------------------------------------------------------
# TMLE steps 3-5 (`tmle_exists_unique`, `witness_tmle`)


def tmle_score(H, Y, off, eps):
    # Lean's `tmleScore`: ∑ Hᵢ (Yᵢ − σ(lᵢ + ε))
    return sum(h * (y - 1 / (1 + math.exp(-(o + eps)))) for h, y, o in zip(H, Y, off))


def test_tmle_root():
    assert tmle_score([1, 1], [0, 1], [0, 0], 0.0) == 0
    # strictly decreasing in eps
    assert tmle_score([1, 1], [0, 1], [0, 0], -1) > 0 > tmle_score([1, 1], [0, 1], [0, 0], 1)
    # degenerate weighted outcomes (all Y = 1): no finite root
    assert all(tmle_score([1, 1], [1, 1], [0, 0], e) > 0 for e in (-10, 0, 10, 30))


# ---------------------------------------------------------------------------------------------
# Lemma 3: conditional vs marginal standardization (illustration, floating point)


def test_lemma3_scale_mixture():
    # Given C, Z | C ~ N(0, s_C^2) with s_C in {1, 3} equally likely. Standardizing by s_C gives
    # exactly N(0, 1); standardizing by the marginal sd sqrt(5) gives a scale mixture.
    Phi = lambda x: 0.5 * (1 + math.erf(x / math.sqrt(2)))  # noqa: E731
    sd = math.sqrt((1 + 9) / 2)
    x = 0.5
    mixture = 0.5 * Phi(x * sd / 1) + 0.5 * Phi(x * sd / 3)
    assert abs(mixture - Phi(x)) > 0.01


# ---------------------------------------------------------------------------------------------
# Graph balls (`card_ball_le`, `mem_ball_two_iff`)


def random_graph(rng, n, p):
    nbrs = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < p:
                nbrs[i].add(j)
                nbrs[j].add(i)
    return nbrs


def ball(nbrs, r, v):
    # Graph.ball: B_0(v) = {v}, B_{r+1}(v) = union of closed neighbourhoods over B_r(v)
    out = {v}
    for _ in range(r):
        out = set().union(*({u} | nbrs[u] for u in out))
    return out


@pytest.mark.parametrize("seed", range(30))
def test_card_ball_le(seed):
    rng = random.Random(seed)
    n = rng.randint(1, 9)
    nbrs = random_graph(rng, n, rng.random())
    delta = max(len(x) for x in nbrs)
    for r in range(5):
        for v in range(n):
            assert len(ball(nbrs, r, v)) <= (delta + 1) ** r


@pytest.mark.parametrize("seed", range(30))
def test_mem_ball_two_iff(seed):
    rng = random.Random(seed)
    n = rng.randint(1, 9)
    nbrs = random_graph(rng, n, rng.random())
    cn = [{i} | nbrs[i] for i in range(n)]
    for i in range(n):
        two = {j for j in range(n) if any(j in cn[k] for k in cn[i])}
        assert ball(nbrs, 2, i) == two
        # and it is the set of units within graph distance two
        dist = {i: 0}
        frontier = [i]
        while frontier:
            nxt = []
            for u in frontier:
                for x in nbrs[u]:
                    if x not in dist:
                        dist[x] = dist[u] + 1
                        nxt.append(x)
            frontier = nxt
        assert two == {j for j, d in dist.items() if d <= 2}


# ---------------------------------------------------------------------------------------------
# (A3b) in joint form for the latent law (`latent_indep_of_far`)


def test_latent_A3b_joint():
    law = product_law([COIN] * 5)
    idx = [0, 1, 2, 1, 4]
    C = lambda j, w: w[idx[j]]  # noqa: E731
    near = lambda i, j: abs(i - j) <= 2  # noqa: E731  (B_2 on the path)
    subsets = [S for r in range(1, 6) for S in itertools.combinations(range(5), r)]
    checked = 0
    for I in subsets:
        for J in subsets:
            if any(near(i, j) for i in I for j in J):
                continue
            blockI = lambda w, I=I: tuple(C(i, w) for i in I)  # noqa: E731
            blockJ = lambda w, J=J: tuple(C(j, w) for j in J)  # noqa: E731
            for a in itertools.product([False, True], repeat=len(I)):
                for b in itertools.product([False, True], repeat=len(J)):
                    pa = Pr(law, lambda w, a=a, f=blockI: f(w) == a)
                    pb = Pr(law, lambda w, b=b, f=blockJ: f(w) == b)
                    pab = Pr(law, lambda w, a=a, b=b, f=blockI, g=blockJ: f(w) == a and g(w) == b)
                    assert pab == pa * pb
            checked += 1
    assert checked > 0


# ---------------------------------------------------------------------------------------------
# Pooled identification under homogeneity (`gFormula_pooled`, `psiPool_eq_causal`) and double
# robustness in m (`eif_doubleRobust_m`)


def random_block_instance(rng, n_units=3):
    # a-block: random law on 5 points; b-block: i.i.d. outcome errors, so the means agree
    wa = [rng.randint(1, 9) for _ in range(5)]
    PA = [(a, F(x, sum(wa))) for a, x in enumerate(wa)]
    PY = product_law([[(0, F(1, 3)), (1, F(2, 3))]] * n_units)
    law = [((a, b), pa * pb) for a, pa in PA for b, pb in PY]
    units = list(range(n_units))
    vs, ws = [0, 1], [0, 1]
    Vt = {(i, a): rng.choice(vs) for i in units for a in range(5)}
    Vst = {(i, a): rng.choice(vs) for i in units for a in range(5)}
    Wt = {(i, a): rng.choice(ws) for i in units for a in range(5)}
    base = {(v, w): F(rng.randint(-4, 4)) for v in vs for w in ws}
    shift = {i: F(rng.randint(-2, 2)) for i in units}

    # unit-specific f with equal means: f_i(v, w, b) = base(v, w) + shift_i (b - 2/3)
    def f(i, v, w, b):
        return base[(v, w)] + shift[i] * (b - F(2, 3))

    V = lambda i, o: Vt[(i, o[0])]  # noqa: E731
    Vs = lambda i, o: Vst[(i, o[0])]  # noqa: E731
    W = lambda i, o: Wt[(i, o[0])]  # noqa: E731
    Y = lambda i, o: f(i, V(i, o), W(i, o), o[1][i])  # noqa: E731
    Ystar = lambda i, o: f(i, Vs(i, o), W(i, o), o[1][i])  # noqa: E731
    return law, units, vs, ws, V, Vs, W, Y, Ystar


@pytest.mark.parametrize("seed", range(25))
def test_gFormula_pooled(seed):
    rng = random.Random(seed)
    law, units, vs, ws, V, Vs, W, Y, Ystar = random_block_instance(rng)
    positive = all(
        h_bar(law, units, V, W, v, w) > 0
        for i in units
        for v in vs
        for w in ws
        if h_joint(law, Vs, W, i, v, w) > 0
    )
    target = E(law, lambda o: sum(Ystar(i, o) for i in units) / F(len(units)))
    psi = psi_pool(law, units, Y, V, Vs, W, vs, ws)
    if positive:
        assert psi == target
    # eif_doubleRobust_m: with m = m_pool, any weight, mean zero at psi_pool (no positivity)
    Hc = {(v, w): F(rng.randint(-3, 3)) for v in vs for w in ws}
    mp = lambda v, w: m_pool(law, units, Y, V, W, v, w)  # noqa: E731
    assert eif_mean(law, units, Y, V, Vs, W, mp, lambda i, o: Hc[(V(i, o), W(i, o))], psi) == 0


# ---------------------------------------------------------------------------------------------
# Interventions: static, dynamic, stochastic and on ties (`ogburn_identification`)


def sem_identification_check(intervention):
    """Three units on a path 0-1-2 with i.i.d. binary C, X and Y errors.

    W_i = (C_i, sum of neighbours' C); V_i = (X_i, sum of neighbours' X); the treatment and outcome
    equations depend on the unit. `intervention(i, C, X, z)` returns V*_i; z is the intervention's
    own randomization, a fair coin per unit. Returns (E[mean Y*], per-unit g-formula).
    """
    n = 3
    nb = [[1], [0, 2], [1]]
    eC = product_law([COIN] * n)
    eX = product_law([[(0, F(1, 4)), (1, F(1, 2)), (2, F(1, 4))]] * n)
    eZ = product_law([COIN] * n)
    eY = product_law([[(0, F(1, 2)), (1, F(1, 2))]] * n)
    law = [((c, x, z), pc * px * pz) for c, pc in eC for x, px in eX for z, pz in eZ]
    law_y = eY

    def Wf(i, c):
        return (int(c[i]), sum(int(c[j]) for j in nb[i]))

    def Xf(i, c, ex):
        # P(X_i = 1 | C) is 3/4 or 1/4 by C_i, so every V has positive probability given W
        return int(ex[i] > int(c[i]))

    def Vf(i, x):
        return (x[i], sum(x[j] for j in nb[i]))

    def fY(i, v, w, ey):
        return F(1 + i) * v[0] + F(1, 2) * v[1] + w[0] + F(w[1], 3) + ey[i]

    def obs(a):
        c, ex, z = a
        x = tuple(Xf(i, c, ex) for i in range(n))
        return c, x, z

    target = sum(
        pa
        * pb
        * sum(fY(i, intervention(i, obs(a)[0], obs(a)[1], a[2]), Wf(i, a[0]), b) for i in range(n))
        / F(n)
        for a, pa in law
        for b, pb in law_y
    )
    gform = F(0)
    for i in range(n):
        cells = {}
        for a, pa in law:
            c, x, z = obs(a)
            key = (Vf(i, x), Wf(i, c))
            cells.setdefault(key, [F(0), F(0)])
            cells[key][0] += pa
            cells[key][1] += pa * E(law_y, lambda b: fY(i, key[0], key[1], b))
        hstar = {}
        for a, pa in law:
            c, x, z = obs(a)
            key = (intervention(i, c, x, z), Wf(i, c))
            hstar[key] = hstar.get(key, F(0)) + pa
        for key, ph in hstar.items():
            assert key in cells and cells[key][0] > 0  # positivity
            gform += ph * cells[key][1] / cells[key][0]
    return target, gform / n


def test_static_intervention():
    t, g = sem_identification_check(lambda i, c, x, z: ((1, 0, 1)[i], [1, 2, 1][i]))
    assert t == g


def test_dynamic_intervention():
    nb = [[1], [0, 2], [1]]

    def dyn(i, c, x, z):
        xs = tuple(int(ci) for ci in c)  # treat the units with C = 1
        return (xs[i], sum(xs[j] for j in nb[i]))

    t, g = sem_identification_check(dyn)
    assert t == g


def test_stochastic_intervention():
    nb = [[1], [0, 2], [1]]

    def sto(i, c, x, z):
        xs = tuple(int(c[k] or z[k]) for k in range(3))  # X*_k ~ Bernoulli by C and coin z
        return (xs[i], sum(xs[j] for j in nb[i]))

    t, g = sem_identification_check(sto)
    assert t == g


def test_tie_intervention():
    nb_star = [[], [2], [1]]  # remove the tie 0-1, keep natural treatments

    def tie(i, c, x, z):
        return (x[i], sum(x[j] for j in nb_star[i]))

    t, g = sem_identification_check(tie)
    assert t == g


def test_random_tie_intervention():
    def rtie(i, c, x, z):
        nb_star = [[1], [0, 2], [1]] if z[0] else [[], [2], [1]]
        return (x[i], sum(x[j] for j in nb_star[i]))

    t, g = sem_identification_check(rtie)
    assert t == g


# ---------------------------------------------------------------------------------------------
# The identification witness (`witness_identification`, `witness_identification_pooled`)


def test_witness_identification():
    corr = [((a, b), F(3, 8) if a == b else F(1, 8)) for a in (False, True) for b in (False, True)]
    law = [((a, b), pa * pb) for a, pa in corr for b, pb in corr]
    units = [False, True]
    err = lambda i, x: x[1] if i else x[0]  # noqa: E731
    bit = lambda b: 1 if b else 0  # noqa: E731
    V = lambda i, o: (err(i, o[0]), err(not i, o[0]))  # noqa: E731
    Vs = lambda i, o: (True, True)  # noqa: E731
    W = lambda i, o: ()  # noqa: E731
    f = lambda i, v, b: bit(v[0]) + F(bit(v[1]), 2) + bit(err(i, b))  # noqa: E731
    Y = lambda i, o: f(i, V(i, o), o[1])  # noqa: E731
    # dependence inside the block
    assert E(corr, lambda x: bit(x[0]) * bit(x[1])) == F(3, 8) != F(1, 4)
    vals = [(a, b) for a in (False, True) for b in (False, True)]
    for i in units:
        for v in vals:
            assert h_joint(law, V, W, i, v, ()) > 0
    # homogeneity of the outcome means
    for v in vals:
        assert E(corr, lambda b, v=v: f(False, v, b)) == E(corr, lambda b, v=v: f(True, v, b))
    target = E(law, lambda o: sum(f(i, Vs(i, o), o[1]) for i in units) / F(2))
    assert target == psi_pool(law, units, Y, V, Vs, W, vals, [()]) == 2


# ---------------------------------------------------------------------------------------------
# Variance of a sum with radius-r dependence (`var_sum_eq_ball`)


@pytest.mark.parametrize("seed", range(15))
def test_var_sum_eq_ball(seed):
    rng = random.Random(seed)
    n = rng.randint(2, 6)
    nbrs = random_graph(rng, n, 0.4)
    r = 1
    law = product_law([SIGN] * n)
    terms = []
    for i in range(n):
        B = sorted(ball(nbrs, r, i))
        S = rng.sample(B, rng.randint(1, len(B)))
        terms.append((F(rng.randint(-3, 3)), S, F(rng.randint(-2, 2))))

    def U(i, w):
        c, S, d = terms[i]
        out = c
        for k in S:
            out *= w[k]
        return out + d * w[i]

    lhs = var(law, lambda w: sum(U(i, w) for i in range(n)))
    rhs = sum(
        cov(law, lambda w, i=i: U(i, w), lambda w, j=j: U(j, w))
        for i in range(n)
        for j in ball(nbrs, 2 * r, i)
    )
    assert lhs == rhs


# ---------------------------------------------------------------------------------------------
# TMLE solves the influence-function equation (`tmle_solves_eif`, `tmle_one_step`)


def sigmoid(x):
    return 1 / (1 + math.exp(-x))


def lean_score(H, Y, offset, eps):
    # `tmleScore H Y l ε = ∑ Hᵢ (Yᵢ − σ(lᵢ + ε))`: H weights the likelihood
    return sum(h * (y - sigmoid(o + eps)) for h, y, o in zip(H, Y, offset))


def tmle_root(H, Y, offset):
    lo, hi = -50.0, 50.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if lean_score(H, Y, offset, mid) > 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


@pytest.mark.parametrize("seed", range(10))
def test_tmle_solves_eif_and_one_step(seed):
    rng = random.Random(seed)
    n = 6
    H = [rng.uniform(0.1, 3) for _ in range(n)]
    Y = [rng.uniform(0.05, 0.95) for _ in range(n)]
    offset = [rng.uniform(-2, 2) for _ in range(n)]
    ls = [rng.uniform(-2, 2) for _ in range(n)]
    eps = tmle_root(H, Y, offset)
    assert abs(lean_score(H, Y, offset, eps)) < 1e-9
    psi = sum(sigmoid(x + eps) for x in ls) / n
    ee = (
        sum(sigmoid(ls[i] + eps) - psi + H[i] * (Y[i] - sigmoid(offset[i] + eps)) for i in range(n))
        / n
    )
    assert abs(ee) < 1e-9
    # a second fluctuation from the updated offsets has its root at 0
    updated = [x + eps for x in offset]
    assert abs(tmle_root(H, Y, updated)) < 1e-9
    assert lean_score(H, Y, updated, -0.1) > 0 > lean_score(H, Y, updated, 0.1)


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))


# ---------------------------------------------------------------------------------------------
# Theorem 1 is false under (A2), (A3): the rook's graph with leaves (`rook_counterexample`)


def hop_ball(adj, i, r):
    s = {i}
    for _ in range(r):
        s |= {v for u in s for v in adj[u]}
    return s


def rook_with_leaves(D):
    core = list(itertools.product(range(D), repeat=2))
    adj = [
        {k for k, q in enumerate(core) if q != p and (p[0] == q[0] or p[1] == q[1])} for p in core
    ]
    idx = [None] * len(core)  # the latent coin each covariate reads; the core shares one
    for k in range(len(core)):
        for _ in range(D):
            adj[k].add(len(adj))
            idx.append(len(adj))
            adj.append({k})
    return adj, idx


def rook_W(adj, C):
    return [int(any(C[j] for j in adj[i])) for i in range(len(adj))]


@pytest.mark.parametrize("D", [1, 2, 3, 5, 8])
def test_rook_network_and_assumptions(D):
    adj, idx = rook_with_leaves(D)
    n = len(adj)
    K = 1 + max(map(len, adj))
    assert n == D**2 + D**3 and K <= 3 * D
    assert F(K**2, n) <= F(9, 1 + D)
    closed = [adj[i] | {i} for i in range(n)]
    for i in range(n):
        two = hop_ball(adj, i, 2)
        for j in range(n):
            if idx[i] == idx[j]:
                assert j in two  # joint (A3b): a coin is shared only within two hops
                if j not in closed[i]:  # printed (A3b): never exactly one mutual contact
                    assert len(closed[i] & closed[j]) != 1


def test_rook_average_follows_shared_bit():
    """Exact over all latent coins for D = 2 (512 points)."""
    D = 2
    adj, idx = rook_with_leaves(D)
    coins = sorted({x for x in idx if x is not None})
    psi, bound = F(0), F(1, 2 * (1 + D))
    m = {0: F(1, 4), 1: F(3, 4)}
    pts = list(itertools.product([0, 1], repeat=len(coins) + 1))
    for U, *own in pts:
        val = dict(zip(coins, own, strict=True))
        C = [U if x is None else val[x] for x in idx]
        avg = sum(m[w] for w in rook_W(adj, C)) / F(len(adj))
        assert abs(avg - m[U]) <= bound
        psi += avg / len(pts)
    assert abs(psi - F(1, 2)) <= bound


def test_rook_nuisances_and_identification():
    """Every error is enumerated for D = 1 (one core unit, one leaf)."""
    adj, _ = rook_with_leaves(1)
    units = [0, 1]
    law = product_law([[(b, F(1, 2)) for b in (0, 1)]] * 8)
    V = lambda i, o: o[2 + i]  # noqa: E731
    Vs = lambda i, o: 1  # noqa: E731
    W = lambda i, o: rook_W(adj, o[:2])[i]  # noqa: E731

    def Y(i, o):
        a, b = o[4 + 2 * i], o[5 + 2 * i]
        return F(int(a or b) if W(i, o) else int(a and b))

    for v in (0, 1):
        for w in (0, 1):
            assert m_pool(law, units, Y, V, W, v, w) == F(1, 4) + F(w, 2)
            assert h_bar(law, units, Vs, W, v, w) / h_bar(law, units, V, W, v, w) == 2 * v
    psi = psi_pool(law, units, Y, V, Vs, W, (0, 1), (0, 1))
    assert psi == E(law, lambda o: (Y(0, o) + Y(1, o)) / 2)  # Y does not depend on X


def test_rook_estimator_simulated():
    """One floating-point draw for each U at D = 20 (n = 8400): the estimator is near 1/4 + U/2."""
    rng = random.Random(1)
    adj, idx = rook_with_leaves(20)
    n = len(adj)
    for U in (0, 1):
        C = [U if x is None else rng.getrandbits(1) for x in idx]
        W = rook_W(adj, C)
        est = 0.0
        for w in W:
            x, a, b = (rng.getrandbits(1) for _ in range(3))
            y = (a | b) if w else (a & b)
            est += 0.25 + w / 2 + 2 * x * (y - 0.25 - w / 2)
        assert abs(est / n - (0.25 + U / 2)) < 1 / 16  # and psi_n is within 1/42 of 1/2


# ---------------------------------------------------------------------------------------------
# §3.4: equal degrees and the rate sqrt(n) (`clique_rate_counterexample`)


@pytest.mark.parametrize("K,groups", [(2, 2), (3, 3), (2, 4)])
def test_clique_rate(K, groups):
    n = K * groups
    law = product_law([[(0, F(1, 2)), (1, F(1, 2))]] * n)
    v = var(law, lambda w: F(sum(w), n))
    assert v == F(1, 4 * n)
    assert F(n, K**2) * v == F(1, 4 * K**2)


# ---------------------------------------------------------------------------------------------
# §3.5: the plug-in variance with psi_hat for psi_n (`plugIn_counterexample`)


@pytest.mark.parametrize("N", [1, 2, 3])
def test_plug_in_variance(N):
    n = 4 * N
    adj = [set() for _ in range(2 * N)]
    for k in range(N):
        a = 2 * N + 2 * k
        adj += [{a + 1}, {a}]
    law = product_law([[(0, F(1, 2)), (1, F(1, 2))]] * n)
    Y = lambda i, w: (F(3, 4) if adj[i] else F(0)) + F(w[i], 4)  # noqa: E731
    mean = lambda w: sum(Y(i, w) for i in range(n)) / n  # noqa: E731
    assert n * var(law, mean) == F(1, 64)
    balls = [hop_ball(adj, i, 2) for i in range(n)]
    for w, _ in law:
        t = mean(w)
        f = [Y(i, w) - t for i in range(n)]
        assert F(1, n) * sum(f[i] * f[j] for i in range(n) for j in balls[i]) >= F(1, 12)


def plug_in_ratio(adj, mu, centre):
    """E[sum of f_i f_j over pairs within two hops] / Var(sum Y), Y_i ~ Bern(mu_i) independent."""
    n = len(adj)
    true = sum(x * (1 - x) for x in mu)
    gap = [mu[i] - centre[i] for i in range(n)]
    return (true + sum(gap[i] * gap[j] for i in range(n) for j in hop_ball(adj, i, 2))) / true


def test_plug_in_ratios():
    pairs = [set() for _ in range(4)] + [{5}, {4}, {7}, {6}]
    mu = [F(1, 4)] * 4 + [F(3, 4)] * 4
    assert plug_in_ratio(pairs, mu, [F(1, 2)] * 8) == F(3, 2)
    assert plug_in_ratio(pairs, mu, mu) == 1  # centring each unit, as the appendix's f_C does
    L = 15
    comb = [{(i - 1) % L, (i + 1) % L} for i in range(L)]
    for i in range(0, L, 3):
        comb[i].add(len(comb))
        comb.append({i})
    mu = [F(19, 20) if len(a) == 3 else F(1, 20) for a in comb]
    psi = sum(mu) / len(mu)
    assert plug_in_ratio(comb, mu, [psi] * len(mu)) == F(-253, 152)


# ---------------------------------------------------------------------------------------------
# The appendix under (A3b): radius four (`latent_pairs_counterexample`, `var_sum_eq_ball_four`)


def test_latent_pairs():
    law = product_law([COIN] * 5)
    idx = [0, 1, 2, 1, 4]
    W = [lambda w, i=i: sum(int(w[idx[j]]) for j in range(5) if abs(i - j) <= 1) for i in range(5)]
    total = var(law, lambda w: sum(f(w) for f in W))
    pairs = {(i, j): cov(law, W[i], W[j]) for i in range(5) for j in range(5)}
    assert total == F(53, 4)
    assert sum(c for (i, j), c in pairs.items() if abs(i - j) <= 2) == F(47, 4)
    assert sum(c for (i, j), c in pairs.items() if abs(i - j) <= 4) == total


# ---------------------------------------------------------------------------------------------
# Common m with degree-dependent equations (`degree_pooled_counterexample`)


def test_degree_pooled_counterexample():
    law = product_law([COIN] * 3)
    units, K = [0, 1, 2], [2, 2, 1]
    V = lambda i, o: int(o[i]) if K[i] == 2 else 1  # noqa: E731
    Vs = lambda i, o: 1  # noqa: E731
    W = lambda i, o: 0  # noqa: E731
    effect = {2: F(3), 1: F(1)}
    Y = lambda i, o: effect[K[i]] * V(i, o)  # noqa: E731
    assert sum(effect[k] for k in K) / 3 == F(7, 3)
    assert psi_pool(law, units, Y, V, Vs, W, (0, 1), (0,)) == 2


# ---------------------------------------------------------------------------------------------
# TMLE step 2 with a random V*


def test_tmle_step2_single_draw():
    """One random V* per unit adds q(1-q)/n that D_n, which averages over V*, does not have."""
    q = F(1, 3)
    draw = [(1, q), (0, 1 - q)]
    law = product_law([draw] * 3)
    assert 3 * var(law, lambda w: F(sum(w), 3)) == q * (1 - q)


# ---------------------------------------------------------------------------------------------
# Eq. (6) and §4.3: X*_j = f_X(s*_CX,j(C), eps_X,j) (`summaryIntervention`, `covTieIntervention`)


def test_eq6_identification():
    """Units 0-1 tied, 2 alone. f_X(w, e) = 1{e > w}, s*_CX,j(C) = 1 - C_j, s*_X,i(x) = 1 - x_i.

    The counterfactual uses the same eps_X as the data; the per-unit g-formula still holds.
    """
    eX = [(0, F(1, 4)), (1, F(1, 2)), (2, F(1, 4))]
    law = [((c, x), p * q) for c, p in product_law([COIN] * 3) for x, q in product_law([eX] * 3)]
    nb = [[1], [0], []]

    def Wf(i, o):
        return int(o[0][i])

    def Vf(i, o):
        return int(o[1][i] > Wf(i, o))

    def Vs(i, o):
        return 1 - int(o[1][i] > 1 - Wf(i, o))

    def mu(i, v, w):
        return F(1 + len(nb[i])) * v + F(1, 2) * w + v * w

    for i in range(3):
        lhs = E(law, lambda o, i=i: mu(i, Vs(i, o), Wf(i, o)))
        Y = lambda k, o: mu(k, Vf(k, o), Wf(k, o))  # noqa: E731
        rhs = sum(
            h_joint(law, Vs, Wf, i, v, w) * m_unit(law, Y, Vf, Wf, i, v, w)
            for v in (0, 1)
            for w in (0, 1)
        )
        assert lhs == rhs
