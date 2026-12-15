# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/LuShiFangZhangDing/`.

Lu, Shi, Fang, Zhang & Ding (arXiv:2501.09844v2), design-based causal inference in bipartite
experiments. Every check enumerates the Bernoulli(p) design over the intervention units and
computes in exact rational arithmetic (`fractions.Fraction`).

Model: intervention units 0..m-1, outcome units 0..n-1 with neighbourhoods S[i] (the paper's
G_{+i}). T_i = 1{all of S[i] treated}, C_i = 1{all of S[i] control}. Paper numbering:
theorems, lemmas, propositions and remarks within sections (A, B, C in the supplement);
assumptions, examples and equations global. Examples 4 and 5 are the unit and cluster examples.
"""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------- setting


def bern(m: int, p: F) -> dict[tuple[int, ...], F]:
    return {
        z: math.prod((p if b else 1 - p) for b in z)
        for z in itertools.product((0, 1), repeat=m)
    }


def E(d, f):
    return sum(pr * f(z) for z, pr in d.items())


def Var(d, f):
    mu = E(d, f)
    return E(d, lambda z: (f(z) - mu) ** 2)


def cb(p, a):
    return p if a else 1 - p


def allA(S, a, i, z):
    return 1 if all(z[k] == a for k in S[i]) else 0


def ipw(S, p, a, i, z):
    return F(allA(S, a, i, z)) / cb(p, a) ** len(S[i])


def ht(S, p, a, y, z):
    return sum(ipw(S, p, a, i, z) * y[i] for i in range(len(S))) / len(S)


def muhat(S, p, a, y, z):
    den = ht(S, p, a, [1] * len(S), z)
    return ht(S, p, a, y, z) / den if den != 0 else F(0)


def mean(y):
    return F(sum(y), len(y))


def center(y):
    mu = mean(y)
    return [v - mu for v in y]


def lam(S, p, a):
    n = len(S)
    return [[(1 / cb(p, a)) ** len(S[i] & S[j]) - 1 for j in range(n)] for i in range(n)]


def lamT(S):
    n = len(S)
    return [[1 if S[i] & S[j] else 0 for j in range(n)] for i in range(n)]


def qf(L, x, y):
    return sum(x[i] * L[i][j] * y[j] for i in range(len(x)) for j in range(len(y)))


def vQ(S, p, x, y):
    n = len(S)
    return (qf(lam(S, p, 1), x, x) + qf(lam(S, p, 0), y, y) + 2 * qf(lamT(S), x, y)) / n**2


def vN(S, p, y1, y0):
    return vQ(S, p, center(y1), center(y0))


def vArm(S, p, a, x):
    return qf(lam(S, p, a), x, x) / len(S) ** 2


def degK(S, m, k):
    return sum(1 for s in S if k in s)


def rand_graph(rng, m, n, smax):
    return [frozenset(rng.sample(range(m), rng.randint(1, smax))) for _ in range(n)]


def rand_vec(rng, n, lo=-3, hi=3):
    return [F(rng.randint(lo, hi)) for _ in range(n)]


def has_interference(S):
    return any(len(s) >= 2 for s in S) and any(
        S[i] & S[j] for i in range(len(S)) for j in range(len(S)) if i != j
    )


def psd_exact(A) -> bool:
    """Exact PSD test for a symmetric rational matrix by symmetric Gaussian elimination."""
    A = [row[:] for row in A]
    n = len(A)
    for k in range(n):
        if A[k][k] < 0:
            return False
        if A[k][k] == 0:
            if any(A[k][j] != 0 for j in range(k, n)):
                return False
            continue
        for i in range(k + 1, n):
            f = A[i][k] / A[k][k]
            for j in range(k, n):
                A[i][j] -= f * A[k][j]
    return True


GRAPHS = []
_rng = random.Random(2501)
while len(GRAPHS) < 12:
    _m, _n = _rng.randint(2, 5), _rng.randint(2, 5)
    _S = rand_graph(_rng, _m, _n, min(3, _m))
    if has_interference(_S):
        GRAPHS.append((_m, _S))

PS = [F(1, 2), F(1, 3)]

# ---------------------------------------------------------------------------- moments (§3.1–3.3)


@pytest.mark.parametrize("m,S", GRAPHS)
@pytest.mark.parametrize("p", PS)
def test_moments(m, S, p):
    d = bern(m, p)
    n = len(S)
    for i in range(n):
        for a in (0, 1):
            assert E(d, lambda z: allA(S, a, i, z)) == cb(p, a) ** len(S[i])
            assert E(d, lambda z: ipw(S, p, a, i, z)) == 1
        for j in range(n):
            assert E(d, lambda z: allA(S, 1, i, z) * allA(S, 1, j, z)) == p ** len(S[i] | S[j])
            tc = E(d, lambda z: allA(S, 1, i, z) * allA(S, 0, j, z))
            assert tc == (0 if S[i] & S[j] else p ** len(S[i]) * (1 - p) ** len(S[j]))


@pytest.mark.parametrize("m,S", GRAPHS)
@pytest.mark.parametrize("p", PS)
def test_var_identity_eq_2(m, S, p):
    """`Var_ht_sub`, `E_ht_sub`: Var(HT1(x) - HT0(y)) = vQ(x, y); at centred outcomes = v_n."""
    rng = random.Random(len(S) * 7 + m)
    d = bern(m, p)
    for _ in range(3):
        x, y = rand_vec(rng, len(S)), rand_vec(rng, len(S))
        f = lambda z: ht(S, p, 1, x, z) - ht(S, p, 0, y, z)  # noqa: E731
        assert E(d, f) == mean(x) - mean(y)
        assert Var(d, f) == vQ(S, p, x, y)
        assert Var(d, lambda z: ht(S, p, 1, x, z)) == vArm(S, p, 1, x)


# ---------------------------------------------------------------------------- Lemma B.1, Theorem 3.1


@pytest.mark.parametrize("m,S", GRAPHS)
@pytest.mark.parametrize("p", PS)
def test_lemma_B_1(m, S, p):
    rng = random.Random(m * 31 + len(S))
    n = len(S)
    Sm = max(len(s) for s in S)
    Dm = max(degK(S, m, k) for k in range(m))
    for a in (0, 1):
        kap = (1 / cb(p, a)) ** Sm - 1
        for _ in range(3):
            x, y = rand_vec(rng, n), rand_vec(rng, n)
            A, B = max(abs(v) for v in x), max(abs(v) for v in y)
            assert abs(qf(lam(S, p, a), x, y)) <= n * kap * A * B * Sm * Dm


@pytest.mark.parametrize("m,S", GRAPHS)
def test_thm_3_1_finite(m, S):
    """`thm_3_1_finite`: Pr(|tau_hat - tau| >= eps) <= (64B²/eps² + 4)(kap1 + kap0) S D / n."""
    p = F(1, 2)
    rng = random.Random(m + 100 * len(S))
    d = bern(m, p)
    n = len(S)
    Sm = max(len(s) for s in S)
    Dm = max(degK(S, m, k) for k in range(m))
    y1, y0 = rand_vec(rng, n), rand_vec(rng, n)
    B = max(abs(v) for v in y1 + y0)
    tau = mean(y1) - mean(y0)
    kap = (2**Sm - 1) * 2
    for eps in (F(1, 2), F(1), F(2)):
        pr = sum(
            pz
            for z, pz in d.items()
            if abs(muhat(S, p, 1, y1, z) - muhat(S, p, 0, y0, z) - tau) >= eps
        )
        assert pr <= (64 * B**2 / eps**2 + 4) * kap * Sm * Dm / n


# ---------------------------------------------------------------------------- Theorem 3.3, Prop C.1


@pytest.mark.parametrize("m,S", GRAPHS)
@pytest.mark.parametrize("p", PS)
def test_thm_3_3_a_and_prop_C_1(m, S, p):
    rng = random.Random(m * 13 + len(S))
    n = len(S)
    L1, L0, LT = lam(S, p, 1), lam(S, p, 0), lamT(S)
    assert psd_exact(L1) and psd_exact(L0)
    block = [L1[i] + LT[i] for i in range(n)] + [LT[i] + L0[i] for i in range(n)]
    assert psd_exact(block)
    for _ in range(4):
        x, y = rand_vec(rng, n), rand_vec(rng, n)
        q1, q0, qt = qf(L1, x, x), qf(L0, y, y), qf(LT, x, y)
        # |qt| <= sqrt(q1 q0)  (abs_qf_lamT_le), exactly
        assert qt * qt <= q1 * q0
        vub = (math.sqrt(q1) + math.sqrt(q0)) ** 2 / n**2
        gap = 2 * (math.sqrt(q1 * q0) - qt) / n**2
        assert math.isclose(vub - float(vQ(S, p, x, y)), float(gap), abs_tol=1e-9)
        assert gap >= -1e-12


def vhatO(S, p, a, e, z):
    n = len(S)
    L = lam(S, p, a)
    return (
        sum(
            allA(S, a, i, z) * allA(S, a, j, z) * e[i] * e[j] * L[i][j]
            / cb(p, a) ** len(S[i] | S[j])
            for i in range(n)
            for j in range(n)
        )
        / n**2
    )


def vhatArm(S, p, a, y, z):
    mu = muhat(S, p, a, y, z)
    return vhatO(S, p, a, [v - mu for v in y], z)


@pytest.mark.parametrize("m,S", GRAPHS)
@pytest.mark.parametrize("p", PS)
def test_E_vhatO_and_conservative(m, S, p):
    """`E_vhatO`, `E_vhatCons_ge`: unbiased quadratic forms; 2(v1 + v0) >= v_n."""
    rng = random.Random(m * 17 + len(S))
    d = bern(m, p)
    y1, y0 = rand_vec(rng, len(S)), rand_vec(rng, len(S))
    a1, a0 = center(y1), center(y0)
    v1, v0 = vArm(S, p, 1, a1), vArm(S, p, 0, a0)
    assert E(d, lambda z: vhatO(S, p, 1, a1, z)) == v1
    assert E(d, lambda z: vhatO(S, p, 0, a0, z)) == v0
    assert 2 * (v1 + v0) >= vN(S, p, y1, y0)


# ---------------------------------------------------------------------------- findings


def example_formula(p, S, x, y, sign):
    """Examples 4-5 with cluster S[i] = {c(i)}: n^-2 p(1-p) sum_k (sum_{i in k} x/p ± y/(1-p))²."""
    n = len(S)
    ks = {k for s in S for k in s}
    tot = 0
    for k in ks:
        sx = sum(x[i] for i in range(n) if k in S[i])
        sy = sum(y[i] for i in range(n) if k in S[i])
        tot += (sx / p + sign * sy / (1 - p)) ** 2
    return p * (1 - p) * tot / n**2


@pytest.mark.parametrize("p", PS)
def test_examples_4_5_sign(p):
    rng = random.Random(45)
    for _ in range(10):
        m = rng.randint(1, 4)
        n = rng.randint(2, 6)
        S = [frozenset([rng.randrange(m)]) for _ in range(n)]
        y1, y0 = rand_vec(rng, n), rand_vec(rng, n)
        x, y = center(y1), center(y0)
        v = vN(S, p, y1, y0)
        assert v == example_formula(p, S, x, y, +1)  # corrected (plus)
        printed = example_formula(p, S, x, y, -1)
        cross = sum(
            sum(x[i] for i in range(n) if k in S[i]) * sum(y[i] for i in range(n) if k in S[i])
            for k in {k for s in S for k in s}
        )
        assert printed - v == -4 * cross / n**2


def test_example_4_counterexample():
    S = [frozenset([0]), frozenset([1])]
    p = F(1, 2)
    y = [F(1), F(-1)]
    d = bern(2, p)
    assert vN(S, p, y, y) == 2
    assert Var(d, lambda z: ht(S, p, 1, y, z) - ht(S, p, 0, y, z)) == 2
    assert example_formula(p, S, y, y, -1) == 0


def test_example_4_continued_degenerate():
    """Condition (4) holds with Y~(0) = 0, but no zeta > 0 has Y~(1) = zeta Y~(0)."""
    S = [frozenset([0]), frozenset([1])]
    p = F(1, 2)
    x, y = [F(1), F(-1)], [F(0), F(0)]
    q1, q0, qt = qf(lam(S, p, 1), x, x), qf(lam(S, p, 0), y, y), qf(lamT(S), x, y)
    assert qt == 0 and q1 * q0 == 0  # qt = sqrt(q1) sqrt(q0)
    assert any(v != 0 for v in x) and all(v == 0 for v in y)


WS = [frozenset([0]), frozenset([1, 2]), frozenset([0, 1, 2])]
WY = [F(0), F(0), F(1)]


def test_vhat_negative():
    """`vhat_neg`, `pr_vhat_neg`."""
    p = F(1, 2)
    assert has_interference(WS)
    z1 = (1, 1, 1)
    assert muhat(WS, p, 1, WY, z1) == F(4, 7)
    assert vhatArm(WS, p, 1, WY, z1) == F(-40, 441)
    d = bern(3, p)
    pr = sum(pz for z, pz in d.items() if vhatArm(WS, p, 1, WY, z) < 0)
    assert pr >= F(1, 8)


def test_vhat_never_negative_small():
    """No negative v_hat_1 with m <= 2 intervention units and n <= 2 outcome units."""
    p = F(1, 2)
    subsets = [frozenset(s) for r in (1, 2) for s in itertools.combinations(range(2), r)]
    for S in itertools.product(subsets, repeat=2):
        for y in itertools.product(range(-2, 3), repeat=2):
            for z in itertools.product((0, 1), repeat=2):
                assert vhatArm(list(S), p, 1, [F(v) for v in y], z) >= 0


def test_lamT_not_psd():
    S = [frozenset([0]), frozenset([0, 1]), frozenset([1])]
    x = [F(1), F(-1), F(1)]
    assert qf(lamT(S), x, x) == -1
    assert not psd_exact(lamT(S))


# ---------------------------------------------------------------------------- §4 covariate adjustment


def matvec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def gram(X, L):
    n, q = len(X), len(X[0])
    return [
        [sum(X[i][a] * L[i][j] * X[j][b] for i in range(n) for j in range(n)) for b in range(q)]
        for a in range(q)
    ]


def omega(S, p, X):
    G1, G0, GT = gram(X, lam(S, p, 1)), gram(X, lam(S, p, 0)), gram(X, lamT(S))
    q = len(X[0])
    return [G1[a] + GT[a] for a in range(q)] + [GT[a] + G0[a] for a in range(q)]


def cvec(S, p, X, y1, y0):
    a, b = center(y1), center(y0)
    L1, L0, LT = lam(S, p, 1), lam(S, p, 0), lamT(S)
    n, q = len(X), len(X[0])
    u1 = [x + t for x, t in zip(matvec(L1, a), matvec(LT, b), strict=True)]
    u0 = [x + t for x, t in zip(matvec(L0, b), matvec(LT, a), strict=True)]
    return [sum(X[i][l] * u1[i] for i in range(n)) for l in range(q)] + [
        sum(X[i][l] * u0[i] for i in range(n)) for l in range(q)
    ]


def center_cols(X):
    n, q = len(X), len(X[0])
    mus = [F(sum(X[i][l] for i in range(n)), n) for l in range(q)]
    return [[X[i][l] - mus[l] for l in range(q)] for i in range(n)]


def gain(S, p, X, y1, y0, b1, b0):
    a, b = center(y1), center(y0)
    Xb1, Xb0 = matvec(X, b1), matvec(X, b0)
    adj = vQ(S, p, [u - v for u, v in zip(a, Xb1, strict=True)], [u - v for u, v in zip(b, Xb0, strict=True)])
    return vN(S, p, y1, y0) - adj


def solve(A, b):
    n = len(A)
    M = [A[i][:] + [b[i]] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return None
        M[c], M[piv] = M[piv], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [u - f * v for u, v in zip(M[r], M[c], strict=True)]
    return [M[i][n] / M[i][i] for i in range(n)]


@pytest.mark.parametrize("m,S", GRAPHS)
def test_lemma_4_1_and_optimum(m, S):
    p = F(1, 3)
    rng = random.Random(m * 101 + len(S))
    n = len(S)
    X = center_cols([[F(rng.randint(-2, 2)) for _ in range(2)] for _ in range(n)])
    y1, y0 = rand_vec(rng, n), rand_vec(rng, n)
    Om, c = omega(S, p, X), cvec(S, p, X, y1, y0)
    assert psd_exact(Om)
    for _ in range(3):
        b1, b0 = rand_vec(rng, 2, -2, 2), rand_vec(rng, 2, -2, 2)
        w = b1 + b0
        quad = sum(w[i] * Om[i][j] * w[j] for i in range(4) for j in range(4))
        lin = sum(ci * wi for ci, wi in zip(c, w, strict=True))
        assert gain(S, p, X, y1, y0, b1, b0) == (-quad + 2 * lin) / n**2  # Lemma 4.1
        assert gain(S, p, X, y1, y0, b1, b0) <= vN(S, p, y1, y0)  # L_le_vN
    bt = solve(Om, c)
    if bt is not None:
        g = gain(S, p, X, y1, y0, bt[:2], bt[2:])
        assert g >= 0
        for _ in range(5):
            b1, b0 = rand_vec(rng, 2, -2, 2), rand_vec(rng, 2, -2, 2)
            assert gain(S, p, X, y1, y0, b1, b0) <= g


def test_c_orthogonal_to_kernel():
    """`cvec_orth_ker`: a duplicated covariate makes Omega singular; c . w = 0 on its kernel."""
    p = F(1, 2)
    S = WS
    col = [F(1), F(-2), F(1)]
    X = [[v, v] for v in col]  # two identical centred columns
    w = [F(1), F(-1), F(0), F(0)]
    Om = omega(S, p, X)
    assert all(v == 0 for v in matvec(Om, w))
    for y1, y0 in [([F(0), F(1), F(3)], [F(2), F(-1), F(0)]), (WY, [F(1), F(1), F(-1)])]:
        c = cvec(S, p, X, y1, y0)
        assert sum(ci * wi for ci, wi in zip(c, w, strict=True)) == 0


def ipwQuad(S, p, a, K, x, e, z):
    n = len(S)
    return sum(
        allA(S, a, i, z) * allA(S, a, j, z) * x[i] * K[i][j] * e[j] / cb(p, a) ** len(S[i] | S[j])
        for i in range(n)
        for j in range(n)
    )


@pytest.mark.parametrize("m,S", GRAPHS[:6])
def test_E_chat(m, S):
    p = F(1, 3)
    rng = random.Random(m * 7 + len(S))
    d = bern(m, p)
    n = len(S)
    X = center_cols([[F(rng.randint(-2, 2))] for _ in range(n)])
    y1, y0 = rand_vec(rng, n), rand_vec(rng, n)
    e1, e0 = center(y1), center(y0)
    col = [X[i][0] for i in range(n)]
    L1, L0, LT = lam(S, p, 1), lam(S, p, 0), lamT(S)
    top = E(d, lambda z: ipwQuad(S, p, 1, L1, col, e1, z) + ipwQuad(S, p, 0, LT, col, e0, z))
    bot = E(d, lambda z: ipwQuad(S, p, 1, LT, col, e1, z) + ipwQuad(S, p, 0, L0, col, e0, z))
    assert [top, bot] == cvec(S, p, X, y1, y0)


def wls_coef(S, p, y, z):
    n = len(S)
    w = [ipw(S, p, 1, i, z) + ipw(S, p, 0, i, z) for i in range(n)]
    t = [allA(S, 1, i, z) for i in range(n)]
    def wmean(g):
        den = sum(w[i] for i in range(n) if g(i))
        return sum(w[i] * y[i] for i in range(n) if g(i)) / den if den else F(0)
    return wmean(lambda i: t[i] == 1) - wmean(lambda i: t[i] == 0)


@pytest.mark.parametrize("m,S", GRAPHS)
def test_remark_4_2(m, S):
    p = F(1, 3)
    rng = random.Random(m * 3 + len(S))
    y = rand_vec(rng, len(S))
    for z in itertools.product((0, 1), repeat=m):
        assert wls_coef(S, p, y, z) == muhat(S, p, 1, y, z) - muhat(S, p, 0, y, z)


def test_remark_4_2_counterexample():
    S = [frozenset(), frozenset([0]), frozenset([1])]
    p = F(1, 2)
    y = [F(1), F(0), F(0)]
    z = (1, 0)
    assert wls_coef(S, p, y, z) == F(1, 2)
    assert muhat(S, p, 1, y, z) - muhat(S, p, 0, y, z) == 0


# ---------------------------------------------------------------------------- CLT bound ingredients


@pytest.mark.parametrize("m,S", GRAPHS)
@pytest.mark.parametrize("p", PS)
def test_clt_ingredients(m, S, p):
    """`depCount_le` and the summand bound K = B(p^-S + (1-p)^-S + 2) of `ht_kolmogorov`."""
    n = len(S)
    Sm = max(len(s) for s in S)
    Dm = max(degK(S, m, k) for k in range(m))
    for i in range(n):
        dep = sum(1 for j in range(n) if i == j or S[i] & S[j])
        assert dep <= 1 + len(S[i]) * Dm
    rng = random.Random(m + len(S))
    x, y = rand_vec(rng, n), rand_vec(rng, n)
    B = max(abs(v) for v in x + y)
    K = B * ((1 / p) ** Sm + (1 / (1 - p)) ** Sm + 2)
    for z in itertools.product((0, 1), repeat=m):
        for i in range(n):
            s = ipw(S, p, 1, i, z) * x[i] - ipw(S, p, 0, i, z) * y[i] - (x[i] - y[i])
            assert abs(s) <= K
