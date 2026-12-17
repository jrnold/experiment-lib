"""Exact-enumeration checks mirroring the Lean formalization of Kurennoy, "EARL: Exposure- and
Allocation-Reweighted Linear Estimator for Bipartite Experiments with Partial Assignment",
arXiv:2609.31022v1 (``ExperimentLib/Papers/Kurennoy``).

Every check enumerates the full design of Assumption A1 (independent Bernoulli(q) allocations
and Bernoulli(p) assignments) on a small bipartite graph, with ``fractions.Fraction``:

* the weight moments (25) and (A.12): ``E[phi] = 0``, ``E[phi G] = 0``, ``E[phi F] = 1`` and
  ``E[phi_a phi_b] = |D(a) & D(b)| / (q p (1 - p))`` (``E_phi``, ``E_phi_mul_Gsh``,
  ``E_phi_mul_Fsh``);
* Lemma A.2, ``|phi_a| <= K_w``;
* the Example of Section 3.2 (``example_gate``, ``example_earl_unbiased``,
  ``example_drop_biased``);
* EARL at ``q = 1`` equals ERL (``earl_one_eq_erl``);
* Theorem 3.2(b) under A3 (``earl_unbiased``);
* Theorem 3.5, first claim: ``E[V-hat] = Var(EARL)`` under A3* and A4*, with discrete independent
  errors and ``c = Sigma^{-1} u`` (``integral_vHat``);
* Theorem 3.6, Step 1: the variance under the strong null (``variance_earlRV_strongNull``);
* the closed-neighbourhood bound ``max(1, d_A d_R)`` (``card_insert_neighborFinset_le``).
"""

import itertools
from fractions import Fraction as F

import pytest

Q = F(1, 3)
P = F(1, 4)
# randomisation units 0..3; analysis units with their connections D(a)
D = {0: {0, 1}, 1: {1, 2}, 2: {2, 3}}
M = 4
UNITS = sorted(D)
N = len(UNITS)


def bern(x, b):
    return x if b else 1 - x


def configs(q=Q, p=P, m=M):
    """All configurations ((s_r, z_r))_r with their A1 probabilities."""
    for cells in itertools.product([(s, z) for s in (0, 1) for z in (0, 1)], repeat=m):
        w = F(1)
        for s, z in cells:
            w *= bern(q, s) * bern(p, z)
        yield cells, w


def phi(c, a, q=Q, p=P, d=D):
    return sum(F(c[r][0]) / q * (c[r][1] - p) / (p * (1 - p)) for r in d[a])


def g_sh(c, a, d=D):
    return F(sum(c[r][0] for r in d[a]), len(d[a])) if d[a] else F(0)


def f_sh(c, a, d=D):
    return F(sum(c[r][0] * c[r][1] for r in d[a]), len(d[a])) if d[a] else F(0)


def expect(fun, q=Q, p=P, m=M):
    return sum(w * fun(c) for c, w in configs(q, p, m))


def test_weight_moments():
    for a in UNITS:
        assert expect(lambda c: phi(c, a)) == 0
        assert expect(lambda c: phi(c, a) * g_sh(c, a)) == 0
        assert expect(lambda c: phi(c, a) * f_sh(c, a)) == 1
    for a in UNITS:
        for b in UNITS:
            lhs = expect(lambda c: phi(c, a) * phi(c, b))
            assert lhs == F(len(D[a] & D[b])) / (Q * P * (1 - P))


def test_lemma_A_2():
    d_a = max(len(v) for v in D.values())
    kw = F(d_a) / (Q * P * (1 - P))
    for c, _ in configs():
        for a in UNITS:
            assert abs(phi(c, a)) <= kw


def contrib(beta, s, z):
    return beta[0] + beta[1] * (1 - s) + beta[2] * s * z + beta[3] * s * (1 - z)


def mu_a(e_a, x, y):
    return expect(e_a, q=x, p=y)


def gamma_a(e_a):
    return mu_a(e_a, F(1), F(1)) - mu_a(e_a, F(1), F(0))


@pytest.mark.parametrize("alpha", [F(0), F(1), F(-7, 3)])
def test_example_section_3_2(alpha):
    def y(c, a):
        return sum(alpha * (1 - c[r][0]) + c[r][0] * c[r][1] for r in D[a])

    gate = sum(gamma_a(lambda c, a=a: y(c, a)) for a in UNITS) / N
    assert gate == F(sum(len(D[a]) for a in UNITS), N)
    earl = expect(lambda c: sum(phi(c, a) * y(c, a) for a in UNITS) / N)
    assert earl == gate
    drop = expect(
        lambda c: sum(sum(F(c[r][0]) * (c[r][1] - P) / (P * (1 - P)) for r in D[a]) * y(c, a)
                      for a in UNITS) / N)
    assert drop == Q * gate


def test_earl_at_q_one_is_erl():
    ys = {0: F(3), 1: F(-2), 2: F(5, 7)}
    for zs in itertools.product((0, 1), repeat=M):
        c = tuple((1, z) for z in zs)
        earl = sum(phi(c, a, q=F(1)) * ys[a] for a in UNITS) / N
        erl = F(0)
        for a in UNITS:
            h = F(sum(c[r][1] for r in D[a]), len(D[a]))
            var_h = P * (1 - P) / len(D[a])
            erl += (h - P) / var_h * ys[a]
        assert earl == erl / N


def test_theorem_3_2_b_additive():
    betas = {a: {r: (F(a + r), F(1, r + 2), F(2 * a - r), F(-1, 3)) for r in D[a]} for a in UNITS}

    def e(c, a):
        return sum(contrib(betas[a][r], *c[r]) for r in D[a])

    gate = sum(gamma_a(lambda c, a=a: e(c, a)) for a in UNITS) / N
    earl = expect(lambda c: sum(phi(c, a) * e(c, a) for a in UNITS) / N)
    assert earl == gate


def solve(mat, rhs):
    """Exact Gaussian elimination; raises if singular."""
    n = len(rhs)
    a = [row[:] + [rhs[i]] for i, row in enumerate(mat)]
    for col in range(n):
        piv = next(i for i in range(col, n) if a[i][col] != 0)
        a[col], a[piv] = a[piv], a[col]
        for i in range(n):
            if i != col and a[i][col] != 0:
                f = a[i][col] / a[col][col]
                a[i] = [x - f * y for x, y in zip(a[i], a[col])]
    return [a[i][n] / a[i][i] for i in range(n)]


def monomials(a1, a2):
    if a1 == a2:
        return [lambda c: g_sh(c, a1), lambda c: f_sh(c, a1),
                lambda c: g_sh(c, a1) ** 2, lambda c: g_sh(c, a1) * f_sh(c, a1),
                lambda c: f_sh(c, a1) ** 2]
    return [lambda c: g_sh(c, a1), lambda c: f_sh(c, a1),
            lambda c: g_sh(c, a2), lambda c: f_sh(c, a2),
            lambda c: g_sh(c, a1) * g_sh(c, a2), lambda c: g_sh(c, a1) * f_sh(c, a2),
            lambda c: f_sh(c, a1) * g_sh(c, a2), lambda c: f_sh(c, a1) * f_sh(c, a2)]


def correction(a1, a2):
    """The function c -> c^T (m(c) - E m) with Sigma c = u (u selects the last monomial)."""
    ms = monomials(a1, a2)
    means = [expect(m) for m in ms]
    cov = [[expect(lambda c, i=i, j=j: (ms[i](c) - means[i]) * (ms[j](c) - means[j]))
            for j in range(len(ms))] for i in range(len(ms))]
    u = [F(0)] * (len(ms) - 1) + [F(1)]
    coef = solve(cov, u)
    return lambda c: sum(k * (m(c) - mu) for k, m, mu in zip(coef, ms, means))


def test_theorem_3_5_unbiased():
    b = {0: (F(1), F(2), F(3)), 1: (F(-1), F(1, 2), F(5)), 2: (F(2), F(0), F(-3, 2))}
    eps_vals = {0: (F(-1), F(1)), 1: (F(-2), F(2)), 2: (F(-1, 2), F(1, 2))}
    corr = {(a1, a2): correction(a1, a2) for a1 in UNITS for a2 in UNITS if D[a1] & D[a2]}

    def r_w(c, a1, a2):
        if not D[a1] & D[a2]:
            return F(0)
        return phi(c, a1) * phi(c, a2) - corr[(a1, a2)](c)

    def outcomes(c, eps):
        return {a: b[a][0] + b[a][1] * g_sh(c, a) + b[a][2] * f_sh(c, a) + eps[a] for a in UNITS}

    states = []
    for c, w in configs():
        for signs in itertools.product((0, 1), repeat=N):
            eps = {a: eps_vals[a][signs[a]] for a in UNITS}
            states.append((c, w / 2 ** N, outcomes(c, eps)))
    tau = [(w, sum(phi(c, a) * y[a] for a in UNITS) / N) for c, w, y in states]
    mean = sum(w * t for w, t in tau)
    var = sum(w * (t - mean) ** 2 for w, t in tau)
    e_vhat = sum(w * sum(y[a1] * y[a2] * r_w(c, a1, a2) for a1 in UNITS for a2 in UNITS) / N ** 2
                 for c, w, y in states)
    assert e_vhat == var
    assert var > 0


def test_theorem_3_6_step_1():
    k = {0: F(2), 1: F(-1), 2: F(1, 3)}
    eps_vals = {0: (F(-1), F(3)), 1: (F(0), F(2)), 2: (F(-1, 2), F(1, 2))}
    states = []
    for c, w in configs():
        for signs in itertools.product((0, 1), repeat=N):
            y = {a: k[a] + eps_vals[a][signs[a]] for a in UNITS}
            states.append((c, w / 2 ** N, y))
    tau = [(w, sum(phi(c, a) * y[a] for a in UNITS) / N) for c, w, y in states]
    mean = sum(w * t for w, t in tau)
    var = sum(w * (t - mean) ** 2 for w, t in tau)
    e_yy = {(a1, a2): sum(w * y[a1] * y[a2] for _, w, y in states)
            for a1 in UNITS for a2 in UNITS}
    tilde_v = sum(expect(lambda c, a1=a1, a2=a2: phi(c, a1) * phi(c, a2)) * e_yy[(a1, a2)]
                  for a1 in UNITS for a2 in UNITS) / N ** 2
    assert var == tilde_v


def test_strong_null_needs_constant_means():
    """A design-dependent mean breaks the Step 1 identity: the re-randomisation target differs."""
    states = []
    for c, w in configs():
        y = {a: f_sh(c, a) for a in UNITS}
        states.append((c, w, y))
    tau = [(w, sum(phi(c, a) * y[a] for a in UNITS) / N) for c, w, y in states]
    mean = sum(w * t for w, t in tau)
    var = sum(w * (t - mean) ** 2 for w, t in tau)
    e_yy = {(a1, a2): sum(w * y[a1] * y[a2] for _, w, y in states)
            for a1 in UNITS for a2 in UNITS}
    tilde_v = sum(expect(lambda c, a1=a1, a2=a2: phi(c, a1) * phi(c, a2)) * e_yy[(a1, a2)]
                  for a1 in UNITS for a2 in UNITS) / N ** 2
    assert var != tilde_v


def test_closed_neighbourhood_bound():
    d_a = max(len(v) for v in D.values())
    d_r = max(sum(1 for a in UNITS if r in D[a]) for r in range(M))
    for a in UNITS:
        nbhd = {b for b in UNITS if D[a] & D[b]} | {a}
        assert len(nbhd) <= max(1, d_a * d_r)
    # an isolated unit has a closed neighbourhood of size 1 while d_A d_R can be 0
    assert max(1, 0 * 0) == 1
