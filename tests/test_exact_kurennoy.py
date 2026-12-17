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
* Proposition 3.1: the decomposition of the variance of the class-(11) estimators and the
  optimality of EARL, and the "only if" of part (a) (``variance_estCRV``,
  ``variance_earlRV_le``, ``prop_3_1_a``);
* Theorem 3.2(a), the bias bound by the mixed third derivatives of ``mu``, for a model that
  satisfies A2 but not A3, and the identity ``E[EARL] = q^{-1} d mu/dy (q, p)``
  (``earl_bias_le``, ``integral_earlRV_eq_pdY``);
* Theorem 3.2(b) under A3 (``earl_unbiased``);
* Theorem 3.5, first claim: ``E[V-hat] = Var(EARL)`` under A3* and A4*, with discrete independent
  errors and ``c = Sigma^{-1} u`` (``integral_vHat``, ``integral_vHat_inv``), and a negative
  control: a correction with ``Sigma c != u`` is biased;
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


def correction(a1, a2, shift=F(0)):
    """The function c -> c^T (m(c) - E m) with Sigma c = u (u selects the last monomial).

    A nonzero ``shift`` is added to the first coordinate of ``c``, so that ``Sigma c != u``.
    """
    ms = monomials(a1, a2)
    means = [expect(m) for m in ms]
    cov = [[expect(lambda c, i=i, j=j: (ms[i](c) - means[i]) * (ms[j](c) - means[j]))
            for j in range(len(ms))] for i in range(len(ms))]
    u = [F(0)] * (len(ms) - 1) + [F(1)]
    coef = solve(cov, u)
    coef[0] += shift
    return lambda c: sum(k * (m(c) - mu) for k, m, mu in zip(coef, ms, means))


def vhat_bias(shift):
    """``E[V-hat] - Var(EARL)`` under A3* and A4*; a nonzero ``shift`` breaks one calibration."""
    b = {0: (F(1), F(2), F(3)), 1: (F(-1), F(1, 2), F(5)), 2: (F(2), F(0), F(-3, 2))}
    eps_vals = {0: (F(-1), F(1)), 1: (F(-2), F(2)), 2: (F(-1, 2), F(1, 2))}
    corr = {(a1, a2): correction(a1, a2, shift if (a1, a2) == (0, 1) else F(0))
            for a1 in UNITS for a2 in UNITS if D[a1] & D[a2]}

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
    assert var > 0
    return e_vhat - var


def test_theorem_3_5_unbiased():
    assert vhat_bias(F(0)) == 0


def test_theorem_3_5_uncalibrated_is_biased():
    """Negative control: with Sigma c != u for one overlapping pair, E[V-hat] != Var(EARL)."""
    assert vhat_bias(F(1, 5)) != 0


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


def est_class(c, y, cw, p=P):
    """The class-(11) estimator ``N^{-1} sum_a sum_{r in D(a)} w(S_r) Z~_r Y_a``."""
    return sum(sum(cw[c[r][0]] * (c[r][1] - p) / (p * (1 - p)) for r in D[a]) * y[a]
               for a in UNITS) / N


def mean_var(states, stat):
    vals = [(w, stat(c, y)) for c, w, y in states]
    mean = sum(w * v for w, v in vals)
    return mean, sum(w * (v - mean) ** 2 for w, v in vals)


def a4_star_states(mean_fn, eps_vals):
    """Outcomes ``Y_a = mean_fn(c, a) + eps_a`` with independent two-point errors (A4*)."""
    out = []
    for c, w in configs():
        for signs in itertools.product((0, 1), repeat=N):
            out.append((c, w / 2 ** N,
                        {a: mean_fn(c, a) + eps_vals[a][signs[a]] for a in UNITS}))
    return out


@pytest.mark.parametrize("c0", [F(0), F(2), F(-3, 2)])
def test_proposition_3_1_b(c0):
    eps_vals = {0: (F(-1), F(1)), 1: (F(-2), F(2)), 2: (F(-1, 2), F(1, 2))}
    states = a4_star_states(lambda c, a: 1 + 2 * g_sh(c, a) + 3 * f_sh(c, a), eps_vals)
    earl_w = {0: F(0), 1: 1 / Q}
    cw = {0: c0, 1: 1 / Q}  # q c(1) = 1
    unalloc_w = {0: F(1), 1: F(0)}  # c(s) = 1 - s
    # decomposition (39), pointwise
    for c, _, y in states[:64]:
        assert est_class(c, y, cw) == (Q * cw[1] * est_class(c, y, earl_w)
                                       + c0 * est_class(c, y, unalloc_w))
    m_c, v_c = mean_var(states, lambda c, y: est_class(c, y, cw))
    m_e, v_e = mean_var(states, lambda c, y: est_class(c, y, earl_w))
    m_u, v_u = mean_var(states, lambda c, y: est_class(c, y, unalloc_w))
    assert m_u == 0 and m_c == m_e
    assert v_c == v_e + c0 ** 2 * v_u
    assert v_e <= v_c and (v_e == v_c) == (c0 == 0)
    assert v_u > 0


def test_proposition_3_1_a_only_if():
    """With ``Y_a = F_a``, a weight with ``q c(1) != 1`` changes the mean."""
    states = [(c, w, {a: f_sh(c, a) for a in UNITS}) for c, w in configs()]
    m_e, _ = mean_var(states, lambda c, y: est_class(c, y, {0: F(0), 1: 1 / Q}))
    m_c, _ = mean_var(states, lambda c, y: est_class(c, y, {0: F(5), 1: F(2)}))
    assert m_e > 0
    assert m_c == Q * 2 * m_e != m_e


# Polynomials in (x, y) as dicts {(i, j): coefficient}.

def p_mul(f, g):
    out = {}
    for (i, j), a in f.items():
        for (k, l), b in g.items():
            out[(i + k, j + l)] = out.get((i + k, j + l), F(0)) + a * b
    return out


def p_add(f, g, scale=F(1)):
    out = dict(f)
    for k, v in g.items():
        out[k] = out.get(k, F(0)) + scale * v
    return out


def p_dx(f):
    return {(i - 1, j): i * a for (i, j), a in f.items() if i > 0}


def p_dy(f):
    return {(i, j - 1): j * a for (i, j), a in f.items() if j > 0}


def p_eval(f, x, y):
    return sum(a * x ** i * y ** j for (i, j), a in f.items())


def mu_poly(e):
    """``mu(x, y) = sum_c wt(x, y, c) e(c)`` as a polynomial."""
    total = {}
    for cells in itertools.product([(s, z) for s in (0, 1) for z in (0, 1)], repeat=M):
        w = {(0, 0): F(1)}
        for s, z in cells:
            w = p_mul(w, {(1, 0): F(1)} if s else {(0, 0): F(1), (1, 0): F(-1)})
            w = p_mul(w, {(0, 1): F(1)} if z else {(0, 0): F(1), (0, 1): F(-1)})
        total = p_add(total, w, e(cells))
    return total


def test_theorem_3_2_a_bias_bound():
    """A2 holds (local, would-be assignments excluded) but A3 does not, so EARL is biased."""
    def e(c, a):
        prod = F(1)
        for r in D[a]:
            prod *= c[r][0] * c[r][1]
        return 4 * prod + 3 * g_sh(c, a) ** 2 - 2 * f_sh(c, a) * g_sh(c, a)

    mu = {}
    for a in UNITS:
        mu = p_add(mu, mu_poly(lambda c, a=a: e(c, a)), F(1, N))
    gate = p_eval(mu, 1, 1) - p_eval(mu, 1, 0)
    earl = expect(lambda c: sum(phi(c, a) * e(c, a) for a in UNITS) / N)
    assert earl == p_eval(p_dy(mu), Q, P) / Q  # integral_earlRV_eq_pdY
    bias = abs(earl - gate)
    assert bias > 0
    mxxy, mxyy = p_dx(p_dx(p_dy(mu))), p_dx(p_dy(p_dy(mu)))
    # on (0, 1)^2 a polynomial is bounded by the sum of its absolute coefficients
    k_bound = sum(abs(v) for v in mxxy.values()) + sum(abs(v) for v in mxyy.values())
    assert bias <= k_bound
    # and the supremum itself, estimated on a grid, still bounds the bias
    grid = [F(i, 40) for i in range(1, 40)]
    k_grid = max(abs(p_eval(mxxy, x, y)) + abs(p_eval(mxyy, x, y)) for x in grid for y in grid)
    assert bias <= k_grid
