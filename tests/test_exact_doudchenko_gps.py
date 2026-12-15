"""Exact checks for Doudchenko, Zhang, Zhao, Drynkin, Airoldi, Mirrokni, and Pouget-Abadie,
"Causal inference with bipartite designs: a generalized propensity score approach",
arXiv:2010.02108v4. Mirrors ``ExperimentLib/Papers/DoudchenkoEtAl`` and the findings in
``docs/notes/doudchenko-gps-proof-check.md``.

Everything is computed by enumerating finite probability spaces with ``fractions.Fraction``:

* the worked example of Appendix A.1 (naive mean and slope 1/3, the table of beta(e, r), the GPS
  estimates e/2, and the Theorem 2 illustration 1/2);
* Theorems 2 and 3 without positivity: in the same example with baseline outcome 1 for the
  single-edge units, at e = 1/2 the weighted mean is 1/4 while mu(1/2) = 3/4; in general the
  weighted mean equals E[Y(e) 1{r(e, W) > 0}];
* the variance upper bound of Section 3.3.2: it holds for independent units and fails when all
  outcome units share one diversion unit;
* Propositions A.1 and A.2: two-unit counterexamples that satisfy Assumptions 0 to 2 (and 1)
  unit by unit, and the repair under joint independence;
* Theorem 5: the sandwich identity, and that the pairs-bootstrap (HC0) target differs from the
  printed "naive bootstrap" limit;
* the proof of Theorem 6: Var(eps' P eps) = 2 sigma^4 tr(P) needs Gaussian errors.
"""

import itertools
from fractions import Fraction as F

# ---------------------------------------------------------------------------------------------
# generic finite expectations


def expect(space, f):
    """space: list of (prob, omega)."""
    return sum(p * f(w) for p, w in space)


def cond_prob(space, event, given):
    den = sum(p for p, w in space if given(w))
    if den == 0:
        return F(0)
    return sum(p for p, w in space if given(w) and event(w)) / den


# ---------------------------------------------------------------------------------------------
# Appendix A.1 worked example: type S (one edge, weight 1), type D (two edges, weight 1/2),
# equal proportions, Z_j iid Bernoulli(1/2).  W is the type.


def worked_space():
    out = []
    for typ in ("S", "D"):
        for z1, z2 in itertools.product([0, 1], repeat=2):
            exposure = F(z1) if typ == "S" else F(z1 + z2, 2)
            out.append((F(1, 8), (typ, exposure)))
    return out


def gps(space, e, typ):
    return cond_prob(space, lambda w: w[1] == e, lambda w: w[0] == typ)


def test_worked_example_naive_estimators():
    sp = worked_space()

    def y(w, e):
        return F(0) if w[0] == "S" else e

    def yobs(w):
        return y(w, w[1])

    # naive mean at e = 1
    num = expect(sp, lambda w: yobs(w) * (w[1] == 1))
    den = expect(sp, lambda w: F(w[1] == 1))
    assert num / den == F(1, 3)
    # naive slope cov(E, Y) / var(E)
    me = expect(sp, lambda w: w[1])
    my = expect(sp, yobs)
    cov = expect(sp, lambda w: (w[1] - me) * (yobs(w) - my))
    var = expect(sp, lambda w: (w[1] - me) ** 2)
    assert cov / var == F(1, 3)
    # truth mu(e) = e / 2
    for e in (F(0), F(1, 2), F(1)):
        assert expect(sp, lambda w, e=e: y(w, e)) == e / 2


def test_worked_example_gps_estimators():
    sp = worked_space()

    def y(w, e):
        return F(0) if w[0] == "S" else e

    assert gps(sp, F(1), "S") == F(1, 2)
    assert gps(sp, F(1), "D") == F(1, 4)
    assert gps(sp, F(1, 2), "D") == F(1, 2)
    assert gps(sp, F(1, 2), "S") == 0  # positivity fails at e = 1/2 for type S
    # beta(e, r) = E[Y(e) | r(e, W) = r]; r(e, .) separates the types at e in {0, 1}
    for e in (F(0), F(1)):
        mu_hat = F(1, 2) * y(("S", None), e) + F(1, 2) * y(("D", None), e)
        assert mu_hat == e / 2
    # Theorem 2 illustration at e = 1
    ipw = expect(sp, lambda w: (w[1] == 1) * y(w, w[1]) / gps(sp, F(1), w[0]))
    assert ipw == F(1, 2)


def ipw_and_truth(sp, y, e):
    def r(w):
        return gps(sp, e, w[0])

    ipw = expect(sp, lambda w: (y(w, w[1]) / r(w)) if w[1] == e else F(0))
    truth = expect(sp, lambda w: y(w, e))
    truncated = expect(sp, lambda w: y(w, e) if r(w) > 0 else F(0))
    return ipw, truth, truncated


def test_theorems_2_and_3_need_positivity():
    sp = worked_space()

    def y(w, e):  # baseline 1 for single-edge units
        return F(1) if w[0] == "S" else e

    ipw, truth, truncated = ipw_and_truth(sp, y, F(1, 2))
    assert (ipw, truth) == (F(1, 4), F(3, 4))
    assert ipw == truncated  # what the weighted mean identifies
    # Theorem 3 with beta(e, r(e, W)) = E[Y(e) | W] (W determines r here): same gap
    dd = expect(
        sp,
        lambda w: (y(w, F(1, 2)) / gps(sp, F(1, 2), w[0])) if w[1] == F(1, 2) else F(0),
    )
    assert dd == F(1, 4)
    # with positivity (e = 1) both identities hold
    ipw1, truth1, _ = ipw_and_truth(sp, y, F(1))
    assert ipw1 == truth1 == F(1)


def test_paper_example_is_coincidental_at_half():
    """With the paper's own outcomes (Y = 0 for type S) the gap vanishes at e = 1/2."""
    sp = worked_space()

    def y(w, e):
        return F(0) if w[0] == "S" else e

    ipw, truth, _ = ipw_and_truth(sp, y, F(1, 2))
    assert ipw == truth == F(1, 4)


# ---------------------------------------------------------------------------------------------
# Section 3.3.2 variance upper bound


def var(space, f):
    m = expect(space, f)
    return expect(space, lambda w: (f(w) - m) ** 2)


def test_variance_bound_holds_for_independent_units():
    p, mm, n = F(1, 2), F(3), 3
    # unit i has its own diversion unit; E_i = Z_i, Y_i(1) = M; r(1, W_i) = p = delta
    space = [(p ** sum(z) * (1 - p) ** (n - sum(z)), z) for z in itertools.product([0, 1], repeat=n)]
    est = lambda z: sum(F(zi) * mm / p for zi in z) / n  # noqa: E731
    assert var(space, est) <= mm**2 / p**2 * p / n


def test_variance_bound_fails_with_shared_diversion_unit():
    p, mm, n = F(1, 2), F(3), 5
    # every outcome unit is linked only to the same diversion unit: E_i = Z for all i
    space = [(1 - p, 0), (p, 1)]
    est = lambda z: sum(F(z) * mm / p for _ in range(n)) / n  # noqa: E731
    v = var(space, est)
    bound = mm**2 / p**2 * p / n
    assert v == mm**2 * (1 - p) / p == 9
    assert bound == F(18, 5)
    assert v > bound
    crude = mm**2 / (n * p**2)  # M^2 / (n delta^2)
    assert crude == F(36, 5)
    assert v > crude


# ---------------------------------------------------------------------------------------------
# Propositions A.1 and A.2


def two_unit_space(q):
    return [
        ((q if e1 else 1 - q) * (q if e2 else 1 - q), (e1, e2))
        for e1, e2 in itertools.product([0, 1], repeat=2)
    ]


def test_prop_a1_counterexample():
    q = F(1, 2)
    sp = two_unit_space(q)
    # Y_1(e) = E_2, Y_2(e) = E_1: each Y_i(e) is independent of E_i, E[Y_i(e)] = q = mu(e)
    ys = lambda w: (F(w[1]), F(w[0]))  # noqa: E731
    mu = q
    for i in range(2):
        for a, b in itertools.product([0, 1], repeat=2):
            joint = expect(sp, lambda w, i=i, a=a, b=b: F(w[i] == a and ys(w)[i] == b))
            pa = expect(sp, lambda w, i=i, a=a: F(w[i] == a))
            pb = expect(sp, lambda w, i=i, b=b: F(ys(w)[i] == b))
            assert joint == pa * pb

    def avg_on_defined(w):
        j = [i for i in range(2) if w[i] == 1]
        return sum(ys(w)[i] for i in j) / len(j) if j else F(0)

    defined = expect(sp, lambda w: F(any(w)))
    lhs = expect(sp, avg_on_defined)
    assert (lhs, mu * defined) == (F(1, 4), F(3, 8))
    assert lhs / defined == F(1, 3) != mu
    # any fixed value c on the empty set: unbiased only for one outcome-dependent c
    for c in (F(0), mu):
        assert lhs + c * (1 - defined) != mu


def test_prop_a1_repair_joint_independence():
    """If the Y_i(e) are independent of the whole exposure vector, E[avg; J != {}] = mu P(J != {})."""
    q = F(1, 3)
    vals = [F(0), F(2)]
    space = []
    for e1, e2, y1, y2 in itertools.product([0, 1], [0, 1], [0, 1], [0, 1]):
        pr = (q if e1 else 1 - q) * (q if e2 else 1 - q) * F(1, 4)
        space.append((pr, (e1, e2, vals[y1], vals[y2])))
    mu = F(1)

    def avg(w):
        j = [i for i in range(2) if w[i] == 1]
        return sum(w[2 + i] for i in j) / len(j) if j else F(0)

    defined = expect(space, lambda w: F(w[0] or w[1]))
    assert expect(space, avg) == mu * defined


def ols_slope(es, ys):
    n = len(es)
    me, my = sum(es) / n, sum(ys) / n
    sxx = sum((e - me) ** 2 for e in es)
    return sum((e - me) * (y - my) for e, y in zip(es, ys)) / sxx


def test_prop_a2_counterexample():
    sp = two_unit_space(F(1, 2))

    # Y_1(e) = e + (E_2 - 1/2), Y_2(e) = e + (E_1 - 1/2): E[Y_i(e)] = e (alpha 0, beta 1),
    # and the whole function Y_i(.) depends only on the other unit's exposure.
    def yobs(w):
        return (F(w[0]) + F(w[1]) - F(1, 2), F(w[1]) + F(w[0]) - F(1, 2))

    lhs = expect(sp, lambda w: ols_slope([F(w[0]), F(w[1])], yobs(w)) if w[0] != w[1] else F(0))
    defined = expect(sp, lambda w: F(w[0] != w[1]))
    assert defined == F(1, 2)
    assert lhs == 0
    assert lhs != 1 * defined


def test_prop_a2_four_units_in_pairs():
    """The same construction in two independent pairs (N = 4)."""
    total, defined = F(0), F(0)
    for es in itertools.product([0, 1], repeat=4):
        pr = F(1, 16)
        other = [1, 0, 3, 2]
        ys = [F(es[i]) + F(es[other[i]]) - F(1, 2) for i in range(4)]
        if len(set(es)) > 1:
            total += pr * ols_slope([F(e) for e in es], ys)
            defined += pr
    assert total / defined != 1


# ---------------------------------------------------------------------------------------------
# Theorem 5 and the proof of Theorem 6 (exact matrix algebra)


def mat(rows):
    return [[F(x) for x in r] for r in rows]


def t(a):
    return [list(r) for r in zip(*a)]


def mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def add(a, b):
    return [[x + y for x, y in zip(r, s)] for r, s in zip(a, b)]


def scal(c, a):
    return [[c * x for x in r] for r in a]


def eye(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def inv(a):
    n = len(a)
    m = [r[:] + e for r, e in zip(a, eye(n))]
    for c in range(n):
        p = next(r for r in range(c, n) if m[r][c] != 0)
        m[c], m[p] = m[p], m[c]
        pv = m[c][c]
        m[c] = [x / pv for x in m[c]]
        for r in range(n):
            if r != c:
                fct = m[r][c]
                m[r] = [x - fct * y for x, y in zip(m[r], m[c])]
    return [r[n:] for r in m]


PHI = mat([[1, 0], [1, 1], [1, 2], [1, 0], [1, 3]])
WN = mat([[1, 0], [1, 0], [0, 1], [0, 1], [1, 1]])
SE, SG = F(2), F(3)


def test_theorem_5_sandwich_identity():
    n = len(PHI)
    sigma = add(scal(SE, eye(n)), scal(SG, mul(WN, t(WN))))
    xtx_inv = inv(mul(t(PHI), PHI))
    lhs = scal(F(n), mul(mul(mul(mul(xtx_inv, t(PHI)), sigma), PHI), xtx_inv))
    q = scal(F(1, n), mul(t(PHI), PHI))
    qw = scal(F(1, n), mul(mul(mul(t(PHI), WN), t(WN)), PHI))
    qi = inv(q)
    rhs = add(scal(SE, qi), scal(SG, mul(mul(qi, qw), qi)))
    assert lhs == rhs


def test_theorem_5_naive_bootstrap_target():
    """The pairs bootstrap targets the HC0 sandwich, not the printed scalar multiple of Q^{-1}."""
    n = len(PHI)
    q = scal(F(1, n), mul(t(PHI), PHI))
    qi = inv(q)
    wwt = mul(WN, t(WN))
    tr = sum(wwt[i][i] for i in range(n))
    printed = scal(SE + SG * tr / n, qi)
    meat = [[F(0)] * 2 for _ in range(2)]
    for i in range(n):
        s_ii = SE + SG * wwt[i][i]
        meat = add(meat, scal(s_ii / n, [[PHI[i][a] * PHI[i][b] for b in range(2)] for a in range(2)]))
    hc0_target = mul(mul(qi, meat), qi)
    assert hc0_target != printed
    # with equal row norms of W the two coincide
    w_eq = mat([[1, 0], [1, 0], [0, 1], [0, 1], [1, 0]])
    wwt2 = mul(w_eq, t(w_eq))
    tr2 = sum(wwt2[i][i] for i in range(n))
    meat2 = [[F(0)] * 2 for _ in range(2)]
    for i in range(n):
        s_ii = SE + SG * wwt2[i][i]
        meat2 = add(meat2, scal(s_ii / n, [[PHI[i][a] * PHI[i][b] for b in range(2)] for a in range(2)]))
    assert mul(mul(qi, meat2), qi) == scal(SE + SG * tr2 / n, qi)


def test_theorem_6_quadratic_form_variance_needs_gaussian():
    """For Rademacher errors (sigma^2 = 1), Var(eps' P eps) = 2 tr(P) - 2 sum P_ii^2 < 2 tr(P)."""
    w = mat([[1], [1], [0], [1]])
    p = mul(mul(w, inv(mul(t(w), w))), t(w))
    n = len(p)
    vals = []
    for eps in itertools.product([-1, 1], repeat=n):
        vals.append(sum(eps[i] * p[i][j] * eps[j] for i in range(n) for j in range(n)))
    m = sum(vals) / len(vals)
    v = sum((x - m) ** 2 for x in vals) / len(vals)
    trp = sum(p[i][i] for i in range(n))
    assert trp == 1  # rank of W
    assert v == 2 * trp - 2 * sum(p[i][i] ** 2 for i in range(n))
    assert v != 2 * trp
