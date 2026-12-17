# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact checks for the M17 (Jiang & Wang, arXiv:2309.00141 v2) follow-up modules.

Every number is a `fractions.Fraction`; designs are enumerated site by site, so the checks are
exact. Sections: the mixture version of Theorem 2 (JiangWangMixture.lean, WitnessRandomized.lean),
the corrected Lemma 5 (JiangWangRegression.lean), the exponential-clock Theorem 3
(JiangWangClocks.lean) and the signed-weight counterexample (JiangWangSigned.lean).
"""

import itertools
from fractions import Fraction as F

# --- Mixed design: arm flag and coin per cluster, coin per unit (MixedDesign.lean) ---------------


def mixed_moments(q, p, rho, units, clus, y):
    """Exact (mean, variance) of tau_M for outcome y(i, z) under the mixed design."""
    cl = sorted(set(clus.values()))
    n = len(units)
    sites = (
        [("arm", c) for c in cl]
        + [("coin", c) for c in cl]
        + [("unit", i) for i in units]
    )
    probs = [q] * len(cl) + [p] * (len(cl) + n)
    m1 = m2 = F(0)
    for bits in itertools.product([0, 1], repeat=len(sites)):
        w = F(1)
        for b, pr in zip(bits, probs):
            w *= pr if b else 1 - pr
        om = dict(zip(sites, bits))
        z = {
            i: om[("coin", clus[i])] if om[("arm", clus[i])] else om[("unit", i)]
            for i in units
        }
        tc = tb = F(0)
        for i in units:
            h = F(z[i]) / p - F(1 - z[i]) / (1 - p)
            if om[("arm", clus[i])]:
                tc += h * y(i, z)
            else:
                tb += h * y(i, z)
        t = rho * tc / (n * q) + (1 - rho) * tb / (n * (1 - q))
        m1 += w * t
        m2 += w * t * t
    return m1, m2 - m1 * m1


def eta(units, clus):
    sizes = {}
    for i in units:
        sizes[clus[i]] = sizes.get(clus[i], 0) + 1
    return F(sum(s * s for s in sizes.values()), len(units) ** 2)


TRI = [0, 1, 2]


def tri_v(i, j):
    return F(0) if i == j else F(1, 2)


def edge_clus(l):
    """`Witness.edgeClus l`: unit l alone (cluster 1), the other two together (cluster 0)."""
    return {i: 1 if i == l else 0 for i in TRI}


QP = [(F(1, 2), F(1, 2)), (F(1, 3), F(1, 4)), (F(3, 4), F(2, 5))]


def test_jw_lemma6_triangle_shares_cluster_w_prob_one_third():
    for i, j in itertools.permutations(TRI, 2):
        assert F(sum(edge_clus(l)[i] == edge_clus(l)[j] for l in TRI), 3) == F(1, 3)
    # rho * E[W_in] = W (rho_E_inW_of_pr_same, unif3_rho)
    W = sum(tri_v(i, j) for i in TRI for j in TRI)
    EWin = F(
        sum(
            sum(
                tri_v(i, j)
                for i in TRI
                for j in TRI
                if edge_clus(l)[i] == edge_clus(l)[j]
            )
            for l in TRI
        ),
        3,
    )
    assert W == 3 and 3 * EWin == W


def test_jw_theorem2_mixture_variance_formula():
    """var_tauM_const_mix and var_tri_random_const: the mixture of fixed clusterings."""
    rho = F(3)
    n = 3
    for q, p in QP:
        m1 = m2 = F(0)
        for l in TRI:
            m, v = mixed_moments(q, p, rho, TRI, edge_clus(l), lambda i, z: F(1))
            assert m == 0  # E_tauM_const
            m1 += F(1, 3) * m
            m2 += F(1, 3) * (v + m * m)
        var = m2 - m1 * m1
        Eeta = F(sum(eta(TRI, edge_clus(l)) for l in TRI), 3)
        assert Eeta == F(5, 9)
        pp = p * (1 - p)
        assert var == rho**2 * Eeta / (q * pp) + (1 - rho) ** 2 / (n * (1 - q) * pp)
        assert var == 5 / (q * pp) + F(4) / (3 * (1 - q) * pp)
        # var_tauM_mix_ge_inv_n with delta = 2, W = n = 3
        assert F(2) / (3 * q * pp) <= var


def test_jw_inW_sq_le():
    """inW_sq_le: W_in^2 <= n^3 eta / delta, for weights in [0, 1/delta] with row sums <= 1."""
    delta = 2
    for l in TRI:
        c = edge_clus(l)
        win = sum(tri_v(i, j) for i in TRI for j in TRI if c[i] == c[j])
        assert win**2 <= F(27) * eta(TRI, c) / delta


def test_var_tauM_const_fixed_clustering():
    """var_tauM_const for one fixed clustering (the point-mass mixture used by
    exists_cycle_var_tauM_mix_lt): rho^2 eta/(q p(1-p)) + (1-rho)^2/(n(1-q) p(1-p))."""
    units = [0, 1, 2, 3]
    clus = {i: i // 2 for i in units}
    for q, p in QP:
        _, v1 = mixed_moments(q, p, F(2), units, clus, lambda i, z: F(1))
        pp = p * (1 - p)
        assert v1 == 4 * eta(units, clus) / (q * pp) + F(1) / (4 * (1 - q) * pp)


# --- Lemma 5, corrected (JiangWangRegression.lean) ---------------------------------------------


def _solve(A, b):
    n = len(A)
    M = [row[:] + [bi] for row, bi in zip(A, b)]
    for c in range(n):
        r = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[r] = M[r], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]


def _det3(A):
    return (
        A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
        - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
        + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
    )


def _ols(X, Y):
    k = len(X[0])
    XtX = [[sum(r[a] * r[b] for r in X) for b in range(k)] for a in range(k)]
    XtY = [sum(r[a] * y for r, y in zip(X, Y)) for a in range(k)]
    return _solve(XtX, XtY)


def _reg_matrix(v, z, units):
    return [[F(1), F(z[i]), sum(v(i, j) * z[j] for j in units)] for i in units]


def w_v(i, j):
    return F(1) if (i, j) == (1, 0) else F(0)


def test_jw_lemma5_witness():
    units = [0, 1, 2]
    z = {0: 1, 1: 0, 2: 0}
    X = _reg_matrix(w_v, z, units)
    assert X == [[1, 1, 0], [1, 0, 1], [1, 0, 0]]
    XtX = [[sum(r[a] * r[b] for r in X) for b in range(3)] for a in range(3)]
    assert _det3(XtX) == 1  # wRank
    for a, b, g, wbar in [(F(1), F(2), F(3), F(1, 2)), (F(-2), F(1, 3), F(5), F(7))]:
        ests = []
        for eps in ([1, -2, 3], [-1, 2, -3]):
            Y = [a + b * z[i] + g * X[i][2] + eps[i] for i in units]
            th = _ols(X, Y)
            ests.append(th[1] + th[2] * wbar)
        assert ests[0] != b + g * wbar
        assert (ests[0] + ests[1]) / 2 == b + g * wbar


def test_jw_lemma5_all_control_singular():
    units = [0, 1, 2]
    X = _reg_matrix(w_v, {i: 0 for i in units}, units)
    XtX = [[sum(r[a] * r[b] for r in X) for b in range(3)] for a in range(3)]
    assert _det3(XtX) == 0


# --- Theorem 3 with real exponential clocks (JiangWangClocks.lean) ---------------------------
# Exact checks. The order of independent Exp(w_g) clocks is Plackett-Luce with weights w, so the
# winning events of Algorithm 2 can be computed exactly by enumerating orderings, both for
# rational rates (F) and for the witness's irrational Perron vector in Q(sqrt 2).


class QSqrt2:
    """a + b*sqrt(2) with rational a, b."""

    def __init__(self, a, b=0):
        self.a = F(a)
        self.b = F(b)

    def __add__(self, o):
        o = _q(o)
        return QSqrt2(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __sub__(self, o):
        o = _q(o)
        return QSqrt2(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        o = _q(o)
        return QSqrt2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def inv(self):
        d = self.a * self.a - 2 * self.b * self.b
        return QSqrt2(self.a / d, -self.b / d)

    def __truediv__(self, o):
        return self * _q(o).inv()

    def __eq__(self, o):
        o = _q(o)
        return self.a == o.a and self.b == o.b

    def __repr__(self):
        return f"{self.a} + {self.b}*sqrt2"


def _q(x):
    return x if isinstance(x, QSqrt2) else QSqrt2(x)


def _zero_like(x):
    return QSqrt2(0) if isinstance(x, QSqrt2) else F(0)


def plackett_luce(weights):
    """Exact law of the order of independent Exp(w_g) clocks: {ordering: probability}."""
    parts = list(range(len(weights)))
    law = {}
    for order in itertools.permutations(parts):
        prob = _q(1) if isinstance(weights[0], QSqrt2) else F(1)
        rest = list(order)
        for g in order:
            total = _zero_like(weights[0])
            for h in rest:
                total = total + weights[h]
            prob = prob * (weights[g] / total)
            rest.remove(g)
        law[order] = prob
    return law


def meets(V):
    return [[h for h in range(len(V)) if V[g] & V[h]] for g in range(len(V))]


def sel_prob(V, weights, g):
    m = meets(V)
    total = _zero_like(weights[0])
    for order, prob in plackett_luce(weights).items():
        pos = {h: k for k, h in enumerate(order)}
        if all(pos[g] < pos[h] for h in m[g] if h != g):
            total = total + prob
    return total


# Path 0-1-2-3, parts {0,1}, {1,2}, {2,3}: the witness of `E_tauM_partClusterR_path4`.
PATH_V = [{0, 1}, {1, 2}, {2, 3}]
SQRT2 = QSqrt2(0, 1)
PATH_W = [QSqrt2(1), SQRT2, QSqrt2(1)]
PATH_LAM = QSqrt2(1, 1)


def test_path_perron_vector_is_irrational_eigenvector():
    m = meets(PATH_V)
    assert m == [[0, 1], [0, 1, 2], [1, 2]]
    for g in range(3):
        s = QSqrt2(0)
        for h in m[g]:
            s = s + PATH_W[h]
        assert s == PATH_LAM * PATH_W[g]  # Mw = lam w, lam = 1 + sqrt 2 (path_heig)
    # no rational positive eigenvector: the Perron vector is (1, sqrt2, 1) up to scale
    assert PATH_W[1].b != 0


def test_race_formula_plackett_luce_rational():
    # P(g wins) = w_g / sum_{h meets g} w_h (race_prob), rational and non-integer rates
    V = [{0, 1}, {1, 2}, {2, 3}, {3, 0}, {4, 5}]
    w = [F(1, 3), F(5, 2), F(2), F(7, 5), F(3)]
    m = meets(V)
    for g in range(len(V)):
        expected = w[g] / sum(w[h] for h in m[g])
        assert sel_prob(V, w, g) == expected


def test_race_formula_token_model_integer_rates():
    # For integer rates the token ranking of JiangWangAlgorithm2.lean gives the same law:
    # part g wins iff its best token tops all tokens of the parts it meets.
    V = [{0, 1}, {1, 2}, {2, 3}]
    w = [2, 1, 3]
    m = meets(V)
    tokens = [(g, a) for g in range(3) for a in range(w[g])]
    n_perm = 0
    wins = [0, 0, 0]
    for order in itertools.permutations(tokens):
        n_perm += 1
        first = {}
        for k, (g, _) in enumerate(order):
            first.setdefault(g, k)
        for g in range(3):
            if all(first[g] < first[h] for h in m[g] if h != g):
                wins[g] += 1
    for g in range(3):
        assert F(wins[g], n_perm) == F(w[g], sum(w[h] for h in m[g]))
        assert F(wins[g], n_perm) == sel_prob(V, [F(x) for x in w], g)


def test_path_witness_same_cluster_prob_and_unbiased():
    # Each part wins with probability 1/lam = sqrt2 - 1 (Pr_sameCluster_real) and the mixed
    # estimator with rho = lam is unbiased: rho * sum v_ij P(same) = W (eq. (9)).
    inv_lam = PATH_LAM.inv()
    assert inv_lam == QSqrt2(-1, 1)
    for g in range(3):
        assert sel_prob(PATH_V, PATH_W, g) == inv_lam
    # the winning parts never meet (selR_eq_of_meet): joint law of winners
    m = meets(PATH_V)
    for order in plackett_luce(PATH_W):
        pos = {h: k for k, h in enumerate(order)}
        winners = [g for g in range(3) if all(pos[g] < pos[h] for h in m[g] if h != g)]
        for g in winners:
            for h in winners:
                assert g == h or not (PATH_V[g] & PATH_V[h])
    # weights 1/2 on the path's edges; every edge lies in exactly one part
    edges = [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2)]
    W = F(len(edges), 2)
    part_of = {(0, 1): 0, (1, 2): 1, (2, 3): 2}
    e_inw = QSqrt2(0)
    for i, j in edges:
        k = part_of[(min(i, j), max(i, j))]
        e_inw = e_inw + F(1, 2) * sel_prob(PATH_V, PATH_W, k)
    assert PATH_LAM * e_inw == QSqrt2(W)
    # with the wrong weight (rho = 2) the estimator would be biased
    assert QSqrt2(2) * e_inw != QSqrt2(W)



def _nonneg(x):
    """Exact sign test for a + b*sqrt2 >= 0."""
    a, b = x.a, x.b
    if a >= 0 and b >= 0:
        return True
    if a <= 0 and b <= 0:
        return a == 0 and b == 0
    return a * a >= 2 * b * b if a > 0 else 2 * b * b >= a * a


def test_path_witness_real_clock_variance_bound():
    """var_tauM_partClusterR_path4: on the path witness, Algorithm 2 with clocks
    Exp(1), Exp(sqrt2), Exp(1) and rho = 1 + sqrt2 has, for the constant instance,
    Var = rho^2 E[eta]/(qp(1-p)) + (1-rho)^2/(n(1-q)p(1-p)) (var_tauM_const_mix) >= 9/(32 qp(1-p))."""
    units = [0, 1, 2, 3]
    m = meets(PATH_V)
    law = {}  # clustering (as a tuple of cluster labels) -> probability
    for order, prob in plackett_luce(PATH_W).items():
        pos = {h: k for k, h in enumerate(order)}
        winners = [g for g in range(3) if all(pos[g] < pos[h] for h in m[g] if h != g)]
        clus = {i: ("u", i) for i in units}
        for g in winners:
            for i in PATH_V[g]:
                clus[i] = ("p", g)
        key = tuple(clus[i] for i in units)
        law[key] = law.get(key, QSqrt2(0)) + prob
    assert sum((pr for pr in law.values()), QSqrt2(0)) == QSqrt2(1)  # clusterLaw.p_sum
    e_eta = QSqrt2(0)
    for key, pr in law.items():
        e_eta = e_eta + pr * eta(units, dict(zip(units, key)))
    # rho E[W_in] = W (the hypothesis of var_tauM_mix_ge, from Lemma 6's condition)
    edges = [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2)]
    e_inw = QSqrt2(0)
    for key, pr in law.items():
        win = sum(F(1, 2) for i, j in edges if key[i] == key[j])
        e_inw = e_inw + pr * win
    assert PATH_LAM * e_inw == QSqrt2(3)
    rho = PATH_LAM
    n, delta, W = 4, 2, 3
    assert F(delta * W**2, n**3) == F(9, 32)
    # rho_sq_E_eta_ge: rho^2 E[eta] >= delta W^2/n^3
    assert _nonneg(rho * rho * e_eta - F(9, 32))
    for q, p in QP:
        pp = p * (1 - p)
        one_m_rho = QSqrt2(1) - rho
        var = rho * rho * e_eta / (q * pp) + one_m_rho * one_m_rho / (n * (1 - q) * pp)
        assert _nonneg(var - F(9, 32) / (q * pp))


# --- Item 4: Algorithm 1's signed-weight bound needs its (1 + n/W)^2 factor (JiangWangSigned.lean)


def _sgn_instance(G):
    """Units (g, r), G gadgets of 4; weights of `Signed.sv`, clustering `sclus`, matching `spi`."""
    a = F(1, 3)
    b = F(2, 3) - F(1, 16 * G)
    units = [(g, r) for g in range(G) for r in range(4)]

    def v(i, j):
        if i[0] != j[0] or i[1] == j[1]:
            return F(0)
        s = {i[1], j[1]}
        if s in ({0, 1}, {2, 3}):
            return a
        if s == {1, 3}:
            return -b
        return F(0)

    clus = {i: i[1] == 3 for i in units}
    partner = {0: 1, 1: 0, 2: 3, 3: 2}
    spi = {i: (i[0], partner[i[1]]) for i in units}
    return units, v, clus, spi


def _sgn_inW(units, v, clus):
    return sum(v(i, j) for i in units for j in units if clus[i] == clus[j])


def _sgn_jwS(q, p, units, v, clus):
    n = len(units)
    W = sum(v(i, j) for i in units for j in units)
    rho = W / _sgn_inW(units, v, clus)
    sizes = {}
    for i in units:
        sizes[clus[i]] = sizes.get(clus[i], 0) + 1
    eta = F(sum(s * s for s in sizes.values()), n * n)
    return (
        rho**2 * eta / q
        + rho**2 * F(max(sizes.values()), n) * (p * (1 - p))
        + (1 - rho) ** 2 / (n * (1 - q))
    )


def _sgn_var_tauM(G):
    """Exact Var of tau_M by enumerating every site of the mixed design (q = p = 1/2)."""
    units, v, clus, _ = _sgn_instance(G)
    n = len(units)
    q = p = F(1, 2)
    W = sum(v(i, j) for i in units for j in units)
    rho = W / _sgn_inW(units, v, clus)
    cl = [False, True]
    k = 2 * len(cl) + n
    vals = []
    for bits in itertools.product([0, 1], repeat=k):
        arm = dict(zip(cl, bits[0:2]))
        coin = dict(zip(cl, bits[2:4]))
        ucoin = dict(zip(units, bits[4:]))
        z = {i: (coin[clus[i]] if arm[clus[i]] else ucoin[i]) for i in units}
        tc = tb = F(0)
        for i in units:
            y = 1 + z[i]  # alpha = beta = 1, gamma = 0
            h = F(z[i]) / p - F(1 - z[i]) / (1 - p)
            if arm[clus[i]]:
                tc += h * y
            else:
                tb += h * y
        tc /= n * q
        tb /= n * (1 - q)
        vals.append(rho * tc + (1 - rho) * tb)
    m = sum(vals) / len(vals)
    return sum((x - m) ** 2 for x in vals) / len(vals), rho


def _sgn_involutions(xs):
    if not xs:
        yield {}
        return
    x, rest = xs[0], xs[1:]
    for m in _sgn_involutions(rest):
        yield {**m, x: x}
    for k, y in enumerate(rest):
        for m in _sgn_involutions(rest[:k] + rest[k + 1 :]):
            yield {**m, x: y, y: x}


def test_jw_signed_instance_hypotheses():
    q = p = F(1, 2)
    for G in (1, 2, 3, 5):
        units, v, clus, spi = _sgn_instance(G)
        n = len(units)
        assert all(v(i, i) == 0 for i in units)
        assert all(sum(abs(v(i, j)) for j in units) <= 1 for i in units)
        assert sum(v(i, j) for i in units for j in units) == F(1, 8)  # W = 1/8 = o(n)
        assert all(
            sum(1 for j in units if v(i, j) != 0 or v(j, i) != 0) <= 2 for i in units
        )
        assert all(spi[spi[i]] == i for i in units)
        assert _sgn_inW(units, v, clus) == F(2 * G, 3)
        mclus = {i: frozenset({i, spi[i]}) for i in units}
        assert _sgn_inW(units, v, mclus) == F(4 * G, 3)
        Sc = _sgn_jwS(q, p, units, v, clus)
        Sm = _sgn_jwS(q, p, units, v, mclus)
        assert Sc <= Sm
        # the Lean proof's bound: Sm - Sc >= (15G - 9)/(1024 G^3)
        assert Sm - Sc >= F(15 * G - 9, 1024 * G**3)
        assert n == 4 * G


def test_jw_signed_matching_is_maximum():
    for G in (1, 2):
        units, v, _, spi = _sgn_instance(G)

        def mval(pi, units=units, v=v):
            return sum(v(i, pi[i]) for i in units if pi[i] != i)

        best = max(mval(pi) for pi in _sgn_involutions(units))
        assert best == mval(spi) == F(4 * G, 3)


def test_jw_signed_variance_does_not_vanish():
    for G in (1, 2):
        var, rho = _sgn_var_tauM(G)
        n = 4 * G
        eta = F(5, 8)
        assert rho == F(3, 16 * G)
        # closed form from var_tauM, var_tauC/B_noInt, cov_tauC_tauB_noInt (q = p = 1/2)
        assert (
            var
            == rho**2 * 19 * eta
            + (1 - rho) ** 2 * (F(18, n) + eta)
            - 2 * rho * (1 - rho) * eta
        )
        assert var >= F(3, 16)  # signed_var_ge
        # a factor-free bound K Delta^2/(n p(1-p)) = 4K/G fails once G > 64K/3
        K = 1
        G2 = 22 * K + 1
        assert 4 * F(K, G2) < F(3, 16)


# --- Algorithm 1's merge loop (template.tex, Algorithm 1), exact ------------------------------


def alg1_merge_loop(n, v, init, q, p):
    """Run the paper's greedy loop from the clustering `init` (a list of sets of units 0..n-1):
    merge the pair of clusters with the largest decrease of S = jwS while it is positive.
    `v` maps (i, j) to the weight. Returns (clusters, rho, eta) of the output."""
    W = sum(v.values())
    cl = {k: frozenset(c) for k, c in enumerate(init)}
    lab = {u: k for k, c in cl.items() for u in c}
    cross, win = {}, F(0)
    for (i, j), w in v.items():
        a, b = lab[i], lab[j]
        if a == b:
            win += w
        else:
            key = (min(a, b), max(a, b))
            cross[key] = cross.get(key, 0) + w
    sumsq = sum(len(c) ** 2 for c in cl.values())
    mx = max(len(c) for c in cl.values())

    def s_val(win, sumsq, mx):
        rho = W / win
        return (
            rho**2 * F(sumsq, n * n) / q
            + rho**2 * F(mx, n) * p * (1 - p)
            + (1 - rho) ** 2 / (n * (1 - q))
        )

    cur, nxt = s_val(win, sumsq, mx), len(cl)
    while True:
        best, bs = None, cur
        for a, b in itertools.combinations(sorted(cl), 2):
            w2 = win + cross.get((a, b), 0)
            if w2 == 0:
                continue
            s = s_val(
                w2,
                sumsq + 2 * len(cl[a]) * len(cl[b]),
                max(mx, len(cl[a]) + len(cl[b])),
            )
            if s < bs:
                best, bs = (a, b), s
        if best is None:
            break
        a, b = best
        win += cross.pop((a, b), 0)
        sumsq += 2 * len(cl[a]) * len(cl[b])
        mx = max(mx, len(cl[a]) + len(cl[b]))
        cl[nxt] = cl.pop(a) | cl.pop(b)
        new = {}
        for (c, d), w in cross.items():
            c2, d2 = (nxt if c in (a, b) else c), (nxt if d in (a, b) else d)
            key = (min(c2, d2), max(c2, d2))
            new[key] = new.get(key, 0) + w
        cross, cur, nxt = new, bs, nxt + 1
    return list(cl.values()), W / win, F(sumsq, n * n)


def var_no_interference_half(rho, eta, n):
    """Var tau_M at q = p = 1/2 for y_i(1) = 2, y_i(0) = 1 (no interference), any clustering."""
    return (
        19 * rho**2 * eta
        + (1 - rho) ** 2 * (F(18, n) + eta)
        - 2 * rho * (1 - rho) * eta
    )


def test_var_no_interference_half_formula():
    """The closed form used below, against full enumeration of the mixed design."""
    units = list(range(6))
    for clus in ({i: i // 3 for i in units}, {i: min(i, 2) for i in units}):
        n = len(units)
        for rho in (F(1, 7), F(2), F(-1, 3)):
            m, var = mixed_moments(
                F(1, 2), F(1, 2), rho, units, clus, lambda i, z: F(1 + z[i])
            )
            assert m == 1
            assert var == var_no_interference_half(rho, eta(units, clus), n)


def test_jw_signed_gadget_greedy_stops_early():
    """On the JiangWangSigned gadget the paper's merge loop, started at the pair matching, never
    reaches the two-cluster clustering `sclus`: it makes no merge for G = 1 and stops at several
    clusters of at most 4 units for G = 2, 3, 5. So `var_tauM_signed_unbounded` is about the
    surrogate form S <= S(matching), not about outputs of Algorithm 1."""
    q = p = F(1, 2)
    expect = {1: [2, 2], 2: [2, 2, 4], 3: [2, 2, 4, 4], 5: [2, 2, 4, 4, 4, 4]}
    for G, sizes in expect.items():
        units, v, clus, spi = _sgn_instance(G)
        idx = {u: k for k, u in enumerate(units)}
        vv = {(idx[i], idx[j]): v(i, j) for i in units for j in units if v(i, j) != 0}
        init = [{idx[i], idx[spi[i]]} for i in units if idx[i] < idx[spi[i]]]
        out, _, _ = alg1_merge_loop(4 * G, vv, init, q, p)
        assert sorted(len(c) for c in out) == sizes
        target = {
            frozenset(idx[u] for u in units if clus[u]),
            frozenset(idx[u] for u in units if not clus[u]),
        }
        assert set(out) != target


def signed_cycle(n, w0=F(1, 8), a=F(1, 2)):
    """Cycle on n (even) units: +a on edges (2k, 2k+1), -b on (2k+1, 2k+2 mod n), b = a - w0/n,
    weights symmetric. W = w0, absolute row sums 1 - w0/n, Delta = 2."""
    b = a - w0 / n
    v = {}
    for k in range(n // 2):
        v[(2 * k, 2 * k + 1)] = v[(2 * k + 1, 2 * k)] = a
        j = (2 * k + 2) % n
        v[(2 * k + 1, j)] = v[(j, 2 * k + 1)] = -b
    return v


def test_signed_cycle_greedy_outputs_need_the_factor():
    """Numerical evidence (not a proof) that actual Algorithm 1 outputs need the (n/W)^2 factor.
    On `signed_cycle(n)` (W = 1/8, Delta = 2, the +a edges are the unique maximum weight
    matching) the merge loop absorbs negative edges, because with rho small the (1 - rho)^2 term
    of S rewards raising rho; it stops at arcs of about sqrt(8n) units. Then n Var tau_M grows
    (exact closed form at q = p = 1/2, y(1) = 2, y(0) = 1, gamma = 0), so no bound K Delta^2/n
    holds for these outputs. Recorded for n = 16, 32, 64; floats give 42.8, 47.6, 71.0 for
    n = 128, 256, 512."""
    q = p = F(1, 2)
    seen = []
    for n, sizes in ((16, [8, 8]), (32, [8, 8, 16]), (64, [16, 16, 16, 16])):
        v = signed_cycle(n)
        assert sum(v.values()) == F(1, 8)
        assert all(
            sum(abs(w) for (i, _), w in v.items() if i == u) <= 1 for u in range(n)
        )
        out, rho, eta_ = alg1_merge_loop(
            n, v, [{2 * k, 2 * k + 1} for k in range(n // 2)], q, p
        )
        assert sorted(len(c) for c in out) == sizes
        var = var_no_interference_half(rho, eta_, n)
        seen.append(n * var)
    assert seen[0] < seen[1] < seen[2]
    assert seen[2] > 31


def test_path_no_integer_eigenvector_bounded_search():
    """path_no_integer_rates, checked over positive integer rates up to 40."""
    for w in itertools.product(range(1, 41), repeat=3):
        lam = F(w[0] + w[1], w[0])
        assert not (w[0] + w[1] + w[2] == lam * w[1] and w[1] + w[2] == lam * w[2])


# --- Step-9 review additions (JiangWangStarMatching, JiangWangWeightInvariant, JiangWangPerron) --


def star_w(n):
    """`starW n`: every unit i >= 1 points at the hub 0, the hub points at unit 1."""
    return {
        (i, j): F(1)
        for i in range(n)
        for j in range(n)
        if (i != 0 and j == 0) or (i == 0 and j == 1)
    }


def _pair_clusterings(n):
    """Every partition of range(n) into blocks of at most two units (all matchings)."""
    if n == 0:
        yield []
        return
    for rest in _pair_clusterings(n - 1):
        yield rest + [{n - 1}]
        for k, blk in enumerate(rest):
            if len(blk) == 1:
                yield rest[:k] + [blk | {n - 1}] + rest[k + 1 :]


def test_theorem6_star_counterexample():
    """totW_starW_gt_two_mul_inW: out-degree d = 1, W = n, every pair clustering has
    2 d W_in < W once n >= 5 (and W_in <= 2 always)."""
    for n in range(2, 9):
        v = star_w(n)
        assert all(sum(1 for (i, _) in v if i == u) == 1 for u in range(n))  # d = 1
        W = sum(v.values())
        assert W == n
        best = max(
            sum(w for (i, j), w in v.items() if any(i in b and j in b for b in part))
            for part in _pair_clusterings(n)
        )
        assert best <= 2
        if n >= 5:
            assert 2 * 1 * best < W


def test_remark_before_lemma6_single_edge():
    """rho_pr_same_of_weightInvariant: with weight 1 on one edge (a, b), eq. (9)'s bias is
    gamma (rho P_ab - 1)/n, so unbiasedness at gamma != 0 forces rho P_ab = 1. Checked on the
    triangle's uniform edge clustering, where P = 1/3: rho = 3 is unbiased, rho = 2 is not."""
    q, p = F(1, 3), F(1, 4)
    gamma = F(1)
    for a, b in itertools.permutations(TRI, 2):

        def y(i, z, a=a, b=b):
            return gamma * (z[b] if i == a else 0)

        tte = gamma / 3
        for rho, unbiased in ((F(3), True), (F(2), False)):
            mean = sum(
                mixed_moments(q, p, rho, TRI, edge_clus(l), y)[0] for l in TRI
            ) / 3
            assert (mean == tte) == unbiased
            assert mean - tte == gamma * (rho * F(1, 3) - 1) / 3


def _perron(M, iters=2000):
    import numpy as np

    x = np.ones(len(M))
    A = np.array(M, dtype=float)
    for _ in range(iters):
        x = A @ x
        x = x / x.sum()
    lam = (A @ x)[0] / x[0]
    return lam, x


def test_theorem3_connected_incidence_matrix_perron():
    """isIrreducible_incM, exists_perron_incM, norm_le_of_incM_eigen on small connected
    networks (path, star, triangle with a tail): M is irreducible, its Perron vector is
    positive, and its eigenvalue is the spectral radius."""
    import numpy as np

    nets = {
        "path5": [{0, 1}, {1, 2}, {2, 3}, {3, 4}],
        "star5": [{0, 1}, {0, 2}, {0, 3}, {0, 4}],
        "tri_tail": [{0, 1, 2}, {2, 3}, {3, 4}],
    }
    for V in nets.values():
        u = len(V)
        M = [[1 if V[g] & V[h] else 0 for h in range(u)] for g in range(u)]
        reach = np.linalg.matrix_power(np.eye(u) + np.array(M), u)
        assert (reach > 0).all()  # irreducible
        lam, x = _perron(M)
        assert (x > 0).all()
        assert np.allclose(np.array(M) @ x, lam * x)
        assert abs(lam - max(abs(np.linalg.eigvals(np.array(M, dtype=float))))) < 1e-9
    # disconnected: an isolated edge next to a two-edge path has Perron roots 1 and 2
    M = [[1, 0, 0], [0, 1, 1], [0, 1, 1]]
    eig = sorted(np.linalg.eigvals(np.array(M, dtype=float)).real)
    assert np.allclose(eig, [0, 1, 2])


def test_lemma9_pairwise_reading_fails_parity_family():
    """Lemma 9 with D counting pairwise dependence is false. The 2^k - 1 parities
    X_S = prod_{i in S} e_i of k Rademacher signs are pairwise independent (D = 1), mean zero,
    |X_S| = 1 and sigma^2 = n. The bound is (1 + sqrt(28/pi))/sqrt(n), but the sum is
    prod(1 + e_i) - 1 in {-1, 2^k - 1}, so W1(W, Z) >= E|Z| - E|W| = sqrt(2/pi) - E|W|."""
    import math

    for k in range(2, 8):
        n = 2**k - 1
        subsets = [S for r in range(1, k + 1) for S in itertools.combinations(range(k), r)]
        assert len(subsets) == n
        # pairwise independence: X_S X_T = X_{S xor T}, a nonconstant parity for S != T
        signs = list(itertools.product([-1, 1], repeat=k))
        for S, T in itertools.combinations(subsets[: min(n, 7)], 2):
            joint = {}
            for e in signs:
                xs = math.prod(e[i] for i in S)
                xt = math.prod(e[i] for i in T)
                joint[(xs, xt)] = joint.get((xs, xt), 0) + 1
            assert all(c == len(signs) // 4 for c in joint.values()) and len(joint) == 4
        E_abs_sum = F(
            sum(abs(sum(math.prod(e[i] for i in S) for S in subsets)) for e in signs),
            len(signs),
        )
        assert E_abs_sum == 2 * (1 - F(1, 2**k))
        e_abs_w = float(E_abs_sum) / math.sqrt(n)
        bound = (1 + math.sqrt(28 / math.pi)) / math.sqrt(n)
        lower = math.sqrt(2 / math.pi) - e_abs_w
        if k >= 6:
            assert lower > bound
