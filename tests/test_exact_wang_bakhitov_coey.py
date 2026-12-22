# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-arithmetic mirror of `ExperimentLib/Papers/WangBakhitovCoey/`.

Wang, Bakhitov & Coey, "Experimentation on Endogenous Graphs" (arXiv:2410.09267v2). Every check
enumerates the Bernoulli(p) design over the randomization units in exact rational arithmetic
(`fractions.Fraction`).

Conventions follow the Lean files: `E[a][r](z)` is the edge potential outcome, `x_a` sums
`T_r e_ar(T) w_ar`, `y_a = alpha_a + beta_a x_a`, `beta_hat = y (z_u - E z_u) / Cov(x, z_u)`
(`0` when the covariance is `0`, as Lean's `x / 0 = 0`), `W_hat` is the AIPW roll-out degree with
anchor exposure `c = 1[(a, r) in G]`, and `mu_hat = mean_a beta_hat W_hat`.
"""

import itertools
import random
from fractions import Fraction as F
from math import comb, erf, sqrt

import pytest

# ---------------------------------------------------------------------------------------------
# the design


def assignments(m, p):
    for z in itertools.product((0, 1), repeat=m):
        prob = F(1)
        for zr in z:
            prob *= p if zr else 1 - p
        yield z, prob


def expect(m, p, stat):
    return sum(prob * stat(z) for z, prob in assignments(m, p))


def var(m, p, stat):
    mu = expect(m, p, stat)
    return expect(m, p, lambda z: (stat(z) - mu) ** 2)


def cov(m, p, f, g):
    mf, mg = expect(m, p, f), expect(m, p, g)
    return expect(m, p, lambda z: (f(z) - mf) * (g(z) - mg))


def div0(x, y):
    return F(0) if y == 0 else x / y


# ---------------------------------------------------------------------------------------------
# the model and the estimators


class Model:
    """`E[a][r]` maps an assignment tuple to 0/1."""

    def __init__(self, n_a, m, E, w, u, G, alpha, beta, p):
        self.n_a, self.m, self.E, self.w, self.u, self.G = n_a, m, E, w, u, G
        self.alpha, self.beta, self.p = alpha, beta, p

    def x(self, a, z):
        return sum(z[r] * self.E[a][r](z) * self.w[a][r] for r in range(self.m))

    def y(self, a, z):
        return self.alpha[a] + self.beta[a] * self.x(a, z)

    def zu(self, a, z):
        return sum(self.u[a][r] * z[r] for r in range(self.m))

    def beta_hat(self, a):
        ez = expect(self.m, self.p, lambda z: self.zu(a, z))
        c = cov(self.m, self.p, lambda z: self.x(a, z), lambda z: self.zu(a, z))
        return lambda z: div0(self.y(a, z) * (self.zu(a, z) - ez), c)

    def W_hat(self, a, z):
        p = self.p
        return sum(
            z[r] * self.w[a][r] * (self.E[a][r](z) - self.G[a][r]) / p + self.w[a][r] * self.G[a][r]
            for r in range(self.m)
        )

    def mu_hat(self):
        bh = [self.beta_hat(a) for a in range(self.n_a)]
        return lambda z: sum(bh[a](z) * self.W_hat(a, z) for a in range(self.n_a)) / self.n_a

    def W1(self, a):
        one = (1,) * self.m
        return sum(self.w[a][r] * self.E[a][r](one) for r in range(self.m))

    def tte(self):
        one, zero = (1,) * self.m, (0,) * self.m
        return sum(self.y(a, one) - self.y(a, zero) for a in range(self.n_a)) / self.n_a


def rdriven_edge(e0, e1, r):
    """An r-driven edge: `e_ar(T) = e1 if T_r else e0`."""
    return lambda z: e1 if z[r] else e0


def random_model(rng, n_a=2, m=3, p=None):
    """Random r-driven edges with an anchor graph `G` and an instrument `u >= 0` on `G` with
    `sum_r w_ar u_ar != 0` for every `a`."""
    p = p if p is not None else F(rng.choice([1, 1, 2, 3]), 4)
    while True:
        E, G, w, u = [], [], [], []
        for _a in range(n_a):
            Ea, Ga, wa, ua = [], [], [], []
            for r in range(m):
                if rng.random() < 0.4:
                    Ea.append(rdriven_edge(1, 1, r))
                    Ga.append(1)
                else:
                    Ea.append(rdriven_edge(rng.randint(0, 1), rng.randint(0, 1), r))
                    Ga.append(0)
                wa.append(F(rng.randint(-3, 3), rng.randint(1, 3)))
                ua.append(F(rng.randint(0, 2)) if Ga[-1] else F(0))
            E.append(Ea)
            G.append(Ga)
            w.append(wa)
            u.append(ua)
        if all(sum(w[a][r] * u[a][r] for r in range(m)) != 0 for a in range(n_a)):
            break
    alpha = [F(rng.randint(-4, 4)) for _ in range(n_a)]
    beta = [F(rng.randint(-4, 4), rng.randint(1, 2)) for _ in range(n_a)]
    return Model(n_a, m, E, w, u, G, alpha, beta, p)


SEEDS = range(25)


# ---------------------------------------------------------------------------------------------
# Lemma 1, eqs. (2)-(3), Lemma 2, Theorem 1


@pytest.mark.parametrize("seed", SEEDS)
def test_lemma1_cov(seed):
    M = random_model(random.Random(seed))
    one = (1,) * M.m
    for a in range(M.n_a):
        c = cov(M.m, M.p, lambda z: M.x(a, z), lambda z: M.zu(a, z))
        assert c == M.p * (1 - M.p) * sum(
            M.w[a][r] * M.u[a][r] * M.E[a][r](one) for r in range(M.m)
        )


@pytest.mark.parametrize("seed", SEEDS)
def test_eq2_eq3_lemma2(seed):
    M = random_model(random.Random(seed))
    for a in range(M.n_a):
        bh = M.beta_hat(a)
        assert expect(M.m, M.p, bh) == M.beta[a]
        assert expect(M.m, M.p, lambda z: M.W_hat(a, z)) == M.W1(a)
        assert expect(M.m, M.p, lambda z: bh(z) * M.W_hat(a, z)) == M.beta[a] * M.W1(a)


@pytest.mark.parametrize("seed", SEEDS)
def test_theorem1(seed):
    M = random_model(random.Random(seed))
    assert expect(M.m, M.p, M.mu_hat()) == M.tte()
    assert M.tte() == sum(M.beta[a] * M.W1(a) for a in range(M.n_a)) / M.n_a


def test_theorem1_counterexample():
    """Mixed-sign `w = (1, -1, 1)`, `u = (1, 1, 0)`, every edge always present: every printed
    condition holds, `Cov(x, z) = 0`, `E mu_hat = 0` (with `x/0 = 0`), the TTE is 1."""
    m = 3
    E = [[(lambda z: 1) for _ in range(m)]]
    M = Model(1, m, E, [[F(1), F(-1), F(1)]], [[F(1), F(1), F(0)]], [[1, 1, 1]], [F(0)], [F(1)],
              F(1, 2))
    assert cov(m, M.p, lambda z: M.x(0, z), lambda z: M.zu(0, z)) == 0
    assert expect(m, M.p, M.mu_hat()) == 0
    assert M.tte() == 1


# ---------------------------------------------------------------------------------------------
# Corollary 1 (unipartite)


def test_corollary1():
    """Two units, all edges present, `w = u = 1[a != r]`, `y_a = alpha + beta x + gamma T_a`."""
    rng = random.Random(7)
    for _ in range(10):
        p = F(rng.randint(1, 3), 4)
        al = [F(rng.randint(-3, 3)) for _ in range(2)]
        be = [F(rng.randint(-3, 3)) for _ in range(2)]
        ga = [F(rng.randint(-3, 3)) for _ in range(2)]
        w = [[F(0), F(1)], [F(1), F(0)]]

        def x(a, z):
            return sum(z[r] * w[a][r] for r in range(2))

        def y(a, z):
            return al[a] + be[a] * x(a, z) + ga[a] * z[a]

        def est(z):
            tot = F(0)
            for a in range(2):
                zu = x(a, z)  # u = w and every edge present
                ez = expect(2, p, lambda zz: x(a, zz))
                c = cov(2, p, lambda zz: x(a, zz), lambda zz: x(a, zz))
                bh = y(a, z) * (zu - ez) / c
                Wh = sum(z[r] * w[a][r] * 0 / p + w[a][r] for r in range(2))
                gh = y(a, z) * (z[a] - p) / (p * (1 - p))
                tot += bh * Wh + gh
            return tot / 2

        tte = sum(y(a, (1, 1)) - y(a, (0, 0)) for a in range(2)) / 2
        assert expect(2, p, est) == tte


# ---------------------------------------------------------------------------------------------
# Examples 1-3 (HT on the realized graph, Bernoulli(1/2))


def ht_endog(n_a, realized, Y, p, z):
    tot = F(0)
    for a in range(n_a):
        S = realized(a, z)
        if S:
            t = F(1)
            c = F(1)
            for r in S:
                t *= z[r]
                c *= 1 - z[r]
            tot += Y(a, z) * (t / p ** len(S) - c / (1 - p) ** len(S))
    return tot / n_a


def test_example1():
    y = F(5)
    est = lambda z: ht_endog(1, lambda a, z: [0] if z[0] else [], lambda a, z: y, F(1, 2), z)
    assert expect(1, F(1, 2), est) == y


def test_example2():
    y = [F(3), F(7)]
    realized = lambda a, z: [0] if (z[0] if a == 0 else not z[0]) else []
    est = lambda z: ht_endog(2, realized, lambda a, z: y[a], F(1, 2), z)
    assert expect(1, F(1, 2), est) == (y[0] - y[1]) / 2
    assert expect(1, F(1, 2), est) != y[0] - y[1]  # the printed value


def test_example3():
    y = [F(3), F(16)]
    realized = lambda a, z: [0] if a == 0 else ([0, 1] if z[0] else [1])
    est = lambda z: ht_endog(2, realized, lambda a, z: y[a], F(1, 2), z)
    assert expect(2, F(1, 2), est) == y[1] / 2
    assert expect(2, F(1, 2), est) != y[1] / 16  # the printed value
    # corrected case values
    assert est((0, 0)) == -y[0] - y[1]
    assert est((0, 1)) == -y[0] + y[1]
    assert est((1, 0)) == y[0]
    assert est((1, 1)) == y[0] + 2 * y[1]


def test_erl_eq_ht_one_unit():
    """With one randomization unit, ERL on the realized graph equals HT."""
    p = F(1, 3)
    for e0, e1 in itertools.product((0, 1), repeat=2):
        realized = lambda a, z: [0] if (e1 if z[0] else e0) else []
        for z in ((0,), (1,)):
            S = realized(0, z)
            erl = F(0) if not S else F(4) * (F(z[0]) - p) / (p * (1 - p))
            assert erl == ht_endog(1, realized, lambda a, z: F(4), p, z)


# ---------------------------------------------------------------------------------------------
# Theorem 3


def pval(m, p, S, z):
    s = S(z)
    return sum(prob for zz, prob in assignments(m, p) if s <= S(zz))


@pytest.mark.parametrize("seed", range(10))
def test_pvalue_valid(seed):
    rng = random.Random(seed)
    m, p = 3, F(rng.randint(1, 3), 4)
    table = {z: F(rng.randint(0, 3)) for z, _ in assignments(m, p)}  # ties on purpose
    S = table.__getitem__
    for k in range(0, 21):
        alpha = F(k, 20)
        size = sum(prob for z, prob in assignments(m, p) if pval(m, p, S, z) <= alpha)
        assert size <= alpha


@pytest.mark.parametrize("seed", range(10))
def test_null_variance(seed):
    """Variance display after Theorem 3 under the sharp null `beta = 0`."""
    M = random_model(random.Random(seed))
    M.beta = [F(0)] * M.n_a
    C = [sum(M.w[a][r] * M.G[a][r] for r in range(M.m)) for a in range(M.n_a)]
    bh = [M.beta_hat(a) for a in range(M.n_a)]
    mu_t = lambda z: sum(bh[a](z) * C[a] for a in range(M.n_a)) / M.n_a
    U = [sum(M.w[a][r] * M.u[a][r] for r in range(M.m)) for a in range(M.n_a)]
    rhs = sum(
        sum(M.alpha[a] * C[a] * M.u[a][r] / (M.n_a * U[a]) for a in range(M.n_a)) ** 2
        for r in range(M.m)
    ) / (M.p * (1 - M.p))
    assert var(M.m, M.p, mu_t) == rhs


def test_theorem3_printed_rule():
    """One unit, `y = 1`, `w = u = c = 1`: `|mu_tilde| = 2` always, so the `1 - alpha` quantile
    is 2 and "reject if `|mu_tilde| >= c_alpha`" rejects with probability 1."""
    p = F(1, 2)
    vals = {abs(F(1) * (z[0] - p) / (p * (1 - p)) * 1) for z, _ in assignments(1, p)}
    assert vals == {F(2)}


# ---------------------------------------------------------------------------------------------
# Witness (Theorem 2): each unit has two private randomization units, the second edge forms iff
# its unit is treated; `w = 1/2`, `u = 1[(a, 0)]`, `alpha = 0`, `beta = 1`, `p = 1/2`


def test_witness_summand():
    p = F(1, 2)
    E = [[rdriven_edge(1, 1, 0), rdriven_edge(0, 1, 1)]]
    M = Model(1, 2, E, [[F(1, 2), F(1, 2)]], [[F(1), F(0)]], [[1, 0]], [F(0)], [F(1)], p)
    mu = M.mu_hat()
    g = lambda z: 4 * (z[0] + z[1]) * (z[0] - F(1, 2)) * (F(1, 2) + z[1])
    for z, _ in assignments(2, p):
        assert mu(z) == g(z)
    assert expect(2, p, mu) == 1 == M.tte()
    assert var(2, p, mu) == F(21, 2)
    # Theorem 2 (i): Var <= K^2 d_A^3 d_R / n with K = M Wh / (p^2 (1 - p) Wl) = 8, d_A = 2,
    # d_R = 1 (one unit here)
    assert var(2, p, mu) <= 8**2 * 2**3


def test_witness_independent_units():
    """With two units, `n Var mu_hat = 21/2`."""
    p = F(1, 2)
    E = [[rdriven_edge(1, 1, 0), rdriven_edge(0, 1, 1), rdriven_edge(0, 0, 2),
          rdriven_edge(0, 0, 3)],
         [rdriven_edge(0, 0, 0), rdriven_edge(0, 0, 1), rdriven_edge(1, 1, 2),
          rdriven_edge(0, 1, 3)]]
    w = [[F(1, 2), F(1, 2), F(0), F(0)], [F(0), F(0), F(1, 2), F(1, 2)]]
    u = [[F(1), F(0), F(0), F(0)], [F(0), F(0), F(1), F(0)]]
    G = [[1, 0, 0, 0], [0, 0, 1, 0]]
    M = Model(2, 4, E, w, u, G, [F(0), F(0)], [F(1), F(1)], p)
    assert 2 * var(4, p, M.mu_hat()) == F(21, 2)


# ---------------------------------------------------------------------------------------------
# Lemma 3 and Theorem 2 (i) on random instances satisfying `ConsistencyHyp`


def random_thm2_model(rng, n_a=3, m=4):
    """Random r-driven edges, anchor graph `G`, `u >= 0` on `G` with `|V_a| > 0` and `w > 0` on
    `V_a` (signed elsewhere), so the signed lower bound of `ConsistencyHyp.wl` holds with `W_l > 0`."""
    p = F(rng.randint(1, 3), 4)
    E, G, w, u = [], [], [], []
    for _a in range(n_a):
        anchor_r = rng.randrange(m)  # guarantees |V_a| > 0
        Ea, Ga, wa, ua = [], [], [], []
        for r in range(m):
            is_anchor = r == anchor_r or rng.random() < 0.3
            if is_anchor:
                Ea.append(rdriven_edge(1, 1, r))
                Ga.append(1)
                uar = F(rng.randint(1, 2)) if r == anchor_r else F(rng.randint(0, 2))
                war = F(rng.randint(1, 3), rng.randint(1, 3))
            else:
                Ea.append(rdriven_edge(rng.randint(0, 1), rng.randint(0, 1), r))
                Ga.append(0)
                uar = F(0)
                war = F(rng.randint(-3, 3), rng.randint(1, 3))
            wa.append(war)
            ua.append(uar)
        E.append(Ea)
        G.append(Ga)
        w.append(wa)
        u.append(ua)
    alpha = [F(rng.randint(-3, 3)) for _ in range(n_a)]
    beta = [F(rng.randint(-3, 3), rng.randint(1, 2)) for _ in range(n_a)]
    return Model(n_a, m, E, w, u, G, alpha, beta, p)


def thm2_constants(M_):
    one = (1,) * M_.m
    R = [[r for r in range(M_.m) if M_.E[a][r](one)] for a in range(M_.n_a)]
    A = [[a for a in range(M_.n_a) if M_.E[a][r](one)] for r in range(M_.m)]
    Wl = min(len(R[a]) * M_.w[a][r] for a in range(M_.n_a) for r in range(M_.m) if M_.u[a][r] != 0)
    Wh = max(len(R[a]) * abs(M_.w[a][r]) for a in range(M_.n_a) for r in R[a])
    M = max(abs(M_.y(a, z)) for a in range(M_.n_a) for z, _ in assignments(M_.m, M_.p))
    return R, A, Wl, Wh, M


@pytest.mark.parametrize("seed", range(15))
def test_lemma3_theorem2_var(seed):
    Mo = random_thm2_model(random.Random(seed))
    R, A, Wl, Wh, M = thm2_constants(Mo)
    p = Mo.p
    assert Wl > 0
    K = M * Wh / (p**2 * (1 - p) * Wl)
    bh = [Mo.beta_hat(a) for a in range(Mo.n_a)]
    for a in range(Mo.n_a):
        for z, _ in assignments(Mo.m, p):
            assert abs(bh[a](z) * Mo.W_hat(a, z)) <= K * len(R[a])  # Lemma 3 (`abs_muA_le`)
    dA = max(len(Ra) for Ra in R)
    dR = max(len(Ar) for Ar in A)
    v = var(Mo.m, p, Mo.mu_hat())
    assert v <= K**2 * dA**3 * dR / Mo.n_a  # Theorem 2 (i) (`var_muHat_le`)


def test_theorem2_abs_w_counterexample():
    """Finding 1's instance satisfies Theorem 2 (a)-(d) with |w| in (c), W_l = W_h = 3, but not
    the signed (c), and the estimator is undefined (Cov = 0) at every replication size."""
    m = 3
    w = [F(1), F(-1), F(1)]
    u = [F(1), F(1), F(0)]
    R = list(range(m))  # every edge always present
    assert sum(1 for r in range(m) if u[r] != 0) > 0  # (a)
    assert all(ur >= 0 for ur in u)  # (b)
    Wl = Wh = F(3)
    assert all(Wl / len(R) <= abs(w[r]) <= Wh / len(R) for r in R)  # (c) with |w|
    assert not all(Wl / len(R) <= w[r] for r in range(m) if u[r] != 0)  # signed (c) fails
    for n_a in (1, 2):
        E = [[(lambda z: 1) for _ in range(n_a * m)] for _ in range(n_a)]
        W = [[w[r % m] if r // m == a else F(0) for r in range(n_a * m)] for a in range(n_a)]
        U = [[u[r % m] if r // m == a else F(0) for r in range(n_a * m)] for a in range(n_a)]
        G = [[1 if r // m == a else 0 for r in range(n_a * m)] for a in range(n_a)]
        Mo = Model(n_a, n_a * m, E, W, U, G, [F(0)] * n_a, [F(1)] * n_a, F(1, 2))
        # (d): |y| <= 2
        assert all(abs(Mo.y(a, z)) <= 2 for a in range(n_a) for z, _ in assignments(Mo.m, Mo.p))
        for a in range(n_a):
            assert cov(Mo.m, Mo.p, lambda z: Mo.x(a, z), lambda z: Mo.zu(a, z)) == 0
        assert Mo.tte() == 1
        assert expect(Mo.m, Mo.p, Mo.mu_hat()) == 0  # only with the x/0 = 0 convention


# ---------------------------------------------------------------------------------------------
# Remarks 1 and 3 (one analysis unit; Definitions 1 and 2 checked by enumeration)


def all_z(m):
    return list(itertools.product((0, 1), repeat=m))


def is_endog(E, Y, m):
    """Definition 2 for one analysis unit: `E[r](z)` edges, `Y(z)` outcomes."""
    for z in all_z(m):
        for zp in all_z(m):
            same_edges = all(E[r](z) == E[r](zp) for r in range(m))
            agree = all(z[r] == zp[r] for r in range(m) if E[r](z))
            if same_edges and agree and Y(z) != Y(zp):
                return False
    return True


def is_exog(e, Y, m):
    """Definition 1 for one analysis unit with fixed neighbors `e[r]`."""
    for z in all_z(m):
        for zp in all_z(m):
            if all(z[r] == zp[r] for r in range(m) if e[r]) and Y(z) != Y(zp):
                return False
    return True


def ever_edge(E, m):
    return [int(any(E[r](z) for z in all_z(m))) for r in range(m)]


def test_remark1():
    rng = random.Random(11)
    m = 3
    seen = set()
    for _ in range(200):
        e = [rng.randint(0, 1) for _ in range(m)]
        E = [(lambda z, er=er: er) for er in e]
        if rng.random() < 0.5:  # outcomes reading only e's neighbors, plus noise sometimes
            table = {}
            Y = lambda z: table.setdefault(tuple(z[r] for r in range(m) if e[r]), F(rng.randint(0, 3)))
        else:
            vals = {z: F(rng.randint(0, 1)) for z in all_z(m)}
            Y = vals.__getitem__
        lhs, rhs = is_endog(E, Y, m), is_exog(e, Y, m)
        assert lhs == rhs
        seen.add(lhs)
    assert seen == {True, False}


def test_remark3_counterexample():
    """Two randomization units; the edge to the first forms iff the second is treated, no edge to
    the second; `Y` is the number of edges. Definition 2 holds, Definition 1 fails for `E'`."""
    m = 2
    E = [lambda z: z[1], lambda z: 0]
    Y = lambda z: F(sum(E[r](z) for r in range(m)))
    assert is_endog(E, Y, m)
    eprime = ever_edge(E, m)
    assert eprime == [1, 0]
    assert not is_exog(eprime, Y, m)


@pytest.mark.parametrize("seed", range(20))
def test_remark3_rdriven(seed):
    """r-driven edges and any outcome of the realized graph and the realized neighbors'
    treatments: Definition 1 holds for `E'`."""
    rng = random.Random(seed)
    m = 3
    E = [rdriven_edge(rng.randint(0, 1), rng.randint(0, 1), r) for r in range(m)]
    table = {}

    def Y(z):
        S = tuple(r for r in range(m) if E[r](z))
        return table.setdefault((S, tuple(z[r] for r in S)), F(rng.randint(-3, 3)))

    assert is_endog(E, Y, m)
    assert is_exog(ever_edge(E, m), Y, m)


# ---------------------------------------------------------------------------------------------
# Theorem 3: the null law has mean 0


@pytest.mark.parametrize("seed", range(10))
def test_null_mean(seed):
    M = random_model(random.Random(seed))
    M.beta = [F(0)] * M.n_a
    C = [sum(M.w[a][r] * M.G[a][r] for r in range(M.m)) for a in range(M.n_a)]
    bh = [M.beta_hat(a) for a in range(M.n_a)]
    mu_t = lambda z: sum(bh[a](z) * C[a] for a in range(M.n_a)) / M.n_a
    assert expect(M.m, M.p, mu_t) == 0
    # `muTilde_null`: mu_tilde = sum_r (T_r - p) b_r
    U = [sum(M.w[a][r] * M.u[a][r] for r in range(M.m)) for a in range(M.n_a)]
    b = [sum(M.alpha[a] * C[a] * M.u[a][r] / (M.p * (1 - M.p) * U[a]) for a in range(M.n_a))
         / M.n_a for r in range(M.m)]
    for z, _ in assignments(M.m, M.p):
        assert mu_t(z) == sum((z[r] - M.p) * b[r] for r in range(M.m))


# ---------------------------------------------------------------------------------------------
# §3 exogeneity test. `W` is compared through `exp(W) = prod_a C(n_a, k_a) p^k_a (1-p)^(n_a-k_a)`,
# which is rational, so every comparison is exact.


def exp_loglik(p, z, e):
    out = F(1)
    for row in e:
        n = sum(row)
        k = sum(ear * zr for ear, zr in zip(row, z))
        out *= comb(n, k) * p**k * (1 - p) ** (n - k)
    return out


@pytest.mark.parametrize("p", [F(1, 2), F(1, 3), F(1, 5)])
@pytest.mark.parametrize("n_a, m", [(1, 1), (1, 5), (2, 4), (3, 3)])
def test_exogeneity_upper_rule_has_no_power(p, n_a, m):
    """Edges iff treated, `p <= 1/2` (`exog_upper_rule_power_zero`): the observed `W` is the null
    minimum, so `W > c_alpha` never happens. The two-sided test rejects as
    `exog_two_sided_power` says."""
    for z, _ in assignments(m, p):
        e = [list(z)] * n_a
        obs = exp_loglik(p, z, e)
        null = [(exp_loglik(p, zz, e), prob) for zz, prob in assignments(m, p)]
        assert obs == min(v for v, _ in null)
        upper = sum(prob for v, prob in null if v >= obs)
        lower = sum(prob for v, prob in null if v <= obs)
        assert upper == 1
        d = sum(z)
        assert lower <= p**d + (1 - p) ** d
        assert 2 * min(upper, lower) <= 2 * (p**d + (1 - p) ** d)


def test_exogeneity_upper_rule_large_p():
    """The bound `p <= 1/2` matters: for `p > 1/2` and treated edges of degree one, `W` is the null
    maximum, and the printed upper-tail rule does reject."""
    p, d = F(3, 4), 11
    e = [[int(a == r) for r in range(d)] for a in range(d)]
    obs = exp_loglik(p, (1,) * d, e)
    upper = sum(prob for zz, prob in assignments(d, p) if exp_loglik(p, zz, e) >= obs)
    assert upper == p**d < F(1, 20)


@pytest.mark.parametrize("seed", range(8))
def test_exogeneity_printed_rule_size(seed):
    """Under `H_0` the printed strict rule has size at most `alpha` (`exog_upper_rule_valid`), and
    so has the two-sided test (`exog_two_sided_valid`)."""
    rng = random.Random(seed)
    p, n_a, m = F(rng.randint(1, 3), 4), 3, 4
    e = [[rng.randint(0, 1) for _ in range(m)] for _ in range(n_a)]
    law = [(exp_loglik(p, z, e), prob) for z, prob in assignments(m, p)]
    for k in range(20):
        alpha = F(k, 20)
        # the upper quantile inf{c : Pr[W > c] <= alpha} is attained on the support
        q = min(v for v, _ in law if sum(pr for w, pr in law if w > v) <= alpha)
        assert sum(pr for v, pr in law if v > q) <= alpha
        two = 0
        for v, pr in law:
            up = sum(pw for w, pw in law if w >= v)
            lo = sum(pw for w, pw in law if w <= v)
            two += pr * (2 * min(up, lo) <= alpha)
        assert two <= alpha


def _power_law(atoms, n):
    out = {F(1): F(1)}
    for _ in range(n):
        new = {}
        for x, a in out.items():
            for y, b in atoms:
                new[x * y] = new.get(x * y, F(0)) + a * b
        out = new
    return out


def _times(a, b):
    out = {}
    for x, p in a.items():
        for y, q in b.items():
            out[x * y] = out.get(x * y, F(0)) + p * q
    return out


def chain_power(p, n, alpha):
    """The paper's second example, `n` disjoint copies: unit `a` always has an edge to `r_1`, and one
    to `r_2` iff `T_1 = 1`. Power of the upper-tail, lower-tail and two-sided tests of `W`."""
    q = 1 - p
    null1 = [(p, p), (q, q)]
    null2 = [(q * q, q * q), (2 * p * q, 2 * p * q), (p * p, p * p)]
    obs2 = [(2 * p * q, q), (p * p, p)]
    power = [F(0)] * 3
    for n2 in range(n + 1):
        weight = comb(n, n2) * p**n2 * q ** (n - n2)
        null = _times(_power_law(null1, n - n2), _power_law(null2, n2))
        for v, pr in _power_law(obs2, n2).items():
            v = v * q ** (n - n2)  # degree-one units are untreated
            up = sum(pw for w, pw in null.items() if w >= v)
            lo = sum(pw for w, pw in null.items() if w <= v)
            for i, pv in enumerate((up, lo, 2 * min(up, lo))):
                power[i] += weight * pr * (pv <= alpha)
    return power


def test_exogeneity_second_example():
    """In the paper's second example with `p < 1/2` the departure makes `W` LARGE: the printed upper
    tail has power and the lower tail does not. Hence the repair uses both tails."""
    up, lo, two = chain_power(F(1, 4), 16, F(1, 20))
    assert up > F(1, 10) and two > F(1, 20) and lo < F(1, 20)
    # one copy, given two edges, p = 1/2: `W` has exactly its null law, so no test based on `W`
    # can detect the departure
    half = F(1, 2)
    obs = {half: half, F(1, 4): half}
    null = {}
    for v in (F(1, 4), half, F(1, 4)):
        null[v] = null.get(v, F(0)) + v
    assert obs == null


# ---------------------------------------------------------------------------------------------
# Findings 1-3: further instances


def always(m):
    return [(lambda z: 1) for _ in range(m)]


def test_theorem1_positive_w_signed_u():
    """`Thm1SignedUCE`: the default weights `w = (1/2, 1/2)` with `u = (1, -1)`."""
    M = Model(1, 2, [always(2)], [[F(1, 2)] * 2], [[F(1), F(-1)]], [[1, 1]], [F(0)], [F(1)], F(1, 2))
    assert cov(2, M.p, lambda z: M.x(0, z), lambda z: M.zu(0, z)) == 0
    assert M.tte() == 1


def test_corollary1_counterexample():
    """`Cor1CE`: four units, every edge present, `w_aa = u_aa = 0`."""
    n = 4
    w = [[F([0, 1, -1, 1][(r - a) % n]) for r in range(n)] for a in range(n)]
    u = [[F([0, 1, 1, 0][(r - a) % n]) for r in range(n)] for a in range(n)]
    G = [[int(a != r) for r in range(n)] for a in range(n)]
    M = Model(n, n, [always(n)] * n, w, u, G, [F(0)] * n, [F(1)] * n, F(1, 2))
    for a in range(n):
        assert cov(n, M.p, lambda z: M.x(a, z), lambda z: M.zu(a, z)) == 0
    assert M.tte() == 1


def near_singular(eps):
    w = [F(1, 3), -(1 + eps) / 3, F(1, 3)]
    return Model(1, 3, [always(3)], [w], [[F(1), F(1), F(0)]], [[1, 1, 1]], [F(0)], [F(1)], F(1, 2))


def test_lemma3_counterexample():
    """`Lemma3CE`: `w = (1, -1.01, 1)/3`; the estimator is defined and the printed bound fails."""
    M = near_singular(F(1, 100))
    assert cov(3, M.p, lambda z: M.x(0, z), lambda z: M.zu(0, z)) == F(-1, 1200)
    one = (1, 1, 1)
    value = M.beta_hat(0)(one) * M.W_hat(0, one)
    assert value == F(-3267, 25)
    assert abs(value) > 1 * F(101, 100) * 3 / (F(1, 4) * F(1, 2) * 1)


def test_theorem2_variance_diverges_with_abs_w():
    """`n` disjoint copies of `near_singular(1/n)`: the estimator is defined and unbiased, (c) holds
    with `|w|`, `W_l = 1`, `W_h = 2`, `d_A = 3`, `d_R = 1`, and `Var mu_hat = Var_1/n` grows."""
    values = []
    for n in (10, 100, 1000, 10000):
        M = near_singular(F(1, n))
        assert expect(3, M.p, M.mu_hat()) == M.tte()
        assert all(F(1) <= 3 * abs(x) <= F(2) for x in M.w[0])
        values.append(var(3, M.p, M.mu_hat()) / n)
    assert all(F(4, 10) < v / n < F(5, 10) for v, n in zip(values[1:], (100, 1000, 10000)))


@pytest.mark.parametrize("n", [1, 2, 5, 8])
def test_theorem3_size_one_at_every_n(n):
    """One private anchor unit each, `y = (1, 0, ..., 0)`, `p = 1/2`: `|mu_tilde| = 2/n` always, so
    "reject if `|mu_tilde| >= c_alpha`" has size 1 at every `n`."""
    p = F(1, 2)
    y = [F(1)] + [F(0)] * (n - 1)
    vals = {abs(sum(y[a] * (z[a] - p) / (p * (1 - p)) for a in range(n)) / n)
            for z, _ in assignments(n, p)}
    assert vals == {F(2, n)}


def test_variance_proxy_anticonservative():
    """§5: the null variance of `mu_tilde` as a proxy for `Var mu_hat`. Exogenous graph, `n` private
    anchor edges, `w = u = alpha = beta = 1`, `p = 1/10`, where `mu_hat = mu_tilde` pointwise."""
    p = F(1, 10)
    M = Model(1, 1, [always(1)], [[F(1)]], [[F(1)]], [[1]], [F(1)], [F(1)], p)
    n_var = var(1, p, M.mu_hat())
    proxy = expect(1, p, lambda z: M.y(0, z) ** 2 / (p * (1 - p)))
    assert (n_var, proxy) == (F(361, 9), F(130, 9))
    coverage = erf(1.959964 * sqrt(float(proxy / n_var)) / sqrt(2))
    assert 0.755 < coverage < 0.765
    # at p = 1/2 the same design is conservative
    M.p = p = F(1, 2)
    assert expect(1, p, lambda z: M.y(0, z) ** 2 / (p * (1 - p))) > var(1, p, M.mu_hat())


def test_example3_erl_eq_ht():
    """Example 3 has two randomization units, not one; ERL on the realized graph is still HT."""
    p = F(1, 2)
    y = [F(3), F(16)]
    realized = lambda a, z: [0] if a == 0 else ([0, 1] if z[0] else [1])
    for z, _ in assignments(2, p):
        erl = F(0)
        for a in range(2):
            S = realized(a, z)
            erl += y[a] * (F(sum(z[r] for r in S), len(S)) - p) / (p * (1 - p) / len(S))
        assert erl / 2 == ht_endog(2, realized, lambda a, z: y[a], p, z)
