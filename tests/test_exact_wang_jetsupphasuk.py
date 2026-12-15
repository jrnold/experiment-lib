# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/WangJetsupphasuk/`.

Wang & Jetsupphasuk (arXiv:2106.15074v5), longitudinal unknown interference. Every check
enumerates the treatment histories and computes in exact rational arithmetic
(`fractions.Fraction`).

A sequential design gives each unit `k`, period `t` and full history `w` a probability
`kappa(k, t, w)` of treatment in period `t`; it may read only the first `t` periods of `w`
(no anticipation). Units draw independently within a period given the past. The propensity of
unit `j`'s history is the product of its own kernels.
"""

from __future__ import annotations

import itertools
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------- designs


def histories(n_units: int, T: int):
    """All joint histories: tuples of per-unit tuples of length T."""
    per_unit = list(itertools.product((0, 1), repeat=T))
    return list(itertools.product(per_unit, repeat=n_units))


def pmf(kappa, w, T):
    """Probability of the joint history w under the sequential design."""
    p = F(1)
    for t in range(T):
        for k, h in enumerate(w):
            q = kappa(k, t, w)
            p *= q if h[t] == 1 else 1 - q
    return p


def prop(kappa, j, a, w, T):
    """Propensity e_j(a; V_j) of history a for unit j, evaluated along w."""
    p = F(1)
    for t in range(T):
        q = kappa(j, t, w)
        p *= q if a[t] == 1 else 1 - q
    return p


def expect(kappa, n, T, f):
    return sum(pmf(kappa, w, T) * f(w) for w in histories(n, T))


def do_kappa(kappa, j, a):
    """Unit j's kernel replaced by a point mass on history a."""

    def k2(k, t, w):
        if k == j:
            return F(a[t])
        return kappa(k, t, w)

    return k2


def set_unit(w, j, a):
    return tuple(a if k == j else h for k, h in enumerate(w))


# ---------------------------------------------------------------------------- estimands


def amr(kappa, n, T, Y, Omega, a, literal=True):
    """AMR mu(a; d) = (1/N) sum_j avg_{i in Omega_j} mu_{i;j}(a).

    literal=True: mu_{i;j}(a) = E[Y_i(a, A_{-j})] with A_{-j} from the policy.
    literal=False: the nested (g-formula) reading E_{do(A_j = a)}[Y_i].
    """
    tot = F(0)
    for j in range(n):
        acc = F(0)
        for i in Omega[j]:
            if literal:
                acc += expect(kappa, n, T, lambda w, i=i: Y(i, set_unit(w, j, a)))
            else:
                acc += expect(do_kappa(kappa, j, a), n, T, lambda w, i=i: Y(i, w))
        tot += acc / len(Omega[j])
    return tot / n


def ipw_amr(kappa, n, T, Y, Omega, a):
    """E of (1/N) sum_j 1{A_j = a} mu_j(d) / e_j(a)."""

    def est(w):
        s = F(0)
        for j in range(n):
            if w[j] == a:
                mu = sum(Y(i, w) for i in Omega[j]) / len(Omega[j])
                s += mu / prop(kappa, j, a, w, T)
        return s / n

    return expect(kappa, n, T, est)


def random_outcomes(rng, n, T):
    table = {}
    for i in range(n):
        for w in histories(n, T):
            table[(i, w)] = F(rng.randint(-5, 5), rng.randint(1, 4))
    return lambda i, w: table[(i, w)]


def random_omega(rng, n):
    return [sorted(rng.sample(range(n), rng.randint(1, n))) for _ in range(n)]


def own_past_kernel(rng, n, T):
    """Kernels that read only the unit's own past (no feedback)."""
    table = {}
    for k in range(n):
        for t in range(T):
            for past in itertools.product((0, 1), repeat=t):
                table[(k, t, past)] = F(rng.randint(1, 9), 10)
    return lambda k, t, w: table[(k, t, w[k][:t])]


# ---------------------------------------------------------------------------- Proposition 1


@pytest.mark.parametrize("seed", range(6))
def test_prop1_own_past(seed):
    """Proposition 1 (`E_ipwAMRseq_eq_amr`): own-past kernels, N = 3, T = 2."""
    rng = random.Random(seed)
    n, T = 3, 2
    kappa = own_past_kernel(rng, n, T)
    Y = random_outcomes(rng, n, T)
    Omega = random_omega(rng, n)
    for a in itertools.product((0, 1), repeat=T):
        lhs = ipw_amr(kappa, n, T, Y, Omega, a)
        assert lhs == amr(kappa, n, T, Y, Omega, a, literal=True)
        assert lhs == amr(kappa, n, T, Y, Omega, a, literal=False)


def diff_kappa(k, t, w):
    """`diffDesign`: unit 1 in period 2 reads unit 0's period-1 treatment."""
    if k == 1 and t == 1:
        return F(3, 4) if w[0][0] == 1 else F(1, 4)
    return F(1, 2)


def test_prop1_spillover_counterexample():
    """`ipw_seq_update_fails_diffusion`: IPW 3/4, literal reading 1/2, nested 3/4."""
    n, T = 2, 2
    a = (1, 1)

    def ipw_term(w):
        if w[0] != a:
            return F(0)
        return F(w[1][1]) / prop(diff_kappa, 0, a, w, T)

    lhs = expect(diff_kappa, n, T, ipw_term)
    literal = expect(diff_kappa, n, T, lambda w: F(set_unit(w, 0, a)[1][1]))
    nested = expect(do_kappa(diff_kappa, 0, a), n, T, lambda w: F(w[1][1]))
    assert lhs == F(3, 4)
    assert literal == F(1, 2)
    assert nested == F(3, 4)


def test_prop1_complete_counterexample():
    """`ipwAMR_unbiased_fails_complete`: one of two treated, Y_j = A_{1-j}."""
    designs = [((1,), (0,)), ((0,), (1,))]
    pr = F(1, 2)

    def Y(i, w):
        return F(w[1 - i][0])

    ipw = sum(pr * sum(Y(j, w) / F(1, 2) for j in range(2) if w[j] == (1,)) / 2 for w in designs)
    lit = sum(pr * Y(j, set_unit(w, j, (1,))) for w in designs for j in range(2)) / 2
    assert ipw == 0
    assert lit == F(1, 2)


# ---------------------------------------------------------------------------- Lemma B.1


@pytest.mark.parametrize("kernel", ["own", "spill"])
def test_lemma_b1(kernel):
    """`E_div_prop_mul_prop_seq`: E[g(A_0, A_1)/(e_0 e_1)] = sum_{h,h'} g(h, h'), feedback allowed."""
    rng = random.Random(7)
    n, T = 2, 2
    kappa = own_past_kernel(rng, n, T) if kernel == "own" else diff_kappa
    hs = list(itertools.product((0, 1), repeat=T))
    g = {(h, h2): F(rng.randint(-4, 4)) for h in hs for h2 in hs}

    def f(w):
        return g[(w[0], w[1])] / (prop(kappa, 0, w[0], w, T) * prop(kappa, 1, w[1], w, T))

    assert expect(kappa, n, T, f) == sum(g.values())


def test_lemma_b1_counterexample():
    """`ipw_pair_factor_fails_complete`: complete randomization, f = g = 1{a = 1}: 0 vs 1."""
    designs = [(1, 0), (0, 1)]
    joint = sum(F(1, 2) * (z[0] * z[1]) / (F(1, 2) * F(1, 2)) for z in designs)
    m0 = sum(F(1, 2) * z[0] / F(1, 2) for z in designs)
    m1 = sum(F(1, 2) * z[1] / F(1, 2) for z in designs)
    assert joint == 0
    assert m0 * m1 == 1


# ---------------------------------------------------------------------------- Theorem 1


def m_reg(h):
    """Saturated regressors for T = 2: (1, a1, a2, a1 a2)."""
    return (1, h[0], h[1], h[0] * h[1])


def test_theorem1_centering_T2():
    """`E_gram_seq`, `E_num_seq`, `wj_gram_inv`, `msm2_limit_mulVec_eq` for T = 2."""
    rng = random.Random(3)
    n, T = 2, 2
    kappa = own_past_kernel(rng, n, T)
    Y = random_outcomes(rng, n, T)
    Omega = random_omega(rng, n)
    hs = list(itertools.product((0, 1), repeat=T))
    gram = [[F(0)] * 4 for _ in range(4)]
    num = [F(0)] * 4
    for p in range(4):
        for q in range(4):

            def gpq(w, p=p, q=q):
                return sum(
                    F(m_reg(w[j])[p] * m_reg(w[j])[q]) / prop(kappa, j, w[j], w, T) for j in range(n)
                ) / n

            gram[p][q] = expect(kappa, n, T, gpq)

        def npq(w, p=p):
            s = F(0)
            for j in range(n):
                mu = sum(Y(i, w) for i in Omega[j]) / len(Omega[j])
                s += m_reg(w[j])[p] * mu / prop(kappa, j, w[j], w, T)
            return s / n

        num[p] = expect(kappa, n, T, npq)
    mu = {h: amr(kappa, n, T, Y, Omega, h) for h in hs}
    for p in range(4):
        assert num[p] == sum(m_reg(h)[p] * mu[h] for h in hs)
        for q in range(4):
            assert gram[p][q] == sum(m_reg(h)[p] * m_reg(h)[q] for h in hs)
    inv = [[1, -1, -1, 1], [-1, 2, 1, -2], [-1, 1, 2, -2], [1, -2, -2, 4]]
    beta = [sum(inv[p][q] * num[q] for q in range(4)) for p in range(4)]
    m00, m10, m01, m11 = mu[(0, 0)], mu[(1, 0)], mu[(0, 1)], mu[(1, 1)]
    assert beta == [m00, m10 - m00, m01 - m00, m11 - m10 - m01 + m00]


# ---------------------------------------------------------------------------- Eq. (8)


def test_stabilized_counterexample():
    """`wj_stabilized_counterexample`: pi = (9/10, 1/10), w_j = 1, Y = (1, 0): 9/10 vs 1/2."""
    pi = [F(9, 10), F(1, 10)]
    y = [F(1), F(0)]
    e_num = sum(pi[j] * y[j] for j in range(2))  # E[sum_j w_j 1{A_j=1} Y_j], w_j = 1
    e_den = sum(pi)
    assert e_num / e_den == F(9, 10)
    assert sum(y) / 2 == F(1, 2)
    # with a common numerator s the ratio is the AMR
    s = F(1, 2)
    assert sum(s * y[j] for j in range(2)) / (2 * s) == F(1, 2)


# ---------------------------------------------------------------------------- Lemma B.2, Theorem 2


def test_cov_q_counterexample():
    """`wj_covQ_counterexample`: path 0-1-2, d = 1, Bernoulli(1/2), a = 1: Cov = 1/36."""
    nbr = {0: [1], 1: [0, 2], 2: [1]}
    N = 3

    def Q(i, z):
        return sum(
            F(1, N) * (1 if z[k] == 1 else 0) / F(1, 2) / len(nbr[k]) for k in range(N) if i in nbr[k]
        )

    zs = list(itertools.product((0, 1), repeat=3))
    E = lambda f: sum(f(z) for z in zs) / len(zs)  # noqa: E731
    cov = E(lambda z: Q(0, z) * Q(2, z)) - E(lambda z: Q(0, z)) * E(lambda z: Q(2, z))
    assert cov == F(1, 36)


def test_hac_plain_anticonservative():
    """`hac_plain_anticonservative`: E[X'KX] = 0 < 1 = Var(sum X)."""
    K = [[1, 1, 0], [1, 1, 1], [0, 1, 1]]

    def X(b):
        return [F(1), F(0) if b else F(-2), F(1)]

    E = lambda f: (f(True) + f(False)) / 2  # noqa: E731
    quad = E(lambda b: sum(K[i][j] * X(b)[i] * X(b)[j] for i in range(3) for j in range(3)))
    s = lambda b: sum(X(b))  # noqa: E731
    var = E(lambda b: s(b) ** 2) - E(s) ** 2
    assert quad == 0
    assert var == 1


# ---------------------------------------------------------------------------- one-draw designs


def bern_designs(pi):
    """Bernoulli design with unit propensities pi: list of (z, P(z))."""
    out = []
    for z in itertools.product((0, 1), repeat=len(pi)):
        pr = F(1)
        for k, zk in enumerate(z):
            pr *= pi[k] if zk else 1 - pi[k]
        out.append((z, pr))
    return out


def E_d(design, f):
    return sum(pr * f(z) for z, pr in design)


def cov_d(design, f, g):
    return E_d(design, lambda z: f(z) * g(z)) - E_d(design, f) * E_d(design, g)


def upd(z, j, a):
    return tuple(a if k == j else v for k, v in enumerate(z))


def path_nbrs(n):
    return {k: [m for m in (k - 1, k + 1) if 0 <= m < n] for k in range(n)}


# ---------------------------------------------------------------------------- Lemma B.2


@pytest.mark.parametrize("pi", [[F(1, 2)] * 4, [F(1, 3), F(3, 4), F(2, 5), F(1, 2)]])
def test_cov_q_zero_far(pi):
    """`wj_cov_Q_zero` / `witness_cov_qWeight_far_zero`: path 0-1-2-3, d = 1, Omega_k = N(k): Cov[Q_0, Q_3] = 0.

    Units 0 and 3 are 3 > 2d hops apart. Units 0 and 2 (exactly 2d) are correlated."""
    n = 4
    nbr = path_nbrs(n)
    design = bern_designs(pi)

    def Q(i, z):
        return sum(
            F(1, n) * (1 if z[k] == 1 else 0) / pi[k] / len(nbr[k]) for k in range(n) if i in nbr[k]
        )

    assert cov_d(design, lambda z: Q(0, z), lambda z: Q(3, z)) == 0
    assert cov_d(design, lambda z: Q(0, z), lambda z: Q(2, z)) != 0


# ---------------------------------------------------------------------------- Theorem 2, K+


class R2:
    """Exact numbers a + b*sqrt(2) with rational a, b."""

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    @staticmethod
    def lift(x):
        return x if isinstance(x, R2) else R2(x)

    def __add__(self, o):
        o = R2.lift(o)
        return R2(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return R2(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-R2.lift(o))

    def __rsub__(self, o):
        return R2.lift(o) - self

    def __mul__(self, o):
        o = R2.lift(o)
        return R2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = R2.lift(o)
        d = o.a * o.a - 2 * o.b * o.b
        return self * R2(o.a / d, -o.b / d)

    def sign(self):
        a, b = self.a, self.b
        if b == 0:
            return (a > 0) - (a < 0)
        if a == 0:
            return (b > 0) - (b < 0)
        if (a > 0) == (b > 0):
            return 1 if a > 0 else -1
        # opposite signs: compare a^2 with 2 b^2
        big_a = a * a > 2 * b * b
        return (1 if a > 0 else -1) if big_a else (1 if b > 0 else -1)

    def __eq__(self, o):
        o = R2.lift(o)
        return self.a == o.a and self.b == o.b

    def __ge__(self, o):
        return (self - o).sign() >= 0


def matmul(A, B):
    n = len(A)
    return [[sum((A[i][k] * B[k][j] for k in range(n)), R2(0)) for j in range(n)] for i in range(n)]


def pos_part(K, eigs):
    """K+ = sum over positive eigenvalues l of l * prod_{m != l} (K - mI)/(l - m)."""
    n = len(K)
    Kr = [[R2(K[i][j]) for j in range(n)] for i in range(n)]
    out = [[R2(0)] * n for _ in range(n)]
    for lam in eigs:
        if lam.sign() <= 0:
            continue
        P = [[R2(1 if i == j else 0) for j in range(n)] for i in range(n)]
        for mu in eigs:
            if mu == lam:
                continue
            M = [[(Kr[i][j] - (mu if i == j else 0)) / (lam - mu) for j in range(n)] for i in range(n)]
            P = matmul(P, M)
        out = [[out[i][j] + lam * P[i][j] for j in range(n)] for i in range(n)]
    return out


HAC_K = [[1, 1, 0], [1, 1, 1], [0, 1, 1]]
HAC_EIGS = [R2(1), R2(1, 1), R2(1, -1)]


def test_hac_posPart_conservative():
    """`hacEst_posPart_conservative` / `witness_hacEst_conservative`: three fair coins, X = (Z0, Z0+Z1+Z2, Z2), K = hacCexK."""
    Kp = pos_part(HAC_K, HAC_EIGS)
    # K+ reproduces K on its positive eigenspaces: K+ - K = -(1 - sqrt 2) P_{1 - sqrt 2} is PSD,
    # and K+ K = K K+ (same eigenvectors)
    Kr = [[R2(v) for v in row] for row in HAC_K]
    KpK, KKp = matmul(Kp, Kr), matmul(Kr, Kp)
    assert all(KpK[i][j] == KKp[i][j] for i in range(3) for j in range(3))
    # trace(K+) is the sum of the positive eigenvalues, 2 + sqrt 2
    assert Kp[0][0] + Kp[1][1] + Kp[2][2] == R2(2, 1)
    design = bern_designs([F(1, 2)] * 3)

    def X(z):
        return [F(z[0]), F(z[0] + z[1] + z[2]), F(z[2])]

    # K is 1 on every correlated pair
    for i in range(3):
        for j in range(3):
            if cov_d(design, lambda z, i=i: X(z)[i], lambda z, j=j: X(z)[j]) != 0:
                assert HAC_K[i][j] == 1
    var = cov_d(design, lambda z: sum(X(z)), lambda z: sum(X(z)))
    quad = sum(
        (pr * sum((Kp[i][j] * X(z)[i] * X(z)[j] for i in range(3) for j in range(3)), R2(0)) for z, pr in design),
        R2(0),
    )
    assert quad >= R2(var)
    # K+ - K is PSD: check on a grid of rational vectors
    for v in itertools.product(range(-2, 3), repeat=3):
        form = sum(((Kp[i][j] - HAC_K[i][j]) * v[i] * v[j] for i in range(3) for j in range(3)), R2(0))
        assert form >= R2(0)
        form_p = sum((Kp[i][j] * v[i] * v[j] for i in range(3) for j in range(3)), R2(0))
        assert form_p >= R2(0)


# ---------------------------------------------------------------------------- Eq. (8), WLS


@pytest.mark.parametrize("seed", range(4))
def test_wls_saturated(seed):
    """`wls_saturated`: the weighted cell means minimize the WLS objective."""
    rng = random.Random(seed)
    cells = [frozenset(s) for s in ((), (0,), (1,), (0, 1))]
    n = 8
    A = [rng.choice(cells) for _ in range(n)]
    w = [F(rng.randint(1, 5), rng.randint(1, 3)) for _ in range(n)]
    y = [F(rng.randint(-6, 6)) for _ in range(n)]

    def obj(c):
        return sum(w[j] * (y[j] - c[A[j]]) ** 2 for j in range(n))

    cm = {}
    for h in cells:
        W = sum(w[j] for j in range(n) if A[j] == h)
        cm[h] = sum(w[j] * y[j] for j in range(n) if A[j] == h) / W if W else F(0)
    # the saturated MSM reproduces any cell function: beta_S by Moebius inversion
    beta = {S: sum((-1) ** (len(S) - len(T)) * cm[T] for T in cells if T <= S) for S in cells}
    assert all(sum(beta[S] for S in cells if S <= a) == cm[a] for a in cells)
    best = obj(cm)
    for _ in range(30):
        c = {h: cm[h] + F(rng.randint(-3, 3), rng.randint(1, 4)) for h in cells}
        assert best <= obj(c)


@pytest.mark.parametrize("seed", range(3))
def test_stab_ratio_from_design(seed):
    """`stab_ratio_sub_mean`, `stab_ratio_eq_amr_of_const`: E[num]/E[den] computed by enumeration."""
    rng = random.Random(100 + seed)
    n = 3
    pi = [F(rng.randint(1, 9), 10) for _ in range(n)]
    design = bern_designs(pi)
    table = {(i, z): F(rng.randint(-5, 5)) for i in range(n) for z in itertools.product((0, 1), repeat=n)}
    Omega = random_omega(rng, n)
    a = 1

    def prox(j, z):
        return sum(table[(i, z)] for i in Omega[j]) / len(Omega[j])

    def own(j, b):
        return pi[j] if b == 1 else 1 - pi[j]

    mu = [E_d(design, lambda z, j=j: prox(j, upd(z, j, a))) for j in range(n)]
    amr_val = sum(mu) / n

    def ratio(s):
        num = E_d(design, lambda z: sum(s[j] * (z[j] == a) * prox(j, z) / own(j, a) for j in range(n)))
        den = E_d(design, lambda z: sum(s[j] * (z[j] == a) / own(j, a) for j in range(n)))
        return num / den

    s = [own(j, a) for j in range(n)]  # unit-specific numerator P(A_j = a)
    r = ratio(s)
    assert r == sum(s[j] * mu[j] for j in range(n)) / sum(s)
    sbar = sum(s) / n
    assert r - amr_val == sum((s[j] - sbar) * (mu[j] - amr_val) for j in range(n)) / sum(s)
    c = F(2, 7)
    assert ratio([c] * n) == amr_val


# ---------------------------------------------------------------------------- Proposition 1, boundaries


def test_ipw_identity_iff():
    """`ipw_identity_iff`: unbiased for every Y iff P(z with z_j = a) = pi_j(a) * P(z_{-j})."""
    j, a = 0, 1
    # independent: Bernoulli
    indep = bern_designs([F(1, 3), F(3, 5)])
    # dependent: complete randomization of one treated among two
    dep = [((1, 0), F(1, 2)), ((0, 1), F(1, 2))]
    for design, expected in ((indep, True), (dep, False)):
        P = dict(design)
        prob = lambda z: P.get(z, F(0))  # noqa: E731
        zs = list(itertools.product((0, 1), repeat=2))
        pj = sum(prob(z) for z in zs if z[j] == a)
        own_indep = all(prob(upd(z, j, a)) == pj * sum(prob(upd(z, j, c)) for c in (0, 1)) for z in zs)
        assert own_indep == expected
        # point-mass statistics: the identity holds for all Y iff it holds for each indicator
        ok = True
        for z0 in zs:
            Y = lambda z, z0=z0: F(1) if z == upd(z0, j, a) else F(0)  # noqa: E731
            lhs = sum(prob(z) * (z[j] == a) * Y(z) / pj for z in zs)
            rhs = sum(prob(z) * Y(upd(z, j, a)) for z in zs)
            ok = ok and lhs == rhs
        assert ok == expected


def test_no_feedback_boundary():
    """`E_ipw_seq_eq_E_update_of_noFeedback`: in `diffDesign` unit 1 reads unit 0, so NoFeedback holds for
    j = 1 (literal reading identified for every Y) and fails for j = 0."""
    rng = random.Random(11)
    n, T = 2, 2
    Y = random_outcomes(rng, n, T)
    for a in itertools.product((0, 1), repeat=T):
        for i in range(n):
            j = 1

            def ipw_term(w, i=i, a=a):
                if w[j] != a:
                    return F(0)
                return Y(i, w) / prop(diff_kappa, j, a, w, T)

            lhs = expect(diff_kappa, n, T, ipw_term)
            assert lhs == expect(diff_kappa, n, T, lambda w, i=i, a=a: Y(i, set_unit(w, j, a)))
    # j = 0 fails for Y = A_1^{(2)} (the spillover counterexample)
    a = (1, 1)
    lhs = expect(diff_kappa, n, T, lambda w: F(w[1][1]) / prop(diff_kappa, 0, a, w, T) if w[0] == a else F(0))
    assert lhs != expect(diff_kappa, n, T, lambda w: F(set_unit(w, 0, a)[1][1]))


# ---------------------------------------------------------------------------- Appendix A.2


@pytest.mark.parametrize("seed", range(3))
def test_welfare_T1(seed):
    """`wj_welfare_T1`: sum_k dW/dpi_k = sum_d (1/N) sum_j |S_d(j)| (amrUnit_j(1) - amrUnit_j(0))."""
    rng = random.Random(200 + seed)
    n = 3
    pi = [F(rng.randint(1, 9), 10) for _ in range(n)]
    table = {(i, z): F(rng.randint(-5, 5)) for i in range(n) for z in itertools.product((0, 1), repeat=n)}
    dist = [[0 if i == j else rng.randint(1, 2) for j in range(n)] for i in range(n)]
    D = range(3)

    def W(p):
        return E_d(bern_designs(p), lambda z: sum(table[(i, z)] for i in range(n)) / n)

    # W is affine in each pi_k, so the derivative is the difference at pi_k = 1 and 0
    lhs = sum(W(upd(pi, k, F(1))) - W(upd(pi, k, F(0))) for k in range(n))
    design = bern_designs(pi)
    rhs = F(0)
    for d in D:
        for j in range(n):
            S = [i for i in range(n) if dist[j][i] == d]
            for i in S:
                rhs += (
                    E_d(design, lambda z, i=i, j=j: table[(i, upd(z, j, 1))])
                    - E_d(design, lambda z, i=i, j=j: table[(i, upd(z, j, 0))])
                ) / n
    assert lhs == rhs


# ---------------------------------------------------------------------------- Table 1


def test_table1():
    """`msm2_values`, `msm2_eq_iff`, `witness_table1`."""
    rng = random.Random(5)
    for _ in range(5):
        beta = [F(rng.randint(-5, 5)) for _ in range(4)]

        def msm2(a1, a2, beta=beta):
            return beta[0] + beta[1] * a1 + beta[2] * a2 + beta[3] * a1 * a2

        assert msm2(0, 0) == beta[0]
        assert msm2(0, 1) == beta[0] + beta[2]
        assert msm2(1, 0) == beta[0] + beta[1]
        assert msm2(1, 1) == sum(beta)
        mu = {(a1, a2): msm2(a1, a2) for a1 in (0, 1) for a2 in (0, 1)}
        assert beta == [
            mu[(0, 0)],
            mu[(1, 0)] - mu[(0, 0)],
            mu[(0, 1)] - mu[(0, 0)],
            mu[(1, 1)] - mu[(1, 0)] - mu[(0, 1)] + mu[(0, 0)],
        ]
    assert [0 + 0 * a1 + 0 * a2 + 1 * a1 * a2 for a1 in (0, 1) for a2 in (0, 1)] == [0, 0, 0, 1]
