# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/WangSamiiChangAronow/`.

Wang, Samii, Chang & Aronow (arXiv:2010.13599v5), spatial experiments under unknown
interference. Every check enumerates the Bernoulli(p) design over N intervention nodes and
computes in exact rational arithmetic (`fractions.Fraction`).

A circle-average schedule `mu[i][z]` gives node i's circle average under assignment z (a tuple of
0/1). Interference is arbitrary unless a check restricts it.
"""

from __future__ import annotations

import itertools
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------- design helpers


def assignments(n):
    return list(itertools.product((0, 1), repeat=n))


def prob(z, p):
    out = F(1)
    for zi in z:
        out *= p if zi else 1 - p
    return out


def E(f, n, p):
    return sum(prob(z, p) * f(z) for z in assignments(n))


def var(f, n, p):
    m = E(f, n, p)
    return E(lambda z: (f(z) - m) ** 2, n, p)


def cov(f, g, n, p):
    mf, mg = E(f, n, p), E(g, n, p)
    return E(lambda z: (f(z) - mf) * (g(z) - mg), n, p)


def setz(z, i, a):
    return tuple(a if k == i else v for k, v in enumerate(z))


def random_schedule(rng, n, deps):
    """mu[i] depends on the coins of deps[i] (which contains i)."""
    tables = []
    for i in range(n):
        tab = {}
        for vals in itertools.product((0, 1), repeat=len(deps[i])):
            tab[vals] = F(rng.randint(-6, 6), rng.randint(1, 3))
        tables.append(tab)

    def mu(i, z):
        return tables[i][tuple(z[k] for k in deps[i])]

    return mu


def interferers(mu, n, i):
    out = {i}
    for ell in range(n):
        for z in assignments(n):
            if mu(i, z) != mu(i, setz(z, ell, 1 - z[ell])):
                out.add(ell)
                break
    return out


def interf_dep(mu, n):
    S = [interferers(mu, n, i) for i in range(n)]
    return [[bool(S[i] & S[j]) for j in range(n)] for i in range(n)]


def ht(mu, n, p, z, m1=F(0), m0=F(0)):
    """tau_hat(m1, m0) of Proposition 7; m1 = m0 = 0 is HT (eq. (12))."""
    s = F(0)
    for i in range(n):
        if z[i]:
            s += (mu(i, z) - m1) / (n * p)
        else:
            s -= (mu(i, z) - m0) / (n * (1 - p))
    return m1 - m0 + s


def mu_a(mu, n, p, i, a):
    """E[mu_i(a, Z_{-i})]."""
    return E(lambda z: mu(i, setz(z, i, a)), n, p)


def ame(mu, n, p):
    return sum(mu_a(mu, n, p, i, 1) - mu_a(mu, n, p, i, 0) for i in range(n)) / n


CASES = [
    (3, F(1, 3), [[0, 1], [1], [1, 2]]),
    (3, F(1, 2), [[0, 1, 2], [1], [2]]),
    (4, F(2, 5), [[0, 1], [0, 1, 2], [2, 3], [3]]),
]


# ---------------------------------------------------------------------------- Proposition 1


@pytest.mark.parametrize("n,p,deps", CASES)
def test_prop1_unbiased(n, p, deps):
    """`E_htEst_eq_EATE`: E[tau_HT] = AME for any interference."""
    mu = random_schedule(random.Random(n), n, deps)
    assert E(lambda z: ht(mu, n, p, z), n, p) == ame(mu, n, p)


# ---------------------------------------------------------------------------- Lemma A.1


def test_lemma_a1():
    """`E_ite_mul_ite_mul_eq_update` (i != j gives p^2) and `E_ite_mul_ite_self_mul_eq` (i = j gives p)."""
    n, p = 3, F(1, 3)
    f = lambda z: F(1 + z[0] + 2 * z[1] + 3 * z[2])  # noqa: E731
    lhs = E(lambda z: z[0] * z[1] * f(z), n, p)
    assert lhs == p**2 * E(lambda z: f(setz(setz(z, 1, 1), 0, 1)), n, p)
    lhs_self = E(lambda z: z[0] * z[0] * f(z), n, p)
    assert lhs_self == p * E(lambda z: f(setz(z, 0, 1)), n, p)
    assert lhs_self != p**2 * E(lambda z: f(setz(z, 0, 1)), n, p)


# ---------------------------------------------------------------------------- Lemma A.2, A.4


@pytest.mark.parametrize("n,p,deps", CASES)
def test_lemma_a2_bound(n, p, deps):
    """`var_htEst_le`: Var <= (1/N^2)[sum (E mu1^2/p + E mu0^2/(1-p)) + sum_{j != i, dep} Cov]."""
    mu = random_schedule(random.Random(10 + n), n, deps)
    dep = interf_dep(mu, n)

    def h(i):
        return lambda z: (z[i] * mu(i, z) / p) - ((1 - z[i]) * mu(i, z) / (1 - p))

    lhs = var(lambda z: ht(mu, n, p, z), n, p)
    diag = sum(
        E(lambda z: mu(i, setz(z, i, 1)) ** 2, n, p) / p
        + E(lambda z: mu(i, setz(z, i, 0)) ** 2, n, p) / (1 - p)
        for i in range(n)
    )
    off = sum(cov(h(i), h(j), n, p) for i in range(n) for j in range(n) if j != i and dep[i][j])
    assert lhs <= (diag + off) / n**2
    # exact: subtracting sum_i tau_i^2 gives equality
    taus = [mu_a(mu, n, p, i, 1) - mu_a(mu, n, p, i, 0) for i in range(n)]
    assert lhs == (diag - sum(t * t for t in taus) + off) / n**2
    # non-dependent pairs are uncorrelated
    for i in range(n):
        for j in range(n):
            if not dep[i][j]:
                assert cov(h(i), h(j), n, p) == 0


@pytest.mark.parametrize("n,p,deps", CASES)
def test_lemma_a4_identity(n, p, deps):
    """Lemma A.4: Var(linearized Hajek) = V_tilde - (1/N^2) sum_i (tau_i - AME) sum_{j in {i} u B(i)}."""
    mu = random_schedule(random.Random(20 + n), n, deps)
    dep = interf_dep(mu, n)
    m1 = sum(mu_a(mu, n, p, i, 1) for i in range(n)) / n
    m0 = sum(mu_a(mu, n, p, i, 0) for i in range(n)) / n
    lhs = var(lambda z: ht(mu, n, p, z, m1, m0), n, p)
    mbar = {1: m1, 0: m0}
    vt = sum(
        E(lambda z: (mu(i, setz(z, i, 1)) - m1) ** 2, n, p) / p
        + E(lambda z: (mu(i, setz(z, i, 0)) - m0) ** 2, n, p) / (1 - p)
        for i in range(n)
    )
    for i in range(n):
        for j in range(n):
            if j == i or not dep[i][j]:
                continue
            for a in (0, 1):
                for b in (0, 1):
                    term = E(
                        lambda z: (mu(i, setz(setz(z, i, a), j, b)) - mbar[a])
                        * (mu(j, setz(setz(z, i, a), j, b)) - mbar[b]),
                        n,
                        p,
                    )
                    vt += (-1) ** (a + b) * term
    taus = [mu_a(mu, n, p, i, 1) - mu_a(mu, n, p, i, 0) for i in range(n)]
    A = ame(mu, n, p)
    corr = sum((taus[i] - A) * sum(taus[j] - A for j in range(n) if dep[i][j]) for i in range(n))
    assert lhs == (vt - corr) / n**2


@pytest.mark.parametrize("n,p,deps", CASES)
def test_lemma_a2_moments_and_rate(n, p, deps):
    """`Cov_htSummand_eq_sum_arm`, `var_htEst_le_moments`, and `var_htEst_le_div`."""
    mu = random_schedule(random.Random(50 + n), n, deps)
    dep = interf_dep(mu, n)

    def h(i):
        return lambda z: (z[i] * mu(i, z) / p) - ((1 - z[i]) * mu(i, z) / (1 - p))

    off = F(0)
    for i in range(n):
        for j in range(n):
            if j == i:
                continue
            total = F(0)
            for a in (0, 1):
                for b in (0, 1):

                    def ab(z, i=i, j=j, a=a, b=b):
                        w = setz(setz(z, j, b), i, a)
                        return mu(i, w) * mu(j, w)

                    total += (-1) ** (a + b) * (E(ab, n, p) - mu_a(mu, n, p, i, a) * mu_a(mu, n, p, j, b))
            assert total == cov(h(i), h(j), n, p)
            off += total
    v = var(lambda z: ht(mu, n, p, z), n, p)
    second = [sum(E(lambda z, i=i: mu(i, setz(z, i, a)) ** 2, n, p) for i in range(n)) for a in (0, 1)]
    assert v <= second[1] / (n**2 * p) + second[0] / (n**2 * (1 - p)) + off / n**2
    bound_y = max(abs(mu(i, z)) for i in range(n) for z in assignments(n))
    c = max(sum(row) for row in dep)
    assert v <= c * bound_y**2 * (1 / p + 1 / (1 - p)) / n


# ---------------------------------------------------------------------------- Proposition 6


def printed_vbar(mu, n, p, c, m1, m0):
    """Proposition 6's V_bar_HA as printed: mu_i(1) in both terms, the control expectation squared."""
    t1 = sum(c[i] * E(lambda z, i=i: (mu(i, setz(z, i, 1)) - m1) ** 2, n, p) for i in range(n)) / p
    t0 = sum(c[i] * E(lambda z, i=i: (mu(i, setz(z, i, 1)) - m0) ** 2, n, p) ** 2 for i in range(n)) / (1 - p)
    return (t1 + t0) / n**2


def corrected_vbar(mu, n, p, c, m1, m0):
    t = sum(
        c[i]
        * (
            E(lambda z, i=i: (mu(i, setz(z, i, 1)) - m1) ** 2, n, p) / p
            + E(lambda z, i=i: (mu(i, setz(z, i, 0)) - m0) ** 2, n, p) / (1 - p)
        )
        for i in range(n)
    )
    return t / n**2


def test_prop6_counterexample():
    """`printedVbar_counterexample` / `witness_var_htEst_two_node`: variance 9/2, printed V_bar 2, corrected bound 5."""
    n, p = 2, F(1, 2)
    v1, v0 = [F(1), F(-1)], [F(2), F(-2)]

    def mu(i, z):
        return v1[i] if z[i] else v0[i]

    m1 = sum(mu_a(mu, n, p, i, 1) for i in range(n)) / n
    m0 = sum(mu_a(mu, n, p, i, 0) for i in range(n)) / n
    assert m1 == 0 and m0 == 0
    dep = interf_dep(mu, n)
    c = [sum(dep[i]) for i in range(n)]
    assert c == [1, 1]
    lhs = var(lambda z: ht(mu, n, p, z, m1, m0), n, p)
    assert lhs == F(9, 2)
    assert printed_vbar(mu, n, p, c, m1, m0) == 2
    assert corrected_vbar(mu, n, p, c, m1, m0) == 5


def test_prop6_square_alone_fails():
    """The squared expectation is wrong by itself: with mu_i(0) in place of mu_i(1) but the square
    kept, mu(1) = 0, mu(0) = +-1/2, p = 1/2 gives variance 1/8 against 1/16. Not in Lean."""
    n, p = 2, F(1, 2)
    v0 = [F(1, 2), F(-1, 2)]

    def mu(i, z):
        return F(0) if z[i] else v0[i]

    assert var(lambda z: ht(mu, n, p, z), n, p) == F(1, 8)
    kept = sum(E(lambda z, i=i: mu(i, setz(z, i, 0)) ** 2, n, p) ** 2 for i in range(n)) / (1 - p) / n**2
    assert kept == F(1, 16)


@pytest.mark.parametrize("n,p,deps", CASES)
def test_prop6_corrected(n, p, deps):
    """`var_htEst_shiftY_le` with B(i) = {j : s_ij = 1} and arbitrary shifts."""
    mu = random_schedule(random.Random(30 + n), n, deps)
    dep = interf_dep(mu, n)
    for m1, m0 in [(F(0), F(0)), (F(1, 2), F(-3)), (F(2), F(5, 3))]:
        lhs = var(lambda z: ht(mu, n, p, z, m1, m0), n, p)
        rhs = sum(
            sum(dep[i])
            * (
                E(lambda z: (mu(i, setz(z, i, 1)) - m1) ** 2, n, p) / p
                + E(lambda z: (mu(i, setz(z, i, 0)) - m0) ** 2, n, p) / (1 - p)
            )
            for i in range(n)
        ) / n**2
        assert lhs <= rhs


# ---------------------------------------------------------------------------- Proposition 7


@pytest.mark.parametrize("n,p,deps", CASES)
def test_prop7(n, p, deps):
    """`tauHat_eq`, `var_tauHat_eq`, and the paper's K through Delta(1); p Delta(1) = (1-p) Delta(0)."""
    mu = random_schedule(random.Random(40 + n), n, deps)
    N1 = lambda z: F(sum(z))  # noqa: E731
    m1b = sum(mu_a(mu, n, p, i, 1) for i in range(n)) / n
    m0b = sum(mu_a(mu, n, p, i, 0) for i in range(n)) / n

    def Eab(i, j, a, b):
        return E(lambda z: mu(i, setz(setz(z, i, a), j, b)), n, p)

    d1 = sum(
        Eab(i, j, 1, 1) - Eab(i, j, 0, 1) - (mu_a(mu, n, p, i, 1) - mu_a(mu, n, p, i, 0))
        for i in range(n)
        for j in range(n)
        if j != i
    ) / n
    d0 = sum(
        Eab(i, j, 0, 0) - Eab(i, j, 1, 0) - (mu_a(mu, n, p, i, 0) - mu_a(mu, n, p, i, 1))
        for i in range(n)
        for j in range(n)
        if j != i
    ) / n
    assert p * d1 == (1 - p) * d0
    ht0 = lambda z: ht(mu, n, p, z)  # noqa: E731
    c0 = cov(ht0, N1, n, p)
    K = c0 / (p * (1 - p))
    assert K == m1b / p + m0b / (1 - p) + d1 / (1 - p)
    C = var(ht0, n, p) - c0**2 / (n * p * (1 - p))
    for m1, m0 in [(F(0), F(0)), (m1b, m0b), (F(3, 2), F(-1, 3))]:
        u = m1 / p + m0 / (1 - p)
        for z in assignments(n):
            assert ht(mu, n, p, z, m1, m0) == ht0(z) - u / n * (N1(z) - n * p)
        assert var(lambda z: ht(mu, n, p, z, m1, m0), n, p) == p * (1 - p) / n * (u - K) ** 2 + C


# ---------------------------------------------------------------------------- Section 6.4


def test_obs_ht_counterexample():
    """`obsHT_counterexample`: one node, p = 1/4, mu = 1: expectation -2, AME 0."""
    q = F(1, 4)
    printed = q * (1 / q) + (1 - q) * (-1 / q)
    corrected = q * (1 / q) + (1 - q) * (-1 / (1 - q))
    assert printed == -2
    assert corrected == 0


# ---------------------------------------------------------------------------- Section 5 HAC


def test_hac_22_entry_and_hajek_ols():
    """The (2,2) entry of (X'X)^{-1} X'(ee' o K) X (X'X)^{-1} is sum K_ij c_i c_j e_i e_j."""
    rng = random.Random(5)
    n = 5
    z = [1, 0, 1, 1, 0]
    y = [F(rng.randint(-5, 5)) for _ in range(n)]
    Kmat = [[F(1) if abs(i - j) <= 1 else F(0) for j in range(n)] for i in range(n)]
    n1, n0 = sum(z), n - sum(z)
    tau = sum(y[i] for i in range(n) if z[i]) / n1 - sum(y[i] for i in range(n) if not z[i]) / n0
    mu0 = sum(y[i] for i in range(n) if not z[i]) / n0
    # Hajek = OLS slope: residuals are orthogonal to (1, z)
    e = [y[i] - mu0 - tau * z[i] for i in range(n)]
    assert sum(e) == 0 and sum(e[i] * z[i] for i in range(n)) == 0
    X = [[F(1), F(z[i])] for i in range(n)]
    XtX = [[sum(X[k][a] * X[k][b] for k in range(n)) for b in range(2)] for a in range(2)]
    det = XtX[0][0] * XtX[1][1] - XtX[0][1] * XtX[1][0]
    inv = [[XtX[1][1] / det, -XtX[0][1] / det], [-XtX[1][0] / det, XtX[0][0] / det]]
    meat = [
        [sum(X[i][a] * X[j][b] * e[i] * e[j] * Kmat[i][j] for i in range(n) for j in range(n)) for b in range(2)]
        for a in range(2)
    ]
    sand22 = sum(inv[1][a] * meat[a][b] * inv[b][1] for a in range(2) for b in range(2))
    c = [F(1, n1) if z[i] else F(-1, n0) for i in range(n)]
    assert sand22 == sum(Kmat[i][j] * c[i] * c[j] * e[i] * e[j] for i in range(n) for j in range(n))


def test_obs_ht_corrected_with_interference():
    """`obsHT_corrected`: node-specific propensities, interference: unbiased; printed version biased."""
    rng = random.Random(77)
    n = 3
    q = [F(1, 4), F(2, 3), F(1, 2)]
    deps = [[0, 1], [0, 1, 2], [2, 1]]
    mu = random_schedule(rng, n, deps)

    def prob_q(z):
        out = F(1)
        for k, zk in enumerate(z):
            out *= q[k] if zk else 1 - q[k]
        return out

    def Eq(f):
        return sum(prob_q(z) * f(z) for z in assignments(n))

    ame_q = sum(Eq(lambda z, i=i: mu(i, setz(z, i, 1))) - Eq(lambda z, i=i: mu(i, setz(z, i, 0))) for i in range(n)) / n

    def corrected(z):
        return sum(mu(i, z) / q[i] if z[i] else -mu(i, z) / (1 - q[i]) for i in range(n)) / n

    def printed(z):
        return sum(mu(i, z) / q[i] if z[i] else -mu(i, z) / q[i] for i in range(n)) / n

    assert Eq(corrected) == ame_q
    assert Eq(printed) != ame_q


# ---------------------------------------------------------------------------- Proposition 8


def coin_var(p, treated, control):
    """Variance of a function of one Bernoulli(p) coin."""
    m = p * treated + (1 - p) * control
    return p * (treated - m) ** 2 + (1 - p) * (control - m) ** 2


def prop8_limits(delta):
    """N times variances for Proposition 8's witness; every quantity is a mean over four unit types.

    Scalar covariate x in {1, 2}, theta_0 = log 2, so p(x) = 2^x/(1 + 2^x); no interference;
    mu(0) = 0 and mu(1) = x + delta or x - delta. The control arm contributes nothing."""
    types = [(x, F(2**x, 1 + 2**x), x + s * delta) for x in (1, 2) for s in (1, -1)]

    def mean(f):
        return sum(f(*t) for t in types) / len(types)

    # d/dtheta of 1/p = 1 + u^(-x), u = exp(theta), is u d/du = -x u^(-x) = -x (1 - p)/p.
    for x, p, _ in types:
        assert -x * F(1, 2**x) == -x * (1 - p) / p
    H = mean(lambda x, p, m: p * (1 - p) * x * x)
    beta1 = mean(lambda x, p, m: m * p * (1 - p) * x) / H  # the paper's beta_{1,N}
    # E[Z mu/p^2 * dp/dtheta] = mu (1 - p) x, times the MLE's influence function (z - p) x / H.
    b = mean(lambda x, p, m: m * (1 - p) * x) / H
    printed = mean(lambda x, p, m: (m - x * beta1) ** 2 / p - (m - x * beta1) ** 2)
    # The printed linearization, as a function of the coin, has the printed variance.
    assert printed == mean(lambda x, p, m: coin_var(p, (m - x * beta1) / p, F(0)))
    true = mean(lambda x, p, m: coin_var(p, m / p - (1 - p) * x * b, p * x * b))
    gap = mean(lambda x, p, m: coin_var(p, (1 - p) * x * (beta1 / p - b), -p * x * (beta1 / p - b)))
    hac = mean(lambda x, p, m: p * ((m - x * beta1) / p) ** 2)  # limit of N V_HAC, uniform kernel
    return printed, hac, true, gap


@pytest.mark.parametrize(
    "delta,printed,hac,true",
    [
        (F(1, 10), F(3, 800), F(11, 800), F(691, 77600)),
        (F(1, 100), F(3, 80000), F(11, 80000), F(40291, 7760000)),
    ],
)
def test_prop8_counterexample(delta, printed, hac, true):
    """Proposition 8 is false: the exact limits of N V(tau^L) as printed, N V_HAC, and N Var of the
    correct linearization differ, and sqrt(N) times the linearization error has variance 1/194."""
    assert prop8_limits(delta) == (printed, hac, true, F(1, 194))
    assert printed > 0
    assert true > printed


def test_prop8_hac_undercovers():
    """At delta = 1/100 the limit of N V_HAC is under 1/37 of the true variance; at 1/10 it is over."""
    _, hac, true, _ = prop8_limits(F(1, 100))
    assert true > 37 * hac
    _, hac, true, _ = prop8_limits(F(1, 10))
    assert hac > true


def test_prop8_agrees_when_propensity_is_constant():
    """The two corrections agree unit by unit when p is constant, as Lemma A.3's setting needs."""
    p, xs, ms = F(1, 3), (1, 2), (F(5), F(-2))
    H = sum(p * (1 - p) * x * x for x in xs)
    beta1 = sum(m * p * (1 - p) * x for x, m in zip(xs, ms)) / H
    b = sum(m * (1 - p) * x for x, m in zip(xs, ms)) / H
    assert beta1 / p == b


# ---------------------------------------------------------------------------- HAC-PD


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
        return (1 if a > 0 else -1) if a * a > 2 * b * b else (1 if b > 0 else -1)

    def __eq__(self, o):
        o = R2.lift(o)
        return self.a == o.a and self.b == o.b


def pos_part(K, eigs):
    """K+ = sum over positive eigenvalues l of l * prod_{m != l} (K - mI)/(l - m)."""
    n = len(K)

    def mm(A, B):
        return [[sum((A[i][k] * B[k][j] for k in range(n)), R2(0)) for j in range(n)] for i in range(n)]

    out = [[R2(0)] * n for _ in range(n)]
    for lam in eigs:
        if lam.sign() <= 0:
            continue
        P = [[R2(1 if i == j else 0) for j in range(n)] for i in range(n)]
        for m in eigs:
            if m == lam:
                continue
            P = mm(P, [[(R2(K[i][j]) - (m if i == j else 0)) / (lam - m) for j in range(n)] for i in range(n)])
        out = [[out[i][j] + lam * P[i][j] for j in range(n)] for i in range(n)]
    return out


def test_hac_pd():
    """`hacPD_nonneg`, `hacPD_ge`: nodes at 0, 1, 2 on a line, uniform kernel 1{|x_i - x_j| <= 1}.

    v_i = c_i e_i with the Hajek row weights c_i = Z_i/N1 - (1 - Z_i)/N0 and OLS residuals."""
    K = [[1, 1, 0], [1, 1, 1], [0, 1, 1]]  # eigenvalues 1, 1 + sqrt 2, 1 - sqrt 2
    Kp = pos_part(K, [R2(1), R2(1, 1), R2(1, -1)])
    rng = random.Random(3)
    vs = [tuple(F(rng.randint(-4, 4)) for _ in range(3)) for _ in range(40)]
    z, y = [1, 0, 1], [F(3), F(-1), F(4)]
    n1, n0 = sum(z), 3 - sum(z)
    tau = sum(y[i] for i in range(3) if z[i]) / n1 - sum(y[i] for i in range(3) if not z[i]) / n0
    m0 = sum(y[i] for i in range(3) if not z[i]) / n0
    e = [y[i] - m0 - tau * z[i] for i in range(3)]
    vs.append(tuple((F(1, n1) if z[i] else F(-1, n0)) * e[i] for i in range(3)))
    vs.append((F(1), F(-1), F(1)))  # the plain HAC form is -1 at this vector
    for v in vs:
        qp = sum((Kp[i][j] * v[i] * v[j] for i in range(3) for j in range(3)), R2(0))
        qk = sum(K[i][j] * v[i] * v[j] for i in range(3) for j in range(3))
        assert qp.sign() >= 0
        assert (qp - qk).sign() >= 0
    assert sum(K[i][j] * [1, -1, 1][i] * [1, -1, 1][j] for i in range(3) for j in range(3)) == -1
