"""Exact-enumeration checks for Thiyageswaran, McCormick, and Brennan, "Data-adaptive exposure
thresholds for the Horvitz-Thompson estimator of the Average Treatment Effect in experiments with
network interference", arXiv:2405.15887v2.

Mirrors ``ExperimentLib/Papers/ThiyageswaranMcCormickBrennan`` and the findings in
``docs/notes/thiyageswaran-mccormick-brennan-proof-check.md``. Every probability is computed by
enumerating all assignments of a small graph with ``fractions.Fraction``:

* Proposition 1: the signed bias of the threshold-``h`` HT estimator in the ``k``-th power cycle
  under unit Bernoulli(1/2) is ``gamma * (ratio - 1)``, which is ``<= 0`` for ``gamma > 0``; the
  absolute bias is ``|gamma| * (1 - ratio)``.
* Proposition 2: ``n Var`` is constant in ``n`` once ``n >= 4k + 2``; at ``k = 1``, ``h = 1/2``,
  ``alpha = 0``, ``beta = -1``, ``gamma = 2`` the printed bracket is zero while the variance is
  positive, and the variance is not proportional to the printed bracket.
* Proposition 3: under cluster randomization with clusters of ``2k + 1`` consecutive units the bias
  is exactly ``-gamma (1 - h)(d (1 - h) + 1)/(d + 1)`` for ``h >= 1/2``, at most half the printed
  ``2 gamma (h - 1)`` in absolute value.
* Proposition 4: the printed display ``(3d + 1 - 2dh)[...]/(n p^2) = Theta(beta^2 h^2/(n p^{2h}))``
  fails at ``h = 0``, and the true variance is not proportional to the printed left side.
* Theorem 1: the proof's step from ``(b_hat - b_star)^2 > x`` to ``(gamma_hat - gamma_star)^2 > x``
  fails (with ``beta = 0`` the regression slope is exact but the bias estimate is not), the
  appendix's ``b_star`` (uniform average over possible exposures) is not the HT bias, and the
  appendix's ``v_star`` is not the HT variance.
* The argmin union bound with strict events fails on ties.
"""

import itertools
from fractions import Fraction as F
from math import comb

import pytest

# ---------------------------------------------------------------------------------------------
# graphs, designs, estimator


def power_cycle_nbrs(n, k, i):
    """Neighbours of ``i`` in the ``k``-th power of the ``n``-cycle (``n >= 2k + 1``)."""
    return [(i + s) % n for s in range(-k, k + 1) if s != 0]


def unit_bernoulli_half(n):
    """All assignments of unit Bernoulli(1/2), each with weight ``2^-n``."""
    w = F(1, 2**n)
    return [(z, w) for z in itertools.product([0, 1], repeat=n)]


def cluster_bernoulli_half(n, k):
    """Cluster Bernoulli(1/2) with clusters of ``2k + 1`` consecutive units."""
    size = 2 * k + 1
    assert n % size == 0
    m = n // size
    w = F(1, 2**m)
    out = []
    for c in itertools.product([0, 1], repeat=m):
        out.append((tuple(c[i // size] for i in range(n)), w))
    return out


def exposure(z, nbrs):
    return F(sum(z[j] for j in nbrs), len(nbrs))


class Setup:
    """The threshold-``h`` HT estimator on a graph under a design, linear outcomes."""

    def __init__(self, n, nbrs, design, h):
        self.n, self.nbrs, self.design, self.h = n, nbrs, design, h
        self.piA = [sum(w for z, w in design if self.A(z, i)) for i in range(n)]
        self.piB = [sum(w for z, w in design if self.B(z, i)) for i in range(n)]

    def e(self, z, i):
        return exposure(z, self.nbrs[i])

    def A(self, z, i):
        return z[i] == 1 and self.e(z, i) >= self.h

    def B(self, z, i):
        return z[i] == 0 and self.e(z, i) <= 1 - self.h

    def tau_hat(self, z, Y):
        tot = F(0)
        for i in range(self.n):
            y = Y(z, i)
            if self.A(z, i):
                tot += y / self.piA[i]
            if self.B(z, i):
                tot -= y / self.piB[i]
        return tot / self.n

    def mean(self, X):
        return sum(w * X(z) for z, w in self.design)

    def var(self, X):
        m = self.mean(X)
        return sum(w * (X(z) - m) ** 2 for z, w in self.design)


def linear_Y(setup, alpha, beta, gamma, f=None):
    """``Y_i = alpha + beta z_i + f(e_i)``, with ``f(e) = gamma e`` by default."""
    if f is None:
        def f(e):
            return gamma * e
    return lambda z, i: alpha + beta * z[i] + f(setup.e(z, i))


def unit_cycle(n, k, h):
    nbrs = [power_cycle_nbrs(n, k, i) for i in range(n)]
    return Setup(n, nbrs, unit_bernoulli_half(n), h)


def cluster_cycle(n, k, h):
    nbrs = [power_cycle_nbrs(n, k, i) for i in range(n)]
    return Setup(n, nbrs, cluster_bernoulli_half(n, k), h)


def bias(setup, alpha, beta, gamma):
    Y = linear_Y(setup, alpha, beta, gamma)
    return setup.mean(lambda z: setup.tau_hat(z, Y)) - (beta + gamma)


def variance(setup, alpha, beta, gamma, f=None):
    Y = linear_Y(setup, alpha, beta, gamma, f)
    return setup.var(lambda z: setup.tau_hat(z, Y))


# ---------------------------------------------------------------------------------------------
# Proposition 1


def prop1_ratio(k, l):
    num = sum((F(r, k) - 1) * comb(2 * k, r) for r in range(l, 2 * k + 1))
    den = sum(comb(2 * k, r) for r in range(l, 2 * k + 1))
    return num / den


def prop1_printed(k, l, gamma):
    return gamma * (prop1_ratio(k, l) - 1)


@pytest.mark.parametrize("k,n", [(1, 3), (1, 5), (2, 5), (2, 7), (3, 7)])
def test_prop1_signed_bias(k, n):
    for l in range(0, 2 * k + 1):
        s = unit_cycle(n, k, F(l, 2 * k))
        for alpha, beta, gamma in [(10, 10, 3), (0, -1, 2), (F(1, 3), 2, -5)]:
            assert bias(s, alpha, beta, gamma) == prop1_printed(k, l, gamma)


def test_prop1_absolute_bias_sign():
    # the printed "absolute bias" is negative for gamma > 0 and l < 2k
    k, n, l, gamma = 1, 3, 0, 1
    s = unit_cycle(n, k, F(l, 2 * k))
    b = bias(s, 0, 0, gamma)
    assert prop1_printed(k, l, gamma) == -1
    assert abs(b) == 1
    for kk in range(1, 6):
        for ll in range(0, 2 * kk):
            assert prop1_ratio(kk, ll) < 1
        assert prop1_ratio(kk, 2 * kk) == 1


# ---------------------------------------------------------------------------------------------
# Proposition 2


def prop2_bracket(alpha, beta, gamma, d, h):
    return ((alpha + beta + gamma * d * h) ** 2 + (alpha + beta + gamma * d * (1 - h)) ** 2
            - 2 * gamma * h * (1 - h) * d)


def test_prop2_n_var_constant():
    k = 1
    h = F(1, 2)
    vals = [n * variance(unit_cycle(n, k, h), 10, 10, 3) for n in range(6, 13)]
    assert len(set(vals)) == 1


def test_prop2_counterexample():
    k, h = 1, F(1, 2)
    alpha, beta, gamma = 0, -1, 2
    assert prop2_bracket(alpha, beta, gamma, 2 * k, h) == 0
    for n in range(3, 13):
        assert variance(unit_cycle(n, k, h), alpha, beta, gamma) > 0


def test_prop2_not_proportional():
    # n Var / (bracket / p^{dh}) differs across parameters at fixed k, h, n
    k, h, n, p = 1, F(1, 2), 8, F(1, 2)
    d = 2 * k
    ratios = set()
    for alpha, beta, gamma in [(10, 10, 3), (1, 1, 1), (0, 1, 5)]:
        v = n * variance(unit_cycle(n, k, h), alpha, beta, gamma)
        ratios.add(v / (prop2_bracket(alpha, beta, gamma, d, h) / p ** int(d * h)))
    assert len(ratios) > 1


def test_prop2_not_proportional_generic():
    # Generic parameters, not only the zero-bracket edge case: at n = 9, k = 1, h = 1/2 the
    # exact n Var is the same for (alpha, beta, gamma) = (0, 1, 0) and (0, 0, 1) while the
    # brackets are 2 and 1, and (1, 0, 0) has bracket 2 but a different n Var.
    k, h, n = 1, F(1, 2), 9
    d = 2 * k
    nv = {
        par: n * variance(unit_cycle(n, k, h), *par) for par in [(0, 1, 0), (0, 0, 1), (1, 0, 0)]
    }
    br = {par: prop2_bracket(*par, d, h) for par in nv}
    assert nv[(0, 1, 0)] == nv[(0, 0, 1)] == F(31, 9)
    assert br[(0, 1, 0)] == 2 and br[(0, 0, 1)] == 1
    assert br[(1, 0, 0)] == 2 and nv[(1, 0, 0)] == F(104, 9)


# ---------------------------------------------------------------------------------------------
# Proposition 3


def prop3_exact(k, l, gamma):
    d = 2 * k
    h = F(l, d)
    return -gamma * (1 - h) * (d * (1 - h) + 1) / (d + 1)


@pytest.mark.parametrize("k,m", [(1, 2), (1, 3), (2, 2), (3, 2)])
def test_prop3_exact_bias(k, m):
    n = m * (2 * k + 1)
    for l in range(k, 2 * k + 1):
        s = cluster_cycle(n, k, F(l, 2 * k))
        for gamma in [1, 3, F(-2, 7)]:
            assert bias(s, 5, 2, gamma) == prop3_exact(k, l, gamma)


def test_prop3_half_bias_below_half():
    # for h < 1/2 the bias equals its value at h = 1/2
    k, m = 2, 2
    n = m * (2 * k + 1)
    b_half = bias(cluster_cycle(n, k, F(1, 2)), 0, 1, 1)
    for l in range(0, k):
        assert bias(cluster_cycle(n, k, F(l, 2 * k)), 0, 1, 1) == b_half


def test_prop3_printed_at_least_twice():
    for k in range(1, 8):
        for l in range(k, 2 * k):
            h = F(l, 2 * k)
            printed = 2 * (h - 1)
            exact = prop3_exact(k, l, 1)
            assert 2 * abs(exact) <= abs(printed)
    # the k = 1, h = 1/2 instance proved in Lean
    assert prop3_exact(1, 1, 1) == F(-1, 3)


# ---------------------------------------------------------------------------------------------
# Proposition 4


def prop4_lhs_coeff(beta, gamma, d, h, p):
    return (3 * d + 1 - 2 * d * h) * ((beta + gamma * h) ** 2 + (gamma * (1 - h)) ** 2) / p**2


def test_prop4_theta_fails_at_h0():
    p = F(1, 2)
    for d in [2, 4, 6]:
        beta, gamma, h = 1, 1, F(0)
        assert prop4_lhs_coeff(beta, gamma, d, h, p) > 0
        assert beta**2 * h**2 == 0


def test_prop4_not_proportional():
    k, m = 1, 3
    n = m * (2 * k + 1)
    p = F(1, 2)
    ratios = set()
    for l in range(0, 2 * k + 1):
        h = F(l, 2 * k)
        v = n * variance(cluster_cycle(n, k, h), 0, 1, 1)
        ratios.add(v / prop4_lhs_coeff(1, 1, 2 * k, h, p))
    assert len(ratios) > 1


def test_prop4_same_variance_at_h0_and_half():
    # k = 1, three clusters: the exact n Var is the same at h = 0 and h = 1/2, while the left
    # side of Proposition 4's display differs, for (beta, gamma) = (1, 0), (0, 1), (1, 1).
    k, m = 1, 3
    n = m * (2 * k + 1)
    p = F(1, 2)
    expected = {(1, 0): F(3), (0, 1): F(10, 3), (1, 1): F(37, 3)}
    for (beta, gamma), nv in expected.items():
        v0 = n * variance(cluster_cycle(n, k, F(0)), 0, beta, gamma)
        vh = n * variance(cluster_cycle(n, k, F(1, 2)), 0, beta, gamma)
        assert v0 == vh == nv
        assert prop4_lhs_coeff(beta, gamma, 2 * k, F(0), p) != prop4_lhs_coeff(
            beta, gamma, 2 * k, F(1, 2), p
        )


# ---------------------------------------------------------------------------------------------
# Theorem 1: the appendix's bias and variance, and the step to the regression slope


def uniform_avg_w(setup):
    """The appendix's ``w_star``: uniform averages over the possible exposures ``X_i``."""
    tot = F(0)
    for i in range(setup.n):
        d = len(setup.nbrs[i])
        X = [F(r, d) for r in range(d + 1)]
        up = [x for x in X if x >= setup.h]
        dn = [x for x in X if x <= 1 - setup.h]
        tot += sum(1 - x for x in up) / len(up) + sum(dn) / len(dn)
    return tot / setup.n


def W_stat(setup, z):
    tot = F(0)
    for i in range(setup.n):
        e = setup.e(z, i)
        if setup.A(z, i):
            tot += (1 - e) / setup.piA[i]
        if setup.B(z, i):
            tot += e / setup.piB[i]
    return tot / setup.n


def ols_slope(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    if sxx == 0:
        return None
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sxx


def test_thm1_step_d_fails():
    # beta = 0: Y_i = alpha + gamma e_i exactly, so the OLS slope of Y on e is gamma whenever
    # the exposures vary, and (gamma_hat - gamma_star)^2 = 0; but (b_hat - b_star)^2 > 0.
    n, k, h = 7, 1, F(1, 2)
    alpha, gamma = 1, 2
    s = unit_cycle(n, k, h)
    wstar = uniform_avg_w(s)
    x = F(1, 1000)
    p_b = F(0)
    p_g = F(0)
    for z, w in s.design:
        es = [s.e(z, i) for i in range(n)]
        ys = [alpha + gamma * e for e in es]
        g = ols_slope(es, ys)
        if g is None:
            continue
        assert g == gamma
        if (g * W_stat(s, z) - gamma * wstar) ** 2 > x:
            p_b += w
        if (g - gamma) ** 2 > x:
            p_g += w
    assert p_g == 0
    assert p_b > 0


def test_thm1_bstar_not_bias():
    # the HT bias under Y = alpha + beta z + gamma e is -gamma E-weighted, not the uniform average
    n, k, h = 5, 2, F(1, 2)
    s = unit_cycle(n, k, h)
    gamma = 1
    true_abs_bias = -bias(s, 0, 0, gamma)
    assert true_abs_bias != gamma * uniform_avg_w(s)


def test_thm1_vstar_not_variance():
    # v_star with average outcomes y_i(h+), y_i(h-) differs from the exact HT variance
    n, k, h = 7, 1, F(1, 2)
    s = unit_cycle(n, k, h)
    alpha, beta, gamma = 1, 1, 1
    exact = variance(s, alpha, beta, gamma)
    # y_i(h+): average over possible exposures >= h of the treated outcome; y_i(h-) likewise
    d = 2 * k
    X = [F(r, d) for r in range(d + 1)]
    yp = sum(alpha + beta + gamma * x for x in X if x >= h) / len([x for x in X if x >= h])
    ym = sum(alpha + gamma * x for x in X if x <= 1 - h) / len([x for x in X if x <= 1 - h])
    # the first four terms of v_star (the cross terms below vanish when pi^{10} > 0 for all i, j)
    tot = F(0)
    for i in range(n):
        tot += yp**2 / n**2 * (1 / s.piA[i] - 1)
        tot += ym**2 / n**2 * (1 / s.piB[i] - 1)
        for j in range(n):
            if j == i:
                continue
            p11 = s.mean(lambda z: F(int(s.A(z, i) and s.A(z, j))))
            p00 = s.mean(lambda z: F(int(s.B(z, i) and s.B(z, j))))
            p10 = s.mean(lambda z: F(int(s.A(z, i) and s.B(z, j))))
            tot += yp * yp / n**2 * (p11 / (s.piA[i] * s.piA[j]) - 1)
            tot += ym * ym / n**2 * (p00 / (s.piB[i] * s.piB[j]) - 1)
            if p10 > 0:
                tot -= 2 * yp * ym / n**2 * (p10 / (s.piA[i] * s.piB[j]) - 1)
    assert tot != exact


# ---------------------------------------------------------------------------------------------
# the argmin union bound


def test_argmin_tie():
    # M_star(h1) = 0, M_star(h2) = 1, Delta = 1, M_hat = 1/2 at both: no event |.| > 1/2 occurs,
    # yet an argmin of M_hat that breaks the tie toward h2 is wrong.
    m_star = {"h1": F(0), "h2": F(1)}
    m_hat = {"h1": F(1, 2), "h2": F(1, 2)}
    delta = F(1)
    assert all(abs(m_hat[h] - m_star[h]) <= delta / 2 for h in m_star)
    assert m_hat["h2"] == min(m_hat.values())
    assert min(m_star, key=m_star.get) == "h1"


if __name__ == "__main__":
    for k in (1, 2):
        for l in range(0, 2 * k + 1):
            print("prop1", k, l, prop1_printed(k, l, 1))
    for n in range(6, 13):
        print("prop2 nVar", n, n * variance(unit_cycle(n, 1, F(1, 2)), 10, 10, 3))
    for k, m in [(1, 2), (2, 2)]:
        n = m * (2 * k + 1)
        for l in range(0, 2 * k + 1):
            print("prop3", k, l, bias(cluster_cycle(n, k, F(l, 2 * k)), 5, 2, 1),
                  prop3_exact(k, l, 1))


def test_thm1_step_d_fails_with_true_bias():
    # The probability inequality of step 4, with b* = gamma* E[W] (the HT bias under the linear
    # fit) in place of the appendix's uniform average: P{(b_hat - b*)^2 > x} = 1 while
    # P{(gamma_hat - gamma*)^2 > x} <= P{exposures constant} = 1/64.
    n, k, h = 7, 1, F(1, 2)
    alpha, gamma = 0, 1
    s = unit_cycle(n, k, h)
    EW = s.mean(lambda z: W_stat(s, z))
    assert EW == F(2, 3)
    x = F(1, 1000)
    p_b = F(0)
    p_undef = F(0)
    for z, w in s.design:
        es = [s.e(z, i) for i in range(n)]
        g = ols_slope(es, [alpha + gamma * e for e in es])
        if g is None:
            p_undef += w
            g = 0  # any convention: the event below has probability at most p_undef
        else:
            assert g == gamma
        if (g * W_stat(s, z) - gamma * EW) ** 2 > x:
            p_b += w
    assert p_undef == F(1, 64)
    assert p_b == 1
