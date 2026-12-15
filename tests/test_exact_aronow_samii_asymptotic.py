"""Exact-enumeration checks mirroring Lean M41a (``AronowSamiiAsymptotic.lean``): the asymptotic
parts of Aronow & Samii (2017), "Estimating average causal effects under general interference",
arXiv:1305.6156, that M16 left out (Proposition 3.1 and §7).

The Lean asymptotic theorems rest on exact finite-sample identities and inequalities. Those are
checked here at every assignment of fully enumerated designs, with ``fractions.Fraction``:

* the Hájek ratio form ``hajekMean_eq_div``, the bound ``abs_hajekMean_le`` and the
  linearization identity behind ``hajek_linearization``;
* the regression-estimator gap ``regTotal_sub_diffTotal`` and
  ``card_mul_hajekMean_eq_regTotal``;
* the quadratic-form shift ``htVarEstA_shift`` and the deterministic bound
  ``abs_htVarEstA_le`` (with its coefficient bounds);
* the variance bounds used for ``Var_htWeight_tendsto_zero``, ``boundedInProb_sqrt_htMean``,
  the Hartley–Ross ratio and the mean-squared-error tail bound;
* Proposition 3.1's simulated probabilities (exact expectation over replicate draws, and a seeded
  strong-law check).

Two sequence checks follow the Lean witness (independent fair coins, growing ``N``), and one
shows the gap recorded in ``docs/notes/aronow-samii-proof-check.md``: with zero joint exposure
probabilities the Young-corrected variance estimator keeps a non-vanishing relative bias, so the
linearized estimator is asymptotically conservative, not consistent.
"""

import itertools
import math
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------------------------
# designs, exposure mappings, outcomes


def bernoulli_design(n, p):
    out = []
    for z in itertools.product([0, 1], repeat=n):
        w = F(1)
        for b in z:
            w *= p if b else 1 - p
        out.append((w, z))
    return out


def complete_design(n, k):
    zs = [tuple(1 if i in S else 0 for i in range(n)) for S in itertools.combinations(range(n), k)]
    return [(F(1, len(zs)), z) for z in zs]


def cluster_design(labels, p):
    K = max(labels) + 1
    return [(w, tuple(zc[c] for c in labels)) for w, zc in bernoulli_design(K, p)]


def graph_from_edges(n, edges):
    nbrs = [set() for _ in range(n)]
    for i, j in edges:
        nbrs[i].add(j)
        nbrs[j].add(i)
    return [sorted(s) for s in nbrs]


def cycle(n):
    return graph_from_edges(n, [(i, (i + 1) % n) for i in range(n)])


G6 = graph_from_edges(6, [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)])
EXPOSURES = ("d11", "d10", "d01", "d00")


def as_mapping(nbrs):
    """A&S's simulation mapping: own treatment x (some treated neighbor)."""

    def f(i, z):
        return ("d1" if z[i] else "d0") + ("1" if any(z[j] for j in nbrs[i]) else "0")

    return f


def own_mapping(i, z):
    """The coin experiments' mapping: each unit's exposure is its own coin."""
    return "d1" if z[i] else "d0"


def outcomes(n, seed, exposures=EXPOSURES):
    rng = random.Random(seed)
    return [{d: F(rng.randint(-6, 9), rng.randint(1, 3)) for d in exposures} for _ in range(n)]


def E(design, stat):
    return sum(w * stat(z) for w, z in design)


def var(design, stat):
    m = E(design, stat)
    return E(design, lambda z: (stat(z) - m) ** 2)


def cov(design, s, t):
    ms, mt = E(design, s), E(design, t)
    return E(design, lambda z: (s(z) - ms) * (t(z) - mt))


def div(a, b):
    return F(0) if b == 0 else a / b


# ---------------------------------------------------------------------------------------------
# estimators (Lean definitions, with x/0 = 0)


class Setup:
    def __init__(self, design, f, n, exposures):
        self.design, self.f, self.n, self.exposures = design, f, n, exposures
        self.pi = [dict.fromkeys(exposures, F(0)) for _ in range(n)]
        for w, z in design:
            for i in range(n):
                self.pi[i][f(i, z)] += w
        self._joint = {}

    def J(self, dk, dl):
        """propPairSame (dk = dl) / propPairCross."""
        if (dk, dl) not in self._joint:
            P = [[F(0)] * self.n for _ in range(self.n)]
            for w, z in self.design:
                e = [self.f(i, z) for i in range(self.n)]
                for i in range(self.n):
                    for j in range(self.n):
                        if e[i] == dk and e[j] == dl:
                            P[i][j] += w
            self._joint[(dk, dl)] = P
        return self._joint[(dk, dl)]

    def ind(self, i, d, z):
        return 1 if self.f(i, z) == d else 0

    def Yobs(self, y, i, z):
        return y[i][self.f(i, z)]

    def total(self, y, d, z):  # htTotal
        return sum(
            div(self.ind(i, d, z) * self.Yobs(y, i, z), self.pi[i][d]) for i in range(self.n)
        )

    def weight(self, d, z):  # htWeight
        return sum(div(self.ind(i, d, z), self.pi[i][d]) for i in range(self.n))

    def htmean(self, y, d, z):
        return self.total(y, d, z) / self.n

    def hajek(self, y, d, z):  # hajekMean
        return div(self.total(y, d, z), self.weight(d, z))

    def diff_total(self, y, g, d, z):  # diffTotal, eq. (12)
        return self.total(y, d, z) - self.total(g, d, z) + sum(g[i][d] for i in range(self.n))

    def reg_total(self, y, x, xi, d, z):  # regTotal: diffTotal with predictions xi(z) x_i
        g = [{e: xi(z) * x[i][e] for e in self.exposures} for i in range(self.n)]
        return self.diff_total(y, g, d, z)

    # coefficients of the quadratic forms (vAlpha, vBeta, aGamma, aEta)
    def v_alpha(self, d, z, i):
        p = self.pi[i][d]
        return div(self.ind(i, d, z) * (1 - p), p**2)

    def v_beta(self, d, z, i, j):
        P, p = self.J(d, d), self.pi
        w = div(P[i][j] - p[i][d] * p[j][d], P[i][j])
        return div(self.ind(i, d, z) * self.ind(j, d, z) * w, p[i][d] * p[j][d])

    def a_gamma(self, d, z, i, j):
        zero = 1 if self.J(d, d)[i][j] == 0 else 0
        return div(zero * self.ind(i, d, z), 2 * self.pi[i][d])

    def a_eta(self, d, z, i, j):
        zero = 1 if self.J(d, d)[i][j] == 0 else 0
        return div(zero * self.ind(j, d, z), 2 * self.pi[j][d])

    def var_est(self, y, d, z):  # htVarEst, written as in Causalean
        P, p = self.J(d, d), self.pi
        s = sum(
            self.ind(i, d, z) * (1 - p[i][d]) * div(self.Yobs(y, i, z), p[i][d]) ** 2
            for i in range(self.n)
        )
        for i in range(self.n):
            for j in range(self.n):
                if i != j:
                    c = div(P[i][j] - p[i][d] * p[j][d], P[i][j])
                    s += (
                        self.ind(i, d, z)
                        * self.ind(j, d, z)
                        * c
                        * div(self.Yobs(y, i, z), p[i][d])
                        * div(self.Yobs(y, j, z), p[j][d])
                    )
        return s

    def A2(self, y, d, z):  # htA2
        P, p = self.J(d, d), self.pi
        s = F(0)
        for i in range(self.n):
            for j in range(self.n):
                if i != j and P[i][j] == 0:
                    s += div(self.ind(i, d, z) * self.Yobs(y, i, z) ** 2, 2 * p[i][d])
                    s += div(self.ind(j, d, z) * self.Yobs(y, j, z) ** 2, 2 * p[j][d])
        return s

    def var_est_A(self, y, d, z):  # htVarEstA
        return self.var_est(y, d, z) + self.A2(y, d, z)

    def gdep(self, d, i, j):  # Causalean: 0 iff the d-indicators are uncorrelated
        P, p = self.J(d, d), self.pi
        return 0 if P[i][j] - p[i][d] * p[j][d] == 0 else 1

    def gAS(self, i, j):  # A&S: 0 iff D_i, D_j are independent
        for a in self.exposures:
            for b in self.exposures:
                if self.J(a, b)[i][j] != self.pi[i][a] * self.pi[j][b]:
                    return 1
        return 0


def combo(y, x, a, b):
    """The outcomes a*y + b*x."""
    return [{e: a * y[i][e] + b * x[i][e] for e in y[i]} for i in range(len(y))]


def shift(y, c):
    return [{e: y[i][e] - c for e in y[i]} for i in range(len(y))]


def mu(y, d):
    return sum(yi[d] for yi in y) / len(y)


def setups():
    n = len(G6)
    f = as_mapping(G6)
    return [
        (Setup(bernoulli_design(n, F(1, 2)), f, n, EXPOSURES), outcomes(n, 1)),
        (Setup(bernoulli_design(n, F(1, 3)), f, n, EXPOSURES), outcomes(n, 2)),
        (Setup(complete_design(n, 3), f, n, EXPOSURES), outcomes(n, 3)),
        (Setup(cluster_design([0, 0, 1, 1, 2, 2], F(1, 2)), f, n, EXPOSURES), outcomes(n, 4)),
    ]


SETUPS = setups()


def positive(S, d):
    return all(S.pi[i][d] > 0 for i in range(S.n))


def covariate(n, seed):
    rng = random.Random(seed)
    return [dict.fromkeys(EXPOSURES, F(rng.randint(1, 5), rng.randint(1, 2))) for _ in range(n)]


# ---------------------------------------------------------------------------------------------
# §7.2: the Hájek estimator


@pytest.mark.parametrize("k", range(4))
def test_hajek_ratio_bound_and_linearization_identity(k):
    """hajekMean_eq_div, abs_hajekMean_le, and mu_H - mu - u_bar = u_bar (N/W - 1)."""
    S, y = SETUPS[k]
    one = [dict.fromkeys(EXPOSURES, F(1)) for _ in range(S.n)]
    for d in EXPOSURES:
        if not positive(S, d):
            continue
        c1 = max(abs(yi[d]) for yi in y)
        m = mu(y, d)
        u = shift(y, m)
        for _, z in S.design:
            h = S.hajek(y, d, z)
            assert h == div(S.htmean(y, d, z), S.htmean(one, d, z))
            assert abs(h) <= c1
            W = S.weight(d, z)
            ubar = S.htmean(u, d, z)
            if W != 0:
                assert h - m - ubar == ubar * (F(S.n) / W - 1)
            else:  # no unit has exposure d: mu_H = 0 and the HT mean of the residuals is 0
                assert h == 0 and ubar == 0


@pytest.mark.parametrize("k", range(4))
def test_weight_variance_bias_ratio_and_mse_tail(k):
    """Var(W/N) <= c2^2 (N + S)/N^2 (Var_htMean_le with y = 1); bias^2 <= Var(W/N) Var(mu_H)
    (Hartley-Ross, so |bias|/sd(mu_H) <= sd(W/N)); mse <= eps^2 + C^2 Pr(eps <= |mu_H - mu|)."""
    S, y = SETUPS[k]
    for d in EXPOSURES:
        if not positive(S, d):
            continue
        n = S.n
        c2 = max(1 / S.pi[i][d] for i in range(n))
        Sdep = sum(S.gdep(d, i, j) for i in range(n) for j in range(n) if i != j)
        VW = var(S.design, lambda z: S.weight(d, z) / n)
        assert c2**2 * (n + Sdep) / n**2 >= VW
        VH = var(S.design, lambda z: S.hajek(y, d, z))
        m = mu(y, d)
        bias = E(S.design, lambda z: S.hajek(y, d, z)) - m
        assert bias**2 <= VW * VH
        C = 2 * max(abs(yi[d]) for yi in y)
        mse = E(S.design, lambda z: (S.hajek(y, d, z) - m) ** 2)
        assert mse >= VH  # var_le_mse
        for eps in (F(1, 10), F(1, 2), F(2)):
            tail = E(S.design, lambda z: 1 if eps <= abs(S.hajek(y, d, z) - m) else 0)
            assert mse <= eps**2 + C**2 * tail


# ---------------------------------------------------------------------------------------------
# §7.1: the regression estimator


@pytest.mark.parametrize("k", range(4))
def test_regression_gap_identity_and_hajek_as_regression(k):
    """regTotal_sub_diffTotal with random coefficients (the Hájek mean and the WLS slope through
    the origin), and card_mul_hajekMean_eq_regTotal."""
    S, y = SETUPS[k]
    x = covariate(S.n, 10 + k)
    one = [dict.fromkeys(EXPOSURES, F(1)) for _ in range(S.n)]
    xy = [{e: x[i][e] * y[i][e] for e in EXPOSURES} for i in range(S.n)]
    xx = [{e: x[i][e] ** 2 for e in EXPOSURES} for i in range(S.n)]
    for d in EXPOSURES:
        if not positive(S, d):
            continue
        wls = lambda z, d=d: div(S.total(xy, d, z), S.total(xx, d, z))  # noqa: E731
        hj = lambda z, d=d: S.hajek(y, d, z)  # noqa: E731
        xi_star = div(sum(xy[i][d] for i in range(S.n)), sum(xx[i][d] for i in range(S.n)))
        g = [{e: xi_star * x[i][e] for e in EXPOSURES} for i in range(S.n)]
        for _, z in S.design:
            for xi in (wls, hj):
                lhs = S.reg_total(y, x, xi, d, z) - S.diff_total(y, g, d, z)
                rhs = (xi(z) - xi_star) * (sum(x[i][d] for i in range(S.n)) - S.total(x, d, z))
                assert lhs == rhs
            assert S.n * S.hajek(y, d, z) == S.reg_total(y, one, hj, d, z)


@pytest.mark.parametrize("k", range(4))
def test_sqrt_n_variance_bound(k):
    """boundedInProb_sqrt_htMean: N Var(x_hat_bar) <= (cx c2)^2 (1 + K), K = sum g_AS / N."""
    S, _ = SETUPS[k]
    x = covariate(S.n, 20 + k)
    K = F(sum(S.gAS(i, j) for i in range(S.n) for j in range(S.n)), S.n)
    for d in EXPOSURES:
        if not positive(S, d):
            continue
        c2 = max(1 / S.pi[i][d] for i in range(S.n))
        cx = max(abs(xi[d]) for xi in x)
        assert S.n * var(S.design, lambda z, d=d: S.htmean(x, d, z)) <= (cx * c2) ** 2 * (1 + K)
        assert E(S.design, lambda z, d=d: S.htmean(x, d, z)) == mu(x, d)  # E_htMean


# ---------------------------------------------------------------------------------------------
# §7: the linearized variance estimators


def test_some_zero_joint_pairs_are_exercised():
    S, _ = SETUPS[0]
    assert any(S.J("d10", "d10")[i][j] == 0 for i in range(S.n) for j in range(S.n) if i != j)


@pytest.mark.parametrize("k", range(4))
def test_var_est_quadratic_form_and_shift(k):
    """htVarEst_eq_qform / htA2_eq_qform and htVarEstA_shift:
    V_A(u - delta x) = (1 + delta) V_A(u) - delta V_A(u + x) + (delta + delta^2) V_A(x)."""
    S, y = SETUPS[k]
    x = covariate(S.n, 30 + k)
    for d in EXPOSURES:
        if not positive(S, d):
            continue
        for _, z in S.design:
            a = [S.Yobs(y, i, z) for i in range(S.n)]
            q1 = sum(S.v_alpha(d, z, i) * a[i] ** 2 for i in range(S.n)) + sum(
                S.v_beta(d, z, i, j) * a[i] * a[j] for i in range(S.n) for j in range(S.n) if i != j
            )
            q2 = sum(
                S.a_gamma(d, z, i, j) * a[i] ** 2 + S.a_eta(d, z, i, j) * a[j] ** 2
                for i in range(S.n)
                for j in range(S.n)
                if i != j
            )
            assert S.var_est(y, d, z) == q1
            assert S.A2(y, d, z) == q2
            for delta in (F(1, 3), F(-2, 5), F(7, 2)):
                lhs = S.var_est_A(combo(y, x, 1, -delta), d, z)
                rhs = (
                    (1 + delta) * S.var_est_A(y, d, z)
                    - delta * S.var_est_A(combo(y, x, 1, 1), d, z)
                    + (delta + delta**2) * S.var_est_A(x, d, z)
                )
                assert lhs == rhs


@pytest.mark.parametrize("k", range(4))
def test_var_est_deterministic_bound(k):
    """abs_vAlpha_le, abs_vBeta_le, abs_aGamma_le, abs_aEta_le and abs_htVarEstA_le:
    |V_A(w)| <= A^2 (c2^2 + ((1 + c3) c2^2 + c2) K) N, c3 = max 1/pi_ij over positive pairs."""
    S, y = SETUPS[k]
    n = S.n
    K = F(sum(S.gAS(i, j) for i in range(n) for j in range(n)), n)
    for d in EXPOSURES:
        if not positive(S, d):
            continue
        P = S.J(d, d)
        c2 = max(1 / S.pi[i][d] for i in range(n))
        c3 = max(div(F(1), P[i][j]) for i in range(n) for j in range(n))
        for w in (y, combo(y, covariate(n, 40 + k), 1, F(-1, 2))):
            A = max(abs(wi[e]) for wi in w for e in EXPOSURES)
            for _, z in S.design:
                for i in range(n):
                    assert abs(S.v_alpha(d, z, i)) <= c2**2
                    for j in range(n):
                        if i == j:
                            continue
                        g = S.gdep(d, i, j)
                        assert g <= S.gAS(i, j)  # gdep_le_gAS
                        assert abs(S.v_beta(d, z, i, j)) <= g * (1 + c3) * c2**2
                        assert abs(S.a_gamma(d, z, i, j)) <= g * c2 / 2
                        assert abs(S.a_eta(d, z, i, j)) <= g * c2 / 2
                bound = A**2 * (c2**2 + ((1 + c3) * c2**2 + c2) * K) * n
                assert abs(S.var_est_A(w, d, z)) <= bound


# ---------------------------------------------------------------------------------------------
# Proposition 3.1


def test_prop_3_1_exact_expectation():
    """E[simSame] = (R pi_ij + 1[i = j])/(R + 1) and E[simCross] = pi_ij(dk, dl), by enumerating
    R iid draws of a small design: the estimates are biased toward 1/(R+1) on the diagonal but
    converge."""
    nbrs = graph_from_edges(3, [(0, 1), (1, 2)])
    S = Setup(bernoulli_design(3, F(1, 3)), as_mapping(nbrs), 3, EXPOSURES)
    for R in (1, 2):
        for dk, dl in (("d10", "d10"), ("d11", "d00"), ("d01", "d10")):
            Pss, Pkl = S.J(dk, dk), S.J(dk, dl)
            for i in range(3):
                for j in range(3):
                    same, cross = F(0), F(0)
                    for draws in itertools.product(S.design, repeat=R):
                        w = math.prod((dr[0] for dr in draws), start=F(1))
                        cs = sum(S.ind(i, dk, dr[1]) * S.ind(j, dk, dr[1]) for dr in draws)
                        cc = sum(S.ind(i, dk, dr[1]) * S.ind(j, dl, dr[1]) for dr in draws)
                        same += w * F(cs + (1 if i == j else 0), R + 1)
                        cross += w * F(cc, R)
                    assert same == (R * Pss[i][j] + (1 if i == j else 0)) / (R + 1)
                    assert cross == Pkl[i][j]
    for i in range(3):
        assert S.J("d10", "d10")[i][i] == S.pi[i]["d10"]  # propPairSame_self


def test_prop_3_1_strong_law_seeded():
    """With replacement (iid draws) the smoothed estimates approach pi_ij; a seeded check."""
    S = Setup(bernoulli_design(6, F(1, 2)), as_mapping(G6), 6, EXPOSURES)
    rng = random.Random(0)
    ws = [float(w) for w, _ in S.design]
    zs = [z for _, z in S.design]
    R = 40_000
    draws = rng.choices(zs, weights=ws, k=R)
    d = "d10"
    P = S.J(d, d)
    for i in range(6):
        for j in range(6):
            cnt = sum(S.ind(i, d, z) * S.ind(j, d, z) for z in draws)
            est = (cnt + (1 if i == j else 0)) / (R + 1)
            assert abs(est - float(P[i][j])) < 0.01


# ---------------------------------------------------------------------------------------------
# the witness sequence (independent fair coins) and the gap


def coin(n):
    """N units with independent fair coins, exposure = own coin, y_i(d1) = i mod 3, y_i(d0) = 0."""
    S = Setup(bernoulli_design(n, F(1, 2)), own_mapping, n, ("d1", "d0"))
    y = [{"d1": F(i % 3), "d0": F(0)} for i in range(n)]
    return S, y


def coin_moments(n):
    """E[N R_N^2] for the linearization remainder R_N = mu_H - mu - u_bar, and
    E|V_A(y - mu_H) - V_A(y - mu)|/N, at exposure d1."""
    S, y = coin(n)
    d = "d1"
    m = mu(y, d)
    u = shift(y, m)
    lin = E(S.design, lambda z: n * (S.hajek(y, d, z) - m - S.htmean(u, d, z)) ** 2)
    gap = E(
        S.design,
        lambda z: abs(S.var_est_A(shift(y, S.hajek(y, d, z)), d, z) - S.var_est_A(u, d, z)) / n,
    )
    return lin, gap


def test_coin_sequence_remainders_shrink():
    """Along the Lean witness (fair coins), the sqrt(N)-scaled Hájek linearization remainder and
    the scaled linearized-variance gap shrink as N grows (hajek_linearization,
    hajek_linearized_varEst; a finite check, not the limit)."""
    vals = [coin_moments(n) for n in (3, 6, 9)]
    remainders, gaps = [v[0] for v in vals], [v[1] for v in vals]
    assert remainders[2] < remainders[1] < remainders[0]
    assert gaps[2] < gaps[1] < gaps[0]
    assert remainders[2] < remainders[0] / 2 and gaps[2] < gaps[0] / 2


def test_young_corrected_estimator_not_consistent_on_cycles():
    """The gap: on a cycle with own treatment x (some treated neighbor), exposure d10 has
    pi_ij = 0 for neighbours, so E[V_A(u)] = Var + sum_{pi_ij=0} (u_i + u_j)^2/2. The ratio of
    that bias to the true variance does not vanish as N grows, so the fixed-residual estimator
    (and hence the linearized one) is conservative, not consistent."""
    ratios = []
    for n in (6, 8, 10):
        S = Setup(bernoulli_design(n, F(1, 2)), as_mapping(cycle(n)), n, EXPOSURES)
        y = [{e: F(1 + (i % 3)) for e in EXPOSURES} for i in range(n)]
        d = "d10"
        u = shift(y, mu(y, d))
        P = S.J(d, d)
        true_var = var(S.design, lambda z: S.total(u, d, z))
        ev = E(S.design, lambda z: S.var_est_A(u, d, z))
        young = sum(
            (u[i][d] + u[j][d]) ** 2 / 2
            for i in range(n)
            for j in range(n)
            if i != j and P[i][j] == 0
        )
        assert ev - true_var == young  # E_htVarEst_add_htA2 (positive joints off the zero pairs)
        ratios.append((ev - true_var) / true_var)
    assert min(ratios) > F(1, 10)


def test_positivity_guards_do_not_skip_everything():
    for S, _ in SETUPS:
        assert any(positive(S, d) for d in EXPOSURES)
