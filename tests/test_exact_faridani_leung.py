# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-arithmetic mirror of `ExperimentLib/Papers/FaridaniLeung/`.

Faridani & Leung, "Designing Spatial Treatments" (arXiv 2609.08335 v1). Conditional on the
proto-sites, the Matern marks are a uniformly random ranking (every permutation of the marks is
equally likely) and the coins are i.i.d. Bernoulli(p). Every check enumerates the rankings, and
the coins where they matter, in exact rational arithmetic (`fractions.Fraction`), or evaluates a
closed form.

Distances are compared through squared distances, so positions and radii stay rational.
"""

import itertools
import math
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------------------------
# geometry and the design


def d2(x, y):
    return sum((a - b) ** 2 for a, b in zip(x, y))


def ball(X, r2, i):
    """`B(X_i, r) ∩ X_n` as a set of indices (`r2 = r²`)."""
    return {j for j in range(len(X)) if d2(X[i], X[j]) <= r2}


def potential(X, r2, marks, i):
    """`i ∈ M_r`: the lowest mark of its ball (marks are a permutation, so no ties)."""
    return all(marks[i] <= marks[j] for j in ball(X, r2, i))


def rankings(n):
    return list(itertools.permutations(range(n)))


def prob(X, r2, event):
    perms = rankings(len(X))
    return F(sum(1 for m in perms if event(m)), len(perms))


def random_config(rng, n, dim, lo=0, hi=6):
    return [tuple(F(rng.randint(lo, hi)) for _ in range(dim)) for _ in range(n)]


def configs(seed=0, count=40):
    rng = random.Random(seed)
    out = []
    for _ in range(count):
        n = rng.randint(2, 6)
        dim = rng.choice([1, 2])
        X = random_config(rng, n, dim)
        r2 = F(rng.randint(1, 9))
        out.append((X, r2))
    return out


# ---------------------------------------------------------------------------------------------
# rho_i = 1/N_i (§2.3) and eq. Se2


@pytest.mark.parametrize("X,r2", configs(1))
def test_rho(X, r2):
    for i in range(len(X)):
        N = len(ball(X, r2, i))
        assert prob(X, r2, lambda m: potential(X, r2, m, i)) == F(1, N)


@pytest.mark.parametrize("X,r2", configs(2))
def test_se2(X, r2):
    n = len(X)
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            Ni, Nj = len(ball(X, r2, i)), len(ball(X, r2, j))
            m = len(ball(X, r2, i) & ball(X, r2, j))
            P = prob(X, r2, lambda mk: potential(X, r2, mk, i) and potential(X, r2, mk, j))
            dd = d2(X[i], X[j])
            if dd <= r2:
                assert P == 0
            else:
                assert Ni * Nj * P == F(Ni + Nj, Ni + Nj - m)
                if dd > 4 * r2:  # beyond 2r
                    assert m == 0 and P == F(1, Ni) * F(1, Nj)
            assert Ni * Nj * P <= 2


# ---------------------------------------------------------------------------------------------
# Lemma B.3 for every |S|: prod N_s * P(S ⊆ M_r) <= |S|!


@pytest.mark.parametrize("X,r2", configs(3))
def test_lemma_b3(X, r2):
    n = len(X)
    for k in range(1, n + 1):
        for S in itertools.combinations(range(n), k):
            P = prob(X, r2, lambda m: all(potential(X, r2, m, s) for s in S))
            prodN = math.prod(len(ball(X, r2, s)) for s in S)
            assert prodN * P <= math.factorial(k)


def test_lemma_b3_three_far_sites():
    # three isolated sites: product N = 1, P = 1, bound 3! is loose but holds
    X = [(F(0),), (F(10),), (F(20),)]
    r2 = F(1)
    assert prob(X, r2, lambda m: all(potential(X, r2, m, s) for s in range(3))) == 1


def test_lprod_ratio_unbounded():
    # the witness `lX K`: i at 0, j at 3/2, k at -3/2, K points in each lens, r = 1
    for K in range(1, 6):
        lens_r = [F(3, 4) + F(m, 8 * (K + 1)) for m in range(K)]
        X = [(F(0),), (F(3, 2),), (F(-3, 2),)] + [(x,) for x in lens_r] + [(-x,) for x in lens_r]
        r2 = F(1)
        Ni = len(ball(X, r2, 0))
        mij = len(ball(X, r2, 0) & ball(X, r2, 1))
        mik = len(ball(X, r2, 0) & ball(X, r2, 2))
        assert (Ni, mij, mik) == (2 * K + 1, K, K)
        assert F(Ni, Ni - mij - mik) == 2 * K + 1
        assert F(Ni, Ni - mij) <= 2 and F(Ni, Ni - mik) <= 2


def test_lnm_grid():
    # `lNm_ratio_unbounded`: unit grid 0..2m+1, r = m + 1/2, i = 0, j = m + 1
    for m in range(1, 7):
        X = [(F(k),) for k in range(2 * m + 2)]
        r2 = (F(m) + F(1, 2)) ** 2
        Ni = len(ball(X, r2, 0))
        mij = len(ball(X, r2, 0) & ball(X, r2, m + 1))
        assert d2(X[0], X[m + 1]) > r2
        assert (Ni, mij) == (m + 1, m)
        assert F(Ni, Ni - mij) == m + 1


# ---------------------------------------------------------------------------------------------
# theta*-hat, eq. s2e, E W = 2 and the variance estimator (Theorem 4, finite form)


def draws(n):
    for marks in rankings(n):
        for coins in itertools.product([0, 1], repeat=n):
            yield marks, coins


def weight(n, p, coins):
    k = sum(coins)
    return F(1, math.factorial(n)) * p**k * (1 - p) ** (n - k)


def design_moments(X, r2, p, mu1, mu0):
    n = len(X)
    N = [len(ball(X, r2, i)) for i in range(n)]
    tau = [mu1[i] - mu0[i] for i in range(n)]
    tbar = sum(tau) / n
    kern = [[1 if d2(X[i], X[j]) <= 4 * r2 else 0 for j in range(n)] for i in range(n)]
    E_star = E_star2 = E_sig = E_W = F(0)
    for marks, coins in draws(n):
        w = weight(n, p, coins)
        M = [1 if potential(X, r2, marks, i) else 0 for i in range(n)]
        W = [
            M[i] * N[i] * (mu1[i] / p if coins[i] else -mu0[i] / (1 - p)) for i in range(n)
        ]
        star = sum(W) / n
        sig = sum(
            kern[i][j] * (W[i] - tbar) * (W[j] - tbar) for i in range(n) for j in range(n)
        ) / n**2
        wb = sum(M[i] * N[i] * (1 / p if coins[i] else 1 / (1 - p)) for i in range(n)) / n
        E_star += w * star
        E_star2 += w * star**2
        E_sig += w * sig
        E_W += w * wb
    return dict(
        N=N, tau=tau, tbar=tbar, kern=kern, E_star=E_star,
        Var_star=E_star2 - E_star**2, E_sig=E_sig, E_W=E_W,
    )


def s2e(X, r2, p, mu1, mu0, N):
    n = len(X)
    tau = [mu1[i] - mu0[i] for i in range(n)]
    t1 = sum(N[i] * ((1 - p) * mu1[i] + p * mu0[i]) ** 2 for i in range(n)) / (p * (1 - p))
    t2 = sum(
        (tau[i] - tau[j]) ** 2
        for i in range(n) for j in range(i + 1, n) if d2(X[i], X[j]) <= r2
    )
    t3 = F(0)
    for i in range(n):
        for j in range(n):
            dd = d2(X[i], X[j])
            if i != j and r2 < dd <= 4 * r2:
                m = len(ball(X, r2, i) & ball(X, r2, j))
                t3 += F(m, N[i] + N[j] - m) * tau[i] * tau[j]
    return t1 + t2 + t3


def small_configs(seed, count=12):
    rng = random.Random(seed)
    out = []
    for _ in range(count):
        n = rng.randint(2, 4)
        dim = rng.choice([1, 2])
        X = random_config(rng, n, dim, 0, 4)
        r2 = F(rng.randint(1, 4))
        p = F(rng.randint(1, 4), 5)
        mu1 = [F(rng.randint(-3, 3)) for _ in range(n)]
        mu0 = [F(rng.randint(-3, 3)) for _ in range(n)]
        out.append((X, r2, p, mu1, mu0))
    return out


@pytest.mark.parametrize("X,r2,p,mu1,mu0", small_configs(4))
def test_estimator_identities(X, r2, p, mu1, mu0):
    n = len(X)
    mo = design_moments(X, r2, p, mu1, mu0)
    tau, tbar, kern = mo["tau"], mo["tbar"], mo["kern"]
    # theta*-hat is unbiased (§3.1)
    assert mo["E_star"] == tbar
    # eq. s2e: Var(sum Z*) = n² Var(theta*-hat)
    assert n**2 * mo["Var_star"] == s2e(X, r2, p, mu1, mu0, mo["N"])
    # E W = 2
    assert mo["E_W"] == 2
    # E sigma-tilde² = Var + B-tilde, and B-tilde = B_n + n^-2 sum (tau - tbar)²
    bt = sum(
        kern[i][j] * (tau[i] - tbar) * (tau[j] - tbar) for i in range(n) for j in range(n)
    ) / n**2
    bn = sum(
        kern[i][j] * (tau[i] - tbar) * (tau[j] - tbar)
        for i in range(n) for j in range(n) if i != j
    ) / n**2
    assert mo["E_sig"] == mo["Var_star"] + bt
    assert bt == bn + sum((t - tbar) ** 2 for t in tau) / n**2


@pytest.mark.parametrize("p", [F(1, 5), F(1, 2), F(3, 4)])
def test_btilde_negative(p):
    X = [(F(0),), (F(3, 2),), (F(3),)]
    mu1, mu0 = [F(1), F(-2), F(1)], [F(0)] * 3
    mo = design_moments(X, F(1), p, mu1, mu0)
    tau, tbar, kern = mo["tau"], mo["tbar"], mo["kern"]
    bt = sum(kern[i][j] * (tau[i] - tbar) * (tau[j] - tbar) for i in range(3) for j in range(3))
    bn = sum(
        kern[i][j] * (tau[i] - tbar) * (tau[j] - tbar)
        for i in range(3) for j in range(3) if i != j
    )
    assert bt / 9 == F(-2, 9) and bn / 9 == F(-8, 9)
    assert mo["E_sig"] == mo["Var_star"] - F(2, 9) < mo["Var_star"]


# ---------------------------------------------------------------------------------------------
# eq. Zbias


def test_zbias_counterexample_two_units():
    # the finite two-unit analogue; the Lean counterexample is `test_zbias_lean_counterexample`
    # sites at 0 and 11/10, units at 1/2 and 3/5, Delta = {1/2}, r = 1, c = gamma = 1
    sites, units = [F(0), F(11, 10)], [F(1, 2), F(3, 5)]

    def Y(T):  # same for both units
        return F(0) if ((0 in T) == (1 in T)) else F(-5, 3)

    # Assumption 1 with c = gamma = 1: agreement on B(u, s) for s >= 3/5 covers both sites
    assert all(abs(u - x) <= F(3, 5) for u in units for x in sites)
    assert F(5, 3) <= 1 / F(3, 5)  # s < 3/5 gives c s^-1 > 5/3
    # both sites are potential sites (more than r apart); unit 0 alone is in site 0's annulus
    assert abs(sites[0] - sites[1]) > 1
    assert abs(units[0] - sites[0]) == F(1, 2) and abs(units[1] - sites[0]) != F(1, 2)
    contamination = abs(Y({0, 1}) - Y({0}))
    assert contamination == F(5, 3) > 1  # c r^-gamma = 1
    assert contamination <= F(1) / (1 - F(1, 2))  # c (r - sup Delta)^-gamma = 2


# ---------------------------------------------------------------------------------------------
# Theorem 2: Rademacher moments, Paley-Zygmund, Step 1


def rad_moments(w):
    J = len(w)
    S = [sum(wk * (1 if b else -1) for wk, b in zip(w, z)) for z in itertools.product([0, 1], repeat=J)]
    u = F(1, 2**J)
    return S, u


@pytest.mark.parametrize("seed", range(20))
def test_rademacher(seed):
    rng = random.Random(seed)
    J = rng.randint(1, 7)
    w = [F(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(J)]
    S, u = rad_moments(w)
    Q = sum(x**2 for x in w)
    assert sum(u * s**2 for s in S) == Q
    E4 = sum(u * s**4 for s in S)
    assert E4 == 3 * Q**2 - 2 * sum(x**4 for x in w) <= 3 * Q**2
    assert sum(u for s in S if s**2 >= Q / 2) >= F(1, 12)
    # Step 2: P(S >= t) >= 1/24 with 2 t² = Q (t >= 0, compared through squares)
    assert sum(u for s in S if s >= 0 and 2 * s**2 >= Q) >= F(1, 24)
    # Cauchy-Schwarz: (sum |w|)² <= J sum w²
    assert sum(abs(x) for x in w) ** 2 <= J * Q


@pytest.mark.parametrize("seed", range(20))
def test_paley_zygmund(seed):
    rng = random.Random(seed)
    k = rng.randint(1, 6)
    p = [F(rng.randint(1, 5)) for _ in range(k)]
    tot = sum(p)
    p = [x / tot for x in p]
    Z = [F(rng.randint(0, 8), rng.randint(1, 3)) for _ in range(k)]
    theta = F(rng.randint(0, 4), 4)
    m = sum(a * z for a, z in zip(p, Z))
    q = sum(a * z**2 for a, z in zip(p, Z))
    P = sum(a for a, z in zip(p, Z) if z >= theta * m)
    assert (1 - theta) ** 2 * m**2 <= P * q


def step_y(kx, h, S, gamma=1):
    return F(1) / h**gamma * (1 if any(abs(kx - y) <= h for y in S) else 0)


def test_step1_counterexample():
    # gamma = 1, h = 1, k = 0, unit at x = 1, S = {-1}, S' = {}, s = 19/10 (any s in (c h, 2h))
    h, x, s = F(1), F(1), F(19, 10)
    S, Sp = [F(-1)], []
    assert all(abs(x - y) > s for y in S)  # S and S' agree on B(x, s)
    diff = abs(step_y(F(0), h, S) - step_y(F(0), h, Sp))
    assert diff == 1
    for c in [F(0), F(1), F(3, 2), F(9, 5)]:
        s_c = (2 + c) / 2 * h
        assert s_c < 2 * h and diff > c / s_c


def test_step1_sufficiency():
    # gamma = 1, c = 2: random checks of Assumption 1 for the Step 1 outcome on the line
    rng = random.Random(7)
    pts = [F(k, 4) for k in range(-16, 17)]
    for _ in range(3000):
        h = F(rng.randint(1, 8), 4)
        x = rng.choice(pts)
        kx = x + F(rng.randint(-4, 4), 4) * h / 1
        if abs(kx - x) > h:
            continue
        s = F(rng.randint(1, 40), 8)
        S = set(rng.sample(pts, rng.randint(0, 4)))
        near = {y for y in pts if abs(x - y) <= s}
        Sp = (S & near) | set(rng.sample(sorted(set(pts) - near), min(2, len(set(pts) - near))))
        assert (S & near) == (Sp & near)
        assert abs(step_y(kx, h, S) - step_y(kx, h, Sp)) <= 2 / s


# ---------------------------------------------------------------------------------------------
# rates: eq. optr and Remark 1


@pytest.mark.parametrize("lam,d,g", [(50.0, 1.0, 1.0), (300.0, 2.0, 0.5), (1e4, 3.0, 7.0)])
def test_optr(lam, d, g):
    beta = lam ** (-1 / (1 + d / (2 * g)))
    assert math.isclose((beta * lam) ** (-g), beta ** (d / 2), rel_tol=1e-12)
    assert math.isclose(beta ** (d / 2), lam ** (-d / (2 + d / g)), rel_tol=1e-12)


def test_remark1():
    for d in [F(1), F(2), F(3)]:
        for g in [F(k, 4) for k in range(1, 60)]:
            assert (F(4, 5) < 1 / (1 + d / (2 * g))) == (g > 2 * d)


def test_remark2():
    # E|M_r| = sum 1/N_i
    for X, r2 in configs(5, 10):
        n = len(X)
        perms = rankings(n)
        E = F(sum(sum(potential(X, r2, m, i) for i in range(n)) for m in perms), len(perms))
        assert E == sum(F(1, len(ball(X, r2, i))) for i in range(n))


# ---------------------------------------------------------------------------------------------
# theta-hat itself: eq. Zbias corrected and Theorem 1's bias bounds (`Bias.lean`)


class Model:
    """Sites `X`, units `xi` with masses `eta`, annulus radii `Delta` (a finite set of distances,
    a finitely supported unit measure in `siteMean`), outcomes `Y[u][T]` for `T` a frozenset of site indices."""

    def __init__(self, X, xi, eta, Delta, Y, r):
        self.X, self.xi, self.eta, self.Delta, self.Y, self.r = X, xi, eta, Delta, Y, r
        self.n = len(X)
        self.r2 = r * r
        self.N = [len(ball([(x,) for x in X], self.r2, i)) for i in range(self.n)]

    def ann_mean(self, i, T):
        w = [e if abs(x - self.X[i]) in self.Delta else 0 for x, e in zip(self.xi, self.eta)]
        tot = sum(w)
        return F(0) if tot == 0 else sum(wu * self.Y[u][T] for u, wu in enumerate(w)) / tot

    def potential(self, marks, i):
        return all(marks[i] <= marks[j] for j in range(self.n) if abs(self.X[i] - self.X[j]) <= self.r)

    def draw(self, p, marks, coins):
        n = self.n
        M = [1 if self.potential(marks, i) else 0 for i in range(n)]
        T = frozenset(j for j in range(n) if M[j] and coins[j])

        def arm(a, b, d):
            return a / p if d else -(b / (1 - p))

        hat = F(0)
        star = F(0)
        W = F(0)
        for i in range(n):
            a = self.ann_mean(i, T)
            hat += M[i] * self.N[i] * arm(a, a, coins[i])
            mu1, mu0 = self.ann_mean(i, frozenset([i])), self.ann_mean(i, frozenset())
            star += M[i] * self.N[i] * arm(mu1, mu0, coins[i])
            W += M[i] * self.N[i] * (1 / p if coins[i] else 1 / (1 - p))
        return hat / n, star / n, W / n

    def tau_bar(self):
        return sum(
            self.ann_mean(i, frozenset([i])) - self.ann_mean(i, frozenset()) for i in range(self.n)
        ) / self.n

    def min_c(self, gamma):
        """The least `c` in Assumption 1 for exponent `γ`: `|Y_u T − Y_u T'| ≤ c d^{−γ}` where `d` is the
        distance from the unit to the nearest site on which `T` and `T'` differ."""
        subsets = [
            frozenset(s) for k in range(self.n + 1) for s in itertools.combinations(range(self.n), k)
        ]
        c = F(0)
        for u, x in enumerate(self.xi):
            for T in subsets:
                for Tp in subsets:
                    diff = T ^ Tp
                    if not diff:
                        continue
                    d = min(abs(x - self.X[j]) for j in diff)
                    if d == 0:
                        continue
                    c = max(c, abs(self.Y[u][T] - self.Y[u][Tp]) * d**gamma)
        return c


def bias_checks(m, p, c, gamma):
    n = m.n
    delta = max(m.Delta)
    assert delta < m.r
    bound = c / (m.r - delta) ** gamma
    E_abs = E_hat = F(0)
    rows = []
    for marks, coins in draws(n):
        w = weight(n, p, coins)
        hat, star, W = m.draw(p, marks, coins)
        assert abs(hat - star) <= bound * W  # abs_thetaHat_sub_le
        E_abs += w * abs(hat - star)
        E_hat += w * hat
        rows.append((w, abs(hat - star)))
    assert E_abs <= 2 * bound  # abs_bias_thetaHat_le, first part
    assert abs(E_hat - m.tau_bar()) <= 2 * bound  # second part
    if 2 * delta <= m.r:
        rate = 2 * 2**gamma * c / m.r**gamma
        assert E_abs <= rate  # abs_bias_le_rpow
        for K in [F(1, 2), F(1), F(3), F(10)]:
            P = sum(w for w, a in rows if K / m.r**gamma <= a)
            assert P <= rate * m.r**gamma / K  # Pr_abs_thetaHat_sub_ge_le
    return E_abs


def zbias_model():
    def Y(T):
        return F(0) if ((0 in T) == (1 in T)) else F(-5, 3)

    subsets = [frozenset(s) for k in range(3) for s in itertools.combinations(range(2), k)]
    Yt = [{T: Y(T) for T in subsets} for _ in range(2)]
    return Model([F(0), F(11, 10)], [F(1, 2), F(3, 5)], [F(1), F(1)], {F(1, 2)}, Yt, F(1))


@pytest.mark.parametrize("p", [F(1, 2), F(1, 5), F(4, 5)])
def test_zbias_model_theta_hat(p):
    m = zbias_model()
    assert m.min_c(1) <= 1  # Assumption 1 with c = gamma = 1
    E_abs = bias_checks(m, p, F(1), 1)
    if p == F(1, 2):
        assert E_abs <= 4  # abs_bias_le_rpow with c = gamma = r = 1
    # every draw with both coins heads has contamination 5/3 > c r^-gamma = 1 at site 0
    assert abs(m.ann_mean(0, frozenset([0, 1])) - m.ann_mean(0, frozenset([0]))) == F(5, 3)


def random_models(seed, count=40):
    rng = random.Random(seed)
    out = []
    for _ in range(count):
        n = rng.randint(1, 3)
        r = rng.choice([F(1), F(3, 2), F(2)])
        X = [F(rng.randint(0, 30), 10) for _ in range(n)]
        U = rng.randint(1, 4)
        xi = [F(rng.randint(-5, 35), 10) for _ in range(U)]
        eta = [F(rng.randint(1, 3)) for _ in range(U)]
        dists = sorted({abs(x - s) for x in xi for s in X if abs(x - s) <= r / 2})
        Delta = set(rng.sample(dists, min(len(dists), 2))) if dists else {r / 4}
        subsets = [frozenset(s) for k in range(n + 1) for s in itertools.combinations(range(n), k)]
        Y = [{T: F(rng.randint(-4, 4)) for T in subsets} for _ in range(U)]
        p = F(rng.randint(1, 4), 5)
        gamma = rng.choice([1, 2])
        out.append((Model(X, xi, eta, Delta, Y, r), p, gamma))
    return out


@pytest.mark.parametrize("m,p,gamma", random_models(11))
def test_bias_bounds_random(m, p, gamma):
    c = m.min_c(gamma)
    bias_checks(m, p, c, gamma)


def test_zbias_paper_setting():
    """Finding 5 in the paper's own setting: `η = δ_{1/2} + ε·∑ₖ δ_{k/4}` with `ε = 1/10`,
    `Δ = [0, 1/2]`, `Y_x(S) = −5/3·1{x = 1/2}·1{exactly one of 0, 11/10 ∈ S}`, `c = γ = r = 1`."""
    eps = F(1, 10)
    lattice = [F(k, 4) for k in range(-40, 41)]
    pts = {}
    for x in lattice:
        pts[x] = pts.get(x, 0) + eps
    pts[F(1, 2)] = pts.get(F(1, 2), 0) + 1

    def Y(x, S):
        if x != F(1, 2):
            return F(0)
        return F(0) if ((F(0) in S) == (F(11, 10) in S)) else F(-5, 3)

    def mu(s, S):
        w = {x: e for x, e in pts.items() if abs(x - s) <= F(1, 2)}
        return sum(e * Y(x, S) for x, e in w.items()) / sum(w.values())

    # Assumption 1 with c = gamma = 1, x = 1/2 (Y_x = 0 elsewhere): differing sets must differ at
    # 0 or 11/10, at distances 1/2 and 3/5, so they can only differ when s < 3/5, where 5/3 < 1/s.
    assert F(5, 3) <= 1 / F(3, 5) and max(F(1, 2), F(3, 5)) == F(3, 5)
    # Assumption 2: every closed window of length 1 in the bulk holds at least 4 lattice points
    for k in range(-108, 109):  # windows inside the truncated lattice [-10, 10]
        s = F(k, 12)
        assert sum(e for x, e in pts.items() if abs(x - s) <= F(1, 2)) >= 4 * eps
    # the only nonzero outcome sits on the atom at 1/2 (mass 1 + eps): M = 2 works
    assert pts[F(1, 2)] * F(5, 3) == F(11, 6) < 2
    # both sites (1.1 > r apart) are potential and treated: contamination at site 0
    S, S0 = {F(0), F(11, 10)}, {F(0)}
    gap = abs(mu(F(0), S) - mu(F(0), S0))
    assert gap == F(11, 9) > 1  # paper's c r^-gamma
    assert gap <= 1 / (1 - F(1, 2))  # corrected c (r - sup Delta)^-gamma = 2


# ---------------------------------------------------------------------------------------------
# Lemma B.4 entry by entry (`E_wStar_sq`, `E_wStar_mul_sub`)


@pytest.mark.parametrize("X,r2,p,mu1,mu0", small_configs(8))
def test_wstar_moments(X, r2, p, mu1, mu0):
    n = len(X)
    N = [len(ball(X, r2, i)) for i in range(n)]
    tau = [mu1[i] - mu0[i] for i in range(n)]
    EW = [[F(0)] * n for _ in range(n)]
    for marks, coins in draws(n):
        w = weight(n, p, coins)
        M = [1 if potential(X, r2, marks, i) else 0 for i in range(n)]
        W = [M[i] * N[i] * (mu1[i] / p if coins[i] else -mu0[i] / (1 - p)) for i in range(n)]
        for i in range(n):
            for j in range(n):
                EW[i][j] += w * W[i] * W[j]
    for i in range(n):
        assert EW[i][i] == N[i] * (mu1[i] ** 2 / p + mu0[i] ** 2 / (1 - p))
        for j in range(n):
            dd = d2(X[i], X[j])
            rhs = F(0)
            if i == j:
                rhs += N[i] * ((1 - p) * mu1[i] + p * mu0[i]) ** 2 / (p * (1 - p)) + N[i] * tau[i] ** 2
            if dd <= r2:
                rhs -= tau[i] * tau[j]
            if r2 < dd <= 4 * r2:
                m = len(ball(X, r2, i) & ball(X, r2, j))
                rhs += F(m, N[i] + N[j] - m) * tau[i] * tau[j]
            assert EW[i][j] - tau[i] * tau[j] == rhs


# ---------------------------------------------------------------------------------------------
# Theorem 2: `exists_signs` and `stepY_spillover`


@pytest.mark.parametrize("seed", range(30))
def test_exists_signs(seed):
    rng = random.Random(seed)
    k = rng.randint(1, 4)
    omegas = rng.randint(1, 4)
    probs = [F(rng.randint(1, 5)) for _ in range(omegas)]
    tot = sum(probs)
    probs = [x / tot for x in probs]
    w = [[F(rng.randint(-6, 6), rng.randint(1, 3)) for _ in range(k)] for _ in range(omegas)]
    C = F(rng.randint(0, 12), 2)
    t = C * F(rng.randint(0, 4), 4) / (2 * k)  # 2 t² k <= C²
    assert 2 * t**2 * k <= C**2
    lhs = sum(q for q, wo in zip(probs, w) if C <= sum(abs(x) for x in wo)) / 24
    best = max(
        sum(q for q, wo in zip(probs, w) if t <= sum(x * (1 if b else -1) for x, b in zip(wo, s)))
        for s in itertools.product([False, True], repeat=k)
    )
    assert lhs <= best


GAMMAS = [0.25, 0.5, 1.0, 1.5, 2.0, 3.0]


def step_y_pt(kx, h, gamma, S):
    return h ** (-gamma) * (1 if any(math.dist(kx, y) <= h for y in S) else 0)


@pytest.mark.parametrize("gamma", GAMMAS)
@pytest.mark.parametrize("cmul", [1.0, 1.5, 4.0])
def test_stepy_spillover_random(gamma, cmul):
    c = 2**gamma * cmul
    rng = random.Random(int(gamma * 100 + cmul * 10))
    for _ in range(3000):
        h = rng.uniform(0.1, 2.0)
        x = (rng.uniform(-3, 3), rng.uniform(-3, 3))
        ang, rad_ = rng.uniform(0, 2 * math.pi), h * math.sqrt(rng.random())
        kx = (x[0] + rad_ * math.cos(ang), x[1] + rad_ * math.sin(ang))
        s = rng.uniform(0.01, 3 * h)
        S = [(rng.uniform(-6, 6), rng.uniform(-6, 6)) for _ in range(rng.randint(0, 5))]
        near = [y for y in S if math.dist(x, y) <= s]
        extra = [(rng.uniform(-6, 6), rng.uniform(-6, 6)) for _ in range(rng.randint(0, 5))]
        Sp = near + [y for y in extra if math.dist(x, y) > s]
        diff = abs(step_y_pt(kx, h, gamma, S) - step_y_pt(kx, h, gamma, Sp))
        assert diff <= c * s ** (-gamma) * (1 + 1e-12)


@pytest.mark.parametrize("gamma", GAMMAS)
def test_stepy_spillover_tight(gamma):
    # x = 0, k(x) at distance h, a treated point at distance h from k(x) and nearly 2h from x:
    # agreement holds up to s just below 2h, where c = 2^gamma is exactly enough
    h = 1.0
    for slack in [1e-1, 1e-3, 1e-6]:
        y = (2 * h - slack, 0.0)
        s = 2 * h - 2 * slack
        diff = abs(step_y_pt((h, 0.0), h, gamma, [y]) - step_y_pt((h, 0.0), h, gamma, []))
        assert diff == h ** (-gamma)
        assert diff <= 2**gamma * s ** (-gamma)
        assert diff > (2**gamma * 0.99) * (2 * h) ** (-gamma)  # any c < 2^gamma fails near 2h


# ---------------------------------------------------------------------------------------------
# Lemma B.2 fails: sampling in d = 1 and the quarter-disc ratios in d = 2


@pytest.mark.parametrize("n", [200, 2000, 20000])
def test_lemma_b2_sampling_d1(n):
    rng = random.Random(2609 + n)
    r = 0.05
    pts = sorted(rng.random() for _ in range(n))
    xi = pts[0]  # leftmost point: the boundary of supp f = [0, 1]
    j = next(k for k, x in enumerate(pts) if x > xi + r)
    xj = pts[j]
    Ni = sum(1 for x in pts if abs(x - xi) <= r)
    mij = sum(1 for x in pts if abs(x - xi) <= r and abs(x - xj) <= r)
    ratio = Ni / (Ni - mij)
    # N_i - m_ij counts the points in [x_i, x_j - r), a gap of order 1/n: O(1) points
    assert Ni - mij <= 5
    assert ratio >= Ni / 5 and Ni >= 0.5 * n * r


def quarter_disc_ratio(eps, M=200000):
    """`Vol(sector)/Vol(sector minus B(Xⱼ, 1))` for the 90° corner, `Xᵢ = 0`, `r = 1`, and `Xⱼ` on the
    bisector at distance `1 + eps`, by midpoint quadrature in polar coordinates."""
    c = 1 + eps
    tot = 0.0
    for k in range(M):
        phi = (k + 0.5) * (math.pi / 2) / M
        a = c * math.cos(phi - math.pi / 4)
        disc = a * a - c * c + 1
        rho = 1.0 if disc < 0 else min(1.0, max(0.0, a - math.sqrt(disc)))
        tot += 0.5 * rho * rho
    tot *= (math.pi / 2) / M
    return (math.pi / 4) / tot


def test_lemma_b2_quarter_disc():
    vals = {eps: quarter_disc_ratio(eps, 50000) for eps in [0.2, 0.05, 0.01]}
    assert 17.5 < vals[0.2] < 18.8
    assert 300 < vals[0.05] < 318
    assert 7600 < vals[0.01] < 8050
    for eps, v in vals.items():  # the ratio grows like 0.78 / eps²
        assert 0.7 < v * eps**2 < 0.8


# ---------------------------------------------------------------------------------------------
# the counterexamples in a general unit measure (`Witness.lean`, `Examples.lean`)


def test_zbias_lean_counterexample():
    # `zbias_counterexample`: eta = Lebesgue + 3 delta_{1/2}, Delta = [0, 1/2], c = gamma = r = 1,
    # Y_x(S) = 5/3 if x = 1/2 and S meets [21/20, 11/10]
    def mu(s, S):
        assert abs(s - F(1, 2)) <= F(1, 2)  # the atom is in the annulus
        mass = F(1) + 3
        y = F(5, 3) if any(F(21, 20) <= z <= F(11, 10) for z in S) else F(0)
        return 3 * y / mass  # Lebesgue part of the integral is 0

    for x0 in [F(k, 400) for k in range(20)]:
        for x1 in [F(21, 20) + F(k, 400) for k in range(21)]:
            assert abs(x0 - x1) > 1  # both are potential sites
            gap = abs(mu(x0, {x0, x1}) - mu(x0, {x0}))
            assert gap == F(5, 4)
            assert 1 < gap <= 1 / (1 - F(1, 2))  # above c r^-gamma, below the corrected bound
            # Assumption 1: x1 is within 3/5 of the unit at 1/2, and 5/3 <= 1/s for s <= 3/5
            assert abs(x1 - F(1, 2)) <= F(3, 5)
    assert 3 * F(5, 3) < 6  # Assumption 2 with M = 6, c_0 = 1/2


def test_example1_depends_on_n():
    # Y_x(S) = min((x/lam)^2, 1), Lebesgue units, Delta = [0, 1]: mu = x^2 + 1/(3 lam^2)
    for lam in [F(4), F(5), F(40)]:
        for x in [F(k, 20) for k in range(1, 10)]:
            s = lam * x
            assert -lam <= s - 1 and s + 1 <= lam  # the cap is not reached
            mean = ((s + 1) ** 3 - (s - 1) ** 3) / 3 / lam**2 / 2
            assert mean == x**2 + 1 / (3 * lam**2)


def test_example2_needs_invariant_units():
    # Y_x(S) = 1{S meets B(x, 1/2)}, eta = Lebesgue + a delta_0, Delta = [0, 1]
    def mu1(s, a):
        num = 1 + (a if abs(s) <= F(1, 2) else 0)
        return F(num) / (2 + (a if abs(s) <= 1 else 0))

    assert mu1(F(0), 1) == F(2, 3) and mu1(F(5), 1) == F(1, 2)
    # invariant eta (a = 0): constant
    assert {mu1(F(k, 4), 0) for k in range(-20, 21)} == {F(1, 2)}


def test_variance_estimator_can_be_negative():
    # sites 0, 3/2, 3, r = 1, p = 1/2, Y = 1: all potential, N_i = 1; coins (1, 0, 1)
    X, p = [F(0), F(3, 2), F(3)], F(1, 2)
    vals = {}
    for D in itertools.product([0, 1], repeat=3):
        Z = [1 / p if d else -1 / (1 - p) for d in D]
        th = sum(Z) / 3
        vals[D] = (
            sum(
                (Z[i] - th) * (Z[j] - th)
                for i in range(3) for j in range(3) if abs(X[i] - X[j]) <= 2
            ) / 9
        )
    assert vals[(1, 0, 1)] == F(-32, 81)


def test_simulation_theta0():
    # tau(s) is the mean of alpha over the Poisson(1) units in a disc of radius 1/2, 0 if empty
    nonempty = 1 - math.exp(-math.pi / 4)
    assert abs(nonempty - 0.5441) < 1e-4
    assert abs(1.5 * nonempty - 0.8161) < 1e-4  # the table reports 0.8157 to 0.8165
    assert abs(math.exp(-math.pi / 4) - 0.4559) < 1e-4  # Assumption 2's first clause fails


def test_simulation_assumption1_fails():
    # m treated points at distance about 2 from x move Y_x by about m/16 (weights |x - s|^-4),
    # so no c works at s = 1 when S ranges over all finite sets
    for c in [1, 10, 100]:
        m = 16 * (c + 1)
        assert m * F(1, 2**4) > c


def test_max_relative_error():
    # with mean count a c log n the largest relative deviation tends to the root of
    # (1 + t) log(1 + t) - t = 1/(a c); here a = 2 (uniform f on an interval)
    def root(v):
        lo, hi = 0.0, 50.0
        for _ in range(200):
            m = (lo + hi) / 2
            lo, hi = (m, hi) if (1 + m) * math.log1p(m) - m < v else (lo, m)
        return lo

    for c in [10, 100, 1000]:
        d = root(1 / (2 * c))
        assert d < math.sqrt(3 / c)  # so sqrt(3/c) is not a lower bound
        assert abs(d / math.sqrt(1 / c) - 1) < 0.1  # about sqrt(2/(a c))


def test_step1_fails_for_every_constant():
    # `stepY_not_spillover` (gamma = 1, k = 0): the unit at x = (c + 1)h and S = {-h}
    for h in [F(1, 2), F(1), F(3)]:
        for c in [F(0), F(1), F(2), F(10), F(1000)]:
            x = s = (c + 1) * h
            assert abs(x - (-h)) > s  # {-h} and the empty set agree on B(x, s)
            assert step_y(F(0), h, [-h]) - step_y(F(0), h, []) == 1 / h > c / s


def test_step1_repaired():
    # `stepYLocal_spillover` with gamma = 1, c = 2 and an arbitrary cover map
    rng = random.Random(8)
    pts = [F(k, 4) for k in range(-16, 17)]
    for _ in range(3000):
        h, s = F(rng.randint(1, 8), 4), F(rng.randint(1, 40), 8)
        x, kx = rng.choice(pts), rng.choice(pts)
        S = set(rng.sample(pts, rng.randint(0, 4)))
        near = {y for y in pts if abs(x - y) <= s}
        Sp = (S & near) | set(rng.sample(sorted(set(pts) - near), min(2, len(set(pts) - near))))
        ind = 1 if abs(x - kx) <= h else 0
        assert ind * abs(step_y(kx, h, S) - step_y(kx, h, Sp)) <= 2 / s


def test_lemma_b6_lens():
    # L-shaped support: the plane minus the open first quadrant; x = (t, 0), x' = (0, t),
    # radius s with t/sqrt 2 < s < t: the lens is nonempty and inside the removed quadrant
    t, s = F(1), F(4, 5)
    assert t**2 < 2 * s**2 and s < t
    grid = [F(k, 50) for k in range(-50, 101)]
    lens = [
        (a, b) for a in grid for b in grid
        if (a - t) ** 2 + b**2 <= s**2 and a**2 + (b - t) ** 2 <= s**2
    ]
    assert lens and all(a > 0 and b > 0 for a, b in lens)
