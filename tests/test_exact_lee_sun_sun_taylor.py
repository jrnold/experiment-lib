# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "scipy", "numpy", "mpmath"]
# ///
"""Mirror of `ExperimentLib/Papers/LeeSunSunTaylor/` and its subject-folder modules.

Lee, Sun, Sun & Taylor (arXiv:1311.6238v8), exact post-selection inference for the lasso.

* The lasso counterexamples to Lemma 4.1 and Theorem 4.3 (`X = I_2`, `lambda = 1`, `E = {0}`,
  `s = +1`) are checked in exact `Fraction` arithmetic, together with the matrices `A_0`, `b_0`,
  `A_1`, `b_1` of Proposition 4.2 (`lassoA0`, `lassoB0`, `lassoA1`, `lassoB1`, `lassoW`, `lassoU`
  in `ExperimentLib.Statistics.Regression.LassoSelection`).
* The Theorem 5.3 counterexample (`theorem_5_3_false`) is evaluated with mpmath: the printed
  pivot gives `P(U, pivot <= 1/2) = (a + q)/2` against `P(U)/2 = (a + q a)/2`.
* Lemma 5.1 (`polyhedron_iff`, `polySlice_eq`), Eq. (5.8) (`truncCdf_interval`), Lemma A.1
  (`truncCdf_gaussianReal_antitone`) and Lemma 2.1 (`falseCoverageRate_le`) are checked on random
  or exact instances.
* Theorems 5.2, 5.3 (corrected) and 6.1 (corrected) are checked by seeded Monte Carlo against
  `Uniform(0, 1)` and nominal coverage.
* The lasso event: for random designs, the `(E, s)` read off a numerical lasso solution satisfies
  `A_1 y <= b_1` and `A_0 y < b_0` (`lassoSelects_iff_polyhedron`).
"""

from __future__ import annotations

import itertools
import math
from fractions import Fraction as F

import mpmath as mp
import numpy as np
import pytest
from scipy import stats

# ---------------------------------------------------------------------------------------------
# Exact lasso matrices (Proposition 4.2) for small designs.
# ---------------------------------------------------------------------------------------------


def mat_mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def mat_vec(a, v):
    return [sum(a[i][k] * v[k] for k in range(len(v))) for i in range(len(a))]


def transpose(a):
    return [list(r) for r in zip(*a)]


def inv(a):
    """Gauss-Jordan inverse in exact arithmetic."""
    n = len(a)
    m = [list(map(F, row)) + [F(int(i == j)) for j in range(n)] for i, row in enumerate(a)]
    for c in range(n):
        p = next(r for r in range(c, n) if m[r][c] != 0)
        m[c], m[p] = m[p], m[c]
        piv = m[c][c]
        m[c] = [x / piv for x in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return [row[n:] for row in m]


def lasso_parts(X, lam, E, s, y):
    """`w`, `u` (Lemma 4.1) and `A_0, b_0, A_1, b_1` (Proposition 4.2), exactly."""
    n, p = len(X), len(X[0])
    N = [j for j in range(p) if j not in E]
    XE = [[X[a][j] for j in E] for a in range(n)]
    XN = [[X[a][j] for j in N] for a in range(n)]
    G = mat_mul(transpose(XE), XE)
    Gi = inv(G)
    w = mat_vec(Gi, [t - lam * si for t, si in zip(mat_vec(transpose(XE), y), s)])
    r = [ya - fa for ya, fa in zip(y, mat_vec(XE, w))]
    u = [x / lam for x in mat_vec(transpose(XN), r)]
    pinvT = mat_mul(XE, Gi)
    P = mat_mul(pinvT, transpose(XE))
    IminusP = [[F(int(i == j)) - P[i][j] for j in range(n)] for i in range(n)]
    M = [[x / lam for x in row] for row in mat_mul(transpose(XN), IminusP)]
    A0 = M + [[-x for x in row] for row in M]
    t = mat_vec(transpose(XN), mat_vec(pinvT, s))
    b0 = [1 - x for x in t] + [1 + x for x in t]
    D = [[F(s[i]) if i == j else F(0) for j in range(len(E))] for i in range(len(E))]
    A1 = [[-x for x in row] for row in mat_mul(mat_mul(D, Gi), transpose(XE))]
    b1 = [-lam * x for x in mat_vec(D, mat_vec(Gi, s))]
    return w, u, A0, b0, A1, b1


I2 = [[F(1), F(0)], [F(0), F(1)]]


def kkt_ok(X, lam, y, beta, gamma):
    """`IsLassoKKT`: stationarity, `|gamma| <= 1`, `gamma_i beta_i = |beta_i|`."""
    Xt = transpose(X)
    res = [a - b for a, b in zip(mat_vec(X, beta), y)]
    stat = [a + lam * g for a, g in zip(mat_vec(Xt, res), gamma)]
    return (
        all(x == 0 for x in stat)
        and all(abs(g) <= 1 for g in gamma)
        and all(g * b == abs(b) for g, b in zip(gamma, beta))
    )


def test_lemma_4_1_counterexample_exact():
    """`lemma_4_1_false`: at y = (1, 0) the lasso selects E = {0}, s = +1 but w = 0."""
    y = [F(1), F(0)]
    assert kkt_ok(I2, F(1), y, [F(0), F(0)], [F(1), F(0)])
    w, u, *_ = lasso_parts(I2, F(1), [0], [F(1)], y)
    assert w == [F(0)]  # sign(w) = s fails
    assert all(abs(x) < 1 for x in u)
    assert all(si * wi >= 0 for si, wi in zip([F(1)], w))  # the corrected event holds


def test_theorem_4_3_counterexample_exact():
    """`theorem_4_3_false`, `corollary_4_4_false`: at y = (2, 1), A y <= b holds for s = +1 but the
    equicorrelation set is {0, 1}, so neither the sign event nor the model event {0} occurs."""
    y = [F(2), F(1)]
    w, u, A0, b0, A1, b1 = lasso_parts(I2, F(1), [0], [F(1)], y)
    assert w == [F(1)] and u == [F(1)]
    assert all(a <= b for a, b in zip(mat_vec(A0, y), b0))
    assert all(a <= b for a, b in zip(mat_vec(A1, y), b1))
    assert any(a == b for a, b in zip(mat_vec(A0, y), b0))  # boundary of the inactive block
    # The lasso solution is beta = (1, 0), gamma = (1, 1): |gamma_1| = 1, so 1 is in the set.
    assert kkt_ok(I2, F(1), y, [F(1), F(0)], [F(1), F(1)])


def test_witness_rows_of_A0():
    """`witness_lasso`: every row a of A_0 has a^T a > 0 for X = I_2, E = {0}."""
    _, _, A0, _, _, _ = lasso_parts(I2, F(1), [0], [F(1)], [F(0), F(0)])
    assert [abs(r[1]) for r in A0] == [1, 1]
    assert all(sum(x * x for x in r) > 0 for r in A0)


def test_proposition_4_2_identities_exact():
    """`mul_lassoW_eq`, `lassoA0_inl`, `lassoA0_inr`, `lassoU_eq` on a correlated design."""
    X = [[F(1), F(1, 2), F(0)], [F(0), F(1), F(1, 3)], [F(1), F(0), F(1)], [F(2), F(-1), F(1, 2)]]
    lam = F(3, 2)
    y = [F(3), F(-1), F(2), F(1, 2)]
    for E in ([0], [0, 2], [1, 2]):
        for s in itertools.product([F(1), F(-1)], repeat=len(E)):
            w, u, A0, b0, A1, b1 = lasso_parts(X, lam, list(E), list(s), y)
            A1y = mat_vec(A1, y)
            for i in range(len(E)):
                assert s[i] * w[i] == b1[i] - A1y[i]
            A0y = mat_vec(A0, y)
            k = len(u)
            for j in range(k):
                assert A0y[j] - b0[j] == u[j] - 1
                assert A0y[k + j] - b0[k + j] == -u[j] - 1


# ---------------------------------------------------------------------------------------------
# Theorem 5.3 counterexample (printed union pivot).
# ---------------------------------------------------------------------------------------------


def test_theorem_5_3_counterexample():
    """`theorem_5_3_false` with y ~ N(0, I_2), P_1 = {y0 <= 0}, P_2 = {y0 >= 1, y1 <= 0}."""
    mp.mp.dps = 40
    a = mp.ncdf(0)
    q = 1 - mp.ncdf(1)
    assert q < a  # stdNormal_Ici_one_lt
    # Printed truncation set T' = (-inf, 0] u [1, inf): mass a + q. The printed pivot at x >= 1 is
    # at least a/(a + q) > 1/2, so {pivot <= 1/2} lies inside {y0 <= 0} (le_zero_of_truncCdf_le).
    assert a / (a + q) > mp.mpf(1) / 2
    lhs = (a + q) / 2
    p_union = a + q * a
    rhs = p_union / 2
    assert abs(lhs - rhs - q * (1 - a) / 2) < mp.mpf(10) ** -35
    assert lhs - rhs > mp.mpf("0.039")
    assert abs(lhs / p_union - mp.mpf("0.5685")) < mp.mpf("5e-5")  # instead of 1/2
    # Direct check: the median m of N(0,1) restricted to T' solves Phi(m) = (a + q)/2 with m < 0.
    m = mp.findroot(lambda t: mp.ncdf(t) - (a + q) / 2, -0.2)
    assert m < 0
    assert abs(mp.ncdf(m) - lhs) < mp.mpf(10) ** -30
    # The V^0 of P_2 in direction eta = e0 is -y1, so the corrected set drops [1, inf) when y1 > 0.
    rng = np.random.default_rng(1)
    y = rng.standard_normal((400_000, 2))
    in_u = (y[:, 0] <= 0) | ((y[:, 0] >= 1) & (y[:, 1] <= 0))
    af, qf = float(a), float(q)

    def printed(x):
        return np.where(x <= 0, stats.norm.cdf(x), af + stats.norm.cdf(x) - stats.norm.cdf(1)) / (af + qf)

    def corrected(x, z):
        mass = np.where(z <= 0, af + qf, af)
        num = np.where(x <= 0, stats.norm.cdf(x), af + stats.norm.cdf(x) - stats.norm.cdf(1))
        return num / mass

    piv_p = printed(y[in_u, 0])
    piv_c = corrected(y[in_u, 0], y[in_u, 1])
    assert abs(np.mean(piv_p <= 0.5) - float(lhs / p_union)) < 0.005
    assert abs(np.mean(piv_p <= 0.5) - 0.5) > 0.03
    assert abs(np.mean(piv_c <= 0.5) - 0.5) < 0.005
    assert stats.kstest(piv_c, "uniform").pvalue > 1e-3


# ---------------------------------------------------------------------------------------------
# Lemma 5.1, Eq. (5.8), Lemma A.1, Lemma 2.1.
# ---------------------------------------------------------------------------------------------


def v_bounds(A, b, c, z):
    """`vMinus`, `vPlus`, `vZero`."""
    Ac = A @ c
    r = b - A @ z
    neg, pos, zero = Ac < -1e-12, Ac > 1e-12, np.abs(Ac) <= 1e-12
    vm = np.max(r[neg] / Ac[neg]) if neg.any() else -np.inf
    vp = np.min(r[pos] / Ac[pos]) if pos.any() else np.inf
    v0 = np.min(r[zero]) if zero.any() else np.inf
    return vm, vp, v0


def test_lemma_5_1_polyhedron_iff():
    rng = np.random.default_rng(0)
    for _ in range(2000):
        n, m = 3, 4
        A = rng.standard_normal((m, n))
        A[0] = 0.0
        A[0, 1] = 1.0  # a row orthogonal to c below, so V^0 is active
        b = rng.standard_normal(m) + 0.5
        eta = np.array([1.0, 0.0, 0.0])
        S = np.diag([1.0, 2.0, 0.5])
        c = S @ eta / (eta @ S @ eta)
        y = rng.standard_normal(n) * 2
        z = y - c * (eta @ y)
        vm, vp, v0 = v_bounds(A, b, c, z)
        inside = bool(np.all(A @ y <= b))
        assert inside == (vm <= eta @ y <= vp and v0 >= 0)


def truncated_cdf(x, mu, sd, intervals):
    """`truncCdf (gaussianReal mu sd^2) (union of intervals) x`."""
    tot = sum(stats.norm.cdf((h - mu) / sd) - stats.norm.cdf((l - mu) / sd) for l, h in intervals)
    below = sum(
        stats.norm.cdf((min(h, x) - mu) / sd) - stats.norm.cdf((l - mu) / sd) for l, h in intervals if l < x
    )
    return below / tot


def test_eq_5_8_truncCdf_interval():
    mp.mp.dps = 30
    for a, b, x, mu, v in [(-1, 2, 0.3, 0.5, 2.0), (-math.inf, 1, -0.4, 0, 1), (0.2, math.inf, 3, -1, 0.5)]:
        sd = math.sqrt(v)
        dens = lambda t: mp.npdf(t, mu, sd)
        lo = -mp.inf if a == -math.inf else a
        hi = mp.inf if b == math.inf else b
        direct = mp.quad(dens, [lo, x]) / mp.quad(dens, [lo, hi])
        assert abs(float(direct) - truncated_cdf(x, mu, sd, [(a, b)])) < 1e-12


def test_lemma_A_1_antitone_on_unions():
    T = [(-3.0, -1.0), (0.0, 0.5), (2.0, math.inf)]
    mus = np.linspace(-4, 4, 161)
    for x in [-2.0, -0.5, 0.25, 1.0, 2.5, 10.0]:
        vals = [truncated_cdf(x, m, 1.3, T) for m in mus]
        assert all(v2 <= v1 + 1e-12 for v1, v2 in zip(vals, vals[1:]))
    # Outside the interior of T the CDF is constant in mu (the paper's strict ">" fails there).
    assert all(abs(truncated_cdf(-5.0, m, 1.0, [(-3.0, 1.0)])) < 1e-15 for m in mus)


def test_lemma_2_1_fcr_exact():
    """`falseCoverageRate_le`: FCR <= alpha P(M nonempty), on a finite space."""
    # Outcomes with probabilities, selected sets and missed indices; coverage <= alpha given M.
    alpha = F(1, 5)
    outcomes = [
        (F(1, 10), (0, 1), {0}),
        (F(2, 10), (0, 1), set()),
        (F(1, 10), (0, 1), {1}),
        (F(1, 10), (0, 1), set()),
        (F(1, 10), (0, 1), set()),
        (F(2, 10), (2,), set()),
        (F(1, 20), (2,), {2}),
        (F(3, 20), (), set()),
    ]
    for M in {o[1] for o in outcomes}:
        pM = sum(p for p, m, _ in outcomes if m == M)
        for j in M:
            assert sum(p for p, m, miss in outcomes if m == M and j in miss) <= alpha * pM
    fcr = sum(p * F(len(miss), len(m)) for p, m, miss in outcomes if m)
    p_nonempty = sum(p for p, m, _ in outcomes if m)
    assert fcr <= alpha * p_nonempty <= alpha


# ---------------------------------------------------------------------------------------------
# Monte Carlo: Theorem 5.2, Theorem 6.1, and the lasso event.
# ---------------------------------------------------------------------------------------------


def test_theorem_5_2_pivot_uniform():
    rng = np.random.default_rng(2)
    n = 3
    L = np.array([[1.0, 0, 0], [0.5, 1.0, 0], [0.2, -0.3, 0.8]])
    S = L @ L.T
    mu = np.array([0.3, -0.2, 0.5])
    A = np.array([[1.0, 1.0, 0.0], [-1.0, 0.5, 1.0], [0.0, -1.0, 0.3]])
    b = np.array([1.0, 0.5, 0.8])
    eta = np.array([1.0, -1.0, 0.5])
    c = S @ eta / (eta @ S @ eta)
    sd = math.sqrt(eta @ S @ eta)
    y = mu + rng.standard_normal((200_000, n)) @ L.T
    y = y[np.all(y @ A.T <= b, axis=1)]
    piv, zkey = [], []
    for yi in y[:20_000]:
        z = yi - c * (eta @ yi)
        vm, vp, v0 = v_bounds(A, b, c, z)
        assert v0 >= 0
        piv.append(truncated_cdf(eta @ yi, eta @ mu, sd, [(vm, vp)]))
        zkey.append(z[1])
    assert stats.kstest(piv, "uniform").pvalue > 1e-3
    # "Furthermore" (`polyhedral_conditional_law`): given z, eta'y is TN(eta'mu, eta'S eta, V-, V+),
    # so the pivot stays uniform within any set of z values.
    piv, zkey = np.array(piv), np.array(zkey)
    for mask in (zkey <= np.median(zkey), zkey > np.median(zkey)):
        assert stats.kstest(piv[mask], "uniform").pvalue > 1e-3


def lasso_cd(X, y, lam, iters=3000):
    p = X.shape[1]
    beta = np.zeros(p)
    col = (X**2).sum(0)
    for _ in range(iters):
        for j in range(p):
            r = y - X @ beta + X[:, j] * beta[j]
            zj = X[:, j] @ r
            beta[j] = np.sign(zj) * max(abs(zj) - lam, 0.0) / col[j]
    return beta


def np_lasso_parts(X, lam, E, s):
    n, p = X.shape
    N = [j for j in range(p) if j not in E]
    XE, XN = X[:, E], X[:, N]
    Gi = np.linalg.inv(XE.T @ XE)
    P = XE @ Gi @ XE.T
    M = XN.T @ (np.eye(n) - P) / lam
    t = XN.T @ (XE @ Gi) @ s
    A0 = np.vstack([M, -M])
    b0 = np.concatenate([1 - t, 1 + t])
    A1 = -np.diag(s) @ Gi @ XE.T
    b1 = -lam * np.diag(s) @ Gi @ s
    return A0, b0, A1, b1


def test_lasso_event_is_polyhedron():
    rng = np.random.default_rng(3)
    n, p, lam = 6, 4, 1.5
    X = rng.standard_normal((n, p))
    checked = 0
    for _ in range(150):
        y = X @ np.array([1.5, 0, -1.0, 0]) + rng.standard_normal(n)
        beta = lasso_cd(X, y, lam)
        gamma = X.T @ (y - X @ beta) / lam
        E = [j for j in range(p) if abs(abs(gamma[j]) - 1) < 1e-7]
        if not E:
            continue
        s = np.sign(gamma[E])
        A0, b0, A1, b1 = np_lasso_parts(X, lam, E, s)
        assert np.all(A1 @ y <= b1 + 1e-7)
        assert np.all(A0 @ y < b0)
        # Any other sign vector on E gives an empty event at this y (signs are unique).
        for s2 in itertools.product([-1.0, 1.0], repeat=len(E)):
            s2 = np.array(s2)
            if np.array_equal(s2, s):
                continue
            B0, c0, B1, c1 = np_lasso_parts(X, lam, E, s2)
            assert not (np.all(B1 @ y <= c1 - 1e-7) and np.all(B0 @ y < c0))
        checked += 1
    assert checked > 50


@pytest.mark.parametrize("alpha", [0.1, 0.2])
def test_theorem_6_1_coverage_corrected(alpha):
    """`lasso_model_coverage`: invert the corrected union pivot; conditional coverage 1 - alpha."""
    rng = np.random.default_rng(4)
    n, p, lam = 5, 3, 1.0
    X = rng.standard_normal((n, p))
    mu = X @ np.array([1.0, 0.0, 0.0])
    target_E = None
    hits = cover = 0
    for _ in range(6000):
        y = mu + rng.standard_normal(n)
        beta = lasso_cd(X, y, lam, iters=400)
        gamma = X.T @ (y - X @ beta) / lam
        E = [j for j in range(p) if abs(abs(gamma[j]) - 1) < 1e-6]
        if target_E is None and len(E) == 2:
            target_E = E
        if E != target_E:
            continue
        eta = np.linalg.pinv(X[:, E]).T[:, 0]
        c = eta / (eta @ eta)
        z = y - c * (eta @ y)
        ints = []
        for s in itertools.product([-1.0, 1.0], repeat=len(E)):
            A0, b0, A1, b1 = np_lasso_parts(X, lam, E, np.array(s))
            vm, vp, v0 = v_bounds(np.vstack([A0, A1]), np.concatenate([b0, b1]), c, z)
            if v0 >= 0 and vm < vp:
                ints.append((vm, vp))
        sd = math.sqrt(eta @ eta)
        piv = truncated_cdf(eta @ y, eta @ mu, sd, ints)
        hits += 1
        cover += alpha / 2 <= piv <= 1 - alpha / 2
    assert hits > 500
    se = math.sqrt(alpha * (1 - alpha) / hits)
    assert abs(cover / hits - (1 - alpha)) < 4 * se


def test_theorem_6_1_lasso_counterexample():
    """A lasso instance where the printed Theorem 6.1 interval under-covers.

    X has unit columns x0 = e0 and x1 = (rho, k), k = sqrt(1 - rho^2), lambda = 1, sigma = 1,
    E = {0}, eta = (X_E^+)^T e_0 = e0, mu = (1/2, 1). The event (E, s) is
    {s y0 >= 1, |rho s + k y1| < 1}, so V0_s = 1 - |rho s + k y1| depends on s, and the printed
    truncation set is always (-inf, -1] u [1, inf). Given E, the printed pivot is uniform on
    [0, a] with weight w_L and on [a, 1] with weight w_R, where a is the N(mu0, 1) share of the
    left half; it is uniform overall only if w_L = a, which fails here.
    """
    mp.mp.dps = 30
    rho = mp.mpf("0.6")
    k = mp.sqrt(1 - rho**2)
    mu0, mu1 = mp.mpf("0.5"), mp.mpf(1)

    def mass(lo, hi, m):
        return mp.ncdf(hi - m) - mp.ncdf(lo - m)

    i_plus = mass((-1 - rho) / k, (1 - rho) / k, mu1)
    i_minus = mass((-1 + rho) / k, (1 + rho) / k, mu1)
    left, right = mp.ncdf(-1 - mu0), 1 - mp.ncdf(1 - mu0)
    a = left / (left + right)
    w_left = left * i_minus / (left * i_minus + right * i_plus)

    def printed_coverage(alpha):
        lo, hi = mp.mpf(alpha) / 2, 1 - mp.mpf(alpha) / 2
        return w_left * max(0, min(hi, a) - lo) / a + (1 - w_left) * max(0, hi - max(lo, a)) / (1 - a)

    assert abs(printed_coverage(0.1) - mp.mpf("0.861449")) < mp.mpf("1e-6")
    assert abs(printed_coverage(0.2) - mp.mpf("0.722898")) < mp.mpf("1e-6")

    # Monte Carlo with the generic lasso matrices and V bounds: the printed set ignores V0.
    X = np.array([[1.0, float(rho)], [0.0, float(k)]])
    mu = np.array([float(mu0), float(mu1)])
    eta = np.array([1.0, 0.0])
    c = eta / (eta @ eta)
    parts = {s: np_lasso_parts(X, 1.0, [0], np.array([s])) for s in (1.0, -1.0)}
    rng = np.random.default_rng(5)
    hits = cov_printed = cov_corrected = 0
    for yi in mu + rng.standard_normal((60_000, 2)):
        z = yi - c * (eta @ yi)
        printed, corrected, selected = [], [], False
        for A0, b0, A1, b1 in parts.values():
            A, b = np.vstack([A0, A1]), np.concatenate([b0, b1])
            vm, vp, v0 = v_bounds(A, b, c, z)
            printed.append((vm, vp))
            if v0 >= 0:
                corrected.append((vm, vp))
            selected |= bool(np.all(A1 @ yi <= b1) and np.all(A0 @ yi < b0))
        if not selected:
            continue
        hits += 1
        x = eta @ yi
        cov_printed += 0.05 <= truncated_cdf(x, eta @ mu, 1.0, printed) <= 0.95
        cov_corrected += 0.05 <= truncated_cdf(x, eta @ mu, 1.0, corrected) <= 0.95
    se = math.sqrt(0.09 / hits)
    assert hits > 7000
    assert abs(cov_printed / hits - float(printed_coverage(0.1))) < 4 * se
    assert abs(cov_corrected / hits - 0.9) < 4 * se
