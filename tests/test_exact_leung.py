# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "numpy"]
# ///
"""Exact-enumeration checks mirroring Lean M13 (``Leung*.lean``): Leung (2022),
"Rate-optimal cluster-randomized designs for spatial interference".

Units sit on a half-integer grid in the sup metric; clusters are squares of side
2r; unit i's exposure watches the clusters meeting its r/2-ball. Every cluster
assignment is enumerated, so expectations are exact.
"""

import itertools

import numpy as np
import pytest


def grid(R, m):
    xs = np.arange(-R, R) + 0.5
    P = np.array([(x, y) for x in xs for y in xs])
    k = round(np.sqrt(m))
    side = 2 * R / k
    cx = np.floor((P[:, 0] + R) / side).astype(int)
    cy = np.floor((P[:, 1] + R) / side).astype(int)
    labels = cx * k + cy
    r = R / k
    D = np.max(np.abs(P[:, None, :] - P[None, :, :]), axis=2)
    return P, labels, r, D


def watched(labels, D, kappa):
    return [np.unique(labels[D[i] <= kappa]) for i in range(len(labels))]


def exposure_estimate(y, w, gam, p):
    T1 = np.array([w[c].all() for c in gam], dtype=float)
    T0 = np.array([(1 - w[c]).all() for c in gam], dtype=float)
    k = np.array([len(c) for c in gam])
    return np.mean((T1 / p**k - T0 / (1 - p) ** k) * y)


def expectation(fn, K, p):
    total = 0.0
    for w in itertools.product([0, 1], repeat=K):
        w = np.array(w)
        total += np.prod(np.where(w == 1, p, 1 - p)) * fn(w)
    return total


R, M, P_TREAT = 4, 16, 0.4
PTS, LABELS, RAD, DIST = grid(R, M)
N = len(LABELS)
GAMMA = watched(LABELS, DIST, RAD / 2)


def test_overlap_at_most_four_clusters():
    """Mirrors `card_cells_near_le_four` (Remark 3)."""
    assert max(len(c) for c in GAMMA) <= 4


@pytest.mark.parametrize("S", [[0], [0, 1], [2, 5, 7, 11]])
def test_exposure_probabilities(S):
    """Mirrors `E_T1`, `E_T0`: P(T1) = p^|S|, P(T0) = (1-p)^|S|."""
    S = np.array(S)
    e1 = expectation(lambda w: float(w[S].all()), M, P_TREAT)
    e0 = expectation(lambda w: float((1 - w[S]).all()), M, P_TREAT)
    assert e1 == pytest.approx(P_TREAT ** len(S))
    assert e0 == pytest.approx((1 - P_TREAT) ** len(S))


def test_exact_bias_under_linear_model():
    """Mirrors `bias_expHat_linB`: bias = -(1/n) sum_i sum_{C(j) not watched} B_ij."""
    rng = np.random.default_rng(0)
    a, B = rng.normal(size=N), rng.normal(size=(N, N)) * (DIST <= 3)
    got = expectation(lambda w: exposure_estimate(a + B @ w[LABELS], w, GAMMA, P_TREAT), M, P_TREAT)
    unwatched = np.array([[LABELS[j] not in set(GAMMA[i]) for j in range(N)] for i in range(N)])
    assert got - B.sum() / N == pytest.approx(-(B * unwatched).sum() / N, abs=1e-10)


def test_singleton_exposure_is_horvitz_thompson():
    """Mirrors `expHat_singleton`: watching only the own cluster gives HT."""
    rng = np.random.default_rng(1)
    y = rng.normal(size=N)
    own = [np.array([c]) for c in LABELS]
    for w in [rng.integers(0, 2, M) for _ in range(5)]:
        d = w[LABELS]
        ht = np.mean((d / P_TREAT - (1 - d) / (1 - P_TREAT)) * y)
        assert exposure_estimate(y, w, own, P_TREAT) == pytest.approx(ht)


def test_theorem1_bias_bound_cliff_ord():
    """Mirrors `abs_bias_expHat_le` and `interference_cliffOrd`: for the Cliff-Ord
    reduced form, |bias| <= (1/n) sum_i 2 psi_i(kappa) with psi_i the tail mass."""
    W = (DIST <= 1).astype(float)
    np.fill_diagonal(W, 0)
    W /= W.sum(1, keepdims=True)
    V = np.linalg.inv(np.eye(N) - 0.6 * W)
    beta, alpha = 1.0, 0.3
    B = beta * V
    a = V @ np.full(N, alpha)
    bias = (
        expectation(
            lambda w: exposure_estimate(a + B @ w[LABELS], w, GAMMA, P_TREAT),
            M,
            P_TREAT,
        )
        - B.sum() / N
    )
    tail = np.array([np.abs(B[i, DIST[i] > RAD / 2]).sum() for i in range(N)])
    assert abs(bias) <= 2 * tail.mean() + 1e-12


def test_dependency_bandwidth():
    """Mirrors `dist_lt_of_dep` (A_ij = 1 implies rho < 3r) and
    `dep_dist_counterexample` (eq. (A.1)'s 2r + kappa is exceeded)."""
    _, labels, r, D = grid(16, 16)
    gam = [set(c) for c in watched(labels, D, r / 2)]
    dep = np.array([[bool(gam[i] & gam[j]) for j in range(len(gam))] for i in range(len(gam))])
    far = D[dep].max()
    assert far < 3 * r
    assert far > 2 * r + r / 2


def test_theorem2_gated_outcome_violates_assumption3():
    """Mirrors `gate_interference_lower`: the supplement's gated outcome jumps by
    L(1) when one unit inside the gate but outside N(i, s) flips."""
    g = 3.0

    def dpsi(s):
        return g * s ** (-g - 1) if s > 2 ** (1 / g) else 0.0

    _, _, r, D = grid(16, 4)
    i = 8 * 32 + 8  # a unit well inside its cluster
    ones = np.ones(len(D))

    def Y(d):
        if not d[D[i] <= r / 2].all():
            return 0.0
        return sum(dpsi(s) * d[D[i] == s].mean() for s in range(1, 32) if (D[i] == s).any())

    L1 = Y(ones)
    for s in [2, 3]:
        d2 = ones.copy()
        d2[np.flatnonzero(D[i] == s + 1)[0]] = 0
        assert abs(Y(ones) - Y(d2)) == pytest.approx(L1)
        assert min(s ** (-g), 0.5) < L1


def test_variance_estimator_decomposition():
    """Mirrors `cross_sum_decomp`: the exact identity behind Theorem 4."""
    rng = np.random.default_rng(2)
    n = 7
    A = rng.integers(0, 2, (n, n)).astype(float)
    A = np.maximum(A, A.T)
    Z, X, EZ, c = (
        rng.normal(size=n),
        rng.normal(size=n),
        rng.normal(size=n),
        rng.normal(size=(n, n)),
    )
    Zbar, EZbar = Z.mean(), EZ.mean()
    R, x, a, e, d = Z - X, X - EZ, Z - EZ, EZ - EZbar, Zbar - EZbar
    lhs = (A * np.outer(Z - Zbar, Z - Zbar)).sum() - (A * np.outer(e, e)).sum() - (A * c).sum()
    rhs = (
        (A * (np.outer(x, x) - c)).sum()
        + (A * np.outer(R, R)).sum()
        + 2 * (A * np.outer(x, R)).sum()
        + 2 * (a * (A @ e)).sum()
        - 2 * d * ((a + e) * A.sum(1)).sum()
        + d**2 * A.sum()
    )
    assert lhs == pytest.approx(rhs)


@pytest.mark.parametrize("n", [1e3, 1e5, 1e7])
def test_rate_optimal_cluster_counts(n):
    """Mirrors `worstCase_mse_attained` (m* = (n^2/2)^(1/3)) and
    `untrimmed_mse_attained` (m* = sqrt(b n / a))."""
    ms = np.logspace(0, np.log10(n), 4000)
    f = (ms / n) ** 2 + 1 / ms
    assert ms[np.argmin(f)] == pytest.approx((n**2 / 2) ** (1 / 3), rel=0.01)
    assert f.min() == pytest.approx(3 * (4 * n**2) ** (-1 / 3), rel=1e-4)
    a, b = 0.3, 2.0
    g = a * ms / n + b / ms
    assert ms[np.argmin(g)] == pytest.approx(np.sqrt(b * n / a), rel=0.01)
    assert g.min() == pytest.approx(2 * np.sqrt(a * b / n), rel=1e-4)


# ---------------------------------------------------------------------------
# Theorem SA (Section 7): the bias term R_n of Theorem 4 vanishes.
# Mirrors `LeungSuperpop.lean` and `Deps/Ibragimov.lean`.
# ---------------------------------------------------------------------------


def cent_w(A):
    """`centW`: A_ij - r_i/n - c_j/n + T/n^2."""
    n = len(A)
    return A - A.sum(1)[:, None] / n - A.sum(0)[None, :] / n + A.sum() / n**2


def dep_kernel(gam):
    """`depA`: A_ij = 1[Gamma_i meets Gamma_j]."""
    K = max(max(g) for g in gam) + 1
    G = np.zeros((len(gam), K))
    for i, g in enumerate(gam):
        G[i, g] = 1
    return (G @ G.T > 0).astype(float)


def line_process(n, rng):
    """A finite-range process X_i = H(e_i, e_{i+1}) - nu on a line, e iid on {0,1,2}.

    Returns every configuration's probability and the centered values, so
    expectations are exact. Pairs farther than 1 apart are independent."""
    pe = np.array([0.5, 0.3, 0.2])
    H = rng.normal(size=(3, 3))
    configs = np.array(list(itertools.product(range(3), repeat=n + 1)))
    P = pe[configs].prod(1)
    Z = H[configs[:, :-1], configs[:, 1:]]
    nu = P @ Z[:, 0]
    assert np.allclose(P @ Z, nu)  # Assumption SA.2(a): a common mean
    return P, Z, nu


def test_superpop_centering_identity():
    """Mirrors `sum_centered_eq`: sample-mean centering is the quadratic form
    with weights `centW A` in a_i - nu, for any nu."""
    rng = np.random.default_rng(10)
    A, a = rng.random((6, 6)), rng.normal(size=6)
    lhs = (A * np.outer(a - a.mean(), a - a.mean())).sum()
    for nu in [0.0, 0.7, -3.0]:
        assert (cent_w(A) * np.outer(a - nu, a - nu)).sum() == pytest.approx(lhs)


def test_superpop_second_moment_finite_range():
    """Mirrors `abs_cov4_le_of_indep`, `abs_m2_le_of_indep`, `integral_quadForm_sq_le`,
    `sum_quad_le` and the constant of `integral_biasR_sq_le_of_indep`, by exact enumeration."""
    n, M = 7, 2.0
    P, Z, nu = line_process(n, np.random.default_rng(11))
    X = Z - nu
    B = np.abs(X).max()
    idx = np.arange(n)
    near = np.abs(np.subtract.outer(idx, idx)) <= 1
    A = (np.abs(np.subtract.outer(idx, idx)) <= 2).astype(float)
    quad = (
        near[:, None, :, None]
        | near[:, None, None, :]
        | near[None, :, :, None]
        | near[None, :, None, :]
    )
    m2 = np.einsum("k,ki,kj->ij", P, X, X)
    m4 = np.einsum("k,ki,kj,kl,km->ijlm", P, X, X, X, X)
    cov4 = m4 - np.einsum("ij,lm->ijlm", m2, m2)
    assert np.abs(cov4[~quad]).max() < 1e-12
    assert np.abs(m2[~near]).max() < 1e-12
    w = cent_w(A)
    R = M / n**2 * np.einsum("ij,ki,kj->k", w, X, X)
    # R is Theorem 4's bias term for the drawn conditional means
    for k in range(0, len(P), 97):
        z = Z[k]
        assert R[k] == pytest.approx(M / n**2 * (A * np.outer(z - z.mean(), z - z.mean())).sum())
    ER2 = P @ R**2
    aw = np.abs(w)
    core = 2 * B**4 * np.einsum("ij,kl,ijkl->", aw, aw, quad) + (B**2 * (aw * near).sum()) ** 2
    assert (M / n**2) ** 2 * core >= ER2
    c, Delta = A.sum(1).max() * M / n, near.sum(1).max()
    u = A + 3 * A.sum(1).max() / n
    assert np.einsum("ij,kl,ijkl->", u, u, quad) <= 4 * n * u.sum(1).max() ** 2 * Delta
    assert B**4 * (128 * c**2 * Delta / n + ((M + 3 * c) * Delta / n) ** 2) >= ER2


def test_superpop_parts_a_b():
    """Mirrors `integral_hac_eq_of_cover` (exact unbiasedness once A covers the dependence)
    and `var_hac_le` (Var <= 8 B^4 c^2 Delta n / m^2)."""
    n, M = 7, 2.0
    P, Z, nu = line_process(n, np.random.default_rng(12))
    X = Z - nu
    B = np.abs(X).max()
    idx = np.arange(n)
    near = np.abs(np.subtract.outer(idx, idx)) <= 1
    A = (np.abs(np.subtract.outer(idx, idx)) <= 2).astype(float)
    S = np.einsum("ij,ki,kj->k", A, X, X) / n
    assert pytest.approx(P @ X.sum(1) ** 2 / n) == P @ S
    c, Delta = A.sum(1).max() * M / n, near.sum(1).max()
    assert 8 * B**4 * c**2 * Delta * n / M**2 >= P @ (S - P @ S) ** 2
    # a kernel that misses dependent pairs is biased
    A0 = np.eye(n)
    S0 = np.einsum("ij,ki,kj->k", A0, X, X) / n
    assert abs(P @ S0 - P @ X.sum(1) ** 2 / n) > 1e-3


def pair_alpha(P, Z, i, j, k, l):
    """The alpha-mixing coefficient of the sigma-algebras of (Z_i, Z_j) and (Z_k, Z_l):
    the largest |P(S and T) - P(S) P(T)| over events of the two pairs, by enumeration."""
    _, a = np.unique(Z[:, [i, j]], axis=0, return_inverse=True)
    _, b = np.unique(Z[:, [k, l]], axis=0, return_inverse=True)
    a, b = a.ravel(), b.ravel()
    joint = np.zeros((a.max() + 1, b.max() + 1))
    np.add.at(joint, (a, b), P)
    best = 0.0
    for S in itertools.product([0, 1], repeat=joint.shape[0]):
        for T in itertools.product([0, 1], repeat=joint.shape[1]):
            s, t = np.array(S, bool), np.array(T, bool)
            best = max(best, abs(joint[np.ix_(s, t)].sum() - joint[s].sum() * joint[:, t].sum()))
    return best


def test_superpop_part_b_mixing():
    """Mirrors `var_hac_le_of_mixing` and `var_hac_le_of_separated_mixing`: for a stationary
    Markov chain of signs on a line (alpha-mixing, not finite-range), with the pair mixing
    coefficients computed exactly, Var sigma~^2 <= 4 B^4 sum u u a <= 16 B^4 n (c/M)^2 Lambda,
    and Lambda <= 4 (1/rho0 + 1)(2/rho0 + 1) sum_s (s+1) alpha(s)."""
    n, M, q = 5, 2.0, 0.8  # stay with probability q
    configs = np.array(list(itertools.product([-1.0, 1.0], repeat=n)))
    stay = (configs[:, 1:] == configs[:, :-1]).sum(1)
    P = 0.5 * q**stay * (1 - q) ** (n - 1 - stay)
    assert P.sum() == pytest.approx(1.0)
    X = configs  # common mean 0 by symmetry (Assumption SA.2(a))
    assert np.allclose(P @ X, 0)
    B = 1.0
    idx = np.arange(n)
    D = np.abs(np.subtract.outer(idx, idx))
    a = np.zeros((n,) * 4)
    for i, j, k, l in itertools.product(range(n), repeat=4):
        a[i, j, k, l] = pair_alpha(P, X, i, j, k, l)
    # alpha~(r): the largest coefficient at minimum cross distance >= r (nonincreasing)
    mind = np.minimum(np.minimum(D[:, None, :, None], D[:, None, None, :]),
                      np.minimum(D[None, :, :, None], D[None, :, None, :]))
    alpha = np.array([a[mind >= r].max() for r in range(n)])
    assert np.all(np.diff(alpha) <= 1e-15) and alpha[-1] > 0  # genuinely not finite-range
    g = alpha[D]
    assert np.all(a <= g[:, None, :, None] + g[:, None, None, :] + g[None, :, :, None]
                  + g[None, :, None, :] + 1e-12)
    A = (D <= 1).astype(float)
    u = A / n
    S = np.einsum("ij,ki,kj->k", u, X, X)
    var = P @ (S - P @ S) ** 2
    assert var <= 4 * B**4 * np.einsum("ij,kl,ijkl->", u, u, a) + 1e-12
    Lam = g.sum(1).max()
    c = A.sum(1).max() * M / n  # rows of A at most c n/M
    assert var <= 16 * B**4 * c**2 * Lam * n / M**2
    rho0 = 1.0
    S_alpha = sum((s + 1) * alpha[s] for s in range(n))
    assert Lam <= 4 * (1 / rho0 + 1) * (2 / rho0 + 1) * S_alpha


def test_ibragimov_covariance_inequality():
    """Mirrors `abs_cov_le_four_alpha`: |Cov(f, g)| <= 4 alpha, alpha the largest
    level-set dependence; equality for f = g = a fair sign."""
    rng = np.random.default_rng(13)

    def check(fv, gv, pmf):
        cov = fv @ pmf @ gv - (fv @ pmf.sum(1)) * (pmf.sum(0) @ gv)
        alpha = max(
            abs(pmf[np.ix_(fv >= s, gv >= t)].sum() - pmf[fv >= s].sum() * pmf[:, gv >= t].sum())
            for s in fv
            for t in gv
        )
        return abs(cov), 4 * alpha

    for _ in range(200):
        fv, gv = rng.uniform(-1, 1, 5), rng.uniform(-1, 1, 4)
        pmf = rng.dirichlet(np.ones(20) * 0.3).reshape(5, 4)
        cov, bound = check(fv, gv, pmf)
        assert cov <= bound + 1e-12
    cov, bound = check(np.array([-1.0, 1.0]), np.array([-1.0, 1.0]), np.diag([0.5, 0.5]))
    assert cov == pytest.approx(1.0) and bound == pytest.approx(1.0)


def test_superpop_conditional_mean_is_local_effect():
    """The Monte Carlo below uses Y_i(d) = a_i + tau_i * (treated share within kappa);
    exact enumeration confirms Z~_i = E[Z_i | outcomes] = tau_i."""
    rng = np.random.default_rng(14)
    a, tau = rng.normal(size=N), rng.normal(size=N)
    W = np.array(list(itertools.product([0, 1], repeat=M)), dtype=float)
    prob = np.prod(np.where(W == 1, P_TREAT, 1 - P_TREAT), axis=1)
    d = W[:, LABELS]
    ball = (DIST <= RAD / 2).astype(float)
    Y = a + tau * (d @ ball.T) / ball.sum(1)
    k = np.array([len(c) for c in GAMMA])
    T1 = np.stack([W[:, c].all(1) for c in GAMMA], 1)
    T0 = np.stack([(1 - W[:, c]).all(1) for c in GAMMA], 1)
    Ztil = prob @ ((T1 / P_TREAT**k - T0 / (1 - P_TREAT) ** k) * Y)
    assert np.allclose(Ztil, tau)


def test_superpop_bias_term_vanishes_monte_carlo():
    """Mirrors `tendsto_prob_biasR_of_separated`: with tau a finite-range field (moving average of
    iid noise), E[R_n^2] scales like (m/n)^2 and so vanishes when m/n -> 0. Without
    mean homogeneity (deterministic tau) R_n stays of order one."""
    rng = np.random.default_rng(15)
    out = {}
    for R, m in [(16, 64), (32, 64)]:
        P, labels, r, D = grid(R, m)
        n = len(labels)
        A = dep_kernel(watched(labels, D, r / 2))
        K = (D <= 1.0).astype(float)
        tau = rng.normal(size=(300, n)) @ (K / K.sum(1, keepdims=True)).T
        c = tau - tau.mean(1, keepdims=True)
        Rn = m / n**2 * np.einsum("ij,si,sj->s", A, c, c)
        th = np.cos(2 * np.pi * P[:, 0] / (2 * R))
        out[R] = (np.mean(Rn**2), m / n**2 * (th - th.mean()) @ A @ (th - th.mean()))
    # m/n falls by 4, so E[R^2] falls by about 16
    assert out[32][0] < out[16][0] / 8
    assert min(out[16][1], out[32][1]) > 0.5


def test_superpop_mixing_second_moment():
    """Mirrors `integral_biasR_sq_le_of_mixing`: a stationary 3-state Markov chain on a
    line (mixing, not finite-range). `a_ijkl` is the total-variation distance between the
    law of ((X_i, X_j), (X_k, X_l)) and the product of its marginals, which dominates the
    alpha-mixing coefficient of the two pairs. With `alpha(d)` the largest `a` over
    quadruples at minimum cross distance `d` (made nonincreasing) and `Lam` the largest
    row sum of `alpha(|i-k|)`, the bound `E[R^2] <= B^4 (256 c^2 Lam/n + 256((M+3c)Lam/n)^2)`
    holds, and so does `|Cov(X_i X_j, X_k X_l)| <= 4 a B^4` it is built from."""
    rng = np.random.default_rng(16)
    n, M = 6, 2.0
    T = 0.55 * np.eye(3) + 0.45 * rng.dirichlet(np.ones(3), size=3)
    w, v = np.linalg.eig(T.T)
    pi = np.real(v[:, np.argmax(np.real(w))])
    pi /= pi.sum()
    configs = np.array(list(itertools.product(range(3), repeat=n)))
    P = pi[configs[:, 0]] * np.prod(T[configs[:, :-1], configs[:, 1:]], axis=1)
    H = rng.normal(size=3)
    Z = H[configs]
    nu = P @ Z[:, 0]
    assert np.allclose(P @ Z, nu)  # common mean
    X = Z - nu
    B = np.abs(X).max()
    idx = np.arange(n)
    dist = np.abs(np.subtract.outer(idx, idx))
    A = (dist <= 2).astype(float)

    def pair_key(i, j):
        return configs[:, i] * 3 + configs[:, j]

    def tv(i, j, k, q):
        joint = np.zeros((9, 9))
        np.add.at(joint, (pair_key(i, j), pair_key(k, q)), P)
        return 0.5 * np.abs(joint - np.outer(joint.sum(1), joint.sum(0))).sum()

    a = np.zeros((n,) * 4)
    for i, j, k, q in itertools.product(range(n), repeat=4):
        a[i, j, k, q] = tv(i, j, k, q)
    dmin = np.minimum(
        np.minimum(dist[:, None, :, None], dist[:, None, None, :]),
        np.minimum(dist[None, :, :, None], dist[None, :, None, :]),
    )
    alpha = np.array([a[dmin == d].max() if (dmin == d).any() else 0 for d in range(n)])
    alpha = np.maximum.accumulate(alpha[::-1])[::-1]  # nonincreasing
    assert (alpha > 1e-3).sum() > 3  # genuinely mixing: dependence at several distances
    for i, j, k, q in itertools.product(range(n), repeat=4):
        cov = P @ (X[:, i] * X[:, j] * X[:, k] * X[:, q]) - (P @ (X[:, i] * X[:, j])) * (
            P @ (X[:, k] * X[:, q])
        )
        assert abs(cov) <= 4 * a[i, j, k, q] * B**4 + 1e-12
        assert a[i, j, k, q] <= sum(alpha[dist[x, y]] for x, y in [(i, k), (i, q), (j, k), (j, q)])
    Lam = max(alpha[dist[i]].sum() for i in range(n))
    wt = cent_w(A)
    R = M / n**2 * np.einsum("ij,ki,kj->k", wt, X, X)
    c = A.sum(1).max() * M / n
    ER2 = P @ R**2
    bound = B**4 * (256 * c**2 * Lam / n + 256 * ((M + 3 * c) * Lam / n) ** 2)
    assert bound >= ER2
    assert ER2 > 1e-6  # the bound is not compared against a zero quantity


# ---------------------------------------------------------------------------
# M13h/M13i: Lemma B.1, Theorem SA(a) counterexample and repair, Remark rrate,
# eq. (nointer). Mirrors LeungLemmaB1.lean, LeungSuperpopReach.lean,
# LeungSuperpopMixing.lean, WitnessSuperpopMixing.lean and LeungRemarks.lean.
# ---------------------------------------------------------------------------

from fractions import Fraction


def reach_model(q, r):
    """The paired-coin lattice of LeungSuperpopReach.lean at stage q, grid radius r."""
    L = 16 * 2**q
    pts = [(x, y) for x in range(L) for y in range(L)]
    pos = np.array([(x + 0.5, y + 0.5) for x, y in pts])
    cell = np.floor(pos / (2 * r)).astype(int)
    D = np.max(np.abs(pos[:, None, :] - pos[None, :, :]), axis=2)
    cells = {tuple(c) for c in cell}
    gam = [frozenset(tuple(cell[j]) for j in np.flatnonzero(D[i] <= r / 2)) for i in range(len(pts))]
    rep = [(x // 16 * 16 + x % 8, y) for x, y in pts]
    return pts, D, cells, gam, rep


def kernel(gam):
    n = len(gam)
    return np.array([[0.0 if gam[i].isdisjoint(gam[j]) else 1.0 for j in range(n)] for i in range(n)])


def test_reach_counterexample_moments():
    """r = 2: E sigma-tilde-hat^2 = 1/4 while Var(n^{-1/2} sum Z) = 1/2; m = (4 * 2^q)^2."""
    pts, D, cells, gam, rep = reach_model(0, 2.0)
    n = len(pts)
    assert n == 16**2 and len(cells) == 4**2
    same = np.array([[rep[i] == rep[j] for j in range(n)] for i in range(n)], dtype=float)
    # Two units share a coin only at distance 0 or 8 (finite-range dependence, range 8).
    assert set(np.unique(D[same == 1])) == {0.0, 8.0}
    A = kernel(gam)
    # Partners (distance 8 >= 3r) are never linked; E[X_i X_j] = same_ij / 4.
    assert np.all(A[(same == 1) & (D == 8)] == 0)
    var = Fraction(int(same.sum()), 4 * n)
    est = Fraction(int((A * same).sum()), 4 * n)
    assert var == Fraction(1, 2)
    assert est == Fraction(1, 4)


def test_reach_repair_covers_partners():
    """With r = q + 1 >= 16 the kernel reaches the partners, and E sigma-tilde-hat^2 = 1/2."""
    pts, D, cells, gam, rep = reach_model(0, 16.0)
    n = len(pts)
    same = np.array([[rep[i] == rep[j] for j in range(n)] for i in range(n)], dtype=float)
    A = kernel(gam)
    assert np.all(A[D <= 8.0] == 1)  # lower sandwich: A = 1 within kappa = r/2
    assert Fraction(int((A * same).sum()), 4 * n) == Fraction(1, 2)


def test_alpha_sum_bound():
    """sum_s (s + 1) 1[s <= 8] = 45 (the constant in alphaR_sum)."""
    assert sum((s + 1) for s in range(100) if s <= 8) == 45


def test_lemmaB1_witness_grid():
    """Lemma B.1 witness at q = 0 (WitnessSuperpopMixing.lean): [B] is nonzero and within the bound.

    16 x 16 lattice, r = 2 (16 cells of side 4), p = 1/2, spillover outcomes
    Y_i(d) = d_{partner(i)} with partners 8 apart, psi(s) = 1[s < 8]. [B] sums Cov(Z_i, Z_j)
    over pairs whose watched clusters are disjoint (A_ij = 0), as Lean's `termB`; all 2^16
    cluster assignments are enumerated, so the covariances are exact.
    """
    q, r, p = 0, 2.0, 0.5
    pts, D, cells, gam, rep = reach_model(q, r)
    n = len(pts)
    labels = sorted(cells)
    cell = np.floor(np.array([(x + 0.5, y + 0.5) for x, y in pts]) / (2 * r)).astype(int)
    idx = np.array([labels.index(tuple(c)) for c in cell])
    gam_idx = [np.array(sorted(labels.index(c) for c in g)) for g in gam]
    k = np.array([len(g) for g in gam_idx])
    index = {pt: t for t, pt in enumerate(pts)}
    partner = np.array([index[((x + 8) if x % 16 < 8 else (x - 8), y)] for x, y in pts])
    assert np.all(D[np.arange(n), partner] == 8)
    m = len(labels)
    W = np.array(list(itertools.product([0, 1], repeat=m)), dtype=np.int8)  # 2^m x m
    T1 = np.ones((len(W), n))
    T0 = np.ones((len(W), n))
    for i, g in enumerate(gam_idx):
        T1[:, i] = W[:, g].all(axis=1)
        T0[:, i] = (1 - W[:, g]).all(axis=1)
    Y = W[:, idx[partner]].astype(float)
    Z = (T1 / p**k - T0 / (1 - p) ** k) * Y
    Zc = Z - Z.mean(axis=0)
    C = Zc.T @ Zc / len(W)
    A = kernel(gam)
    termA = C[A == 1].sum() / n**2
    termB = C[A == 0].sum() / n**2
    assert np.isclose(termA + termB, np.var(Z.mean(axis=1)))
    assert termB > 1e-3  # the disjoint-cluster covariances do not vanish
    W4 = 1 / p**4 + 1 / (1 - p) ** 4
    K = 2 * W4**2 * (2 * 1 + 1)
    c = 4 * (1 + 1) * (2 + 1)
    Spsi = sum(s + 1 for s in range(100) if s / 6 < 8)
    assert Spsi == 1176
    c0 = 0.25
    bound = (2 * (2 * K * c * (2 * 1 + Spsi)) * 7**2 * c0 * np.sqrt(c0) + K * c * Spsi) / np.sqrt(n * m)
    assert abs(termB) <= bound
    assert np.isclose(termB, 70 / 1024)  # exact value at q = 0, p = 1/2


@pytest.mark.parametrize("s", range(1, 15))
def test_sup_sphere_count(s):
    """Remark rrate: 8s points of Z^2 at sup distance s; (2s+1)^2 in the ball."""
    box = [(a, b) for a in range(-s, s + 1) for b in range(-s, s + 1)]
    assert len(box) == (2 * s + 1) ** 2
    assert sum(max(abs(a), abs(b)) == s for a, b in box) == 8 * s


def test_nointer_bias_term():
    """Eq. (nointer): with singleton clusters, A = I and m = n, R_n = (1/n) sum (tau_i - tau-bar)^2."""
    rng = np.random.default_rng(7)
    n, p = 5, Fraction(1, 3)
    y1 = [Fraction(int(v)) for v in rng.integers(-5, 6, n)]
    y0 = [Fraction(int(v)) for v in rng.integers(-5, 6, n)]
    EZ = [Fraction(0)] * n
    for d in itertools.product([0, 1], repeat=n):
        pr = Fraction(1)
        for di in d:
            pr *= p if di else 1 - p
        for i in range(n):
            z = y1[i] / p if d[i] else -y0[i] / (1 - p)
            EZ[i] += pr * z
    tau = [a - b for a, b in zip(y1, y0)]
    assert EZ == tau
    Ebar = sum(EZ) / n
    R = Fraction(n, n**2) * sum((e - Ebar) ** 2 for e in EZ)
    tbar = sum(tau) / n
    assert R == sum((t - tbar) ** 2 for t in tau) / n


def power_rate(c, gamma, s):
    """Mirror of `powerRate`: c * max(s, 1)^(-gamma)."""
    return c * max(s, 1.0) ** (-gamma)


@pytest.mark.parametrize("gamma", [2.5, 3.0, 4.0])
def test_proposition1_packaged(gamma):
    """Mirror of `cliffOrd_assumption3`: with c = max(2 Ymax, |beta| K) + 1, the
    Cliff-Ord outcome moves by at most c * min(s^-gamma, 1) at every radius s, and the
    rate is antitone with psi(0) = c."""
    rng = np.random.default_rng(7)
    P = np.array([(x, y) for x in range(4) for y in range(3)], dtype=float)
    n = len(P)
    rho = np.max(np.abs(P[:, None, :] - P[None, :, :]), axis=2)
    V = rng.normal(size=(n, n)) * np.exp(-rho)
    alpha, beta = 0.3, -1.7
    eps = rng.uniform(-1, 1, size=n)

    def Y(i, d):
        return float(np.sum(V[i] * (alpha + beta * d + eps)))

    K = max(float(np.sum(np.abs(V[i]) * rho[i] ** gamma)) for i in range(n))
    assigns = [np.array(d, dtype=float) for d in itertools.product([0, 1], repeat=n)]
    Ymax = max(abs(Y(i, d)) for i in range(n) for d in assigns)
    c = max(2 * Ymax, abs(beta) * K) + 1
    assert power_rate(c, gamma, 0.0) == c
    grid_s = [-1.0, 0.0, 0.5, 1.0, 1.5, 2.0, 3.0]
    vals = [power_rate(c, gamma, s) for s in grid_s]
    assert all(a >= b for a, b in zip(vals, vals[1:]))
    for s in [x for x in grid_s if x > 0]:
        assert power_rate(c, gamma, s) == pytest.approx(c * min(s ** (-gamma), 1.0))
    for i in range(n):
        for s in grid_s:
            ball = rho[i] <= s
            worst = 0.0
            # the largest change while d agrees on the ball: flip everything outside it
            for d in assigns[:: max(1, len(assigns) // 256)]:
                d2 = d.copy()
                d2[~ball] = 1 - d2[~ball]
                worst = max(worst, abs(Y(i, d) - Y(i, d2)))
            assert worst <= power_rate(c, gamma, s) + 1e-12
