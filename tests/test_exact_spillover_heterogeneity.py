"""Exact checks for the variance inflation from random spillover weights (SpilloverHeterogeneity).

Mirrors ``ExperimentLib/Papers/SpilloverHeterogeneity/``; see
``docs/notes/spillover-heterogeneity-proof-check.md``. Outcomes are
``Y_i = sum_k M_ik g_k(d) + a_i(d)`` with random weights ``M`` independent of the
assignment. Every moment is computed by enumerating all cluster assignments
and every value of independent two-point (or three-point) weights.

The section "the printed results" uses exact rational arithmetic for the note's
findings on eqs. (4.6) and (4.7) and Proposition 3.1.
"""

import itertools
import math
from fractions import Fraction as F

import numpy as np
import pytest

REL = 1e-10


# Two helpers for ``test_unit_noise_matches_dm_variance_re``.
def _dm_weights(sizes, p: float, reps: int, seed: int, Z=None, weights=None):
    """Per-draw cluster weights ``a_c = Z_c/n1 - (1 - Z_c)/n0`` and draw probabilities.

    Draws with an empty arm are dropped (the estimate is undefined there) and
    the remaining probabilities renormalized. ``Z``/``weights`` override the
    random draws (e.g. all ``2^K`` assignments for exact results).
    """
    sizes = np.asarray(sizes, dtype=np.float64)
    if Z is None:
        rng = np.random.default_rng(seed)
        Z = (rng.random((sizes.size, reps)) < p).astype(np.float64)
        weights = np.full(reps, 1.0 / reps)
    Z = np.asarray(Z, dtype=np.float64)
    weights = np.asarray(weights, dtype=np.float64)
    n1 = sizes @ Z
    n0 = sizes.sum() - n1
    ok = (n1 > 0) & (n0 > 0)
    if not ok.any():
        raise ValueError("every assignment leaves an arm empty")
    a = Z[:, ok] / n1[ok] - (1.0 - Z[:, ok]) / n0[ok]
    w = weights[ok] / weights[ok].sum()
    return a, w


def dm_variance_re(
    sigma2: float,
    rho: float,
    labels,
    p: float,
    reps: int = 4000,
    seed: int = 0,
    Z=None,
    weights=None,
) -> float:
    """Expected variance of ``difference_in_means`` under cluster random effects, no interference.

    With ``Y_i = level + u_c + e_i`` (``Var u = rho sigma2``, ``Var e = (1-rho) sigma2``)
    the estimate is ``sum_c a_c (n_c u_c + E_c)`` with
    ``a_c = Z_c/n1 - (1 - Z_c)/n0`` (the level cancels), so

    ``Var = sigma2 E_Z[sum_c a_c^2 (rho n_c^2 + (1 - rho) n_c)]``,

    conditional on both arms being non-empty. The expectation over
    assignments is by Monte Carlo (``reps`` draws) or exact with ``Z`` and
    ``weights``. The random arm sizes are kept, not linearized.
    """
    if not 0.0 < p < 1.0:
        raise ValueError("p must lie strictly between 0 and 1")
    _, sizes = np.unique(np.asarray(labels), return_counts=True)
    m = sizes.astype(np.float64)
    a, w = _dm_weights(m, p, reps, seed, Z, weights)
    per_draw = (a**2 * (rho * m**2 + (1 - rho) * m)[:, None]).sum(axis=0)
    return float(sigma2 * (w @ per_draw))


# --- helpers -----------------------------------------------------------------


def adjacency(n, edges):
    A = np.zeros((n, n))
    for i, j in edges:
        A[i, j] = A[j, i] = 1.0
    return A


def diff_in_means(y, d):
    """Treated mean minus control mean along the last axis (0 if an arm is empty)."""
    d = np.asarray(d, dtype=bool)
    if d.all() or not d.any():
        return np.zeros(y.shape[:-1])
    return y[..., d].mean(axis=-1) - y[..., ~d].mean(axis=-1)


def dim_weights(d):
    """``c_i = D_i/n_T - (1 - D_i)/n_C``, all zero if an arm is empty (``dimWeight``)."""
    d = np.asarray(d, dtype=bool)
    if d.all() or not d.any():
        return np.zeros(d.size)
    return np.where(d, 1.0 / d.sum(), -1.0 / (~d).sum())


def het_var(d, s2, g):
    """``hetVar = sum_k g_k^2 sum_i c_i^2 s2_ik``."""
    return float(np.sum(g**2 * (dim_weights(d) ** 2 @ s2)))


def two_point_draws(m, s2):
    """All equally likely weight matrices with independent entries ``m ± sqrt(s2)``.

    Entries with ``s2 == 0`` are fixed at ``m`` (``twoPointWeights``).
    """
    support = np.argwhere(s2 > 0)
    signs = np.array(list(itertools.product([-1.0, 1.0], repeat=len(support))))
    M = np.repeat(m[None], len(signs), axis=0)
    rows, cols = support.T
    M[:, rows, cols] += signs * np.sqrt(s2[rows, cols])
    return M


def outcomes(M, g, a):
    """``Y_i = sum_k M_ik g_k + a_i`` for every weight draw (rows)."""
    return np.einsum("rik,k->ri", M, g) + a


def cluster_assignments(K):
    return [np.array(z, dtype=bool) for z in itertools.product([0, 1], repeat=K)]


def balanced_assignments(K, n1):
    out = []
    for S in itertools.combinations(range(K), n1):
        z = np.zeros(K, dtype=bool)
        z[list(S)] = True
        out.append(z)
    return out


def bernoulli_prob(z, p):
    return float(np.prod(np.where(z, p, 1 - p)))


# --- a small instance ----------------------------------------------------------

LABELS = np.array([0, 0, 1, 1, 1, 2, 3])
N, K = LABELS.size, LABELS.max() + 1
EDGES = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (0, 6), (1, 5)]
A = adjacency(N, EDGES)
RNG = np.random.default_rng(20261205)
MEAN = RNG.normal(size=(N, N)) * A + 0.1  # dense means, also off the graph
S2 = RNG.uniform(0.5, 2.0, size=(N, N)) * A  # 16 random entries
G1, G0 = RNG.normal(size=N), RNG.normal(size=N)
BASE = RNG.normal(size=N)


def messages(d):
    """Messages that depend on the sender's arm and on the whole assignment."""
    return np.where(d, G1, G0) + 0.3 * d.mean()


def fixed_part(d):
    return BASE + 0.7 * d + 0.4 * (A @ d)


def conditional_moments(m, s2, g, a, d):
    vals = diff_in_means(outcomes(two_point_draws(m, s2), g, a), d)
    return vals.mean(), vals.var()


# --- target 1: moments given the assignment --------------------------------------


def test_conditional_mean_and_variance():
    """``E_dim_spill_cond`` and ``var_dim_spill_cond``, at every assignment."""
    for z in cluster_assignments(K):
        d = z[LABELS]
        g, a = messages(d), fixed_part(d)
        mean, var = conditional_moments(MEAN, S2, g, a, d)
        assert mean == pytest.approx(diff_in_means(MEAN @ g + a, d), rel=REL, abs=1e-12)
        assert var == pytest.approx(het_var(d, S2, g), rel=REL, abs=1e-12)


def test_dim_is_weighted_sum():
    """``dim_eq_sum_dimWeight``: the difference in means is ``sum_i c_i Y_i``."""
    y = RNG.normal(size=N)
    for z in cluster_assignments(K):
        d = z[LABELS]
        assert diff_in_means(y, d) == pytest.approx(dim_weights(d) @ y, rel=REL, abs=1e-12)


def test_sum_dim_weight_sq():
    """``sum_dimWeight_sq``: ``sum_i c_i^2 = 1/n_T + 1/n_C`` with both arms nonempty."""
    for z in cluster_assignments(K):
        d = z[LABELS]
        if 0 < d.sum() < N:
            expected = 1 / d.sum() + 1 / (~d).sum()
            assert np.sum(dim_weights(d) ** 2) == pytest.approx(expected, rel=REL)


def test_noise_adds_unit_term():
    """``var_dim_spill_noise_cond``: unit noise ``eps_i`` adds ``sum_i c_i^2 tau2_i``."""
    s2 = np.zeros((N, N))
    s2[[0, 2, 3, 5, 6, 1], [1, 3, 4, 6, 0, 5]] = [0.5, 1.0, 1.5, 2.0, 0.7, 1.2]
    tau2 = RNG.uniform(0.2, 1.0, size=N)
    eps = np.array(list(itertools.product([-1.0, 1.0], repeat=N))) * np.sqrt(tau2)
    for z in cluster_assignments(K):
        d = z[LABELS]
        g, a = messages(d), fixed_part(d)
        y = outcomes(two_point_draws(MEAN, s2), g, a)[:, None, :] + eps[None, :, :]
        var = diff_in_means(y, d).var()
        expected = het_var(d, s2, g) + np.sum(dim_weights(d) ** 2 * tau2)
        assert var == pytest.approx(expected, rel=REL, abs=1e-12)


def test_unit_coefficient():
    """``var_dim_unitCoef_cond``: ``M_ik = phi_i B_ik`` gives ``sum_i c_i^2 v_i (B g)_i^2``."""
    B = RNG.uniform(0, 1, size=(N, N)) * A
    mu, v = RNG.normal(size=N), RNG.uniform(0.3, 1.5, size=N)
    phi = mu + np.array(list(itertools.product([-1.0, 1.0], repeat=N))) * np.sqrt(v)
    for z in cluster_assignments(K):
        d = z[LABELS]
        g, a = messages(d), fixed_part(d)
        y = phi * (B @ g) + a
        var = diff_in_means(y, d).var()
        expected = np.sum(dim_weights(d) ** 2 * v * (B @ g) ** 2)
        assert var == pytest.approx(expected, rel=REL, abs=1e-12)


def test_entry_design_three_point():
    """``var_dim_entry``: independent entries of any law give ``hetVar`` with their variances."""
    entries = [(0, 1), (2, 3), (4, 5), (6, 0), (1, 5)]
    values = [np.array([-1.0, 0.5, 3.0]), np.array([0.0, 2.0, 2.5])]
    probs = [np.array([0.2, 0.5, 0.3]), np.array([0.6, 0.1, 0.3])]
    laws = [(values[j % 2] * (j + 1), probs[j % 2]) for j in range(len(entries))]
    s2 = np.zeros((N, N))
    for (i, k), (x, w) in zip(entries, laws, strict=True):
        s2[i, k] = w @ x**2 - (w @ x) ** 2
    d = np.array([1, 0, 1, 1, 0, 0, 1], dtype=bool)
    g, a = messages(d), fixed_part(d)
    vals, wts = [], []
    for idx in itertools.product(range(3), repeat=len(entries)):
        M = MEAN.copy()
        prob = 1.0
        for (i, k), (x, w), j in zip(entries, laws, idx, strict=True):
            M[i, k] = x[j]
            prob *= w[j]
        vals.append(diff_in_means(M @ g + a, d))
        wts.append(prob)
    vals, wts = np.array(vals), np.array(wts)
    var = wts @ (vals - wts @ vals) ** 2
    assert var == pytest.approx(het_var(d, s2, g), rel=REL)


# --- target 2: total variance and bias ---------------------------------------------


def total_moments(m, s2, design):
    """Mean and variance of the difference in means over assignment and weights."""
    e1 = e2 = 0.0
    for z, prob in design:
        d = z[LABELS]
        vals = diff_in_means(outcomes(two_point_draws(m, s2), messages(d), fixed_part(d)), d)
        e1 += prob * vals.mean()
        e2 += prob * np.mean(vals**2)
    return e1, e2 - e1**2


def predicted_moments(m, s2, design):
    het = sum(prob * het_var(z[LABELS], s2, messages(z[LABELS])) for z, prob in design)
    dms = [diff_in_means(m @ messages(z[LABELS]) + fixed_part(z[LABELS]), z[LABELS])
           for z, _ in design]
    probs = np.array([prob for _, prob in design])
    mean = probs @ np.array(dms)
    return mean, het + probs @ (np.array(dms) - mean) ** 2


DESIGNS = {
    "bernoulli": [(z, bernoulli_prob(z, 0.4)) for z in cluster_assignments(K)],
    "complete": [(z, 1 / 6) for z in balanced_assignments(K, 2)],
}


@pytest.mark.parametrize("name", list(DESIGNS))
def test_total_variance_decomposition(name):
    """``var_dim_spill``: ``Var = E_z[hetVar] + Var_z(DM under m)``; ``E_gate_spill``."""
    design = DESIGNS[name]
    mean, var = total_moments(MEAN, S2, design)
    pmean, pvar = predicted_moments(MEAN, S2, design)
    assert mean == pytest.approx(pmean, rel=REL)
    assert var == pytest.approx(pvar, rel=REL)


def test_bias_depends_on_mean_only():
    """``bias_dim_spill``: the expectation is the same for any weight variances."""
    design = DESIGNS["bernoulli"]
    m1, v1 = total_moments(MEAN, S2, design)
    m2, v2 = total_moments(MEAN, 2.5 * S2, design)
    assert m1 == pytest.approx(m2, rel=REL)
    assert v2 > v1


def test_het_var_zero_iff():
    """``hetVar_eq_zero_iff_of_bothArms``: zero iff ``s2_ik g_k = 0`` for all ``i, k``."""
    rng = np.random.default_rng(7)
    seen = set()
    for _ in range(400):
        n = 4
        d = rng.random(n) < 0.5
        if not 0 < d.sum() < n:
            continue
        s2 = rng.uniform(0, 1, (n, n)) * (rng.random((n, n)) < 0.25)
        g = rng.normal(size=n) * (rng.random(n) < 0.5)
        zero = het_var(d, s2, g) == 0.0
        cond = bool(np.all(s2 * g[None, :] == 0))
        assert zero == cond
        seen.add(zero)
    assert seen == {True, False}


# --- target 3: dense, sparse and cluster-level forms ---------------------------------


@pytest.mark.parametrize("n_t", [1, 2])
def test_dense_complete(n_t):
    """``var_dim_spill_dense_complete``: the paper's ``(σ²/N)(1/n_T + 1/n_C) E‖g‖²``."""
    n, sigma2 = 4, 1.7
    rng = np.random.default_rng(n_t)
    mbar = rng.normal(size=(n, n))
    s2 = np.full((n, n), sigma2 / n)
    g1, g0, base = rng.normal(size=n), rng.normal(size=n), rng.normal(size=n)
    draws = two_point_draws(mbar, s2)
    dms, tot, gsq = [], [], []
    for d in balanced_assignments(n, n_t):
        g = np.where(d, g1, g0) + 0.2 * d.sum()
        a = base + d
        tot.append(diff_in_means(outcomes(draws, g, a), d))
        dms.append(diff_in_means(mbar @ g + a, d))
        gsq.append(np.sum(g**2))
    tot = np.concatenate(tot)
    var = tot.var()
    predicted = sigma2 / n * (1 / n_t + 1 / (n - n_t)) * np.mean(gsq) + np.var(dms)
    assert var == pytest.approx(predicted, rel=REL)


def test_dense_balanced_clusters():
    """``var_dim_spill_dense_balanced``: clusters of size ``m``, ``n_1`` of ``K`` treated."""
    labels, msz, n1, k = np.array([0, 0, 1, 1]), 2, 1, 2
    n, sigma2 = labels.size, 0.9
    rng = np.random.default_rng(11)
    mbar = rng.normal(size=(n, n))
    s2 = np.full((n, n), sigma2 / n)
    g1, g0 = rng.normal(size=n), rng.normal(size=n)
    draws = two_point_draws(mbar, s2)
    tot, dms, gsq = [], [], []
    for z in balanced_assignments(k, n1):
        d = z[labels]
        g, a = np.where(d, g1, g0), np.zeros(n)
        tot.append(diff_in_means(outcomes(draws, g, a), d))
        dms.append(diff_in_means(mbar @ g + a, d))
        gsq.append(np.sum(g**2))
    var = np.concatenate(tot).var()
    inflation = sigma2 / n * (1 / (msz * n1) + 1 / (msz * (k - n1))) * np.mean(gsq)
    assert var == pytest.approx(inflation + np.var(dms), rel=REL)


def test_graph_arm_counts():
    """``hetVar_graph_arms``: ``v sum_k g_k^2 (T_k/n_T^2 + C_k/n_C^2)``."""
    v = 0.8
    for z in cluster_assignments(K):
        d = z[LABELS]
        if not 0 < d.sum() < N:
            continue
        g, a = messages(d), fixed_part(d)
        _, var = conditional_moments(MEAN, v * A, g, a, d)
        t_k, c_k = A @ d, A @ (~d)
        expected = v * np.sum(g**2 * (t_k / d.sum() ** 2 + c_k / (~d).sum() ** 2))
        assert var == pytest.approx(expected, rel=REL)


# --- target 3c: balanced cluster randomization on a graph ------------------------------

N8 = 8
EDGES8 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0)]
A8 = adjacency(N8, EDGES8)
CLUSTERINGS8 = {
    "pairs": np.array([0, 0, 1, 1, 2, 2, 3, 3]),  # 4 edges inside clusters
    "spread": np.array([0, 1, 2, 3, 0, 1, 2, 3]),  # every edge cut
}
G1_8 = np.array([1.0, 0.5, 2.0, 1.5, 0.3, 1.0, 0.8, 1.2])
G0_8 = np.array([0.2, 1.0, 0.4, 0.5, 1.1, 0.6, 0.9, 0.1])


def expected_het_var_balanced(labels, n1, g1, g0, v):
    """``E_z[Var_M(DM | z)]`` by enumerating assignments and weights."""
    k = labels.max() + 1
    draws = two_point_draws(np.zeros((N8, N8)), v * A8)
    out = []
    for z in balanced_assignments(k, n1):
        d = z[labels]
        g = np.where(d, g1, g0)
        out.append(diff_in_means(outcomes(draws, g, np.zeros(N8)), d).var())
    return float(np.mean(out))


def edge_term(n_t, n_c, q, pi, g1, g0):
    """``edgeTerm``."""
    return g1**2 * (pi / n_t**2 + (q - pi) / n_c**2) + g0**2 * (
        (q - pi) / n_t**2 + (1 - 2 * q + pi) / n_c**2
    )


def split_formula(labels, n1, g1, g0, v):
    """``E_hetVar_graph_balanced_split``: all-cut value plus the within-cluster correction."""
    k = labels.max() + 1
    msz = N8 // k
    n_t, n_c = msz * n1, msz * (k - n1)
    q, pi_cut = n1 / k, n1 * (n1 - 1) / (k * (k - 1))
    gamma = n1 * (k - n1) / (k * (k - 1))
    deg = A8.sum(axis=1)
    within = np.array([sum(A8[i, j] for j in range(N8) if labels[j] == labels[i])
                       for i in range(N8)])
    cut_value = v * np.sum(deg * edge_term(n_t, n_c, q, pi_cut, g1, g0))
    correction = v * gamma * (1 / n_t**2 - 1 / n_c**2) * np.sum((g1**2 - g0**2) * within)
    return cut_value + correction


@pytest.mark.parametrize("clustering", list(CLUSTERINGS8))
@pytest.mark.parametrize("n1", [1, 2, 3])
def test_balanced_split(clustering, n1):
    """``E_hetVar_graph_balanced_split`` (and so ``E_hetVar_graph_balanced``)."""
    labels, v = CLUSTERINGS8[clustering], 0.7
    exact = expected_het_var_balanced(labels, n1, G1_8, G0_8, v)
    assert exact == pytest.approx(split_formula(labels, n1, G1_8, G0_8, v), rel=REL)


def test_clustering_matters_with_unequal_arms():
    """With ``K != 2 n_1`` and ``g_1 != g_0`` the within-cluster correction is not zero."""
    vals = [expected_het_var_balanced(lab, 1, G1_8, G0_8, 1.0) for lab in CLUSTERINGS8.values()]
    assert abs(vals[0] - vals[1]) > 1e-3


def test_balanced_half():
    """``E_hetVar_graph_balanced_half``: ``K = 2 n_1`` gives ``v sum_k |N(k)| (g1^2+g0^2)/(2 n_T^2)``."""
    v, n1 = 0.7, 2
    n_t = (N8 // 4) * n1
    expected = v * np.sum(A8.sum(axis=1) * (G1_8**2 + G0_8**2)) / (2 * n_t**2)
    for labels in CLUSTERINGS8.values():
        assert expected_het_var_balanced(labels, n1, G1_8, G0_8, v) == pytest.approx(
            expected, rel=REL
        )


@pytest.mark.parametrize("n1", [1, 3])
def test_balanced_same_message(n1):
    """``E_hetVar_graph_balanced_sameMsg``: ``(v/N)(1/n_T + 1/n_C) sum_k |N(k)| g_k^2``."""
    v, msz = 1.3, N8 // 4
    n_t, n_c = msz * n1, msz * (4 - n1)
    expected = v / N8 * (1 / n_t + 1 / n_c) * np.sum(A8.sum(axis=1) * G1_8**2)
    for labels in CLUSTERINGS8.values():
        assert expected_het_var_balanced(labels, n1, G1_8, G1_8, v) == pytest.approx(
            expected, rel=REL
        )


# --- target 2/4: reweighting ------------------------------------------------------------


def linear_variance(w, m, s2, g, a):
    """Exact variance of ``sum_i w_i Y_i`` over the weights."""
    return float((outcomes(two_point_draws(m, s2), g, a) @ w).var())


def test_reweight_sparse_removes():
    """``reweight_sparse_removes``: DM has ``hetVar = 1/2``, ``w = (1, -1, 0, 0)`` has ``0``."""
    A4 = adjacency(4, [(2, 3)])
    d = np.array([True, False, True, False])
    g, a, m = np.ones(4), np.zeros(4), np.zeros((4, 4))
    w = np.array([1.0, -1.0, 0.0, 0.0])
    assert w[d].sum() == 1 and w[~d].sum() == -1
    assert linear_variance(dim_weights(d), m, A4, g, a) == pytest.approx(0.5, rel=REL)
    assert het_var(d, A4, g) == pytest.approx(0.5, rel=REL)
    assert linear_variance(w, m, A4, g, a) == 0.0


def test_reweight_lower_bound():
    """``reweight_hetVar_ge`` and ``hetVar_le_reweight``."""
    rng = np.random.default_rng(3)
    n = 5
    d = np.array([True, True, False, False, False])
    g = rng.uniform(0.5, 1.5, size=n)
    s2 = rng.uniform(0, 1, (n, n)) * (rng.random((n, n)) < 0.5)
    r = s2 @ g**2
    r0 = r.min()
    bound = r0 * (1 / d.sum() + 1 / (~d).sum())
    # constant r_i: s2_ik = r_const * p_ik / g_k^2 with rows of p summing to one
    p = rng.dirichlet(np.ones(n), size=n) * (rng.random((n, n)) < 0.7)
    p = np.where(p.sum(axis=1, keepdims=True) > 0, p, 1.0 / n)
    p /= p.sum(axis=1, keepdims=True)
    s2_const = 0.6 * p / g[None, :] ** 2
    dm_infl = linear_variance(dim_weights(d), np.zeros((n, n)), s2_const, g, np.zeros(n))
    assert dm_infl == pytest.approx(0.6 * (1 / d.sum() + 1 / (~d).sum()), rel=REL)
    for _ in range(25):
        u, t = rng.uniform(-1, 2, size=d.sum()), rng.uniform(-1, 2, size=(~d).sum())
        if abs(u.sum()) < 0.1 or abs(t.sum()) < 0.1:
            continue
        w = np.zeros(n)
        w[d], w[~d] = u / u.sum(), -t / t.sum()
        infl = np.sum(g**2 * (w**2 @ s2))
        assert infl >= bound - 1e-12
        assert linear_variance(w, np.zeros((n, n)), s2_const, g, np.zeros(n)) >= dm_infl - 1e-12


def test_two_point_moments():
    """``twoPoint_moments``: means ``m``, variances ``s2``, uncorrelated entries."""
    m = np.array([[0.3, -1.0], [2.0, 0.0]])
    s2 = np.array([[0.5, 0.0], [1.7, 4.0]])
    draws = two_point_draws(m, s2).reshape(-1, 4)
    assert np.allclose(draws.mean(axis=0), m.ravel())
    cov = np.cov(draws.T, bias=True)
    assert np.allclose(cov, np.diag(s2.ravel()))


def test_unit_noise_matches_dm_variance_re():
    """The term is unit-level noise: with constant ``r_i = r`` it is ``dm_variance_re(r, rho=0)``."""
    rng = np.random.default_rng(5)
    g = rng.uniform(0.5, 1.5, size=N)
    p = rng.dirichlet(np.ones(N), size=N)
    r = 0.8
    s2 = r * p / g[None, :] ** 2  # sum_k g_k^2 s2_ik = r for every i
    Z = np.array([z for z in cluster_assignments(K)], dtype=float).T
    probs = np.array([bernoulli_prob(z, 0.3) for z in cluster_assignments(K)])
    both = [(z, pr) for z, pr in zip(cluster_assignments(K), probs, strict=True)
            if 0 < z[LABELS].sum() < N]
    total = sum(pr for _, pr in both)
    expected = sum(pr * het_var(z[LABELS], s2, g) for z, pr in both) / total
    assert dm_variance_re(r, 0.0, LABELS, 0.3, Z=Z, weights=probs) == pytest.approx(
        expected, rel=REL
    )


# --- asymptotics (SpilloverHeterogeneityCLT.lean) -------------------------------------------


def test_het_var_bounds():
    """``hetVar_bounds``, ``hetVar_dense_bounds``, ``hetVar_graph_bounds``."""
    rng = np.random.default_rng(9)
    for _ in range(200):
        n = rng.integers(3, 9)
        d = rng.random(n) < 0.5
        if not 0 < d.sum() < n:
            continue
        a_min = min(d.sum(), (~d).sum())
        g = rng.normal(size=n)
        s2 = rng.uniform(0, 1, (n, n))
        tot = np.sum(s2 @ g**2)
        h = het_var(d, s2, g)
        assert tot / n**2 - 1e-12 <= h <= tot / a_min**2 + 1e-12
        sigma2 = rng.uniform(0.1, 3)
        h = het_var(d, np.full((n, n), sigma2 / n), g)
        gsq = np.sum(g**2)
        assert 4 * sigma2 * gsq / n**2 - 1e-12 <= h <= 2 * sigma2 * gsq / (a_min * n) + 1e-12
        Ag = (rng.random((n, n)) < 0.3).astype(float)
        Ag = np.triu(Ag, 1)
        Ag = Ag + Ag.T
        v, deg = rng.uniform(0.1, 2), Ag.sum(axis=1)
        h = het_var(d, v * Ag, g)
        lo = v * np.sum(deg * g**2) / n**2
        hi = v * deg.max() * np.max(np.abs(g)) ** 2 * n / a_min**2
        assert lo - 1e-12 <= h <= hi + 1e-12


@pytest.mark.parametrize("eps", [0.2, 0.5, 1.0])
def test_chebyshev_bound(eps):
    """``pr_dev_dim_spill_le``: exact tail probability under the mixture design."""
    design = DESIGNS["bernoulli"]
    _, pvar = predicted_moments(MEAN, S2, design)
    pmean, _ = predicted_moments(MEAN, S2, design)
    pr = 0.0
    for z, prob in design:
        d = z[LABELS]
        vals = diff_in_means(outcomes(two_point_draws(MEAN, S2), messages(d), fixed_part(d)), d)
        pr += prob * np.mean(np.abs(vals - pmean) >= eps)
    assert pr <= pvar / eps**2 + 1e-12


def test_balanced_expected_het_var_bound():
    """``E_hetVar_balanced_le``: ``E_z[hetVar] <= N rbar / a^2``."""
    for labels in CLUSTERINGS8.values():
        for n1 in (1, 2, 3):
            v = 0.7
            rbar = max(
                float(np.max((v * A8) @ np.where(z[labels], G1_8, G0_8) ** 2))
                for z in balanced_assignments(4, n1)
            )
            a = 2 * min(n1, 4 - n1)
            exact = expected_het_var_balanced(labels, n1, G1_8, G0_8, v)
            assert exact <= N8 * rbar / a**2 + 1e-12


def ring_noise_distribution(n, g1, g0):
    """Exact law of ``(DM - E_M DM)/sd_M`` on a ring, alternate units treated, ``±1`` edge weights.

    Each unit has two neighbors; the ``n`` entries with a treated sender carry ``2 g1/n``
    and the ``n`` with a control sender ``2 g0/n`` (signs symmetric), so the noise is
    ``(2/n)(g1 S1 + g0 S0)`` with ``S1, S0`` independent sums of ``n`` signs.
    """
    j = np.arange(n + 1)
    pmf = np.array([math.comb(n, i) for i in j], dtype=float) / 2.0**n
    s = 2 * j - n
    x = (2 / n) * (g1 * s[:, None] + g0 * s[None, :])
    prob = pmf[:, None] * pmf[None, :]
    sd = math.sqrt((2 / n) ** 2 * n * (g1**2 + g0**2))
    return x.ravel() / sd, prob.ravel()


def kolmogorov_to_normal(x, prob):
    order = np.argsort(x)
    x, prob = x[order], prob[order]
    ux, inv = np.unique(x, return_inverse=True)
    mass = np.bincount(inv, weights=prob)
    cdf = np.cumsum(mass)
    phi = np.array([0.5 * (1 + math.erf(t / math.sqrt(2))) for t in ux])
    return float(max(np.max(np.abs(cdf - phi)), np.max(np.abs(cdf - mass - phi))))


def test_ring_clt_conditions_and_convergence():
    """``clt_dim_spill_bounded`` on a ring: the bound ``B_n`` holds and the CDF converges."""
    g1, g0 = 1.0, 0.5
    alpha, W, Gbar = 0.5, 1.0, max(g1, g0)
    eta = g1**2 + g0**2  # totNoise / N = sum_k |N(k)| g_k^2 / N
    dists = []
    for n in (8, 32, 128, 512):
        d = np.arange(n) % 2 == 0
        A_ring = adjacency(n, [(i, (i + 1) % n) for i in range(n)])
        g = np.where(d, g1, g0)
        h = het_var(d, A_ring, g)
        tot = np.sum(A_ring @ g**2)
        assert eta * n <= tot + 1e-9
        assert h == pytest.approx(4 / n**2 * tot, rel=REL)
        B = 2 * W * Gbar / (alpha * math.sqrt(eta)) / math.sqrt(n)
        max_term = np.max(np.abs(dim_weights(d))) * Gbar * 2 * W
        assert max_term <= B * math.sqrt(h) + 1e-12
        assert 2 * n * B**3 == pytest.approx(2 * (2 * W * Gbar / (alpha * math.sqrt(eta))) ** 3
                                             / math.sqrt(n), rel=REL)
        dists.append(kolmogorov_to_normal(*ring_noise_distribution(n, g1, g0)))
    assert all(a > b for a, b in itertools.pairwise(dists))
    assert dists[-1] < 0.05


# --- the printed results, in exact arithmetic ---------------------------------------------------


def exact_var(vals):
    mean = sum(vals, F(0)) / len(vals)
    return sum(((v - mean) ** 2 for v in vals), F(0)) / len(vals)


def exact_dm(y, d):
    t = [v for v, di in zip(y, d, strict=True) if di]
    c = [v for v, di in zip(y, d, strict=True) if not di]
    return sum(t, F(0)) / len(t) - sum(c, F(0)) / len(c)


def path(A, g, h, y0, w, periods):
    """Eq. (3.2) with a persistent matrix, no observation noise: ``outcomePath``."""
    n, y = len(y0), list(y0)
    for t in range(periods):
        msg = [g(y[j], w[t + 1][j]) for j in range(n)]
        y = [sum((A[i][j] * msg[j] for j in range(n)), F(0)) + h(y[i], w[t + 1][i])
             for i in range(n)]
    return y


def sign_dm_variance(g, h, w, periods, sigma2, n=4):
    """Variance of the DM over all ``2^(n^2)`` sign matrices with entry variance ``sigma2/n``.

    Entries are ``±1`` and outcomes start at zero. For the linear ``g`` and ``h`` used here every
    outcome is linear in the matrix, so the scale factor comes out of the variance.
    """
    signs = np.array(list(itertools.product([-1, 1], repeat=n * n)), dtype=np.int64)
    A = signs.reshape(-1, n, n)
    y = np.zeros((len(A), n), dtype=np.int64)
    for t in range(periods):
        y = np.einsum("rij,rj->ri", A, g(y, w[t + 1])) + h(y, w[t + 1])
    d = w[periods].astype(bool)
    n_t, n_c = int(d.sum()), int((~d).sum())
    total = n_c * y[:, d].sum(axis=1) - n_t * y[:, ~d].sum(axis=1)  # n_t n_c times the DM
    first, second = int(total.sum()), int((total**2).sum())
    var = F(second, len(A)) - F(first, len(A)) ** 2
    return F(sigma2) / n * var / (n_t * n_c) ** 2


def printed_47(w_next, sigma2):
    """Eq. (4.7) with ``g_t = W_{t+1}``."""
    n, n_t = len(w_next), int(sum(w_next))
    return F(sigma2) / n * n_t * (F(1, n_t) + F(1, n - n_t))


W_EX = {1: np.array([1, 1, 0, 0]), 2: np.array([1, 0, 1, 0])}


def treat_msg(y, w):
    return np.broadcast_to(w, y.shape)


def test_eq_47_exact_at_first_period():
    """``var_dim_outcomePath_one``."""
    var = sign_dm_variance(treat_msg, lambda y, w: 0 * y, W_EX, 1, 3)
    assert var == printed_47(W_EX[1], 3) == F(3, 2)


def test_eq_47_exact_without_carryover():
    """``var_dim_outcomePath``: at the second period when ``h`` ignores the past outcome."""
    var = sign_dm_variance(treat_msg, lambda y, w: 0 * y, W_EX, 2, 3)
    assert var == printed_47(W_EX[2], 3) == F(3, 2)


def test_eq_47_omits_carried_noise():
    """``var_inflation_DM_counterexample``: ``h_t = Y_t`` gives 9/2 against a printed 3/2."""
    var = sign_dm_variance(treat_msg, lambda y, w: y, W_EX, 2, 3)
    assert var == F(9, 2)
    assert printed_47(W_EX[2], 3) == F(3, 2)


def test_eq_47_constant_treatment_factor_four():
    """``var_dim_carried_const``: the same treatments twice give four times eq. (4.7)."""
    w = {1: W_EX[1], 2: W_EX[1]}
    assert sign_dm_variance(treat_msg, lambda y, w: y, w, 2, 3) == 4 * printed_47(W_EX[1], 3)


def test_eq_46_per_unit_noise():
    """``var_unit_spill``: ``(sigma^2/N) sum g_k^2``, over all sign rows, exactly."""
    n, g, sigma2 = 4, [F(1), F(-2), F(1, 3), F(5, 2)], F(3)
    vals = [sum(s * x for s, x in zip(row, g, strict=True))
            for row in itertools.product([-1, 1], repeat=n)]
    assert sigma2 / n * exact_var(vals) == sigma2 / n * sum(x * x for x in g)


def test_unit_noise_limit_and_dm_order():
    """``tendsto_unit_noise``: with messages 1 the unit noise is constant, the DM term ``4/N``."""
    sigma2 = F(3, 2)
    for n in (4, 40, 400):
        unit = sigma2 / n * n
        assert unit == sigma2
        assert unit * (F(2, n) + F(2, n)) == 4 * sigma2 / n


def test_subtracting_common_term_changes_nothing():
    """``dim_sub_common``."""
    y, d = [F(5), F(2), F(7), F(1)], [1, 1, 0, 0]
    assert exact_dm([v - F(9, 7) for v in y], d) == exact_dm(y, d)


def test_bias_of_common_mean_spillover():
    """``bias_dim_tte_rowConst``: ignoring ``mu Gbar`` costs its change between the two targets."""
    n, mu, direct = 4, F(3, 5), F(-6, 5)
    A = [[mu / n] * n for _ in range(n)]  # sigma = 0: only the mean weights enter the bias

    def outcomes_at(d):
        return path(A, lambda y, w: F(w), lambda y, w: 1 + direct * w, [F(0)] * n, {1: d}, 1)

    def avg(v):
        return sum(v, F(0)) / n

    d1, d2 = [0, 0, 0, 1], [1, 1, 1, 1]
    target = avg(outcomes_at(d2)) - avg(outcomes_at(d1))
    dms = []
    for s in itertools.combinations(range(n), 2):
        d = [int(i in s) for i in range(n)]
        dms.append(exact_dm(outcomes_at(d), d))
    bias = sum(dms, F(0)) / len(dms) - target
    fixed_bias = direct - direct * (F(1) - F(1, 4))
    assert bias == fixed_bias - (mu * 1 - mu * F(1, 4))


# Proposition 3.1: sample means of outcomes, with sigma = 0 so that the matrix is ``mu^{ij}/N``.
# Every population below replicates one pattern, so the sample means are the same at every N.


def sample_means(mu, g, h, y0, w, periods, copies):
    n = len(y0) * copies
    y0, w = list(y0) * copies, {t: list(v) * copies for t, v in w.items()}
    A = [[F(mu, n)] * n for _ in range(n)]
    return [sum(path(A, g, h, y0, w, t), F(0)) / n for t in range(periods + 1)]


@pytest.mark.parametrize("copies", [1, 3])
def test_prop_31_interaction_coefficient(copies):
    """(3.6): ``h_t = Y_t W_{t+1}`` is not multiplied by the matrix, so its factor is 1, not mu."""
    mu, w = 2, {1: [1, 0]}
    nu = sample_means(mu, lambda y, w: F(0), lambda y, w: y * w, [F(1)] * 2, w, 1, copies)
    printed = (mu * 1) * nu[0] * F(1, 2)  # lambda = E[(M + M_t) lambda_t] = 2
    assert nu[1] == F(1, 2)
    assert printed == 1


@pytest.mark.parametrize("copies", [1, 3])
def test_prop_31_staggered_rollout(copies):
    """(3.7): the mean of ``Y_t W_{t+1}`` is not a product of means when ``W_1 <= W_2``."""
    w = {1: [1, 0, 0, 0], 2: [1, 1, 1, 0]}
    assert all(a <= b for a, b in zip(w[1], w[2], strict=True))
    # mu = 1, so the coefficient of (3.6) is 1 and the previous point plays no part
    nu = sample_means(1, lambda y, w: F(0), lambda y, w: y * w, [F(1)] * 4, w, 2, copies)
    assert nu[1] == F(1, 4)
    assert nu[2] == F(1, 4)
    assert nu[1] * F(3, 4) == F(3, 16)


def exact_rank(rows):
    rows, rank = [r[:] for r in rows], 0
    for col in range(len(rows[0])):
        piv = next((i for i in range(rank, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for i in range(rank + 1, len(rows)):
            f = rows[i][col] / rows[rank][col]
            rows[i] = [a - f * b for a, b in zip(rows[i], rows[rank], strict=True)]
        rank += 1
    return rank


def test_prop_31_two_probabilities_do_not_identify():
    """``p_0 = 0`` and ``p_t = 1/2`` after: two values, but the same data from two models.

    The models are ``g = w`` and ``g = 1/2`` (``mu = 1``, ``h = 0``, ``sigma = 0``). With exactly
    half the units treated every period, all outcomes agree, and the all-treated paths differ.
    """
    periods, n = 6, 4
    w = {t: [1, 0, 1, 0] if t % 2 else [0, 1, 1, 0] for t in range(1, periods + 1)}
    A = [[F(1, n)] * n for _ in range(n)]
    y0 = [F(0)] * n

    def model_w(y, w):
        return F(w)

    def model_half(y, w):
        return F(1, 2)

    def none(y, w):
        return F(0)

    for t in range(periods + 1):
        assert path(A, model_w, none, y0, w, t) == path(A, model_half, none, y0, w, t)
    all_on = {t: [1] * n for t in range(1, periods + 1)}
    assert path(A, model_w, none, y0, all_on, periods) == [F(1)] * n
    assert path(A, model_half, none, y0, all_on, periods) == [F(1, 2)] * n
    nu = [F(0)] + [F(1, 2)] * periods
    design = [[F(1), nu[t], F(1, 2), nu[t] / 2] for t in range(periods)]
    assert exact_rank(design) == 2


def test_prop_31_two_probabilities_can_suffice():
    """The failure is about the design, not every design: 1/4 then 3/4 gives full rank here."""
    delta, gamma, theta, lam = F(1), F(1, 2), F(-1, 3), F(1, 5)
    p = [F(1, 4)] * 4 + [F(3, 4)] * 4
    nu = [F(0)]
    for q in p:
        nu.append(delta + gamma * nu[-1] + theta * q + lam * nu[-1] * q)
    assert exact_rank([[F(1), nu[t], p[t], nu[t] * p[t]] for t in range(len(p))]) == 4
