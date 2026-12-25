"""Exact-enumeration checks for Ugander, Karrer, Backstrom & Kleinberg (2013), "Graph cluster
randomization: network exposure to multiple universes" (arXiv:1305.6979). They mirror the Lean in
``ExperimentLib/Core/Exposure/`` (``Exposure.lean``, ``ExposureCluster.lean``, ``ThreeNet.lean``)
and ``ExperimentLib/Papers/UganderKarrerBackstromKleinberg/``.

Every cluster assignment is enumerated (``2^K`` of them), so probabilities, expectations and
variances are exact; the small cases use ``fractions.Fraction``, and tests that take a float ``p``
use floating point. Neighborhoods are closed
(``i`` plus its neighbors), as in the paper. See ``docs/notes/ugander-proof-check.md``.
"""

import itertools
import math
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------------------------
# graphs, exposure conditions, designs


def graph_from_edges(n, edges):
    nbrs = [set() for _ in range(n)]
    for i, j in edges:
        nbrs[i].add(j)
        nbrs[j].add(i)
    return [sorted(s) for s in nbrs]


def cycle_power(n, k):
    return [sorted({(i + s) % n for s in range(-k, k + 1)} - {i}) for i in range(n)]


def torus(m):
    """m x m torus grid, 4-neighbor."""
    idx = lambda x, y: (x % m) * m + (y % m)  # noqa: E731
    return [
        sorted({idx(x + 1, y), idx(x - 1, y), idx(x, y + 1), idx(x, y - 1)})
        for x in range(m)
        for y in range(m)
    ]


# a small irregular graph: 8 units, degrees 1..4
SMALL = graph_from_edges(
    8, [(0, 1), (1, 2), (2, 3), (3, 0), (2, 4), (4, 5), (5, 6), (6, 4), (6, 7), (1, 5)]
)
SMALL_LABELS = [0, 0, 1, 1, 2, 2, 3, 3]


def thresh_exp(nbrs, t, x, i, z):
    """threshExp: z_i = x and at least t_i neighbors have x."""
    return z[i] == x and t[i] <= sum(1 for j in nbrs[i] if z[j] == x)


def full_exp(nbrs, x, i, z):
    return z[i] == x and all(z[j] == x for j in nbrs[i])


def core_exp_bruteforce(nbrs, t, x, i, z):
    """coreExp as defined in Lean: exists W containing i, all x, each v in W has >= t_v
    neighbors in W."""
    V = [v for v in range(len(nbrs)) if z[v] == x]
    if i not in V:
        return False
    others = [v for v in V if v != i]
    for r in range(len(others) + 1):
        for extra in itertools.combinations(others, r):
            W = set(extra) | {i}
            if all(t[v] <= sum(1 for u in nbrs[v] if u in W) for v in W):
                return True
    return False


def core_exp_peel(nbrs, t, x, i, z):
    """The heterogeneous k-core by peeling (the paper's maximal subgraph)."""
    W = {v for v in range(len(nbrs)) if z[v] == x}
    changed = True
    while changed:
        changed = False
        for v in list(W):
            if sum(1 for u in nbrs[v] if u in W) < t[v]:
                W.remove(v)
                changed = True
    return i in W


def assignments(K, p):
    for zc in itertools.product([False, True], repeat=K):
        w = F(1) if isinstance(p, F) else 1.0
        for b in zc:
            w *= p if b else 1 - p
        yield w, zc


def lift(labels, zc):
    return [zc[c] for c in labels]


def clus_set(nbrs, labels, i):
    return {labels[i]} | {labels[j] for j in nbrs[i]}


def exposure_probs(nbrs, labels, sigma, p):
    K = max(labels) + 1
    n = len(nbrs)
    pi = [0] * n
    for w, zc in assignments(K, p):
        z = lift(labels, zc)
        for i in range(n):
            if sigma(i, z):
                pi[i] += w
    return pi


def joint_probs(nbrs, labels, s1, s2, p):
    K = max(labels) + 1
    n = len(nbrs)
    pij = [[0] * n for _ in range(n)]
    for w, zc in assignments(K, p):
        z = lift(labels, zc)
        a = [s1(i, z) for i in range(n)]
        b = [s2(j, z) for j in range(n)]
        for i in range(n):
            if a[i]:
                for j in range(n):
                    if b[j]:
                        pij[i][j] += w
    return pij


def ht_moments(nbrs, labels, s1, s0, y1, y0, p, junk=None):
    """Exact mean and variance of htExp; outcomes off the exposure events are `junk`."""
    K = max(labels) + 1
    n = len(nbrs)
    pi1 = exposure_probs(nbrs, labels, s1, p)
    pi0 = exposure_probs(nbrs, labels, s0, p)
    m1 = m2 = 0
    for w, zc in assignments(K, p):
        z = lift(labels, zc)
        tot = 0
        for i in range(n):
            e1, e0 = s1(i, z), s0(i, z)
            yobs = y1[i] if e1 else y0[i] if e0 else (junk[i] if junk else 0)
            tot += (F(int(e1)) / pi1[i] - F(int(e0)) / pi0[i]) * yobs
        est = tot / n
        m1 += w * est
        m2 += w * est * est
    return m1, m2 - m1 * m1, pi1, pi0


def var_all_pairs(nbrs, labels, s1, s0, y1, y0, p):
    """var_htExp: (1/n^2) sum_ij [y1y1 c11 - y1y0 c10 - y0y1 c01 + y0y0 c00]."""
    n = len(nbrs)
    pi1 = exposure_probs(nbrs, labels, s1, p)
    pi0 = exposure_probs(nbrs, labels, s0, p)
    J = {
        (a, b): joint_probs(nbrs, labels, sa, sb, p)
        for (a, sa) in ((1, s1), (0, s0))
        for (b, sb) in ((1, s1), (0, s0))
    }
    pis = {1: pi1, 0: pi0}
    ys = {1: y1, 0: y0}
    sign = {(1, 1): 1, (1, 0): -1, (0, 1): -1, (0, 0): 1}
    tot = 0
    for i in range(n):
        for j in range(n):
            for (a, b), s in sign.items():
                c = J[a, b][i][j] / (pis[a][i] * pis[b][j]) - 1
                tot += s * ys[a][i] * ys[b][j] * c
    return tot / n**2


# ---------------------------------------------------------------------------------------------
# exposure conditions (section 2)


@pytest.mark.parametrize("x", [False, True])
def test_full_is_threshold_at_degree_and_nesting(x):
    n = len(SMALL)
    deg = [len(s) for s in SMALL]
    for z in itertools.product([False, True], repeat=n):
        for i in range(n):
            full = full_exp(SMALL, x, i, z)
            assert full == thresh_exp(SMALL, deg, x, i, z)  # fullExp_iff_threshExp
            assert full == thresh_exp(SMALL, [1.0 * d for d in deg], x, i, z)  # fracExp_one
            # absExp_of_deg_le: k >= deg gives full exposure
            assert full == thresh_exp(SMALL, [min(5, d) for d in deg], x, i, z)
            # nesting (threshExp_mono) and threshExp_of_fullExp
            for q in (0.25, 0.5, 0.75):
                lo = thresh_exp(SMALL, [q * d for d in deg], x, i, z)
                hi = thresh_exp(SMALL, [(q + 0.25) * d for d in deg], x, i, z)
                assert (not hi) or lo
                assert (not full) or lo


@pytest.mark.parametrize("q", [0.34, 0.5, 1.0])
def test_core_exposure_definition_and_prop_3_2(q):
    """coreExp (exists-W form) equals the peeled heterogeneous core, and implies threshExp."""
    n = len(SMALL)
    t = [q * len(s) for s in SMALL]
    for z in itertools.product([False, True], repeat=n):
        for i in range(n):
            core = core_exp_bruteforce(SMALL, t, True, i, z)
            assert core == core_exp_peel(SMALL, t, True, i, z)
            if core:
                assert thresh_exp(SMALL, t, True, i, z)  # threshExp_of_coreExp


# ---------------------------------------------------------------------------------------------
# exposure probabilities under graph cluster randomization (section 3)

P = F(1, 3)


def test_full_exposure_probabilities_and_joints():
    """expProb_fullExp_true/false and the three joint probabilities."""
    s1 = lambda i, z: full_exp(SMALL, True, i, z)  # noqa: E731
    s0 = lambda i, z: full_exp(SMALL, False, i, z)  # noqa: E731
    S = [clus_set(SMALL, SMALL_LABELS, i) for i in range(len(SMALL))]
    pi1 = exposure_probs(SMALL, SMALL_LABELS, s1, P)
    pi0 = exposure_probs(SMALL, SMALL_LABELS, s0, P)
    J11 = joint_probs(SMALL, SMALL_LABELS, s1, s1, P)
    J00 = joint_probs(SMALL, SMALL_LABELS, s0, s0, P)
    J10 = joint_probs(SMALL, SMALL_LABELS, s1, s0, P)
    for i in range(len(SMALL)):
        assert pi1[i] == P ** len(S[i])
        assert pi0[i] == (1 - P) ** len(S[i])
        for j in range(len(SMALL)):
            assert J11[i][j] == P ** len(S[i] | S[j])
            assert J00[i][j] == (1 - P) ** len(S[i] | S[j])
            expect = P ** len(S[i]) * (1 - P) ** len(S[j]) if not (S[i] & S[j]) else 0
            assert J10[i][j] == expect
            # fullExp_assoc_true / _false / _cross
            assert pi1[i] * pi1[j] <= J11[i][j]
            assert pi0[i] * pi0[j] <= J00[i][j]
            assert J10[i][j] <= pi1[i] * pi0[j]


def tail_prob(p, ws, T):
    """tailProb: corrected base case f(0, T) = 1[T <= 0]; peels the head of the list."""
    if not ws:
        return F(1) if T <= 0 else F(0)
    return p * tail_prob(p, ws[1:], T - ws[0]) + (1 - p) * tail_prob(p, ws[1:], T)


def paper_f(p, w, j, T):
    """Proposition 3.1's recursion exactly as printed (w is 1-indexed)."""
    if j == 1:
        return p * (1 if w[1] > T else 0)
    return p * paper_f(p, w, j - 1, T - w[j]) + (1 - p) * paper_f(p, w, j - 1, T)


def test_tail_prob_is_direct_sum():
    """Pr_wsum_ge: the recursion equals the sum over all coin outcomes."""
    rng = random.Random(0)
    for _ in range(40):
        ws = [rng.randint(0, 4) for _ in range(rng.randint(0, 5))]
        for T in range(-2, sum(ws) + 3):
            direct = sum(
                w
                for w, z in assignments(len(ws), P)
                if sum(a for a, b in zip(ws, z, strict=True) if b) >= T
            )
            assert tail_prob(P, ws, T) == direct


def test_prop_3_1_published_base_case_is_wrong():
    """published_expProb_counterexample: two adjacent vertices, singleton clusters, k = 1."""
    nbrs = graph_from_edges(2, [(0, 1)])
    labels = [0, 1]
    one = [1, 1]
    pi1 = exposure_probs(nbrs, labels, lambda i, z: thresh_exp(nbrs, one, True, i, z), P)
    pi0 = exposure_probs(nbrs, labels, lambda i, z: thresh_exp(nbrs, one, False, i, z), P)
    w = {1: 1}
    assert pi1[0] == P**2
    assert P * paper_f(P, w, 1, 1 - 0) == 0  # published: p f(s-1, k - w_is)
    assert pi0[0] == (1 - P) ** 2
    assert (1 - P) * (1 - paper_f(P, w, 1, 1 - 1 + 1)) == 1 - P  # published control formula
    assert P * tail_prob(P, [1], 1) == P**2
    assert (1 - P) * (1 - tail_prob(P, [1], 1 - 1 + 1)) == (1 - P) ** 2
    # the base case also fails for T <= 0: Pr[w1 X1 >= 0] = 1, not p
    assert paper_f(P, {1: 2}, 1, 0) == P and tail_prob(P, [2], 0) == 1


@pytest.mark.parametrize("kind", ["abs1", "abs2", "frac0.5", "frac0.34", "full"])
def test_prop_3_1_corrected(kind):
    """expProb_threshExp_true/false: p f(s-1, ceil(t) - w_is),
    (1-p)[1 - f(s-1, d - ceil(t) + 1)]."""
    deg = [len(s) for s in SMALL]
    if kind.startswith("abs"):
        k = int(kind[3:])
        t = [min(k, d) for d in deg]
    elif kind.startswith("frac"):
        q = float(kind[4:])
        t = [q * d for d in deg]
    else:
        t = deg
    pi1 = exposure_probs(SMALL, SMALL_LABELS, lambda i, z: thresh_exp(SMALL, t, True, i, z), P)
    pi0 = exposure_probs(SMALL, SMALL_LABELS, lambda i, z: thresh_exp(SMALL, t, False, i, z), P)
    for i in range(len(SMALL)):
        own = SMALL_LABELS[i]
        wt = {}
        for j in SMALL[i]:
            wt[SMALL_LABELS[j]] = wt.get(SMALL_LABELS[j], 0) + 1
        others = sorted(clus_set(SMALL, SMALL_LABELS, i) - {own})
        ws = [wt.get(c, 0) for c in others]
        ceil_t = math.ceil(t[i])
        assert pi1[i] == P * tail_prob(P, ws, ceil_t - wt.get(own, 0))
        assert pi0[i] == (1 - P) * (1 - tail_prob(P, ws, deg[i] - ceil_t + 1))
        # pow_le_expProb_threshExp_true/false
        s = len(others) + 1
        assert P**s <= pi1[i] and (1 - P) ** s <= pi0[i]


# ---------------------------------------------------------------------------------------------
# the HT estimator: unbiasedness and exact variance


def random_outcomes(n, seed, lo=0, hi=5):
    rng = random.Random(seed)
    return (
        [F(rng.randint(lo, hi)) for _ in range(n)],
        [F(rng.randint(lo, hi)) for _ in range(n)],
        [F(rng.randint(-50, 50)) for _ in range(n)],
    )


@pytest.mark.parametrize("kind", ["full", "frac0.5", "abs1"])
def test_unbiased_and_variance_formulas(kind):
    """E_htExp, var_htExp (all pairs), var_htExp_decomp with eqs. (4) and (5)."""
    deg = [len(s) for s in SMALL]
    t = deg if kind == "full" else [0.5 * d for d in deg] if kind == "frac0.5" else [1] * 8
    s1 = lambda i, z: thresh_exp(SMALL, t, True, i, z)  # noqa: E731
    s0 = lambda i, z: thresh_exp(SMALL, t, False, i, z)  # noqa: E731
    y1, y0, junk = random_outcomes(len(SMALL), 1)
    mean, var, pi1, pi0 = ht_moments(SMALL, SMALL_LABELS, s1, s0, y1, y0, P, junk)
    n = len(SMALL)
    assert mean == sum(a - b for a, b in zip(y1, y0, strict=True)) / n
    assert var == var_all_pairs(SMALL, SMALL_LABELS, s1, s0, y1, y0, P)
    # eq. (4) for each arm and eq. (5) for the covariance
    J = lambda a, b: joint_probs(SMALL, SMALL_LABELS, a, b, P)  # noqa: E731
    J11, J00, J10 = J(s1, s1), J(s0, s0), J(s1, s0)

    def var_hat(pi, Jxx, y):
        tot = sum((1 - pi[i]) / pi[i] * y[i] ** 2 for i in range(n))
        tot += sum(
            (Jxx[i][j] - pi[i] * pi[j]) / (pi[i] * pi[j]) * y[i] * y[j]
            for i in range(n)
            for j in range(n)
            if j != i
        )
        return tot / n**2

    cov = (
        sum(
            (J10[i][j] - pi1[i] * pi0[j]) / (pi1[i] * pi0[j]) * y1[i] * y0[j]
            for i in range(n)
            for j in range(n)
            if j != i
        )
        - sum(y1[i] * y0[i] for i in range(n))
    ) / n**2
    assert var == var_hat(pi1, J11, y1) + var_hat(pi0, J00, y0) - 2 * cov


def test_disjoint_cluster_sets_are_uncorrelated():
    """cov_htUnit_eq_zero: units with disjoint S_i have independent exposures."""
    deg = [len(s) for s in SMALL]
    t = [0.5 * d for d in deg]
    s1 = lambda i, z: thresh_exp(SMALL, t, True, i, z)  # noqa: E731
    s0 = lambda i, z: thresh_exp(SMALL, t, False, i, z)  # noqa: E731
    pi = {
        1: exposure_probs(SMALL, SMALL_LABELS, s1, P),
        0: exposure_probs(SMALL, SMALL_LABELS, s0, P),
    }
    sig = {1: s1, 0: s0}
    S = [clus_set(SMALL, SMALL_LABELS, i) for i in range(len(SMALL))]
    for a in (0, 1):
        for b in (0, 1):
            Jab = joint_probs(SMALL, SMALL_LABELS, sig[a], sig[b], P)
            for i in range(8):
                for j in range(8):
                    if not (S[i] & S[j]):
                        assert Jab[i][j] == pi[a][i] * pi[b][j]


@pytest.mark.parametrize("p", [F(1, 2), F(1, 3), F(4, 5)])
def test_prop_3_3_proof_iff_is_false(p):
    """shared_cluster_indep_counterexample: absolute k = 1, edges 0-1, 0-2, 3-4, clusters {0, 1}
    and {2, 3, 4}. S_0 and S_3 share the second cluster, yet the exposures of 0 and 3 are
    independent for every pair of arms. Fractional q = 1/2 gives the same events."""
    nbrs = graph_from_edges(5, [(0, 1), (0, 2), (3, 4)])
    labels = [0, 0, 1, 1, 1]
    deg = [len(s) for s in nbrs]
    assert min(deg) >= 1
    assert clus_set(nbrs, labels, 0) & clus_set(nbrs, labels, 3) == {1}
    for t in ([1] * 5, [F(d, 2) for d in deg]):
        for x in (True, False):
            for y in (True, False):
                sx = lambda i, z: thresh_exp(nbrs, t, x, i, z)  # noqa: B023, E731
                sy = lambda i, z: thresh_exp(nbrs, t, y, i, z)  # noqa: B023, E731
                pix = exposure_probs(nbrs, labels, sx, p)
                piy = exposure_probs(nbrs, labels, sy, p)
                assert joint_probs(nbrs, labels, sx, sy, p)[0][3] == pix[0] * piy[3]


def test_prop_3_3_proof_iff_fails_without_degenerate_threshold():
    """The "only if" of the proof fails for absolute k = 2 exposure too (Python only): vertex 0 has three neighbors in one
    cluster B and one in a cluster C, so `3 X_B + X_C >= 2` is just `X_B` and C is irrelevant to
    0's exposure, although C is in S_0."""
    nbrs = [[1, 2, 3, 4], [0], [0], [0], [0, 5], [4]]
    labels = [0, 1, 1, 1, 2, 3]
    t = [2, 1, 1, 1, 1, 1]  # absolute k = 2, with min(k, degree)
    s = lambda i, z: thresh_exp(nbrs, t, True, i, z)  # noqa: E731
    pi = exposure_probs(nbrs, labels, s, P)
    J = joint_probs(nbrs, labels, s, s, P)
    assert clus_set(nbrs, labels, 0) & clus_set(nbrs, labels, 5) == {2}
    assert pi[0] == P**2 and pi[5] == P**2
    assert J[0][5] == pi[0] * pi[5]


# ---------------------------------------------------------------------------------------------
# closed-form variance for full exposure (validated above), used on larger graphs


def var_full_closed_form(nbrs, labels, p, y1, y0):
    n = len(nbrs)
    S = [clus_set(nbrs, labels, i) for i in range(n)]
    tot = 0.0
    for i in range(n):
        for j in range(n):
            s = len(S[i] & S[j])
            c11 = p ** (-s) - 1
            c00 = (1 - p) ** (-s) - 1
            c10 = -1 if s else 0
            tot += y1[i] * y1[j] * c11 + y0[i] * y0[j] * c00 - (y1[i] * y0[j] + y0[i] * y1[j]) * c10
    return tot / n**2


def test_closed_form_matches_enumeration():
    s1 = lambda i, z: full_exp(SMALL, True, i, z)  # noqa: E731
    s0 = lambda i, z: full_exp(SMALL, False, i, z)  # noqa: E731
    y1, y0, _ = random_outcomes(8, 2)
    _, var, _, _ = ht_moments(SMALL, SMALL_LABELS, s1, s0, y1, y0, P)
    got = var_full_closed_form(
        SMALL, SMALL_LABELS, float(P), [float(v) for v in y1], [float(v) for v in y0]
    )
    assert got == pytest.approx(float(var), rel=1e-12)


def max_cluster_size(labels):
    return max(labels.count(c) for c in set(labels))


@pytest.mark.parametrize("p", [0.3, 0.5])
def test_prop_3_3_bound(p):
    """var_htExp_le_of_bounded_degree on the small graph with outcomes at the top of [0, Y_M]."""
    n = len(SMALL)
    Delta = max(len(s) for s in SMALL)
    cmax = max_cluster_size(SMALL_LABELS)
    YM = 3.0
    rng = random.Random(3)
    y1 = [rng.uniform(0, YM) for _ in range(n)]
    y0 = [rng.uniform(0, YM) for _ in range(n)]
    var = var_full_closed_form(SMALL, SMALL_LABELS, p, y1, y0)
    m = Delta + 1
    K = YM**2 * ((Delta + 1) ** 2 * cmax + 1) * ((p**-m - 1) + ((1 - p) ** -m - 1) + 2)
    assert var <= K / n


@pytest.mark.parametrize("p", [0.3, 0.5, 0.7])
@pytest.mark.parametrize("k", [1, 2, 3])
def test_prop_4_3_lower_bound(p, k):
    """le_var_htExp_fullExp: vertex randomization on the d-regular k-th cycle power."""
    n = 20
    nbrs = cycle_power(n, k)
    d = 2 * k
    Ym = 1.5
    rng = random.Random(k)
    y1 = [Ym + rng.uniform(0, 2) for _ in range(n)]
    y0 = [Ym + rng.uniform(0, 2) for _ in range(n)]
    var = var_full_closed_form(nbrs, list(range(n)), p, y1, y0)
    sharp = Ym**2 / n * (p ** -(d + 1) + (1 - p) ** -(d + 1))
    assert var >= sharp * (1 - 1e-12)
    assert sharp >= Ym**2 / n * (p ** -(d + 1) + (1 - p) ** -(d + 1) - 1)  # as stated
    # the sharp bound is attained with no edges (d = 0) and constant outcomes y1 = y0 = Ym
    assert var_full_closed_form([[]] * n, list(range(n)), p, [Ym] * n, [Ym] * n) == (
        pytest.approx(Ym**2 / n * (1 / p + 1 / (1 - p)))
    )


# ---------------------------------------------------------------------------------------------
# section 4: restricted growth, 3-net clustering, Propositions 4.2 and 4.4


def balls(nbrs, v, rmax):
    out = [{v}]
    for _ in range(rmax):
        cur = set(out[-1])
        for u in out[-1]:
            cur |= set(nbrs[u])
        out.append(cur)
    return out


def growth_constant(nbrs, rmax=8):
    """Smallest kappa with |B_{r+1}(v)| <= kappa |B_r(v)| for all v and 1 <= r <= rmax."""
    kap = 0.0
    for v in range(len(nbrs)):
        B = balls(nbrs, v, rmax + 1)
        for r in range(1, rmax + 1):
            kap = max(kap, len(B[r + 1]) / len(B[r]))
    return kap


def three_net(nbrs, order):
    """The paper's greedy marking, then nearest-center assignment (ties by lowest index)."""
    n = len(nbrs)
    marked = [False] * n
    centers = []
    for v in order:
        if not marked[v]:
            centers.append(v)
            for u in balls(nbrs, v, 2)[2]:
                marked[u] = True
    dist = []
    for v in centers:
        B = balls(nbrs, v, n)
        dv = {}
        for r, b in enumerate(B):
            for u in b:
                dv.setdefault(u, r)
        dist.append(dv)
    assign = [min(range(len(centers)), key=lambda c: (dist[c].get(w, 10**9), c)) for w in range(n)]
    return centers, [centers[a] for a in assign]


GROWTH_GRAPHS = {
    "cycle-power-2": cycle_power(40, 2),
    "cycle-power-3": cycle_power(42, 3),
    "torus-8": torus(8),
}


@pytest.mark.parametrize("name", list(GROWTH_GRAPHS))
@pytest.mark.parametrize("seed", [0, 1, 2])
def test_three_net_props_4_2_and_dependence(name, seed):
    nbrs = GROWTH_GRAPHS[name]
    n = len(nbrs)
    d = len(nbrs[0])
    assert all(len(s) == d for s in nbrs)
    kap = growth_constant(nbrs)
    order = list(range(n))
    random.Random(seed).shuffle(order)
    centers, assign = three_net(nbrs, order)
    # ThreeNet fields: separation, cover, C_j subset of B_2(v_j)
    for a in centers:
        B2 = balls(nbrs, a, 2)[2]
        assert all(b == a or b not in B2 for b in centers)
    for w in range(n):
        assert w in balls(nbrs, assign[w], 2)[2]
    S = [clus_set(nbrs, assign, i) for i in range(n)]
    for i in range(n):
        assert len(S[i]) <= kap**3 + 1e-9  # card_clusSet_le_pow_three
        B = balls(nbrs, i, 6)
        dep = [j for j in range(n) if S[i] & S[j]]
        assert set(dep) <= B[6]  # depSet_subset_ball_six
        assert len(dep) <= kap**5 * (d + 1) + 1e-9  # card_depSet_le
        # sum of |B_1(c)| over clusters meeting B_1(i) is at most |B_4(i)|
        assert sum(len(nbrs[c]) + 1 for c in S[i]) <= len(B[4])


@pytest.mark.parametrize("name", list(GROWTH_GRAPHS))
@pytest.mark.parametrize("p", [0.3, 0.5])
def test_prop_4_4_bounds(name, p):
    nbrs = GROWTH_GRAPHS[name]
    n = len(nbrs)
    d = len(nbrs[0])
    kap = growth_constant(nbrs)
    _, assign = three_net(nbrs, list(range(n)))
    YM = 2.0
    rng = random.Random(7)
    for y1, y0 in [
        ([YM] * n, [0.0] * n),
        ([YM] * n, [YM] * n),
        (
            [rng.uniform(0, YM) for _ in range(n)],
            [rng.uniform(0, YM) for _ in range(n)],
        ),
    ]:
        var = var_full_closed_form(nbrs, assign, p, y1, y0)
        Dn = kap**5 * (d + 1)
        m = math.floor(kap**3)
        sharp = YM**2 / n * (Dn + 1) * ((p**-m - 1) + ((1 - p) ** -m - 1) + 2)
        x = kap**3
        paper = (
            YM**2 / n * ((p**-x - 1) + Dn * (p ** (-2 * x - 1) - 1))
            + YM**2 / n * (((1 - p) ** -x - 1) + Dn * ((1 - p) ** (-2 * x - 1) - 1))
            + 2 * YM**2 / n * (Dn + 1)
        )
        assert var <= sharp <= paper


def clusters_and_dependence(nbrs, labels):
    S = [clus_set(nbrs, labels, i) for i in range(len(nbrs))]
    dep = [[j for j in range(len(nbrs)) if j != i and S[i] & S[j]] for i in range(len(nbrs))]
    return S, dep


@pytest.mark.parametrize("kind", ["abs1", "abs2", "frac0.5", "full"])
@pytest.mark.parametrize("p", [F(1, 3), F(1, 2)])
def test_threshold_exposure_variance_bounds(kind, p):
    """var_htExp_cluster_le and var_htExp_le_of_bounded_degree for absolute-k, fractional-q and full exposure
    (the other Python bound tests only use full exposure), with the probability facts they
    rest on: pow_le_expProb_threshExp_*, jointProb_threshExp_*_le."""
    n = len(SMALL)
    deg = [len(s) for s in SMALL]
    if kind.startswith("abs"):
        t = [min(int(kind[3:]), d) for d in deg]
    elif kind.startswith("frac"):
        t = [float(kind[4:]) * d for d in deg]
    else:
        t = deg
    s1 = lambda i, z: thresh_exp(SMALL, t, True, i, z)  # noqa: E731
    s0 = lambda i, z: thresh_exp(SMALL, t, False, i, z)  # noqa: E731
    rng = random.Random(11)
    YM = 3
    y1 = [F(rng.randint(0, YM)) for _ in range(n)]
    y0 = [F(rng.randint(0, YM)) for _ in range(n)]
    junk = [F(rng.randint(-50, 50)) for _ in range(n)]
    mean, var, pi1, pi0 = ht_moments(SMALL, SMALL_LABELS, s1, s0, y1, y0, p, junk)
    assert mean == sum(a - b for a, b in zip(y1, y0, strict=True)) / n
    S, dep = clusters_and_dependence(SMALL, SMALL_LABELS)
    m = max(len(x) for x in S)
    Dn = max(len(x) for x in dep)
    J11 = joint_probs(SMALL, SMALL_LABELS, s1, s1, p)
    J00 = joint_probs(SMALL, SMALL_LABELS, s0, s0, p)
    for i in range(n):
        assert pi1[i] >= p ** len(S[i]) and pi0[i] >= (1 - p) ** len(S[i])
        for j in range(n):
            assert J11[i][j] <= p and J00[i][j] <= 1 - p
    off = (p**-m - 1) + ((1 - p) ** -m - 1) + 2
    assert var <= F(YM**2, n) * (off + Dn * off)  # var_htExp_cluster_le
    Delta, cmax = max(deg), max_cluster_size(SMALL_LABELS)
    k33 = (
        YM**2
        * ((Delta + 1) ** 2 * cmax + 1)
        * ((p ** -(Delta + 1) - 1) + ((1 - p) ** -(Delta + 1) - 1) + 2)
    )
    assert var <= k33 / n  # var_htExp_le_of_bounded_degree
    assert Dn <= (Delta + 1) ** 2 * cmax  # card_depSet_le_bounded


@pytest.mark.parametrize("labels_name", ["vertex", "blocks"])
@pytest.mark.parametrize("p", [F(1, 3), F(1, 2)])
def test_full_exposure_lower_bound_any_clustering_and_degrees(labels_name, p):
    """var_htExp_fullExp_ge (any clustering) and var_fullExp_vertex_ge (vertex randomization,
    arbitrary degrees): Var >= (Ym^2/n^2) sum_i (p^-|S_i| + (1-p)^-|S_i|), on the irregular
    SMALL graph, exactly."""
    n = len(SMALL)
    labels = list(range(n)) if labels_name == "vertex" else SMALL_LABELS
    s1 = lambda i, z: full_exp(SMALL, True, i, z)  # noqa: E731
    s0 = lambda i, z: full_exp(SMALL, False, i, z)  # noqa: E731
    rng = random.Random(5)
    Ym = 2
    y1 = [F(Ym + rng.randint(0, 3)) for _ in range(n)]
    y0 = [F(Ym + rng.randint(0, 3)) for _ in range(n)]
    _, var, _, _ = ht_moments(SMALL, labels, s1, s0, y1, y0, p)
    S = [clus_set(SMALL, labels, i) for i in range(n)]
    if labels_name == "vertex":
        assert [len(x) for x in S] == [len(SMALL[i]) + 1 for i in range(n)]
        assert len({len(x) for x in S}) > 1  # genuinely irregular
    lower = sum(p ** -len(x) + (1 - p) ** -len(x) for x in S) * F(Ym**2, n**2)
    assert var >= lower


def test_prop_4_2_and_4_4_without_regularity():
    """Irregular restricted-growth graph (5 x 6 grid, degrees 2..4): the combinatorial facts
    behind card_clusSet_le_pow_six, card_clusSet_mul_le, deg_add_one_le_of_mem_ball_three and
    card_depSet_le_deg, for several greedy 3-nets."""
    a, b = 5, 6
    nbrs = [
        [
            (x + dx) * b + (y + dy)
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1))
            if 0 <= x + dx < a and 0 <= y + dy < b
        ]
        for x in range(a)
        for y in range(b)
    ]
    n = len(nbrs)
    deg = [len(s) for s in nbrs]
    assert min(deg) < max(deg)
    kap = growth_constant(nbrs, rmax=n)
    dmin = min(deg)
    for seed in range(4):
        order = list(range(n))
        random.Random(seed).shuffle(order)
        _, assign = three_net(nbrs, order)
        for w in range(n):
            B = balls(nbrs, w, 6)
            Sw = clus_set(nbrs, assign, w)
            assert len(Sw) * (dmin + 1) <= kap**3 * (deg[w] + 1) + 1e-9
            assert len(Sw) <= kap**6 + 1e-9
            assert sum(len(nbrs[c]) + 1 for c in Sw) <= len(B[4])
            for c in B[3]:
                assert deg[w] + 1 <= kap**3 * (deg[c] + 1) + 1e-9
            dep = [j for j in range(n) if Sw & clus_set(nbrs, assign, j)]
            assert set(dep) <= B[6]
            assert len(dep) <= kap**5 * (deg[w] + 1) + 1e-9


# ---------------------------------------------------------------------------------------------
# section 4.1: cycle examples


def test_cycle_variance_is_twice_the_published_constant():
    """Singleton clusters on the n-cycle, p = 1/2, Y1 = 1, Y0 = 0: n Var = 15 exactly for
    n >= 5 (the paper says 15/2 + O(1/n)); blocks of c >= 2: n Var = c + 4 + 8/c for c | n,
    n/c >= 3 (the paper's bracket sums to this, then it reports half; checked at n/c = 4 here)."""
    half = F(1, 2)

    def nvar(n, c):
        nbrs = cycle_power(n, 1)
        labels = [i // c for i in range(n)]
        S = [clus_set(nbrs, labels, i) for i in range(n)]
        return sum(2 ** len(S[i] & S[j]) - 1 for i in range(n) for j in range(n)) * F(1, n)

    for n in (5, 6, 7, 11):
        assert nvar(n, 1) == 15
    for c in range(2, 9):
        assert nvar(4 * c, c) == c + 4 + F(8, c)
        assert c + 4 + F(8, c) == 2 * (F(c, 2) + 2 + F(4, c))
    # exact enumeration agrees with the closed form on a small case
    nbrs = cycle_power(6, 1)
    s1 = lambda i, z: full_exp(nbrs, True, i, z)  # noqa: E731
    s0 = lambda i, z: full_exp(nbrs, False, i, z)  # noqa: E731
    _, var, _, _ = ht_moments(nbrs, list(range(6)), s1, s0, [F(1)] * 6, [F(0)] * 6, half)
    assert var * 6 == 15


@pytest.mark.parametrize("k", [1, 2, 3, 4])
@pytest.mark.parametrize("p", [0.3, 0.5, 0.75])
def test_cycle_power_bound(k, p):
    """Y_M^2 (p^-2 - 1)(3d + 2)/n for blocks of d + 1 on the k-th power of the cycle."""
    d = 2 * k
    n = (d + 1) * 6
    nbrs = cycle_power(n, k)
    labels = [i // (d + 1) for i in range(n)]
    var = var_full_closed_form(nbrs, labels, p, [1.0] * n, [0.0] * n)
    assert var <= (p**-2 - 1) * (3 * d + 2) / n


# ---------------------------------------------------------------------------------------------
# section 4.1, exact (UganderAsymptotic.lean)


def sum_pow_inter(nbrs, labels, q, y1=None):
    """sum_ij y1_i y1_j (q^{|S_i & S_j|} - 1): n^2 Var under full exposure with Y0 = 0
    (var_htExp_fullExp_ctrl_zero), with q = 1/p."""
    n = len(nbrs)
    y1 = y1 or [1] * n
    S = [clus_set(nbrs, labels, i) for i in range(n)]
    return sum(y1[i] * y1[j] * (q ** len(S[i] & S[j]) - 1) for i in range(n) for j in range(n))


def exact_var(nbrs, labels, p, y1):
    n = len(nbrs)
    s1 = lambda i, z: full_exp(nbrs, True, i, z)  # noqa: E731
    s0 = lambda i, z: full_exp(nbrs, False, i, z)  # noqa: E731
    _, var, _, _ = ht_moments(nbrs, labels, s1, s0, y1, [F(0)] * n, p)
    return var


def test_var_htExp_fullExp_ctrl_zero():
    """var_htExp_fullExp_ctrl_zero: Var = (1/n^2) sum_ij Y1_i Y1_j (p^-|S_i & S_j| - 1) when
    Y0 = 0, for heterogeneous Y1, an irregular graph and a nontrivial clustering."""
    y1 = [F(v) for v in (3, 1, 4, 1, 5, 9, 2, 6)]
    for p in (F(1, 3), F(1, 2)):
        var = exact_var(SMALL, SMALL_LABELS, p, y1)
        assert var == sum_pow_inter(SMALL, SMALL_LABELS, 1 / p, y1) / 64


@pytest.mark.parametrize("p", [F(1, 3), F(1, 2), F(3, 4)])
def test_var_cycle_singleton(p):
    """var_cycle_singleton: singleton clusters on the n-cycle, n >= 5:
    n Var = Ybar^2 [(p^-3 - 1) + 2(p^-2 - 1) + 2(p^-1 - 1)]; 15 Ybar^2 at p = 1/2
    (ugander_cycle_singleton). The condition n >= 5 is needed: n = 3, 4 differ."""
    q = 1 / p
    const = (q**3 - 1) + 2 * (q**2 - 1) + 2 * (q - 1)
    if p == F(1, 2):
        assert const == 15 and const != F(15, 2)
    for n in range(5, 13):
        nbrs = cycle_power(n, 1)
        assert sum_pow_inter(nbrs, list(range(n)), q) == n * const
    for n in (5, 6, 7):
        nbrs = cycle_power(n, 1)
        assert n * exact_var(nbrs, list(range(n)), p, [F(1)] * n) == const
    for n in (3, 4):
        assert sum_pow_inter(cycle_power(n, 1), list(range(n)), q) != n * const


@pytest.mark.parametrize("p", [F(1, 3), F(1, 2)])
def test_var_cyclePow_blocks(p):
    """var_cyclePow_blocks: k-th power of the cycle, blocks of c >= 2k, n = mc, m >= 3:
    c n Var = Ybar^2 [x (c + 2k)^2 + x^2 (2k)^2] with x = 1/p - 1. Fails at m = 2."""
    x = 1 / p - 1
    for k in (1, 2, 3):
        for c in range(2 * k, 2 * k + 4):
            closed = x * (c + 2 * k) ** 2 + x**2 * (2 * k) ** 2
            for m in (2, 3, 4, 5):
                n = m * c
                nbrs = cycle_power(n, k)
                labels = [i // c for i in range(n)]
                got = sum_pow_inter(nbrs, labels, 1 / p)
                assert (got == m * closed) == (m >= 3)
    # exact enumeration over all 2^m cluster assignments on small cases
    for k, c, m in [(1, 2, 3), (1, 3, 3), (1, 4, 4), (2, 4, 3), (2, 5, 3)]:
        n = m * c
        nbrs = cycle_power(n, k)
        labels = [i // c for i in range(n)]
        var = exact_var(nbrs, labels, p, [F(1)] * n)
        assert c * n * var == x * (c + 2 * k) ** 2 + x**2 * (2 * k) ** 2


def test_ugander_cycle_blocks_and_published():
    """ugander_cycle_blocks: n Var = (c + 4 + 8/c) Ybar^2 for c >= 2, n/c >= 3, twice the
    published c/2 + 2 + 4/c (ugander_cycle_blocks_published_false); n Var is constant in n, so
    the published (.)/n + O(1/n^2) fails (not_isBigO_cycleBlockVar_published)."""
    half = F(1, 2)
    for c in range(2, 8):
        vals = set()
        for m in range(3, 7):
            n = m * c
            nbrs = cycle_power(n, 1)
            vals.add(sum_pow_inter(nbrs, [i // c for i in range(n)], 1 / half) / n)
        assert vals == {c + 4 + F(8, c)}
        assert c + 4 + F(8, c) == 2 * (F(c, 2) + 2 + F(4, c))


def test_ugander_cycle_bracket():
    """ugander_cycle_bracket: the paper's bracket / n equals c + 4 + 8/c for c >= 3."""
    for c in range(3, 30):
        c_ = F(c)
        br = (
            (1 + 4 / c_)
            + 2 / c_ * (c + 2)
            + 2 / c_ * sum(c - k + 2 for k in range(2, c - 1))
            + 6 / c_
            + 4 / c_
            + 2 / c_
        )
        assert br == c + 4 + 8 / c_


def test_cycleConst_three_lt():
    """cycleConst_three_lt: the true constant (15 for c = 1, c + 4 + 8/c for c >= 2) is
    uniquely minimized at c = 3."""

    def const(c):
        return F(15) if c == 1 else c + 4 + F(8, c)

    assert all(const(3) < const(c) for c in range(1, 60) if c != 3)


@pytest.mark.parametrize("k", [1, 2, 3])
@pytest.mark.parametrize("p", [F(1, 4), F(1, 2), F(3, 4)])
def test_ugander_cycle_power_exact_and_bound(k, p):
    """ugander_cycle_power_exact and ugander_cycle_power_bound: blocks of d + 1 = 2k + 1 on the
    k-th power of the cycle. Exact (d + 1) n Var = x(2d + 1)^2 + x^2 d^2 for uniform outcomes; for
    Y1 in [0, Y_M], Y0 = 0, Var <= Y_M^2 (p^-2 - 1)(3d + 2)/n."""
    d, c = 2 * k, 2 * k + 1
    x = 1 / p - 1
    rng = random.Random(k)
    for m in (3, 4):
        n = m * c
        nbrs = cycle_power(n, k)
        labels = [i // c for i in range(n)]
        assert sum_pow_inter(nbrs, labels, 1 / p) == m * (x * (2 * d + 1) ** 2 + x**2 * d**2)
        y1 = [F(rng.randint(0, 10), 10) for _ in range(n)]
        var = sum_pow_inter(nbrs, labels, 1 / p, y1) / n**2
        assert var <= (p**-2 - 1) * (3 * d + 2) / n
    if k == 1:
        n = 3 * c
        nbrs = cycle_power(n, k)
        labels = [i // c for i in range(n)]
        y1 = [F(rng.randint(0, 10), 10) for _ in range(n)]
        assert exact_var(nbrs, labels, p, y1) == sum_pow_inter(nbrs, labels, 1 / p, y1) / n**2


# ---------------------------------------------------------------------------------------------
# additions of the 2026-12-24 review


def component(nbrs, i):
    seen, stack = {i}, [i]
    while stack:
        for u in nbrs[stack.pop()]:
            if u not in seen:
                seen.add(u)
                stack.append(u)
    return seen


def test_component_exposure_and_one_core():
    """coreExp_deg_iff_componentExp, threshExp_of_componentExp, coreExp_one_iff_threshExp_one, on
    every assignment of a disconnected graph; fullExp_not_componentExp_path on the path 0-1-2."""
    nbrs = graph_from_edges(7, [(0, 1), (1, 2), (3, 4), (4, 5), (3, 5)])  # unit 6 is isolated
    deg = [len(s) for s in nbrs]
    for z in itertools.product([False, True], repeat=7):
        for i in range(7):
            comp = all(z[j] for j in component(nbrs, i))
            assert comp == core_exp_peel(nbrs, deg, True, i, z)
            assert (not comp) or full_exp(nbrs, True, i, z)
            one = [1] * 7
            assert core_exp_peel(nbrs, one, True, i, z) == thresh_exp(nbrs, one, True, i, z)
    path = graph_from_edges(3, [(0, 1), (1, 2)])
    z = (True, True, False)
    assert full_exp(path, True, 0, z)
    assert not all(z[j] for j in component(path, 0))
    assert not core_exp_peel(path, [1, 2, 1], True, 0, z)


def test_max_and_min_degree_cores():
    """not_coreExp_max_of_deg_lt and coreExp_min_of_all: thresholds max(d, k) never expose a unit
    of degree below k; min(d, k) exposes everyone when everyone is treated."""
    n = len(SMALL)
    deg = [len(s) for s in SMALL]
    for k in range(1, 6):
        for i in range(n):
            if deg[i] < k:
                t = [max(d, k) for d in deg]
                for z in itertools.product([False, True], repeat=n):
                    assert not core_exp_peel(SMALL, t, True, i, z)
            assert core_exp_peel(SMALL, [min(d, k) for d in deg], True, i, [True] * n)


def test_fractional_core_with_induced_degrees_is_just_treatment():
    """Definition 2.1 applied literally to G[V'], with degrees taken in G[V']: the fractional core
    is all of V' for q <= 1, so "core exposed" means "treated" and Proposition 3.2 would fail."""
    q = F(1, 2)
    n = len(SMALL)
    violations = 0
    for z in itertools.product([False, True], repeat=n):
        induced = [[u for u in SMALL[v] if z[u] and z[v]] for v in range(n)]
        t = [q * len(s) for s in induced]
        for i in range(n):
            literal = core_exp_peel(induced, t, True, i, z)
            assert literal == z[i]
            violations += literal and not thresh_exp(SMALL, [q * len(s) for s in SMALL], True, i, z)
    assert violations > 0


@pytest.mark.parametrize("p", [F(1, 3), F(1, 2)])
@pytest.mark.parametrize("q", [F(1, 2), F(1)])
def test_signed_outcomes_prop_3_3(p, q):
    """var_htUnit_threshExp_le, var_htExp_cluster_abs_le and var_htExp_le_of_bounded_degree for
    outcomes of either sign with |Y| <= Y_M."""
    n = len(SMALL)
    t = [q * len(s) for s in SMALL]
    s1 = lambda i, z: thresh_exp(SMALL, t, True, i, z)  # noqa: E731
    s0 = lambda i, z: thresh_exp(SMALL, t, False, i, z)  # noqa: E731
    S, dep = clusters_and_dependence(SMALL, SMALL_LABELS)
    m, Dn = max(len(x) for x in S), max(len(x) for x in dep)
    inner = (p**-m - 1) + ((1 - p) ** -m - 1) + 2
    Delta, cmax, YM = max(len(s) for s in SMALL), max_cluster_size(SMALL_LABELS), 2
    M = Delta + 1
    k33 = YM**2 * (M**2 * cmax + 1) * ((p**-M - 1) + ((1 - p) ** -M - 1) + 2)
    rng = random.Random(17)
    draws = [([F(YM)] * n, [F(-YM)] * n), ([F(-YM)] * n, [F(-YM)] * n)]
    draws += [
        tuple([F(rng.choice([-YM, -1, 0, 1, YM])) for _ in range(n)] for _ in range(2))
        for _ in range(3)
    ]
    for y1, y0 in draws:
        _, var, pi1, pi0 = ht_moments(SMALL, SMALL_LABELS, s1, s0, y1, y0, p)
        for i in range(n):
            unit = y1[i] ** 2 * (1 / pi1[i] - 1) + y0[i] ** 2 * (1 / pi0[i] - 1)
            assert unit + 2 * y1[i] * y0[i] <= YM**2 * inner
        assert var <= F(YM**2, n) * (Dn + 1) * inner
        assert var <= k33 / n


def test_cycle_c3_beats_every_other_block_size():
    """var_cycle_three_lt: at a common n, blocks of 3 have strictly smaller variance than blocks of
    any other c | n with n/c >= 3, singletons included."""
    for n in (9, 12, 18, 24, 30, 36):
        nbrs = cycle_power(n, 1)
        nvar = {
            c: F(sum_pow_inter(nbrs, [i // c for i in range(n)], 2), n)
            for c in range(1, n // 3 + 1)
            if n % c == 0
        }
        assert nvar[3] == F(29, 3)
        assert all(nvar[3] < v for c, v in nvar.items() if c != 3)


@pytest.mark.parametrize("p", [F(1, 4), F(1, 2), F(3, 4)])
def test_cycle_power_bound_signed_and_few_blocks(p):
    """ugander_cycle_power_bound for |Y1| <= Y_M, Y0 = 0, and any number of blocks m >= 1."""
    rng = random.Random(23)
    for k in (1, 2, 3):
        d, c = 2 * k, 2 * k + 1
        for m in (1, 2, 3, 4):
            n = m * c
            nbrs = cycle_power(n, k)
            labels = [i // c for i in range(n)]
            for y1 in ([1] * n, [-1] * n, [F(rng.randint(-10, 10), 10) for _ in range(n)]):
                var = sum_pow_inter(nbrs, labels, 1 / p, y1) / n**2
                assert var <= (p**-2 - 1) * (3 * d + 2) / n


def test_cycle_power_bound_needs_two_sided_bound_and_zero_control():
    """As printed (only Y1 <= Y_M): Y1 = -1 and Y_M = 0 make the bound zero, and the variance is
    29/54. With Y1 = Y0 = 1, n Var = 100/3 exceeds the bound's 24, so Y0 = 0 is needed too."""
    n, half = 18, F(1, 2)
    nbrs = cycle_power(n, 1)
    labels = [i // 3 for i in range(n)]
    assert F(sum_pow_inter(nbrs, labels, 2, [-1] * n), n**2) == F(29, 54)
    s1 = lambda i, z: full_exp(nbrs, True, i, z)  # noqa: E731
    s0 = lambda i, z: full_exp(nbrs, False, i, z)  # noqa: E731
    _, var, _, _ = ht_moments(nbrs, labels, s1, s0, [F(1)] * n, [F(1)] * n, half)
    assert n * var == F(100, 3)
    assert (half**-2 - 1) * (3 * 2 + 2) == 24


def test_remark_after_prop_4_3_needs_one_over_n_squared():
    """var_edgeless and vertexRemark_published_false: with no edges, p = 1/2 and Y1 = Y0 = 1, the
    variance is 4/n, while the printed (1/n) sum_i (p^-(d_i+1) + (1-p)^-(d_i+1) - 2) is 2. The
    bound with 1/n^2 (var_fullExp_vertex_ge) holds with equality here."""
    half = F(1, 2)
    for n in (1, 2, 4, 7, 9):
        nbrs = [[] for _ in range(n)]
        s1 = lambda i, z: full_exp(nbrs, True, i, z)  # noqa: B023, E731
        s0 = lambda i, z: full_exp(nbrs, False, i, z)  # noqa: B023, E731
        _, var, _, _ = ht_moments(nbrs, list(range(n)), s1, s0, [F(1)] * n, [F(1)] * n, half)
        assert var == F(4, n)
        assert F(1, n) * sum(half**-1 + half**-1 - 2 for _ in range(n)) == 2
        assert F(1, n**2) * sum(half**-1 + half**-1 for _ in range(n)) == var
