"""Exact-enumeration checks that mirror ``BiasReduction.lean``, ``BalancedBias.lean``,
``ExposureEstimand.lean`` and ``ExposureBias.lean`` (``ExperimentLib/Papers/EcklesKarrerUgander``)
and ``ExperimentLib/Results/DiffInMeans.lean``: when cluster randomization reduces bias
under the linear outcome model ``Y_i(z) = a_i + sum_j B_ij z_j`` (Eckles, Karrer &
Ugander 2017; Holtz et al. 2025), for HT and for the difference in means.

Every assignment is enumerated with its probability, so expectations are exact.
"""

import itertools
import random
from fractions import Fraction as F

import numpy as np
import pytest


def horvitz_thompson(y, d, p):
    """``(1/n) sum_i (D_i/p - (1-D_i)/(1-p)) Y_i`` (copied from ``clustersel.estimators``)."""
    y, d = np.asarray(y, dtype=np.float64), np.asarray(d, dtype=np.float64)
    return float(np.mean((d / p - (1.0 - d) / (1.0 - p)) * y))


def difference_in_means(y, d):
    """Treated mean minus control mean; ``nan`` if an arm is empty (same source)."""
    y, d = np.asarray(y, dtype=np.float64), np.asarray(d, dtype=bool)
    if d.all() or not d.any():
        return float("nan")
    return float(y[d].mean() - y[~d].mean())


def bernoulli_designs(labels, p):
    k = labels.max() + 1
    for z in itertools.product([0, 1], repeat=k):
        z = np.array(z)
        yield z[labels].astype(float), float(np.prod(np.where(z == 1, p, 1 - p)))


def balanced_designs(labels, n1):
    k = labels.max() + 1
    subsets = list(itertools.combinations(range(k), n1))
    for s in subsets:
        z = np.isin(np.arange(k), s).astype(float)
        yield z[labels], 1 / len(subsets)


def expected(estimator, a, B, designs):
    return sum(prob * estimator(a + B @ d, d) for d, prob in designs)


def cut_mass(B, labels):
    return float((B * (labels[:, None] != labels[None, :])).sum())


def random_B(rng, n, sign):
    B = rng.uniform(0, 1, (n, n)) * rng.integers(0, 2, (n, n))
    off = ~np.eye(n, dtype=bool)
    B[off] *= sign
    np.fill_diagonal(B, rng.normal(size=n))  # direct effects of any sign
    return B


def ht(p):
    return lambda y, d: horvitz_thompson(y, d, p)


@pytest.mark.parametrize("p", [0.2, 0.5, 0.7])
def test_bernoulli_bias_is_minus_cut_mass(p):
    """Mirrors `E_tauHat_linB` and `bias_linB`: bias = -cutMass(B, C) / N."""
    rng = np.random.default_rng(0)
    n = 6
    a, B = rng.normal(size=n), rng.normal(size=(n, n))
    labels = np.array([0, 0, 1, 1, 1, 2])
    got = expected(ht(p), a, B, bernoulli_designs(labels, p)) - B.sum() / n
    assert got == pytest.approx(-cut_mass(B, labels) / n, abs=1e-12)


@pytest.mark.parametrize("sign", [1, -1])
def test_one_signed_spillovers_coarsening_never_increases_bias(sign):
    """Mirrors `abs_bias_antitone_coarsen` and `abs_bias_le_indep` (EKU Theorem 2.1,
    Holtz et al. Proposition 1): with one-signed off-diagonal B and any diagonal,
    independent -> fine -> coarse clusterings have non-increasing |bias|."""
    rng = np.random.default_rng(1)
    n, p = 6, 0.3
    nested = [np.arange(n), np.array([0, 0, 1, 2, 2, 3]), np.array([0, 0, 1, 1, 1, 1])]
    for _ in range(50):
        a, B = rng.normal(size=n), random_B(rng, n, sign)
        biases = [
            abs(expected(ht(p), a, B, bernoulli_designs(lab, p)) - B.sum() / n) for lab in nested
        ]
        assert biases[0] >= biases[1] - 1e-12
        assert biases[1] >= biases[2] - 1e-12


def test_mixed_sign_counterexample():
    """Mirrors `mixed_sign_counterexample`: the sign condition can't be dropped."""
    B = np.array([[1, 1, -1], [0, 1, 0], [0, 0, 1.0]])
    a = np.zeros(3)
    gcr = expected(ht(0.5), a, B, bernoulli_designs(np.array([0, 0, 1]), 0.5))
    ind = expected(ht(0.5), a, B, bernoulli_designs(np.arange(3), 0.5))
    assert abs(gcr - B.sum() / 3) == pytest.approx(1 / 3)
    assert ind - B.sum() / 3 == pytest.approx(0, abs=1e-12)


def expected_dim(a, B, designs):
    """E[difference in means | both arms nonempty]."""
    pairs = [(d, prob) for d, prob in designs if 0 < d.sum() < len(d)]
    total = sum(prob for _, prob in pairs)
    return sum(prob * difference_in_means(a + B @ d, d) for d, prob in pairs) / total


def expected_dim_total(a, B, designs):
    """E[difference in means], counting 0 when an arm is empty (Lean `dim`)."""
    return sum(
        prob * difference_in_means(a + B @ d, d) for d, prob in designs if 0 < d.sum() < len(d)
    )


def test_holtz_prop1_false_for_difference_in_means():
    """Mirrors `holtz_prop1_dim_counterexample`. Holtz et al. state Proposition 1 for
    the difference in means, but their proof (Online Appendix C) computes E[HT]. For
    the difference in means it fails: one nonnegative spillover B[2, 1] = 1, zero
    diagonal and baselines, clusters {0,1},{2}, p = 1/2. Cluster |bias| = 5/6 > 1/2 =
    independent |bias|."""
    B = np.zeros((3, 3))
    B[2, 1] = 1.0
    a, gate = np.zeros(3), B.sum() / 3
    gcr = expected_dim(a, B, bernoulli_designs(np.array([0, 0, 1]), 0.5)) - gate
    ind = expected_dim(a, B, bernoulli_designs(np.arange(3), 0.5)) - gate
    assert gcr == pytest.approx(-5 / 6)
    assert ind == pytest.approx(-1 / 2)
    # The HT version, which the appendix proof actually treats, holds (both -1/3).
    for lab in (np.array([0, 0, 1]), np.arange(3)):
        assert expected(ht(0.5), a, B, bernoulli_designs(lab, 0.5)) - gate == (
            pytest.approx(-1 / 3)
        )


def test_holtz_prop1_dim_counterexample_total():
    """Mirrors `holtz_prop1_dim_counterexample_total` and the lemmas behind it: with
    DIM = 0 on an empty arm the instance still fails (-7/12 vs -11/24), and
    Pr(both arms nonempty) is 1/2 (clustered) and 3/4 (independent), so
    E[DIM | both arms] = E[dim] / Pr (`condE_dim`)."""
    B = np.zeros((3, 3))
    B[2, 1] = 1.0
    a, gate = np.zeros(3), B.sum() / 3
    gcr_lab, ind_lab = np.array([0, 0, 1]), np.arange(3)
    gcr = expected_dim_total(a, B, bernoulli_designs(gcr_lab, 0.5))
    ind = expected_dim_total(a, B, bernoulli_designs(ind_lab, 0.5))
    assert gcr - gate == pytest.approx(-7 / 12)
    assert ind - gate == pytest.approx(-11 / 24)

    def pr_both(lab):
        return sum(prob for d, prob in bernoulli_designs(lab, 0.5) if 0 < d.sum() < len(d))

    assert pr_both(gcr_lab) == pytest.approx(1 / 2)
    assert pr_both(ind_lab) == pytest.approx(3 / 4)
    assert gcr / pr_both(gcr_lab) == pytest.approx(
        expected_dim(a, B, bernoulli_designs(gcr_lab, 0.5))
    )


@pytest.mark.parametrize("diag", [0.0, 0.1, 1.0, -1.0])
@pytest.mark.parametrize("spillover", [1.0, -1.0])
def test_holtz_prop1_dim_counterexample_any_diagonal_and_sign(diag, spillover):
    """The instance of `holtz_prop1_dim_counterexample` does not depend on the
    diagonal (DIM and GATE both move by the direct effect) or on the sign of the
    spillover: the marketplace case B[2, 1] = -1 flips both biases to +5/6 and +1/2."""
    B = np.zeros((3, 3))
    B[2, 1] = spillover
    np.fill_diagonal(B, diag)
    a, gate = np.zeros(3), B.sum() / 3
    gcr = expected_dim(a, B, bernoulli_designs(np.array([0, 0, 1]), 0.5)) - gate
    ind = expected_dim(a, B, bernoulli_designs(np.arange(3), 0.5)) - gate
    assert gcr == pytest.approx(-spillover * 5 / 6)
    assert ind == pytest.approx(-spillover * 1 / 2)
    assert abs(gcr) > abs(ind)


@pytest.mark.parametrize("p", [0.3, 0.5])
def test_difference_in_means_location_invariance(p):
    """Mirrors `dim_add_const` and `condE_dim_add_const`: adding a constant to every
    outcome leaves the difference in means unchanged at every assignment (so its
    conditional expectation and bias too), while HT shifts pointwise."""
    rng = np.random.default_rng(5)
    a, B = rng.normal(size=5), rng.normal(size=(5, 5))
    labels = np.array([0, 0, 1, 2, 2])
    c = 3.7
    ht_moved = False
    for d, _ in bernoulli_designs(labels, p):
        if not 0 < d.sum() < len(d):
            continue
        y = a + B @ d
        assert difference_in_means(y + c, d) == pytest.approx(difference_in_means(y, d))
        ht_moved |= abs(horvitz_thompson(y + c, d, p) - horvitz_thompson(y, d, p)) > 1e-9
    assert ht_moved
    assert expected_dim(a + c, B, bernoulli_designs(labels, p)) == pytest.approx(
        expected_dim(a, B, bernoulli_designs(labels, p))
    )


def test_difference_in_means_is_hajek_contrast():
    """Mirrors `treatedMean_eq_hajek`, `controlMean_eq_hajek` and
    `dim_eq_hajekEffect`: each arm mean is the ratio of the HT total to the HT weight
    total, sum_i 1(D_i = d) Y_i / pi(d) over sum_i 1(D_i = d) / pi(d)."""
    rng = np.random.default_rng(6)
    p = 0.3
    labels = np.array([0, 0, 1, 2, 2, 3])
    a, B = rng.normal(size=6), rng.normal(size=(6, 6))
    for d, _ in bernoulli_designs(labels, p):
        if not 0 < d.sum() < len(d):
            continue
        y = a + B @ d
        treated = (d * y / p).sum() / (d / p).sum()
        control = ((1 - d) * y / (1 - p)).sum() / ((1 - d) / (1 - p)).sum()
        assert treated - control == pytest.approx(difference_in_means(y, d))


def test_holtz_appendix_c_eq14_needs_absolute_values():
    """Appendix C drops the absolute values between eqs. (13) and (14). With
    nonpositive spillovers, eq. (14) as printed fails (0 <= -2 is false) while the
    absolute-value form, and the proposition for HT, still hold."""
    B = np.array([[0.0, -1.0], [-1.0, 0.0]])
    labels = np.array([0, 0])
    lhs = cut_mass(B, labels)  # sum_ij B_ij 1[C(i) != C(j)]
    rhs = float(B[~np.eye(2, dtype=bool)].sum())  # sum_ij B_ij 1[i != j]
    assert not lhs <= rhs
    assert abs(lhs) <= abs(rhs)


def test_holtz_prop2_counterexample():
    """Mirrors `holtz_prop2_counterexample`: a convex increasing proxy P = B**2
    ranks C1 at least as well as C2 while B ranks it strictly worse."""
    B = np.zeros((4, 4))
    B[0, 1], B[2, 3], B[0, 2], B[1, 3] = 0.6, 0.6, 1.0, 0.1
    c1, c2 = np.array([0, 1, 0, 1]), np.array([0, 0, 1, 1])
    assert cut_mass(B**2, c1) <= cut_mass(B**2, c2)
    assert cut_mass(B, c2) < cut_mass(B, c1)


@pytest.mark.parametrize("n1", [1, 2, 3])
def test_balanced_fixed_clustering_formula(n1):
    """Mirrors `E_tauHat_balanced` and `bias_balanced`: for any number of treated
    clusters, bias = -(K/(K-1)) cutMass / N."""
    rng = np.random.default_rng(2)
    n, k = 8, 4
    a, B = rng.normal(size=n), rng.normal(size=(n, n))
    labels = np.array([0, 0, 1, 1, 2, 2, 3, 3])
    got = expected(ht(n1 / k), a, B, balanced_designs(labels, n1)) - B.sum() / n
    assert got == pytest.approx(-(k / (k - 1)) * cut_mass(B, labels) / n, abs=1e-12)


@pytest.mark.parametrize("n1", [1, 2, 3])
def test_balanced_ht_equals_difference_in_means_for_equal_clusters(n1):
    """Mirrors `dim_eq_tauHat_of_card`: with equal-size clusters the balanced design
    fixes both group sizes, so HT at p = n1/K is the difference in means (the
    estimator EKU's appendix uses), at every assignment and every n1."""
    rng = np.random.default_rng(3)
    a, B = rng.normal(size=8), rng.normal(size=(8, 8))
    labels = np.array([0, 0, 1, 1, 2, 2, 3, 3])
    for d, _ in balanced_designs(labels, n1):
        y = a + B @ d
        assert horvitz_thompson(y, d, n1 / 4) == pytest.approx(difference_in_means(y, d))


def test_balanced_ht_differs_from_difference_in_means_for_unequal_clusters():
    """The equal-size hypothesis of `dim_eq_tauHat_of_card` is needed: with clusters
    of sizes 1, 2, 3 the arm sizes vary with the assignment, and HT at p = n1/K
    differs from the difference in means at some assignment."""
    rng = np.random.default_rng(4)
    a, B = rng.normal(size=6), rng.normal(size=(6, 6))
    labels = np.array([0, 1, 1, 2, 2, 2])
    gaps = [
        abs(horvitz_thompson(a + B @ d, d, 1 / 3) - difference_in_means(a + B @ d, d))
        for d, _ in balanced_designs(labels, 1)
    ]
    assert max(gaps) > 1e-6


@pytest.mark.parametrize("n1", [1, 2, 3])
def test_balanced_difference_in_means_bias(n1):
    """Mirrors `bias_dim_balanced` and `abs_bias_dim_balanced_le_iff`: with
    equal-size clusters, E[DIM | both arms] - GATE = -(K/(K-1)) cutMass / N (both
    arms are always nonempty), and clustering has no larger |bias| than balanced
    independent assignment iff (K/(K-1))|cutMass(C)| <= (N/(N-1))|cutMass(id)|."""
    rng = np.random.default_rng(7)
    n, k = 8, 4
    labels = np.array([0, 0, 1, 1, 2, 2, 3, 3])
    for _ in range(20):
        a, B = rng.normal(size=n), rng.uniform(0, 1, (n, n))
        gate = B.sum() / n
        got = expected_dim(a, B, balanced_designs(labels, n1)) - gate
        assert got == pytest.approx(-(k / (k - 1)) * cut_mass(B, labels) / n)
        ind = expected_dim(a, B, balanced_designs(np.arange(n), n // 2)) - gate
        assert ind == pytest.approx(-(n / (n - 1)) * cut_mass(B, np.arange(n)) / n)
        lhs = (k / (k - 1)) * abs(cut_mass(B, labels))
        rhs = (n / (n - 1)) * abs(cut_mass(B, np.arange(n)))
        assert (abs(got) <= abs(ind) + 1e-12) == (lhs <= rhs + 1e-12)


def test_balanced_fixed_counterexample():
    """Mirrors `balanced_fixed_counterexample` and
    `balanced_dim_fixed_counterexample`: a fixed clustering can increase bias, for HT
    and for the difference in means alike."""
    B = np.zeros((4, 4))
    B[0, 2] = B[2, 0] = B[1, 3] = B[3, 1] = 1.0
    a = np.zeros(4)
    gcr = expected(ht(0.5), a, B, balanced_designs(np.array([0, 0, 1, 1]), 1))
    ind = expected(ht(0.5), a, B, balanced_designs(np.arange(4), 2))
    assert gcr - B.sum() / 4 == pytest.approx(-2)
    assert ind - B.sum() / 4 == pytest.approx(-4 / 3)
    gcr_dim = expected_dim(a, B, balanced_designs(np.array([0, 0, 1, 1]), 1))
    ind_dim = expected_dim(a, B, balanced_designs(np.arange(4), 2))
    assert gcr_dim - B.sum() / 4 == pytest.approx(-2)
    assert ind_dim - B.sum() / 4 == pytest.approx(-4 / 3)


def equal_size_clusterings(n, k):
    m = n // k
    seen = set()
    for perm in itertools.permutations(range(n)):
        lab = [0] * n
        for pos, unit in enumerate(perm):
            lab[unit] = pos // m
        seen.add(tuple(lab))
    return [np.array(c) for c in seen]


def test_random_equal_size_clustering_reduces_no_bias():
    """Mirrors `balanced_random_eq_indep`, and checks its hypothesis: a uniform
    random equal-size clustering puts two units together with probability
    (N/K - 1)/(N - 1) (EKU's appendix uses (N/K - 1)/N), and its expected estimate
    equals balanced independent assignment exactly."""
    n, k = 8, 4
    clusterings = equal_size_clusterings(n, k)
    q = np.mean([c[0] == c[1] for c in clusterings])
    assert q == pytest.approx((n / k - 1) / (n - 1))
    assert q != pytest.approx((n / k - 1) / n)

    rng = np.random.default_rng(4)
    a, B = rng.normal(size=n), rng.uniform(0, 1, (n, n))
    random_gcr = np.mean(
        [expected(ht(0.5), a, B, balanced_designs(c, k // 2)) for c in clusterings]
    )
    ind = expected(ht(0.5), a, B, balanced_designs(np.arange(n), n // 2))
    assert random_gcr == pytest.approx(ind, abs=1e-12)


# Exact (`Fraction`) checks of the Eckles, Karrer & Ugander findings of the 2026-12-24 review.
# An outcome model is a function from the assignment (a tuple of 0/1) to the list of outcomes.

HALF = F(1, 2)


def coin_flips(labels, p):
    """Bernoulli(p) cluster randomization: (assignment, probability) pairs."""
    k = max(labels) + 1
    for w in itertools.product([0, 1], repeat=k):
        yield tuple(w[c] for c in labels), p ** sum(w) * (1 - p) ** (k - sum(w))


def fixed_count(labels, n1):
    """Balanced cluster randomization: exactly n1 clusters treated."""
    subsets = list(itertools.combinations(range(max(labels) + 1), n1))
    for s in subsets:
        yield tuple(int(c in s) for c in labels), F(1, len(subsets))


def cond_mean(value, event, designs):
    kept = [(d, q) for d, q in designs if event(d)]
    return sum(q * value(d) for d, q in kept) / sum(q for _, q in kept)


def tau_exposure(f, designs, exposure):
    """tau^d_g(1, 0): `exposure(i, b, d)` says whether unit i is in effective arm b."""
    designs = list(designs)
    n = len(designs[0][0])
    return sum(
        cond_mean(lambda d, i=i: f(d)[i], lambda d, i=i: exposure(i, 1, d), designs)
        - cond_mean(lambda d, i=i: f(d)[i], lambda d, i=i: exposure(i, 0, d), designs)
        for i in range(n)
    ) / F(n)


def own(i, b, d):
    return d[i] == b


def ate(f, n):
    return sum(y1 - y0 for y1, y0 in zip(f((1,) * n), f((0,) * n), strict=True)) / F(n)


def linear(B):
    return lambda d: [sum(b * t for b, t in zip(row, d, strict=True)) for row in B]


def dim_exact(y, d):
    n1 = sum(d)
    treated = sum(a for a, t in zip(y, d, strict=True) if t)
    return F(treated) / n1 - F(sum(y) - treated) / (len(d) - n1)


def expected_dim_exact(f, designs):
    return cond_mean(lambda d: dim_exact(f(d), d), lambda d: 0 < sum(d) < len(d), designs)


def test_balanced_theorem_false_against_coin_flips():
    """Mirrors `balanced_gt_bernoulli_of_complete`: with B_ij = 1 off the diagonal, every
    equal-size clustering has balanced bias -N, and Bernoulli(p) independent assignment
    has -(N - 1), for every p."""
    for n, sizes in ((4, (1, 2)), (6, (1, 2, 3))):
        f = linear([[int(i != j) for j in range(n)] for i in range(n)])
        for m in sizes:
            k = n // m
            for c in {tuple(x) for x in equal_size_clusterings(n, k)}:
                for n1 in range(1, k):
                    assert tau_exposure(f, fixed_count(c, n1), own) - ate(f, n) == -n
        for p in (F(1, 5), HALF, F(3, 4)):
            assert tau_exposure(f, coin_flips(range(n), p), own) - ate(f, n) == -(n - 1)


@pytest.mark.parametrize(("n", "k"), [(4, 2), (6, 2), (6, 3), (8, 4), (8, 2)])
def test_co_membership_probability(n, k):
    """Mirrors `pr_same_cluster_uniform`, for every pair of units."""
    clusterings = equal_size_clusterings(n, k)
    for i, j in itertools.combinations(range(n), 2):
        q = F(sum(int(c[i] == c[j]) for c in clusterings), len(clusterings))
        assert q == (F(n, k) - 1) / (n - 1)
        assert q != (F(n, k) - 1) / n


@pytest.mark.parametrize("sign", [1, -1])
def test_some_equal_size_clustering_does_no_worse(sign):
    """Mirrors `balanced_uniform_eq_indep` and `exists_balanced_clustering_abs_bias_le`:
    the biases of the equal-size clusterings average to the balanced independent bias,
    and the smallest absolute bias is no larger."""
    rng = random.Random(0)
    n = 6
    for k in (2, 3):
        clusterings = [tuple(c) for c in equal_size_clusterings(n, k)]
        for _ in range(3):
            B = [[sign * rng.randint(0, 5) if i != j else rng.randint(-5, 5) for j in range(n)]
                 for i in range(n)]
            f = linear(B)
            biases = [tau_exposure(f, fixed_count(c, 1), own) - ate(f, n) for c in clusterings]
            ind = tau_exposure(f, fixed_count(range(n), n // 2), own) - ate(f, n)
            assert sum(biases) / len(biases) == ind
            assert min(map(abs, biases)) <= abs(ind)


def test_printed_co_membership_implies_more_bias():
    """With the printed probability the appendix's closed form gives an estimand of -7/6
    at N = 8, N_C = 4, B_ij = 1 off the diagonal, against -1 for balanced independent
    assignment: more bias, not less."""
    n, k = 8, 4
    pairs = n * (n - 1)
    assert F(-pairs * k, (k - 1) * n) / n == F(-7, 6)
    assert F(-pairs, n - 1) / n == -1


@pytest.mark.parametrize("p", [F(1, 5), HALF, F(3, 4)])
def test_section_243_false_independent(p):
    """Mirrors `dim_unbiased_counterexample_indep`: Y_1 = Z_2, Y_2 = Z_1."""
    def f(d):
        return [d[1], d[0]]

    assert tau_exposure(f, coin_flips(range(2), p), own) == 0
    assert {dim_exact(f(d), d) for d, _ in coin_flips(range(2), p) if 0 < sum(d) < 2} == {-1}
    if p == HALF:  # each arm's sample mean, given that arm is nonempty
        means = [
            cond_mean(lambda d, z=z: F(sum(y for y, t in zip(f(d), d, strict=True) if t == z),
                                       d.count(z)), lambda d, z=z: z in d, coin_flips(range(2), p))
            for z in (1, 0)
        ]
        assert means == [F(1, 3), F(2, 3)]


def test_section_243_false_clustered():
    """Mirrors `dim_unbiased_counterexample_cluster` (no interference, clusters {1}, {2,3})
    and the older instance of `holtz_prop1_dim_counterexample`, whose ITR estimand is 0."""
    def f(d):
        return [d[0], 0, 0]

    labels = (0, 1, 1)
    assert tau_exposure(f, coin_flips(labels, HALF), own) == F(1, 3)
    assert expected_dim_exact(f, coin_flips(labels, HALF)) == HALF

    def g(d):
        return [0, 0, d[1]]

    for lab, value in (((0, 0, 1), -HALF), ((0, 1, 2), F(-1, 6))):
        assert tau_exposure(g, coin_flips(lab, HALF), own) == 0
        assert expected_dim_exact(g, coin_flips(lab, HALF)) == value


def random_outcomes(rng, n):
    table = {d: [rng.randint(-4, 4) for _ in range(n)]
             for d in itertools.product([0, 1], repeat=n)}
    return table.__getitem__


def test_ht_unbiased_and_fixed_arm_sizes():
    """Mirrors `E_tauHat_eq_tauITR_bernoulli`, `E_tauHat_eq_tauITR_balanced` and
    `condE_dim_eq_tauITR_balanced`, for arbitrary outcomes."""
    rng = random.Random(1)

    def ht_exact(y, d, p):
        return sum(v * (t / p - (1 - t) / (1 - p)) for v, t in zip(y, d, strict=True)) / len(d)

    for _ in range(5):
        f = random_outcomes(rng, 6)
        for lab in ((0, 0, 1, 1, 1, 2), tuple(range(6))):
            p = F(rng.randint(1, 9), 10)
            got = sum(q * ht_exact(f(d), d, p) for d, q in coin_flips(lab, p))
            assert got == tau_exposure(f, coin_flips(lab, p), own)
        lab = (0, 0, 1, 1, 2, 2)
        for n1 in (1, 2):
            tau = tau_exposure(f, fixed_count(lab, n1), own)
            assert expected_dim_exact(f, fixed_count(lab, n1)) == tau
            got = sum(q * ht_exact(f(d), d, F(n1, 3)) for d, q in fixed_count(lab, n1))
            assert got == tau


def monotone_outcomes(rng, n, sign):
    """Random outcomes, all increasing (sign 1) or all decreasing (-1) in the assignment."""
    gens = [[(tuple(rng.randint(0, 1) for _ in range(n)), rng.randint(0, 5)) for _ in range(4)]
            for _ in range(n)]
    return lambda d: [
        sign * sum(v for s, v in g if all(a >= b for a, b in zip(d, s, strict=True)))
        for g in gens
    ]


@pytest.mark.parametrize("sign", [1, -1])
def test_restrictive_threshold_exposures(sign):
    """Mirrors `abs_bias_threshold_le_indep` (Theorem 2.2) and `abs_bias_threshold_le`
    (Corollary A.2). J_i may contain unit i's own cluster."""
    rng = random.Random(2)
    n = 5
    for labels in ((0, 1, 2, 3, 4), (0, 0, 1, 2, 3)):
        k = max(labels) + 1
        first = [labels.index(c) for c in range(k)]
        for _ in range(12):
            p = F(rng.randint(1, 9), 10)
            f = monotone_outcomes(rng, n, sign)
            J = [rng.sample(range(k), rng.randint(0, k)) for _ in range(n)]
            low = [rng.randint(0, len(j)) for j in J]
            high = [rng.randint(a, len(j)) for a, j in zip(low, J, strict=True)]

            def bias(thr, J=J, f=f, p=p, labels=labels):
                def exposure(i, b, d):
                    return d[i] == b and sum(d[first[c]] == b for c in J[i]) >= thr[i]

                return abs(tau_exposure(f, coin_flips(labels, p), exposure) - ate(f, n))

            assert bias(high) <= bias(low)


def test_theorem_22_needs_one_common_direction():
    """If units may move in different directions, the more restrictive exposure can do
    worse: Y_1 = Z_1 Z_3 and Y_2 = -(2/3) Z_2 Z_4 Z_5. ITR has bias 0; asking for both
    of {4, 5} to match for unit 2 only gives -1/10."""
    def f(d):
        return [d[0] * d[2], F(-2, 3) * d[1] * d[3] * d[4], 0, 0, 0]

    def restrictive(i, b, d):
        return d[i] == b and (i != 1 or d[3] == d[4] == b)

    designs = list(coin_flips(range(5), HALF))
    assert tau_exposure(f, designs, own) - ate(f, 5) == 0
    assert tau_exposure(f, designs, restrictive) - ate(f, 5) == F(-1, 10)


def test_neighborhood_exposure_under_clustering():
    """Mirrors `nbr_restrictive_counterexample`, `ex_nbr_two` and `nbr_not_threshold`: the
    paper's Appendix A.3 example (other clusters hold 10, 1 and 1 neighbors of unit i)."""
    draws = list(itertools.product([0, 1], repeat=3))

    def exposed(w, need):
        return 10 * w[0] + w[1] + w[2] >= need

    for need, value in ((3, HALF), (2, F(3, 5))):
        kept = [w for w in draws if exposed(w, need)]
        assert F(sum(w[2] for w in kept), len(kept)) == value
    event = [exposed(w, 2) for w in draws]
    for size in range(4):
        for J in itertools.combinations(range(3), size):
            for need in range(5):
                assert [sum(w[c] for c in J) >= need for w in draws] != event


@pytest.mark.parametrize("sign", [1, -1])
def test_neighborhood_exposure_beats_itr_under_clustering(sign):
    """Mirrors `abs_bias_nbr_le_itr`: neighbors counted as units, clusters randomized."""
    rng = random.Random(3)
    labels, n = (0, 0, 1, 1, 1, 2, 3), 7
    for _ in range(10):
        p = F(rng.randint(1, 9), 10)
        f = monotone_outcomes(rng, n, sign)
        N = [rng.sample([j for j in range(n) if j != i], rng.randint(0, n - 1)) for i in range(n)]
        need = [rng.randint(0, len(x)) for x in N]

        def exposure(i, b, d, N=N, need=need):
            return d[i] == b and sum(d[j] == b for j in N[i]) >= need[i]

        designs = list(coin_flips(labels, p))
        fntr = tau_exposure(f, designs, exposure) - ate(f, n)
        assert abs(fntr) <= abs(tau_exposure(f, designs, own) - ate(f, n))


def test_linear_in_means_closed_form():
    """The displayed special case after Theorem 2.1: with no noise, iterating
    Y_t = alpha + beta z + gamma D^-1 A Y_{t-1} gives a_i + sum_j B_ij z_j with the
    printed a_i and B_ij (path graph, no isolated vertex, gamma != 1)."""
    A = [[0, 1, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 0]]
    alpha, beta, gamma, y0 = F(1, 3), F(2), F(3, 5), [F(1), F(0), F(-2), F(5)]
    P = [[gamma * a / sum(row) for a in row] for row in A]

    def mul(M, v):
        return [sum(m * x for m, x in zip(row, v, strict=True)) for row in M]

    for t in range(1, 5):
        powers = [[[F(int(i == j)) for j in range(4)] for i in range(4)]]
        for _ in range(t):
            powers.append([mul(P, col) for col in zip(*powers[-1], strict=True)])
            powers[-1] = [list(r) for r in zip(*powers[-1], strict=True)]
        a = [alpha * (1 - gamma**t) / (1 - gamma) + x for x in mul(powers[t], y0)]
        B = [[beta * sum(powers[q][i][j] for q in range(t)) for j in range(4)] for i in range(4)]
        for z in itertools.product([0, 1], repeat=4):
            y = y0
            for _ in range(t):
                y = [alpha + beta * zi + v for zi, v in zip(z, mul(P, y), strict=True)]
            assert y == [ai + v for ai, v in zip(a, mul(B, z), strict=True)]
