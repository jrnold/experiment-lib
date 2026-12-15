# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "scipy", "numpy"]
# ///
"""Numerical mirror of `ExperimentLib/Papers/OBrienFleming1979/`.

O'Brien & Fleming, "A multiple testing procedure for clinical trials" (Biometrics 35(3), 1979).
Their Tables 1, 2 and 4 are Monte Carlo estimates (10,000 samples); here the same quantities are
computed exactly by recursive numerical integration (`gsd_numerics.py`). The Pearson identity
chi^2 = Z^2 and the Section 5 example use exact rational arithmetic.

Tolerances: computed values are accurate to about 1e-8. A Monte Carlo entry is judged against
the exact value with its binomial standard error; entries that the proved bound
P(N, alpha) >= chi^2_{1,1-alpha} (Lean: `obf_nominal_le`) rules out are listed explicitly.
"""

import math
import random
from fractions import Fraction as F

import numpy as np
import pytest
from scipy import stats

import gsd_numerics as g

ALPHAS = [0.5, 0.1, 0.09, 0.08, 0.07, 0.06, 0.05, 0.04, 0.03, 0.02, 0.01, 0.005, 0.001]
# Table 1, P(N, alpha) for N = 1..5 (read from the page image; the text layer misreads two).
TABLE_1 = {
    0.5: [0.462, 0.656, 0.750, 0.785, 0.819], 0.1: [2.670, 2.859, 2.907, 2.979, 3.087],
    0.09: [2.866, 3.031, 3.073, 3.147, 3.283], 0.08: [3.077, 3.197, 3.240, 3.338, 3.467],
    0.07: [3.294, 3.363, 3.437, 3.546, 3.663], 0.06: [3.576, 3.652, 3.683, 3.853, 3.889],
    0.05: [3.869, 3.928, 3.940, 4.170, 4.149], 0.04: [4.289, 4.231, 4.264, 4.477, 4.584],
    0.03: [4.800, 4.722, 4.700, 4.964, 5.045], 0.02: [5.490, 5.392, 5.462, 5.555, 5.789],
    0.01: [6.667, 6.574, 6.503, 6.864, 6.838], 0.005: [7.885, 7.818, 7.442, 7.890, 8.037],
    0.001: [10.062, 10.240, 10.202, 11.062, 10.602],
}
BELOW_CHI2 = {(0.1, 1), (0.09, 1), (0.03, 3), (0.02, 2), (0.01, 2), (0.01, 3), (0.005, 2),
              (0.005, 3), (0.001, 1), (0.001, 2), (0.001, 3), (0.001, 5)}
TABLE_2_ALPHAS = [0.1, 0.05, 0.025, 0.02, 0.01, 0.005]
TABLE_2 = {1: [0.0976, 0.0509, 0.0274, 0.0207, 0.0101, 0.005],
           2: [0.1109, 0.0531, 0.0251, 0.0198, 0.0093, 0.0048],
           3: [0.1156, 0.0533, 0.0254, 0.0209, 0.0090, 0.0042],
           4: [0.1205, 0.0603, 0.0283, 0.0211, 0.0110, 0.0050],
           5: [0.1294, 0.0622, 0.0301, 0.0248, 0.0114, 0.0053]}
# Table 4, percent of rejections at test n, alpha = 0.05 and 0.01.
TABLE_4 = {0.05: {2: [10.2, 89.8], 3: [0.0, 29.8, 70.2], 4: [0.0, 7.4, 30.0, 62.6],
                  5: [0.0, 1.8, 12.2, 35.4, 50.6]},
           0.01: {2: [0.0, 100.0], 3: [0.0, 17.0, 83.0], 4: [0.0, 3.0, 18.0, 79.0],
                  5: [0.0, 0.0, 6.0, 30.0, 64.0]}}


@pytest.fixture(scope="module")
def exact_p():
    # Every N, including N = 1, is solved by the same engine (root of the exit probability).
    return {(a, n): g.obf_constant(n, a) ** 2 for a in ALPHAS for n in range(1, 6)}


def size_at(p, n):
    b = math.sqrt(p) * g.obf_shape(n)
    return g.exit_probs(g.equal_times(n), b, -b).total


def mc_z(p_printed, n, a, samples=10_000):
    """Monte Carlo z-score of a printed P(N, alpha): (exact - printed) / SE, by the delta method.

    The empirical 1 - alpha quantile of max T_n has SE sqrt(a(1 - a)/samples) / f(P), with f the
    density of max T_n at the exact P(N, alpha) (central difference of the size).
    """
    p = g.obf_constant(n, a) ** 2
    h = 1e-4 * p
    dens = -(size_at(p + h, n) - size_at(p - h, n)) / (2 * h)
    return (p - p_printed) / (math.sqrt(a * (1 - a) / samples) / dens)


# -------------------------------------------------------------------------------------------
# Section 3


def test_pearson_is_z_squared():
    rng = random.Random(1979)
    for _ in range(300):
        m1, m2 = rng.randint(2, 40), rng.randint(2, 40)
        s1, s2 = rng.randint(0, m1), rng.randint(0, m2)
        if s1 + s2 in (0, m1 + m2):
            continue
        obs = [[s1, m1 - s1], [s2, m2 - s2]]
        n = m1 + m2
        rows, cols = [m1, m2], [s1 + s2, n - s1 - s2]
        chi2 = sum((F(obs[i][j]) - F(rows[i] * cols[j], n)) ** 2 / F(rows[i] * cols[j], n)
                   for i in range(2) for j in range(2))
        pbar = F(s1 + s2, n)
        z2 = (F(s1, m1) - F(s2, m2)) ** 2 / (pbar * (1 - pbar) * (F(1, m1) + F(1, m2)))
        assert chi2 == z2


def test_t_is_brownian_square():
    rng = np.random.default_rng(3)
    u = rng.standard_normal(5)
    t_n = np.cumsum(u) ** 2 / 5
    b = np.cumsum(np.sqrt(np.diff(np.concatenate([[0], g.equal_times(5)]))) * u)
    assert np.allclose(t_n, b**2)


def test_rule_is_obf_shape():
    rng = np.random.default_rng(4)
    for _ in range(200):
        n_max, k, p, z = rng.integers(1, 6), 0, rng.uniform(0, 10), rng.normal(0, 3)
        k = rng.integers(0, n_max)
        lhs = (k + 1) / n_max * z**2 >= p
        rhs = abs(z) >= math.sqrt(p) * math.sqrt(n_max / (k + 1))
        assert lhs == rhs


@pytest.mark.parametrize("a", ALPHAS)
def test_table_1(exact_p, a):
    q = stats.chi2.isf(a, 1)
    for n in range(1, 6):
        p = exact_p[(a, n)]
        assert p >= q - 1e-9  # obf_nominal_le
        assert (TABLE_1[a][n - 1] < q) == ((a, n) in BELOW_CHI2)
    # Engine check, not circular: the one-look root is the chi-square(1) quantile.
    assert exact_p[(a, 1)] == pytest.approx(q, abs=1e-6)
    assert size_at(q, 1) == pytest.approx(a, abs=1e-9)
    assert TABLE_1[a][0] != pytest.approx(q, abs=0.0005)  # the N = 1 column is Monte Carlo


def test_table_1_largest_errors(exact_p):
    errs = {(a, n): abs(exact_p[(a, n)] - TABLE_1[a][n - 1]) for a in ALPHAS for n in range(1, 6)}
    assert max(errs.values()) == pytest.approx(0.766, abs=0.001)
    assert max(errs, key=errs.get) == (0.001, 1)
    assert errs[(0.005, 3)] == pytest.approx(0.513, abs=0.001)


@pytest.mark.parametrize("n", range(1, 6))
def test_table_2(n):
    for j, a in enumerate(TABLE_2_ALPHAS):
        exact = size_at(stats.chi2.isf(a, 1), n)
        assert exact >= a - 1e-9
        se = math.sqrt(exact * (1 - exact) / 10_000)
        assert abs(TABLE_2[n][j] - exact) <= 4 * se + 0.00005
    if n == 5:
        sizes = [size_at(stats.chi2.isf(a, 1), 5) for a in (0.1, 0.05, 0.01)]
        assert sizes == pytest.approx([0.1267, 0.0610, 0.0115], abs=0.00005)


def test_table_2_entries_below_alpha():
    below = {(n, a) for n in TABLE_2 for j, a in enumerate(TABLE_2_ALPHAS) if TABLE_2[n][j] < a}
    assert below == {(1, 0.1), (2, 0.02), (2, 0.01), (2, 0.005), (3, 0.01), (3, 0.005)}


def test_monte_carlo_z_scores():
    # Table 1 entries below the chi-square bound: all within 2.04 Monte Carlo SE (10,000 samples).
    z1 = {(a, n): mc_z(TABLE_1[a][n - 1], n, a) for (a, n) in BELOW_CHI2}
    assert all(0 < z < 2.05 for z in z1.values()), z1
    assert max(z1, key=z1.get) == (0.005, 3)
    assert z1[(0.005, 3)] == pytest.approx(2.04, abs=0.01)
    assert z1[(0.001, 1)] == pytest.approx(1.31, abs=0.01)
    # Every Table 1 entry, not only the violations, is within 2.05 SE.
    assert all(abs(mc_z(TABLE_1[a][n - 1], n, a)) < 2.05 for a in ALPHAS for n in range(1, 6))
    # Section 5: printed P(3, 0.02) = 5.462 is 0.65 SE below the exact 5.5394.
    assert mc_z(TABLE_1[0.02][2], 3, 0.02) == pytest.approx(0.65, abs=0.01)
    # Table 2 entries below alpha: binomial z-scores, all within 1.6 SE.
    z2 = {}
    for n in TABLE_2:
        for j, a in enumerate(TABLE_2_ALPHAS):
            if TABLE_2[n][j] < a:
                exact = size_at(stats.chi2.isf(a, 1), n)
                z2[(n, a)] = (TABLE_2[n][j] - exact) / math.sqrt(exact * (1 - exact) / 10_000)
    assert all(-1.6 < z < 0 for z in z2.values()), z2
    assert z2[(1, 0.1)] == pytest.approx(-0.80, abs=0.01)


@pytest.mark.parametrize("a", [0.5, 0.1, 0.05, 0.01, 0.001])
def test_large_n_two_alpha(a):
    limit = g.sup_abs_bm_exceeds(g.norm_isf(a / 2))
    if a <= 0.1:
        assert limit == pytest.approx(2 * a, abs=2e-6)
    else:
        assert limit == pytest.approx(0.9154, abs=0.0001)
    # The discrete size increases towards the limit.
    assert size_at(stats.chi2.isf(a, 1), 5) < limit


@pytest.mark.parametrize("a", [0.05, 0.01])
def test_table_4(exact_p, a):
    n_rej = 10_000 * a
    for n, printed in TABLE_4[a].items():
        b = math.sqrt(exact_p[(a, n)]) * g.obf_shape(n)
        e = g.exit_probs(g.equal_times(n), b, -b)
        share = (e.upper + e.lower) / e.total
        for k, pct in enumerate(printed):
            se = math.sqrt(share[k] * (1 - share[k]) / n_rej)
            close = abs(pct / 100 - share[k]) <= 3 * se + 0.001
            assert close, (a, n, k, share[k])
    b = math.sqrt(exact_p[(0.05, 3)]) * g.obf_shape(3)
    e = g.exit_probs(g.equal_times(3), b, -b)
    share_1 = (e.upper[0] + e.lower[0]) / e.total
    assert share_1 == pytest.approx(0.0104, abs=0.0002)
    # Printed 0.0: no first-test rejection among about 500; Poisson chance about 0.006.
    assert math.exp(-500 * share_1) == pytest.approx(0.0056, abs=0.0005)


# -------------------------------------------------------------------------------------------
# Section 5 example


def pearson(a, b, c, d):
    n = a + b + c + d
    rows, cols, obs = [a + b, c + d], [a + c, b + d], [[a, b], [c, d]]
    return sum((F(obs[i][j]) - F(rows[i] * cols[j], n)) ** 2 / F(rows[i] * cols[j], n)
               for i in range(2) for j in range(2))


def table_7_chi2():
    stages = [((5, 2), (12, 2)), ((4, 3), (13, 1)), ((5, 2), (13, 1))]
    cum, out = [0, 0, 0, 0], []
    for (pr, pn), (vr, vn) in stages:
        cum = [cum[0] + pr, cum[1] + pn, cum[2] + vr, cum[3] + vn]
        out.append(float(pearson(*cum)))
    return out


def test_table_7():
    chi2 = table_7_chi2()
    assert chi2 == pytest.approx([0.618, 3.783, 5.507], abs=0.0005)
    assert [x * (n + 1) / 3 for n, x in enumerate(chi2)] == pytest.approx(
        [0.206, 2.522, 5.507], abs=0.0005)
    assert stats.norm.sf(math.sqrt(chi2[2])) == pytest.approx(0.010, abs=0.0006)


def test_section_5_procedures():
    chi2 = table_7_chi2()
    # One-sided alpha = 0.01 with N = 3 uses P(3, 0.02): printed 5.462, exact 5.539.
    p_exact = g.obf_constant(3, 0.01, two_sided=False) ** 2
    assert p_exact == pytest.approx(5.539, abs=0.001)
    assert p_exact == pytest.approx(g.obf_constant(3, 0.02) ** 2, abs=1e-6)
    assert chi2[2] >= TABLE_1[0.02][2]  # the paper's rejection, with the Monte Carlo value
    assert chi2[2] < p_exact  # no rejection with the exact value
    # Read as two-sided alpha = 0.01 it would not reject either.
    assert chi2[2] < TABLE_1[0.01][2] == 6.503
    assert g.obf_constant(3, 0.01) ** 2 == pytest.approx(6.734, abs=0.001)
    # N = 4, alpha = 0.05 one-sided: stops at test 3.
    p4 = g.obf_constant(4, 0.05, two_sided=False) ** 2
    stats_4 = [x * (n + 1) / 4 for n, x in enumerate(chi2)]
    assert stats_4[0] < p4 and stats_4[1] < p4 <= stats_4[2]
    # Pocock, one-sided: level at which max Z_n would just reject.
    zmax = max(math.sqrt(x) for x in chi2)
    level = g.exit_probs(g.equal_times(3), np.full(3, zmax)).total
    assert level == pytest.approx(0.0217, abs=0.0002)
    assert zmax < g.pocock_constant(3, 0.01, two_sided=False)
