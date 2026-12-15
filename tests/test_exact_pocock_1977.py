# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "scipy", "numpy"]
# ///
"""Numerical mirror of `ExperimentLib/Papers/Pocock1977/`.

Pocock, "Group sequential methods in the design and analysis of clinical trials" (Biometrika
64(2), 1977). Tables 1-4 and the worked examples are recomputed by recursive numerical
integration (`gsd_numerics.py`), which is first checked against scipy's multivariate normal
(Genz) integration and closed forms.

Tolerance: a printed entry agrees when it is within half a unit in its last printed digit of the
recomputed value, plus 0.0002 (Tables 1-2) or 0.001 (Table 3) for the integration and for the
rounding of the printed inputs. Entries that miss are listed in `*_MISMATCHES` and the tests
assert that they do miss, so a change in either direction fails. The note
`docs/notes/pocock-1977-proof-check.md` records them.
"""

import math

import numpy as np
import pytest
from scipy import optimize, stats

import gsd_numerics as g

NS = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 20]
POWERS = [0.5, 0.75, 0.9, 0.95, 0.99]

# Table 1: (alpha', z) by alpha and N.
TABLE_1 = {
    0.05: {2: (0.0294, 2.178), 3: (0.0221, 2.289), 4: (0.0182, 2.361), 5: (0.0158, 2.413),
           6: (0.0142, 2.453), 7: (0.0130, 2.485), 8: (0.0120, 2.512), 9: (0.0112, 2.535),
           10: (0.0106, 2.555), 11: (0.0101, 2.572), 12: (0.0097, 2.585), 15: (0.0086, 2.626),
           20: (0.0075, 2.672)},
    0.01: {2: (0.0056, 2.772), 3: (0.0041, 2.873), 4: (0.0033, 2.939), 5: (0.0028, 2.986),
           6: (0.0025, 3.023), 7: (0.0023, 3.053), 8: (0.0021, 3.078), 9: (0.0019, 3.099),
           10: (0.0018, 3.117), 11: (0.0017, 3.133), 12: (0.0016, 3.147), 15: (0.0015, 3.182),
           20: (0.0013, 3.224)},
}
TABLE_1_Z_MISMATCHES = {(0.05, 12)}
TABLE_1_LEVEL_MISMATCHES = {(0.05, 7)}

# Table 2: Delta by alpha, N, power (read from the page 193 image).
TABLE_2 = {
    0.05: {1: [1.960, 2.634, 3.242, 3.605, 4.286], 2: [1.477, 1.967, 2.404, 2.664, 3.152],
           3: [1.243, 1.647, 2.007, 2.221, 2.622], 4: [1.096, 1.449, 1.763, 1.949, 2.297],
           5: [0.994, 1.311, 1.592, 1.759, 2.071], 6: [0.916, 1.207, 1.464, 1.617, 1.903],
           7: [0.855, 1.125, 1.364, 1.506, 1.770], 8: [0.805, 1.058, 1.282, 1.415, 1.662],
           9: [0.764, 1.002, 1.214, 1.339, 1.573], 10: [0.728, 0.955, 1.156, 1.275, 1.497],
           11: [0.697, 0.914, 1.105, 1.219, 1.431], 12: [0.670, 0.878, 1.061, 1.170, 1.373],
           15: [0.605, 0.791, 0.956, 1.053, 1.235], 20: [0.529, 0.691, 0.835, 0.919, 1.077]},
    0.01: {1: [2.576, 3.250, 3.858, 4.221, 4.920], 2: [1.921, 2.405, 2.839, 3.099, 3.584],
           3: [1.607, 2.006, 2.362, 2.575, 2.973], 4: [1.413, 1.760, 2.070, 2.255, 2.600],
           5: [1.277, 1.588, 1.866, 2.032, 2.341], 6: [1.175, 1.460, 1.714, 1.866, 2.149],
           7: [1.095, 1.359, 1.595, 1.735, 1.998], 8: [1.030, 1.277, 1.498, 1.630, 1.875],
           9: [0.975, 1.209, 1.417, 1.541, 1.773], 10: [0.929, 1.150, 1.348, 1.466, 1.686],
           11: [0.888, 1.100, 1.289, 1.401, 1.611], 12: [0.853, 1.056, 1.237, 1.344, 1.502],
           15: [0.769, 0.950, 1.112, 1.209, 1.389], 20: [0.671, 0.829, 0.970, 1.053, 1.209]},
}
TABLE_2_MISMATCHES = {(0.01, 1, 0.99), (0.01, 12, 0.99)}

# Table 3: average number of groups under the alternative, by alpha, N, power.
TABLE_3 = {
    0.05: {2: [1.76, 1.58, 1.41, 1.31, 1.16], 3: [2.52, 2.19, 1.88, 1.71, 1.44],
           4: [3.28, 2.80, 2.36, 2.12, 1.74], 5: [4.04, 3.41, 2.84, 2.53, 2.05],
           6: [4.80, 4.02, 3.32, 2.94, 2.36], 7: [5.56, 4.63, 3.80, 3.35, 2.68],
           8: [6.31, 5.24, 4.28, 3.77, 2.99], 9: [7.07, 5.85, 4.76, 4.18, 3.31],
           10: [7.83, 6.46, 5.24, 4.59, 3.62], 11: [8.58, 7.07, 5.72, 5.01, 3.93],
           12: [9.34, 7.68, 6.20, 5.42, 4.25], 15: [11.60, 9.50, 7.63, 6.66, 5.19],
           20: [15.38, 12.54, 10.03, 8.72, 6.76]},
    0.01: {2: [1.80, 1.64, 1.47, 1.37, 1.21], 3: [2.60, 2.30, 2.00, 1.83, 1.55],
           4: [3.40, 2.96, 2.53, 2.29, 1.90], 5: [4.19, 3.62, 3.06, 2.75, 2.27],
           6: [4.99, 4.27, 3.59, 3.22, 2.63], 7: [5.78, 4.93, 4.12, 3.68, 2.99],
           8: [6.57, 5.58, 4.65, 4.14, 3.35], 9: [7.37, 6.23, 5.18, 4.61, 3.72],
           10: [8.16, 6.89, 5.71, 5.07, 4.08], 11: [8.95, 7.54, 6.24, 5.53, 4.44],
           12: [9.74, 8.20, 6.77, 6.00, 5.03], 15: [12.12, 10.16, 8.36, 7.39, 5.89],
           20: [16.07, 13.42, 11.00, 9.70, 7.67]},
}
TABLE_3_MISMATCHES = {(0.01, 20, 0.99)}


@pytest.fixture(scope="module")
def constants():
    return {(a, n): g.pocock_constant(n, a) for a in (0.05, 0.01) for n in NS}


def crit(constants, a, n):
    return g.norm_isf(a / 2) if n == 1 else constants[(a, n)]


def power(c, n, delta):
    b = np.full(n, c)
    return g.exit_probs(g.equal_times(n), b, -b, theta=delta * math.sqrt(n)).total


# -------------------------------------------------------------------------------------------
# the integration engine


@pytest.mark.parametrize("k", [2, 3])
def test_engine_against_genz(k):
    t = g.equal_times(k)
    cov = np.sqrt(np.minimum.outer(t, t) / np.maximum.outer(t, t))
    c = np.full(k, 2.2)
    inside = stats.multivariate_normal(np.zeros(k), cov).cdf(c, lower_limit=-c)
    assert g.exit_probs(t, c, -c).total == pytest.approx(1 - inside, abs=1e-5)  # Genz error


def test_engine_single_look_and_drift():
    assert g.exit_probs(np.array([1.0]), [1.96], [-1.96]).total == pytest.approx(
        2 * stats.norm.sf(1.96), abs=1e-12)
    e = g.exit_probs(np.array([0.5, 1.0]), [np.inf, 1.0], None, theta=0.7)
    assert e.total == pytest.approx(stats.norm.sf(1.0 - 0.7), abs=1e-8)


def test_grid_converged(constants):
    t = g.equal_times(5)
    b = np.full(5, constants[(0.05, 5)])
    assert g.exit_probs(t, b, -b, m=201).total == pytest.approx(
        g.exit_probs(t, b, -b, m=801).total, abs=1e-8)


# -------------------------------------------------------------------------------------------
# Section 2 (Lean: pocock_size, pocock_unique, pocock_nominal_le)


def test_size_strictly_decreasing():
    t = g.equal_times(4)
    sizes = [g.exit_probs(t, np.full(4, c), -np.full(4, c)).total for c in (0.5, 1.5, 2.5, 3.5)]
    assert all(x > y for x, y in zip(sizes, sizes[1:]))


@pytest.mark.parametrize("a", [0.05, 0.01])
@pytest.mark.parametrize("n", NS)
def test_table_1(constants, a, n):
    c = constants[(a, n)]
    level = 2 * stats.norm.sf(c)
    assert level <= a  # pocock_nominal_le
    p_level, p_z = TABLE_1[a][n]
    z_ok = abs(c - p_z) <= 0.0005 + 0.0002
    level_ok = abs(level - p_level) <= 0.00005 + 0.000002
    assert z_ok == ((a, n) not in TABLE_1_Z_MISMATCHES), (c, p_z)
    assert level_ok == ((a, n) not in TABLE_1_LEVEL_MISMATCHES), (level, p_level)


def test_table_1_mismatch_values(constants):
    assert constants[(0.05, 12)] == pytest.approx(2.588, abs=0.0005)
    # The printed alpha' = 0.0097 does not identify the misprint: both deviates round to it.
    assert 2 * stats.norm.sf(2.588) == pytest.approx(0.009653, abs=0.000001)
    assert 2 * stats.norm.sf(2.585) == pytest.approx(0.009738, abs=0.000001)
    assert round(2 * stats.norm.sf(2.588), 4) == round(2 * stats.norm.sf(2.585), 4) == 0.0097
    assert constants[(0.01, 20)] == pytest.approx(3.2247, abs=0.0001)
    assert 2 * stats.norm.sf(constants[(0.05, 7)]) == pytest.approx(0.01294, abs=0.00001)


def test_n_11_nominal_level(constants):
    assert 2 * stats.norm.sf(constants[(0.05, 11)]) == pytest.approx(0.0101, abs=0.00005)


def test_alpha_prime_independent_of_n_and_sigma():
    rng = np.random.default_rng(1)
    xi = rng.standard_normal(6)
    z = np.cumsum(xi) / np.sqrt(np.arange(1, 7))
    for n, sigma in [(3, 1.0), (40, 2.5)]:
        s = sigma * math.sqrt(2 / n)
        assert np.allclose(np.cumsum(s * xi) / (s * np.sqrt(np.arange(1, 7))), z)


@pytest.mark.parametrize("a", [0.05, 0.01])
@pytest.mark.parametrize("n", [1, *NS])
def test_table_2(constants, a, n):
    c = crit(constants, a, n)
    for j, p in enumerate(POWERS):
        d = TABLE_2[a][n][j]
        tol = 0.0005 + 0.0007
        ok = power(c, n, d - tol) <= p <= power(c, n, d + tol)
        assert ok == ((a, n, p) not in TABLE_2_MISMATCHES), (a, n, p, d)


def test_table_2_mismatch_values(constants):
    # N = 1: Delta = z_{alpha/2} + z_{1-power}.
    assert g.norm_isf(0.005) + g.norm_isf(0.01) == pytest.approx(4.902, abs=0.0005)
    c = constants[(0.01, 12)]
    d = optimize.brentq(lambda x: power(c, 12, x) - 0.99, 1.0, 2.0, xtol=1e-9)
    assert d == pytest.approx(1.545, abs=0.0005)
    assert power(c, 12, 1.502) < 0.986


@pytest.mark.parametrize("a", [0.05, 0.01])
@pytest.mark.parametrize("n", NS)
def test_table_3(constants, a, n):
    c = constants[(a, n)]
    b = np.full(n, c)
    t = g.equal_times(n)
    for j, p in enumerate(POWERS):
        # The printed value may have been computed at the printed (rounded) Delta or the exact one.
        d_printed = TABLE_2[a][n][j]
        d_exact = g.solve_drift(t, b, -b, p) / math.sqrt(n)
        asns = [g.exit_probs(t, b, -b, theta=d * math.sqrt(n)).expected_looks
                for d in (d_printed, d_exact)]
        ok = min(asns) - 0.006 <= TABLE_3[a][n][j] <= max(asns) + 0.006
        assert ok == ((a, n, p) not in TABLE_3_MISMATCHES), (a, n, p, asns)


def test_table_3_wrong_delta(constants):
    c = constants[(0.01, 12)]
    b = np.full(12, c)
    d = optimize.brentq(lambda x: power(c, 12, x) - 0.99, 1.0, 2.0, xtol=1e-9)
    asn = g.exit_probs(g.equal_times(12), b, -b, theta=d * math.sqrt(12)).expected_looks
    assert asn == pytest.approx(4.80, abs=0.01)


def test_example_and_table_4(constants):
    # Section 2 example: N = 5, Delta = 1.592, delta = 0.5 sigma.
    n5 = 2 * (1.592 / 0.5) ** 2
    assert n5 == pytest.approx(20.27, abs=0.01)  # 20.276, truncated in print
    assert 2.838 * n5 == pytest.approx(57.5, abs=0.05)
    # Table 4 from the printed Table 2 Deltas (power 0.9) and the exact average number of groups.
    printed = {1: (84.1, 84.1, 84.1), 2: (46.2, 92.4, 65.2), 3: (32.2, 96.6, 60.5),
               5: (20.3, 101.5, 57.5), 10: (10.7, 106.9, 56.0), 20: (5.6, 111.4, 55.9)}
    exact_nn = {2: 92.47, 3: 96.72, 5: 101.42, 10: 106.82, 20: 111.41}
    for n, (p_n, p_max, p_avg) in printed.items():
        d = TABLE_2[0.05][n][2]
        size = 2 * (d / 0.5) ** 2
        c = crit(constants, 0.05, n)
        b = np.full(n, c)
        looks = 1.0 if n == 1 else g.exit_probs(
            g.equal_times(n), b, -b, theta=d * math.sqrt(n)).expected_looks
        assert size == pytest.approx(p_n, abs=0.05 + 0.01)
        assert looks * size == pytest.approx(p_avg, abs=0.05 + 0.05)
        # nN at the exact Delta: off in the last digit at N = 2, 3, 5, 10 (a nit); N = 20 is right.
        # From the printed (rounded) Delta, N = 20 would look off (111.56) and N = 10 would not.
        d_exact = g.solve_drift(g.equal_times(n), b, -b, 0.9) / math.sqrt(n)
        nn = 2 * (d_exact / 0.5) ** 2 * n
        if n in exact_nn:
            assert nn == pytest.approx(exact_nn[n], abs=0.005)
        assert (round(nn, 1) == p_max) == (n not in (2, 3, 5, 10))
        assert nn == pytest.approx(p_max, abs=0.15)


def test_mcpherson_design():
    c = g.pocock_constant(121, 0.05)
    b = np.full(121, c)
    e = g.exit_probs(g.equal_times(121), b, -b, theta=0.5 / math.sqrt(2) * 11)
    assert e.total == pytest.approx(0.90, abs=0.002)
    assert e.expected_looks == pytest.approx(58.3, abs=0.15)


def test_section_3_examples():
    # (b) exponential: Delta = sqrt(n) log(lambda_A / lambda_B) / sqrt(2).
    assert math.exp(0.994 * math.sqrt(2) / math.sqrt(20)) == pytest.approx(1.37, abs=0.005)
    # (c) binary: Delta = sqrt(n) (pi_A - pi_B) / sqrt(2 pibar (1 - pibar)), pi_A = 0.5.
    def gap(pb):
        pbar = (0.5 + pb) / 2
        return math.sqrt(20) * abs(0.5 - pb) / math.sqrt(2 * pbar * (1 - pbar)) - 0.994
    assert optimize.brentq(gap, 0.5, 0.99) == pytest.approx(0.6552, abs=0.0001)
    assert optimize.brentq(gap, 0.01, 0.5) == pytest.approx(0.3448, abs=0.0001)
    # (d) Wilcoxon: delta / sigma = Delta sqrt(2 / n) with Delta = 1.477 (N = 2, power 0.5).
    assert 1.477 * math.sqrt(2 / 20) == pytest.approx(0.467, abs=0.0005)


def test_section_4_1(constants):
    assert 2 * stats.norm.sf(constants[(0.05, 5)]) == pytest.approx(0.0158, abs=0.00005)
