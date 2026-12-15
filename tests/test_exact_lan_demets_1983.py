# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "scipy", "numpy"]
# ///
"""Numerical mirror of `ExperimentLib/Papers/LanDeMets1983/` and the spending construction in
`ExperimentLib/Statistics/Sequential/GroupSequential/Spending.lean` and `AlphaSpending.lean`.

Lan & DeMets, "Discrete sequential boundaries for clinical trials" (Biometrika 70(3), 1983).
Boundaries are computed by the spending recursion with recursive numerical integration
(`gsd_numerics.py`, accurate to about 1e-8). Table 1 entries agree when within half a unit in
the second decimal plus 0.001.
"""

import math

import numpy as np
import pytest
from scipy import stats

import gsd_numerics as g

T5 = g.equal_times(5)
# Table 1 rows: O'Brien-Fleming, alpha_1*, Pocock, alpha_2*, alpha_3*.
TABLE_1 = {
    0.025: {"obf": [4.56, 3.23, 2.63, 2.28, 2.04], "a1": [4.90, 3.35, 2.68, 2.29, 2.03],
            "pocock": [2.41] * 5, "a2": [2.44, 2.43, 2.41, 2.40, 2.39],
            "a3": [2.58, 2.49, 2.41, 2.34, 2.28]},
    0.05: {"obf": [3.92, 2.77, 2.26, 1.96, 1.75], "a1": [4.23, 2.89, 2.30, 1.96, 1.74],
           "pocock": [2.12] * 5, "a2": [2.18, 2.14, 2.11, 2.09, 2.07],
           "a3": [2.33, 2.22, 2.12, 2.03, 1.96]},
}
TABLE_1_MISMATCHES = {(0.025, "a1", 0), (0.025, "a1", 1)}


def a1(alpha):
    z = g.norm_isf(alpha / 2)
    return lambda t: 0.0 if t <= 0 else 2 - 2 * stats.norm.cdf(z / math.sqrt(t))


def a2(alpha):
    return lambda t: alpha * math.log(1 + (math.e - 1) * t)


def a3(alpha):
    return lambda t: alpha * t


def rows(alpha):
    return {
        "obf": g.obf_constant(5, 2 * alpha) * g.obf_shape(5),
        "a1": g.spending_boundaries(T5, a1(alpha)),
        "pocock": np.full(5, g.pocock_constant(5, 2 * alpha)),
        "a2": g.spending_boundaries(T5, a2(alpha)),
        "a3": g.spending_boundaries(T5, a3(alpha)),
    }


@pytest.fixture(scope="module")
def table():
    return {alpha: rows(alpha) for alpha in (0.025, 0.05)}


@pytest.mark.parametrize("alpha", [0.025, 0.05])
def test_table_1(table, alpha):
    for name, printed in TABLE_1[alpha].items():
        for i, p in enumerate(printed):
            ok = abs(table[alpha][name][i] - p) <= 0.005 + 0.001
            assert ok == ((alpha, name, i) not in TABLE_1_MISMATCHES), (alpha, name, i)


def test_table_1_mismatch_values(table):
    assert table[0.025]["a1"][:2] == pytest.approx([4.877, 3.357], abs=0.001)
    # c1 solves Phi(c1) = 2 Phi(z / sqrt(t1)) - 1 (Lean: obf_first_boundary).
    z = g.norm_isf(0.0125)
    c1 = stats.norm.ppf(2 * stats.norm.cdf(z / math.sqrt(0.2)) - 1)
    assert c1 == pytest.approx(table[0.025]["a1"][0], abs=1e-6)


@pytest.mark.parametrize("alpha", [0.025, 0.05])
@pytest.mark.parametrize("name,f", [("a1", a1), ("a2", a2), ("a3", a3)])
def test_exact_spending(table, alpha, name, f):
    # Lean: measureReal_crossBy_ldBoundary. Cumulative crossing probability is alpha*(t_i).
    e = g.exit_probs(T5, table[alpha][name])
    assert e.cumulative == pytest.approx([f(alpha)(t) for t in T5], abs=1e-8)


@pytest.mark.parametrize("alpha", [0.025, 0.05])
def test_two_sided_rows_used_one_sided(table, alpha):
    for name in ("obf", "pocock"):
        assert g.exit_probs(T5, table[alpha][name]).total == pytest.approx(alpha, abs=4e-6)


def test_prefix_dependence():
    # Lean: ldBoundary_congr. Boundaries at shared leading times do not depend on later times
    # or the number of looks.
    f = a2(0.05)
    t_a = np.array([0.2, 0.45, 0.6, 1.0])
    t_b = np.array([0.2, 0.45, 0.9])
    assert g.spending_boundaries(t_a, f)[:2] == pytest.approx(
        g.spending_boundaries(t_b, f)[:2], abs=1e-9)


def test_first_boundary_formula():
    # b1 = sqrt(t1) Phi^{-1}{2 Phi(z_{alpha/2} / sqrt(t1)) - 1}, on the B scale.
    z = g.norm_isf(0.025)
    for t1 in (0.1, 0.3, 0.7):
        b1 = math.sqrt(t1) * stats.norm.ppf(2 * stats.norm.cdf(z / math.sqrt(t1)) - 1)
        c1 = g.spending_boundaries(np.array([t1]), a1(0.05))[0]
        assert b1 / math.sqrt(t1) == pytest.approx(c1, abs=1e-8)


def test_equation_1_first_passage():
    # alpha_1*(t) = pr(sup_{s <= t} B(s) >= z): the reflection principle, checked against a fine
    # discretization (which undershoots the continuous probability).
    z, t = g.norm_isf(0.025), 0.6
    times = np.linspace(t / 400, t, 400)
    disc = g.exit_probs(times, np.full(400, z) / np.sqrt(times)).total
    assert disc < a1(0.05)(t)
    assert disc == pytest.approx(a1(0.05)(t), abs=0.004)


def test_section_3_numbers():
    assert a1(0.05)(0.5) == pytest.approx(0.005575, abs=1e-6)
    assert a1(0.05)(0.5) < 0.006
    assert a2(0.05)(0.5) / 0.05 == pytest.approx(0.620, abs=0.0005)


def test_intermediate():
    ts = np.linspace(0.01, 0.99, 99)
    for alpha in (0.01, 0.025, 0.05, 0.1):
        assert all(a1(alpha)(t) <= a3(alpha)(t) <= a2(alpha)(t) for t in ts)
    assert a1(0.5)(0.5) == pytest.approx(0.340, abs=0.001)
    assert a1(0.5)(0.5) > a3(0.5)(0.5)


def test_capped_boundary():
    capped = g.spending_boundaries(T5, a1(0.05), cap=3.5)
    assert capped == pytest.approx([3.50, 2.91, 2.30, 1.96, 1.74], abs=0.006)
    assert g.exit_probs(T5, capped).total == pytest.approx(0.05, abs=1e-8)


@pytest.mark.parametrize("alpha", [0.05, 0.1])
def test_two_sided_symmetric(alpha):
    for f in (a1(alpha / 2), a2(alpha / 2)):
        b = g.spending_boundaries(T5, f)
        size = g.exit_probs(T5, b, -b).total
        assert alpha - 1e-5 < size <= alpha + 1e-10


def test_two_sided_exact():
    # Lean: measureReal_crossBy_ldBoundaryTwoSided, spending on |Z|.
    f = a2(0.05)
    b = g.spending_boundaries(T5, f, two_sided=True)
    assert g.exit_probs(T5, b, -b).cumulative == pytest.approx([f(t) for t in T5], abs=1e-8)
