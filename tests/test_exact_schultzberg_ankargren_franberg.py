# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "numpy", "scipy"]
# ///
"""Exact-arithmetic mirror of `ExperimentLib/Papers/SchultzbergAnkargrenFranberg/`.

Schultzberg, Ankargren & Frånberg, "Risk-aware product decisions in A/B tests with multiple
metrics" (arXiv:2402.11609v1). Tests are rejection events on a finite probability space with
rational atom weights (`fractions.Fraction`), as in the Lean files: `any_rej` is Definition 3.1,
`all_rej` Definition 3.2, `ship1` Decision Rule 1 and `ship2` Decision Rule 2. The normal-theory
checks (Remark A.1's Table 6, Figure 2, the simulation spot checks and the normal realization of
the counterexamples) use floating point, as does the familywise error of Nyholt's correction
(Appendix D).
"""

import itertools
import random
from fractions import Fraction as F
from statistics import NormalDist

import numpy as np
import pytest
from scipy import stats

Z = NormalDist()

# ---------------------------------------------------------------------------------------------
# finite probability spaces


def prob(w, ev):
    return sum(w[x] for x in ev)


def any_rej(events):
    out = set()
    for e in events:
        out |= e
    return out


def all_rej(events, n):
    out = set(range(n))
    for e in events:
        out &= e
    return out


def ship1(rs, rg, n):
    return any_rej(rs) & all_rej(rg, n)


def ship2(rs, rg, rd, n):
    return ship1(rs, rg, n) - any_rej(rd)


def ship2_g(rg, rd, n):
    return all_rej(rg, n) - any_rej(rd)


def random_space(rng, n):
    raw = [rng.randint(1, 9) for _ in range(n)]
    tot = sum(raw)
    return [F(r, tot) for r in raw]


def random_event(rng, n, p=0.5):
    return {x for x in range(n) if rng.random() < p}


# ---------------------------------------------------------------------------------------------
# event-level inequalities behind Lemmas 3.1 and 3.2 and Propositions 3.1, 4.1 and A.1


@pytest.mark.parametrize("seed", range(200))
def test_event_bounds(seed):
    rng = random.Random(seed)
    n = rng.randint(1, 12)
    w = random_space(rng, n)
    rs = [random_event(rng, n, 0.7) for _ in range(rng.randint(1, 3))]
    rg = [random_event(rng, n, 0.8) for _ in range(rng.randint(0, 3))]
    rd = [random_event(rng, n, 0.2) for _ in range(rng.randint(0, 4))]
    # union bound (Lemma 3.1 type I) and monotonicity (Lemma 3.1 power, Lemma 3.2 type I)
    assert prob(w, any_rej(rs)) <= sum(prob(w, e) for e in rs)
    assert all(prob(w, any_rej(rs)) >= prob(w, e) for e in rs)
    assert all(prob(w, all_rej(rg, n)) <= prob(w, e) for e in rg)
    # Bonferroni (Lemma 3.2 power)
    assert prob(w, all_rej(rg, n)) >= 1 - sum(1 - prob(w, e) for e in rg)
    # real_ship1_ge (Proposition 3.1 power), for every success test i
    s1 = prob(w, ship1(rs, rg, n))
    for e in rs:
        assert s1 >= 1 - (1 - prob(w, e)) - sum(1 - prob(w, g) for g in rg)
    # real_ship2_ge (Proposition 4.1, corrected)
    s2 = prob(w, ship2(rs, rg, rd, n))
    assert s2 <= s1
    assert s2 >= s1 - sum(prob(w, d) for d in rd)
    # inter_compl_ge_of_disjoint (Proposition A.1, repaired): tests disjoint from ship1 drop out
    a = ship1(rs, rg, n)
    kept = [d for d in rd if d & a]
    assert s2 >= s1 - sum(prob(w, d) for d in kept)
    # the same with no success metrics (le_measure_ship2G, le_measure_ship2G_of_disjoint)
    g_all = all_rej(rg, n)
    sg = prob(w, ship2_g(rg, rd, n))
    assert sg <= prob(w, g_all)
    assert sg >= 1 - sum(1 - prob(w, e) for e in rg) - sum(prob(w, d) for d in rd if d & g_all)


@pytest.mark.parametrize("seed", range(100))
def test_prop_4_1_indep_product(seed):
    """Under independence of the ship1 event and the D/Q block, the printed beta* works."""
    rng = random.Random(seed)
    am = F(rng.randint(1, 20), 100)
    beta = am + F(rng.randint(1, 40), 100)
    g = rng.randint(0, 5)
    bstar = (beta - am) / ((1 - am) * (g + 1))
    # worst case for ship1 under the per-test powers: union bound is tight
    p_ship1 = 1 - (g + 1) * bstar
    assert p_ship1 * (1 - am) == 1 - beta


@pytest.mark.parametrize("am", [F(1, 100), F(1, 20), F(1, 10), F(1, 5)])
@pytest.mark.parametrize("beta", [F(1, 5), F(3, 10), F(2, 5)])
def test_prop_4_1_worst_case_shortfall(am, beta):
    """Without independence the printed design can fall short of 1 - beta by a(b - a)/(1 - a)."""
    if am >= beta:
        return
    bstar_total = (beta - am) / (1 - am)  # (G + 1) beta*, the printed design
    worst = 1 - bstar_total - am
    assert (1 - beta) - worst == am * (beta - am) / (1 - am)
    assert worst < 1 - beta
    # the corrected design reaches 1 - beta in the worst case
    assert 1 - (beta - am) - am == 1 - beta


# ---------------------------------------------------------------------------------------------
# the Lean counterexamples, replayed


def uniform(n):
    return [F(1, n)] * n


def iv(a, b):
    return set(range(a, b))


def test_prop_4_1_counterexample():
    n, w = 100, uniform(100)
    am, beta, g = F(1, 5), F(2, 5), 0
    rs = [iv(0, 75)]
    rd = [iv(75, 79)] + [iv(4 * (k - 1), 4 * k) for k in range(1, 5)]
    assert prob(w, rs[0]) == 1 - (beta - am) / ((1 - am) * (g + 1))
    assert all(prob(w, d) == am / 5 for d in rd)
    assert not (rd[0] & rs[0])
    p = prob(w, ship2(rs, [], rd, n))
    assert p == F(59, 100) < 1 - beta
    # the corrected design (beta - am)/(G + 1) would need power 4/5 for the success test
    assert 1 - (beta - am) / (g + 1) == F(4, 5)


def test_prop_4_1_printed_alpha_counterexample():
    """The statement's beta* has alpha where the proof has alpha_-; it fails when alpha < alpha_-,
    even with the quality test independent of the success test."""
    n, w = 60, uniform(60)
    alpha, am, beta = F(1, 10), F(3, 10), F(2, 5)
    rs, rd = [iv(0, 40)], [iv(45, 54), iv(34, 43)]
    assert prob(w, rs[0]) == 1 - (beta - alpha) / (1 - alpha) == F(2, 3)
    assert all(prob(w, d) == am / 2 for d in rd)
    assert not (rd[0] & rs[0])
    assert prob(w, rs[0] & rd[1]) == prob(w, rs[0]) * prob(w, rd[1])
    assert prob(w, ship2(rs, [], rd, n)) == F(17, 30) < 1 - beta
    # the review's witness, by the product formula: alpha = .01, alpha_- = .1, beta = .2
    b = (F(1, 5) - F(1, 100)) / (1 - F(1, 100))
    assert (1 - b) * (1 - F(1, 20)) == F(76, 99) < F(4, 5)


def test_prop_a_1_two_success_counterexample():
    """S = 2, G = D = Q = 0: all S deterioration tests can block a decision, not S - 1 of them."""
    n, w = 90, uniform(90)
    am = beta = F(1, 5)
    s, g, d, q = 2, 0, 0, 0
    nn = s + g + d + q
    phi = F(d + s + q - 1, nn) * am
    bstar = (beta - phi) / ((1 - phi) * (g + 1))
    assert phi == F(1, 10) and bstar == F(1, 9)
    rs = [iv(0, 80), iv(0, 71) | iv(80, 89)]
    rd = [iv(80, 89), iv(71, 80)]
    assert all(prob(w, e) == 1 - bstar for e in rs)
    assert all(prob(w, e) == am / nn for e in rd)
    assert all(not (rd[i] & rs[i]) for i in range(2))
    assert prob(w, ship2(rs, [], rd, n)) == F(71, 90) < 1 - beta


def test_prop_a_1_two_success_needs_level_attained_at_the_alternative():
    """Scope of the previous counterexample: a z-test at the effect it is powered for has a
    deterioration test that rejects far less often than its level."""
    alpha, level, power = 0.05, 0.1, 8 / 9
    theta = Z.inv_cdf(1 - alpha / 2) + Z.inv_cdf(power)
    assert Z.cdf(Z.inv_cdf(level) - theta) < 1e-4


def test_prop_a_1_typeI_further_metric_at_boundary():
    """The type I failure does not need an improved metric: three disjoint events do it. With the
    further metric at its boundary and independent, the rate is exactly alpha."""
    alpha, am = F(9, 100), F(1, 5)
    astar = alpha / (1 - am / 2)
    n, w = 10, uniform(10)
    assert prob(w, ship2([{0}], [], [{1}, {2}], n)) == astar > alpha
    assert astar * (1 - am / 2) == alpha


def test_overpowered_guardrail_phi_omits_quality_tests():
    """The paragraph after Proposition A.1 gives phi = (S-1+G+D)/(S+G+D) alpha_-, without Q. With
    S = G = 1, D = 0, Q = 4, alpha_- = beta = 1/5, and quality tests independent of the rest, the
    printed phi gives power 104/135 < 4/5."""
    s, g, d, q = 1, 1, 0, 4
    am = beta = F(1, 5)
    nn = s + g + d + q
    printed = F(s - 1 + g + d, s + g + d) * am
    counted = F(s - 1 + g + d + q, nn) * am
    assert printed == F(1, 10) < counted == F(1, 6)
    bstar = (beta - printed) / ((1 - printed) * (g + 1))
    assert bstar == F(1, 18)
    # success and guardrail failures disjoint; the 4 quality tests reject on disjoint events
    p_ship1, p_quality = 1 - 2 * bstar, q * am / nn
    assert p_ship1 * (1 - p_quality) == F(104, 135) < 1 - beta
    # with Q counted, the same design has enough power
    b2 = (beta - counted) / ((1 - counted) * (g + 1))
    assert (1 - 2 * b2) * (1 - p_quality) >= 1 - beta


@pytest.mark.parametrize("s,g,d,q", list(itertools.product([0, 1, 2, 5], [0, 1, 5], [0, 2], [0, 1, 4])))
def test_overpowered_guardrail_phi_gap(s, g, d, q):
    """The printed phi is below the count with Q exactly when Q > 0."""
    if s + g + d == 0:
        return
    printed, counted = F(s - 1 + g + d, s + g + d), F(s - 1 + g + d + q, s + g + d + q)
    assert (printed < counted) == (q > 0)


@pytest.mark.parametrize("s,g,d,q", list(itertools.product([1, 2, 5], [1, 2, 5], [0, 2], [0, 2])))
def test_repaired_beta_condition(s, g, d, q):
    """level_lt_repaired_beta_iff: alpha_-/N < beta* exactly when beta > (1 + 1/N) alpha_-."""
    nn = s + g + d + q
    for am, extra in itertools.product([F(1, 20), F(1, 5)], [F(-1, 1000), F(0), F(1, 1000)]):
        beta = (1 + F(1, nn)) * am + extra
        bstar = (beta - F(s + d + q, nn) * am) / (g + 1)
        assert (am / nn < bstar) == (extra > 0)
        if s == 1:  # the one success metric's own test drops out too (Lemma A.1)
            b1 = (am - F(d + q, nn) * am) / (g + 1)
            assert b1 == am / nn


def test_repaired_beta_fails_disjointness_at_beta_eq_alpha():
    s, g, d, q = 5, 5, 2, 2
    am = beta = F(1, 20)
    nn = s + g + d + q
    bstar = (beta - F(s + d + q, nn) * am) / (g + 1)
    assert bstar == F(1, 336) < am / nn == F(1, 280)


def test_prop_a_1_typeI_counterexample():
    n, w = 10, uniform(10)
    alpha, am, s, nn = F(9, 100), F(1, 5), 1, 2
    astar = alpha / ((1 - am / nn) * s)
    rs, rd = [{0}], [{1}, set()]
    assert prob(w, rs[0]) == astar == F(1, 10)
    assert all(prob(w, d) <= am / nn for d in rd)
    assert prob(w, ship2(rs, [], rd, n)) == F(1, 10) > alpha


def test_prop_a_1_no_success_counterexample():
    n, w = 15, uniform(15)
    am = beta = F(1, 5)
    s, g, d, q = 0, 1, 0, 0
    nn = s + g + d + q
    phi = F(d + s + q - 1, nn) * am
    bstar = (beta - phi) / ((1 - phi) * g)
    assert phi == F(-1, 5) and bstar == F(1, 3)
    rg, rd = [iv(0, 10)], [iv(10, 13)]
    assert prob(w, rg[0]) == 1 - bstar
    assert prob(w, rd[0]) == am / nn
    assert prob(w, ship2_g(rg, rd, n)) == F(2, 3) < 1 - beta


def test_prop_a_1_no_success_indep_counterexample():
    n, w = 50, uniform(50)
    am = beta = F(1, 5)
    s, g, d, q = 0, 1, 1, 0
    nn = s + g + d + q
    phi = F(d + s + q - 1, nn) * am
    bstar = (beta - phi) / ((1 - phi) * g)
    assert phi == 0 and bstar == F(1, 5)
    rg = [iv(0, 40)]
    rd = [iv(40, 45), {x for x in range(n) if x % 10 == 0}]
    assert prob(w, rg[0]) == 1 - bstar
    assert all(prob(w, e) == am / nn for e in rd)
    assert prob(w, rg[0] & rd[1]) == prob(w, rg[0]) * prob(w, rd[1])
    assert prob(w, ship2_g(rg, rd, n)) == F(18, 25) < 1 - beta


def test_prop_a_1_dependent_counterexample():
    n, w = 20, uniform(20)
    am, beta = F(3, 10), F(2, 5)
    s, g, d, q = 1, 0, 0, 2
    nn = s + g + d + q
    phi = F(d + s + q - 1, nn) * am
    bstar = (beta - phi) / ((1 - phi) * (g + 1))
    assert phi == F(1, 5) and bstar == F(1, 4)
    rs = [iv(0, 15)]
    rd = [iv(15, 17), iv(0, 2), iv(2, 4)]
    assert prob(w, rs[0]) == 1 - bstar
    assert all(prob(w, e) == am / nn for e in rd)
    assert prob(w, ship2(rs, [], rd, n)) == F(11, 20) < 1 - beta


# ---------------------------------------------------------------------------------------------
# normal realizations of the Proposition A.1 counterexamples


def test_prop_a_1_no_success_normal():
    """One guardrail z-test at delta = 0: NI rejects Z > z_{1/3}, deterioration rejects Z < z_{1/5}."""
    a = Z.inv_cdf(1 / 3)  # NI threshold giving power 2/3 at delta = 0
    b = Z.inv_cdf(1 / 5)  # deterioration threshold, size 1/5 at delta = 0
    assert b < a  # disjoint regions (Lemma A.2: alpha_- = 1/5 < beta* = 1/3)
    power = 1 - Z.cdf(a)
    assert power == pytest.approx(2 / 3)
    assert power < 0.8


@pytest.mark.parametrize("shift", [2.0, 4.0, 8.0])
def test_prop_a_1_typeI_normal(shift):
    """Success z-test at delta = 0 with alpha* = 1/10; an independent extra deterioration metric
    with standardized effect `shift` > 0 rarely rejects. Type I error tends to 1/10 > 9/100."""
    astar, am_star = 0.1, 0.1
    p_extra_reject = Z.cdf(Z.inv_cdf(am_star) - shift)
    p = astar * (1 - p_extra_reject)  # success's own deterioration test is disjoint (Lemma A.1)
    assert p > 0.09


# ---------------------------------------------------------------------------------------------
# Tables 7 and 8, Section 3.3


@pytest.mark.parametrize("alpha", [F(1, 100), F(1, 20), F(1, 10), F(1, 2), F(1)])
@pytest.mark.parametrize("s", [1, 2, 5, 10])
@pytest.mark.parametrize("g", [0, 1, 3])
def test_table_7(alpha, s, g):
    assert 1 - (1 - alpha / s) ** s <= alpha
    assert alpha**g * (1 - (1 - alpha / s) ** s) <= alpha ** (g + 1)


@pytest.mark.parametrize("beta", [F(1, 100), F(1, 20), F(1, 5), F(1, 2), F(99, 100)])
@pytest.mark.parametrize("g", [1, 2, 5, 10])
@pytest.mark.parametrize("s", [1, 2, 5])
def test_table_8(beta, g, s):
    assert (1 - beta / g) ** g >= 1 - beta
    x = beta / (g + 1)
    assert (1 - x) ** g * (1 - x**s) > 1 - beta
    assert (1 - beta) ** g * (1 - beta**s) < 1 - beta


def independent_space(ps):
    """The product space of independent events with probabilities ps: weights and events."""
    points = list(itertools.product([0, 1], repeat=len(ps)))
    w = []
    for pt in points:
        x = F(1)
        for bit, p in zip(pt, ps):
            x *= p if bit else 1 - p
        w.append(x)
    return w, [{k for k, pt in enumerate(points) if pt[i]} for i in range(len(ps))]


@pytest.mark.parametrize("p,q", [(F(1, 20), F(1, 20)), (F(1, 20), F(1, 60)), (F(4, 5), F(9, 10))])
@pytest.mark.parametrize("s,g", list(itertools.product([1, 2, 3], [1, 2, 3])))
def test_rates_of_independent_and_perfectly_dependent(p, q, s, g):
    """Tables 7 and 8, every row, as probabilities of events (rates_of_independent,
    rates_of_perfectlyDependent)."""
    w, ev = independent_space([q] * s + [p] * g)
    rs, rg, n = ev[:s], ev[s:], len(w)
    assert prob(w, all_rej(rg, n)) == p**g
    assert prob(w, any_rej(rs)) == 1 - (1 - q) ** s
    assert prob(w, ship1(rs, rg, n)) == p**g * (1 - (1 - q) ** s)
    # one common uniform statistic T, tests reject for T > 1 - p and T > 1 - q
    n, w = 60, uniform(60)
    rs, rg = [iv(60 - int(60 * q), 60)] * s, [iv(60 - int(60 * p), 60)] * g
    assert prob(w, all_rej(rg, n)) == p and prob(w, any_rej(rs)) == q
    assert prob(w, ship1(rs, rg, n)) == min(p, q)


@pytest.mark.parametrize("beta", [F(1, 100), F(1, 5), F(1, 2), F(99, 100)])
def test_table_8_guardrail_strictness(beta):
    assert (1 - beta / 1) ** 1 == 1 - beta  # G = 1: equality in both columns
    for g in [2, 3, 10]:
        assert (1 - beta / g) ** g > 1 - beta
        assert (1 - beta) ** g < 1 - beta


def test_sec_3_4():
    assert F(4, 5) ** 10 < F(11, 100)
    assert 0.8**10 == pytest.approx(0.1074, abs=1e-4)


# ---------------------------------------------------------------------------------------------
# Remark A.1 (Table 6), Figure 2, and simulation spot checks


TABLE_6 = {
    0.2: [0.000082, 0.000007, 0.000001, 0.000000, 0.000000],
    0.3: [0.000674, 0.000072, 0.000010, 0.000001, 0.000000],
    0.4: [0.003074, 0.000411, 0.000067, 0.000010, 0.000003],
    0.5: [0.010188, 0.001704, 0.000322, 0.000055, 0.000019],
}


@pytest.mark.parametrize("beta", sorted(TABLE_6))
def test_table_6_reproduced(beta):
    """Reproduced with alpha_+ = 0.1, alpha* = alpha_+/S, alpha_-* = alpha_-/S, beta* = beta,
    i.e. G = D = Q = 0, which the caption does not state."""
    for s, want in zip([2, 5, 10, 20, 30], TABLE_6[beta]):
        theta = Z.inv_cdf(1 - 0.1 / s) + Z.inv_cdf(1 - beta)
        got = (s - 1) * Z.cdf(Z.inv_cdf(beta / s) - theta)
        assert round(got, 6) == pytest.approx(want, abs=1e-12)


def test_figure_2_margin():
    assert Z.inv_cdf(0.95) + Z.inv_cdf(0.99) == pytest.approx(3.9712, abs=1e-4)


def test_simulation_spot_checks():
    assert 1 - 0.95**5 == pytest.approx(0.226, abs=1e-3)  # R_S, no correction, independent
    assert 0.8**5 == pytest.approx(0.328, abs=1e-3)  # R_G without beta correction, independent
    bstar = (0.2 - 0.05) / (0.95 * 6)  # Prop 4.1 with G = 5
    assert (1 - bstar) ** 5 == pytest.approx(0.875, abs=1e-3)  # reported 0.874 to 0.878


def test_simulation_design_is_prop_4_1_not_remark_a_1():
    """Section 5 says the design is Proposition 4.1 with Remark A.1, and later always Proposition
    4.1. The reported R_G (0.874 to 0.878) is Proposition 4.1's."""

    def r_g(phi):
        return (1 - (0.2 - phi) / ((1 - phi) * 6)) ** 5

    assert r_g(0.05) == pytest.approx(0.875, abs=1e-3)
    assert r_g(0.05 * 4 / 14) == pytest.approx(0.853, abs=1e-3)  # Remark A.1
    assert r_g(0.05 * 8 / 14) == pytest.approx(0.861, abs=1e-3)  # Proposition A.1


def test_simulation_only_alpha_level():
    """The text divides alpha by S + G for "Only Alpha"; the reported R_S = 0.049 is alpha/S."""
    assert 1 - (1 - 0.05 / 5) ** 5 == pytest.approx(0.049, abs=5e-4)
    assert 1 - (1 - 0.05 / 10) ** 5 == pytest.approx(0.0248, abs=5e-4)


# ---------------------------------------------------------------------------------------------
# equicorrelated normal statistics: the Block 1 / Block 2 swap and Nyholt's correction


def p_no_rejection(c, m, rho):
    """P(all of m equicorrelated standard normals are <= c), by quadrature over the common part."""
    z = np.linspace(-9, 9, 200_001)
    f = stats.norm.pdf(z) * stats.norm.cdf((c - np.sqrt(rho) * z) / np.sqrt(1 - rho)) ** m
    return float(np.trapezoid(f, z))


def test_blocks_swapped():
    """Tables 3 to 5, no correction. Block 1 is defined as correlated success metrics and
    independent guardrails; its rows show the opposite."""
    c = Z.inv_cdf(0.95)
    r_s_indep, r_s_corr = 1 - 0.95**5, 1 - p_no_rejection(c, 5, 0.99)
    # all guardrails rejected at power 0.8: by symmetry, all of 5 normals below z_{0.8}
    r_g_indep, r_g_corr = 0.8**5, p_no_rejection(Z.inv_cdf(0.8), 5, 0.99)
    block1, block2 = (0.228, 0.765), (0.062, 0.329)  # status quo table: (R_S, R_G)
    assert (r_s_indep, r_g_corr) == pytest.approx(block1, abs=3e-3)
    assert (r_s_corr, r_g_indep) == pytest.approx(block2, abs=3e-3)


def test_nyholt_familywise_error():
    """Appendix D: alpha/M_E at S = 5 and correlation 0.99 gives familywise error 0.058 > 0.05."""
    m, rho = 5, 0.99
    lam = np.linalg.eigvalsh((1 - rho) * np.eye(m) + rho * np.ones((m, m)))
    m_e = 1 + (m - 1) * (1 - np.var(lam, ddof=1) / m)
    assert m_e == pytest.approx(1.0796, abs=1e-4)
    fwer = 1 - p_no_rejection(Z.inv_cdf(1 - 0.05 / m_e), m, rho)
    assert fwer == pytest.approx(0.0582, abs=2e-4)  # the paper's tables: 0.059 and 0.058
    assert 1 - p_no_rejection(Z.inv_cdf(1 - 0.05 / m), m, rho) < 0.05  # Bonferroni


def test_nyholt_covariance_units():
    """With a covariance matrix, as printed, the count changes with the metrics' units."""

    def count(sigma):
        lam = np.linalg.eigvalsh(sigma)
        return 1 + (len(lam) - 1) * (1 - np.var(lam, ddof=1) / len(lam))

    assert count(np.eye(3)) == pytest.approx(3)
    assert count(np.diag([1.0, 1.0, 4.0])) == pytest.approx(1.0)


def test_lemma_a_2_printed_region():
    """Lemma A.2. The z-test of non-inferiority rejects T > z_{1-a} - m(nu); its type II error at
    delta = 0 is beta. The printed region T > z_{1-a} has type II error 1 - a there, whatever nu."""
    a, beta = 0.05, 0.2
    m = Z.inv_cdf(1 - a) + Z.inv_cdf(1 - beta)  # margin giving power 1 - beta at delta = 0
    assert Z.cdf(Z.inv_cdf(1 - a) - m) == pytest.approx(beta)
    assert Z.cdf(Z.inv_cdf(1 - a)) == pytest.approx(1 - a)


def test_brute_force_small_spaces():
    """On every pair of events over 3 equally likely atoms, the IU type I and UI power bounds hold."""
    n, w = 3, uniform(3)
    subsets = [set(c) for r in range(n + 1) for c in itertools.combinations(range(n), r)]
    for a, b in itertools.product(subsets, repeat=2):
        assert prob(w, a & b) <= min(prob(w, a), prob(w, b))
        assert prob(w, a | b) >= max(prob(w, a), prob(w, b))
        assert prob(w, a & b) >= prob(w, a) + prob(w, b) - 1


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
