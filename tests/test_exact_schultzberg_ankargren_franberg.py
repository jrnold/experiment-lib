# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-arithmetic mirror of `ExperimentLib/Papers/SchultzbergAnkargrenFranberg/`.

Schultzberg, Ankargren & Frånberg, "Risk-aware product decisions in A/B tests with multiple
metrics" (arXiv:2402.11609v1). Tests are rejection events on a finite probability space with
rational atom weights (`fractions.Fraction`), as in the Lean files: `any_rej` is Definition 3.1,
`all_rej` Definition 3.2, `ship1` Decision Rule 1 and `ship2` Decision Rule 2. The normal-theory
checks (Remark A.1's Table 6, Figure 2, the simulation spot checks and the normal realization of
the counterexamples) use floating point.
"""

import itertools
import random
from fractions import Fraction as F
from statistics import NormalDist

import pytest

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


def test_sec_3_3():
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
