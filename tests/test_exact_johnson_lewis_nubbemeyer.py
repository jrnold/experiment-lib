# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "mpmath"]
# ///
"""Exact mirror of `ExperimentLib/Papers/JohnsonLewisNubbemeyer/`.

Johnson, Lewis and Nubbemeyer, "Ghost Ads: Improving the Economics of Measuring Online Ad
Effectiveness" (SSRN 2620078, January 12, 2017). Identification results are checked on random
finite joint distributions with exact `Fraction` weights; Lemma 2 on its variance formulas and
on an explicit sample; the counterexample to the pairwise reading of A3 exactly; footnote 7 with
mpmath; and the Section 5.3 cost arithmetic.
"""

import itertools
import random
from fractions import Fraction as F

import mpmath
import pytest

# ---------------------------------------------------------------------------
# Finite probability spaces: a list of (weight, atom dict).


def prob(atoms, cond):
    return sum(w for w, a in atoms if cond(a))


def mean(atoms, f, cond):
    p = prob(atoms, cond)
    assert p != 0
    return sum(w * f(a) for w, a in atoms if cond(a)) / p


def rand_frac(rng, lo=-5, hi=5, den=7):
    return F(rng.randint(lo * den, hi * den), den)


def random_population(rng, n_types, extra_bools):
    """Random distribution over unit types; each type has outcomes and Boolean covariates."""
    weights = [F(rng.randint(1, 9)) for _ in range(n_types)]
    total = sum(weights)
    types = []
    for w in weights:
        t = {"Y1": rand_frac(rng), "Y0": rand_frac(rng), "YP": rand_frac(rng)}
        for b in extra_bools:
            t[b] = rng.random() < 0.5
        types.append((w / total, t))
    return types


def with_assignment(types, tau):
    """Product with an independent assignment Z (True = treatment) with Pr[Z] = tau."""
    atoms = []
    for w, t in types:
        for z, pz in ((True, tau), (False, 1 - tau)):
            a = dict(t)
            a["Z"] = z
            atoms.append((w * pz, a))
    return atoms


def outcome(a):
    """Realized outcome in the T/C design: Y(1) if exposed (Z and D(T)), else Y(0)."""
    return a["Y1"] if (a["Z"] and a["DT"]) else a["Y0"]


def nonempty(atoms, conds):
    return all(prob(atoms, c) > 0 for c in conds)


SEEDS = range(40)

# ---------------------------------------------------------------------------
# Display on p. 9, equations (2) to (4)


@pytest.mark.parametrize("seed", SEEDS)
def test_display_p9_eq3_eq4(seed):
    rng = random.Random(seed)
    types = random_population(rng, 6, ["DT", "xi"])
    # exposure requires eligibility: D(T) = 1 implies xi = 1
    for _, t in types:
        if t["DT"]:
            t["xi"] = True
    atoms = with_assignment(types, F(rng.randint(1, 9), 10))
    exposed = lambda a: a["Z"] and a["DT"]
    if not nonempty(atoms, [exposed, lambda a: not a["Z"] and a["DT"]]):
        pytest.skip("empty cell")
    atet = mean(atoms, lambda a: a["Y1"] - a["Y0"], exposed)
    # display p. 9
    rhs = mean(atoms, lambda a: a["Y1"], exposed) - mean(
        atoms, lambda a: a["Y0"], lambda a: not a["Z"] and a["DT"]
    )
    assert atet == rhs
    # equation (4): ghost-ad control group is {Z = C, D(T) = 1}; observed outcome is Y(0)
    ghost = mean(atoms, outcome, exposed) - mean(
        atoms, outcome, lambda a: not a["Z"] and a["DT"]
    )
    assert atet == ghost
    # equations (2) and (3)
    itt = mean(atoms, outcome, lambda a: a["Z"] and a["xi"]) - mean(
        atoms, outcome, lambda a: not a["Z"] and a["xi"]
    )
    alpha = prob(atoms, lambda a: a["Z"] and a["xi"] and a["DT"]) / prob(
        atoms, lambda a: a["Z"] and a["xi"]
    )
    assert atet == itt / alpha


# ---------------------------------------------------------------------------
# Lemma 1 and the PSA bias (Section 3.1.3)


def outcome_placebo(a):
    if a["Z"]:
        return a["Y1"] if a["DT"] else a["Y0"]
    return a["YP"] if a["DP"] else a["Y0"]


@pytest.mark.parametrize("seed", SEEDS)
def test_lemma_1_and_psa_bias(seed):
    rng = random.Random(1000 + seed)
    types = random_population(rng, 6, ["DT"])
    for _, t in types:
        t["DP"] = t["DT"]  # A1: perfect blind
    atoms = with_assignment(types, F(rng.randint(1, 9), 10))
    exposed = lambda a: a["Z"] and a["DT"]
    placebo = lambda a: not a["Z"] and a["DP"]
    if not nonempty(atoms, [exposed, placebo]):
        pytest.skip("empty cell")
    atet = mean(atoms, lambda a: a["Y1"] - a["Y0"], exposed)
    contrast = mean(atoms, outcome_placebo, exposed) - mean(atoms, outcome_placebo, placebo)
    bias = mean(atoms, lambda a: a["YP"] - a["Y0"], lambda a: a["DT"])
    assert contrast == atet - bias
    assert (contrast < atet) == (bias > 0)
    # Lemma 1: with A2 (Y(P) = Y(0)) the contrast is the ATET
    for _, a in atoms:
        a["YP"] = a["Y0"]
    contrast = mean(atoms, outcome_placebo, exposed) - mean(atoms, outcome_placebo, placebo)
    assert contrast == atet


# ---------------------------------------------------------------------------
# Lemmas 3 and 4


def lemma_3_4_sides(atoms):
    exposed = lambda a: a["Z"] and a["DT"]
    atet = mean(atoms, lambda a: a["Y1"] - a["Y0"], exposed)

    def late(b):
        return mean(atoms, outcome, lambda a: exposed(a) and a["Dh"] == b) - mean(
            atoms, lambda a: a["Y0"], lambda a: not a["Z"] and a["DT"] and a["Dh"] == b
        )

    q = prob(atoms, lambda a: exposed(a) and a["Dh"]) / prob(atoms, exposed)
    lemma3_rhs = late(True) * q + late(False) * (1 - q)
    num = mean(atoms, outcome, lambda a: a["Z"] and a["Dh"]) - mean(
        atoms, outcome, lambda a: not a["Z"] and a["Dh"]
    )
    den = prob(atoms, lambda a: a["Z"] and a["Dh"] and a["DT"]) / prob(
        atoms, lambda a: a["Z"] and a["Dh"]
    )
    return atet, lemma3_rhs, late(True), num / den


@pytest.mark.parametrize("seed", SEEDS)
def test_lemma_3_4_joint_independence(seed):
    rng = random.Random(2000 + seed)
    types = random_population(rng, 8, ["DT", "Dh"])
    atoms = with_assignment(types, F(rng.randint(1, 9), 10))
    cells = [
        lambda a, z=z, b=b: a["Z"] == z and a["DT"] and a["Dh"] == b
        for z in (True, False)
        for b in (True, False)
    ]
    if not nonempty(atoms, cells):
        pytest.skip("empty cell")
    atet, rhs3, late_pga, rhs5 = lemma_3_4_sides(atoms)
    assert atet == rhs3
    assert late_pga == rhs5


def test_lemma_3_4_fail_under_pairwise_a3():
    """Finding 1: Z independent of D-hat and of (Y(1), Y(0), D(T)), but not jointly."""
    atoms = []
    for z, a_, v, u in itertools.product((0, 1), repeat=4):
        dh = (z ^ a_) if u == 0 else v
        atoms.append(
            (F(1, 16), {"Z": bool(z), "DT": bool(a_), "Y1": F(v), "Y0": F(v), "Dh": bool(dh)})
        )
    # pairwise independence of Z and D-hat
    for z, b in itertools.product((True, False), repeat=2):
        assert prob(atoms, lambda a: a["Z"] == z and a["Dh"] == b) == prob(
            atoms, lambda a: a["Z"] == z
        ) * prob(atoms, lambda a: a["Dh"] == b)
    # Z independent of (Y(1), Y(0), D(T))
    for z, d, v in itertools.product((True, False), (True, False), (0, 1)):
        assert prob(
            atoms, lambda a: a["Z"] == z and a["DT"] == d and a["Y0"] == v
        ) == prob(atoms, lambda a: a["Z"] == z) * prob(
            atoms, lambda a: a["DT"] == d and a["Y0"] == v
        )
    # but not jointly independent of (D(T), D-hat)
    assert prob(atoms, lambda a: a["Z"] and a["DT"] and a["Dh"]) != prob(
        atoms, lambda a: a["Z"]
    ) * prob(atoms, lambda a: a["DT"] and a["Dh"])
    atet, rhs3, late_pga, rhs5 = lemma_3_4_sides(atoms)
    assert atet == 0
    assert rhs3 == F(1, 3)
    assert late_pga == F(1, 3)
    assert rhs5 == 0


# ---------------------------------------------------------------------------
# Lemma 2


def var_itt1(s2, alpha, tau, n):
    return (alpha * s2[1, 1] + (1 - alpha) * s2[1, 0]) / (tau * n) + (
        alpha * s2[0, 1] + (1 - alpha) * s2[0, 0]
    ) / ((1 - tau) * n)


def var_itt2(s2, alpha, tau, n):
    return s2[1, 1] / (alpha * tau * n) + s2[0, 1] / (alpha * (1 - tau) * n)


def kappa(s2, tau):
    return ((1 - tau) * s2[1, 0] + tau * s2[0, 0]) / ((1 - tau) * s2[1, 1] + tau * s2[0, 1])


def random_s2(rng):
    return {(z, e): F(rng.randint(1, 30), 7) for z in (0, 1) for e in (0, 1)}


@pytest.mark.parametrize("seed", SEEDS)
def test_lemma_2_explicit_sample(seed):
    """Variance of the estimators as sum of c_i^2 sigma^2 over an explicit sample."""
    rng = random.Random(3000 + seed)
    s2 = random_s2(rng)
    n, tau, alpha = F(40), F(rng.choice([1, 2, 3])) / 4, F(rng.choice([1, 2, 3, 4])) / 5
    counts = {
        (1, 1): alpha * tau * n,
        (1, 0): (1 - alpha) * tau * n,
        (0, 1): alpha * (1 - tau) * n,
        (0, 0): (1 - alpha) * (1 - tau) * n,
    }
    assert all(c.denominator == 1 for c in counts.values())
    units = [k for k, c in counts.items() for _ in range(int(c))]
    n_arm = {z: sum(1 for k in units if k[0] == z) for z in (0, 1)}
    n_cell = {k: sum(1 for u in units if u == k) for k in counts}
    v1 = sum((F(1, n_arm[z])) ** 2 * s2[z, e] for z, e in units)
    v2 = sum((F(1, n_cell[z, 1])) ** 2 * s2[z, e] for z, e in units if e == 1)
    assert v1 == var_itt1(s2, alpha, tau, n)
    assert v2 == var_itt2(s2, alpha, tau, n)
    alpha2 = F(rng.randint(1, 9), 10)
    alpha1 = alpha * alpha2
    ratio = (v1 / alpha1**2) / (v2 / alpha2**2)
    assert ratio == 1 + (1 - alpha) / alpha * kappa(s2, tau)
    if alpha < 1:
        assert v2 / alpha2**2 < v1 / alpha1**2


def test_lemma_2_order():
    s2 = {(1, 1): F(2), (1, 0): F(3), (0, 1): F(5), (0, 0): F(1)}
    tau = F(1, 3)
    k = kappa(s2, tau)
    for m in range(1, 8):
        a = F(1, 10**m)
        ratio = 1 + (1 - a) / a * k
        assert a * ratio == a + (1 - a) * k
        assert abs(a * ratio - k) <= a * (1 + abs(k))


def test_lemma_2_equal_variances():
    s2 = {(z, e): F(4) for z in (0, 1) for e in (0, 1)}
    for a in (F(1, 7), F(1, 2), F(9, 10)):
        assert 1 + (1 - a) / a * kappa(s2, F(1, 4)) == 1 / a


@pytest.mark.parametrize("seed", SEEDS)
def test_lemma_2_iid_between_term(seed):
    """Finding 3: with random stratum counts each draw has the mixture variance."""
    rng = random.Random(4000 + seed)
    s2 = random_s2(rng)
    mu = {(z, e): rand_frac(rng) for z in (0, 1) for e in (0, 1)}
    tau, alpha, n = F(rng.randint(1, 9), 10), F(rng.randint(1, 9), 10), F(100)
    # mixture variance in arm z, from the law of total variance
    mix = {}
    for z in (0, 1):
        m = alpha * mu[z, 1] + (1 - alpha) * mu[z, 0]
        second = alpha * (s2[z, 1] + mu[z, 1] ** 2) + (1 - alpha) * (s2[z, 0] + mu[z, 0] ** 2)
        mix[z] = second - m**2
        delta = mu[z, 1] - mu[z, 0]
        assert mix[z] == alpha * s2[z, 1] + (1 - alpha) * s2[z, 0] + alpha * (1 - alpha) * delta**2
    v1_iid = mix[1] / (tau * n) + mix[0] / ((1 - tau) * n)
    v2 = var_itt2(s2, alpha, tau, n)
    alpha2 = F(rng.randint(1, 9), 10)
    alpha1 = alpha * alpha2
    ratio = (v1_iid / alpha1**2) / (v2 / alpha2**2)
    dT, dC = mu[1, 1] - mu[1, 0], mu[0, 1] - mu[0, 0]
    m_term = (1 - tau) * dT**2 + tau * dC**2
    a1 = (1 - tau) * s2[1, 1] + tau * s2[0, 1]
    assert ratio == 1 + (1 - alpha) / alpha * kappa(s2, tau) + (1 - alpha) * m_term / a1
    assert ratio >= 1 + (1 - alpha) / alpha * kappa(s2, tau)


def test_prob_chain():
    """alpha_1 = alpha * alpha_2 for nested criteria D = 1 => xi_2 = 1 => xi_1 = 1."""
    rng = random.Random(5)
    for _ in range(50):
        p = [F(rng.randint(0, 9)) for _ in range(3)] + [F(rng.randint(1, 9))]
        # cells within {Z = T, xi_1 = 1}: (xi_2 = 0), (xi_2 = 1, D = 0), (xi_2 = 1, D = 1)
        tot = sum(p[:3])
        if tot == 0 or p[1] + p[2] == 0:
            continue
        alpha1 = p[2] / tot
        alpha = (p[1] + p[2]) / tot
        alpha2 = p[2] / (p[1] + p[2])
        assert alpha1 == alpha * alpha2


# ---------------------------------------------------------------------------
# Footnote 7 and Appendix A


def test_footnote_7():
    mpmath.mp.dps = 40
    p = (1 - mpmath.sqrt(mpmath.mpf("0.79"))) / 2
    assert abs(4 * p * (1 - p) - mpmath.mpf("0.21")) < mpmath.mpf(10) ** -35
    assert mpmath.mpf("0.0555") < p < mpmath.mpf("0.0556")
    assert round(float(p) * 100, 1) == 5.6
    # t-statistics agree for any delta, sigma, N
    for delta, sigma, n in ((1, 2, 1000), (mpmath.mpf("0.3"), 5, 12345)):
        lhs = 2 * delta / (sigma / mpmath.sqrt(n * p * (1 - p)))
        rhs = delta / (sigma / mpmath.sqrt(n * mpmath.mpf("0.3") * mpmath.mpf("0.7")))
        assert abs(lhs - rhs) < mpmath.mpf(10) ** -30
    # the bounds used in the Lean proof
    assert F(8888, 10000) ** 2 < F(79, 100) < F(889, 1000) ** 2


@pytest.mark.parametrize("seed", range(20))
def test_appendix_a(seed):
    rng = random.Random(6000 + seed)
    y = [rand_frac(rng) if rng.random() < 0.3 else F(0) for _ in range(rng.randint(1, 30))]
    n = len(y)
    s1, s2 = sum(y), sum(v * v for v in y)
    pop_var = s2 / n - (s1 / n) ** 2
    assert n * pop_var == s2 - s1**2 / n
    assert s2 - s1**2 / n <= s2
    assert s2 == sum(v * v for v in y if v != 0)


# ---------------------------------------------------------------------------
# Section 5.3


def test_section_5_3_costs():
    budget = F(30500)
    # PSAs for the 30% control group: cost rises by 0.3/0.7
    rise = F(3, 10) / F(7, 10)
    assert round(float(rise) * 100) == 43
    assert budget * (1 + rise) == F(305000, 7)
    assert round(float(budget * (1 + rise))) == 43571  # printed "$45,000"
    # 30/70 instead of 70/30: cost falls to 3/7
    saving = 1 - F(3, 7)
    assert round(float(saving) * 100, 1) == 57.1  # printed "58%"
    # 6/94 design with the treatment effect doubled; cost relative to the 70/30 design
    # the paper's 83% counts the doubled spend per treated user: 2 * 0.06 / 0.7
    fall = 1 - 2 * F(6, 100) / F(7, 10)
    assert round(float(fall) * 100) == 83
    assert round(float(budget * 2 * F(6, 100) / F(7, 10))) == 5229  # printed "$5,000"
    p_exact = (1 - mpmath.sqrt(mpmath.mpf("0.79"))) / 2
    assert round(float(1 - 2 * p_exact / mpmath.mpf("0.7")) * 100) == 84
