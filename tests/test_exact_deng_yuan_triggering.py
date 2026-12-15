# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact mirror of `ExperimentLib/Papers/DengYuanTriggering/`.

Deng, Yuan, Kanai & Salama-Manteau (arXiv:2112.13299v3), "Zero to Hero: Exploiting Null Effects
to Achieve Variance Reduction in Experiments with One-sided Triggering". Exact `Fraction`
arithmetic throughout.

A user type is `(S, X, Y0, Y1)`: `S = 1` means the user would trigger if treated. A population is
a list of `(probability, type)`. Samples are independent draws, enumerated exactly.

Lean names: `cupedBasic_var`, `cupedBasic_lt_iff`, `cuped_E`, `cuped_mse`, `trg_var`,
`cuped_var_pointMass`, `itt_eq_trig`, `itt_eq_dilute`, `soft_both`, `WeakPI`, `wPred`,
`E_comp_mul`, `E_wPred`, `augPop`, `augPop_pred`, `augPop_wPred_eq_zero`, `augPop_scale`,
`propensity_odds`, `augPop_const_mul_wPred_eq_zero`, `total_variance`, `augHT`, `E_augHT`, `trgHT_E`,
`trgHT_unbiased`.

Checked here and not in Lean: the self-normalized augmentation (3) has nonzero mean at finite
sample sizes, and the first-order comparison behind the Section 3.1 claim that the true
triggering probabilities give the largest variance reduction.
"""

from __future__ import annotations

import random
from fractions import Fraction as F
from itertools import product

import pytest


def E(dist, f):
    return sum(p * f(u) for p, u in dist)


def var(dist, f):
    m = E(dist, f)
    return E(dist, lambda u: (f(u) - m) ** 2)


def cov(dist, f, g):
    mf, mg = E(dist, f), E(dist, g)
    return E(dist, lambda u: (f(u) - mf) * (g(u) - mg))


def iid(dist, n):
    out = []
    for combo in product(dist, repeat=n):
        p = F(1)
        for q, _ in combo:
            p *= q
        out.append((p, tuple(u for _, u in combo)))
    return out


S_ = lambda u: u[0]
X_ = lambda u: u[1]
Y0_ = lambda u: u[2]
Y1_ = lambda u: u[3]
comp = lambda u: 1 - u[0]
trig = lambda u: u[0]


def w_pred(pop, key=X_):
    """w(x) = P(S = 0 | X = x), as a function of the user type."""
    num, den = {}, {}
    for p, u in pop:
        num[key(u)] = num.get(key(u), F(0)) + p * comp(u)
        den[key(u)] = den.get(key(u), F(0)) + p
    table = {k: num[k] / den[k] for k in den if den[k] != 0}
    return lambda u: table[key(u)]


def aug_pop(pop, w):
    """Population value of eq. (3)."""
    return E(pop, lambda u: comp(u) * Y1_(u)) / E(pop, comp) - E(
        pop, lambda u: w(u) * Y0_(u)
    ) / E(pop, w)


def make_pop(seed, exclusion=True, weak_pi=True):
    """A population on three covariate values. Under `weak_pi`, the mean of Y0 given (S, X)
    does not depend on S, but its distribution does (weak, not strong, ignorability)."""
    rng = random.Random(seed)
    pop = []
    px = [F(rng.randint(1, 4)) for _ in range(3)]
    tot = sum(px)
    for x in range(3):
        ps1 = F(rng.randint(1, 4), 5)
        m = F(rng.randint(-3, 3))
        for s in (0, 1):
            ps = ps1 if s == 1 else 1 - ps1
            spread = F(rng.randint(1, 3))
            shift = F(0) if weak_pi else F(2 * s - 1)
            for sign in (-1, 1):
                y0 = m + shift + sign * spread
                eff = F(rng.randint(1, 3)) if (s == 1 or not exclusion) else F(0)
                pop.append((px[x] / tot * ps / 2, (s, x, y0, y0 + eff)))
    assert sum(p for p, _ in pop) == 1
    return pop


# ---------------------------------------------------------------------------- Section 2


@pytest.mark.parametrize("seed", range(6))
def test_cuped_identities(seed):
    rng = random.Random(seed)
    D = [(F(rng.randint(1, 4)), (F(rng.randint(-3, 3)), F(rng.randint(-3, 3)))) for _ in range(5)]
    tot = sum(p for p, _ in D)
    D = [(p / tot, u) for p, u in D]
    t = lambda u: u[0]
    t0 = lambda u: u[1]
    theta = F(rng.randint(-3, 3), 2)
    # cupedBasic_var, cupedBasic_lt_iff
    vb = var(D, lambda u: t(u) - t0(u))
    assert vb == var(D, t) + var(D, t0) - 2 * cov(D, t, t0)
    assert (vb < var(D, t)) == (var(D, t0) < 2 * cov(D, t, t0))
    # cuped_E, cuped_mse
    est = lambda u: t(u) - theta * t0(u)
    assert E(D, est) == E(D, t) - theta * E(D, t0)
    tau = E(D, t)
    assert E(D, lambda u: (est(u) - tau) ** 2) == var(D, est) + (theta * E(D, t0)) ** 2
    # trg_var (eq. (5)) and optimality
    if var(D, t0) > 0:
        ts = cov(D, t, t0) / var(D, t0)
        vopt = var(D, lambda u: t(u) - ts * t0(u))
        assert vopt == var(D, t) - cov(D, t, t0) ** 2 / var(D, t0)
        assert vopt <= var(D, est)
    # cuped_var_pointMass
    assert var(D, lambda u: t(u) - theta * 0) == var(D, t)


# ---------------------------------------------------------------------------- Section 1


@pytest.mark.parametrize("seed", range(5))
def test_itt_trigger_dilute(seed):
    pop = make_pop(seed)
    itt = E(pop, Y1_) - E(pop, Y0_)
    trig_part = E(pop, lambda u: trig(u) * (Y1_(u) - Y0_(u)))
    assert itt == trig_part  # itt_eq_trig
    rate = E(pop, trig)
    assert itt == rate * (trig_part / rate)  # itt_eq_dilute
    # Without the exclusion restriction the identity fails.
    bad = make_pop(seed, exclusion=False)
    assert E(bad, Y1_) - E(bad, Y0_) != E(bad, lambda u: trig(u) * (Y1_(u) - Y0_(u)))


# ---------------------------------------------------------------------------- Theorem 1


@pytest.mark.parametrize("seed", range(8))
def test_theorem_1_population(seed):
    pop = make_pop(seed)
    w = w_pred(pop)
    assert E(pop, lambda u: comp(u) * Y0_(u)) == E(pop, lambda u: w(u) * Y0_(u))  # E_comp_mul
    assert E(pop, w) == E(pop, comp)  # E_wPred
    assert aug_pop(pop, w) == 0  # augPop_wPred_eq_zero


def test_populations_are_only_weakly_ignorable():
    """The identity needs equal conditional means only: in these populations the second moment
    of Y0 given X differs by S, so strong ignorability fails."""
    gaps = []
    for seed in range(8):
        pop = make_pop(seed)
        w = w_pred(pop)
        gaps.append(
            E(pop, lambda u: comp(u) * Y0_(u) ** 2) - E(pop, lambda u: w(u) * Y0_(u) ** 2)
        )
    assert any(g != 0 for g in gaps)


@pytest.mark.parametrize("seed", range(5))
def test_theorem_1_needs_exclusion(seed):
    pop = make_pop(seed, exclusion=False)
    w = w_pred(pop)
    val = aug_pop(pop, w)
    assert val == E(pop, lambda u: comp(u) * (Y1_(u) - Y0_(u))) / E(pop, comp)  # augPop_pred
    assert val > 0


@pytest.mark.parametrize("seed", range(5))
def test_theorem_1_needs_ignorability(seed):
    pop = make_pop(seed, weak_pi=False)
    w = w_pred(pop)
    assert E(pop, lambda u: comp(u) * Y0_(u)) != E(pop, lambda u: w(u) * Y0_(u))
    assert aug_pop(pop, w) != 0


@pytest.mark.parametrize("seed", range(5))
def test_balancing_weights_are_proportional(seed):
    pop = make_pop(seed)
    w = w_pred(pop)
    pi = F(random.Random(seed).randint(1, 8), 9)
    # Joint law of (Z, user): Z independent of the user. T0 = {Z = 1, S = 0}, C = {Z = 0}.
    for x in range(3):
        a = E(pop, lambda u: comp(u) * (X_(u) == x))  # P(S = 0, X = x)
        b = E(pop, lambda u: F(X_(u) == x))  # P(X = x)
        p_t0 = pi * a
        p_c = (1 - pi) * b
        e = p_t0 / (p_t0 + p_c)  # P(T0 | X = x, T0 or C)
        assert e == pi * a / (pi * a + (1 - pi) * b)
        assert e / (1 - e) == pi / (1 - pi) * (a / b)  # propensity_odds
        assert a / b == w((0, x, 0, 0))
    odds = lambda u: pi / (1 - pi) * w(u)
    assert aug_pop(pop, odds) == aug_pop(pop, w) == 0  # augPop_scale, augPop_const_mul_wPred_eq_zero


@pytest.mark.parametrize("seed", range(5))
def test_soft_weights_on_both_arms(seed):
    pop = make_pop(seed)
    w = w_pred(pop)
    lhs = E(pop, lambda u: w(u) * Y1_(u)) - E(pop, lambda u: w(u) * Y0_(u))
    assert lhs == E(pop, lambda u: w(u) * trig(u) * (Y1_(u) - Y0_(u)))  # soft_both
    assert lhs > 0  # carries the triggered users' effect


@pytest.mark.parametrize("seed", range(5))
def test_total_variance(seed):
    pop = make_pop(seed)
    num, den = {}, {}
    for p, u in pop:
        num[X_(u)] = num.get(X_(u), F(0)) + p * Y0_(u)
        den[X_(u)] = den.get(X_(u), F(0)) + p
    m = lambda u: num[X_(u)] / den[X_(u)]
    assert var(pop, Y0_) == var(pop, m) + E(pop, lambda u: (Y0_(u) - m(u)) ** 2)


# ---------------------------------------------------------------------------- finite samples


def small_pop():
    """Four user types; weak principal ignorability holds given X."""
    return [
        (F(1, 4), (0, 0, F(0), F(0))),
        (F(1, 4), (1, 0, F(0), F(3))),
        (F(1, 8), (0, 1, F(4), F(4))),
        (F(3, 8), (1, 1, F(4), F(5))),
    ]


def arms(pop, nt, nc):
    return [(p * q, (a, b)) for p, a in iid(pop, nt) for q, b in iid(pop, nc)]


@pytest.mark.parametrize("nt,nc", [(1, 1), (2, 1), (1, 2), (2, 2), (3, 2)])
def test_unnormalized_augmentation_is_exactly_mean_zero(nt, nc):
    pop = small_pop()
    w = w_pred(pop)
    assert aug_pop(pop, w) == 0
    sample = arms(pop, nt, nc)
    delta = lambda s: sum(Y1_(u) for u in s[0]) / nt - sum(Y0_(u) for u in s[1]) / nc
    aug = lambda s: sum(comp(u) * Y1_(u) for u in s[0]) / nt - sum(
        w(u) * Y0_(u) for u in s[1]
    ) / nc
    itt = E(pop, Y1_) - E(pop, Y0_)
    assert E(sample, aug) == 0  # E_augHT
    assert E(sample, delta) == itt
    for theta in (F(-1), F(1, 2), F(3)):
        assert E(sample, lambda s: delta(s) - theta * aug(s)) == itt  # trgHT_unbiased
    # trg_var on the sample space (eq. (5)).
    ts = cov(sample, delta, aug) / var(sample, aug)
    vopt = var(sample, lambda s: delta(s) - ts * aug(s))
    assert vopt == var(sample, delta) - cov(sample, delta, aug) ** 2 / var(sample, aug)
    assert vopt < var(sample, delta)
    # trgHT_E with a wrong weight: the bias is -theta (E[comp Y1] - E[w Y0]).
    w_bad = lambda u: F(1, 2)
    aug_bad = lambda s: sum(comp(u) * Y1_(u) for u in s[0]) / nt - sum(
        w_bad(u) * Y0_(u) for u in s[1]
    ) / nc
    gap = E(pop, lambda u: comp(u) * Y1_(u)) - E(pop, lambda u: w_bad(u) * Y0_(u))
    assert gap != 0
    assert E(sample, lambda s: delta(s) - 2 * aug_bad(s)) == itt - 2 * gap


def test_self_normalized_augmentation_is_only_asymptotically_mean_zero():
    """Eq. (3) as printed is a difference of two ratios. Its population value is zero, but its
    mean at a finite sample size is not: the control ratio is biased, and the treatment ratio
    is undefined when no treated user is in the trigger-complement."""
    pop = small_pop()
    w = w_pred(pop)
    assert aug_pop(pop, w) == 0
    mu0 = E(pop, lambda u: comp(u) * Y0_(u)) / E(pop, comp)  # E[Y0 | S = 0]
    biases = []
    for n in (1, 2, 3, 4, 5):
        sample = iid(pop, n)
        # Treatment ratio: conditional on at least one S = 0 user it is exactly unbiased.
        ok = [(p, s) for p, s in sample if any(comp(u) for u in s)]
        p_ok = sum(p for p, _ in ok)
        assert p_ok < 1  # undefined with positive probability
        t_mean = sum(
            p * sum(comp(u) * Y1_(u) for u in s) / sum(comp(u) for u in s) for p, s in ok
        ) / p_ok
        assert t_mean == mu0
        # Control ratio: always defined (w > 0), biased at every finite n.
        c_mean = E(sample, lambda s: sum(w(u) * Y0_(u) for u in s) / sum(w(u) for u in s))
        biases.append(t_mean - c_mean)
    assert all(b != 0 for b in biases)
    assert all(abs(biases[i + 1]) < abs(biases[i]) for i in range(len(biases) - 1))


def test_true_score_beats_finer_score_to_first_order():
    """Section 3.1 claims the true triggering probabilities give the largest variance reduction
    and further balancing lessens it. To first order, the reduction is
    (a + A(w)/nc)^2 / (b + V(w)/nc) with A(w) = E[w (Y0 - mu0)^2], V(w) = E[w^2 (Y0 - mu0)^2],
    and a, b from the treatment arm. Under strong ignorability given X and given the finer
    X' = (X, X2), A is the same and V is larger for the finer score."""
    pop = []
    for x in (0, 1):
        for x2 in (0, 1):
            ps0 = {(0, 0): F(1, 5), (0, 1): F(4, 5), (1, 0): F(1, 2), (1, 1): F(9, 10)}[(x, x2)]
            for s in (0, 1):
                ps = ps0 if s == 0 else 1 - ps0
                for y in (F(x), F(x + 3)):  # Y0 depends on X only, independent of (S, X2)
                    pop.append((F(1, 4) * ps * F(1, 2), (s, (x, x2), y, y + s)))
    assert sum(p for p, _ in pop) == 1
    w = w_pred(pop, key=lambda u: u[1][0])  # true score given X
    wf = w_pred(pop, key=lambda u: u[1])  # finer score given (X, X2)
    assert aug_pop(pop, w) == 0 and aug_pop(pop, wf) == 0
    mu0 = E(pop, lambda u: comp(u) * Y0_(u)) / E(pop, comp)
    h = lambda u: (Y0_(u) - mu0) ** 2
    A = E(pop, lambda u: w(u) * h(u))
    Af = E(pop, lambda u: wf(u) * h(u))
    V = E(pop, lambda u: w(u) ** 2 * h(u))
    Vf = E(pop, lambda u: wf(u) ** 2 * h(u))
    assert A == Af == E(pop, lambda u: comp(u) * h(u))
    assert V < Vf
    nt, nc = 3, 2
    a = cov(pop, Y1_, lambda u: comp(u) * (Y1_(u) - mu0)) / nt
    b = var(pop, lambda u: comp(u) * (Y1_(u) - mu0)) / nt
    red = (a + A / nc) ** 2 / (b + V / nc)
    red_f = (a + Af / nc) ** 2 / (b + Vf / nc)
    assert red > red_f


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
