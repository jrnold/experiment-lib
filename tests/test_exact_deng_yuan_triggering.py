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

Lean names (finite population, `Trigger.lean`): `cupedBasic_var`, `cupedBasic_lt_iff`, `cuped_E`,
`cuped_mse`, `trg_var`, `cuped_var_pointMass`, `itt_eq_trig`, `itt_eq_dilute`, `soft_both`,
`WeakPI`, `wPred`, `E_comp_mul`, `E_wPred`, `augPop`, `augPop_pred`, `augPop_wPred_eq_zero`,
`augPop_scale`, `propensity_odds`, `augPop_const_mul_wPred_eq_zero`, `total_variance`, `augHT`,
`E_augHT`, `trgHT_E`, `trgHT_unbiased`. The aliases in `Paper.lean` are the same identities on any
probability space (`General.lean`, `Balancing.lean`). `balancing_increases_reduction`
(`Optimality.lean`) is the counterexample to Section 3.1.

Checked here and not in Lean: the self-normalized augmentation (3) has nonzero mean at finite
sample sizes; the first-order comparisons for Section 3.1 (a coarser true score beats a finer one
under strong ignorability; an estimated score beats the true one), with one seeded simulation of
the second; and the effect of the weights that Study 1 prints.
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


# ---------------------------------------------------------------------------- Section 3.1


def moments(dist, d, a):
    """(E a, cov(d, a), var a, cov^2 / var a)."""
    c, v = cov(dist, d, a), var(dist, a)
    return E(dist, a), c, v, c**2 / v


def aug_ratio(w):
    """Eq. (3) as printed on a sample `(treated, control)`; a ratio 0/0 is read as 0, as in Lean."""

    def f(s):
        n0 = sum(comp(u) for u in s[0])
        t = F(sum(comp(u) * Y1_(u) for u in s[0])) / n0 if n0 else F(0)
        return t - sum(w(u) * Y0_(u) for u in s[1]) / sum(w(u) for u in s[1])

    return f


def test_additional_balancing_can_increase_the_reduction():
    """`balancing_increases_reduction`: eq. (3) as printed, four equally likely users, two users
    per arm. Assumption 1 holds without covariates and given X."""
    q = F(1, 4)
    pop = [
        (q, (0, 0, F(0), F(0))),
        (q, (1, 0, F(0), F(1))),
        (q, (0, 1, F(1), F(1))),
        (q, (0, 1, F(-1), F(-1))),
    ]
    # Every conditional mean of Y0 given (S, X) or S is zero.
    for s in (0, 1):
        assert E(pop, lambda u: (S_(u) == s) * Y0_(u)) == 0
        for x in (0, 1):
            assert E(pop, lambda u: (S_(u) == s) * (X_(u) == x) * Y0_(u)) == 0
    coarse, fine = w_pred(pop, key=lambda u: 0), w_pred(pop)
    assert {coarse(u) for _, u in pop} == {F(3, 4)}
    assert [fine(u) for _, u in pop] == [F(1, 2), F(1, 2), 1, 1]
    sample = arms(pop, 2, 2)
    delta = lambda s: F(sum(Y1_(u) for u in s[0])) / 2 - F(sum(Y0_(u) for u in s[1])) / 2
    assert E(sample, delta) == F(1, 4) and var(sample, delta) == F(19, 32)
    assert moments(sample, delta, aug_ratio(coarse)) == (0, F(9, 16), F(11, 16), F(81, 176))
    assert moments(sample, delta, aug_ratio(fine)) == (0, F(29, 48), F(113, 144), F(841, 1808))
    assert F(841, 1808) > F(81, 176)
    # The ordering does not come from reading 0/0 as 0: it also holds given that (3) is defined.
    ok = [(p, s) for p, s in sample if any(comp(u) for u in s[0])]
    p_ok = sum(p for p, _ in ok)
    assert p_ok == F(15, 16)
    ok = [(p / p_ok, s) for p, s in ok]
    m_c, m_f = moments(ok, delta, aug_ratio(coarse)), moments(ok, delta, aug_ratio(fine))
    assert m_c[0] == m_f[0] == 0
    assert m_f[3] > m_c[3]


def ht_reduction(pop, w, nt, nc):
    """cov^2/var for the unnormalized augmentation, exact at any sample sizes, and its mean."""
    a = lambda u: comp(u) * Y1_(u)
    b = lambda u: w(u) * Y0_(u)
    c = cov(pop, Y1_, a) / nt + cov(pop, Y0_, b) / nc
    v = var(pop, a) / nt + var(pop, b) / nc
    return E(pop, a) - E(pop, b), c**2 / v


def test_additional_balancing_unnormalized_with_overlap():
    """The same failure for the unnormalized augmentation, with 0 < P(S = 0 | x) < 1."""
    pop = []
    for x, p0, a in ((0, F(1, 10), 1), (1, F(9, 10), 3)):
        for s, ps in ((0, p0), (1, 1 - p0)):
            for y in (F(a), F(-a)):
                pop.append((F(1, 4) * ps, (s, x, y, y)))
    assert sum(p for p, _ in pop) == 1
    coarse, fine = w_pred(pop, key=lambda u: 0), w_pred(pop)
    assert ht_reduction(pop, coarse, 10, 10) == (0, F(2178, 2675))
    assert ht_reduction(pop, fine, 10, 10) == (0, F(3362, 3875))
    assert F(3362, 3875) > F(2178, 2675)
    # E[Y0] = 0 and E[Y0 | S = 0] = 0, so this ratio is also the first-order one for eq. (3).
    assert E(pop, Y0_) == E(pop, lambda u: comp(u) * Y0_(u)) == 0


# X is 0 or 1 with probability 1/2, P(S = 0 | X) = 1/5 or 4/5, and Y0 = Y1 = m(X) +- 1 with
# m = 0 or 4, independent of S given X (strong principal ignorability).
W_C = {0: F(1, 5), 1: F(4, 5)}
M_C = {0: F(0), 1: F(4)}


def pop_c():
    return [
        (F(1, 4) * (W_C[x] if s == 0 else 1 - W_C[x]), (s, x, M_C[x] + e, M_C[x] + e))
        for x in (0, 1)
        for s in (0, 1)
        for e in (-1, 1)
    ]


def test_estimated_score_beats_true_score_to_first_order():
    """Eq. (3), delta method. Estimating P(S = 0 | X) by the treated fractions leaves the covariance
    with Delta(Y) unchanged and lowers the variance of the augmentation."""
    pop = pop_c()
    p0 = E(pop, comp)
    mu0 = E(pop, lambda u: comp(u) * Y0_(u)) / p0
    w = w_pred(pop)
    assert aug_pop(pop, w) == 0
    t_true = lambda u: comp(u) * (Y1_(u) - mu0) / p0
    t_est = lambda u: t_true(u) - (comp(u) - w(u)) * (M_C[X_(u)] - mu0) / p0
    c = lambda u: w(u) * (Y0_(u) - mu0) / p0
    red = {}
    for name, t in (("true", t_true), ("estimated", t_est)):
        k = cov(pop, t, Y1_) + cov(pop, c, Y0_)
        v = var(pop, t) + var(pop, c)
        red[name] = (k, v)
    assert red["true"] == (F(178, 25), F(6324, 625))
    assert red["estimated"] == (F(178, 25), F(4148, 625))


def test_estimated_score_beats_true_score_by_simulation():
    """Eq. (3) with 2,000 users per arm, 40,000 replications. n cov^2/var is near 5.01 with the true
    score and 7.64 with the estimated one."""
    np = pytest.importorskip("numpy")
    rng = np.random.default_rng(20261223)
    n, reps = 2000, 40000
    cells = pop_c()
    p = np.array([float(q) for q, _ in cells])
    s = np.array([S_(u) for _, u in cells])
    x = np.array([X_(u) for _, u in cells])
    y = np.array([float(Y0_(u)) for _, u in cells])
    nt, nc = rng.multinomial(n, p, reps), rng.multinomial(n, p, reps)
    delta = (nt @ y - nc @ y) / n
    treated = (nt @ ((1 - s) * y)) / (nt @ (1 - s))

    def control(w0, w1):
        c0, c1 = nc[:, x == 0], nc[:, x == 1]
        num = w0 * (c0 @ y[x == 0]) + w1 * (c1 @ y[x == 1])
        return num / (w0 * c0.sum(1) + w1 * c1.sum(1))

    est = [(nt @ ((1 - s) * (x == k))) / (nt @ (x == k)) for k in (0, 1)]
    out = []
    for w0, w1 in ((0.2, 0.8), est):
        aug = treated - control(w0, w1)
        assert abs(aug.mean()) < 5 * aug.std() / reps**0.5 + 2e-3
        out.append(n * np.cov(delta, aug)[0, 1] ** 2 / aug.var())
    assert abs(out[0] - 5.01) < 0.25
    assert abs(out[1] - 7.64) < 0.25


def test_study_1_weights_estimate_the_wrong_mean():
    """Study 1 prints w = P(S = 1 | X). The control term of (3) then has population value
    E[Y0 | S = 1], not E[Y0 | S = 0], and the augmentation is not mean zero."""
    pop = pop_c()
    w = w_pred(pop)
    wrong = lambda u: 1 - w(u)
    mean = lambda f: E(pop, lambda u: f(u) * Y0_(u)) / E(pop, f)
    assert mean(comp) == mean(w) == F(16, 5)
    assert mean(trig) == mean(wrong) == F(4, 5)
    assert aug_pop(pop, wrong) == F(12, 5)


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
