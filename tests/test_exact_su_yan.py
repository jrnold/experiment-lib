"""Exact checks mirroring ``ExperimentLib/Papers/SuYan``: Su & Yan (2026), "Scalable
Network-Aware Experiment Design for Two-Sided Marketplaces" (arXiv:2606.08923 v1).

Everything uses ``fractions.Fraction`` and full enumeration, except
``test_corrected_estimator_large_sample``, a seeded simulation. Names Ex1 to Ex9 and W2 are the
Lean namespaces. See ``docs/notes/su-yan-proof-check.md``.
"""

import random
from fractions import Fraction as F
from itertools import combinations, product

import pytest

TAUS = [F(1), F(-2), F(5, 3)]


# --- the setting (Setting.lean) --------------------------------------------------------------


def mean(xs):
    xs = list(xs)
    return F(sum(xs)) / len(xs) if xs else F(0)


def ratio(a, b):
    return F(a) / b if b else F(0)


class Real:
    """One realization: weights w, ego labels z, alter labels a, ego set S, baseline y0."""

    def __init__(self, w, z, a, tau=F(1), y0=None, S=None):
        n = len(w)
        S = range(n) if S is None else S
        y0 = [0] * n if y0 is None else y0
        self.T = [i for i in S if z[i]]
        self.C = [i for i in S if not z[i]]
        self.d = [F(sum(r)) for r in w]
        self.nT = [F(sum(x for x, t in zip(r, a) if t)) for r in w]
        self.loss = [F(sum(x for x, t in zip(w[i], a) if t != z[i])) for i in range(n)]
        self.Y = [y0[i] + tau * self.nT[i] for i in range(n)]
        self.tau = tau
        self.naive = self.diff(self.Y)
        self.baseline = self.diff(y0)
        self.contrast = self.diff(self.nT)
        frac = [ratio(t, d) for t, d in zip(self.nT, self.d)]
        self.alphaT = mean(frac[i] for i in self.T)
        self.alphaC = mean(frac[i] for i in self.C)
        self.alpha_gap = self.alphaT - self.alphaC
        self.olrT, self.olrC = self.olr(self.T), self.olr(self.C)
        self.gap = 1 - self.olrT - self.olrC
        self.nbar = mean(self.d[i] for i in S)
        self.dT, self.dC = mean(self.d[i] for i in self.T), mean(self.d[i] for i in self.C)
        self.corrected = ratio(self.naive, self.nbar * self.gap)
        self.arm = ratio(self.naive, self.contrast)

    def diff(self, f):
        return mean(f[i] for i in self.T) - mean(f[i] for i in self.C)

    def olr(self, s):
        return ratio(sum(self.loss[i] for i in s), sum(self.d[i] for i in s))


def argmax(w, z, S=None):
    """The argmax rule (ties to treatment) and whether any alter ties."""
    S = range(len(w)) if S is None else S
    a, tie = [], False
    for j in range(len(w[0])):
        t = sum(w[i][j] for i in S if z[i])
        c = sum(w[i][j] for i in S if not z[i])
        a.append(t >= c)
        tie |= t == c
    return a, tie


def random_case(rng, weighted=True):
    n, m = rng.randint(2, 5), rng.randint(1, 5)
    w = [[rng.choice([0, 1, 2] if weighted else [0, 1]) for _ in range(m)] for _ in range(n)]
    z = [rng.random() < 0.5 for _ in range(n)]
    y0 = [F(rng.randint(-3, 3)) for _ in range(n)]
    return w, z, y0


EX7 = [[0, 0, 1], [1, 1, 1], [0, 0, 1]]
EX8 = [[0, 0, 1], [0, 0, 1], [0, 0, 1], [1, 1, 0]]
W2 = [[0, 0, 0, 1], [0, 1, 1, 1], [0, 0, 1, 0], [1, 0, 1, 1]]


# --- identities on random graphs --------------------------------------------------------------


def test_identities():
    rng = random.Random(1)
    seen = 0
    for _ in range(400):
        w, z, y0 = random_case(rng)
        a = [rng.random() < 0.5 for _ in w[0]]
        r = Real(w, z, a, tau=F(5, 3), y0=y0)
        assert r.naive == r.baseline + r.tau * r.contrast  # naive_decomp
        ml = mean(r.loss[i] for i in r.T) + mean(r.loss[i] for i in r.C)
        assert r.contrast == r.dT - ml  # contrast_eq_sub_loss
        if any(x > 0 for x in r.loss):  # naive_lt_of_spillover
            assert r.naive < r.baseline + r.tau * r.dT
        assert r.gap <= 1
        if not (sum(r.d[i] for i in r.T) and sum(r.d[i] for i in r.C)):
            continue
        assert r.contrast == r.dT * (1 - r.olrT) - r.dC * r.olrC  # contrast_eq_olr
        imb = (r.dT - r.nbar) * (1 - r.olrT) - (r.dC - r.nbar) * r.olrC
        assert r.contrast - r.nbar * r.gap == imb
        den = r.nbar * r.gap
        if den:
            seen += 1
            assert r.corrected - r.tau == (r.baseline + r.tau * imb) / den  # paperCorrected_sub
            bound = abs(r.baseline) + abs(r.tau) * (abs(r.dT - r.nbar) + abs(r.dC - r.nbar))
            assert abs(r.corrected - r.tau) <= bound / abs(den)
            assert r.corrected == (1 / r.nbar) * (r.naive / r.gap)  # paperCorrected_eq_factor
    assert seen > 50


def test_alpha_gap_strict_iff_spillover():
    rng = random.Random(2)
    kinds = set()
    for _ in range(600):
        w, z, _ = random_case(rng)
        a = argmax(w, z)[0] if rng.random() < 0.5 else [rng.random() < 0.5 for _ in w[0]]
        r = Real(w, z, a)
        if not r.T or min(r.d) == 0:
            continue
        lr = [x / d for x, d in zip(r.loss, r.d)]
        assert 1 - r.alpha_gap == mean(lr[i] for i in r.T) + mean(lr[i] for i in r.C)
        spill = any(x > 0 for x in r.loss)
        assert (r.alpha_gap < 1) == spill
        kinds.add(spill)
    assert kinds == {True, False}


def test_argmax_optimal_and_gap_nonneg():
    rng = random.Random(3)
    for _ in range(80):
        w, z, _ = random_case(rng)
        best = Real(w, z, argmax(w, z)[0])
        tot = sum(best.loss)
        assert tot == min(
            sum(Real(w, z, a).loss) for a in product([True, False], repeat=len(w[0]))
        )
        if sum(best.d[i] for i in best.T) and sum(best.d[i] for i in best.C):
            assert 0 <= best.gap <= 1


# --- the section 6.3 identity -----------------------------------------------------------------


def expect(w, zs, tau=F(1)):
    """(E naive, tau nbar E alpha gap, tau nbar E OLR gap, pooled alpha), equal-weight zs."""
    rs = []
    for z in zs:
        a, tie = argmax(w, z)
        assert not tie
        rs.append(Real(w, z, a, tau=tau))
    k = len(rs)
    pool_t = mean(ratio(r.nT[i], r.d[i]) for r in rs for i in r.T)
    pool_c = mean(ratio(r.nT[i], r.d[i]) for r in rs for i in r.C)
    c = tau * rs[0].nbar
    return (
        sum(r.naive for r in rs) / k,
        c * sum(r.alpha_gap for r in rs) / k,
        c * sum(r.gap for r in rs) / k,
        c * (pool_t - pool_c),
    )


def bernoulli(n, nonempty):
    zs = list(product([True, False], repeat=n))
    return [z for z in zs if any(z) and not all(z)] if nonempty else zs


@pytest.mark.parametrize("tau", TAUS)
def test_independent_assignment(tau):
    # Ex9 (Lean): the Ex7 graph, probability 1/2 each, both arms nonempty; then the Ex8 graph
    assert expect(EX7, bernoulli(3, True), tau) == tuple(
        tau * x for x in (F(2, 3), F(10, 27), F(10, 27), F(65, 81))
    )
    assert expect(EX8, bernoulli(4, True), tau) == tuple(
        tau * x for x in (F(17, 28), F(25, 56), F(15, 28), F(5, 7))
    )
    # unconditional, the mean of an empty arm set to 0
    assert expect(EX7, bernoulli(3, False), tau)[:3] == tuple(
        tau * x for x in (F(17, 24), F(35, 72), F(25, 36))
    )
    assert expect(EX8, bernoulli(4, False), tau)[:3] == tuple(
        tau * x for x in (F(39, 64), F(15, 32), F(5, 8))
    )


@pytest.mark.parametrize("tau", TAUS)
def test_paired_and_complete_counterexamples(tau):
    paired = [(True, False, False), (False, True, True)]
    got = expect(EX7, paired, tau)
    assert got == (tau / 2, 0, 0, tau * F(5, 9))  # Ex7; pooling alpha gives 5 tau / 9, not 0
    cr = [tuple(i in c for i in range(4)) for c in combinations(range(4), 2)]
    got = expect(EX8, cr, tau)  # Ex8
    assert got == (tau * F(3, 4), tau * F(5, 8), tau * F(5, 6), tau * F(5, 8))


@pytest.mark.parametrize(
    "w, naive, alpha", [(EX7, F(7, 6), F(55, 54)), (EX8, F(7, 8), F(25, 32))]
)
def test_many_copies_limit(w, naive, alpha):
    """Many disjoint copies under independent assignment: means become per-ego conditional means.

    The naive contrast equals nbar times the OLR-weighted gap, not nbar times the alpha gap.
    """
    n, d = len(w), [sum(r) for r in w]
    e = {True: [F(0)] * n, False: [F(0)] * n}
    for z in product([True, False], repeat=n):
        a, _ = argmax(w, z)
        for i in range(n):
            e[z[i]][i] += F(sum(x for x, t in zip(w[i], a) if t), 2 ** (n - 1))
    nbar = mean(d)
    contrast = mean(e[True]) - mean(e[False])
    alpha_gap = mean(x / k for x, k in zip(e[True], d)) - mean(x / k for x, k in zip(e[False], d))
    olr_gap = (sum(e[True]) - sum(e[False])) / sum(d)
    assert (contrast, nbar * alpha_gap, nbar * olr_gap) == (naive, alpha, naive)


def test_weighted_examples():
    pair = [(True, False), (False, True)]
    ex3 = [[1, 0, 0], [2, 1, 1]]
    assert expect(ex3, pair)[:3] == (F(3, 2), 0, 0)
    ex5 = [[1, 1, 0, 0], [2, 0, 1, 1]]
    rs = [Real(ex5, z, argmax(ex5, z)[0]) for z in pair]
    assert [(r.gap, r.nbar) for r in rs] == [(F(1, 2), 3)] * 2  # a constant denominator
    assert mean(r.naive for r in rs) == 2
    assert mean(r.corrected for r in rs) == F(4, 3)


def test_alpha_counterexample_argmax():
    # Ex2: argmax, no ties, equal arm mean degrees
    w = [[1, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 0, 1]]
    z = [True, True, False, False]
    a, tie = argmax(w, z)
    assert a == [True] * 3 + [False] * 3 and not tie
    r = Real(w, z, a)
    assert (r.nbar, r.dT, r.dC) == (2, 2, 2)
    assert (r.naive, r.nbar * r.alpha_gap, r.corrected) == (F(3, 2), 1, 1)
    # the larger instance proposed in the review
    w = [[int(j < 5) for j in range(10)], [int(5 <= j <= 7) for j in range(10)]]
    w += [[int(5 <= j <= 7 or j == k) for j in range(10)] for k in (8, 9)]
    a, tie = argmax(w, z)
    r = Real(w, z, a)
    assert not tie
    assert (r.naive, r.nbar * r.alpha_gap, r.corrected) == (F(5, 2), 2, 1)


def test_symmetric_design_and_filter():
    """E_baseline_eq_zero_inv and E_naive_symm_inv on an enumerated swap-invariant design."""
    rng = random.Random(4)
    w = [[rng.choice([0, 1, 2]) for _ in range(4)] for _ in range(4)]
    y0, tau = [F(3), F(-1), F(4), F(7)], F(5, 3)
    base = naive = contrast = F(0)
    for z in product([True, False], repeat=4):
        S = [0, 1, 2] if z[0] == z[1] else [0, 1, 2, 3]  # unchanged when all labels are swapped
        r = Real(w, z, argmax(w, z, S)[0], tau=tau, y0=y0, S=S)
        base, naive, contrast = base + r.baseline, naive + r.naive, contrast + r.contrast
    assert base == 0 and naive == tau * contrast != 0


def test_filter_selection_bias():
    # Ex6: no interference, ego 2 kept only when treated
    y0, w = [0, 0, 1], [[0]] * 3
    r1 = Real(w, (True, False, False), [True], y0=y0, S=[0, 1])
    r2 = Real(w, (False, True, True), [True], y0=y0)
    assert (r1.naive + r2.naive) / 2 == F(1, 4)


# --- the section 6.4 estimator ----------------------------------------------------------------


def test_degree_imbalance():
    w = [[1, 0, 0, 0], [0, 1, 1, 1]]  # Ex1
    a, tie = argmax(w, (True, False))
    r = Real(w, (True, False), a)
    assert not tie and (r.olrT, r.olrC, r.baseline) == (0, 0, 0)
    assert (r.corrected, r.arm) == (F(1, 2), 1)
    assert r.corrected == r.naive / r.nbar  # paperCorrected_no_spillover: factor 1/2, not 1


@pytest.mark.parametrize("tau", TAUS)
def test_interpretation_paragraph(tau):
    z = (True, True, False, False)
    a, tie = argmax(W2, z)
    r = Real(W2, z, a, tau=tau, y0=[1, 3, 0, 4])
    assert not tie and (r.olrT, r.olrC, r.nbar, r.dT, r.dC) == (F(1, 4), F(1, 4), 2, 2, 2)
    assert (r.baseline, r.naive, r.naive / r.gap, r.corrected) == (0, tau, 2 * tau, tau)
    assert r.naive / r.gap == mean(tau * d for d in r.d)  # the mean full-treatment effect
    assert r.alpha_gap < 1


@pytest.mark.parametrize("tau", TAUS)
def test_ratio_bias(tau):
    w = [[1, 0, 0], [0, 1, 1]]  # Ex4
    rs = [Real(w, z, argmax(w, z)[0], tau=tau, y0=[1, 0]) for z in [(True, False), (False, True)]]
    assert mean(r.baseline for r in rs) == 0
    assert mean(r.arm for r in rs) == tau + F(1, 4)
    assert mean(r.corrected for r in rs) == tau  # the printed estimator is unbiased here


def test_corrected_estimator_large_sample():
    """Simulation: independent assignment, argmax rule, no filtering, unequal degrees.

    The printed estimator (OLR shares) settles at tau; with the unweighted alpha it does not.
    """
    rng = random.Random(5)
    copies, tau = 20000, 1.0
    s = {True: [0, 0.0, 0.0, 0.0, 0.0], False: [0, 0.0, 0.0, 0.0, 0.0]}
    for _ in range(copies):
        z = tuple(rng.random() < 0.5 for _ in EX7)
        a, _ = argmax(EX7, z)
        for i, row in enumerate(EX7):
            nt, d = sum(x for x, t in zip(row, a) if t), sum(row)
            y = rng.gauss(d, 1) + tau * nt  # the baseline depends on degree
            for k, v in enumerate((1, y, nt, d, nt / d)):
                s[z[i]][k] += v
    (n1, y1, t1, d1, f1), (n0, y0, t0, d0, f0) = s[True], s[False]
    naive, nbar = y1 / n1 - y0 / n0, (d1 + d0) / (n1 + n0)
    assert abs(naive / (nbar * (t1 / d1 - t0 / d0)) - tau) < 0.04
    limit = float(F(7, 6) / F(55, 54))  # about 1.145
    assert abs(naive / (nbar * (f1 / n1 - f0 / n0)) - limit) < 0.04


# --- section 6.5 ------------------------------------------------------------------------------


def test_swi():
    rng = random.Random(6)
    for _ in range(50):
        n, tau = rng.randint(3, 8), F(rng.randint(-3, 3), 2)
        g = [rng.randrange(3) for _ in range(n)]
        delta = [F(rng.randint(-5, 5)) for _ in range(n)]
        deg = [F(rng.randint(0, 5)) for _ in range(n)]
        W = [F(g.count(s), n) for s in range(3)]

        def cate(f):
            return [mean(f[i] for i in range(n) if g[i] == s) for s in range(3)]

        t, ate = cate(delta), mean(delta)
        assert sum(W) == 1 and ate == sum(x * y for x, y in zip(W, t))
        est = [F(rng.randint(-5, 5)) for _ in range(3)]
        assert sum(x * e for x, e in zip(W, est)) - ate == sum(
            x * (e - y) for x, e, y in zip(W, est, t)
        )
        full, m = [tau * d for d in deg], cate(deg)
        assert sum(x * tau * e for x, e in zip(W, est)) - mean(full) == tau * sum(
            x * (e - y) for x, e, y in zip(W, est, m)
        )
        if W[0] + W[1]:
            tk = (W[0] * t[0] + W[1] * t[1]) / (W[0] + W[1])
            assert tk - ate == W[2] * (tk - t[2])
    assert F(0) != mean([0, 1]) == F(1, 2)  # trimming_counterexample: 0 against 1/2
    assert mean([2, 1, 1]) == F(1, 3) * 2 + F(2, 3) * 1 == F(4, 3)  # swi_eq_popATE_witness


# --- section 9.1 ------------------------------------------------------------------------------


def test_fixed_alters_give_zero():
    y0 = [F(3), F(-1), F(4), F(7)]
    for a in product([True, False], repeat=3):
        rs = [Real(EX8, z, a, tau=F(5, 3), y0=y0) for z in product([True, False], repeat=4)]
        assert sum(r.naive for r in rs) == 0


@pytest.mark.parametrize("p", [F(1, 2), F(3, 10)])
@pytest.mark.parametrize("w", [EX8, EX7, [[2, 1, 0], [0, 3, 1]]])
def test_tau_estimable_under_alter_randomization(p, w):
    y0, tau = [F(3), F(-1), F(4), F(7)], F(5, 3)
    score = F(0)
    for a in product([True, False], repeat=3):
        pr = F(1)
        for t in a:
            pr *= p if t else 1 - p
        for i, row in enumerate(w):
            nt = sum(x for x, t in zip(row, a) if t)
            score += pr * (nt - p * sum(row)) * (y0[i] + tau * nt)
    scale = sum(x * x for row in w for x in row)
    assert score / (p * (1 - p) * scale) == tau
    if w in (EX7, EX8):
        assert scale == sum(map(sum, w))


# --- arithmetic of the reported numbers (nits in the note) -------------------------------------


def test_reported_numbers():
    points, relative = F("62.4") - F("45.1"), (F("62.4") - F("45.1")) / F("45.1")
    assert 17 < points < 18 and F(38, 100) < relative < F(39, 100)  # not "over 35 points"
