"""Exact-enumeration checks that mirror
``ExperimentLib/Papers/EcklesKarrerUgander/HajekGap.lean``: the gap between
``E[DIM | both arms nonempty]`` and ``E[HT]`` under Bernoulli(p) cluster randomization.

- ``abs_lead_treated_le``, ``abs_lead_control_le``, ``abs_hajekLeadGen_le``: the Hartley-Ross
  leading term is at most ``2Y sqrt(p(1-p)) / p^2 * sqrt(H)`` per arm, with interference.
- ``abs_dim_sub_ht_le``: the gap is at most ``gapBound p Y H K'``.
- ``one_le_card_image_mul_shareH``: ``K' H >= 1``.
- ``tendsto_dim_sub_ht_singletons``: with singleton clusters the gap tends to 0; with
  interference the rate ``sqrt(H)`` is attained.
- ``giant_gap_le``, ``giant_counterexample``: one cluster of N units plus N singletons has
  ``K' -> inf`` but ``H >= 1/4``, and the gap tends to ``p/(1+p) - (1-p)/(2-p)``, not 0.

Every cluster assignment (or, for exchangeable singletons, every number of treated
singletons) is enumerated with its probability, so expectations are exact.
"""

import itertools
import math
from fractions import Fraction
from math import comb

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


def enumerate_design(labels, p, outcome):
    """Rows (w, a1, b1, a0, b0, both, ht, dim) over every cluster assignment."""
    k = labels.max() + 1
    rows = []
    for z in itertools.product([0, 1], repeat=k):
        z = np.array(z)
        d = z[labels].astype(float)
        w = float(np.prod(np.where(z == 1, p, 1 - p)))
        y = outcome(d)
        both = bool(d.any() and not d.all())
        rows.append(
            (
                w,
                float(d @ y),
                float(d.sum()),
                float((1 - d) @ y),
                float((1 - d).sum()),
                both,
                horvitz_thompson(y, d, p),
                difference_in_means(y, d) if both else 0.0,
            )
        )
    return rows


def E(rows, f):
    return sum(r[0] * f(r) for r in rows)


def ratio_lead(rows, tot, cnt):
    """`ratioLead`: (R Var v - Cov(u, v)) / (E v)^2 with R = E u / E v."""
    eu, ev = E(rows, lambda r: r[tot]), E(rows, lambda r: r[cnt])
    var = E(rows, lambda r: (r[cnt] - ev) ** 2)
    cov = E(rows, lambda r: (r[tot] - eu) * (r[cnt] - ev))
    return (eu / ev * var - cov) / ev**2


def share_h(labels):
    nk = np.bincount(labels).astype(float)
    return float((nk**2).sum() / nk.sum() ** 2)


def gap_bound(p, Y, H, K):
    """`gapBound p Y H K`."""
    q = (1 - p) ** K + p**K
    lead = 2 * Y * math.sqrt(p * (1 - p)) * (1 / p**2 + 1 / (1 - p) ** 2) * math.sqrt(H)
    return lead + 2 * Y * ((1 - p) / p + p / (1 - p)) * H + Y * q + 2 * Y * q / (1 - q)


def random_instance(rng, kind):
    n = int(rng.integers(2, 9))
    k = int(rng.integers(2, min(n, 7) + 1))
    labels = np.concatenate([np.arange(k), rng.integers(0, k, n - k)])
    rng.shuffle(labels)
    p = float(rng.uniform(0.1, 0.9))
    if kind == 0:  # linear-in-neighbours, clipped
        a, B = rng.normal(size=n), rng.normal(size=(n, n))

        def outcome(d):
            return np.clip(a + B @ d, -2, 2)

    elif kind == 1:  # everyone's outcome is the sign of B1 - pn (the sqrt(H) case)

        def outcome(d):
            return np.full(d.size, 1.0 if d.sum() > p * d.size else -1.0)

    else:  # smooth global interference plus heterogeneous direct effects
        c, t = rng.normal(size=n), rng.normal(size=n)

        def outcome(d):
            return np.tanh(c * (d.sum() - p * d.size) + t * d)

    return labels, p, outcome


@pytest.mark.parametrize("kind", [0, 1, 2])
def test_lead_and_gap_bounds(kind):
    """Mirrors `abs_lead_treated_le`, `abs_lead_control_le`, `abs_hajekLeadGen_le` and
    `abs_dim_sub_ht_le` on random instances with interference."""
    rng = np.random.default_rng(10 + kind)
    for _ in range(60):
        labels, p, outcome = random_instance(rng, kind)
        rows = enumerate_design(labels, p, outcome)
        k = labels.max() + 1
        Y = max(
            np.abs(outcome(np.array(z)[labels].astype(float))).max()
            for z in itertools.product([0, 1], repeat=k)
        )
        H = share_h(labels)
        L1, L0 = ratio_lead(rows, 1, 2), ratio_lead(rows, 3, 4)
        c = 2 * Y * math.sqrt(p * (1 - p)) * math.sqrt(H)
        assert abs(L1) <= c / p**2 + 1e-12
        assert abs(L0) <= c / (1 - p) ** 2 + 1e-12
        assert abs(L1 - L0) <= c * (1 / p**2 + 1 / (1 - p) ** 2) + 1e-12
        P = E(rows, lambda r: float(r[5]))
        gap = E(rows, lambda r: r[7]) / P - E(rows, lambda r: r[6])
        assert abs(gap) <= gap_bound(p, Y, H, k) + 1e-12


def test_card_times_share_at_least_one():
    """Mirrors `one_le_card_image_mul_shareH`: K' H >= 1, equality for equal sizes."""
    rng = np.random.default_rng(20)
    for _ in range(200):
        n = int(rng.integers(1, 30))
        labels = rng.integers(0, int(rng.integers(1, n + 1)), n)
        kk = np.unique(labels).size
        assert kk * share_h(labels) >= 1 - 1e-12
    assert 4 * share_h(np.repeat(np.arange(4), 3)) == pytest.approx(1.0)


def singleton_gap(n, p, a, b):
    """Exact gap with n singleton clusters and outcome a(X) if treated, b(X) if not, where
    X is the number treated. DIM = a(X) - b(X) on 0 < X < n."""
    edim = pboth = eht = 0.0
    for x in range(n + 1):
        w = comb(n, x) * p**x * (1 - p) ** (n - x)
        eht += w * (x * a(x) / p - (n - x) * b(x) / (1 - p)) / n
        if 0 < x < n:
            edim += w * (a(x) - b(x))
            pboth += w
    return edim / pboth - eht


def test_singletons_gap_vanishes_at_sqrt_h_rate():
    """Mirrors `tendsto_dim_sub_ht_singletons` (H = 1/n): the gap is below `gapBound`, which
    tends to 0. With everyone's outcome the sign of X - pn, DIM = 0 and the gap is
    -E[HT] ~ -2 sqrt(2/pi) / sqrt(n) at p = 1/2: sqrt(H), not H, is the rate."""
    p = 0.5

    def sign(x, n):
        return 1.0 if x > p * n else -1.0

    scaled = []
    for n in [10, 40, 160, 640]:
        gap = singleton_gap(n, p, lambda x, n=n: sign(x, n), lambda x, n=n: sign(x, n))
        assert abs(gap) <= gap_bound(p, 1.0, 1 / n, n)
        scaled.append(gap * math.sqrt(n))
    assert scaled[-1] == pytest.approx(-2 * math.sqrt(2 / math.pi), rel=0.01)
    assert gap_bound(p, 1.0, 1 / 10**6, 10**6) < 0.01

    # heterogeneous interference: still below the bound, and shrinking
    gaps = [
        singleton_gap(n, 0.3, lambda x, n=n: math.tanh(x / n - 0.3) + 0.5, lambda x, n=n: x / n)
        for n in [20, 80, 320]
    ]
    assert all(
        abs(g) <= gap_bound(0.3, 1.5, 1 / n, n) for g, n in zip(gaps, [20, 80, 320], strict=True)
    )
    assert abs(gaps[2]) < abs(gaps[0])


def giant_gap(N, p, y1_giant=1, y0_giant=1):
    """Exact gap for `giantClus N` (N giant units, N singletons; outcome 0 on singletons),
    by summing over X ~ Bin(N, p) treated singletons. Default: `giantY`, no effect."""
    p = Fraction(p)
    edim = pboth = Fraction(0)
    for x in range(N + 1):
        w = comb(N, x) * p**x * (1 - p) ** (N - x)
        if x < N:  # giant cluster treated, control = the N - x untreated singletons
            edim += p * w * Fraction(N * y1_giant, N + x)
            pboth += p * w
        if x > 0:  # giant cluster in control, treated = the x treated singletons
            edim += (1 - p) * w * (-Fraction(N * y0_giant, 2 * N - x))
            pboth += (1 - p) * w
    ate = Fraction(N * (y1_giant - y0_giant), 2 * N)  # = E[HT] with no interference
    return edim / pboth - ate


def giant_labels(N):
    return np.concatenate([np.zeros(N, dtype=int), np.arange(1, N + 1)])


@pytest.mark.parametrize("N", [1, 2, 3, 4, 5])
def test_giant_formula_matches_enumeration(N):
    """The binomial formula `giant_gap` agrees with full enumeration of `giantClus N`, and
    the pointwise bound `giant_dim_le_pt` holds at every assignment."""
    labels = giant_labels(N)
    y = np.concatenate([np.ones(N), np.zeros(N)])
    for p in [0.25, 0.5, 0.7]:
        rows = enumerate_design(labels, p, lambda d: y)
        P = E(rows, lambda r: float(r[5]))
        gap = E(rows, lambda r: r[7]) / P - E(rows, lambda r: r[6])
        assert gap == pytest.approx(float(giant_gap(N, p)), abs=1e-12)
        for z in itertools.product([0, 1], repeat=N + 1):
            d = np.array(z)[labels]
            dim = difference_in_means(y, d) if 0 < d.sum() < d.size else 0.0
            g = z[0] - 0.5 * (1 - z[0]) + 0.5 * float(not any(z))
            assert dim <= g + 1e-12


def test_giant_counterexample():
    """Mirrors `giant_gap_le` and `giant_counterexample` at p = 1/4: K' = N + 1, H >= 1/4,
    the gap is at most (3p - 1)/2 + (1 - p)^(N+1)/2 when that is <= 0 (so <= -1/16 for
    N >= 7), and it tends to p/(1+p) - (1-p)/(2-p) = -8/35."""
    p = Fraction(1, 4)
    for N in [1, 2, 3, 4, 6, 7, 8, 12, 16, 32, 64, 128]:
        labels = giant_labels(N)
        assert np.unique(labels).size == N + 1
        assert share_h(labels) >= 0.25
        gap = giant_gap(N, p)
        b = (3 * p - 1) / 2 + (1 - p) ** (N + 1) / 2
        if b <= 0:
            assert gap <= b
        if N >= 7:
            assert gap <= Fraction(-1, 16)
    limit = p / (1 + p) - (1 - p) / (2 - p)
    assert limit == Fraction(-8, 35)
    assert float(giant_gap(400, p)) == pytest.approx(float(limit), abs=1e-3)


def test_giant_limit_nonzero_except_half():
    """The no-effect example's limit p/(1+p) - (1-p)/(2-p) is increasing in p and zero only at
    p = 1/2 (at p = 1/2 flipping every assignment negates DIM). There, heterogeneous effects
    (y1 = 1, y0 = 0 on the giant cluster) give the limit p/(1+p) - 1/2 = -1/6 instead."""
    ps = [Fraction(i, 20) for i in range(1, 20)]
    lim = [p / (1 + p) - (1 - p) / (2 - p) for p in ps]
    assert all(a < b for a, b in itertools.pairwise(lim))
    assert [p for p, v in zip(ps, lim, strict=True) if v == 0] == [Fraction(1, 2)]
    for p in [0.2, 0.7]:
        assert float(giant_gap(300, p)) == pytest.approx(p / (1 + p) - (1 - p) / (2 - p), abs=2e-3)
    assert float(giant_gap(300, Fraction(1, 2))) == pytest.approx(0, abs=1e-12)
    het = giant_gap(300, Fraction(1, 2), y1_giant=1, y0_giant=0)
    assert float(het) == pytest.approx(-1 / 6, abs=2e-3)
