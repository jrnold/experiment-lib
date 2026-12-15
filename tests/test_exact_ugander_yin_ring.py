# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Mirror of Theorem 5.1 (the curse of large clusters) in `UganderYinAsymptotic.lean` and
`UganderYinRing.lean`.

Ugander & Yin, "Randomized graph cluster randomization" (arXiv:2009.02297), §5: the n-cycle
(n = k m) cut into k arcs of m units by a uniformly random rotation, the response
`Y_i(z) = beta_i + tau * (sum_{j in B_1(i)} z_j)/3`, p = 1/2, and the HT estimator of the GATE
with full-neighborhood exposure.

The finite-n identities hold for *any* baseline `beta`, so they are checked in exact rationals
with random rational baselines, by enumerating every rotation and every cluster assignment
(independent arms, or exactly k/2 treated arcs). The limits involve `sin(2 pi i / n)` and are
checked in floating point against the paper's closed forms.
"""

import itertools
import math
import random
from fractions import Fraction as F

import pytest


def designs(k, complete):
    if complete:
        zs = [z for z in itertools.product((0, 1), repeat=k) if sum(z) == k // 2]
    else:
        zs = list(itertools.product((0, 1), repeat=k))
    return zs


def ht_variance(k, m, beta, tau, complete, num=F):
    """Exact variance of the HT GATE estimator, by enumerating rotations and arm vectors."""
    n = k * m
    zs = designs(k, complete)
    w = num(1) / (m * len(zs))

    def arms(r, z):
        return [z[((u - r) % n) // m] for u in range(n)]

    def exposed(a, u, x):
        return a[u] == x and a[(u + 1) % n] == x and a[(u - 1) % n] == x

    pi = {x: [num(0)] * n for x in (0, 1)}
    outs = []
    for r in range(m):
        for z in zs:
            a = arms(r, z)
            e = {x: [exposed(a, u, x) for u in range(n)] for x in (0, 1)}
            outs.append(e)
            for x in (0, 1):
                for u in range(n):
                    if e[x][u]:
                        pi[x][u] += w
    vals = []
    for e in outs:
        t = num(0)
        for u in range(n):
            if e[1][u]:
                t += (beta[u] + tau) / pi[1][u]
            if e[0][u]:
                t -= beta[u] / pi[0][u]
        vals.append(t / n)
    mean = sum(vals) * w
    return mean, sum((v - mean) ** 2 for v in vals) * w, pi


def coef_c(k, m, beta, tau, r, c):
    """`coefC (Bof beta r) tau c` of UganderYinAsymptotic.lean."""
    n = k * m

    def B(c, j):
        return beta[(c % k * m + j + r) % n]

    return (
        sum(2 * B(c, j) + tau for j in range(m))
        - B(c, 0)
        - B(c, m - 1)
        + B(c + 1, 0)
        + B(c - 1, m - 1)
    )


@pytest.mark.parametrize("k,m", [(3, 2), (3, 3), (4, 2), (4, 3), (5, 2)])
def test_oDesign_var_exact(k, m):
    """`oDesign_var`: Var = ((1/m) sum_r sum_c C^2 + k tau^2)/(k^2 (m-1)^2), any baseline."""
    rng = random.Random(10 * k + m)
    for _ in range(3):
        beta = [F(rng.randint(-5, 5), rng.randint(1, 4)) for _ in range(k * m)]
        tau = F(rng.randint(-3, 3), 2)
        mean, var, _ = ht_variance(k, m, beta, tau, complete=False)
        assert mean == tau
        cc = sum(coef_c(k, m, beta, tau, r, c) ** 2 for r in range(m) for c in range(k))
        assert var == (cc / m + k * tau**2) / (k**2 * (m - 1) ** 2)


@pytest.mark.parametrize("k,m", [(4, 2), (4, 3), (6, 2)])
def test_complete_exposure_probabilities(k, m):
    """Under k/2 treated arcs: every unit has pi = 1/2 - (1/m)(1/2 - (k-2)/(4(k-1)))."""
    beta = [F(0)] * (k * m)
    _, _, pi = ht_variance(k, m, beta, F(0), complete=True)
    end = F(k - 2, 4 * (k - 1))
    expect = F(1, 2) * (1 - F(2, m)) + end * F(2, m)
    for x in (0, 1):
        assert all(p == expect for p in pi[x])


def float_var(k, m, a, b, tau, complete):
    n = k * m
    beta = [a + b * math.sin(2 * math.pi * u / n) for u in range(n)]
    _, var, _ = ht_variance(k, m, beta, tau, complete, num=float)
    return var


@pytest.mark.parametrize("k", [3, 4, 6])
def test_limit_independent(k):
    a, b, tau = 1.0, 0.5, 0.7
    lim = (2 * a + tau) ** 2 / k + b**2 * k / math.pi**2 * (1 - math.cos(2 * math.pi / k))
    errs = [abs(float_var(k, m, a, b, tau, False) - lim) for m in (20, 80)]
    assert errs[1] < errs[0] / 3  # O(1/m)
    assert errs[1] < 0.05 * lim


@pytest.mark.parametrize("k", [4, 6])
def test_limit_complete(k):
    a, b, tau = 1.0, 0.5, 0.7
    lim = b**2 * k**2 * (1 - math.cos(2 * math.pi / k)) / (math.pi**2 * (k - 1))
    errs = [abs(float_var(k, m, a, b, tau, True) - lim) for m in (20, 80)]
    assert errs[1] < errs[0] / 3
    assert errs[1] < 0.05 * lim
    # the limit does not depend on the level a
    v1 = float_var(k, 80, 0.0, b, tau, True)
    v2 = float_var(k, 80, 5.0, b, tau, True)
    assert abs(v1 - v2) < 0.05 * lim
