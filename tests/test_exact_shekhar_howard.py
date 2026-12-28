"""Exact checks for Shekhar and Howard (arXiv:2605.25290v1).

Mirrors ``ExperimentLib/Papers/ShekharHoward/``; see
``docs/notes/shekhar-howard-proof-check.md``. All arithmetic is in ``Fraction``.
"""

import random
from fractions import Fraction as F
from functools import cache
from itertools import combinations, pairwise, product

import pytest

HALF = F(1, 2)


# --- Wasserstein-1 on the line and on a small metric space ---------------------------------


def w1_line(p, q):
    """W1 of two laws on the line (dicts point -> mass), the integral of |F_P - F_Q|."""
    pts = sorted(set(p) | set(q))
    total, gap = F(0), F(0)
    for a, b in pairwise(pts):
        gap += p.get(a, F(0)) - q.get(a, F(0))
        total += abs(gap) * (b - a)
    return total


def mean(p, r):
    return sum((m * r(x) for x, m in p.items()), F(0))


def kr_response(p, q, lip):
    """The L-Lipschitz response with slope L sign(F_Q - F_P), which attains L W1(P, Q)."""
    pts = sorted(set(p) | set(q))
    vals, gap = {pts[0]: F(0)}, F(0)
    for a, b in pairwise(pts):
        gap += q.get(a, F(0)) - p.get(a, F(0))
        slope = lip if gap > 0 else -lip if gap < 0 else F(0)
        vals[b] = vals[a] + slope * (b - a)
    return vals.__getitem__


def random_law(rng, k):
    w = [F(rng.randint(0, 4)) for _ in range(k)]
    w[rng.randrange(k)] += 1
    return [x / sum(w) for x in w]


@cache
def transport(rows, cols, dist):
    """Least transport cost: greedy fillings in every order reach every vertex."""
    if not any(rows):
        return F(0)
    best = None
    for i, j in product(range(len(rows)), range(len(cols))):
        m = min(rows[i], cols[j])
        if m > 0:
            r, c = list(rows), list(cols)
            r[i] -= m
            c[j] -= m
            cost = m * dist[i][j] + transport(tuple(r), tuple(c), dist)
            best = cost if best is None else min(best, cost)
    return best


def dual_three_points(p, q, dist):
    """Largest gap over 1-Lipschitz f on three points, by vertices (two tight pairs)."""
    best = F(0)
    pairs = list(combinations(range(3), 2))
    for tree in combinations(pairs, 2):
        for signs in product((1, -1), repeat=2):
            f = {0: F(0)}
            while len(f) < 3:
                for (i, j), s in zip(tree, signs, strict=True):
                    if i in f and j not in f:
                        f[j] = f[i] + s * dist[i][j]
                    elif j in f and i not in f:
                        f[i] = f[j] - s * dist[i][j]
            if all(abs(f[i] - f[j]) <= dist[i][j] for i, j in pairs):
                best = max(best, sum(f[i] * (p[i] - q[i]) for i in range(3)))
    return best


def test_w1_values():
    p = {F(0): HALF, F(1): HALF}
    assert w1_line(p, {F(0): F(1)}) == HALF
    assert w1_line(p, {F(0): HALF, F(2): HALF}) == HALF
    a = {F(0): HALF, F(1): F(1, 3), F(3): F(1, 6)}
    b = {F(0): F(1, 6), F(1): F(1, 3), F(3): HALF}
    assert w1_line(a, b) == 1


def test_duality_on_three_point_metrics():
    rng = random.Random(1)
    for d01, d02, d12 in [(1, 1, 1), (2, 3, 4), (1, 2, 3), (3, 3, 1)]:
        dist = tuple(
            tuple(F(x) for x in row)
            for row in ((0, d01, d02), (d01, 0, d12), (d02, d12, 0))
        )
        for _ in range(25):
            p, q = random_law(rng, 3), random_law(rng, 3)
            assert transport(tuple(p), tuple(q), dist) == dual_three_points(p, q, dist)


def test_theorems_4_1_and_4_2_on_the_line():
    rng = random.Random(2)
    pts = [F(0), F(1), F(3), F(4)]
    for _ in range(100):
        p = dict(zip(pts, random_law(rng, 4), strict=True))
        q = dict(zip(pts, random_law(rng, 4), strict=True))
        lip, e = F(rng.randint(0, 5), 2), F(rng.randint(0, 5), 3)
        bound = lip * w1_line(p, q)
        r = kr_response(p, q, lip)
        top = mean(p, r) - mean(q, r)
        assert top == bound  # attained
        assert (
            abs(top - (-e)) == bound + e
        )  # adversarial residual, equality in Theorem 4.1
        # Random Lipschitz responses and residuals never exceed the bounds.
        vals = {pts[0]: F(0)}
        for a, b in pairwise(pts):
            vals[b] = vals[a] + lip * F(rng.randint(-4, 4), 4) * (b - a)
        gap = mean(p, vals.__getitem__) - mean(q, vals.__getitem__)
        assert abs(gap) <= bound
        assert abs(gap - e * F(rng.randint(-3, 3), 3)) <= bound + e
        # Point-mass case.
        y = rng.choice(pts)
        assert w1_line(p, {y: F(1)}) == mean(p, lambda x, y=y: abs(x - y))


# --- Eq. (4): the empirical geometry score --------------------------------------------------

PAIR = (0, 0, 1, 1)
PARTNER = (1, 0, 3, 2)
GRID = [(F(0), F(0), F(0)), (F(3, 10), HALF, F(1, 5)), (F(1, 10), F(1, 5), F(1, 20))]


def designs(p):
    """Assignment laws on four units in two clusters, each unit treated with probability p."""
    yield [
        (z, p ** sum(z) * (1 - p) ** (4 - sum(z))) for z in product((0, 1), repeat=4)
    ]
    yield [
        ((a, a, b, b), p ** (a + b) * (1 - p) ** (2 - a - b))
        for a, b in product((0, 1), repeat=2)
    ]
    if p == HALF:
        yield [
            (tuple(int(i in s) for i in range(4)), F(1, 6))
            for s in combinations(range(4), 2)
        ]
        yield [((1, 1, 0, 0), HALF), ((0, 0, 1, 1), HALF)]


def features(z, zlag, i, partner_only):
    pool = F(sum(z), 4)
    graph = (
        F(z[PARTNER[i]])
        if partner_only
        else F(sum(z[j] for j in range(4) if PAIR[j] == PAIR[i]), 2)
    )
    return z[i], pool, graph, zlag[i]


def ghat(z, zlag, theta, partner_only=False):
    gg, gb, lam = theta
    total = F(0)
    for i in range(4):
        own, pool, graph, lag = features(z, zlag, i, partner_only)
        total += (
            abs(1 - own) + gb * abs(1 - pool) + gg * abs(1 - graph) + lam * abs(1 - lag)
        )
    return total / 4 / (1 + gg + gb + lam)


@pytest.mark.parametrize("p", [HALF, F(1, 5), F(9, 10)])
@pytest.mark.parametrize("theta", GRID)
@pytest.mark.parametrize("partner_only", [False, True])
def test_expected_score_is_one_minus_p(p, theta, partner_only):
    for law in designs(p):
        assert sum(pr for _, pr in law) == 1
        # Lag equal to the current assignment, and an independent lagged draw.
        assert sum(pr * ghat(z, z, theta, partner_only) for z, pr in law) == 1 - p
        twice = sum(
            pr * pr2 * ghat(z, z2, theta, partner_only)
            for z, pr in law
            for z2, pr2 in law
        )
        assert twice == 1 - p


@pytest.mark.parametrize("theta", GRID)
def test_population_term_under_paired_l1(theta):
    """W1(P_d, point mass) is the mean L1 distance: (1 + gg + gb + lam)(1 - p) for each design."""
    gg, gb, lam = theta
    for p in (HALF, F(1, 5)):
        for law in designs(p):
            w1 = F(0)
            for z, pr in law:
                for i in range(4):
                    own, pool, graph, lag = features(z, z, i, False)
                    x = (own, gb * pool, gg * graph, lam * lag)
                    w1 += (
                        pr
                        / 4
                        * sum(
                            abs(a - b) for a, b in zip(x, (1, gb, gg, lam), strict=True)
                        )
                    )
            assert w1 == (1 + gg + gb + lam) * (1 - p)


def test_realized_score_depends_on_treated_fractions_only():
    for theta in GRID:
        gg, gb, lam = theta
        for z, zlag in product(product((0, 1), repeat=4), repeat=2):
            want = (1 + gg + gb) * (1 - F(sum(z), 4)) + lam * (1 - F(sum(zlag), 4))
            assert ghat(z, zlag, theta) == want / (1 + gg + gb + lam)
    # A single draw can differ from the mean, and designs with other treated fractions differ.
    assert ghat((1, 1, 1, 1), (1, 1, 1, 1), GRID[1]) == 0
    assert ghat((1, 1, 1, 0), (1, 1, 1, 0), GRID[1]) == F(1, 4)


# --- Theorem 4.1: the representation assumption and a difference in means -------------------


@pytest.mark.parametrize("p", [HALF, F(99, 100)])
def test_treated_minus_control_breaks_the_representation(p):
    """Y_i = Z_partner, 1-Lipschitz in (Z_i, Z_partner) under L1; user-level Bernoulli(p)."""
    law = next(iter(designs(p)))
    sums, mass, level, geometry = [F(0)] * 2, [F(0)] * 2, F(0), F(0)
    for z, pr in law:
        for i in range(4):
            y = z[PARTNER[i]]
            sums[z[i]] += pr * y
            mass[z[i]] += pr
            level += pr * y / 4
            geometry += pr * (abs(1 - z[i]) + abs(1 - y)) / 4
    contrast = sums[1] / mass[1] - sums[0] / mass[0]
    launch = F(1)  # Y(all treated) - Y(none treated), also the response at launch
    assert contrast == 0
    assert level == p
    assert geometry == 2 * (1 - p)
    assert (
        abs(level - launch) <= geometry
    )  # the theorem, for the mean response over all units
    if p == F(99, 100):
        assert geometry == F(1, 50) < abs(contrast - launch) == 1
    else:
        assert abs(contrast - launch) == geometry


# --- Definition 3, Propositions 4.3 and 4.4, Lemma B.1 --------------------------------------


def test_proposition_4_3():
    grid = [F(i, 60) for i in range(61)]
    # R(d) = |d - 1/2| with catalog {0, 1}, a 1/2-net: equality.
    assert min(abs(d - HALF) for d in (0, 1)) == min(abs(d - HALF) for d in grid) + HALF
    rng = random.Random(3)
    for _ in range(50):
        slopes = [F(rng.randint(-4, 4)) for _ in range(3)]
        shifts = [F(rng.randint(-4, 4)) for _ in range(3)]
        lip = max(map(abs, slopes))

        def risk(d, slopes=slopes, shifts=shifts):
            return max(a * d + b for a, b in zip(slopes, shifts, strict=True))

        assert all(
            abs(risk(a) - risk(b)) <= lip * abs(a - b)
            for a in grid[::6]
            for b in grid[::6]
        )
        for k in (1, 2, 5):
            catalog = [F(i, k) for i in range(k + 1)]
            assert min(map(risk, catalog)) <= min(map(risk, grid)) + lip * F(1, 2 * k)


def test_proposition_4_4():
    rng = random.Random(4)
    for _ in range(300):
        wg = F(rng.randint(1, 5), 2)
        g2 = F(rng.randint(0, 5), 3)
        g1 = g2 + F(rng.randint(1, 5), 3)
        n1, n2 = F(rng.randint(-5, 5), 4), F(rng.randint(-5, 5), 4)
        threshold = (n2 - n1) / (wg * (g1 - g2))
        for gamma in (threshold, threshold + F(1, 7), threshold - F(1, 7)):
            s1, s2 = wg * gamma * g1 + n1, wg * gamma * g2 + n2
            assert (s2 < s1) == (gamma > threshold)
            assert (s2 == s1) == (gamma == threshold)


def test_surrogate_order_is_not_risk_order():
    for gamma in (F(1, 10), F(1), F(10)):
        g1, g2, geo1, geo2 = F(1), HALF, F(0), gamma / 2
        assert geo1 <= gamma * g1 and geo2 <= gamma * g2
        assert gamma * g2 < gamma * g1  # the surrogate prefers design 2
        assert geo1 < geo2  # the risk prefers design 1


def test_lemma_b_1():
    units = [tuple(int(i == k) for i in range(6)) for k in range(6)]
    rng = random.Random(5)
    seen = 0
    for _ in range(4000):
        q = [
            [tuple(rng.randint(0, 1) for _ in range(6)) for _ in range(2)]
            for _ in range(2)
        ]
        optimal = all(
            sum(w * a for w, a in zip(u, q[0][t], strict=True))
            <= sum(w * a for w, a in zip(u, q[1][t], strict=True))
            for u in units
            for t in range(2)
        )
        dominant = all(
            a <= b for t in range(2) for a, b in zip(q[0][t], q[1][t], strict=True)
        )
        assert optimal == dominant
        seen += dominant
    assert seen > 0


# --- Theorem 4.5 ----------------------------------------------------------------------------

WEIGHTS = tuple(map(F, ("1", "0.80", "0.75", "0.45", "0.45", "0.65")))


def risk(w, x):
    return sum((a * b for a, b in zip(w, x, strict=True)), F(0))


def check_selector(q, qh, eps):
    best, besth = min(q), min(qh)
    optimal = [d for d in range(len(q)) if q[d] == best]
    rest = [q[d] - best for d in range(len(q)) if q[d] != best]
    for d in (d for d in range(len(q)) if qh[d] == besth):
        assert q[d] - best <= 2 * eps
        if not rest or min(rest) > 2 * eps:
            assert d in optimal
    for kappa in (F(-1, 5), F(0), eps, 2 * eps, 5 * eps):
        for d in range(len(q)):
            if qh[d] <= besth + kappa:
                assert q[d] - best <= kappa + 2 * eps
    assert all(qh[d] <= besth + 2 * eps for d in optimal)


def test_theorem_4_5():
    rng = random.Random(6)
    for _ in range(300):
        errs = [F(rng.randint(0, 3), 20) for _ in range(6)]
        eps = risk(WEIGHTS, errs)
        x = [
            [[F(rng.randint(0, 6), 6) for _ in range(6)] for _ in range(2)]
            for _ in range(3)
        ]
        xh = [
            [
                [a + rng.choice((-1, 0, 1)) * e for a, e in zip(c, errs, strict=True)]
                for c in d
            ]
            for d in x
        ]
        for d, dh in zip(x, xh, strict=True):
            for c, ch in zip(d, dh, strict=True):
                assert abs(risk(WEIGHTS, ch) - risk(WEIGHTS, c)) <= eps
        q = [max(risk(WEIGHTS, c) for c in d) for d in x]
        qh = [max(risk(WEIGHTS, c) for c in d) for d in xh]
        check_selector(q, qh, eps)
    # The Lean witness.
    check_selector([F(2), F(4)], [F(21, 10), F(41, 10)], F(1, 10))


def test_theorem_4_5_is_sharp():
    eps = F(1, 10)
    # A margin of exactly 2 eps does not give recovery: the estimates tie.
    q, qh = [F(0), 2 * eps], [eps, eps]
    assert all(abs(a - b) <= eps for a, b in zip(q, qh, strict=True))
    assert min(qh) == qh[1] and q[1] - min(q) == 2 * eps
    # Covering every optimal design needs tolerance 2 eps.
    q, qh = [F(0), F(0)], [eps, -eps]
    assert qh[0] == min(qh) + 2 * eps
    # A negative weight breaks |R-hat - R| <= eps_T.
    w = (F(-1),) + (F(0),) * 5
    assert abs(risk(w, (F(1, 10),) + (F(0),) * 5)) > risk(w, (F(1, 10),) + (F(0),) * 5)


# --- Algorithm 1: the tolerance, the variance score, and the MDE ----------------------------


def test_heuristic_tolerance_certifies_nothing():
    """Paper weights and max-normalized scores; two designs, one mechanism."""
    low = (HALF, HALF, HALF, HALF, F(1), HALF)
    high = (F(1),) * 6
    q = [risk(WEIGHTS, low), risk(WEIGHTS, high)]
    qh = [
        risk(WEIGHTS, high),
        risk(WEIGHTS, low),
    ]  # the five estimated scores are swapped
    assert q == [F(91, 40), F(41, 10)]
    eps = min(qh) / 10
    shortlist = [d for d in range(2) if qh[d] <= min(qh) + 2 * eps]
    assert shortlist == [1]  # the optimal design 0 is missing
    regret = q[1] - q[0]
    assert (regret, 4 * eps) == (F(73, 40), F(91, 100))
    assert regret > 4 * eps


@pytest.mark.parametrize("m", [1, 2, 4])
def test_variance_score_moves_with_unit_size(m):
    """Eight iid fair 0/1 outcomes grouped into units of size m, all 256 outcomes enumerated."""
    n, units = 8, 8 // m
    v_mean = v_total = F(0)
    for y in product((0, 1), repeat=n):
        totals = [F(sum(y[a * m : (a + 1) * m])) for a in range(units)]
        bar = sum(totals) / units
        s2 = sum((t - bar) ** 2 for t in totals) / (units - 1)
        v_total += s2 / 2**n
        v_mean += s2 / m**2 / 2**n
    assert v_mean == F(1, 4 * m)  # falls with m
    assert v_total == F(m, 4)  # rises with m
    # Squared MDE over the squared quantile factor, per user: the same for every m.
    assert 2 * v_mean / units == F(1, 16)
    assert 2 * v_total / units / m**2 == F(1, 16)


def test_mde_formula_takes_units_per_arm():
    for n in (10, 100):
        assert F(1, n // 2) + F(1, n // 2) == 2 * F(2, n)
