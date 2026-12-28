# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact mirror of `ExperimentLib/Papers/TangLinSahni/`.

Tang, Lin & Sahni (arXiv:2311.14698v2), fractional factorial business-policy experiments. Exact
`Fraction` checks of the counting claims, the eight-arm design of Figure 2 (orthogonality,
contrast variances, aliasing, ranks), and the scalar identities; float checks of the printed
tables.

Lean names: `card_policies`, `full_param_count`, `additive_shift`, `sum_le_prod`, `sum_lt_prod`,
`mde_ratio_usecase`, `speed_usecase`, `transformed_outcome`, `erupt_unbiased`, `erupt_eq`,
`reduced_param_count`, `erupt_eq_matched_mean_iff`, `argmax_additive`, `sample_size`,
`sample_size_printed` (Counting); `lvlN`, `lvlMean`, `Orth`,
`unitCoef`, `contrast_unbiased`, `cov_zero`, `var_contrast`, `var_policy_contrast`,
`var_policy_balanced`, `aliasing_bias` (Orthogonal); `design`, `design_orth`, `design_count`,
`design_var_discount_13`, `design_var_policy_13`, `alias_spread_messaging`, `aliased_interaction`,
`design_interaction_mean`, `design_alias_bias_level_2`, `design_alias_bias_level_3`,
`design_alias_bias_spread` (Design); `two_factor_lt` (Counting); `variance_diffMeans`,
`variance_policyDiff`, `variance_ratio_policy`, `design_variance_policy_13` (Variance);
`sample_size_power`, `sample_size_printed_power` (SampleSize); `knn_biased` (Estimators).
"""

from __future__ import annotations

import math
import random
from fractions import Fraction as F
from itertools import combinations, permutations, product
from statistics import NormalDist

import pytest

# Factors: Promo Spread (0 Spread, 1 Upfront), Discount (0, 1, 2 = Levels 1, 2, 3),
# Trigger Timing (0 Ongoing, 1 Weekday), Messaging (0 Generic, 1 Merchant Recommendation).
LEVELS = (2, 3, 2, 2)
DESIGN = [
    (1, 1, 0, 0),  # T1
    (0, 0, 0, 0),  # T2
    (0, 2, 1, 0),  # T3
    (1, 1, 1, 0),  # T4
    (1, 2, 0, 1),  # T5
    (0, 1, 0, 1),  # T6
    (1, 0, 1, 1),  # T7
    (0, 1, 1, 1),  # T8
]
POLICIES = list(product(*(range(k) for k in LEVELS)))


# ---------------------------------------------------------------------------- linear algebra


def rank(rows: list[list[F]]) -> int:
    rows = [[F(x) for x in r] for r in rows]
    r = 0
    for c in range(len(rows[0])):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                k = rows[i][c] / rows[r][c]
                rows[i] = [x - k * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def inverse(m: list[list[F]]) -> list[list[F]]:
    n = len(m)
    a = [[F(x) for x in row] + [F(int(i == j)) for j in range(n)] for i, row in enumerate(m)]
    for c in range(n):
        piv = next(i for i in range(c, n) if a[i][c] != 0)
        a[c], a[piv] = a[piv], a[c]
        a[c] = [x / a[c][c] for x in a[c]]
        for i in range(n):
            if i != c and a[i][c] != 0:
                k = a[i][c]
                a[i] = [x - k * y for x, y in zip(a[i], a[c])]
    return [row[n:] for row in a]


def xrow(p: tuple[int, ...]) -> list[int]:
    """Table 1's coding: intercept, Upfront, Discount Level 2, Level 3, Weekday, Merchant Recs."""
    return [1, p[0], int(p[1] == 1), int(p[1] == 2), p[2], p[3]]


def indicator_row(p: tuple[int, ...]) -> list[int]:
    """Eq. (4)'s coding: one indicator per factor level."""
    return [int(p[f] == l) for f in range(4) for l in range(LEVELS[f])]


# ---------------------------------------------------------------------------- design helpers


def lvl_n(n, arms, f, l):
    return sum(n[a] for a in range(len(arms)) if arms[a][f] == l)


def lvl_mean(n, arms, f, l, y):
    return sum(n[a] * y[a] for a in range(len(arms)) if arms[a][f] == l) / lvl_n(n, arms, f, l)


def unit_coef(n, arms, f, l, l2, a):
    return F(int(arms[a][f] == l)) / lvl_n(n, arms, f, l) - F(int(arms[a][f] == l2)) / lvl_n(
        n, arms, f, l2
    )


def is_orth(n, arms, f, g, levels):
    tot = sum(n)
    return all(
        sum(n[a] for a in range(len(arms)) if arms[a][f] == l and arms[a][g] == m) * tot
        == lvl_n(n, arms, f, l) * lvl_n(n, arms, g, m)
        for l in range(levels[f])
        for m in range(levels[g])
    )


# ---------------------------------------------------------------------------- counting


@pytest.mark.parametrize("levels", [(2,), (2, 2), (2, 3), (2, 3, 2, 2), (3, 3, 4), (1, 2, 5)])
def test_card_policies_and_full_param_count(levels):
    n = math.prod(levels)
    assert len(list(product(*(range(k) for k in levels)))) == n
    count = 0
    for r in range(1, len(levels) + 1):
        for t in combinations(range(len(levels)), r):
            count += math.prod(levels[f] for f in t)
    assert count + 1 == math.prod(1 + k for k in levels)


def test_full_param_count_usecase():
    assert math.prod(1 + k for k in LEVELS) - 1 == 107
    assert math.prod(LEVELS) == 24


def test_full_model_counts_ordered_and_reduced():
    """The printed sums run over ordered tuples of distinct factors: `909` terms if the pattern
    continues, `107` counting each set once. Baseline coding (`reduced_param_count`) leaves `n`."""
    sizes = range(1, 5)
    ordered = sum(math.prod(LEVELS[f] for f in t) for r in sizes for t in permutations(range(4), r))
    unordered = sum(
        math.prod(LEVELS[f] for f in t) for r in sizes for t in combinations(range(4), r)
    )
    assert (ordered, unordered) == (909, 107)
    for levels in [(2,), (2, 2), LEVELS, (3, 3, 4), (1, 2, 5)]:
        reduced = sum(
            math.prod(levels[f] - 1 for f in t)
            for r in range(len(levels) + 1)
            for t in combinations(range(len(levels)), r)
        )
        assert reduced == math.prod(levels)


def test_full_model_dimension_is_n():
    """The products of level indicators span all functions of the policy: dimension `n = 24`."""
    cols = []
    for r in range(0, 5):
        for t in combinations(range(4), r):
            for lv in product(*(range(LEVELS[f]) for f in t)):
                cols.append([int(all(p[f] == l for f, l in zip(t, lv))) for p in POLICIES])
    assert len(cols) == 108
    assert rank([list(r) for r in zip(*cols)]) == 24


def test_additive_model_rank():
    """Eq. (4) has 9 coefficients and rank 6; the design identifies all six."""
    assert sum(LEVELS) == 9
    assert rank([indicator_row(p) for p in POLICIES]) == 6
    assert rank([indicator_row(p) for p in DESIGN]) == 6
    assert rank([xrow(p) for p in DESIGN]) == 6


def test_additive_shift():
    rng = random.Random(0)
    beta = [[F(rng.randint(-5, 5)) for _ in range(k)] for k in LEVELS]
    c = F(7, 3)
    shifted = [list(b) for b in beta]
    shifted[0] = [b + c for b in shifted[0]]
    shifted[2] = [b - c for b in shifted[2]]
    for p in POLICIES:
        assert sum(beta[f][p[f]] for f in range(4)) == sum(shifted[f][p[f]] for f in range(4))


@pytest.mark.parametrize("nf", [1, 2, 3, 4])
def test_sum_le_prod(nf):
    for levels in product(range(2, 6), repeat=nf):
        s, p = sum(levels), math.prod(levels)
        assert s <= p
        if nf >= 3:
            assert s < p
        if s == p:
            assert levels in [(k,) for k in range(2, 6)] + [(2, 2)]
        if nf == 2 and levels != (2, 2):  # `two_factor_lt`
            assert s < p


def test_ratio_counterexamples():
    assert sum((2,)) == math.prod((2,))
    assert sum((2, 2)) == math.prod((2, 2))
    assert sum((2, 1)) > math.prod((2, 1))


def test_mde_and_speed_usecase():
    ratio = F(sum(LEVELS), math.prod(LEVELS))
    assert ratio == F(3, 8)
    assert 0.61 < math.sqrt(ratio) < 0.62
    assert math.isclose(math.sqrt(ratio), 0.6124, abs_tol=1e-4)
    assert 1 / ratio == F(8, 3)
    assert 1 / ratio - 1 == F(5, 3)
    assert 1 - F(8, 24) == F(2, 3)


# ---------------------------------------------------------------------------- the design


def test_design_matches_table_5_in_sample_column():
    in_sample = {
        ("Upfront", "Level2", "Ongoing", "Generic"),
        ("Upfront", "Level2", "weekday only", "Generic"),
        ("Upfront", "Level3", "Ongoing", "Mxrec"),
        ("Spread", "Level3", "weekday only", "Generic"),
        ("Spread", "Level2", "Ongoing", "Mxrec"),
        ("Spread", "Level2", "weekday only", "Mxrec"),
        ("Upfront", "Level1", "weekday only", "Mxrec"),
        ("Spread", "Level1", "Ongoing", "Generic"),
    }
    names = (
        ("Spread", "Upfront"),
        ("Level1", "Level2", "Level3"),
        ("Ongoing", "weekday only"),
        ("Generic", "Mxrec"),
    )
    assert {tuple(names[f][p[f]] for f in range(4)) for p in DESIGN} == in_sample
    assert len(set(DESIGN)) == 8


def test_design_counts():
    cnt = [[sum(1 for p in DESIGN if p[f] == l) for l in range(3)] for f in range(4)]
    assert cnt == [[4, 4, 0], [2, 4, 2], [4, 4, 0], [4, 4, 0]]


def test_design_orthogonal():
    n = [F(1)] * 8
    for f, g in combinations(range(4), 2):
        assert is_orth(n, DESIGN, f, g, LEVELS)


def test_no_equal_arm_design_with_balanced_discount():
    """Eight equal arms cannot give each of three levels a third of the units."""
    assert 8 % 3 != 0


def test_contrast_unbiased_on_design():
    rng = random.Random(1)
    n = [F(5)] * 8
    for _ in range(20):
        beta = [[F(rng.randint(-9, 9), rng.randint(1, 4)) for _ in range(k)] for k in LEVELS]
        y = [sum(beta[f][p[f]] for f in range(4)) for p in DESIGN]
        for f in range(4):
            for l, l2 in combinations(range(LEVELS[f]), 2):
                diff = lvl_mean(n, DESIGN, f, l, y) - lvl_mean(n, DESIGN, f, l2, y)
                assert diff == beta[f][l] - beta[f][l2]
                # `contrast_eq`
                assert diff == sum(
                    n[a] * unit_coef(n, DESIGN, f, l, l2, a) * y[a] for a in range(8)
                )


def test_contrast_biased_without_orthogonality():
    """Drop arm T8: Spread and Discount lose proportional frequencies and the contrast is biased."""
    arms = DESIGN[:7]
    n = [F(1)] * 7
    assert not is_orth(n, arms, 0, 1, LEVELS)
    beta = [[F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(0)], [F(0), F(0)]]
    y = [sum(beta[f][p[f]] for f in range(4)) for p in arms]
    assert lvl_mean(n, arms, 0, 1, y) - lvl_mean(n, arms, 0, 0, y) != 0


def test_design_variances():
    k = F(3)
    n = [k] * 8
    big_i = 8 * k

    def cov(f, l, l2, g, m, m2):
        return sum(
            n[a] * unit_coef(n, DESIGN, f, l, l2, a) * unit_coef(n, DESIGN, g, m, m2, a)
            for a in range(8)
        )

    for f in (0, 2, 3):
        assert cov(f, 0, 1, f, 0, 1) == F(4) / big_i
    assert cov(1, 0, 1, 1, 0, 1) == F(6) / big_i
    assert cov(1, 1, 2, 1, 1, 2) == F(6) / big_i
    assert cov(1, 0, 2, 1, 0, 2) == F(8) / big_i  # the paper's 2 L_f / I is 6 / I
    for f, g in combinations(range(4), 2):
        for l, l2 in combinations(range(LEVELS[f]), 2):
            for m, m2 in combinations(range(LEVELS[g]), 2):
                assert cov(f, l, l2, g, m, m2) == 0


def test_design_var_policy():
    k = F(2)
    n = [k] * 8
    big_i = 8 * k

    def var(p, q):
        tot = F(0)
        for a in range(8):
            c = sum(unit_coef(n, DESIGN, f, p[f], q[f], a) for f in range(4) if p[f] != q[f])
            tot += n[a] * c * c
        return tot

    assert var((0, 0, 0, 0), (1, 2, 1, 1)) == F(20) / big_i
    assert var((0, 0, 0, 0), (1, 1, 1, 1)) == F(18) / big_i
    assert var((0, 1, 0, 0), (1, 2, 1, 1)) == F(18) / big_i
    assert F(2) / big_i * sum(LEVELS) == F(18) / big_i
    # A/B/n with 24 equal arms: 2 n / I
    assert F(2) * 24 / big_i == F(48) / big_i
    assert F(20, 48) == F(5, 12)


def test_var_policy_balanced_full_factorial():
    """On the full factorial with equal arms the paper's `(2/I) sum L_f` is exact."""
    n = [F(1)] * 24
    big_i = F(24)
    for f, g in combinations(range(4), 2):
        assert is_orth(n, POLICIES, f, g, LEVELS)
    p, q = (0, 0, 0, 0), (1, 2, 1, 1)
    tot = F(0)
    for a in range(24):
        c = sum(unit_coef(n, POLICIES, f, p[f], q[f], a) for f in range(4))
        tot += n[a] * c * c
    assert tot == F(2) / big_i * sum(LEVELS)


def test_variance_by_enumeration_and_ratio():
    """`variance_diffMeans`, `design_variance_policy_13`: with one unit per arm and independent
    outcomes equal to 1 or -1 with probability 1/2 (variance 1), the variance over all 256 outcome
    vectors is the sum of squared unit weights. `variance_ratio_policy`: 24/9 on the factorial."""
    n = [F(1)] * 8

    def weights(p, q):
        return [
            sum(unit_coef(n, DESIGN, f, p[f], q[f], a) for f in range(4) if p[f] != q[f])
            for a in range(8)
        ]

    cases = [((0, 2, 0, 0), (0, 0, 0, 0), F(8, 8)), ((1, 2, 1, 1), (0, 0, 0, 0), F(20, 8))]
    for p, q, want in cases:
        c = weights(p, q)
        vals = [sum(ci * yi for ci, yi in zip(c, y)) for y in product((-1, 1), repeat=8)]
        mean = sum(vals) / len(vals)
        assert mean == 0
        assert sum(v * v for v in vals) / len(vals) == want
    full = [F(1)] * 24
    var_fact = sum(
        sum(unit_coef(full, POLICIES, f, 1, 0, a) for f in range(4)) ** 2 for a in range(24)
    )
    assert F(2) / var_fact == F(24, 9)  # one unit per policy: the A/B comparison has variance 2


def test_ols_variances_match_contrasts_and_table_1():
    """OLS on the design with Table 1's coding has `(X'X)^{-1}` diagonal `(7, 4, 6, 8, 4, 4)/8`."""
    x = [xrow(p) for p in DESIGN]
    xtx = [[sum(F(r[i] * r[j]) for r in x) for j in range(6)] for i in range(6)]
    g = inverse(xtx)
    assert [8 * g[i][i] for i in range(6)] == [7, 4, 6, 8, 4, 4]
    assert 8 * (g[2][2] + g[3][3] - 2 * g[2][3]) == 6  # Level 3 against Level 2
    # Table 1: standard errors implied by Coef / t
    coef = [7.35231, 0.12905, 0.40757, 0.41950, -0.01350, -0.02732]
    tval = [61.032, 1.414, 3.648, 3.253, -0.147, -0.298]
    se = [c / t for c, t in zip(coef, tval)]
    want = [math.sqrt(v / 4) for v in (7, 4, 6, 8, 4, 4)]
    for s, w in zip(se, want):
        assert math.isclose(s / se[1], w, rel_tol=0.01)
    assert not math.isclose(se[3] / se[1], math.sqrt(6 / 4), rel_tol=0.1)


def test_table_1_std_err_column_is_scaled_coef():
    coef = [7.35231, 0.12905, 0.40757, 0.41950, -0.01350, -0.02732]
    printed_se = [23.08625, 0.40522, 1.27977, 1.31723, -0.04239, -0.08578]
    for c, s in zip(coef, printed_se):
        assert math.isclose(s, 3.14 * c, abs_tol=6e-6)
    assert any(s < 0 for s in printed_se)


def test_aliasing():
    for p in DESIGN:
        assert (p[1] == 1) == (p[0] != p[3])
        if p[1] != 1:
            assert (p[1] == 2) == (p[2] != p[3])
    held_out = (1, 0, 0, 0)
    assert held_out not in DESIGN
    assert int(held_out[1] == 1) != int(held_out[0] != held_out[3])


def test_aliasing_bias():
    """`aliasing_bias` on the design, for an arbitrary departure `x` from additivity, and the
    Spread x Messaging interaction: all of it lands on Discount Level 2 against Level 1."""
    rng = random.Random(5)
    n = [F(3)] * 8
    for _ in range(20):
        beta = [[F(rng.randint(-9, 9), rng.randint(1, 4)) for _ in range(k)] for k in LEVELS]
        gamma = F(rng.randint(-9, 9), rng.randint(1, 4))
        x = [F(rng.randint(-5, 5)) for _ in range(8)]
        y = [sum(beta[f][p[f]] for f in range(4)) + gamma * x[a] for a, p in enumerate(DESIGN)]
        for f in range(4):
            for l, l2 in combinations(range(LEVELS[f]), 2):
                diff = lvl_mean(n, DESIGN, f, l, y) - lvl_mean(n, DESIGN, f, l2, y)
                shift = lvl_mean(n, DESIGN, f, l, x) - lvl_mean(n, DESIGN, f, l2, x)
                assert diff == beta[f][l] - beta[f][l2] + gamma * shift
    inter = [F(int(p[0] != p[3])) for p in DESIGN]
    assert [lvl_mean(n, DESIGN, 1, l, inter) for l in range(3)] == [0, 1, 0]
    for f in (0, 2, 3):
        assert lvl_mean(n, DESIGN, f, 0, inter) == lvl_mean(n, DESIGN, f, 1, inter) == F(1, 2)
    beta = [[F(1), F(4)], [F(2), F(-3), F(5)], [F(0), F(7)], [F(6), F(1)]]
    gamma = F(11, 2)
    y = [sum(beta[f][p[f]] for f in range(4)) + gamma * inter[a] for a, p in enumerate(DESIGN)]
    assert lvl_mean(n, DESIGN, 1, 1, y) - lvl_mean(n, DESIGN, 1, 0, y) == beta[1][1] - beta[1][0] + gamma
    assert lvl_mean(n, DESIGN, 1, 2, y) - lvl_mean(n, DESIGN, 1, 0, y) == beta[1][2] - beta[1][0]
    assert lvl_mean(n, DESIGN, 0, 1, y) - lvl_mean(n, DESIGN, 0, 0, y) == beta[0][1] - beta[0][0]


def test_validation_ranks():
    """Interactions span 18 dimensions; eight arms leave 2 lack-of-fit contrasts; a ninth arm adds
    one. The eight 'differences' of Section 6.1.1 have rank 3 for every choice of ninth arm."""
    assert len(POLICIES) - 6 == 18
    x = [[F(v) for v in xrow(p)] for p in DESIGN]
    xtx = [[sum(r[i] * r[j] for r in x) for j in range(6)] for i in range(6)]
    g = inverse(xtx)
    xg = [[sum(r[i] * g[i][j] for i in range(6)) for j in range(6)] for r in x]
    hat = [[sum(xg[i][c] * x[j][c] for c in range(6)) for j in range(8)] for i in range(8)]
    resid = [[F(int(i == j)) - hat[i][j] for j in range(8)] for i in range(8)]
    assert rank(resid) == 2
    for p9 in POLICIES:
        if p9 in DESIGN:
            continue
        x9 = [F(v) for v in xrow(p9)]
        w9 = [sum(x9[i] * sum(g[i][c] * x[j][c] for c in range(6)) for i in range(6)) for j in range(8)]
        rows = []
        for i in range(8):
            # (ybar_9 - ybar_i) - (fit_9 - fit_i) as a function of the nine arm means
            r = [-w9[j] + hat[i][j] - F(int(i == j)) for j in range(8)] + [F(1)]
            rows.append(r)
        assert rank(rows) == 3


# ---------------------------------------------------------------------------- scalar identities


def test_transformed_outcome():
    rng = random.Random(2)
    for _ in range(50):
        e = F(rng.randint(1, 9), 10)
        ya, yb, yc = (F(rng.randint(-9, 9)) for _ in range(3))
        two = e * ((1 - e) / (e * (1 - e)) * ya) + (1 - e) * ((0 - e) / (e * (1 - e)) * yb)
        assert two == ya - yb
        eb = (1 - e) * F(rng.randint(1, 9), 10)
        ec = 1 - e - eb
        three = (
            e * ((1 - e) / (e * (1 - e)) * ya)
            + eb * ((0 - e) / (e * (1 - e)) * yb)
            + ec * ((0 - e) / (e * (1 - e)) * yc)
        )
        assert three == ya - (eb * yb + ec * yc) / (1 - e)


def test_erupt():
    rng = random.Random(3)
    for _ in range(50):
        k = rng.randint(2, 6)
        w = [F(rng.randint(1, 9)) for _ in range(k)]
        e = [x / sum(w) for x in w]
        y = [F(rng.randint(-9, 9)) for _ in range(k)]
        star = rng.randrange(k)
        assert sum(e[a] * ((y[a] if a == star else 0) / e[star]) for a in range(k)) == y[star]
    # `erupt_eq` and `erupt_ne_matched_mean`
    ys = [F(3), F(5), F(-2)]
    e, big_n = F(1, 4), F(10)
    assert sum(v / e for v in ys) / big_n == F(len(ys)) / (e * big_n) * (sum(ys) / len(ys))
    assert sum(F(1) / F(1, 2) for _ in range(2)) / 2 == 2
    assert sum(F(1) for _ in range(2)) / 2 == 1
    # `erupt_eq_matched_mean_iff`: equal exactly when m = eN or the matched outcomes sum to 0
    for ys in product((F(-1), F(0), F(2)), repeat=3):
        for e in (F(1, 4), F(1, 2)):
            for big_n in (3, 6, 12):
                equal = sum(v / e for v in ys) / big_n == sum(ys) / 3
                assert equal == (3 == e * big_n or sum(ys) == 0)


def test_knn_is_biased():
    """Eq. (10), `knn_biased`: units at x = 0, 1, 3 with outcome x under both policies (no effect),
    one at random on A, K = 1, target x = 0. The estimates are -1, 1, 3, with mean 1."""
    xs = [F(0), F(1), F(3)]

    def estimates(k, units_a, target):
        out = []
        for a in combinations(range(len(xs)), units_a):
            b = [u for u in range(len(xs)) if u not in a]
            near = lambda g: sorted(g, key=lambda u: abs(xs[u] - target))[:k]  # noqa: E731
            out.append(sum(xs[u] for u in near(a)) / k - sum(xs[u] for u in near(b)) / k)
        return out

    est = estimates(1, 1, F(0))
    assert est == [-1, 1, 3]
    assert sum(est) / 3 == 1
    # the difference in means over all units on A and on B is unbiased in the same experiment
    full = [xs[a] - (sum(xs) - xs[a]) / 2 for a in range(3)]
    assert sum(full) == 0


def test_argmax_additive():
    rng = random.Random(4)
    for _ in range(20):
        beta = [[F(rng.randint(-9, 9)) for _ in range(k)] for k in LEVELS]
        best = tuple(max(range(k), key=lambda l, f=f: beta[f][l]) for f, k in enumerate(LEVELS))
        top = sum(beta[f][best[f]] for f in range(4))
        assert all(sum(beta[f][p[f]] for f in range(4)) <= top for p in POLICIES)


def test_sample_size():
    nd = NormalDist()
    sigma, d = 2.0, 0.3
    for alpha_q in (0.95, 0.975):
        z = nd.inv_cdf(alpha_q) + nd.inv_cdf(0.8)
        n = 2 * (z * sigma / d) ** 2
        assert math.isclose(z * sigma * math.sqrt(2 / n), d)
        n_printed = (z * sigma / d) ** 2
        assert math.isclose(z * sigma * math.sqrt(2 / n_printed), math.sqrt(2) * d)
        power = nd.cdf(d / (sigma * math.sqrt(2 / n_printed)) - nd.inv_cdf(alpha_q))
        assert 0.50 < power < 0.55
        # `sample_size_printed_power`
        za_, zb_ = nd.inv_cdf(alpha_q), nd.inv_cdf(0.8)
        assert math.isclose(power, nd.cdf((za_ + zb_) / math.sqrt(2) - za_))
        # `sample_size_power`: the corrected n gives power exactly 0.8, a smaller n less
        for scale, sign in ((1.0, 0), (1.01, 1), (0.99, -1)):
            pw = nd.cdf(d / (sigma * math.sqrt(2 / (scale * n))) - za_)
            assert math.isclose(pw, 0.8) if sign == 0 else (pw > 0.8) == (sign > 0)
    za = nd.inv_cdf(0.95)
    assert math.isclose(nd.cdf((za + nd.inv_cdf(0.8)) / math.sqrt(2) - za), 0.5451, abs_tol=1e-4)


# ---------------------------------------------------------------------------- printed tables

T1 = {"int": 7.35231, "upfront": 0.12905, "l2": 0.40757, "l3": 0.41950, "weekday": -0.01350, "mxrec": -0.02732}

T5 = [
    ((1, 2, 0, 0), 7.90091, False), ((1, 1, 0, 0), 7.88897, True), ((1, 2, 1, 0), 7.88752, False),
    ((1, 1, 1, 0), 7.87558, True), ((1, 2, 0, 1), 7.87374, True), ((1, 1, 0, 1), 7.86181, False),
    ((1, 2, 1, 1), 7.86036, False), ((1, 1, 1, 1), 7.84842, False), ((0, 2, 0, 0), 7.77188, False),
    ((0, 1, 0, 0), 7.75994, False), ((0, 2, 1, 0), 7.75849, True), ((0, 1, 1, 0), 7.74656, False),
    ((0, 2, 0, 1), 7.74472, False), ((0, 1, 0, 1), 7.73278, True), ((0, 2, 1, 1), 7.73133, False),
    ((0, 1, 1, 1), 7.71939, True), ((1, 0, 0, 0), 7.48146, False), ((1, 0, 1, 0), 7.46807, False),
    ((1, 0, 0, 1), 7.45429, False), ((1, 0, 1, 1), 7.44091, True), ((0, 0, 0, 0), 7.35242, True),
    ((0, 0, 1, 0), 7.33904, False), ((0, 0, 0, 1), 7.32526, False), ((0, 0, 1, 1), 7.31188, False),
]


def test_table_5_matches_table_1_and_design():
    assert {p for p, _, _ in T5} == set(POLICIES)
    assert {p for p, _, ins in T5 if ins} == set(DESIGN)
    for p, profit, _ in T5:
        pred = (
            T1["int"] + T1["upfront"] * p[0] + T1["l2"] * (p[1] == 1) + T1["l3"] * (p[1] == 2)
            + T1["weekday"] * p[2] + T1["mxrec"] * p[3]
        )
        assert math.isclose(pred, profit, abs_tol=5e-4)
    best = max(T5, key=lambda r: r[1])
    assert best[0] == (1, 2, 0, 0) and not best[2]
    best_in = max((r for r in T5 if r[2]), key=lambda r: r[1])
    gain = best[1] / best_in[1] - 1
    assert math.isclose(gain, 0.0015, abs_tol=1e-4)  # the text says 1%


def test_table_3_matches_table_2():
    t2 = {
        "int": 1.25977, "upfront": 0.26784, "l3": 0.93321, "l2": 0.63302, "weekday": 0.36361,
        "mxrec": 0.01256, "x": 0.23864, "upfront:x": -0.00534, "l3:x": -0.01947, "l2:x": -0.00848,
        "weekday:x": -0.01476, "mxrec:x": -0.00126,
    }
    rows = [
        (("upfront", "l3", "weekday", "mxrec"), 2.837, 0.1975),
        (("upfront", "l3", "weekday"), 2.824, 0.1986),
        (("upfront", "l3"), 2.461, 0.2134),
        (("upfront", "l2"), 2.160, 0.2247),
        (("l2",), 1.893, 0.2301),
        ((), 1.260, 0.2385),
    ]
    for on, icpt, slope in rows:
        assert math.isclose(t2["int"] + sum(t2[k] for k in on), icpt, abs_tol=1e-3)
        assert math.isclose(t2["x"] + sum(t2[k + ":x"] for k in on), slope, abs_tol=6e-4)
    # the weekday effect changes sign near 25, as the text says
    assert math.isclose(t2["weekday"] / -t2["weekday:x"], 24.6, abs_tol=0.1)


def test_table_1_most_significant_coefficient():
    """The text says Level 3 is the largest and most significant; Level 2 has the larger t."""
    level2, level3 = (0.40757, 3.648), (0.41950, 3.253)
    assert level3[0] > level2[0] and level3[1] < level2[1]


def test_table_2_std_errs_are_consistent_with_t():
    """The standard errors are 3.14 times a number rounded to three decimals. Allowing for that
    rounding, every one agrees with `coef / t`."""
    rows = [
        (1.25977, 0.21980, 5.734), (0.26784, 0.16642, 1.602), (0.93321, 0.23550, 3.951),
        (0.63302, 0.20410, 3.089), (0.36361, 0.16642, 2.176), (0.01256, 0.16642, 0.076),
        (0.23864, 0.00628, 33.103), (-0.00534, 0.00628, -0.998), (-0.01947, 0.00628, -2.520),
        (-0.00848, 0.00628, -1.237), (-0.01476, 0.00628, -2.681), (-0.00126, 0.00628, -0.212),
    ]
    for c, se, t in rows:
        lo, hi = abs(c) / (abs(t) + 5e-4), abs(c) / (abs(t) - 5e-4)
        assert lo <= se + 3.14 * 5e-4 and se - 3.14 * 5e-4 <= hi
    ses = [0.21980, 0.16642, 0.23550, 0.20410, 0.16642, 0.16642, 0.00628, 0.00628, 0.00628, 0.00628, 0.00628, 0.00628]
    for s in ses:
        q = s / 0.00314
        assert math.isclose(q, round(q), abs_tol=1e-6)


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
