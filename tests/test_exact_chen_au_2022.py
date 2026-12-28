"""Exact checks for Chen and Au (2022), "Robust causal inference for incremental return on ad
spend with randomized paired geo experiments" (Ann. Appl. Stat. 16(1)).

Mirrors `ExperimentLib/Papers/ChenAu/`. Every computation uses `Fraction`, so the checks are
exact. The randomization laws are finite (uniform signs within pairs, uniform subsets of a fixed
size), and are enumerated in full.
"""

from __future__ import annotations

import itertools
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------------------------
# helpers


def trimmed_sum(v, m):
    """Sum of the order statistics v_(m+1), ..., v_(n-m) (1-based), as in (5.1)."""
    s = sorted(v)
    n = len(s)
    return sum(s[m : n - m], F(0))


def trimmed_mean(v, m):
    n = len(v)
    return trimmed_sum(v, m) / (n - 2 * m)


def eps(x, y, theta):
    return [yi - theta * xi for xi, yi in zip(x, y)]


def sym_dev(v, m):
    """D_{n lambda} of (5.3)."""
    s = sorted(v)
    n = len(s)
    return sum((abs(s[k] + s[n - 1 - k]) for k in range(m, n - m)), F(0)) / (n - 2 * m)


def breakpoints(x, y):
    n = len(x)
    out = set()
    for i in range(n):
        for j in range(i + 1, n):
            if x[i] != x[j]:
                out.add((y[j] - y[i]) / (x[j] - x[i]))
    return sorted(out)


def roots_brute(x, y, m):
    """All roots of the trimmed-mean equation (5.2), found exactly.

    Between consecutive breakpoints the order of the residuals is fixed, so the trimmed sum is
    affine there. Returns a sorted list of isolated roots, or None when a whole interval solves
    (5.2).
    """
    bps = breakpoints(x, y)
    cells = []
    if bps:
        cells.append((None, bps[0]))
        cells.extend(itertools.pairwise(bps))
        cells.append((bps[-1], None))
    else:
        cells.append((None, None))
    roots = {b for b in bps if trimmed_sum(eps(x, y, b), m) == 0}
    for lo, hi in cells:
        if lo is None and hi is None:
            a, b = F(0), F(1)
        elif lo is None:
            a, b = hi - 2, hi - 1
        elif hi is None:
            a, b = lo + 1, lo + 2
        else:
            a, b = lo + (hi - lo) / 3, lo + 2 * (hi - lo) / 3
        fa = trimmed_sum(eps(x, y, a), m)
        fb = trimmed_sum(eps(x, y, b), m)
        slope = (fb - fa) / (b - a)
        if slope == 0:
            if fa == 0:
                return None
            continue
        r = a - fa / slope
        if (lo is None or r > lo) and (hi is None or r < hi):
            roots.add(r)
    return sorted(roots)


def algorithm_1(x, y, m, *, fixed=False):
    """Algorithm 1 (Appendix A.1), transcribed literally.

    With `fixed=True`, the root candidate of the leftmost cell is also recorded, which the
    printed algorithm omits.
    """
    n = len(x)
    order = sorted(range(n), key=lambda i: x[i])
    x = [x[i] for i in order]
    y = [y[i] for i in order]
    pairs = sorted(
        ((y[j] - y[i]) / (x[j] - x[i]), i, j) for i in range(n) for j in range(i + 1, n)
    )
    untrimmed = {i for i in range(n) if m <= i < n - m}  # 0-based {i : m < i <= n - m}
    a = sum((y[i] for i in untrimmed), F(0))
    b = sum((x[i] for i in untrimmed), F(0))
    theta1, theta2 = [], []
    if fixed:
        theta1.append(a / b if b != 0 else None)
        theta2.append(None)  # -infinity
    for th, i, j in pairs:
        if i in untrimmed and j not in untrimmed:
            untrimmed = (untrimmed | {j}) - {i}
            a, b = a + y[j] - y[i], b + x[j] - x[i]
        elif j in untrimmed and i not in untrimmed:
            untrimmed = (untrimmed | {i}) - {j}
            a, b = a + y[i] - y[j], b + x[i] - x[j]
        else:
            continue
        theta1.append(a / b if b != 0 else None)
        theta2.append(th)
    theta2.append(None)  # +infinity
    out = []
    for k, cand in enumerate(theta1):
        if cand is None:
            continue
        lo, hi = theta2[k], theta2[k + 1]
        if (lo is None or lo <= cand) and (hi is None or cand <= hi):
            out.append(cand)
    return sorted(set(out))


def sgn(a):
    return (a > 0) - (a < 0)


def signs(n):
    return list(itertools.product((1, -1), repeat=n))


def law(values):
    out = {}
    for v in values:
        out[v] = out.get(v, 0) + 1
    return out


def is_symmetric(dist):
    return all(dist.get(-k, 0) == c for k, c in dist.items())


# ---------------------------------------------------------------------------------------------
# Section 1 and 3: Lemma 1, Proposition 1, (3.3)


def test_lemma_1():
    rng = random.Random(1)
    for _ in range(200):
        rt, rc, st, sc = (F(rng.randint(-50, 50)) for _ in range(4))
        if st == sc:
            continue
        th = (rt - rc) / (st - sc)
        assert rt - th * st == rc - th * sc


def test_lemma_1_needs_nonzero_spend_difference():
    # With S^T = S^C, (1.1) is 0/0; the convention 0/0 = 0 used in Lean makes the identity false.
    rt, rc, st, sc = F(3), F(1), F(2), F(2)
    th = F(0)
    assert rt - th * st != rc - th * sc


def test_proposition_1_complete_randomization():
    rng = random.Random(2)
    for N in range(2, 7):
        for k in range(1, N):
            z = [F(rng.randint(-9, 9)) for _ in range(N)]
            subsets = list(itertools.combinations(range(N), k))
            for h in (lambda t: t, lambda t: t * t, lambda t: F(int(t > 0))):
                treated = sum(sum(h(z[g]) for g in T) / k for T in subsets) / len(
                    subsets
                )
                control = sum(
                    sum(h(z[g]) for g in range(N) if g not in T) / (N - k)
                    for T in subsets
                ) / len(subsets)
                pop = sum(h(t) for t in z) / N
                assert treated == control == pop


def test_eq_3_3_root_and_coincidence_with_1_3():
    rng = random.Random(3)
    for _ in range(100):
        n = rng.randint(1, 6)
        s = [[F(rng.randint(0, 20)) for _ in range(2)] for _ in range(n)]
        r = [[F(rng.randint(0, 50)) for _ in range(2)] for _ in range(n)]
        c = [
            rng.randint(0, 1) for _ in range(n)
        ]  # index of the treated geo in each pair
        x = [s[i][c[i]] - s[i][1 - c[i]] for i in range(n)]
        y = [r[i][c[i]] - r[i][1 - c[i]] for i in range(n)]
        if sum(x) == 0:
            continue
        th = sum(y) / sum(x)
        assert sum(eps(x, y, th)) == 0
        mean_t_r = sum(r[i][c[i]] for i in range(n)) / n
        mean_c_r = sum(r[i][1 - c[i]] for i in range(n)) / n
        mean_t_s = sum(s[i][c[i]] for i in range(n)) / n
        mean_c_s = sum(s[i][1 - c[i]] for i in range(n)) / n
        assert (mean_t_r - mean_c_r) / (mean_t_s - mean_c_s) == th


# ---------------------------------------------------------------------------------------------
# Propositions 2 and 3


def test_proposition_2_structure():
    rng = random.Random(4)
    theta = F(3)
    for _ in range(50):
        n = rng.randint(1, 4)
        z = [[F(rng.randint(-9, 9)) for _ in range(2)] for _ in range(n)]
        for a in signs(n):
            # Interference: spends depend on the whole assignment; Assumptions 0 and 1 fix Z.
            s = [[F(rng.randint(0, 9)) + sum(a) for _ in range(2)] for _ in range(n)]
            r = [[z[i][j] + theta * s[i][j] for j in range(2)] for i in range(n)]
            x = [(s[i][0] - s[i][1]) * a[i] for i in range(n)]
            y = [(r[i][0] - r[i][1]) * a[i] for i in range(n)]
            e = eps(x, y, theta)
            assert e == [(z[i][0] - z[i][1]) * a[i] for i in range(n)]


def test_proposition_3_sign_statistic_with_zero_is_not_symmetric():
    d = [F(0)]
    dist = law(
        sum(F(int(di * ai > 0)) - F(1, 2) for di, ai in zip(d, a)) for a in signs(1)
    )
    assert dist == {F(-1, 2): 2}
    assert not is_symmetric(dist)
    # Two pairs, one perfectly matched: centred at -1/2.
    d = [F(0), F(5)]
    dist = law(
        sum(F(int(di * ai > 0)) - F(1, 2) for di, ai in zip(d, a)) for a in signs(2)
    )
    assert dist == {F(-1): 2, F(0): 2}
    assert not is_symmetric(dist)


def test_proposition_3_sign_statistic_without_zeros():
    rng = random.Random(5)
    for _ in range(100):
        n = rng.randint(1, 6)
        d = [F(rng.choice([-1, 1]) * rng.randint(1, 9)) for _ in range(n)]
        dist = law(
            sum(F(int(di * ai > 0)) - F(1, 2) for di, ai in zip(d, a)) for a in signs(n)
        )
        ref = law(sum(F(int(ai > 0)) - F(1, 2) for ai in a) for a in signs(n))
        assert dist == ref
        assert is_symmetric(dist)


def ranks(v):
    """Ranks of |v| with ties given the largest rank (any tie convention works below)."""
    return [sum(1 for u in v if abs(u) <= abs(w)) for w in v]


def test_proposition_3_wilcoxon_always_symmetric():
    rng = random.Random(6)
    for _ in range(100):
        n = rng.randint(1, 6)
        d = [F(rng.randint(-3, 3)) for _ in range(n)]  # zeros and ties allowed
        vals = []
        for a in signs(n):
            e = [di * ai for di, ai in zip(d, a)]
            rk = ranks(e)
            vals.append(sum(sgn(ei) * ri for ei, ri in zip(e, rk)))
        dist = law(vals)
        assert is_symmetric(dist)
        # The law depends only on |d|: flip the signs of d and nothing changes.
        rk0 = ranks(d)
        ref = law(
            sum(abs(sgn(di)) * ri * ai for di, ri, ai in zip(d, rk0, a))
            for a in signs(n)
        )
        assert dist == ref


# ---------------------------------------------------------------------------------------------
# Section 5


def test_eq_5_2_trimmed_mean_has_mean_zero():
    rng = random.Random(7)
    for _ in range(60):
        n = rng.randint(1, 6)
        m = rng.randint(0, (n - 1) // 2)
        d = [F(rng.randint(-9, 9)) for _ in range(n)]
        vals = [trimmed_mean([di * ai for di, ai in zip(d, a)], m) for a in signs(n)]
        assert sum(vals) == 0
        assert is_symmetric(law(vals))


def test_zero_trim_rate_gives_empirical_estimator():
    rng = random.Random(8)
    for _ in range(100):
        n = rng.randint(1, 6)
        x = [F(rng.randint(-9, 9)) for _ in range(n)]
        y = [F(rng.randint(-9, 9)) for _ in range(n)]
        if sum(x) == 0:
            continue
        assert roots_brute(x, y, 0) == [sum(y) / sum(x)]


def test_eq_5_5_at_roots():
    rng = random.Random(9)
    for _ in range(200):
        n = rng.randint(3, 7)
        m = rng.randint(1, (n - 1) // 2)
        x = [F(rng.randint(-9, 9)) for _ in range(n)]
        y = [F(rng.randint(-20, 20)) for _ in range(n)]
        rts = roots_brute(x, y, m)
        if not rts:
            continue
        for th in rts:
            e = eps(x, y, th)
            idx = sorted(range(n), key=lambda i: e[i])[m : n - m]
            sx = sum(x[i] for i in idx)
            sy = sum(y[i] for i in idx)
            assert sy - th * sx == 0
            if sx != 0:
                assert th == sy / sx


def test_eq_5_5_degenerate_example():
    # Theorem 1's hypothesis holds (the trimmed sum of x is 1), yet every theta in [1, 2] solves
    # (5.2) with D = 0, so (5.4) has a continuum of minimizers and (5.5) is 0/0 on all of them.
    x, y, m = [F(0), F(1), F(2)], [F(0), F(1), F(4)], 1
    assert trimmed_sum(x, m) == 1
    for th in (F(1), F(5, 4), F(3, 2), F(2)):
        e = eps(x, y, th)
        assert trimmed_mean(e, m) == 0
        assert sym_dev(e, m) == 0
        if 1 < th < 2:
            idx = sorted(range(3), key=lambda i: e[i])[m : 3 - m]
            assert idx == [0] and x[0] == 0 and y[0] == 0
    for th in (F(0), F(9, 10), F(21, 10), F(3)):
        assert trimmed_mean(eps(x, y, th), m) != 0
    assert roots_brute(x, y, m) is None


def test_eq_5_4_cannot_choose_with_at_most_two_untrimmed():
    # D is 0 at every root when n - 2m is 1 or 2, here at three isolated roots of generic data.
    x, y, m = [F(4), F(6), F(-18)], [F(-7), F(25), F(22)], 1
    assert trimmed_sum(x, m) == 4
    assert roots_brute(x, y, m) == [F(-7, 4), F(-11, 9), F(25, 6)]
    assert all(sym_dev(eps(x, y, t), m) == 0 for t in roots_brute(x, y, m))
    rng = random.Random(14)
    several = 0
    for _ in range(400):
        n = rng.randint(3, 8)
        m = (n - 1) // 2
        x = [F(v) for v in rng.sample(range(-20, 20), n)]
        y = [F(rng.randint(-40, 40)) for _ in range(n)]
        rts = roots_brute(x, y, m)
        if rts is None:
            continue
        assert all(sym_dev(eps(x, y, t), m) == 0 for t in rts)
        several += len(rts) > 1
    assert several > 0


def test_eq_5_4_interval_of_roots_without_a_zero_pair():
    # Two untrimmed pairs (1, 0) and (-1, 0): an interval of roots with no pair X = Y = 0.
    x, y, m = [F(1), F(-1), F(2), F(3)], [F(0), F(0), F(100), F(-100)], 1
    assert trimmed_sum(x, m) == 3
    assert roots_brute(x, y, m) is None
    for t in (F(-1), F(0), F(1, 2), F(5)):
        assert trimmed_mean(eps(x, y, t), m) == 0
        assert sym_dev(eps(x, y, t), m) == 0


def test_eq_5_5_depends_on_the_sorting_at_ties():
    # At theta = 1 residuals 0 and 1 tie; the two sorting orders have sum_I x = 0 and 1.
    x, y = [F(0), F(1), F(2)], [F(0), F(1), F(4)]
    e = eps(x, y, F(1))
    assert e == [0, 0, 2]
    middles = {
        o[1] for o in itertools.permutations(range(3)) if e[o[0]] <= e[o[1]] <= e[o[2]]
    }
    assert {x[i] for i in middles} == {0, 1}
    assert all(y[i] == 1 * x[i] for i in middles)


def test_theorem_1_existence():
    rng = random.Random(10)
    checked = 0
    for _ in range(400):
        n = rng.randint(1, 7)
        m = rng.randint(0, (n - 1) // 2)
        x = [F(rng.randint(-9, 9)) for _ in range(n)]
        y = [F(rng.randint(-20, 20)) for _ in range(n)]
        if trimmed_sum(x, m) == 0:
            continue
        rts = roots_brute(x, y, m)
        c = sum(abs(t) for t in y)
        t = trimmed_mean(x, m)
        if rts is None:
            # A bounded interval of roots: the unbounded cells have slope -T != 0.
            bps = breakpoints(x, y)
            assert all(
                trimmed_mean(eps(x, y, b), m) != 0 for b in (bps[0] - 1, bps[-1] + 1)
            )
            checked += 1
            continue
        assert rts  # nonempty
        # Roots lie in the ball |theta| <= C / |T| used in the Lean proof.
        assert all(abs(r) <= c / abs(t) for r in rts)
        checked += 1
    assert checked > 100


def test_lemma_2():
    rng = random.Random(11)
    for _ in range(300):
        xi, xj = sorted(F(rng.randint(-9, 9)) for _ in range(2))
        if xi == xj:
            continue
        yi, yj = F(rng.randint(-9, 9)), F(rng.randint(-9, 9))
        th_ij = (yj - yi) / (xj - xi)
        for th in (th_ij - 1, th_ij, th_ij + 1, F(rng.randint(-20, 20))):
            assert (yi - th * xi < yj - th * xj) == (th < th_ij)


def test_algorithm_1_misses_leftmost_cell():
    x, y, m = [F(1), F(2), F(3)], [F(0), F(2), F(10)], 1
    assert breakpoints(x, y) == [F(2), F(5), F(8)]
    assert trimmed_mean(eps(x, y, F(1)), m) == 0
    assert roots_brute(x, y, m) == [F(1)]
    assert algorithm_1(x, y, m) == []
    assert algorithm_1(x, y, m, fixed=True) == [F(1)]


def test_algorithm_1_misses_roots_between_first_crossing_and_first_swap():
    x, y, m = [F(-13), F(-10), F(4), F(6)], [F(-40), F(24), F(-23), F(39)], 1
    assert breakpoints(x, y)[:2] == [F(-47, 14), F(15, 16)]
    assert roots_brute(x, y, m) == [F(-1, 6)]  # above the first crossing point
    assert algorithm_1(x, y, m) == []
    assert algorithm_1(x, y, m, fixed=True) == [F(-1, 6)]


def test_algorithm_1_finds_a_root_after_the_first_swap():
    x, y, m = [F(1), F(2), F(3)], [F(0), F(10), F(12)], 1
    assert algorithm_1(x, y, m) == roots_brute(x, y, m) == [F(4)]


def test_algorithm_1_fixed_matches_brute_force():
    rng = random.Random(12)
    seen_missed = 0
    for _ in range(400):
        n = rng.randint(3, 7)
        m = rng.randint(1, (n - 1) // 2)
        xs = rng.sample(range(-30, 30), n)
        x = [F(v) for v in xs]
        y = [F(rng.randint(-40, 40)) for _ in range(n)]
        bps = [(y[j] - y[i]) / (x[j] - x[i]) for i in range(n) for j in range(i + 1, n)]
        if len(set(bps)) < len(bps):  # the algorithm assumes distinct crossing points
            continue
        rts = roots_brute(x, y, m)
        if rts is None:
            continue
        assert algorithm_1(x, y, m, fixed=True) == rts
        if algorithm_1(x, y, m) != rts:
            seen_missed += 1
    assert seen_missed > 0


# ---------------------------------------------------------------------------------------------
# Section 7


def test_section_7_virtual_iroas():
    rng = random.Random(13)
    for _ in range(50):
        n2 = 2 * rng.randint(1, 5)
        z = [F(rng.randint(1, 30)) for _ in range(n2)]
        theta0, delta, r = (
            F(rng.randint(1, 20)),
            F(rng.randint(0, 10), 10),
            F(rng.randint(1, 4), 2),
        )
        sg = [(-1) ** g for g in range(1, n2 + 1)]
        sc = [F(1, 100) * z[g] * (1 + F(1, 4) * sg[g]) for g in range(n2)]
        budget = F(1, 4) * r * sum(sc)
        dS = [s * 2 * budget / sum(sc) for s in sc]
        assert dS == [F(1, 2) * r * s for s in sc]
        th = [theta0 * (1 + delta * sg[g]) for g in range(n2)]
        lhs = sum(t * d for t, d in zip(th, dS)) / sum(dS)
        rhs = theta0 + delta * theta0 * sum(
            z[g] * (F(1, 4) + sg[g]) for g in range(n2)
        ) / sum(z[g] * (1 + F(1, 4) * sg[g]) for g in range(n2))
        assert lhs == rhs


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
