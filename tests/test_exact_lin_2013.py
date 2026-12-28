"""Exact checks of Lin (2013), arXiv:1208.2301, mirroring ExperimentLib/Papers/Lin2013."""

from fractions import Fraction as F
from itertools import combinations
from math import comb


def mean(xs):
    xs = list(xs)
    return sum(xs, F(0)) / len(xs)


def cov(x, y):
    mx, my = mean(x), mean(y)
    return mean((u - mx) * (v - my) for u, v in zip(x, y))


def solve(a, b):
    """Solve a x = b by Gaussian elimination, or return None if a is singular."""
    n = len(a)
    m = [row[:] + [v] for row, v in zip(a, b)]
    for c in range(n):
        piv = next((r for r in range(c, n) if m[r][c] != 0), None)
        if piv is None:
            return None
        m[c], m[piv] = m[piv], m[c]
        m[c] = [v / m[c][c] for v in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [u - f * v for u, v in zip(m[r], m[c])]
    return [row[-1] for row in m]


def wls(x, y, w=None):
    k = len(x[0])
    w = w or [F(1)] * len(x)
    gram = [
        [sum(wi * r[i] * r[j] for wi, r in zip(w, x)) for j in range(k)]
        for i in range(k)
    ]
    return solve(gram, [sum(wi * r[i] * v for wi, r, v in zip(w, x, y)) for i in range(k)])


def design_adj(t, z):
    return [[F(1), F(ti), zi] for ti, zi in zip(t, z)]


def design_int(t, z):
    zb = mean(z)
    return [[F(1), F(ti), zi, ti * (zi - zb)] for ti, zi in zip(t, z)]


def diff(t, y):
    return mean(v for ti, v in zip(t, y) if ti) - mean(v for ti, v in zip(t, y) if not ti)


def estimate(design, t, y, w=None):
    beta = wls(design, y, w)
    return diff(t, y) if beta is None else beta[1]


def assignments(n, na):
    for s in combinations(range(n), na):
        yield [1 if i in s else 0 for i in range(n)]


def observed(t, a, b):
    return [ai if ti else bi for ti, ai, bi in zip(t, a, b)]


A = [F(v) for v in (3, 1, 4, 1, 5, 9, 2)]
B = [F(v) for v in (2, 7, 1, 8, 2, 8, 1)]
Z = [F(v) for v in (1, 0, 2, 5, 3, 3, -1)]
N = len(A)


def arm(t, x, g):
    return [v for ti, v in zip(t, x) if ti == g]


def slope(y, z):
    return cov(z, y) / cov(z, z)


def test_group_identities():
    """Section 3, Lemmas 2 and 3: the coefficients on T as adjusted differences in means."""
    zb = mean(Z)
    for t in assignments(N, 4):
        y = observed(t, A, B)
        b_int = wls(design_int(t, Z), y)
        b_adj = wls(design_adj(t, Z), y)
        parts = []
        for g in (1, 0):
            q = slope(arm(t, y, g), arm(t, Z, g))
            parts.append(mean(arm(t, y, g)) - (mean(arm(t, Z, g)) - zb) * q)
        assert b_int[1] == parts[0] - parts[1]
        q = b_adj[2]
        assert b_adj[1] == diff(t, y) - (mean(arm(t, Z, 1)) - mean(arm(t, Z, 0))) * q


def test_mirror_of_group_means():
    """Corollary 1.1, remark (ii)."""
    na = 4
    for t in assignments(N, na):
        za, zb, z = mean(arm(t, Z, 1)), mean(arm(t, Z, 0)), mean(Z)
        assert z - za == F(N - na, N) * (zb - za)
        assert z - zb == -F(na, N) * (zb - za)


def test_pooled_example():
    """Corollary 1.2, remark (ii)."""
    qa, qb = F(10), F(2)
    for p, r, ideal, pooled in ((F(1, 2), 1, 12, 12), (F(9, 10), 9, 28, 92)):
        q = p * qa + (1 - p) * qb
        assert qa + r * qb == ideal
        assert q + r * q == pooled


def test_tyranny_balanced():
    """Corollary 1.2, remark (iii): equality with the usual adjustment when n_A = n / 2."""
    a, b, z = A[:6], B[:6], Z[:6]
    for t in assignments(6, 3):
        y = observed(t, a, b)
        pt = F(3, 6)
        w = [(1 - pt) / pt if ti else pt / (1 - pt) for ti in t]
        assert estimate(design_adj(t, z), t, y, w) == estimate(design_adj(t, z), t, y)


def avar(p, va, vb, cab, szz, sa, sb, qa, qb):
    ra = va - 2 * qa * sa + qa * qa * szz
    rb = vb - 2 * qb * sb + qb * qb * szz
    rab = cab - qb * sa - qa * sb + qa * qb * szz
    return (1 - p) / p * ra + p / (1 - p) * rb + 2 * rab


def test_variance_comparisons():
    """Corollaries 1.1 and 1.2, Theorem 2, with population moments in place of limits."""
    va, vb, cab, szz = cov(A, A), cov(B, B), cov(A, B), cov(Z, Z)
    sa, sb = cov(Z, A), cov(Z, B)
    qa, qb = sa / szz, sb / szz
    for p in (F(1, 5), F(1, 2), F(5, 7)):
        args = (p, va, vb, cab, szz, sa, sb)
        q, qe = p * qa + (1 - p) * qb, (1 - p) * qa + p * qb
        v_int = avar(*args, qa, qb)
        assert avar(*args, 0, 0) - v_int == qe**2 * szz / (p * (1 - p))
        assert avar(*args, q, q) - v_int == (2 * p - 1) ** 2 * (qa - qb) ** 2 * szz / (p * (1 - p))
        for u, v in ((q, q), (qa, qb)):
            ra = [x - u * z for x, z in zip(A, Z)]
            rb = [x - v * z for x, z in zip(B, Z)]
            limit = cov(ra, ra) / p + cov(rb, rb) / (1 - p)
            d = [x - y for x, y in zip(ra, rb)]
            assert limit - avar(*args, u, v) == cov(d, d)


def test_multi_arm_comparison():
    """Corollary 1.1, remark (iv): the quadratic form is positive when p_A + p_B < 1."""
    for pa, pb in ((F(1, 3), F(1, 3)), (F(1, 2), F(2, 5)), (F(1, 10), F(4, 5))):
        x, y = (1 - pa) / pa, (1 - pb) / pb
        assert x * y > 1
        for qa in range(-4, 5):
            for qb in range(-4, 5):
                form = x * qa * qa + y * qb * qb + 2 * qa * qb
                assert form > 0 or (qa, qb) == (0, 0)


def test_signed_covariance_reading():
    """Corollary 1.2, remark (v): false with signed covariances (a = -5 z, b = 5 z, p = 2/5)."""
    p, qa, qb = F(2, 5), F(-5), F(5)
    q = p * qa + (1 - p) * qb
    args = (p, qa**2, qb**2, qa * qb, F(1), qa, qb)
    assert max(p, 1 - p) <= F(3, 4) and qa - qb < q
    assert avar(*args, q, q) > avar(*args, 0, 0)


def test_fixed_slope_sampling():
    """Section 4.1 and Section 6, remark (iii)."""
    n = 3
    zb, yb = mean(Z), mean(A)
    q_pls = slope(A, Z)
    e = [y - yb - q_pls * (z - zb) for y, z in zip(A, Z)]

    def reg(t, q):
        return mean(arm(t, A, 1)) + q * (zb - mean(arm(t, Z, 1)))

    ts = list(assignments(N, n))
    variances = {}
    for q in (F(0), F(1), q_pls):
        ests = [reg(t, q) for t in ts]
        assert mean(ests) == yb
        formula = F(N - n, N - 1) * F(1, n) * mean(
            (y - yb - q * (z - zb)) ** 2 for y, z in zip(A, Z)
        )
        variances[q] = mean((v - yb) ** 2 for v in ests)
        assert variances[q] == formula
    assert variances[q_pls] < min(variances[F(0)], variances[F(1)])
    qs = [F(sum(t[i] * (i + 1) for i in range(N))) for t in ts]
    zs = [mean(arm(t, Z, 1)) for t in ts]
    assert mean(reg(t, q) for t, q in zip(ts, qs)) - yb == -cov(qs, zs)
    lead = mean(
        mean(arm(t, [(z - zb) * r for z, r in zip(Z, e)], 1)) / cov(Z, Z) * (zb - m)
        for t, m in zip(ts, zs)
    )
    printed = -(F(1, n) - F(1, N)) / cov(Z, Z) * mean(r * (z - zb) ** 2 for r, z in zip(e, Z))
    assert lead == F(N, N - 1) * printed


def test_hc2_is_neyman():
    """Theorem 2, remark (v)."""
    for t in list(assignments(N, 4))[:10]:
        y = observed(t, A, B)
        na, nb = 4, N - 4
        # The sandwich entry for T has weight 1 / n_g ** 2; the leverage in group g is 1 / n_g.
        total = F(0)
        neyman = F(0)
        for g, ng in ((1, na), (0, nb)):
            ys = arm(t, y, g)
            ss = sum((v - mean(ys)) ** 2 for v in ys)
            total += ss / (1 - F(1, ng)) / ng**2
            neyman += ss / (ng - 1) / ng
        assert total == neyman


def test_poststratification():
    """Section 2.2 and Section 6, remark (ii)."""
    c = [0, 0, 0, 1, 1, 1, 1]
    z = [F(v) for v in c]
    ate = mean(A) - mean(B)
    by_counts = {}
    for t in assignments(N, 4):
        counts = tuple(sum(ti for ti, ci in zip(t, c) if ci == s) for s in (0, 1))
        if not (0 < counts[0] < 3 and 0 < counts[1] < 4):
            continue
        y = observed(t, A, B)
        ps = F(0)
        for s in (0, 1):
            cell = {
                g: [v for v, ti, ci in zip(y, t, c) if ti == g and ci == s] for g in (0, 1)
            }
            ps += F(c.count(s), N) * (mean(cell[1]) - mean(cell[0]))
        assert ps == estimate(design_int(t, z), t, y)
        by_counts.setdefault(counts, []).append((ps, diff(t, y)))
    assert len(by_counts) == 2
    for vals in by_counts.values():
        assert mean(v[0] for v in vals) == ate
        assert mean(v[1] for v in vals) != ate


def test_unadjusted_conditional_bias():
    """The Lean example: five subjects, subgroups of three and two."""
    a = [F(v) for v in (1, 1, 1, 0, 0)]
    vals = {
        diff(t, observed(t, a, [F(0)] * 5))
        for t in assignments(5, 3)
        if sum(t[:3]) == 2
    }
    assert vals == {F(2, 3)}
    assert mean(a) == F(3, 5)


def bias_population(n):
    m = n // 2
    eps = F(1, n * comb(n, m))
    z = [F(1) if i < m else F(-1) for i in range(n)]
    z[0] += eps
    z[-1] -= eps
    a = [F(1)] + [F(0)] * (n - 1)
    return m, eps, z, a


def test_bias_diverges():
    """Section 6: both biases are at most 17 - n / 2, and fall as n grows."""
    last = {"adj": None, "int": None}
    for n in (4, 6, 8, 10):
        m, eps, z, a = bias_population(n)
        b = [F(0)] * n
        total = {"adj": F(0), "int": F(0)}
        for t in assignments(n, m):
            y = observed(t, a, b)
            ests = {
                "adj": estimate(design_adj(t, z), t, y),
                "int": estimate(design_int(t, z), t, y),
            }
            bad = t == [1] * m + [0] * (n - m)
            for k, v in ests.items():
                assert v <= (1 - 1 / (2 * eps) if bad else 17)
                total[k] += v
        for k, v in total.items():
            bias = v / comb(n, m) - F(1, n)
            assert bias <= 17 - F(n, 2)
            assert last[k] is None or bias < last[k]
            assert bias < -F(n, 2)
            last[k] = bias


def test_leading_bias_of_adj():
    """Section 7.3: the linearized error of the usual adjustment, for any slope q."""
    zb, ab, bb = mean(Z), mean(A), mean(B)
    ate = ab - bb
    printed = (
        -F(1, N) / cov(Z, Z) * mean((x - y - ate) * (z - zb) ** 2 for x, y, z in zip(A, B, Z))
    )
    for na in (2, 4):
        for q in (F(0), F(3, 2)):
            vals = []
            for t in assignments(N, na):
                num = sum(
                    (z - zb) * ((x - ab if ti else y - bb) - (z - zb) * q)
                    for ti, x, y, z in zip(t, A, B, Z)
                )
                vals.append(-diff(t, Z) * num / (N * cov(Z, Z)))
            assert mean(vals) == F(N, N - 1) * printed


def test_constant_effect_bias_diverges():
    """Section 7.3: no effect on anyone, a third treated, and a bias of at most 9 - n / 2."""
    last = None
    for n in (6, 9, 12, 15):
        m = n // 3
        eps = F(1, n * comb(n, m))
        z = [F(1) if i < m else F(0) for i in range(n)]
        z[0] += eps
        y = [F(1)] + [F(0)] * (n - 1)
        bad = [1] * m + [0] * (n - m)
        total = F(0)
        for t in assignments(n, m):
            v = estimate(design_adj(t, z), t, y)
            assert v <= (1 - 1 / (2 * eps) if t == bad else 9)
            total += v
        bias = total / comb(n, m)
        assert bias <= 9 - F(n, 2) and bias < -F(n, 2)
        assert last is None or bias < last
        last = bias
