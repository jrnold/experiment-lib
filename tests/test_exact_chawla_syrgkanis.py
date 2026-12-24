"""Exact checks for Chawla and Syrgkanis (arXiv:2610.41294v1), the Double Diagonal estimator.

Mirrors ExperimentLib/Papers/ChawlaSyrgkanis. With a rational s in (0, 1) and a = s^2/(1 - s), the
control steady state is s, and with t = sqrt(a), u = sqrt(a + 4) the products t*u = a + 2s and
u^2 = a + 4 are rational. So every first-order and second-order quantity is a Fraction. Numbers in
Q(sqrt d) are pairs. Finite-epsilon checks use mpmath at 50 digits and are numerical.
"""

from fractions import Fraction as F
from itertools import product

import mpmath as mp
import pytest

H = F(1, 2)
S_GRID = [F(1, 7), F(1, 3), F(1, 2), F(2, 3), F(7, 10), F(9, 11)]
AL_GRID = [F(1, 20), F(1, 5), F(1, 2), F(3, 4), F(19, 20)]
GRID = list(product(S_GRID, AL_GRID))


def a_of(s):
    return s * s / (1 - s)


# ---------------------------------------------------------------- truncated power series in eps


class Jet:
    """c0 + c1 e + c2 e^2 with Fraction coefficients."""

    def __init__(self, *c):
        self.c = [F(x) for x in c] + [F(0)] * (3 - len(c))

    def __add__(self, o):
        o = jet(o)
        return Jet(*(x + y for x, y in zip(self.c, o.c, strict=True)))

    __radd__ = __add__

    def __neg__(self):
        return Jet(*(-x for x in self.c))

    def __sub__(self, o):
        return self + (-jet(o))

    def __rsub__(self, o):
        return jet(o) - self

    def __mul__(self, o):
        o = jet(o)
        return Jet(*(sum(self.c[i] * o.c[k - i] for i in range(k + 1)) for k in range(3)))

    __rmul__ = __mul__

    def __truediv__(self, o):
        o, q = jet(o), []
        for k in range(3):
            q.append((self.c[k] - sum(q[i] * o.c[k - i] for i in range(k))) / o.c[0])
        return Jet(*q)

    def __rtruediv__(self, o):
        return jet(o) / self


def jet(x):
    return x if isinstance(x, Jet) else Jet(x)


EPS = Jet(0, 1)


def flow(a, al, e, x, y, c=H):
    d1, d2 = a + x + (1 + e) * y, a + x + y
    f1 = (1 - al - x) - c * (x / d1) - (1 - c) * (x / d2)
    f2 = (al - y) - c * ((1 + e) * y / d1) - (1 - c) * (y / d2)
    return f1, f2


def rates(a, e, x, y, c=H):
    d1, d2 = a + x + (1 + e) * y, a + x + y
    return {
        (1, 1): c * ((1 + e) * y / d1), (1, 0): c * (x / d1),
        (0, 1): (1 - c) * (y / d2), (0, 0): (1 - c) * (x / d2),
    }


def dd(al, q):
    return (q[1, 1] + q[0, 1]) / al - (q[1, 0] + q[0, 0]) / (1 - al)


def tsrn(al, q, c=H):
    return q[1, 1] / (c * al) - (q[0, 1] + q[1, 0] + q[0, 0]) / (1 - c * al)


def jac(a, x, y):
    d = a + x + y
    return -1 - (a + y) / d**2, x / d**2, y / d**2, -1 - (a + x) / d**2


def solve2(m, r1, r2):
    a11, a12, a21, a22 = m
    det = a11 * a22 - a12 * a21
    return (r1 * a22 - a12 * r2) / det, (a11 * r2 - a21 * r1) / det


def expansion(s, al):
    """Second-order expansions of (s_C, s_T, GTE, Bias_DD, Bias_TSRN) at eps = 0."""
    a = a_of(s)
    x, y = Jet((1 - al) * s), Jet(al * s)
    m = jac(a, x.c[0], y.c[0])
    for k in (1, 2):
        f1, f2 = flow(a, al, EPS, x, y)
        dx, dy = solve2(m, -f1.c[k], -f2.c[k])
        x.c[k], y.c[k] = dx, dy
    f1, f2 = flow(a, al, EPS, x, y)
    assert f1.c == f2.c == [0, 0, 0]
    w = Jet(s)  # w^2 + a w - a (1 + eps) = 0
    for k in (1, 2):
        r = w * w + a * w - a * (1 + EPS)
        w.c[k] = -r.c[k] / (2 * s + a)
    assert (w * w + a * w - a * (1 + EPS)).c == [0, 0, 0]
    gte = w / (a + w) - s / (a + s)
    q = rates(a, EPS, x, y)
    return x, y, gte, dd(al, q) - gte, tsrn(al, q) - gte


def b_dd(s):
    return -(s**2) * (1 - s) / (2 * (2 - s))


def b_tsrn(s, al):
    return (1 - s) ** 2 * (2 + s - 2 * al) / ((2 - al) * (2 - s))


def g_poly(s, al):
    return (al - 4) * s**2 + (4 * al - 2) * s + 4 * (1 - al)


def q_poly(z, al):
    return (al - 2) * (al - 4) * z**2 - 4 * (2 * al**2 - 8 * al + 7) * z + 16 * (al - 1) ** 2


# ---------------------------------------------------------------- the general market


def booking(mu, phi, out, p, s):
    n, m = len(phi), len(s)
    return [
        mu * sum(phi[i] * p[i][j] * s[j] / (out[i] + sum(p[i][k] * s[k] for k in range(m)))
                 for i in range(n))
        for j in range(m)
    ]


PHI, OUT = [F(1, 3), F(2, 3)], [F(1, 2), F(2)]
P0 = [[F(1), F(2), F(0)], [F(1, 2), F(1), F(3)]]
P1 = [[F(3, 2), F(2), F(1)], [F(1, 2), F(2), F(4)]]


def test_lemma_1_multi_type():
    """Exact control and treatment steady states of one 2 x 3 market."""
    mu, s_c, s_t = F(3, 4), [F(1, 15), F(1, 15), F(1, 5)], [F(1, 20), F(1, 10), F(1, 8)]
    q_c = booking(mu, PHI, OUT, P0, s_c)
    rho = [x + y for x, y in zip(s_c, q_c, strict=True)]
    # Keep the second row of P and solve the first so that s_t is a steady state for the same rho.
    row2 = booking(mu * PHI[1], [F(1)], OUT[1:], P0[1:], s_t)
    need = [(rho[j] - s_t[j] - row2[j]) / (mu * PHI[0]) for j in range(3)]
    d1 = OUT[0] / (1 - sum(need))
    p_new = [[need[j] * d1 / s_t[j] for j in range(3)], P0[1]]
    assert min(need) > 0 and d1 > 0
    q_t = booking(mu, PHI, OUT, p_new, s_t)
    assert all(rho[j] - s_t[j] == q_t[j] for j in range(3))
    assert sum(q_t) - sum(q_c) == sum(s_c) - sum(s_t) > 0


def test_lemma_2_multi_type():
    """DD is the availability difference at an exact experimental steady state, 2 x 3 types.

    Fix the states and P, choose the treated customers' denominators 1/w_i, read the masses off the
    control listings, and solve the treated listings' equations for the matrix P tilde.
    """
    ac, al, mu = F(2, 5), F(3, 10), F(1)
    s0, s1 = [F(1, 6), F(1, 10), F(1, 4)], [F(1, 25), F(1, 40), F(1, 12)]
    n, m = range(2), range(3)
    k = [OUT[i] + sum(P0[i][j] * s0[j] for j in m) for i in n]
    d0 = [k[i] + sum(P0[i][j] * s1[j] for j in m) for i in n]
    ctrl = [[mu * (1 - ac) * sum(PHI[i] * P0[i][j] * st[j] / d0[i] for i in n) for j in m]
            for st in (s0, s1)]
    odds = al / (1 - al)

    def split(w):
        """Column needs c_j (treated listings) and row totals r_i (treated customers) at w."""
        q0 = [ctrl[0][j] + mu * ac * sum(PHI[i] * P0[i][j] * s0[j] * w[i] for i in n) for j in m]
        c = [odds * (s0[j] + q0[j]) - s1[j] - ctrl[1][j] for j in m]
        return q0, c, [mu * ac * PHI[i] * (1 - k[i] * w[i]) for i in n]

    def gap(w1):
        _, c, r = split([w1, w2])
        return sum(c) - sum(r)

    w2 = 1 / (k[1] * F(4, 3))
    w1 = -gap(F(0)) / (gap(F(1)) - gap(F(0)))  # the gap is affine in w1
    w = [w1, w2]
    q0, c, r = split(w)
    assert w1 > 0 and min(c) > 0 and min(r) > 0 and sum(c) == sum(r)
    p_new = [[r[i] * c[j] / sum(c) / (mu * ac * PHI[i] * w[i] * s1[j]) for j in m] for i in n]
    rho = [(s0[j] + q0[j]) / (1 - al) for j in m]
    size = sum(rho)  # rescale masses, states, arrivals and outside options to total mass 1
    rho, mu = [x / size for x in rho], mu / size
    state = [st[j] / size for j in m for st in (s0, s1)]
    phi = [PHI[i] * v for i in n for v in (1 - ac, ac)]
    out = [OUT[i] / size for i in n for _ in range(2)]
    pe = [[(p_new if d and z else P0)[i][j] for j in m for z in range(2)]
          for i in n for d in range(2)]
    q = booking(mu, phi, out, pe, state)
    share = (1 - al, al)
    assert sum(rho) == 1
    assert all(rho[j] * share[z] - state[2 * j + z] == q[2 * j + z] for j in m for z in range(2))
    lhs = sum(state[0::2]) / (1 - al) - sum(state[1::2]) / al
    assert lhs == sum(q[1::2]) / al - sum(q[0::2]) / (1 - al)


def fixed_point(mu, rho, phi, out, p, s):
    for _ in range(4000):
        q = booking(mu, phi, out, p, s)
        new = [rho[j] / (1 + (q[j] / s[j])) for j in range(len(rho))]
        if max(abs(x - y) for x, y in zip(new, s, strict=True)) < mp.mpf(10) ** -30:
            return new
        s = new
    raise AssertionError("no convergence")


def test_steady_state_unique_numeric():
    """Numerical: the monotone iteration reaches the same point from below and from above."""
    mp.mp.dps = 40
    rho = [mp.mpf(1) / 2, mp.mpf(3) / 10, mp.mpf(1) / 5]
    conv = [[mp.mpf(v.numerator) / v.denominator for v in row] for row in P1]
    phi, out = [mp.mpf(1) / 3, mp.mpf(2) / 3], [mp.mpf(1) / 2, mp.mpf(2)]
    lo = fixed_point(mp.mpf(2), rho, phi, out, conv, [mp.mpf(10) ** -9] * 3)
    hi = fixed_point(mp.mpf(2), rho, phi, out, conv, list(rho))
    assert max(abs(x - y) for x, y in zip(lo, hi, strict=True)) < mp.mpf(10) ** -25


# ---------------------------------------------------------------- Lemmas 3 to 9, Corollary 2


@pytest.mark.parametrize("s", S_GRID)
def test_lemmas_3_4_5(s):
    a = a_of(s)
    assert s**2 + a * s - a == 0 and 1 - s == s / (a + s)
    for w in (s + F(1, 9), s + F(1, 2)):  # a rational treatment root w = (1 + eps) s_T
        eps = (w * w + a * w) / a - 1
        s_t = w / (1 + eps)
        assert 1 - s_t == (1 + eps) * s_t / (a + (1 + eps) * s_t)
        # Eq. (27) is the difference of the two availabilities (Lemma 1).
        assert w / (a + w) - s / (a + s) == s - s_t
    tu = a + 2 * s
    assert tu**2 == a * (a + 4)
    # Eq. (28): 4 a^{3/2}/(u (t u + a)^2) = 4 a^2/(t u (t u + a)^2).
    assert s * (1 - s) / (2 - s) == 4 * a**2 / (tu * (tu + a) ** 2)


@pytest.mark.parametrize(("s", "al"), GRID)
def test_lemmas_7_8_9_and_corollary_2(s, al):
    a, x, y = a_of(s), (1 - al) * s, al * s
    d = a + s
    for c in (F(1, 5), H):
        assert flow(a, al, F(0), x, y, c) == (0, 0)
    assert d / (d + 1) == s
    a11, a12, a21, a22 = m = jac(a, x, y)
    # Lemma 8 by forward differentiation of F in s_C, then in s_T.
    fx, fy = flow(a, al, F(0), Jet(x, 1), Jet(y)), flow(a, al, F(0), Jet(x), Jet(y, 1))
    assert (fx[0].c[1], fy[0].c[1], fx[1].c[1], fy[1].c[1]) == m
    det = a11 * a22 - a12 * a21
    assert det == 1 + (a + d) / d**2 + a / d**3 == (2 - s) / s > 0
    # Lemma 9 by forward differentiation in eps.
    b1, b2 = x * y / (2 * d**2), -y * (a + x) / (2 * d**2)
    fe = flow(a, al, EPS, Jet(x), Jet(y))
    assert (fe[0].c[1], fe[1].c[1]) == (b1, b2)
    # Corollary 2: Cramer's formulas and the closed forms.
    d_c, d_t = (-b1 * a22 + b2 * a12) / det, (-b2 * a11 + b1 * a21) / det
    assert d_c == al * (1 - al) * s * (1 - s) ** 2 / (2 * (2 - s))
    assert d_t == -al * s * (1 - s) * (2 - s - al * (1 - s)) / (2 * (2 - s))
    xs, ys, *_ = expansion(s, al)
    assert (xs.c[1], ys.c[1]) == (d_c, d_t)


# ---------------------------------------------------------------- Theorems 2 to 5, App. C


def app_c(s):
    """Evaluate App. C's even + odd * u at t^2 = a, using that t u = a + 2 s is rational."""
    a = a_of(s)
    tu = a + 2 * s

    def ev(even, odd):
        """even: coefficients of a^k; odd: coefficients of t^(2k+1), times u."""
        return (sum(c * a**k for k, c in enumerate(even)), sum(c * a**k for k, c in enumerate(odd)),
                tu)

    return ev


@pytest.mark.parametrize(("s", "al"), GRID)
def test_bias_coefficients(s, al):
    _, _, gte, b1, b2 = expansion(s, al)
    assert b1.c[0] == b2.c[0] == 0
    assert gte.c[1] == s * (1 - s) / (2 - s)
    assert b1.c[1] == b_dd(s) < 0 < b2.c[1] == b_tsrn(s, al)
    ev = app_c(s)

    def val(even, odd):
        e, o, tu = ev(even, odd)
        return e + o * tu

    n = val([0, -4, -5, -1], [0, -3, -1])
    den = val([16, 76, 66, 20, 2], [24, 38, 16, 2])
    assert n / den == b_dd(s)
    p1, q1 = [8, 122, 310, 294, 128, 26, 2], [22, 110, 154, 88, 22, 2]
    p0, q0 = [-8, -142, -395, -398, -181, -38, -3], [-24, -135, -204, -123, -32, -3]
    r1, s1 = [8, 198, 833, 1372, 1134, 518, 133, 18, 1], [28, 231, 560, 606, 340, 103, 16, 1]
    num = al * val(p1, q1) + val(p0, q0)
    assert num / ((al - 2) * val(r1, s1)) == b_tsrn(s, al)
    assert [x + y for x, y in zip(p1, p0, strict=True)] == [0, -20, -85, -104, -53, -12, -1]
    assert [x + y for x, y in zip(q1, q0, strict=True)] == [-2, -25, -50, -35, -10, -1]


@pytest.mark.parametrize(("s", "al"), GRID)
def test_psi_and_norm_identity(s, al):
    a, tu = a_of(s), a_of(s) + 2 * s
    psi = b_dd(s) + b_tsrn(s, al)
    assert psi == (1 - s) * g_poly(s, al) / (2 * (2 - al) * (2 - s))

    def pair(even, odd):
        return (sum(c * a**k for k, c in enumerate(even)), sum(c * a**k for k, c in enumerate(odd)))

    def mul(p, q):  # (e1 + o1 t u)(e2 + o2 t u), (t u)^2 = a (a + 4)
        return p[0] * q[0] + a * (a + 4) * p[1] * q[1], p[0] * q[1] + p[1] * q[0]

    def add(p, q):
        return p[0] + q[0], p[1] + q[1]

    def scale(k, p):
        return k * p[0], k * p[1]

    n = pair([0, -4, -5, -1], [0, -3, -1])
    d = pair([16, 76, 66, 20, 2], [24, 38, 16, 2])
    p1 = pair([8, 122, 310, 294, 128, 26, 2], [22, 110, 154, 88, 22, 2])
    p0 = pair([-8, -142, -395, -398, -181, -38, -3], [-24, -135, -204, -123, -32, -3])
    r = pair([8, 198, 833, 1372, 1134, 518, 133, 18, 1], [28, 231, 560, 606, 340, 103, 16, 1])
    lm = add(mul(n, scale(al - 2, r)), mul(add(scale(al, p1), p0), d))
    # App. A.9: R = L^2 - M^2 u^2 = 16 (a + 4)^3 Q(a, al). L and M themselves are not printed.
    assert lm[0] ** 2 - a * (a + 4) * lm[1] ** 2 == 16 * (a + 4) ** 3 * q_poly(a, al)
    assert (lm[0] + lm[1] * tu) * psi < 0 or psi == 0


@pytest.mark.parametrize("al", AL_GRID)
def test_quadratic_q(al):
    assert q_poly(F(1), al) == 9 * al**2 - 6 * al - 4 < 0
    assert q_poly(F(4, 3), al) == F(64, 9) * (al**2 - 1) < 0
    assert q_poly(F(4), al) == 32
    for z in (F(3, 2), F(2), F(3)):
        up, down = q_poly(z, al + 1), q_poly(z, al - 1)  # Q is quadratic in al
        assert (up - down) / 2 == 2 * (z - 4) * ((al - 3) * z + 4 * (1 - al))


@pytest.mark.parametrize("al", AL_GRID)
def test_lemma_6_limits(al):
    """Psi as a rational function of s at s = 0 and s = 1, and a Psi near s = 1."""
    assert b_dd(F(0)) + b_tsrn(F(0), al) == (al - 1) / (al - 2) > 0
    assert b_dd(F(1)) + b_tsrn(F(1), al) == 0
    # a Psi = s^2 g(s)/(2 (2 - al)(2 - s)), which at s = 1 is -1/2.
    assert g_poly(F(1), al) / (2 * (2 - al)) == -H


class Quad:
    """x + y sqrt(d) with Fractions."""

    def __init__(self, x, y, d):
        self.x, self.y, self.d = F(x), F(y), d

    def _w(self, o):
        return o if isinstance(o, Quad) else Quad(o, 0, self.d)

    def __add__(self, o):
        o = self._w(o)
        return Quad(self.x + o.x, self.y + o.y, self.d)

    __radd__ = __add__

    def __neg__(self):
        return Quad(-self.x, -self.y, self.d)

    def __sub__(self, o):
        return self + (-self._w(o))

    def __rsub__(self, o):
        return self._w(o) - self

    def __mul__(self, o):
        o = self._w(o)
        return Quad(self.x * o.x + self.d * self.y * o.y, self.x * o.y + self.y * o.x, self.d)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = self._w(o)
        n = o.x**2 - self.d * o.y**2
        return self * Quad(o.x / n, -o.y / n, self.d)

    def __rtruediv__(self, o):
        return self._w(o) / self

    def __pow__(self, k):
        r = Quad(1, 0, self.d)
        for _ in range(k):
            r = r * self
        return r

    def __eq__(self, o):
        o = self._w(o)
        return (self.x, self.y) == (o.x, o.y)

    __hash__ = None


def test_corollary_1_and_app_a9_values():
    s_star = Quad(0, F(2, 7), 7)
    assert g_poly(s_star, H) == 0
    a_star = s_star**2 / (1 - s_star)
    assert a_star == Quad(F(4, 3), F(8, 21), 7)
    assert q_poly(a_star, H) == 0
    s1 = Quad(-H, H, 5)  # a = 1
    assert s1**2 / (1 - s1) == 1
    assert b_dd(s1) == Quad(-H, F(1, 5), 5)
    assert b_tsrn(s1, H) == Quad(-F(1, 3), F(1, 5), 5)
    assert b_dd(s1) + b_tsrn(s1, H) == Quad(-F(25, 30), F(12, 30), 5)


# ---------------------------------------------------------------- findings


def test_abstract_counterexample():
    """Finding 1: a = 49/30 < 2 and alpha_L = 19/20 give Psi < 0, so DD has the larger bias."""
    s, al = F(7, 10), F(19, 20)
    assert a_of(s) == F(49, 30) < 2
    _, _, _, b1, b2 = expansion(s, al)
    assert b1.c[1] + b2.c[1] == F(-69, 18200)
    assert abs(b1.c[1]) > abs(b2.c[1])
    # The threshold is 2 exactly at alpha_L = sqrt 3 - 1, where s = sqrt 3 - 1 too.
    r = Quad(-1, 1, 3)
    assert r**2 / (1 - r) == 2
    assert g_poly(r, r) == 0
    # The lower bound 4/3 in (85): g(2/3, al) = 8 (1 - al)/9 > 0.
    for v in AL_GRID:
        assert g_poly(F(2, 3), v) == 8 * (1 - v) / 9 > 0


def boundary_coefficient(s):
    num = -s * (s - 1) ** 2 * (6 * s**5 - 13 * s**4 - s**3 + 26 * s**2 - 28 * s + 8)
    return num / (2 * (s - 2) ** 3 * (s**2 + 4 * s - 4))


@pytest.mark.parametrize("s", [F(67, 100), F(7, 10), F(18, 25), F(3, 4), F(77, 100), F(39, 50)])
def test_boundary_second_order(s):
    """Finding 2: at a = a*(alpha_L) the first-order terms cancel and the second is positive."""
    al = (4 * s**2 + 2 * s - 4) / (s**2 + 4 * s - 4)
    assert 0 < al < 1 and g_poly(s, al) == 0
    _, _, _, b1, b2 = expansion(s, al)
    assert b1.c[1] + b2.c[1] == 0
    assert b1.c[1] < 0 < b2.c[1]
    assert b1.c[2] + b2.c[2] == boundary_coefficient(s) > 0


def test_boundary_second_order_half():
    """At alpha_L = 1/2, s* = 2 sqrt 7/7: the coefficient is exact in Q(sqrt 7), about 0.04346."""
    s = Quad(0, F(2, 7), 7)
    num = -1 * s * (s - 1) ** 2 * (6 * s**5 - 13 * s**4 - s**3 + 26 * s**2 - 28 * s + 8)
    c = num / (2 * (s - 2) ** 3 * (s**2 + 4 * s - 4))
    value = mp.mpf(c.x.numerator) / c.x.denominator + mp.sqrt(7) * c.y.numerator / c.y.denominator
    assert abs(value - mp.mpf("0.043461")) < mp.mpf("1e-6")


def test_boundary_sign_on_whole_range():
    """The quintic is negative on [2/3, 0.781], which contains every s*(alpha_L), alpha_L in (0, 1).

    Exact: on each cell of a rational mesh, the value at the midpoint plus a derivative bound is
    negative. The other factors of the coefficient have constant sign there.
    """

    def quintic(s):
        return 6 * s**5 - 13 * s**4 - s**3 + 26 * s**2 - 28 * s + 8

    lo, hi, n = F(2, 3), F(781, 1000), 400
    # s*(0) = (sqrt 17 - 1)/4 < hi, since 17 < (4 hi + 1)^2; s*(1) = 2/3.
    assert (4 * hi + 1) ** 2 > 17
    step = (hi - lo) / n
    lipschitz = 5 * 6 * hi**4 + 4 * 13 * hi**3 + 3 * hi**2 + 2 * 26 * hi + 28
    worst = max(quintic(lo + step * (k + H)) for k in range(n))
    assert worst + lipschitz * step / 2 < 0
    # (s - 2)^3 < 0 and s^2 + 4 s - 4 < 0 on the range, so the coefficient is positive.
    assert hi < 2 and hi**2 + 4 * hi - 4 < 0


def biases(a, al, e):
    """Numerical biases at the unique positive steady state, by monotone iteration then Newton."""
    a, al, e = mp.mpf(a), mp.mpf(al), mp.mpf(e)
    x, y = 1 - al, al
    for _ in range(200):
        d1, d2 = a + x + (1 + e) * y, a + x + y
        x, y = (1 - al) / (1 + (1 / d1 + 1 / d2) / 2), al / (1 + ((1 + e) / d1 + 1 / d2) / 2)
    x, y = mp.findroot(lambda p, q: flow(a, al, e, p, q, mp.mpf(1) / 2), (x, y))
    assert x > 0 and y > 0
    s = (-a + mp.sqrt(a * a + 4 * a)) / 2
    w = (-a + mp.sqrt(a * a + 4 * a * (1 + e))) / 2
    gte = w / (a + w) - s / (a + s)
    q = rates(a, e, x, y, mp.mpf(1) / 2)
    return dd(al, q) - gte, tsrn(al, q, mp.mpf(1) / 2) - gte


def test_finite_eps_numeric():
    mp.mp.dps = 50
    b1, b2 = biases(2, "0.9", "1e-3")  # the lead's instance of finding 1
    assert abs(b1 - mp.mpf("-5.66e-5")) < mp.mpf("5e-8")
    assert abs(b2 - mp.mpf("4.80e-5")) < mp.mpf("5e-8")
    b1, b2 = biases(1, "0.5", "1e-3")
    assert b1 < 0 < b2 and abs(b1) < abs(b2)
    b1, b2 = biases(4, "0.5", "1e-3")
    assert b1 < 0 < b2 and abs(b1) > abs(b2)
    a_star = mp.mpf(4) / 3 + 8 * mp.sqrt(7) / 21
    b1, b2 = biases(a_star, "0.5", "1e-4")
    assert abs((abs(b2) - abs(b1)) / mp.mpf("1e-8") - mp.mpf("0.0435")) < mp.mpf("1e-3")
    b1, b2 = biases(1, "0.5", "100")  # not small: both estimators overestimate
    assert b2 > 0
    assert abs(b1 - mp.mpf("0.054")) < mp.mpf("1e-3")
