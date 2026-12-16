"""Exact mirror of Saint-Jacques, Sorenson, Chen, and Xu (2019), arXiv:1903.08766v1.

Checks, with exact `Fraction` arithmetic, the formulas formalized in
`ExperimentLib/Papers/SaintJacquesSorensonChenXu/` and the findings of
`docs/notes/saint-jacques-sorenson-chen-xu-proof-check.md`:

* Bernoulli expectations of the four message classes and pair counts, by enumeration
  (equations (7) to (12)), including the off-by-diagonal slip in equations (8) and (9) and the
  conditional reading of equation (10);
* the identification of the total effect and of alpha (equations (17) to (19));
* the lift model of the appendix: closed forms of the send and receive lifts, the first-order
  coefficients of Propositions 1 and 2, the inverted `u` of Proposition 1, the wrong limit of
  Proposition 2, the slips of equation (21), and the affinity contrast of Section 3;
* the recipient-side permutation counterexample of Section 5.
"""

from __future__ import annotations

import itertools
from fractions import Fraction as F

# ---------------------------------------------------------------------------
# Design-based part: Bernoulli(p) over n units, messages on ordered pairs i != j.
# ---------------------------------------------------------------------------


def assignments(n):
    return itertools.product((False, True), repeat=n)


def weight(z, p):
    w = F(1)
    for zi in z:
        w *= p if zi else 1 - p
    return w


def expect(f, n, p):
    return sum(weight(z, p) * f(z) for z in assignments(n))


def class_total(m, z, a, b):
    """M_ab: messages from units with z = a to units with z = b, off the diagonal."""
    n = len(z)
    return sum(m[i][j] for i in range(n) for j in range(n)
               if i != j and z[i] == a and z[j] == b)


def class_count(z, a, b, diagonal):
    n = len(z)
    return sum(1 for i in range(n) for j in range(n)
               if (diagonal or i != j) and z[i] == a and z[j] == b)


def w(p, a):
    return p if a else 1 - p


M3 = [[0, 3, 1], [2, 0, 5], [4, 7, 0]]
S3 = sum(M3[i][j] for i in range(3) for j in range(3) if i != j)


def test_placebo_class_totals():
    """Equations (7), (11), (14): E M_ab = w(a) w(b) S under a placebo."""
    for p in (F(1, 2), F(1, 3), F(3, 4)):
        for a in (True, False):
            for b in (True, False):
                e = expect(lambda z: class_total(M3, z, a, b), 3, p)
                assert e == w(p, a) * w(p, b) * S3
        e_tt = expect(lambda z: class_total(M3, z, True, True), 3, p)
        e_tc = expect(lambda z: class_total(M3, z, True, False), 3, p)
        e_ct = expect(lambda z: class_total(M3, z, False, True), 3, p)
        e_cc = expect(lambda z: class_total(M3, z, False, False), 3, p)
        assert (1 - p) ** 2 / p ** 2 * e_tt == (1 - p) / p * e_tc == (1 - p) / p * e_ct == e_cc


def test_self_messages_break_placebo_equality():
    """With a self-message the four classes are no longer equal at p = 1/2 (reading i != j)."""
    p = F(1, 2)
    mself = [[1, 0], [0, 0]]
    e_tt = expect(lambda z: sum(mself[i][j] for i in range(2) for j in range(2)
                               if z[i] and z[j]), 2, p)
    e_tc = expect(lambda z: sum(mself[i][j] for i in range(2) for j in range(2)
                               if z[i] and not z[j]), 2, p)
    assert e_tt == F(1, 2) and e_tc == 0


def test_pair_counts_eq_8_9():
    """Equations (8), (9): exact counts are n(n-1) p^2 e_tc. off the diagonal, not n^2 p^2."""
    for n in (1, 2, 3, 4):
        for p in (F(1, 2), F(1, 5)):
            for a in (True, False):
                for b in (True, False):
                    off = expect(lambda z: class_count(z, a, b, False), n, p)
                    assert off == n * (n - 1) * w(p, a) * w(p, b)
                    on = expect(lambda z: class_count(z, a, b, True), n, p)
                    diag = n * w(p, a) if a == b else 0
                    assert on == n * (n - 1) * w(p, a) * w(p, b) + diag
    # The printed value n^2/4 fails for every n >= 1 under either convention.
    n, p = 3, F(1, 2)
    assert expect(lambda z: class_count(z, True, True, False), n, p) == F(6, 4) != F(9, 4)
    assert expect(lambda z: class_count(z, True, True, True), n, p) == F(12, 4) != F(9, 4)
    assert expect(lambda z: class_count(z, True, False, True), n, p) == F(6, 4)


def test_eq_10_conditional_reading():
    """Equation (10): E(M_ab / N_ab | N_ab > 0) = S / (n (n - 1)) for every class and every p,
    while the unconditional expectation with 0/0 := 0 depends on the class when p != 1/2."""
    n = 3
    for p in (F(1, 2), F(1, 3)):
        for a in (True, False):
            for b in (True, False):
                num = F(0)
                den = F(0)
                for z in assignments(n):
                    c = class_count(z, a, b, False)
                    if c > 0:
                        num += weight(z, p) * F(class_total(M3, z, a, b), c)
                        den += weight(z, p)
                assert num / den == F(S3, n * (n - 1))
    p = F(1, 3)

    def zero_conv(a, b):
        def f(z):
            c = class_count(z, a, b, False)
            return F(class_total(M3, z, a, b), c) if c else F(0)
        return expect(f, n, p)

    assert zero_conv(True, True) != zero_conv(False, False)


def test_no_response_eq_12_and_perfect_affinity_eq_13():
    """Equation (12): if control senders are unaffected, (1-p)/p E M_CT = E M_CC; equation (13)."""
    p = F(1, 3)

    def m_resp(z, i, j):
        # control senders unaffected; treated senders send 2 extra to treated recipients only
        base = M3[i][j]
        return base + (2 if z[i] and z[j] else 0)

    def total(z, a, b):
        return sum(m_resp(z, i, j) for i in range(3) for j in range(3)
                   if i != j and z[i] == a and z[j] == b)

    e_tt = expect(lambda z: total(z, True, True), 3, p)
    e_tc = expect(lambda z: total(z, True, False), 3, p)
    e_ct = expect(lambda z: total(z, False, True), 3, p)
    e_cc = expect(lambda z: total(z, False, False), 3, p)
    assert (1 - p) / p * e_ct == e_cc
    assert (1 - p) ** 2 / p ** 2 * e_tt > (1 - p) / p * e_tc == (1 - p) / p * e_ct == e_cc


# ---------------------------------------------------------------------------
# Identification (equations (17) to (19)) at the level of expectations.
# ---------------------------------------------------------------------------


def test_identification_eq_17_19():
    p = F(2, 7)
    s0 = F(11)
    tt1 = F(19)          # normalized TT total, the same at every ramp (equation (16))
    e_tt_p = p ** 2 * tt1
    e_cc_p = (1 - p) ** 2 * s0
    assert tt1 - s0 == e_tt_p / p ** 2 - e_cc_p / (1 - p) ** 2
    e_tc1, e_ct1 = F(5), F(3)
    m0_tc = m0_ct = p * (1 - p) * s0
    alpha18 = (e_ct1 - m0_ct) / (e_tc1 - m0_tc)
    alpha19 = (e_ct1 - p / (1 - p) * e_cc_p) / (e_tc1 - p / (1 - p) * e_cc_p)
    assert alpha18 == alpha19


# ---------------------------------------------------------------------------
# The lift model of Section 4.3 and the appendix.
# ---------------------------------------------------------------------------


def model(p, a, q1, q2, c=F(1)):
    tt = p ** 2 * c * (1 + q1 / (1 - a))
    tc = p * (1 - p) * c * (1 + q2 / (1 - a ** 2))
    ct = p * (1 - p) * c * (1 + q2 * a / (1 - a ** 2))
    cc = (1 - p) ** 2 * c
    return tt, tc, ct, cc


def lifts(p, a, q1, q2, c=F(1)):
    tt, tc, ct, cc = model(p, a, q1, q2, c)
    send = ((tt + tc) / p) / ((ct + cc) / (1 - p)) - 1
    recv = ((tt + ct) / p) / ((tc + cc) / (1 - p)) - 1
    return send, recv


PARAMS = [(F(1, 2), F(1, 3), F(1, 2)), (F(1, 4), F(1, 5), F(1)), (F(7, 10), F(2, 5), F(-1, 3)),
          (F(1, 3), F(0), F(2))]


def test_closed_forms():
    for p, a, u in PARAMS:
        for q in (F(1, 10), F(-1, 7), F(3)):
            q1 = (1 + u) * q
            for c in (F(1), F(5, 2)):
                send, recv = lifts(p, a, q1, q, c)
                assert send == q * (1 + p * u * (1 + a)) / (1 - a ** 2 + p * q * a)
                # The appendix prints the denominator 1 - a^2 + p q2 a; it is 1 - a^2 + p q2.
                assert recv == q * (a + p * u * (1 + a)) / (1 - a ** 2 + p * q)


def first_order(f, eps=F(1, 10 ** 12)):
    """f(eps)/eps; the remainder is O(eps), so this pins the coefficient to 1e-10."""
    return f(eps) / eps


def test_prop_1_coefficient_and_inverted_u():
    for p, a, u in PARAMS:
        def total(q):
            s, r = lifts(p, a, (1 + u) * q, q)
            return s + r
        coef = (1 + 2 * p * u) / (1 - a)       # q1/(1-a) (1+2pu)/(1+u) with q1 = (1+u) q2
        assert abs(first_order(total) - coef) < F(1, 10 ** 9)
        # exact remainder: total(q) - q coef = q^2 * bounded
        q = F(1, 1000)
        rem = (total(q) - q * coef) / q ** 2
        assert abs(rem) < 100
    # Printed u = q2/q1 - 1: wrong coefficient off p = 1/2 and off u = 0.
    p, a, r = F(1, 4), F(0), F(2)            # q1 = r q2
    true_coef = (1 + 2 * p * (r - 1)) / (1 - a)
    up = 1 / r - 1
    printed = r * (1 + 2 * p * up) / ((1 - a) * (1 + up))
    assert true_coef == F(3, 2) and printed == F(3)


def test_prop_1_remark_signs():
    for p in (F(1, 4), F(3, 4)):
        for u in (F(1, 2), F(-1, 2)):
            ratio = (1 + 2 * p * u) / (1 + u)
            under = ratio < 1
            assert under == ((p < F(1, 2)) == (u > 0))
    assert (1 + 2 * F(1, 2) * F(5)) / (1 + F(5)) == 1


def test_prop_2_limit():
    p, a, u = F(1, 2), F(0), F(1)
    s, r = lifts(p, a, (1 + u) * F(1, 10 ** 12), F(1, 10 ** 12))
    limit = (a + p * u * (1 + a)) / (1 + p * u * (1 + a))
    printed = (a + p * u * a) / (1 + p * u * a)
    assert limit == F(1, 3) and printed == 0
    assert abs(r / s - limit) < F(1, 10 ** 9)
    # at u = 0 both reduce to alpha
    for a in (F(1, 3), F(3, 5)):
        assert (a + 0) / (1 + 0) == a


def test_eq_21_slips():
    p, a, q1 = F(1, 2), F(0), F(1)
    tt, tc, ct, cc = model(p, a, q1, F(0))
    printed = q1 / (1 - a) * p ** 2 / (1 - p ** 2) * cc
    assert tt == F(1, 2) and printed == F(1, 12)
    assert tt == (1 + q1 / (1 - a)) * p ** 2 / (1 - p) ** 2 * cc


def test_affinity_contrast():
    """Section 3: the printed contrast is nonzero under no affinity; the four-class one is zero."""
    for p, a, _ in PARAMS:
        q = F(1, 5)
        tt, tc, ct, cc = model(p, a, q, q)
        printed = (1 - p) ** 2 / p ** 2 * tt - (1 - p) / (2 * p) * (tc + ct)
        assert printed == (1 - p) ** 2 * q / (2 * (1 - a))
        fixed = (1 - p) ** 2 / p ** 2 * tt - (1 - p) / p * (tc + ct) + cc
        assert fixed == 0
        q1, q2 = F(1, 2), F(1, 5)
        tt, tc, ct, cc = model(p, a, q1, q2)
        fixed = (1 - p) ** 2 / p ** 2 * tt - (1 - p) / p * (tc + ct) + cc
        assert fixed == (1 - p) ** 2 * (q1 - q2) / (1 - a)


def test_geometric_series_eq_20():
    q1, a = F(3, 10), F(1, 4)
    partial = sum(q1 * a ** k for k in range(60))
    assert abs(partial - q1 / (1 - a)) < F(1, 10 ** 30)


def test_stylized_example():
    m = F(7)
    for z in assignments(3):
        if any(z) and not all(z):
            y = [2 * m if any(z) else m for _ in z]
            t = [y[i] for i in range(3) if z[i]]
            c = [y[i] for i in range(3) if not z[i]]
            assert sum(t) / len(t) - sum(c) / len(c) == 0


# ---------------------------------------------------------------------------
# Section 5: recipient-side permutation under the null "recipient labels do not matter".
# ---------------------------------------------------------------------------


def test_recipient_permutation_distribution_differs():
    """n = 2, p = 1/2, M_ij(z) = z_i: the statistic sum_{i != j} z_j M_ij has law Bern-type
    {0: 3/4, 2: 1/4}; with fresh recipient labels w it has P(2) = 1/16."""
    p = F(1, 2)
    obs = {}
    perm = {}
    for z in assignments(2):
        t = sum(z[j] * z[i] for i in range(2) for j in range(2) if i != j)
        obs[t] = obs.get(t, 0) + weight(z, p)
        for wv in assignments(2):
            t2 = sum(wv[j] * z[i] for i in range(2) for j in range(2) if i != j)
            perm[t2] = perm.get(t2, 0) + weight(z, p) * weight(wv, p)
    assert obs == {0: F(3, 4), 2: F(1, 4)}
    assert perm[2] == F(1, 16)
