"""Exact checks mirroring ``ExperimentLib/Papers/LiaoKroerEtAl`` (Liao, Kroer, et al. 2025,
"Interference Among First-Price Pacing Equilibria: A Bias and Variance Analysis",
arXiv:2402.07322v3), Theorem 1 in the finite-item case.

The Lean proof finds the contaminated equilibrium in closed form: for small ``alpha >= 0`` the
winners and the paced set of ``M_0`` persist, ``beta*_{alpha,i} = b_i / D_i(alpha)`` for paced
buyers with ``D_i(alpha) = alpha c_i + (1 - alpha) a_i`` (``a``, ``c`` the spend rates on ``s``
and ``s'`` at the ``M_0`` winners), and ``1`` for unpaced ones. This file checks, with
``fractions.Fraction``:

* that the closed form satisfies every FPPE condition of the contaminated market, checked
  directly from Definition 5 (``isFPPE_betaExpl``);
* the exact difference quotient behind ``hasSupplyDirDeriv_contamBeta``, and that its limit is
  ``-(P H P)^+ delta`` with the Hessian and ``delta`` computed by finite differences of the EG
  objective and the price function, independently of the closed form (``biasFormula_eq``);
* the exact error ``debiasedBeta_sub_eq`` and the ``O(alpha^2)`` bound
  ``norm_debiasedBeta_sub_le``;
* the exact bias ``contamBeta_sub_eq`` and its two regimes (``contamBeta_sub_isTheta``,
  ``contamBeta_eq_of_balanced``);
* the witness market of ``Witness.lean``;
* the two findings that need numbers: Step 1's printed quotient has the opposite sign of
  Equation (5), and ``s_alpha`` is not a supply for ``alpha < 0``.
"""

import itertools
import random
from fractions import Fraction as F

import numpy as np
import pytest


def ldiv(x, y):
    """Division with Lean's convention x / 0 = 0."""
    return x / y if y != 0 else F(0)


def mix(s, s2, alpha):
    return [alpha * y + (1 - alpha) * x for x, y in zip(s, s2)]


def prices(v, beta, w=None):
    n, m = len(v), len(v[0])
    p = [max(beta[i] * v[i][j] for i in range(n)) for j in range(m)]
    if w is not None:
        p = [w[j] * p[j] for j in range(m)]
    return p


def is_fppe(v, b, w, beta, x):
    """Definition 5 with the supply folded into the values, checked exactly."""
    n, m = len(v), len(v[0])
    p = prices(v, beta, w)
    for i in range(n):
        if not (0 < beta[i] <= 1):
            return False
        for j in range(m):
            if x[i][j] < 0:
                return False
            if x[i][j] > 0 and beta[i] * w[j] * v[i][j] != p[j]:
                return False
    for j in range(m):
        tot = sum(x[i][j] for i in range(n))
        if tot > 1 or (p[j] > 0 and tot != 1):
            return False
    for i in range(n):
        spend = sum(x[i][j] * p[j] for j in range(m))
        if spend > b[i]:
            return False
        if beta[i] < 1 and spend != b[i]:
            return False
    return True


def winners(v, beta):
    """The unique highest bidder of each item with positive price, or None."""
    n, m = len(v), len(v[0])
    out = []
    for j in range(m):
        bids = [beta[i] * v[i][j] for i in range(n)]
        top = max(bids)
        if top <= 0:
            out.append(None)
            continue
        assert bids.count(top) == 1, "tie at beta*"
        out.append(bids.index(top))
    return out


def rates(v, w, win, i):
    return sum(w[j] * v[i][j] for j in range(len(win)) if win[j] == i)


def closed_form(v, b, s, s2, beta0, win, alpha):
    n = len(v)
    w = mix(s, s2, alpha)
    out = []
    for i in range(n):
        if beta0[i] < 1:
            out.append(b[i] / rates(v, w, win, i))
        else:
            out.append(F(1))
    return out


def alloc(win, n):
    return [[F(1) if win[j] == i else F(0) for j in range(len(win))] for i in range(n)]


def random_market(rng):
    """A market with an explicit FPPE of M_0, no ties, and SCS, built backwards from beta*."""
    while True:
        n, m = rng.choice([1, 2, 3]), rng.choice([3, 4, 5, 6])
        v = [[F(rng.randint(1, 9)) for _ in range(m)] for _ in range(n)]
        s = [F(rng.randint(0, 5)) for _ in range(m)]
        s2 = [F(rng.randint(0, 5)) for _ in range(m)]
        if sum(s) == 0 or sum(s2) == 0:
            continue
        s = [x / sum(s) for x in s]
        s2 = [x / sum(s2) for x in s2]
        beta0 = [F(1) if rng.random() < 0.35 else F(rng.randint(1, 9), 10) for _ in range(n)]
        try:
            win = winners(v, beta0)
        except AssertionError:
            continue
        # every item must have a winner in this construction
        if any(w is None for w in win):
            continue
        b = []
        ok = True
        for i in range(n):
            a = rates(v, s, win, i)
            spend = beta0[i] * a
            if beta0[i] < 1:
                if spend == 0:
                    ok = False
                    break
                b.append(spend)  # paced: spends exactly the budget
            else:
                b.append(spend + F(rng.randint(1, 5), 4))  # unpaced: strict slack (SCS)
        if not ok:
            continue
        if is_fppe(v, b, s, beta0, alloc(win, n)):
            return v, b, s, s2, beta0, win


def small_alpha(v, b, s, s2, beta0, win):
    """A rational alpha small enough that winners and the paced set persist."""
    for k in range(4, 40):
        alpha = F(1, 2**k)
        beta = closed_form(v, b, s, s2, beta0, win, alpha)
        if all((beta0[i] < 1) == (beta[i] < 1) for i in range(len(v))):
            try:
                if winners(v, beta) == win:
                    return alpha
            except AssertionError:
                pass
    raise AssertionError("no small alpha found")


MARKETS = [random_market(random.Random(seed)) for seed in range(60)]


@pytest.mark.parametrize("market", MARKETS)
def test_closed_form_is_fppe(market):
    v, b, s, s2, beta0, win = market
    alpha = small_alpha(*market)
    n = len(v)
    for a in [alpha, alpha / 2, alpha / 3]:
        beta = closed_form(v, b, s, s2, beta0, win, a)
        assert is_fppe(v, b, mix(s, s2, a), beta, alloc(win, n))


def eg_and_price(v, b, beta):
    """Float versions of the price vector and of the EG objective
    beta -> sum_j w_j max_i beta_i v_ij - sum_i b_i log beta_i, for finite differences."""
    vv = np.array([[float(x) for x in row] for row in v])
    bb = np.array([float(x) for x in b])

    def price(bt):
        return (bt[:, None] * vv).max(axis=0)

    def eg(bt, w):
        return float(np.dot(w, price(bt)) - np.dot(bb, np.log(bt)))

    return price, eg, np.array([float(x) for x in beta]), bb


@pytest.mark.parametrize("market", MARKETS)
def test_bias_formula_matches_finite_differences(market):
    v, b, s, s2, beta0, win = market
    alpha = small_alpha(*market)
    n = len(v)
    beta = closed_form(v, b, s, s2, beta0, win, alpha)
    price, eg, bt, bb = eg_and_price(v, b, beta)
    w = np.array([float(x) for x in mix(s, s2, alpha)])
    sd = np.array([float(x - y) for x, y in zip(s, s2)])
    h = 1e-5 * float(min(beta))
    e = np.eye(n)
    hess = np.array([[(eg(bt + h * e[k] + h * e[l], w) - eg(bt + h * e[k] - h * e[l], w)
                       - eg(bt - h * e[k] + h * e[l], w) + eg(bt - h * e[k] - h * e[l], w))
                      / (4 * h * h) for l in range(n)] for k in range(n)])
    delta = np.array([np.dot(sd, (price(bt + h * e[i]) - price(bt - h * e[i])) / (2 * h))
                      for i in range(n)])
    P = np.diag([1.0 if beta[i] < 1 else 0.0 for i in range(n)])
    formula = -np.linalg.pinv(P @ hess @ P) @ delta
    # the closed form of biasFormula_eq
    expect = []
    for i in range(n):
        if beta0[i] < 1:
            a, c = rates(v, s, win, i), rates(v, s2, win, i)
            dd = rates(v, mix(s, s2, alpha), win, i)
            expect.append(float(-(b[i] * (a - c)) / dd**2))
        else:
            expect.append(0.0)
    assert np.allclose(np.diag(P) * hess.diagonal(), np.diag(P) * bb / bt**2, rtol=1e-4)
    assert np.allclose(formula, expect, rtol=1e-4, atol=1e-6)


@pytest.mark.parametrize("market", MARKETS)
def test_difference_quotient_exact(market):
    """slope_eq: (beta*_{alpha - t} - beta*_alpha)/t = b (c - a)/(D(alpha - t) D(alpha))."""
    v, b, s, s2, beta0, win = market
    alpha = small_alpha(*market)
    for t in [alpha / 2, alpha / 5, alpha / 17]:
        lo = closed_form(v, b, s, s2, beta0, win, alpha - t)
        hi = closed_form(v, b, s, s2, beta0, win, alpha)
        for i in range(len(v)):
            q = (lo[i] - hi[i]) / t
            if beta0[i] < 1:
                a, c = rates(v, s, win, i), rates(v, s2, win, i)
                d1 = rates(v, mix(s, s2, alpha - t), win, i)
                d2 = rates(v, mix(s, s2, alpha), win, i)
                assert q == b[i] * (c - a) / (d1 * d2)
            else:
                assert q == 0


@pytest.mark.parametrize("market", MARKETS)
def test_debiased_error_and_bound(market):
    """debiasedBeta_sub_eq and norm_debiasedBeta_sub_le."""
    v, b, s, s2, beta0, win = market
    alpha = small_alpha(*market)
    n = len(v)
    # Lean's constant, with Lean's convention x / 0 = 0 (an unpaced buyer may win nothing)
    const = sum(ldiv((rates(v, s, win, i) - rates(v, s2, win, i)) ** 2, rates(v, s, win, i) * b[i])
                for i in range(n))
    for a in [alpha, alpha / 2, alpha / 7]:
        beta = closed_form(v, b, s, s2, beta0, win, a)
        errs = []
        for i in range(n):
            if beta0[i] < 1:
                ai, ci = rates(v, s, win, i), rates(v, s2, win, i)
                dd = rates(v, mix(s, s2, a), win, i)
                formula = -(b[i] * (ai - ci)) / dd**2
                err = beta[i] + a * formula - beta0[i]
                assert err == -(b[i] * a**2 * (ai - ci) ** 2) / (ai * dd**2)
                bias = beta[i] - beta0[i]
                assert bias == b[i] * a * (ai - ci) / (ai * dd)
            else:
                err = beta[i] - beta0[i]
                assert err == 0
            errs.append(abs(err))
        assert max(errs) <= const * a**2


def test_witness():
    """Witness.lean: one buyer, b = 1/2, values (1, 3), s = (1, 0), s' = (0, 1)."""
    v, b, s, s2 = [[F(1), F(3)]], [F(1, 2)], [F(1), F(0)], [F(0), F(1)]
    beta0, win = [F(1, 2)], [0, 0]
    assert is_fppe(v, b, s, beta0, alloc(win, 1))
    for a in [F(1, 10), F(1, 100), F(1, 3)]:
        beta = closed_form(v, b, s, s2, beta0, win, a)
        assert beta[0] == 1 / (2 * (1 + 2 * a))
        assert is_fppe(v, b, mix(s, s2, a), beta, alloc(win, 1))
        formula = -(b[0] * (1 - 3)) / (1 + 2 * a) ** 2
        assert formula == 1 / (1 + 2 * a) ** 2
        assert beta[0] + a * formula - beta0[0] == -(2 * a**2) / (1 + 2 * a) ** 2
        assert beta[0] - beta0[0] == -a / (1 + 2 * a)


def test_step1_sign():
    """Step 1 writes lim (beta*_0 - beta*_{-eps})/eps, the negative of Equation (5) at 0.

    On the witness, extending the closed form to alpha = -eps, the printed quotient tends to
    b(a - c)/a^2 = -1 while formula(0) = 1."""
    b, a, c = F(1, 2), F(1), F(3)

    def beta(al):
        return b / (al * c + (1 - al) * a)

    for eps in [F(1, 10**k) for k in range(3, 8)]:
        printed = (beta(0) - beta(-eps)) / eps
        defined = (beta(-eps) - beta(0)) / eps  # Equation (5) at alpha = 0 needs beta*_{-eps}
        assert abs(printed - (-1)) < 10 * eps
        assert abs(defined - 1) < 10 * eps


def test_negative_alpha_not_a_supply():
    """s_alpha has a negative entry for alpha < 0 whenever s' puts mass where s does not."""
    s, s2 = [F(1), F(0)], [F(0), F(1)]
    for eps in [F(1, 10), F(1, 1000)]:
        assert min(mix(s, s2, -eps)) < 0


def test_balanced_contamination_has_no_bias():
    """contamBeta_eq_of_balanced: with s' = s every paced buyer has a = c, so
    beta*_alpha = beta*."""
    for market in MARKETS[:10]:
        v, b, s, _, beta0, win = market
        for a in [F(1, 10), F(1, 1000)]:
            beta = closed_form(v, b, s, s, beta0, win, a)
            assert beta == beta0


def test_pinv_of_diagonal():
    """Matrix.moorePenrose_diagonal: the pseudo-inverse of a diagonal matrix inverts the nonzero
    entries and keeps the zeros."""
    for d in itertools.product([0.0, 2.0, -0.5], repeat=3):
        expect = np.diag([0.0 if x == 0 else 1 / x for x in d])
        assert np.allclose(np.linalg.pinv(np.diag(d)), expect)
