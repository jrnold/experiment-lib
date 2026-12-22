# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "mpmath"]
# ///
"""Mirror of `ExperimentLib/Papers/JohariLiLiskovichWeintraub/`.

Johari, Li, Liskovich & Weintraub (arXiv:2002.05670v5), bias in two-sided platforms. The steady
state (9) of the TSR system (13)-(16) is computed in two ways: as an exact power series in
`kappa = lambda/tau` (demand side) or `x = tau/lambda` (supply side) with `fractions.Fraction`
coefficients, and numerically with 60-digit `mpmath`.

Exact: the first-order coefficient `101/432` and the third-order coefficient `3/8` behind the two
counterexamples to Corollary 1 as printed (unscaled); on the supply side the design (26) is
replaced there by its limit, which changes the estimator only by `O(exp(-kappa))`. Numerical: the
limits themselves, with the design (26), and the scaled limits that Lean proves. Neither
counterexample is in Lean. The file also checks the finding that the relative bias of LR tends to
zero in the supply limit (not in Lean), and the slips listed in the proof-check note.

Lean names: `Market.tsr`, `Market.Q`, `gte`, `crEst`, `lrEst`, `tsrnEst`, `designC`, `designL`,
`tsrn_unbiased_demand`, `tsrn_unbiased_supply`, `lr_biased_demand`, `cr_biased_supply`,
`Witness.wM`, `Witness.lrBiasDemand_value`, `Witness.crBiasSupply_value`.
"""

from __future__ import annotations

from fractions import Fraction as F
from math import exp, factorial

import pytest
from mpmath import mp, mpf

ORDER = 6  # series are truncated after x**(ORDER - 1)
HALF = F(1, 2)
# phi, eps, w, w-tilde, rho, nu
HOM = ([F(1)], [F(1)], [[F(1)]], [[F(2)]], [F(1)], [F(1)])  # Lean's `Witness.wM`
HET = (
    [F(3, 10), F(7, 10)], [F(1), F(2)],
    [[F(1), F(1, 2)], [F(1, 5), F(3)]], [[F(3, 2), F(1)], [F(2, 5), F(4)]],
    [F(2, 5), F(3, 5)], [F(1), F(3)],
)


class Series:
    """A power series with rational coefficients, truncated at `ORDER` terms."""

    def __init__(self, *coef):
        self.c = ([F(a) for a in coef] + [F(0)] * ORDER)[:ORDER]

    @staticmethod
    def of(a):
        return a if isinstance(a, Series) else Series(a)

    def __add__(self, other):
        return Series(*(a + b for a, b in zip(self.c, Series.of(other).c, strict=True)))

    __radd__ = __add__

    def __neg__(self):
        return Series(*(-a for a in self.c))

    def __sub__(self, other):
        return self + (-Series.of(other))

    def __rsub__(self, other):
        return Series.of(other) - self

    def __mul__(self, other):
        o = Series.of(other).c
        return Series(*(sum(self.c[i] * o[n - i] for i in range(n + 1)) for n in range(ORDER)))

    __rmul__ = __mul__

    def __truediv__(self, other):
        o, q = Series.of(other).c, []
        for n in range(ORDER):
            q.append((self.c[n] - sum(q[i] * o[n - i] for i in range(n))) / o[0])
        return Series(*q)

    def __rtruediv__(self, other):
        return Series.of(other) / self

    def __eq__(self, other):
        return self.c == Series.of(other).c


X = Series(0, 1)
EXP_NEG_X = Series(*(F((-1) ** n, factorial(n)) for n in range(ORDER)))


def tsr(market, a_c, a_l):
    """The TSR system (13)-(16): customers `(i, c)`, listings `(j, t)`."""
    phi, eps, w, wt, rho, nu = market
    cs = [(i, c) for i in (0, 1) for c in range(len(phi))]
    ls = [(j, t) for j in (0, 1) for t in range(len(rho))]
    return (
        cs, ls,
        [(a_c if i else 1 - a_c) * phi[c] for i, c in cs],
        [eps[c] for _, c in cs],
        [[(wt if i and j else w)[c][t] for j, t in ls] for i, c in cs],
        [(a_l if j else 1 - a_l) * rho[t] for j, t in ls],
        [nu[t] for _, t in ls],
    )


def attraction(phi, eps, w, s):
    denom = [e + sum(a * b for a, b in zip(row, s, strict=True))
             for e, row in zip(eps, w, strict=True)]
    att = [sum(phi[c] * w[c][m] / denom[c] for c in range(len(phi))) for m in range(len(s))]
    return denom, att


def rates(market, a_c, a_l, step, done):
    """`Q_ij / lambda`, iterating `s <- step(rho, nu, A(s))` from `s = rho` until `done`."""
    cs, ls, phi, eps, w, rho, nu = tsr(market, a_c, a_l)
    s, k = rho, 0
    while True:
        _, att = attraction(phi, eps, w, s)
        new = [step(r, n, a) for r, n, a in zip(rho, nu, att, strict=True)]
        k += 1
        stop = done(k, s, new)
        s = new
        if stop:
            break
    denom, _ = attraction(phi, eps, w, s)
    q = dict.fromkeys(((i, j) for i in (0, 1) for j in (0, 1)), 0)
    for c, (i, _) in enumerate(cs):
        for m, (j, _) in enumerate(ls):
            q[i, j] = q[i, j] + phi[c] * w[c][m] * s[m] / denom[c]
    return q


def rates_demand(market, a_c, a_l):
    """Series in `kappa`; each iteration fixes one more coefficient."""
    return rates(market, Series.of(a_c), Series.of(a_l),
                 lambda r, n, a: r * n / (n + X * a), lambda k, *_: k > ORDER + 1)


def rates_supply(market, a_c, a_l):
    """Series in `x = 1 / kappa`; each iteration fixes one more coefficient."""
    return rates(market, Series.of(a_c), Series.of(a_l),
                 lambda r, n, a: X * r * n / (X * n + a), lambda k, *_: k > ORDER + 1)


def rates_num(market, a_c, a_l, kappa):
    market = tuple([[mpf(a.numerator) / a.denominator for a in r] if isinstance(r, list)
                    else mpf(r.numerator) / r.denominator for r in part] for part in market)
    tol = mpf(10) ** (10 - mp.dps)

    def done(k, s, new):
        assert k < 5000
        return max(abs(a - b) for a, b in zip(s, new, strict=True)) < tol / (1 + kappa)

    return rates(market, a_c, a_l, lambda r, n, a: r * n / (n + kappa * a), done)


def gte(q_at):
    return q_at(1, 1)[1, 1] - q_at(0, 0)[0, 0]


def cr(q_at, a):
    q = q_at(a, 1)
    return q[1, 1] / a - q[0, 1] / (1 - a)


def lr(q_at, a):
    q = q_at(1, a)
    return q[1, 1] / a - q[1, 0] / (1 - a)


def tsrn(q_at, a_c, a_l):
    q = q_at(a_c, a_l)
    return q[1, 1] / (a_c * a_l) - (q[0, 1] + q[1, 0] + q[0, 0]) / (1 - a_c * a_l)


def tsrn_gap_num(market, bar_c, bar_l, kappa):
    """`(TSRN - GTE) / lambda` with the design (26)."""
    e = mp.exp(-kappa)

    def q_at(a, b):
        return rates_num(market, mpf(a), mpf(b), kappa)

    return tsrn(q_at, 1 - e + bar_c * e, bar_l * (1 - e) + e) - gte(q_at)


@pytest.fixture(autouse=True)
def precision():
    with mp.workdps(60):
        yield


# --- Theorems 3 and 4: the Lean witness values ---


def test_theorem_3_witness_values():
    def q_at(a, b):
        return rates_demand(HOM, a, b)

    assert (cr(q_at, HALF) - gte(q_at)).c[0] == 0
    assert (lr(q_at, HALF) - gte(q_at)).c[0] == F(7, 30)


def test_theorem_4_witness_values():
    """`Q / tau = (Q / lambda) / x`, so the limit over `tau` is the coefficient of `x`."""
    def q_at(a, b):
        return rates_supply(HOM, a, b)

    for est in (gte(q_at), lr(q_at, HALF)):
        assert est.c[:2] == [0, 0]
    assert (cr(q_at, HALF) - gte(q_at)).c[:2] == [0, F(2, 3)]


# --- Corollary 1: the unscaled claim fails, the scaled one holds ---


def test_corollary_1_demand_coefficient_exact():
    """`(TSRN - GTE) / lambda = (101/432) kappa + O(kappa^2)` with the design (26)."""
    def q_at(a, b):
        return rates_demand(HOM, a, b)

    a_c = 1 - EXP_NEG_X + HALF * EXP_NEG_X
    a_l = HALF * (1 - EXP_NEG_X) + EXP_NEG_X
    gap = tsrn(q_at, a_c, a_l) - gte(q_at)
    assert gap.c[:2] == [0, F(101, 432)]
    assert gte(q_at).c[:2] == [F(1, 6), F(-5, 216)]


def test_corollary_1_supply_coefficient_exact():
    """At the limiting design `(1, 1/2)`, `(TSRN - GTE) / tau = (3/8) x^3 + O(x^4)`."""
    def q_at(a, b):
        return rates_supply(HOM, a, b)

    gap = tsrn(q_at, 1, HALF) - gte(q_at)  # over lambda, so one more power of x
    assert gap.c[:5] == [0, 0, 0, 0, F(3, 8)]


def test_corollary_1_demand_unscaled_limit():
    """`lambda = n`, `tau = n^2`: the unscaled gap tends to `101/432`; over `lambda`, to 0."""
    limit = mpf(101) / 432
    errors = []
    for n in (10, 100, 1000, 10000):
        scaled = tsrn_gap_num(HOM, mpf(1) / 2, mpf(1) / 2, mpf(1) / n)
        assert 0 < scaled < mpf(1) / n
        errors.append(abs(n * scaled - limit) * n)
    assert all(e < mpf("0.2") for e in errors)  # error of order 1/n


def test_corollary_1_supply_unscaled_limit():
    """`lambda = n^4`, `tau = n^3`: the unscaled gap tends to `3/8`; over `tau`, to 0."""
    limit = mpf(3) / 8
    for n in (10, 100, 1000, 10000):
        over_tau = n * tsrn_gap_num(HOM, mpf(1) / 2, mpf(1) / 2, mpf(n))
        assert 0 < over_tau < mpf(1) / n**2
        assert abs(mpf(n) ** 3 * over_tau - limit) < mpf(1) / n


# --- The remark after Theorem 4: the relative bias of LR tends to zero ---


def test_lr_relative_bias_tends_to_zero_exact():
    """`LR / tau` and `GTE / tau` share the leading coefficient
    `sum_theta rho nu^2 (1/G - 1/G-tilde)`, which is positive, so `LR / GTE -> 1`."""
    for market in (HOM, HET):
        phi, eps, w, wt, rho, nu = market

        def g(weights, t, phi=phi, eps=eps):
            return sum(p * row[t] / e for p, row, e in zip(phi, weights, eps, strict=True))

        lead = sum(rho[t] * nu[t] ** 2 * (1 / g(w, t) - 1 / g(wt, t)) for t in range(len(rho)))
        assert lead > 0
        for a in (F(1, 5), HALF, F(4, 5)):
            def q_at(b, c, market=market):
                return rates_supply(market, b, c)

            assert gte(q_at).c[:3] == [0, 0, lead]
            assert lr(q_at, a).c[:3] == [0, 0, lead]


def test_lr_relative_bias_homogeneous_rate():
    """In the homogeneous market the relative bias is `(3/4) x^2 + O(x^3)`."""
    def q_at(a, b):
        return rates_supply(HOM, a, b)

    gap = lr(q_at, HALF) - gte(q_at)
    assert gap.c[:5] == [0, 0, 0, 0, F(3, 8)]
    assert gap.c[4] / gte(q_at).c[2] == F(3, 4)


@pytest.mark.parametrize("market", [HOM, HET])
def test_lr_relative_bias_numeric(market):
    rel = []
    for kappa in (100, 1000, 10000):
        def q_at(a, b, kappa=kappa):
            return rates_num(market, mpf(a), mpf(b), mpf(kappa))

        g = gte(q_at)
        rel.append(abs((lr(q_at, mpf(1) / 2) - g) / g))
        assert cr(q_at, mpf(1) / 2) / g > kappa / 10  # CR's relative bias diverges
    assert rel[0] > rel[1] > rel[2]
    assert rel[2] < mpf(10) ** -5


# --- Slips in the text and the appendix proofs ---


def test_proposition_1_off_diagonal_derivative():
    """The derivative of `-lambda phi p_1` in `s_2` is `phi w_1 w_2 s_1 / D^2`, not the printed
    `phi alpha_1^2 s_1 v_1 s_2 v_2 / D^2` (one customer type, `lambda = phi = 1`)."""
    a1, a2, v1, v2, s1, s2 = F(1, 2), F(1, 3), F(2), F(3), F(1, 4), F(1, 5)

    def p1(t):
        return a1 * v1 * s1 / (1 + a1 * v1 * s1 + a2 * v2 * t)

    d = 1 + a1 * v1 * s1 + a2 * v2 * s2
    right = a1 * v1 * a2 * v2 * s1 / d**2
    printed = a1**2 * s1 * v1 * s2 * v2 / d**2
    h = F(1, 10**6)
    slope = -(p1(s2 + h) - p1(s2 - h)) / (2 * h)
    assert abs(slope - right) < F(1, 10**9)
    assert abs(slope - printed) > F(1, 100)


def test_proposition_2_terms_not_bounded_by_one():
    """`alpha v / (eps + sum alpha v s)` can exceed 1; it is bounded by `alpha v / eps`."""
    s, w = (F(99, 100), F(1, 100)), (F(1, 1000), F(1000))
    term = w[1] / (1 + w[0] * s[0] + w[1] * s[1])
    assert 90 < term < 91


def test_lemma_2_proof_display():
    """`X` in {0, 2} with equal odds, `Z = 0`, `eps = 1`, at `X = 0`: the display without absolute
    values fails, and with them it holds."""
    mu, x = F(1), F(0)
    left = x / (1 + x) - mu / (1 + mu)
    right = x - mu
    assert (left, right) == (F(-1, 2), F(-1))
    assert not left <= right
    assert abs(left) <= abs(right)


def test_lemma_3_proof_display():
    """`Ny = 1`, `p = 0.1`, `delta = 0.5`: `E|X/(Ny) - p| = 0.18` exceeds the printed bound."""
    p, delta = 0.1, 0.5
    left = p * (1 - p) + (1 - p) * p
    e = 2 * exp(-(delta**2) * p / 3)
    assert left == pytest.approx(0.18)
    assert (1 - e) * delta * p + e * p == pytest.approx(0.149, abs=1e-3)


def test_homogeneous_figure_caption():
    """Booking probability at `lambda = tau`: 20% and 23% need `alpha = 1`, not `alpha = 0.5`."""
    def booking(alpha, v):
        w = F(alpha) * F(v)
        market = ([F(1)], [F(1)], [[w]], [[w]], [F(1)], [F(1)])
        return float(rates_num(market, mpf(0), mpf(0), mpf(1))[0, 0])

    assert booking("1", "0.315") == pytest.approx(0.201, abs=5e-4)
    assert booking("1", "0.394") == pytest.approx(0.232, abs=5e-4)
    assert booking("0.5", "0.315") == pytest.approx(0.1215, abs=5e-4)
    assert booking("0.5", "0.394") == pytest.approx(0.1443, abs=5e-4)
