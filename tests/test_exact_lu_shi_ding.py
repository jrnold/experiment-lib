# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "numpy"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/LuShiDing/`.

Lu, Shi & Ding (arXiv:2603.19573v2), randomized saturation designs. Every check enumerates the
design and computes in exact rational arithmetic (`fractions.Fraction`), except the square roots
in the Cauchy-Schwarz variance estimator and in V-bar, and the operator norms, which use floats.

Design Mechanism (Egger et al.): each sublocation is high or low with probability 1/2; villages in
a high sublocation are treated with probability 2/3, in a low one with probability 1/3.
Exposure: d_i = (A_i, S_i, H_i), S_i = 1{more than half of i's sublocation-mates treated},
H_i = 1{more than half of i's close out-of-sublocation villages treated} (eqs. (1)-(2)).

Lean names: `htW` (HT estimator with weights gamma), `target`, `lam`, `avar`, `seSq`, `hajW`,
`yHaj`, `DE`/`WIE`/`BIE` (defined by conditional expectations), `DEhat`/`WIEhat`/`BIEhat` (HT
estimators with policy weights from a design D_psi).
"""

from __future__ import annotations

import math
import random
from collections import deque
from fractions import Fraction as F
from itertools import product

import numpy as np
import pytest

CELLS = list(product([0, 1], repeat=3))
Q = {1: F(2, 3), 0: F(1, 3)}


# ---------------------------------------------------------------------------- designs


def egger_states(cl: list[int]) -> list[tuple[F, tuple[int, ...]]]:
    """All (probability, assignment) pairs of the Design Mechanism."""
    k = max(cl) + 1
    n = len(cl)
    out = []
    for lv in product([0, 1], repeat=k):
        for a in product([0, 1], repeat=n):
            p = F(1, 2**k)
            for i in range(n):
                qi = Q[lv[cl[i]]]
                p *= qi if a[i] else 1 - qi
            out.append((p, a))
    return out


def bernoulli_states(n: int, p: F) -> list[tuple[F, tuple[int, ...]]]:
    """iid Bernoulli(p) assignment: a different policy psi on the same network."""
    out = []
    for a in product([0, 1], repeat=n):
        pr = F(1)
        for x in a:
            pr *= p if x else 1 - p
        out.append((pr, a))
    return out


def thresh(a: tuple[int, ...], group: list[int]) -> int:
    """1{more than half of `group` treated} (eqs. (1)-(2), Lean `threshExpo`)."""
    return int(len(group) < 2 * sum(a[j] for j in group))


def threshold_expo(cl: list[int], close: dict[int, set[int]]):
    def d(i, a):
        mates = [j for j in range(len(cl)) if cl[j] == cl[i] and j != i]
        out = [j for j in sorted(close.get(i, set())) if cl[j] != cl[i]]
        return (a[i], thresh(a, mates), thresh(a, out))

    return d


def div0(x, y):
    """Lean's real division: x / 0 = 0."""
    return F(0) if y == 0 else x / y


class Design:
    """A finite design with exposures d(i, omega) on n units (Lean `FiniteDesign` + `d`)."""

    def __init__(self, states, d, n):
        self.states, self.d, self.n = states, d, n
        self._pi, self._pi2 = {}, {}

    def E(self, f):
        return sum(p * f(a) for p, a in self.states)

    def var(self, f):
        m = self.E(f)
        return self.E(lambda a: (f(a) - m) ** 2)

    def cov(self, f, g):
        return self.E(lambda a: f(a) * g(a)) - self.E(f) * self.E(g)

    def ind(self, i, e, a):
        return int(self.d(i, a) == e)

    def pi(self, i, e):
        if (i, e) not in self._pi:
            self._pi[(i, e)] = self.E(lambda a: self.ind(i, e, a))
        return self._pi[(i, e)]

    def pi2(self, i, j, e, e2):
        key = (i, j, e, e2)
        if key not in self._pi2:
            self._pi2[key] = self.E(lambda a: self.ind(i, e, a) * self.ind(j, e2, a))
        return self._pi2[key]

    def pr(self, pred):
        return self.E(lambda a: int(pred(a)))

    # Lean `htW`: n^-1 sum_i 1{d_i = e} gamma_i(e) y_i(e) / pi_i(e)
    def ht(self, e, gam, y, a):
        return sum(
            div0(self.ind(i, e, a) * gam(i, e) * y(i, e), self.pi(i, e)) for i in range(self.n)
        ) / self.n

    def target(self, e, gam, y):
        return sum(gam(i, e) * y(i, e) for i in range(self.n)) / F(self.n)

    def lam(self, e, e2, i, j):
        return div0(
            self.pi2(i, j, e, e2) - self.pi(i, e) * self.pi(j, e2), self.pi(i, e) * self.pi(j, e2)
        )

    # Lean `avar`: (Gamma y(e))^T Lambda(e; e') (Gamma y(e')) / n^2
    def avar(self, e, e2, gam, y):
        n = self.n
        return sum(
            gam(i, e) * y(i, e) * self.lam(e, e2, i, j) * gam(j, e2) * y(j, e2)
            for i in range(n)
            for j in range(n)
        ) / F(n * n)

    # Lean `seSq`: n^-2 sum over pairs with pi_ij > 0 of Omega_ij Y_hat_i Y_hat_j
    def se2(self, e, gam, y, a):
        t = F(0)
        for i in range(self.n):
            for j in range(self.n):
                if not (self.ind(i, e, a) and self.ind(j, e, a)):
                    continue
                pij = self.pi2(i, j, e, e)
                om = (pij - self.pi(i, e) * self.pi(j, e)) / pij
                wi = gam(i, e) * y(i, e) / self.pi(i, e)
                wj = gam(j, e) * y(j, e) / self.pi(j, e)
                t += om * wi * wj
        return t / F(self.n**2)

    # Lean `condE`: E[X 1{A}] / P(A)
    def condE(self, X, A):
        return self.E(lambda a: X(a) * int(A(a))) / self.pr(A)


ONE = lambda i, e: F(1)  # noqa: E731


def rand_outcomes(n: int, seed: int):
    rng = random.Random(seed)
    tab = {(i, e): F(rng.randint(-5, 5), rng.randint(1, 4)) for i in range(n) for e in CELLS}
    return lambda i, e: tab[(i, e)]


# ---------------------------------------------------------------------------- four villages

# Sublocations {0,1}, {2,3}; 0 close to 2, 1 close to 3 (Lean `Witness.D4`).
CL4 = [0, 0, 1, 1]
CLOSE4 = {0: {2}, 2: {0}, 1: {3}, 3: {1}}
D4_EXPO = threshold_expo(CL4, CLOSE4)


@pytest.fixture(scope="module")
def d4() -> Design:
    return Design(egger_states(CL4), D4_EXPO, 4)


@pytest.fixture(scope="module")
def psi4() -> Design:
    """A different policy on the same network: iid Bernoulli(1/3)."""
    return Design(bernoulli_states(4, F(1, 3)), D4_EXPO, 4)


def test_probabilities_sum_to_one(d4):
    assert sum(p for p, _ in d4.states) == 1


def test_d4_eq(d4):
    """Lean `d4_eq`: d_i = (A_i, A_mate(i), A_near(i))."""
    mate = [1, 0, 3, 2]
    near = [2, 3, 0, 1]
    for _, a in d4.states:
        for i in range(4):
            assert d4.d(i, a) == (a[i], a[mate[i]], a[near[i]])


def test_positivity_all_cells(d4):
    """Lean `pi4_pos`, `witness_overlap`: pi_i(e) in {5/36, 1/9}, all positive."""
    vals = {d4.pi(i, e) for i in range(4) for e in CELLS}
    assert vals == {F(5, 36), F(1, 9)}
    assert sum(d4.pi(0, e) for e in CELLS) == 1


def test_joint_pos_diagonal_cells(d4):
    """Lean `witness_joint_pos`: pi_ij((a,a,a);(a,a,a)) > 0."""
    for a in (0, 1):
        for i in range(4):
            for j in range(4):
                assert d4.pi2(i, j, (a, a, a), (a, a, a)) > 0


def test_joint_zero(d4):
    """Lean `witness_joint_zero_mates`, `witness_joint_zero_near`."""
    for a, h in product([0, 1], repeat=2):
        e = (a, 1 - a, h)
        assert d4.pi2(0, 1, e, e) == 0
    for a, s in product([0, 1], repeat=2):
        e = (a, s, 1 - a)
        assert d4.pi2(0, 2, e, e) == 0


def test_E_htW(d4):
    """Lean `E_htW`: E Y_hat^HT(e; Gamma) = Ybar(e; Gamma) when pi_i(e) > 0."""
    y = rand_outcomes(4, 1)
    gam = rand_outcomes(4, 2)
    for e in CELLS:
        assert d4.E(lambda a: d4.ht(e, gam, y, a)) == d4.target(e, gam, y)


def test_estimand_identities(psi4, d4):
    """Lean `DE_eq`, `WIE_eq`, `BIE_eq`: the conditional-expectation definitions equal the
    displayed sums over P(. | .), under the policy itself and under another policy."""
    y = rand_outcomes(4, 3)
    for D in (d4, psi4):
        n = D.n
        de = sum(
            D.condE(lambda a, i=i: y(i, (1, *D.d(i, a)[1:])), lambda a, i=i: D.d(i, a)[0] == 1)
            - D.condE(lambda a, i=i: y(i, (0, *D.d(i, a)[1:])), lambda a, i=i: D.d(i, a)[0] == 0)
            for i in range(n)
        ) / F(n)
        de_sum = F(0)
        for i in range(n):
            for a0 in (0, 1):
                pa = D.pr(lambda z, i=i, a0=a0: D.d(i, z)[0] == a0)
                for s, h in product([0, 1], repeat=2):
                    term = D.pi(i, (a0, s, h)) / pa * y(i, (a0, s, h))
                    de_sum += term if a0 == 1 else -term
        assert de == de_sum / n

        for a0 in (0, 1):
            wie = sum(
                D.condE(
                    lambda z, i=i: y(i, (a0, 1, D.d(i, z)[2])),
                    lambda z, i=i: D.d(i, z)[:2] == (a0, 1),
                )
                - D.condE(
                    lambda z, i=i: y(i, (a0, 0, D.d(i, z)[2])),
                    lambda z, i=i: D.d(i, z)[:2] == (a0, 0),
                )
                for i in range(n)
            ) / F(n)
            wie_sum = sum(
                D.pi(i, (a0, s, h))
                / D.pr(lambda z, i=i, s=s: D.d(i, z)[:2] == (a0, s))
                * y(i, (a0, s, h))
                * (1 if s == 1 else -1)
                for i in range(n)
                for s, h in product([0, 1], repeat=2)
            ) / F(n)
            assert wie == wie_sum

            bie = sum(
                D.condE(
                    lambda z, i=i: y(i, (a0, D.d(i, z)[1], 1)),
                    lambda z, i=i: (D.d(i, z)[0], D.d(i, z)[2]) == (a0, 1),
                )
                - D.condE(
                    lambda z, i=i: y(i, (a0, D.d(i, z)[1], 0)),
                    lambda z, i=i: (D.d(i, z)[0], D.d(i, z)[2]) == (a0, 0),
                )
                for i in range(n)
            ) / F(n)
            bie_sum = sum(
                D.pi(i, (a0, s, h))
                / D.pr(lambda z, i=i, h=h: (D.d(i, z)[0], D.d(i, z)[2]) == (a0, h))
                * y(i, (a0, s, h))
                * (1 if h == 1 else -1)
                for i in range(n)
                for s, h in product([0, 1], repeat=2)
            ) / F(n)
            assert bie == bie_sum


def estimands(D: Design, y):
    """DE, WIE(a), BIE(a) under policy D, by the displayed sums (checked above)."""
    n = D.n
    pA = lambda i, a0: D.pr(lambda z: D.d(i, z)[0] == a0)  # noqa: E731
    pAS = lambda i, a0, s: D.pr(lambda z: D.d(i, z)[:2] == (a0, s))  # noqa: E731
    pAH = lambda i, a0, h: D.pr(lambda z: (D.d(i, z)[0], D.d(i, z)[2]) == (a0, h))  # noqa: E731
    de = sum(
        D.pi(i, (a0, s, h)) / pA(i, a0) * y(i, (a0, s, h)) * (1 if a0 else -1)
        for i in range(n)
        for a0, s, h in CELLS
    ) / F(n)
    wie = {
        a0: sum(
            D.pi(i, (a0, s, h)) / pAS(i, a0, s) * y(i, (a0, s, h)) * (1 if s else -1)
            for i in range(n)
            for s, h in product([0, 1], repeat=2)
        )
        / F(n)
        for a0 in (0, 1)
    }
    bie = {
        a0: sum(
            D.pi(i, (a0, s, h)) / pAH(i, a0, h) * y(i, (a0, s, h)) * (1 if h else -1)
            for i in range(n)
            for s, h in product([0, 1], repeat=2)
        )
        / F(n)
        for a0 in (0, 1)
    }
    return de, wie, bie


def test_E_hat_estimators(d4, psi4):
    """Lean `E_DEhat`, `E_WIEhat`, `E_BIEhat`: the HT estimators with policy weights from D_psi
    are unbiased under the experimental design D, for D_psi = D and for another policy."""
    y = rand_outcomes(4, 4)
    for P in (d4, psi4):
        gDE = lambda i, e, P=P: P.pi(i, e) / P.pr(lambda z: P.d(i, z)[0] == e[0])  # noqa: E731
        gWIE = lambda i, e, P=P: P.pi(i, e) / P.pr(  # noqa: E731
            lambda z: P.d(i, z)[:2] == (e[0], e[1])
        )
        gBIE = lambda i, e, P=P: P.pi(i, e) / P.pr(  # noqa: E731
            lambda z: (P.d(i, z)[0], P.d(i, z)[2]) == (e[0], e[2])
        )

        def de_hat(a):
            return sum(
                d4.ht((1, s, h), gDE, y, a) - d4.ht((0, s, h), gDE, y, a)
                for s, h in product([0, 1], repeat=2)
            )

        de, wie, bie = estimands(P, y)
        assert d4.E(de_hat) == de
        for a0 in (0, 1):
            wie_hat = lambda a, a0=a0: sum(  # noqa: E731
                d4.ht((a0, 1, h), gWIE, y, a) - d4.ht((a0, 0, h), gWIE, y, a) for h in (0, 1)
            )
            bie_hat = lambda a, a0=a0: sum(  # noqa: E731
                d4.ht((a0, s, 1), gBIE, y, a) - d4.ht((a0, s, 0), gBIE, y, a) for s in (0, 1)
            )
            assert d4.E(wie_hat) == wie[a0]
            assert d4.E(bie_hat) == bie[a0]


def test_BIE_WIE_sat(d4):
    """Lean `BIE_sat`, `WIE_sat`: under the saturation design,
    BIE(a) = n^-1 sum_i sum_s P(S=s | A=a) [Y(a,s,1) - Y(a,s,0)] and
    WIE(a) = n^-1 sum_i sum_h P(H=h) [Y(a,1,h) - Y(a,0,h)]."""
    y = rand_outcomes(4, 5)
    _, wie, bie = estimands(d4, y)
    for a0 in (0, 1):
        b = sum(
            d4.pr(lambda z, i=i, s=s: d4.d(i, z)[:2] == (a0, s))
            / d4.pr(lambda z, i=i: d4.d(i, z)[0] == a0)
            * (y(i, (a0, s, 1)) - y(i, (a0, s, 0)))
            for i in range(4)
            for s in (0, 1)
        ) / F(4)
        w = sum(
            d4.pr(lambda z, i=i, h=h: d4.d(i, z)[2] == h) * (y(i, (a0, 1, h)) - y(i, (a0, 0, h)))
            for i in range(4)
            for h in (0, 1)
        ) / F(4)
        assert bie[a0] == b
        assert wie[a0] == w


def test_hajW_sub_target(d4):
    """Lean `hajW_sub_target`: Y_hat^HA - Ybar = Y_hat^HT(yHaj) / (Y_hat^HT(1) / (n^-1 sum gamma))."""
    y = rand_outcomes(4, 6)
    gam = lambda i, e: F(i + 1, 3)  # noqa: E731
    for e in CELLS:
        sg = sum(gam(i, e) for i in range(4))
        yhaj = lambda i, e2: y(i, e2) - sum(gam(j, e2) * y(j, e2) for j in range(4)) / sum(  # noqa: E731
            gam(j, e2) for j in range(4)
        )
        for _, a in d4.states:
            b = d4.ht(e, gam, ONE, a)
            if b == 0:
                continue
            haj = sg / 4 * d4.ht(e, gam, y, a) / b
            assert haj - d4.target(e, gam, y) == d4.ht(e, gam, yhaj, a) / (b / (sg / 4))


def test_theorem_4_1_identity(d4):
    """Lean `Cov_htW`: Cov(Y_hat(e), Y_hat(e')) = (Gamma y)^T Lambda (Gamma y') / n^2."""
    y = rand_outcomes(4, 7)
    gam = rand_outcomes(4, 8)
    for e, e2 in [((1, 1, 1), (0, 0, 1)), ((1, 0, 1), (1, 0, 1)), ((0, 1, 0), (1, 1, 0))]:
        cov = d4.cov(lambda a: d4.ht(e, gam, y, a), lambda a: d4.ht(e2, gam, y, a))
        assert cov == d4.avar(e, e2, gam, y)


def test_Var_lin_and_thm_S1(d4):
    """Lean `Var_lin_htW`: Var(sum_e w_e Y_hat(e)) = sum_{e,e'} w_e w_e' avar(e,e');
    Lean `var_sum_htW_le_vbar`: Var <= (sum_e |w_e| sqrt avar(e,e))^2."""
    y = rand_outcomes(4, 9)
    gam = rand_outcomes(4, 10)
    rng = random.Random(11)
    for _ in range(3):
        w = {e: F(rng.randint(-3, 3)) for e in CELLS}
        lin = lambda a, w=w: sum(w[e] * d4.ht(e, gam, y, a) for e in CELLS)  # noqa: E731
        v = d4.var(lin)
        assert v == sum(w[e] * w[e2] * d4.avar(e, e2, gam, y) for e in CELLS for e2 in CELLS)
        vbar = sum(abs(float(w[e])) * math.sqrt(float(d4.avar(e, e, gam, y))) for e in CELLS) ** 2
        assert float(v) <= vbar + 1e-12


def test_E_seSq_unbiased_when_joint_positive(d4):
    """Lean `E_seSq`: E se^2 = Var on a cell with every pi_ij > 0."""
    e = (1, 1, 1)
    y = rand_outcomes(4, 12)
    assert d4.E(lambda a: d4.se2(e, ONE, y, a)) == d4.var(lambda a: d4.ht(e, ONE, y, a))


def test_E_seSq_bias(d4):
    """Lean `E_seSq_bias` (used for Remark 5.1): E se^2 - Var = n^-2 sum_{i != j, pi_ij = 0} y_i y_j."""
    y = rand_outcomes(4, 13)
    for e in CELLS:
        bias = sum(
            y(i, e) * y(j, e)
            for i in range(4)
            for j in range(4)
            if i != j and d4.pi2(i, j, e, e) == 0
        ) / F(16)
        lhs = d4.E(lambda a: d4.se2(e, ONE, y, a)) - d4.var(lambda a: d4.ht(e, ONE, y, a))
        assert lhs == bias
    # with Y = 1 the bias is positive for a cell with a != s (cluster-mates never share it)
    e = (1, 0, 1)
    assert d4.E(lambda a: d4.se2(e, ONE, ONE, a)) > d4.var(lambda a: d4.ht(e, ONE, ONE, a))


def y_s1(i, e):
    """Lean `WitnessReplicated.yN`: 2 if 3 divides i + 4a + 2s + h, and 1 otherwise."""
    return F(2 if (i + 4 * e[0] + 2 * e[1] + e[2]) % 3 == 0 else 1)


def test_bias_without_joint_positivity(d4):
    """Theorem S1 does not assume pi_ij > 0. At the cell (0,1,0), n (E se^2 - Var) = 3 on the four
    villages, so also on K disjoint copies (n = 4K, bias 12K / (4K)^2)."""
    e = (0, 1, 0)
    bias = d4.E(lambda a: d4.se2(e, ONE, y_s1, a)) - d4.var(lambda a: d4.ht(e, ONE, y_s1, a))
    assert 4 * bias == 3


def test_aronow_samii_conservative(d4):
    """Lean `Var_htW_le_E_seSqAS` (Remark 5.1): adding the Young correction for the pairs with
    pi_ij = 0 gives a mean of at least the variance, in every cell."""
    y = rand_outcomes(4, 15)
    for e in CELLS:
        corr = sum(
            y(i, e) ** 2 / 2 + y(j, e) ** 2 / 2
            for i in range(4)
            for j in range(4)
            if i != j and d4.pi2(i, j, e, e) == 0
        ) / F(16)
        assert d4.E(lambda a: d4.se2(e, ONE, y, a)) + corr >= d4.var(lambda a: d4.ht(e, ONE, y, a))


def rank(rows) -> int:
    m = [list(r) for r in rows]
    r = 0
    for c in range(len(m[0])):
        p = next((i for i in range(r, len(m)) if m[i][c]), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        for i in range(r + 1, len(m)):
            q = m[i][c] / m[r][c]
            m[i] = [x - q * z for x, z in zip(m[i], m[r])]
        r += 1
    return r


def test_thm_S1_printed_vbar(d4):
    """Lean `WitnessReplicated.printed_vbar_lt`: at (1,1,1) the variance on K copies of the four
    villages is 487/(80K), and the printed V-bar is its square, smaller from K = 7 on."""
    e = (1, 1, 1)
    assert d4.pi(0, e) == F(5, 36)
    assert d4.lam(e, e, 0, 0) == F(31, 5)
    assert all(d4.lam(e, e, i, j) == 3 for i in range(4) for j in range(4) if i != j)
    assert [y_s1(i, e) for i in range(4)] == [1, 1, 2, 1]
    v1 = d4.var(lambda a: d4.ht(e, ONE, y_s1, a))
    assert v1 == d4.avar(e, e, ONE, y_s1) == F(487, 80)
    # K independent copies average to variance v1 / K
    assert all(((v1 / k) ** 2 < v1 / k) == (k >= 7) for k in range(1, 20))


def test_thm_S1_example_nondegenerate(d4):
    """The example meets Theorem S1's non-degeneracy condition for both estimators: the 8 x 8
    covariance matrices have full rank. Constant outcomes do not (rank 5)."""
    mean = {e: sum(y_s1(i, e) for i in range(4)) / 4 for e in CELLS}
    centred = lambda i, e: y_s1(i, e) - mean[e]  # noqa: E731
    for y, r in ((y_s1, 8), (centred, 8), (ONE, 5)):
        assert rank([[F(d4.avar(e, f, ONE, y)) for f in CELLS] for e in CELLS]) == r


def vhat_cs(D: Design, w, gam, y, a) -> float:
    """Lean `vhatCS`: (sum_e |w_e| se(e))^2."""
    return (
        sum(abs(float(w(e))) * math.sqrt(max(0.0, float(D.se2(e, gam, y, a)))) for e in CELLS)
        ** 2
    )


def test_cs_estimator_not_conservative_egger(d4):
    """E[(se_1 + se_0)^2] < Var for the contrast (1,1,1) vs (0,0,1), Y = 1."""
    w = lambda e: 1 if e == (1, 1, 1) else (-1 if e == (0, 0, 1) else 0)  # noqa: E731
    v = d4.var(lambda a: sum(w(e) * d4.ht(e, ONE, ONE, a) for e in CELLS))
    assert v == F(38, 5)
    ev = sum(float(p) * vhat_cs(d4, w, ONE, ONE, a) for p, a in d4.states)
    assert 6.0 < ev < 6.2 < float(v)


def test_indep_H_AS(d4):
    """Lean `indep_H_AS`: pi(a,s,h) = P(A=a,S=s) P(H=h)."""
    for i in range(4):
        for a, s, h in CELLS:
            pas = d4.pr(lambda z: d4.d(i, z)[:2] == (a, s))
            ph = d4.pr(lambda z: d4.d(i, z)[2] == h)
            assert d4.pi(i, (a, s, h)) == pas * ph


# ---------------------------------------------------------------------------- six villages

# Sublocations {0,1}, {2,3}, {4,5}; 0 close to 2, 1 close to 4, 3 close to 5 (Lean `Range`).
CL6 = [0, 0, 1, 1, 2, 2]
CLOSE6 = {0: {2}, 2: {0}, 1: {4}, 4: {1}, 3: {5}, 5: {3}}


def dist6(src: int) -> dict[int, int]:
    """Graph distances from `src` in the village network of the six villages."""

    def adj(i, j):
        return i != j and (CL6[i] == CL6[j] or j in CLOSE6.get(i, ()) or i in CLOSE6.get(j, ()))

    dist = {src: 0}
    queue = deque([src])
    while queue:
        u = queue.popleft()
        for v in range(6):
            if adj(u, v) and v not in dist:
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist


@pytest.fixture(scope="module")
def d6() -> Design:
    return Design(egger_states(CL6), threshold_expo(CL6, CLOSE6), 6)


def test_distance_three():
    """Lean `dist_0_5`: 0 and 5 are at distance exactly 3 in the village network."""
    assert dist6(0)[5] == 3


def test_overlap6(d6):
    """Lean `overlap6`: Assumption 2 holds on the six villages, with minimum 1/9."""
    vals = {d6.pi(i, e) for i in range(6) for e in CELLS}
    assert min(vals) == F(1, 9) and max(vals) <= F(8, 9)


def test_cov_H0_H5(d6):
    """Lean `cov_H0_H5`: Cov(1{H_0=1}, 1{H_5=1}) = 5/18 - 1/4 = 1/36."""
    h0 = lambda a: d6.d(0, a)[2]  # noqa: E731
    h5 = lambda a: d6.d(5, a)[2]  # noqa: E731
    assert d6.E(lambda a: h0(a) * h5(a)) == F(5, 18)
    assert d6.E(h0) == F(1, 2) and d6.E(h5) == F(1, 2)
    assert d6.cov(h0, h5) == F(1, 36)


def test_distance_two(d6):
    """Lean `H0_eq_S3`: 0 and 3 are two steps apart and H_0 = S_3 = A_2. Given any saturation
    vector the covariance is 2/9, while H_0 and H_5 (three steps) are then uncorrelated."""
    assert dist6(0)[3] == 2
    for _, a in d6.states:
        assert d6.d(0, a)[2] == d6.d(3, a)[1] == a[2]
    for lv in product([0, 1], repeat=3):
        states = []
        for a in product([0, 1], repeat=6):
            p = F(1)
            for i in range(6):
                p *= Q[lv[CL6[i]]] if a[i] else 1 - Q[lv[CL6[i]]]
            states.append((p, a))
        c = Design(states, d6.d, 6)
        assert c.cov(lambda a: c.d(0, a)[2], lambda a: c.d(3, a)[1]) == F(2, 9)
        assert c.cov(lambda a: c.d(0, a)[2], lambda a: c.d(5, a)[2]) == 0


def test_lemma_A1_norm(d4, d6):
    """Lean `abs_qform_lam_le`, `opNorm_lam_le` (Lemma A.1): with the paper's Delta (= 3 here, i
    counted) and m = 1, ||Lambda|| <= Delta^2 (1/c - 1) <= Delta^2 (1/c + 1/c^2)."""
    for D in (d4, d6):
        c = min(D.pi(i, e) for i in range(D.n) for e in CELLS)
        assert c == F(1, 9)
        worst = 0.0
        for e, e2 in product(CELLS, repeat=2):
            lam = [[float(D.lam(e, e2, i, j)) for j in range(D.n)] for i in range(D.n)]
            worst = max(worst, float(np.linalg.norm(np.array(lam), 2)))
        assert worst <= 9 * float(1 / c - 1) <= 9 * float(1 / c + 1 / c**2)


# ---------------------------------------------------------------------------- Remark 5.1


def egger_block_weight(t: int, size: int) -> F:
    """Probability of one given assignment with t treated villages in a sublocation of `size`."""
    return F(2**t + 2 ** (size - t), 2 * 3**size)


def test_remark_5_1_block():
    """A 12-village block with every pi_ij(e;e) > 0: two sublocations of 6, village k of the first
    close to villages k, k+1, k+2 (mod 6) of the second and conversely. One four-village block
    (which has zero pairs) plus K copies of this one refutes Remark 5.1's first sentence."""
    cl = [0] * 6 + [1] * 6
    close: dict[int, set[int]] = {i: set() for i in range(12)}
    for k in range(6):
        for r in range(3):
            close[k].add(6 + (k + r) % 6)
            close[6 + (k + r) % 6].add(k)
    d = threshold_expo(cl, close)
    pi = {(i, e): F(0) for i in range(12) for e in CELLS}
    joint = set()
    total = F(0)
    for a in product([0, 1], repeat=12):
        p = egger_block_weight(sum(a[:6]), 6) * egger_block_weight(sum(a[6:]), 6)
        assert p > 0
        total += p
        x = [d(i, a) for i in range(12)]
        for i in range(12):
            pi[i, x[i]] += p
            joint.update((i, j, x[i]) for j in range(12) if j != i and x[j] == x[i])
    assert total == 1
    assert min(pi.values()) == F(49, 486)
    assert len(joint) == 12 * 11 * 8


def test_size_three_mates():
    """In a sublocation of three, two mates never share a cell with (a, s) = (0, 1)."""
    cl = [0, 0, 0, 1]
    D = Design(egger_states(cl), threshold_expo(cl, {0: {3}, 1: {3}, 2: {3}, 3: {0}}), 4)
    assert {e for e in CELLS if D.pi2(0, 1, e, e) == 0} == {(0, 1, 0), (0, 1, 1)}


# ---------------------------------------------------------------------------- Assumption 3


def test_asymmetric_closeness():
    """Assumption 3's display does not bound in-degree. With pairs of villages where everyone
    outside sublocation 0 is close to village 0 only, |{k_j = k_i} u G_i| = 3 and pi >= 1/9, but
    H_i = A_0 for all of them, so with probability 1/2 the cell (0,0,1) is empty outside
    sublocation 0 and the Horvitz-Thompson mean of Y = 1 is far from 1."""
    for m in (3, 4):
        cl = [c for c in range(m) for _ in range(2)]
        close = {i: {0} for i in range(2, 2 * m)} | {0: {2}, 1: {2}}
        assert max(2 + len(close[i]) for i in range(2 * m)) == 3
        states = []
        for a in product([0, 1], repeat=2 * m):
            p = F(1)
            for k in range(m):
                p *= egger_block_weight(a[2 * k] + a[2 * k + 1], 2)
            states.append((p, a))
        D = Design(states, threshold_expo(cl, close), 2 * m)
        assert min(D.pi(i, e) for i in range(2 * m) for e in CELLS) == F(1, 9)
        for _, a in states:
            assert all(D.d(i, a)[2] == a[0] for i in range(2, 2 * m))
        assert D.pr(lambda a: a[0] == 0) == F(1, 2)
        # when A_0 = 0 only sublocation 0 can contribute, so the mean is at most 2 / (n c)
        for _, a in states:
            if a[0] == 0:
                assert D.ht((0, 0, 1), ONE, ONE, a) <= F(2 * 9, 2 * m)


# ---------------------------------------------------------------------------- one-unit coin

# Lean `coinD`, `coinExpo`: one unit, fair coin; heads -> (1,1,1), tails -> (0,0,1).
COIN = Design(
    [(F(1, 2), (1,)), (F(1, 2), (0,))],
    lambda i, a: (1, 1, 1) if a[0] else (0, 0, 1),
    1,
)


def test_coin_cs_estimator():
    """Lean `coin_E_vhat_lt_var`: with w = wCoin and Y = 1, E vhatCS = 2 < 4 = Var."""
    w = lambda e: 1 if e == (1, 1, 1) else (-1 if e == (0, 0, 1) else 0)  # noqa: E731
    var = COIN.var(lambda a: sum(w(e) * COIN.ht(e, ONE, ONE, a) for e in CELLS))
    ev = sum(float(p) * vhat_cs(COIN, w, ONE, ONE, a) for p, a in COIN.states)
    assert var == 4
    assert ev == pytest.approx(2.0)


# ---------------------------------------------------------------------------- Lemma A.3


def test_lemma_A3_count():
    """Lemma A.3: nonzero tuples (i,j,r,s) on a cycle with self-loops (D = 3) exceed n D^3."""
    n = 12

    def k(i, j):
        return (i - j) % n in (0, 1, n - 1)

    count = sum(
        1
        for i, j, r, s in product(range(n), repeat=4)
        if k(i, j) and k(r, s) and (k(i, r) or k(i, s) or k(j, r) or k(j, s))
    )
    assert count == 39 * n
    assert count > 27 * n


# ---------------------------------------------------------------------------- depCount


def depcount_foot(cl, close, i):
    """Lean `depCount` over the footprint clusters (Lean `foot`)."""
    n = len(cl)

    def rset(j):
        foot = {j} | {v for v in range(n) if cl[v] == cl[j]} | set(close.get(j, set()))
        return {cl[v] for v in foot}

    return sum(1 for j in range(n) if i == j or rset(i) & rset(j))


def test_depcount_bounds():
    """Lean `depCount_foot_le` and `depCount_foot_le_sym` (cluster size at most Delta + 1 and
    |G_i| <= Delta), and `depCount_ball_le`: at most D^{2m+1} = D^3 with the paper's
    D = max |{k_j = k_i} u G_i|, which counts i. On the replicated four-village network (Lean
    `WitnessSat.depCountR`) depCount <= 8."""
    rng = random.Random(14)
    for _ in range(20):
        n = 12
        cl = [rng.randrange(4) for _ in range(n)]
        close: dict[int, set[int]] = {i: set() for i in range(n)}
        for _ in range(8):
            i, j = rng.randrange(n), rng.randrange(n)
            if i != j:
                close[i].add(j)
                close[j].add(i)
        paper = max(
            len({v for v in range(n) if cl[v] == cl[i]} | close[i]) for i in range(n)
        )
        csize = max(cl.count(k) for k in set(cl))
        gmax = max(len(close[i]) for i in range(n))
        for i in range(n):
            dc = depcount_foot(cl, close, i)
            assert dc <= (1 + gmax) * (csize + csize * gmax)
            assert dc <= (max(csize - 1, gmax) + 1) ** 3
            assert dc <= paper**3
    cl = [r * 2 + (i // 2) for r in range(3) for i in range(4)]
    near = [2, 3, 0, 1]
    close = {r * 4 + i: {r * 4 + near[i]} for r in range(3) for i in range(4)}
    assert max(depcount_foot(cl, close, i) for i in range(12)) <= 8
