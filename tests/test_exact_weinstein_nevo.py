# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/WeinsteinNevo/`.

Weinstein & Nevo, "Causal inference with misspecified network interference structure"
(arXiv:2302.11322). Every check enumerates the design and computes in exact rational
arithmetic (`fractions.Fraction`); no floats appear in assertions.

A design is an explicit probability table `p` over a small assignment space, and a network is
the exposure map it induces, `e[i][w]` (unit `i`'s exposure under assignment `w`). Division by
zero is `0`, as in Lean (`div0`). The tests carried over from the older mirror in the
cluster-randomization worktree come first; the tests that follow cover the later Lean results:
Theorem 2 counterexample (strict), Propositions A.1 and A.2, the exposure-mapping-robust
estimator, expected exposure effects, the counterexamples to Theorems 3, 4 and 5, and the
non-vacuity witnesses. The last tests check the findings of the December 2026 review: joint
positivity for the threshold mapping, the diverging Hajek bound, and the second counterexample to
Theorem 5 (`p_ij -> 0`), whose coverage is the one floating-point computation in the file.
"""

# The probability helpers take a lambda that is evaluated before the loop advances, so closing
# over loop variables is safe here.
# ruff: noqa: B023

import itertools
import math
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------------------------
# designs, exposures and estimators


def div0(a, b):
    return a / b if b != 0 else F(0)


def rand_design(rng, n_omega, zero_frac=0.0):
    """Random probability table over ``range(n_omega)``; some entries zero if ``zero_frac > 0``."""
    while True:
        w = [
            0 if rng.random() < zero_frac else rng.randint(1, 6) for _ in range(n_omega)
        ]
        if sum(w) > 0:
            break
    s = sum(w)
    return [F(x, s) for x in w]


def rand_network(rng, n, n_omega, L):
    return [[rng.randrange(L) for _ in range(n_omega)] for _ in range(n)]


def E(p, g):
    return sum(pw * g(w) for w, pw in enumerate(p))


def Var(p, g):
    m = E(p, g)
    return E(p, lambda w: (g(w) - m) ** 2)


def Cov(p, g, h):
    mg, mh = E(p, g), E(p, h)
    return E(p, lambda w: (g(w) - mg) * (h(w) - mh))


def prop(p, e, i, c):
    return E(p, lambda w: F(int(e[i][w] == c)))


def joint(p, e, e2, i, c, c2):
    """``p_i^{(A, A')}(c, c')``: exposure ``c`` under ``e`` and ``c'`` under ``e2``."""
    return E(p, lambda w: F(int(e[i][w] == c and e2[i][w] == c2)))


def cond(p, est, esp, i, c2, c):
    """``p_i(c'; A* | c; A^sp)`` (``condProp``)."""
    return div0(joint(p, est, esp, i, c2, c), prop(p, esp, i, c))


def ht_mean(p, esp, yr, c, w):
    """``mu_hat_{A^sp}(c)`` from observed outcomes ``yr[i][w]`` (``htMeanObs``)."""
    n = len(esp)
    return (
        sum(
            div0(F(int(esp[i][w] == c)) * yr[i][w], prop(p, esp, i, c))
            for i in range(n)
        )
        / n
    )


def observed(Y, est, n_omega):
    """Consistency (Assumption 1): ``Y_i = Ytilde_i(f(Z, A*_i))``."""
    return [[Y[i][est[i][w]] for w in range(n_omega)] for i in range(len(Y))]


def mu(Y, c):
    return F(sum(Y[i][c] for i in range(len(Y))), len(Y))


def nmr_ind(es, i, c, w):
    return F(int(all(e[i][w] == c for e in es)))


def nmr_prop(p, es, i, c):
    return E(p, lambda w: nmr_ind(es, i, c, w))


def nmr_pair(p, es, i, j, c, c2):
    return E(p, lambda w: nmr_ind(es, i, c, w) * nmr_ind(es, j, c2, w))


def nmr_total(p, es, yr, c, w):
    n = len(es[0])
    return sum(
        div0(nmr_ind(es, i, c, w) * yr[i][w], nmr_prop(p, es, i, c)) for i in range(n)
    )


def nmr_mean(p, es, yr, c, w):
    return nmr_total(p, es, yr, c, w) / len(es[0])


def nmr_weight(p, es, c, w):
    n = len(es[0])
    return sum(div0(nmr_ind(es, i, c, w), nmr_prop(p, es, i, c)) for i in range(n))


def rand_outcomes(rng, n, L, lo=-5, hi=5):
    return [[F(rng.randint(lo, hi)) for _ in range(L)] for _ in range(n)]


def instance(seed, zero_frac=0.0, n=3, n_omega=6, L=3):
    rng = random.Random(seed)
    p = rand_design(rng, n_omega, zero_frac)
    est = rand_network(rng, n, n_omega, L)
    esp = rand_network(rng, n, n_omega, L)
    Y = rand_outcomes(rng, n, L)
    return rng, p, est, esp, Y


SEEDS = range(40)

# ---------------------------------------------------------------------------------------------
# Section 4: one specified network


@pytest.mark.parametrize("seed", SEEDS)
def test_exact_bias_formula(seed):
    """Web Appendix A: ``E mu_hat_sp(c) = (1/n) sum_i sum_j p_i(c_j; * | c; sp) Ytilde_i(c_j)``,
    for every design, with no positivity (``E_htMeanObs_misspec``)."""
    _, p, est, esp, Y = instance(seed, zero_frac=0.3)
    n, n_omega, L = len(Y), len(p), len(Y[0])
    yr = observed(Y, est, n_omega)
    for c in range(L):
        lhs = E(p, lambda w: ht_mean(p, esp, yr, c, w))
        rhs = (
            sum(
                cond(p, est, esp, i, c2, c) * Y[i][c2]
                for i in range(n)
                for c2 in range(L)
            )
            / n
        )
        assert lhs == rhs


@pytest.mark.parametrize("seed", SEEDS)
def test_exact_effect_bias_formula(seed):
    """Web Appendix A: ``E tau_hat = tau + B`` with the weights ``q_i`` (``E_htEffectObs_misspec``)."""
    _, p, est, esp, Y = instance(seed, zero_frac=0.3)
    n, n_omega, L = len(Y), len(p), len(Y[0])
    yr = observed(Y, est, n_omega)

    def q(i, c2, c):
        return cond(p, est, esp, i, c2, c) - (1 if c2 == c else 0)

    for cl, ck in itertools.permutations(range(L), 2):
        lhs = E(p, lambda w: ht_mean(p, esp, yr, cl, w) - ht_mean(p, esp, yr, ck, w))
        B = (
            sum(
                (q(i, c2, cl) - q(i, c2, ck)) * Y[i][c2]
                for i in range(n)
                for c2 in range(L)
            )
            / n
        )
        assert lhs == mu(Y, cl) - mu(Y, ck) + B


@pytest.mark.parametrize("seed", SEEDS)
@pytest.mark.parametrize("zero_frac", [0.0, 0.4])
def test_theorem1_bound(seed, zero_frac):
    """Theorem 1 (``abs_E_htMeanObs_sub_muTrue_le``), also when the specified network violates positivity."""
    _, p, est, esp, Y = instance(seed, zero_frac=zero_frac)
    n, n_omega, L = len(Y), len(p), len(Y[0])
    yr = observed(Y, est, n_omega)
    kappa = max(abs(v) for row in Y for v in row)
    for c in range(L):
        bias = E(p, lambda w: ht_mean(p, esp, yr, c, w)) - mu(Y, c)
        bound = 2 * kappa / n * sum(1 - cond(p, est, esp, i, c, c) for i in range(n))
        assert abs(bias) <= bound


@pytest.mark.parametrize("seed", SEEDS)
def test_theorem1_effect_bound(seed):
    """The effect version of Theorem 1 (``abs_E_htEffectObs_sub_tauTrue_le``)."""
    _, p, est, esp, Y = instance(seed, zero_frac=0.3)
    n, n_omega, L = len(Y), len(p), len(Y[0])
    yr = observed(Y, est, n_omega)
    kappa = max(abs(v) for row in Y for v in row)
    for cl, ck in itertools.permutations(range(L), 2):
        bias = E(
            p, lambda w: ht_mean(p, esp, yr, cl, w) - ht_mean(p, esp, yr, ck, w)
        ) - (mu(Y, cl) - mu(Y, ck))
        bound = (
            2
            * kappa
            / n
            * sum(
                (1 - cond(p, est, esp, i, cl, cl)) + (1 - cond(p, est, esp, i, ck, ck))
                for i in range(n)
            )
        )
        assert abs(bias) <= bound


def sharp_outcomes(n, L, c, kappa):
    return [[-kappa if c2 == c else kappa for c2 in range(L)] for _ in range(n)]


@pytest.mark.parametrize("seed", SEEDS)
def test_theorem1_sharp(seed):
    """Sharpness (``E_htMeanObs_sharpOutcome_sub_muTrue``): ``Ytilde(c) = -kappa``, ``Ytilde(c') = kappa`` attains the
    bound whenever every unit has positive probability of ``c`` under the specified network."""
    _, p, est, esp, _ = instance(seed)
    n, n_omega, L = len(est), len(p), 3
    kappa = F(7, 3)
    for c in range(L):
        if any(prop(p, esp, i, c) == 0 for i in range(n)):
            continue
        Y = sharp_outcomes(n, L, c, kappa)
        yr = observed(Y, est, n_omega)
        bias = E(p, lambda w: ht_mean(p, esp, yr, c, w)) - mu(Y, c)
        bound = 2 * kappa / n * sum(1 - cond(p, est, esp, i, c, c) for i in range(n))
        assert bias == bound


def test_theorem1_not_sharp_without_positivity():
    """If a unit never has exposure ``c`` under the specified network, its bias term is at most
    ``kappa/n`` while its bound term is ``2 kappa/n``: the bound is not attained."""
    p = [F(1, 2), F(1, 2)]
    esp = [[1, 1]]  # one unit, never exposed to c = 0 under A^sp
    est = [[0, 1]]
    kappa = F(1)
    best = max(
        abs(E(p, lambda w: ht_mean(p, esp, observed(Y, est, 2), 0, w)) - mu(Y, 0))
        for Y in ([[a, b]] for a in (-1, 0, 1) for b in (-1, 0, 1))
    )
    bound = 2 * kappa * (1 - cond(p, est, esp, 0, 0, 0))
    assert best == 1 and bound == 2


@pytest.mark.parametrize("seed", SEEDS)
def test_corollary1(seed):
    """Corollary 1 (``E_htMeanObs_eq_muTrue``): the correct network with positivity is unbiased."""
    _, p, est, _, Y = instance(seed)
    n, n_omega, L = len(Y), len(p), len(Y[0])
    yr = observed(Y, est, n_omega)
    for c in range(L):
        if all(prop(p, est, i, c) > 0 for i in range(n)):
            assert E(p, lambda w: ht_mean(p, est, yr, c, w)) == mu(Y, c)


# ---------------------------------------------------------------------------------------------
# Section 5: the NMR estimator


def nmr_instance(seed, M=3, n=3, n_omega=6, L=2, zero_frac=0.0):
    rng = random.Random(1000 + seed)
    p = rand_design(rng, n_omega, zero_frac)
    es = [rand_network(rng, n, n_omega, L) for _ in range(M)]
    Y = rand_outcomes(rng, n, L)
    m_star = rng.randrange(M)
    return p, es, Y, m_star


@pytest.mark.parametrize("seed", SEEDS)
def test_nmr_expectation(seed):
    """``E_nmrMean``: with one correct network in the collection and no positivity assumption,
    ``E mu_hat_A(c) = (1/n) sum over units with p_i^(A)(c) > 0 of Ytilde_i(c)``."""
    p, es, Y, m_star = nmr_instance(seed)
    n, n_omega, L = len(Y), len(p), len(Y[0])
    yr = observed(Y, es[m_star], n_omega)
    for c in range(L):
        lhs = E(p, lambda w: nmr_mean(p, es, yr, c, w))
        rhs = F(sum(Y[i][c] for i in range(n) if nmr_prop(p, es, i, c) != 0), n)
        assert lhs == rhs


@pytest.mark.parametrize("seed", SEEDS)
def test_theorem2(seed):
    """Theorem 2 (``E_nmrMean_eq_muTrue``, ``E_nmrEffect_eq_tauTrue``) under joint positivity."""
    p, es, Y, m_star = nmr_instance(seed, n_omega=8)
    n, n_omega, L = len(Y), len(p), len(Y[0])
    yr = observed(Y, es[m_star], n_omega)
    ok = [c for c in range(L) if all(nmr_prop(p, es, i, c) > 0 for i in range(n))]
    for c in ok:
        assert E(p, lambda w: nmr_mean(p, es, yr, c, w)) == mu(Y, c)
    for cl, ck in itertools.permutations(ok, 2):
        tau_hat = E(
            p, lambda w: nmr_mean(p, es, yr, cl, w) - nmr_mean(p, es, yr, ck, w)
        )
        assert tau_hat == mu(Y, cl) - mu(Y, ck)


@pytest.mark.parametrize("seed", SEEDS)
def test_joint_positivity_iff_common_assignment(seed):
    """``nmrProp_pos_iff``: ``p_i^(A)(c) > 0`` iff some assignment of positive probability gives
    exposure ``c`` under every network; with full support, iff some assignment does."""
    p, es, _, _ = nmr_instance(seed, zero_frac=0.3)
    n, n_omega = len(es[0]), len(p)
    for i, c in itertools.product(range(n), range(2)):
        agree = [w for w in range(n_omega) if all(e[i][w] == c for e in es)]
        assert (nmr_prop(p, es, i, c) > 0) == any(p[w] > 0 for w in agree)
    pfull = [F(1, n_omega)] * n_omega
    for i, c in itertools.product(range(n), range(2)):
        agree = [w for w in range(n_omega) if all(e[i][w] == c for e in es)]
        assert (nmr_prop(pfull, es, i, c) > 0) == bool(agree)


@pytest.mark.parametrize("seed", SEEDS)
def test_unbiased_for_all_outcomes_iff_joint_positivity(seed):
    """``nmr_unbiased_iff``: unbiased for every outcome table iff joint positivity holds."""
    p, es, _, m_star = nmr_instance(seed, zero_frac=0.3)
    n, n_omega, L = len(es[0]), len(p), 2
    for c in range(L):
        pos = all(nmr_prop(p, es, i, c) > 0 for i in range(n))
        # the unit-indicator outcomes witness the failure
        unbiased_all = True
        for i0 in range(n):
            Y = [[F(int(i == i0 and c2 == c)) for c2 in range(L)] for i in range(n)]
            yr = observed(Y, es[m_star], n_omega)
            if E(p, lambda w: nmr_mean(p, es, yr, c, w)) != mu(Y, c):
                unbiased_all = False
        assert unbiased_all == pos


# the counterexample to Theorem 2 as stated: units i, j, k = 0, 1, 2; assignment w = (Z_i, Z_j)
# uniform on {0,1}^2 and Z_k = 1 - Z_j; exposure "at least one neighbour treated"
CEX_OMEGA = list(itertools.product([0, 1], repeat=2))
CEX_P = [F(1, 4)] * 4
A1 = [[1], [0, 2], [1]]  # edges i-j, j-k
A2 = [[2], [2], [0, 1]]  # edges i-k, j-k


def cex_exposure(nbrs):
    def z(w):
        zi, zj = CEX_OMEGA[w]
        return [zi, zj, 1 - zj]

    return [[int(any(z(w)[j] for j in nbrs[i])) for w in range(4)] for i in range(3)]


def test_theorem2_counterexample():
    """``nmr_joint_pos_counterexample``: every network satisfies positivity, A1 is correct, but
    ``p_i^(A)(c) = 0`` for unit i and both exposures, and ``E mu_hat_A(c) = 2/3 != 1 = mu(c)``
    for ``Ytilde = 1``."""
    e1, e2 = cex_exposure(A1), cex_exposure(A2)
    es = [e1, e2]
    for e in es:
        for i, c in itertools.product(range(3), range(2)):
            assert prop(CEX_P, e, i, c) > 0
    assert [nmr_prop(CEX_P, es, 0, c) for c in range(2)] == [0, 0]
    assert all(nmr_prop(CEX_P, es, i, c) > 0 for i in (1, 2) for c in range(2))
    Y = [[F(1), F(1)] for _ in range(3)]
    yr = observed(Y, e1, 4)
    for c in range(2):
        assert E(CEX_P, lambda w: nmr_mean(CEX_P, es, yr, c, w)) == F(2, 3)
        assert mu(Y, c) == 1


# ---------------------------------------------------------------------------------------------
# Web Appendix C: variance and the conservative variance estimator


def paper_var(p, es, Y, c):
    """``n^2 Var(mu_hat_A(c))`` from (var_NMR_HT)."""
    n = len(Y)
    pi = [nmr_prop(p, es, i, c) for i in range(n)]
    s = sum(pi[i] * (1 - pi[i]) * (Y[i][c] / pi[i]) ** 2 for i in range(n))
    for i, j in itertools.permutations(range(n), 2):
        pij = nmr_pair(p, es, i, j, c, c)
        if pij > 0:
            s += (pij - pi[i] * pi[j]) * Y[i][c] * Y[j][c] / (pi[i] * pi[j])
        else:
            s -= Y[i][c] * Y[j][c]
    return s


def paper_cov(p, es, Y, ck, cl):
    """``n^2 Cov(mu_hat_A(c_k), mu_hat_A(c_l))`` from (cov_NMR_ht), ``c_k != c_l``."""
    n = len(Y)
    pk = [nmr_prop(p, es, i, ck) for i in range(n)]
    pl = [nmr_prop(p, es, i, cl) for i in range(n)]
    s = F(0)
    for i, j in itertools.product(range(n), repeat=2):
        pij = nmr_pair(p, es, i, j, ck, cl)
        if i != j and pij > 0:
            s += (pij - pk[i] * pl[j]) * Y[i][ck] * Y[j][cl] / (pk[i] * pl[j])
        elif pij == 0:
            s -= Y[i][ck] * Y[j][cl]
    return s


def var_hat(p, es, yr, c, w):
    """``n^2`` times the Web Appendix C variance estimator, with the Young correction."""
    n = len(yr)
    pi = [nmr_prop(p, es, i, c) for i in range(n)]
    ind = [nmr_ind(es, i, c, w) for i in range(n)]
    s = sum(ind[i] * (1 - pi[i]) * div0(yr[i][w], pi[i]) ** 2 for i in range(n))
    for i, j in itertools.permutations(range(n), 2):
        pij = nmr_pair(p, es, i, j, c, c)
        if pij > 0:
            s += (
                ind[i]
                * ind[j]
                * (pij - pi[i] * pi[j])
                / pij
                * yr[i][w]
                * yr[j][w]
                / (pi[i] * pi[j])
            )
        else:
            s += div0(ind[i] * yr[i][w] ** 2, 2 * pi[i]) + div0(
                ind[j] * yr[j][w] ** 2, 2 * pi[j]
            )
    return s


def cov_hat(p, es, yr, ck, cl, w):
    n = len(yr)
    pk = [nmr_prop(p, es, i, ck) for i in range(n)]
    pl = [nmr_prop(p, es, i, cl) for i in range(n)]
    ik = [nmr_ind(es, i, ck, w) for i in range(n)]
    il = [nmr_ind(es, i, cl, w) for i in range(n)]
    s = F(0)
    for i, j in itertools.product(range(n), repeat=2):
        pij = nmr_pair(p, es, i, j, ck, cl)
        if i != j and pij > 0:
            s += (
                ik[i]
                * il[j]
                * (pij - pk[i] * pl[j])
                / pij
                * yr[i][w]
                * yr[j][w]
                / (pk[i] * pl[j])
            )
        elif pij == 0:
            s -= div0(ik[i] * yr[i][w] ** 2, 2 * pk[i]) + div0(
                il[j] * yr[j][w] ** 2, 2 * pl[j]
            )
    return s


@pytest.mark.parametrize("seed", SEEDS)
def test_nmr_variance_and_conservative_estimator(seed):
    """Web Appendix C: the variance and covariance formulas (``Var_nmrTotal``, ``Cov_nmrTotal``)
    and Proposition C.1 (``var_nmrEffect_le_E_varEst``: ``E Var_hat >= Var``) under joint positivity."""
    p, es, Y, m_star = nmr_instance(seed, n_omega=8, M=2)
    n, n_omega = len(Y), len(p)
    yr = observed(Y, es[m_star], n_omega)
    ck, cl = 0, 1
    if not all(nmr_prop(p, es, i, c) > 0 for i in range(n) for c in (ck, cl)):
        pytest.skip("joint positivity fails for this draw")
    for c in (ck, cl):
        assert n**2 * Var(p, lambda w, c=c: nmr_mean(p, es, yr, c, w)) == paper_var(
            p, es, Y, c
        )
    cov = Cov(
        p, lambda w: nmr_mean(p, es, yr, ck, w), lambda w: nmr_mean(p, es, yr, cl, w)
    )
    assert n**2 * cov == paper_cov(p, es, Y, ck, cl)
    var_tau = Var(p, lambda w: nmr_mean(p, es, yr, ck, w) - nmr_mean(p, es, yr, cl, w))
    est = E(
        p,
        lambda w: (
            (
                var_hat(p, es, yr, ck, w)
                + var_hat(p, es, yr, cl, w)
                - 2 * cov_hat(p, es, yr, ck, cl, w)
            )
            / n**2
        ),
    )
    assert est >= var_tau


# ---------------------------------------------------------------------------------------------
# Web Appendix B: the Hajek bound


def test_hajek_bound_counterexample():
    """(hajek_bounds) is false (``wn_hajek_bound_counterexample``): one correct network, two units,
    exactly one treated, ``P(unit 0) = 1/4``; exposure = own treatment; ``Ytilde_i(1) = p_i``.
    Then ``V1 = 1`` always, so ``Var V1 = 0``, but ``E mu_hat_H - mu = 1/8`` and
    ``|mu_hat_H - mu| = 1/4`` at every assignment."""
    p = [F(1, 4), F(3, 4)]  # w = index of the treated unit
    e = [[int(w == i) for w in range(2)] for i in range(2)]
    es = [e]
    Y = [[F(0), F(1, 4)], [F(0), F(3, 4)]]
    yr = observed(Y, e, 2)
    V1 = [nmr_total(p, es, yr, 1, w) for w in range(2)]
    V2 = [nmr_weight(p, es, 1, w) for w in range(2)]
    hajek = [V1[w] / V2[w] for w in range(2)]
    assert V1 == [1, 1] and V2 == [4, F(4, 3)]
    assert Var(p, lambda w: V1[w]) == 0
    assert E(p, lambda w: hajek[w]) - mu(Y, 1) == F(1, 8)
    assert all(abs(h - mu(Y, 1)) == F(1, 4) for h in hajek)


@pytest.mark.parametrize("seed", SEEDS)
def test_hartley_ross_bound(seed):
    """The corrected bound (``nmr_hajek_bias_le``):
    ``|E mu_hat_H - mu| <= sqrt(Var(V2/n) Var(mu_hat_H))``, checked squared."""
    p, es, Y, m_star = nmr_instance(seed, n_omega=8, M=2)
    n, n_omega = len(Y), len(p)
    yr = observed(Y, es[m_star], n_omega)
    for c in range(2):
        if not all(nmr_prop(p, es, i, c) > 0 for i in range(n)):
            continue

        def h(w, c=c):
            return div0(nmr_total(p, es, yr, c, w), nmr_weight(p, es, c, w))

        bias = E(p, h) - mu(Y, c)
        assert bias**2 <= Var(p, lambda w, c=c: nmr_weight(p, es, c, w) / n) * Var(p, h)


# =============================================================================================
# Later Lean results
# =============================================================================================


def bit_assignments(n):
    return list(itertools.product([0, 1], repeat=n))


def subsets(items):
    items = list(items)
    return [
        frozenset(c)
        for k in range(len(items) + 1)
        for c in itertools.combinations(items, k)
    ]


def abs_cov_sum(p, e, c, c2):
    """``sum_{i != j} |p_ij(c, c') - p_i(c) p_j(c')|`` for one network ``e``."""
    n = len(e)
    return sum(
        abs(pair_prob(p, e, i, j, c, c2) - prop(p, e, i, c) * prop(p, e, j, c2))
        for i, j in itertools.permutations(range(n), 2)
    )


def pair_prob(p, e, i, j, c, c2):
    """``p_ij(c, c') = P(e_i = c, e_j = c')`` for one network."""
    return E(p, lambda w: F(int(e[i][w] == c and e[j][w] == c2)))


def tau_hat_at(p, e, yr, w):
    """``tau_hat(true, false)`` at assignment ``w`` for one network ``e``."""
    return nmr_mean(p, [e], yr, 1, w) - nmr_mean(p, [e], yr, 0, w)


def signed_cov_sum(p, e, c, c2, include_diag):
    n = len(e)
    return sum(
        pair_prob(p, e, i, j, c, c2) - prop(p, e, i, c) * prop(p, e, j, c2)
        for i in range(n)
        for j in range(n)
        if include_diag or i != j
    )


# ---------------------------------------------------------------------------------------------
# Theorem 2 counterexample, strict version


def test_wn_theorem2_counterexample_strict():
    """``nmr_joint_pos_counterexample``: ``Ytilde_u(c) = c`` observed through A1. A1 is correct
    (trivially), A2 is not; both networks satisfy per-network positivity; unit 0 has joint
    probability 0 for both exposures and ``I_0(c) = 0`` everywhere; ``E mu_hat(true) = 2/3``
    while ``mu(true) = 1`` and ``E mu_hat(false) = 0 = mu(false)``, so ``E tau_hat = 2/3 != 1``."""
    e1, e2 = cex_exposure(A1), cex_exposure(A2)
    es = [e1, e2]
    Y = [[F(0), F(1)] for _ in range(3)]
    yr = observed(Y, e1, 4)
    for e in es:
        for i, c in itertools.product(range(3), range(2)):
            assert prop(CEX_P, e, i, c) > 0
    assert all(Y[u][e1[u][w]] == yr[u][w] for u in range(3) for w in range(4))
    assert any(Y[u][e2[u][w]] != yr[u][w] for u in range(3) for w in range(4))
    for c in range(2):
        assert nmr_prop(CEX_P, es, 0, c) == 0
        assert all(nmr_ind(es, 0, c, w) == 0 for w in range(4))
    true, false = 1, 0
    assert E(CEX_P, lambda w: nmr_mean(CEX_P, es, yr, true, w)) == F(2, 3)
    assert E(CEX_P, lambda w: nmr_mean(CEX_P, es, yr, false, w)) == 0
    assert mu(Y, true) == 1 and mu(Y, false) == 0
    e_tau = E(
        CEX_P,
        lambda w: nmr_mean(CEX_P, es, yr, true, w) - nmr_mean(CEX_P, es, yr, false, w),
    )
    assert e_tau == F(2, 3)
    assert e_tau != mu(Y, true) - mu(Y, false) == 1


# ---------------------------------------------------------------------------------------------
# Proposition A.1: uniqueness of the correct network


def test_wn_propA1():
    """``eq_of_properlySpecified_of_injective``: three units, binary treatment, all 8 assignments uniform, exposure
    ``(own treatment, some neighbour treated)`` (4 levels) over all 64 directed networks without
    self-loops. Assumption 3 holds (distinct networks give distinct exposure maps), so with
    ``Ytilde_i`` injective in ``c`` (Assumption 4) the correct network is unique. If Assumption 4
    fails, several distinct networks are correct."""
    n = 3
    omegas = bit_assignments(n)
    rows = [subsets(j for j in range(n) if j != i) for i in range(n)]
    networks = list(itertools.product(*rows))
    assert len(networks) == 64

    def expo(i, nbrs, z):
        return 2 * z[i] + int(any(z[j] for j in nbrs))

    maps = {
        net: [[expo(i, net[i], z) for z in omegas] for i in range(n)]
        for net in networks
    }
    # Assumption 3 for this mapping: distinct networks give different exposures somewhere
    assert len({tuple(map(tuple, m)) for m in maps.values()}) == len(networks)

    def correct_set(Y, star):
        yr = observed(Y, maps[star], len(omegas))
        return [
            net
            for net in networks
            if all(
                Y[i][maps[net][i][w]] == yr[i][w]
                for i in range(n)
                for w in range(len(omegas))
            )
        ]

    rng = random.Random(7)
    for _ in range(4):
        Y = [[F(v) for v in rng.sample(range(-9, 10), 4)] for _ in range(n)]
        for star in networks:
            ok = correct_set(Y, star)
            assert ok == [star]
            # pairwise form: two correct networks that differ in exposure cannot both be correct
            for a, b in itertools.combinations(ok, 2):
                assert maps[a] == maps[b] or a == b

    # Assumption 4 fails: outcome depends on own treatment only (levels 0,1 and 2,3 coincide)
    Y_own = [[F(0), F(0), F(1), F(1)] for _ in range(n)]
    Y_const = [[F(0)] * 4 for _ in range(n)]
    for Y in (Y_own, Y_const):
        for star in (networks[0], networks[17], networks[63]):
            ok = correct_set(Y, star)
            assert len(ok) == len(networks) == 64
            assert len({tuple(map(tuple, maps[a])) for a in ok}) > 1


# ---------------------------------------------------------------------------------------------
# Proposition A.2: heterogeneous-threshold mapping satisfies Assumption 3


def thr_ind(nbrs, treated, nu):
    """``1{g > nu}`` with ``g`` the treated share of ``nbrs`` (``g = 0`` if there are none)."""
    g = F(len(nbrs & treated), len(nbrs)) if nbrs else F(0)
    return g > nu


NU_GRID = [F(0), F(1, 4), F(1, 3), F(1, 2), F(2, 3), F(3, 4)]


def test_wn_propA2():
    """``distinguishable_nbrTraits``: exposure ``f(z, A_i) = (z_i, 1{g > nu_i})`` (eq. (10)). Four units, all
    directed neighbour sets without self-loops: two distinct 'positive' rows (some ``z`` gives
    ``g > nu_i``) always have some ``z`` with ``z_i = 1`` where the exposures differ. Also the
    counting lemma on finite sets."""
    n = 4
    for i in range(n):
        others = [j for j in range(n) if j != i]
        rows = subsets(others)
        for nu in NU_GRID:

            def positive(S, nu=nu):
                return any(
                    thr_ind(S, frozenset(j for j in range(n) if z[j]), nu)
                    for z in bit_assignments(n)
                )

            for S in rows:
                assert positive(S) == (len(S) >= 1 and nu < 1)
            pos = [S for S in rows if positive(S)]
            for S, S2 in itertools.combinations(pos, 2):
                found = False
                for z in bit_assignments(n):
                    if z[i] != 1:
                        continue
                    T = frozenset(j for j in range(n) if z[j])
                    if thr_ind(S, T, nu) != thr_ind(S2, T, nu):
                        # exposure = (z_i, indicator): differs as a pair
                        assert (z[i], thr_ind(S, T, nu)) != (z[i], thr_ind(S2, T, nu))
                        found = True
                        break
                assert found, (i, nu, sorted(S), sorted(S2))

    # core counting lemma on a ground set of size up to 5, with a finer grid of thresholds
    grid = sorted({F(k, m) for m in range(1, 8) for k in range(m)})
    for g in range(1, 6):
        nonempty = [S for S in subsets(range(g)) if S]
        for S, S2 in itertools.combinations(nonempty, 2):
            for nu in grid:
                assert any(
                    thr_ind(S, T, nu) != thr_ind(S2, T, nu) for T in subsets(S | S2)
                ), (g, nu, sorted(S), sorted(S2))


# ---------------------------------------------------------------------------------------------
# Web Appendix E.2: exposure-mapping-robust estimator


def test_wn_theorem2M():
    """``E_emrMean_eq_muTrue``: one network, several exposure mappings ``f^1..f^M``. The EMR estimator
    (joint indicator over mappings) is unbiased for ``mu(c)`` when one mapping is correct and
    joint positivity holds; in general ``E mu_hat(c)`` averages over units with positive joint
    probability."""
    n = 3
    omegas = bit_assignments(n)
    p = [F(1, len(omegas))] * len(omegas)
    n_pos = 0
    n_tot = 0
    for seed in range(60):
        rng = random.Random(5000 + seed)
        nbrs = [
            rng.sample([j for j in range(n) if j != i], rng.randint(0, n - 1))
            for i in range(n)
        ]
        M = rng.randint(2, 3)
        tables = [
            {(zi, k): rng.randrange(2) for zi in (0, 1) for k in range(n)}
            for _ in range(M)
        ]
        es = [
            [
                [tab[(z[i], sum(z[j] for j in nbrs[i]))] for z in omegas]
                for i in range(n)
            ]
            for tab in tables
        ]
        m_star = rng.randrange(M)
        Y = rand_outcomes(rng, n, 2)
        yr = observed(Y, es[m_star], len(omegas))
        ok = []
        for c in range(2):
            lhs = E(p, lambda w, c=c: nmr_mean(p, es, yr, c, w))
            assert lhs == F(
                sum(Y[i][c] for i in range(n) if nmr_prop(p, es, i, c) != 0), n
            )
            n_tot += 1
            if all(nmr_prop(p, es, i, c) > 0 for i in range(n)):
                assert lhs == mu(Y, c)
                n_pos += 1
                ok.append(c)
        if len(ok) == 2:
            tau_hat = E(
                p, lambda w: nmr_mean(p, es, yr, 1, w) - nmr_mean(p, es, yr, 0, w)
            )
            assert tau_hat == mu(Y, 1) - mu(Y, 0)
    assert n_pos >= 15, (n_pos, n_tot)


# ---------------------------------------------------------------------------------------------
# Web Appendix E.1: expected exposure effects


def test_E_nmrMean_eee():
    """``E_nmrMean_eee``: for ARBITRARY observed outcomes (no correct network),
    ``E[I_i(c) Y_i / p_i^(A)(c)] = E[Y_i | I_i(c) = 1]`` when ``p_i > 0`` (and 0 otherwise), so
    ``E mu_hat(c)`` is the mean of conditional means over units with positive probability, and
    under joint positivity ``E tau_hat = mean_i(Ybar_i(c_l) - Ybar_i(c_k))``."""
    n_pos = 0
    for seed in range(60):
        rng = random.Random(9000 + seed)
        n, n_omega = 3, 8
        p = rand_design(rng, n_omega, zero_frac=0.25)
        es = [rand_network(rng, n, n_omega, 2) for _ in range(2)]
        yr = [
            [F(rng.randint(-6, 6), rng.randint(1, 3)) for _ in range(n_omega)]
            for _ in range(n)
        ]

        def cond_mean(i, c):
            ws = [w for w in range(n_omega) if nmr_ind(es, i, c, w) == 1]
            tot = sum(p[w] for w in ws)
            return sum(p[w] * yr[i][w] for w in ws) / tot if tot > 0 else None

        for c in range(2):
            for i in range(n):
                pi = nmr_prop(p, es, i, c)
                lhs = E(p, lambda w: div0(nmr_ind(es, i, c, w) * yr[i][w], pi))
                cm = cond_mean(i, c)
                if pi > 0:
                    assert (
                        lhs
                        == cm
                        == E(p, lambda w: nmr_ind(es, i, c, w) * yr[i][w]) / pi
                    )
                else:
                    assert lhs == 0 and cm is None
            e_mu = E(p, lambda w: nmr_mean(p, es, yr, c, w))
            assert (
                e_mu
                == sum(cond_mean(i, c) for i in range(n) if cond_mean(i, c) is not None)
                / n
            )
        if all(nmr_prop(p, es, i, c) > 0 for i in range(n) for c in range(2)):
            n_pos += 1
            e_tau = E(
                p, lambda w: nmr_mean(p, es, yr, 1, w) - nmr_mean(p, es, yr, 0, w)
            )
            assert e_tau == sum(cond_mean(i, 1) - cond_mean(i, 0) for i in range(n)) / n
    assert n_pos >= 10, n_pos


# ---------------------------------------------------------------------------------------------
# Theorem 3 (consistency) is false as stated


def test_consistency_counterexample_signed():
    """Theorem 3 as stated is false (``consistency_counterexample_signed``): ``N = 2m`` units in
    two groups, ``omega`` in {0, 1} uniform, group-1 exposure ``omega``, group-2 exposure
    ``1 - omega``; ``Ytilde(true) = +1`` (group 1), ``-1`` (group 2), ``Ytilde(false) = 0``.
    The signed covariance sums are ``-m/2`` (``c = c'``) and ``+m/2`` (``c != c'``), so
    ``o(N^2)``, yet ``tau_hat = +-1`` while ``tau = 0``: ``P(|tau_hat - tau| >= 1) = 1``.
    ``sum_{i != j} |cov| = m^2 - m/2 = Theta(N^2)``."""
    p = [F(1, 2), F(1, 2)]
    for m in range(1, 7):
        N = 2 * m
        e = [[w if i < m else 1 - w for w in range(2)] for i in range(N)]
        Y = [[F(0), F(1 if i < m else -1)] for i in range(N)]
        yr = observed(Y, e, 2)
        for i, c in itertools.product(range(N), range(2)):
            assert prop(p, e, i, c) == F(1, 2)
        for c, c2 in itertools.product(range(2), repeat=2):
            assert signed_cov_sum(p, e, c, c2, include_diag=False) == (
                F(-m, 2) if c == c2 else F(m, 2)
            )
            assert signed_cov_sum(p, e, c, c2, include_diag=True) == 0
            assert abs_cov_sum(p, e, c, c2) == m * m - F(m, 2)
            assert abs_cov_sum(p, e, c, c2) >= F(N * N, 8)
        assert F(sum(Y[i][1] - Y[i][0] for i in range(N)), N) == 0
        for w in range(2):
            assert tau_hat_at(p, e, yr, w) == (1 if w == 1 else -1)
        assert sum(p[w] for w in range(2) if abs(tau_hat_at(p, e, yr, w)) >= 1) == 1


def test_consistency_counterexample_positivity():
    """``consistency_counterexample_positivity``: ``N = 2m`` units, ``Omega`` = the units
    (exactly one treated, uniform), exposure = own treatment, ``Ytilde(true) = +1`` for group 1
    and ``-1`` for group 2, ``Ytilde(false) = 0``. Then ``p_i(true) = 1/N``, every
    ``sum_{i != j} |p_ij - p_i p_j|`` equals ``(N-1)/N <= 1``, yet ``tau = 0`` and
    ``tau_hat = +-1`` at every assignment."""
    for m in range(1, 7):
        N = 2 * m
        p = [F(1, N)] * N
        e = [[int(w == i) for w in range(N)] for i in range(N)]
        Y = [[F(0), F(1 if i < m else -1)] for i in range(N)]
        yr = observed(Y, e, N)
        for i in range(N):
            assert prop(p, e, i, 1) == F(1, N)
        for c, c2 in itertools.product(range(2), repeat=2):
            s = abs_cov_sum(p, e, c, c2)
            assert s == F(N - 1, N) and s <= 1
        assert sum(Y[i][1] - Y[i][0] for i in range(N)) == 0
        for w in range(N):
            tau_hat = tau_hat_at(p, e, yr, w)
            assert abs(tau_hat) == 1


def test_var_nmrTotal_le():
    """``var_nmrTotal_le`` (repaired consistency, finite bound): with a correct network and joint
    positivity, ``Var(sum_i I_i Y_i / p_i) <= n kappa^2 / delta
    + (kappa / delta)^2 sum_i sum_{j != i} |p_ij - p_i p_j|``, ``kappa = max |Ytilde|``,
    ``delta = min_i p_i^(A)(c)``."""
    n_checked = 0
    for seed in range(80):
        p, es, Y, m_star = nmr_instance(seed, n=4, n_omega=12, M=2)
        n, n_omega = len(Y), len(p)
        yr = observed(Y, es[m_star], n_omega)
        kappa = max(abs(v) for row in Y for v in row)
        for c in range(2):
            pis = [nmr_prop(p, es, i, c) for i in range(n)]
            if min(pis) == 0:
                continue
            delta = min(pis)
            var = Var(p, lambda w, c=c: nmr_total(p, es, yr, c, w))
            cross = sum(
                abs(nmr_pair(p, es, i, j, c, c) - pis[i] * pis[j])
                for i, j in itertools.permutations(range(n), 2)
            )
            assert var <= n * kappa**2 / delta + (kappa / delta) ** 2 * cross
            n_checked += 1
    assert n_checked >= 10, n_checked


# ---------------------------------------------------------------------------------------------
# Theorems 4 and 5 (CLT) are false as stated


def pair_tables(p, es, cs):
    """Precompute ``p_i^(A)(c)`` and ``p_ij^(A)(c, c')`` for the given exposure levels."""
    n = len(es[0])
    pi = {c: [nmr_prop(p, es, i, c) for i in range(n)] for c in cs}
    pij = {
        (c, c2): {
            (i, j): nmr_pair(p, es, i, j, c, c2) for i in range(n) for j in range(n)
        }
        for c in cs
        for c2 in cs
    }
    return pi, pij


def young_var_mu_n2(tabs, es, yr, c, w):
    """``n^2 Var_hat mu_hat(c)`` (Web Appendix C, Young inequality)."""
    pi, pij = tabs
    n = len(yr)
    ind = [nmr_ind(es, i, c, w) for i in range(n)]
    s = sum(ind[i] * (1 - pi[c][i]) * div0(yr[i][w], pi[c][i]) ** 2 for i in range(n))
    for i, j in itertools.permutations(range(n), 2):
        q = pij[(c, c)][(i, j)]
        if q > 0:
            s += (
                ind[i]
                * ind[j]
                * (q - pi[c][i] * pi[c][j])
                / q
                * div0(yr[i][w] * yr[j][w], pi[c][i] * pi[c][j])
            )
        else:
            s += div0(ind[i] * yr[i][w] ** 2, 2 * pi[c][i]) + div0(
                ind[j] * yr[j][w] ** 2, 2 * pi[c][j]
            )
    return s


def young_cov_n2(tabs, es, yr, ck, cl, w):
    """``n^2 Cov_hat(mu_hat(c_k), mu_hat(c_l))`` with the Young correction."""
    pi, pij = tabs
    n = len(yr)
    ik = [nmr_ind(es, i, ck, w) for i in range(n)]
    il = [nmr_ind(es, i, cl, w) for i in range(n)]
    s = F(0)
    for i, j in itertools.product(range(n), repeat=2):
        q = pij[(ck, cl)][(i, j)]
        if i != j and q > 0:
            s += (
                ik[i]
                * il[j]
                * (q - pi[ck][i] * pi[cl][j])
                / q
                * div0(yr[i][w] * yr[j][w], pi[ck][i] * pi[cl][j])
            )
        elif q == 0:
            s -= div0(ik[i] * yr[i][w] ** 2, 2 * pi[ck][i]) + div0(
                il[j] * yr[j][w] ** 2, 2 * pi[cl][j]
            )
    return s


def young_var_tau(tabs, es, yr, cl, ck, w):
    n = len(yr)
    return (
        young_var_mu_n2(tabs, es, yr, cl, w)
        + young_var_mu_n2(tabs, es, yr, ck, w)
        - 2 * young_cov_n2(tabs, es, yr, ck, cl, w)
    ) / n**2


def test_clt_counterexample_degenerate():
    """Theorems 4 and 5 as stated are false (``clt_counterexample_degenerate``): ``n`` independent
    fair-coin units, exposure = own treatment, ``Ytilde_0(true) = 1``, every other ``Ytilde`` 0.
    ``tau = 1/n``, ``Var(tau_hat) = 1/n^2``, ``T = (tau_hat - tau)/sd = +-1`` with probability 1/2
    each (so ``P(T <= 1/2) = 1/2``, not ``Phi(1/2)``), distinct units' indicators are
    uncorrelated. The Young variance estimator is ``4 Z_0 / n^2``, conservative in
    expectation (Prop. C.1), and the Wald interval has coverage exactly 1/2 for ``z >= 1/2``
    and 0 for ``z < 1/2``."""
    true, false = 1, 0
    for n in range(1, 9):
        omegas = bit_assignments(n)
        W = len(omegas)
        p = [F(1, W)] * W
        e = [[z[i] for z in omegas] for i in range(n)]
        es = [e]
        Y = [
            [F(1) if (i == 0 and c == true) else F(0) for c in range(2)]
            for i in range(n)
        ]
        yr = observed(Y, e, W)
        tau = mu(Y, true) - mu(Y, false)
        assert tau == F(1, n)
        tau_hat = [
            nmr_mean(p, es, yr, true, w) - nmr_mean(p, es, yr, false, w)
            for w in range(W)
        ]
        assert all(tau_hat[w] == F(2 * omegas[w][0], n) for w in range(W))
        var_tau = Var(p, lambda w: tau_hat[w])
        assert var_tau == F(1, n * n)
        sd = F(1, n)
        assert sd * sd == var_tau
        T = [(tau_hat[w] - tau) / sd for w in range(W)]
        assert all(t in (1, -1) for t in T)
        assert sum(p[w] for w in range(W) if T[w] == 1) == F(1, 2)
        assert sum(p[w] for w in range(W) if T[w] <= 0) == F(1, 2)
        assert sum(p[w] for w in range(W) if T[w] <= F(1, 2)) == F(1, 2)
        # indicators of distinct units are uncorrelated
        for i, j in itertools.permutations(range(n), 2):
            for c, c2 in itertools.product(range(2), repeat=2):
                assert nmr_pair(p, es, i, j, c, c2) == nmr_prop(p, es, i, c) * nmr_prop(
                    p, es, j, c2
                )

        tabs = pair_tables(p, es, (true, false))
        vh = [young_var_tau(tabs, es, yr, true, false, w) for w in range(W)]
        for w in range(W):
            z0 = omegas[w][0]
            assert vh[w] == F(4 * z0, n * n)
            if z0 == 0:
                assert all(yr[i][w] == 0 for i in range(n)) and tau_hat[w] == 0
        if n <= 3:  # cross-check against the older, unoptimized implementation
            for w in range(W):
                old = (
                    var_hat(p, es, yr, true, w)
                    + var_hat(p, es, yr, false, w)
                    - 2 * cov_hat(p, es, yr, false, true, w)
                ) / n**2
                assert old == vh[w]
        e_vh = E(p, lambda w: vh[w])
        assert e_vh == F(2, n * n) and e_vh >= var_tau
        for z in (F(1, 2), F(1), F(196, 100), F(3)):
            cover = sum(
                p[w] for w in range(W) if (tau - tau_hat[w]) ** 2 <= z * z * vh[w]
            )
            assert cover == F(1, 2)
        for z in (F(0), F(1, 4), F(49, 100)):
            cover = sum(
                p[w] for w in range(W) if (tau - tau_hat[w]) ** 2 <= z * z * vh[w]
            )
            assert cover == 0


def test_clt_counterexample_pairwise():
    """The paper's pairwise dependency graph is not a dependency graph
    (``clt_counterexample_pairwise``): ``k`` fair bits, one unit per nonempty ``S`` subset of
    ``[k]`` with ``Z_S`` the parity of the bits in ``S``, exposure = own treatment,
    ``Ytilde_S(true) = 1``, ``Ytilde_S(false) = 0``. Units are pairwise independent
    (``p_ST(c, c') = 1/4``) so the paper's graph has no edges, ``Var(N tau_hat) = N``, but
    ``N (tau_hat - tau) = -(2^k 1{b = 0} - 1)`` and ``P(T <= 0) = 2^-k``, not 1/2."""
    true, false = 1, 0
    for k in range(2, 6):
        bits = bit_assignments(k)
        W = len(bits)
        p = [F(1, W)] * W
        sets = [S for S in subsets(range(k)) if S]
        N = len(sets)
        assert N == 2**k - 1
        e = [[sum(b[j] for j in S) % 2 for b in bits] for S in sets]
        Y = [[F(0), F(1)] for _ in range(N)]
        yr = observed(Y, e, W)
        for u in range(N):
            for c in range(2):
                assert prop(p, e, u, c) == F(1, 2)
        for u, v in itertools.permutations(range(N), 2):
            for c, c2 in itertools.product(range(2), repeat=2):
                assert pair_prob(p, e, u, v, c, c2) == F(1, 4)
        # ... but not mutually independent: Z_S + Z_T + Z_{S xor T} is even
        for u, v in itertools.combinations(range(N), 2):
            x = sets.index(sets[u] ^ sets[v])
            assert (
                sum(p[w] for w in range(W) if e[u][w] == e[v][w] == e[x][w] == 1) == 0
            )
        tau = mu(Y, true) - mu(Y, false)
        assert tau == 1
        tau_hat = [tau_hat_at(p, e, yr, w) for w in range(W)]
        assert Var(p, lambda w: N * tau_hat[w]) == N
        assert E(p, lambda w: tau_hat[w]) == tau
        for w, b in enumerate(bits):
            zero = 1 if not any(b) else 0
            assert N * (tau_hat[w] - tau) == -(2**k * zero - 1)
        sd2 = Var(p, lambda w: tau_hat[w])
        assert sd2 == F(1, N)
        # T <= 0  iff  tau_hat - tau <= 0 (sd > 0), so no square root is needed
        assert sum(p[w] for w in range(W) if tau_hat[w] - tau <= 0) == F(1, 2**k)


def test_witness():
    """Non-vacuity witnesses (``Witness.lean``). Independent fair coins, exposure = own treatment,
    constant effect ``Ytilde(1) = 1``, ``Ytilde(0) = 0``.

    * ``witness_nmr_unbiased``: adding the misspecified network "every unit's trait is unit 0"
      keeps joint positivity, and ``E tau_hat = tau = 1``.
    * ``witness_tendstoInProb_nmrEffect/4/5``: with the correct network alone, ``p = 1/2``, distinct units'
      indicators are uncorrelated, and ``n Var(tau_hat) = 1``.
    """
    true, false = 1, 0
    for n in range(1, 8):
        omegas = bit_assignments(n)
        W = len(omegas)
        p = [F(1, W)] * W
        own = [[z[i] for z in omegas] for i in range(n)]
        to_zero = [[z[0] for z in omegas] for _ in range(n)]
        Y = [[F(c) for c in range(2)] for _ in range(n)]
        yr = observed(Y, own, W)
        tau = mu(Y, true) - mu(Y, false)
        assert tau == 1

        es = [own]
        for i in range(n):
            for c in range(2):
                assert nmr_prop(p, es, i, c) == F(1, 2)
        for i, j in itertools.permutations(range(n), 2):
            for c, c2 in itertools.product(range(2), repeat=2):
                assert nmr_pair(p, es, i, j, c, c2) == F(1, 4)
        tau_hat = [
            nmr_mean(p, es, yr, true, w) - nmr_mean(p, es, yr, false, w)
            for w in range(W)
        ]
        assert E(p, lambda w: tau_hat[w]) == tau
        assert n * Var(p, lambda w: tau_hat[w]) == 1

        if n >= 2:
            es2 = [own, to_zero]
            # the second network does not specify the outcomes
            assert observed(Y, to_zero, W) != yr
            for i in range(n):
                for c in range(2):
                    assert nmr_prop(p, es2, i, c) == (F(1, 2) if i == 0 else F(1, 4))
            tau_hat2 = [
                nmr_mean(p, es2, yr, true, w) - nmr_mean(p, es2, yr, false, w)
                for w in range(W)
            ]
            assert E(p, lambda w: tau_hat2[w]) == tau


def test_conforming_matching():
    """Paper-conforming versions (``Conforming.lean``): units in matched pairs, adjacency
    ``A_ij = 1{j = sigma(i)}`` (symmetric, zero diagonal), exposure "some neighbour treated".

    * Theorem 4/5 example: ``2m`` independent fair-coin treatments, ``Ytilde_0(1) = 1``, all other
      outcomes 0. The standardized estimator is +-1 with probability 1/2 each and ``Var_hat``
      vanishes whenever unit 0's partner is untreated.
    * Theorem 3 signed example: a fair coin treats one of two groups; partners are in the other
      group. ``|tau_hat - tau| = 1`` at every assignment.
    """
    true, false = 1, 0

    def expose(A, z):
        return [
            int(any(A[i][j] and z[j] for j in range(len(z)))) for i in range(len(z))
        ]

    for m in range(1, 4):
        N = 2 * m
        sigma = [i + 1 if i % 2 == 0 else i - 1 for i in range(N)]
        A = [[int(j == sigma[i]) for j in range(N)] for i in range(N)]
        assert all(A[i][j] == A[j][i] for i in range(N) for j in range(N))
        assert all(A[i][i] == 0 for i in range(N))
        zs = bit_assignments(N)
        W = len(zs)
        p = [F(1, W)] * W
        ex = [expose(A, z) for z in zs]
        e = [[ex[w][i] for w in range(W)] for i in range(N)]
        es = [e]
        Y = [
            [F(1) if (i == 0 and c == true) else F(0) for c in range(2)]
            for i in range(N)
        ]
        yr = observed(Y, e, W)
        tau = mu(Y, true) - mu(Y, false)
        tau_hat = [
            nmr_mean(p, es, yr, true, w) - nmr_mean(p, es, yr, false, w)
            for w in range(W)
        ]
        var_tau = Var(p, lambda w: tau_hat[w])
        assert var_tau == F(1, N * N)
        T = [(tau_hat[w] - tau) * N for w in range(W)]
        assert all(t in (1, -1) for t in T)
        assert sum(p[w] for w in range(W) if T[w] == 1) == F(1, 2)
        tabs = pair_tables(p, es, (true, false))
        for w in range(W):
            if zs[w][sigma[0]] == 0:
                assert all(yr[i][w] == 0 for i in range(N))
                assert young_var_tau(tabs, es, yr, true, false, w) == 0
                assert tau_hat[w] == 0

        # signed Theorem 3 example: units (g, k) -> index g * m + k, partner in the other group
        grp = [i // m for i in range(N)]
        sigma2 = [(i + m) % N for i in range(N)]
        A2 = [[int(j == sigma2[i]) for j in range(N)] for i in range(N)]
        assert all(A2[i][j] == A2[j][i] for i in range(N) for j in range(N))
        assert all(A2[i][i] == 0 for i in range(N))
        zs2 = [[int(grp[j] == 1 - coin) for j in range(N)] for coin in (0, 1)]
        p2 = [F(1, 2)] * 2
        ex2 = [expose(A2, z) for z in zs2]
        e2 = [[ex2[w][i] for w in range(2)] for i in range(N)]
        Y2 = [[F(0), F(1) if grp[i] == 1 else F(-1)] for i in range(N)]
        yr2 = observed(Y2, e2, 2)
        tau2 = mu(Y2, true) - mu(Y2, false)
        for w in range(2):
            th = nmr_mean(p2, [e2], yr2, true, w) - nmr_mean(p2, [e2], yr2, false, w)
            assert abs(th - tau2) == 1


# ---------------------------------------------------------------------------------------------
# Findings of the December 2026 review


def threshold_exposure(nbrs, nu, z):
    """Exposure under the mapping of eq. (7), coded ``2 * z_i + 1{share of treated nbrs > nu_i}``."""
    out = []
    for i, nb in enumerate(nbrs):
        share = F(sum(z[j] for j in nb), len(nb)) if nb else F(0)
        out.append(2 * z[i] + int(share > nu[i]))
    return out


def nbr_sets(n, edges):
    return [[j for j in range(n) if frozenset((i, j)) in edges] for i in range(n)]


def test_threshold_full_support_joint_positivity():
    """``nmrProp_thresholdExpo_pos``: under the mapping (7) and a design with full support, any two
    networks that each satisfy positivity satisfy it jointly. Every pair of undirected networks on
    four units, for three threshold vectors."""
    n = 4
    zs = bit_assignments(n)
    pairs = [frozenset(x) for x in itertools.combinations(range(n), 2)]
    nets = [nbr_sets(n, set(es)) for es in subsets(pairs)]
    for nu in ([F(0)] * n, [F(1, 2)] * n, [F(0), F(1, 3), F(1, 2), F(2, 3)]):
        expo = []
        for nbrs in nets:
            table = [threshold_exposure(nbrs, nu, z) for z in zs]
            if all({row[i] for row in table} == set(range(4)) for i in range(n)):
                expo.append(table)
        assert len(expo) > 1
        for t1, t2 in itertools.combinations(expo, 2):
            for i in range(n):
                both = {a[i] for a, b in zip(t1, t2, strict=True) if a[i] == b[i]}
                assert both == set(range(4))


def test_theorem2_counterexample_threshold_mapping():
    """Theorem 2 fails for the paper's own mapping (7), ``nu = 0``, under a design without full
    support: units i, j, k, l with ``Z_k = 1 - Z_j`` and ``Z_i, Z_j, Z_l`` fair coins, networks
    ``{i-j, k-l}`` and ``{i-k, j-l}``. Units i and l never have the same exposure under both."""
    zs = [(a, b, 1 - b, d) for a, b, d in bit_assignments(3)]
    W = len(zs)
    p = [F(1, W)] * W
    es = []
    for edges in ({(0, 1), (2, 3)}, {(0, 2), (1, 3)}):
        nbrs = nbr_sets(4, {frozenset(x) for x in edges})
        table = [threshold_exposure(nbrs, [F(0)] * 4, z) for z in zs]
        es.append([[row[i] for row in table] for i in range(4)])
    for e, i, c in itertools.product(es, range(4), range(4)):
        assert prop(p, e, i, c) == F(1, 4)
    for c in range(4):
        assert [nmr_prop(p, es, i, c) for i in range(4)] == [0, F(1, 8), F(1, 8), 0]
    Y = [[F(c % 2) for c in range(4)] for _ in range(4)]
    yr = observed(Y, es[0], W)
    tau_hat = [nmr_mean(p, es, yr, 3, w) - nmr_mean(p, es, yr, 2, w) for w in range(W)]
    assert E(p, lambda w: tau_hat[w]) == F(1, 2)
    assert mu(Y, 3) - mu(Y, 2) == 1


def test_hajek_bound_diverges():
    """``V_1`` and ``V_2`` are unnormalized sums: for ``n`` independent units with ``p = 1/2`` and
    ``Ytilde(1) = 1``, ``Var V_1 = Var V_2 = n``, so the printed bias bound equals ``n``."""
    for n in range(1, 8):
        zs = bit_assignments(n)
        p = [F(1, len(zs))] * len(zs)
        e = [[z[i] for z in zs] for i in range(n)]
        Y = [[F(0), F(1)] for _ in range(n)]
        yr = observed(Y, e, len(zs))
        assert Var(p, lambda w: nmr_total(p, [e], yr, 1, w)) == n
        assert Var(p, lambda w: nmr_weight(p, [e], 1, w)) == n


def test_conservative_estimator_equal_exposures():
    """``htEffectVarEstA_self_nonneg``: for ``c_l = c_k`` the variance estimator is nonnegative at
    every assignment, so Proposition C.1 also holds there (the variance is 0)."""
    checked = 0
    for seed in SEEDS:
        p, es, Y, m_star = nmr_instance(seed, n_omega=8, M=2)
        yr = observed(Y, es[m_star], len(p))
        for c in range(2):
            if any(nmr_prop(p, es, i, c) == 0 for i in range(len(Y))):
                continue
            checked += 1
            for w in range(len(p)):
                v, k = var_hat(p, es, yr, c, w), cov_hat(p, es, yr, c, c, w)
                assert 2 * v - 2 * k >= 0
    assert checked > 5


PAIR_Y = [[F(1), F(1)], [F(-1, 2), F(-1, 2)]]


def pair_population(m, eps):
    """``m`` independent matched pairs, exposure = partner treated. Within a pair the exposures are
    ``(1,1)`` and ``(0,0)`` with probability ``eps``, ``(1,0)`` and ``(0,1)`` with ``1/2 - eps``."""
    law = {(1, 1): eps, (0, 0): eps, (1, 0): F(1, 2) - eps, (0, 1): F(1, 2) - eps}
    omegas = list(itertools.product(law, repeat=m))
    p = [math.prod(law[c] for c in w) for w in omegas]
    e = [[w[g][u] for w in omegas] for g in range(m) for u in range(2)]
    return omegas, p, e


def pair_values(eps):
    """Per pair and exposure cell: probability, contribution to ``n tau_hat``, and contribution to
    ``n^2 Var_hat``."""
    omegas, p, e = pair_population(1, eps)
    yr = observed(PAIR_Y, e, len(p))
    tabs = pair_tables(p, [e], (1, 0))
    out = {}
    for w, (cell,) in enumerate(omegas):
        s = nmr_total(p, [e], yr, 1, w) - nmr_total(p, [e], yr, 0, w)
        out[cell] = (p[w], s, 4 * young_var_tau(tabs, [e], yr, 1, 0, w))
    return out


def test_theorem5_counterexample_pairs():
    """Theorem 5 fails with ``p_i = 1/2``, bounded outcomes, every ``p_ij > 0``, a dependency graph
    of degree 1 and ``n Var tau_hat -> 9/2``, because ``1/p_ij`` is unbounded. ``Var_hat`` is exactly
    unbiased, but part of its mean sits on cells of probability ``eps``: off them it is ``7/9`` of
    the variance."""
    for eps in (F(1, 8), F(1, 50), F(1, 10**6)):
        vals = pair_values(eps)
        mean = sum(q * s for q, s, _ in vals.values())
        var = sum(q * (s - mean) ** 2 for q, s, _ in vals.values())
        assert mean == 0
        assert var == 9 - 16 * eps
        assert sum(q * v for q, _, v in vals.values()) == var
        for cell in ((1, 0), (0, 1)):
            assert abs(vals[cell][1]) == 3
            assert vals[cell][2] == 7 - 4 * eps / (1 - 2 * eps)
        for cell in ((1, 1), (0, 0)):
            assert vals[cell][2] == 1 + 1 / eps

    # with two pairs, Var_hat is the sum of the pair values: cross-pair terms vanish
    eps = F(1, 50)
    vals = pair_values(eps)
    omegas, p, e = pair_population(2, eps)
    yr = observed(PAIR_Y * 2, e, len(p))
    tabs = pair_tables(p, [e], (1, 0))
    for i, c in itertools.product(range(4), range(2)):
        assert nmr_prop(p, [e], i, c) == F(1, 2)
    for i, j in itertools.permutations(range(4), 2):
        for c, c2 in itertools.product(range(2), repeat=2):
            q = nmr_pair(p, [e], i, j, c, c2)
            assert q > 0
            if i // 2 != j // 2:
                assert q == F(1, 4)
    for w, cells in enumerate(omegas):
        assert 16 * young_var_tau(tabs, [e], yr, 1, 0, w) == sum(
            vals[x][2] for x in cells
        )


def pairs_coverage(m, eps, z=1.959964, kmax=6):
    """Coverage of the nominal 95% interval by summing the multinomial law of the cell counts
    (floating point; at most ``kmax - 1`` pairs in each rare cell)."""
    vals = pair_values(eps)
    (_, s1, v1), (_, s2, v2), (_, s3, v3), (_, s4, v4) = (
        tuple(map(float, vals[x])) for x in ((1, 1), (0, 0), (1, 0), (0, 1))
    )
    pe, cover, total = float(eps), 0.0, 0.0
    for a, b in itertools.product(range(kmax), repeat=2):
        rest = m - a - b
        head = math.comb(m, a) * math.comb(m - a, b) * pe ** (a + b)
        head *= (1 - 2 * pe) ** rest
        for k in range(rest + 1):
            mass = head * float(F(math.comb(rest, k), 2**rest))
            s = a * s1 + b * s2 + k * s3 + (rest - k) * s4
            v = a * v1 + b * v2 + k * v3 + (rest - k) * v4
            total += mass
            if v >= 0 and abs(s) <= z * math.sqrt(v):
                cover += mass
    return cover, total


def test_theorem5_counterexample_pairs_coverage():
    """With ``eps = m^-3`` the coverage falls to ``P(|N| <= 1.96 sqrt(7/9)) = 0.916``."""
    limit = math.erf(1.959964 * math.sqrt(7 / 9) / math.sqrt(2))
    assert abs(limit - 0.916) < 5e-4
    for m, expected in ((50, 0.935), (200, 0.923), (800, 0.917)):
        cover, total = pairs_coverage(m, F(1, m**3))
        assert abs(total - 1) < 1e-9
        assert abs(cover - expected) < 6e-4
