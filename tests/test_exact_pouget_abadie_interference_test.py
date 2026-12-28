"""Exact mirror of Pouget-Abadie, Saveski, Saint-Jacques, Duan, and Xu (arXiv:1704.01190v4).

Every check enumerates a small design exactly with `Fraction` arithmetic and compares it with the
closed forms in `docs/notes/pouget-abadie-interference-test-proof-check.md` and the Lean files in
`ExperimentLib/Papers/PougetAbadieEtAl/`.

Notation: `M` clusters of `k` units (`N = M k`); `m1` clusters go to the completely randomized
arm (`n1 = m1 k` units, `n1t` treated), `m2 = M - m1` clusters to the cluster-randomized arm
(`m2t` treated clusters).
"""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb

import pytest


def mean(xs):
    xs = list(xs)
    return sum(xs, F(0)) / len(xs)


def svar(xs):
    """Sample variance with divisor n - 1, the paper's sigma^2."""
    xs = list(xs)
    m = mean(xs)
    return sum(((x - m) ** 2 for x in xs), F(0)) / (len(xs) - 1)


def avg_var(vals):
    vals = list(vals)
    e = mean(vals)
    return e, mean((v - e) ** 2 for v in vals)


# ---------------------------------------------------------------------------
# The hierarchical design under SUTVA
# ---------------------------------------------------------------------------


def hierarchical(M, k, m1, n1t, m2t, y1, y0, with_sigma=False):
    """All (omega, A, B) of the hierarchical design, equally likely.

    Returns the list of Delta values and, if asked, of sigma-hat^2 values."""
    N = M * k
    n2 = N - m1 * k
    m2 = M - m1
    units = [(j, a) for j in range(M) for a in range(k)]
    tot1 = [sum(y1[(j, a)] for a in range(k)) for j in range(M)]
    tot0 = [sum(y0[(j, a)] for a in range(k)) for j in range(M)]
    deltas, sigmas = [], []
    for om in combinations(range(M), m1):
        cr = [u for u in units if u[0] in om]
        cbr = [j for j in range(M) if j not in om]
        for A in combinations(cr, n1t):
            A = set(A)
            yt = [y1[u] for u in cr if u in A]
            yc = [y0[u] for u in cr if u not in A]
            for B in combinations(cbr, m2t):
                B = set(B)
                Yt = [tot1[j] for j in cbr if j in B]
                Yc = [tot0[j] for j in cbr if j not in B]
                tau_cr = mean(yt) - mean(yc)
                tau_cbr = F(m2, n2) * (mean(Yt) - mean(Yc))
                deltas.append(tau_cr - tau_cbr)
                if with_sigma:
                    sigmas.append(
                        svar(yt) / len(yt)
                        + svar(yc) / len(yc)
                        + F(m2, n2) ** 2 * (svar(Yt) / len(Yt) + svar(Yc) / len(Yc))
                    )
    return deltas, sigmas


def pop_quantities(M, k, y1, y0):
    units = [(j, a) for j in range(M) for a in range(k)]
    t1 = [sum(y1[(j, a)] for a in range(k)) for j in range(M)]
    t0 = [sum(y0[(j, a)] for a in range(k)) for j in range(M)]
    St = svar(y1[u] for u in units)
    Sc = svar(y0[u] for u in units)
    Stc = svar(y1[u] - y0[u] for u in units)
    Spt = svar(t1)
    Spc = svar(t0)
    Sptc = svar(a - b for a, b in zip(t1, t0))
    return St, Sc, Stc, Spt, Spc, Sptc


def exact_var_delta(M, k, m1, n1t, m2t, y1, y0):
    """The exact variance of Delta under SUTVA (Lean: `var_delta_eq`)."""
    N, n1, m2 = M * k, m1 * k, M - m1
    n2, n1c, m2c = N - n1, n1 - n1t, m2 - m2t
    St, Sc, Stc, Spt, Spc, Sptc = pop_quantities(M, k, y1, y0)
    a = F(n1 * (N - 1), (n1 - 1) * N)
    b = F(m2, N * (n1 - 1))
    cr = (a * St - b * Spt) / n1t + (a * Sc - b * Spc) / n1c - (a * Stc - b * Sptc) / n1
    cbr = F(1, k * k) * (Spt / m2t + Spc / m2c - Sptc / m2)
    between = F(M, n1 * n2) * Sptc
    return cr + cbr + between


def random_outcomes(M, k, seed):
    # A small deterministic pseudo-random generator, so the test needs no numpy.
    state = seed
    y1, y0 = {}, {}
    for j in range(M):
        for a in range(k):
            state = (state * 1103515245 + 12345) % (2**31)
            y1[(j, a)] = F(state % 11 - 5)
            state = (state * 1103515245 + 12345) % (2**31)
            y0[(j, a)] = F(state % 7 - 3)
    return y1, y0


@pytest.mark.parametrize(
    "M,k,m1,n1t,m2t,seed",
    [(4, 2, 2, 2, 1, 1), (5, 2, 2, 1, 2, 2), (4, 3, 2, 3, 1, 3), (5, 1, 3, 1, 1, 4), (6, 2, 3, 2, 1, 5)],
)
def test_theorem1_exact_mean_and_variance(M, k, m1, n1t, m2t, seed):
    y1, y0 = random_outcomes(M, k, seed)
    d, _ = hierarchical(M, k, m1, n1t, m2t, y1, y0)
    e, v = avg_var(d)
    assert e == 0  # Theorem 1, first display: true as printed
    assert v == exact_var_delta(M, k, m1, n1t, m2t, y1, y0)


def test_expected_arm_sample_variance_formula():
    """E_W(S_{cr,t}) = n1 (N-1) / ((n1-1) N) S_t - m2 / (N (n1-1)) S^+_t, not the printed
    (n1/(n1-1)) ((M-1)/M) S_t - ...: the printed factor (M-1)/M should be (N-1)/N."""
    M, k, m1 = 2, 2, 1
    y = {(0, 0): F(0), (0, 1): F(0), (1, 0): F(1), (1, 1): F(1)}
    vals = []
    for om in combinations(range(M), m1):
        vals.append(svar(y[(j, a)] for j in om for a in range(k)))
    N, n1, m2 = M * k, m1 * k, M - m1
    St = svar(y.values())
    Spt = svar([sum(y[(j, a)] for a in range(k)) for j in range(M)])
    true = F(n1 * (N - 1), (n1 - 1) * N) * St - F(m2, N * (n1 - 1)) * Spt
    printed = F(n1, n1 - 1) * F(M - 1, M) * St - F(m2, N * (n1 - 1)) * Spt
    assert mean(vals) == true == 0
    assert printed == F(-1, 6)


def test_theorem1_remainder_not_small():
    """Family M = 4, m1 = m2 = 2, n1t = k, m2t = 1, y = 0 on clusters 0, 1 and 1 on 2, 3.
    The remainder Var(Delta) - (sigma_cr^2 + sigma_cbr^2 + M/(n1 n2) S^+_tc) equals
    -4(k-1) / (3 (2k-1) (4k-1)), while the claimed order M^2/(n1 N^2) sigma_cr^2 is
    1/(k^3 (4k-1))."""
    for k in range(1, 4):
        M, m1, n1t, m2t = 4, 2, k, 1
        y = {(j, a): F(1 if j >= 2 else 0) for j in range(M) for a in range(k)}
        d, _ = hierarchical(M, k, m1, n1t, m2t, y, y)
        _, v = avg_var(d)
        N, n1, m2 = M * k, m1 * k, M - m1
        St, Sc, Stc, Spt, Spc, Sptc = pop_quantities(M, k, y, y)
        sig_cr = St / n1t + Sc / (n1 - n1t) - Stc / n1
        sig_cbr = F(1, k * k) * (Spt / m2t + Spc / (m2 - m2t) - Sptc / m2)
        rem = v - (sig_cr + sig_cbr + F(M, n1 * (N - n1)) * Sptc)
        assert rem == F(-4 * (k - 1), 3 * (2 * k - 1) * (4 * k - 1))
        assert F(M * M, n1 * N * N) * sig_cr == F(1, k**3 * (4 * k - 1))


def test_theorem2_counterexample():
    """Theorem 2 claims E(sigma-hat^2) >= Var(Delta) under SUTVA. It fails when the effect is
    constant within clusters but varies across them."""
    M, k, m1, n1t, m2t = 6, 2, 2, 2, 2
    y0 = {(j, a): F(0) for j in range(M) for a in range(k)}
    y1 = {(j, a): F(1 if j >= 3 else 0) for j in range(M) for a in range(k)}
    d, s = hierarchical(M, k, m1, n1t, m2t, y1, y0, with_sigma=True)
    e, v = avg_var(d)
    assert e == 0
    assert v == F(7, 20)
    assert mean(s) == F(1, 4)
    assert mean(s) < v


@pytest.mark.parametrize("seed", [1, 2, 3])
def test_theorem2_exact_gap_and_repair(seed):
    """E(sigma-hat^2) - Var(Delta) = E_W(S_{cr,tc})/n1 - M S^+_tc/(N n1), and the repaired
    estimator sigma-hat^2 + 2M/(N n1) (S-hat^+_{cbr,t} + S-hat^+_{cbr,c}) is conservative."""
    M, k, m1, n1t, m2t = 6, 2, 2, 2, 2
    y1, y0 = random_outcomes(M, k, seed)
    d, s = hierarchical(M, k, m1, n1t, m2t, y1, y0, with_sigma=True)
    _, v = avg_var(d)
    N, n1, m2 = M * k, m1 * k, M - m1
    St, Sc, Stc, Spt, Spc, Sptc = pop_quantities(M, k, y1, y0)
    a = F(n1 * (N - 1), (n1 - 1) * N)
    b = F(m2, N * (n1 - 1))
    E_Scrtc = a * Stc - b * Sptc
    assert mean(s) - v == E_Scrtc / n1 - F(M, N * n1) * Sptc
    # The repair's extra term has expectation 2M/(N n1) (S^+_t + S^+_c) >= M S^+_tc/(N n1).
    assert mean(s) + F(2 * M, N * n1) * (Spt + Spc) >= v


def test_theorem2_constant_effect_equality():
    M, k, m1, n1t, m2t = 6, 2, 2, 2, 2
    y0, _ = random_outcomes(M, k, 7)
    y1 = {u: y0[u] + 3 for u in y0}
    d, s = hierarchical(M, k, m1, n1t, m2t, y1, y0, with_sigma=True)
    _, v = avg_var(d)
    assert mean(s) == v


@pytest.mark.parametrize(
    "M,k,m1,n1t,m2t,seed", [(4, 2, 2, 2, 1, 11), (5, 2, 2, 1, 2, 12), (4, 1, 2, 1, 1, 13)]
)
def test_theorem3_fisher_null(M, k, m1, n1t, m2t, seed):
    y, _ = random_outcomes(M, k, seed)
    d, _ = hierarchical(M, k, m1, n1t, m2t, y, y)
    _, v = avg_var(d)
    N, n1, m2 = M * k, m1 * k, M - m1
    n1c, m2c = n1 - n1t, m2 - m2t
    S, _, _, Sp, _, _ = pop_quantities(M, k, y, y)
    corrected = F(n1, n1t * n1c) * (
        F(n1 * (N - 1), (n1 - 1) * N) * S - F(m2, N * (n1 - 1)) * Sp
    ) + F(1, k * k) * F(m2, m2t * m2c) * Sp
    printed = F(n1, n1 - 1) * F(M, M - 1) * F(n1, n1t * n1c) * S + (
        1 - F(m2, N * (n1 - 1))
    ) * F(m2, m2t * m2c) * Sp
    assert v == corrected
    assert v != printed


# ---------------------------------------------------------------------------
# The linear interference model (Lemma 3 and Theorem 4)
# ---------------------------------------------------------------------------


def neighbourhoods_example(M, k):
    """A fixed graph on M clusters of k units: each unit sees its cluster mates and the units with
    the same position in the next cluster."""
    nb = {}
    for j in range(M):
        for a in range(k):
            s = {(j, b) for b in range(k) if b != a} | {((j + 1) % M, a)}
            nb[(j, a)] = s
    return nb


def rho_C(nb, clus):
    return mean(F(sum(1 for v in s if clus(v) == clus(u)), len(s)) for u, s in nb.items())


def linear_outcome(alpha, beta, gamma, base, nb, Z, u):
    rho = F(sum(1 for v in nb[u] if Z[v]), len(nb[u]))
    return alpha + base[u] + beta * Z[u] + gamma * rho


def test_lemma3_complete_randomization():
    M, k = 3, 2
    nb = neighbourhoods_example(M, k)
    units = list(nb)
    N = len(units)
    alpha, beta, gamma = F(2), F(3), F(5)
    base = {u: F(i % 3) for i, u in enumerate(units)}  # the noise terms, held fixed
    for nt in range(1, N):
        vals = []
        for A in combinations(units, nt):
            Z = {u: (u in A) for u in units}
            y = {u: linear_outcome(alpha, beta, gamma, base, nb, Z, u) for u in units}
            vals.append(mean(y[u] for u in units if Z[u]) - mean(y[u] for u in units if not Z[u]))
        assert mean(vals) == beta - gamma / (N - 1)


def test_lemma3_cluster_randomization_unequal_clusters():
    # Clusters of sizes 1, 2, 3: the lemma does not need equal sizes.
    units = [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)]
    clus = lambda u: u[0]
    nb = {
        (0, 0): {(1, 0)},
        (1, 0): {(1, 1), (0, 0)},
        (1, 1): {(1, 0), (2, 2)},
        (2, 0): {(2, 1)},
        (2, 1): {(2, 0), (2, 2), (0, 0)},
        (2, 2): {(1, 1)},
    }
    M, N = 3, len(units)
    alpha, beta, gamma = F(1), F(2), F(7)
    base = {u: F(i) for i, u in enumerate(units)}
    rc = rho_C(nb, clus)
    for mt in range(1, M):
        vals = []
        for B in combinations(range(M), mt):
            Z = {u: (clus(u) in B) for u in units}
            y = {u: linear_outcome(alpha, beta, gamma, base, nb, Z, u) for u in units}
            tot = [sum(y[u] for u in units if clus(u) == j) for j in range(M)]
            vals.append(
                F(M, N) * (mean(tot[j] for j in B) - mean(tot[j] for j in range(M) if j not in B))
            )
        assert mean(vals) == beta + gamma * (rc * M - 1) / (M - 1)


def test_theorem4_exact_expectation_and_sign():
    M, k, m1, n1t, m2t = 4, 2, 2, 2, 1
    nb = neighbourhoods_example(M, k)
    units = list(nb)
    N, n1 = M * k, m1 * k
    alpha, beta, gamma = F(1), F(2), F(3)
    base = {u: F(0) for u in units}
    rc = rho_C(nb, lambda u: u[0])
    vals = []
    for om in combinations(range(M), m1):
        cr = [u for u in units if u[0] in om]
        cbr = [j for j in range(M) if j not in om]
        for A in combinations(cr, n1t):
            for B in combinations(cbr, m2t):
                Z = {u: (u in A) or (u[0] in B) for u in units}
                y = {u: linear_outcome(alpha, beta, gamma, base, nb, Z, u) for u in units}
                tcr = mean(y[u] for u in cr if Z[u]) - mean(y[u] for u in cr if not Z[u])
                tot = {j: sum(y[(j, a)] for a in range(k)) for j in range(M)}
                tcbr = F(M - m1, N - n1) * (
                    mean(tot[j] for j in cbr if j in B) - mean(tot[j] for j in cbr if j not in B)
                )
                vals.append(tcr - tcbr)
    e = mean(vals)
    exact = -gamma / (n1 - 1) * (rc + (1 - rc) * F(m1 - 1, M - 1)) - gamma * (M * rc - 1) / (
        M - 1
    )
    assert e == exact
    # The printed approximation has the wrong sign: E(Delta) is near -gamma rho_C.
    assert abs(e + gamma * rc) <= abs(gamma) * (F(1, n1 - 1) + F(1, M - 1))
    assert e < 0 < gamma * rc


@pytest.mark.parametrize("M,m1,n1t,m2t", [(4, 2, 2, 1), (4, 2, 1, 1), (5, 2, 3, 2), (3, 1, 1, 1)])
def test_theorem4_partner_graph(M, m1, n1t, m2t):
    """Clusters of two units, each the other's only neighbour (Lean: `thm4_counterexample`):
    rho_C = 1 and E(Delta) = -gamma / (2 m1 - 1) - gamma, against the printed +gamma."""
    units = [(j, a) for j in range(M) for a in range(2)]
    nb = {(j, a): {(j, 1 - a)} for j, a in units}
    assert rho_C(nb, lambda u: u[0]) == 1
    alpha, beta, gamma = F(1), F(2), F(3)
    base = {u: F(i % 4) for i, u in enumerate(units)}
    vals = []
    for om in combinations(range(M), m1):
        cr = [u for u in units if u[0] in om]
        cbr = [j for j in range(M) if j not in om]
        for A in combinations(cr, n1t):
            for B in combinations(cbr, m2t):
                Z = {u: (u in A) or (u[0] in B) for u in units}
                y = {u: linear_outcome(alpha, beta, gamma, base, nb, Z, u) for u in units}
                tcr = mean(y[u] for u in cr if Z[u]) - mean(y[u] for u in cr if not Z[u])
                tot = {j: y[(j, 0)] + y[(j, 1)] for j in range(M)}
                tcbr = F(1, 2) * (
                    mean(tot[j] for j in B) - mean(tot[j] for j in cbr if j not in B)
                )
                vals.append(tcr - tcbr)
    e = mean(vals)
    assert e == -gamma / (2 * m1 - 1) - gamma
    assert abs(e - gamma) >= 2 * gamma


# ---------------------------------------------------------------------------
# Bernoulli versus complete randomization (Lemma 4 and Theorem 5)
# ---------------------------------------------------------------------------


def truncated_inverse_mean(n, p):
    alpha = p**n + (1 - p) ** n
    pk = [comb(n, j) * p**j * (1 - p) ** (n - j) for j in range(n + 1)]
    return sum(pk[j] / j for j in range(1, n)) / (1 - alpha)


def test_lemma4_bound_holds_on_grid():
    worst = F(0)
    for n in range(2, 80):
        for num in range(1, 60):
            p = F(num, 60)
            if p**n + (1 - p) ** n > F(1, n * n):
                continue
            r = abs(truncated_inverse_mean(n, p) - 1 / (n * p)) * (n * p) ** 2
            worst = max(worst, r)
            assert r <= (3 + F(1, n)) / (1 - F(1, n * n)) <= F(14, 3)
    assert worst < 2


def test_lemma4_printed_second_term_bound_fails():
    """The proof bounds |E(1/(1+X))/(1-alpha) - 1/(np)| by p^n/((1-alpha) n); it is of order
    1/(p n^2) instead."""
    n, p = 10, F(1, 2)
    alpha = p**n + (1 - p) ** n
    second = abs((1 - (1 - p) ** (n + 1)) / ((n + 1) * p) / (1 - alpha) - 1 / (n * p))
    assert second > p**n / ((1 - alpha) * n)


def test_lemma4_truncated_mean_is_not_np():
    """The proof's aside E(eta_t) = n_t fails for the truncated binomial."""
    n, p = 8, F(1, 4)
    alpha = p**n + (1 - p) ** n
    e = sum(j * comb(n, j) * p**j * (1 - p) ** (n - j) for j in range(1, n)) / (1 - alpha)
    assert e != n * p


def test_theorem5_bernoulli_versus_complete():
    N, nt = 8, 4
    p = F(nt, N)
    assert p**N + (1 - p) ** N <= F(1, N * N)
    y1 = [F(v) for v in (3, -1, 4, 1, -5, 9, 2, -6)]
    y0 = [F(v) for v in (2, 7, -1, 8, 2, -8, 1, 8)]

    def dim(z):
        return mean(y1[i] for i in range(N) if z[i]) - mean(y0[i] for i in range(N) if not z[i])

    cr = [dim([i in A for i in range(N)]) for A in combinations(range(N), nt)]
    _, var_cr = avg_var(cr)
    w, vals = [], []
    for z in product([False, True], repeat=N):
        s = sum(z)
        if s in (0, N):
            continue
        w.append(p**s * (1 - p) ** (N - s))
        vals.append(dim(z))
    tot = sum(w)
    e = sum(wi * v for wi, v in zip(w, vals)) / tot
    var_br = sum(wi * (v - e) ** 2 for wi, v in zip(w, vals)) / tot
    # The exact variance (Lean: `brVar_diffMeans`).
    assert var_br == (
        svar(y1) * truncated_inverse_mean(N, p)
        + svar(y0) * truncated_inverse_mean(N, 1 - p)
        - svar(a - b for a, b in zip(y1, y0)) / N
    )
    bound = 5 * (svar(y1) / nt**2 + svar(y0) / (N - nt) ** 2)
    assert abs(var_br - var_cr) <= bound
