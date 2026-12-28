# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/Harshaw/` (and of the shared bipartite model
files in `Core/Model/` and `Core/Exposure/` it uses).

Harshaw, Sävje, Eisenstat, Mirrokni & Pouget-Abadie (arXiv:2103.06392v3), bipartite experiments
under a linear exposure-response model. Every check enumerates an independent cluster design
and computes in exact rational arithmetic (`fractions.Fraction`).

Model: outcome units i, diversion units j, weights w_ij >= 0 with row sums 1. Clusters get
independent Bernoulli(p) treatments; x_i = sum_j w_ij z_clus(j), y_i = alpha_i + beta_i x_i.
ERL: tau_hat = mean_i y_i (x_i - E x_i) / Var x_i.
"""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------- helpers


def random_graph(rng: random.Random, n: int, m: int, dens: float = 0.5) -> list[list[F]]:
    """Random weights with row sums 1 (each row has at least one positive weight)."""
    w = []
    for _ in range(n):
        raw = [rng.randint(1, 4) if rng.random() < dens else 0 for _ in range(m)]
        if sum(raw) == 0:
            raw[rng.randrange(m)] = 1
        tot = sum(raw)
        w.append([F(r, tot) for r in raw])
    return w


def design(clus: list[int], k: int, p: F):
    """All cluster assignments with their probabilities; returns list of (z_diversion, prob)."""
    out = []
    for zc in itertools.product([0, 1], repeat=k):
        pr = F(1)
        for b in zc:
            pr *= p if b else 1 - p
        out.append(([zc[c] for c in clus], pr))
    return out


def E(des, f) -> F:
    return sum(pr * f(z) for z, pr in des)


def exposure(w, i, z) -> F:
    return sum(w[i][j] * z[j] for j in range(len(z)))


def cov(des, f, g) -> F:
    ef, eg = E(des, f), E(des, g)
    return E(des, lambda z: (f(z) - ef) * (g(z) - eg))


def edobj(des, w, phi: F) -> F:
    """Exposure-Design objective sum_i Var x_i - phi sum_i sum_{k != i} Cov(x_i, x_k)."""
    n = len(w)
    xs = [lambda z, i=i: exposure(w, i, z) for i in range(n)]
    tot = sum(cov(des, xs[i], xs[i]) for i in range(n))
    off = sum(cov(des, xs[i], xs[k]) for i in range(n) for k in range(n) if k != i)
    return tot - phi * off


def omega(w, phi: F, j: int, jp: int) -> F:
    n = len(w)
    return (1 + phi) * sum(w[i][j] * w[i][jp] for i in range(n)) - phi * sum(
        w[i][j] for i in range(n)
    ) * sum(w[i][jp] for i in range(n))


def corrclust(om, clus) -> F:
    m = len(clus)
    return sum(om[j][jp] for j in range(m) for jp in range(m) if clus[j] == clus[jp])


def cases(seed: int, count: int):
    rng = random.Random(seed)
    for _ in range(count):
        n, m = rng.randint(2, 4), rng.randint(2, 4)
        w = random_graph(rng, n, m)
        k = rng.randint(1, m)
        clus = [rng.randrange(k) for _ in range(m)]
        p = F(rng.randint(1, 5), 6)
        yield rng, w, clus, k, p


# ---------------------------------------------------------------------------- §3–§4


def test_unbiased_and_prop_3_1():
    """Thm 4.1 + Prop 3.1: E[tau_hat] = mean beta = ATTE."""
    for rng, w, clus, k, p in cases(1, 40):
        des = design(clus, k, p)
        n = len(w)
        alpha = [F(rng.randint(-3, 3)) for _ in range(n)]
        beta = [F(rng.randint(-3, 3)) for _ in range(n)]
        ex = [E(des, lambda z, i=i: exposure(w, i, z)) for i in range(n)]
        vx = [cov(des, *(2 * [lambda z, i=i: exposure(w, i, z)])) for i in range(n)]
        assert all(v > 0 for v in vx)

        def est(z):
            return sum(
                (alpha[i] + beta[i] * exposure(w, i, z)) * (exposure(w, i, z) - ex[i]) / vx[i]
                for i in range(n)
            ) / n

        assert E(des, est) == sum(beta) / n


def test_var_floor_lemma_A_2():
    """Lemma A.2 (cluster designs): Var x_i >= p(1-p)/outdeg_i."""
    for _, w, clus, k, p in cases(2, 40):
        des = design(clus, k, p)
        for i in range(len(w)):
            xi = lambda z, i=i: exposure(w, i, z)  # noqa: E731
            deg = sum(1 for v in w[i] if v != 0)
            assert cov(des, xi, xi) >= p * (1 - p) / deg


def test_moment_lemma_A_3():
    """Lemma A.3 pointwise: |tau_i - beta_i| <= M (2 + d_out/(p(1-p)))."""
    for rng, w, clus, k, p in cases(3, 30):
        des = design(clus, k, p)
        n = len(w)
        for i in range(n):
            a, b = F(rng.randint(-2, 2)), F(rng.randint(-2, 2))
            xi = lambda z, i=i: exposure(w, i, z)  # noqa: E731
            ex, vx = E(des, xi), cov(des, xi, xi)
            big_m = max(abs(a + b * xi(z)) for z, _ in des)
            deg = sum(1 for v in w[i] if v != 0)
            for z, _ in des:
                tau = (a + b * xi(z)) * (xi(z) - ex) / vx
                assert abs(tau - b) <= big_m * (2 + F(deg) / (p * (1 - p)))


# ---------------------------------------------------------------------------- §7 and App C


def test_prop_7_1_identity_and_argmax():
    """Prop 7.1: edObj = p(1-p) CorrClust, so the two orders agree."""
    for rng, w, clus, k, p in cases(4, 25):
        m = len(clus)
        phi = F(rng.randint(0, 4), 3)
        om = [[omega(w, phi, j, jp) for jp in range(m)] for j in range(m)]
        clus2 = [rng.randrange(k) for _ in range(m)]
        lhs1 = edobj(design(clus, k, p), w, phi)
        lhs2 = edobj(design(clus2, k, p), w, phi)
        assert lhs1 == p * (1 - p) * corrclust(om, clus)
        assert lhs2 == p * (1 - p) * corrclust(om, clus2)
        assert (lhs1 <= lhs2) == (corrclust(om, clus) <= corrclust(om, clus2))


def test_phi_zero_single_cluster_and_penalty_sign():
    """phi = 0: one cluster is optimal; phi >= 0: edObj <= sum Var x_i."""
    for rng, w, clus, k, p in cases(5, 25):
        m, n = len(clus), len(w)
        single = edobj(design([0] * m, 1, p), w, F(0))
        assert edobj(design(clus, k, p), w, F(0)) <= single
        phi = F(rng.randint(0, 4), 3)
        des = design(clus, k, p)
        sv = sum(
            cov(des, *(2 * [lambda z, i=i: exposure(w, i, z)])) for i in range(n)
        )
        assert edobj(des, w, phi) <= sv


def test_local_search_move_delta_and_monotone():
    """Algorithm 1: move delta = 2 sum_{k != j} (1[k in c] - 1[k in C(j)]) omega_jk."""
    for rng, w, clus, k, _ in cases(6, 30):
        m = len(clus)
        phi = F(rng.randint(-2, 4), 3)
        om = [[omega(w, phi, j, jp) for jp in range(m)] for j in range(m)]
        for j in range(m):
            for c in range(k):
                new = list(clus)
                new[j] = c
                delta = 2 * sum(
                    (om[j][kk] if clus[kk] == c else 0)
                    - (om[j][kk] if clus[kk] == clus[j] else 0)
                    for kk in range(m)
                    if kk != j
                )
                assert corrclust(om, new) - corrclust(om, clus) == delta
        # Greedy run from singletons: the objective only increases and the loop ends.
        cur = list(range(m))
        val = corrclust(om, cur)
        for _ in range(100):
            improved = False
            for j, c in itertools.product(range(m), range(m)):
                new = list(cur)
                new[j] = c
                if corrclust(om, new) > val:
                    cur, val, improved = new, corrclust(om, new), True
            if not improved:
                break
        assert not improved
        assert val >= corrclust(om, list(range(m)))


def test_prop_C_1_plus_minus_one():
    """Prop C.1 with z in {+-1}: E spread = 4 (n-1)/n edObj(1/(n-1))."""
    for _, w, clus, k, p in cases(7, 25):
        n = len(w)
        des = design(clus, k, p)

        def spread(z):
            xs = [sum(w[i][j] * (2 * z[j] - 1) for j in range(len(z))) for i in range(n)]
            mean = sum(xs) / n
            return sum((x - mean) ** 2 for x in xs)

        phi = F(1, n - 1)
        assert E(des, spread) == 4 * F(n - 1, n) * edobj(des, w, phi)


def test_prop_C_2_printed_sign_false():
    """Prop C.2: corrected identity holds; printed w_out = min{0, omega} fails."""
    om = [[F(0), F(-1)], [F(-1), F(0)]]
    clus = [0, 1]
    lhs = corrclust(om, clus) - sum(min(F(0), om[a][b]) for a in range(2) for b in range(2))
    fixed = sum(
        max(F(0), om[a][b]) if clus[a] == clus[b] else -min(F(0), om[a][b])
        for a in range(2)
        for b in range(2)
    )
    printed = sum(
        max(F(0), om[a][b]) if clus[a] == clus[b] else min(F(0), om[a][b])
        for a in range(2)
        for b in range(2)
    )
    assert lhs == fixed == 2
    assert printed == -2


# ---------------------------------------------------------------------------- App B


def dep_sets(w, clus, k):
    n = len(w)
    s = [[sum(w[i][j] for j in range(len(clus)) if clus[j] == c) for c in range(k)] for i in range(n)]
    return [
        {kk for kk in range(n) if any(s[i][c] * s[kk][c] != 0 for c in range(k))} for i in range(n)
    ]


def test_lemma_B_2_count():
    """Lemma B.2 counting: pairs (k,l), l in N_k, touching N_i u N_j, number <= 4 m^2."""
    for _, w, clus, k, _ in cases(8, 40):
        dep = dep_sets(w, clus, k)
        n = len(w)
        mm = max(len(d) for d in dep)
        for i in range(n):
            for j in range(n):
                a = dep[i] | dep[j]
                cnt = sum(1 for kk in range(n) for ll in dep[kk] if kk in a or ll in a)
                assert cnt <= 4 * mm**2


def test_lemma_B_3_coefficients():
    """Lemma B.3: |a|+|b|+|c| <= 1/(2 det) for the closed-form (Cramer) coefficients."""
    checked = 0
    for _, w, clus, k, p in cases(9, 40):
        des = design(clus, k, p)
        n = len(w)
        x = [lambda z, i=i: exposure(w, i, z) for i in range(n)]
        for i in range(n):
            for j in range(n):
                pr = lambda z, i=i, j=j: x[i](z) * x[j](z)  # noqa: E731
                if i == j:
                    vi, v2, c = cov(des, x[i], x[i]), cov(des, pr, pr), cov(des, x[i], pr)
                    det = vi * v2 - c**2
                    if det <= 0:
                        continue
                    a, b, cc = vi / det, -c / det, F(0)
                else:
                    v12 = cov(des, pr, pr)
                    c1, c2 = cov(des, pr, x[i]), cov(des, pr, x[j])
                    c12, v1, v2 = cov(des, x[i], x[j]), cov(des, x[i], x[i]), cov(des, x[j], x[j])
                    det = v12 * (v1 * v2 - c12**2) - v1 * c2**2 - v2 * c1**2 + 2 * c12 * c2 * c1
                    if det <= 0:
                        continue
                    a = (v1 * v2 - c12**2) / det
                    b = (c12 * c2 - v2 * c1) / det
                    cc = (c12 * c1 - v1 * c2) / det
                    # They solve the normal equations.
                    assert a * v12 + b * c1 + cc * c2 == 1
                    assert a * c1 + b * v1 + cc * c12 == 0
                    assert a * c2 + b * c12 + cc * v2 == 0
                assert abs(a) + abs(b) + abs(cc) <= 1 / (2 * det)
                checked += 1
    assert checked > 50


# ---------------------------------------------------------------------------- witness W


def witness(n: int):
    """W: unit i has two private diversion units with weight 1/2, singleton clusters, p = 1/2."""
    m = 2 * n
    w = [[F(1, 2) if j // 2 == i else F(0) for j in range(m)] for i in range(n)]
    return w, list(range(m)), m, F(1, 2)


@pytest.mark.parametrize("n", [1, 2, 3])
def test_witness_moments(n):
    """W: Var x_i = 1/8, det Sigma_ii = 1/512, n Var tau_hat = 19, tau = 1."""
    w, clus, k, p = witness(n)
    des = design(clus, k, p)
    x = [lambda z, i=i: exposure(w, i, z) for i in range(n)]
    assert all(cov(des, xi, xi) == F(1, 8) for xi in x)
    x0 = x[0]
    sq = lambda z: x0(z) ** 2  # noqa: E731
    assert cov(des, x0, x0) * cov(des, sq, sq) - cov(des, x0, sq) ** 2 == F(1, 512)

    def est(z):
        return sum((1 + xi(z)) * (xi(z) - F(1, 2)) / F(1, 8) for xi in x) / n

    assert E(des, est) == 1
    assert n * cov(des, est, est) == 19


def degrees(w, clus, k):
    n, m = len(w), len(clus)
    d_out = max(sum(1 for j in range(m) if w[i][j] != 0) for i in range(n))
    d_div = max(sum(1 for i in range(n) if w[i][j] != 0) for j in range(m))
    kappa = max(sum(1 for j in range(m) if clus[j] == c) for c in range(k))
    return kappa, d_div, d_out


def test_thm_4_2_finite_bound():
    """Thm 4.2 as printed (`mse_le_paper`): E(tau_hat - tau)^2 <= kappa d_div d_out
    (M (2 + d_out/(p(1-p))))^2 / n, with M = max |y|."""
    for rng, w, clus, k, p in cases(11, 40):
        des = design(clus, k, p)
        n = len(w)
        alpha = [F(rng.randint(-3, 3)) for _ in range(n)]
        beta = [F(rng.randint(-3, 3)) for _ in range(n)]
        x = [lambda z, i=i: exposure(w, i, z) for i in range(n)]
        ex = [E(des, xi) for xi in x]
        vx = [cov(des, xi, xi) for xi in x]

        def est(z):
            return sum(
                (alpha[i] + beta[i] * x[i](z)) * (x[i](z) - ex[i]) / vx[i] for i in range(n)
            ) / n

        tau = sum(beta) / n
        mse = E(des, lambda z: (est(z) - tau) ** 2)
        big_m = max(abs(alpha[i] + beta[i] * x[i](z)) for i in range(n) for z, _ in des)
        kappa, d_div, d_out = degrees(w, clus, k)
        bound = kappa * d_div * d_out * (big_m * (2 + F(d_out) / (p * (1 - p)))) ** 2 / n
        assert mse <= bound


def test_lemma_B_4_and_prop_B_1():
    """Prop B.1 (E c_hat_ij = Cov(tau_i, tau_j)) and Lemma B.4 with C = 2:
    Var c_hat_ij <= 2 M^4 ((d_out/(p(1-p)))^4 + 1/Delta^2), Delta = det of the pair."""
    checked = 0
    for rng, w, clus, k, p in cases(12, 30):
        des = design(clus, k, p)
        n = len(w)
        alpha = [F(rng.randint(-2, 2)) for _ in range(n)]
        beta = [F(rng.randint(-2, 2)) for _ in range(n)]
        x = [lambda z, i=i: exposure(w, i, z) for i in range(n)]
        ex = [E(des, xi) for xi in x]
        vx = [cov(des, xi, xi) for xi in x]
        y = [lambda z, i=i: alpha[i] + beta[i] * x[i](z) for i in range(n)]
        tau = [lambda z, i=i: y[i](z) * (x[i](z) - ex[i]) / vx[i] for i in range(n)]
        big_m = max(abs(yi(z)) for yi in y for z, _ in des)
        _, _, d_out = degrees(w, clus, k)
        for i in range(n):
            for j in range(n):
                pr = lambda z, i=i, j=j: x[i](z) * x[j](z)  # noqa: E731
                if i == j:
                    v2, c = cov(des, pr, pr), cov(des, x[i], pr)
                    det = vx[i] * v2 - c**2
                    a, b, cc = (vx[i] / det, -c / det, F(0)) if det > 0 else (None,) * 3
                else:
                    v12 = cov(des, pr, pr)
                    c1, c2 = cov(des, pr, x[i]), cov(des, pr, x[j])
                    c12, v1, v2 = cov(des, x[i], x[j]), vx[i], vx[j]
                    det = v12 * (v1 * v2 - c12**2) - v1 * c2**2 - v2 * c1**2 + 2 * c12 * c2 * c1
                    if det > 0:
                        a = (v1 * v2 - c12**2) / det
                        b = (c12 * c2 - v2 * c1) / det
                        cc = (c12 * c1 - v1 * c2) / det
                if det <= 0:
                    continue
                epr = E(des, pr)

                def chat(z, i=i, j=j, a=a, b=b, cc=cc, pr=pr, epr=epr):
                    q = (x[i](z) - ex[i]) / vx[i] * (x[j](z) - ex[j]) / vx[j]
                    s_ = a * (pr(z) - epr) + b * (x[i](z) - ex[i]) + cc * (x[j](z) - ex[j])
                    return y[i](z) * y[j](z) * (q - s_)

                assert E(des, chat) == cov(des, tau[i], tau[j])
                bound = 2 * big_m**4 * ((F(d_out) / (p * (1 - p))) ** 4 + 1 / det**2)
                assert cov(des, chat, chat) <= bound
                checked += 1
    assert checked > 50


def kolmogorov_exact(n: int) -> float:
    """sup_s |Pr[(tau_hat - tau)/sd <= s] - Phi(s)| on the witness W with n units, by exact
    enumeration of the distribution (Phi in floating point)."""
    w, clus, k, p = witness(n)
    des = design(clus, k, p)
    x = [lambda z, i=i: exposure(w, i, z) for i in range(n)]

    def est(z):
        return sum((1 + xi(z)) * (xi(z) - F(1, 2)) / F(1, 8) for xi in x) / n

    sd = math.sqrt(F(19, n))
    atoms: dict[F, F] = {}
    for z, pr in des:
        atoms[est(z) - 1] = atoms.get(est(z) - 1, F(0)) + pr
    phi = lambda t: 0.5 * (1 + math.erf(t / math.sqrt(2)))  # noqa: E731
    dist, cdf = 0.0, F(0)
    for v in sorted(atoms):
        t = float(v) / sd
        dist = max(dist, abs(float(cdf) - phi(t)))  # left limit
        cdf += atoms[v]
        dist = max(dist, abs(float(cdf) - phi(t)))
    return dist


@pytest.mark.parametrize("n", [1, 2, 3])
def test_witness_kolmogorov_exact(n):
    """The exact Kolmogorov distance on W is below the finite bound `witness_rate_finite`
    (which exceeds 1 at these n, so the check is weak but exact on the left side)."""
    d = kolmogorov_exact(n)
    assert 0 < d < 1
    assert d <= rinott(2, n, 20 / math.sqrt(19 * n))


def rinott(k: float, n: float, b: float) -> float:
    return k * b / math.sqrt(2 * math.pi) + 16 * math.sqrt(n) * k**1.5 * b**2 + 10 * n * k**2 * b**3


def test_witness_rate_size():
    """Arithmetic on the bound only (no distribution is computed): the explicit rate on W,
    rinottErr(2, n, 20/sqrt(19 n)), decays like n^{-1/2} but is below 1 only for n in the tens
    of millions. Floating point, not exact."""
    r = [rinott(2, n, 20 / math.sqrt(19 * n)) for n in (10**6, 10**7, 10**8, 10**9)]
    assert all(a > b for a, b in zip(r, r[1:], strict=False))
    assert r[0] > 1 and r[-1] < 1
    for n in (10**6, 10**8):
        assert math.isclose(rinott(2, n, 20 / math.sqrt(19 * n)) * math.sqrt(n),
                            rinott(2, 1, 20 / math.sqrt(19)), rel_tol=1e-9)


def test_detD_two_values():
    """detD = 0 iff the exposure takes at most two values (full-support design)."""
    for _, w, clus, k, p in cases(10, 40):
        des = design(clus, k, p)
        for i in range(len(w)):
            xi = lambda z, i=i: exposure(w, i, z)  # noqa: E731
            sq = lambda z, xi=xi: xi(z) ** 2  # noqa: E731
            det = cov(des, xi, xi) * cov(des, sq, sq) - cov(des, xi, sq) ** 2
            vals = {xi(z) for z, _ in des}
            assert (det == 0) == (len(vals) <= 2)


def test_prop_5_2_excess_bounds():
    """Prop 5.2 in exact arithmetic. Printed fallback y_i y_j (R'_ii + R'_jj)/2:
    0 <= E[n V'] - n Var tau_hat <= 4 M^2 |E|/n (`fallback_excess_le_cluster`). Repaired fallback
    (c'_ii + c'_jj)/2: the same with 2 M^2 d_out/(p(1-p)) (`varHat'_excess_le_cluster`).
    Non-degenerate pairs contribute no bias (`test_lemma_B_4_and_prop_B_1`, and the zero rule for
    uncorrelated exposures, checked here), so the excess is the
    sum over the degenerate pairs."""
    degenerate_off_diagonal = strict = 0
    for rng, w, clus, k, p in cases(13, 60):
        des = design(clus, k, p)
        n = len(w)
        w[1] = list(w[0])  # identical exposures: an off-diagonal degenerate pair
        alpha = [F(rng.randint(-2, 2)) for _ in range(n)]
        beta = [F(rng.randint(-2, 2)) for _ in range(n)]
        # Tabulate over assignments: exposures, outcomes, probabilities.
        pr = [q for _, q in des]
        x = [[exposure(w, i, z) for z, _ in des] for i in range(n)]
        y = [[alpha[i] + beta[i] * v for v in x[i]] for i in range(n)]

        def mean(u):
            return sum(q * v for q, v in zip(pr, u, strict=True))

        def cv(u, v):
            return mean([a * b for a, b in zip(u, v, strict=True)]) - mean(u) * mean(v)

        def mul(u, v):
            return [a * b for a, b in zip(u, v, strict=True)]

        ex, vx = [mean(u) for u in x], [cv(u, u) for u in x]
        tau = [[y[i][s] * (x[i][s] - ex[i]) / vx[i] for s in range(len(des))] for i in range(n)]
        # R'_ii: the squared score, minus the unbiasing term when det Sigma_ii != 0.
        r, bad = [], set()
        for i in range(n):
            sq = mul(x[i], x[i])
            c = cv(x[i], sq)
            det = vx[i] * cv(sq, sq) - c**2
            q = [((v - ex[i]) / vx[i]) ** 2 for v in x[i]]
            if det == 0:
                bad.add((i, i))
                r.append(q)
            else:
                m2 = mean(sq)
                r.append(
                    [
                        q[s] - (vx[i] / det * (sq[s] - m2) - c / det * (x[i][s] - ex[i]))
                        for s in range(len(des))
                    ]
                )
        for i in range(n):
            for j in range(n):
                if i != j:
                    pq = mul(x[i], x[j])
                    v12, c1, c2, c12 = cv(pq, pq), cv(pq, x[i]), cv(pq, x[j]), cv(x[i], x[j])
                    det = (
                        v12 * (vx[i] * vx[j] - c12**2)
                        - vx[i] * c2**2
                        - vx[j] * c1**2
                        + 2 * c12 * c2 * c1
                    )
                    if det == 0:
                        assert x[i] == x[j]
                        bad.add((i, j))
                    elif c12 == 0:  # the zero rule R_ij = 0 is unbiased here
                        assert cv(tau[i], tau[j]) == 0
        printed = repaired = F(0)
        for i, j in bad:
            target = cv(tau[i], tau[j])
            half = [(a + b) / 2 for a, b in zip(r[i], r[j], strict=True)]
            printed += mean(mul(mul(y[i], y[j]), half)) - target
            own = [(mean(mul(mul(y[h], y[h]), r[h]))) for h in (i, j)]
            repaired += sum(own) / 2 - target
        # The exact excess of the printed estimator (`fallback_conservative_cluster`).
        assert printed == sum(beta[i] * beta[j] for i, j in bad if (i, i) in bad)
        big_m = max(abs(v) for u in y for v in u)
        _, _, d_out = degrees(w, clus, k)
        assert 0 <= printed / n <= 4 * big_m**2 * F(len(bad), n)
        assert 0 <= repaired / n <= 2 * big_m**2 * d_out / (p * (1 - p)) * F(len(bad), n)
        degenerate_off_diagonal += any(i != j for i, j in bad)
        strict += printed > 0
    assert degenerate_off_diagonal == 60
    assert strict > 10


# ---------------------------------------------------------------------------- §5.1, App B.1


def pair_weights(des, xi, xj, same: bool):
    """The weight function `Q - S` of a pair, the determinant of its covariance matrix, and the
    coefficients (a, b, c), from the definitions: solve the normal equations by Cramer's rule.
    Returns (None, 0, None) if the determinant is zero."""
    pr = lambda z: xi(z) * xj(z)  # noqa: E731
    ei, ej, epr = E(des, xi), E(des, xj), E(des, pr)
    v1, v2, v12 = cov(des, xi, xi), cov(des, xj, xj), cov(des, pr, pr)
    c1, c2, c12 = cov(des, pr, xi), cov(des, pr, xj), cov(des, xi, xj)
    if same:
        det = v1 * v12 - c1**2
        num = (v1, -c1, F(0))
    else:
        det = v12 * (v1 * v2 - c12**2) - v1 * c2**2 - v2 * c1**2 + 2 * c12 * c2 * c1
        num = (v1 * v2 - c12**2, c12 * c2 - v2 * c1, c12 * c1 - v1 * c2)
    if det == 0:
        return None, det, None
    a, b, c = (u / det for u in num)

    def r(z):
        s = a * (pr(z) - epr) + b * (xi(z) - ei) + c * (xj(z) - ej)
        return (xi(z) - ei) / v1 * (xj(z) - ej) / v2 - s

    return r, det, (a, b, c)


def test_prop_B_1_and_thm_5_1_zero_rule_false():
    """`covHatZ_biased`, `varHatZ_biased_of_uncorrelated`: 2 of 4 diversion units treated,
    w_0 = (0,0,1/4,3/4), w_1 = (0,1/2,1/4,1/4), y = x. The pair (0,1) has det > 0 and
    Cov(x_0,x_1) = 0; the zero rule gives E c_01 = 0, but Cov(tau_0,tau_1) = -1/2. Without the
    rule c_01 is unbiased."""
    des = [(z, F(1, 6)) for z in itertools.product((0, 1), repeat=4) if sum(z) == 2]
    w = [[F(0), F(0), F(1, 4), F(3, 4)], [F(0), F(1, 2), F(1, 4), F(1, 4)]]
    x = [lambda z, i=i: exposure(w, i, z) for i in range(2)]
    ex, vx = [E(des, f) for f in x], [cov(des, f, f) for f in x]
    tau = [lambda z, i=i: x[i](z) * (x[i](z) - ex[i]) / vx[i] for i in range(2)]
    r, det, _ = pair_weights(des, x[0], x[1], False)
    assert det == F(1, 73728)
    assert cov(des, x[0], x[1]) == 0
    assert cov(des, tau[0], tau[1]) == F(-1, 2)
    assert E(des, lambda z: x[0](z) * x[1](z) * r(z)) == F(-1, 2)
    total = F(0)
    for i in range(2):
        for j in range(2):
            if cov(des, x[i], x[j]) != 0:
                r, _, _ = pair_weights(des, x[i], x[j], i == j)
                total += E(des, lambda z, i=i, j=j, r=r: x[i](z) * x[j](z) * r(z))
    est = lambda z: (tau[0](z) + tau[1](z)) / 2  # noqa: E731
    assert total / 4 - cov(des, est, est) == F(1, 4)


def test_app_B_1_printed_diagonal_never_solves():
    """`paper_diag_not_solves`: Cov(x, x^2) > 0 for a nonconstant exposure, so the printed
    b_ii = +Cov(x, x^2)/det leaves the second equation at 2 Var x Cov(x, x^2)/det != 0."""
    checked = 0
    for _, w, clus, k, p in cases(14, 40):
        des = design(clus, k, p)
        for i in range(len(w)):
            xi = lambda z, i=i: exposure(w, i, z)  # noqa: E731
            sq = lambda z, xi=xi: xi(z) ** 2  # noqa: E731
            v, c = cov(des, xi, xi), cov(des, xi, sq)
            assert c >= E(des, xi) * v > 0
            det = v * cov(des, sq, sq) - c**2
            if det > 0:
                assert v / det * c + c / det * v > 0
                assert v / det * c - c / det * v == 0
                checked += 1
    assert checked > 20


def test_coefficient_a_and_determinant():
    """`E_S_sq`, `aC_le_offdiag`, `aC_le_diag`: E S^2 = a, a^2 det <= 1 for distinct units (so
    a <= det^{-1/2}), and a det <= 1/4 on the diagonal. Independent coins."""
    rng = random.Random(15)
    off = diag = F(0)
    for _ in range(150):
        k = rng.randint(2, 4)
        p = F(rng.randint(1, 7), 8)
        w = []
        for _ in range(2):
            raw = [rng.choice([0, 0, 1, 1, 2, 5, 30]) for _ in range(k)]
            raw[rng.randrange(k)] += 1
            w.append([F(v, sum(raw)) for v in raw])
        des = design(list(range(k)), k, p)
        x = [lambda z, i=i, w=w: exposure(w, i, z) for i in range(2)]
        for i, j in ((0, 1), (0, 0)):
            r, det, co = pair_weights(des, x[i], x[j], i == j)
            if r is None:
                continue
            q = lambda z, i=i, j=j: (x[i](z) - p) * (x[j](z) - p) / (  # noqa: E731
                cov(des, x[i], x[i]) * cov(des, x[j], x[j])
            )
            if k <= 3:
                assert E(des, lambda z, q=q, r=r: (q(z) - r(z)) ** 2) == co[0]
            if i == j:
                diag = max(diag, co[0] * det)
            else:
                off = max(off, co[0] ** 2 * det)
    assert 0 < off <= 1
    assert 0 < diag <= F(1, 4)


def test_thm_5_3_sharp_finite_bound():
    """`mse_vhat_le_sharp`: E(n V - n Var)^2 <= 8 M^4 (m^3 (K^4 + D^{-1/2}) + m^2/(4 D))/n. The
    left side is exact; the square root on the right is floating point (the bound is loose by
    orders of magnitude)."""
    checked = 0
    for rng, w, clus, k, p in cases(16, 500):
        des = design(clus, k, p)
        n = len(w)
        x = [lambda z, i=i, w=w: exposure(w, i, z) for i in range(n)]
        al = [F(rng.randint(-2, 2)) for _ in range(n)]
        be = [F(rng.randint(-2, 2)) for _ in range(n)]
        y = [lambda z, i=i: al[i] + be[i] * x[i](z) for i in range(n)]
        rs, dets = {}, []
        for i in range(n):
            for j in range(n):
                if cov(des, x[i], x[j]) != 0:
                    rs[i, j], det, _ = pair_weights(des, x[i], x[j], i == j)
                    dets.append(det)
        if min(dets) <= 0:
            continue

        def vhat(z, y=y, rs=rs, n=n):
            return sum(y[i](z) * y[j](z) * r(z) for (i, j), r in rs.items()) / n**2

        ex, vx = [E(des, f) for f in x], [cov(des, f, f) for f in x]
        est = lambda z: sum(y[i](z) * (x[i](z) - ex[i]) / vx[i] for i in range(n)) / n  # noqa: E731
        var = cov(des, est, est)
        assert E(des, vhat) == var
        mse = n**2 * cov(des, vhat, vhat)
        big_m = max(abs(f(z)) for f in y for z, _ in des)
        kappa, d_div, d_out = degrees(w, clus, k)
        m, kk, dl = kappa * d_div * d_out, F(d_out) / (p * (1 - p)), min(dets)
        bound = 8 * big_m**4 * (m**3 * (kk**4 + 1 / math.sqrt(dl)) + m**2 / (4 * dl)) / n
        assert float(mse) <= bound
        checked += 1
    assert checked >= 5


# ---------------------------------------------------------------------------- Prop 5.2


def test_prop_5_2_literal_index_set_and_one_coin():
    """Two readings that fail. (1) With the printed index set {(i,j) : det Sigma_ii = 0}: two
    independent fair coins, y = (1, -1); every pair is in the set, and E V' = 0 < 2 = Var.
    (2) The sentence before Prop 5.2: with one fair coin, y = (z, -z), the fallback
    y_i y_j (Q_ii + Q_jj)/2 has mean -2; it is not unbiased for (Var tau_i + Var tau_j)/2 = 1,
    and is below Cov(tau_i, tau_j) = -1."""
    des = [(z, F(1, 4)) for z in itertools.product((0, 1), repeat=2)]
    q = [lambda z, i=i: ((z[i] - F(1, 2)) / F(1, 4)) ** 2 for i in range(2)]
    y = [F(1), F(-1)]
    total = sum(
        E(des, lambda z, i=i, j=j: y[i] * y[j] * (q[i](z) + q[j](z)) / 2)
        for i in range(2)
        for j in range(2)
    )
    est = lambda z: sum(y[i] * (z[i] - F(1, 2)) / F(1, 4) for i in range(2)) / 2  # noqa: E731
    assert total / 4 == 0
    assert cov(des, est, est) == 2
    coin = [((z,), F(1, 2)) for z in (0, 1)]
    score = lambda z: (z[0] - F(1, 2)) / F(1, 4)  # noqa: E731
    t0 = lambda z: z[0] * score(z)  # noqa: E731
    t1 = lambda z: -z[0] * score(z)  # noqa: E731
    assert E(coin, lambda z: -(z[0] ** 2) * score(z) ** 2) == -2
    assert (cov(coin, t0, t0) + cov(coin, t1, t1)) / 2 == 1
    assert cov(coin, t0, t1) == -1


# ---------------------------------------------------------------------------- Theorem 5.3
# The families of docs/notes/harshaw-thm53-rate.md. A block has one hub (coordinate 0) and k
# secondaries, and one unit per pair of secondaries, with weights 1 - eps, eps/2, eps/2; p = 1/2.
# The number of ordered pairs of units with 2, 1, 0 common secondaries:


def pair_types(k: int):
    g = math.comb(k, 2)
    return {
        "same": ((0, 1), (0, 1), g),
        "one": ((0, 1), (0, 2), g * 2 * (k - 2)),
        "none": ((0, 1), (2, 3), g * math.comb(k - 2, 2)),
    }


def hub_exposure(eps: F, sup):
    return lambda z: (1 - eps) * z[0] + eps / 2 * (z[1 + sup[0]] + z[1 + sup[1]])


def coins(m: int):
    return [(z, F(1, 2**m)) for z in itertools.product((0, 1), repeat=m)]


def family_a(k: int, eps: F):
    """(n MSE of n V, the determinants by pair type) for y = 1, for any number of blocks: Walsh
    coefficients per pair type by enumeration, aggregated by symmetry."""
    g = math.comb(k, 2)
    gha = gab = F(0)
    dets = {}
    for name, (sa, sb, count) in pair_types(k).items():
        s = len(set(sa) | set(sb))
        des = coins(s + 1)
        r, dets[name], _ = pair_weights(
            des, hub_exposure(eps, sa), hub_exposure(eps, sb), name == "same"
        )
        walsh = lambda t, des=des, r=r: E(  # noqa: E731
            des, lambda z: r(z) * math.prod(2 * z[u] - 1 for u in t)
        )
        assert all(walsh((u,)) == 0 for u in range(s + 1))  # no degree-1 part
        gha += F(count, k) * sum(walsh((0, 1 + u)) for u in range(s))
        gab += F(count, k * (k - 1)) * 2 * sum(
            walsh((1 + u, 1 + v)) for u, v in itertools.combinations(range(s), 2)
        )
    x = lambda o: lambda z: (1 - eps) * z[o] + eps / 2 * (z[o + 1] + z[o + 2])  # noqa: E731
    _, dets["cross-block"], _ = pair_weights(coins(6), x(0), x(3), False)
    return (k * gha**2 + math.comb(k, 2) * gab**2) / g, dets


def test_thm_5_3_family_aggregation():
    """At k = 4, eps = 1/5 the aggregation equals full enumeration of one block."""
    k, eps = 4, F(1, 5)
    des = coins(k + 1)
    units = list(itertools.combinations(range(k), 2))
    rs = [
        pair_weights(des, hub_exposure(eps, u), hub_exposure(eps, v), u == v)[0]
        for u in units
        for v in units
    ]
    vals = {z: sum(r(z) for r in rs) for z, _ in des}
    block = lambda z: vals[z]  # noqa: E731
    assert cov(des, block, block) / len(units) == family_a(k, eps)[0]


def test_thm_5_3_printed_rate_fails():
    """Family A with eps = 1/round(k^{3/4}), d_div = g = C(k,2), d_out = 3, M = 1. The ratio of the
    n MSE to the printed d_div^3 d_out^7 + 1/Delta^2 grows like sqrt(k). With B = round(k^{17/4})
    blocks, d_div^3 d_out^7/n falls, Delta sqrt(n) rises, and the MSE of n V rises. Values are
    exact rationals, printed to floats for the comparisons; the limits are not proved here."""
    ks = (16, 81, 10**4, 10**6)
    ratio, growth, omega_, mses = [], [], [], []
    for k in ks:
        eps = F(1, round(k**0.75))
        nmse, dets = family_a(k, eps)
        assert min(dets.values()) > 0
        assert min(dets, key=dets.get) == "one"
        delta, g = min(dets.values()), math.comb(k, 2)
        n = round(k**4.25) * g
        ratio.append(float(nmse / (g**3 * 3**7 + 1 / delta**2)) / math.sqrt(k))
        growth.append(g**3 * 3**7 / n)
        omega_.append(float(delta) * math.sqrt(n))
        mses.append(float(nmse / n))
        # The condition of `varHat_consistent_sharp` fails here, as it must.
        assert g**3 * 3**3 / (math.sqrt(delta) * n) > 10
    nmse, _ = family_a(10**6, F(1, round(10**4.5)))
    assert math.isclose(float(nmse * F(1, round(10**4.5)) ** 2 / 10**30), 8, rel_tol=1e-2)
    assert math.isclose(ratio[-1], 6.85e-5, rel_tol=1e-2)
    assert growth == sorted(growth, reverse=True)
    assert omega_ == sorted(omega_)
    assert mses == sorted(mses)
    assert [round(v) for v in mses] == [29, 49, 160, 506]


def test_lemma_B_5_family_b():
    """Family B: y = x - 1/2 on the block units, and as many filler units (two private diversion
    units, y = 1). n Var tau_hat stays in [4, 4.5], while the coefficient of the hub-secondary
    Walsh terms stays a fixed share (tending to 1/4) of family A's -2k^3/((1-eps) eps), so the
    MSE of n V has a lower bound k gamma^2/(4 B g^2) that rises with k."""
    shares, lower = [], []
    for k in (16, 81, 1000, 10000):
        eps = F(1, round(k**0.75))
        gamma = F(0)
        for name, (sa, sb, count) in pair_types(k).items():
            s = len(set(sa) | set(sb))
            des, xa, xb = coins(s + 1), hub_exposure(eps, sa), hub_exposure(eps, sb)
            r, _, _ = pair_weights(des, xa, xb, name == "same")

            def y(z, r=r, xa=xa, xb=xb):
                return (xa(z) - F(1, 2)) * (xb(z) - F(1, 2)) * r(z)

            gamma += F(count, k) * sum(
                E(des, lambda z, u=u, y=y: y(z) * (2 * z[0] - 1) * (2 * z[1 + u] - 1))
                for u in range(s)
            )
        g, blocks = math.comb(k, 2), round(k**4.25)
        shares.append(float(gamma / (F(-2 * k**3) / ((1 - eps) * eps))))
        lower.append(float(k * gamma**2 / (4 * blocks * g**2)))
        # n Var tau_hat = (sum over ordered block pairs of Cov(tau_i, tau_j) + 8 g)/(2 g).
        tot = F(0)
        for sa, sb, count in pair_types(k).values():
            des = coins(len(set(sa) | set(sb)) + 1)
            xa, xb = hub_exposure(eps, sa), hub_exposure(eps, sb)
            va = cov(des, xa, xa)
            ta = lambda z, xa=xa, va=va: (xa(z) - F(1, 2)) ** 2 / va  # noqa: E731
            tb = lambda z, xb=xb, va=va: (xb(z) - F(1, 2)) ** 2 / va  # noqa: E731
            tot += count * cov(des, ta, tb)
        assert 4 <= (tot + 8 * g) / (2 * g) <= F(9, 2)
    assert shares == sorted(shares)
    assert shares[0] > 0.14 and 0.24 < shares[-1] < 0.25
    assert lower == sorted(lower)
