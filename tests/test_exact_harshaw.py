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
