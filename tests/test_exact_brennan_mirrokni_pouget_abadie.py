"""Exact mirror of Brennan, Mirrokni, and Pouget-Abadie (2022), arXiv:2210.16415v1.

Enumerates the balanced K-cluster design (K_T of K clusters treated, uniformly) on small
bipartite graphs and checks, in exact rational arithmetic, the identities that
`ExperimentLib/Papers/BrennanMirrokniPougetAbadie/Bias.lean` proves:

* Lemma 3.2 / Appendix A: tau - E[DIM] = (2/N)(K/(K-1)) sum_i sum_{j not in C(i)} gamma_i C_ij;
* Lemma 3.3: Tr Cov(Z, e) = (1 - ((K_T - K_C)/K)^2)(N - (K/(K-1)) H(C));
* the corrected cross-cluster moment E[Z_i Z_j] = ((K_T - K_C)^2 - K)/(K(K-1)), and the
  printed (K_T - K_C)^2/(K(K-1)) failing at K = 2, K_T = 1;
* Equation (5): Tr Var(d) = v (sum_s (sum_i A_si)^2 - (K/(K-1)) h5(C));
* Lemma 4.1: |E[DIM] - tau*| <= (2/N)(K/(K-1)) L H(C), with equality at g_i(Z, e) = L e;
* Lemma 4.2: the Delta-neighbourhood bound with L = B / Delta.
"""

from __future__ import annotations

import itertools
import random
from fractions import Fraction as F


def designs(K: int, kT: int):
    """All cluster assignments of the balanced design, each equally likely."""
    for treated in itertools.combinations(range(K), kT):
        yield tuple(1 if c in treated else -1 for c in range(K))


def expectation(K, kT, f):
    zs = list(designs(K, kT))
    return sum((F(f(z)) for z in zs), F(0)) / len(zs)


def cond_expectation(K, kT, event, f):
    zs = [z for z in designs(K, kT) if event(z)]
    return sum((F(f(z)) for z in zs), F(0)) / len(zs)


def cmat(w):
    n, s_count = len(w), len(w[0])
    deg_i = [sum(w[i]) for i in range(n)]
    deg_s = [sum(w[i][s] for i in range(n)) for s in range(s_count)]
    return [
        [
            sum(
                (w[i][s] / deg_i[i] * (w[j][s] / deg_s[s]) for s in range(s_count) if deg_s[s]),
                F(0),
            )
            for j in range(n)
        ]
        for i in range(n)
    ]


def expo(w, zunit):
    """Equation (2): e_i = sum_s w_is d_s / sum_s w_is, d_s = sum_i w_is Z_i / sum_i w_is."""
    n, s_count = len(w), len(w[0])
    dose = []
    for s in range(s_count):
        den = sum(w[i][s] for i in range(n))
        dose.append(sum(w[i][s] * zunit[i] for i in range(n)) / den if den else F(0))
    return [sum(w[i][s] * dose[s] for s in range(s_count)) / sum(w[i]) for i in range(n)]


def h_obj(Cm, clus):
    n = len(Cm)
    return sum((Cm[i][j] for i in range(n) for j in range(n) if clus[i] != clus[j]), F(0))


def dim(clus, y, z):
    zunit = [z[clus[i]] for i in range(len(clus))]
    yv = y(zunit)
    t = [yv[i] for i in range(len(clus)) if zunit[i] == 1]
    c = [yv[i] for i in range(len(clus)) if zunit[i] == -1]
    return sum(t, F(0)) / len(t) - sum(c, F(0)) / len(c)


def random_instance(rng, K, m, s_count):
    n = K * m
    w = [[F(rng.randint(0, 3)) for _ in range(s_count)] for _ in range(n)]
    for i in range(n):
        if sum(w[i]) == 0:
            w[i][rng.randrange(s_count)] = F(1)
    labels = [c for c in range(K) for _ in range(m)]
    rng.shuffle(labels)
    return w, labels


CASES = [(2, 1, 2, 3), (3, 1, 2, 3), (3, 2, 2, 4), (4, 2, 2, 3), (4, 1, 1, 5)]


def test_lemma_3_2_bias_formula():
    rng = random.Random(1)
    for K, kT, m, s_count in CASES:
        for _ in range(3):
            w, clus = random_instance(rng, K, m, s_count)
            n = len(clus)
            Cm = cmat(w)
            alpha = [F(rng.randint(-3, 3)) for _ in range(n)]
            beta = [F(rng.randint(-3, 3)) for _ in range(n)]
            gamma = [F(rng.randint(-3, 3)) for _ in range(n)]

            def y(zunit, alpha=alpha, beta=beta, gamma=gamma, w=w):
                e = expo(w, zunit)
                return [alpha[i] + beta[i] * zunit[i] + gamma[i] * e[i] for i in range(len(zunit))]

            tau = sum((F(2) * beta[i] + F(2) * gamma[i] for i in range(n)), F(0)) / n
            edim = expectation(K, kT, lambda z, clus=clus, y=y: dim(clus, y, z))
            rhs = (
                F(2, n)
                * F(K, K - 1)
                * sum(
                    (gamma[i] * Cm[i][j] for i in range(n) for j in range(n) if clus[i] != clus[j]),
                    F(0),
                )
            )
            assert tau - edim == rhs


def test_lemma_3_3_trace_and_cross_moment():
    rng = random.Random(2)
    for K, kT, m, s_count in CASES:
        w, clus = random_instance(rng, K, m, s_count)
        n = len(clus)
        Cm = cmat(w)
        tr = F(0)
        for i in range(n):
            ez = expectation(K, kT, lambda z, i=i: z[clus[i]])
            ee = expectation(K, kT, lambda z, i=i: expo(w, [z[c] for c in clus])[i])
            eze = expectation(K, kT, lambda z, i=i: z[clus[i]] * expo(w, [z[c] for c in clus])[i])
            tr += eze - ez * ee
        v = 1 - F(kT - (K - kT), K) ** 2
        assert tr == v * (n - F(K, K - 1) * h_obj(Cm, clus))
        for i in range(n):
            for j in range(n):
                if clus[i] != clus[j]:
                    mom = expectation(K, kT, lambda z, i=i, j=j: z[clus[i]] * z[clus[j]])
                    assert mom == F((kT - (K - kT)) ** 2 - K, K * (K - 1))
    # The printed moment fails: K = 2, K_T = 1.
    mom = expectation(2, 1, lambda z: z[0] * z[1])
    assert mom == -1
    assert F((1 - 1) ** 2, 2 * 1) == 0


def test_eq_5_trace_var_dose():
    rng = random.Random(3)
    for K, kT, m, s_count in CASES:
        w, clus = random_instance(rng, K, m, s_count)
        n = len(clus)
        deg_s = [sum(w[i][s] for i in range(n)) for s in range(s_count)]
        A = [[w[i][s] / deg_s[s] if deg_s[s] else F(0) for i in range(n)] for s in range(s_count)]
        tr = F(0)
        for s in range(s_count):

            def d(z, s=s):
                return sum((A[s][i] * z[clus[i]] for i in range(n)), F(0))

            tr += expectation(K, kT, lambda z: d(z) ** 2) - expectation(K, kT, d) ** 2
        h5 = sum(
            (
                A[s][i] * A[s][j]
                for i in range(n)
                for j in range(n)
                if clus[i] != clus[j]
                for s in range(s_count)
            ),
            F(0),
        )
        v = 1 - F(kT - (K - kT), K) ** 2
        lead = sum((sum(A[s], F(0)) ** 2 for s in range(s_count)), F(0))
        assert tr == v * (lead - F(K, K - 1) * h5)


def bias_g(K, kT, w, clus, g):
    n = len(clus)

    def y(zunit):
        e = expo(w, zunit)
        return [g(i, zunit[i], e[i]) for i in range(n)]

    edim = expectation(K, kT, lambda z: dim(clus, y, z))
    tau_star = sum((g(i, 1, F(1)) - g(i, -1, F(-1)) for i in range(n)), F(0)) / n
    return edim - tau_star


def test_lemma_4_1_bound_and_tightness():
    rng = random.Random(4)
    for K, kT, m, s_count in CASES:
        w, clus = random_instance(rng, K, m, s_count)
        n = len(clus)
        hc = h_obj(cmat(w), clus)
        L = F(3, 2)
        bound = F(2, n) * F(K, K - 1) * L * hc
        assert abs(bias_g(K, kT, w, clus, lambda i, Z, e: L * e)) == bound
        # Other Lipschitz responses stay within the bound.
        for _ in range(3):
            a = [F(rng.randint(-2, 2)) for _ in range(n)]
            b = [F(rng.randint(-3, 3), 2) for _ in range(n)]

            def g(i, Z, e, a=a, b=b):
                return a[i] * Z + L * abs(e - F(b[i], 3))

            assert abs(bias_g(K, kT, w, clus, g)) <= bound


def test_lemma_4_2_bound():
    rng = random.Random(5)
    for K, kT, m, s_count in CASES:
        w, clus = random_instance(rng, K, m, s_count)
        n = len(clus)
        hc = h_obj(cmat(w), clus)
        delta, B = F(1, 2), F(2)

        def g(i, Z, e):
            return F(Z) + (0 if abs(Z - e) < delta else (B if i % 2 else -B))

        bound = 2 * B / (n * delta) * F(K, K - 1) * hc
        assert abs(bias_g(K, kT, w, clus, g)) <= bound
