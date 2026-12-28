"""Exact checks for Pollmann, "Causal inference for spatial treatments" (arXiv:2011.00373v3).

Mirrors docs/notes/pollmann-proof-check.md and ExperimentLib/Papers/Pollmann/. Every probability is
an exact Fraction from enumerating the assignments, or from binomial counts for the large
populations. The published version of the paper was not read.
"""

from __future__ import annotations

import random
from fractions import Fraction as F
from itertools import product
from math import comb, exp, prod

import pytest


# --- The setting -------------------------------------------------------------------------------


class Pop:
    """Locations 0..C-1, individuals 0..I-1, weights w[i][s], outcomes y(i, z), probabilities pi."""

    def __init__(self, pi, w, y, design=None):
        self.pi, self.w, self.y = pi, w, y
        self.C, self.I = len(pi), len(w)
        self.law = design or [
            (z, prod((p if t else 1 - p for p, t in zip(pi, z)), start=F(1)))
            for z in product((0, 1), repeat=self.C)
        ]
        self.odds = [p / (1 - p) for p in pi]
        self.W = sum(pi[s] * sum(w[i][s] for i in range(self.I)) for s in range(self.C))
        self.mu_t = self.E(self.treated_sum) / self.W
        self.mu_c = self.E(self.removed_sum) / self.W

    def E(self, f):
        return sum(p * f(z) for z, p in self.law)

    def Pr(self, a):
        return sum(p for z, p in self.law if a(z))

    def cells(self):
        return product(range(self.C), range(self.I))

    def treated_sum(self, z):
        return sum(self.w[i][s] * self.y(i, z) for s, i in self.cells() if z[s])

    def treated_weight(self, z):
        return sum(self.w[i][s] for s, i in self.cells() if z[s])

    def removed_sum(self, z):
        return sum(self.w[i][s] * self.y(i, clear(z, s)) for s, i in self.cells() if z[s])

    def control_sum(self, z):
        return sum(self.odds[s] * self.w[i][s] * self.y(i, z) for s, i in self.cells() if not z[s])

    def control_weight(self, z):
        return sum(self.odds[s] * self.w[i][s] for s, i in self.cells() if not z[s])

    def tau(self):
        empty = (0,) * self.C
        return sum(
            self.pi[s] * self.w[i][s] * (self.y(i, single(self.C, s)) - self.y(i, empty))
            for s, i in self.cells()
        ) / self.W

    def tau_marg(self):
        return self.E(lambda z: sum(
            self.w[i][s] * (self.y(i, z) - self.y(i, clear(z, s))) for s, i in self.cells() if z[s]
        )) / self.W

    def tau_hat(self, z):
        return div0(self.treated_sum(z), self.treated_weight(z)) - div0(
            self.control_sum(z), self.control_weight(z))

    def tau_tilde(self, z):
        return self.tau_marg_ + (
            self.treated_sum(z) - self.mu_t * self.treated_weight(z)
            - self.control_sum(z) + self.mu_c * self.control_weight(z)
        ) / self.W

    @property
    def tau_marg_(self):
        if not hasattr(self, "_tm"):
            self._tm = self.tau_marg()
        return self._tm


def div0(a, b):
    """The Lean convention 0/0 = 0 for an empty arm."""
    return a / b if b else F(0)


def clear(z, s):
    return tuple(0 if t == s else v for t, v in enumerate(z))


def single(C, s):
    return tuple(int(t == s) for t in range(C))


def random_outcomes(rng, near=None):
    """Arbitrary Y_i(S), or Y_i depending only on the locations in near[i]."""
    table = {}

    def y(i, z):
        key = (i, z if near is None else tuple(z[s] for s in near[i]))
        if key not in table:
            table[key] = F(rng.randint(-6, 6))
        return table[key]

    return y


PI = [F(1, 3), F(1, 2), F(3, 5)]
DIST = [[0, 1, 3], [1, 0, 1], [3, 1, 0]]  # DIST[s][i], with d0 = 1
NEAR = [[s for s in range(3) if DIST[s][i] <= 1] for i in range(3)]


def weights(rng, C=3, I=3):
    w = [[F(rng.randint(0, 3)) for _ in range(C)] for _ in range(I)]
    w[0][0] += 1
    return w


# --- Theorem 1(i) to (iv) ----------------------------------------------------------------------


@pytest.mark.parametrize("seed", range(4))
def test_thm1_iii_and_appendix5(seed):
    rng = random.Random(seed)
    pop = Pop(PI, weights(rng), random_outcomes(rng))
    assert pop.tau_marg() == pop.mu_t - pop.mu_c
    assert pop.E(pop.tau_tilde) == pop.tau_marg()


def test_appendix5_correlated_design():
    rng = random.Random(7)
    raw = [(z, F(rng.randint(1, 9))) for z in product((0, 1), repeat=3)]
    tot = sum(p for _, p in raw)
    law = [(z, p / tot) for z, p in raw]
    pi = [sum(p for z, p in law if z[s]) for s in range(3)]
    pop = Pop(pi, weights(rng), random_outcomes(rng), design=law)
    assert pop.tau_marg() == pop.mu_t - pop.mu_c


def test_thm1_ii_additive():
    rng = random.Random(3)
    base = [F(rng.randint(-4, 4)) for _ in range(3)]
    eff = [[F(rng.randint(-4, 4)) for _ in range(3)] for _ in range(3)]
    pop = Pop(PI, weights(rng), lambda i, z: base[i] + sum(e for e, t in zip(eff[i], z) if t))
    assert pop.tau() == pop.tau_marg() == pop.E(pop.tau_tilde)


def test_tau_hat_is_biased():
    half = F(1, 2)
    pop = Pop([half, half], [[F(2), F(0)], [F(0), F(1)]],
              lambda i, z: F(3) if (i == 0 and z[0]) else F(0))
    assert pop.tau() == pop.E(pop.tau_tilde) == 2
    assert pop.E(pop.tau_hat) == F(5, 4)
    both = [z for z, _ in pop.law if 0 < sum(z) < 2]
    assert sum(pop.tau_hat(z) for z in both) / len(both) == F(3, 2)


@pytest.mark.parametrize("seed", range(3))
def test_thm1_i_identity_and_bound(seed):
    rng = random.Random(seed)
    pop = Pop(PI, weights(rng), random_outcomes(rng))
    for z, _ in pop.law:
        wt, wc = pop.treated_weight(z) / pop.W, pop.control_weight(z) / pop.W
        gap = pop.tau_hat(z) - pop.tau_tilde(z)
        assert gap == (div0(pop.treated_sum(z), pop.treated_weight(z)) - pop.mu_t) * (1 - wt) - (
            div0(pop.control_sum(z), pop.control_weight(z)) - pop.mu_c) * (1 - wc)
        assert abs(gap) <= 2 * 6 * (abs(1 - wt) + abs(1 - wc))


def variance_terms(pop, near):
    """The appendix's terms: V_t + V_c, V_x, one-arm V_aa for a = t and c, V_ct."""
    def ex(i, z):
        return tuple(z[s] for s in near[i])

    idx = []
    for i in range(pop.I):
        outcome = {ex(i, z): pop.y(i, z) for z, _ in pop.law}
        for (m, y), s, a in product(outcome.items(), range(pop.C), (1, 0)):
            idx.append((i, m, s, a, pop.Pr(lambda z: ex(i, z) == m and z[s] == a), y))
    nbar = pop.W / pop.C
    mu = {1: pop.mu_t, 0: pop.mu_c}
    seen = {}

    def never(k, l):
        key = (k[0], k[1], l[0], l[1])
        if key not in seen:
            seen[key] = pop.Pr(lambda z: ex(k[0], z) == k[1] and ex(l[0], z) == l[1]) == 0
        return seen[key]

    def u(k):
        return pop.w[k[0]][k[2]] / nbar

    def r(k):
        return F(1) if k[3] else pop.odds[k[2]]

    va = vx = vct = F(0)
    vaa = {1: F(0), 0: F(0)}
    for k in idx:
        i, m, s, a, p, y = k
        inner = sum(l[4] * r(l) * u(l) for l in idx if never(k, l))
        va += p * u(k) * r(k) * ((1 - p) * r(k) * u(k) + inner) * (y - mu[a]) ** 2
        for l in idx:
            j, m2, s2, b, q, y2 = l
            uu = u(k) * u(l)
            if never(k, l):
                if a == b:
                    vaa[a] += 2 * p * q * r(k) * r(l) * uu * ((y + y2) / 2 - mu[a]) ** 2
                elif a:
                    vct += p * q * r(l) * uu * (y - y2 - (mu[1] - mu[0])) ** 2
            elif (i, s, a) != (j, s2, b):
                joint = pop.Pr(lambda z: ex(i, z) == m and z[s] == a
                               and ex(j, z) == m2 and z[s2] == b)
                sign = 1 if a == b else -1
                vx += (joint - p * q) * sign * r(k) * r(l) * uu * (y - mu[a]) * (y2 - mu[b])
    n = pop.C
    return va / n, vx / n, vaa[1] / n, vaa[0] / n, vct / n


@pytest.mark.parametrize("seed", range(2))
def test_thm1_iv_variance(seed):
    rng = random.Random(seed)
    pop = Pop(PI, weights(rng), random_outcomes(rng, NEAR))
    m = pop.E(pop.tau_tilde)
    var = pop.E(lambda z: (pop.tau_tilde(z) - m) ** 2)
    va, vx, vtt, vcc, vct = variance_terms(pop, NEAR)
    assert var == (va + vx - vtt - vcc - vct) / pop.C
    # read literally, V_tt and V_cc are each the two-arm sum
    assert vtt + vcc != 0
    assert var != (va + vx - 2 * (vtt + vcc) - vct) / pop.C
    assert min(vtt, vcc, vct) >= 0
    assert var <= (va + vx) / pop.C


# --- Theorem 1(i) and 1(v) without a lower bound on nbar ---------------------------------------


def rare_summary(k, mean_treated):
    """k locations, one individual each, pi = mean_treated/k, Y = +1 for half and -1 for half."""
    half, p = k // 2, F(mean_treated, k)
    var = far = zero = F(0)
    for a in range(half + 1):
        for b in range(half + 1):
            n, t = a + b, a - b
            mass = comb(half, a) * comb(half, b) * p**n * (1 - p) ** (k - n)
            tilde = t / (k * p * (1 - p))
            hat = F(t * k, n * (k - n)) if 0 < n < k else F(0)
            var += mass * tilde**2
            zero += mass * (tilde == 0)
            far += mass * (abs(hat - tilde) >= F(1, 4) and 0 < n < k)
    return var, far, zero


def test_rare_closed_forms_match_enumeration():
    k, p = 4, F(2, 4)
    pop = Pop([p] * k, [[F(int(i == s)) for s in range(k)] for i in range(k)],
              lambda i, z: F(1 if i < 2 else -1))
    for z, _ in pop.law:
        n, t = sum(z), z[0] + z[1] - z[2] - z[3]
        assert pop.tau_tilde(z) == t / (k * p * (1 - p))
        assert pop.tau_hat(z) == (F(t * k, n * (k - n)) if 0 < n < k else 0)


@pytest.mark.parametrize("mean_treated", [1, 2])
def test_rare_treatment_counterexample(mean_treated):
    # mean_treated = 1 is pi = 1/N; mean_treated = 2 is RareTreatment.lean
    for k in (4, 10, 50, 100):
        var, far, zero = rare_summary(k, mean_treated)
        p = F(mean_treated, k)
        assert var == 1 / (mean_treated * (1 - p))
        assert k * var >= 1  # Assumption 8(c)
        assert zero >= (1 - p) ** k
        if mean_treated == 2:
            assert far >= 2 * (1 - p) ** (k - 1) > F(1, 5)  # one realized location is enough
        elif k > 4:
            assert far > F(1, 10)
    assert float((1 - p) ** k) == pytest.approx(exp(-mean_treated), rel=0.03)
    assert zero > F(1, 5)


@pytest.mark.parametrize("K", [100, 400, 1600])
def test_thm1_v_wrong_scale_in_8c(K):
    """pi = 1/2, K locations with one individual, K^2 more with weight zero, one effect."""
    # tau_tilde - tau = (2/K) ((W1 - 1/2)(1 - 1/K) - (M - (K-1)/2)/K), M ~ Bin(K - 1, 1/2)
    var = F(4, K**2) * (F(1, 4) * (1 - F(1, K)) ** 2 + F(K - 1, 4) / K**2)
    assert var == F(K - 1, K**3)
    size_i = K + K**2
    assert size_i * var > F(9, 10)  # Assumption 8(c) holds ...
    assert K * var < F(1, K)  # ... while |S| sigma^2 vanishes
    inside = 0
    for m in range(K):
        for w1 in (0, 1):
            x = F(2, K) * ((w1 - F(1, 2)) * (1 - F(1, K)) - (m - F(K - 1, 2)) / K)
            if x * x < var / 4:
                inside += comb(K - 1, m)
    # Pr(|standardized| < 1/2) tends to 0; the normal value is 0.383
    assert F(inside, 2**K) < F(1, 100)


def test_wrong_scale_formula_matches_enumeration():
    K = 4
    w = [[F(int(i == s)) for s in range(K)] for i in range(K)] + [[F(0)] * K for _ in range(2)]
    pop = Pop([F(1, 2)] * K, w, lambda i, z: F(int(i == 0 and z[0])))
    for z, _ in pop.law:
        m = sum(z[1:])
        assert pop.tau_tilde(z) - pop.tau() == F(2, K) * (
            (z[0] - F(1, 2)) * (1 - F(1, K)) - (m - F(K - 1, 2)) / K)


# --- Assumption 4, Theorem 2, Online Appendix 6 ------------------------------------------------


def test_assumption4_printed_forces_constant_outcomes():
    """Union-find over the equalities of the printed assumption joins every assignment."""
    for i, skip_same in product(range(3), (False, True)):
        parent = {z: z for z in product((0, 1), repeat=3)}

        def find(z):
            while parent[z] != z:
                z = parent[z]
            return z

        for z in list(parent):
            for s, t in product(range(3), repeat=2):
                if z[s] and DIST[s][i] <= DIST[t][i] and not (skip_same and s == t):
                    up = tuple(1 if v == t else x for v, x in enumerate(z))
                    parent[find(up)] = find(z)
                    parent[find(clear(z, t))] = find(z)
        classes = {find(z) for z in parent}
        assert (len(classes) == 1) == (not skip_same)


def nearest(i, s, z):
    return z[s] and all(DIST[s][i] <= DIST[t][i] for t in range(3) if z[t])


def none_near(i, z, d0=1):
    return all(not z[t] for t in range(3) if DIST[t][i] <= d0)


def test_thm2_identification_with_ties():
    rng = random.Random(5)
    # nearest-only outcomes, no effect beyond d0; individual 1 has two locations tied at distance 1
    base = [F(rng.randint(-5, 5)) for _ in range(3)]
    eff = [[F(rng.randint(-5, 5)) if d <= 1 else F(0) for d in (0, 1, 3)] for _ in range(3)]

    def y(i, z):
        real = [DIST[s][i] for s in range(3) if z[s]]
        return base[i] + (eff[i][{0: 0, 1: 1, 3: 2}[min(real)]] if real else 0)

    pop = Pop(PI, weights(rng), y)
    total = F(0)
    for s, i in pop.cells():
        m1 = pop.E(lambda z: y(i, z) * bool(nearest(i, s, z))) / pop.Pr(lambda z: nearest(i, s, z))
        m0 = pop.E(lambda z: y(i, z) * none_near(i, z)) / pop.Pr(lambda z: none_near(i, z))
        assert m1 == y(i, single(3, s)) and m0 == y(i, (0, 0, 0))
        total += pop.pi[s] * pop.w[i][s] * (m1 - m0)
    assert total / pop.W == pop.tau()


def test_strict_none_near_event():
    # one location at distance d0 = 1, effect 1, pi = 1/2: the strict event always occurs
    law, dist, d0 = [(0, F(1, 2)), (1, F(1, 2))], 1, 1
    event = [(z, p) for z, p in law if not (dist < d0 and z)]
    assert sum(p for _, p in event) == 1
    assert sum(p * z for z, p in event) == F(1, 2)


def test_appendix6_conditional_probabilities():
    pop = Pop(PI, weights(random.Random(0)), lambda i, z: F(0))
    q = [1 - p for p in PI]
    wrong_s = wrong_0 = 0
    for i, s in product(range(3), repeat=2):
        closer = [t for t in range(3) if DIST[t][i] < DIST[s][i]]
        cond_s = pop.Pr(lambda z: nearest(i, s, z)) / PI[s]
        assert cond_s == prod((q[t] for t in closer), start=F(1))
        wrong_s += cond_s != q[s] ** len(closer)
        cond_0 = pop.Pr(lambda z: not z[s] and none_near(i, z)) / q[s]
        assert cond_0 == prod((q[t] for t in range(3) if t != s and DIST[t][i] <= 1), start=F(1))
        # the exponent as printed depends on s; repaired, 1/(1 - pi_s) needs s within d0
        wrong_0 += cond_0 != prod((x if DIST[s][i] <= 1 else 1 for x in q), start=F(1)) / q[s]
        repaired = prod((q[t] for t in range(3) if DIST[t][i] <= 1), start=F(1)) / q[s]
        assert (cond_0 == repaired) == (DIST[s][i] <= 1)
    assert wrong_s and wrong_0


# --- Section 4.1 -------------------------------------------------------------------------------


def test_type_mean():
    types = [0, 0, 0, 1, 1, 2]
    p_of = {0: F(1, 2), 1: F(1, 3), 2: F(0)}
    pi = [p_of[t] for t in types]
    law = [(z, prod((p if t else 1 - p for p, t in zip(pi, z)), start=F(1)))
           for z in product((0, 1), repeat=6)]

    def hat(z, s, printed=False):
        same = [t for t in range(6) if types[t] == types[s]]
        return F(sum(z[s] if printed else z[t] for t in same), len(same))

    cand = [s for s in range(6) if pi[s] > 0]
    assert all(hat(z, s, printed=True) == z[s] for z, _ in law for s in range(6))
    for s in range(6):
        n = types.count(types[s])
        assert sum(p * hat(z, s) for z, p in law) == pi[s]
        assert sum(p * (hat(z, s) - pi[s]) ** 2 for z, p in law) == pi[s] * (1 - pi[s]) / n
        # Assumption 6(iii) needs clipping: pi_hat = 1 has positive probability
        assert sum(p for z, p in law if hat(z, s) == 1) == pi[s] ** n
    total = sum(p * sum((hat(z, s) - pi[s]) ** 2 for s in cand) for z, p in law)
    assert total <= F(2, 4)  # two types in the candidate set
    assert sum(p for z, p in law if hat(z, 5) == 0) == 1
    c = F(1, 4)  # pi_s <= 1 - c
    assert all(abs(min(hat(z, s), 1 - c) - pi[s]) <= abs(hat(z, s) - pi[s])
               for z, _ in law for s in range(6))


def test_thm3_needs_pi_hat_constant_within_types():
    """pi = 1/2, one type, h = +-1, pi_hat_s = 1/2 + h_s/m with |S| = m^3, mu_hat = mu = 0."""
    ratios = []
    for m in (10, 100, 1000):
        size, d = m**3, F(1, m)
        g = {h: (F(1, 2) + h * d) / (F(1, 2) - h * d) for h in (1, -1)}
        # expectation of the numerator sum_s (1{s in S} - g_h 1{s not in S}) h, over |S|/2
        bias = sum(F(size, 2) * h * (F(1, 2) - F(1, 2) * g[h]) for h in g) / F(size, 2)
        sd2 = F(4, size)  # variance of the infeasible estimator with expected denominator
        assert bias < 0
        ratios.append(float(bias**2 / sd2) / m)  # squared bias over variance grows like 4 m
    assert ratios[-1] == pytest.approx(4, rel=0.01)


def test_mean_of_epsilon_can_be_nonzero():
    # one individual, one location at distance 2 > d0 = 1 with weight 1, Y = 1{s in S}, pi = 1/2
    p = F(1, 2)
    eps = {1: (1 / p) * (1 - p), 0: (1 / p) * (-p / (1 - p)) * (0 - p)}
    assert p * eps[1] + (1 - p) * eps[0] == 1


# --- Online Appendix 2: Conley-type standard errors --------------------------------------------


def town(a2, k1, k2):
    """n Var(beta_tilde) and the probability limit of the design-based Conley estimator."""
    r, loc, a, near = [1, 2, 3, 4], [F(3, 2), F(7, 2)], [0, a2, 1, 0], [0, 0, 1, 1]
    scale = {F(1, 2): F(1), F(3, 2): F(1, 10)}

    def y(i, z):
        return sum(scale.get(abs(r[i] - s), F(0)) * a[i] for s, t in zip(loc, z) if t)

    law = list(product((0, 1), repeat=2))
    b0 = sum(y(i, z) for z in law for i in range(4) if not z[near[i]]) / F(8)
    b01 = sum(y(i, z) for z in law for i in range(4) if z[near[i]]) / F(8)
    dev = [sum((y(i, z) - b01) if z[near[i]] else -(y(i, z) - b0) for i in range(4)) / 2
           for z in law]
    assert sum(dev) == 0
    n_var = 4 * sum(x * x for x in dev) / 4
    kernel = {0: F(1), 1: k1, 2: k2, 3: F(0)}
    plim = F(0)
    for z in law:
        res = [(z[near[i]] - F(1, 2)) * (y(i, z) - (b01 if z[near[i]] else b0)) for i in range(4)]
        plim += sum(kernel[abs(i - j)] * res[i] * res[j] for i in range(4) for j in range(4)) / 4
    return n_var, 4 * plim


def test_conley_rectangular_kernel_equality():
    for a2 in (F(-3), F(-1), F(0), F(1, 2), F(1), F(2)):
        n_var, rect = town(a2, F(1), F(1))
        _, tri = town(a2, F(2, 3), F(1, 3))
        assert n_var == (123 - 238 * a2 + 123 * a2**2) / 800
        assert rect == (49 - 144 * a2 + 49 * a2**2) / 400
        assert tri == (1159 - 1394 * a2 + 1159 * a2**2) / 4800
        assert n_var - rect == (1 + a2) ** 2 / 32  # equal at a2 = -1, not at a2 = 1
        assert tri > n_var
    assert town(F(1), F(1), F(1)) == (F(1, 100), F(-23, 200))
