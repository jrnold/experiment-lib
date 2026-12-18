"""Exact-enumeration checks mirroring Lean M16 (``ExposureMapping.lean``, ``ExposureHajek.lean``,
``AronowSamii.lean``, ``AronowSamiiSim.lean``): Aronow & Samii (2017), "Estimating average
causal effects under general interference", arXiv:1305.6156.

Designs are enumerated in full, so every expectation, variance and covariance is exact
(``fractions.Fraction``). The exposure mapping is the paper's four-level network mapping
(direct and indirect, isolated direct, indirect, control). Several designs have zero joint
exposure probabilities, so the Young corrections of §5 are exercised. See
``docs/notes/aronow-samii-proof-check.md``.
"""

import itertools
import math
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------------------------
# designs, exposure mappings, outcomes


def bernoulli_design(n, p):
    out = []
    for z in itertools.product([0, 1], repeat=n):
        w = F(1)
        for b in z:
            w *= p if b else 1 - p
        out.append((w, z))
    return out


def complete_design(n, k):
    """Complete randomization: exactly k of n treated, uniformly."""
    zs = [tuple(1 if i in S else 0 for i in range(n)) for S in itertools.combinations(range(n), k)]
    return [(F(1, len(zs)), z) for z in zs]


def cluster_design(labels, p):
    K = max(labels) + 1
    return [(w, tuple(zc[c] for c in labels)) for w, zc in bernoulli_design(K, p)]


def graph_from_edges(n, edges):
    nbrs = [set() for _ in range(n)]
    for i, j in edges:
        nbrs[i].add(j)
        nbrs[j].add(i)
    return [sorted(s) for s in nbrs]


# path 0-1-2-3-4 plus a pendant 5 on 2
G6 = graph_from_edges(6, [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)])
EXPOSURES = ("d11", "d10", "d01", "d00")


def as_mapping(nbrs):
    """A&S's simulation mapping: own treatment x (some treated neighbor)."""

    def f(i, z):
        own = z[i]
        peer = any(z[j] for j in nbrs[i])
        return ("d1" if own else "d0") + ("1" if peer else "0")

    return f


def outcomes(n, seed):
    """Mixed-sign rational potential outcomes y[i][d]."""
    rng = __import__("random").Random(seed)
    return [{d: F(rng.randint(-6, 9), rng.randint(1, 3)) for d in EXPOSURES} for _ in range(n)]


def probs(design, f, n):
    pi = [dict.fromkeys(EXPOSURES, F(0)) for _ in range(n)]
    for w, z in design:
        for i in range(n):
            pi[i][f(i, z)] += w
    return pi


def joint(design, f, n, dk, dl):
    pij = [[F(0)] * n for _ in range(n)]
    for w, z in design:
        e = [f(i, z) for i in range(n)]
        for i in range(n):
            if e[i] == dk:
                for j in range(n):
                    if e[j] == dl:
                        pij[i][j] += w
    return pij


def E(design, stat):
    return sum(w * stat(z) for w, z in design)


def var(design, stat):
    m = E(design, stat)
    return E(design, lambda z: (stat(z) - m) ** 2)


def cov(design, s, t):
    ms, mt = E(design, s), E(design, t)
    return E(design, lambda z: (s(z) - ms) * (t(z) - mt))


def div(a, b):
    return F(0) if b == 0 else a / b


# ---------------------------------------------------------------------------------------------
# estimators (Causalean / Lean definitions, with Lean's x/0 = 0)


class Setup:
    def __init__(self, design, f, n, y):
        self.design, self.f, self.n, self.y = design, f, n, y
        self.pi = probs(design, f, n)
        self._joint = {}

    def J(self, dk, dl):
        if (dk, dl) not in self._joint:
            self._joint[(dk, dl)] = joint(self.design, self.f, self.n, dk, dl)
        return self._joint[(dk, dl)]

    def ind(self, i, d, z):
        return 1 if self.f(i, z) == d else 0

    def Y(self, i, z):
        return self.y[i][self.f(i, z)]

    def total(self, d):
        return lambda z: sum(
            div(self.ind(i, d, z) * self.Y(i, z), self.pi[i][d]) for i in range(self.n)
        )

    def effect(self, dk, dl):
        tk, tl = self.total(dk), self.total(dl)
        return lambda z: (tk(z) - tl(z)) / self.n

    def var_est(self, d):  # htVarEst, eq. (7)
        pi, P = self.pi, self.J(d, d)

        def v(z):
            s = sum(
                self.ind(i, d, z) * (1 - pi[i][d]) * div(self.Y(i, z), pi[i][d]) ** 2
                for i in range(self.n)
            )
            for i in range(self.n):
                for j in range(self.n):
                    if i != j:
                        c = div(P[i][j] - pi[i][d] * pi[j][d], P[i][j])
                        s += (
                            self.ind(i, d, z)
                            * self.ind(j, d, z)
                            * c
                            * div(self.Y(i, z), pi[i][d])
                            * div(self.Y(j, z), pi[j][d])
                        )
            return s

        return v

    def A2(self, d):  # htA2
        pi, P = self.pi, self.J(d, d)

        def a(z):
            s = F(0)
            for i in range(self.n):
                for j in range(self.n):
                    if i != j and P[i][j] == 0:
                        s += div(self.ind(i, d, z) * self.Y(i, z) ** 2, 2 * pi[i][d])
                        s += div(self.ind(j, d, z) * self.Y(j, z) ** 2, 2 * pi[j][d])
            return s

        return a

    def cov_est_A(self, dk, dl):  # htCovEstA, eq. (10)
        pi, P = self.pi, self.J(dk, dl)

        def c(z):
            s = F(0)
            for i in range(self.n):
                for j in range(self.n):
                    if i != j:
                        cf = div(P[i][j] - pi[i][dk] * pi[j][dl], P[i][j])
                        s += (
                            self.ind(i, dk, z)
                            * self.ind(j, dl, z)
                            * cf
                            * div(self.Y(i, z), pi[i][dk])
                            * div(self.Y(j, z), pi[j][dl])
                        )
            for i in range(self.n):
                for j in range(self.n):
                    if P[i][j] == 0:
                        s -= div(self.ind(i, dk, z) * self.Y(i, z) ** 2, 2 * pi[i][dk])
                        s -= div(self.ind(j, dl, z) * self.Y(j, z) ** 2, 2 * pi[j][dl])
            return s

        return c

    def effect_var_est_A(self, dk, dl):  # eq. (11)
        vk, vl, ak, al, c = (
            self.var_est(dk),
            self.var_est(dl),
            self.A2(dk),
            self.A2(dl),
            self.cov_est_A(dk, dl),
        )
        return lambda z: (vk(z) + ak(z) + vl(z) + al(z) - 2 * c(z)) / self.n**2


def setups():
    n = len(G6)
    f = as_mapping(G6)
    return [
        Setup(bernoulli_design(n, F(1, 2)), f, n, outcomes(n, 1)),
        Setup(bernoulli_design(n, F(1, 3)), f, n, outcomes(n, 2)),
        Setup(complete_design(n, 3), f, n, outcomes(n, 3)),
        Setup(cluster_design([0, 0, 1, 1, 2, 2], F(1, 2)), f, n, outcomes(n, 4)),
    ]


def positive(S, *ds):
    return all(S.pi[i][d] > 0 for i in range(S.n) for d in ds)


PAIRS = [("d11", "d00"), ("d10", "d00"), ("d01", "d00"), ("d11", "d10")]


# ---------------------------------------------------------------------------------------------
# §4: Lemma 4.1, Proposition 4.2


@pytest.mark.parametrize("k", range(4))
def test_lemma_4_1(k):
    S = setups()[k]
    for d in EXPOSURES:
        if not positive(S, d):
            continue
        assert E(S.design, S.total(d)) == sum(S.y[i][d] for i in range(S.n))
        pi, P = S.pi, S.J(d, d)
        v = sum(pi[i][d] * (1 - pi[i][d]) * (S.y[i][d] / pi[i][d]) ** 2 for i in range(S.n))
        v += sum(
            (P[i][j] - pi[i][d] * pi[j][d]) * S.y[i][d] / pi[i][d] * S.y[j][d] / pi[j][d]
            for i in range(S.n)
            for j in range(S.n)
            if i != j
        )
        assert var(S.design, S.total(d)) == v


@pytest.mark.parametrize("k", range(4))
def test_prop_4_2(k):
    S = setups()[k]
    for dk, dl in PAIRS:
        if not positive(S, dk, dl):
            continue
        tau = sum(S.y[i][dk] - S.y[i][dl] for i in range(S.n)) / S.n
        assert E(S.design, S.effect(dk, dl)) == tau
        tk, tl = S.total(dk), S.total(dl)
        C = cov(S.design, tk, tl)
        pi, P = S.pi, S.J(dk, dl)
        c6 = sum(
            S.y[i][dk] / pi[i][dk] * S.y[j][dl] / pi[j][dl] * (P[i][j] - pi[i][dk] * pi[j][dl])
            for i in range(S.n)
            for j in range(S.n)
            if i != j
        ) - sum(S.y[i][dk] * S.y[i][dl] for i in range(S.n))
        assert c6 == C  # eq. (6)
        assert (
            var(S.design, S.effect(dk, dl))
            == (var(S.design, tk) + var(S.design, tl) - 2 * C) / S.n**2
        )  # eq. (5)


# ---------------------------------------------------------------------------------------------
# §5: exact biases (E_htVarEst_add_htA2, E_htCovEstA, E_htEffectVarEstA)


def young_bias_var(S, d):
    P = S.J(d, d)
    return sum(
        (S.y[i][d] + S.y[j][d]) ** 2 / 2
        for i in range(S.n)
        for j in range(S.n)
        if i != j and P[i][j] == 0
    )


def young_bias_cov(S, dk, dl):
    P = S.J(dk, dl)
    return sum(
        (S.y[i][dk] - S.y[j][dl]) ** 2 / 2 for i in range(S.n) for j in range(S.n) if P[i][j] == 0
    )


@pytest.mark.parametrize("k", range(4))
def test_var_est_exact_bias(k):
    S = setups()[k]
    for d in EXPOSURES:
        if not positive(S, d):
            continue
        V = var(S.design, S.total(d))
        P = S.J(d, d)
        A = sum(
            S.y[i][d] * S.y[j][d] for i in range(S.n) for j in range(S.n) if i != j and P[i][j] == 0
        )
        assert E(S.design, S.var_est(d)) == V + A  # Proposition 5.1
        lhs = E(S.design, lambda z: S.var_est(d)(z) + S.A2(d)(z))
        assert lhs == V + young_bias_var(S, d)  # E_htVarEst_add_htA2
        assert lhs >= V  # Proposition 5.2


def test_some_zero_joint_pairs_are_exercised():
    """The designs really do have zero pairs, off the diagonal, for same and cross exposures."""
    same = cross = 0
    for S in setups():
        for d in EXPOSURES:
            P = S.J(d, d)
            same += sum(1 for i in range(S.n) for j in range(S.n) if i != j and P[i][j] == 0)
        for dk, dl in PAIRS:
            P = S.J(dk, dl)
            cross += sum(1 for i in range(S.n) for j in range(S.n) if i != j and P[i][j] == 0)
    assert same > 0 and cross > 0


@pytest.mark.parametrize("k", range(4))
def test_cov_est_exact_bias(k):
    S = setups()[k]
    for dk, dl in PAIRS:
        if not positive(S, dk, dl):
            continue
        C = cov(S.design, S.total(dk), S.total(dl))
        e = E(S.design, S.cov_est_A(dk, dl))
        assert e == C - young_bias_cov(S, dk, dl)  # E_htCovEstA
        assert e <= C  # Proposition 5.5


@pytest.mark.parametrize("k", range(4))
def test_effect_var_est_exact_bias(k):
    S = setups()[k]
    for dk, dl in PAIRS:
        if not positive(S, dk, dl):
            continue
        V = var(S.design, S.effect(dk, dl))
        e = E(S.design, S.effect_var_est_A(dk, dl))
        bias = (
            young_bias_var(S, dk) + young_bias_var(S, dl) + 2 * young_bias_cov(S, dk, dl)
        ) / S.n**2
        assert e == V + bias  # E_htEffectVarEstA
        assert e >= V  # Proposition 5.6


def test_no_effect_not_enough_for_cov_A():
    """htCovEstA_noEffect_biased: two units on one fair coin, y1 = 1, y2 = 2 for both exposures."""
    design = [(F(1, 2), (0, 0)), (F(1, 2), (1, 1))]

    def f(i, z):
        return "d11" if z[i] else "d00"

    y = [dict.fromkeys(EXPOSURES, F(1)), dict.fromkeys(EXPOSURES, F(2))]
    S = Setup(design, f, 2, y)
    C = cov(design, S.total("d11"), S.total("d00"))
    assert E(design, S.cov_est_A("d11", "d00")) == C - 1


# ---------------------------------------------------------------------------------------------
# §8: Proposition 8.1 (misspecification); bridges to Ugander and Leung


def test_prop_8_1_misspecified():
    n = len(G6)
    f = as_mapping(G6)
    design = bernoulli_design(n, F(1, 2))
    rng = __import__("random").Random(7)
    yr = {z: [F(rng.randint(-5, 5)) for _ in range(n)] for _, z in design}  # arbitrary y^r_i(z)
    pi = probs(design, f, n)
    for d in EXPOSURES:
        est = lambda z: sum(div((f(i, z) == d) * yr[z][i], pi[i][d]) for i in range(n))  # noqa: E731
        target = sum(
            div(w, pi[i][d]) * yr[z][i] for i in range(n) for w, z in design if f(i, z) == d
        )
        assert E(design, est) == target
        for i in range(n):
            assert (
                sum(div(w, pi[i][d]) for w, z in design if f(i, z) == d) == 1
            )  # sum_misspecWeight


def test_ugander_full_exposure_is_as_contrast():
    """htExp_eq_htEffectObs: full neighborhood exposure = A&S contrast with condExpo."""
    labels = [0, 0, 1, 1, 2, 2]
    design = cluster_design(labels, F(1, 2))
    n = len(G6)

    def full(x, i, z):
        return z[i] == x and all(z[j] == x for j in G6[i])

    def cond(i, z):
        return "d11" if full(1, i, z) else "d00" if full(0, i, z) else "none"

    rng = __import__("random").Random(3)
    mu = {z: [F(rng.randint(-4, 4)) for _ in range(n)] for _, z in design}
    pi1 = [sum(w for w, z in design if full(1, i, z)) for i in range(n)]
    pi0 = [sum(w for w, z in design if full(0, i, z)) for i in range(n)]
    pic = [
        dict(
            zip(
                ("d11", "d00"),
                (sum(w for w, z in design if cond(i, z) == d) for d in ("d11", "d00")),
                strict=True,
            )
        )
        for i in range(n)
    ]
    for _, z in design:
        ht = (
            sum(
                (F(int(full(1, i, z))) / pi1[i] - F(int(full(0, i, z))) / pi0[i]) * mu[z][i]
                for i in range(n)
            )
            / n
        )
        tk = sum(div((cond(i, z) == "d11") * mu[z][i], pic[i]["d11"]) for i in range(n))
        tl = sum(div((cond(i, z) == "d00") * mu[z][i], pic[i]["d00"]) for i in range(n))
        assert ht == (tk - tl) / n


def test_leung_expHat_is_as_contrast():
    """expHat_eq_htEffectObs with Gamma_i = clusters meeting the closed neighborhood."""
    labels = [0, 0, 1, 1, 2, 2]
    p = F(1, 3)
    n = len(G6)
    gam = [{labels[i]} | {labels[j] for j in G6[i]} for i in range(n)]
    rng = __import__("random").Random(5)
    for zc in itertools.product([0, 1], repeat=3):
        mu = [F(rng.randint(-4, 4)) for _ in range(n)]
        T1 = [int(all(zc[c] for c in gam[i])) for i in range(n)]
        T0 = [int(not any(zc[c] for c in gam[i])) for i in range(n)]
        exp_hat = (
            sum(
                (T1[i] / p ** len(gam[i]) - T0[i] / (1 - p) ** len(gam[i])) * mu[i]
                for i in range(n)
            )
            / n
        )
        # A&S side: exposure probabilities computed from the design itself
        design = bernoulli_design(3, p)
        pt = [sum(w for w, c in design if all(c[x] for x in gam[i])) for i in range(n)]
        pc = [sum(w for w, c in design if not any(c[x] for x in gam[i])) for i in range(n)]
        tk = sum(div(T1[i] * mu[i], pt[i]) for i in range(n))
        tl = sum(div(T0[i] * mu[i], pc[i]) for i in range(n))
        assert exp_hat == (tk - tl) / n


# ---------------------------------------------------------------------------------------------
# §4, Proposition 4.1: simulated exposure probabilities


def sim_expectation(design, events, y, R):
    """E over the experiment and R iid replicates of sum_i 1(D_i=d) y_i (R+1)/(X_i+1)."""
    tot = F(0)
    for draws in itertools.product(design, repeat=R + 1):
        w = math.prod((d[0] for d in draws), start=F(1))
        z0 = draws[0][1]
        est = F(0)
        for i, ev in enumerate(events):
            if ev(z0):
                X = sum(1 for d in draws[1:] if ev(d[1]))
                est += y[i] * F(R + 1, X + 1)
        tot += w * est
    return tot


def test_prop_4_1_expectation_and_counterexample():
    """E_htTotalSim and prop_4_1_counterexample: uniform on 4 assignments, pi = (1/2, 3/4)."""
    design = [(F(1, 4), w) for w in range(4)]
    events = [lambda w: w < 2, lambda w: w < 3]
    pi = [F(1, 2), F(3, 4)]
    y = [F(1), F(-1, 2)]
    yT = sum(y)
    for R in range(4):
        e = sim_expectation(design, events, y, R)
        assert e == sum(y[i] * (1 - (1 - pi[i]) ** (R + 1)) for i in range(2))
        rel = abs((e - yT) / yT)
        assert rel == 2 * F(1, 2) ** (R + 1) - F(1, 4) ** (R + 1)
        assert rel > (1 - min(pi)) ** (R + 1)  # the published bound fails


def test_prop_4_1_corrected_nonnegative():
    design = [(F(1, 6), w) for w in range(6)]
    events = [lambda w: w < 1, lambda w: w < 3, lambda w: w < 5]
    pi = [F(1, 6), F(1, 2), F(5, 6)]
    for y in ([F(1), F(2), F(3)], [F(-1), F(0), F(-4)]):
        yT = sum(y)
        for R in range(3):
            e = sim_expectation(design, events, y, R)
            assert e == sum(y[i] * (1 - (1 - pi[i]) ** (R + 1)) for i in range(3))
            assert abs((e - yT) / yT) <= (1 - min(pi)) ** (R + 1)


def test_prop_4_1_replicate_count():
    """The paper's example: b = .005, pi0 = .0005 needs R >= 10,593."""
    R = math.log(0.005) / math.log(1 - 0.0005) - 1
    assert math.ceil(R) == 10593


# ---------------------------------------------------------------------------------------------
# §7: Hajek and difference estimators


def hajek(S, d):
    tot, W = (
        S.total(d),
        lambda z: sum(div(S.ind(i, d, z), S.pi[i][d]) for i in range(S.n)),
    )
    return (lambda z: div(tot(z), W(z))), W


@pytest.mark.parametrize("k", range(4))
def test_hajek_bias_identity_and_hartley(k):
    S = setups()[k]
    for d in EXPOSURES:
        if not positive(S, d):
            continue
        h, W = hajek(S, d)
        assert E(S.design, W) == S.n  # E_htWeight
        for _, z in S.design:
            assert S.total(d)(z) == h(z) * W(z)  # htTotal_eq_hajekMean_mul
        mu = sum(S.y[i][d] for i in range(S.n)) / S.n
        Wbar = lambda z: W(z) / S.n  # noqa: E731
        bias = E(S.design, h) - mu
        assert bias == -cov(S.design, h, Wbar)  # hajekMean_bias
        assert bias**2 <= var(S.design, Wbar) * var(S.design, h)  # Hartley-Ross


@pytest.mark.parametrize("k", range(4))
def test_hajek_location_invariance_and_wls(k):
    S = setups()[k]
    c = F(7, 2)
    shifted = Setup(S.design, S.f, S.n, [{d: v + c for d, v in yi.items()} for yi in S.y])
    for d in EXPOSURES:
        if not positive(S, d):
            continue
        h, W = hajek(S, d)
        hs, _ = hajek(shifted, d)
        for _, z in S.design:
            ht_shift = shifted.total(d)(z) / S.n - S.total(d)(z) / S.n
            assert ht_shift == c * W(z) / S.n  # htMean_add_const
            if W(z) == 0:
                continue
            assert hs(z) == h(z) + c  # hajekMean_add_const

            def wss(m, d=d, z=z):
                return sum(
                    div(S.ind(i, d, z), S.pi[i][d]) * (S.Y(i, z) - m) ** 2 for i in range(S.n)
                )

            for m in (h(z) - 1, h(z) + F(1, 3), F(0)):
                assert wss(m) == wss(h(z)) + (h(z) - m) ** 2 * W(z)  # hajekMean_wls


@pytest.mark.parametrize("k", range(4))
def test_difference_estimator(k):
    S = setups()[k]
    g = [{d: F((i * 3 + len(d)) % 5 - 2) for d in EXPOSURES} for i in range(S.n)]
    resid = Setup(
        S.design,
        S.f,
        S.n,
        [{d: S.y[i][d] - g[i][d] for d in EXPOSURES} for i in range(S.n)],
    )
    gS = Setup(S.design, S.f, S.n, g)
    for d in EXPOSURES:
        if not positive(S, d):
            continue
        G = sum(g[i][d] for i in range(S.n))
        diff = lambda z: S.total(d)(z) - gS.total(d)(z) + G  # noqa: E731
        for _, z in S.design:
            assert diff(z) == resid.total(d)(z) + G  # eq. (13)
        assert E(S.design, diff) == sum(S.y[i][d] for i in range(S.n))  # E_diffTotal
        assert var(S.design, diff) == var(S.design, resid.total(d))  # Var_diffTotal
        e = E(S.design, lambda z: resid.var_est(d)(z) + resid.A2(d)(z))
        assert e >= var(S.design, diff)  # E_resid_varEst_ge


# ---------------------------------------------------------------------------------------------
# Reviewer additions: guards against vacuous skips, and Lean theorems with no direct mirror


def test_positivity_guards_do_not_skip_everything():
    """Most tests skip an exposure with a zero marginal probability (Lean hypotheses `hpos`).
    Make sure that does not silently skip (almost) everything."""
    singles = sum(positive(S, d) for S in setups() for d in EXPOSURES)
    pairs = sum(positive(S, dk, dl) for S in setups() for dk, dl in PAIRS)
    assert singles >= 12 and pairs >= 10


def own_treatment_setup(n, y):
    """Independent fair coins, exposure = own treatment: every off-diagonal cross probability
    pi_ij(d11, d00) = 1/4 is positive."""
    return Setup(bernoulli_design(n, F(1, 2)), lambda i, z: "d11" if z[i] else "d00", n, y)


def cov_est_eq8(S, dk, dl):
    """Eq. (8) (Causalean `htCovEst`): needs pi_ij(d_k, d_l) > 0 for i != j."""
    pi, P = S.pi, S.J(dk, dl)

    def c(z):
        s = F(0)
        for i in range(S.n):
            for j in range(S.n):
                if i != j:
                    s += (
                        S.ind(i, dk, z)
                        * S.ind(j, dl, z)
                        * div(P[i][j] - pi[i][dk] * pi[j][dl], P[i][j])
                        * div(S.Y(i, z), pi[i][dk])
                        * div(S.Y(j, z), pi[j][dl])
                    )
        for i in range(S.n):
            s -= div(S.ind(i, dk, z) * S.Y(i, z) ** 2, 2 * pi[i][dk])
            s -= div(S.ind(i, dl, z) * S.Y(i, z) ** 2, 2 * pi[i][dl])
        return s

    return c


def test_prop_5_4_is_iff_and_bias_is_exact():
    """htCovEstA_eq_htCovEst, E_htCovEst_eq_iff: with positive off-diagonal cross probabilities
    eq. (8) is eq. (10), and it is unbiased iff y_i(d_k) = y_i(d_l) for every unit. In general
    Cov - E = sum_i (y_i(d_k) - y_i(d_l))^2 / 2."""
    n = 3
    cases = [
        (
            [
                dict(d11=F(1), d00=F(1)),
                dict(d11=F(-2), d00=F(-2)),
                dict(d11=F(3), d00=F(3)),
            ],
            True,
        ),
        (
            [
                dict(d11=F(1), d00=F(1)),
                dict(d11=F(-2), d00=F(-2)),
                dict(d11=F(3), d00=F(4)),
            ],
            False,
        ),
        (
            [
                dict(d11=F(2), d00=F(-1)),
                dict(d11=F(0), d00=F(5)),
                dict(d11=F(3), d00=F(3)),
            ],
            False,
        ),
    ]
    for y, no_effect in cases:
        y = [{**dict.fromkeys(EXPOSURES, F(0)), **yi} for yi in y]
        S = own_treatment_setup(n, y)
        P = S.J("d11", "d00")
        assert all(P[i][j] > 0 for i in range(n) for j in range(n) if i != j)
        c8, c10 = cov_est_eq8(S, "d11", "d00"), S.cov_est_A("d11", "d00")
        assert all(c8(z) == c10(z) for _, z in S.design)
        C = cov(S.design, S.total("d11"), S.total("d00"))
        gap = C - E(S.design, c8)
        assert gap == sum((yi["d11"] - yi["d00"]) ** 2 / 2 for yi in y)
        assert (gap == 0) == no_effect


def test_expected_young_correction():
    """E_htA2: E A2(d) = sum over zero pairs i != j of (y_i(d)^2 + y_j(d)^2)/2."""
    for S in setups():
        for d in EXPOSURES:
            if not positive(S, d):
                continue
            P = S.J(d, d)
            expected = sum(
                (S.y[i][d] ** 2 + S.y[j][d] ** 2) / 2
                for i in range(S.n)
                for j in range(S.n)
                if i != j and P[i][j] == 0
            )
            assert E(S.design, S.A2(d)) == expected


@pytest.mark.parametrize("k", range(4))
def test_difference_contrast_and_shift(k):
    """E_diffEffect, E_resid_effectVarEst_ge, diffTotal_shift."""
    S = setups()[k]
    g = [{d: F((i * 3 + len(d)) % 5 - 2) for d in EXPOSURES} for i in range(S.n)]
    resid = Setup(
        S.design,
        S.f,
        S.n,
        [{d: S.y[i][d] - g[i][d] for d in EXPOSURES} for i in range(S.n)],
    )
    c = F(5, 3)
    shifted_y = Setup(
        S.design, S.f, S.n, [{d: S.y[i][d] + c for d in EXPOSURES} for i in range(S.n)]
    )
    gS = Setup(S.design, S.f, S.n, g)
    shifted_g = Setup(S.design, S.f, S.n, [{d: g[i][d] + c for d in EXPOSURES} for i in range(S.n)])

    def diff(Sy, Sg, d, z):  # eq. (12): y_hat_T(d) - g_hat_T(d) + sum_i g_i(d)
        return Sy.total(d)(z) - Sg.total(d)(z) + sum(Sg.y[i][d] for i in range(S.n))

    for dk, dl in PAIRS:
        if not positive(S, dk, dl):
            continue
        Gk = sum(g[i][dk] for i in range(S.n))
        Gl = sum(g[i][dl] for i in range(S.n))
        res_k, res_l = resid.total(dk), resid.total(dl)
        diff_eff = lambda z: (res_k(z) + Gk - res_l(z) - Gl) / S.n  # noqa: E731
        tau = sum(S.y[i][dk] - S.y[i][dl] for i in range(S.n)) / S.n
        assert E(S.design, diff_eff) == tau
        assert var(S.design, diff_eff) == var(S.design, resid.effect(dk, dl))
        assert E(S.design, resid.effect_var_est_A(dk, dl)) >= var(S.design, diff_eff)
        for _, z in S.design:
            # diffTotal_shift: shifting y and g by c shifts the estimate by N c
            for d in (dk, dl):
                assert diff(shifted_y, shifted_g, d, z) == diff(S, gS, d, z) + S.n * c


# ---------------------------------------------------------------------------------------------
# §6.2: Condition 5 as printed admits a design where Proposition 6.2 fails


def block_design_moments(N, m):
    """N units; the first m share one fair coin, the rest are independent fair coins.
    Exposure = own treatment, y_i(1) = y_i(0) = 1 (tau = 0).
    Returns the exact law of tau_hat as {value: prob} and the exact Var."""
    law = {}
    k = N - m
    for W in (0, 1):
        for S in range(k + 1):
            pr = F(1, 2) * F(math.comb(k, S), 2**k)
            # (1/N) sum_i (2 z_i - 2 (1 - z_i)) = (2/N) sum_i (2 z_i - 1)
            val = F(2, N) * ((2 * S - k) + m * (2 * W - 1))
            law[val] = law.get(val, 0) + pr
    mean = sum(p * v for v, p in law.items())
    V = sum(p * (v - mean) ** 2 for v, p in law.items())
    return law, V


def test_block_design_variance_estimator_is_exact():
    """On a small block design the conservative estimator (eq. (11)) equals Var at every draw."""
    N, m = 7, 3
    labels = [0] * m + list(range(1, N - m + 1))
    design = cluster_design(labels, F(1, 2))

    def f(i, z):
        return "d11" if z[i] else "d00"

    y = [dict.fromkeys(EXPOSURES, F(1)) for _ in range(N)]
    S = Setup(design, f, N, y)
    V = var(design, S.effect("d11", "d00"))
    assert F(4) * (N + m * (m - 1)) / N**2 == V
    est = S.effect_var_est_A("d11", "d00")
    assert all(est(z) == V for _, z in design)
    _, V2 = block_design_moments(N, m)
    assert V2 == V


def test_literal_condition_5_counterexample_coverage():
    """With a block of m = sqrt(N) units on one coin, N Var -> 8 and the variance estimator is
    exact, but the Wald interval at z = 0.6745 (nominal 50%) covers tau = 0 about 45.6% of the
    time. The block has dependency degree sqrt(N), so the intended Condition 5 fails; the printed
    one holds with h = identity."""
    N, m = 400, 20
    law, V = block_design_moments(N, m)
    assert F(4) * (N + m * (m - 1)) / N == N * V and float(N * V) == 7.8
    z = 0.6744897501960817
    sd = math.sqrt(float(V))
    coverage = sum(float(p) for v, p in law.items() if abs(float(v)) <= z * sd)
    assert coverage < 0.47
    # limit: (G + R)/sqrt(2), G standard normal, R = +-1
    Phi = lambda x: 0.5 * (1 + math.erf(x / math.sqrt(2)))  # noqa: E731
    limit = Phi(z * math.sqrt(2) - 1) - Phi(-z * math.sqrt(2) - 1)
    assert abs(limit - 0.4563) < 1e-3
    assert abs(coverage - limit) < 0.02


# ---------------------------------------------------------------------------------------------
# Proposition 6.2, repaired (``WaldInterval.lean``, ``WitnessWald.lean``; JRN-749)


def vhat_pair(S, dk, dl):
    """Lean's ``vhatPair``: the terms of N² V̂ that involve units i and j."""
    pi, Pk, Pl, Pc = S.pi, S.J(dk, dk), S.J(dl, dl), S.J(dk, dl)

    def u(i, d, z):
        return div(S.Y(i, z), pi[i][d])

    def diag(d, i, z):
        return S.ind(i, d, z) * (1 - pi[i][d]) * u(i, d, z) ** 2

    def pair(P, d, i, j, z):
        c = div(P[i][j] - pi[i][d] * pi[j][d], P[i][j])
        return S.ind(i, d, z) * S.ind(j, d, z) * c * u(i, d, z) * u(j, d, z)

    def a2(P, d, i, j, z):
        if P[i][j] != 0:
            return F(0)
        return div(S.ind(i, d, z) * S.Y(i, z) ** 2, 2 * pi[i][d]) + div(
            S.ind(j, d, z) * S.Y(j, z) ** 2, 2 * pi[j][d]
        )

    def cross(i, j, z):
        c = div(Pc[i][j] - pi[i][dk] * pi[j][dl], Pc[i][j])
        return S.ind(i, dk, z) * S.ind(j, dl, z) * c * u(i, dk, z) * u(j, dl, z)

    def young(i, j, z):
        if Pc[i][j] != 0:
            return F(0)
        return div(S.ind(i, dk, z) * S.Y(i, z) ** 2, 2 * pi[i][dk]) + div(
            S.ind(j, dl, z) * S.Y(j, z) ** 2, 2 * pi[j][dl]
        )

    def a(i, j, z):
        if i == j:
            base = diag(dk, i, z) + diag(dl, i, z)
        else:
            base = (
                pair(Pk, dk, i, j, z)
                + a2(Pk, dk, i, j, z)
                + pair(Pl, dl, i, j, z)
                + a2(Pl, dl, i, j, z)
                - 2 * cross(i, j, z)
            )
        return base + 2 * young(i, j, z)

    return a


def pair_bound(S, dk, dl):
    """``8 * pairBound c1 c2 c3`` with the smallest admissible constants."""
    c1 = max(abs(S.y[i][d]) for i in range(S.n) for d in EXPOSURES)
    c2 = max(abs(div(1, S.pi[i][d])) for i in range(S.n) for d in EXPOSURES)
    c3 = max(
        abs(div(1, P[i][j]))
        for P in (S.J(dk, dk), S.J(dl, dl), S.J(dk, dl))
        for i in range(S.n)
        for j in range(S.n)
    )
    return 8 * (c3 * (c1 * c2) ** 2 + (c1 * c2) ** 2 + c1**2 * c2)


def dep_graph(nbrs):
    """Exposures under ``as_mapping`` depend on closed neighbourhoods; under independent unit
    or cluster coins, units whose closed neighbourhoods are disjoint have independent exposures."""
    n = len(nbrs)
    closed = [set(nbrs[i]) | {i} for i in range(n)]
    return [[i != j and bool(closed[i] & closed[j]) for j in range(n)] for i in range(n)]


@pytest.mark.parametrize("k", [0, 1])
@pytest.mark.parametrize("dk,dl", PAIRS)
def test_prop_6_2_pair_decomposition_and_bound(k, dk, dl):
    """``sum_vhatPair`` and ``abs_vhatPair_le``: ∑ᵢ∑ⱼ aᵢⱼ = N² V̂, |aᵢⱼ| ≤ 8 T₀."""
    S = setups()[k]
    if not positive(S, dk, dl):
        pytest.skip("a zero marginal probability")
    a, V, T = vhat_pair(S, dk, dl), S.effect_var_est_A(dk, dl), pair_bound(S, dk, dl)
    for _, z in S.design:
        assert sum(a(i, j, z) for i in range(S.n) for j in range(S.n)) == S.n**2 * V(z)
        assert all(abs(a(i, j, z)) <= T for i in range(S.n) for j in range(S.n))


@pytest.mark.parametrize("dk,dl", PAIRS)
def test_prop_6_2_var_bound_and_locality(dk, dl):
    """``vhatPair_eq_zero`` and ``Var_sum_vhatPair_le`` under Bernoulli(1/2) on G6."""
    S = setups()[0]
    h = dep_graph(G6)
    m = max(sum(row) for row in h)
    a = vhat_pair(S, dk, dl)
    for i in range(S.n):
        for j in range(S.n):
            if i != j and not h[i][j]:
                assert all(a(i, j, z) == 0 for _, z in S.design)
    T = pair_bound(S, dk, dl)
    lhs = var(S.design, lambda z: sum(a(i, j, z) for i in range(S.n) for j in range(S.n)))
    assert lhs <= 8 * T**2 * (m + 1) ** 3 * S.n


@pytest.mark.parametrize("dk,dl", PAIRS)
def test_prop_6_2_undershoot_bound(dk, dl):
    """``Pr_undershoot_le`` at η = 1/2: Pr(N V̂ < (1 − η) N Var) ≤ 8T²(m+1)³/(N (η N Var)²)."""
    S = setups()[0]
    h = dep_graph(G6)
    m = max(sum(row) for row in h)
    T, eta = pair_bound(S, dk, dl), F(1, 2)
    V, tau = S.effect_var_est_A(dk, dl), S.effect(dk, dl)
    nvar = S.n * var(S.design, tau)
    pr = sum(w for w, z in S.design if S.n * V(z) < (1 - eta) * nvar)
    assert pr <= 8 * T**2 * (m + 1) ** 3 / (S.n * (eta * nvar) ** 2)


@pytest.mark.parametrize("eps", [F(1, 10), F(1, 100), F(1, 1000)])
def test_prop_6_2_pair_term_unbounded(eps):
    """``varPairTerm_unbounded``: π₁ = π₂ = 1/2, π₁₂(1) = ε, y = (1, −1): the pair term is
    1/ε − 4 at (1, 1), which has probability ε > 0."""
    design = [(eps, (1, 1)), (eps, (0, 0)), (F(1, 2) - eps, (1, 0)), (F(1, 2) - eps, (0, 1))]
    y = [{"d1": F(1), "d0": F(1)}, {"d1": F(-1), "d0": F(-1)}]

    def f(i, z):
        return "d1" if z[i] else "d0"

    pi = [{d: sum(w for w, z in design if f(i, z) == d) for d in ("d1", "d0")} for i in (0, 1)]
    assert all(p == F(1, 2) for row in pi for p in row.values())
    p12 = sum(w for w, z in design if z == (1, 1))
    weight = (p12 - pi[0]["d1"] * pi[1]["d1"]) / p12
    term = weight * (y[0]["d1"] / F(1, 2)) * (y[1]["d1"] / F(1, 2))
    assert term == 1 / eps - 4


@pytest.mark.parametrize("n", range(1, 7))
def test_prop_6_2_witness_variance(n):
    """``card_mul_Var_htEffect_coin``: fair coins, yᵢ(d) = 1[d], no interference: N Var τ̂ = 1."""
    design = bernoulli_design(n, F(1, 2))

    def tau_hat(z):  # yᵢ(false) = 0, so only the treated total contributes
        return sum(F(b) / F(1, 2) for b in z) / n

    assert n * var(design, tau_hat) == 1


# ---------------------------------------------------------------------------------------------
# JRN-838: the dependent witness for the repaired Proposition 6.2 (`WitnessWaldPairs.lean`).
# n disjoint pairs (units 2k, 2k + 1), Bernoulli(1/2) coins, exposure (own treatment, partner's
# treatment), y_i(d) = 1[d = (1, 1)], contrast (1, 1) against (0, 0).

PAIR_EXPOSURES = list(itertools.product([0, 1], repeat=2))


def pair_expo(i, z):
    return (z[i], z[i ^ 1])


@pytest.mark.parametrize("n", [1, 2, 3])
def test_pair_witness_exposure_probabilities(n):
    N = 2 * n
    design = bernoulli_design(N, F(1, 2))
    pi = [{d: F(0) for d in PAIR_EXPOSURES} for _ in range(N)]
    for w, z in design:
        for i in range(N):
            pi[i][pair_expo(i, z)] += w
    # prop_pair: every exposure probability is 1/4, so |1/pi| <= c2 = 4
    assert all(pi[i][d] == F(1, 4) for i in range(N) for d in PAIR_EXPOSURES)
    for a in PAIR_EXPOSURES:
        for b in PAIR_EXPOSURES:
            pij = joint(design, pair_expo, N, a, b)
            for i in range(N):
                for j in range(N):
                    # abs_inv_propPairCross_pair_le: 0 or at least 1/16, so |1/pi_ij| <= 16
                    assert pij[i][j] == 0 or pij[i][j] >= F(1, 16)
                    if i // 2 != j // 2:
                        # different pairs: independent exposures
                        assert pij[i][j] == pi[i][a] * pi[j][b]
    # propPairSame_pair_mate: partners are dependent, pi_ij(1,1) = 1/4 but pi_i pi_j = 1/16
    same = joint(design, pair_expo, N, (1, 1), (1, 1))
    for k in range(n):
        assert same[2 * k][2 * k + 1] == F(1, 4)
        assert pi[2 * k][(1, 1)] * pi[2 * k + 1][(1, 1)] == F(1, 16)
    # partners never have exposures (1,1) and (0,0) together: a zero cross probability
    cross = joint(design, pair_expo, N, (1, 1), (0, 0))
    assert all(cross[2 * k][2 * k + 1] == 0 for k in range(n))


@pytest.mark.parametrize("n", [1, 2, 3])
def test_pair_witness_variance(n):
    N = 2 * n
    design = bernoulli_design(N, F(1, 2))

    def y(d):
        return F(1) if d == (1, 1) else F(0)

    def tau_hat(z):
        tot_k = sum(y((1, 1)) / F(1, 4) for i in range(N) if pair_expo(i, z) == (1, 1))
        tot_l = sum(y((0, 0)) / F(1, 4) for i in range(N) if pair_expo(i, z) == (0, 0))
        return F(tot_k - tot_l, N)

    # htEffect_pair: tau_hat = (4/n) * #{pairs with both treated}
    for _, z in design:
        both = sum(1 for k in range(n) if z[2 * k] and z[2 * k + 1])
        assert tau_hat(z) == F(4, n) * both
    assert E(design, tau_hat) == 1  # unbiased for tau = 1
    # card_mul_Var_htEffect_pair: N Var tau_hat = 6
    assert N * var(design, tau_hat) == 6
