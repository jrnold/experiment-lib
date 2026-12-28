# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest", "mpmath", "numpy"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/Viviano/`.

Viviano, Lei, Imbens, Karrer, Schrijvers & Shi (arXiv:2310.14983), "Causal clustering". The last
section checks results of v5. Earlier sections use v4's numbering and v4's outcome class, which
contains v5's; v5 drops v4's Lemma 3.2, Lemma B.2, Theorem B.1 and Assumption 3.
Every design check enumerates all 2^K cluster coin flips at p = 1/2 and computes in exact rational
arithmetic (`fractions.Fraction`). The exceptions are the checks that involve `chi` or the normal
quantile, which are floats or `mpmath` numbers (the design moments are still exact), and the HAC
estimator check, which uses floating-point eigenvalues.

Model (Assumptions 1, 2, 4): an undirected graph, a clustering, and outcomes
`mu_i(d_i, d_{N_i})` in `[psiL, psiR]` that move away from the all-control (all-treated) outcome
by at most `phi / max(1, deg_i)` per treated (untreated) neighbor. Estimator (eq.
`eqn:estimatormain`): `tau_hat = (2/n) sum_i (2 D_i - 1) Y_i`.

Lean names mirrored: `summand`, `closedClusters`, `DepPair`, `depCount`, `mainVar` (V0),
`sizeShare` (S), `psiMax` (Psi), `psiBar` (= (2 Psi)^2), `nMax`, `locRate`, `worstOutcome`,
`worstOutcomeL`, `sdpR`, `regretRatio`, `sdp_lower_pair`, `literal_xi_misranks`, `chi`,
`miss_le_chebyshev`, `hetLead`, `bnAlpha`, `hetOutcome`, `mixed_sign_counterexample`,
`het_witness`, `randTarget`, `randKappa`, `random_witness`, `trace_program_argmin_iff`,
`chi_mem_Icc`, `chi_strictMono_bias`, `chi_strictMono_scale`, `chi_not_mono_scale`. Not mirrored:
the Rinott branch (`kolmogorov_tauHat`, `miss_le_max`), whose error exceeds 1 on enumerable graphs,
and the asymptotic statements.

Findings with no Lean proof (`docs/notes/viviano-proof-check.md`, findings A to H) are checked at
the end of the file.
"""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------- model


class Instance:
    """A graph, a clustering and the enumerated cluster design at p = 1/2."""

    def __init__(self, nbrs: list[list[int]], clus: list[int]):
        self.n = len(nbrs)
        self.nbrs = nbrs
        self.clus = clus
        self.K = max(clus) + 1
        self.assign = list(itertools.product([False, True], repeat=self.K))
        self.prob = F(1, 2**self.K)

    def deg_c(self, i: int) -> int:
        """Clamped degree max(1, |N_i|) (Lean `Graph.degC`)."""
        return max(1, len(self.nbrs[i]))

    def lift(self, z: tuple[bool, ...]) -> tuple[bool, ...]:
        return tuple(z[self.clus[i]] for i in range(self.n))

    def sizes(self) -> list[int]:
        return [sum(1 for i in range(self.n) if self.clus[i] == k) for k in range(self.K)]

    def size_share(self) -> F:
        """S = sum_k n_k^2 / n^2 (Lean `sizeShare`)."""
        return F(sum(s * s for s in self.sizes()), self.n**2)

    def bn(self) -> F:
        """Cut share b_n (paper eq. `eq:bn`, Lean `Graph.bn`)."""
        return (
            sum(
                F(sum(1 for j in self.nbrs[i] if self.clus[j] != self.clus[i]), self.deg_c(i))
                for i in range(self.n)
            )
            / self.n
        )

    def n_max(self) -> int:
        """N_max = max(1, max_i deg_i) (Lean `nMax`)."""
        return max([1] + [len(a) for a in self.nbrs])

    def closed_clusters(self, i: int) -> set[int]:
        return {self.clus[v] for v in [i, *self.nbrs[i]]}

    def dep(self, i: int, j: int) -> bool:
        return bool(self.closed_clusters(i) & self.closed_clusters(j))

    def dep_count(self) -> int:
        return sum(self.dep(i, j) for i in range(self.n) for j in range(self.n))

    # -- design moments
    def E(self, f) -> F:
        return sum((f(z) for z in self.assign), F(0)) * self.prob

    def var(self, f) -> F:
        m = self.E(f)
        return self.E(lambda z: (f(z) - m) ** 2)

    def cov(self, f, g) -> F:
        mf, mg = self.E(f), self.E(g)
        return self.E(lambda z: (f(z) - mf) * (g(z) - mg))

    # -- estimator
    def summand(self, mu, i: int):
        """Y_i (2 D_i - 1) (Lean `summand`)."""
        return lambda z: (1 if z[self.clus[i]] else -1) * mu(i, self.lift(z))

    def tau_hat(self, mu):
        return lambda z: F(2, self.n) * sum(self.summand(mu, i)(z) for i in range(self.n))

    def gate(self, mu) -> F:
        ones, zeros = (True,) * self.n, (False,) * self.n
        return sum((mu(i, ones) - mu(i, zeros) for i in range(self.n)), F(0)) / self.n

    def main_var(self, mu) -> F:
        """V0 = (1/n^2) sum_k (sum_{i in k} (mu_i(1) + mu_i(0)))^2 (Lean `mainVar`)."""
        ones, zeros = (True,) * self.n, (False,) * self.n
        tot = [F(0)] * self.K
        for i in range(self.n):
            tot[self.clus[i]] += mu(i, ones) + mu(i, zeros)
        return sum((t * t for t in tot), F(0)) / self.n**2


def psi_max(psiL: F, psiR: F) -> F:
    return max(abs(psiL), abs(psiR))


def random_graph(n: int, p: float, rng: random.Random) -> list[list[int]]:
    nb: list[list[int]] = [[] for _ in range(n)]
    for i, j in itertools.combinations(range(n), 2):
        if rng.random() < p:
            nb[i].append(j)
            nb[j].append(i)
    return nb


def random_in_class(inst: Instance, psiL: F, psiR: F, phi: F, rng: random.Random):
    """A random outcome in the class (needs psiR - psiL >= 2 phi): base levels in
    [psiL + phi, psiR - phi], plus, for every neighbor pattern, a deviation of at most
    phi/deg times the count the class allows, in a random direction."""
    lo, hi = psiL + phi, psiR - phi
    base = {
        (i, d): lo + (hi - lo) * F(rng.randint(0, 8), 8) for i in range(inst.n) for d in (0, 1)
    }
    dev: dict[tuple[int, bool, tuple[bool, ...]], F] = {}

    def mu(i: int, d: tuple[bool, ...]) -> F:
        own = d[i]
        pat = tuple(d[k] for k in inst.nbrs[i])
        key = (i, own, pat)
        if key not in dev:
            dev[key] = F(rng.randint(-4, 4), 4)
        if own:
            cnt = sum(1 for b in pat if not b)
            return base[(i, 1)] + dev[key] * phi * cnt / inst.deg_c(i)
        cnt = sum(1 for b in pat if b)
        return base[(i, 0)] + dev[key] * phi * cnt / inst.deg_c(i)

    return mu


def worst_outcome(inst: Instance, psiL: F, psiR: F, phi: F):
    """The paper's mu* (eq. `eq:worst_case`): psi_R - phi * (untreated share of neighbors) if
    |psi_R| >= |psi_L|, else psi_L + phi * (treated share). Lean `worstOutcome`, `worstOutcomeL`."""

    def mu(i: int, d: tuple[bool, ...]) -> F:
        deg = inst.deg_c(i)
        if abs(psiR) >= abs(psiL):
            return psiR - phi * F(sum(1 for k in inst.nbrs[i] if not d[k]), deg)
        return psiL + phi * F(sum(1 for k in inst.nbrs[i] if d[k]), deg)

    return mu


def in_class(inst: Instance, mu, psiL: F, psiR: F, phi: F) -> bool:
    ones, zeros = (True,) * inst.n, (False,) * inst.n
    for d in itertools.product([False, True], repeat=inst.n):
        for i in range(inst.n):
            v = mu(i, d)
            if not psiL <= v <= psiR:
                return False
            nb = inst.nbrs[i]
            if d[i]:
                bound = phi / inst.deg_c(i) * sum(1 for k in nb if not d[k])
                if abs(v - mu(i, ones)) > bound:
                    return False
            else:
                bound = phi / inst.deg_c(i) * sum(1 for k in nb if d[k])
                if abs(v - mu(i, zeros)) > bound:
                    return False
    return True


def random_instance(seed: int) -> Instance:
    rng = random.Random(seed)
    n = rng.randint(3, 7)
    nb = random_graph(n, 0.45, rng)
    K = rng.randint(1, min(n, 5))
    clus = [rng.randrange(K) for _ in range(n)]
    used = sorted(set(clus))
    clus = [used.index(c) for c in clus]  # relabel to 0..K'-1
    return Instance(nb, clus)


SEEDS = list(range(12))
RANGES = [(F(-1), F(2), F(1, 2)), (F(-3), F(1), F(1)), (F(0), F(1), F(1, 4))]

# ---------------------------------------------------------------------------- Lemma B.1, B.2


@pytest.mark.parametrize("seed", SEEDS)
@pytest.mark.parametrize("rng_", RANGES)
def test_lemma_B1_B2(seed: int, rng_: tuple[F, F, F]) -> None:
    psiL, psiR, phi = rng_
    inst = random_instance(seed)
    mu = random_in_class(inst, psiL, psiR, phi, random.Random(seed + 100))
    Psi = psi_max(psiL, psiR)
    ones, zeros = (True,) * inst.n, (False,) * inst.n
    for i in range(inst.n):
        for j in range(inst.n):
            c = inst.cov(inst.summand(mu, i), inst.summand(mu, j))
            if not inst.dep(i, j):
                assert c == 0  # Lemma B.1 (`cov_summand_eq_zero`)
            main = (
                F(1, 4) * (mu(i, ones) + mu(i, zeros)) * (mu(j, ones) + mu(j, zeros))
                if inst.clus[i] == inst.clus[j]
                else F(0)
            )
            assert abs(c - main) <= 2 * Psi * phi + phi**2  # Lemma B.2


# ---------------------------------------------------------------------------- Lemma 3.2


@pytest.mark.parametrize("seed", SEEDS)
@pytest.mark.parametrize("rng_", RANGES)
def test_lemma_3_2_upper(seed: int, rng_: tuple[F, F, F]) -> None:
    psiL, psiR, phi = rng_
    inst = random_instance(seed)
    mu = random_in_class(inst, psiL, psiR, phi, random.Random(seed + 200))
    assert in_class(inst, mu, psiL, psiR, phi)
    Psi = psi_max(psiL, psiR)
    psibar = (2 * Psi) ** 2
    e = 2 * Psi * phi + phi**2
    n, S, D = inst.n, inst.size_share(), inst.dep_count()
    m = min(n, inst.n_max() ** 2)
    var = inst.var(inst.tau_hat(mu))
    v0 = inst.main_var(mu)
    # the decomposition (`abs_var_sub_mainVar_le`)
    assert abs(var - v0) <= 4 * e * F(D, n**2)
    # dependent-pair counts (`depCount_le_sq`, `depCount_le`, `depCount_div_le`)
    assert D <= n**2
    assert D <= 4 * inst.n_max() ** 2 * sum(s * s for s in inst.sizes())
    assert F(D, n**2) <= 4 * m * S
    # leading term (`mainVar_le`) and the finite-sample bound (`var_tauHat_le`)
    assert v0 <= psibar * S
    assert var <= S * (psibar + 16 * e * m)
    # paper form with kappa = 17 phi min(n, N_max^2) / Psi (`worstVar_bounds`)
    kappa = 17 * phi * m / Psi
    assert var <= psibar * S * (1 + kappa)
    # Lemma 3.1 upper bound (`abs_bias_le`)
    bias = inst.E(inst.tau_hat(mu)) - inst.gate(mu)
    assert abs(bias) <= phi * inst.bn()


# ---------------------------------------------------------------------------- Theorem 3.3


@pytest.mark.parametrize("seed", SEEDS)
@pytest.mark.parametrize(
    "rng_", [(F(-1), F(2), F(3)), (F(-3), F(1), F(2)), (F(0), F(1), F(1, 2)), (F(-2), F(-1), F(1))]
)
@pytest.mark.parametrize("lam", [F(0), F(1), F(5, 2)])
def test_theorem_3_3_same_outcome_attains_both(
    seed: int, rng_: tuple[F, F, F], lam: F
) -> None:
    psiL, psiR, phi = rng_
    assert 0 <= phi <= psiR - psiL
    inst = random_instance(seed)
    mu = worst_outcome(inst, psiL, psiR, phi)
    assert in_class(inst, mu, psiL, psiR, phi)
    Psi = psi_max(psiL, psiR)
    psibar = (2 * Psi) ** 2
    e = 2 * Psi * phi + phi**2
    n, S = inst.n, inst.size_share()
    m = min(n, inst.n_max() ** 2)
    var = inst.var(inst.tau_hat(mu))
    bias = inst.E(inst.tau_hat(mu)) - inst.gate(mu)
    # the same outcome attains the bias bound exactly (Lemma 3.1, `exists_attainer`) ...
    assert abs(bias) == phi * inst.bn()
    # ... and the variance leading term (line 1792 corrected to `>=`, `mainVar_worstOutcome_ge`)
    assert inst.main_var(mu) >= S * (2 * Psi - phi) ** 2
    assert var >= S * ((2 * Psi - phi) ** 2 - 16 * e * m)  # `exists_var_tauHat_ge`
    kappa = 17 * phi * m / Psi
    assert var >= psibar * S * (1 - kappa)  # `worstVar_bounds`
    # Theorem 3.3 (`worstMSE_bounds`): B* = psibar S + lam phi^2 b_n^2
    bstar = psibar * S + lam * phi**2 * inst.bn() ** 2
    assert var + lam * bias**2 >= bstar * (1 - kappa)
    assert var + lam * bias**2 <= bstar * (1 + kappa)


@pytest.mark.parametrize("seed", SEEDS)
@pytest.mark.parametrize("lam", [F(0), F(1), F(4)])
def test_theorem_3_3_upper_random(seed: int, lam: F) -> None:
    psiL, psiR, phi = F(-1), F(2), F(1, 2)
    inst = random_instance(seed)
    mu = random_in_class(inst, psiL, psiR, phi, random.Random(seed + 300))
    Psi = psi_max(psiL, psiR)
    S = inst.size_share()
    m = min(inst.n, inst.n_max() ** 2)
    var = inst.var(inst.tau_hat(mu))
    bias = inst.E(inst.tau_hat(mu)) - inst.gate(mu)
    bstar = (2 * Psi) ** 2 * S + lam * phi**2 * inst.bn() ** 2
    assert var + lam * bias**2 <= bstar * (1 + 17 * phi * m / Psi)


# ---------------------------------------------------------------------------- line 1792


def test_line_1792_equality_fails_with_isolated_unit() -> None:
    """Units with no neighbors have mu_i(1) + mu_i(0) = 2 psi_R, so the paper's `=` is `>`."""
    inst = Instance([[1], [0], []], [0, 0, 1])  # one edge plus an isolated unit
    psiL, psiR, phi = F(0), F(1), F(1)
    mu = worst_outcome(inst, psiL, psiR, phi)
    S = inst.size_share()
    claimed = S * (2 * psi_max(psiL, psiR) - phi) ** 2
    assert inst.main_var(mu) > claimed
    # the one-unit instance of `line1792_eq_false`: V0 = 4, S (2 Psi - phi)^2 = 1
    one = Instance([[]], [0])
    mu1 = worst_outcome(one, psiL, psiR, phi)
    assert one.main_var(mu1) == 4
    assert one.size_share() * (2 * psi_max(psiL, psiR) - phi) ** 2 == 1


@pytest.mark.parametrize("seed", SEEDS)
def test_constant_outcome_attains_psibar(seed: int) -> None:
    """`var_tauHat_const`: Y = psi_R everywhere has Var = psibar S exactly."""
    inst = random_instance(seed)
    a = F(3, 2)
    var = inst.var(inst.tau_hat(lambda i, d: a))
    assert var == 4 * a**2 * inst.size_share()



# ---------------------------------------------------------------------- Theorem 3.3, both branches


def mirrored_outcome(inst: Instance, psiL: F, psiR: F, phi: F):
    """Lean's choice when |psi_L| > |psi_R| (`exists_attainer`): -mu* of the first branch for the
    range [-psi_R, -psi_L], i.e. psi_L + phi * (untreated share). The paper's own second branch
    (`worstOutcomeL`) is `worst_outcome`."""

    def mu(i: int, d: tuple[bool, ...]) -> F:
        return psiL + phi * F(sum(1 for k in inst.nbrs[i] if not d[k]), inst.deg_c(i))

    return mu


@pytest.mark.parametrize("seed", SEEDS)
@pytest.mark.parametrize("rng_", [(F(-3), F(1), F(2)), (F(-2), F(-1), F(1)), (F(-5), F(2), F(7))])
def test_both_attainers_when_left_end_dominates(seed: int, rng_: tuple[F, F, F]) -> None:
    """When |psi_L| > |psi_R| the paper's second branch (`worstOutcomeL_attains`) and Lean's mirror
    (`exists_attainer`) both attain the bias bound and the variance leading term."""
    psiL, psiR, phi = rng_
    assert abs(psiL) > abs(psiR) and 0 <= phi <= psiR - psiL
    inst = random_instance(seed)
    Psi = psi_max(psiL, psiR)
    for mu in (worst_outcome(inst, psiL, psiR, phi), mirrored_outcome(inst, psiL, psiR, phi)):
        assert in_class(inst, mu, psiL, psiR, phi)
        bias = inst.E(inst.tau_hat(mu)) - inst.gate(mu)
        assert abs(bias) == phi * inst.bn()
        assert inst.main_var(mu) >= inst.size_share() * (2 * Psi - phi) ** 2


# ---------------------------------------------------------------------------- Theorem 5.3, SDP


def set_partitions(n: int):
    """All clusterings of range(n) as label lists with labels 0..K-1 in first-use order."""

    def rec(i: int, labels: list[int], k: int):
        if i == n:
            yield list(labels)
            return
        for c in range(k + 1):
            labels.append(c)
            yield from rec(i + 1, labels, max(k, c + 1))
            labels.pop()

    yield from rec(0, [], 0)


def design_R(inst: Instance, xi: F) -> F:
    """R_n(C; xi) = xi * S + b_n^2 (eq. 9, Lean `sdpR`)."""
    return xi * inst.size_share() + inst.bn() ** 2


def test_literal_xi_misranks() -> None:
    """`literal_xi_misranks`: single edge, psibar = 1, lam phi^2 = 4. B* prefers one cluster
    (1 < 9/2); R_n at the inverted weight xi = 4 prefers singletons (3 < 4). At the corrected
    xi = psibar/(lam phi^2) = 1/4, R_n = B*/(lam phi^2) ranks them as B* does."""
    edge = [[1], [0]]
    one, sing = Instance(edge, [0, 0]), Instance(edge, [0, 1])
    psibar, lphi2 = F(1), F(4)
    bstar = {
        k: psibar * c.size_share() + lphi2 * c.bn() ** 2 for k, c in (("one", one), ("sing", sing))
    }
    assert bstar == {"one": 1, "sing": F(9, 2)}
    assert design_R(one, F(4)) == 4 and design_R(sing, F(4)) == 3
    for c in (one, sing):  # `worstMSE_eq_mul_sdpR`
        assert psibar * c.size_share() + lphi2 * c.bn() ** 2 == lphi2 * design_R(c, psibar / lphi2)


@pytest.mark.parametrize(
    "nbrs",
    [[[1], [0, 2], [1, 3], [2]], [[1, 2], [0, 2], [0, 1, 3], [2]], [[1, 2, 3], [0], [0], [0]]],
)
@pytest.mark.parametrize("lo_hi", [(F(1, 10), F(3)), (F(1), F(1)), (F(1, 3), F(20))])
def test_theorem_5_3_endpoints(nbrs: list[list[int]], lo_hi: tuple[F, F]) -> None:
    """Over every clustering of a 4-unit graph, each ratio R(C; xi)/R*(xi) on a grid in
    [xi_lo, xi_hi] is at most its larger endpoint value (`regretRatio_le_max`), so the grid sup
    equals the endpoint max (`worstRegret_eq`) and the argmins agree (`regret_argmin_iff`)."""
    lo, hi = lo_hi
    fam = [Instance(nbrs, c) for c in set_partitions(len(nbrs))]
    grid = sorted({lo + (hi - lo) * F(k, 40) for k in range(41)})
    oracle = {x: min(design_R(c, x) for c in fam) for x in grid}
    worst, ends = [], []
    for c in fam:
        r = [design_R(c, x) / oracle[x] for x in grid]
        end = max(r[0], r[-1])
        assert max(r) == end
        worst.append(max(r))
        ends.append(end)
    best = min(worst)
    assert [w == best for w in worst] == [e == min(ends) for e in ends]


def test_sdp_lower_bound_pair() -> None:
    """`sdp_lower_pair`: on the single edge at xi = 1, a feasible point is X = [[1, x], [x, 1]]
    with |x| <= 1, z = (1/n) Tr(L^T (11^T - X)) = 1 - x and t >= z^2; the objective
    (xi/n^2) Tr(11^T X) + t is at least 15/16, with equality at x = 3/4, t = z^2. The certificate
    then bounds the singleton design's B* against one cluster
    (`sdp_certificate_worstMSE_witness`)."""
    n, xi = 2, F(1)
    L = [[F(0), F(1)], [F(1), F(0)]]  # normAdj of the edge (degC = 1)
    best = None
    for k in range(-200, 201):
        x = F(k, 200)
        X = [[F(1), x], [x, F(1)]]
        z = sum(L[i][j] * (1 - X[i][j]) for i in range(n) for j in range(n)) / n
        assert z == 1 - x
        obj = xi / n**2 * sum(X[i][j] for i in range(n) for j in range(n)) + z**2
        assert obj >= F(15, 16)
        best = obj if best is None else min(best, obj)
    assert best == F(15, 16)
    # every clustering's Gram point is feasible with objective R_n (`memberGram_feasible`)
    for c in (Instance([[1], [0]], [0, 0]), Instance([[1], [0]], [0, 1])):
        assert design_R(c, xi) >= F(15, 16)


# -------------------------------------------------------------------- Theorem 5.1, Chebyshev branch


def std_normal_cdf(x: float) -> float:
    import math

    return 0.5 * (1 + math.erf(x / math.sqrt(2)))


def chi(alpha: float, b: float, nu: float) -> float:
    """chi(b, nu): the (1 - alpha)-quantile of |b + nu Z|, by bisection (Lean `chi`)."""
    cover = lambda t: std_normal_cdf((t - b) / nu) - std_normal_cdf((-t - b) / nu)  # noqa: E731
    lo, hi = 0.0, abs(b) + 10 * nu
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if cover(mid) >= 1 - alpha else (mid, hi)
    return hi


def std_normal_quantile(p: float) -> float:
    lo, hi = -10.0, 10.0
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if std_normal_cdf(mid) < p else (lo, mid)
    return hi


@pytest.mark.parametrize("seed", SEEDS)
@pytest.mark.parametrize("alpha", [0.05, 0.25, 0.4])
@pytest.mark.parametrize("scale", [1.0, 2.0, 4.0])
def test_miss_le_chebyshev(seed: int, alpha: float, scale: float) -> None:
    """`miss_le_chebyshev` (eq. `small_nu`): with b >= |bias| and any sigma > 0,
    P(|tau_hat - tau| > chi(b, sigma)) <= Var / (q_{1-alpha} sigma)^2. Probabilities are exact
    enumeration; chi and the quantile are floats (1e-9 slack). The Rinott branch of `miss_le_max`
    is not checked: on graphs small enough to enumerate its error term exceeds 1."""
    psiL, psiR, phi = F(-1), F(2), F(1, 2)
    inst = random_instance(seed)
    mu = random_in_class(inst, psiL, psiR, phi, random.Random(seed + 400))
    T = inst.tau_hat(mu)
    tau = inst.gate(mu)
    var = float(inst.var(T))
    b = float(phi * inst.bn())  # Lemma 3.1 bound, b >= |bias|
    assert abs(float(inst.E(T) - tau)) <= b + 1e-12
    sigma = scale * max(var, 1e-6) ** 0.5
    c = chi(alpha, b, sigma)
    miss = float(sum((inst.prob for z in inst.assign if abs(float(T(z) - tau)) > c), F(0)))
    q = std_normal_quantile(1 - alpha)
    assert miss <= var / (q * sigma) ** 2 + 1e-9



# ---------------------------------------------------------------------------- heterogeneous ranges


def het_ranges(n: int, sign: str, rng: random.Random):
    """Unit ranges with R_i - L_i >= 1 and |L_i| <= |R_i| for all i (sign "R"), or the mirror
    (sign "L"), plus weights alpha_i in [1/4, 1]."""
    L, R, A = [], [], []
    for _ in range(n):
        r = F(rng.randint(2, 6), 2)
        lo = r - F(rng.randint(2, int(4 * r)), 2)  # in [-r, r - 1]
        lo = max(lo, -r)
        if sign == "L":
            r, lo = -lo, -r
        L.append(lo)
        R.append(r)
        A.append(F(rng.randint(1, 4), 4))
    return L, R, A


def in_het_class(inst: Instance, mu, L, R, phi: F, A) -> bool:
    """Lean `InClassHet`: per-unit ranges and per-unit spillover bound phi * alpha_i."""
    ones, zeros = (True,) * inst.n, (False,) * inst.n
    for d in itertools.product([False, True], repeat=inst.n):
        for i in range(inst.n):
            v = mu(i, d)
            if not L[i] <= v <= R[i]:
                return False
            nb = inst.nbrs[i]
            w = phi * A[i] / inst.deg_c(i)
            if d[i]:
                if abs(v - mu(i, ones)) > w * sum(1 for k in nb if not d[k]):
                    return False
            elif abs(v - mu(i, zeros)) > w * sum(1 for k in nb if d[k]):
                return False
    return True


def random_in_het_class(inst: Instance, L, R, phi: F, A, rng: random.Random):
    """A random outcome in the heterogeneous class (needs R_i - L_i >= 2 phi)."""
    base = {
        (i, b): L[i] + phi + (R[i] - L[i] - 2 * phi) * F(rng.randint(0, 8), 8)
        for i in range(inst.n)
        for b in (0, 1)
    }
    dev: dict = {}

    def mu(i: int, d: tuple[bool, ...]) -> F:
        pat = tuple(d[k] for k in inst.nbrs[i])
        key = (i, d[i], pat)
        if key not in dev:
            dev[key] = F(rng.randint(-4, 4), 4)
        cnt = sum(1 for b in pat if b != d[i])
        return base[(i, int(d[i]))] + dev[key] * phi * A[i] * cnt / inst.deg_c(i)

    return mu


def het_outcome(inst: Instance, L, R, phi: F, A, sign: str):
    """The paper's eq. `eq:worst_case_heterogeneous` (Lean `hetOutcome`) when |R_i| >= |L_i|;
    its mirror `negOutcome (hetOutcome (-L))` = L_i + phi alpha_i (untreated share) otherwise."""

    def mu(i: int, d: tuple[bool, ...]) -> F:
        u = F(sum(1 for k in inst.nbrs[i] if not d[k]), inst.deg_c(i))
        return R[i] - phi * A[i] * u if sign == "R" else L[i] + phi * A[i] * u

    return mu


def het_lead(inst: Instance, L, R) -> F:
    """Lean `hetLead`: (1/n^2) sum_k (sum_{i in k} psibar_i)^2, psibar_i = 2 max(|L_i|, |R_i|)."""
    tot = [F(0)] * inst.K
    for i in range(inst.n):
        tot[inst.clus[i]] += 2 * max(abs(L[i]), abs(R[i]))
    return sum((t * t for t in tot), F(0)) / inst.n**2


def bn_alpha(inst: Instance, A) -> F:
    """Lean `bnAlpha`: (1/n) sum_i alpha_i cut_i / deg_i."""
    cut = [sum(1 for j in inst.nbrs[i] if inst.clus[j] != inst.clus[i]) for i in range(inst.n)]
    return sum((A[i] * F(cut[i], inst.deg_c(i)) for i in range(inst.n)), F(0)) / inst.n


@pytest.mark.parametrize("seed", SEEDS)
@pytest.mark.parametrize("sign", ["R", "L"])
@pytest.mark.parametrize("lam", [F(0), F(1)])
def test_theorem_heterogeneous(seed: int, sign: str, lam: F) -> None:
    """`thm:worst_case_heterogeneous` (`hetVar_bounds`, `exists_dep_bound`, `het_rel`). No bound on
    the largest range enters, only the sum of the psibar_i."""
    inst = random_instance(seed)
    rng = random.Random(seed + 500)
    L, R, A = het_ranges(inst.n, sign, rng)
    phi = F(1, 2)
    n = inst.n
    rate = phi * min(n, inst.n_max() ** 2)
    lead, ba = het_lead(inst, L, R), bn_alpha(inst, A)
    total = sum((2 * max(abs(a), abs(b)) for a, b in zip(L, R)), F(0))  # sum of psibar_i
    M = max(sum(inst.dep(i, j) for j in range(n)) for i in range(n))  # dependent units
    assert max(inst.sizes()) <= M  # `clusterSize_le_of_dep`
    err = 10 * phi * M * total / n**2
    bstar = lead + lam * phi**2 * ba**2
    # the relative form: gamma = max size * K / n, low = average psibar
    gamma = F(max(inst.sizes()) * inst.K, n)
    low = total / n
    assert lead >= low**2 / inst.K  # Cauchy-Schwarz, line 2861
    assert n * lead >= low**2  # `hetLead_ge_card`
    kappa = 40 * gamma * rate / low
    # `exists_dep_bound`: the remainder at a valid dependency bound is at most kappa L
    if n <= inst.n_max() ** 2:
        bound = F(n)
    else:
        bound = 4 * inst.n_max() ** 2 * gamma * n / inst.K
    assert M <= bound
    assert 10 * phi * bound * total / n**2 <= kappa * lead
    # every outcome in the class
    mu = random_in_het_class(inst, L, R, phi, A, rng)
    assert in_het_class(inst, mu, L, R, phi, A)
    var = inst.var(inst.tau_hat(mu))
    bias = inst.E(inst.tau_hat(mu)) - inst.gate(mu)
    assert abs(bias) <= phi * ba  # `abs_biasHalf_het_le`
    assert inst.main_var(mu) <= lead  # `mainVar_le_hetLead`
    # `abs_varHalf_sub_mainVar_het_le`
    assert abs(var - inst.main_var(mu)) <= 8 * phi * M * total / n**2
    assert var <= lead * (1 + kappa)
    assert var + lam * bias**2 <= bstar + err
    assert var + lam * bias**2 <= bstar * (1 + kappa)
    # the paper's construction
    ws = het_outcome(inst, L, R, phi, A, sign)
    assert in_het_class(inst, ws, L, R, phi, A)
    var = inst.var(inst.tau_hat(ws))
    bias = inst.E(inst.tau_hat(ws)) - inst.gate(ws)
    assert abs(bias) == phi * ba  # `biasHalf_hetOutcome`
    # `mainVar_hetOutcome_ge`
    assert inst.main_var(ws) >= lead - 2 * phi * max(inst.sizes()) * total / n**2
    assert var >= lead - err  # `hetVar_bounds`
    assert var >= lead * (1 - kappa)
    assert var + lam * bias**2 >= bstar - err
    assert var + lam * bias**2 >= bstar * (1 - kappa)


def test_heterogeneous_mixed_sign_counterexample() -> None:
    """`mixed_sign_counterexample`: two isolated units in one cluster with ranges [0, 1] and
    [-1, 0], phi = 0. Every outcome has Var <= 1 (the max over a grid is exactly 1), but L = 4."""
    inst = Instance([[], []], [0, 0])
    L, R = [F(0), F(-1)], [F(1), F(0)]
    assert het_lead(inst, L, R) == 4
    grid0, grid1 = [F(0), F(1, 2), F(1)], [F(-1), F(-1, 2), F(0)]
    best = F(0)
    for a1, a0, b1, b0 in itertools.product(grid0, grid0, grid1, grid1):
        tab = {(0, True): a1, (0, False): a0, (1, True): b1, (1, False): b0}

        def mu(i: int, d: tuple[bool, ...], tab=tab) -> F:
            return tab[(i, d[i])]

        assert in_het_class(inst, mu, L, R, F(0), [F(1), F(1)])
        best = max(best, inst.var(inst.tau_hat(mu)))
    assert best == 1


def test_heterogeneous_witness() -> None:
    """`het_witness`: one edge, unit (0, false) with range [0, 1] and alpha = 1/2, unit (0, true)
    with [-1, 2] and alpha = 1, phi = 1/100: L = 5, b_{n,alpha} = 3/4, and the construction's
    variance lies in [5 - 3/10, 5 + 3/10]."""
    inst = Instance([[1], [0]], [0, 1])  # unit 0 = (0, false), unit 1 = (0, true)
    L, R, A = [F(0), F(-1)], [F(1), F(2)], [F(1, 2), F(1)]
    phi = F(1, 100)
    assert het_lead(inst, L, R) == 5 and bn_alpha(inst, A) == F(3, 4)
    ws = het_outcome(inst, L, R, phi, A, "R")
    var = inst.var(inst.tau_hat(ws))
    assert abs(inst.E(inst.tau_hat(ws)) - inst.gate(ws)) == F(3, 400)
    assert 5 - F(3, 10) <= var <= 5 + F(3, 10)


# ---------------------------------------------------------------------------- random outcomes


def random_outcome_var(inst: Instance, mu) -> F:
    """Var of tau_hat when Y_i(d) ~ Bernoulli(mu_i(d)) independently across units and of the
    assignment: E_D[(4/n^2) sum_i mu_i(D)(1 - mu_i(D))] + Var_D(tau_hat(mu)) (`var_mixDesign`;
    the cross covariances vanish, delta = 0)."""
    noise = inst.E(
        lambda z: F(4, inst.n**2)
        * sum(mu(i, inst.lift(z)) * (1 - mu(i, inst.lift(z))) for i in range(inst.n))
    )
    return noise + inst.var(inst.tau_hat(mu))


@pytest.mark.parametrize("seed", SEEDS)
@pytest.mark.parametrize("phi", [F(1, 4), F(1, 40)])
def test_theorem_B1_bernoulli(seed: int, phi: F) -> None:
    """Theorem `thm:random` with Bernoulli outcomes on [0, 1/2] (g = id, L_g = 1, delta = 0):
    `var_tauRand_le`, `var_tauRand_ge`, `randVar_bounds`. T = psibar S + (4 g(psi_R) - psibar)/n."""
    psiL, psiR, Lg = F(0), F(1, 2), F(1)
    inst = random_instance(seed)
    n, S, D = inst.n, inst.size_share(), inst.dep_count()
    Psi, psibar, gR = psiR, (2 * psiR) ** 2, psiR
    T = psibar * S + (4 * gR - psibar) / n
    e = 2 * Psi * phi + phi**2
    rate = phi * min(n, inst.n_max() ** 2)
    kappa = ((18 * Psi + Lg) * rate) / Psi**2
    mu = random_in_class(inst, psiL, psiR, phi, random.Random(seed + 600))
    assert in_class(inst, mu, psiL, psiR, phi)
    var = random_outcome_var(inst, mu)
    assert var <= T + 4 * e * F(D, n**2) + 8 * Psi * phi / n
    assert var <= T * (1 + kappa)
    ws = worst_outcome(inst, psiL, psiR, phi)
    var = random_outcome_var(inst, ws)
    assert var >= T - 4 * e * F(D, n**2) - 4 * Psi * phi * S - 4 * Lg * phi / n
    assert var >= T * (1 - kappa)
    # the bias is the bias on the means (`bias_tauRand`), so Lemma 3.1 applies unchanged
    assert abs(inst.E(inst.tau_hat(ws)) - inst.gate(ws)) == phi * inst.bn()


def test_theorem_B1_witness_exact() -> None:
    """`random_witness`, by full enumeration of the joint law: one edge, singleton clusters,
    Y_i(d) = a_i (1 if the partner is treated else b_i) with P(a_i) = 1/2, P(b_i) = 49/50.
    Means are mu* (1/2 or 1/2 - 1/100), E[Y^2] = E[Y], Cov(Y_0, Y_1) = 0, T = 1, kappa = 2/5,
    |bias| = 1/100, and the MSE lies in [(1 + 1e-4) 3/5, (1 + 1e-4) 7/5]."""
    phi = F(1, 100)
    pa, pb = F(1, 2), 1 - 2 * phi
    outcomes = []  # (prob, z, coins)
    for z in itertools.product([False, True], repeat=2):
        for a0, b0, a1, b1 in itertools.product([False, True], repeat=4):
            pr = F(1, 4)
            for c, p in ((a0, pa), (b0, pb), (a1, pa), (b1, pb)):
                pr *= p if c else 1 - p
            outcomes.append((pr, z, ((a0, b0), (a1, b1))))

    def Y(i: int, d: tuple[bool, bool], coins) -> F:
        a, b = coins[i]
        return F(int(a)) * (1 if d[1 - i] else F(int(b)))

    def E(f) -> F:
        return sum((pr * f(z, c) for pr, z, c in outcomes), F(0))

    for d in itertools.product([False, True], repeat=2):
        for i in range(2):
            m = E(lambda z, c: Y(i, d, c))
            assert m == (F(1, 2) if d[1 - i] else F(1, 2) - phi)
            assert E(lambda z, c: Y(i, d, c) ** 2) == m
        m0, m1 = E(lambda z, c: Y(0, d, c)), E(lambda z, c: Y(1, d, c))
        assert E(lambda z, c: (Y(0, d, c) - m0) * (Y(1, d, c) - m1)) == 0

    def tau(z, c) -> F:
        return sum(((1 if z[i] else -1) * Y(i, z, c) for i in range(2)), F(0))  # (2/n) = 1

    gate = phi  # each unit: 1/2 - (1/2 - phi)
    mean = E(tau)
    var = E(lambda z, c: (tau(z, c) - mean) ** 2)
    bias = mean - gate
    assert abs(bias) == phi
    T, kappa = F(1), F(2, 5)
    mse = var + bias**2
    bstar = T + phi**2
    assert bstar * (1 - kappa) <= mse <= bstar * (1 + kappa)


# ---------------------------------------------------------------------------- Theorem 4.1


@pytest.mark.parametrize("seed", SEEDS)
@pytest.mark.parametrize("ratio", [F(1, 2), F(3), F(10)])
def test_trace_program_argmin(seed: int, ratio: F) -> None:
    """`trace_program_argmin_iff`: over all clusterings of at most 5 units, the minimizers of
    B* = psi S + L b_n^2 are the minimizers of (xi/n^2) Tr(11' MM') + z^2, z = (1/n) Tr(Lap'(11' -
    MM')), xi = psi/L. The traces are computed from their definitions, not from S and b_n."""
    nbrs = random_graph(5, 0.5, random.Random(seed + 700))
    L = F(2)
    psi = ratio * L
    bstar, prog = [], []
    for clus in set_partitions(5):
        inst = Instance(nbrs, clus)
        n = inst.n
        gram = [[int(clus[i] == clus[j]) for j in range(n)] for i in range(n)]
        lap = [[F(int(j in nbrs[i]), inst.deg_c(i)) for j in range(n)] for i in range(n)]
        tr1 = sum(gram[i][j] for i in range(n) for j in range(n))
        z = sum((lap[i][j] * (1 - gram[i][j]) for i in range(n) for j in range(n)), F(0)) / n
        bstar.append(psi * inst.size_share() + L * inst.bn() ** 2)
        prog.append(ratio / n**2 * tr1 + z**2)
    lo_b, lo_p = min(bstar), min(prog)
    assert [b == lo_b for b in bstar] == [q == lo_p for q in prog]


# ---------------------------------------------------------------------------- the critical value


@pytest.mark.parametrize("alpha", [0.05, 0.25, 0.5])
def test_lemmas_B4_B5(alpha: float) -> None:
    """`chi_mem_Icc` (Lemma B.4) and `chi_strictMono_bias`, `chi_strictMono_scale` (Lemma B.5) on a
    grid, for alpha <= 1/2."""
    bs, nus = [0.1, 0.5, 1.0, 2.0], [0.2, 0.5, 1.0, 3.0]
    tab = {(b, v): chi(alpha, b, v) for b in bs for v in nus}
    for (b, v), c in tab.items():
        lo = b + std_normal_quantile(1 - alpha) * v
        hi = b + std_normal_quantile(1 - alpha / 2) * v
        assert lo - 1e-9 <= c <= hi + 1e-9
    for v in nus:
        assert all(tab[a, v] < tab[b, v] for a, b in itertools.pairwise(bs))
    for b in bs:
        assert all(tab[b, u] < tab[b, v] for u, v in itertools.pairwise(nus))


def test_lemma_B5_false_above_half() -> None:
    """`chi_not_mono_scale`: at alpha = 0.9 and b = 1, chi falls as nu rises."""
    vals = [chi(0.9, 1, nu) for nu in (0.1, 0.5, 1.0)]
    assert [round(v, 3) for v in vals] == [0.872, 0.368, 0.207]


# ---------------------------------------------------------------------------- findings without Lean


def edges(m: int) -> Instance:
    """m disjoint edges, singleton clusters: units 2k and 2k + 1 are partners."""
    return Instance([[i ^ 1] for i in range(2 * m)], list(range(2 * m)))


def test_finding_A_theorem_5_1_above_half() -> None:
    """Theorem 5.1 at alpha = 0.9: n/2 disjoint edges, range [0, 1], phi = 1, mu_i(d) = d_partner.
    The bias is -1 and Var = 3/n (enumeration for n = 2, 4, 6). With b = 1 and sigma = 1/10 >= sd,
    the exact coverage at n = 1000 is below 1 - alpha = 0.1, and it tends to 0."""

    def mu(i: int, d: tuple[bool, ...]) -> F:
        return F(int(d[i ^ 1]))

    for m in (1, 2, 3):
        inst = edges(m)
        T = inst.tau_hat(mu)
        assert in_class(inst, mu, F(0), F(1), F(1))
        assert inst.gate(mu) == 1 and inst.E(T) == 0 and inst.var(T) == F(3, inst.n)
    # an edge contributes 0, -1, -1 or 2 to sum_i (2 D_i - 1) Y_i, each with probability 1/4
    c = chi(0.9, 1, 0.1)
    assert c < 0.873
    covers = []
    for m in (150, 500):
        n = 2 * m
        assert 3 / n <= 0.01  # sd(tau_hat) <= sigma
        law = [1]  # weights of (sum + m), so an edge adds 1, 0, 0 or 3
        for _ in range(m):
            new = [0] * (len(law) + 3)
            for k, w in enumerate(law):
                new[k] += 2 * w
                new[k + 1] += w
                new[k + 3] += w
            law = new
        hit = sum(w for k, w in enumerate(law) if abs(2 * (k - m) / n - 1) <= c)
        covers.append(float(F(hit, 4**m)))
    assert covers[1] < min(0.02, covers[0])


def mp_chi(alpha, b, nu):
    """chi(b, nu) in `mpmath` arithmetic at the current precision."""
    import mpmath as mp

    lo, hi = mp.mpf(0), b + 20 * nu
    for _ in range(4 * mp.mp.dps):
        mid = (lo + hi) / 2
        if mp.ncdf((mid - b) / nu) - mp.ncdf((-mid - b) / nu) >= 1 - alpha:
            hi = mid
        else:
            lo = mid
    return hi


def test_finding_A_theorem_5_1_at_half() -> None:
    """Theorem 5.1 at alpha = 1/2: blocks K_{N,N} with mu_i = h (treated share - 1/2) and one more
    edge with mu(1, 1) = 1 and 0 otherwise; range [-1, 1], phi = 1, singleton clusters. The moments
    are enumerated at N = 2 (one block, 6 units). With h = L/sqrt(n), b = |bias|, sigma = 1/sqrt(n),
    Chebyshev on the block part bounds the coverage by 1/4 + (3/4) Var_main / gap^2."""
    import mpmath as mp

    h, N = F(1, 3), 2
    inst = Instance([[2, 3], [2, 3], [0, 1], [0, 1], [5], [4]], list(range(6)))
    n = inst.n

    def main(i: int, d: tuple[bool, ...]) -> F:
        if i >= 4:
            return F(0)
        return h * (F(sum(d[k] for k in inst.nbrs[i]), N) - F(1, 2))

    def pair(i: int, d: tuple[bool, ...]) -> F:
        return F(int(d[4] and d[5])) if i >= 4 else F(0)

    def mu(i: int, d: tuple[bool, ...]) -> F:
        return main(i, d) + pair(i, d)

    assert in_class(inst, mu, F(-1), F(1), F(1))
    Tm, Tp = inst.tau_hat(main), inst.tau_hat(pair)
    assert inst.E(Tm) == 0 and inst.var(Tm) == 2 * h**2 * (n - 2) / (n**2 * N)
    assert sorted(Tp(z) for z in inst.assign) == [F(0)] * 48 + [F(4, n)] * 16
    assert inst.cov(Tm, Tp) == 0
    bias = inst.E(inst.tau_hat(mu)) - inst.gate(mu)
    assert bias == -(h * F(n - 2, n) + F(1, n))

    old = mp.mp.dps
    try:
        mp.mp.dps = 60
        bounds = []
        for e, deg in ((40, 10**4), (60, 10**6)):  # deg = n^{1/10}
            m = mp.mpf(10) ** e
            hh = mp.sqrt(mp.mpf("0.3") * mp.log(m) / m)
            var_main = 2 * hh**2 * (m - 2) / (m**2 * deg)
            b, sigma = hh * (m - 2) / m + 1 / m, 1 / mp.sqrt(m)
            assert var_main + 3 / m**2 <= sigma**2  # sigma is a valid bound, sigma^2 = 1/K
            gap = 1 / m - (mp_chi(mp.mpf(1) / 2, b, sigma) - b)
            assert gap > 0
            bounds.append(mp.mpf(1) / 4 + mp.mpf(3) / 4 * var_main / gap**2)
        assert bounds[1] < bounds[0] < 0.26
    finally:
        mp.mp.dps = old


def test_finding_B_theorem_5_2_above_half() -> None:
    """Theorem 5.2 at alpha = 0.9: disjoint edges, singleton clusters, range [-1, 1],
    mu_i = phi (D_partner - 1/2), phi = h/sqrt(n) (so epsilon = 0). |bias| = phi b_n, Var =
    2 phi^2/n, sigma* = 2/sqrt(n), and |I|/|I*| stays above 3 for h = 1."""
    phi = F(1, 4)

    def mu(i: int, d: tuple[bool, ...]) -> F:
        return phi * (F(int(d[i ^ 1])) - F(1, 2))

    for m in (1, 2, 3):
        inst = edges(m)
        assert in_class(inst, mu, F(-1), F(1), phi)
        assert inst.E(inst.tau_hat(mu)) - inst.gate(mu) == -phi and inst.bn() == 1
        assert inst.var(inst.tau_hat(mu)) == 2 * phi**2 / inst.n
        assert 4 * inst.size_share() == F(4, inst.n)  # sigma*^2 = psibar S
    # by homogeneity, sqrt(n) chi(phi, sd) = chi(h, h sqrt(2/n)) and sqrt(n) chi* = chi(h, 2)
    ratio = [chi(0.9, 1, (2 / n) ** 0.5) / chi(0.9, 1, 2) for n in (10**2, 10**4, 10**6)]
    assert ratio == sorted(ratio) and ratio[1] > 3.4
    assert chi(0.25, 1, (2 / 10**6) ** 0.5) < chi(0.25, 1, 2)  # no such reversal at alpha <= 1/2


def test_finding_C_eq_length1() -> None:
    """Line 2269 (eq. `eq:length1`) claims |I(beta, nu)| <= |I*| for every model. On a triangle with
    singleton clusters, range [-1, 1] and phi = 1/2, let mu_i = 1, lowered to 1/2 when both
    neighbors differ from i. Then the bias is 0, Var = 7/4 > 4/3 = sigma*^2, and the interval is 4
    to 6 percent longer than I*. On one edge a model can have Var = 17/8 > 2 = sigma*^2 with an
    interval that is still shorter than I*, so a large variance alone does not refute the line."""
    inst = Instance([[1, 2], [0, 2], [0, 1]], [0, 1, 2])
    phi = F(1, 2)

    def mu(i: int, d: tuple[bool, ...]) -> F:
        return 1 - phi if all(d[j] != d[i] for j in inst.nbrs[i]) else F(1)

    assert in_class(inst, mu, F(-1), F(1), phi)
    T = inst.tau_hat(mu)
    assert inst.E(T) - inst.gate(mu) == 0 and inst.bn() == 1
    assert inst.var(T) == F(7, 4) and 4 * inst.size_share() == F(4, 3)
    for alpha in (0.05, 0.25, 0.5):
        ratio = chi(alpha, 0, 1.75**0.5) / chi(alpha, 0.5, (4 / 3) ** 0.5)
        assert 1.04 < ratio < 1.06

    edge = edges(1)

    def nu(i: int, d: tuple[bool, ...]) -> F:
        return F(1) if i == 0 or d[0] == d[1] else F(1, 2)

    assert in_class(edge, nu, F(-1), F(1), phi)
    assert edge.var(edge.tau_hat(nu)) == F(17, 8) and 4 * edge.size_share() == 2
    assert edge.E(edge.tau_hat(nu)) - edge.gate(nu) == 0
    assert chi(0.05, 0, (17 / 8) ** 0.5) < chi(0.05, 0.5, 2**0.5)


def test_finding_D_hac_negative() -> None:
    """The appendix variance estimator on a path of 4 units, singleton clusters, constant outcomes
    Y = 1/2 and treatments (0, 1, 1, 0): X = (-1, 1, 1, -1), tau_hat = 0. Summed over dependent
    pairs only it is negative; summed over all pairs it is positive. Floating point."""
    import numpy as np

    inst = Instance([[1], [0, 2], [1, 3], [2]], [0, 1, 2, 3])
    dep = np.array([[float(inst.dep(i, j)) for j in range(4)] for i in range(4)])
    assert dep[0, 3] == 0 and dep.sum() == 14
    w, Q = np.linalg.eigh(dep)
    kernel = Q @ np.diag(np.maximum(w, 0)) @ Q.T
    assert np.linalg.eigvalsh(kernel - dep).min() > -1e-12  # K >= I(i ~ j)
    X = 2 * 0.5 * (2 * np.array([0, 1, 1, 0]) - 1.0)
    u = X - X.mean()
    prod = np.outer(u, u) * kernel / 16
    assert abs((prod * dep).sum() + 0.008512) < 1e-6
    assert abs(prod.sum() - 0.013292) < 1e-6


def test_finding_E_unobserved_graph_bias() -> None:
    """Remark `rem:unobserved_a` with a point prior: the worst-case bias is phi b_n, not
    phi b_n^2 (path of 3 units, clusters {0, 1}, {2}: b_n = 1/2)."""
    inst = Instance([[1], [0, 2], [1]], [0, 0, 1])
    phi = F(1, 4)
    ws = worst_outcome(inst, F(0), F(1), phi)
    assert inst.bn() == F(1, 2)
    bias = abs(inst.E(inst.tau_hat(ws)) - inst.gate(ws))
    assert bias == phi * inst.bn() != phi * inst.bn() ** 2


def saturation_bias(inst: Instance, mu, q1: F) -> F:
    """E tau_hat - tau under Assumption `ass:arbitrary_treatments` with q_0 = 1 - q_1."""
    total = F(0)
    for z in inst.assign:
        ps = [q1 if z[inst.clus[i]] else 1 - q1 for i in range(inst.n)]
        for d in itertools.product([False, True], repeat=inst.n):
            pr = inst.prob
            for i in range(inst.n):
                pr *= ps[i] if d[i] else 1 - ps[i]
            total += pr * F(2, inst.n) * sum((1 if d[i] else -1) * mu(i, d) for i in range(inst.n))
    return total - inst.gate(mu)


def test_finding_F_saturation_isolated_units() -> None:
    """Theorem C.5's bias phi {b + 4 q0 q1 (1 - b)} at q1 = 3/4. On an edge in one cluster it holds
    (3 phi/4). On two units without neighbors every outcome in the class has bias 0, while the
    formula still gives 3 phi/4."""
    q1, phi = F(3, 4), F(1, 2)
    formula = phi * 4 * q1 * (1 - q1)
    assert formula == F(3, 4) * phi
    edge = Instance([[1], [0]], [0, 0])
    ws = worst_outcome(edge, F(0), F(1), phi)
    assert edge.bn() == 0 and abs(saturation_bias(edge, ws, q1)) == formula
    alone = Instance([[], []], [0, 0])
    assert alone.bn() == 0
    for a, b in itertools.product([F(0), F(1, 3), F(1)], repeat=2):
        # without neighbors, an outcome in the class is a function of the unit's own treatment
        assert saturation_bias(alone, lambda i, d, a=a, b=b: a if d[i] else b, q1) == 0


def test_finding_G_calibration() -> None:
    """The insurance application: xi = 0.24/0.27^2 = 3.29. With psibar = (2 max(|psi_L|, |psi_R|))^2
    a binary outcome has psibar = 4 (xi = 54.9), or 1 after centering at 1/2 (xi = 13.7)."""
    phi2 = F(27, 100) ** 2
    assert round(float(F(24, 100) / phi2), 2) == 3.29
    assert round(float((2 * psi_max(F(0), F(1))) ** 2 / phi2), 1) == 54.9
    assert round(float((2 * psi_max(F(-1, 2), F(1, 2))) ** 2 / phi2), 1) == 13.7


def test_finding_H_vacuous_certificate_and_self_loops() -> None:
    """(i) On two disjoint edges X = vv', v = (1, 1, -1, -1), is feasible for the relaxation without
    optional constraints and has objective 0. (ii) Theorem 3.4 needs A_ii = 0: two units with
    self-loops joined by an edge."""
    v, nbrs = [1, 1, -1, -1], [[1], [0], [3], [2]]
    X = [[a * b for b in v] for a in v]
    assert all(X[i][i] == 1 for i in range(4))
    assert sum(map(sum, X)) == 0
    assert sum(1 - X[i][j] for i in range(4) for j in nbrs[i]) == 0  # z = 0
    loops = [[0, 1], [0, 1]]
    one, single = Instance(loops, [0, 0]), Instance(loops, [0, 1])
    psi = lphi2 = F(1)
    gamma = F(1)
    assert psi / lphi2 <= one.K * (1 - one.bn() ** 2) / gamma  # the rule of thumb holds
    b_one = psi * one.size_share() + lphi2 * one.bn() ** 2
    b_single = psi * single.size_share() + lphi2 * single.bn() ** 2
    assert (b_one, b_single) == (1, F(3, 4))


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))


# ---------------------------------------------------------------------------- arXiv v5
#
# v5 replaces the one-sided spillover condition by a Lipschitz condition in the share of treated
# neighbors, so mu_i(d, .) depends on the neighbors only through the number treated.


def random_in_lip_class(inst: Instance, L, R, w, rng: random.Random):
    """A random outcome that is w_i-Lipschitz in the treated share, in [L_i, R_i] (needs
    R_i - L_i >= 2 w_i). Lean `InLipClass`, `InLipClassHet`."""
    table: dict[tuple[int, bool], list[F]] = {}
    for i in range(inst.n):
        for own in (False, True):
            v = L[i] + w[i] + (R[i] - L[i] - 2 * w[i]) * F(rng.randint(0, 8), 8)
            vals = [v]
            for _ in inst.nbrs[i]:
                vals.append(vals[-1] + w[i] / inst.deg_c(i) * F(rng.randint(-4, 4), 4))
            table[(i, own)] = vals

    def mu(i: int, d: tuple[bool, ...]) -> F:
        return table[(i, d[i])][sum(1 for k in inst.nbrs[i] if d[k])]

    return mu


def cut_share(inst: Instance, i: int) -> F:
    """The paper's e_i (Lean `cutShare`)."""
    return F(sum(1 for j in inst.nbrs[i] if inst.clus[j] != inst.clus[i]), inst.deg_c(i))


def lip_worst(inst: Instance, R, w):
    """The least favorable outcome of Theorems 3.2 and C.1 (Lean `lipWorst`, `hetLipWorst`)."""

    def mu(i: int, d: tuple[bool, ...]) -> F:
        u = F(sum(1 for k in inst.nbrs[i] if d[k] != d[i]), inst.deg_c(i))
        e = cut_share(inst, i)
        return R[i] - w[i] * (min(u, e) if d[i] else max(e - u, F(0)))

    return mu


def spill_part(inst: Instance, mu):
    """H = (2/n) sum_i (2 D_i - 1)(mu_i(D) - mu_i(D_i 1)) (Lean `spillPart`)."""

    def f(z: tuple[bool, ...]) -> F:
        d = inst.lift(z)
        return F(2, inst.n) * sum(
            (1 if d[i] else -1) * (mu(i, d) - mu(i, (d[i],) * inst.n)) for i in range(inst.n)
        )

    return f


@pytest.mark.parametrize("seed", SEEDS)
@pytest.mark.parametrize("lam", [F(1), F(3)])
@pytest.mark.parametrize("het", [False, True])
def test_v5_theorems_3_2_and_C1(seed: int, lam: F, het: bool) -> None:
    """`mse_le`, `exists_var_ge`, `E_spillPart_sq_le`, `abs_E_linPart_mul_spillPart_le`,
    `varHalf_le_degree` and their versions with unit-specific ranges, at a spillover bound that is
    not small."""
    inst = random_instance(seed)
    n = inst.n
    rng = random.Random(seed + 900)
    if het:
        R = [F(rng.randint(2, 5)) for _ in range(n)]
        L = [-r * F(rng.randint(0, 2), 2) for r in R]
        A = [F(rng.randint(1, 4), 4) for _ in range(n)]
    else:
        L, R, A = [F(-1)] * n, [F(1)] * n, [F(1)] * n
    phi = F(1)
    w = [phi * a for a in A]
    ba = bn_alpha(inst, A)
    m = F(max(inst.sizes()), n)
    top = max(2 * max(abs(a), abs(b)) for a, b in zip(L, R))
    lead = het_lead(inst, L, R)
    target = lead + lam * phi**2 * ba**2
    for mu in (random_in_lip_class(inst, L, R, w, rng), lip_worst(inst, R, w)):
        tau = inst.tau_hat(mu)
        var, bias = inst.var(tau), inst.E(tau) - inst.gate(mu)
        spill = spill_part(inst, mu)
        assert abs(bias) <= phi * ba
        assert inst.E(lambda z: spill(z) ** 2) <= phi**2 * ba**2 + 2 * m * phi**2 * ba
        cross = inst.E(lambda z: (tau(z) - inst.gate(mu) - spill(z)) * spill(z))
        assert abs(cross) <= 2 * top * m * phi * ba
        assert var + lam * bias**2 <= target + 6 * top * m * phi * ba
        if not het:  # Lemma B.8, squared to stay in exact arithmetic
            cube = F(sum(len(inst.nbrs[i]) ** 3 for i in range(n)), n)
            rest = var - lead - 2 * top * m * phi * ba
            assert rest <= 0 or rest**2 <= (m * phi**2) ** 2 * ba * cube
    worst = lip_worst(inst, R, w)
    tau = inst.tau_hat(worst)
    assert abs(inst.E(tau) - inst.gate(worst)) == phi * ba  # Lemma 3.1 and Theorem C.1, bias
    assert inst.var(tau) >= lead - 2 * top * m * phi * ba


def test_v5_theorem_4_2_above_half() -> None:
    """Theorem 4.2 prints no range for alpha. On n/2 edges with singleton clusters, range [-1, 1]
    and phi_n = 1/sqrt(n), mu_i = phi_n (d_partner - 1/2) is in the class with |bias| = phi_n and
    Var = 2 phi_n^2/n, and its interval alone is over 2.8 times |I*| at alpha = 0.9."""
    for n in (2, 4, 6):  # the moments, with phi = 1
        inst = Instance([[i ^ 1] for i in range(n)], list(range(n)))

        def mu(i: int, d: tuple[bool, ...]) -> F:
            return F(int(d[i ^ 1])) - F(1, 2)

        tau = inst.tau_hat(mu)
        assert abs(inst.E(tau) - inst.gate(mu)) == 1 and inst.bn() == 1
        assert inst.var(tau) == F(2, n)
    for n in (100, 10_000):
        phi = n**-0.5
        ratio = chi(0.9, phi, phi * (2 / n) ** 0.5) / chi(0.9, phi, 2 * n**-0.5)
        assert ratio > 2.8
    # phi = c/sqrt(n) gives the limit c/chi(c, 2), above 1 iff Phi(c) > 3/2 - alpha
    for alpha in (0.51, 0.6, 0.75, 0.9):
        assert 10 / chi(alpha, 10, 2) > 1
    assert 1 / chi(0.6, 1, 2) < 1  # c = 1 is not enough here


@pytest.mark.parametrize("seed", SEEDS)
def test_v5_optimality_gap(seed: int) -> None:
    """Corollary 3.2 (`branch_and_bound_optimality`): with valid lower bounds v_K, a clustering
    that meets the stopping rule is within 1 + eps of the best admissible one. Also `div_le_sdpR`,
    R_n >= xi/K."""
    rng = random.Random(seed)
    n, xi, gamma = 5, F(rng.randint(1, 6), 2), F(3, 2)
    nb = random_graph(n, 0.5, rng)
    best: dict[int, F] = {}
    for K in (2, 3):
        vals = []
        for clus in itertools.product(range(K), repeat=n):
            sizes = [clus.count(k) for k in range(K)]
            if min(sizes) == 0 or max(sizes) > gamma * n / K:
                continue
            inst = Instance(nb, list(clus))
            r = xi * inst.size_share() + inst.bn() ** 2
            assert r >= xi / K
            vals.append(r)
        best[K] = min(vals)
        for eps in (F(1, 10), F(1, 2)):
            v = [(1 - F(rng.randint(0, 3), 10)) * best[k] for k in best]  # valid lower bounds
            opt = min(best.values())
            assert all(r / opt <= 1 + eps for r in vals if r <= (1 + eps) * min(v))


@pytest.mark.parametrize("seed", SEEDS)
def test_v5_minimax_gap(seed: int) -> None:
    """Theorem 3.5's U_n and Corollary 3.3's Hoeffding step (`exists_isMaxOn_spreadGain`,
    `one_sub_spreadProb_le`): 0 <= U_n < 1, and 1 - p_eta <= n exp(-eta^2 / (2 a_n))."""
    rng = random.Random(seed)
    n, lam, phi, psibar = 6, F(rng.randint(1, 4)), F(1, 2), F(4)
    inst = Instance(random_graph(n, 0.6, rng), [i if i < 4 else rng.randrange(4) for i in range(n)])
    outside = [[j for j in inst.nbrs[i] if inst.clus[j] != inst.clus[i]] for i in range(n)]
    share = [
        F(sum(inst.clus[j] == k for j in out), len(out)) for out in outside if out for k in range(4)
    ]
    a = max(share, default=F(0))
    # the smallest opposite-treatment share, per assignment
    low = []
    for z in itertools.product((0, 1), repeat=4):
        d = [z[c] for c in inst.clus]
        low.append(
            min((F(sum(d[j] != d[i] for j in o), len(o)) for i, o in enumerate(outside) if o),
                default=F(1, 2))
        )  # fmt: skip

    def p(eta: F) -> F:
        return F(sum(x >= (1 - eta) / 2 for x in low), len(low))

    # the gain can only peak at a jump of p, that is at eta = 1 - 2 * share, or at 0
    grid = {F(0), F(1)} | {1 - 2 * x for x in low if x <= F(1, 2)}
    gain = {e: (1 - e) ** 2 * p(e) / (p(e) + lam * (1 - p(e))) for e in grid}
    best = max(gain.values())
    assert all(
        (1 - e) ** 2 * p(e) / (p(e) + lam * (1 - p(e))) <= best for e in (F(k, 40) for k in range(41))
    )
    bias = lam * phi**2 * inst.bn() ** 2
    gap = bias / (psibar * inst.size_share() + bias) * (1 - best)
    assert 0 <= gap < 1
    if a > 0:
        assert all(1 - p(e) <= n * math.exp(-float(e * e / (2 * a))) + 1e-12 for e in grid)


@pytest.mark.parametrize("seed", SEEDS)
def test_v5_two_point_models(seed: int) -> None:
    """The construction behind Theorem 3.5 (`twoPoint_inLipClass`): both models are in the class,
    and they give the same observed outcomes at every assignment in E_eta."""
    rng = random.Random(seed)
    n, psiR = 5, F(1)
    phi, eta = F(rng.randint(1, 4), 2), F(rng.randint(0, 4), 4)
    clus = [i if i < 3 else rng.randrange(3) for i in range(n)]
    inst = Instance(random_graph(n, 0.6, rng), clus)
    x = [(rng.randint(0, 1), rng.randint(0, 1)) for _ in range(3)]
    h = [(1 - eta) / 2 * cut_share(inst, i) for i in range(n)]

    def opp(i: int, d: tuple[bool, ...]) -> F:
        return F(sum(d[j] != d[i] for j in inst.nbrs[i]), inst.deg_c(i))

    def model(s: int):
        def mu(i: int, d: tuple[bool, ...]) -> F:
            base = (psiR - phi * h[i]) * (2 * x[clus[i]][int(d[i])] - 1)
            return base + s * (2 * int(d[i]) - 1) * phi * max(h[i] - opp(i, d), F(0))

        return mu

    plus, minus = model(1), model(-1)
    for i in range(n):
        for mu in (plus, minus):
            by_arm: dict[bool, dict[F, F]] = {False: {}, True: {}}
            for d in itertools.product((False, True), repeat=n):
                y = mu(i, d)
                assert abs(y) <= psiR
                assert by_arm[d[i]].setdefault(opp(i, d), y) == y
            for arm in by_arm.values():
                for (u, y), (v, w) in itertools.combinations(arm.items(), 2):
                    assert abs(y - w) <= phi * abs(u - v)
    for z in itertools.product((False, True), repeat=3):
        d = inst.lift(z)
        if all(opp(i, d) >= h[i] for i in range(n)):  # the event E_eta
            assert all(plus(i, d) == minus(i, d) for i in range(n))
