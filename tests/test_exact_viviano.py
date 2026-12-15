# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/Viviano/`.

Viviano, Lei, Imbens, Karrer, Schrijvers & Shi (arXiv:2310.14983v4), "Causal clustering".
Every design check enumerates all 2^K cluster coin flips at p = 1/2 and computes in exact rational
arithmetic (`fractions.Fraction`). The exception is the Theorem 5.1 check, where `chi` and the
normal quantile are floats (the probabilities are still exact).

Model (Assumptions 1, 2, 4): an undirected graph, a clustering, and outcomes
`mu_i(d_i, d_{N_i})` in `[psiL, psiR]` that move away from the all-control (all-treated) outcome
by at most `phi / max(1, deg_i)` per treated (untreated) neighbor. Estimator (eq.
`eqn:estimatormain`): `tau_hat = (2/n) sum_i (2 D_i - 1) Y_i`.

Lean names mirrored: `summand`, `closedClusters`, `DepPair`, `depCount`, `mainVar` (V0),
`sizeShare` (S), `psiMax` (Psi), `psiBar` (= (2 Psi)^2), `nMax`, `locRate`, `worstOutcome`,
`worstOutcomeL`, `sdpR`, `regretRatio`, `sdp_lower_pair`, `literal_xi_misranks`, `chi`,
`miss_le_chebyshev`, `hetLead`, `bnAlpha`, `hetOutcome`, `mixed_sign_counterexample`,
`het_witness`, `randTarget`, `randKappa`, `random_witness`. Not mirrored: the Rinott branch (`kolmogorov_tauHat`, `miss_le_max`), whose
error exceeds 1 on enumerable graphs, and the asymptotic statements.
"""

from __future__ import annotations

import itertools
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



# ---------------------------------------------------------------------------- Theorem 3.3, both branches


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
    bstar = {k: psibar * c.size_share() + lphi2 * c.bn() ** 2 for k, c in (("one", one), ("sing", sing))}
    assert bstar == {"one": 1, "sing": F(9, 2)}
    assert design_R(one, F(4)) == 4 and design_R(sing, F(4)) == 3
    for c in (one, sing):  # `worstMSE_eq_mul_sdpR`
        assert psibar * c.size_share() + lphi2 * c.bn() ** 2 == lphi2 * design_R(c, psibar / lphi2)


@pytest.mark.parametrize(
    "nbrs", [[[1], [0, 2], [1, 3], [2]], [[1, 2], [0, 2], [0, 1, 3], [2]], [[1, 2, 3], [0], [0], [0]]]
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
    then bounds the singleton design's B* against one cluster (`sdp_certificate_worstMSE_witness`)."""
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


# ---------------------------------------------------------------------------- Theorem 5.1, Chebyshev branch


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
    """`thm:worst_case_heterogeneous` (`hetVar_bounds`, `hetMSE_bounds`, `hetMSE_rel`)."""
    inst = random_instance(seed)
    rng = random.Random(seed + 500)
    L, R, A = het_ranges(inst.n, sign, rng)
    phi = F(1, 2)
    Psi = max(max(abs(a), abs(b)) for a, b in zip(L, R))
    S, n = inst.size_share(), inst.n
    rate = phi * min(n, inst.n_max() ** 2)
    lead, ba = het_lead(inst, L, R), bn_alpha(inst, A)
    err = 68 * Psi * rate * S
    bstar = lead + lam * phi**2 * ba**2
    # the relative form: gamma = max size * K / n, low = average psibar
    gamma = F(max(inst.sizes()) * inst.K, n)
    low = sum((2 * max(abs(a), abs(b)) for a, b in zip(L, R)), F(0)) / n
    assert lead >= low**2 / inst.K  # `hetLead_ge` (Cauchy-Schwarz, line 2861)
    assert S <= gamma / inst.K  # `sizeShare_le_of_size`
    kappa = 68 * Psi * gamma * rate / low**2
    # every outcome in the class
    mu = random_in_het_class(inst, L, R, phi, A, rng)
    assert in_het_class(inst, mu, L, R, phi, A)
    var = inst.var(inst.tau_hat(mu))
    bias = inst.E(inst.tau_hat(mu)) - inst.gate(mu)
    assert abs(bias) <= phi * ba  # `abs_biasHalf_het_le`
    assert inst.main_var(mu) <= lead  # `mainVar_le_hetLead`
    assert var <= lead + 64 * Psi * rate * S  # `varHalf_het_le`
    assert var + lam * bias**2 <= bstar + err
    assert var + lam * bias**2 <= bstar * (1 + kappa)
    # the paper's construction
    ws = het_outcome(inst, L, R, phi, A, sign)
    assert in_het_class(inst, ws, L, R, phi, A)
    var = inst.var(inst.tau_hat(ws))
    bias = inst.E(inst.tau_hat(ws)) - inst.gate(ws)
    assert abs(bias) == phi * ba  # `biasHalf_hetOutcome`
    assert inst.main_var(ws) >= lead - 4 * Psi * phi * S  # `mainVar_hetOutcome_ge`
    assert var >= lead - err  # `varHalf_hetOutcome_ge`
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
    variance lies in [5 - 17/25, 5 + 17/25]."""
    inst = Instance([[1], [0]], [0, 1])  # unit 0 = (0, false), unit 1 = (0, true)
    L, R, A = [F(0), F(-1)], [F(1), F(2)], [F(1, 2), F(1)]
    phi = F(1, 100)
    assert het_lead(inst, L, R) == 5 and bn_alpha(inst, A) == F(3, 4)
    ws = het_outcome(inst, L, R, phi, A, "R")
    var = inst.var(inst.tau_hat(ws))
    assert abs(inst.E(inst.tau_hat(ws)) - inst.gate(ws)) == F(3, 400)
    assert 5 - F(17, 25) <= var <= 5 + F(17, 25)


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


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
