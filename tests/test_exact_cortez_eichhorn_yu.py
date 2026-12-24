# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/CortezEichhornYu/`.

Cortez, Eichhorn & Yu (arXiv:2205.14552v4), staggered rollout designs. Every check enumerates
the design and computes in exact rational arithmetic (`fractions.Fraction`).

Model: `Y_i(z) = sum_S c_{i,S} prod_{j in S} z_j` over sets `S` of size at most beta.
Staggered BRD: each unit draws an entry stage `v in {0, ..., T+1}` independently with
`P(v <= t) = p_t` (`v = T+1` means never treated); stage-t treatment is `z^t_i = [v_i <= t]`.
Estimator: `sum_t w_t * mean_i Y_i(z^t)` with Lagrange weights `w_t = l_t(1) - l_t(0)` on the
nodes `p_0, ..., p_T` (`est`, `wt` in Lean).
"""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------- helpers


def lag(x: list[F], t: int, y: F) -> F:
    """Lagrange basis polynomial l_t(y) on the nodes x (Lean `lag`)."""
    out = F(1)
    for s, xs in enumerate(x):
        if s != t:
            out *= (y - xs) / (x[t] - xs)
    return out


def weights(x: list[F]) -> list[F]:
    """Lagrange weights w_t = l_t(1) - l_t(0) (Lean `wt`)."""
    return [lag(x, t, F(1)) - lag(x, t, F(0)) for t in range(len(x))]


def subsets_upto(units: range, beta: int) -> list[frozenset[int]]:
    return [
        frozenset(c) for k in range(beta + 1) for c in itertools.combinations(units, k)
    ]


def random_model(
    n: int, beta: int, rng: random.Random, nbr: dict[int, list[int]] | None = None
) -> dict[tuple[int, frozenset[int]], F]:
    """Random coefficients c_{i,S} with |S| <= beta, supported on S subset of nbr[i]."""
    c: dict[tuple[int, frozenset[int]], F] = {}
    for i in range(n):
        pool = nbr[i] if nbr is not None else list(range(n))
        for k in range(beta + 1):
            for S in itertools.combinations(pool, k):
                c[(i, frozenset(S))] = F(rng.randint(-5, 5), rng.randint(1, 4))
    return c


def outcome(c, i: int, z: tuple[bool, ...]) -> F:
    return sum((v for (j, S), v in c.items() if j == i and all(z[k] for k in S)), F(0))


def tte(c, n: int) -> F:
    ones = (True,) * n
    zeros = (False,) * n
    return sum((outcome(c, i, ones) - outcome(c, i, zeros) for i in range(n)), F(0)) / n


def stage_mass(p: list[F]) -> list[F]:
    """P(v = k) for k = 0..T+1 (Lean `Schedule.mass`)."""
    cdf = [F(0), *p, F(1)]
    return [cdf[k + 1] - cdf[k] for k in range(len(p) + 1)]


def brd(n: int, p: list[F]):
    """All entry-stage vectors with their probabilities under the staggered BRD."""
    mass = stage_mass(p)
    for v in itertools.product(range(len(p) + 1), repeat=n):
        pr = math.prod((mass[k] for k in v), start=F(1))
        if pr:
            yield v, pr


def est(c, n: int, x: list[F], v: tuple[int, ...]) -> F:
    w = weights(x)
    total = F(0)
    for t, wt in enumerate(w):
        z = tuple(vi <= t for vi in v)
        total += wt * sum((outcome(c, i, z) for i in range(n)), F(0)) / n
    return total


def moments(design, f) -> tuple[F, F]:
    m1 = F(0)
    m2 = F(0)
    for v, pr in design:
        y = f(v)
        m1 += pr * y
        m2 += pr * y * y
    return m1, m2 - m1 * m1


def var_flat(c, n: int, x: list[F], p: list[F]) -> F:
    """Lean `var_est_eq` with `E_mono_mul`: sum over (i,t,S), (i',t',S') of
    coef * coef' * (p_min^|S cap S'| p_t^|S - S'| p_t'^|S' - S| - p_t^|S| p_t'^|S'|)."""
    w = weights(x)
    idx = [(i, t, S) for (i, S) in c for t in range(len(x))]
    total = F(0)
    for i, t, S in idx:
        a = w[t] / n * c[(i, S)]
        for i2, t2, S2 in idx:
            b = w[t2] / n * c[(i2, S2)]
            pm = p[min(t, t2)]
            joint = pm ** len(S & S2) * p[t] ** len(S - S2) * p[t2] ** len(S2 - S)
            total += a * b * (joint - p[t] ** len(S) * p[t2] ** len(S2))
    return total


# ---------------------------------------------------------------------------- Lagrange


def test_lagrange_weights_reproduce_polynomials():
    """`sum_wt_pow`: sum_t w_t x_t^k = 1 - 0^k for k <= T; `sum_wt` = 0."""
    x = [F(1, 7), F(1, 3), F(1, 2), F(5, 6)]
    w = weights(x)
    assert sum(w) == 0
    for k in range(len(x)):
        assert sum(wt * xt**k for wt, xt in zip(w, x, strict=True)) == (
            1 if k > 0 else 0
        )


def test_wt_two_nodes():
    """`wt_two_nodes`: w = (-1/(x1-x0), 1/(x1-x0))."""
    x = [F(1, 5), F(2, 3)]
    assert weights(x) == [-1 / (x[1] - x[0]), 1 / (x[1] - x[0])]


def test_abs_wt_bound():
    """`abs_wt_le`: |w_t| <= 2 / Delta^T for nodes in [0, 1] with gaps >= Delta."""
    x = [F(0), F(1, 4), F(1, 2), F(3, 4)]
    delta = F(1, 4)
    T = len(x) - 1
    for wt in weights(x):
        assert abs(wt) <= 2 / delta**T


# ---------------------------------------------------------------------------- BRD


@pytest.mark.parametrize(
    "p",
    [
        [F(0), F(1, 3), F(2, 3)],
        [F(1, 5), F(1, 2), F(4, 5)],  # p_0 > 0: unbiasedness does not need p_0 = 0
        [F(0), F(1, 4), F(1, 2), F(3, 4)],  # T > beta
    ],
)
def test_unbiased_bernoulli(p):
    """`unbiased_bernoulli`: E[est] = TTE for beta <= T, distinct p_t."""
    rng = random.Random(1)
    n, beta = 3, 2
    c = random_model(n, beta, rng)
    mean, _ = moments(brd(n, p), lambda v: est(c, n, p, v))
    assert mean == tte(c, n)


def test_biased_when_beta_exceeds_T():
    """The degree condition is needed: beta = 2 > T = 1 is biased for this model."""
    n = 2
    c = {(0, frozenset({0, 1})): F(1)}
    p = [F(0), F(1, 2)]
    mean, _ = moments(brd(n, p), lambda v: est(c, n, p, v))
    assert tte(c, n) == F(1, 2)
    assert mean != tte(c, n)


def test_exact_variance_flat_formula():
    """`var_est_eq`: the enumerated variance equals the flat covariance sum."""
    rng = random.Random(2)
    n, beta = 3, 2
    p = [F(1, 6), F(1, 2), F(5, 6)]
    c = random_model(n, beta, rng)
    _, var = moments(brd(n, p), lambda v: est(c, n, p, v))
    assert var == var_flat(c, n, p, p)


def test_variance_bound_theorem1():
    """`var_bernoulli_le`: Var <= 4 (T+1)^2 d_in d_out Y^2 / (n Delta^{2T})."""
    rng = random.Random(3)
    n, beta = 4, 2
    nbr = {i: sorted({i, (i + 1) % n}) for i in range(n)}  # cycle, in-neighbourhood
    c = random_model(n, beta, rng, nbr)
    p = [F(0), F(1, 4), F(1, 2)]
    delta = F(1, 4)
    T = len(p) - 1
    d_in = max(len(nbr[i]) for i in range(n))
    d_out = max(sum(j in nbr[i] for i in range(n)) for j in range(n))
    Y = max(sum(abs(v) for (i, _), v in c.items() if i == k) for k in range(n))
    _, var = moments(brd(n, p), lambda v: est(c, n, p, v))
    bound = 4 * (T + 1) ** 2 * d_in * d_out * Y**2 / (n * delta ** (2 * T))
    assert var <= bound


def test_noise_variance():
    """`var_estObs`: Var = Var(est) + sigma^2/n sum_t w_t^2, Rademacher noise sigma^2 = 1."""
    rng = random.Random(4)
    n, beta = 2, 1
    p = [F(0), F(1, 2)]
    c = random_model(n, beta, rng)
    w = weights(p)
    m1 = m2 = F(0)
    for v, pr in brd(n, p):
        base = est(c, n, p, v)
        for eps in itertools.product([-1, 1], repeat=n * len(p)):
            noise = sum(
                (
                    w[t] * F(eps[i * len(p) + t]) / n
                    for i in range(n)
                    for t in range(len(p))
                ),
                F(0),
            )
            q = pr / 2 ** (n * len(p))
            y = base + noise
            m1 += q * y
            m2 += q * y * y
    _, var0 = moments(brd(n, p), lambda v: est(c, n, p, v))
    assert m1 == tte(c, n)
    assert m2 - m1 * m1 == var0 + F(1, n) * sum(wt * wt for wt in w)


# ---------------------------------------------------------------------------- beta = 1


def direct(c, n: int, j: int) -> F:
    return sum((c.get((i, frozenset({j})), F(0)) for i in range(n)), F(0))


def test_linear_bernoulli_exact():
    """`var_linear_bernoulli_eq`: T = 1, p = (0, p): Var = (1-p)/(n^2 p) sum_j direct_j^2."""
    rng = random.Random(5)
    n = 3
    c = random_model(n, 1, rng)
    for pp in [F(1, 3), F(1, 2), F(3, 4)]:
        p = [F(0), pp]
        _, var = moments(brd(n, p), lambda v, p=p: est(c, n, p, v))
        K = sum(direct(c, n, j) ** 2 for j in range(n))
        assert var == (1 - pp) / (n * n * pp) * K


def stage_var(alpha: list[F], p: list[F]) -> F:
    """Lean `stageVar`: Var of sum_t alpha_t [v <= t] for one unit."""
    mass = stage_mass(p)
    vals = [
        sum((a for t, a in enumerate(alpha) if v <= t), F(0)) for v in range(len(p) + 1)
    ]
    m1 = sum((m * x for m, x in zip(mass, vals, strict=True)), F(0))
    m2 = sum((m * x * x for m, x in zip(mass, vals, strict=True)), F(0))
    return m2 - m1 * m1


def test_var_estW_linear():
    """`var_estW_linear`: Var = (1/n^2) sum_j direct_j^2 * stageVar(alpha)."""
    rng = random.Random(6)
    n = 3
    c = random_model(n, 1, rng)
    p = [F(1, 5), F(1, 2), F(4, 5)]
    alpha = [F(2), F(-3), F(1, 2)]

    def estW(v):
        return sum(
            (
                a
                * sum(
                    (outcome(c, i, tuple(vi <= t for vi in v)) for i in range(n)), F(0)
                )
                / n
                for t, a in enumerate(alpha)
            ),
            F(0),
        )

    _, var = moments(brd(n, p), estW)
    K = sum(direct(c, n, j) ** 2 for j in range(n))
    assert var == K / n**2 * stage_var(alpha, p)


def test_extra_points_dont_help():
    """`stageVar_ge`, `stageVar_endpoint`, `stageVar_eq_min_iff` (Appendix theorem): every
    weighting with sum alpha = 0 and sum alpha p = 1 has stageVar >= 1/(p_T - p_0) - 1, with
    equality only at the endpoint weights."""
    p = [F(1, 10), F(1, 3), F(1, 2), F(4, 5)]
    T = len(p) - 1
    bound = 1 / (p[T] - p[0]) - 1
    endpoint = [-1 / (p[T] - p[0]), F(0), F(0), 1 / (p[T] - p[0])]
    assert sum(endpoint) == 0
    assert sum(a * q for a, q in zip(endpoint, p, strict=True)) == 1
    assert stage_var(endpoint, p) == bound
    # Lagrange weights for the polynomial estimator are one unbiased choice.
    w = weights(p)
    assert stage_var(w, p) > bound
    rng = random.Random(7)
    for _ in range(200):
        # random alpha on the affine set {sum = 0, sum alpha p = 1}
        free = [F(rng.randint(-9, 9), rng.randint(1, 5)) for _ in range(T - 1)]
        # solve for alpha_0, alpha_T
        r0 = -sum(free, F(0))
        r1 = 1 - sum((a * q for a, q in zip(free, p[1:T], strict=True)), F(0))
        aT = (r1 - r0 * p[0]) / (p[T] - p[0])
        a0 = r0 - aT
        alpha = [a0, *free, aT]
        sv = stage_var(alpha, p)
        assert sv >= bound
        assert (sv == bound) == (alpha == endpoint)


def test_extra_points_coincident_intermediates():
    """`stageVar_ge` needs only p_0 < p_T: coincident intermediate nodes still obey the bound."""
    p = [F(1, 5), F(1, 2), F(1, 2), F(3, 5)]
    bound = 1 / (p[-1] - p[0]) - 1
    for alpha in ([F(-5, 2), F(1), F(-1), F(5, 2)], [F(-5, 2), F(0), F(0), F(5, 2)]):
        assert sum(alpha) == 0
        assert sum(a * q for a, q in zip(alpha, p, strict=True)) == 1
        assert stage_var(alpha, p) >= bound


# ---------------------------------------------------------------------------- CRD


def crd(n: int, k: list[int]):
    """Staggered CRD: uniform over entry-stage vectors with #{v_i <= t} = k_t for all t."""
    T = len(k) - 1
    supp = [
        v
        for v in itertools.product(range(T + 2), repeat=n)
        if all(sum(vi <= t for vi in v) == k[t] for t in range(T + 1))
    ]
    for v in supp:
        yield v, F(1, len(supp))


def test_crd_marginal_is_complete_randomization():
    """`Counts.choose_mul_E_mono`: C(n,|S|) E[prod_S z^t] = C(k_t, |S|)."""
    n, k = 4, [1, 2, 4]
    for t in range(len(k)):
        for m in range(n + 1):
            for S in itertools.combinations(range(n), m):
                mean, _ = moments(
                    crd(n, k), lambda v, S=S, t=t: F(all(v[j] <= t for j in S))
                )
                assert math.comb(n, m) * mean == math.comb(k[t], m)


@pytest.mark.parametrize("k", [[0, 2, 4], [1, 2, 3], [0, 1, 2, 4]])
def test_unbiased_crd(k):
    """`unbiased_crd`: E[est with nodes k_t/n] = TTE under the staggered CRD."""
    rng = random.Random(8)
    n, beta = 4, 2
    c = random_model(n, beta, rng)
    x = [F(kt, n) for kt in k]
    mean, _ = moments(crd(n, k), lambda v: est(c, n, x, v))
    assert mean == tte(c, n)


def test_crd_not_bernoulli_moments():
    """Under CRD the bracket [k/n]^m differs from (k/n)^m, so the Bernoulli moments do not
    transfer; unbiasedness still holds because both are degree-m polynomials in k/n."""
    n, kt, m = 4, 2, 2
    assert F(math.comb(kt, m), math.comb(n, m)) != F(kt, n) ** m


# ---------------------------------------------------------------------------- finding 2


def bracket(k: int, n: int, m: int) -> F:
    """The paper's [k/n]^m = C(k, m) / C(n, m) (eq. `eq:bracket_def`)."""
    return F(math.comb(k, m), math.comb(n, m))


def test_crazy_bound():
    """Finding 2, `crazy_bound`, `crazy_bound_bracket`: with k = pn treated, a, b <= k <= n,
    k > 0 and a + b <= n, 0 <= 1 - [(k-a)/(n-a)]^b / [k/n]^b <= ab/k. The constant 1 is attained."""
    attained = False
    for n in range(1, 25):
        for k in range(1, n + 1):
            for b in range(k + 1):
                for a in range(min(k, n - b) + 1):
                    ratio = bracket(k - a, n - a, b) / bracket(k, n, b)
                    assert 0 <= 1 - ratio <= F(a * b, k)
                    attained |= a * b > 0 and 1 - ratio == F(a * b, k)
    assert attained


def test_crazy_bound_needs_a_le_k():
    """Finding 2: with a > pn the bracket's numerator is negative and no uniform constant works:
    n = 100, pn = 1, a = 99, b = 1 gives |ratio - 1| = 9801 against ab/(pn) = 99."""
    n, k, a = 100, 1, 99
    ratio = F(k - a, n - a) / F(k, n)
    assert abs(ratio - 1) == 9801
    assert F(a, k) == 99


def test_crazy_bound_printed_sum_is_empty_at_b_1():
    """Finding 2: the printed expansion stops at j = b - 1, so for b = 1 it would give ratio = 1.
    The true ratio at n = 6, pn = 3, a = 1 is 4/5."""
    assert bracket(2, 5, 1) / bracket(3, 6, 1) == F(4, 5)


def test_scaled_crazy_bound():
    """`choose_le_choose_sub_add` and `scaled_crazy_bound`: for a <= k <= n and a + b <= n,
    C(k, b) <= C(k-a, b) + a C(k-1, b-1) and 0 <= [k/n]^b - [(k-a)/(n-a)]^b <= ab/n."""
    attained = False
    for n in range(1, 31):
        for k in range(n + 1):
            for a in range(k + 1):
                for b in range(n - a + 1):
                    d = bracket(k, n, b) - bracket(k - a, n - a, b)
                    assert 0 <= d <= F(a * b, n)
                    attained |= a * b > 0 and d == F(a * b, n)
                    if b > 0 and k > 0:
                        assert math.comb(k, b) <= math.comb(k - a, b) + a * math.comb(k - 1, b - 1)
    assert attained


def test_crd_cross_stage_moments():
    """`Counts.choose_mul_E_mono_pair`, `cov_mono_pair`, `abs_cov_mono_pair_le`,
    `abs_cov_mono_disjoint_le`: for disjoint S, S' and t <= t',
    C(n,a) C(n-a,b) E[prod_S z^t prod_S' z^t'] = C(k_t,a) C(k_t'-a,b), the covariance is
    [k_t/n]^a ([(k_t'-a)/(n-a)]^b - [k_t'/n]^b), and |Cov| <= ab/n <= beta^2/n.
    The display is not symmetric in t, t'."""
    n, k = 5, [0, 1, 3, 4]
    design = list(crd(n, k))
    asym = False
    for t in range(len(k)):
        for t2 in range(len(k)):
            for a in range(3):
                for S in itertools.combinations(range(n), a):
                    rest = [j for j in range(n) if j not in S]
                    for b in range(min(3, len(rest)) + 1):
                        for S2 in itertools.combinations(rest, b):
                            def f(v, S=S, S2=S2, t=t, t2=t2):
                                return F(all(v[j] <= t for j in S) and all(v[j] <= t2 for j in S2))
                            joint, _ = moments(design, f)
                            m1, _ = moments(design, lambda v, S=S, t=t: F(all(v[j] <= t for j in S)))
                            m2, _ = moments(design, lambda v, S2=S2, t2=t2: F(all(v[j] <= t2 for j in S2)))
                            cov = joint - m1 * m2
                            if t <= t2:
                                assert math.comb(n, a) * math.comb(n - a, b) * joint == math.comb(
                                    k[t], a
                                ) * math.comb(max(k[t2] - a, 0), b)
                                assert cov == bracket(k[t], n, a) * (
                                    bracket(max(k[t2] - a, 0), n - a, b) - bracket(k[t2], n, b)
                                )
                            else:
                                alt = bracket(k[t], n, a) * bracket(max(k[t2] - a, 0), n - a, b)
                                asym |= a > 0 and b > 0 and joint != alt
                            assert abs(cov) <= F(a * b, n)
    assert asym


def test_crd_variance_theorem2():
    """`var_crd_le`, `var_crd_obs_le`, `var_crd_obs_le_paper`: under the staggered CRD,
    (a smoke test: the (n/Delta)^{2T} factor makes these bounds loose; see
    `test_crd_variance_intermediate_and_B2` for the sharp intermediate steps)
    Var <= 4(T+1)^2 Y^2 (d_in d_out/n + beta^2/n) (n/Delta)^{2T}, and with noise
    + 4(T+1) sigma^2 (n/Delta)^{2T}/n (Rademacher noise, exact Var_obs = Var + sigma^2/n sum w^2)."""
    rng = random.Random(11)
    n, beta = 5, 2
    nbr = {i: [i, (i + 1) % n] for i in range(n)}
    d_in = 2
    d_out = max(sum(j in nbr[i] for i in range(n)) for j in range(n))
    for k in ([0, 2, 4], [1, 3, 5], [0, 1, 3, 5]):
        T = len(k) - 1
        c = random_model(n, beta, rng, nbr)
        Y = max(sum((abs(v) for (i, S), v in c.items() if i == ii), F(0)) for ii in range(n))
        delta = min(k[t + 1] - k[t] for t in range(T))
        x = [F(kt, n) for kt in k]
        mean, var = moments(crd(n, k), lambda v: est(c, n, x, v))
        assert mean == tte(c, n)
        scale = F(n, delta) ** (2 * T)
        bound = 4 * (T + 1) ** 2 * Y**2 * (F(d_in * d_out, n) + F(beta**2, n)) * scale
        assert var <= bound
        w = weights(x)
        var_obs = var + F(1, n) * sum(wt * wt for wt in w)
        noise = F(4 * (T + 1), n) * scale
        assert var_obs <= bound + noise
        k1 = k[1]
        if k1 > 0:
            paper = 4 * (T + 1) ** 2 * Y**2 * (F(d_in * d_out, n) + F(beta**2, k1)) * scale
            assert var_obs <= paper + noise


def test_crd_variance_intermediate_and_B2():
    """Sharper check of Theorem 2's proof than `test_crd_variance_theorem2`, whose (n/Delta)^{2T}
    factor makes the final bound loose. Checks, exactly:
    - the realized B2* = max |Cov(z^t_S, z^t'_S')| over disjoint |S|, |S'| <= beta and all
      t, t' <= T is at most beta^2/n (`abs_cov_mono_disjoint_le`);
    - `var_est_le_cov` with B = B2* and with B = beta^2/n, before the weights are
      bounded: Var <= (1/n^2)(sum|w|)^2 sum_{i,i'} ([N_i cap N_i' != 0] + B) A_i A_i';
    - the witness `WitnessCRD.variance_crd_two_stage` (T = 2, Y_0 = z_0, Y_1 = z_1, Y_2 = 0,
      counts (0, 1, 2)): exact Var = 2/9 <= 1944, with a nonzero cross-stage, cross-unit
      covariance. (With Y_i = z_i for all i the estimator is constant under CRD.)"""
    rng = random.Random(13)
    n, beta = 5, 2
    nbr = {i: [i, (i + 1) % n] for i in range(n)}
    for k in ([0, 2, 4], [1, 3, 5], [0, 1, 3, 5]):
        T = len(k) - 1
        design = list(crd(n, k))
        b2 = F(0)
        sets = subsets_upto(range(n), beta)
        for t in range(T + 1):
            for t2 in range(T + 1):
                for S in sets:
                    for S2 in sets:
                        if S & S2:
                            continue
                        m1, _ = moments(design, lambda v, S=S, t=t: F(all(v[j] <= t for j in S)))
                        m2, _ = moments(design, lambda v, S=S2, t=t2: F(all(v[j] <= t for j in S)))
                        m12, _ = moments(
                            design,
                            lambda v, S=S, S2=S2, t=t, t2=t2: F(
                                all(v[j] <= t for j in S) and all(v[j] <= t2 for j in S2)
                            ),
                        )
                        b2 = max(b2, abs(m12 - m1 * m2))
        b2_lean = F(beta**2, n)
        assert b2 <= b2_lean
        c = random_model(n, beta, rng, nbr)
        A = [sum((abs(v) for (i, S), v in c.items() if i == ii), F(0)) for ii in range(n)]
        x = [F(kt, n) for kt in k]
        w = weights(x)
        _, var = moments(design, lambda v: est(c, n, x, v))
        sw2 = sum((abs(wt) for wt in w), F(0)) ** 2
        for B in (b2, b2_lean):
            rhs = (
                sw2
                / (n * n)
                * sum(
                    (F(bool(set(nbr[i]) & set(nbr[i2]))) + B) * A[i] * A[i2]
                    for i in range(n)
                    for i2 in range(n)
                )
            )
            assert var <= rhs
    # Witness: T = 2, three units, Y_0 = z_0, Y_1 = z_1, Y_2 = 0, counts (0, 1, 2).
    n, k = 3, [0, 1, 2]
    design = list(crd(n, k))
    x = [F(kt, n) for kt in k]
    assert weights(x) == [0, -3, 3]
    c = {(i, frozenset([i])): F(1) for i in range(2)}
    _, var = moments(design, lambda v: est(c, n, x, v))
    assert var == F(2, 9)
    assert var <= 1944
    m1, _ = moments(design, lambda v: F(v[0] <= 1))
    m2, _ = moments(design, lambda v: F(v[1] <= 2))
    m12, _ = moments(design, lambda v: F(v[0] <= 1 and v[1] <= 2))
    assert m12 - m1 * m2 == F(-1, 18)


def test_crd_pair_covariance_and_corollary1():
    """`Counts.cov_ind`: Cov(z_j, z_j') = -k(n-k)/(n^2(n-1)); `var_linear_crd_eq`:
    Var = (n-k)/(k n^2 (n-1)) (n sum d^2 - (sum d)^2); `var_linear_crd_le`: <= (n-k)/((n-1)k) L^2;
    noise adds 2 sigma^2 n/k^2."""
    rng = random.Random(12)
    for n in range(2, 6):
        for kk in range(1, n + 1):
            design = list(crd(n, [0, kk]))
            for j, j2 in itertools.combinations(range(n), 2):
                joint, _ = moments(design, lambda v, j=j, j2=j2: F(v[j] <= 1 and v[j2] <= 1))
                m, _ = moments(design, lambda v, j=j: F(v[j] <= 1))
                assert joint - m * m == -F(kk * (n - kk), n * n * (n - 1))
            c = random_model(n, 1, rng)
            d = [direct(c, n, j) for j in range(n)]
            x = [F(0), F(kk, n)]
            _, var = moments(design, lambda v: est(c, n, x, v))
            sd2 = sum(dj * dj for dj in d)
            assert var == F(n - kk, kk * n * n * (n - 1)) * (n * sd2 - sum(d) ** 2)
            L = max(
                sum((abs(v) for (i, S), v in c.items() if j in S), F(0)) for j in range(n)
            )
            assert var <= F(n - kk, (n - 1) * kk) * L**2
            w = weights(x)
            assert F(1, n) * sum(wt * wt for wt in w) == F(2 * n, kk * kk)


def realized_est(c, n: int, T: int, v: tuple[int, ...]) -> F:
    """Lean `estHat`: est with nodes k-hat_t/n, zero unless the counts strictly increase."""
    khat = [sum(vi <= t for vi in v) for t in range(T + 1)]
    if any(khat[t] >= khat[t + 1] for t in range(T)):
        return F(0)
    return est(c, n, [F(kt, n) for kt in khat], v)


@pytest.mark.parametrize("p", [[F(0), F(1, 3), F(2, 3)], [F(1, 5), F(1, 2), F(4, 5)]])
def test_realized_counts_bias(p):
    """`E_estHat`: E[TTE-hat(k-hat/n)] = TTE * P(E_1), so the bias is -TTE * P(E_1^c);
    `prob_tie`: P(k-hat_{t+1} = k-hat_t) = (1 - (p_{t+1} - p_t))^n;
    `abs_bias_estHat_le`: |bias| <= |TTE| T (1 - Delta)^n."""
    rng = random.Random(13)
    n, beta = 3, 2
    T = len(p) - 1
    c = random_model(n, beta, rng)
    design = list(brd(n, p))
    mean, _ = moments(design, lambda v: realized_est(c, n, T, v))

    def incr(v):
        kh = [sum(vi <= t for vi in v) for t in range(T + 1)]
        return all(kh[t] < kh[t + 1] for t in range(T))

    pe1, _ = moments(design, lambda v: F(incr(v)))
    assert mean == tte(c, n) * pe1
    assert mean != tte(c, n)
    for t in range(T):
        tie, _ = moments(
            design,
            lambda v, t=t: F(sum(vi <= t + 1 for vi in v) <= sum(vi <= t for vi in v)),
        )
        assert tie == (1 - (p[t + 1] - p[t])) ** n
    delta = min(p[t + 1] - p[t] for t in range(T))
    assert abs(mean - tte(c, n)) <= abs(tte(c, n)) * T * (1 - delta) ** n


# ---------------------------------------------------------------------------- general lemma


def test_gen_var_bound_general_weights():
    """`var_genEst_le`: for any weights |alpha_{i,t}| <= a, with the realized covariance bounds
    B1 (intersecting sets) and B2 (disjoint sets),
    Var <= a^2 (T+1)^2 Y^2 (d_in d_out/n max(B1, B2) + B2) + (T+1) sigma^2 a^2/n.
    Exact variances under both designs; the noise term is exact for any noise law."""
    rng = random.Random(21)
    n, beta, T, sigma2 = 4, 2, 2, F(9, 4)
    nbr = {i: [i, (i + 1) % n] for i in range(n)}
    designs = [list(crd(n, [0, 1, 3])), list(brd(n, [F(0), F(1, 4), F(3, 4)]))]
    sets = subsets_upto(range(n), beta)
    for design in designs:
        mean = {
            (S, t): sum((pr for v, pr in design if all(v[j] <= t for j in S)), F(0))
            for S in sets
            for t in range(T + 1)
        }
        b1 = b2 = F(0)
        for (S, t), m1 in mean.items():
            for (S2, t2), m2 in mean.items():
                joint = sum(
                    (
                        pr
                        for v, pr in design
                        if all(v[j] <= t for j in S) and all(v[j] <= t2 for j in S2)
                    ),
                    F(0),
                )
                if S & S2:
                    b1 = max(b1, abs(joint - m1 * m2))
                else:
                    b2 = max(b2, abs(joint - m1 * m2))
        for _ in range(5):
            c = random_model(n, beta, rng, nbr)
            alpha = [[F(rng.randint(-6, 6), 2) for _ in range(T + 1)] for _ in range(n)]
            a = max(abs(x) for row in alpha for x in row)
            Y = max(sum((abs(x) for (i, _), x in c.items() if i == ii), F(0)) for ii in range(n))
            var = moments(
                design,
                lambda v, c=c, alpha=alpha: sum(
                    (
                        alpha[i][t] * outcome(c, i, tuple(vi <= t for vi in v))
                        for i in range(n)
                        for t in range(T + 1)
                    ),
                    F(0),
                )
                / n,
            )[1]
            noise = sigma2 * sum(x * x for row in alpha for x in row) / n**2
            bound = a**2 * (T + 1) ** 2 * Y**2 * (F(4, n) * max(b1, b2) + b2)
            assert var <= bound
            assert noise <= (T + 1) * sigma2 * a**2 / n
            assert var + noise <= bound + (T + 1) * sigma2 * a**2 / n


# ---------------------------------------------------------------------------- finding 4


def test_theorem3_weight_bound_n_pow_beta():
    """Finding 4: for integer counts 0 = k_0 < ... < k_T <= n, the paper's
    |l_t(1) - l_t(0)| <= n^T holds on the nodes k_t/n (all counts, n <= 9, T <= 5)."""
    for n in range(1, 10):
        for T in range(1, min(n, 5) + 1):
            for rest in itertools.combinations(range(1, n + 1), T):
                x = [F(k, n) for k in (0, *rest)]
                assert max(abs(w) for w in weights(x)) <= n**T


def test_two_sided_chernoff_needs_factor_2():
    """Finding 4: P(|X - np| >= delta np) <= exp(-delta^2 np/3), as printed, fails for n = 1,
    p = 1/2, delta = 1: the left side is 1."""
    n, p, delta = 1, F(1, 2), F(1)
    lhs = sum(
        (
            math.comb(n, k) * p**k * (1 - p) ** (n - k)
            for k in range(n + 1)
            if abs(k - n * p) >= delta * n * p
        ),
        F(0),
    )
    assert lhs == 1
    assert math.exp(-float(delta**2 * n * p) / 3) < 0.9


# ---------------------------------------------------------------------------- finding 8


def test_even_spacing_weight_bound():
    """`sum_abs_wt_even_le`, `sum_abs_wt_even_le_exp`: on x_t = t delta with p = T delta <= 1,
    sum |w_t| <= 2 (2/delta)^T / T! <= 2 (2e/p)^T."""
    for T in range(1, 13):
        for p in (F(1, 10), F(1, 2), F(1)):
            total = sum(abs(w) for w in weights([t * p / T for t in range(T + 1)]))
            bound = 2 * (2 * T / p) ** T / math.factorial(T)
            assert total <= bound
            assert float(bound) <= 2 * (2 * math.e / float(p)) ** T


def test_growing_degree_clique_variance():
    """Finding 8: disjoint cliques of size d with Y_i = prod_{j in N_i} z_j, T = beta = d and
    p_t = t/(2d). The exact variance is (d/n) V_d, with V_d the variance of
    sum_t w_t [the whole clique has entered by t]. V_d more than doubles with each d up to 12,
    so d_in d_out/n -> 0 is not enough once beta grows with d (the limit is not proved)."""

    def clique_var(d: int) -> F:
        p = [F(t, 2 * d) for t in range(d + 1)]
        w = weights(p)
        return sum(
            (
                w[t] * w[s] * (p[min(s, t)] ** d - p[t] ** d * p[s] ** d)
                for t in range(d + 1)
                for s in range(d + 1)
            ),
            F(0),
        )

    vals = [clique_var(d) for d in range(1, 13)]
    assert all(b > 2 * a for a, b in itertools.pairwise(vals))
    # the closed form agrees with enumeration of the design for two cliques of size 2
    d, n = 2, 4
    c = {(i, frozenset({2 * (i // 2), 2 * (i // 2) + 1})): F(1) for i in range(n)}
    p = [F(0), F(1, 4), F(1, 2)]
    _, var = moments(brd(n, p), lambda v: est(c, n, p, v))
    assert var == F(d, n) * clique_var(d)


# ---------------------------------------------------------------------------- finding 13


def test_dm_lambda_indicator_count_against_fraction():
    """Finding 13: the experiments define U_i as the number of treated neighbours but compare it
    with lambda in [0, 1]. With lambda = 3/4, the printed indicator [U_i >= lambda] equals
    [U_i >= 1] for every neighbourhood size; the described one (at least a share lambda of the
    neighbourhood) differs, for example with 1 treated out of 10."""
    lam = F(3, 4)
    for size in range(1, 21):
        for treated in range(size + 1):
            assert (treated >= lam) == (treated >= 1)
    assert 1 >= lam and not F(1, 10) >= lam


def test_noise_variance_asymmetric_law():
    """`var_estObs` holds for any noise law with mean 0 and variance sigma^2. Check with an
    asymmetric two-point law, sigma^2 = 2, whose third moment is not zero."""
    law = [(F(-1), F(2, 3)), (F(2), F(1, 3))]
    assert sum(x * q for x, q in law) == 0
    sigma2 = sum(x * x * q for x, q in law)
    assert sigma2 == 2
    assert sum(x**3 * q for x, q in law) != 0
    n, p = 2, [F(0), F(1, 2)]
    c = random_model(n, 1, random.Random(22))
    w = weights(p)
    m1 = m2 = F(0)
    for v, pr in brd(n, p):
        base = est(c, n, p, v)
        for eps in itertools.product(law, repeat=n * len(p)):
            q = pr * math.prod((e[1] for e in eps), start=F(1))
            y = base + sum(
                (w[t] * eps[i * len(p) + t][0] / n for i in range(n) for t in range(len(p))), F(0)
            )
            m1 += q * y
            m2 += q * y * y
    _, var0 = moments(brd(n, p), lambda v: est(c, n, p, v))
    assert m1 == tte(c, n)
    assert m2 - m1 * m1 == var0 + sigma2 / n * sum(wt * wt for wt in w)
