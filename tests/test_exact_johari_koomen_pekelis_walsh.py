# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/JohariKoomenPekelisWalsh/`.

Johari, Pekelis & Walsh (arXiv:1512.04922v3), always valid inference. Bernoulli path spaces and
the multiple-testing examples are enumerated exactly with `fractions.Fraction`. The normal-mixture
formulas and the checks of the asymptotic lemmas use floats and numerical integration.

Lean names: `ville_finite`, `prodProc_martingale`, `mixture_martingale`, `mixture_typeI`,
`expLR`, `expFam_lr_prod`, `expFam_lr_prod_support`, `normalLR`, `normalMixLR`,
`normalLR_mul_pdf`, `normal_mixture_closed_form`, `normalCSRadiusSq`,
`one_div_le_normalMixLR_iff`, `twoSample_lr_prod`, `exists_nat_normalMixLR_ge`, `mPValue`,
`seqPValue`, `pTest`, `seqPValue_threshold`, `pTest_mPValue`, `seqPValue_pTest_le`,
`pTest_seqPValue_correspondence`, `Counterexamples.seqPValue_roundtrip_ne`,
`Counterexamples.thm5_hitting_fails`, `Counterexamples.thm6_printed_fails`, `bhi_fdr_hitting`,
`looWindow`, `othersWindow`, `tendsto_power_zero`, `sum_sub_div_eq_abel`, `sum_sub_div_le_harmonic`, `stepUpR`, `stepUpRej`,
`stepUp_card`, `stepUp_bucket_bound`, `stepUpRej_update_zero`, `stepUpRej_update_one`,
`bonferroni_fwer`, `bhg_fdr`, `bhi_fdr_sequential`, `bhi_fdr_fixed_count`,
`lt_example_fdr_iff`, `fcp`, `fcp_le`, `fcr_fixed_horizon`, `relRunLength_ge_typeII`,
`withDensity_le_mul_add`, `mixObjective_min`, `normal_kl`, `conjugate_firstOrder`. The checks of Theorem 2 for
normal data, Lemma 2, and the binary plug-in rule have no Lean counterpart.
"""

from __future__ import annotations

import math
import random
from fractions import Fraction as F
from itertools import pairwise, product
from math import comb, factorial

import pytest

# ---------------------------------------------------------------------------- numerics


def phi(x: float) -> float:
    return math.exp(-x * x / 2) / math.sqrt(2 * math.pi)


def Phi(x: float) -> float:
    return 0.5 * math.erfc(-x / math.sqrt(2))


def Phibar(x: float) -> float:
    return 0.5 * math.erfc(x / math.sqrt(2))


def simpson(f, a: float, b: float, n: int = 4000) -> float:
    n += n % 2
    h = (b - a) / n
    s = f(a) + f(b)
    for i in range(1, n):
        s += (4 if i % 2 else 2) * f(a + i * h)
    return s * h / 3


def z_upper(q: float) -> float:
    """The point `z` with `Phibar(z) = q`."""
    lo, hi = 0.0, 60.0
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if Phibar(mid) > q else (lo, mid)
    return (lo + hi) / 2


def normal_pdf(m: float, v: float, x: float) -> float:
    return math.exp(-((x - m) ** 2) / (2 * v)) / math.sqrt(2 * math.pi * v)


# ---------------------------------------------------------------------------- Bernoulli mSPRT


def lam_uniform(n: int, s: int, p0: F) -> F:
    """Mixture likelihood ratio for Bernoulli data against `p0`, uniform mixing on the success
    probability: `B(s+1, n-s+1) / (p0^s (1-p0)^(n-s))`."""
    return F(factorial(s) * factorial(n - s), factorial(n + 1)) / (p0**s * (1 - p0) ** (n - s))


def lam_discrete(n: int, s: int, p0: F, mix: dict[F, F]) -> F:
    return sum((w * (p / p0) ** s * ((1 - p) / (1 - p0)) ** (n - s) for p, w in mix.items()), F(0))


MIX = {F(1, 10): F(1, 2), F(9, 10): F(1, 2)}


def path_prob(x: tuple[int, ...], p: F) -> F:
    s = sum(x)
    return p**s * (1 - p) ** (len(x) - s)


@pytest.mark.parametrize("p0", [F(1, 2), F(1, 3), F(7, 10)])
def test_likelihood_ratio_and_mixture_are_martingales(p0):
    """`prodProc_martingale`, `mixture_martingale`: `E_0[L_{n+1} | F_n] = L_n`, exactly."""
    for n in range(8):
        for s in range(n + 1):
            for p in [F(1, 10), F(1, 2), F(9, 10)]:
                lr = lambda k, t: (p / p0) ** t * ((1 - p) / (1 - p0)) ** (k - t)  # noqa: B023
                assert p0 * lr(n + 1, s + 1) + (1 - p0) * lr(n + 1, s) == lr(n, s)
            for lam in (lambda k, t: lam_uniform(k, t, p0), lambda k, t: lam_discrete(k, t, p0, MIX)):
                assert p0 * lam(n + 1, s + 1) + (1 - p0) * lam(n + 1, s) == lam(n, s)
    assert lam_uniform(0, 0, p0) == 1 and lam_discrete(0, 0, p0, MIX) == 1


@pytest.mark.parametrize("p0", [F(1, 2), F(1, 3)])
def test_ville_finite_horizon(p0):
    """`ville_finite`, `mixture_typeI`: `eps * P_0(max_{k<=n} Lambda_k >= eps) <= 1`."""
    n = 10
    for lam in (lambda k, t: lam_uniform(k, t, p0), lambda k, t: lam_discrete(k, t, p0, MIX)):
        maxes = []
        for x in product([0, 1], repeat=n):
            run = max(lam(k, sum(x[:k])) for k in range(n + 1))
            maxes.append((run, path_prob(x, p0)))
        for eps in [F(1), F(3, 2), F(2), F(5), F(10), F(40)]:
            assert eps * sum(w for r, w in maxes if r >= eps) <= 1
        for alpha in [F(1, 20), F(1, 10), F(1, 4)]:
            assert sum(w for r, w in maxes if r >= 1 / alpha) <= alpha


def test_expfam_lr_is_power_of_ratio_at_the_mean():
    """`expFam_lr_prod`, `expLR`: Poisson data, `prod f_t(x_i)/f_t0(x_i) = exp(n((t-t0)s - (psi(t)-psi(t0))))`
    with `psi(t) = exp(t)`; no base density is evaluated at the sample mean."""
    rng = random.Random(1)
    for _ in range(50):
        n = rng.randint(1, 6)
        x = [rng.randint(0, 5) for _ in range(n)]
        t, t0 = rng.uniform(-1, 1), rng.uniform(-1, 1)
        pmf = lambda th, k: math.exp(th * k - math.exp(th)) / math.factorial(k)
        lhs = math.prod(pmf(t, k) / pmf(t0, k) for k in x)
        s = sum(x) / n
        rhs = math.exp(n * ((t - t0) * s - (math.exp(t) - math.exp(t0))))
        assert lhs == pytest.approx(rhs, rel=1e-10)


def test_expfam_printed_form_needs_support():
    """`expFam_lr_prod_support`: Bernoulli data (0, 1), base density 1 on {0, 1} and 0 elsewhere.
    The likelihood ratio of theta = 1 against 0 is e, but f_0(1/2) = 0."""
    f0 = lambda y: 1.0 if y in (0, 1) else 0.0
    fam = lambda th, y: f0(y) * math.exp(th * y)
    assert math.prod(fam(1, y) / fam(0, y) for y in (0, 1)) == pytest.approx(math.e)
    assert fam(0, 0.5) == 0.0 and fam(1, 0.5) == 0.0


# ---------------------------------------------------------------------------- normal mixture


def normal_lr(s2: float, t0: float, n: int, s: float, t: float) -> float:
    return math.exp(n * ((t - t0) * s - (t * t - t0 * t0) / 2) / s2)


def normal_mix_lr(s2: float, tau2: float, t0: float, n: int, s: float) -> float:
    return math.sqrt(s2 / (s2 + n * tau2)) * math.exp(n * n * tau2 * (s - t0) ** 2 / (2 * s2 * (s2 + n * tau2)))


def cs_radius_sq(s2: float, tau2: float, alpha: float, n: int) -> float:
    return 2 * s2 * (s2 + n * tau2) / (n * n * tau2) * math.log(math.sqrt((s2 + n * tau2) / s2) / alpha)


def test_normal_lr_product():
    """`normal_lr_prod`."""
    rng = random.Random(2)
    for _ in range(50):
        n = rng.randint(1, 8)
        x = [rng.gauss(0, 1) for _ in range(n)]
        s2, t, t0 = rng.uniform(0.3, 3), rng.uniform(-1, 1), rng.uniform(-1, 1)
        lhs = math.prod(normal_pdf(t, s2, y) / normal_pdf(t0, s2, y) for y in x)
        assert lhs == pytest.approx(normal_lr(s2, t0, n, sum(x) / n, t), rel=1e-9)


def test_normal_mixture_closed_form():
    """`normalLR_mul_pdf`, `normal_mixture_closed_form`: the integral against N(t0, tau2)."""
    rng = random.Random(3)
    for _ in range(12):
        n = rng.randint(1, 30)
        s2, tau2, t0 = rng.uniform(0.3, 3), rng.uniform(0.05, 2), rng.uniform(-1, 1)
        s = t0 + rng.uniform(-1, 1)
        post_var = tau2 * s2 / (s2 + n * tau2)
        post_mean = t0 + n * tau2 * (s - t0) / (s2 + n * tau2)
        closed = normal_mix_lr(s2, tau2, t0, n, s)
        for t in [t0 - 1, t0, t0 + 0.3]:
            lhs = normal_lr(s2, t0, n, s, t) * normal_pdf(t0, tau2, t)
            assert lhs == pytest.approx(closed * normal_pdf(post_mean, post_var, t), rel=1e-9)
        sd = math.sqrt(post_var)
        integrand = lambda t: normal_lr(s2, t0, n, s, t) * normal_pdf(t0, tau2, t)  # noqa: B023
        num = simpson(integrand, post_mean - 12 * sd, post_mean + 12 * sd)
        assert num == pytest.approx(closed, rel=1e-8)


def test_rejection_boundary_closed_form():
    """`one_div_le_normalMixLR_iff`: `Lambda_n >= 1/alpha` iff `(s - t0)^2 >= normalCSRadiusSq`."""
    rng = random.Random(4)
    for _ in range(200):
        n = rng.randint(1, 500)
        s2, tau2, t0 = rng.uniform(0.3, 3), rng.uniform(0.01, 2), rng.uniform(-1, 1)
        alpha = rng.choice([0.01, 0.05, 0.1, 0.5])
        r2 = cs_radius_sq(s2, tau2, alpha, n)
        assert r2 >= 0
        edge = t0 + math.sqrt(r2)
        assert normal_mix_lr(s2, tau2, t0, n, edge) == pytest.approx(1 / alpha, rel=1e-9)
        s = t0 + rng.uniform(-2, 2) * math.sqrt(r2)
        if abs((s - t0) ** 2 - r2) > 1e-9 * max(1.0, r2):
            assert (normal_mix_lr(s2, tau2, t0, n, s) >= 1 / alpha) == ((s - t0) ** 2 >= r2)


def test_two_sample_reduction():
    """`twoSample_lr_prod`: the pair likelihood ratio is that of the differences, variance 2 sigma^2,
    whatever the nuisance mean."""
    rng = random.Random(5)
    for _ in range(50):
        n = rng.randint(1, 6)
        s2, t, t0 = rng.uniform(0.3, 3), rng.uniform(-1, 1), rng.uniform(-1, 1)
        x = [rng.gauss(0, 1) for _ in range(n)]
        y = [rng.gauss(0, 1) for _ in range(n)]
        dbar = sum(b - a for a, b in zip(x, y)) / n
        for mu in [-2.0, 0.0, 1.3]:
            lhs = math.prod(
                normal_pdf(mu - t / 2, s2, a) * normal_pdf(mu + t / 2, s2, b)
                / (normal_pdf(mu - t0 / 2, s2, a) * normal_pdf(mu + t0 / 2, s2, b))
                for a, b in zip(x, y)
            )
            assert lhs == pytest.approx(normal_lr(2 * s2, t0, n, dbar, t), rel=1e-8)


def test_normal_msprt_type_one_error_and_confidence_sequence_seeded():
    """`normalMixLR_typeI`, `normal_confSeq_closedForm`: a seeded simulation. The rejection
    frequency over 400 looks stays below alpha."""
    rng = random.Random(6)
    s2, tau2, theta, alpha = 1.0, 0.5, 0.3, 0.1
    paths, horizon, hits = 3000, 400, 0
    for _ in range(paths):
        total = 0.0
        for n in range(1, horizon + 1):
            total += rng.gauss(theta, 1.0)
            if (total / n - theta) ** 2 >= cs_radius_sq(s2, tau2, alpha, n):
                hits += 1
                break
    assert hits / paths <= alpha


def test_power_one_explicit_threshold():
    """`exists_nat_normalMixLR_ge`: with `B = tau2^2 d^4 / (4 s2 (s2 + tau2)^3)` and
    `N = ceil((1/alpha)^2 / B) + 1`, `Lambda_n >= 1/alpha` for all `n >= N` when `|s - t0| >= d`."""
    for s2, tau2, alpha, d in [(1.0, 1.0, 0.05, 0.5), (2.0, 0.3, 0.1, 1.0), (0.5, 2.0, 0.01, 0.7)]:
        b = tau2**2 * d**4 / (4 * s2 * (s2 + tau2) ** 3)
        n0 = math.ceil((1 / alpha) ** 2 / b) + 1
        for n in [n0, n0 + 1, 2 * n0, 10 * n0]:
            expo = n * n * tau2 * d * d / (2 * s2 * (s2 + n * tau2))
            log_lam = 0.5 * math.log(s2 / (s2 + n * tau2)) + expo
            assert log_lam >= math.log(1 / alpha)


# ---------------------------------------------------------------------------- Theorem 1


def bernoulli_paths(n: int):
    return list(product([0, 1], repeat=n))


def test_msprt_pvalue_is_the_theorem_1_pvalue_and_round_trip_is_exact():
    """`seqPValue_threshold`, `pTest_mPValue`: for the threshold test `T(a) = inf{n : Lambda_n >= 1/a}`,
    `inf{a : T(a) <= n} = 1/max(1, max_k Lambda_k)`, and `inf{n : p_n <= a} = T(a)`."""
    p0, n_max = F(1, 2), 8
    alphas = [F(k, 40) for k in range(1, 40)]
    for x in bernoulli_paths(n_max):
        lam = [lam_uniform(k, sum(x[:k]), p0) for k in range(n_max + 1)]
        run = [max(lam[: k + 1]) for k in range(n_max + 1)]
        pval = [1 / max(F(1), r) for r in run]

        def t_of(a):
            return next((k for k in range(n_max + 1) if lam[k] >= 1 / a), None)  # noqa: B023

        for n in range(n_max + 1):
            for a in alphas:
                t = t_of(a)
                assert (t is not None and t <= n) == (pval[n] <= a)
        for a in alphas:
            t_tilde = next((k for k in range(n_max + 1) if pval[k] <= a), None)
            assert t_tilde == t_of(a)


@pytest.mark.parametrize("strict", [True, False])
def test_theorem_1_round_trip_fails_exactly_at_jumps(strict):
    """`Counterexamples.thm1_roundtrip_fails`. Fair coin; on heads reject at n = 1 iff alpha > 1/2
    (strict) or alpha >= 1/2. The p-value on heads is 1/2 either way, so the recovered rule stops
    at alpha = 1/2, while the strict rule never does."""
    a_star = F(1, 2)

    def stops(alpha, heads):  # T(alpha) = 1 or infinity
        return heads and (alpha > a_star if strict else alpha >= a_star)

    for heads in (True, False):
        # sizes: P(delta = 1) = 1/2 if the rule stops on heads, else 0
        for alpha in [F(k, 20) for k in range(1, 20)]:
            assert (F(1, 2) if stops(alpha, True) else 0) <= alpha
        # p_1 = inf {alpha in (0,1) : T(alpha) <= 1}, inf of the empty set = 1, on finer and finer grids
        infs = []
        for j in range(2, 12):
            grid = [F(k, 2**j) for k in range(1, 2**j)]
            infs.append((min([a for a in grid if stops(a, heads)] + [F(1)]), F(1, 2**j)))
        if not heads:
            assert all(v == 1 for v, _ in infs)
            p1 = F(1)
        elif strict:
            assert all(v == a_star + mesh for v, mesh in infs)  # the infimum 1/2 is not attained
            p1 = a_star
        else:
            assert all(v == a_star for v, _ in infs)
            p1 = a_star
        recovered_stops_at_half = p1 <= a_star
        assert recovered_stops_at_half == heads
        assert (recovered_stops_at_half == stops(a_star, heads)) == (not (strict and heads))


def test_theorem_1_pvalue_is_running_min_hence_minimal():
    """`seqPValue_pTest_le`, `seqPValue_pTest`: the Theorem 1(1) p-value of the test recovered from
    any [0,1]-valued process is its running minimum."""
    rng = random.Random(7)
    grid = [F(k, 60) for k in range(1, 60)]
    for _ in range(100):
        p = [F(rng.randint(1, 60), 60) for _ in range(8)]
        for n in range(8):
            t = {a: next((k for k in range(8) if p[k] <= a), None) for a in grid}
            cand = [a for a in grid if t[a] is not None and t[a] <= n]
            seq_p = min(cand + [F(1)])
            assert seq_p == min(p[: n + 1]) and seq_p <= p[n]


# ---------------------------------------------------------------------------- step-up procedures


def step_up_r(c, q) -> int:
    m = len(q)
    return max(k for k in range(m + 1) if k <= sum(1 for x in q if x <= c(k)))


def step_up_rej(c, q) -> list[int]:
    r = step_up_r(c, q)
    return [i for i in range(len(q)) if q[i] <= c(r)]


def bh_i(alpha, m):
    return lambda k: alpha * k / m


def bh_g(alpha, m):
    h = sum(F(1, k) for k in range(1, m + 1))
    return lambda k: alpha * k / (m * h)


def fdp(nulls, rej) -> F:
    return F(len([i for i in rej if i in nulls]), max(len(rej), 1))


def test_lemma_4():
    """`sum_sub_div_eq_abel`, `sum_sub_div_le_harmonic`, `sum_linear_sub_div_eq_harmonic`."""
    rng = random.Random(8)
    for _ in range(200):
        m = rng.randint(1, 8)
        beta = F(rng.randint(1, 20), 40)
        f = [F(0)] + [F(rng.randint(-50, 50), 100) for _ in range(m)]
        lhs = sum((f[k] - f[k - 1]) / k for k in range(1, m + 1))
        abel = sum(f[k] / (k * (k + 1)) for k in range(1, m + 1)) + f[m] / (m + 1)
        assert lhs == abel
        g = [min(f[k], beta * k) for k in range(m + 1)]
        g[0] = F(0)
        harmonic = beta * sum(F(1, k) for k in range(1, m + 1))
        assert sum((g[k] - g[k - 1]) / k for k in range(1, m + 1)) <= harmonic
        assert sum((beta * k - beta * (k - 1)) / k for k in range(1, m + 1)) == harmonic


def test_step_up_card_bucket_bound_and_leave_one_out():
    """`stepUp_card`, `stepUp_bucket_bound`, `stepUpRej_update_zero`, `stepUpRej_update_one`."""
    rng = random.Random(9)
    for _ in range(600):
        m = rng.randint(1, 6)
        alpha = F(rng.randint(1, 20), 20)
        c = rng.choice([bh_i, bh_g])(alpha, m)
        q = [F(rng.randint(0, 30), 30) for _ in range(m)]
        r, rej = step_up_r(c, q), step_up_rej(c, q)
        assert len(rej) == r
        for i in rej:
            buckets = sum(F(1, j + 1) for j in range(m) if (j == 0 or c(j) < q[i]) and q[i] <= c(j + 1))
            assert F(1, r) <= buckets
        for i in range(m):
            q0, q1 = list(q), list(q)
            q0[i], q1[i] = F(0), F(1)
            if i in rej:
                assert step_up_rej(c, q0) == rej
            else:
                assert step_up_rej(c, q1) == rej


def test_q_values_reproduce_the_procedures():
    """Appendix C.2 (not in Lean): thresholding the q-values at alpha < 1 gives the rejections."""
    rng = random.Random(10)
    for _ in range(300):
        m = rng.randint(1, 6)
        p = [F(rng.randint(0, 40), 40) for _ in range(m)]
        order = sorted(range(m), key=lambda i: p[i])
        h = sum(F(1, k) for k in range(1, m + 1))
        for alpha in [F(k, 24) for k in range(1, 24)]:
            assert [i for i in range(m) if min(p[i] * m, F(1)) <= alpha] == [i for i in range(m) if p[i] <= alpha / m]
            for factor, c in ((F(1), bh_i(alpha, m)), (h, bh_g(alpha, m))):
                qv = {}
                for j, i in enumerate(order):
                    qv[i] = min(min(p[order[k]] * m * factor / (k + 1) for k in range(j, m)), F(1))
                assert sorted(i for i in range(m) if qv[i] <= alpha) == sorted(step_up_rej(c, p))


# ---------------------------------------------------------------------------- stopping times


def example_1_outcomes(alpha: F):
    """Example 1 on the grid: three null p-values, constant in time and uniform on the bins
    `(0,c], (c,2c], (2c,3c], (3c,4c], (4c,1]` with `c = alpha/4` (represented by bin midpoints), and
    a non-null with p-value 1 at n = 1 and 0 from n = 2. Yields `(weight, p at n = 1, p at n = 2)`."""
    c = alpha / 4
    edges = [F(0), c, 2 * c, 3 * c, 4 * c, F(1)]
    bins = [((edges[k] + edges[k + 1]) / 2, edges[k + 1] - edges[k]) for k in range(5)]
    for cell in product(range(5), repeat=3):
        u = [bins[b][0] for b in cell]
        w = F(1)
        for b in cell:
            w *= bins[b][1]
        yield w, u + [F(1)], u + [F(0)]


NULLS_EX1 = {0, 1, 2}


def example_1_stop(alpha: F, p1) -> int:
    """T = 1 if BH-I already rejects a null at n = 1, else 2."""
    s = sorted(p1[:3])
    return 1 if (s[0] < alpha / 4 or s[1] < alpha / 2 or s[2] < 3 * alpha / 4) else 2


@pytest.mark.parametrize("alpha", [F(1, 20), F(1, 10), F(1, 5), F(1, 2), F(2, 3), F(9, 10)])
def test_example_1_fdr(alpha):
    """Example 1: the exact FDR of BH-I at the stopping time is `9a/8 - 3a^2/16`, not the printed
    `a + (a/16)(2 - 9a + 45a^2)`. It exceeds `a` iff `a < 2/3` (`lt_example_fdr_iff`)."""
    fdr = F(0)
    stop_first = F(0)
    for w, p1, p2 in example_1_outcomes(alpha):
        t = example_1_stop(alpha, p1)
        stop_first += w * (t == 1)
        fdr += w * fdp(NULLS_EX1, step_up_rej(bh_i(alpha, 4), p1 if t == 1 else p2))
    assert stop_first == 3 * alpha / 4
    assert fdr == F(9, 8) * alpha - F(3, 16) * alpha**2
    assert fdr != alpha + alpha / 16 * (2 - 9 * alpha + 45 * alpha**2)
    assert (fdr > alpha) == (alpha < F(2, 3))


def test_example_1_printed_value_is_not_a_probability():
    """`printed_example_fdr_gt_one`."""
    a = F(9, 10)
    assert a + a / 16 * (2 - 9 * a + 45 * a * a) > 1


@pytest.mark.parametrize("alpha", [F(1, 10), F(1, 5), F(1, 2)])
def test_bonferroni_and_bhg_commute_with_the_stopping_time(alpha):
    """`bonferroni_fwer_le`, `bhg_fdr` (Propositions 7 and 8) on Example 1's processes and
    stopping time, where BH-I fails."""
    fwer = F(0)
    fdr_g = F(0)
    for w, p1, p2 in example_1_outcomes(alpha):
        p = p1 if example_1_stop(alpha, p1) == 1 else p2
        fwer += w * any(p[i] <= alpha / 4 for i in NULLS_EX1)
        fdr_g += w * fdp(NULLS_EX1, step_up_rej(bh_g(alpha, 4), p))
    assert fwer <= F(3, 4) * alpha
    assert fdr_g <= F(3, 4) * alpha


@pytest.mark.parametrize("alpha", [F(1, 10), F(1, 5), F(1, 2)])
def test_theorem_5_on_example_1(alpha):
    """`bhi_fdr_sequential'`: compute the conditional sums of condition (14) for each null, take I
    as the nulls whose sum exceeds 1, and check `FDR <= a (m0/m + |I| (H_m - 1)/m)`."""
    m, c = 4, bh_i(alpha, 4)
    outcomes = []
    for w, p1, p2 in example_1_outcomes(alpha):
        outcomes.append((w, p1 if example_1_stop(alpha, p1) == 1 else p2))
    fdr = sum(w * fdp(NULLS_EX1, step_up_rej(c, p)) for w, p in outcomes)
    bad = set()
    for i in NULLS_EX1:
        total = F(0)
        for r in range(1, m + 1):
            f_r = sum(w for w, p in outcomes if p[i] <= c(r))
            if f_r == 0:
                continue
            joint = F(0)
            for w, p in outcomes:
                if p[i] <= c(r):
                    p0 = list(p)
                    p0[i] = F(0)
                    joint += w * (step_up_r(c, p0) == r)
            total += joint / f_r
        if total > 1:
            bad.add(i)
    h = sum(F(1, k) for k in range(1, m + 1))
    assert fdr <= alpha * (F(3, m) + len(bad) * (h - 1) / m)
    if alpha < F(2, 3):
        assert bad  # the condition must fail somewhere, since the FDR exceeds alpha * m0/m


@pytest.mark.parametrize("x", [1, 2, 3, 4])
def test_fixed_rejection_count_stopping_time(x):
    """`bhi_fdr_fixed_count`: stop the first time BH-I rejects exactly x hypotheses (never, if it
    does not happen). The FDR on {T < infinity} is at most alpha m0/m."""
    alpha = F(1, 5)
    c = bh_i(alpha, 4)
    fdr = F(0)
    for w, p1, p2 in example_1_outcomes(alpha):
        for p in (p1, p2):
            if step_up_r(c, p) == x:
                fdr += w * fdp(NULLS_EX1, step_up_rej(c, p))
                break
    assert fdr <= alpha * F(3, 4)


def test_always_valid_pvalues_at_an_adversarial_stopping_time():
    """`mPValue_isAlwaysValid`, `bonferroni_fwer`, `bhg_fdr`: two independent Bernoulli(1/2) streams,
    both null, mSPRT p-values with a two-point mixture, stopped the first time BH-I would reject."""
    p0, horizon, alpha = F(1, 2), 6, F(1, 2)
    table = {}
    for x in bernoulli_paths(horizon):
        lam = [lam_discrete(k, sum(x[:k]), p0, MIX) for k in range(horizon + 1)]
        table[x] = [1 / max(F(1), max(lam[: k + 1])) for k in range(horizon + 1)]
    # one stream: P(min_n p_n <= s) <= s
    for s in [F(1, 10), F(1, 4), F(1, 2), F(3, 4)]:
        assert sum(path_prob(x, p0) for x, pv in table.items() if min(pv) <= s) <= s
    fwer = F(0)
    fdr_g = F(0)
    w = F(1, 4**horizon)
    for x in table:
        for y in table:
            t = next((n for n in range(horizon + 1) if step_up_r(bh_i(alpha, 2), [table[x][n], table[y][n]]) > 0), horizon)
            p = [table[x][t], table[y][t]]
            fwer += w * any(v <= alpha / 2 for v in p)
            fdr_g += w * fdp({0, 1}, step_up_rej(bh_g(alpha, 2), p))
    assert F(0) < fwer <= alpha
    assert fdr_g <= alpha


# ---------------------------------------------------------------------------- Theorems 4 and 6


def fcr_index(c, q, i) -> int:
    r = step_up_r(c, q)
    return r if i in step_up_rej(c, q) else r + 1


def fcp(c, sel_fixed, q, miss) -> F:
    """`fcp`: false coverage proportion of the corrected intervals under the rule J u S."""
    sel = sorted(set(sel_fixed) | set(step_up_rej(c, q)))
    return F(sum(1 for i in sel if miss(i, fcr_index(c, q, i))), max(len(sel), 1))


def fcr_term(c, sel_fixed, q, miss, i) -> F:
    m = len(q)
    size = len(set(sel_fixed) | set(step_up_rej(c, q)))
    return sum((F(1, r) for r in range(1, m + 1) if size == r and miss(i, r)), F(0))


def test_fcp_deterministic_bound():
    """`fcp_le`: nested non-coverage (`miss(i, r)` increasing in r), p-values at most 1."""
    rng = random.Random(11)
    for _ in range(500):
        m = rng.randint(1, 5)
        alpha = F(rng.randint(1, 20), 20)
        c = bh_i(alpha, m)
        q = [F(rng.randint(0, 30), 30) for _ in range(m)]
        first_miss = [rng.randint(1, m + 2) for _ in range(m)]
        miss = lambda i, r: r >= first_miss[i]  # noqa: B023
        sel_fixed = [i for i in range(m) if rng.random() < 0.4]
        bound = F(0)
        for i in range(m):
            q0, q1 = list(q), list(q)
            q0[i], q1[i] = F(0), F(1)
            bound += fcr_term(c, sel_fixed, q0, miss, i)
            if i in sel_fixed:
                bound += fcr_term(c, sel_fixed, q1, miss, i)
        assert fcp(c, sel_fixed, q, miss) <= bound


@pytest.mark.parametrize("shape", ["null", "square", "reverse"])
def test_theorem_4_fixed_horizon_fcr(shape):
    """`fcr_fixed_horizon`: three independent experiments. Experiment i has a variable U_i uniform
    on {1/12, ..., 1}; its level-(1 - s) interval misses iff U_i <= s (so it misses with
    probability at most s), and its reported p-value is a function of U_i. For every J,
    `FCR <= alpha (1 + |J|/m)`."""
    m, k, alpha = 3, 12, F(1, 2)
    c = bh_i(alpha, m)
    grid = [F(j, k) for j in range(1, k + 1)]
    report = {
        "null": lambda u: u,
        "square": lambda u: u * u,
        "reverse": lambda u: 1 - u + F(1, k),
    }[shape]
    for size in range(m + 1):
        for sel_fixed in ([], [0], [0, 1], [0, 1, 2])[size : size + 1]:
            fcr = F(0)
            for u in product(grid, repeat=m):
                q = [report(u[0]), u[1], report(u[2])]
                fcr += F(1, k**m) * fcp(c, sel_fixed, q, lambda i, r: u[i] <= c(r))  # noqa: B023
            assert fcr <= alpha * (1 + F(len(sel_fixed), m))


def test_theorems_4_and_6_maximum_over_rho_need_not_be_at_an_endpoint():
    """The proofs of Theorems 4 and 6 say `max_rho P(|J u S| = r | p_i = rho)` "must be attained at
    rho = 0 or rho = 1". Not so, even with independent p-values: m = 6, experiment 0 in J = {0, 1, 3},
    r = 5, and the other five p-values independent, each on two points. The maximum is on
    `(4 alpha/6, 5 alpha/6]`. The bound the proofs use next, the sum of the two endpoint values,
    holds for every rho, because the selection at `p_i = rho` is the selection at `p_i = 0` or at
    `p_i = 1` (`stepUpRej_update_zero`, `stepUpRej_update_one`)."""
    m, alpha = 6, F(1, 2)
    c = bh_i(alpha, m)
    others = [
        {3: F(7, 10), 6: F(3, 10)},
        {2: F(7, 10), 1: F(3, 10)},
        {7: F(1, 5), 3: F(4, 5)},
        {2: F(3, 5), 5: F(2, 5)},
        {7: F(3, 10), 4: F(7, 10)},
    ]  # p-value c(k) for k <= m, and 1 for k = m + 1, with these probabilities
    sel_fixed, r = [0, 1, 3], 5

    def prob(rho):
        total = F(0)
        for combo in product(*[list(d.items()) for d in others]):
            q = [rho] + [c(k) if k <= m else F(1) for k, _ in combo]
            weight = math.prod(w for _, w in combo)
            total += weight * (len(set(sel_fixed) | set(step_up_rej(c, q))) == r)
        return total

    values = {rho: prob(rho) for rho in [F(j, 60) for j in range(61)]}
    assert values[F(0)] == F(309, 1250) and values[F(1)] == F(513, 2500)
    assert max(values.values()) == values[5 * alpha / m] == F(681, 2500)
    assert all(v <= values[F(0)] + values[F(1)] for v in values.values())


# ---------------------------------------------------------------------------- Theorem 2


def bernoulli_msprt_run_lengths(m_max: int, k: int, p, exact: bool = True):
    """Bernoulli data, null 1/2, uniform mixing, threshold `1/alpha = 2^k`, horizon `m_max`.
    Returns `(power, power*, E[T], E[T*])` for the truncated mSPRT and for the rule that also stops
    as soon as no continuation can reach the threshold by `m_max`."""

    def rejecting(n, s):  # 2^n s!(n-s)!/(n+1)! >= 2^k
        return n >= k and 2 ** (n - k) >= (n + 1) * comb(n, s)

    alive = [[False] * (n + 1) for n in range(m_max + 1)]
    for n in range(m_max, -1, -1):
        for s in range(n + 1):
            alive[n][s] = rejecting(n, s) or (n < m_max and (alive[n + 1][s] or alive[n + 1][s + 1]))
    one = F(1) if exact else 1.0
    out = []
    for early in (False, True):
        dist, power, mean = {0: one}, 0 * one, 0 * one
        for n in range(m_max + 1):
            new = {}
            for s, w in dist.items():
                if rejecting(n, s):
                    power += w
                    mean += n * w
                elif n == m_max or (early and not alive[n][s]):
                    mean += n * w
                else:
                    new[s] = new.get(s, 0) + w * (1 - p)
                    new[s + 1] = new.get(s + 1, 0) + w * p
            dist = new
        out.append((power, mean))
    return out[0][0], out[1][0], out[0][1], out[1][1]


@pytest.mark.parametrize("m_max", [16, 32, 64])
def test_theorem_2_fails_with_the_infimum_over_theta(m_max):
    """Definition 3 takes the infimum over theta of the run-length ratio. For Bernoulli data in the
    regime `M = (4/log 2) log(1/alpha)` the rule that stops once rejection is impossible has the
    same power at every theta (the same decisions on every path) and about half the run-length at
    theta near the null. Exact. Also `relRunLength_ge_typeII`: `rho >= 1 - nu` for the mSPRT."""
    k = m_max // 4
    for p in [F(1, 2), F(11, 20), F(3, 5)]:
        power, power_star, mean, mean_star = bernoulli_msprt_run_lengths(m_max, k, p)
        assert power == power_star
        assert mean_star / mean < F(11, 20)
        assert mean / m_max >= 1 - power
    power, power_star, mean, mean_star = bernoulli_msprt_run_lengths(m_max, k, F(9, 10))
    assert power == power_star and mean_star <= mean


def test_theorem_2_ratio_does_not_approach_one():
    """The same comparison in floats for larger horizons: the ratio at p = 0.55 stays near 0.47."""
    for m_max in [128, 256, 512]:
        power, power_star, mean, mean_star = bernoulli_msprt_run_lengths(m_max, m_max // 4, 0.55, exact=False)
        assert abs(power - power_star) < 1e-12
        assert 0.4 < mean_star / mean < 0.5


# ---------------------------------------------------------------------------- Propositions 3, 4


def test_change_of_measure_bound():
    """`withDensity_le_mul_add`: `P1(A) <= c P0(A) + P1(l > c)` on a finite space."""
    rng = random.Random(12)
    for _ in range(300):
        n = rng.randint(1, 8)
        w0 = [F(rng.randint(0, 9), 10) for _ in range(n)]
        ell = [F(rng.randint(0, 40), 10) for _ in range(n)]
        a = [rng.random() < 0.5 for _ in range(n)]
        c = F(rng.randint(0, 40), 10)
        p1 = lambda sel: sum((w0[i] * ell[i] for i in range(n) if sel(i)), F(0))  # noqa: B023
        p0a = sum((w0[i] for i in range(n) if a[i]), F(0))
        assert p1(lambda i: a[i]) <= c * p0a + p1(lambda i: ell[i] > c)  # noqa: B023


def power_upper(theta: float, m_max: float, alpha: float) -> float:
    """Upper bound on the power at theta of any size-alpha test on `m_max` N(theta, 1)
    observations: `c alpha + P_theta(L > c)` with `c = alpha^(-1/2)` and
    `log L ~ N(M theta^2/2, M theta^2)`."""
    if theta == 0:
        return alpha
    log_inv = math.log(1 / alpha)
    arg = (0.5 * log_inv - m_max * theta**2 / 2) / (math.sqrt(m_max) * abs(theta))
    return min(1.0, math.sqrt(alpha) + Phibar(arg))


def avg_normal(f, tau: float) -> float:
    return 2 * simpson(lambda t: f(t) * phi(t / tau) / tau, 0.0, 10.0 * tau, 3000)


@pytest.mark.parametrize("c0", [0.5, 1.0, 4.0])
def test_proposition_4_ratio_is_bounded_below_in_the_goldilocks_regime(c0):
    """Proposition 4 claims `E_G rho* / E_G rho_f -> 0` when `M = O(log(1/alpha))`. Along
    `M = c0 log(1/alpha)`: `E_G rho* >= 1 - E_G nu*` (`relRunLength_ge_typeII`), `nu*` is bounded by
    the change of measure (`withDensity_le_mul_add`), and the two-sided z-test with `2M`
    observations already has more average power, so `rho_f <= 2`. The ratio stays above 0.15."""
    tau = 1.0
    for k in [6, 30, 100, 300]:
        alpha = 10.0 ** (-k)
        m_max = c0 * math.log(1 / alpha)
        nu_up = avg_normal(lambda t: power_upper(t, m_max, alpha), tau)  # noqa: B023
        z = z_upper(alpha / 2)
        fixed = lambda t: Phibar(z - abs(t) * math.sqrt(2 * m_max)) + Phibar(z + abs(t) * math.sqrt(2 * m_max))  # noqa: B023
        assert avg_normal(fixed, tau) >= nu_up
        assert (1 - nu_up) / 2 > 0.15


def test_lemma_3_constant():
    """Lemma 3, fixed-horizon part: the average type II error of the two-sided z-test over
    N(0, tau^2) is asymptotic to `(2 sqrt2 eps/tau) phi(0) int_0^2 Phibar(sqrt(2L)(x - 1)) dx`,
    `eps = sqrt(L/n)`, `L = log(1/alpha)`. The printed constant lacks `phi(0)`."""
    tau = 1.0
    for alpha, eps in [(1e-12, 0.01), (1e-30, 0.005)]:
        log_inv = math.log(1 / alpha)
        n = log_inv / eps**2
        z = z_upper(alpha / 2)
        beta = lambda t: 1 - Phibar(z - abs(t) * math.sqrt(n)) - Phibar(z + abs(t) * math.sqrt(n))  # noqa: B023
        avg = 2 * simpson(lambda t: beta(t) * phi(t / tau) / tau, 0.0, 6 * math.sqrt(2) * eps, 20000)  # noqa: B023
        printed = 2 * math.sqrt(2) / tau * eps * simpson(lambda x: Phibar(math.sqrt(log_inv) * (x - 1)), 0, 1)  # noqa: B023
        fixed = 2 * math.sqrt(2) / tau * eps * phi(0) * simpson(lambda x: Phibar(math.sqrt(2 * log_inv) * (x - 1)), 0, 2)  # noqa: B023
        assert avg / fixed == pytest.approx(1.0, abs=0.05)
        assert avg / printed == pytest.approx(0.41, abs=0.02)


def test_lemma_3_fails_when_n_is_proportional_to_log_alpha():
    """Lemma 3 is stated for `n = Omega(log(1/alpha))` and `M = O(log(1/alpha))`. Along
    `n = log(1/alpha)` the average type II error of the two-sided z-test over N(0, 1) tends to
    `P(|theta| < sqrt 2) = 2 Phi(sqrt 2) - 1`, about 0.84. The corrected right side
    `(2 sqrt2/tau) phi(0) (L/n)^{1/2}` is about 1.13, more than one, and the printed one tends to 0.
    The asymptotic needs `n/L -> infinity`."""
    tau = 1.0
    target = 2 * Phi(math.sqrt(2)) - 1
    assert 2 * math.sqrt(2) / tau * phi(0) > 1
    errors = []
    for k in [10, 30, 100, 300]:
        alpha = 10.0 ** (-k)
        n = math.log(1 / alpha)
        z = z_upper(alpha / 2)
        beta = lambda t: 1 - Phibar(z - abs(t) * math.sqrt(n)) - Phibar(z + abs(t) * math.sqrt(n))  # noqa: B023
        errors.append(abs(avg_normal(beta, tau) - target))
    assert errors == sorted(errors, reverse=True)
    assert errors[-1] < 0.01


def test_lemma_1_exponent_must_depend_on_epsilon():
    """Lemma 1 (not in Lean) gives one `lambda > 0` for every `eps` in (0, 1). For N(1, 1) data, null
    0 and a N(0, 1) mixture, the mSPRT has stopped by `n1 = (1 - eps) L/I` with probability at
    least `P(Lambda_{n1} >= 1/alpha) = alpha^{(1 - sqrt(1 - eps))^2 + o(1)}`, `L = log(1/alpha)`,
    so `lambda` must shrink with `eps`. With `lambda = 1/100` and `eps = 1/10` the ratio of that
    probability to `alpha^lambda` grows without bound."""
    eps, lam = 0.1, 0.01

    def log_prob(log_inv):  # log P(Lambda_{n1} >= 1/alpha); sigma = tau = theta = 1, I = 1/2
        n1 = math.floor((1 - eps) * log_inv / 0.5)
        radius = math.sqrt(2 * (1 + n1) / n1**2 * (0.5 * math.log(1 + n1) + log_inv))
        return math.log(Phibar(math.sqrt(n1) * (radius - 1)) + Phibar(math.sqrt(n1) * (radius + 1)))

    gaps = [log_prob(L) + lam * L for L in (1e3, 1e4, 1e5)]  # log(P / alpha^lambda)
    assert gaps[0] < gaps[1] < gaps[2] and gaps[2] > 700
    assert -log_prob(1e5) / 1e5 == pytest.approx((1 - math.sqrt(1 - eps)) ** 2, abs=1e-4)


# ---------------------------------------------------------------------------- eq. (10)-(12)


def test_information_number_normal():
    """`expFamInfo_normal_mean`, `normal_kl`, `twoStream_info`: `I = (m - m0)^2/(2v)`; with two
    streams the differences have variance `2 sigma^2`, so `I(theta, 0) = theta^2/(4 sigma^2)`."""
    for v, m1, m0 in [(F(1), F(1, 2), F(0)), (F(3, 2), F(-1), F(2, 3)), (F(2), F(1, 3), F(0))]:
        eta, eta0 = m1 / v, m0 / v
        psi = lambda e: v * e * e / 2  # noqa: B023
        assert (eta - eta0) * (v * eta) - (psi(eta) - psi(eta0)) == (m1 - m0) ** 2 / (2 * v)
    s2, theta = 0.7, 0.9
    kl = simpson(
        lambda x: math.log(normal_pdf(theta, 2 * s2, x) / normal_pdf(0.0, 2 * s2, x)) * normal_pdf(theta, 2 * s2, x),
        theta - 12 * math.sqrt(2 * s2),
        theta + 12 * math.sqrt(2 * s2),
    )
    assert kl == pytest.approx(theta**2 / (4 * s2), rel=1e-8)


@pytest.mark.parametrize("tau,delta", [(1.0, 0.5), (0.3, 0.2), (2.0, 3.0)])
def test_equation_12(tau, delta):
    """Eq. (12): with `A = {|theta| >= delta}` and `G = N(0, tau^2)`, `p = P_G(A) = 2 Phi(-b)` and
    `a = E_G[1_A theta^-2] = (2/tau^2)(phi(b)/b - Phi(-b))`, `b = delta/tau`; the objective
    `a log g2 + p/g2` is minimized at `g2 = p/a` (`mixObjective_min`, `mixture_ratio_eq`)."""
    b = delta / tau
    p_num = 2 * simpson(lambda t: phi(t / tau) / tau, delta, delta + 40 * tau, 20000)
    a_num = 2 * simpson(lambda t: phi(t / tau) / tau / t**2, delta, delta + 40 * tau, 200000)
    p_cl = 2 * Phi(-b)
    a_cl = 2 / tau**2 * (phi(b) / b - Phi(-b))
    assert p_num == pytest.approx(p_cl, rel=1e-9)
    assert a_num == pytest.approx(a_cl, rel=1e-8)
    g_star = tau**2 * Phi(-b) / (phi(b) / b - Phi(-b))
    assert p_cl / a_cl == pytest.approx(g_star, rel=1e-12)
    obj = lambda g2: a_cl * math.log(g2) + p_cl / g2
    for g2 in [g_star * f for f in (0.2, 0.5, 0.9, 1.1, 2.0, 5.0)]:
        assert obj(g_star) < obj(g2)
    # the integrand of eq. (11): -I^{-1} log h = theta^-2 log g2 + 1/g2 + theta^-2 log(2 pi)
    for theta, g2 in [(0.7, 0.4), (-1.3, 2.0)]:
        lhs = -(2 / theta**2) * math.log(normal_pdf(0.0, g2, theta))
        assert lhs == pytest.approx(math.log(g2) / theta**2 + 1 / g2 + math.log(2 * math.pi) / theta**2, rel=1e-12)


def test_theorem_3_conjugate_display_sign():
    """`conjugate_firstOrder`: normal data (`psi = theta^2/2`), conjugate mixing density
    `q exp(g1 theta - g2 theta^2/2)` with `q = sqrt(g2/(2 pi)) exp(-g1^2/(2 g2))`, and a weight `w`
    that is not symmetric. At the minimizer of `-E[w log h]`, `q1 E[w psi] = -q2 E[w theta]`."""
    pts = [(-0.5, 0.2), (0.4, 0.5), (1.5, 0.3)]  # (theta, weight)
    w0 = sum(w for _, w in pts)
    w_theta = sum(w * t for t, w in pts)
    w_psi = sum(w * t * t / 2 for t, w in pts)
    mean = w_theta / w0
    var = sum(w * t * t for t, w in pts) / w0 - mean**2
    g2 = 1 / var
    g1 = mean * g2
    q = math.sqrt(g2 / (2 * math.pi)) * math.exp(-g1 * g1 / (2 * g2))
    q1 = -(g1 / g2) * q
    q2 = q * (1 / (2 * g2) + g1 * g1 / (2 * g2 * g2))
    # first-order conditions of the objective
    assert w0 * q1 / q + w_theta == pytest.approx(0.0, abs=1e-12)
    assert w0 * q2 / q - w_psi == pytest.approx(0.0, abs=1e-12)
    # it is the minimizer: -E[w log h] increases in every direction tried
    obj = lambda a, b: -sum(w * (0.5 * math.log(b / (2 * math.pi)) - a * a / (2 * b) + a * t - b * t * t / 2) for t, w in pts)
    for da, db in [(0.01, 0), (-0.01, 0), (0, 0.01), (0, -0.01), (0.01, 0.01)]:
        assert obj(g1, g2) < obj(g1 + da, g2 + db)
    assert q1 * w_psi == pytest.approx(-(q2 * w_theta), rel=1e-12)
    assert abs(q1 * w_psi - q2 * w_theta) > 1e-3  # the printed sign fails here


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))


# ---------------------------------------------------------------------------- hitting-time events


def bh_i_rej(q, alpha) -> list[int]:
    return step_up_rej(bh_i(alpha, len(q)), q)


def in_window(counts: list[int], n: int, r: int) -> bool:
    """`window`: at `T = n`, the first time the count equals `r` is `<= n` and the first time it
    exceeds `r` is `> n`."""
    return any(c == r for c in counts[: n + 1]) and all(c <= r for c in counts[: n + 1])


def others_count(q: list[F], i: int, v: F, alpha: F, j_set: frozenset[int] = frozenset()) -> int:
    """`othersCount`: experiments other than `i` in `J | S^BH` with the p-value of `i` set to `v`."""
    q = list(q)
    q[i] = v
    return len((set(bh_i_rej(q, alpha)) | j_set) - {i})


def conditional_sum(space, m: int, i: int, v: F, alpha: F, shift: int) -> F:
    """The sums in conditions (14), (16), and (17), with the paper's first hitting times.

    `space` lists `(weight, p, g, T)` with `p[j][n]`, `g[j][n]` for `n <= T`; `shift` is 1 for
    `r - 1` other experiments and 0 for the `r` that Theorem 6 prints. J is empty."""
    total = F(0)
    for r in range(1, m + 1):
        given = [x for x in space if min(x[2][i][: x[3] + 1]) <= alpha * r / m]
        mass = sum((x[0] for x in given), F(0))
        if mass == 0:
            continue
        hit = F(0)
        for w, p, _, t in given:
            counts = [others_count([p[j][n] for j in range(m)], i, v, alpha) for n in range(t + 1)]
            if in_window(counts, t, r - shift):
                hit += w
        total += hit / mass
    return total


def cells(cuts: list[F]) -> list[tuple[F, F]]:
    """`(weight, right end point)` of the cells of a uniform cut at `cuts`; every threshold used is
    a cut, so comparisons `U <= threshold` depend only on the cell."""
    pts = [F(0), *sorted({c for c in cuts if 0 < c < 1}), F(1)]
    return [(b - a, b) for a, b in pairwise(pts)]


FOUR_POINTS = [(F(1, 4), F(k, 4)) for k in range(1, 5)]


def fdr_at_t(space, m: int, nulls: set[int], alpha: F) -> F:
    return sum((w * fdp(nulls, bh_i_rej([p[j][t] for j in range(m)], alpha)) for w, p, _, t in space), F(0))


@pytest.mark.parametrize("alpha", [F(1, 20), F(1, 10), F(1, 2), F(9, 10)])
def test_theorem_5_fails_with_hitting_times_two_hypotheses(alpha):
    """A uniform null, constant in time, and a non-null with p-values 0, 1, 0. The FDR is 3 alpha/4
    against the printed bound alpha/2. It stays below alpha."""
    space = []
    for w, u in cells([alpha / 2, alpha]):
        t = 1 if u <= alpha / 2 else 2
        p = [[u] * 3, [F(0), F(1), F(0)]]
        space.append((w, p, p, t))
    assert conditional_sum(space, 2, 0, F(0), alpha, 1) <= 1
    assert fdr_at_t(space, 2, {0}, alpha) == 3 * alpha / 4 > alpha / 2


def test_theorem_5_lean_counterexample():
    """`Counterexamples.thm5_hitting_fails`: the four-point version, FDR 3/8 against 1/4."""
    alpha = F(1, 2)
    space = [(w, [[u] * 3, [F(0), F(1), F(0)]], [[u] * 3] * 2, 1 if u == F(1, 4) else 2) for w, u in FOUR_POINTS]
    assert conditional_sum(space, 2, 0, F(0), alpha, 1) == 1
    assert fdr_at_t(space, 2, {0}, alpha) == F(3, 8) > alpha / 2


@pytest.mark.parametrize("alpha", [F(1, 20), F(1, 2), F(9, 10)])
def test_theorem_5_fails_with_hitting_times_seven_hypotheses(alpha):
    """The review's witness: three nulls, FDR 9 alpha/14 - 3 alpha^2/49 against 3 alpha/7."""
    c = alpha / 7
    space = []
    for draw in product(cells([c * k for k in range(1, 8)]), repeat=3):
        u = [x[1] for x in draw]
        w = math.prod(x[0] for x in draw)
        early = any(x <= c for x in u) or sum(x <= 2 * c for x in u) >= 2 or all(x <= 3 * c for x in u)
        p = [[F(1), x, x] for x in u] + [[F(1), F(1), F(0)]] + [[F(0), F(1), F(1)]] * 3
        space.append((w, p, p, 1 if early else 2))
    assert sum(x[0] for x in space) == 1
    for i in range(3):
        assert conditional_sum(space, 7, i, F(0), alpha, 1) <= 1
    assert fdr_at_t(space, 7, {0, 1, 2}, alpha) == 9 * alpha / 14 - 3 * alpha**2 / 49 > 3 * alpha / 7


def test_hitting_time_events_agree_for_monotone_p_values():
    """`looWindow_eq_hitCountZero`: for nonincreasing p-values the window at `r - 1` is the event at
    `T` that `r` are rejected with `p^i = 0`; without monotonicity it can differ."""
    rng = random.Random(11)
    alpha, m, differs = F(1, 2), 4, False
    for trial in range(400):
        p = [[F(rng.randint(0, 12), 12) for _ in range(4)] for _ in range(m)]
        if trial % 2 == 0:
            p = [sorted(row, reverse=True) for row in p]
        for i in range(m):
            for t in range(4):
                counts = [others_count([row[n] for row in p], i, F(0), alpha) for n in range(t + 1)]
                for r in range(1, m + 1):
                    same = in_window(counts, t, r - 1) == (counts[t] == r - 1)
                    differs |= not same
                    assert same or trial % 2 == 1
    assert differs


def theorem_6_space(draws, alpha: F):
    """`p^1 = g^1 = U1`, `p^2 = (1, 0)`, `g^2 = U2`; stop at once if `U1 <= alpha/2`."""
    return [
        (w1 * w2, [[u1] * 2, [F(1), F(0)]], [[u1] * 2, [u2] * 2], 0 if u1 <= alpha / 2 else 1)
        for (w1, u1), (w2, u2) in product(draws, repeat=2)
    ]


def fcr_empty_j(space, m: int, alpha: F) -> F:
    total = F(0)
    for w, p, g, t in space:
        rej = set(bh_i_rej([p[j][t] for j in range(m)], alpha))
        miss = sum(g[i][t] <= alpha * len(rej) / m for i in rej)
        total += w * F(miss, max(len(rej), 1))
    return total


@pytest.mark.parametrize("alpha", [F(1, 20), F(1, 10), F(1, 2), F(9, 10)])
def test_theorem_6_fails_with_printed_r(alpha):
    """With `r` as printed, conditions (16) and (17) hold and FCR = 5 alpha/4 - alpha^2/4 > alpha.
    With `r - 1` the sum for the first experiment is 3/2, so the repaired condition excludes this
    stopping time."""
    space = theorem_6_space(cells([alpha / 2, alpha]), alpha)
    for i, v in product(range(2), [F(0), F(1)]):
        assert conditional_sum(space, 2, i, v, alpha, 0) <= 1
    assert fcr_empty_j(space, 2, alpha) == 5 * alpha / 4 - alpha**2 / 4 > alpha
    assert conditional_sum(space, 2, 0, F(0), alpha, 1) == F(3, 2)


def test_theorem_6_lean_counterexample():
    """`Counterexamples.thm6_printed_fails`: the 16-point version, FCR 9/16 at alpha = 1/2."""
    space = theorem_6_space(FOUR_POINTS, F(1, 2))
    for i, v in product(range(2), [F(0), F(1)]):
        assert conditional_sum(space, 2, i, v, F(1, 2), 0) <= 1
    assert fcr_empty_j(space, 2, F(1, 2)) == F(9, 16)


# ---------------------------------------------------------------------------- efficiency, more


@pytest.mark.parametrize("log_inv_alpha", [500, 1000, 4000])
def test_theorem_2_fails_for_normal_data_at_a_growing_effect(log_inv_alpha):
    """N(theta, 1) data, H = N(0, 1), M = L = log(1/alpha), eta = 0.2, theta^2 = 3L (it grows as
    alpha -> 0). The competitor also rejects when |mean_n| >= sqrt(2(1 + eta)L/n). Bounds, in
    floats: the run-length ratio at theta is at most about 1/2, and the extra boundary adds size
    o(alpha), against slack of about alpha P(theta^2 <= 2) from the truncation."""
    big_l = horizon = float(log_inv_alpha)
    eta, theta = 0.2, math.sqrt(3 * big_l)
    first_mean = math.sqrt(2 * 2 * (big_l + 0.5 * math.log(2)))
    competitor_mean = math.sqrt(2 * (1 + eta) * big_l)
    assert competitor_mean < theta < first_mean
    msprt_stops_at_1 = Phibar(first_mean - theta) + Phibar(first_mean + theta)
    competitor_continues = Phibar(theta - competitor_mean)
    ratio = (1 + horizon * competitor_continues) / (2 - msprt_stops_at_1)
    assert ratio < 0.5 + 3 / big_l
    # log of (union bound on the added size) / alpha, by the bound 2 Phibar(x) <= exp(-x^2/2)
    log_added = math.log(horizon) - (1 + eta) * big_l + big_l
    slack = 2 * Phi(math.sqrt(2)) - 1
    assert log_added < math.log(slack) - 50


def test_proposition_3_power_vanishes():
    """`tendsto_power_zero`: the most powerful one-sided test of N(0,1) against N(1,1) on
    `M = k` observations at level `exp(-(k+1)^2)` has power tending to 0."""
    # reject when the likelihood ratio is at least 1/alpha: S_k >= (k+1)^2 + k/2 after division by k
    power = [Phibar(((k + 1) ** 2 + k / 2) / math.sqrt(k) - math.sqrt(k)) for k in range(1, 30)]
    assert power[-1] < 1e-60 and power[10] < 1e-10
    assert all(b <= a for a, b in pairwise(power))


def test_lemma_2_error_is_of_order_one():
    """N(theta, 1), H = G = N(0, 1), M = 2 log(1/alpha), so a = 1. The exact error of Lemma 2's
    right side is -E_G[1_A E(T-M)^+ + 1_{not A} E(M-T)^+]; the asymptotic derivation gives
    -2 g(1) = -0.484. A lattice computation near theta = +-1."""
    np = pytest.importorskip("numpy")
    errors = []
    dx = 0.1
    z = np.arange(-80, 81) * dx
    kernel = np.exp(-((z - 1) ** 2) / 2)
    kernel /= kernel.sum()
    for horizon in (100, 200):
        last = int(2.6 * horizon)
        thetas = 1 + np.linspace(-6, 6, 97) / math.sqrt(horizon)
        survival = np.zeros((len(thetas), last + 1))
        survival[:, 0] = 1
        dens, low = np.array([1.0]), 0
        for n in range(1, last + 1):
            dens, low = np.convolve(dens, kernel), low - 80
            bound = math.sqrt(2 * (1 + n) * (horizon / 2 + 0.5 * math.log(1 + n)))
            s = (low + np.arange(len(dens))) * dx
            idx = np.nonzero((np.abs(s) < bound) & (dens > 1e-18 * dens.max()))[0]
            dens, low = dens[idx[0] : idx[-1] + 1], low + idx[0]
            s = (low + np.arange(len(dens))) * dx
            tilt = np.exp(np.outer(thetas - 1, s) - n * (thetas[:, None] ** 2 - 1) / 2)
            survival[:, n] = tilt @ dens
        early = horizon - survival[:, :horizon].sum(1)
        late = survival[:, horizon:].sum(1)
        g = np.exp(-(thetas**2) / 2) / math.sqrt(2 * math.pi)
        mid = len(thetas) // 2
        step = thetas[1] - thetas[0]
        trap = lambda y: float(step * (y.sum() - (y[0] + y[-1]) / 2))  # noqa: B023
        errors.append(-2 * (trap((early * g)[: mid + 1]) + trap((late * g)[mid:])))
    limit = -2 * phi(1)
    assert all(-0.53 < e < -0.48 for e in errors)
    assert abs(errors[1] - limit) < abs(errors[0] - limit)


def plugin_log_lr(n: int, sx: int, sy: int, tau2: float) -> float:
    """Section 6.1, binary data: the log of the normal mixture statistic of the mean difference with
    the plug-in variance, for nondegenerate variance."""
    x, y = sx / n, sy / n
    v = x * (1 - x) + y * (1 - y)
    return 0.5 * math.log(v / (v + n * tau2)) + n * n * tau2 * (y - x) ** 2 / (2 * v * (v + n * tau2))


def plugin_rejection(alpha: float, horizon: int, burn_in: int, tau2: float = 1.0) -> float:
    """P(reject by `horizon`) when both success probabilities are 1/2, by enumeration of the counts.
    Outcomes with plug-in variance 0 are counted as not rejecting."""
    probs = {(0, 0): 1.0}
    rejected = 0.0
    for n in range(1, horizon + 1):
        new: dict[tuple[int, int], float] = {}
        for (sx, sy), w in probs.items():
            for a, b in product((0, 1), repeat=2):
                new[sx + a, sy + b] = new.get((sx + a, sy + b), 0.0) + w / 4
        probs = {}
        for (sx, sy), w in new.items():
            degenerate = sx in (0, n) and sy in (0, n)
            if n >= burn_in and not degenerate and plugin_log_lr(n, sx, sy, tau2) >= math.log(1 / alpha):
                rejected += w
            else:
                probs[sx, sy] = w
    return rejected


def test_binary_plugin_rule_is_not_approximately_valid_for_small_alpha():
    """Section 6.1: the type I error divided by alpha grows as alpha falls, leaving out the zero
    variance outcomes. A burn-in of 20 pairs delays this and does not remove it."""
    ratios = [plugin_rejection(a, 40, 1) / a for a in (1e-2, 1e-4, 1e-6)]
    assert ratios[0] > 3 and ratios[1] > 50 and ratios[2] > 1000
    burned = [plugin_rejection(a, 40, 20) / a for a in (1e-2, 1e-8)]
    assert burned[0] < 1 and burned[1] > 100


def test_binary_plugin_rule_diverges_along_one_outcome():
    """One path outcome suffices: means 1/n and 1 - 1/n, of probability (n 2^-n)^2 under the null,
    with alpha_n = 1/Lambda_n. The log of probability/alpha_n grows without bound."""
    logs = [
        plugin_log_lr(n, 1, n - 1, 1.0) + 2 * math.log(n) - 2 * n * math.log(2) for n in (10, 20, 50, 100)
    ]
    assert logs == sorted(logs) and logs[0] > 6 and logs[-1] > 2000
    # a burn-in of c log(1/alpha) does not help: at means 1/2 -+ delta the exponent of the
    # probability is smaller than that of the statistic, for every delta
    for k in range(1, 50):
        d = k / 100
        kl = 2 * (math.log(2) + (0.5 - d) * math.log(0.5 - d) + (0.5 + d) * math.log(0.5 + d))
        u = 4 * d * d
        assert kl < u / (1 - u)
        assert plugin_log_lr(10**7, round((0.5 - d) * 10**7), round((0.5 + d) * 10**7), 1.0) / 10**7 == (
            pytest.approx(u / (1 - u), rel=1e-2)
        )
    # n = 1: the variance is 0 with probability 1, and the means differ with probability 1/2
    assert F(2, 4) == sum(F(1, 4) for x, y in product((0, 1), repeat=2) if x != y)
