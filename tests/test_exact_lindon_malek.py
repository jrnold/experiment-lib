# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/LindonMalek/`.

Lindon & Malek (arXiv:2011.03567v2), anytime-valid inference for multinomial count data. The
Dirichlet-multinomial Bayes factor, its martingale property, Ville's bound and the confidence
sequences are checked by exact enumeration with `fractions.Fraction`. The asymptotic claims of
Theorem 2.3, the Poisson race of Theorem 4.1, the value of program (14) and the simulation settings
use floats.

Lean names: `poch`, `dirRatio_eq_poch`, `dirRatio_add`, `mvBeta_add_single`, `bayesFactor_succ`,
`bfProc_eq_predLR`, `thm_2_1`, `thm_2_1_supermartingale`, `thm_2_1_boundary_counterexample`,
`thm_2_2`, `seqP_eq_mPValue`, `isAnytimeValid_seqP`, `confSet`, `thm_2_4`, `thm_2_4_zero`,
`convex_confSet`, `bfProc_eq_marginal_div`, `lemma_A_1`, `eq_12_next_success`,
`eq_12_success_arms`, `eq_14_value`, `thm_4_1`, `thm_4_1_general`, `thm_4_1_counterexample`,
`thm_2_3`, `catKL_eq_sum_klFun`, `catKL_pos`, `eq_12_first_success`, `softmaxρ_add_const`,
`contrast_eq_log`, `bayesFactor_softmaxρ_le_iff`, `eq_15_unbounded`, `mul_exp_div_exp_eq`,
`race_integral`, `integral_raceDensity_div_sum_eq`, `thm_4_1_conditional`, `lemma_A_3_counterexample`,
and from `Mixture.lean` `martingale_mixProc`,
`martingale_stepProc`, `stepProc_one`, `mul_bfProc_le_mixProc`, `mixProc_isAnytimeValid`,
`stepProc_isAnytimeValid`.
"""

from __future__ import annotations

import math
import random
from fractions import Fraction as F
from itertools import product

import pytest

# ---------------------------------------------------------------------------- the statistic


def poch(a, k: int):
    """Rising factorial `a (a + 1) ... (a + k - 1)`."""
    r = F(1) if isinstance(a, (F, int)) else 1.0
    for i in range(k):
        r *= a + i
    return r


def dir_ratio(alpha, s):
    """`B(alpha + s) / B(alpha)` in rising factorials (`dirRatio_eq_poch`)."""
    num = 1
    for a, k in zip(alpha, s):
        num *= poch(a, k)
    return num / poch(sum(alpha), sum(s))


def bayes_factor(alpha, theta0, s):
    """Eq. (3): `O_n(theta0) = B(alpha + S) / B(alpha) / theta0^S`."""
    den = 1
    for t, k in zip(theta0, s):
        den *= t**k
    return dir_ratio(alpha, s) / den


def pred(alpha, s, j):
    """The Dirichlet posterior predictive `(alpha_j + S_j) / (|alpha| + n)`."""
    return (alpha[j] + s[j]) / (sum(alpha) + sum(s))


def counts(xs, d):
    s = [0] * d
    for x in xs:
        s[x] += 1
    return s


def log_dir_ratio_gamma(alpha, s):
    """`log B(alpha + s) - log B(alpha)` from `lgamma` (the paper's form)."""
    a0, n = sum(alpha), sum(s)
    return (
        sum(math.lgamma(a + k) - math.lgamma(a) for a, k in zip(alpha, s))
        - math.lgamma(a0 + n)
        + math.lgamma(a0)
    )


ALPHA = [F(1), F(1, 2), F(3)]
THETA0 = [F(1, 5), F(3, 10), F(1, 2)]


def path_prob(theta, xs):
    p = F(1)
    for x in xs:
        p *= theta[x]
    return p


# ---------------------------------------------------------------------------- eqs. (3)-(4)


def test_eq_3_pochhammer_matches_gamma():
    """`dirRatio_eq_poch`: the Beta-function ratio equals the rising-factorial ratio."""
    rng = random.Random(1)
    for _ in range(50):
        alpha = [F(rng.randint(1, 9), rng.randint(1, 4)) for _ in range(3)]
        s = [rng.randint(0, 12) for _ in range(3)]
        exact = dir_ratio(alpha, s)
        assert math.isclose(
            math.log(exact), log_dir_ratio_gamma([float(a) for a in alpha], s), rel_tol=1e-9
        )


def test_eq_3_beta_integral_two_categories():
    """Eq. (3), d = 2: the Dirichlet (Beta) integral of `theta^S` is `B(alpha + S)/B(alpha)`."""

    def beta_int(a: int, b: int) -> F:  # int_0^1 x^(a-1) (1-x)^(b-1) dx for integers a, b >= 1
        return F(math.factorial(a - 1) * math.factorial(b - 1), math.factorial(a + b - 1))

    for a1, a2, s1, s2 in product(range(1, 4), range(1, 4), range(4), range(4)):
        integral = beta_int(a1 + s1, a2 + s2) / beta_int(a1, a2)
        assert integral == dir_ratio([F(a1), F(a2)], [s1, s2])


def test_eq_4_update_and_unrolled_product():
    """`bayesFactor_succ`, `bfProc_eq_predLR`: the closed form is the product of predictive
    ratios, and `mvBeta_add_single`: one step multiplies by `alpha_j/|alpha|`."""
    for j in range(3):
        e = [0, 0, 0]
        e[j] = 1
        assert dir_ratio(ALPHA, e) == ALPHA[j] / sum(ALPHA)
    for xs in product(range(3), repeat=5):
        prod = F(1)
        for k, x in enumerate(xs):
            prod *= pred(ALPHA, counts(xs[:k], 3), x) / THETA0[x]
        assert prod == bayes_factor(ALPHA, THETA0, counts(xs, 3))


def test_eq_4_block_update():
    """`dirRatio_add`: `B(a+s+t)/B(a) = B(a+s)/B(a) * B(a+s+t)/B(a+s)`."""
    s, t = [2, 0, 3], [1, 4, 0]
    st = [a + b for a, b in zip(s, t)]
    a_s = [a + k for a, k in zip(ALPHA, s)]
    assert dir_ratio(ALPHA, st) == dir_ratio(ALPHA, s) * dir_ratio(a_s, t)


# ---------------------------------------------------------------------------- Theorem 2.1


def test_thm_2_1_martingale_interior():
    """`thm_2_1`: under the null with `theta0 > 0`, `E[O_n] = 1` and
    `E[O_{n+1} | x_{1:n}] = O_n`, exactly."""
    for n in range(6):
        total = sum(
            path_prob(THETA0, xs) * bayes_factor(ALPHA, THETA0, counts(xs, 3))
            for xs in product(range(3), repeat=n)
        )
        assert total == 1
    for xs in product(range(3), repeat=3):
        o_n = bayes_factor(ALPHA, THETA0, counts(xs, 3))
        cond = sum(
            THETA0[x] * bayes_factor(ALPHA, THETA0, counts(xs + (x,), 3)) for x in range(3)
        )
        assert cond == o_n


def test_thm_2_1_fails_on_boundary():
    """`thm_2_1_boundary_counterexample`: `theta0 = (1, 0)`, `alpha = (1, 1)` give
    `E[O_n] = 1/(n+1)`, so `E[O_1] = 1/2`; `thm_2_1_supermartingale`: the conditional mean is
    `O_n (1 - P(next from the null-impossible category))`."""
    alpha, theta0 = [F(1), F(1)], [F(1), F(0)]
    for n in range(1, 8):
        # only the all-zero path has positive probability
        assert bayes_factor(alpha, theta0, [n, 0]) == F(1, n + 1)
    alpha3, theta3 = [F(1), F(2), F(1, 2)], [F(1, 3), F(2, 3), F(0)]
    for xs in product(range(2), repeat=3):
        s = counts(xs, 3)
        o_n = bayes_factor(alpha3, theta3, s)
        cond = sum(
            theta3[x] * bayes_factor(alpha3, theta3, counts(xs + (x,), 3)) for x in range(2)
        )
        assert cond == o_n * (1 - pred(alpha3, s, 2)) < o_n


# ---------------------------------------------------------------------------- Theorem 2.2, eq. (7)


def running_sup_paths(theta, alpha, theta_test, horizon, d):
    """Yield `(probability, [O_0, ..., O_N])` over all paths of length `horizon`."""
    for xs in product(range(d), repeat=horizon):
        p = path_prob(theta, xs)
        if p == 0:
            continue
        yield p, [bayes_factor(alpha, theta_test, counts(xs[:n], d)) for n in range(horizon + 1)]


@pytest.mark.parametrize("u", [F(1, 2), F(1, 3), F(1, 5), F(1, 10)])
def test_thm_2_2_ville_finite_horizon(u):
    """`thm_2_2`: `P_{theta0}(exists n <= N, O_n >= 1/u) <= u` (exact, N = 7, d = 3)."""
    prob = sum(
        p for p, os in running_sup_paths(THETA0, ALPHA, THETA0, 7, 3) if max(os) >= 1 / u
    )
    assert prob <= u


def test_thm_2_2_boundary_null():
    """`thm_2_2` for a null with a zero entry (supermartingale case), d = 3, N = 8."""
    theta0 = [F(2, 5), F(3, 5), F(0)]
    alpha = [F(1), F(1), F(1)]
    for u in (F(1, 2), F(1, 4)):
        prob = sum(
            p for p, os in running_sup_paths(theta0, alpha, theta0, 8, 3) if max(os) >= 1 / u
        )
        assert prob <= u


def test_eq_7_sequential_p_value():
    """`seqP_eq_mPValue`: `p_n = min(p_{n-1}, 1/O_n)` equals `1/max(1, max_{k<=n} O_k)`;
    `isAnytimeValid_seqP`: `P(exists n <= N, p_n <= u) <= u`."""
    for u in (F(1, 3), F(1, 8)):
        prob = F(0)
        for p, os in running_sup_paths(THETA0, ALPHA, THETA0, 6, 3):
            seq = [F(1)]
            for o in os[1:]:
                seq.append(min(seq[-1], 1 / o))
            for n in range(len(os)):
                assert seq[n] == 1 / max(F(1), max(os[: n + 1]))
            if min(seq) <= u:
                prob += p
        assert prob <= u


# ---------------------------------------------------------------------------- Theorem 2.4


def in_conf_set(alpha, u, s, theta):
    """`confSet`: `u * B(alpha+S)/B(alpha) < theta^S` (the paper's `O_n(theta) < 1/u`)."""
    prod = F(1)
    for t, k in zip(theta, s):
        prod *= t**k
    return u * dir_ratio(alpha, s) < prod


@pytest.mark.parametrize("u", [F(1, 2), F(1, 5)])
def test_thm_2_4_coverage_finite_horizon(u):
    """`thm_2_4`: `P_theta(exists n <= N, theta not in C_n(u)) <= u`, exact, N = 7."""
    theta = [F(1, 10), F(3, 10), F(3, 5)]
    miss = F(0)
    for xs in product(range(3), repeat=7):
        if any(not in_conf_set(ALPHA, u, counts(xs[:n], 3), theta) for n in range(8)):
            miss += path_prob(theta, xs)
    assert miss <= u


def test_thm_2_4_zero():
    """`thm_2_4_zero`: `C_n(0) = {theta : O_n(theta) < inf}` covers a boundary `theta` on
    every path of positive probability."""
    theta = [F(0), F(1, 2), F(1, 2)]
    for xs in product(range(3), repeat=6):
        if path_prob(theta, xs) > 0:
            assert all(in_conf_set(ALPHA, F(0), counts(xs[:n], 3), theta) for n in range(7))


def test_convex_conf_set():
    """`convex_confSet`: convex combinations of members of `C_n(u)` are members (exact)."""
    rng = random.Random(7)
    s, u = [3, 5, 2], F(1, 20)
    grid = [
        [F(a, 20), F(b, 20), F(20 - a - b, 20)]
        for a in range(21)
        for b in range(21 - a)
    ]
    members = [t for t in grid if in_conf_set(ALPHA, u, s, t)]
    assert len(members) > 10
    for _ in range(300):
        t1, t2 = rng.sample(members, 2)
        w = F(rng.randint(1, 9), 10)
        mid = [w * a + (1 - w) * b for a, b in zip(t1, t2)]
        assert in_conf_set(ALPHA, u, s, mid)


# ---------------------------------------------------------------------------- Theorem 2.3


def kl(theta, theta0):
    return sum(t * math.log(t / t0) for t, t0 in zip(theta, theta0) if t > 0)


def test_thm_2_3_stirling_step_is_false():
    """A.8 uses `log Gamma(z) = z log z - z + o(log z)`. The remainder is
    `-1/2 log z + 1/2 log(2 pi) + O(1/z)`, so its ratio to `log z` tends to `-1/2`."""
    for z in (1e2, 1e4, 1e6, 1e8):
        r = math.lgamma(z) - (z * math.log(z) - z)
        # 1/(12 z) is the next Stirling term; 1e-6 absorbs float cancellation in z log z - z
        assert abs(r + 0.5 * math.log(z) - 0.5 * math.log(2 * math.pi)) < 1 / z + 1e-6
    for z in (1e6, 1e8, 1e12):
        r = math.lgamma(z) - (z * math.log(z) - z)
        assert r / math.log(z) < -0.4


def test_thm_2_3_dropped_term_not_o_log_n():
    """A.8 also drops `alpha_i log((alpha_i + S_i)/(|alpha| + n))` as `o(log n)`; if
    `theta_i = 0` then `S_i = 0` and the term is `~ -alpha_i log n`."""
    alpha_i, a0 = 2.0, 3.5
    for n in (1e4, 1e6, 1e9):
        term = alpha_i * math.log(alpha_i / (a0 + n))
        assert abs(term / math.log(n) + alpha_i) < 0.2


def test_thm_2_3_kl_limit_simulation():
    """`thm_2_3`: `(1/n) log O_n(theta0) -> KL(theta || theta0)` on a long simulated path."""
    rng = random.Random(2026)
    theta, theta0, alpha = [0.2, 0.3, 0.5], [1 / 3, 1 / 3, 1 / 3], [1.0, 1.0, 1.0]
    n = 200_000
    s = [0, 0, 0]
    for _ in range(n):
        s[rng.choices(range(3), weights=theta)[0]] += 1
    log_o = log_dir_ratio_gamma(alpha, s) - sum(k * math.log(t) for k, t in zip(s, theta0))
    assert abs(log_o / n - kl(theta, theta0)) < 0.005


def test_catKL_gibbs():
    """`catKL_eq_sum_klFun`, `catKL_pos`: `KL = sum theta0_j klFun(theta_j/theta0_j) >= 0`,
    zero only at `theta = theta0`."""
    rng = random.Random(3)

    def klfun(x):
        return (x * math.log(x) if x > 0 else 0.0) + 1 - x

    for _ in range(200):
        w = [rng.random() + 0.01 for _ in range(4)]
        v = [rng.random() + 0.01 for _ in range(4)]
        theta = [x / sum(w) for x in w]
        theta0 = [x / sum(v) for x in v]
        if rng.random() < 0.3:
            theta = [0.0] + [x / sum(w[1:]) for x in w[1:]]
        val = kl(theta, theta0)
        assert math.isclose(
            val, sum(t0 * klfun(t / t0) for t, t0 in zip(theta, theta0)), abs_tol=1e-12
        )
        assert val > 0
    assert kl([0.25] * 4, [0.25] * 4) == 0


# ---------------------------------------------------------------------------- §3


def test_eq_12_first_success_exact():
    """`eq_12_first_success`: with success probability `c_k w_i` for arm `i` at step `k`
    (`c_k = e^{mu(t_k)}`, `w_i = e^{delta_i}`), the first success within `m` steps is from arm `i`
    with probability `sigma_i (1 - P(no success))`, `sigma_i = rho_i w_i / sum rho_j w_j`."""
    rho = [F(1, 10), F(3, 10), F(3, 5)]
    w = [F(1, 5), F(3, 10), F(2, 5)]
    c = [F(1), F(3, 2), F(2), F(5, 4), F(1, 2), F(9, 4)]
    sigma = [r * x / sum(rj * xj for rj, xj in zip(rho, w)) for r, x in zip(rho, w)]
    for m in range(len(c) + 1):
        no_succ = F(1)
        first = [F(0)] * 3
        for k in range(m):
            for i in range(3):
                first[i] += no_succ * rho[i] * c[k] * w[i]
            no_succ *= 1 - sum(rho[j] * c[k] * w[j] for j in range(3))
        for i in range(3):
            assert first[i] == sigma[i] * (1 - no_succ)


def softmax_rho(rho, delta):
    z = sum(r * math.exp(d) for r, d in zip(rho, delta))
    return [r * math.exp(d) / z for r, d in zip(rho, delta)]


def test_identifiability():
    """`softmaxρ_add_const`, `contrast_eq_log`: `sigma_rho(delta + c) = sigma_rho(delta)`, and a
    contrast is `sum a_i (log sigma_i - log rho_i)`."""
    rho, delta = [0.1, 0.3, 0.6], [math.log(0.2), math.log(0.3), math.log(0.4)]
    s1 = softmax_rho(rho, delta)
    s2 = softmax_rho(rho, [d + 1.7 for d in delta])
    assert all(math.isclose(a, b) for a, b in zip(s1, s2))
    a = [1.0, -3.0, 2.0]
    lhs = sum(ai * di for ai, di in zip(a, delta))
    rhs = sum(ai * (math.log(si) - math.log(ri)) for ai, si, ri in zip(a, s1, rho))
    assert math.isclose(lhs, rhs, abs_tol=1e-12)


def test_eq_15_feasible_iff_and_unbounded():
    """`bayesFactor_softmaxρ_le_iff`: for `q > 0` the constraint of program (15) holds iff
    `q >= O_n(sigma_rho(delta))`; `eq_15_unbounded`: so "max q" is `+inf`."""
    rho, delta = [0.1, 0.3, 0.6], [0.0, 0.4, -0.2]
    alpha, s = [1.0, 1.0, 1.0], [7, 20, 31]
    sig = softmax_rho(rho, delta)
    loglik = sum(k * math.log(t) for k, t in zip(s, sig))
    o_n = math.exp(log_dir_ratio_gamma(alpha, s) - loglik)
    for q in (o_n / 3, o_n * 0.999, o_n * 1.001, 3 * o_n, 1e100):
        assert (log_dir_ratio_gamma(alpha, s) <= math.log(q) + loglik) == (q >= o_n)


# ---------------------------------------------------------------------------- §4


def simpson(f, a: float, b: float, n: int = 20000) -> float:
    n += n % 2
    h = (b - a) / n
    acc = f(a) + f(b)
    for i in range(1, n):
        acc += (4 if i % 2 else 2) * f(a + i * h)
    return acc * h / 3


def lam(t: float) -> float:
    return 1 + math.sin(t) ** 2


def big_lam(t0: float, t: float) -> float:
    """`int_{t0}^t (1 + sin^2)`."""
    return 1.5 * (t - t0) - (math.sin(2 * t) - math.sin(2 * t0)) / 4


def test_lemma_A_2_identity():
    """`mul_exp_div_exp_eq`, the algebra of `lemma_A_2`: `lambda(t)
    e^{-Lambda(t0, t]} / e^{-Lambda(t0, T]} = lambda(t)
    e^{-Lambda(T, t]}`."""
    t0, T = 0.0, 1.0
    for t in (1.2, 2.0, 3.5):
        lhs = lam(t) * math.exp(-big_lam(t0, t)) / math.exp(-big_lam(t0, T))
        assert math.isclose(lhs, lam(t) * math.exp(-big_lam(T, t)), rel_tol=1e-12)


def test_race_integral_and_conditional():
    """`race_integral`: `int_T^t a_j lambda e^{-A Lambda} = (a_j/A)(1 - e^{-A Lambda(T, t]})`;
    `integral_raceDensity_div_sum_eq`: the share of mark `j` over `(T, t]` is `a_j/A`."""
    a = [0.3, 1.1, 0.6]
    A = sum(a)
    T, t = 0.3, 2.1
    vals = []
    for j in range(3):
        num = simpson(lambda s, j=j: a[j] * lam(s) * math.exp(-A * big_lam(T, s)), T, t)
        assert math.isclose(num, a[j] / A * (1 - math.exp(-A * big_lam(T, t))), rel_tol=1e-9)
        vals.append(num)
    for j in range(3):
        assert math.isclose(vals[j] / sum(vals), a[j] / A, rel_tol=1e-9)


def test_lemma_A_3_counterexample():
    """`lemma_A_3_counterexample`: `lambda(t) = e^{-t}`, `T = 0`, two equal processes: the next
    point comes from process 1 with probability `(1 - e^{-2})/2 ~ 0.432 < 1/2`."""
    num = simpson(lambda s: math.exp(-s) * math.exp(-2 * (1 - math.exp(-s))), 0.0, 60.0)
    exact = (1 - math.exp(-2)) / 2
    assert math.isclose(num, exact, rel_tol=1e-9)
    assert abs(exact - 0.43233) < 1e-5 and exact < 0.5


# ---------------------------------------------------------------------------- simulations


def test_section_3_1_success_probability_exceeds_one():
    """§3.1: `e^{mu(i)} * 0.4` with `mu(i) = 1/2 sin(7 pi i/n) + 1/2` exceeds 1."""
    assert 0.4 * math.e > 1.087
    n = 3000
    assert max(0.4 * math.exp(0.5 * math.sin(7 * math.pi * i / n) + 0.5) for i in range(n)) > 1


def test_section_4_1_thinning_rate_exceeded():
    """§4.1: `lambda_1 = (0.2/0.8) e^{1.5} lambda_0` exceeds the thinning rate 2000 on `[0, 1]`."""

    def lam0(t):
        return 2000 / (1 + math.exp(-(math.sin(10 * math.pi * t) + 8 * t - 4)))

    ratio = 0.25 * math.exp(1.5)
    assert abs(ratio - 1.1204) < 1e-4
    grid = [i / 100_000 for i in range(100_001)]
    vals = [ratio * lam0(t) for t in grid]
    assert abs(max(vals) - 2200.54) < 0.01
    first = next(t for t, v in zip(grid, vals) if v > 2000)
    assert 0.642 < first < 0.644


def test_section_3_1_share_of_units_above_one():
    """§3.1: the success probability of arm 2 exceeds 1 for a share
    `4 (pi - 2 asin(2 log 2.5 - 1)) / (7 pi) ~ 0.2135` of the units."""
    exact = 4 * (math.pi - 2 * math.asin(2 * math.log(2.5) - 1)) / (7 * math.pi)
    assert abs(exact - 0.2135) < 5e-4
    n = 200_000
    share = (
        sum(0.4 * math.exp(0.5 * math.sin(7 * math.pi * i / n) + 0.5) > 1 for i in range(n)) / n
    )
    assert abs(share - exact) < 1e-4


def test_section_4_1_share_of_time_above_rate():
    """§4.1: `lambda_1 > 2000` on about 23.9% of `[0, 1]`."""
    ratio = 0.25 * math.exp(1.5)
    n = 200_000
    share = (
        sum(
            ratio / (1 + math.exp(-(math.sin(10 * math.pi * i / n) + 8 * i / n - 4))) > 1
            for i in range(n)
        )
        / n
    )
    assert abs(share - 0.239) < 1e-3


def test_section_4_2_intensity_ratio():
    """§4.2 caption: `lambda_1/lambda_0 = (rho_1/rho_0) e^{delta_1 - delta_0}`, not
    `e^{delta_1 - delta_0}`. With `rho = (.8, .2)` and `delta_0 = delta_1` it is 1/4 against 1. The
    §3 ratio `p_1(t)/p_0(t)` has no `rho`, so the caption at l.466 is right."""
    w = [F(3, 2), F(3, 2)]  # e^{delta_i}
    rho, lam_t = [F(4, 5), F(1, 5)], F(7, 3)
    intensity = [r * x * lam_t for r, x in zip(rho, w)]
    assert intensity[1] / intensity[0] == F(1, 4)
    assert w[1] / w[0] == 1
    p = [F(1, 9) * x for x in w]  # p_i(t) = e^{mu(t)} e^{delta_i}
    assert p[1] / p[0] == w[1] / w[0]
    equal = [F(1, 2) * x * lam_t for x in w]
    assert equal[1] / equal[0] == w[1] / w[0]


# ---------------------------------------------------------------------------- review additions


def test_eq_3_dirichlet_integral_three_categories():
    """`bfProc_eq_marginal_div`: `int prod theta_i^{s_i} dDirichlet(alpha) = B(alpha+s)/B(alpha)`,
    exactly, by iterated Beta integrals `int_0^1 x^{a-1} (1-x)^{b-1} dx` over the 2-simplex."""

    def beta_int(a, b):  # expand (1 - x)^{b-1} and integrate term by term
        return sum(F((-1) ** k * math.comb(b - 1, k), a + k) for k in range(b))

    def simplex_int(e):  # int of x^{e0-1} y^{e1-1} (1-x-y)^{e2-1}; substitute y = (1-x) z
        return beta_int(e[0], e[1] + e[2]) * beta_int(e[1], e[2])

    for alpha in ([1, 1, 1], [2, 1, 3]):
        for s in product(range(4), repeat=3):
            lhs = simplex_int([a + k for a, k in zip(alpha, s)]) / simplex_int(alpha)
            assert lhs == dir_ratio([F(a) for a in alpha], s)


def test_lemma_A_1_random_start():
    """`lemma_A_1`: `Z_n = Z_0`, 0 or 2 with probability 1/2 each. At `u = 1` the crossing
    probability is 1/2, above `Z_0/u = 0` on half the space, and at most `E[Z_0]/u = 1`."""
    half, u = F(1, 2), 1
    crossing = sum(half for z in (0, 2) if z >= u)
    assert crossing == half
    assert crossing > F(0, u)
    assert crossing <= sum(half * z for z in (0, 2)) / u


def test_eq_12_enumeration():
    """`eq_12_next_success`, `eq_12_success_arms`: enumerate arms and outcomes of three independent
    units with unequal time effects."""
    rho, w, c = [F(1, 4), F(3, 4)], [F(1, 5), F(1, 3)], [F(1), F(2), F(1, 2)]
    z = sum(r * x for r, x in zip(rho, w))
    sigma = [r * x / z for r, x in zip(rho, w)]
    first, some = [F(0), F(0)], F(0)
    joint: dict = {}
    for arms in product(range(2), repeat=3):
        for ys in product((0, 1), repeat=3):
            p = F(1)
            for k in range(3):
                q = c[k] * w[arms[k]]
                p *= rho[arms[k]] * (q if ys[k] else 1 - q)
            wins = tuple(arms[k] for k in range(3) if ys[k])
            if wins:
                first[wins[0]] += p
                some += p
            joint.setdefault(ys, {}).setdefault(wins, F(0))
            joint[ys][wins] += p
    assert first == [x * some for x in sigma]
    for law in joint.values():
        total = sum(law.values())
        for wins, p in law.items():
            assert p == total * math.prod((sigma[i] for i in wins), start=F(1))


def test_eq_14_value():
    """`eq_14_value` for two arms: the relaxed and strict sets give the same bounds on
    `delta_1 - delta_0`, by bisection on each side, and points just inside are strictly feasible."""
    rho, alpha, s, u = [0.3, 0.7], [1.0, 1.0], [12, 40], 0.05
    c = log_dir_ratio_gamma(alpha, s) + math.log(u)

    def slack(x):
        sig = softmax_rho(rho, [0.0, x])
        return sum(k * math.log(t) for k, t in zip(s, sig)) - c

    mle = math.log(s[1] / s[0]) - math.log(rho[1] / rho[0])
    assert slack(mle) > 0
    for sign in (1, -1):
        lo, hi = 0.0, 20.0
        for _ in range(200):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if slack(mle + sign * mid) >= 0 else (lo, mid)
        assert slack(mle + sign * lo * (1 - 1e-9)) > 0
        assert slack(mle + sign * lo * (1 + 1e-9)) < 0


def test_theorem_4_1_first_points():
    """`thm_4_1`, `thm_4_1_general`, `thm_4_1_counterexample`: simulate the next points of
    independent Poisson processes with intensity `a_k e^{-t}` by inverting `P(tau_k > t) =
    e^{-a_k Lambda(t)}`; a process has no point after 0 when its exponential exceeds `a_k`."""
    rng = random.Random(41)
    for a in ([1.0, 1.0], [0.4, 1.6]):
        n, wins, some = 200_000, 0, 0
        for _ in range(n):
            tau = []
            for ak in a:
                v = rng.expovariate(1.0) / ak  # Lambda(tau_k)
                tau.append(-math.log(1 - v) if v < 1 else math.inf)
            some += min(tau) < math.inf
            wins += tau[1] < tau[0]
        A = sum(a)
        assert abs(wins / n - a[1] / A * (1 - math.exp(-A))) < 0.005
        assert abs(wins / some - a[1] / A) < 0.005


# ---------------------------------------------------------------------------- Mixture.lean

MIX_WEIGHTS = [F(9, 10), F(1, 10)]
MIX_PRIORS = [[20 * t for t in THETA0], [F(1)] * 3]  # spike Dirichlet(20 theta0), flat slab


def mix_proc(xs):
    """`mixProc`: the weighted average of the components' Bayes factors."""
    s = counts(xs, 3)
    return sum(w * bayes_factor(a, THETA0, s) for w, a in zip(MIX_WEIGHTS, MIX_PRIORS))


def step_proc(xs, looks):
    """`stepProc` after the last look: average each batch's evidence, then multiply."""
    r = F(1)
    for a, b in zip(looks, looks[1:]):
        before, after = counts(xs[:a], 3), counts(xs[:b], 3)
        r *= sum(
            w * bayes_factor(p, THETA0, after) / bayes_factor(p, THETA0, before)
            for w, p in zip(MIX_WEIGHTS, MIX_PRIORS)
        )
    return r


def test_mix_proc_martingale():
    """`martingale_mixProc`: `E[M_{n+1} | X_1..X_n] = M_n` on every path."""
    for n in range(5):
        for xs in product(range(3), repeat=n):
            nxt = sum(THETA0[j] * mix_proc((*xs, j)) for j in range(3))
            assert nxt == mix_proc(xs)


def test_step_proc_martingale_over_looks():
    """`martingale_stepProc` with unequal batches, looks at 0, 1, 3, 6."""
    looks = [0, 1, 3, 6]
    for J in range(3):
        n, m = looks[J], looks[J + 1]
        for xs in product(range(3), repeat=n):
            nxt = sum(
                path_prob(THETA0, ys) * step_proc(xs + ys, looks[: J + 2])
                for ys in product(range(3), repeat=m - n)
            )
            assert nxt == step_proc(xs, looks[: J + 1])


def test_mixtures_agree_at_one_look_and_differ_after():
    """`stepProc_one`; with more looks the step mixture depends on the schedule."""
    xs = (0, 0, 0, 1, 0, 0)
    assert step_proc(xs, [0, 6]) == mix_proc(xs)
    assert step_proc(xs, [0, 3, 6]) != mix_proc(xs)
    s = counts(xs, 3)
    for w, a in zip(MIX_WEIGHTS, MIX_PRIORS):  # mul_bfProc_le_mixProc
        assert w * bayes_factor(a, THETA0, s) <= mix_proc(xs)


@pytest.mark.parametrize("u", [F(1, 2), F(4, 5), F(9, 10)])
def test_mixture_p_values_anytime_valid(u):
    """`mixProc_isAnytimeValid`, `stepProc_isAnytimeValid` over six observations, exactly."""
    looks, mix, step = [0, 1, 3, 6], F(0), F(0)
    for xs in product(range(3), repeat=6):
        p = path_prob(THETA0, xs)
        if max(mix_proc(xs[:n]) for n in range(7)) >= 1 / u:
            mix += p
        if max(step_proc(xs[: looks[J]], looks[: J + 1]) for J in range(4)) >= 1 / u:
            step += p
    assert 0 < mix <= u
    assert 0 < step <= u


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
