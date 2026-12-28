# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-arithmetic mirror of `ExperimentLib/Papers/HuWager/`.

Hu & Wager, "Switchback Experiments under Geometric Mixing" (arXiv:2209.00197v5). Every check
enumerates the Bernoulli block design and propagates state laws of small finite Markov chains in
exact rational arithmetic (`fractions.Fraction`).

Indexing is 0-based, as in Lean: block `i = 0..k-1`, position `s = 0..l-1`, period
`t = i*l + s`. The paper's period `(i-1)l + s` with `s = 1..l` is our `(i, s-1)`. Burn-in is
`s < b`, the focal part `s >= b`. The state law at period `t` is the initial law pushed through
the kernels of periods `0..t-1`; the outcome at `t` uses the treatment at `t`, so `S_{t+1} ~
P_t^{W_t}(S_t)` (Assumption 1).

A chain is `(P, mu)` with `P[t][w]` a row-stochastic matrix and `mu[t][w][s]` the mean outcome.
`D`, `D1`, `D0` are the initial laws in the experiment and under the always-treat and
always-control histories. `rho` is the largest Dobrushin coefficient of the kernels, which is
the best constant in Assumption 2.
"""

import itertools
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------------------------
# chains, laws and means


def push(f, P):
    n = len(f)
    return [sum(f[s] * P[s][u] for s in range(n)) for u in range(n)]


def tv(f, g):
    return sum(abs(a - b) for a, b in zip(f, g)) / 2


def dobrushin(P):
    n = len(P)
    return max((tv(P[a], P[c]) for a in range(n) for c in range(n)), default=F(0))


def laws(P, D, path, T):
    out = [D]
    for t in range(T - 1):
        out.append(push(out[-1], P[t][path[t]]))
    return out


def means(P, mu, D, path, T):
    return [sum(f[s] * mu[t][path[t]][s] for s in range(len(f))) for t, f in enumerate(laws(P, D, path, T))]


def rand_prob(rng, n):
    w = [F(rng.randint(0, 4)) for _ in range(n)]
    if sum(w) == 0:
        w[0] = F(1)
    tot = sum(w)
    return [x / tot for x in w]


def rand_chain(rng, n, T, lam=F(1)):
    P = [[[rand_prob(rng, n) for _ in range(n)] for _ in range(2)] for _ in range(T)]
    mu = [[[F(rng.randint(-4, 4), 4) * lam for _ in range(n)] for _ in range(2)] for _ in range(T)]
    D, D1, D0 = (rand_prob(rng, n) for _ in range(3))
    rho = max(dobrushin(P[t][w]) for t in range(T) for w in range(2))
    return P, mu, D, D1, D0, rho


def path_of(z, l):
    return [z[t // l] for t in range(len(z) * l)]


def pure(P, mu, D1, D0, T):
    m1 = means(P, mu, D1, [1] * T, T)
    m0 = means(P, mu, D0, [0] * T, T)
    return m1, m0, [a - b for a, b in zip(m1, m0)]


def designs(k):
    return list(itertools.product((0, 1), repeat=k))


# ---------------------------------------------------------------------------------------------
# estimators (conditional means given the assignment; the noise has mean zero)


def dm_given(z, m, l, b):
    k = len(z)
    k1 = sum(z)
    k0 = k - k1
    tot = F(0)
    for i in range(k):
        wt = (F(1, k1) if z[i] else F(0)) - (F(1, k0) if not z[i] else F(0))
        tot += wt * sum(m[i * l + s] for s in range(b, l))
    return tot / (l - b)


def bc_given(z, m, l, b):
    k = len(z)
    k11 = sum(z[i] * z[i - 1] for i in range(1, k))
    k00 = sum((1 - z[i]) * (1 - z[i - 1]) for i in range(1, k))
    tot = F(0)
    for i in range(1, k):
        p11 = z[i] * z[i - 1]
        p00 = (1 - z[i]) * (1 - z[i - 1])
        wt = (F(p11, k11) if p11 else F(0)) - (F(p00, k00) if p00 else F(0))
        tot += wt * sum(m[i * l + s] for s in range(b))
    return F(l - b, l) * dm_given(z, m, l, b) + tot / l


def expect(k, fn):
    zs = designs(k)
    return sum(fn(z) for z in zs) / len(zs)


def fate(tau, k, l, b):
    return sum(tau[i * l + s] for i in range(k) for s in range(b, l)) / (k * (l - b))


def gate(tau, k, l):
    return sum(tau[: k * l]) / (k * l)


def geo(rho, a, c):
    """sum_{s=a}^{c-1} rho^s"""
    return sum(rho**s for s in range(a, c))


# ---------------------------------------------------------------------------------------------
# Assumption 2 and the per-period mixing bound (proof of Lemma 11)


def copy_chain(T, rho, lam=F(1)):
    """`P^w(x, .) = rho delta_x + (1 - rho) delta_w`, `mu(s) = +-Lambda`. Dobrushin coefficient `rho`."""
    P = [[[[rho + (1 - rho) * (w == 0), (1 - rho) * (w == 1)], [(1 - rho) * (w == 0), rho + (1 - rho) * (w == 1)]] for w in range(2)] for _ in range(T)]
    mu = [[[-lam, lam], [-lam, lam]] for _ in range(T)]
    return P, mu


def test_per_period_bound_attained():
    """Proof of Lemma 11: `|E[Y_{(i-1)l+t} | Z_i = 1, Z_{-i}] - E_{L_1} Y| <= 2 Lambda e^{-(t-1)/t_mix}`
    holds with equality at every position on the copy chain, block 0 treated after an
    always-control past (Lean `per_period_bound_attained`)."""
    for rho in (F(0), F(1, 4), F(2, 3)):
        T, lam = 6, F(1)
        P, mu = copy_chain(T, rho, lam)
        assert all(dobrushin(P[t][w]) == rho for t in range(T) for w in range(2))
        m = means(P, mu, [F(1), F(0)], [1] * T, T)
        m1 = means(P, mu, [F(0), F(1)], [1] * T, T)
        for s in range(T):
            assert abs(m[s] - m1[s]) == 2 * lam * rho**s


@pytest.mark.parametrize("seed", range(6))
def test_mixing_bound_random(seed):
    """`|m_t(w) - m_t(w')| <= 2 Lambda rho^j` when `w, w'` agree on periods `t-j..t` (Lean
    `Chain.abs_mean_sub_le`), any initial laws."""
    rng = random.Random(seed)
    T = 5
    P, mu, D, _, D1, rho = rand_chain(rng, 3, T)
    lam = max(abs(x) for t in mu for w in t for x in w)
    for w in itertools.product((0, 1), repeat=T):
        for w2 in itertools.product((0, 1), repeat=T):
            m, m2 = means(P, mu, D, list(w), T), means(P, mu, D1, list(w2), T)
            for t in range(T):
                j = 0
                while j < t and w[t - j - 1] == w2[t - j - 1]:
                    j += 1
                if w[t] == w2[t]:
                    assert abs(m[t] - m2[t]) <= 2 * lam * rho**j


# ---------------------------------------------------------------------------------------------
# Theorem 1 / Lemma 11: bias of the difference in means


def test_hajek_weight_identity():
    """`E[Z_i k / k_1; k_1 >= 1] = 1 - 2^{-k}` for every block (Lean `sum_ind_div_k1`)."""
    for k in range(1, 9):
        for i in range(k):
            e = expect(k, lambda z: F(k, sum(z)) * z[i] if sum(z) else F(0))
            assert e == 1 - F(1, 2**k)


@pytest.mark.parametrize("seed", range(8))
def test_dm_bias_identity_and_bound(seed):
    """Lean `dm_bias_le`: `E DM = (1 - 2^{-k}) FATE + carry` with
    `|carry| <= (1 - 2^{-k}) 4 Lambda rho^b (1 - rho^{l-b}) / ((1 - rho)(l - b))`."""
    rng = random.Random(100 + seed)
    k, l = rng.randint(2, 4), rng.randint(2, 3)
    b = rng.randint(0, l - 1)
    T = k * l
    P, mu, D, D1, D0, rho = rand_chain(rng, 2, T)
    lam = max(abs(x) for t in mu for w in t for x in w)
    _, _, tau = pure(P, mu, D1, D0, T)
    edm = expect(k, lambda z: dm_given(z, means(P, mu, D, path_of(z, l), T), l, b))
    fa = fate(tau, k, l, b)
    carry = edm - (1 - F(1, 2**k)) * fa
    assert abs(carry) <= (1 - F(1, 2**k)) * 4 * lam * geo(rho, b, l) / (l - b)
    # the paper's form, with an explicit 2^{-k} term
    if rho < 1:
        assert abs(edm - fa) <= 4 * lam * rho**b / ((1 - rho) * (l - b)) + 2 * lam / 2**k


def test_dm_bias_no_carryover_is_exactly_minus_2_pow_k_fate():
    """With no carryover (state-free means) `E DM - FATE = -2^{-k} FATE`: the paper's
    `O(2^{-k})` is the `k_1 in {0, k}` event, `|.| <= 2 Lambda 2^{-k}`."""
    k, l, b = 3, 2, 1
    mu1 = [F(1), F(1, 2), F(-1), F(1, 3), F(1, 4), F(0)]
    mu0 = [F(0), F(-1), F(1, 2), F(0), F(-1, 3), F(1)]
    tau = [a - c for a, c in zip(mu1, mu0)]
    edm = expect(k, lambda z: dm_given(z, [mu1[t] if z[t // l] else mu0[t] for t in range(k * l)], l, b))
    assert edm - fate(tau, k, l, b) == -F(1, 2**k) * fate(tau, k, l, b)


def test_dm_mixing_bias_attained_order():
    """The mixing-bias bound is attained up to a factor 2 by the copy chain (bias / bound = 0.585):
    half the blocks follow a switch. `P^w(x,.) = rho delta_x + (1 - rho) delta_w` has Dobrushin `rho`."""
    rho, lam, k, l, b = F(1, 2), F(1), 6, 3, 1
    T = k * l
    P = [[[[rho + (1 - rho), F(0)], [1 - rho, rho]], [[rho, 1 - rho], [F(0), rho + (1 - rho)]]] for _ in range(T)]
    mu = [[[-lam, lam], [-lam, lam]] for _ in range(T)]
    D1, D0 = [F(0), F(1)], [F(1), F(0)]
    D = [F(1, 2), F(1, 2)]
    _, _, tau = pure(P, mu, D1, D0, T)
    edm = expect(k, lambda z: dm_given(z, means(P, mu, D, path_of(z, l), T), l, b))
    bias = abs(edm - fate(tau, k, l, b))
    bound = 4 * lam * geo(rho, b, l) / (l - b)
    assert bound / 2 < bias <= bound


def test_burnin_bias_identity():
    """Lemma 11 second part: per block, `FATE - GATE = (b/l)(mean_focal tau - mean_burnin tau)`,
    hence `|FATE - GATE| <= Psi b / l` (Lean `fate_sub_gate`, `abs_fate_sub_gate_le`)."""
    rng = random.Random(7)
    for _ in range(20):
        k, l = rng.randint(1, 4), rng.randint(2, 5)
        b = rng.randint(0, l - 1)
        tau = [F(rng.randint(-6, 6), 3) for _ in range(k * l)]
        lhs = fate(tau, k, l, b) - gate(tau, k, l)
        rhs = sum(
            F(b, l)
            * (
                sum(tau[i * l + s] for s in range(b, l)) / (l - b)
                - (sum(tau[i * l + s] for s in range(b)) / b if b else 0)
            )
            for i in range(k)
        ) / k
        assert lhs == rhs
        psi = max(tau) - min(tau)
        assert abs(lhs) <= psi * F(b, l)


# ---------------------------------------------------------------------------------------------
# Theorem 1 / Lemma 12: variance


def test_taylor_k_over_k1():
    """Eq. (taylor): `E[k / max(k_1, 1)] = 2 + 2/k + o(1/k)`; `k^2` times the remainder stays
    bounded (it tends to 6)."""
    from math import comb

    for k in (10, 20, 40, 80, 160):
        e = sum(F(comb(k, j), 2**k) * F(k, max(j, 1)) for j in range(0, k + 1))
        assert abs((e - 2 - F(2, k)) * k * k) < 10


def test_dm_noise_term_exact():
    """With `Var(eps_t | F_t) = sigma^2` the noise part of `Var DM` is exactly
    `sigma^2 / (k (l - b)) E[k/k_1 + k/k_0; both >= 1]` (the first step of Lemma 12's proof). The
    expansion of `E[k/k_1]` is `test_taylor_k_over_k1`."""
    for k in range(2, 9):
        for l, b in ((2, 0), (3, 1)):
            sig2 = F(1)

            def noise(z, l=l, b=b, k=k):
                k1 = sum(z)
                if k1 in (0, k):
                    return F(0)
                return sum((F(1, k1) if z[i] else F(1, k - k1)) ** 2 for i in range(k)) * (l - b) * sig2 / (l - b) ** 2

            e = expect(k, noise)
            target = sig2 / (k * (l - b)) * expect(k, lambda z, k=k: F(k, sum(z)) + F(k, k - sum(z)) if 0 < sum(z) < k else F(0))
            assert e == target


def var_dm(P, mu, D, k, l, b):
    """Exact `Var DM` with `sigma = 0`: `DM = sum_t c_t(z) mu_t(S_t, W_t)` with Hajek weights
    `c_t(z)`. `E[X^2 | z]` uses the backward values `g_t(s) = E[sum_{u >= t} c_u mu_u | S_t = s]`."""
    T, n = k * l, len(D)
    m1 = m2 = F(0)
    for z in designs(k):
        path, k1 = path_of(z, l), sum(z)
        c = [F(0)] * T
        if 0 < k1 < k:
            for i in range(k):
                for s in range(b, l):
                    c[i * l + s] = ((F(1, k1) if z[i] else 0) - (F(1, k - k1) if not z[i] else 0)) / (l - b)
        L = laws(P, D, path, T)
        g = [[F(0)] * n for _ in range(T + 1)]
        for t in range(T - 1, -1, -1):
            for s in range(n):
                nxt = sum(P[t][path[t]][s][u] * g[t + 1][u] for u in range(n)) if t < T - 1 else F(0)
                g[t][s] = c[t] * mu[t][path[t]][s] + nxt
        sq = F(0)
        for t in range(T):
            for s in range(n):
                a = c[t] * mu[t][path[t]][s]
                sq += L[t][s] * (a * a + 2 * a * (g[t][s] - a))
        m1 += sum(L[0][s] * g[0][s] for s in range(n))
        m2 += sq
    N = 2**k
    return m2 / N - (m1 / N) ** 2


def theorem1_var_leading(lam, k, l, b, rho):
    """Theorem 1's variance bound without the noise term and the `O(1/k^2)` remainder."""
    return 16 * lam**2 / k + 16 * lam**2 * rho**b / (k * (l - b) * (1 - rho))


def mixing_chain(rng, T):
    """Random 2-state chain with strictly positive kernels, so the Dobrushin coefficient is `< 1`."""
    P = [[[[x / 5 for x in (F(a), 5 - F(a))] for a in (rng.randint(1, 4), rng.randint(1, 4))] for _ in range(2)] for _ in range(T)]
    mu = [[[F(rng.randint(-4, 4), 4) for _ in range(2)] for _ in range(2)] for _ in range(T)]
    rho = max(dobrushin(P[t][w]) for t in range(T) for w in range(2))
    return P, mu, rho


@pytest.mark.parametrize("seed", range(4))
def test_dm_variance_vs_theorem1(seed):
    """Theorem 1 / Lemma 12 with `sigma = 0`, `k = 8`, `l = 4`, `b = 3`: the exact variance is
    below the leading terms `16 Lambda^2/k + 16 Lambda^2 rho^b/(k(l-b)(1-rho))`. Not vacuous:
    `|DM| <= 2 Lambda` only gives `4 Lambda^2`, and the bound is below that (`rho <= 3/5`)."""
    rng = random.Random(300 + seed)
    k, l, b = 8, 4, 3
    P, mu, rho = mixing_chain(rng, k * l)
    lam = max(abs(x) for t in mu for w in t for x in w)
    bound = theorem1_var_leading(lam, k, l, b, rho)
    assert rho < 1 and bound < 4 * lam**2
    assert var_dm(P, mu, [F(1, 2), F(1, 2)], k, l, b) <= bound


def test_dm_variance_block_alternating():
    """The largest variance found: state-free means `mu_t = +-Lambda` alternating by block, the
    same for both arms (`tau = 0`). `k Var DM` is `5.37 Lambda^2` at `k = 8` and `5.08 Lambda^2` at
    `k = 10`, about a third of Theorem 1's `16 Lambda^2`, decreasing towards `4 Lambda^2`."""
    for k, lo, hi in ((8, F(53, 10), F(54, 10)), (10, F(50, 10), F(51, 10))):
        l, b = 2, 0
        T = k * l
        P = [[[[F(1), F(0)], [F(0), F(1)]] for _ in range(2)] for _ in range(T)]
        mu = [[[F(1) if (t // l) % 2 else F(-1)] * 2 for _ in range(2)] for t in range(T)]
        kv = k * var_dm(P, mu, [F(1), F(0)], k, l, b)
        assert lo < kv < hi
        assert kv < 16


# ---------------------------------------------------------------------------------------------
# Corollaries 7 and 8 (Supplement A) and the constant of Theorem 5


def lead(c, lam, T, l):
    """Theorem 1's leading terms at `b = 0`: mixing bias squared plus `16 Lambda^2 / k`."""
    return 16 * lam**2 / (c**2 * l**2) + 16 * lam**2 * l / T


def test_corollary7_constant():
    """Corollary 7: at `c^2 l^3 = (4/3) T` Theorem 1's leading terms are `28 Lambda^2 l / T`, with
    cube `(87808/3) Lambda^6/(c^2 T^2)` (about `30.82` against the stated `48^{2/3} ~ 13.21`); the
    minimum over `l`, at `c^2 l^3 = 2T`, has cube `27648 Lambda^6/(c^2 T^2)` (`~ 30.24`). Lean
    `cor7_*`."""
    lam = F(1)
    for c in (F(1, 2), F(1, 3), F(2, 3)):
        l = F(4)
        T = l**3 * F(3, 4) * c**2
        v = lead(c, lam, T, l)
        assert 16 * lam**2 / (c**2 * l**2) == 12 * lam**2 * l / T
        assert v == 28 * lam**2 * l / T
        assert v**3 == F(87808, 3) * lam**6 / (c**2 * T**2)
        T2 = l**3 * c**2 / 2
        assert lead(c, lam, T2, l) == 24 * lam**2 * l / T2
        assert lead(c, lam, T2, l) ** 3 == 27648 * lam**6 / (c**2 * T2**2)
    rng = random.Random(3)
    for _ in range(200):
        c, T, l = F(rng.randint(1, 9), 10), F(rng.randint(10, 10**6)), F(rng.randint(1, 500))
        assert lead(c, lam, T, l) ** 3 >= 27648 * lam**6 / (c**2 * T**2) > 2304 * lam**6 / (c**2 * T**2)


def test_corollary8_algebra():
    """Corollary 8: with `l = b + C`, `T = k l`, `rho^{2b} T <= 1`, Theorem 1's leading terms are
    `<= (16 Lambda^2 + 4 sigma^2 / C) l / T + 16 Lambda^2 / ((1-rho)^2 C^2 T) + 16 Lambda^2 rho^b l /
    ((1-rho) C T)` (Lean `leadTerms_le_of_mixing`)."""
    rng = random.Random(4)
    for _ in range(200):
        rho = F(rng.randint(1, 9), 10)
        b, C, k = rng.randint(0, 30), rng.randint(1, 5), rng.randint(1, 50)
        l = b + C
        T = k * l
        if rho ** (2 * b) * T > 1:
            continue
        lam, sig = F(rng.randint(1, 5)), F(rng.randint(0, 5))
        lhs = (4 * lam * rho**b / ((1 - rho) * C)) ** 2 + 16 * lam**2 / k + 4 * sig**2 / (k * C) + 16 * lam**2 * rho**b / (k * C * (1 - rho))
        rhs = (16 * lam**2 + 4 * sig**2 / C) * l / T + 16 * lam**2 / ((1 - rho) ** 2 * C**2 * T) + 16 * lam**2 * rho**b * l / ((1 - rho) * C * T)
        assert lhs <= rhs


def test_log_block_coefficients():
    """With `l = (t_mix/2) log T + C` and `k = T / l`, `a Lambda^2 / k` divided by
    `t_mix log T / T` tends to `a/2`: `8` for Corollary 8 (`a = 16`; stated `6`), `44` for Theorem
    5 (`a = 88`; stated `44`). `4 sigma^2/(k C)` gives `2 sigma^2 / C`, as stated."""
    tmix, C, lam, sig = F(3), F(2), F(1), F(1)
    for a, target in ((16, 8), (88, 44)):
        for L in (F(10**3), F(10**6)):  # L = log T; T only enters through the ratio
            l = tmix / 2 * L + C
            ratio = a * lam**2 * l / (tmix * L)  # (a Lambda^2 l / T) / (t_mix L / T)
            assert abs(ratio - target) <= a * C / (tmix * L)
    L = F(10**6)
    l = tmix / 2 * L + C
    assert abs(4 * sig**2 / C * l / (tmix * L) - 2 * sig**2 / C) < F(1, 10**5)


# ---------------------------------------------------------------------------------------------
# Theorem 5: the bias-corrected estimator


def bc_weights(k):
    """`a_i = E[1{Z_i = Z_{i-1} = 1} / k_11; k_11 >= 1]`, `i = 1..k-1`."""
    a = [F(0)] * k
    for z in designs(k):
        k11 = sum(z[i] * z[i - 1] for i in range(1, k))
        for i in range(1, k):
            if z[i] and z[i - 1]:
                a[i] += F(1, k11)
    return [x / 2**k for x in a]


def test_bc_weights_not_uniform():
    """The burn-in weights of the BC estimator differ across blocks once `k >= 4` (end pairs
    overlap one pair, interior pairs two), so `E[BC]` is not `GATE` up to `O(2^{-k})` even
    without carryover. Their sum is `P(k_11 >= 1) = 1 - F_{k+2}/2^k` (Fibonacci), so the empty
    event has probability `~ 0.809^k`, not `2^{-k}`."""
    a4 = bc_weights(4)
    assert a4[1:] == [F(17, 96), F(7, 48), F(17, 96)]
    fib = [0, 1]
    for _ in range(30):
        fib.append(fib[-1] + fib[-2])
    for k in range(2, 11):
        assert sum(bc_weights(k)) == 1 - F(fib[k + 2], 2**k)


def test_bc_weights_one_over_k_uniformly():
    """Proof of Lemma 16: `E[Z_i Z_{i-1} / k_11] = 1/k + O(1/k^2)` uniformly over blocks `i >= 2`
    (paper indexing). Exactly, `k^2 max_i |a_i - 1/k|` stays below 2 for `k = 4..12`; block 1 has
    weight 0, which the proof's first step charges to its `O(1/k)` remainder."""
    for k in range(4, 13):
        a = bc_weights(k)
        assert a[0] == 0
        assert k * k * max(abs(x - F(1, k)) for x in a[1:]) < 2


def wb(w, z, i):
    """Lean `wb`: `1{Z_i = Z_{i-1} = w} / k_ww` for `i >= 1`, `0/0 = 0`."""
    k = len(z)
    hit = [j >= 1 and z[j] == w and z[j - 1] == w for j in range(k)]
    return F(int(hit[i]), sum(hit)) if hit[i] else F(0)


def test_sum_wb_le():
    """Lean `sum_wb_le`: the self-normalized burn-in weights sum to at most 1 (exactly 1 when
    `k_ww >= 1`), for every assignment."""
    for k in range(1, 9):
        for z in designs(k):
            for w in (0, 1):
                tot = sum(wb(w, z, i) for i in range(k))
                kww = sum(1 for j in range(1, k) if z[j] == w and z[j - 1] == w)
                assert tot == (1 if kww else 0) <= 1


@pytest.mark.parametrize("seed", range(4))
def test_bc_design_eq(seed):
    """Lean `Ez_bc_pure` and `bc_design_eq`, random `mu1, mu0`: `E BC(pure) = ((l-b)/l)(1 -
    2^{-k}) FATE + (1/l) sum_i A_i sum_{s<b} tau_{il+s}`, hence `E BC(pure) - GATE = -((l-b)/l)
    2^{-k} FATE + (1/l) sum_i (A_i - 1/k) sum_{s<b} tau_{il+s}`, with `A_i` from `bc_weights`."""
    rng = random.Random(900 + seed)
    for _ in range(5):
        k, l = rng.randint(1, 6), rng.randint(2, 4)
        b = rng.randint(0, l - 1)
        T = k * l
        mu1 = [F(rng.randint(-6, 6), 3) for _ in range(T)]
        mu0 = [F(rng.randint(-6, 6), 3) for _ in range(T)]
        tau = [x - y for x, y in zip(mu1, mu0)]
        A = bc_weights(k)
        burn = [sum(tau[i * l + s] for s in range(b)) for i in range(k)]
        ebc = expect(k, lambda z: bc_given(z, [mu1[t] if z[t // l] else mu0[t] for t in range(T)], l, b))
        fa = fate(tau, k, l, b)
        assert ebc == F(l - b, l) * (1 - F(1, 2**k)) * fa + sum(A[i] * burn[i] for i in range(k)) / l
        assert ebc - gate(tau, k, l) == -F(l - b, l) * F(1, 2**k) * fa + sum((A[i] - F(1, k)) * burn[i] for i in range(k)) / l


@pytest.mark.parametrize("seed", range(6))
def test_bc_bias_corrected_bound(seed):
    """Lean `bc_bias_le`: `|E BC - GATE - design| <= 4 Lambda rho^b (1 - rho^l)/((1 - rho) l)`,
    where `design` is the bias of the same estimator without carryover (pure means plugged in)."""
    rng = random.Random(500 + seed)
    k, l = rng.randint(2, 4), rng.randint(2, 3)
    b = rng.randint(0, l - 1)
    T = k * l
    P, mu, D, D1, D0, rho = rand_chain(rng, 2, T)
    lam = max(abs(x) for t in mu for w in t for x in w)
    m1, m0, tau = pure(P, mu, D1, D0, T)
    ebc = expect(k, lambda z: bc_given(z, means(P, mu, D, path_of(z, l), T), l, b))
    design = expect(k, lambda z: bc_given(z, [m1[t] if z[t // l] else m0[t] for t in range(T)], l, b)) - gate(tau, k, l)
    assert abs(ebc - gate(tau, k, l) - design) <= 4 * lam * geo(rho, b, l) / l + 4 * lam * sum(rho ** (l + s) for s in range(b)) / l
    assert geo(rho, b, l) + sum(rho ** (l + s) for s in range(b)) == geo(rho, b, b + l)


def bc_design_bias_closed(k, l, b, lam):
    """No carryover; `tau = 2 Lambda` everywhere except the burn-in of block 0 (`-2 Lambda`).
    `E BC - GATE = -((l-b)/l) 2^{-k} FATE + (b/l)[2 Lambda P(k_11 >= 1) - (1/k) 2 Lambda (k - 2)]`."""
    fib = [0, 1]
    for _ in range(k + 3):
        fib.append(fib[-1] + fib[-2])
    p = 1 - F(fib[k + 2], 2**k)
    return -F(l - b, l) * F(1, 2**k) * 2 * lam + F(b, l) * 2 * lam * (p - F(k - 2, k))


def test_bc_bias_closed_form_matches_enumeration():
    lam = F(1)
    for k in range(2, 8):
        for l, b in ((2, 1), (3, 2), (4, 3)):
            T = k * l
            mu1 = [(-lam if (t < b) else lam) for t in range(T)]
            mu0 = [-x for x in mu1]
            tau = [a - c for a, c in zip(mu1, mu0)]
            ebc = expect(k, lambda z: bc_given(z, [mu1[t] if z[t // l] else mu0[t] for t in range(T)], l, b))
            assert ebc - gate(tau, k, l) == bc_design_bias_closed(k, l, b, lam)


def test_bc_design_bias_order_one_over_k():
    """Theorem 5's `O(1/k)` term is needed: without carryover the mixing term is 0, yet
    `k |E BC - GATE| -> 4 Lambda b / l` (here `3.6`), so the remainder is of exact order `1/k` and
    not `O(2^{-k})` (Lean `bc_design_eq`)."""
    lam, l, b = F(1), 10, 9
    for k in (20, 40, 80, 200):
        kb = bc_design_bias_closed(k, l, b, lam) * k
        assert F(2) < kb < F(36, 10)
        assert bc_design_bias_closed(k, l, b, lam) * 2**k > 10**5  # not O(2^{-k})
    assert abs(bc_design_bias_closed(200, l, b, lam) * 200 - F(36, 10)) < F(1, 10**6)


def test_var_sum_pairs():
    """Proofs of Lemmas 17 and 19: `Var sum_{i=1}^k Z_i Z_{i-1} = 5k/16 + O(1)` (with the extra
    `Z_0`): exactly `(5k - 2)/16`; Lemma 17 uses the `k - 1` pairs without `Z_0`."""
    for k in range(1, 9):
        zs = list(itertools.product((0, 1), repeat=k + 1))
        vals = [sum(z[i] * z[i - 1] for i in range(1, k + 1)) for z in zs]
        m = F(sum(vals), len(zs))
        v = F(sum(x * x for x in vals), len(zs)) - m * m
        assert v == F(5 * k - 2, 16)


# ---------------------------------------------------------------------------------------------
# Theorem 5's O(1/k) term with an explicit constant (Lean `Weights.lean`)


def burnin_weights(k):
    """`A_i = E[1{Z_i = Z_{i-1} = 1} / k_11]`, with `A_0 = 0`."""
    A = [F(0)] * k
    for z in designs(k):
        q = [0] + [z[i] * z[i - 1] for i in range(1, k)]
        k11 = sum(q)
        if k11:
            for i in range(k):
                A[i] += F(q[i], k11)
    return [a / 2**k for a in A]


def test_sum_abs_weights_le_38_over_k():
    """Lean `sum_abs_bcWeight_sub_le`: `Sum_i |A_i - 1/k| <= 38/k`."""
    for k in range(1, 12):
        assert sum(abs(a - F(1, k)) for a in burnin_weights(k)) <= F(38, k)


def test_covariance_with_k11_and_second_order_identity():
    """Lean `abs_covSum_le`, `Ez_kww_sub_sq`, `sq_mul_wb`, with `m = E k_11 = (k - 1)/4`."""
    for k in range(2, 10):
        m = F(k - 1, 4)
        q = {z: [0] + [z[i] * z[i - 1] for i in range(1, k)] for z in designs(k)}
        cov = [expect(k, lambda z: F(q[z][i] * sum(q[z]))) - m / 4 for i in range(1, k)]
        assert max(abs(c) for c in cov) <= F(9, 16)
        assert expect(k, lambda z: (sum(q[z]) - m) ** 2) == sum(cov)
        for z in designs(k):
            K = sum(q[z])
            for qi in q[z]:
                w = F(qi, K) if K else F(0)
                assert m**2 * w == qi * (2 * m - K) + w * (K - m) ** 2


@pytest.mark.parametrize("seed", range(6))
def test_theorem5_bias_bound(seed):
    """Lean `bc_bias_le_paper` and `abs_bc_design_le` on random chains."""
    rng = random.Random(500 + seed)
    k, l, b = rng.choice([(3, 3, 1), (4, 2, 1), (5, 3, 2)])
    T = k * l
    P, mu, D, D1, D0, rho = rand_chain(rng, 3, T)
    lam = max(abs(x) for t in mu for w in t for x in w)
    m1, m0, tau = pure(P, mu, D1, D0, T)
    act = expect(k, lambda z: bc_given(z, means(P, mu, D, path_of(z, l), T), l, b))
    no_carry = expect(k, lambda z: bc_given(z, [m1[t] if z[t // l] else m0[t] for t in range(T)], l, b))
    assert abs(no_carry - gate(tau, k, l)) <= 78 * lam / k
    if rho < 1:
        assert abs(act - gate(tau, k, l)) <= 4 * lam * rho**b / ((1 - rho) * l) + 78 * lam / k


# ---------------------------------------------------------------------------------------------
# Corollaries 2, 3, 7, and 8: squared bias, and the hand argument for the printed constants


def test_corollary_7_squared_bias():
    """Lean `sq_bias_gate_le_printed`: with `(1 - rho)^2 l^3 >= (4/3) k l` the squared leading bias
    `(4 L/((1 - rho) l))^2` is at most `48^{2/3} L^2 ((1 - rho) T)^{-2/3}`; compared as cubes."""
    for rho, k, l in ((F(1, 2), 3, 4), (F(1, 2), 2, 4), (F(1, 3), 5, 4), (F(0), 3, 2)):
        T, c = k * l, 1 - rho
        assert c**2 * l**3 >= F(4, 3) * T
        lead = 4 / (c * l)
        assert lead**6 <= F(2304) / (c**2 * T**2)
        P, mu = copy_chain(T, rho)
        _, _, tau = pure(P, mu, [F(0), F(1)], [F(1), F(0)], T)
        e = expect(k, lambda z: dm_given(z, means(P, mu, [F(1), F(0)], path_of(z, l), T), l, 0))
        assert abs(e - gate(tau, k, l)) <= lead + F(2, 2**k)


def test_corollary_8_squared_bias():
    """Lean `sq_bias_fate_le_log_block`, on the copy chain with `b = ceil((t_mix/2) log T)`."""
    import math

    for rho, k, C in ((F(1, 2), 4, 1), (F(1, 2), 6, 1), (F(1, 3), 5, 2)):
        t = -1 / math.log(rho)
        found = False
        for b in range(1, 12):
            T = k * (b + C)
            h = t / 2 * math.log(T)
            if not h <= b <= h + 1:
                continue
            found, l = True, b + C
            P, mu = copy_chain(T, rho)
            _, _, tau = pure(P, mu, [F(0), F(1)], [F(1), F(0)], T)
            e = expect(k, lambda z: dm_given(z, means(P, mu, [F(1), F(0)], path_of(z, l), T), l, b))
            K = 4 / ((1 - float(rho)) * C) + 2 * (t + C + 1)
            assert float(e - fate(tau, k, l, b)) ** 2 <= K**2 / T
            gap = abs(float(fate(tau, k, l, b) - gate(tau, k, l)))
            assert float(e - gate(tau, k, l)) ** 2 <= (K / math.sqrt(T) + gap) ** 2
        assert found


def test_switch_weight_is_half_of_the_total_weight():
    """Hand argument for Corollaries 7 and 8: requiring a switch at block `i >= 1` leaves design
    mean weight `(1 - 2^{1-k})/(k - 1)`, against `2(1 - 2^{-k})/k` in total."""
    for k in range(2, 11):

        def wt(z, i):
            return F(1, sum(z)) if z[i] else F(1, k - sum(z))

        for i in range(1, k):
            assert expect(k, lambda z: wt(z, i) * (z[i] != z[i - 1])) == (1 - F(2, 2**k)) / (k - 1)
        assert expect(k, lambda z: wt(z, 0)) == 2 * (1 - F(1, 2**k)) / k


def test_block_alternating_variance_tends_to_4():
    """Hand argument for Corollaries 7 and 8: with means `+-1` alternating by block (even `k`), given
    `k_1` the variance is `k^2/(k_1 k_0 (k - 1))`. So `k Var` falls to 4, a quarter of Lemma 12's 16."""
    from math import comb

    def k_var(k):
        return k * sum(comb(k, j) * F(k * k, j * (k - j) * (k - 1)) for j in range(1, k)) / 2**k

    for k in (4, 6, 8):
        l = 1
        m = [F((-1) ** i) for i in range(k)]
        first = expect(k, lambda z: dm_given(z, m, l, 0))
        assert first == 0
        assert k * expect(k, lambda z: dm_given(z, m, l, 0) ** 2) == k_var(k)
    vals = [k_var(k) for k in (10, 40, 160, 640)]
    assert all(a > b > 4 for a, b in zip(vals, vals[1:]))
    assert vals[-1] < F(403, 100)


def test_corollaries_7_8_constants_from_the_hand_argument():
    """At `c^2 l^3 = (4/3) T`: `4/(c^2 l^2) + 4 l/T = 7 l/T`, and `7^3 (4/3) < 48^2`. At
    `l = (t/2) log T`, `4 l/T` has coefficient 2, below the printed 6."""
    c, l = F(1, 3), F(12)
    T = c**2 * l**3 * F(3, 4)
    assert 4 / (c**2 * l**2) + 4 * l / T == 7 * l / T
    assert F(7) ** 3 * F(4, 3) < F(48) ** 2
    assert F(4, 2) < 6


def test_lower_bound_instances():
    """The three instances of the hand argument for Corollaries 2 and 7's lower bound."""
    # effect on the burn-in only: the estimator's mean is 0 and the GATE is psi b/l
    k, l, b, psi = 4, 5, 2, F(1, 3)
    tau = [psi if t % l < b else F(0) for t in range(k * l)]
    assert expect(k, lambda z: dm_given(z, [tau[t] * z[t // l] for t in range(k * l)], l, b)) == 0
    assert gate(tau, k, l) == psi * b / l
    # copy chain, no burn-in: l |bias| stays bounded away from 0
    rho = F(1, 2)
    for l in (2, 4, 8, 16):
        T = k * l
        P, mu = copy_chain(T, rho)
        _, _, tau = pure(P, mu, [F(0), F(1)], [F(1), F(0)], T)
        e = expect(k, lambda z: dm_given(z, means(P, mu, [F(1), F(0)], path_of(z, l), T), l, 0))
        assert l * abs(e - gate(tau, k, l)) >= 1


# ---------------------------------------------------------------------------------------------
# Section 5.1's toy chains and Assumption 2


def toy_step(x, w):
    """One step of the state `(H, M)` of Section 5.1's random walk on `{0,...,20} x {1,2,3}`."""
    h, m = x
    up = F(7, 10) if w else F(3, 10)
    out = {}
    for h2, p in ((min(h + m, 20), up), (max(h - m, 0), 1 - up)):
        for m2 in (1, 2, 3):
            q = p * (F(2, 3) if m2 == m else F(1, 6))
            out[(h2, m2)] = out.get((h2, m2), F(0)) + q
    return out


def test_toy_random_walk_has_no_one_step_contraction():
    """Section 5.1: from `H = 0` and `H = 20` the next states are disjoint, so the total variation
    distance stays 1 and Assumption 2 fails for every `rho < 1`. The supports do not depend on the
    treatments; they meet for every pair of starting states after 4 steps, and not after 3, so the
    chain contracts total variation over 4 steps."""
    for w in range(2):
        for m in (1, 2, 3):
            a, b = toy_step((0, m), w), toy_step((20, m), w)
            assert sum(a.values()) == sum(b.values()) == 1
            assert not set(a) & set(b)
    states = [(h, m) for h in range(21) for m in (1, 2, 3)]
    nxt = {x: set(toy_step(x, 0)) for x in states}
    assert nxt == {x: set(toy_step(x, 1)) for x in states}
    sup = {x: {x} for x in states}
    for n in range(1, 5):
        sup = {x: set().union(*(nxt[y] for y in s)) for x, s in sup.items()}
        meet = all(sup[x] & sup[y] for x in states for y in states)
        assert meet == (n >= 4)


def test_toy_jump_to_zero_contracts():
    """The supplement's simpler chain jumps to 0 with probability at least 0.3 from every state, so
    the state `(H, M)` contracts total variation in one step, by at most 1 - 0.3/2 = 0.85."""
    states = [(h, m) for h in range(21) for m in (1, 2, 3)]
    for w in range(2):
        jump = F(3, 10) if w else F(7, 10)
        rows = {}
        for h, m in states:
            row = {}
            for h2, p in ((min(h + m, 20), 1 - jump), (0, jump)):
                for m2 in (1, 2, 3):
                    row[(h2, m2)] = row.get((h2, m2), F(0)) + p * (F(2, 3) if m2 == m else F(1, 6))
            rows[(h, m)] = row
        for x, y in itertools.combinations(states, 2):
            overlap = sum(min(p, rows[y].get(u, F(0))) for u, p in rows[x].items())
            assert 1 - overlap <= F(85, 100)
