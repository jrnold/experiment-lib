# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/DengLuChen/`.

Deng, Lu & Chen (arXiv:1602.05549v1), Bayesian optional stopping. Path spaces are enumerated
exactly with `fractions.Fraction`; the normal-mean formulas use floats.

Lean names: `cyl` (mass of the observed prefix), `bf`, `bfStop` (Bayes factor at tau),
`IsStoppingTime`, `calib` (E1[f] = E0[f BF_tau] for F_tau-measurable f), `calib_atom`, `post_atom`,
`fdr_bound`, `Coin.peek_argmax`, `Coin.peek_counterexample`, `Coin.reanalysis_counterexample`,
`Coin.stop_eq_one_iff`, `eq_bf1`, `bf1_boundary`, `bfComp_eq`, `bfComp_boundary`,
`bfComp_threshold_bounds`, `z_formula`.
"""

from __future__ import annotations

import math
import random
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

import pytest


def paths(n: int, k: int = 2) -> list[tuple[int, ...]]:
    return list(product(range(k), repeat=n))


def cyl(mu: dict, t: int, w: tuple) -> F:
    return sum((m for v, m in mu.items() if v[:t] == w[:t]), F(0))


def bf(mu0: dict, mu1: dict, t: int, w: tuple) -> F:
    d = cyl(mu0, t, w)
    return F(0) if d == 0 else cyl(mu1, t, w) / d


def random_law(n: int, rng: random.Random, zero_frac: float = 0.0) -> dict:
    """An arbitrary (non-i.i.d.) law on {0,1}^n with rational weights."""
    ws = {w: (0 if rng.random() < zero_frac else rng.randint(1, 9)) for w in paths(n)}
    if sum(ws.values()) == 0:
        ws[paths(n)[0]] = 1
    tot = sum(ws.values())
    return {w: F(x, tot) for w, x in ws.items()}


def hitting_time(n: int, pred) -> callable:
    """First t in 0..n with pred(t, prefix) or n: a stopping time."""

    def tau(w):
        for t in range(n + 1):
            if pred(t, w[:t]) or t == n:
                return t
        return n

    return tau


def is_stopping(tau, n: int) -> bool:
    ps = paths(n)
    return all(tau(v) == tau(w) for w in ps for v in ps if v[: tau(w)] == w[: tau(w)])


def masses_by_value(mu0, mu1, tau, ps):
    out = defaultdict(lambda: [F(0), F(0)])
    for w in ps:
        b = bf(mu0, mu1, tau(w), w)
        out[b][0] += mu0[w]
        out[b][1] += mu1[w]
    return out


@pytest.mark.parametrize("seed", range(40))
def test_calib_atom_random(seed):
    """Theorem 1 / eq. (bfeq): P(BF_tau = K | H1) = K P(BF_tau = K | H0), arbitrary laws and
    hitting times, with mu1 << mu0."""
    rng = random.Random(seed)
    n = 3
    mu0 = random_law(n, rng)
    mu1 = random_law(n, rng, zero_frac=0.2)
    thresh = {t: F(rng.randint(1, 8), 4) for t in range(n + 1)}
    tau = hitting_time(n, lambda t, pre: t > 0 and (bf(mu0, mu1, t, pre + (0,) * (n - t)) >= thresh[t] or rng_bits[t]))
    rng_bits = {t: rng.random() < 0.2 for t in range(n + 1)}
    assert is_stopping(tau, n)
    for K, (p0, p1) in masses_by_value(mu0, mu1, tau, paths(n)).items():
        assert p1 == K * p0


@pytest.mark.parametrize("seed", range(20))
def test_calib_general_f(seed):
    """`calib`: E1[f] = E0[f BF_tau] for f a function of the observed prefix at tau."""
    rng = random.Random(1000 + seed)
    n = 3
    mu0 = random_law(n, rng)
    mu1 = random_law(n, rng)
    cut = rng.randint(0, n)
    tau = hitting_time(n, lambda t, pre: t >= cut and (sum(pre) % 2 == 1))
    vals = {}

    def f(w):
        key = w[: tau(w)]
        if key not in vals:
            vals[key] = F(rng.randint(-5, 5), rng.randint(1, 4))
        return vals[key]

    ps = paths(n)
    lhs = sum(f(w) * mu1[w] for w in ps)
    rhs = sum(f(w) * bf(mu0, mu1, tau(w), w) * mu0[w] for w in ps)
    assert lhs == rhs


@pytest.mark.parametrize("seed", range(20))
def test_posterior_and_fdr(seed):
    """Eq. (main) with prior rho and the FDR bound P(H0 | PO >= K) <= 1/(1+K)."""
    rng = random.Random(2000 + seed)
    n = 3
    mu0, mu1 = random_law(n, rng), random_law(n, rng)
    rho = F(rng.randint(1, 9), 10)
    tau = hitting_time(n, lambda t, pre: t > 0 and bf(mu0, mu1, t, pre + (0,) * (n - t)) >= 2)
    ps = paths(n)
    po = {w: rho / (1 - rho) * bf(mu0, mu1, tau(w), w) for w in ps}
    for K in set(po.values()):
        a1 = sum(rho * mu1[w] for w in ps if po[w] == K)
        a0 = sum((1 - rho) * mu0[w] for w in ps if po[w] == K)
        assert a1 == K * a0
        if a0 + a1 > 0:
            assert a1 / (a0 + a1) == K / (1 + K)
    for K in [F(1, 2), F(1), F(3), F(9)]:
        r0 = sum((1 - rho) * mu0[w] for w in ps if po[w] >= K)
        r = sum(rho * mu1[w] + (1 - rho) * mu0[w] for w in ps if po[w] >= K)
        assert (1 + K) * r0 <= r


def coin_setup():
    """Two flips: H0 fair, H1 a 3/4-coin; `stop` and `peek` as in `Examples.lean`."""
    q = {1: F(3, 4), 0: F(1, 4)}
    ps = paths(2)
    mu0 = {w: F(1, 4) for w in ps}
    mu1 = {w: q[w[0]] * q[w[1]] for w in ps}
    stop = lambda w: 1 if w[0] == 1 else 2  # noqa: E731
    peek = lambda w: 2 if w[1] == 1 else 1  # noqa: E731
    return ps, mu0, mu1, stop, peek


def test_coin_examples():
    """`Coin.witness_calib` and `Coin.peek_counterexample`."""
    ps, mu0, mu1, stop, peek = coin_setup()
    assert is_stopping(stop, 2) and not is_stopping(peek, 2)
    m = masses_by_value(mu0, mu1, stop, ps)
    assert m[F(3, 2)] == [F(1, 2), F(3, 4)]
    m = masses_by_value(mu0, mu1, peek, ps)
    assert m[F(3, 2)][1] == F(3, 16) and F(3, 2) * m[F(3, 2)][0] == F(3, 8)


def test_peek_is_argmax_bf():
    """`Coin.peek_argmax`: Example 3's rule (report the checkpoint t in {1, 2} with the largest
    Bayes factor, after seeing both flips) is `peek`, with a unique maximizer on every path."""
    ps, mu0, mu1, _, peek = coin_setup()
    for w in ps:
        bfs = {t: bf(mu0, mu1, t, w) for t in (1, 2)}
        assert bfs[1] != bfs[2]
        assert peek(w) == max(bfs, key=bfs.get)


def reanalysis_masses(K: F, strict: bool) -> tuple[F, F]:
    """(P0, P1) of {fixed-horizon test at N = 2 failed to reject, BF_tau = 3/2} under `stop`.
    `strict`: the test rejects on BF_2 > K; otherwise on BF_2 >= K."""
    ps, mu0, mu1, stop, _ = coin_setup()

    def failed(w):
        b2 = bf(mu0, mu1, 2, w)
        return b2 <= K if strict else b2 < K

    sel = [w for w in ps if failed(w) and bf(mu0, mu1, stop(w), w) == F(3, 2)]
    return sum((mu0[w] for w in sel), F(0)), sum((mu1[w] for w in sel), F(0))


@pytest.mark.parametrize("K", [F(4, 5), F(1), F(5, 4), F(3, 2), F(2), F(11, 5)])
@pytest.mark.parametrize("strict", [False, True])
def test_reanalysis_both_conventions(K, strict):
    """`Coin.reanalysis_counterexample`: for 3/4 < K < 9/4 calibration fails (3/16 vs 3/8) whether
    the fixed-horizon test rejects on BF >= K or on BF > K."""
    p0, p1 = reanalysis_masses(K, strict)
    assert p1 == F(3, 16)
    assert F(3, 2) * p0 == F(3, 8)


def test_reanalysis_boundary_thresholds():
    """Why the Lean statement needs 3/4 < K < 9/4. At K = 9/4 the non-strict test still rejects
    two heads, but the strict test rejects nothing, so no path is dropped and Theorem 1 holds
    again. At K = 3/4 it is the non-strict test under which the counterexample vanishes."""
    p0, p1 = reanalysis_masses(F(9, 4), strict=False)
    assert (p1, F(3, 2) * p0) == (F(3, 16), F(3, 8))
    p0, p1 = reanalysis_masses(F(9, 4), strict=True)
    assert p1 == F(3, 4) == F(3, 2) * p0
    p0, p1 = reanalysis_masses(F(3, 4), strict=True)
    assert (p1, F(3, 2) * p0) == (F(3, 16), F(3, 8))
    p0, p1 = reanalysis_masses(F(3, 4), strict=False)
    assert p1 == 0 == p0


@pytest.mark.parametrize("K", [F(3, 5), F(1), F(7, 5)])
def test_stop_is_monitoring_at_k(K):
    """`Coin.stop_eq_one_iff`: for 1/2 < K < 3/2, `stop` stops after the first flip iff
    BF_1 >= K, iff BF_1 > K."""
    ps, mu0, mu1, stop, _ = coin_setup()
    for w in ps:
        b1 = bf(mu0, mu1, 1, w)
        assert (stop(w) == 1) == (b1 >= K) == (b1 > K)


def test_unbounded_tau_needs_no_finiteness():
    """The identity holds on {tau < oo}; under H1 a futility-only rule may never stop.
    Truncate a random walk at a large horizon and check the per-time identity summed so far."""
    p0, p1, n = F(1, 2), F(2, 3), 8
    ps = paths(n)
    mu0 = {w: math.prod(p0 if x else 1 - p0 for x in w) for w in ps}
    mu1 = {w: math.prod(p1 if x else 1 - p1 for x in w) for w in ps}
    stopped0 = stopped1 = F(0)
    for w in ps:
        # stop the first time BF <= 1/4 (futility only); paths that never stop are excluded
        for t in range(1, n + 1):
            if bf(mu0, mu1, t, w) <= F(1, 4):
                stopped0 += mu0[w]
                stopped1 += mu1[w]
                break
    # P1(stop) <= (1/4) P0(stop) since BF_tau <= 1/4 on {tau < oo}
    assert stopped1 <= F(1, 4) * stopped0


def iid_bf(p0: F, p1: F, pre: tuple) -> F:
    """Bayes factor of an i.i.d. Bernoulli prefix, H1 rate p1 against H0 rate p0."""
    return math.prod(((p1 / p0) if x else (1 - p1) / (1 - p0) for x in pre), start=F(1))


def test_iid_bf_matches_bf():
    p0, p1, n = F(1, 2), F(2, 3), 5
    ps = paths(n)
    mu0 = {w: math.prod(p0 if x else 1 - p0 for x in w) for w in ps}
    mu1 = {w: math.prod(p1 if x else 1 - p1 for x in w) for w in ps}
    for w in ps:
        for t in range(n + 1):
            assert bf(mu0, mu1, t, w) == iid_bf(p0, p1, w[:t])


@pytest.mark.parametrize("n", [6, 10, 14])
def test_futility_rule_never_stops_with_prob_8_9(n):
    """Futility-only rule: stop the first time BF_t <= 1/9. By the identity on {tau <= n},
    P1(tau <= n) <= (1/9) P0(tau <= n) <= 1/9 at every horizon n, so under H1 the rule has not
    stopped with probability at least 8/9, however long it runs."""
    p0, p1 = F(1, 2), F(2, 3)
    stopped0 = stopped1 = F(0)
    for w in paths(n):
        if any(iid_bf(p0, p1, w[:t]) <= F(1, 9) for t in range(1, n + 1)):
            stopped0 += math.prod(p0 if x else 1 - p0 for x in w)
            stopped1 += math.prod(p1 if x else 1 - p1 for x in w)
    assert 0 < stopped1 <= F(1, 9) * stopped0 <= F(1, 9)
    assert 1 - stopped1 >= F(8, 9)


def gauss(x: float, v: float) -> float:
    return math.exp(-(x**2) / (2 * v)) / math.sqrt(2 * math.pi * v)


@pytest.mark.parametrize(("n", "x", "d"), [(1, 0.3, 0.2), (100, 0.05, 0.2), (7, -1.0, 0.5)])
def test_eq_bf1(n, x, d):
    lhs = math.exp(-((x - d) ** 2) / (2 / n)) / math.exp(-(x**2) / (2 / n))
    assert math.isclose(lhs, math.exp(n / 2 * d * (2 * x - d)), rel_tol=1e-12)


def test_bf1_boundary_and_abs():
    rng = random.Random(7)
    for _ in range(500):
        n, d, k = rng.uniform(1, 200), rng.uniform(0.01, 1), rng.uniform(0.1, 20)
        x = rng.uniform(-1, 1)
        s = math.sqrt(n)
        lhs = k < math.exp(n / 2 * d * (2 * x - d))
        rhs = d / 2 * s + math.log(k) / (d * s) < s * x
        assert lhs == rhs
    # printed |sqrt(N) xbar| form fails
    n, x, d, k = 1, -1, 1, 1
    assert d / 2 + 0 < abs(x) and math.exp(n / 2 * d * (2 * x - d)) < k


def test_composite():
    rng = random.Random(8)
    for _ in range(500):
        n, s2, x, k = rng.uniform(1, 500), rng.uniform(0.001, 0.1), rng.uniform(-0.3, 0.3), rng.uniform(0.2, 20)
        a = n * s2
        ratio = gauss(x, s2 + 1 / n) / gauss(x, 1 / n)
        closed = math.exp(n * x**2 * a / (2 * (1 + a))) / math.sqrt(1 + a)
        assert math.isclose(ratio, closed, rel_tol=1e-9)
        z2 = n * x**2
        if abs(z2 - (1 + a) / a * (2 * math.log(k) + math.log(1 + a))) > 1e-9:
            assert (k < closed) == ((1 + a) / a * (2 * math.log(k) + math.log(1 + a)) < z2)


def test_composite_threshold_bounds():
    """`bfComp_threshold_bounds`: for K >= 1 and a >= 1,
    log a <= (1 + a)/a (2 log K + log(1 + a)) <= 2 (2 log K + log 2 + log a)."""
    rng = random.Random(10)
    for _ in range(500):
        a, k = math.exp(rng.uniform(0, 30)), math.exp(rng.uniform(0, 5))
        thr = (1 + a) / a * (2 * math.log(k) + math.log(1 + a))
        assert math.log(a) <= thr * (1 + 1e-12)
        assert thr <= 2 * (2 * math.log(k) + math.log(2) + math.log(a)) * (1 + 1e-12)


def test_z_formula():
    rng = random.Random(9)
    for _ in range(100):
        nt, nc = rng.randint(10, 1000), rng.randint(10, 1000)
        st, sc = rng.uniform(0.5, 3), rng.uniform(0.5, 3)
        delta_raw = rng.uniform(-1, 1)
        ne = 1 / (1 / nt + 1 / nc)
        sigma = math.sqrt(ne * (st**2 / nt + sc**2 / nc))
        z = delta_raw / math.sqrt(st**2 / nt + sc**2 / nc)
        d = delta_raw / sigma
        assert math.isclose(z, d * math.sqrt(ne), rel_tol=1e-12)
        printed = d / math.sqrt(sigma**2 / ne)
        assert math.isclose(printed, z / sigma, rel_tol=1e-12)


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
