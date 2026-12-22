# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/SchultzbergAnkargren/`.

Schultzberg & Ankargren (arXiv:2202.10992v2), resampling-free Poisson bootstrap for quantiles.
Ranks are 0-indexed as in the Lean files. A bootstrap draw is a multiplicity vector p; the sorted
bootstrap sample of ranks is `boot_list(p)` and `boot_idx(p, k)` is its k-th entry (`bootIdx`).

Exact checks use `fractions.Fraction`. Checks that involve Poisson probabilities (Theorem 1's
mixture over the bootstrap size, the Kolmogorov-Smirnov distance in Conjecture 1, and the
coverage of Corollary 1's interval under the exact index law) use floats, truncating the Poisson
sum far in the tails.
"""

from __future__ import annotations

import math
from fractions import Fraction as F
from itertools import product

import pytest

# ---------------------------------------------------------------------------- core objects


def boot_list(p: list[int]) -> list[int]:
    out: list[int] = []
    for j, m in enumerate(p):
        out += [j] * m
    return out


def boot_idx(p: list[int], k: int) -> int:
    lst = boot_list(p)
    return lst[k] if k < len(lst) else len(p)


def cum(p: list[int], i: int) -> int:
    return sum(p[:i])


def xgt(p: list[int], i: int) -> int:
    return sum(p[i + 1 :])


def counts(f: tuple[int, ...], n_ranks: int) -> list[int]:
    c = [0] * n_ranks
    for x in f:
        c[x] += 1
    return c


def k_weights(q: F, n: int) -> list[tuple[int, F]]:
    """Definition 1 at bootstrap size n: (1-indexed k', probability)."""
    x = q * (n + 1)
    fl = math.floor(x)
    r = x - fl
    if r == 0:
        return [(int(x), F(1))]
    return [(fl, 1 - r), (fl + 1, r)]


def bin_cdf(n: int, q: F, x: int) -> F:
    return sum((math.comb(n, j) * q**j * (1 - q) ** (n - j) for j in range(0, min(x, n) + 1)), F(0))


# ---------------------------------------------------------------------------- Index.lean


def all_p(N: int, top: int):
    return (list(p) for p in product(range(top + 1), repeat=N))


@pytest.mark.parametrize("N", [1, 2, 3, 4])
def test_boot_idx_lt_iff(N):
    """`bootIdx_lt_iff`: bootIdx p N k < i iff k < X_{<i}, for every k and i <= N."""
    for p in all_p(N, 3):
        for k in range(sum(p) + 3):
            for i in range(N + 1):
                assert (boot_idx(p, k) < i) == (k < cum(p, i))


@pytest.mark.parametrize("N", [1, 2, 3, 4])
def test_theorem1_three_conditions(N):
    """`bootIdx_eq_iff_three`: Theorem 1's three conditions characterize the index exactly."""
    for p in all_p(N, 3):
        n = sum(p)
        for k in range(n):
            for i in range(N):
                lhs = boot_idx(p, k) == i
                rhs = cum(p, i) <= k and p[i] > 0 and xgt(p, i) + k + 1 <= n
                assert lhs == rhs


@pytest.mark.parametrize("q", [F(1, 10), F(1, 4), F(1, 3), F(1, 2), F(9, 10)])
def test_theorem1_printed_cases_as_in_proof(q):
    """`bootIdx_eq_iff_of_int/ceil/floor`: the bounds in the proof of Theorem 1 are exact."""
    N = 3
    for p in all_p(N, 3):
        n = sum(p)
        x = q * (n + 1)
        r = x - math.floor(x)
        for kp, _ in k_weights(q, n):
            if not 1 <= kp <= n:
                continue
            for i in range(N):
                truth = boot_idx(p, kp - 1) == i
                if r == 0:
                    ub1, ub2 = x - 1, (1 - q) * (n + 1) - 1
                elif kp == math.floor(x) + 1:
                    ub1, ub2 = x - r, (1 - q) * (n + 1) + r - 2
                else:
                    ub1, ub2 = x - r - 1, (1 - q) * (n + 1) + r - 1
                assert truth == (cum(p, i) <= ub1 and p[i] > 0 and xgt(p, i) <= ub2)


def test_theorem1_printed_typo_counterexample():
    """`printed_round_up_bound_counterexample`: the printed q(n-1) - r excludes a true event."""
    q, p = F(1, 2), [1, 1]
    n = 2
    x = q * (n + 1)
    r = x - math.floor(x)
    assert boot_idx(p, 2 - 1) == 1  # rank 2 in the paper's 1-indexing
    assert not (cum(p, 1) <= q * (n - 1) - r)
    assert cum(p, 1) <= x - r


def test_theorem1_printed_typo_changes_probability():
    """Given S = 2 (multinomial, N = 2), the rounding-up term for rank 2: printed 1/4, true 3/4."""
    q, N, n = F(1, 2), 2, 2
    x = q * (n + 1)
    r = x - math.floor(x)
    printed = true = F(0)
    for f in product(range(N), repeat=n):
        p = counts(f, N)
        w = F(1, N**n)
        i = 1
        if cum(p, i) <= q * (n - 1) - r and p[i] > 0 and xgt(p, i) <= (1 - q) * (n + 1) + r - 2:
            printed += w
        if cum(p, i) <= x - r and p[i] > 0 and xgt(p, i) <= (1 - q) * (n + 1) + r - 2:
            true += w
    assert (printed, true) == (F(1, 4), F(3, 4))


def test_def1_floor_zero():
    """`small_sample_floor_rank_eq_zero`: q = 1/100, n = 50 rounds down to order statistic 0 w.p. 49/100."""
    assert k_weights(F(1, 100), 50) == [(0, F(49, 100)), (1, F(51, 100))]


# ---------------------------------------------------------------------------- Multinomial.lean


@pytest.mark.parametrize("n,N", [(0, 2), (1, 3), (2, 3), (3, 3), (4, 2), (3, 4)])
def test_card_count_lt(n, N):
    """`card_count_lt`: #{f | #{t | f t < a} = m} = C(n,m) a^m (N-a)^(n-m)."""
    for a in range(N + 1):
        for m in range(n + 2):
            c = sum(1 for f in product(range(N), repeat=n) if sum(x < a for x in f) == m)
            want = math.comb(n, m) * a**m * (N - a) ** (n - m) if m <= n else 0
            assert c == want


@pytest.mark.parametrize("n,N", [(1, 2), (2, 3), (3, 3), (4, 3), (3, 4), (5, 2)])
def test_multinomial_index_cdf(n, N):
    """`multinomial_index_cdf`: P(psi_k < i | S = n) = P(Bin(n, i/N) > k)."""
    for k in range(n + 1):
        for i in range(N + 1):
            c = sum(1 for f in product(range(N), repeat=n) if boot_idx(counts(f, N), k) < i)
            want = sum(math.comb(n, m) * i**m * (N - i) ** (n - m) for m in range(k + 1, n + 1))
            assert c == want


def test_two_sample_independence():
    """`two_sample_index_indep`: the joint count of (psi_c, psi_t) factorizes."""
    nc, Nc, nt, Nt, kc, kt = 2, 3, 3, 2, 1, 1
    for a in range(Nc + 1):
        for b in range(Nt + 1):
            joint = sum(
                1
                for fc in product(range(Nc), repeat=nc)
                for ft in product(range(Nt), repeat=nt)
                if boot_idx(counts(fc, Nc), kc) == a and boot_idx(counts(ft, Nt), kt) == b
            )
            mc = sum(1 for fc in product(range(Nc), repeat=nc) if boot_idx(counts(fc, Nc), kc) == a)
            mt = sum(1 for ft in product(range(Nt), repeat=nt) if boot_idx(counts(ft, Nt), kt) == b)
            assert joint == mc * mt


def pois(lam: float, n: int) -> float:
    return math.exp(-lam + n * math.log(lam) - math.lgamma(n + 1)) if lam > 0 else float(n == 0)


def test_poisson_factor():
    """`poisson_factor`: prod Poi(1)(p_j) = Poi(N)(n) * multinomial(p) / N^n."""
    for p in all_p(3, 4):
        n, N = sum(p), len(p)
        lhs = math.prod(pois(1.0, x) for x in p)
        mult = math.factorial(n) // math.prod(math.factorial(x) for x in p)
        assert lhs == pytest.approx(pois(N, n) * mult / N**n, rel=1e-12)


# ---------------------------------------------------------------------------- Theorem 1, Poisson


def bin_sf_float(n: int, p: float, k: int) -> float:
    """P(Bin(n, p) >= k)."""
    if k <= 0:
        return 1.0
    if p <= 0:
        return 0.0
    if p >= 1:
        return 1.0 if k <= n else 0.0
    return sum(math.comb(n, j) * p**j * (1 - p) ** (n - j) for j in range(k, n + 1))


def poisson_index_cdf(N: int, q: F, tail: float = 12.0) -> tuple[list[float], float]:
    """H[i] = P(psi <= i), 1-indexed i, under the Poisson bootstrap; plus the mass where
    Definition 1 selects a nonexistent order statistic (k' = 0 or k' > n)."""
    lo = max(0, int(N - tail * math.sqrt(N)) - 5)
    hi = int(N + tail * math.sqrt(N)) + 10
    H = [0.0] * (N + 1)
    undef = 0.0
    for n in range(lo, hi + 1):
        pn = pois(N, n)
        for kp, w in k_weights(q, n):
            if not 1 <= kp <= n:
                undef += pn * float(w)
                continue
            for i in range(N + 1):
                H[i] += pn * float(w) * bin_sf_float(n, i / N, kp)
    return H, undef


def test_theorem1_poisson_brute_force():
    """The mixture form of Theorem 1 agrees with brute-force enumeration of Poisson draws."""
    N, q, top = 3, F(1, 3), 14
    brute = [0.0] * (N + 1)
    for p in all_p(N, top):
        w = math.prod(pois(1.0, x) for x in p)
        n = sum(p)
        for kp, wk in k_weights(q, n):
            if 1 <= kp <= n:
                psi1 = boot_idx(p, kp - 1) + 1  # 1-indexed
                for i in range(psi1, N + 1):
                    brute[i] += w * float(wk)
    H, _ = poisson_index_cdf(N, q)
    for i in range(1, N + 1):
        assert brute[i] == pytest.approx(H[i], abs=1e-9)


def test_def1_undefined_mass_q001_N100():
    """Definition 1 selects no order statistic with probability about 0.035 at N = 100, q = 0.01."""
    _, undef = poisson_index_cdf(100, F(1, 100))
    assert undef == pytest.approx(0.035, abs=0.001)


@pytest.mark.parametrize("q", [F(1, 10), F(1, 4)])
def test_conjecture1_not_exact_but_shrinking(q):
    """Conjecture 1: the binomial law is an approximation. The KS distance is positive and shrinks
    roughly like N^(-1/2)."""
    ks = {}
    for N in [50, 200]:
        H, _ = poisson_index_cdf(N, q)
        ks[N] = max(abs(float(bin_cdf(N + 1, q, i)) - H[i]) for i in range(1, N + 1))
    assert ks[50] > 0.005 and ks[200] > 0.002
    assert 1.5 < ks[50] / ks[200] < 2.6


def test_poisson_N1():
    """`poisson_N1_ne`: N = 1, q = 1/2 gives H(1) = 1 - e^-1, not 3/4."""
    H, _ = poisson_index_cdf(1, F(1, 2))
    assert H[1] == pytest.approx(1 - math.exp(-1), abs=1e-12)
    assert bin_cdf(2, F(1, 2), 1) == F(3, 4)


# ---------------------------------------------------------------------------- Intervals.lean


def test_aos_count_and_printed():
    """`aos_count`, `aos_printed_wrong`: N = 3, M = 3, a = 1, r = 1, s = 2."""
    c = sum(
        1
        for f in product(range(3), repeat=3)
        if boot_idx(counts(f, 3), 0) < 1 and 1 <= boot_idx(counts(f, 3), 1)
    )
    assert c == 12
    q = F(1, 3)
    assert F(c, 27) == 3 * q * (1 - q) ** 2
    assert 3 * q * (1 - q) == F(2, 3)


@pytest.mark.parametrize("N,M,a", [(3, 3, 1), (4, 2, 1), (3, 4, 3)])
def test_aos_count_general(N, M, a):
    for r in range(1, N + 1):
        for s in range(r + 1, N + 2):
            c = sum(
                1
                for f in product(range(M), repeat=N)
                if boot_idx(counts(f, M), r - 1) < a and a <= boot_idx(counts(f, M), s - 1)
            )
            want = sum(math.comb(N, i) * a**i * (M - a) ** (N - i) for i in range(r, s))
            assert c == want


def eq1_printed_and_true(N: int, q: F, r: int, s: int) -> tuple[F, F]:
    printed = sum((math.comb(N, i) * q**i * (1 - q) ** i for i in range(r, s)), F(0))
    true = sum((math.comb(N, i) * q**i * (1 - q) ** (N - i) for i in range(r, s)), F(0))
    return printed, true


def test_aos_coverage_two_tails():
    """`aos_coverage`: for continuous F the coverage is P(Y_(r) <= xi) - P(Y_(s) <= xi), a difference
    of two binomial tails, and equals the corrected sum; `aos_printed_wrong_gaussian` is N = 3."""
    for N in range(2, 8):
        for q in [F(1, 10), F(1, 3), F(1, 2), F(9, 10)]:
            for r in range(1, N):
                for s in range(r + 1, N + 1):
                    want = bin_cdf(N, q, s - 1) - bin_cdf(N, q, r - 1)
                    assert eq1_printed_and_true(N, q, r, s)[1] == want
    assert eq1_printed_and_true(3, F(1, 3), 1, 2) == (F(2, 3), F(4, 9))


def index_interval(N: int, q: F, alpha: F) -> tuple[int, int, int]:
    """(i_L, i_U, i_U') for psi ~ Bin(N+1, q), with the two readings of Corollary 1's i_U:
    (a) i_U = min{i : P(psi <= i) >= 1 - alpha/2}; (b) i_U' = min{i : P(psi >= i) <= alpha/2}."""
    G = [bin_cdf(N + 1, q, i) for i in range(N + 2)]
    iL = max((i for i in range(N + 1) if G[i] <= alpha / 2), default=0)
    iUa = min(i for i in range(1, N + 2) if G[i] >= 1 - alpha / 2)
    iUb = min(i for i in range(1, N + 3) if i == N + 2 or 1 - G[i - 1] <= alpha / 2)
    return iL, iUa, iUb


def aos_interval(N: int, q: F, alpha: F) -> tuple[int, int]:
    r = max(r for r in range(1, N + 1) if bin_cdf(N, q, r - 1) <= alpha / 2)
    s = min(s for s in range(1, N + 1) if 1 - bin_cdf(N, q, s - 1) <= alpha / 2)
    return r, s


def coverage(N: int, q: F, iL: int, iU: int) -> F:
    return bin_cdf(N, q, iU - 1) - bin_cdf(N, q, iL - 1)


def test_binom_index_ne_aos():
    """`binom_index_ne_aos`: at N = 20 the index and AOS pairs differ under both readings of i_U."""
    assert index_interval(20, F(1, 2), F(1, 20)) == (5, 15, 16)
    assert aos_interval(20, F(1, 2), F(1, 20)) == (6, 15)


def test_binom_index_N10_depends_on_reading():
    """At N = 10, alpha = 1/10 the pairs differ under reading (a) and agree under (b)."""
    assert index_interval(10, F(1, 2), F(1, 10)) == (2, 8, 9)
    assert aos_interval(10, F(1, 2), F(1, 10)) == (2, 9)


def test_binom_index_coverage_reading_a_both_sides():
    """`binom_index_cover_above`, `binom_index_cover_below`: reading (a) of i_U."""
    a = F(1, 20)
    assert index_interval(20, F(1, 2), a)[:2] == (5, 15)
    assert coverage(20, F(1, 2), 5, 15) == F(127585, 131072) > 1 - a
    assert index_interval(58, F(1, 4), a) == (8, 21, 22)
    assert coverage(58, F(1, 4), 8, 21) < 1 - a


def test_binom_index_coverage_reading_b():
    """`binom_index_cover_ge`: under reading (b) the binomial-index interval never under-covers."""
    checked = 0
    for N in range(2, 41):
        for q in [F(1, 10), F(1, 4), F(1, 2), F(9, 10)]:
            for a in [F(1, 20), F(1, 10)]:
                iL, _, iUb = index_interval(N, q, a)
                if iL >= 1:
                    assert coverage(N, q, iL, iUb) >= 1 - a
                    checked += 1
    assert checked > 100
    assert float(coverage(58, F(1, 4), 8, 22)) == pytest.approx(0.9676, abs=1e-4)


def test_corollary1_exact_index_coverage():
    """Corollary 1 with the exact Poisson index law. Reading (a) of i_U: coverage 0.973 at N = 20,
    q = 1/2 and 0.920 at N = 41, q = 9/10, so neither '<=' nor '>=' 1 - alpha holds. Reading (b):
    0.988 and 0.981, both above 1 - alpha."""
    a = 0.05
    for N, q, ends, cov_a, cov_b in [
        (20, F(1, 2), (5, 15, 16), 0.973, 0.988),
        (41, F(9, 10), (32, 40, 41), 0.920, 0.981),
    ]:
        H, undef = poisson_index_cdf(N, q)
        assert undef < 1e-6
        iL = max(i for i in range(1, N + 1) if H[i] <= a / 2)
        iUa = min(i for i in range(1, N + 1) if H[i] >= 1 - a / 2)
        iUb = min(i for i in range(1, N + 1) if H[N] - H[i - 1] <= a / 2)
        assert (iL, iUa, iUb) == ends
        # the thresholds are not knife-edge
        assert min(abs(H[iL] - a / 2), abs(H[iL + 1] - a / 2)) > 1e-4
        assert min(abs(H[iUa] - (1 - a / 2)), abs(H[iUa - 1] - (1 - a / 2))) > 1e-4
        assert float(coverage(N, q, iL, iUa)) == pytest.approx(cov_a, abs=1e-3)
        assert float(coverage(N, q, iL, iUb)) == pytest.approx(cov_b, abs=1e-3)


def test_corollary1_printed_iU_can_be_undefined():
    """At N = 1, q = 1/2, alpha = 0.05 the index law has mass 1 - 1/e < 0.975, so no i has
    P(psi >= i) >= 1 - alpha/2 and the printed i_U is a minimum over the empty set."""
    H, _ = poisson_index_cdf(1, F(1, 2))
    assert H[1] < 0.975


def test_corollary1_printed_iU_is_one():
    """`isLeast_printed_iU`: min{i : P(psi >= i) >= 1 - alpha/2} = 1."""
    H, _ = poisson_index_cdf(20, F(1, 2))
    tail = [1.0 - (H[i - 1] if i >= 1 else 0.0) for i in range(21)]
    assert min(i for i in range(1, 21) if tail[i] >= 0.975) == 1


def test_corollary1_lower_shift():
    """`iL_le_Q_and_Q_le_iL_succ`: i_L <= Q <= i_L + 1 for the exact Poisson index law."""
    for N, q in [(20, F(1, 2)), (50, F(1, 10)), (41, F(9, 10))]:
        H, _ = poisson_index_cdf(N, q)
        c = 0.025
        iL = max(i for i in range(1, N + 1) if H[i] <= c)
        Q = min(i for i in range(1, N + 1) if H[i] >= c)
        assert iL <= Q <= iL + 1


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
