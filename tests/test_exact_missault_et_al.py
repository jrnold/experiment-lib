# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/MissaultEtAl/`.

Missault, Masoero, Delbé, Richardson & Imbens, "Robust and efficient multiple-unit switchback
experimentation" (arXiv:2506.12654v1). Every check enumerates the design and computes in exact
rational arithmetic (`fractions.Fraction`).

A design is a list of `(probability, W)` pairs with `W` an `N x S` tuple of 0/1 rows. Steps are
0-indexed here (the paper's step `s` is index `s - 1`). An outcome model is a function
`Y(n, s, row)` of the unit, the step and the unit's own row (Assumption 1).
"""

import itertools
import math
import random
from fractions import Fraction as F

# ---------------------------------------------------------------------------------------------
# designs


def E(des, f):
    return sum(p * f(W) for p, W in des)


def pr(des, event):
    return E(des, lambda W: 1 if event(W) else 0)


def uniform(mats):
    mats = list(mats)
    return [(F(1, len(mats)), W) for W in mats]


def all_mats(N, S):
    for bits in itertools.product((0, 1), repeat=N * S):
        yield tuple(tuple(bits[n * S : (n + 1) * S]) for n in range(N))


def iid(N, S, q):
    out = []
    for W in all_mats(N, S):
        w = F(1)
        for row in W:
            for b in row:
                w *= q if b else 1 - q
        out.append((w, W))
    return out


def rows_with(S, r):
    return [
        tuple(1 if t in c else 0 for t in range(S))
        for c in itertools.combinations(range(S), r)
    ]


def perm_stack(N, x):
    """Lemma 2: stack N independent uniform permutations of x (enumerated over all S!^N)."""
    S = len(x)
    perms = list(itertools.permutations(range(S)))
    w = F(1, len(perms) ** N)
    acc = {}
    for choice in itertools.product(perms, repeat=N):
        W = tuple(tuple(x[sig[t]] for t in range(S)) for sig in choice)
        acc[W] = acc.get(W, 0) + w
    return [(p, W) for W, p in acc.items()]


def collapse(des):
    acc = {}
    for p, W in des:
        acc[W] = acc.get(W, 0) + p
    return acc


def stack(Wt):
    return tuple(Wt) + tuple(tuple(1 - b for b in row) for row in Wt)


def complement_design(des_half):
    return [(p, stack(Wt)) for p, Wt in des_half]


def balanced(W, p):
    N, S = len(W), len(W[0])
    return all(sum(row) == p * S for row in W) and all(
        sum(W[n][s] for n in range(N)) == p * N for s in range(S)
    )


def random_design(N, S, k, rng):
    mats = list(all_mats(N, S))
    support = rng.sample(mats, k)
    ws = [F(rng.randint(1, 6)) for _ in support]
    tot = sum(ws)
    return [(w / tot, W) for w, W in zip(ws, support, strict=True)]


# ---------------------------------------------------------------------------------------------
# estimands and estimators


def marg(des, n, s):
    return pr(des, lambda W: W[n][s] == 1)


def tau(N, S, Y):
    one, zero = (1,) * S, (0,) * S
    return F(1, N * S) * sum(
        Y(n, s, one) - Y(n, s, zero) for n in range(N) for s in range(S)
    )


def div(a, b):
    """Lean's convention: x / 0 = 0."""
    return F(0) if b == 0 else F(a) / b


def ite_hat(des, Y, W, n):
    S = len(W[0])
    tot = F(0)
    for s in range(S):
        y = Y(n, s, W[n])
        p1 = marg(des, n, s)
        tot += y * (div(W[n][s], p1) - div(1 - W[n][s], 1 - p1))
    return tot / S


def tau_hat(des, Y, W):
    N = len(W)
    return sum(ite_hat(des, Y, W, n) for n in range(N)) / N


def win(W, n, s, lag, b):
    return all(W[n][t] == b for t in range(s - lag, s + 1))


def tau_lag(N, S, lag, Y):
    one, zero = (1,) * S, (0,) * S
    return F(1, N * (S - lag)) * sum(
        Y(n, s, one) - Y(n, s, zero) for n in range(N) for s in range(lag, S)
    )


def tau_lag_hat(des, Y, W, lag):
    N, S = len(W), len(W[0])
    tot = F(0)
    for n in range(N):
        for s in range(lag, S):
            p1 = pr(des, lambda V, n=n, s=s: win(V, n, s, lag, 1))
            p0 = pr(des, lambda V, n=n, s=s: win(V, n, s, lag, 0))
            ind1 = 1 if win(W, n, s, lag, 1) else 0
            ind0 = 1 if win(W, n, s, lag, 0) else 0
            tot += Y(n, s, W[n]) * (div(ind1, p1) - div(ind0, p0))
    return tot / (N * (S - lag))


def no_carry_model(N, S, rng):
    a = [[F(rng.randint(-3, 3)) for _ in range(S)] for _ in range(N)]
    b = [[F(rng.randint(-3, 3)) for _ in range(S)] for _ in range(N)]
    return lambda n, s, row: a[n][s] if row[s] else b[n][s]


def carry_model(m, rng):
    """Assumption 2 + Assumption 4: Y(n, s, row) depends on row[max(0, s - m) .. s]."""
    tab = {}

    def Y(n, s, row):
        key = (n, s, tuple(row[max(0, s - m) : s + 1]))
        if key not in tab:
            tab[key] = F(rng.randint(-3, 3))
        return tab[key]

    return Y


# ---------------------------------------------------------------------------------------------
# Theorem 1


def test_thm1_unbiased_any_design():
    rng = random.Random(1)
    done = 0
    while done < 40:
        N, S = rng.choice([(1, 2), (2, 2), (2, 3), (3, 2)])
        des = random_design(N, S, rng.randint(3, min(10, 2 ** (N * S))), rng)
        if not all(0 < marg(des, n, s) < 1 for n in range(N) for s in range(S)):
            continue
        Y = no_carry_model(N, S, rng)
        assert E(des, lambda W: tau_hat(des, Y, W)) == tau(N, S, Y)
        done += 1


# ---------------------------------------------------------------------------------------------
# Theorem 2


def test_thm2_corrected_unbiased():
    """lag >= m and both window probabilities positive: unbiased for any design."""
    rng = random.Random(2)
    done = 0
    while done < 40:
        N, S = rng.choice([(1, 3), (2, 3), (1, 4), (2, 4)])
        m = rng.randint(1, S - 1)
        lag = rng.randint(m, S - 1)
        des = random_design(N, S, rng.randint(6, 2 ** (N * S)), rng)
        ok = all(
            pr(des, lambda V, n=n, s=s: win(V, n, s, lag, b)) > 0
            for n in range(N)
            for s in range(lag, S)
            for b in (0, 1)
        )
        if not ok:
            continue
        Y = carry_model(m, rng)
        assert E(des, lambda W: tau_lag_hat(des, Y, W, lag)) == tau_lag(N, S, lag, Y)
        done += 1


def test_block_coin_windows_positive():
    """Independent coins per block (the paper's sampler): every window probability > 0."""
    for S, starts in [(4, (0, 2)), (5, (0, 1, 3)), (4, (0, 1, 2, 3))]:
        des = block_coin_design(S, starts, [F(1, 3)] * len(starts))
        for lag in range(S):
            for s in range(lag, S):
                for b in (0, 1):
                    assert (
                        pr(des, lambda W, s=s, b=b, lag=lag: win(W, 0, s, lag, b)) > 0
                    )


def test_thm2_lag_below_m_counterexample():
    """N = 1, S = 2, iid fair coins, m = 1, lag = 0, Y_s = W_{s-1} for s = 1 (else 0)."""
    des = iid(1, 2, F(1, 2))

    def Y(_n, s, row):
        return F(row[0]) if s == 1 else F(0)

    assert E(des, lambda W: tau_lag_hat(des, Y, W, 0)) == 0
    assert tau_lag(1, 2, 0, Y) == F(1, 2)
    # the lag-0 estimator is the HT estimator: Theorem 1 does not apply (carryover)
    assert E(des, lambda W: tau_hat(des, Y, W)) == 0


def test_alternating_design():
    """W_{n,s} = Z_n xor (s mod 2): marginals 1/2, regular (K = all steps), no run of two 1s."""
    des = uniform([((0, 1),), ((1, 0),)])
    assert all(marg(des, 0, s) == F(1, 2) for s in range(2))
    assert pr(des, lambda W: win(W, 0, 1, 1, 1)) == 0
    assert pr(des, lambda W: win(W, 0, 1, 1, 0)) == 0

    def Y(_n, s, row):
        return F(row[s])

    assert tau_lag(1, 2, 1, Y) == 1
    # under the 0-convention the estimator is identically 0
    assert all(tau_lag_hat(des, Y, W, 1) == 0 for _, W in des)
    # longer horizon: the same failure for every lag >= 1
    S = 6
    des6 = uniform(
        [tuple(tuple((z + s) % 2 for s in range(S)) for _ in range(1)) for z in (0, 1)]
    )
    assert all(marg(des6, 0, s) == F(1, 2) for s in range(S))
    for lag in range(1, S):
        for b in (0, 1):
            assert all(
                pr(des6, lambda W, s=s, b=b: win(W, 0, s, lag, b)) == 0
                for s in range(lag, S)
            )


# ---------------------------------------------------------------------------------------------
# variance estimator


def var(des, f):
    mu = E(des, f)
    return E(des, lambda W: (f(W) - mu) ** 2)


def cov(des, f, g):
    mf, mg = E(des, f), E(des, g)
    return E(des, lambda W: (f(W) - mf) * (g(W) - mg))


def sigma2(xs):
    N = len(xs)
    m = sum(xs) / N
    return sum((x - m) ** 2 for x in xs) / (N * (N - 1))


def test_variance_identity_any_design():
    rng = random.Random(3)
    for _ in range(30):
        N = rng.randint(2, 4)
        support = [
            tuple(F(rng.randint(-4, 4)) for _ in range(N))
            for _ in range(rng.randint(2, 6))
        ]
        ws = [F(rng.randint(1, 5)) for _ in support]
        des = [(w / sum(ws), x) for w, x in zip(ws, support, strict=True)]
        X = [lambda x, i=i: x[i] for i in range(N)]
        mean = lambda x: sum(x) / N
        mu = [E(des, X[i]) for i in range(N)]
        mubar = sum(mu) / N
        off = sum(cov(des, X[i], X[j]) for i in range(N) for j in range(N) if i != j)
        lhs = E(des, sigma2) - var(des, mean)
        rhs = (sum((m - mubar) ** 2 for m in mu) - off) / (N * (N - 1))
        assert lhs == rhs


def test_conservative_under_independent_rows():
    rng = random.Random(4)
    for _ in range(10):
        N, S = 2, 2
        q = [[F(rng.randint(1, 3), 4) for _ in range(S)] for _ in range(N)]
        des = []
        for W in all_mats(N, S):
            w = F(1)
            for n in range(N):
                for s in range(S):
                    w *= q[n][s] if W[n][s] else 1 - q[n][s]
            des.append((w, W))
        Y = no_carry_model(N, S, rng)
        sig = E(des, lambda W: sigma2([ite_hat(des, Y, W, n) for n in range(N)]))
        assert sig >= var(des, lambda W: tau_hat(des, Y, W))


def test_complement_pair_anticonservative():
    """Lemma 3 design, N = 2, S = 2: Y_{n,s}(w) = 1 if w = 1 and s = n, else 0.

    S = 2, r = 1 is outside Lemma 2's range 1 < pS < S - 1; see the S = 4 instance below.
    """
    des = complement_design(uniform([((1, 0),), ((0, 1),)]))

    def Y(n, s, row):
        return F(1) if row[s] and s == n else F(0)

    assert all(marg(des, n, s) == F(1, 2) for n in range(2) for s in range(2))
    sig = [sigma2([ite_hat(des, Y, W, n) for n in range(2)]) for _, W in des]
    assert sig == [0, 0]
    assert var(des, lambda W: tau_hat(des, Y, W)) == F(1, 4)


def test_complement_s4_anticonservative():
    """Lemma 2 + 3 design in Lemma 2's range: N = 2, S = 4, r = 2 (1 < pS = 2 < S - 1 = 3).

    Y_{n,s}(w) = c_{n,s} w_s with c_0 = (0, 0, 0, 1), c_1 = (0, 0, 1, 0).
    """
    des = complement_design(perm_stack(1, (1, 1, 0, 0)))
    c = [(0, 0, 0, 1), (0, 0, 1, 0)]

    def Y(n, s, row):
        return F(c[n][s] * row[s])

    assert len(des) == 6 and all(balanced(W, F(1, 2)) for _, W in des)
    assert all(marg(des, n, s) == F(1, 2) for n in range(2) for s in range(4))
    sig = E(des, lambda W: sigma2([ite_hat(des, Y, W, n) for n in range(2)]))
    v = var(des, lambda W: tau_hat(des, Y, W))
    assert v == F(1, 24) and sig == F(1, 48)


# ---------------------------------------------------------------------------------------------
# balanced designs, Definition 6 and the paper's example


def test_uniform_balanced_marginals():
    """The uniform balanced design is regular with K = [S], Q = p.

    With K = [S] every block is one step, so row constancy is vacuous and regularity is the
    marginal condition alone.
    """
    for N, S, p in [
        (2, 2, F(1, 2)),
        (4, 2, F(1, 2)),
        (3, 3, F(1, 3)),
        (3, 3, F(2, 3)),
        (4, 4, F(1, 4)),
    ]:
        des = uniform(W for W in all_mats(N, S) if balanced(W, p))
        assert all(marg(des, n, s) == p for n in range(N) for s in range(S))


def test_iid_conditioned_on_balanced_is_uniform():
    for N, S, p in [(4, 2, F(1, 2)), (3, 3, F(1, 3))]:
        des = iid(N, S, p)
        cond = [(w, W) for w, W in des if balanced(W, p)]
        assert len({w for w, _ in cond}) == 1


def block_coin_design(S, starts, q):
    """One unit, independent Bernoulli(q[k]) coins per block; row constant within blocks."""
    ends = list(starts[1:]) + [S]
    out = []
    for coins in itertools.product((0, 1), repeat=len(starts)):
        row = []
        w = F(1)
        for c, a, b, qk in zip(coins, starts, ends, q, strict=True):
            row += [c] * (b - a)
            w *= qk if c else 1 - qk
        out.append((w, (tuple(row),)))
    return out


def test_paper_example_rbsd_empty():
    """S = 10, breakpoints {1, 2, 3}: a block-constant row has 0, 1, 2, 8, 9 or 10 ones."""
    S = 10
    sums = set()
    for a, b, c in itertools.product((0, 1), repeat=3):
        row = (a, b) + (c,) * 8
        sums.add(sum(row))
    assert sums == {0, 1, 2, 8, 9, 10}
    assert S // 2 not in sums
    # an actual regular design with these breakpoints: P(balanced) = 0
    des = block_coin_design(S, (0, 1, 2), (F(1, 2), F(1, 2), F(1, 2)))
    assert all(marg(des, 0, s) == F(1, 2) for s in range(S))
    assert pr(des, lambda W: balanced(W, F(1, 2))) == 0


# ---------------------------------------------------------------------------------------------
# Lemma 2


def test_lemma2_marginals_and_count():
    for S in range(2, 6):
        for r in range(S + 1):
            x = tuple([1] * r + [0] * (S - r))
            des = perm_stack(1, x)
            assert all(marg(des, 0, s) == F(r, S) for s in range(S))
            perms = list(itertools.permutations(range(S)))
            count = sum(1 for sig in perms if x[sig[0]] == 1)
            assert count == r * math.factorial(S - 1)
            if S > 3 and 0 < r < S:
                assert count != r * (S - 1)
    # 0 < r < S suffices: r = 1 and r = S - 1 (excluded by the paper) give marginals in (0, 1)
    assert 0 < marg(perm_stack(1, (1, 0, 0)), 0, 0) < 1


def test_lemma2_regular_needs_0_lt_r_lt_S():
    """r = 0 or r = S makes every marginal 0 or 1, so no (K, Q) makes the design regular."""
    for S in range(1, 5):
        for r in (0, S):
            des = perm_stack(2, tuple([1] * r + [0] * (S - r)))
            assert all(marg(des, n, s) in (0, 1) for n in range(2) for s in range(S))


def test_lemma2_law_is_uniform_on_rows():
    for S, r in [(3, 1), (4, 2), (5, 2)]:
        x = tuple([1] * r + [0] * (S - r))
        law = collapse(perm_stack(1, x))
        rows = rows_with(S, r)
        assert set(law) == {(row,) for row in rows}
        assert set(law.values()) == {F(1, math.comb(S, r))}


# ---------------------------------------------------------------------------------------------
# Lemma 3


def test_lemma3_arbitrary_counterexample():
    W = stack([(1, 1)])
    assert W == ((1, 1), (0, 0))
    assert not any(balanced(W, F(k, 2)) for k in range(3))


def test_lemma3_p_not_half():
    x = (1, 0, 0)
    for _, Wt in perm_stack(1, x):
        W = stack(Wt)
        assert sum(W[1]) == 2 and not balanced(W, F(1, 3))


def test_lemma3_corrected_balanced():
    for M, S in [(1, 2), (2, 2), (1, 4), (2, 4)]:
        for Wt in itertools.product(rows_with(S, S // 2), repeat=M):
            assert balanced(stack(Wt), F(1, 2))


def test_lemma3_regular_marginals():
    """Stacked Lemma 2 design with 2r = S: marginals 1/2 (regular with K = [S]); draws balanced.

    With K = [S] row constancy is vacuous, so the marginals are the whole regularity condition.
    """
    for S, M in [(2, 1), (4, 1), (4, 2), (6, 1)]:
        x = tuple([1] * (S // 2) + [0] * (S // 2))
        des = complement_design(perm_stack(M, x))
        assert all(marg(des, n, s) == F(1, 2) for n in range(2 * M) for s in range(S))
        assert all(balanced(W, F(1, 2)) for _, W in des)


def test_lemma3_sampler_not_uniform_on_balanced():
    N, S = 4, 2
    bal = [W for W in all_mats(N, S) if balanced(W, F(1, 2))]
    assert len(bal) == 6
    reach = {stack(Wt) for Wt in itertools.product(rows_with(S, 1), repeat=2)}
    assert len(reach) == 4 and reach < set(bal)
    assert ((1, 0), (1, 0), (0, 1), (0, 1)) in reach
    assert ((1, 0), (0, 1), (0, 1), (1, 0)) in reach
    # rows n and n + 2 equal: balanced but never produced by the complement sampler
    assert ((1, 0), (0, 1), (1, 0), (0, 1)) not in reach
    assert ((1, 0), (0, 1), (1, 0), (0, 1)) in bal
    # in Lemma 2's range (S = 4, r = 2): rows 1100, 0011, 1100, 0011 are balanced, not a stack
    N, S = 4, 4
    reach4 = {stack(Wt) for Wt in itertools.product(rows_with(S, 2), repeat=2)}
    w4 = ((1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 0, 0), (0, 0, 1, 1))
    assert balanced(w4, F(1, 2)) and w4 not in reach4
    bal4 = [W for W in all_mats(N, S) if balanced(W, F(1, 2))]
    assert len(reach4) == 36 and len(bal4) == 90


# ---------------------------------------------------------------------------------------------
# Lemma 4


def test_lemma4_window_probabilities():
    for S, r in [(4, 2), (5, 2), (6, 3), (6, 2)]:
        x = tuple([1] * r + [0] * (S - r))
        des = complement_design(perm_stack(1, x))
        for j in range(S):
            for s in range(j, S):
                p1 = pr(des, lambda W, s=s, j=j: win(W, 0, s, j, 1))
                p0 = pr(des, lambda W, s=s, j=j: win(W, 1, s, j, 0))
                assert p1 == F(math.comb(r, j + 1), math.comb(S, j + 1))
                assert p0 == p1  # unit n + N/2 is the complement of unit n
                p1c = pr(des, lambda W, s=s, j=j: win(W, 1, s, j, 1))
                assert p1c == F(math.comb(S - r, j + 1), math.comb(S, j + 1))
        if 2 * r == S:
            assert pr(des, lambda W: win(W, 0, 1, 1, 1)) == F(S - 2, 4 * (S - 1))
    # j + 1 > r: the formula and the window probability are 0, so Theorem 2 cannot use lag j
    des = complement_design(perm_stack(1, (1, 1, 0, 0)))
    assert pr(des, lambda W: win(W, 0, 3, 2, 1)) == 0
    # boundary: a window that would start before step 1 is shorter
    S, r = 4, 2
    des = perm_stack(1, (1, 1, 0, 0))
    assert (
        pr(des, lambda W: W[0][0] == 1)
        == F(1, 2)
        != F(math.comb(r, 2), math.comb(S, 2))
    )


# ---------------------------------------------------------------------------------------------
# Lemma 1, proof step


def test_lemma1_decomposition_fails_shared_switchback():
    """W_{n,s} = Z_s for both units, Z_1, Z_2 iid fair; S = 2, Y = W (A4 with m = 1), lag 1.

    Regular (K = [S], Q = 1/2), but Var(tau_hat_1) = 3 != 3/2 = (1/N^2) sum_n Var(ITE_n^(1)).
    """
    des = uniform([((a, b), (a, b)) for a in (0, 1) for b in (0, 1)])

    def Y(_n, s, row):
        return F(row[s])

    assert all(marg(des, n, s) == F(1, 2) for n in range(2) for s in range(2))
    assert all(tau_lag_hat(des, Y, W, 1) == 4 * (W[0] == (1, 1)) for _, W in des)

    def ite1(W, n):
        one = ((W[n]),)
        return tau_lag_hat(des1(n), Y, one, 1)

    def des1(n):
        return [(p, (W[n],)) for p, W in des]

    v = var(des, lambda W: tau_lag_hat(des, Y, W, 1))
    per_unit = sum(var(des, lambda W, n=n: ite1(W, n)) for n in range(2)) / 4
    assert v == 3 and per_unit == F(3, 2)


# ---------------------------------------------------------------------------------------------
# Theorems 1 and 2: "a consistent estimator of the standard error" is false


def unit_lag_hats(des, Y, lag):
    """{W: [ITE_n^(lag)(W) for n]} for every supported W (lag 0 is Theorem 1's ITE_n)."""
    N, S = len(des[0][1]), len(des[0][1][0])
    probs = {
        (n, s, b): pr(des, lambda V, n=n, s=s, b=b: win(V, n, s, lag, b))
        for n in range(N)
        for s in range(lag, S)
        for b in (0, 1)
    }
    assert all(q > 0 for q in probs.values())
    out = {}
    for _, W in des:
        out[W] = [
            sum(
                Y(n, s, W[n])
                * (
                    F(int(win(W, n, s, lag, 1))) / probs[n, s, 1]
                    - F(int(win(W, n, s, lag, 0))) / probs[n, s, 0]
                )
                for s in range(lag, S)
            )
            / (S - lag)
            for n in range(N)
        ]
    return out


def sig2_and_var(des, Y, lag):
    """(E[sigma-hat^2], Var(tau-hat)) at a given lag."""
    hats = unit_lag_hats(des, Y, lag)
    N = len(des[0][1])
    return (
        E(des, lambda W: sigma2(hats[W])),
        var(des, lambda W: sum(hats[W]) / N),
    )


def switchback(N, S, r):
    """The paper's switchback design: r of the S steps, the same for every unit."""
    return uniform([(row,) * N for row in rows_with(S, r)])


def test_standard_error_zero_under_switchback():
    """Lean: standard_error_counterexample and standard_error_counterexample_lag."""
    for N in (2, 3, 7):
        des = switchback(N, 2, 1)
        hats = unit_lag_hats(des, lambda _n, s, w: F(w[s] * (s == 0)), 0)
        assert all(sigma2(hats[W]) == 0 for _, W in des)
        assert sig2_and_var(des, lambda _n, s, w: F(w[s] * (s == 0)), 0) == (0, F(1, 4))
        des = switchback(N, 4, 2)
        assert all(
            pr(des, lambda W, s=s, b=b: win(W, 0, s, 1, b)) == F(1, 6)
            for s in (1, 2, 3)
            for b in (0, 1)
        )
        assert sig2_and_var(des, lambda _n, s, w: F(w[s] * (s == 1)), 1) == (0, F(5, 9))


def test_independent_coins_unequal_effects_not_consistent():
    """Y_{n,s}(w) = e_n w_s, e alternating 1 and 3, iid fair coins, S steps, N units.

    Var = 5/(S N) and E[sigma-hat^2] = Var + 1/(N - 1), so the ratio tends to 1 + S/5:
    6/5 for S = 1 and 7/5 for S = 2.
    """
    for S, Ns in ((1, (2, 4, 6)), (2, (2, 4))):
        for N in Ns:
            Y = lambda n, s, w: F((1 if n % 2 == 0 else 3) * w[s])
            sig, v = sig2_and_var(iid(N, S, F(1, 2)), Y, 0)
            assert v == F(5, S * N) and sig == v + F(1, N - 1)
            assert sig / v == 1 + F(S * N, 5 * (N - 1))


def test_complement_copies_anticonservative_for_every_size():
    """M independent copies of the N = 2, S = 4 complement pair: the ratio tends to 3/4."""
    rows = rows_with(4, 2)
    comp = lambda r: tuple(1 - b for b in r)
    for M in (1, 2, 3):
        des = uniform(
            tuple(x for r in ch for x in (r, comp(r)))
            for ch in itertools.product(rows, repeat=M)
        )
        assert all(balanced(W, F(1, 2)) for _, W in des)
        Y = lambda n, s, w: F(w[s] * (s == (3 if n % 2 == 0 else 2)))
        sig, v = sig2_and_var(des, Y, 0)
        assert v == F(1, 24 * M)
        assert sig == F(1, 32 * M) - F(1, 96 * M * (2 * M - 1))
        assert sig < v


def independent_rows(row_laws):
    out = []
    for ch in itertools.product(*row_laws):
        out.append((math.prod((p for p, _ in ch), start=F(1)), tuple(r for _, r in ch)))
    return out


def test_independent_rows_lagged_decomposition_and_conservative():
    """Independent rows: Var = (1/N^2) sum Var(unit), and Var <= E[sigma-hat^2], lags 0 to 2."""
    rng = random.Random(5)
    rows = list(itertools.product((0, 1), repeat=3))
    for _ in range(6):
        laws = []
        for _n in range(2):
            ws = [F(rng.randint(1, 5)) for _ in rows]
            laws.append([(w / sum(ws), r) for w, r in zip(ws, rows, strict=True)])
        des = independent_rows(laws)
        Y = carry_model(1, rng)
        for lag in (0, 1, 2):
            hats = unit_lag_hats(des, Y, lag)
            sig, v = sig2_and_var(des, Y, lag)
            assert v == sum(var(des, lambda W, n=n, hats=hats: hats[W][n]) for n in range(2)) / 4
            assert v <= sig


def test_coin_sampler_regular():
    """Two units, S = 4, breakpoints {1, 3}, q = (1/3, 3/4): marginals, constancy, windows."""
    row = [(p, W[0]) for p, W in block_coin_design(4, (0, 2), (F(1, 3), F(3, 4)))]
    des = independent_rows([row, row])
    for n in range(2):
        assert [marg(des, n, s) for s in range(4)] == [F(1, 3)] * 2 + [F(3, 4)] * 2
        assert all(W[n][0] == W[n][1] and W[n][2] == W[n][3] for _, W in des)
    assert collapse(des)[((1,) * 4,) * 2] == F(1, 16)
    rng = random.Random(6)
    Y = carry_model(1, rng)
    hats = unit_lag_hats(des, Y, 2)
    assert E(des, lambda W: sum(hats[W]) / 2) == tau_lag(2, 4, 2, Y)


# ---------------------------------------------------------------------------------------------
# Lemma 1: the printed program with K fixed


def lemma1_objective(S, m, bps):
    """bps = (1 = s_0, ..., s_K), 1-indexed as in the paper."""
    s = [*bps, S + 1]
    K = len(bps) - 1
    return (
        4 * sum((s[k + 1] - s[k]) ** 2 for k in range(K + 1))
        + 8 * m * (s[K] - s[1])
        + 4 * m * m * K
        - 4 * m * m
        + 4 * sum(max(m - s[k + 1] + s[k], 0) ** 2 for k in range(1, K))
    )


def fair_terms(S, m, bps):
    """For each coin outcome, the inverse-probability weights at steps m + 1, ..., S."""
    starts = [b - 1 for b in bps]
    block = [max(k for k, b in enumerate(starts) if b <= t) for t in range(S)]
    out = []
    for coins in itertools.product((0, 1), repeat=len(bps)):
        ws = []
        for t in range(m, S):
            seen = {block[u] for u in range(t - m, t + 1)}
            vals = {coins[k] for k in seen}
            ws.append((1 if vals == {1} else -1) * 2 ** len(seen) if len(vals) == 1 else 0)
        out.append((coins, ws))
    return out


def risk_const(S, m, bps):
    """(S - m)^2 Var(tau-hat_m) for one unit with fair coins and Y = 1."""
    tot = [sum(ws) for _, ws in fair_terms(S, m, bps)]
    return F(sum(t * t for t in tot), len(tot)) - F(sum(tot), len(tot)) ** 2


def worst_risk(S, m, bps):
    """The same, maximized over outcomes in [-1, 1]: the risk is convex, so vertices suffice.

    Only the all-treated and all-control values at each kept step enter.
    """
    terms = fair_terms(S, m, bps)
    n = S - m
    best = F(0)
    for y in itertools.product((-1, 1), repeat=2 * n):
        tot = [
            sum(w * (y[i] if w > 0 else y[n + i]) for i, w in enumerate(ws)) for _, ws in terms
        ]
        best = max(best, F(sum(t * t for t in tot), len(tot)) - F(sum(tot), len(tot)) ** 2)
    return best


def designs(S, K):
    return [(1, *r) for r in itertools.combinations(range(2, S + 1), K)]


def argmins(cands, f):
    lo = min(map(f, cands))
    return lo, [c for c in cands if f(c) == lo]


def test_lemma1_program_picks_wrong_breakpoints():
    """Lean: breakpoint_program_counterexample (S = 6, m = 2, K = 1)."""
    obj = lambda S, m: lambda b: lemma1_objective(S, m, b)
    assert argmins(designs(6, 1), obj(6, 2)) == (72, [(1, 4)])
    worst = {b: worst_risk(6, 2, b) for b in designs(6, 1)}
    assert worst[1, 4] == 72 and worst[1, 2] == 68 == min(worst.values())
    # the worst case is at Y = 1, as Bojinov et al.'s Lemma 1 says
    assert all(worst[b] == risk_const(6, 2, b) for b in worst)
    # with K >= 1 free the program still picks {1, 4}
    free = [b for K in range(1, 6) for b in designs(6, K)]
    assert argmins(free, obj(6, 2))[1] == [(1, 4)]
    assert min(risk_const(6, 2, b) for b in free) == 68


def test_lemma1_fixed_k_fails_at_longer_horizon():
    """S = 8 = 4m, K = 2: fixing K breaks the program where the free-K optimum is right."""
    lo, picks = argmins(designs(8, 2), lambda b: lemma1_objective(8, 2, b))
    assert (1, 4, 6) in picks and lo == 136
    assert all(risk_const(8, 2, b) == 136 for b in picks)
    assert risk_const(8, 2, (1, 2, 5)) == 132
    assert min(risk_const(8, 2, b) for b in designs(8, 2)) == 132
    assert worst_risk(8, 2, (1, 2, 5)) == 132
    # K >= 1 free: Bojinov et al.'s closed form {1, 2m + 1} is minimax, at 16 m (S - 2m)
    free = [b for K in range(1, 8) for b in designs(8, K)]
    assert argmins(free, lambda b: lemma1_objective(8, 2, b)) == (128, [(1, 5)])
    assert min(risk_const(8, 2, b) for b in free) == risk_const(8, 2, (1, 5)) == 128


# ---------------------------------------------------------------------------------------------
# section 6


def test_application_has_no_rbsd():
    """N = 40,581 and S = 14: pN and pS both integers forces p to be an integer."""
    assert math.gcd(40581, 14) == 1
