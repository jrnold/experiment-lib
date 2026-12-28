"""Checks for the formalization of Sussman & Airoldi, "Elements of estimation theory for causal
effects in the presence of network interference", arXiv:1702.03578. The Lean is in
``ExperimentLib/Papers/SussmanAiroldi/`` and ``ExperimentLib/Core/Model/`` (``LinearUnbiased.lean``,
``NeighborhoodInterference.lean``).

Everything is exact (``fractions.Fraction``) except ``test_example_6_3_table``, which compares a
floating-point solve with a printed table. A model class is given by a basis of outcome
functions; a linear estimator is unbiased iff it reproduces the target on every basis function, and
the minimum integrated variance LUE (MIV LUE) solves the Lagrange system of §6 exactly. See
``docs/notes/sussman-airoldi-proof-check.md``.
"""

import itertools
import random
from fractions import Fraction as F

import pytest

# ---------------------------------------------------------------------------------------------
# networks (in-neighbour lists: j in N[i] means j's treatment can affect i)

TRI_TAIL = [[1, 2], [0, 2], [0, 1, 3], [2]]  # §5.2 triangle plus tail, 0-indexed
TRIANGLE = [[1, 2], [0, 2], [0, 1]]
PATH3 = [[1], [0, 2], [1]]
STAR_DIR = [[], [0], [0]]  # directed: 0 -> 1, 0 -> 2
CYCLE5 = [[4, 1], [0, 2], [1, 3], [2, 4], [3, 0]]
CYCLE4 = [[3, 1], [0, 2], [1, 3], [2, 0]]
EMPTY3 = [[], [], []]


def complete(n):
    return [[j for j in range(n) if j != i] for i in range(n)]


def allocs(n):
    return list(itertools.product([0, 1], repeat=n))


def tdeg(N, z, i):
    return sum(z[j] for j in N[i])


def unit_alloc(n, i):
    return tuple(1 if j == i else 0 for j in range(n))


def share(N, i, k):
    return bool(set(N[i]) & set(N[k]))


def h_components(N):
    n = len(N)
    lab = list(range(n))
    changed = True
    while changed:
        changed = False
        for i in range(n):
            for k in range(n):
                if share(N, i, k) and lab[i] != lab[k]:
                    m = min(lab[i], lab[k])
                    lab[i] = lab[k] = m
                    changed = True
    return lab


# ---------------------------------------------------------------------------------------------
# exact linear algebra


def solve(A, b):
    """One solution of A x = b (free variables 0), or None if inconsistent."""
    m, n = len(A), len(A[0]) if A else 0
    M = [[*row, bb] for row, bb in zip(A, b, strict=True)]
    piv, r = [], 0
    for c in range(n):
        pr = next((i for i in range(r, m) if M[i][c] != 0), None)
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * q for a, q in zip(M[i], M[r], strict=True)]
        piv.append(c)
        r += 1
    if any(M[i][n] != 0 for i in range(r, m)):
        return None
    x = [F(0)] * n
    for i, c in enumerate(piv):
        x[c] = M[i][n]
    return x


# ---------------------------------------------------------------------------------------------
# model classes as bases of outcome functions phi(i, z)


def basis_sutva(n):
    B = []
    for k in range(n):
        B.append(lambda i, z, k=k: F(int(i == k)))
        B.append(lambda i, z, k=k: F(int(i == k) * z[i]))
    return B


def basis_nia(N):
    n = len(N)
    B = []
    for k in range(n):
        B.extend(
            lambda i, z, k=k, pat=pat: F(int(i == k and (z[i], *(z[j] for j in N[i])) == pat))
            for pat in itertools.product([0, 1], repeat=1 + len(N[k]))
        )
    return B


def basis_snia(N):
    n = len(N)
    B = []
    for k in range(n):
        for t in (0, 1):
            B.extend(
                lambda i, z, k=k, t=t, d=d: F(int(i == k and z[i] == t and tdeg(N, z, i) == d))
                for d in range(len(N[k]) + 1)
            )
    return B


def basis_sania(N):
    n = len(N)
    B = basis_sutva(n)
    for k in range(n):
        for d in range(1, len(N[k]) + 1):
            B.append(lambda i, z, k=k, d=d: F(int(i == k and tdeg(N, z, i) == d)))
    return B


def basis_sanasia(N):
    n = len(N)
    B = basis_sutva(n)
    lab = h_components(N)
    for c in set(lab):
        B.append(lambda i, z, c=c: F(tdeg(N, z, i)) if lab[i] == c else F(0))
    return B


def basis_anaia(N):
    n = len(N)
    B = basis_sutva(n)
    for k in range(n):
        for j in N[k]:
            B.append(lambda i, z, k=k, j=j: F(int(i == k) * z[j]))
    return B


def dir_effect(phi, n):
    return sum(phi(i, unit_alloc(n, i)) - phi(i, (0,) * n) for i in range(n)) / F(n)


def gate(phi, n):
    return sum(phi(i, (1,) * n) - phi(i, (0,) * n) for i in range(n)) / F(n)


def lue_system(design, n, basis, target):
    """Rows: one per basis function; unknowns w[k][i] for support point k."""
    A, b = [], []
    for phi in basis:
        A.append([w * phi(i, z) for (w, z) in design for i in range(n)])
        b.append(target(phi, n))
    return A, b


def lue_exists(design, n, basis, target=dir_effect):
    A, b = lue_system(design, n, basis, target)
    return solve(A, b) is not None


def is_lue(design, n, basis, W, target=dir_effect):
    return all(
        sum(w * sum(W[k][i] * phi(i, z) for i in range(n)) for k, (w, z) in enumerate(design))
        == target(phi, n)
        for phi in basis
    )


def miv(design, n, basis, M, target=dir_effect):
    """MIV LUE for second-moment matrices M(z) (positive definite on the support)."""
    A, b = lue_system(design, n, basis, target)
    K, nv, nc = len(design), len(design) * n, len(A)
    S = [[F(0)] * (nv + nc) for _ in range(nv + nc)]
    rhs = [F(0)] * (nv + nc)
    for k, (w, z) in enumerate(design):
        Mz = M(z)
        for i in range(n):
            for j in range(n):
                S[k * n + i][k * n + j] = 2 * w * Mz[i][j]
            for r in range(nc):
                S[k * n + i][nv + r] = -A[r][k * n + i]
    for r in range(nc):
        for c in range(nv):
            S[nv + r][c] = A[r][c]
        rhs[nv + r] = b[r]
    x = solve(S, rhs)
    assert x is not None
    return [[x[k * n + i] for i in range(n)] for k in range(K)]


def ivar(design, n, M, W):
    """Integrated second moment sum_z p(z) w(z)' M(z) w(z) (ivar up to a constant)."""
    return sum(
        w * sum(W[k][i] * M(z)[i][j] * W[k][j] for i in range(n) for j in range(n))
        for k, (w, z) in enumerate(design)
    )


def diag(v):
    return [[v[i] if i == j else F(0) for j in range(len(v))] for i in range(len(v))]


def uniform(zs):
    return [(F(1, len(zs)), z) for z in zs]


def bernoulli(n, p):
    out = []
    for z in allocs(n):
        w = F(1)
        for t in z:
            w *= p if t else 1 - p
        out.append((w, z))
    return out


def pr(design, pred):
    return sum(w for w, z in design if pred(z))


# ---------------------------------------------------------------------------------------------
# §§3-4: structural assumptions and parametrizations


def check_assumptions(N, mu):
    n = len(N)
    Z = allocs(n)
    zero = (0,) * n

    def upd(z, j, v):
        return tuple(v if k == j else z[k] for k in range(n))

    nia = all(
        mu(i, z) == mu(i, z2)
        for i in range(n)
        for z in Z
        for z2 in Z
        if z[i] == z2[i] and all(z[j] == z2[j] for j in N[i])
    )
    add_main = all(
        mu(i, z)
        == mu(i, tuple(z[i] if k == i else 0 for k in range(n))) + mu(i, upd(z, i, 0)) - mu(i, zero)
        for i in range(n)
        for z in Z
    )

    def base(i, z):
        return tuple(z[i] if k == i else 0 for k in range(n))

    add_int = all(
        mu(i, z)
        == mu(i, base(i, z))
        + sum(mu(i, upd(base(i, z), j, z[j])) - mu(i, base(i, z)) for j in N[i])
        for i in range(n)
        for z in Z
    )
    sym_recv = all(
        mu(i, z) == mu(i, z2)
        for i in range(n)
        for z in Z
        for z2 in Z
        if z[i] == z2[i] and tdeg(N, z, i) == tdeg(N, z2, i)
    )
    sym_sent = all(
        mu(i, upd(z, j, 1)) - mu(i, z) == mu(k, upd(z, j, 1)) - mu(k, z)
        for j in range(n)
        for z in Z
        if z[j] == 0
        for i in range(n)
        for k in range(n)
        if j in N[i] and j in N[k]
    )
    return dict(
        nia=nia,
        add_main=add_main,
        add_int=add_int,
        sym_recv=sym_recv,
        sym_sent=sym_sent,
    )


def test_sym_recv_permutation_form_equals_degree_form():
    """Definition 3.5: under NIA, permutation invariance iff dependence on the treated degree."""
    N = TRI_TAIL
    n = len(N)
    rng = random.Random(0)
    table = {(i, t, d): F(rng.randint(-5, 5)) for i in range(n) for t in (0, 1) for d in range(4)}

    def mu_deg(i, z):
        return table[(i, z[i], tdeg(N, z, i))]

    def mu_who(i, z):  # depends on which neighbour is treated
        return F(sum((j + 1) * z[j] for j in N[i]))

    def perm_inv(mu):
        for i in range(n):
            for perm in itertools.permutations(range(n)):
                if perm[i] != i or sorted(perm[j] for j in N[i]) != sorted(N[i]):
                    continue
                for z in allocs(n):
                    zp = tuple(z[perm[k]] for k in range(n))
                    if mu(i, zp) != mu(i, z):
                        return False
        return True

    assert perm_inv(mu_deg) and check_assumptions(N, mu_deg)["sym_recv"]
    assert not perm_inv(mu_who) and not check_assumptions(N, mu_who)["sym_recv"]


def test_parametrizations():
    """eq. (4.2) SANIA, Appendix A ANAIA (= the linear model `linB`), Proposition 4.1 SANASIA."""
    rng = random.Random(1)
    for N in (TRI_TAIL, PATH3, STAR_DIR, TRIANGLE):
        n = len(N)
        al = [F(rng.randint(-4, 4)) for _ in range(n)]
        be = [F(rng.randint(-4, 4)) for _ in range(n)]
        Gam = [[F(0)] + [F(rng.randint(-4, 4)) for _ in range(n)] for _ in range(n)]

        def sania(i, z):
            return al[i] + be[i] * z[i] + Gam[i][tdeg(N, z, i)]

        a = check_assumptions(N, sania)
        assert a["nia"] and a["add_main"] and a["sym_recv"]
        # ANAIA = linB with B supported on the diagonal and the network
        B = [
            [be[i] if i == j else (F(rng.randint(-3, 3)) if j in N[i] else 0) for j in range(n)]
            for i in range(n)
        ]

        def linb(i, z, B=B):
            return al[i] + sum(B[i][j] * z[j] for j in range(n))

        a = check_assumptions(N, linb)
        assert a["nia"] and a["add_main"] and a["add_int"]
        # SANASIA: gamma constant on h-components
        lab = h_components(N)
        gc = {c: F(rng.randint(-3, 3)) for c in set(lab)}

        def sanasia(i, z):
            return al[i] + be[i] * z[i] + gc[lab[i]] * tdeg(N, z, i)

        assert all(check_assumptions(N, sanasia).values())
    # breaking h-invariance breaks symmetrically sent interference (triangle: h connected)
    N = TRIANGLE

    def bad(i, z):
        return F(i + 1) * tdeg(N, z, i)

    a = check_assumptions(N, bad)
    assert a["add_int"] and a["sym_recv"] and not a["sym_sent"]
    # a spillover outside the network breaks NIA
    assert not check_assumptions(PATH3, lambda i, z: F(z[2]) if i == 0 else F(0))["nia"]


def test_section_4_2_nia_form():
    """Lean `dirEffect_niaOut`: with Gamma_i(0) = Delta_i(0) = 0, the target is the mean of beta."""
    rng = random.Random(14)
    for N in (TRI_TAIL, STAR_DIR):
        n = len(N)
        al, be = ([F(rng.randint(-5, 5)) for _ in range(n)] for _ in range(2))
        gam, dlt = (
            {
                (i, pat): F(rng.randint(-5, 5)) if any(pat) else F(0)
                for i in range(n)
                for pat in itertools.product([0, 1], repeat=len(N[i]))
            }
            for _ in range(2)
        )

        def mu(i, z):
            pat = tuple(z[j] for j in N[i])
            return al[i] + be[i] * z[i] + gam[i, pat] + z[i] * dlt[i, pat]

        assert check_assumptions(N, mu)["nia"]
        assert dir_effect(mu, n) == sum(be) / n


def test_appendix_a_nasia_violates_definition_3_6():
    """Appendix A's NASIA form alpha + beta z_i + sum_j gamma_j z_j + z_i sum_j delta_j z_j is not
    symmetrically sent as Definition 3.6 is printed: the effect of unit 0 differs between two
    out-neighbors with different own treatment. It is when own treatments are equal."""
    N = STAR_DIR

    def mu(i, z):  # delta_0 = 1, everything else 0
        return F(z[i] * sum(z[j] for j in N[i]))

    a = check_assumptions(N, mu)
    assert a["nia"] and a["add_int"] and a["sym_recv"] and not a["sym_sent"]
    z, z1 = (0, 1, 0), (1, 1, 0)
    assert mu(1, z1) - mu(1, z) == 1 and mu(2, z1) - mu(2, z) == 0
    for t in (0, 1):
        assert mu(1, (1, t, t)) - mu(1, (0, t, t)) == mu(2, (1, t, t)) - mu(2, (0, t, t))


# ---------------------------------------------------------------------------------------------
# §5: existence of LUEs


def cond_nia(N, supp):
    n = len(N)
    return all(
        any(z[i] == t and tdeg(N, z, i) == 0 for z in supp) for i in range(n) for t in (0, 1)
    )


def cond_sania(N, supp):
    n = len(N)
    return all(
        any(
            any(z[i] == 1 and tdeg(N, z, i) == d for z in supp)
            and any(z[i] == 0 and tdeg(N, z, i) == d for z in supp)
            for d in range(n)
        )
        for i in range(n)
    )


def cond_sanasia(N, supp):
    """Lean `sanasia_exists_lue_iff`: (i) both arms per unit; (ii) on every h-closed set of
    units whose treated degree is a function of own treatment, sum (D0 - D1) = 0."""
    n = len(N)
    if not all(any(z[i] == t for z in supp) for i in range(n) for t in (0, 1)):
        return False
    lab = h_components(N)
    for c in set(lab):
        mem = [i for i in range(n) if lab[i] == c]
        tot, det = 0, True
        for i in mem:
            d1 = {tdeg(N, z, i) for z in supp if z[i] == 1}
            d0 = {tdeg(N, z, i) for z in supp if z[i] == 0}
            if len(d1) > 1 or len(d0) > 1:
                det = False
                break
            tot += d0.pop() - d1.pop()
        if det and tot != 0:
            return False
    return True


@pytest.mark.parametrize("N", [TRI_TAIL, TRIANGLE, PATH3, STAR_DIR, complete(4)])
def test_existence_props_5_2_5_4_and_sanasia(N):
    n = len(N)
    rng = random.Random(len(N) * 7 + sum(map(len, N)))
    supports = [rng.sample(allocs(n), rng.randint(1, 6)) for _ in range(120)]
    supports += [[z for z in allocs(n) if sum(z) == k] for k in range(n + 1)]
    for supp in supports:
        design = uniform(supp)
        assert lue_exists(design, n, basis_nia(N)) == cond_nia(N, supp)
        assert lue_exists(design, n, basis_sania(N)) == cond_sania(N, supp)
        assert lue_exists(design, n, basis_sanasia(N)) == cond_sanasia(N, supp)


def nia_constraints(design, N, W):
    """Proposition 5.1 (Lean `nia_isLUE_iff`): C1-C4 for every unit."""
    n = len(N)

    def E(f):
        return sum(w * f(k, z) for k, (w, z) in enumerate(design))

    for i in range(n):
        if E(lambda k, z: W[k][i] * z[i]) != F(1, n) or E(lambda k, z: W[k][i]) != 0:
            return False
        for pat in itertools.product([0, 1], repeat=len(N[i])):
            if not any(pat):
                continue

            def ind(z, pat=pat):
                return int(tuple(z[j] for j in N[i]) == pat)

            if E(lambda k, z: W[k][i] * ind(z)) != 0:
                return False
            if E(lambda k, z: W[k][i] * z[i] * ind(z)) != 0:
                return False
    return True


@pytest.mark.parametrize("N", [TRI_TAIL, TRIANGLE, PATH3, STAR_DIR])
def test_proposition_5_1_nia_constraints(N):
    n = len(N)
    rng = random.Random(5 + len(N))
    checked_pos = 0
    for _ in range(40):
        supp = rng.sample(allocs(n), rng.randint(2, 2**n))
        design = [(F(rng.randint(1, 3)), z) for z in supp]
        tot = sum(w for w, _ in design)
        design = [(w / tot, z) for w, z in design]
        cands = [[[F(rng.randint(-3, 3), 2) for _ in range(n)] for _ in design]]
        if cond_nia(N, supp):
            ht = [[strat_ht(design, N, i, z, 0) for i in range(n)] for _, z in design]
            mv = miv(design, n, basis_nia(N), lambda z: diag([F(1)] * n))
            bad = [row[:] for row in mv]
            bad[0][0] += 1
            cands += [ht, mv, bad]
        for W in cands:
            lhs = is_lue(design, n, basis_nia(N), W)
            assert lhs == nia_constraints(design, N, W)
            checked_pos += lhs
    assert checked_pos > 0


def test_example_5_7_triangle_plus_tail():
    """Lean `tt_no_lue_sania_card`, `bernoulli_exists_lue`: no LUE under SANIA for any design
    supported on assignments with exactly k treated (unit 2 has treated degree k - 1 when treated,
    k in control); a Bernoulli trial admits one. Under SANASIA one exists for k = 1, 2, 3."""
    for k in range(5):
        fixed = [z for z in allocs(4) if sum(z) == k]
        for z in fixed:
            assert tdeg(TRI_TAIL, z, 2) == (k - 1 if z[2] else k)
        for r in range(1, len(fixed) + 1):
            for supp in itertools.combinations(fixed, r):
                assert not lue_exists(uniform(list(supp)), 4, basis_sania(TRI_TAIL))
        assert lue_exists(uniform(fixed), 4, basis_sanasia(TRI_TAIL)) == (k in (1, 2, 3))
    for p in (F(1, 2), F(1, 5)):
        assert lue_exists(bernoulli(4, p), 4, basis_nia(TRI_TAIL))
        assert lue_exists(bernoulli(4, p), 4, basis_sania(TRI_TAIL))


def expected(design, n, W, phi):
    """Design expectation of the linear estimate for the outcome function phi(i, z)."""
    return sum(w * sum(W[k][i] * phi(i, z) for i in range(n)) for k, (w, z) in enumerate(design))


def complete_ht(design, n, z, i):
    """The weights displayed in Example 5.6 (Lean `completeHtPrinted`), with no factor 1/n."""
    e, zero = unit_alloc(n, i), (0,) * n
    return F(int(z == e)) / pr(design, lambda x: x == e) - F(int(z == zero)) / pr(
        design, lambda x: x == zero
    )


def test_example_5_6_ht_weights_omit_one_over_n():
    """Lean `completeHtPrinted_not_isLUE`, `completeHtW_isLUE`, `complete_nia_exists_lue_iff`."""
    for n in (2, 3):
        N = complete(n)
        basis = basis_nia(N)
        design = bernoulli(n, F(1, 3))
        printed = [[complete_ht(design, n, z, i) for i in range(n)] for _, z in design]
        for phi in basis:
            assert expected(design, n, printed, phi) == n * dir_effect(phi, n)
        assert not is_lue(design, n, basis, printed)
        assert is_lue(design, n, basis, [[x / n for x in row] for row in printed])
        # existence iff every e_i and 0 are in the support, over every support
        need = {unit_alloc(n, i) for i in range(n)} | {(0,) * n}
        for r in range(1, 2**n + 1):
            for supp in itertools.combinations(allocs(n), r):
                assert lue_exists(uniform(list(supp)), n, basis) == (need <= set(supp))


def test_example_5_6_naive_never_unbiased():
    """Lean `complete_dimW_not_isLUE`: on the complete graph the difference in means is biased under
    NIA for every support and random masses. As in Lean, a mean over an empty arm is 0."""

    def dim0(z, i):
        n, n1 = len(z), sum(z)
        if z[i]:
            return F(1, n1)
        return -F(1, n - n1)

    rng = random.Random(12)
    for n in (2, 3):
        basis = basis_nia(complete(n))
        for r in range(1, 2**n + 1):
            for supp in itertools.combinations(allocs(n), r):
                ws = [F(rng.randint(1, 4)) for _ in supp]
                design = [(w / sum(ws), z) for w, z in zip(ws, supp, strict=True)]
                W = [[dim0(z, i) for i in range(n)] for _, z in design]
                assert not is_lue(design, n, basis, W)


def test_section_5_2_examples():
    # complete graph, complete randomization: no LUE even under SANASIA
    for n in (3, 4):
        for k in range(n + 1):
            supp = [z for z in allocs(n) if sum(z) == k]
            assert not lue_exists(uniform(supp), n, basis_sanasia(complete(n)))
        # mixture of CRD(k) and CRD(k+1): LUE exists under SANIA
        for k in range(n):
            supp = [z for z in allocs(n) if sum(z) in (k, k + 1)]
            assert lue_exists(uniform(supp), n, basis_sania(complete(n)))


# ---------------------------------------------------------------------------------------------
# §6: MIV LUEs


def strat_ht(design, N, i, z, d):
    """Unit i's degree-stratified HT weight at stratum d (Lean `stratHT`)."""
    n = len(N)
    p1 = pr(design, lambda x: x[i] == 1 and tdeg(N, x, i) == d)
    p0 = pr(design, lambda x: x[i] == 0 and tdeg(N, x, i) == d)
    if tdeg(N, z, i) != d:
        return F(0)
    return (F(1) / p1 if z[i] else -F(1) / p0) / n


def test_theorem_6_2_sania_uncorrelated():
    rng = random.Random(3)
    N = TRI_TAIL
    n = len(N)
    designs = [bernoulli(n, F(1, 2)), bernoulli(n, F(1, 3))]
    for _ in range(3):
        supp = rng.sample(allocs(n), 10)
        ws = [F(rng.randint(1, 5)) for _ in supp]
        designs.append([(w / sum(ws), z) for w, z in zip(ws, supp, strict=True)])
    for design in designs:
        if not cond_sania(N, [z for _, z in design]):
            continue
        va = [F(rng.randint(1, 4)) for _ in range(n)]
        vb = [F(rng.randint(1, 4)) for _ in range(n)]
        vg = [[F(0)] + [F(rng.randint(1, 4)) for _ in range(n)] for _ in range(n)]

        def sig(i, t, d):
            return va[i] + t * vb[i] + vg[i][d]

        def M(z):
            return diag([sig(i, z[i], tdeg(N, z, i)) for i in range(n)])

        W = miv(design, n, basis_sania(N), M)

        def cell(i, t, d):
            return pr(design, lambda x: x[i] == t and tdeg(N, x, i) == d)

        def C(i, d):
            if cell(i, 1, d) > 0 and cell(i, 0, d) > 0:
                return 1 / (sig(i, 0, d) / cell(i, 0, d) + sig(i, 1, d) / cell(i, 1, d))
            return F(0)

        for k, (_, z) in enumerate(design):
            for i in range(n):
                d = tdeg(N, z, i)
                Cs = sum(C(i, e) for e in range(n))
                formula = C(i, d) / Cs * (2 * z[i] - 1) / (n * cell(i, z[i], d))
                assert W[k][i] == formula
                # weighted average of stratified HT estimators (mivSania_eq_sum)
                assert formula == sum(C(i, e) / Cs * strat_ht(design, N, i, z, e) for e in range(n))


def test_exposure_ht_is_miv_nia_snia_sutva():
    """§6.3 theorem (NIA, SNIA) and Theorem 6.1 part 1 (HT under SUTVA): any uncorrelated prior."""
    rng = random.Random(4)
    for N in (TRI_TAIL, PATH3, EMPTY3):
        n = len(N)
        design = bernoulli(n, F(2, 5))
        for basis in (basis_nia(N), basis_snia(N)):
            var = {}

            def M(z):
                v = []
                for i in range(n):
                    key = (i, z[i], tuple(z[j] for j in N[i]))
                    var.setdefault(key, F(rng.randint(1, 6)))
                    v.append(var[key])
                return diag(v)

            W = miv(design, n, basis, M)
            for k, (_, z) in enumerate(design):
                for i in range(n):
                    assert W[k][i] == strat_ht(design, N, i, z, 0)
    # SUTVA, cluster-free: HT with its 1/n
    n = 3
    design = bernoulli(n, F(1, 4))
    W = miv(
        design,
        n,
        basis_sutva(n),
        lambda z: diag([F(1 + z[i] * (i + 1)) for i in range(n)]),
    )
    for k, (_, z) in enumerate(design):
        for i in range(n):
            assert W[k][i] == (F(z[i]) / F(1, 4) - F(1 - z[i]) / F(3, 4)) / n


def test_theorem_6_1_part_1_weights_omit_one_over_n():
    """Lean `sutvaHtPrinted_not_isLUE`: the displayed weights have expectation n times the target."""
    for n in (2, 3, 4):
        design = bernoulli(n, F(1, 4))
        basis = basis_sutva(n)
        printed = [
            [F(z[i]) / F(1, 4) - F(1 - z[i]) / F(3, 4) for i in range(n)] for _, z in design
        ]
        for phi in basis:
            assert expected(design, n, printed, phi) == n * dir_effect(phi, n)
        assert not is_lue(design, n, basis, printed)
        assert is_lue(design, n, basis, [[x / n for x in row] for row in printed])


def test_uncorrelated_prior_miv_unique_where_second_moment_positive():
    """Lean `eq_of_isMIV_of_uncorr`: with positive second moments every other LUE does strictly
    worse. With a zero second moment it need not, so the positivity hypothesis matters."""
    N, n = TRI_TAIL, 4
    design = bernoulli(n, F(1, 3))
    rng = random.Random(13)
    for basis in (basis_sutva(n), basis_sania(N), basis_snia(N)):

        def M(z):
            return diag([F(1 + z[i] + tdeg(N, z, i)) for i in range(n)])

        W = miv(design, n, basis, M)
        for _ in range(3):
            v = {z: [F(rng.randint(1, 9)) for _ in range(n)] for z in allocs(n)}
            other = miv(design, n, basis, lambda z, v=v: diag(v[z]))
            assert is_lue(design, n, basis, other)
            assert other == W or ivar(design, n, M, other) > ivar(design, n, M, W)
    # SUTVA, two units, three assignments: outcomes that vanish in control leave w free there
    design = [(F(1, 2), (1, 0)), (F(1, 4), (0, 0)), (F(1, 4), (0, 1))]
    basis = basis_sutva(2)

    def M0(z):
        return diag([F(z[i]) for i in range(2)])

    w1 = miv(design, 2, basis, lambda z: diag([F(1), F(1)]))
    w2 = [row[:] for row in w1]
    w2[1][0] += 1
    w2[2][0] -= 1
    assert is_lue(design, 2, basis, w1) and is_lue(design, 2, basis, w2) and w1 != w2
    assert ivar(design, 2, M0, w1) == ivar(design, 2, M0, w2)


def test_tauhat_is_miv_under_within_cluster_interference():
    labels = [0, 0, 1, 1, 1]
    n, K, p = 5, 2, F(1, 3)
    design = [(w, tuple(zc[c] for c in labels)) for w, zc in bernoulli(K, p)]
    # basis: outcomes depending only on the own-cluster assignment
    basis = []
    for k in range(n):
        members = [j for j in range(n) if labels[j] == labels[k]]
        basis.extend(
            lambda i, z, k=k, pat=pat, m=members: F(int(i == k and tuple(z[j] for j in m) == pat))
            for pat in itertools.product([0, 1], repeat=len(members))
        )
    W = miv(design, n, basis, lambda z: diag([F(2 + i + z[i]) for i in range(n)]), gate)
    for k, (_, z) in enumerate(design):
        for i in range(n):
            assert W[k][i] == (F(z[i]) / p - F(1 - z[i]) / (1 - p)) / n
    # the linear model `linB` with no cut mass is in the model; with cut mass HT is biased
    rng = random.Random(5)
    B = [
        [F(rng.randint(-3, 3)) if labels[i] == labels[j] else F(0) for j in range(n)]
        for i in range(n)
    ]
    a0 = [F(rng.randint(-3, 3)) for _ in range(n)]

    def linb(i, z):
        return a0[i] + sum(B[i][j] * z[j] for j in range(n))

    est = sum(w * sum(W[k][i] * linb(i, z) for i in range(n)) for k, (w, z) in enumerate(design))
    assert est == gate(linb, n)


def test_full_neighbourhood_exposure_is_miv_for_gate():
    N = PATH3
    n = len(N)
    design = bernoulli(n, F(1, 2))
    rng = random.Random(6)
    var = {}

    def M(z):
        v = []
        for i in range(n):
            key = (i, z[i], tuple(z[j] for j in N[i]))
            var.setdefault(key, F(rng.randint(1, 6)))
            v.append(var[key])
        return diag(v)

    W = miv(design, n, basis_nia(N), M, gate)
    for k, (_, z) in enumerate(design):
        for i in range(n):
            cl = [i] + N[i]
            p1 = pr(design, lambda x: all(x[j] == 1 for j in cl))
            p0 = pr(design, lambda x: all(x[j] == 0 for j in cl))
            e1 = all(z[j] == 1 for j in cl)
            e0 = all(z[j] == 0 for j in cl)
            assert W[k][i] == (F(int(e1)) / p1 - F(int(e0)) / p0) / n


def strat_naive(N, z, i):
    n = len(N)

    def cnt(t, d):
        return sum(1 for j in range(n) if z[j] == t and tdeg(N, z, j) == d)

    def C(d):
        if cnt(0, d) > 0 and cnt(1, d) > 0:
            return 1 / (F(1, cnt(0, d)) + F(1, cnt(1, d)))
        return F(0)

    d = tdeg(N, z, i)
    return C(d) / sum(C(e) for e in range(n)) * (2 * z[i] - 1) / cnt(z[i], d)


def balanced(N, z):
    n = len(N)
    d0 = {tdeg(N, z, j) for j in range(n) if z[j] == 0}
    d1 = {tdeg(N, z, j) for j in range(n) if z[j] == 1}
    return bool(d0 & d1)


def test_proposition_6_5_stratified_naive():
    rng = random.Random(7)
    for N in (CYCLE5, CYCLE4, EMPTY3):
        n = len(N)
        supp = [z for z in allocs(n) if balanced(N, z)]
        assert supp
        design = uniform(supp)  # invariant under every automorphism
        W = [[strat_naive(N, z, i) for i in range(n)] for _, z in design]
        # unbiased under heterogeneous SANIA (every basis function)
        assert is_lue(design, n, basis_sania(N), W)
        # exact under constant parameters: the estimate is beta at every assignment
        for _ in range(5):
            al, be = F(rng.randint(-5, 5)), F(rng.randint(-5, 5))
            Gam = [F(0)] + [F(rng.randint(-5, 5)) for _ in range(n)]
            for k, (_, z) in enumerate(design):
                est = sum(W[k][i] * (al + be * z[i] + Gam[tdeg(N, z, i)]) for i in range(n))
                assert est == be
    # empty network: the stratified naive estimator is the difference in means
    N = EMPTY3
    for z in allocs(3):
        if 0 < sum(z) < 3:
            for i in range(3):
                n1 = sum(z)
                assert strat_naive(N, z, i) == (F(1, n1) if z[i] else -F(1, 3 - n1))


def test_lemmas_b_4_and_b_5():
    """Lemmas B.4 and B.5 on the directed and undirected 4-cycle, by enumeration."""
    n = 4
    for N in (
        [{(i + 1) % n} for i in range(n)],
        [{(i + 1) % n, (i - 1) % n} for i in range(n)],
    ):
        auts = [
            s
            for s in itertools.permutations(range(n))
            if all((s[j] in N[s[i]]) == (j in N[i]) for i in range(n) for j in range(n))
        ]
        for i in range(n):
            assert len({sum(s[i] == j for s in auts) for j in range(n)}) == 1
        for z0 in itertools.product((0, 1), repeat=n):
            orbit = set()
            for s in auts:
                z = [0] * n
                for i in range(n):
                    z[s[i]] = z0[i]
                orbit.add(tuple(z))
            for t, d, i in itertools.product((0, 1), range(n), range(n)):
                count = sum(z0[j] == t and tdeg(N, z0, j) == d for j in range(n))
                hits = sum(z[i] == t and tdeg(N, z, i) == d for z in orbit)
                assert F(hits, len(orbit)) == F(count, n)


def dim_weight(z, i):
    """The difference in means (Lean `dimW`)."""
    n, n1 = len(z), sum(z)
    return F(z[i], n1) - F(1 - z[i], n - n1)


def test_theorem_6_1_part_2_difference_in_means():
    """Lean `dim_isMIV_sutva`: under a design invariant under relabeling units whose support
    excludes 0 and 1, the difference in means is an LUE under SUTVA and equals beta exactly under
    constant parameters (zero integrated variance)."""
    rng = random.Random(11)
    for n in (2, 3, 4):
        for ks in itertools.chain.from_iterable(
            itertools.combinations(range(1, n), r) for r in range(1, n)
        ):
            masses = {k: F(rng.randint(1, 4)) for k in ks}
            supp = [z for z in allocs(n) if sum(z) in ks]
            tot = sum(masses[sum(z)] for z in supp)
            design = [(masses[sum(z)] / tot, z) for z in supp]
            W = [[dim_weight(z, i) for i in range(n)] for _, z in design]
            assert [[strat_naive([[]] * n, z, i) for i in range(n)] for _, z in design] == W
            assert is_lue(design, n, basis_sutva(n), W)
            for al, be in ((F(2), F(-3)), (F(1, 2), F(5))):
                for k, (_, z) in enumerate(design):
                    assert sum(W[k][i] * (al + be * z[i]) for i in range(n)) == be
    # the symmetry hypothesis matters: a non-symmetric design breaks unbiasedness
    design = [(F(1, 2), (1, 0, 0)), (F(1, 4), (0, 1, 0)), (F(1, 4), (0, 1, 1))]
    W = [[dim_weight(z, i) for i in range(3)] for _, z in design]
    assert not is_lue(design, 3, basis_sutva(3), W)


def test_miv_not_unique():
    """Lean `miv_not_unique`: two different LUEs (one the difference in means) with zero
    integrated variance under every constant-parameter prior."""
    n = 3
    design = uniform([unit_alloc(n, k) for k in range(n)])
    w1 = [[F(1) if i == k else F(-1, 2) for i in range(n)] for k in range(n)]
    delta = [
        [F(0) if i == k else (F(1) if i == (k + 1) % 3 else F(-1)) for i in range(n)]
        for k in range(n)
    ]
    w2 = [[w1[k][i] + delta[k][i] for i in range(n)] for k in range(n)]
    assert w1 != w2
    # this is also an instance of Proposition 6.5: the design is balanced on the empty network,
    # where SANIA is SUTVA and w1 is the stratified naive estimator
    assert all(balanced(EMPTY3, z) for _, z in design)
    assert w1 == [[strat_naive(EMPTY3, z, i) for i in range(n)] for _, z in design]
    for W in (w1, w2):
        assert is_lue(design, n, basis_sutva(n), W)
        assert is_lue(design, n, basis_sania(EMPTY3), W)
        for al, be in ((F(2), F(-3)), (F(1, 2), F(5))):
            for k, (_, z) in enumerate(design):
                assert sum(W[k][i] * (al + be * z[i]) for i in range(n)) == be


# The weight table of Example 6.3: for each assignment, the printed (z_i, d_i) and weight per unit.
EX63 = {
    (0, 0, 0, 1): [(1, 0.13), (0, -0.85), (0, -0.85), (0, 1.3)],
    (0, 0, 1, 0): [(1, -1.7), (1, 1.8), (0, 1.3), (0, -1.7)],
    (0, 0, 1, 1): [(2, -0.18), (1, -0.37), (0, -0.49), (0, 1.3)],
    (0, 1, 0, 0): [(1, -1.7), (0, 1.3), (1, 1.8), (0, -1.7)],
    (0, 1, 0, 1): [(2, -0.18), (0, -0.49), (1, -0.37), (0, 1.3)],
    (0, 1, 1, 0): [(2, 0.067), (1, 0.37), (1, 0.37), (0, -1.0)],
    (0, 1, 1, 1): [(3, 0.0), (1, 0.064), (1, 0.064), (0, 0.43)],
    (1, 0, 0, 0): [(0, 0.0), (1, -2.0), (1, -2.0), (1, 3.9)],
    (1, 0, 0, 1): [(1, 1.4), (1, -0.69), (1, -0.69), (1, -0.015)],
    (1, 0, 1, 0): [(1, 0.92), (2, -0.017), (1, 0.41), (1, -1.4)],
    (1, 0, 1, 1): [(2, 1.4), (2, -1.4), (1, 0.4), (1, -0.45)],
    (1, 1, 0, 0): [(1, 0.92), (1, 0.41), (2, -0.017), (1, -1.4)],
    (1, 1, 0, 1): [(2, 1.4), (1, 0.4), (2, -1.4), (1, -0.45)],
    (1, 1, 1, 0): [(2, -2.5), (2, 1.4), (2, 1.4), (1, -0.23)],
}


def test_example_6_3_table():
    """The printed weights are for the tail at unit 1 (index 0), and for independent alpha, beta,
    Gamma(1), Gamma(2), Gamma(3) with Gamma(d) of variance d they are close to an exact minimizer.
    The prior is degenerate, so minimizers are not unique; the comparison takes the one closest to
    the table. Floating point."""
    np = pytest.importorskip("numpy")
    n = 4
    mixed = [z for z in allocs(n) if 0 < sum(z) < n]
    assert sorted(EX63) == mixed

    def fits(N):
        return sum(
            all(d == tdeg(N, z, i) for i, (d, _) in enumerate(cells)) for z, cells in EX63.items()
        )

    tail_first = [[1, 2, 3], [0, 2], [0, 1], [0]]
    assert fits(tail_first) == 14
    N = tail_first
    table = np.array([[w for _, w in EX63[z]] for z in mixed]).ravel()

    def gap(cov):
        nv = len(mixed) * n
        S = np.zeros((nv, nv))
        for k, z in enumerate(mixed):
            for i in range(n):
                for j in range(n):
                    di, dj = tdeg(N, z, i), tdeg(N, z, j)
                    S[k * n + i, k * n + j] = (1 + z[i] * z[j] + cov(di, dj)) / len(mixed)
        A, b = lue_system(uniform(mixed), n, basis_sania(N), dir_effect)
        A, b = np.array(A, dtype=float), np.array(b, dtype=float)
        K = np.block([[S, A.T], [A, np.zeros((len(b), len(b)))]])
        rhs = np.r_[np.zeros(nv), b]
        x0 = np.linalg.lstsq(K, rhs, rcond=1e-10)[0]
        assert np.abs(K @ x0 - rhs).max() < 1e-9
        _, sv, Vt = np.linalg.svd(K)
        Z = Vt[sv < 1e-10 * sv[0]].T[:nv]
        x = x0[:nv] + Z @ np.linalg.lstsq(Z, table - x0[:nv], rcond=1e-10)[0]
        assert np.abs(A @ x - b).max() < 1e-9
        return np.abs(x - table).max()

    assert gap(lambda d, e: d * (d == e)) < 0.05
    # correlated choices, with covariance min(d, e) or a common linear effect, do not fit
    assert gap(min) > 0.4
    assert gap(lambda d, e: d * e) > 0.9


# ---------------------------------------------------------------------------------------------
# Appendix C (Theorem C.1): SANASIA


TT_SUPP = [(0, 1, 0, 0), (0, 1, 0, 1), (1, 0, 1, 0), (1, 1, 0, 0)]
W_STAR = [
    [F(0), F(0), F(-1), F(-1)],
    [F(-1), F(0), F(1, 2), F(1)],
    [F(1, 2), F(-1), F(1), F(1)],
    [F(1, 2), F(1), F(-1, 2), F(-1)],
]


def sanasia_M(N, sa, sb, sg):
    n = len(N)

    def M(z):
        d = [tdeg(N, z, i) for i in range(n)]
        return [
            [(sa + sb * z[i] if i == j else 0) + sg * d[i] * d[j] for j in range(n)]
            for i in range(n)
        ]

    return M


def paper_formula(N, design, sa, sb, sg, sign):
    """Theorem C.1's weights; sign=-1 is the printed Q, sign=+1 the corrected one."""
    n = len(N)

    def dd(z):
        return [tdeg(N, z, i) for i in range(n)]

    def sig(z, i):
        return sa + sb * z[i] + sg * dd(z)[i] * sum(dd(z))

    a = [sum(w / sig(z, i) for w, z in design) for i in range(n)]
    b = [sum(w * z[i] / sig(z, i) for w, z in design) for i in range(n)]
    g = [sum(w * dd(z)[i] / sig(z, i) for w, z in design) for i in range(n)]
    h = [sum(w * dd(z)[i] * z[i] / sig(z, i) for w, z in design) for i in range(n)]
    C = -sum(w * sum(dd(z)[i] ** 2 / sig(z, i) for i in range(n)) for w, z in design)
    Q = (
        C
        + sum(g[i] ** 2 / (a[i] - b[i]) for i in range(n))
        - 2 * sum(g[i] * h[i] / (a[i] - b[i]) for i in range(n))
        + sign * sum(a[i] * h[i] ** 2 / (b[i] * (a[i] - b[i])) for i in range(n))
    )
    R = (
        sum(h[i] * a[i] / (b[i] * (a[i] - b[i])) for i in range(n))
        - sum(g[i] / (a[i] - b[i]) for i in range(n))
    ) / Q
    return [
        [
            (1 / (n * sig(z, i)))
            * (
                (-b[i] - R * b[i] * (g[i] - h[i])) / (b[i] * (a[i] - b[i]))
                + z[i] * (a[i] - R * (h[i] * a[i] - g[i] * b[i])) / (b[i] * (a[i] - b[i]))
                + R * dd(z)[i]
            )
            for i in range(n)
        ]
        for _, z in design
    ]


def test_appendix_c_triangle_plus_tail():
    N, n = TRI_TAIL, 4
    design = uniform(TT_SUPP)
    basis = basis_sanasia(N)
    M = sanasia_M(N, F(1), F(1), F(1))
    W = miv(design, n, basis, M)
    assert W == W_STAR and is_lue(design, n, basis, W_STAR)
    # Lagrange certificate used in Lean (`tt_wStar_isMIV`)
    la, lb, lg = (
        [F(-7, 2), F(-5), F(-9, 2), F(-1)],
        [F(5, 2), F(5), F(9, 2), F(3)],
        F(5, 2),
    )
    for k, (_, z) in enumerate(design):
        Mz = M(z)
        for i in range(n):
            lhs = sum(Mz[i][j] * W_STAR[k][j] for j in range(n))
            assert lhs == la[i] + lb[i] * z[i] + lg * tdeg(N, z, i)
    # the printed formula is not even unbiased (sign error in Q) ...
    printed = paper_formula(N, design, F(1), F(1), F(1), sign=-1)
    assert not is_lue(design, n, basis, printed)
    # ... and the corrected closed form is an LUE with strictly larger integrated variance
    fixed = paper_formula(N, design, F(1), F(1), F(1), sign=+1)
    assert is_lue(design, n, basis, fixed)
    assert ivar(design, n, M, W_STAR) == F(15, 4)
    assert round(float(ivar(design, n, M, fixed)), 3) == 4.721
    # it minimizes the paper's surrogate (Cauchy-Schwarz upper bound), not the integrated variance

    def M_surrogate(z):
        d = [tdeg(N, z, i) for i in range(n)]
        return diag([1 + z[i] + d[i] * sum(d) for i in range(n)])

    assert miv(design, n, basis, M_surrogate) == fixed


def test_appendix_c_triangle_uniform():
    """The second instance in the note's Theorem C.1 section: triangle, uniform on the six mixed
    assignments."""
    N, n = TRIANGLE, 3
    design = uniform([z for z in allocs(n) if 0 < sum(z) < n])
    M = sanasia_M(N, F(1), F(1), F(1, 3))
    basis = basis_sanasia(N)
    W = miv(design, n, basis, M)
    printed = paper_formula(N, design, F(1), F(1), F(1, 3), sign=-1)
    fixed = paper_formula(N, design, F(1), F(1), F(1, 3), sign=+1)
    assert not is_lue(design, n, basis, printed)
    assert is_lue(design, n, basis, fixed)
    assert ivar(design, n, M, W) == F(134, 31)
    assert ivar(design, n, M, fixed) == F(10826, 2401)


# ---------------------------------------------------------------------------------------------
# SNIPE under ANAIA (Lean `SussmanAiroldiSnipe.lean`)


def snipe_w(N, labels, p, z_c, i):
    n = len(N)
    touch = {labels[j] for j in [i] + N[i]}
    return sum((z_c[c] - p) / (p * (1 - p)) for c in touch) / n


def test_snipe_lue_and_miv_under_anaia():
    N = [[1], [0, 2], [1, 3], [2]]  # path on 4 units
    labels = [0, 0, 1, 2]
    n, K = 4, 3
    for p in (F(1, 2), F(1, 3)):
        design = [(w, tuple(zc[c] for c in labels)) for w, zc in bernoulli(K, p)]
        zcs = [zc for _, zc in bernoulli(K, p)]
        W = [[snipe_w(N, labels, p, zc, i) for i in range(n)] for zc in zcs]
        basis = basis_anaia(N)
        assert is_lue(design, n, basis, W, gate)
        # homoskedastic uncorrelated prior: SNIPE is the MIV LUE
        Wm = miv(design, n, basis, lambda z: diag([F(i + 1) for i in range(n)]), gate)
        assert Wm == W
        # with an assignment-dependent variance it no longer is
        Wh = miv(design, n, basis, lambda z: diag([F(1 + 3 * z[i]) for i in range(n)]), gate)
        assert Wh != W
