# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact-enumeration mirror of `ExperimentLib/Papers/MasoeroEtAl/`.

Masoero, Vijaykumar, Richardson, McQueen, Rosen, Burdick, Bajari & Imbens, "Multiple
Randomization Designs: Estimation and Inference with Interference" (arXiv:2112.13495v4).

The SMRD draws a uniform set of `IT` of the `I` buyers and, independently, `JT` of the `J`
sellers. Every check enumerates all `C(I, IT) * C(J, JT)` assignments and computes in exact
rational arithmetic (`fractions.Fraction`). Outcomes are type-indexed tables `y[t][i][j]`
(Lemma 3.5).
"""

import random
from fractions import Fraction as F
from itertools import combinations

import pytest

TYPES = ["cc", "ib", "is", "tt"]
BSIDE = {"cc": False, "ib": True, "is": False, "tt": True}
SSIDE = {"cc": False, "ib": False, "is": True, "tt": True}

# ---------------------------------------------------------------------------------------------
# design and estimators


def assignments(I, J, IT, JT):
    for rows in combinations(range(I), IT):
        for cols in combinations(range(J), JT):
            yield set(rows), set(cols)


def block(t, sel_b, sel_s, I, J):
    rows = [i for i in range(I) if (i in sel_b) == BSIDE[t]]
    cols = [j for j in range(J) if (j in sel_s) == SSIDE[t]]
    return rows, cols


def mean(xs):
    xs = list(xs)
    return sum(xs, F(0)) / len(xs)


def E(I, J, IT, JT, f):
    return mean(f(a, b) for a, b in assignments(I, J, IT, JT))


def var(I, J, IT, JT, f):
    m = E(I, J, IT, JT, f)
    return E(I, J, IT, JT, lambda a, b: (f(a, b) - m) ** 2)


def cov(I, J, IT, JT, f, g):
    mf, mg = E(I, J, IT, JT, f), E(I, J, IT, JT, g)
    return E(I, J, IT, JT, lambda a, b: (f(a, b) - mf) * (g(a, b) - mg))


def ybar_hat(y, t, a, b, I, J):
    rows, cols = block(t, a, b, I, J)
    return mean(y[t][i][j] for i in rows for j in cols)


def counts(t, I, J, IT, JT):
    return (IT if BSIDE[t] else I - IT), (JT if SSIDE[t] else J - JT)


def alpha(t, I, J, IT, JT):
    n, m = counts(t, I, J, IT, JT)
    return F(I - n, n * (I - 1)), F(J - m, m * (J - 1))


def nu(t, u, I, J, IT, JT):
    ab, as_ = alpha(t, I, J, IT, JT)
    nb = ab / 2 if BSIDE[t] == BSIDE[u] else F(-1, 2 * (I - 1))
    ns = as_ / 2 if SSIDE[t] == SSIDE[u] else F(-1, 2 * (J - 1))
    return nb, ns


def decomposition(x, I, J):
    mu = mean(x[i][j] for i in range(I) for j in range(J))
    rb = [mean(x[i]) for i in range(I)]
    cs = [mean(x[i][j] for i in range(I)) for j in range(J)]
    db = [r - mu for r in rb]
    ds = [c - mu for c in cs]
    e = [[x[i][j] - rb[i] - cs[j] + mu for j in range(J)] for i in range(I)]
    return mu, db, ds, e


def cross(x, z, I, J):
    _, db, ds, e = decomposition(x, I, J)
    _, db2, ds2, e2 = decomposition(z, I, J)
    return (
        sum(p * q for p, q in zip(db, db2)) / I,
        sum(p * q for p, q in zip(ds, ds2)) / J,
        sum(e[i][j] * e2[i][j] for i in range(I) for j in range(J)) / (I * J),
    )


def zeta(x, z, I, J):
    """Theorem 4.3's ζ = Σ_γ + Σ_γ' − ξ, which equals twice the cross moment."""
    _, db, ds, e = decomposition(x, I, J)
    _, db2, ds2, e2 = decomposition(z, I, J)
    sig = cross(x, x, I, J)
    sig2 = cross(z, z, I, J)
    xi = (
        sum((p - q) ** 2 for p, q in zip(db, db2)) / I,
        sum((p - q) ** 2 for p, q in zip(ds, ds2)) / J,
        sum((e[i][j] - e2[i][j]) ** 2 for i in range(I) for j in range(J)) / (I * J),
    )
    return tuple(s + s2 - k for s, s2, k in zip(sig, sig2, xi))


def cov_formula(y, t, u, I, J, IT, JT, factor):
    nb, ns = nu(t, u, I, J, IT, JT)
    zb, zs, zbs = zeta(y[t], y[u], I, J)
    return nb * zb + ns * zs + factor * nb * ns * zbs


def sigma_hat(y, t, a, b, I, J, IT, JT, printed):
    """Σ̂(γ) of Theorem 4.4; `printed` uses `J − 1`, `I − 1` in the corrections."""
    rows, cols = block(t, a, b, I, J)
    n, m = len(rows), len(cols)
    x = y[t]
    yb = mean(x[i][j] for i in rows for j in cols)
    r = {i: mean(x[i][j] for j in cols) for i in rows}
    c = {j: mean(x[i][j] for i in rows) for j in cols}
    sb = mean((r[i] - yb) ** 2 for i in rows)
    ss = mean((c[j] - yb) ** 2 for j in cols)
    sbs = mean((x[i][j] - r[i] - c[j] + yb) ** 2 for i in rows for j in cols)
    ab, as_ = alpha(t, I, J, IT, JT)
    g = ab * sb + as_ * ss + ab * as_ * sbs
    rb = mean((x[i][j] - r[i]) ** 2 for i in rows for j in cols)
    rs = mean((x[i][j] - c[j]) ** 2 for i in rows for j in cols)
    dj, di = (J - 1, I - 1) if printed else (J, I)
    cb = F(J - m, m - 1) / dj
    cs = F(I - n, n - 1) / di
    return (
        g / (1 - ab - as_ + ab * as_)
        - ab / (1 - ab) * rb * cb
        - as_ / (1 - as_) * rs * cs
    )


def rand_y(I, J, rng, lo=-3, hi=3):
    return {t: [[F(rng.randint(lo, hi)) for _ in range(J)] for _ in range(I)] for t in TYPES}


def col_table(I, J, j0, sign=1):
    return [[F(sign) if j == j0 else F(0) for j in range(J)] for _ in range(I)]


def zero_table(I, J):
    return [[F(0)] * J for _ in range(I)]


DESIGNS = [(4, 5, 2, 3), (5, 4, 2, 2), (5, 6, 2, 4)]

# ---------------------------------------------------------------------------------------------
# Lemma 4.1, Theorem 4.2


@pytest.mark.parametrize("I,J,IT,JT", DESIGNS)
def test_unbiased(I, J, IT, JT):
    y = rand_y(I, J, random.Random(1))
    for t in TYPES:
        mu = mean(y[t][i][j] for i in range(I) for j in range(J))
        assert E(I, J, IT, JT, lambda a, b: ybar_hat(y, t, a, b, I, J)) == mu


# ---------------------------------------------------------------------------------------------
# Theorem A.9 holds; Theorem 4.3 as printed (factor 1) does not


@pytest.mark.parametrize("I,J,IT,JT", DESIGNS)
def test_covariance_A9(I, J, IT, JT):
    y = rand_y(I, J, random.Random(2))
    for t in TYPES:
        for u in TYPES:
            exact = cov(
                I, J, IT, JT,
                lambda a, b: ybar_hat(y, t, a, b, I, J),
                lambda a, b: ybar_hat(y, u, a, b, I, J),
            )
            assert exact == cov_formula(y, t, u, I, J, IT, JT, factor=2)


def test_thm_4_3_printed_false():
    I, J, IT, JT = 4, 5, 2, 3
    cell = [[F(1) if (i, j) == (0, 0) else F(0) for j in range(J)] for i in range(I)]
    y = {t: cell for t in TYPES}
    exact = var(I, J, IT, JT, lambda a, b: ybar_hat(y, "tt", a, b, I, J))
    assert exact == cov_formula(y, "tt", "tt", I, J, IT, JT, factor=2)
    assert exact != cov_formula(y, "tt", "tt", I, J, IT, JT, factor=1)


def test_thm_4_3_printed_false_4x4_values():
    I, J, IT, JT = 4, 4, 2, 2
    cell = [[F(1) if (i, j) == (0, 0) else F(0) for j in range(J)] for i in range(I)]
    y = {t: cell for t in TYPES}
    exact = var(I, J, IT, JT, lambda a, b: ybar_hat(y, "tt", a, b, I, J))
    assert exact == F(3, 256)
    assert cov_formula(y, "tt", "tt", I, J, IT, JT, factor=1) == F(5, 512)


def test_zeta_is_twice_cross():
    I, J = 4, 5
    y = rand_y(I, J, random.Random(3))
    assert zeta(y["cc"], y["tt"], I, J) == tuple(2 * v for v in cross(y["cc"], y["tt"], I, J))


# ---------------------------------------------------------------------------------------------
# Lemma A.8, (ib, cc) as printed


def test_lemma_A8_ib_cc_printed_false():
    I, J, IT, JT = 5, 6, 2, 4
    col = col_table(I, J, 0)
    y = {t: col for t in TYPES}
    jc = J - JT
    zb, zs, zbs = zeta(col, col, I, J)
    printed = (
        -F(1, 2 * (I - 1)) * zb
        - F(jc, 2 * JT * (J - 1)) * zs
        - F(jc, 2 * (I - 1) * JT * (J - 1)) * zbs
    )
    exact = cov(
        I, J, IT, JT,
        lambda a, b: ybar_hat(y, "ib", a, b, I, J),
        lambda a, b: ybar_hat(y, "cc", a, b, I, J),
    )
    assert printed < 0 < exact
    assert (printed, exact) == (F(-1, 72), F(1, 18))
    # the correct seller weight is J_T / (2 J_C (J - 1))
    assert exact == F(JT, 2 * jc * (J - 1)) * zs


def test_lemma_A8_all_printed_entries():
    I, J, IT, JT = 5, 5, 2, 3
    ic, jc = I - IT, J - JT
    y = rand_y(I, J, random.Random(5))
    printed = {
        ("tt", "ib"): (F(ic, 2 * IT * (I - 1)), -F(1, 2 * (J - 1)),
                       -F(ic, 2 * IT * (I - 1) * (J - 1))),
        ("tt", "is"): (-F(1, 2 * (I - 1)), F(jc, 2 * JT * (J - 1)),
                       -F(jc, 2 * I * JT * (J - 1))),
        ("tt", "cc"): (-F(1, 2 * (I - 1)), -F(1, 2 * (J - 1)), F(1, 2 * (I - 1) * (J - 1))),
        ("ib", "is"): (-F(1, 2 * (I - 1)), -F(1, 2 * (J - 1)), F(1, 2 * (I - 1) * (J - 1))),
        ("ib", "cc"): (-F(1, 2 * (I - 1)), -F(jc, 2 * JT * (J - 1)),
                       -F(jc, 2 * (I - 1) * JT * (J - 1))),
        ("is", "cc"): (F(ic, 2 * IT * (I - 1)), -F(1, 2 * (J - 1)),
                       -F(ic, 2 * IT * (I - 1) * (J - 1))),
    }
    right = {("tt", "ib"), ("tt", "cc"), ("ib", "is")}
    for (t, u), (cb, cs, cbs) in printed.items():
        zb, zs, zbs = zeta(y[t], y[u], I, J)
        exact = cov(
            I, J, IT, JT,
            lambda a, b, t=t: ybar_hat(y, t, a, b, I, J),
            lambda a, b, u=u: ybar_hat(y, u, a, b, I, J),
        )
        assert exact == cov_formula(y, t, u, I, J, IT, JT, factor=2)
        assert (exact == cb * zb + cs * zs + cbs * zbs) == ((t, u) in right)


# ---------------------------------------------------------------------------------------------
# Theorem 4.4: corrected Σ̂ unbiased, printed Σ̂ biased downward


@pytest.mark.parametrize("I,J,IT,JT", [(4, 4, 2, 2), (5, 5, 2, 3)])
def test_sigma_hat(I, J, IT, JT):
    y = rand_y(I, J, random.Random(4))
    for t in TYPES:
        v = var(I, J, IT, JT, lambda a, b: ybar_hat(y, t, a, b, I, J))
        corrected = E(I, J, IT, JT, lambda a, b: sigma_hat(y, t, a, b, I, J, IT, JT, False))
        printed = E(I, J, IT, JT, lambda a, b: sigma_hat(y, t, a, b, I, J, IT, JT, True))
        assert corrected == v
        assert printed <= v


def test_thm_4_4_printed_false_column():
    I, J, IT, JT = 4, 4, 2, 2
    y = {t: col_table(I, J, 1) for t in TYPES}
    for t in TYPES:
        v = var(I, J, IT, JT, lambda a, b: ybar_hat(y, t, a, b, I, J))
        printed = E(I, J, IT, JT, lambda a, b: sigma_hat(y, t, a, b, I, J, IT, JT, True))
        assert printed < v
        assert (printed, v) == (F(5, 96), F(1, 16))


# ---------------------------------------------------------------------------------------------
# Theorem 4.5


def test_thm_4_5_corrected_conservative():
    I, J, IT, JT = 4, 4, 2, 2
    for seed in range(5):
        y = rand_y(I, J, random.Random(10 + seed))
        diff = var(
            I, J, IT, JT,
            lambda a, b: ybar_hat(y, "ib", a, b, I, J) - ybar_hat(y, "cc", a, b, I, J),
        )
        vhi = E(
            I, J, IT, JT,
            lambda a, b: 2 * (sigma_hat(y, "ib", a, b, I, J, IT, JT, False)
                              + sigma_hat(y, "cc", a, b, I, J, IT, JT, False)),
        )
        assert vhi >= diff


def test_thm_4_5_printed_false():
    I, J, IT, JT = 4, 4, 2, 2
    y = {t: zero_table(I, J) for t in TYPES}
    y["ib"] = col_table(I, J, 0)
    y["cc"] = col_table(I, J, 0, sign=-1)
    diff = var(
        I, J, IT, JT,
        lambda a, b: ybar_hat(y, "ib", a, b, I, J) - ybar_hat(y, "cc", a, b, I, J),
    )
    vhi = E(
        I, J, IT, JT,
        lambda a, b: 2 * (sigma_hat(y, "ib", a, b, I, J, IT, JT, True)
                          + sigma_hat(y, "cc", a, b, I, J, IT, JT, True)),
    )
    assert vhi < diff
    assert (vhi, diff) == (F(5, 24), F(1, 4))


# ---------------------------------------------------------------------------------------------
# Lemma A.18


def young(beta, sig):
    first = sum(beta[t] ** 2 * sig[t] for t in TYPES)
    second = sum(beta[t] * beta[u] * (sig[t] + sig[u]) for t in TYPES for u in TYPES if t != u)
    return first + second


def young_unordered(beta, sig):
    first = sum(beta[t] ** 2 * sig[t] for t in TYPES)
    second = sum(beta[t] * beta[u] * (sig[t] + sig[u]) for t in TYPES for u in TYPES if t != u)
    return first + second / 2


def l1(beta, sig):
    return sum(abs(beta[t]) for t in TYPES) * sum(abs(beta[t]) * sig[t] for t in TYPES)


def test_lemma_A18_false_and_repair():
    I, J, IT, JT = 4, 4, 2, 2
    ate = {"cc": F(-1), "ib": F(0), "is": F(0), "tt": F(1)}
    y = {t: zero_table(I, J) for t in TYPES}
    y["tt"] = [[F(1) if (i, j) == (0, 0) else F(0) for j in range(J)] for i in range(I)]

    def sig(a, b):
        return {t: sigma_hat(y, t, a, b, I, J, IT, JT, False) for t in TYPES}

    tau_var = var(
        I, J, IT, JT,
        lambda a, b: sum(ate[t] * ybar_hat(y, t, a, b, I, J) for t in TYPES),
    )
    ey = E(I, J, IT, JT, lambda a, b: young(ate, sig(a, b)))
    el1 = E(I, J, IT, JT, lambda a, b: l1(ate, sig(a, b)))
    assert ey < 0 < tau_var
    assert ey == -F(3, 256) and tau_var == F(3, 256)
    assert E(I, J, IT, JT, lambda a, b: young_unordered(ate, sig(a, b))) == 0
    assert el1 >= tau_var


@pytest.mark.parametrize("I, J, IT, JT", [(4, 4, 2, 2), (5, 4, 2, 2), (4, 5, 2, 3)])
def test_lemma_A18_false_with_printed_sigma_hat(I, J, IT, JT):
    """A single treated column: E[eq. (15)] = -(V - bias) < 0 < V, with bias / V as in Lean."""
    ate = {"cc": F(-1), "ib": F(0), "is": F(0), "tt": F(1)}
    y = {t: zero_table(I, J) for t in TYPES}
    y["tt"] = col_table(I, J, 0)
    ey = E(
        I, J, IT, JT,
        lambda a, b: young(ate, {t: sigma_hat(y, t, a, b, I, J, IT, JT, True) for t in TYPES}),
    )
    v = var(I, J, IT, JT, lambda a, b: ybar_hat(y, "tt", a, b, I, J))
    assert ey < 0 < v
    assert ey == -v * (1 - F(I - IT, I * (IT - 1) * (J - 1)))


def test_example_2_5_revenue_and_profit():
    """Equal w_ij, row count, and column count give equal revenue and profit, eq. (2)."""
    I, J = 3, 3
    rng = random.Random(9)
    m = rand_y(I, J, rng)["tt"]
    rc = [F(rng.randint(0, 3), 10) for _ in range(I)]
    ra = [F(rng.randint(0, 3), 10) for _ in range(J)]
    eta = F(1, 2)
    seen = {}
    for bits in range(2 ** (I * J)):
        w = [[(bits >> (I * i + j)) & 1 for j in range(J)] for i in range(I)]
        for i, j in ((0, 0), (1, 2)):
            row, col = sum(w[i]), sum(w[k][j] for k in range(I))
            # Equilibrium: each effort is the share times the sum of the pair factors.
            qc = rc[i] * sum(m[i][k] + eta * w[i][k] for k in range(J))
            qa = ra[j] * sum(m[k][j] + eta * w[k][j] for k in range(I))
            y = (m[i][j] + eta * w[i][j]) * (qc + qa)
            profit = (1 - rc[i] - ra[j]) * y - eta * w[i][j] * (qc + qa)
            printed = ((1 - rc[i] - ra[j]) * m[i][j] - (rc[i] + ra[j]) * eta * w[i][j]) * (qc + qa)
            assert profit == printed
            assert seen.setdefault((i, j, w[i][j], row, col), (y, profit)) == (y, profit)


def test_l1_conservative_random():
    I, J, IT, JT = 4, 4, 2, 2
    rng = random.Random(7)
    for _ in range(3):
        y = rand_y(I, J, rng)
        beta = {t: F(rng.randint(-2, 2)) for t in TYPES}
        tau_var = var(
            I, J, IT, JT,
            lambda a, b: sum(beta[t] * ybar_hat(y, t, a, b, I, J) for t in TYPES),
        )
        el1 = E(
            I, J, IT, JT,
            lambda a, b: l1(beta, {t: sigma_hat(y, t, a, b, I, J, IT, JT, False)
                                   for t in TYPES}),
        )
        assert el1 >= tau_var


# ---------------------------------------------------------------------------------------------
# Lemma A.10 and Lemma A.14


def test_lemma_A10():
    N, K = 6, 2
    rng = random.Random(8)
    yv = [F(rng.randint(-4, 4)) for _ in range(N)]
    ybar = mean(yv)
    s = mean((v - ybar) ** 2 for v in yv)
    for arm in (True, False):
        n = K if arm else N - K
        means, svars = [], []
        for sel in combinations(range(N), K):
            idx = [i for i in range(N) if (i in sel) == arm]
            m = mean(yv[i] for i in idx)
            means.append(m)
            svars.append(mean((yv[i] - m) ** 2 for i in idx))
        assert mean(means) == ybar
        v = mean((m - ybar) ** 2 for m in means)
        assert v == F(N - n, n * (N - 1)) * s
        assert mean(svars) == F(n - 1, n) * F(N, N - 1) * s
        assert F(N - n, (n - 1) * N) * mean(svars) == v


def test_lemma_A14():
    I, J = 2, 3
    x = col_table(I, J, 0)
    mu, db, ds, e = decomposition(x, I, J)
    lhs = sum((x[i][j] - mu) ** 2 for i in range(I) for j in range(J))
    corrected = J * sum(d * d for d in db) + I * sum(d * d for d in ds) + sum(
        e[i][j] ** 2 for i in range(I) for j in range(J)
    )
    printed = J * sum(d * d for d in db) + J * sum(d * d for d in ds) + sum(
        e[i][j] ** 2 for i in range(I) for j in range(J)
    )
    assert lhs == corrected
    assert lhs != printed
