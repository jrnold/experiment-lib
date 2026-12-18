"""Exact-arithmetic mirror of ExperimentLib/Papers/NajmiKeselman.

Najmi and Keselman, "Optimal Variance Reduction in Randomized Experiments" (arXiv:2608.23615v1).
Populations are finite (uniform weights over a few units, with Fractions), so conditional
expectations given X are averages within X-groups. The tests check:

* Lemma 1: J(f) = J(f*) + (1/w1 + 1/w0) Var(f(X) - f*(X)) for random f, weights and
  populations, and J(f* + c) = J(f*);
* Theorem 3's variance formula against the exact n Var of the linear (additive) adjusted
  estimator with arm sizes n lambda_1, n lambda_0;
* the penalty finding: with lambda_1 = lambda_0 = 1, the additive h and the population of
  Examples.lean (X with mean 0 and variance 1, Y = (1 + X, 1)), g = 0 raises VarDM by 2 over
  g* = F* = 1 + X, while the printed penalty Var(v_g (g - g*)) is 1;
* the constraint (16) finding: for the log-ratio failure case, the gradient of h at the centre
  (the log derivative at 1 checked numerically with mpmath) gives v_g mu_g = 1 and
  (1 - gamma) v_a mu_1 - gamma v_b mu_0 = 0, yet g = F* + 1 attains J(F*).
"""

import random
from fractions import Fraction as F

import mpmath


def mean(v):
    return F(sum(v), len(v))


def var(v):
    m = mean(v)
    return mean([(a - m) ** 2 for a in v])


def cond_mean(xs, ys):
    """E[Y | X] evaluated at each unit, for a uniform finite population."""
    groups = {}
    for x, y in zip(xs, ys):
        groups.setdefault(x, []).append(y)
    return [mean(groups[x]) for x in xs]


def cost(w1, w0, y1, y0, f):
    return var([a - b for a, b in zip(y1, f)]) / w1 + var([a - b for a, b in zip(y0, f)]) / w0


def f_star(w1, w0, xs, y1, y0):
    eta = w1 / (w1 + w0)
    m1, m0 = cond_mean(xs, y1), cond_mean(xs, y0)
    return [(1 - eta) * a + eta * b for a, b in zip(m1, m0)]


def random_population(rng, n=12, levels=3):
    xs = [rng.randrange(levels) for _ in range(n)]
    y1 = [F(rng.randint(-9, 9), rng.randint(1, 4)) for _ in range(n)]
    y0 = [F(rng.randint(-9, 9), rng.randint(1, 4)) for _ in range(n)]
    return xs, y1, y0


def test_lemma_1_decomposition():
    rng = random.Random(752)
    for _ in range(200):
        xs, y1, y0 = random_population(rng)
        w1, w0 = F(rng.randint(1, 9), rng.randint(1, 5)), F(rng.randint(1, 9), rng.randint(1, 5))
        fs = f_star(w1, w0, xs, y1, y0)
        table = {x: F(rng.randint(-9, 9), rng.randint(1, 3)) for x in set(xs)}
        f = [table[x] for x in xs]
        k = 1 / w1 + 1 / w0
        lhs = cost(w1, w0, y1, y0, f)
        rhs = cost(w1, w0, y1, y0, fs) + k * var([a - b for a, b in zip(f, fs)])
        assert lhs == rhs
        assert lhs >= cost(w1, w0, y1, y0, fs)
        c = F(rng.randint(-5, 5), 7)
        assert cost(w1, w0, y1, y0, [a + c for a in fs]) == cost(w1, w0, y1, y0, fs)


def test_theorem_3_formula_linear_h():
    """For the additive h the estimator is linear, so n Var(M) is exact for every n."""
    rng = random.Random(3)
    for _ in range(50):
        xs, y1, y0 = random_population(rng)
        lam1, lam0 = F(rng.randint(1, 4)), F(rng.randint(1, 4))
        g = [F(rng.randint(-5, 5), 2) for _ in xs]
        # M = (Ybar1 - Gbar1) - (Ybar0 - Gbar0), v_a = 1, v_b = -1, v_g = 1.
        formula = var([a - b for a, b in zip(y1, g)]) / lam1 + var(
            [-a + b for a, b in zip(y0, g)]
        ) / lam0
        for n in (1, 2, 5):
            n1, n0 = n * lam1, n * lam0
            exact = n * (var([a - b for a, b in zip(y1, g)]) / n1 + var(
                [a - b for a, b in zip(y0, g)]
            ) / n0)
            assert exact == formula


def population_examples():
    """A finite stand-in for X ~ N(0, 1): X = +-1 with equal weight (mean 0, variance 1)."""
    xs = [F(-1), F(1)]
    return xs


def test_penalty_counterexample():
    xs = population_examples()
    assert mean(xs) == 0 and var(xs) == 1
    y = [1 + x for x in xs]  # first response; the second, Z = 1, is unused by f = a0 - b0
    lam1 = lam0 = F(1)
    # v_a y = y0, v_b y = -y0; Lemma 1 with Y1' = v_a Y(1), Y0' = -v_b Y(0).
    y1p, y0p = y, y
    fs = f_star(lam1, lam0, xs, y1p, y0p)
    assert fs == [1 + x for x in xs]

    def vardm(f):
        return cost(lam1, lam0, y1p, y0p, f)

    increase = vardm([F(0)] * len(xs)) - vardm(fs)
    printed_penalty = var([0 - a for a in fs])
    assert increase == 2
    assert printed_penalty == 1
    assert increase == (1 / lam1 + 1 / lam0) * printed_penalty


def test_constraint_16_counterexample():
    xs = population_examples()
    y = [(1 + x, F(1)) for x in xs]
    mu = (mean([a for a, _ in y]), mean([b for _, b in y]))
    assert mu == (1, 1)
    # f(a, b) = (log a0 - log a1) - (log b0 - log b1); gradient at a = b = mu.
    va = (1 / mu[0], -1 / mu[1])
    vb = (-1 / mu[0], 1 / mu[1])
    # Check the log derivative numerically at the centre.
    mpmath.mp.dps = 30
    d = mpmath.diff(lambda t: mpmath.log(1 + t) - mpmath.log(1), 0)
    assert abs(d - 1) < mpmath.mpf(10) ** -20
    lam1 = lam0 = F(1)
    gamma = lam1 / (lam1 + lam0)
    y1p = [va[0] * a + va[1] * b for a, b in y]  # = X
    y0p = [-(vb[0] * a + vb[1] * b) for a, b in y]  # = X
    fs = f_star(lam1, lam0, xs, y1p, y0p)
    assert fs == list(xs)
    g = [x + 1 for x in xs]
    mu_g = mean(g)
    vg = 1 / mu_g  # d/dd of log d at mu_g
    assert mu_g == 1
    f_adj = [vg * a for a in g]
    assert cost(lam1, lam0, y1p, y0p, f_adj) == cost(lam1, lam0, y1p, y0p, fs)
    lhs16 = vg * mu_g
    rhs16 = (1 - gamma) * (va[0] * mu[0] + va[1] * mu[1]) - gamma * (vb[0] * mu[0] + vb[1] * mu[1])
    assert lhs16 == 1 and rhs16 == 0
