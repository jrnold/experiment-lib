"""Numerical integration for group-sequential boundaries (shared by three Python mirrors).

Mirror of `ExperimentLib/Statistics/Sequential/GroupSequential/`: the canonical statistics are
`Z_k = B(t_k) / sqrt(t_k)` for a standard Brownian motion `B` observed at information times
`t_1 < ... < t_K`, with an optional drift `theta` (`B(t) + theta * t`).

Crossing probabilities are computed by the recursive numerical integration of Armitage,
McPherson and Rowe (1969), in the form of Jennison and Turnbull (2000, ch. 19): the sub-density
of `S_k = B(t_k) + theta t_k` on the continuation region is propagated look by look with
Simpson's rule on a fine grid, and exit probabilities are integrals of normal tails against it.
With the default grid (`GRID` nodes per look) the absolute error is below `1e-8` for the
designs used here; `test_engine_*` in each mirror checks it against closed forms and scipy's
multivariate normal (Genz) integration.
"""

from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np
from scipy import optimize, stats

GRID = 301  # odd: Simpson's rule; 201 nodes already give 1e-9 on the sizes used here
TAIL = 12.0  # truncation of an unbounded continuation region, in standard deviations


def simpson_weights(lo: float, hi: float, m: int = GRID) -> tuple[np.ndarray, np.ndarray]:
    """Nodes and Simpson weights on [lo, hi] with m (odd) nodes."""
    x = np.linspace(lo, hi, m)
    h = (hi - lo) / (m - 1)
    w = np.ones(m)
    w[1:-1:2] = 4.0
    w[2:-1:2] = 2.0
    return x, w * h / 3.0


@dataclass
class Exit:
    """Per-look exit probabilities and the probability of reaching each look."""

    upper: np.ndarray
    lower: np.ndarray
    reach: np.ndarray

    @property
    def total(self) -> float:
        return float(self.upper.sum() + self.lower.sum())

    @property
    def cumulative(self) -> np.ndarray:
        return np.cumsum(self.upper + self.lower)

    @property
    def expected_looks(self) -> float:
        """Expected number of looks performed (a trial stops at its first crossing)."""
        return float(self.reach.sum())


def exit_probs(
    t: np.ndarray,
    upper: np.ndarray,
    lower: np.ndarray | None = None,
    theta: float = 0.0,
    m: int = GRID,
) -> Exit:
    """Exit probabilities for boundaries on the Z scale.

    `upper[k]` and `lower[k]` are boundaries for `Z_k` (`np.inf` / `-np.inf` for none); the
    trial stops at look k if `Z_k >= upper[k]` or `Z_k <= lower[k]`. `lower=None` means a
    one-sided test.
    """
    t = np.asarray(t, dtype=float)
    upper = np.asarray(upper, dtype=float)
    lower = np.full_like(upper, -np.inf) if lower is None else np.asarray(lower, dtype=float)
    k_looks = len(t)
    ub = upper * np.sqrt(t)
    lb = lower * np.sqrt(t)
    up = np.zeros(k_looks)
    lo_exit = np.zeros(k_looks)
    reach = np.zeros(k_looks)
    reach[0] = 1.0
    # look 1
    mean, sd = theta * t[0], math.sqrt(t[0])
    up[0] = stats.norm.sf((ub[0] - mean) / sd) if np.isfinite(ub[0]) else 0.0
    lo_exit[0] = stats.norm.cdf((lb[0] - mean) / sd) if np.isfinite(lb[0]) else 0.0
    a = lb[0] if np.isfinite(lb[0]) else mean - TAIL * sd
    b = ub[0] if np.isfinite(ub[0]) else mean + TAIL * sd
    x, w = simpson_weights(a, b, m)
    f = stats.norm.pdf((x - mean) / sd) / sd
    for k in range(1, k_looks):
        reach[k] = float(np.dot(w, f))
        d = t[k] - t[k - 1]
        sdd = math.sqrt(d)
        drift = theta * d
        if np.isfinite(ub[k]):
            up[k] = float(np.dot(w * f, stats.norm.sf((ub[k] - x - drift) / sdd)))
        if np.isfinite(lb[k]):
            lo_exit[k] = float(np.dot(w * f, stats.norm.cdf((lb[k] - x - drift) / sdd)))
        if k == k_looks - 1:
            break
        mean_k, sd_k = theta * t[k], math.sqrt(t[k])
        a = lb[k] if np.isfinite(lb[k]) else mean_k - TAIL * sd_k
        b = ub[k] if np.isfinite(ub[k]) else mean_k + TAIL * sd_k
        y, wy = simpson_weights(a, b, m)
        kern = stats.norm.pdf((y[:, None] - x[None, :] - drift) / sdd) / sdd
        f = kern @ (w * f)
        x, w = y, wy
    return Exit(up, lo_exit, reach)


def equal_times(k_looks: int) -> np.ndarray:
    return np.arange(1, k_looks + 1) / k_looks


def two_sided_size(t: np.ndarray, c: np.ndarray) -> float:
    return exit_probs(t, c, -c).total


def solve_constant(t: np.ndarray, shape: np.ndarray, alpha: float, two_sided: bool = True) -> float:
    """The constant c with crossing probability alpha for boundaries c * shape."""

    def size(c: float) -> float:
        b = c * shape
        return exit_probs(t, b, -b if two_sided else None).total - alpha

    return optimize.brentq(size, 0.5, 8.0, xtol=1e-12)


def pocock_constant(k_looks: int, alpha: float, two_sided: bool = True) -> float:
    return solve_constant(equal_times(k_looks), np.ones(k_looks), alpha, two_sided)


def obf_shape(k_looks: int) -> np.ndarray:
    return np.sqrt(k_looks / np.arange(1, k_looks + 1))


def obf_constant(k_looks: int, alpha: float, two_sided: bool = True) -> float:
    return solve_constant(equal_times(k_looks), obf_shape(k_looks), alpha, two_sided)


def solve_drift(t: np.ndarray, upper: np.ndarray, lower: np.ndarray | None, power: float) -> float:
    """The drift theta with rejection probability `power`."""
    return optimize.brentq(
        lambda th: exit_probs(t, upper, lower, theta=th).total - power, 0.0, 15.0, xtol=1e-12
    )


def spending_boundaries(
    t: np.ndarray, spend, two_sided: bool = False, cap: float | None = None
) -> np.ndarray:
    """Lan–DeMets boundaries on the Z scale for cumulative spending `spend(t_k)`.

    One-sided by default; `two_sided=True` spends on |Z_k|. `cap` bounds each boundary from
    above (the remedy of Lan & DeMets, Section 3); the spending recursion continues from the
    probability actually spent.
    """
    t = np.asarray(t, dtype=float)
    c = np.zeros(len(t))
    for k in range(len(t)):
        target = spend(t[k])

        def g(x: float, k: int = k) -> float:
            b = np.concatenate([c[:k], [x]])
            e = exit_probs(t[: k + 1], b, -b if two_sided else None)
            return e.total - target

        x = optimize.brentq(g, 0.0, 12.0, xtol=1e-12)
        if cap is not None:
            x = min(x, cap)
        c[k] = x
    return c


def norm_isf(p: float) -> float:
    return float(stats.norm.isf(p))


def sup_abs_bm_exceeds(a: float, terms: int = 200) -> float:
    """P(sup_{0<=t<=1} |W(t)| >= a) by the classical series (Feller, 1971, X.5)."""
    s = 0.0
    for k in range(terms):
        s += (-1) ** k / (2 * k + 1) * math.exp(-((2 * k + 1) ** 2) * math.pi**2 / (8 * a * a))
    return 1.0 - 4.0 / math.pi * s
