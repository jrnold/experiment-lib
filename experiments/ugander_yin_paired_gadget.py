# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy"]
# ///
"""Ugander & Yin's paired design: Theorems 4.7-4.9(i) at bounded kappa (JRN-717, finding 3d).

Gadget (x, h): units z, J (g = 2x + h units, a clique), P (h units, no edges inside). z is joined
to every unit of P and to x units of J (J1); each p in P is joined to a random quarter of J.
When z has the top draw and J's top draw beats P's, the gadget has exactly two clusters, sizes
x + h + 1 and x + h, and every unit of J sees both. Otherwise no cluster of the gadget has a size
in the window [x0 + h, 1.05 x0 + h + 1], unless some p beats all of J and so does z.

  gadget : one gadget, many rankings: the structure above and g * E[2^-|S_j|] by event.
  whole  : whole graphs (gadgets, coin, spacer cliques): exposure in active gadgets given W, and
           the shift E[Y|W=1] - E[Y|W=0], which is far below its limit at sizes that can be run.
  limit  : the term of g pi_j that the proof shows vanishes, by an exact recursion, and the lower
           bound on the limiting shift that it leaves.

Usage: uv run experiments/ugander_yin_paired_gadget.py [gadget|whole|limit] [--x0 X] [--h H]
       [--mult M] [--reps R] [--seed S]
"""

import argparse

import numpy as np


def gadget(x: int, h: int, rng: np.random.Generator) -> np.ndarray:
    """Closed-neighbourhood matrix; unit 0 is z, then J (J1 first), then P."""
    g = 2 * x + h
    n = 1 + g + h
    a = np.eye(n, dtype=bool)
    j, p = slice(1, 1 + g), slice(1 + g, n)
    a[j, j] = True
    a[0, 1 : 1 + x] = a[1 : 1 + x, 0] = True
    a[0, p] = a[p, 0] = True
    for q in range(1 + g, n):
        s = 1 + rng.choice(g, size=round(g / 4), replace=False)
        a[q, s] = a[s, q] = True
    return a


def labels(a: np.ndarray, rng: np.random.Generator, reps: int) -> tuple[np.ndarray, np.ndarray]:
    """1-hop-max labels for `reps` rankings, and the ranks."""
    n = a.shape[0]
    r = np.argsort(rng.random((reps, n)), axis=1).argsort(axis=1) + 1
    best = np.empty((reps, n), dtype=np.int64)
    for u in range(n):
        best[:, u] = r[:, a[u]].max(axis=1)
    order = np.argsort(r, axis=1)
    return np.take_along_axis(order, best - 1, axis=1), r


def seen(a: np.ndarray, lab: np.ndarray, g: int) -> list[np.ndarray]:
    """For each unit of J, the labels of the clusters its closed neighbourhood meets."""
    return [np.unique(lab[a[1 + j]]) for j in range(g)]


def active(r: np.ndarray, g: int) -> np.ndarray:
    top_j, top_p = r[:, 1 : 1 + g].max(axis=1), r[:, 1 + g :].max(axis=1)
    return (r[:, 0] > top_j) & (top_j > top_p)


def run_gadget(x0: int, h: int, reps: int, seed: int) -> None:
    rng = np.random.default_rng(seed)
    x, g = x0, 2 * x0 + h
    a = gadget(x, h, rng)
    lo, hi = x0 + h, int(1.05 * x0) + h + 1
    acc = {"a_j = 1": 0.0, "active": 0.0, "other": 0.0}
    n_act = n_b = stray_b = stray_other = bad = 0
    for _ in range(max(1, reps // 1000)):
        lab, r = labels(a, rng, 1000)
        act = active(r, g)
        ev_b = (r[:, 0] > r[:, 1 : 1 + g].max(axis=1)) & ~act
        for k in range(1000):
            size = np.bincount(lab[k])
            size = size[size > 0]
            in_win = int(((size >= lo) & (size <= hi)).sum())
            hit = np.zeros((g, a.shape[0]), dtype=bool)
            nb = a[1 : 1 + g]
            rows, cols = np.nonzero(nb)
            hit[rows, lab[k][cols]] = True
            cnt = hit.sum(axis=1)
            u = 0.5 ** cnt
            if act[k]:
                n_act += 1
                bad += sorted(size) != [x + h, x + h + 1] or (cnt != 2).any()
                acc["active"] += u.sum()
            else:
                acc["a_j = 1"] += u[cnt == 1].sum()
                acc["other"] += u[cnt > 1].sum()
                if ev_b[k]:
                    n_b += 1
                    stray_b += in_win > 0
                else:
                    stray_other += in_win > 0
    tot = max(1, reps // 1000) * 1000
    print(f"gadget x={x} h={h} g={g} rankings={tot}: active {n_act} (expect {tot * g / ((1 + g + h) * (g + h)):.0f}), "
          f"active but not two clusters of sizes x+h, x+h+1: {bad}")
    print(f"  event B (z and some p beat J): {n_b}, with a window cluster {stray_b}; "
          f"window clusters in every other ranking: {stray_other}")
    print("  g E[2^-a_j], mean over J: " + ", ".join(f"{k} {v / tot:.3f}" for k, v in acc.items())
          + f", total {sum(acc.values()) / tot:.3f} (proof: 0.5, 0.25, <= 1, <= 1.75)")


def run_whole(x0: int, h: int, mult: float, reps: int, seed: int) -> None:
    """Simulate the design; v_j = 2^-a_j 1[no two clusters of S_j are paired]."""
    rng = np.random.default_rng(seed)
    xs = np.arange(x0, int(1.05 * x0) + 1, 2)
    m = int(mult * 2 * x0)
    gs = [gadget(int(xs[t % xs.size]), h, rng) for t in range(m)]
    spacers = np.repeat(np.arange(1, h + 3), 2)
    n = sum(b.shape[0] for b in gs) + 8 * x0 + int(spacers.sum())
    nj = np.array([2 * int(xs[t % xs.size]) + h for t in range(m)])
    hi = int(1.05 * x0) + h + 1
    tot_v = {0: [], 1: []}
    labs, acts = [], []
    for t, b in enumerate(gs):
        lab, r = labels(b, rng, reps)
        labs.append(lab)
        acts.append(active(r, nj[t]))
    act_v = {0: [], 1: []}
    skipped = 0
    for k in range(reps):
        sizes, offs, cum = [], [], 0
        idx = []
        for t in range(m):
            u, inv, s = np.unique(labs[t][k], return_inverse=True, return_counts=True)
            idx.append(inv)
            sizes.append(s)
            offs.append(cum)
            cum += u.size
        coin = [8 * x0] if rng.random() < 0.5 else [6 * x0, 2 * x0]
        size = np.concatenate([*sizes, coin, spacers])
        above = int((size > hi).sum()) % 2
        order = np.lexsort((rng.permutation(size.size), -size))
        slot = np.empty(size.size, dtype=np.int64)
        slot[order] = np.arange(size.size)
        partner = np.where(slot % 2 == 0, slot + 1, slot - 1)
        tv = 0.0
        for t in range(m):
            b, inv = gs[t][1 : 1 + nj[t]], idx[t]
            c = sizes[t].size
            hit = np.zeros((nj[t], c), dtype=bool)
            rows, cols = np.nonzero(b)
            hit[rows, inv[cols]] = True
            sl = slot[offs[t] : offs[t] + c]
            pr = partner[offs[t] : offs[t] + c]
            v = 0.5 ** hit.sum(axis=1)
            for c1 in range(c):
                w = np.nonzero(sl == pr[c1])[0]
                if w.size:
                    v[hit[:, c1] & hit[:, w[0]]] = 0
            tv += v.sum()
            if acts[t][k]:
                # clean: no other cluster shares the window sizes, and every other cluster
                # between this window and the top of the window range comes in active pairs
                top = int(sizes[t].max())
                same = int(((size == top) | (size == top - 1)).sum())
                others = sum(int(((sizes[q] > top) & (sizes[q] <= hi)).sum())
                             for q in range(m) if not acts[q][k])
                if same == 2 and others == 0:
                    act_v[above].append((v.min(), v.max()))
                else:
                    skipped += 1
        tot_v[above].append(tv)
    for w in (0, 1):
        arr = np.array(act_v[w])
        print(f"active gadgets, no tie and no stray, W={w}: {len(arr)} seen, "
              f"v_j between {arr[:, 0].min()} and {arr[:, 1].max()} (claim: {w / 4})")
    print(f"active gadgets with a tie or a stray cluster above: {skipped}")
    allv = np.concatenate([tot_v[0], tot_v[1]])
    pi = allv.mean() / nj.sum()  # pooled exposure probability of a unit of J
    e = {w: np.array(tot_v[w]) / (n * pi) for w in (0, 1)}
    d = e[1].mean() - e[0].mean()
    se = np.sqrt(e[1].var(ddof=1) / e[1].size + e[0].var(ddof=1) / e[0].size)
    print(f"whole x0={x0} h={h} gadgets={m} n={n} (|J| share {nj.sum() / n:.3f}) reps={reps}: "
          f"mean active {mult:.1f}, g pi={pi * nj.mean():.3f}, D = {d:.3f} +- {se:.3f}, "
          f"D^2/4 = {d * d / 4:.5f}")


def run_limit() -> None:
    """T = g E[2^-a_j | z and j are not near the top], ignoring the p's that beat J's top units.

    After J's top unit, each further unit of J covers each uncovered p of P_j with probability
    1/4 and adds one cluster iff it covers any: f(R) = E 2^-(clusters added) satisfies
    f(R) (1 - (3/4)^R) = (1/2) sum_{b >= 1} Bin(b; R, 1/4) f(R - b).
    """
    from math import lgamma, log

    top = 6000
    lf = np.array([lgamma(k + 1) for k in range(top + 1)])

    def binom(r: int, q: float) -> np.ndarray:
        b = np.arange(r + 1)
        return np.exp(lf[r] - lf[b] - lf[r - b] + b * log(q) + (r - b) * log(1 - q))

    f = np.ones(top + 1)
    for r in range(1, top + 1):
        pb = binom(r, 0.25)
        f[r] = 0.5 * (pb[1:] * f[r - 1 :: -1]).sum() / (1 - pb[0])
    for expo in (0.5, 0.6):
        for g in (10**4, 10**5, 10**6, 10**7):
            h = round(g**expo)
            if h > 4 * top:
                continue
            pb = binom(min(h, top), 0.25 * 0.75) if h <= top else None
            if pb is None:
                continue
            t = g * 0.5 * float((pb * f[: h + 1]).sum())
            d = 0.25 / (1.75 + t)
            print(f"|P| = g^{expo}: g={g:>9} |P|={h:>5} T={t:8.3f}  "
                  f"(1/4)/(7/4 + T) = {d:.4f}  (limit 1/7 = {1 / 7:.4f})")
    r = np.array([500, 1000, 2000, 4000])
    print("local exponent of f:", np.diff(np.log(f[r])) / log(2), "theory",
          -log(2) / log(4 / 3))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("part", choices=["gadget", "whole", "limit"])
    p.add_argument("--x0", type=int, default=100)
    p.add_argument("--h", type=int, default=40)
    p.add_argument("--mult", type=float, default=2.0)
    p.add_argument("--reps", type=int, default=10000)
    p.add_argument("--seed", type=int, default=1)
    q = p.parse_args()
    if q.part == "gadget":
        run_gadget(q.x0, q.h, q.reps, q.seed)
    elif q.part == "limit":
        run_limit()
    else:
        run_whole(q.x0, q.h, q.mult, q.reps, q.seed)
