# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy"]
# ///
"""Ugander & Yin's paired complete randomization with random tie-breaking (JRN-717).

Two families.

1. **Bowtie family (no ties; every tie rule).** For m >= 1, gadget t = 0, ..., m-1 is two
   cliques of s_t + 1 units sharing one unit c_t ("bowtie"), s_t = 2m + 2t. A coin component
   has blobs u, v, w of x, 2x, x units (x = 4m), with u ∪ v and v ∪ w cliques; a sink is one
   isolated unit. Under 1-hop-max a gadget is one cluster of 2s+1 units when c_t has the top
   draw (prob 1/(2s+1)); otherwise the side A' or B' holding the top draw forms a cluster with
   c_t (s+1 units) and the other side is a cluster of s units. The coin is one cluster (4x)
   when v has the top draw (prob 1/2) and clusters of 3x and x otherwise.

   No two clusters ever have the same size, so the tie rule never applies. The two clusters of
   a split gadget have sizes s_t + 1 and s_t, and no other cluster has either size, so they are
   adjacent in the size order. They are paired with each other iff the number of clusters
   above them is even. That number is (coin clusters) + (one-cluster gadgets) + 2 (split
   gadgets with larger s), so its parity W is the same for every gadget, and because the coin
   is fair and independent of the gadgets, W is a fair coin independent of every gadget's
   state. A unit on the side that does not hold the top draw sees both clusters, so it is
   exposed with conditional probability 0 (W even) or 1/4 (W odd).

   With y = 1 on every non-center gadget unit and 0 elsewhere, by the law of total variance
   Var Ŷ >= Var E[Ŷ | W] = D^2/4, D = (4/n) Σ_t s_t^2/(5 s_t + 4), which tends to 1/25,
   while Theorem 4.6's bound (Ȳ²/n²) Σ_i |B₄(i)|/π_i is O(1/m) = O(n^{-1/2}).
   `bowtie_exact` computes both exactly in rationals; `bowtie_brute` simulates the actual
   graph (1-hop-max on unit draws, sort, random or index ties, pairs, fair coin) and checks
   the exposure probabilities and the conditional means given W.

2. **The four-unit family with random ties (bounded degree).** m copies of a - c - {b1, b2}
   (finding 3a). With ties broken uniformly at random, `four_unit_exact_pi` computes the exact
   exposure probabilities (multinomial over component states and the probability that a
   component's two equal clusters are paired), and `four_unit_mc` estimates n Var Ŷ by
   simulation against n times Theorem 4.6's bound.

Usage: uv run experiments/ugander_yin_paired_random_ties.py [bowtie|brute|four]
"""

import argparse
from fractions import Fraction as F
from math import comb, prod

import numpy as np

# ----------------------------------------------------------------------------------------------
# 1. Bowtie family: exact formulas


def bowtie_s(m: int) -> list[int]:
    return [2 * m + 2 * t for t in range(m)]


def bowtie_n(m: int) -> int:
    return sum(2 * s + 1 for s in bowtie_s(m)) + 4 * (4 * m) + 1


def bowtie_exact(m: int) -> dict:
    """Exact exposure probabilities, the lower bound D²/4 and Theorem 4.6's bound."""
    ss = bowtie_s(m)
    x = 4 * m
    n = bowtie_n(m)
    # side units (A' or B'): C-state 1/2, own side holds top 1/2, other side (1/4) 1[W odd]
    pi_side = {s: F(5 * s + 4, 8 * (2 * s + 1)) for s in ss}
    # center: C-state 1/2, split (1/4) 1[W odd]
    pi_c = {s: F(s + 2, 4 * (2 * s + 1)) for s in ss}
    # coin: the clusters u (x) and v ∪ w (3x) are paired iff no one-cluster gadget sits between
    p_nc0 = prod(F(2 * s, 2 * s + 1) for s in ss)  # P(no gadget is one cluster)
    pi_u = F(1, 4) + F(1, 8) + F(1, 4) * F(1, 4) * (1 - p_nc0)
    pi_v = F(1, 4) + F(1, 2) * F(1, 4) * (1 - p_nc0)
    pi_sink = F(1, 2)
    # Theorem 4.6's right side, Ȳ = 1, |B₄(i)| = size of i's component
    rhs = sum(2 * s * (2 * s + 1) / pi_side[s] + (2 * s + 1) / pi_c[s] for s in ss)
    rhs += 2 * x * (4 * x) / pi_u + 2 * x * (4 * x) / pi_v + 1 / pi_sink
    rhs /= n * n
    # E[Ŷ | W = 1] − E[Ŷ | W = 0]
    d = F(4, n) * sum(F(s * s, 5 * s + 4) for s in ss)
    lb = d * d / 4
    dmax = max(max(2 * s for s in ss), 4 * x - 1)
    return {"m": m, "n": n, "pi_side": pi_side, "pi_c": pi_c, "pi_u": pi_u, "pi_v": pi_v, "d": d, "lb": lb, "rhs": rhs,
                "dmax": dmax}


def bowtie_crossing(lo: int = 1, hi: int = 1000) -> int:
    """Smallest m with D²/4 > Theorem 4.6's bound (the inequality persists beyond it)."""
    for m in range(lo, hi):
        r = bowtie_exact(m)
        if r["lb"] > r["rhs"]:
            return m
    raise ValueError("no crossing")


# ----------------------------------------------------------------------------------------------
# 1b. Bowtie family: brute-force simulation of the actual design


def bowtie_graph(m: int):
    """Adjacency lists (closed neighborhoods) and unit roles of the bowtie family."""
    nb: list[list[int]] = []
    role: list[tuple] = []  # ("side", t) / ("c", t) / ("u"|"v"|"w",) / ("sink",)

    def add(r):
        role.append(r)
        nb.append([])
        return len(role) - 1

    def clique(units):
        for a in units:
            for b in units:
                if b not in nb[a]:
                    nb[a].append(b)

    for t, s in enumerate(bowtie_s(m)):
        c = add(("c", t))
        a_side = [add(("side", t)) for _ in range(s)]
        b_side = [add(("side", t)) for _ in range(s)]
        clique([c, *a_side])
        clique([c, *b_side])
    x = 4 * m
    u = [add(("u",)) for _ in range(x)]
    v = [add(("v",)) for _ in range(2 * x)]
    w = [add(("w",)) for _ in range(x)]
    clique(u + v)
    clique(v + w)
    sink = add(("sink",))
    clique([sink])
    return [np.array(sorted(a)) for a in nb], role


def assign_paired(label: np.ndarray, tie: str, rng: np.random.Generator) -> np.ndarray:
    """Paired complete randomization of the clusters given by `label`; returns treated units."""
    labs, inv, size = np.unique(label, return_inverse=True, return_counts=True)
    k = labs.size
    key = rng.permutation(k) if tie == "random" else labs
    order = np.lexsort((key, -size))
    arm = np.empty(k, dtype=bool)
    npair = k // 2
    coin = rng.random(npair) < 0.5
    arm[0 : 2 * npair : 2] = coin
    arm[1 : 2 * npair : 2] = ~coin
    if k % 2:
        arm[-1] = rng.random() < 0.5
    treated = np.empty(k, dtype=bool)
    treated[order] = arm
    return treated[inv]


def bowtie_brute(m: int, reps: int, tie: str, seed: int) -> None:
    nb, role = bowtie_graph(m)
    n = len(role)
    assert n == bowtie_n(m)
    rng = np.random.default_rng(seed)
    ex = bowtie_exact(m)
    ss = bowtie_s(m)
    side = np.array([r[0] == "side" for r in role])
    side_t = np.array([r[1] if r[0] == "side" else -1 for r in role])
    cent = np.array([r[0] == "c" for r in role])
    # W is read off the clustering: parity of the number of clusters above size 4m - 1
    hits = np.zeros(n)
    hits_w = {0: np.zeros(n), 1: np.zeros(n)}
    cnt_w = {0: 0, 1: 0}
    for _ in range(reps):
        xdraw = rng.random(n)
        label = np.array([nbr[np.argmax(xdraw[nbr])] for nbr in nb])
        z = assign_paired(label, tie, rng)
        exposed = np.array([z[nbr].all() for nbr in nb])
        _, csize = np.unique(label, return_counts=True)
        w = int(np.sum(csize > 4 * m - 1) % 2)
        hits += exposed
        hits_w[w] += exposed
        cnt_w[w] += 1
    print(f"bowtie brute force: m={m} n={n} reps={reps} tie={tie}  P(W=1)={cnt_w[1] / reps:.4f}")
    for t, s in enumerate(ss):
        sel = side & (side_t == t)
        emp = hits[sel].mean() / reps
        e1 = hits_w[1][sel].mean() / max(cnt_w[1], 1)
        e0 = hits_w[0][sel].mean() / max(cnt_w[0], 1)
        p1 = F(s + 1, 2 * (2 * s + 1)) + F(s, 2 * s + 1) / 4
        p0 = F(s + 1, 2 * (2 * s + 1))
        print(f"  s={s:3d} side: π̂={emp:.4f} (exact {float(ex['pi_side'][s]):.4f})  "
              f"E[u|W=1]≈{e1:.4f} ({float(p1):.4f})  E[u|W=0]≈{e0:.4f} ({float(p0):.4f})")
    emp_c = hits[cent].mean() / reps
    print(f"  centers (pooled): π̂={emp_c:.4f}; exact by s: "
          + ", ".join(f"{float(ex['pi_c'][s]):.4f}" for s in ss))


# ----------------------------------------------------------------------------------------------
# 2. Four-unit family with random ties


def pair_prob(block: int, offset_odd: bool) -> F:
    """P(two given clusters of a block of `block` equal clusters in uniform random order are
    paired with each other), the block starting after an even/odd number of clusters."""
    if block < 2:
        return F(0)
    # pairs are global positions (2k - 1, 2k); after an odd offset the block's first cluster
    # pairs with the cluster before it
    pairs_inside = (block - 1) // 2 if offset_odd else block // 2
    return F(pairs_inside, comb(block, 2))


def four_unit_states(m: int):
    """Yield (weight, n_C, n_B, n_A) with weight = P(counts)."""
    den = 4**m
    for na in range(m + 1):
        for nb in range(m - na + 1):
            nc = m - na - nb
            yield F(comb(m, na) * comb(m - na, nb) * 2**nb, den), nc, nb, na


def four_unit_u(nc: int, nb: int, na: int):
    """Conditional exposure probabilities given the counts, ties uniformly at random.

    Sizes: C-top 4; B-top 3 and 1; A-top 2 and 2. Sorted blocks: 4 (nc), 3 (nb), 2 (2 na),
    1 (nb). A B-top component's 3- and 1-cluster are adjacent only when na = 0, its 3-cluster
    is last of its block and its 1-cluster first of its block (prob 1/nb²), and then paired
    iff nc + nb - 1 is even."""
    pa = pair_prob(2 * na, (nc + nb) % 2 == 1)
    pb = F(0)
    if na == 0 and nb >= 1 and (nc + nb - 1) % 2 == 0:
        pb = F(1, nb * nb)
    uc = {"C": F(1, 2), "B": F(1, 4) * (1 - pb), "A": F(1, 4) * (1 - pa)}
    ub = {"C": F(1, 2), "B": F(1, 2), "A": F(1, 4) * (1 - pa)}
    ua = {"C": F(1, 2), "B": F(1, 4) * (1 - pb), "A": F(1, 2)}
    return uc, ub, ua


def four_unit_exact_pi(m: int):
    pc = pb = pa = F(0)
    for w, nc, nb, na in four_unit_states(m):
        uc, ub, ua = four_unit_u(nc, nb, na)
        tot = {"C": nc, "B": nb, "A": na}
        pc += w * sum(tot[s] * uc[s] for s in tot) / m
        pb += w * sum(tot[s] * ub[s] for s in tot) / m
        pa += w * sum(tot[s] * ua[s] for s in tot) / m
    return pc, pb, pa


def four_unit_mc(m: int, reps: int, seed: int) -> tuple[float, float, float, float]:
    """Monte Carlo n Var Ŷ (treated arm, y = 1 at c, b1, b2), ties uniformly at random,
    with exact π; returns (mean of Ŷ, which should be 3/4, n Var Ŷ, its standard error,
    n × Theorem 4.6's bound)."""
    rng = np.random.default_rng(seed)
    pc, pb, pa = (float(v) for v in four_unit_exact_pi(m))
    n = 4 * m
    comp = np.arange(m)
    est = np.empty(reps)
    for r in range(reps):
        uu = rng.random(m)
        state = np.where(uu < 0.25, 0, np.where(uu < 0.5, 2, 1))  # 0 C, 1 B, 2 A
        # clusters: (size, comp, members bitmask over a=1, c=2, b1=4, b2=8)
        kc, kb, ka = comp[state == 0], comp[state == 1], comp[state == 2]
        size = np.concatenate([np.full(kc.size, 4), np.full(kb.size, 3), np.full(kb.size, 1),
                               np.full(2 * ka.size, 2)])
        cc = np.concatenate([kc, kb, kb, ka, ka])
        mem = np.concatenate([np.full(kc.size, 15), np.full(kb.size, 14), np.full(kb.size, 1),
                              np.full(ka.size, 3), np.full(ka.size, 12)])
        kk = size.size
        order = np.lexsort((rng.permutation(kk), -size))
        arm = np.empty(kk, dtype=bool)
        npair = kk // 2
        coin = rng.random(npair) < 0.5
        arm[0 : 2 * npair : 2] = coin
        arm[1 : 2 * npair : 2] = ~coin
        if kk % 2:
            arm[-1] = rng.random() < 0.5
        treated = np.empty(kk, dtype=bool)
        treated[order] = arm
        untreated_mask = np.zeros(m, dtype=int)
        np.bitwise_or.at(untreated_mask, cc[~treated], mem[~treated])
        # closed neighborhoods: a {a, c}, c all, b {c, b1, b2}
        ec = untreated_mask == 0
        eb = (untreated_mask & 14) == 0
        est[r] = (ec.sum() / pc + 2 * eb.sum() / pb) / n
    v = est.var(ddof=1)
    # standard error of the sample variance (normal-theory approximation)
    se = v * np.sqrt(2 / (reps - 1))
    bound = (4 * m / n**2) * (1 / pc + 2 / pb + 1 / pa)  # (1/n²) Σ_i |B₄(i)|/π_i
    return est.mean(), n * v, n * se, n * bound


# ----------------------------------------------------------------------------------------------


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("part", choices=["bowtie", "brute", "four"])
    p.add_argument("--m", type=int, nargs="+")
    p.add_argument("--reps", type=int, default=20000)
    p.add_argument("--tie", choices=["random", "index"], default="random")
    p.add_argument("--seed", type=int, default=1)
    a = p.parse_args()
    if a.part == "bowtie":
        for m in a.m or [1, 5, 10, 20, 50, 100, 200]:
            r = bowtie_exact(m)
            flag = "VIOLATED" if r["lb"] > r["rhs"] else ""
            print(f"m={m:4d} n={r['n']:7d} d_max={r['dmax']:5d}  Var Ŷ ≥ {float(r['lb']):.5f}  "
                  f"Thm 4.6 bound {float(r['rhs']):.5f}  {flag}")
        print(f"first m with Var Ŷ ≥ D²/4 > bound: {bowtie_crossing()}")
    elif a.part == "brute":
        for m in a.m or [2]:
            bowtie_brute(m, a.reps, a.tie, a.seed)
    else:
        for m in a.m or [10, 100, 400, 1600]:
            mean, nv, se, nb = four_unit_mc(m, a.reps, a.seed)
            print(f"m={m:4d} n={4 * m:5d}  E Ŷ ≈ {mean:.4f} (3/4)  n·Var Ŷ ≈ {nv:.3f} ± {se:.3f}  "
                  f"n·(Thm 4.6 bound) = {nb:.3f}")


if __name__ == "__main__":
    main()
