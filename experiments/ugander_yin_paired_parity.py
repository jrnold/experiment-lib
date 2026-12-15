# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy"]
# ///
"""Does the HT variance vanish under Ugander & Yin's paired complete randomization?

Graph: m copies of the 4-unit component a - c - {b1, b2} (c adjacent to all, b1 - b2).
Under 1-hop-max the component is
  - one cluster of 4 (top draw at c, prob 1/4),
  - clusters {b1, b2, c} and {a} of sizes 3, 1 (top at b1 or b2, prob 1/2),
  - clusters {a, c} and {b1, b2}, both of size 2 (top at a, prob 1/4).
The paired design sorts clusters by size (descending), breaks ties by label index
(a stable sort), pairs consecutive clusters and sends one of each pair to treatment.
The size-2 clusters form one contiguous block, ordered by component, so every
component with top at a has its two clusters paired with each other exactly when
the number of clusters before the block (k_C + k_B) is even: one parity bit shared
by all of them. The center c is exposed to treatment only if both are treated.

Prints Var(T)/m and Var(T)/m^2 for T = number of exposed centers. Under any design
with Lemma B.6, Var(T)/m stays bounded; here Var(T)/m^2 tends to 1/1024.
Option --tie random breaks ties uniformly at random instead.
"""

import argparse

import numpy as np


def simulate(m: int, reps: int, tie: str, rng: np.random.Generator) -> np.ndarray:
    counts = np.empty(reps)
    comp = np.arange(m)
    for r in range(reps):
        u = rng.random(m)
        state = np.where(u < 0.25, 0, np.where(u < 0.5, 2, 1))  # 0: C-top, 1: B-top, 2: A-top
        # clusters: (size, key, component)
        sizes, keys, comps = [], [], []
        one = comp[state == 0]
        sizes.append(np.full(one.size, 4)); keys.append(4 * one + 1); comps.append(one)
        bt = comp[state == 1]
        sizes += [np.full(bt.size, 3), np.full(bt.size, 1)]
        keys += [4 * bt + 2, 4 * bt + 0]; comps += [bt, bt]
        at = comp[state == 2]
        sizes += [np.full(at.size, 2), np.full(at.size, 2)]
        keys += [4 * at + 0, 4 * at + 1]; comps += [at, at]
        size = np.concatenate(sizes); key = np.concatenate(keys); cc = np.concatenate(comps)
        if tie == "random":
            key = rng.permutation(key.size)
        order = np.lexsort((key, -size))
        k = order.size
        arm = np.empty(k, dtype=bool)
        npair = k // 2
        coin = rng.random(npair) < 0.5
        arm[0 : 2 * npair : 2] = coin
        arm[1 : 2 * npair : 2] = ~coin
        if k % 2:
            arm[-1] = rng.random() < 0.5
        treated = np.zeros(k, dtype=bool)
        treated[order] = arm
        # center exposed to treatment iff every cluster of its component is treated
        untreated = np.bincount(cc[~treated], minlength=m)
        counts[r] = np.sum(untreated == 0)
    return counts


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--m", type=int, nargs="+", default=[100, 1000, 10000])
    p.add_argument("--reps", type=int, default=4000)
    p.add_argument("--tie", choices=["index", "random"], default="index")
    p.add_argument("--seed", type=int, default=1)
    a = p.parse_args()
    rng = np.random.default_rng(a.seed)
    print(f"tie={a.tie}  (1/1024 = {1 / 1024:.6f})")
    for m in a.m:
        t = simulate(m, a.reps, a.tie, rng)
        v = t.var(ddof=1)
        print(f"m={m:6d}  E[T]/m={t.mean() / m:.4f}  Var(T)/m={v / m:.4f}  Var(T)/m^2={v / m**2:.6f}")


if __name__ == "__main__":
    main()
