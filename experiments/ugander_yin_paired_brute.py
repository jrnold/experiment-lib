# /// script
# requires-python = ">=3.11"
# ///
"""Brute-force mirror of `Papers/UganderYin/UganderYinPairedParity.lean` for small m.

Enumerates every ranking of the 4m units (uniform, so 1-hop-max is exact) and every coin
assignment of the paired design (size-sorted clusters, ties by label index 4k + j, one fair coin
per pair, a fair coin for an odd cluster out), in exact rationals. Responses are the Lean
theorem's: y = 1 at b1, b2 and 0 at a, c. Checks, for the treated and control arms:

- pi_b equals the Lean closed form 13/32 + rho/16, rho = (-1/2)^m;
- Var(Y-hat) >= (covB/pi_b)^2 with covB = 1/64 - 9 rho/64 + rho^2/32 (`var_hatY_ge_exact`),
  and >= 1/4000 (`var_hatY_ge`);
- every pi_i >= 1/8 (`expProb_ge`).

Exits nonzero if a check fails. `--m 1 2` takes a few seconds; m = 3 is too large.
"""

import argparse
import sys
from fractions import Fraction as F
from itertools import permutations, product

NBR = {0: (0, 1), 1: (0, 1, 2, 3), 2: (1, 2, 3), 3: (1, 2, 3)}  # a=0, c=1, b1=2, b2=3


def run(m: int, arm: bool) -> bool:
    n = 4 * m
    nbhd = [[4 * (u // 4) + j for j in NBR[u % 4]] for u in range(n)]
    rows = []  # (weight, exposure tuple)
    perms = list(permutations(range(n)))
    wperm = F(1, len(perms))
    for rank in perms:  # rank[u] = draw of unit u; larger wins
        lab = [max(nbhd[u], key=lambda v: rank[v]) for u in range(n)]
        labels = sorted(set(lab))
        size = {lb: lab.count(lb) for lb in labels}
        order = sorted(labels, key=lambda lb: (-size[lb], lb))
        npair, odd = divmod(len(order), 2)
        for coins in product((False, True), repeat=npair + odd):
            treated = {}
            for t in range(npair):
                treated[order[2 * t]] = coins[t]
                treated[order[2 * t + 1]] = not coins[t]
            if odd:
                treated[order[-1]] = coins[-1]
            expo = tuple(all(treated[lab[v]] == arm for v in nbhd[u]) for u in range(n))
            rows.append((wperm * F(1, 2 ** (npair + odd)), expo))
    pi = [sum(w for w, e in rows if e[u]) for u in range(n)]
    b = [u for u in range(n) if u % 4 in (2, 3)]
    est = [(w, sum((F(1) / pi[u] for u in b if e[u]), F(0)) / n) for w, e in rows]
    mean = sum(w * v for w, v in est)
    var = sum(w * (v - mean) ** 2 for w, v in est)
    rho = F(-1, 2) ** m
    pib = F(13, 32) + rho / 16
    covb = F(1, 64) - 9 * rho / 64 + rho**2 / 32
    lb = (covb / pib) ** 2
    checks = {"pi_b": all(pi[u] == pib for u in b), "exact": var >= lb,
              "1/4000": var >= F(1, 4000), "min_pi": min(pi) >= F(1, 8),
              "unbiased": mean == F(len(b), n)}
    ok = all(checks.values())
    if not ok:
        print("  failed:", [k for k, v in checks.items() if not v], "mean", mean)
    print(f"m={m} arm={'T' if arm else 'C'}  pi_b={pi[2]} (Lean {pib})  Var={float(var):.6f}"
          f"  bound={float(lb):.6f}  min pi={min(pi)}  {'ok' if ok else 'FAIL'}")
    return ok


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--m", type=int, nargs="+", default=[1, 2])
    a = p.parse_args()
    ok = all(run(m, arm) for m in a.m for arm in (True, False))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
