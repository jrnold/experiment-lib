# /// script
# requires-python = ">=3.11"
# ///
"""Exact lower bound on Var(Ŷ) for the parity family, against Theorem 4.6's bound.

Same family and design as `ugander_yin_paired_parity.py`: m copies of a - c - {b1, b2},
paired complete randomization with ties broken by label index, treated arm.
Responses: y = 1 at c, b1, b2 and 0 at a (so Ybar = 1); with `--responses b`, y = 1 at b1, b2
only, as in `Papers/UganderYin/UganderYinPairedParity.lean`.

Given the vector σ of component states, the conditional exposure probabilities
u_i(σ) = P[E_i | σ] depend only on the counts (n_C, n_B, n_A) of components whose top
draw is at c, at b1 or b2, and at a:
  C-top:  u_c = u_b = 1/2                     (one cluster)
  B-top:  u_b = 1/2; u_c = 1/4, or 0 if its two clusters are paired with each other,
          which happens only when n_A = 0, n_B = 1 and n_C is even
  A-top:  u_c = u_b = 1/4 if n_C + n_B is odd, else 0
  a:      unused (y_a = 0), but π_a enters Theorem 4.6's bound:
          C-top 1/2; B-top 1/4 (0 in the same edge case); A-top 1/2.
By the law of total variance, Var(Ŷ) ≥ Var(E[Ŷ | σ]) = Var(Z),
Z = (1/n) Σ_i y_i u_i(σ) / π_i. This computes Var(Z) and the bound
(1/n²) Σ_i |B₄(i)| / π_i, with |B₄(i)| = 4, exactly in rationals.
"""

import argparse
from fractions import Fraction as F
from math import comb


def counts(m: int):
    """Yield (weight, n_C, n_B, n_A) with weight = P(counts), exact."""
    den = 4**m
    for na in range(m + 1):
        for nb in range(m - na + 1):
            nc = m - na - nb
            w = comb(m, na) * comb(m - na, nb) * 2**nb
            yield F(w, den), nc, nb, na


def u_vals(nc: int, nb: int, na: int):
    """Per-component conditional probabilities (u_c, u_b, u_a) by state."""
    edge = na == 0 and nb == 1 and nc % 2 == 0
    odd = (nc + nb) % 2 == 1
    uc = {"C": F(1, 2), "B": F(0) if edge else F(1, 4), "A": F(1, 4) if odd else F(0)}
    ub = {"C": F(1, 2), "B": F(1, 2), "A": F(1, 4) if odd else F(0)}
    ua = {"C": F(1, 2), "B": F(0) if edge else F(1, 4), "A": F(1, 2)}
    return uc, ub, ua


def analyze(m: int, responses: str = "cb"):
    n = 4 * m
    tab = list(counts(m))
    # marginal exposure probabilities (same for every component by symmetry)
    pc = pb = pa = F(0)
    for w, nc, nb, na in tab:
        uc, ub, ua = u_vals(nc, nb, na)
        tot = {"C": nc, "B": nb, "A": na}
        pc += w * sum(tot[s] * uc[s] for s in tot) / m
        pb += w * sum(tot[s] * ub[s] for s in tot) / m
        pa += w * sum(tot[s] * ua[s] for s in tot) / m
    ez = ez2 = F(0)
    for w, nc, nb, na in tab:
        uc, ub, ua = u_vals(nc, nb, na)
        tot = {"C": nc, "B": nb, "A": na}
        wc = 1 if responses == "cb" else 0
        z = sum(tot[s] * (wc * uc[s] / pc + 2 * ub[s] / pb) for s in tot) / n
        ez += w * z
        ez2 += w * z * z
    var_lb = ez2 - ez * ez
    bound = F(4 * m, n * n) * (1 / pc + 2 / pb + 1 / pa)
    return pc, pb, pa, ez, var_lb, bound


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--m", type=int, nargs="+", default=[10, 50, 100, 200, 300, 400, 500])
    p.add_argument("--responses", choices=["cb", "b"], default="cb",
                   help="y = 1 at c, b1, b2 (cb) or at b1, b2 only (b, as in the Lean proof)")
    a = p.parse_args()
    for m in a.m:
        pc, pb, pa, ez, v, b = analyze(m, a.responses)
        assert ez == F(3 if a.responses == "cb" else 2, 4), ez  # HT unbiased: E[Z] = (1/n) Σ y_i
        flag = "VIOLATED" if v > b else ""
        print(f"m={m:4d} n={4 * m:5d}  Var(Ŷ) ≥ {float(v):.6f}  bound {float(b):.6f}  {flag}")


if __name__ == "__main__":
    main()
