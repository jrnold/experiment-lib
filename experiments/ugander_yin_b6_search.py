"""Search for counterexamples to Ugander & Yin (2023, arXiv:2009.02297) Lemma B.6 under complete
randomization: units i, j more than four hops apart with Pr(E_i and E_j) > Pr(E_i) Pr(E_j)
(full neighborhood exposure, 1-hop-max clustering, p = 1/2).

See docs/notes/ugander-yin-proof-check.md (finding 3) for the results and
ExperimentLib/Papers/UganderYin/UganderYinComplete.lean for the 22-unit counterexample.

Graphs are disjoint unions: a component holding i, one holding j, and reservoir components.
1-hop-max clusters each component independently (the ranking restricted to each component is
uniform and independent), so each component's distribution of cluster sizes is computed by
enumerating its rankings and the components are convolved. Blowing a graph up (each unit replaced
by a clique, edges by complete bipartite graphs) scales every cluster size. Designs:

* ``paired``: the paper's §3 design. Clusters sorted by size, ties in uniformly random order,
  pairs (1, 2), (3, 4), ...; one cluster of each pair treated by a fair coin; an odd cluster out
  gets a coin. Given the order, Pr(E_S) = 2^-|S| if no pair lies inside S, else 0.
* ``cr``: plain complete randomization, a uniformly random T of K clusters treated, T = K/2 or,
  for odd K, (K - 1)/2 or (K + 1)/2 with probability 1/2 each.
* ``floor``: T = floor(K/2) treated; both arms are checked.

Usage (exact rationals; the larger runs take minutes):

    uv run --with networkx python experiments/ugander_yin_b6_search.py --family blowups --gmax 4 --nmax 12
    uv run --with networkx python experiments/ugander_yin_b6_search.py --family blowups --gmax 3 --nmax 30 --tie-free
    uv run --with networkx python experiments/ugander_yin_b6_search.py --family path --nmax 22 --tie-free
"""

import argparse
import itertools
from fractions import Fraction as F
from functools import cache

import networkx as nx


def nbrs_of(n, edges):
    nb = [set() for _ in range(n)]
    for a, b in edges:
        nb[a].add(b)
        nb[b].add(a)
    return nb


def closed(nb, i):
    return nb[i] | {i}


def comp_dist(n, edges, marked=None, exact=True):
    """Distribution over (S-sizes, other-sizes) for one component with marked unit (or None)."""
    nb = nbrs_of(n, edges)
    cl = [closed(nb, i) for i in range(n)]
    out = {}
    cnt = 0
    for perm in itertools.permutations(range(n)):
        # perm[u] = rank (higher = larger draw)
        lab = [max(cl[u], key=lambda v: perm[v]) for u in range(n)]
        sizes = {}
        for u in range(n):
            sizes[lab[u]] = sizes.get(lab[u], 0) + 1
        S = set() if marked is None else {lab[v] for v in cl[marked]}
        s_in = tuple(sorted((sizes[c] for c in S), reverse=True))
        s_out = tuple(sorted((sizes[c] for c in sizes if c not in S), reverse=True))
        key = (s_in, s_out)
        out[key] = out.get(key, 0) + 1
        cnt += 1
    if exact:
        return {k: F(v, cnt) for k, v in out.items()}
    return {k: v / cnt for k, v in out.items()}


# --------------------------------------------------------------------------------------------
# paired design: P[no pair with both elements tagged x], random tie order


def p_no_xx(groups):
    """groups: list of (n_x, n_o) per size level, in descending size order.
    Returns P[no consecutive pair (1-2, 3-4, ...) with both tagged x] under uniformly random order
    within each size level."""
    # state: open in {0: none, 1: x open, 2: o open}; value: prob of no xx pair so far
    state = {0: F(1)}
    for n_x, n_o in groups:
        new = {}
        for s, w in state.items():
            for s2, w2 in _group(s, n_x, n_o).items():
                new[s2] = new.get(s2, 0) + w * w2
        state = new
    return sum(state.values())


@cache
def _group(s, n_x, n_o):
    """Process n_x x's and n_o o's in uniformly random order starting from open state s.
    Returns {end state: prob(n_o xx pair and that end state)}."""
    if n_x == 0 and n_o == 0:
        return {s: F(1)}
    res = {}
    tot = n_x + n_o
    for tag, cnt in ((1, n_x), (2, n_o)):
        if cnt == 0:
            continue
        pr = F(cnt, tot)
        if s == 0:
            ns = tag
            ok = True
        else:
            ok = not (s == 1 and tag == 1)
            ns = 0
        if not ok:
            continue
        rx, ro = (n_x - 1, n_o) if tag == 1 else (n_x, n_o - 1)
        for s2, w2 in _group(ns, rx, ro).items():
            res[s2] = res.get(s2, 0) + pr * w2
    return res


def groups_from(tagged):
    """tagged: dict size -> [n_x, n_o]; returns list in descending size order."""
    return [tuple(tagged[s]) for s in sorted(tagged, reverse=True)]


def paired_cond(si, sj, so):
    """Given cluster sizes in S_i, S_j, other: (P[E_i|C], P[E_j|C], P[E_ij|C])."""

    def tagset(xs, os):
        t = {}
        for s in xs:
            t.setdefault(s, [0, 0])[0] += 1
        for s in os:
            t.setdefault(s, [0, 0])[1] += 1
        return groups_from(t)

    a, b = len(si), len(sj)
    pi = F(1, 2**a) * p_no_xx(tagset(si, list(sj) + list(so)))
    pj = F(1, 2**b) * p_no_xx(tagset(sj, list(si) + list(so)))
    pij = F(1, 2 ** (a + b)) * p_no_xx(tagset(list(si) + list(sj), so))
    return pi, pj, pij


# --------------------------------------------------------------------------------------------
# plain complete randomization


def ff(m, a):
    r = 1
    for t in range(a):
        r *= m - t
    return r


def cr_cond(a, b, K, arm=None):
    """arm=None: random rounding (symmetric). arm='T'/'C' with T=floor(K/2) treated."""
    if arm is None:
        Ts = [(K // 2, F(1))] if K % 2 == 0 else [(K // 2, F(1, 2)), (K // 2 + 1, F(1, 2))]
    else:
        m = K // 2 if arm == "T" else K - K // 2
        Ts = [(m, F(1))]
    pi = sum(w * F(ff(T, a), ff(K, a)) for T, w in Ts)
    pj = sum(w * F(ff(T, b), ff(K, b)) for T, w in Ts)
    pij = sum(w * F(ff(T, a + b), ff(K, a + b)) for T, w in Ts)
    return pi, pj, pij


# --------------------------------------------------------------------------------------------
# combine


def convolve_reservoir(dists):
    """dists: list of dicts {((), sizes): prob}; returns dict {sizes(sorted): prob}."""
    acc = {(): F(1)}
    for d in dists:
        new = {}
        for k1, w1 in acc.items():
            for (_, k2), w2 in d.items():
                k = tuple(sorted(k1 + k2, reverse=True))
                new[k] = new.get(k, 0) + w1 * w2
        acc = new
    return acc


def evaluate(dA, dB, dR, design="paired"):
    """dA, dB: marked component distributions; dR: reservoir dict {sizes: prob}.
    Returns dict arm -> (pi, pj, pij)."""
    arms = ["T", "C"] if design == "floor" else [None]
    res = {}
    for arm in arms:
        Pi = Pj = Pij = 0
        cache = {}
        for (ai, oi), wa in dA.items():
            for (bj, oj), wb in dB.items():
                for so, wr in dR.items():
                    w = wa * wb * wr
                    if design == "paired":
                        key = (ai, bj, tuple(sorted(oi + oj + so, reverse=True)))
                        if key not in cache:
                            cache[key] = paired_cond(*key)
                        pi, pj, pij = cache[key]
                    else:
                        K = len(ai) + len(bj) + len(oi) + len(oj) + len(so)
                        pi, pj, pij = cr_cond(len(ai), len(bj), K, arm)
                    Pi += w * pi
                    Pj += w * pj
                    Pij += w * pij
        res[arm] = (Pi, Pj, Pij)
    return res


def connected_graphs(maxn):
    """Connected graphs from the atlas with 1..maxn nodes, as (n, edges)."""
    out = []
    for g in nx.graph_atlas_g():
        n = g.number_of_nodes()
        if 1 <= n <= maxn and nx.is_connected(g):
            out.append((n, sorted(g.edges())))
    return out


def marked_versions(n, edges):
    """One marked vertex per automorphism orbit."""
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from(edges)
    gm = nx.algorithms.isomorphism.GraphMatcher(g, g)
    orbit = {}
    for auto in gm.isomorphisms_iter():
        for v in range(n):
            orbit.setdefault(v, set()).add(auto[v])
    return sorted({min(o) for o in orbit.values()})


def p3blow(x, y, z, marked):
    """Uneven blow-up of the path a - b - c with blobs of x, y, z units, the marked unit in blob
    ``marked``. Only the blob holding the component's top unit matters (probability proportional
    to blob size): b on top gives one cluster; a on top gives a + b and c; c on top gives b + c
    and a."""
    n = x + y + z
    out = {}

    def add(in_s, out_s, w):
        k = (tuple(sorted(in_s, reverse=True)), tuple(sorted(out_s, reverse=True)))
        out[k] = out.get(k, 0) + w

    add([n], [], F(y, n))
    if marked == "a":
        add([x + y], [z], F(x, n))
    else:
        add([x + y, z], [], F(x, n))
    if marked == "c":
        add([y + z], [x], F(z, n))
    else:
        add([y + z, x], [], F(z, n))
    return out


def scale(d, s):
    return {(tuple(x * s for x in a), tuple(x * s for x in b)): w for (a, b), w in d.items()}


def tie_free(dA, dB, dR):
    """No realization has a size tie between clusters of different groups (S_i, S_j, rest), so
    the result is the same for every tie-breaking rule."""
    for ai, oi in dA:
        for bj, oj in dB:
            for so in dR:
                cls = [set(ai), set(bj), set(oi) | set(oj) | set(so)]
                if any(cls[x] & cls[y] for x, y in itertools.combinations(range(3), 2)):
                    return False
    return True


def gadgets(family, nmax, gmax, keep_trivial):
    """Marked components (size, name, distribution). A unit whose S is always one cluster has
    Pr(E | C) = 1/2 under the paired design, so it cannot be positively correlated with anything
    there; such units are kept only when ``keep_trivial`` (plain complete randomization)."""
    out = []
    if family == "blowups":
        for n, e in connected_graphs(gmax):
            if n < 2 and not keep_trivial:
                continue
            for v in marked_versions(n, e):
                d = comp_dist(n, e, v)
                if not keep_trivial and all(len(k[0]) == 1 for k in d):
                    continue
                out.extend((n * s, f"{e}@{v}x{s}", scale(d, s)) for s in range(1, nmax // n + 1))
    else:  # uneven blow-ups of the path a - b - c with blob sizes x, y, z
        for x in range(1, nmax):
            for y in range(1, nmax):
                for z in range(x, nmax):
                    if x + y + z > nmax - 3:
                        continue
                    for mk in "abc":
                        if mk == "c" and x == z:
                            continue
                        out.append((x + y + z, (x, y, z, mk), p3blow(x, y, z, mk)))
    return out


def reservoirs(family, nmax, gmax):
    """Reservoirs: up to three cliques (``path``) or up to three blown-up components."""
    if family == "path":
        units = [(L, f"K{L}", {((), (L,)): F(1)}) for L in range(1, nmax)]
    else:
        units = []
        for n, e in connected_graphs(gmax):
            d = comp_dist(n, e)
            for s in range(1, nmax // n + 1):
                units.append((n * s, f"{e}x{s}", scale(d, s)))
    out = [(0, "none", {(): F(1)})]
    for k in (1, 2, 3):
        for combo in itertools.combinations_with_replacement(range(len(units)), k):
            n = sum(units[c][0] for c in combo)
            if n <= nmax - 4:
                out.append(
                    (
                        n,
                        "+".join(units[c][1] for c in combo),
                        convolve_reservoir([units[c][2] for c in combo]),
                    )
                )
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--family", choices=["blowups", "path"], default="blowups")
    ap.add_argument("--nmax", type=int, default=12)
    ap.add_argument("--gmax", type=int, default=4)
    ap.add_argument("--designs", default="paired,cr,floor")
    ap.add_argument("--tie-free", action="store_true", help="only tie-robust graphs")
    args = ap.parse_args()
    designs = args.designs.split(",")
    gads = gadgets(args.family, args.nmax, args.gmax, keep_trivial=designs != ["paired"])
    res = reservoirs(args.family, args.nmax, args.gmax)
    print(f"{len(gads)} marked components, {len(res)} reservoirs", flush=True)
    best, hits = {}, []
    for (nA, gA, dA), (nB, gB, dB) in itertools.combinations_with_replacement(gads, 2):
        for nR, rname, dR in res:
            n = nA + nB + nR
            if n > args.nmax or (args.tie_free and not tie_free(dA, dB, dR)):
                continue
            for design in designs:
                for arm, (pi, pj, pij) in evaluate(dA, dB, dR, design).items():
                    ratio = pij / (pi * pj)
                    key = (design, arm)
                    if key not in best or ratio > best[key][0]:
                        best[key] = (ratio, n, gA, gB, rname)
                    if ratio > 1:
                        hits.append((n, ratio, design, arm, gA, gB, rname))
    for (design, arm), (ratio, n, gA, gB, rname) in sorted(best.items(), key=str):
        print(
            f"{design} {arm}: largest ratio {ratio} = {float(ratio):.4f} ({n} units: {gA} | {gB} | {rname})"
        )
    hits.sort(key=lambda h: (h[0], -h[1]))
    print(f"{len(hits)} counterexamples")
    for n, ratio, design, arm, gA, gB, rname in hits[:20]:
        print(
            f"  {n} units, ratio {ratio} = {float(ratio):.4f}, {design} {arm}: {gA} | {gB} | {rname}"
        )


if __name__ == "__main__":
    main()
