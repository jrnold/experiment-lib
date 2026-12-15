# /// script
# requires-python = ">=3.11"
# dependencies = ["pytest"]
# ///
"""Exact checks for JRN-717: Ugander & Yin (2023), arXiv:2009.02297, Theorem 4.6 under the
paper's paired complete randomization with any tie-breaking rule.

The bowtie family (see ``experiments/ugander_yin_paired_random_ties.py`` and finding 3d of
``docs/notes/ugander-yin-proof-check.md``): gadgets t = 0, ..., m-1 are two cliques of
s_t + 1 units sharing a center (s_t = 2m + 2t); a coin component has blobs u, v, w of
x, 2x, x units (x = 4m) with u ∪ v and v ∪ w cliques; a sink is one isolated unit.

The tests
- enumerate every ranking of small bowties and coins to confirm their 1-hop-max clusterings;
- enumerate every combination of component states for m <= 4, sort and pair the clusters as
  the paper does, and compute exact exposure probabilities, the exact Var Ŷ, and
  Var E[Ŷ | ranking], checking that no two clusters ever tie (so every tie rule gives the
  same design) and that the closed forms of the note hold;
- check the closed-form lower bound against Theorem 4.6's bound and the crossing m = 91.
"""

import itertools
from fractions import Fraction as F
from math import factorial, prod

import pytest

# ---------------------------------------------------------------------------------------------
# 1-hop-max on small graphs, by enumerating rankings


def one_hop_max(nbrs, rank):
    """Label of each unit: the top-ranked unit of its closed neighborhood."""
    return [max(nbrs[u] | {u}, key=lambda v: rank[v]) for u in range(len(nbrs))]


def bowtie_nbrs(s):
    """Unit 0 is the center; 1..s side A; s+1..2s side B."""
    a = set(range(1, s + 1))
    b = set(range(s + 1, 2 * s + 1))
    nbrs = [a | b]
    nbrs += [(a | {0}) - {u} for u in sorted(a)]
    nbrs += [(b | {0}) - {u} for u in sorted(b)]
    return nbrs


@pytest.mark.parametrize("s", [1, 2, 3])
def test_bowtie_clusterings(s):
    """One cluster w.p. 1/(2s+1); otherwise the side with the top draw plus the center (s+1
    units) and the other side (s units), and every unit of the other side sees both clusters."""
    nbrs = bowtie_nbrs(s)
    n = 2 * s + 1
    one = split = 0
    for perm in itertools.permutations(range(n)):
        lab = one_hop_max(nbrs, perm)
        clusters = {}
        for u, k in enumerate(lab):
            clusters.setdefault(k, set()).add(u)
        if len(clusters) == 1:
            one += 1
            continue
        split += 1
        assert sorted(len(c) for c in clusters.values()) == [s, s + 1]
        big = next(c for c in clusters.values() if len(c) == s + 1)
        small = next(c for c in clusters.values() if len(c) == s)
        assert 0 in big
        for u in small:
            touched = {lab[v] for v in nbrs[u] | {u}}
            assert len(touched) == 2
        for u in big - {0}:
            assert len({lab[v] for v in nbrs[u] | {u}}) == 1
    assert F(one, factorial(n)) == F(1, n)
    assert F(split, factorial(n)) == F(2 * s, n)


@pytest.mark.parametrize("x", [1, 2])
def test_coin_clusterings(x):
    """The coin is one cluster (4x) w.p. exactly 1/2, else clusters of 3x and x."""
    u = list(range(x))
    v = list(range(x, 3 * x))
    w = list(range(3 * x, 4 * x))
    uv, vw = set(u + v), set(v + w)
    nbrs = [(uv if i in u else vw if i in w else uv | vw) - {i} for i in range(4 * x)]
    one = 0
    for perm in itertools.permutations(range(4 * x)):
        lab = one_hop_max(nbrs, perm)
        sizes = sorted(lab.count(k) for k in set(lab))
        if sizes == [4 * x]:
            one += 1
        else:
            assert sizes == [x, 3 * x]
    assert F(one, factorial(4 * x)) == F(1, 2)


# ---------------------------------------------------------------------------------------------
# the whole family at the cluster level


def s_list(m):
    return [2 * m + 2 * t for t in range(m)]


def family_states(m):
    """Yield (prob, clusters, groups, gadget states, coin state) over component states.

    clusters: list of (size, name); groups: dict group -> (set of cluster names it touches,
    number of units, response y). Groups are the two sides and the center of each gadget, the
    coin's u, v, w blobs and the sink."""
    ss = s_list(m)
    x = 4 * m
    for combo in itertools.product(["C", "A", "B"], repeat=m):
        pg = prod(F(1, 2 * s + 1) if st == "C" else F(s, 2 * s + 1) for st, s in zip(combo, ss))
        for coin, pc in [("one", F(1, 2)), ("u", F(1, 4)), ("w", F(1, 4))]:
            clusters, groups = [], {}
            for t, (st, s) in enumerate(zip(combo, ss)):
                if st == "C":
                    clusters.append((2 * s + 1, ("g", t, "all")))
                    for side in "AB":
                        groups[(t, side)] = ({("g", t, "all")}, s, 1)
                    groups[(t, "c")] = ({("g", t, "all")}, 1, 0)
                else:
                    win, lose = st, "B" if st == "A" else "A"
                    big, small = ("g", t, win + "c"), ("g", t, lose)
                    clusters += [(s + 1, big), (s, small)]
                    groups[(t, win)] = ({big}, s, 1)
                    groups[(t, lose)] = ({big, small}, s, 1)
                    groups[(t, "c")] = ({big, small}, 1, 0)
            if coin == "one":
                clusters.append((4 * x, ("coin", "all")))
                for b, k in [("u", x), ("v", 2 * x), ("w", x)]:
                    groups[("coin", b)] = ({("coin", "all")}, k, 0)
            else:
                win, lose = coin, "w" if coin == "u" else "u"
                big, small = ("coin", win + "v"), ("coin", lose)
                clusters += [(3 * x, big), (x, small)]
                groups[("coin", win)] = ({big}, x, 0)
                groups[("coin", "v")] = ({big, small}, 2 * x, 0)
                groups[("coin", lose)] = ({big, small}, x, 0)
            clusters.append((1, ("sink",)))
            groups[("sink",)] = ({("sink",)}, 1, 0)
            yield pg * pc, clusters, groups, combo, coin


def pairs_of(clusters):
    """Sort by size (descending) and pair consecutive clusters: name -> pair index."""
    sizes = [c[0] for c in clusters]
    assert len(set(sizes)) == len(sizes), "two clusters tie in size"
    order = sorted(clusters, key=lambda c: -c[0])
    return {c[1]: i // 2 for i, c in enumerate(order)}, order


def cond_prob(S, pair):
    """P(every cluster of S gets a given arm | clustering): 0 if two share a pair."""
    idx = [pair[c] for c in S]
    if len(set(idx)) < len(idx):
        return F(0)
    return F(1, 2 ** len(idx))


def analyze(m):
    ss = s_list(m)
    states = list(family_states(m))
    assert sum(p for p, *_ in states) == 1
    # marginal exposure probabilities
    pi = {}
    for p, clusters, groups, *_ in states:
        pair, _ = pairs_of(clusters)
        for g, (S, _, _) in groups.items():
            pi[g] = pi.get(g, F(0)) + p * cond_prob(S, pair)
    n = sum(2 * s + 1 for s in ss) + 16 * m + 1
    # E[Ŷ | ranking] and E[Ŷ² | ranking], treated arm, y = 1 on sides
    ez = ez2 = ey2 = F(0)
    zw = {0: F(0), 1: F(0)}
    pw = {0: F(0), 1: F(0)}
    for p, clusters, groups, combo, coin in states:
        pair, _order = pairs_of(clusters)
        resp = [(g, k) for g, (S, k, y) in groups.items() if y]
        z = sum(k * cond_prob(groups[g][0], pair) / pi[g] for g, k in resp) / n
        y2 = sum(k1 * k2 * cond_prob(groups[g1][0] | groups[g2][0], pair) / (pi[g1] * pi[g2])
                 for g1, k1 in resp for g2, k2 in resp) / n**2
        ez += p * z
        ez2 += p * z * z
        ey2 += p * y2
        # W: parity of the clusters above every window (sizes > 4m - 1)
        w = sum(1 for c in clusters if c[0] > 4 * m - 1) % 2
        zw[w] += p * z
        pw[w] += p
        # every split gadget's window clusters are paired iff W is even
        for t, st in enumerate(combo):
            if st != "C":
                lose = "B" if st == "A" else "A"
                assert (pair[("g", t, st + "c")] == pair[("g", t, lose)]) == (w == 0)
    return {"n": n, "pi": pi, "ez": ez, "varz": ez2 - ez * ez, "vary": ey2 - ez * ez,
                "zw": {k: zw[k] / pw[k] for k in zw}, "pw": pw}


def closed_forms(m):
    ss = s_list(m)
    n = sum(2 * s + 1 for s in ss) + 16 * m + 1
    d = F(4, n) * sum(F(s * s, 5 * s + 4) for s in ss)
    return n, d


@pytest.mark.parametrize("m", [1, 2, 3, 4])
def test_family_exact(m):
    r = analyze(m)
    ss = s_list(m)
    n, d = closed_forms(m)
    assert r["n"] == n
    # unbiased: E Ŷ = (1/n) Σ y_i
    assert r["ez"] == F(sum(2 * s for s in ss), n)
    for t, s in enumerate(ss):
        assert r["pi"][(t, "A")] == r["pi"][(t, "B")] == F(5 * s + 4, 8 * (2 * s + 1))
        assert r["pi"][(t, "c")] == F(s + 2, 4 * (2 * s + 1))
    # W is a fair coin and E[Ŷ | W = 1] − E[Ŷ | W = 0] = D
    assert r["pw"][1] == F(1, 2)
    assert r["zw"][1] - r["zw"][0] == d
    # Var Ŷ ≥ Var E[Ŷ | ranking] ≥ D²/4
    assert r["vary"] >= r["varz"] >= d * d / 4


def rhs_4_6(m):
    """Theorem 4.6's right side (Ȳ = 1) from the closed-form exposure probabilities."""
    ss = s_list(m)
    x = 4 * m
    n, _ = closed_forms(m)
    p0 = prod(F(2 * s, 2 * s + 1) for s in ss)
    pi_u = F(3, 8) + F(1, 16) * (1 - p0)
    pi_v = F(1, 4) + F(1, 8) * (1 - p0)
    tot = sum(2 * s * (2 * s + 1) * F(8 * (2 * s + 1), 5 * s + 4)
              + (2 * s + 1) * F(4 * (2 * s + 1), s + 2) for s in ss)
    tot += 2 * x * 4 * x / pi_u + 2 * x * 4 * x / pi_v + 2
    return tot / n**2


@pytest.mark.parametrize("m", [1, 2, 3])
def test_coin_and_rhs_match_enumeration(m):
    r = analyze(m)
    ss = s_list(m)
    x = 4 * m
    p0 = prod(F(2 * s, 2 * s + 1) for s in ss)
    assert r["pi"][("coin", "u")] == F(3, 8) + F(1, 16) * (1 - p0)
    assert r["pi"][("coin", "v")] == F(1, 4) + F(1, 8) * (1 - p0)
    tot = sum(k * (2 * s + 1) / r["pi"][(t, g)] for t, s in enumerate(ss)
              for g, k in [("A", s), ("B", s), ("c", 1)])
    tot += sum(k * 4 * x / r["pi"][("coin", g)] for g, k in [("u", x), ("v", 2 * x), ("w", x)])
    tot += 1 / r["pi"][("sink",)]
    assert tot / r["n"] ** 2 == rhs_4_6(m)


def test_theorem_4_6_fails_from_m_91():
    """D²/4 exceeds Theorem 4.6's bound first at m = 91 (n = 51052) and stays above."""
    first = None
    for m in range(1, 200):
        _, d = closed_forms(m)
        if d * d / 4 > rhs_4_6(m):
            first = first or m
        elif first is not None:
            raise AssertionError(f"bound recovers at m = {m}")
    assert first == 91
    assert closed_forms(91)[0] == 51052


def test_lower_bound_limit():
    """D → 2/5, so Var Ŷ ≥ D²/4 → 1/25, while the bound is O(1/m)."""
    _, d = closed_forms(2000)
    assert abs(d - F(2, 5)) < F(1, 100)
    assert rhs_4_6(2000) < F(1, 500)


def test_far_pair_ratio():
    """Units in different gadgets are far apart (different components), yet π_ij/(πᵢπⱼ) is about
    1.03 for gadgets not adjacent in the size order (tending to 1 + 1/25), against below one for
    adjacent gadgets, whose window clusters can share a pair. m = 4, sides A of gadgets t, t'."""
    m = 4
    r = analyze(m)
    pi = r["pi"]

    def ratio(t, u):
        joint = F(0)
        for p, clusters, groups, *_ in family_states(m):
            pair, _ = pairs_of(clusters)
            joint += p * cond_prob(groups[(t, "A")][0] | groups[(u, "A")][0], pair)
        return joint / (pi[(t, "A")] * pi[(u, "A")])

    assert ratio(0, 3) > F(102, 100)
    assert ratio(0, 2) > F(102, 100)
    assert ratio(0, 1) < 1
