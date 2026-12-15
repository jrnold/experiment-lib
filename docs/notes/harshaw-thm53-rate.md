# Harshaw et al. Thm 5.3: the printed rate is false

> Moved from `bipartite-experiments/docs/notes/harshaw-thm53-rate.md` on 2026-12-09 with the Lean files it describes. The Lean is now in `ExperimentLib/Bipartite/` (namespace `Bipartite`). Paths to `tests/`, `experiments/` and the `bipex` package refer to `bipartite-experiments/`.

Harshaw, Sävje, Eisenstat, Mirrokni, Pouget-Abadie (arXiv:2103.06392v3), Thm 5.3 (our Lean
"Thm 5.2") claims, under Assumptions 1, 2, 4:

```
E[(n Var(τ̂) − n V̂)²] = O((d_d³ d_o⁷ + 1/Δ²)/n),
```

and hence consistency when `d_d³ d_o⁷ = o(n)` and `Δ = ω(n^{-1/2})`. `ExperimentLib/Papers/Harshaw/VarConsistency.lean`
proves the corrected upper bound `O((d_d³ d_o⁷ + d_d³ d_o³/Δ²)/n)`. This note gives a family where
the printed statement fails. Both the rate and the consistency conclusion fail.

**Verdict: the printed claim is false.** The family below satisfies Assumptions 1–4. In it,
`n·MSE / (d_d³ d_o⁷ + Δ⁻²) ≍ k^{1/2} → ∞`. Along a sequence with `d_d³ d_o⁷ = o(n)` and
`Δ = ω(n^{-1/2})`, the MSE tends to infinity.

## The family (A)

- Blocks with no shared servers. Each block has a hub server `h` and `k` secondary servers.
  There is one outcome unit for each unordered pair `{a, b}` of secondaries, so `g = C(k,2)` units.
- Weights: `w_h = 1 − ε`, `w_a = w_b = ε/2`. So `d_o = 3` and `d_d = g` (the hub degree;
  secondaries have degree `k − 1`).
- Bernoulli(1/2) on servers, so cluster size is 1. Outcomes are `Y_i ≡ 1`, which is linear with
  `α = 1, β = 0`, and `M = 1`. Take `B` blocks, so `n = B g`.
- Set `ε = k^{-3/4}`.
- Assumption 3 holds: `n Var(τ̂) ≈ 4g ≥ 1`. Assumption 4 holds: every det is > 0.

## Exact closed form

Write `ξ_s = 2z_s − 1`. At `p = 1/2` the residual of `x_i x_j` on `(1, x_i, x_j)` is exactly
its degree-2 Walsh chaos `R_ij = ¼ Σ_{s<t} c_st ξ_s ξ_t`, where `c_st = w_is w_jt + w_it w_js`.
This holds on the diagonal too. So `S_ij = R_ij / Var R_ij`, and every pair term is a quadratic
in the `ξ`s. For `Y ≡ 1`:

```
T_block = Σ_{(i,j) in block} (Q_ij − S_ij) = const + Σ_{s<t} γ_st ξ_s ξ_t,
γ_st = 4 Σ_{(i,j)} c^{ij}_st (1/(|w_i|²|w_j|²) − 1/|c^{ij}|²),
n·MSE = Var(T_block)/g = (k γ_ha² + C(k,2) γ_ab²)/g      (exact, for any B).
```

By symmetry the sum over ordered pairs splits into three overlap classes. Write `A = 1 − ε`
and `e = ε/2`. The class sizes `|c|²` are `(4, 6, 8)A²e² + (4, 3, 4)e⁴`. The closed form is in
`family.py` below.

Check against `bipex.estimators.erl.erl_variance` (zero rule) by full enumeration: for
k = 3…6, several ε, and B = 1, 2, n·MSE and Δ match to all printed digits. The bias is about 1e-13.

Asymptotics, which are rigorous because the closed form is an explicit rational function:

- `γ_ha ≈ −2k³/(Aε)`, so `n·MSE · ε²/k⁵ → 8`.
- `Δ` is attained by the pairs that share one secondary: `Δ = (6A²e²+3e⁴)(2A²e²+3e⁴)/256`, so
  `Δ·1024/(3ε⁴) → 1`. Diagonal dets are about `ε²/32` and cross-block dets are about `1/256`.
- Elementary bounds: for `k ≥ 6` and `ε ≤ 0.17`, `n·MSE ≥ k⁵/(64ε²)` and `Δ ≥ 3ε⁴/16384`.
- With `ε = k^{-3/4}`, the ratio is at least `k^{1/2}/(1.9·10⁹)`.

  | k   | d_d    | n·MSE  | nMSE·ε²/k⁵ | d_d³·3⁷ | Δ⁻²    | ratio  | ratio/√k |
  | --- | ------ | ------ | ---------- | ------- | ------ | ------ | -------- |
  | 10  | 45     | 1.8e7  | 5.77       | 2.0e8   | 5.3e11 | 3.4e-5 | 1.08e-5  |
  | 100 | 4950   | 8.0e13 | 8.04       | 2.7e14  | 1.5e17 | 5.3e-4 | 5.33e-5  |
  | 1e4 | 5.0e7  | 8.0e26 | 8.01       | 2.7e26  | 1.2e29 | 6.8e-3 | 6.81e-5  |
  | 1e6 | 5.0e11 | 8.0e39 | 8.00       | 2.7e38  | 1.2e41 | 6.9e-2 | 6.85e-5  |

The ratio grows like `√k = Θ(d_d^{1/4})`. The constant is tiny: the limit is
`8/(2187/8 + (1024/3)²) ≈ 6.85e-5`. That does not matter for an `O(·)` claim, but it means the
failure is invisible at practical sizes.

**Consistency fails.** Take `B_k = ⌈k^{17/4}⌉`, so `n ≈ k^{6.25}/2`. Then:

- `d_d³ d_o⁷/n ≍ k^{-1/4} → 0`.
- `Δ√n ≍ k^{1/8} → ∞`.
- `MSE ≈ 16 k^{1/4} → ∞`.

The table below is exact; the trends are slow.

  | k   | n      | d_d³d_o⁷/n | Δ√n    | MSE |
  | --- | ------ | ---------- | ------ | --- |
  | 1e2 | 1.6e12 | 170        | 0.0032 | 51  |
  | 1e4 | 5.0e24 | 55         | 0.0065 | 160 |
  | 1e7 | 2.8e43 | 9.7        | 0.0155 | 900 |

## Variant (B): bounded normalized variance

In family A, `n Var(τ̂) ≈ 2k²` grows, so the *relative* error still tends to 0. Family B fixes this:

- Block units get `Y_i = x_i − ½`. This is linear and `|Y| ≤ ½`.
- Add an equal number of filler units. Each filler has two private servers with weight ½ each and
  `Y = 1`.

Then `n Var(τ̂) ∈ [4, 4.5]`. Parseval gives `Var(T_block) ≥ k γ_ha²`. Here `γ_ha` is computed
exactly in rational arithmetic per symmetry class (`walsh_exact.py`), and it was checked against
enumeration with the repo estimator. The ratio `γ_ha(B)/γ_ha(A)` goes 0.168, 0.212, 0.234,
0.243, 0.247 for k = 10…1000, which tends to `A²/4 → ¼`.

Proof sketch: `Y_iY_j = A²/4 + O(ε)` uniformly, and `E|S_ij| ≤ (E S_ij²)^{1/2} = O(1/ε)`.
So the correction is `O(1)` per pair and `O(k³)` in total, against a main term of `Θ(k³/ε)`.

The same sequence therefore gives an MSE that tends to infinity even relative to the bounded
`n Var(τ̂)`.

Cor 5.4 is **not** refuted: it assumes `d_o⁴ d_d¹⁰ = o(n)`, which needs `n ≫ k²⁰`. Our gap needs
`n ≪ k^{6.5}`.

## Why the star fails and what governs the rate

**Lemma (proved by hand, not in Lean).** Take nonnegative weights and an independent cluster
design. The degree-2 chaos part of `x_i x_j` is orthogonal to `span(1, x_i, x_j)`. So

```
Var R_ij ≥ (pq)² Σ_{s<t}(w_is w_jt + w_it w_js)² ≥ (pq)² Σ_{s<t}(w_is w_jt − w_it w_js)² = det Cov(x_i, x_j).
```

The last step is Lagrange's identity. Hence `E S_ij² = a_ij = 1/Var R_ij ≤ (det Σ_ij)^{-1/2}`.
An off-diagonal term's variance is at most `Δ^{-1/2}`, not `Δ⁻²`. That is why the printed rate
is "nearly" right.

Equality needs units concentrated on one shared server, with small deviations of size ε. That
forces `Δ ≍ ε⁴`.

Breaking the rate also needs **coherence**: many pair terms must load on the same Walsh
coefficients `ξ_h ξ_a`. Consider the star, where each unit has one private secondary. There
`n·MSE ≍ g²/ε² ≤ g³ + ε⁻⁸` (AM–GM), so the star satisfies the printed rate.

Sharing secondaries fixes this. Units are pairs of secondaries, so each secondary carries
`k − 1 ≍ √g` units. That gives `n·MSE ≍ g^{5/2}/ε²`, which beats `g³ + ε⁻⁸` for
`g^{1/2} ≪ ε⁻² ≪ g^{5/6}`.

Heuristic, not computed: with q-subsets of secondaries the gain exponent would be `3/4 − 1/q`
in `g`.

## Scripts

All scripts are in the session scratchpad (`.../scratchpad/thm53/`):

- `family.py`: closed form for family A.
- `brute.py`, `brute2.py`: enumeration checks against `bipex.estimators.erl`.
- `walsh_exact.py`: exact `γ_ha` for general linear `Y`.
- `scaling.py`, `sequence.py`: the tables above.
