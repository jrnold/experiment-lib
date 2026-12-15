# Proof check: Ugander, Karrer, Backstrom & Kleinberg (2013), "Graph cluster randomization"

**Date:** 2026-09-30
**Source:** "Graph cluster randomization: network exposure to multiple universes", KDD 2013,
arXiv:1305.6979 v1. I read the LaTeX source in full (1,422 lines).

- The task named arXiv:1305.6156. That is Aronow & Samii, "Estimating average causal effects
  under general interference", not this paper.
- Numbering: the theorem counter runs within sections. Definition 2.1 is the fractional
  `q`-core; Propositions 3.1–3.3 are in §3; Definition 4.1 and Propositions 4.2–4.4 are in §4.

**Method.**

- **Read by hand:** every statement and proof.
- **Numerical checks:** `tests/test_exact_ugander.py` (90 tests), which enumerates all cluster
  assignments with exact rationals on small graphs, plus closed forms on cycle powers and a torus.
- **Lean (M15):** `lean/ClusterSel/Exposure.lean`, `ExposureCluster.lean`, `GraphBall.lean`,
  `Ugander.lean`, `UganderGrowth.lean`.
  - `Exposure.lean`, `ExposureCluster.lean` and `GraphBall.lean` are paper-independent: exposure
    conditions, exposure probabilities, the HT estimator under an exposure model, and hop balls.
    They are the start of a general network-interference library.
  - The HT estimator is defined for any `FiniteDesign Ω` with a unit-assignment map
    `a : Ω → U → Bool`.
- **Lean (M41b, 2026-12-05):** `lean/ClusterSel/UganderAsymptotic.lean`, the §4.1 cycle and
  cycle-power variances, exactly and for every `p`.

**Conventions.** `Graph.N` is irreflexive. The paper's neighborhoods are closed (`i ∪ Nᵢ`,
`B₁(i)`), so the Lean code uses `Graph.cnbhd i = insert i (N i)` throughout. `Sᵢ = clusSet G clus i`
is the set of clusters meeting `B₁(i)`.

## Summary

  | Result                                                      | Verdict                                                            | Lean                                                                                                                      |
  | ----------------------------------------------------------- | ------------------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------- |
  | §2 exposure conditions (full, absolute `k`, fractional `q`) | Correct                                                            | `threshExp`, `fullExp`, `absExp`, `fracExp`; `fullExp_iff_threshExp`, `threshExp_mono`, `fracExp_one`, `absExp_of_deg_le` |
  | §2 core exposure ⊆ neighborhood exposure                    | Correct                                                            | `coreExp`, `threshExp_of_coreExp`                                                                                         |
  | §3 HT estimator is unbiased                                 | Correct                                                            | `htExp`, `E_htExp`                                                                                                        |
  | §3.1 full-exposure probability `p^\|Sᵢ\|`                   | Correct, but `σ⁰`/`σ¹` are swapped in the text                     | `expProb_fullExp_true`, `expProb_fullExp_false`, joint: `jointProb_fullExp_*`                                             |
  | **Proposition 3.1** (dynamic program)                       | **Base case is wrong**; correct with `f(0, T) = 1[T ≤ 0]`          | `published_expProb_counterexample`; corrected: `expProb_threshExp_treat_eq`, `expProb_threshExp_control_eq`, `Pr_wsum_ge`        |
  | Proposition 3.2 (core ≤ neighborhood)                       | Correct                                                            | `expProb_coreExp_le_threshExp`                                                                                                        |
  | Eqs. (3)–(5) (variance)                                     | Correct, with typos in the definition of `π^{xy}_{ij}`             | `var_htExp_decomp`, `var_hatY`, `cov_hatY`; all-pairs form `var_htExp`                                                    |
  | Proposition 3.3 (`O(1/n)` variance)                         | Correct; one step of the proof is false                            | `var_htExp_le_of_bounded_degree` (explicit constant); `shared_cluster_indep_counterexample`                                                   |
  | §4.1 cycle, `Var = (15/2)Ȳ²/n` and `(c/2 + 2 + 4/c)Ȳ²/n`    | **Off by a factor of 2**: exactly `15Ȳ²/n` and `(c + 4 + 8/c)Ȳ²/n` | `ugander_cycle_singleton`, `ugander_cycle_blocks`; refuted: `ugander_cycle_singleton_published_false`, `ugander_cycle_blocks_published_false`, `not_isBigO_cycleSingletonVar_published`, `not_isBigO_cycleBlockVar_published`; any `p`: `var_cycle_singleton`, `var_cyclePow_blocks` |
  | §4.1 cycle, `c = 3` minimizes the variance                  | Correct (the factor of 2 does not move the minimizer)              | `cycleConst_three_lt`; the paper's bracket: `ugander_cycle_bracket`                                                       |
  | §4.1 cycle powers, `Var ≤ Y_M²(p⁻² − 1)(3d + 2)/n`          | Correct, with slack; exact value found                             | `ugander_cycle_power_bound` (witness `ugander_cycle_power_bound_witness`); exact: `ugander_cycle_power_exact`             |
  | Proposition 4.2 (`κ³` clusters per neighborhood)            | Correct                                                            | `card_clusSet_le_pow_three`, `ThreeNet`, `ThreeNet.exists_`                                                                        |
  | Remark after 4.2 (`κ⁶` without regularity)                  | Correct (proof only sketched in the paper)                         | `card_clusSet_le_pow_six`                                                                                                |
  | Proposition 4.3 (exponential lower bound)                   | Correct; statement and proof use different constants, both valid   | `le_var_htExp_fullExp` (sharper), `le_var_htExp_fullExp_sub_one`, `le_var_htExp_fullExp_sub_two`, `var_fullExp_vertex_ge`                |
  | Proposition 4.4 (linear upper bound)                        | Correct; one exponent is looser than it needs to be                | `var_htExp_threeNet_le` (paper's constant), `var_htExp_threeNet_le_floor`, `var_htExp_threeNet_fullExp_le`, `var_htExp_threeNet_le_of_maxDeg`      |

## Findings

### 1. Proposition 3.1's base case is wrong

**The statement.** "The probability that vertex `i` is treated and `≥ k` neighboring vertices
are treated under independent cluster randomization is given by
`Pr[Z ∈ σ¹ᵢ] = p f(s−1, k−w_{is}; p, w)`", where

- `f(1, T) = p·1[T < w_{i1}]`, and
- `f(j, T) = p f(j−1, T−w_{ij}) + (1−p) f(j−1, T)`.

For control it gives `Pr[Z ∈ σ⁰ᵢ] = (1−p)[1 − f(s−1, dᵢ−k+1)]`.

**The two-line derivation above it is right.** It shows `Pr[Z ∈ σ¹ᵢ] = Pr[X_s = 1] · Pr[∑_{j<s} w_{ij}X_j ≥ k − w_{is}]`
and gives the tail recursion. So `f(j, T)` must be `Pr[∑_{l ≤ j} w_l X_l ≥ T]`, whose base case is
`f(1, T) = p·1[T ≤ w₁] + (1−p)·1[T ≤ 0]`. The printed base case has two errors:

- it uses `<` instead of `≤`;
- it drops the `(1−p)·1[T ≤ 0]` term. When `T ≤ 0` (for example when `i`'s own cluster
  already holds `k` of its neighbors) the tail probability is 1, not `p`.

Also, `f(0, ·)` is never defined, so the proposition doesn't cover `s = 1` (all of `i`'s
neighbors in its own cluster).

**Counterexample** (`published_expProb_counterexample`). Take two adjacent vertices, each its
own cluster, and absolute `k = 1` exposure at vertex 0. Then `s = 2`, `w_{is} = 0` and
`w_{i1} = 1`.

  |           | True probability | Published formula              |
  | --------- | ---------------- | ------------------------------ |
  | Treatment | `p²`             | `p f(1, 1) = p·p·1[1 < 1] = 0` |
  | Control   | `(1−p)²`         | `(1−p)[1 − f(1, 1)] = 1 − p`   |

**No reading of the text rescues it.** The prose above says "more than `k`" neighbors.

- Under that reading `f(j, T) = Pr[∑ > T]` and the base case is right for `T ≥ 0`. The
  treatment value `0` in the table below is then correct for "more than 1 neighbor", but the
  proposition says "`≥ k`" and its own derivation uses `≥ k − w_{is}`.
- Then the treatment formula computes "more than `k`" rather than the stated `≥ k`, and its
  argument `k − w_{is}` can be negative, where that base case fails.
- The control formula is wrong under either reading (it gives `1 − p`, not `(1−p)²`).

**The fix.** Use the base case `f(0, T) = 1[T ≤ 0]` and keep the paper's recursion. This is
`tailProb` in `ExposureCluster.lean`, which peels the head of a list, so the paper's cluster
order is simply reversed.

- `Pr_wsum_ge` proves that it equals the direct sum over all cluster assignments, for any list
  of distinct clusters and any integer threshold.
- `expProb_threshExp_treat_eq` proves `π¹ᵢ = p·f(s−1, ⌈tᵢ⌉ − w_{is})` for any threshold `tᵢ`: absolute
  `min(k, dᵢ)` or fractional `q dᵢ`.
- `expProb_threshExp_control_eq` proves `π⁰ᵢ = (1−p)[1 − f(s−1, dᵢ − ⌈tᵢ⌉ + 1)]`.
- `test_prop_3_1_corrected` checks both against enumeration for five exposure types on an
  irregular 8-vertex graph.

The `O(d_max · s)` runtime claim is unaffected.

### 2. The §4.1 cycle variances are half the true values

**The setting.** The paper takes the `n`-cycle, full neighborhood exposure, `p = 1/2`,
`Yᵢ(σ¹) = Ȳ` and `Yᵢ(σ⁰) = 0`, and reports:

- singleton clusters: `Var(τ̂) = (15/2)Ȳ²/n + O(1/n²)`;
- blocks of `c ≥ 2`: `(c/2 + 2 + 4/c)Ȳ²/n + O(1/n²)`.

**The true values are twice these.** Exact enumeration, the closed form and Lean agree.

- Singleton clusters give exactly `15Ȳ²/n` for every `n ≥ 5` (`ugander_cycle_singleton`). The
  diagonal gives `8 − 1 = 7`, the two neighbors at distance 1 give `2·(16/4 − 1) = 6`, and the
  two at distance 2 give `2·(8/4 − 1) = 2`. For any `p` the constant is
  `(p⁻³ − 1) + 2(p⁻² − 1) + 2(p⁻¹ − 1)` (`var_cycle_singleton`).
- Blocks give exactly `(c + 4 + 8/c)Ȳ²/n` when `c | n` and `n/c ≥ 3` (`ugander_cycle_blocks`).
- Neither formula has an `O(1/n²)` term: `n·Var` is constant in `n`. So the published
  "`(15/2)Ȳ²(1/n) + O(1/n²)`" is false, not just loose: `Var − (15/2)Ȳ²/n` is exactly
  `(15/2)Ȳ²/n`, which is not `O(1/n²)` (`not_isBigO_cycleSingletonVar_published`, and
  `not_isBigO_cycleBlockVar_published` for blocks). The correct limits are
  `n·Var → 15Ȳ²` and `(c + 4 + 8/c)Ȳ²` (`tendsto_cycleSingletonVar`, `tendsto_cycleBlockVar`).

**The size conditions are sharp.** The note previously said `n/c ≥ 4`; `n/c ≥ 3` suffices.

- With two blocks (`n/c = 2`) the block on the left and the block on the right are the same, so
  the formula fails: at `p = 1/2`, `n·Var/Ȳ²` is `12, 11, 11, 57/5` for `c = 2, 3, 4, 5`,
  against `10, 29/3, 10, 53/5`.
- Singleton clusters need `n ≥ 5`, so that the vertices at distance 2 are distinct: `n·Var/Ȳ²`
  is `21` at `n = 3` and `16` at `n = 4`.
- `test_var_cycle_singleton` and `test_var_cyclePow_blocks` check that the formulas hold exactly
  in these ranges and fail outside them.

**Where the factor goes missing.** The paper's own bracketed sum for `c ≥ 3`,
`(n + 4n/c) + (2n/c)(c+2) + (2n/c)∑_{k=2}^{c−2}(c−k+2) + 6n/c + 4n/c + 2n/c`, does equal
`n(c + 4 + 8/c)` (`ugander_cycle_bracket`). The factor of 2 is lost in "This reduces to".

**What survives.** The error is the same factor for every `c ≥ 2`, and the singleton constant
is also doubled, so these still hold:

- Figure 2(b), which normalizes by the `c = 1` variance;
- the claim that `c = 3` is optimal on the cycle. The true constants are `15` at `c = 1` and
  `c + 4 + 8/c` for `c ≥ 2`, which is `10, 29/3, 10` at `c = 2, 3, 4`; `c = 3` is the strict
  minimizer over all integers `c ≥ 1` (`cycleConst_three_lt`).

`test_cycle_variance_is_twice_the_published_constant` and `test_ugander_cycle_blocks_and_published`
check this.

**The cycle-power bound is correct, with room to spare.** It is
`Var ≤ Y_M²(p⁻² − 1)(3d+2)/n` for blocks of `d + 1` on the `k`-th power of the cycle (`d = 2k`).
Lean proves it for outcomes `Yᵢ(σ¹) ∈ [0, Y_M]` and `Yᵢ(σ⁰) = 0` when `n/(d+1) ≥ 3`
(`ugander_cycle_power_bound`).

- **Exact value.** With uniform outcomes,
  `Var = Ȳ²[(p⁻¹ − 1)(2d + 1)² + (p⁻¹ − 1)²d²]/((d + 1)n)` (`ugander_cycle_power_exact`). At
  `p = 1/2`, `n·Var/Ȳ² = (5d² + 4d + 1)/(d + 1)`, which is `29/3, 97/5, 205/7` for `d = 2, 4, 6`,
  against the bound's `3(3d + 2) = 24, 42, 60`. The bound grows like `9d`, the truth like `5d`.
- **Why the bound holds.** With `x = p⁻¹ − 1`,
  `(x² + 2x)(3d + 2)(d + 1) − [x(2d + 1)² + x²d²] = x²(2d² + 5d + 2) + x(2d² + 6d + 3) ≥ 0`.
- **General blocks.** The same proof gives the exact variance for any block size `c ≥ 2k` on
  the `k`-th power (`var_cyclePow_blocks`):
  `Var = Ȳ²[(p⁻¹ − 1)(c + d)² + (p⁻¹ − 1)²d²]/(cn)`. At `p = 1/2` this is
  `(c + 2d + 2d²/c)Ȳ²/n`, minimized near `c ≈ √2·d`, not at the paper's `c = d + 1`.
- `test_cycle_power_bound` (`k ≤ 4`, three values of `p`) and
  `test_ugander_cycle_power_exact_and_bound` (exact value, and the bound for random outcomes in
  `[0, 1]`) check this.

**How the Lean proof works.** `ZMod n` is relabeled as `ZMod (n/c) × Fin c` (block, offset;
`blockPt`), so translation by a block is an automorphism. The double sum
`∑ᵢⱼ((1 + x)^{|Sᵢ ∩ Sⱼ|} − 1)` becomes `n/c` times a sum over offset pairs of
`∑_δ((1 + x)^{|A ∩ (δ + B)|} − 1)`. The cluster sets `A` have only four shapes, `{0}`, `{−1, 0}`,
`{0, 1}` and `{−1, 0, 1}`, and an inclusion–exclusion over their points reduces each sum to sizes
and self-overlaps (`corr_single`, `corr_pair`, `corr_triple`).

### 3. The proof of Proposition 3.3 claims an "if and only if" that fails

**The claim.** The proof says "`π^{xx}_{ij} = πˣᵢπˣⱼ` if and only if `i` and `j` have no common
cluster neighbors". It adds that whenever `|Sᵢ ∩ Sⱼ| > 0`, `π^{xx}_{ij} > πˣᵢπˣⱼ` and
`π¹⁰ᵢⱼ < π¹ᵢπ⁰ⱼ` for full, `k`-neighborhood and `q`-fractional exposure.

**Only the "if" direction holds.** Take absolute `k = 0` exposure ("`i` is treated") on two
adjacent vertices in singleton clusters. Then `S₀ ∩ S₁ ≠ ∅`, but the exposures are independent
(`shared_cluster_indep_counterexample`, `test_prop_3_3_proof_iff_is_false`).

The degenerate `k = 0` is not essential. A genuine absolute `k = 2` counterexample: vertex 0 has
three neighbors in one cluster `B` and one in a cluster `C`, so `3X_B + X_C ≥ 2` reduces to `X_B`
and `C` is irrelevant to 0's exposure. A vertex `j` adjacent only to `C` has `C ∈ S₀ ∩ S_j`, yet
`π¹₀ⱼ = π¹₀π¹ⱼ = p⁴` (Python only:
`test_prop_3_3_proof_iff_fails_without_degenerate_threshold`).

**The proposition itself is fine.** It only needs the "if" direction, which is
`cov_htUnit_eq_zero`: local exposure conditions and disjoint cluster sets give uncorrelated HT
terms.

**The Lean version replaces `O(·)` with an explicit bound** (`var_htExp_le_of_bounded_degree`). With degrees at
most `Δ`, clusters of at most `c` units and outcomes in `[0, Y_M]`,

`Var(τ̂) ≤ Y_M²((Δ+1)²c + 1)[(p^{-(Δ+1)} − 1) + ((1−p)^{-(Δ+1)} − 1) + 2]/n`.

The count `(Δ+1)²c` of dependent units is the proof's argument made exact
(`card_depSet_le_bounded`).

### 4. Proposition 4.3's constants

**Statement and proof disagree on the constant.** The statement reads
`Var ≥ O(1/n)(p^{-(d+1)} + (1−p)^{-(d+1)} − 1)`, while the proof ends with
`(Y_m²/n)(p^{-(d+1)} + (1−p)^{-(d+1)} − 2)`. `O` should be `Ω`.

**Both bounds hold, and a sharper one does too.** The proof drops the diagonal of eq. (5), which
contributes `+2∑ᵢ Y¹ᵢY⁰ᵢ/n² ≥ 2Y_m²/n`. Keeping it gives
`Var ≥ (Y_m²/n)(p^{-(d+1)} + (1−p)^{-(d+1)})` (`le_var_htExp_fullExp`). The stated and proved
forms follow as `le_var_htExp_fullExp_sub_one` and `le_var_htExp_fullExp_sub_two`.

**The sharp form is attained.** With no edges and constant outcomes it holds with equality.

**Two generalizations are proved.**

- The lower bound holds for any clustering, with `|Sᵢ|` in place of `d + 1`
  (`var_htExp_fullExp_ge`).
- For arbitrary degrees, `Var ≥ (Y_m²/n²)∑ᵢ(p^{-(dᵢ+1)} + (1−p)^{-(dᵢ+1)})`
  (`var_fullExp_vertex_ge`), matching the paper's remark.

**The only assumption used is `Y_m ≥ 0`.** The paper assumes `Y_m > 0`.

**Positive association comes from closed forms.** The proof needs `π^{xx}_{ij} ≥ πᵢπⱼ` and
`π^{xy}_{ij} ≤ πˣᵢπʸⱼ`. For full exposure these follow from the exact joint probabilities
`p^{|Sᵢ∪Sⱼ|}`, `(1−p)^{|Sᵢ∪Sⱼ|}` and `1[Sᵢ ∩ Sⱼ = ∅]p^{|Sᵢ|}(1−p)^{|Sⱼ|}`, with no Harris
inequality (`fullExp_assoc_*`).

### 5. Proposition 4.4: correct, with a loose exponent

**Every step of the proof checks out:**

- `π¹ᵢ ≥ p^{κ³}` (Proposition 4.2 plus nesting under full exposure);
- dependent units lie in `B₆(i)`, so at most `κ⁵(d+1)` of them (`depSet_subset_ball_six`,
  `card_depSet_le`);
- `π¹¹ᵢⱼ ≤ p` (`jointProb_threshExp_true_le`);
- `−(π¹⁰/(π¹π⁰) − 1) ≤ 1`.

**The exponent is looser than needed.** From these bounds the ratio is
`π¹¹ᵢⱼ/(π¹ᵢπ¹ⱼ) ≤ p/p^{2κ³} = p^{1−2κ³}`, while the paper writes `p^{−2κ³−1}`. That is larger
when `p < 1`, so the stated bound is still valid.

**Proved as stated** (`var_htExp_threeNet_le`). The Lean version sums the paper's three bounds:

`Var ≤ (Y_M²/n)[(p^{-κ³} − 1) + κ⁵(d+1)(p^{−2κ³−1} − 1)] + (same with 1 − p) + (2Y_M²/n)[κ⁵(d+1) + 1]`.

It holds for any threshold exposures with thresholds at most the degree: full, absolute `k` and
fractional `q ≤ 1`. `var_htExp_threeNet_fullExp_le` specializes it to full exposure.

**A sharper bound** (`var_htExp_threeNet_le_floor`) uses `π_ij ≤ min(πᵢ, πⱼ)`, so the pairwise
inflation is at most `p^{−⌊κ³⌋}`:

`Var ≤ (Y_M²/n)(κ⁵(d+1) + 1)[(p^{−⌊κ³⌋} − 1) + ((1−p)^{−⌊κ³⌋} − 1) + 2]`.

**Where regularity enters.** The proofs use `d`-regularity only through `|B₁(v)| = d + 1`.
The paper's closing remark, that a linear bound holds for arbitrary degrees, is
`var_htExp_threeNet_le_of_maxDeg`: `κ⁶` clusters per neighborhood (`card_clusSet_le_pow_six`, via
the "bounded gradient" `d_w + 1 ≤ κ³(d_c + 1)` for `c ∈ B₃(w)`) and `κ⁵(Δ+1)` dependent units.

**Where boundedness enters.** Outcomes are assumed in `[0, Y_M]`. The paper assumes
`[Y_m, Y_M]` with `Y_m > 0`. The upper bound needs only nonnegativity, because negative
pairwise terms are bounded by zero (`mul_mul_le_of_bounds`).

`test_prop_4_4_bounds` checks the chain `Var ≤ sharp ≤ paper` on a torus and two cycle powers
under the greedy 3-net clustering.

### 6. Proposition 4.2 and the 3-net clustering

**The proof is correct.** `ThreeNet` records the output of the greedy marking:

- centers are pairwise outside each other's 2-balls;
- 2-balls cover the graph;
- each vertex is assigned to a nearest center.

**The two intermediate claims are proved:**

- `C_j ⊆ B₂(v_j)` (`ThreeNet.mem_ball_two_assign`);
- `B₁(v_i) ∩ B₁(v_j) = ∅` (`ThreeNet.disjoint_cnbhd`).

**The counting step is `ThreeNet.sum_deg_le_card_ball_four`.** The closed neighborhoods of the
centers of clusters meeting `B₁(w)` are disjoint subsets of `B₄(w)`.

**`ThreeNet.exists_` shows the hypotheses can be met.** A 3-net clustering exists on every
finite graph: take a maximal 2-separated set of centers.

The greedy procedure itself is not formalized; any run of it yields a `ThreeNet`.

### 7. Smaller points

- **§3.1.** "the probability of network exposure to treatment simply becomes
  `Pr(Z ∈ σ⁰ᵢ) = p^{|Sᵢ|}` and to control becomes `Pr(Z ∈ σ¹ᵢ) = (1−p)^{|Sᵢ|}`": the superscripts
  are swapped.
- **Eq. (4) preamble.** `π^{xy}_{ij} := Pr[Z ∈ (^x_i ∪ σ^y_j)]` should be `σˣᵢ ∩ σʸⱼ`, and eq.
  (5) has `Yᵢ(^0_i)`. Both are typos.
- **Eq. (5)'s diagonal term `−∑ᵢ Y¹ᵢY⁰ᵢ`** needs `σ¹ᵢ ∩ σ⁰ᵢ = ∅`. That holds for every
  neighborhood condition (`i` itself must be treated or control), but not in the "no effect" case
  `σ¹ᵢ = σ⁰ᵢ` allowed in §2. The all-pairs formula `var_htExp` needs no disjointness; `cov_hatY`
  assumes it.
- **Core exposure.** "A parsimonious solution … may be to consider heterogeneous
  max(degree, `k`)-core exposure" should be `min`, by analogy with neighborhood exposure: with
  `max`, a vertex of degree below `k` can never be exposed.
- **"Core exposure conditions are strictly stronger"** than neighborhood exposure: containment
  holds (`threshExp_of_coreExp`), but it isn't always strict (for example `q = 0`).
- **Definition 2.1.** The heterogeneous `k`-core is the maximal subgraph. `coreExp` defines
  membership as "some `W ∋ i` of `x`-units in which every `v ∈ W` has `≥ t_v` neighbors in `W`".
  The union of such sets has the same property, so this is membership in the maximal one.
  `test_core_exposure_definition_and_prop_3_2` checks it against peeling.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Prop 3.1 | corrected | moderate | The printed base case gives wrong probabilities (`0` for `p²`, `1 − p` for `(1−p)²`), so a reader implementing the dynamic program gets wrong exposure probabilities. Not `major`: the repair is one line (`f(0, T) = 1[T ≤ 0]`) and the `O(d_max · s)` runtime claim and the derivation above the recursion are right. |
| §4.1 cycle variances | corrected | moderate | Both constants are half the true values and the `O(1/n²)` remainder is false, so the printed variance numbers are wrong. Not `major`: the same factor hits every `c ≥ 2` and the `c = 1` constant, so Figure 2(b) and the conclusion that `c = 3` is optimal survive. |
| Prop 3.3 | asStated | moderate | The proposition is right but its proof claims `π_ij = πᵢπⱼ` iff `Sᵢ ∩ Sⱼ = ∅`, and the "only if" fails for absolute-`k` exposure. A wrong proof step with the conclusion intact. |
| §3.1 full-exposure probability | asStated | nit | `σ⁰` and `σ¹` are swapped in the text. |
| Eqs (3)–(5) | asStated | nit | `π^{xy}_{ij}` is defined with `∪` for `∩`, and (5) has `Yᵢ(^0_i)`; typos only. |
| Prop 4.3 | asStated | nit | The statement writes `O` for `Ω` and statement and proof end with different constants; both are valid and a sharper bound holds. |
| Prop 4.4 | asStated | remark | Every step checks out; one exponent is looser than needed and a sharper bound is proved. |
| §4.1 cycle powers bound | asStated | remark | The bound is correct with room to spare; the exact value is found. |
| §3.1 `max`-degree core exposure | not formalized | minor | Should read `min`; with `max` a vertex of degree below `k` can never be exposed. Easy to repair. |
| §2 core exposure strictly stronger | not formalized | nit | Containment holds but is not always strict. |

## Not formalized, and why

- **Component exposure, and "fractional 1-core = component exposure".** Not formalized. It would
  need connected components, which the hop-ball API gives as `⋃ᵣ B_r(i)`. Nothing else in the
  paper uses it.
- **Monte Carlo core-exposure probabilities** (§3.1). The paper only mentions these.
- **The greedy marking procedure** of §4.2, as an algorithm. `ThreeNet` records its output
  properties; `ThreeNet.exists_` constructs one non-algorithmically.
- **Figure 2(c)** (simulated variance for cycle powers). This is a simulation, not a claim.
