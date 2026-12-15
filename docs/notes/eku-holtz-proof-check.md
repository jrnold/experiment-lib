# Proof check: when cluster randomization reduces bias (Eckles et al.; Holtz et al.)

**Date:** 2026-09-29
**Sources:**

- Eckles, Karrer & Ugander, "Design and analysis of experiments in networks:
  reducing bias from interference", arXiv 1404.7530, LaTeX
  `bias_reduction_arxiv.tex`:
  - Theorem 2.1 (`prop:linear_bias_reduction_design`, §2.4.1);
  - the Appendix theorem `prop:linear_bias_reduction_design_balanced`
    ("Bias reduction from design: balanced linear case").
- Holtz, Lobel, Lobel, Liskovich & Aral, "Reducing interference bias in online
  marketplace experiments using cluster randomization", *Management Science*
  71(1):390–406 (2025), pp. 394–396:
  - Proposition 1, Definition 1 and Proposition 2;
  - the proof of Proposition 1, Online Appendix C (pp. 8–9 of the e-companion
    `mnsc.2020.01157.sm1.pdf`, retrieved from the INFORMS supplemental page on
    2026-09-30), checked in §1a.

**Method.**

- **Read by hand:** every statement and proof listed above.
- **Numerical checks:** exact enumeration in
  `tests/test_exact_bias_reduction.py` and, for the gap between the difference in
  means and HT, `tests/test_exact_hajek_gap.py`.
- **Lean (M12):** every positive result below is proved, and every counterexample is
  checked, in `lean/ClusterSel/BiasReduction.lean`,
  `lean/ClusterSel/BalancedBias.lean` and, for the difference in means,
  `lean/ClusterSel/DiffInMeans.lean` (M12d) and `lean/ClusterSel/HajekGap.lean`
  (M41b).

## Summary

  | Claim                                                       | Verdict                                                                                                                                                                                     |
  | ----------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
  | EKU Theorem 2.1 (Bernoulli cluster randomization)           | **True**, under a weaker assumption than stated                                                                                                                                             |
  | Holtz et al. Proposition 1 (opposite-signed direct effects) | **True for HT**; the condition on the diagonal is unnecessary. **False as stated** (for the difference in means; `holtz_prop1_dim_counterexample`), and the Appendix C proof treats only HT |
  | EKU Appendix theorem (balanced design)                      | **The proof is wrong**; with the correct probability, bias reduction is exactly zero                                                                                                        |
  | Holtz et al. Proposition 2 (ranking by a proxy matrix)      | **False**; true only for a proxy that is a positive multiple of `B`                                                                                                                         |

## Setting

`E[Y_i(z)] = a_i + Σ_j B_ij z_j`. The GATE is `(1/N) Σ_ij B_ij`. The estimand
`τ_ITR` in EKU is `(1/N) Σ_i (E[Y_i | Z_i = 1] − E[Y_i | Z_i = 0])`. It equals the
expectation of the Horvitz–Thompson estimator
`(1/N) Σ_i (Z_i/p − (1 − Z_i)/(1 − p)) Y_i`, so everything below is exact for HT.
The literal ratio difference-in-means estimator under a Bernoulli design has an
additional O(1/K) ratio bias (future-analysis §5), which neither paper treats.

## 1. EKU Theorem 2.1 and Holtz et al. Proposition 1: true

**The exact bias** (Lean `bias_linB`, for any `p` and any baselines `a`):

```
E[τ̂_HT] − GATE = −(1/N) Σ_ij B_ij 1[C(i) ≠ C(j)] = −cutMass(B, C)/N.
```

EKU's proof computes exactly this. It follows that Holtz et al.'s cluster quality
`Q_C(B) = |Σ_ij B_ij 1[C(i) ≠ C(j)]|` (Definition 1) *is* `N·|bias|`, not just an
indicator of it.

**Only one assumption is needed:** the off-diagonal entries of `B` (the spillovers)
share a sign (`OneSignedSpillovers`). Two stated assumptions can be dropped.

- **EKU's monotonicity of `Y_i(z, u)` in `z`** (and `B_ii ≥ 0`). The diagonal
  never enters the bias, because a unit always shares its own cluster.
- **Holtz et al.'s requirement that the diagonal entries share a sign.** It is not
  needed, for the same reason. What Holtz et al. add over EKU is that the spillovers
  may be negative (competition), which is the case that matters for marketplaces.

**The sign condition can't be dropped.** On 3 units with
`B = [[1, 1, −1], [0, 1, 0], [0, 0, 1]]` and clustering `{0,1},{2}`, GCR has
|bias| = 1/3 and independent assignment is unbiased (`mixed_sign_counterexample`).

**An extension:** coarsening a clustering never increases |bias| under one-signed
spillovers (`abs_bias_antitone_coarsen`). Independent assignment is the finest
clustering, so the theorem is the special case `clus₁ = id`.

**Wording:** EKU's statement says "for *some* mapping of vertices to clusters". The
proof and their footnote give it for *every* mapping, which is what's formalized.

## 1a. Holtz et al. Online Appendix C (proof of Proposition 1)

**What it computes.** For each unit, `E[Y_i | z_i = 1] − E[Y_i | z_i = 0]`, averaged
over units: EKU's `τ_ITR`, which is `E[τ̂_HT]`. Eq. (11) gives `(1/N) Σ_i B_ii`
under independent assignment and eq. (12) gives `(1/N) Σ_ij B_ij 1[C(i) = C(j)]`
under Bernoulli cluster randomization. Both are right and agree with `bias_linB`.

**Findings.**

1. **The proof is for HT, but the proposition is stated for the difference in
   means (p. 394), and for the difference in means it is false.** Take 3 units with
   zero baselines and diagonal, one spillover `B_21 = 1` (so `Y_2 = z_1`), clusters
   `{0,1},{2}` and `p = 1/2`. Conditional on both arms being nonempty, `E[DIM]` is
   `−1/2` under GCR and `−1/6` under independent assignment, against `GATE = 1/3`,
   so the |bias| is `5/6` and `1/2`. This was checked by hand and in
   `test_holtz_prop1_false_for_difference_in_means`. `B` meets both sign conditions.
   The diagonal does not matter (DIM and GATE move together), and `B_21 = −1` flips
   both biases to `+5/6` and `+1/2`, so the marketplace case fails too
   (`test_holtz_prop1_dim_counterexample_any_diagonal_and_sign`).
   In random trials with `a = 0` and one-signed `B` (N ≤ 6), about half violate the
   claim. The gap is the difference in means' ratio bias from random arm sizes (see
   Setting). It is a finite-sample failure, not an asymptotic one, provided the
   largest cluster's share of the units vanishes: the gap tends to 0 when
   `H = Σₖ nₖ²/n² → 0`, but a growing number of clusters alone is not enough (Lean
   M41b below).
2. **Absolute values are dropped between eqs. (13) and (14).** Eq. (14),
   `Σ B_ij 1[C(i) ≠ C(j)] ≤ Σ B_ij 1[i ≠ j]`, follows from the "superset" argument
   only when the spillovers are nonnegative. With nonpositive spillovers it is false:
   two units in one cluster with `B_12 = B_21 = −1` give `0 ≤ −2`
   (`test_holtz_appendix_c_eq14_needs_absolute_values`). The absolute-value form
   holds for either sign, which is how `abs_bias_le_indep` proves it. So the
   conclusion survives for HT, but the printed argument covers only positive
   spillovers, and negative spillovers are the marketplace case the paper stresses.
3. **The diagonal condition is never used,** which confirms that it is unnecessary
   (above).
4. **Typos.** The last line of eq. (11) drops the `1/N`, and eqs. (11)–(12) write
   `j ≠ 1` for `j ≠ i`. The argument also runs from the conclusion to eq. (14)
   ("if … then … which implies"). That is valid here only because every step is
   reversible once the absolute values are kept.

**Lean (M12d, `DiffInMeans.lean`).** `dim` is the difference in means with the
total convention (0 when an arm is empty), and `condE D (BothArms clus) (dim clus μ)`
is `E[DIM | both arms nonempty]`, the convention above and in the Python
(`condE_dim`: it equals `E[dim]/Pr(both arms nonempty)`).

- `holtz_prop1_dim_counterexample` formalizes finding 1: `B` has one-signed
  off-diagonal and diagonal entries, the conditional biases are exactly `−5/6`
  (clusters) and `−1/2` (independent), and the HT biases are both `−1/3`
  (`bias_linB`). `holtz_prop1_dim_counterexample_total` gives `−7/12` and `−11/24`
  under the total convention, so the failure does not come from conditioning.
- The difference in means is location invariant (`dim_add_const`,
  `condE_dim_add_const`), and its arm means are Aronow & Samii's Hájek ratios for
  the exposure mapping "own cluster's arm" (`treatedMean_eq_hajek`,
  `controlMean_eq_hajek`, and `dim_eq_hajekEffect` with M16's `hajekEffect` when
  there is no interference).

**Lean (M41b, `HajekGap.lean`): when the gap vanishes.** The claim that the gap
between `E[DIM | both arms nonempty]` and `E[τ̂_HT]` vanishes "as the number of
clusters grows" is false as stated. The corrected condition is `H → 0`, where
`H = Σₖ nₖ²/n²` (`shareH`). It needs no concentration argument beyond M23's
second-order Hartley–Ross expansion and Cauchy–Schwarz. Everything below holds for any
outcomes bounded by `Y`, with or without interference, under Bernoulli(`p`) cluster
randomization.

- `abs_hajekLeadGen_le`: the leading term satisfies
  `|L₁ − L₀| ≤ 2Y √(p(1 − p)) (1/p² + 1/(1 − p)²) √H`. It is
  `L = −Cov(u − R v, v)/(E v)²` (`ratioLead_eq_neg_cov`), and `|u − R v| ≤ 2Y n`, so
  Cauchy–Schwarz bounds it (`abs_ratioLead_le`). With interference the rate is `√H`,
  not `H`. Take singleton clusters and give every unit the outcome `sign(B₁ − pn)`.
  Then DIM is 0 and `E τ̂_HT ≈ 2√(2/π)/√n` at `p = 1/2`
  (`test_singletons_gap_vanishes_at_sqrt_h_rate`). Without interference M23 already
  gives `O(H)`.
- `abs_dim_sub_ht_le`: the gap is at most `gapBound p Y H K'`, which is
  `2Y √(p(1 − p)) (1/p² + 1/(1 − p)²) √H + 2Y((1 − p)/p + p/(1 − p)) H + Y q + 2Y q/(1 − q)`,
  with `q = (1 − p)^{K'} + p^{K'} < 1` and `K'` the number of nonempty clusters.
- `one_le_card_image_mul_shareH`: `K' H ≥ 1`, so `H → 0` forces `K' → ∞` and `q → 0`.
- `tendsto_dim_sub_ht`: along any sequence of experiments with nonempty populations,
  a common outcome bound and `shareH → 0`, the gap tends to 0. Sufficient conditions:
  - `tendsto_dim_sub_ht_of_maxShare`: the largest cluster's share tends to 0. This is
    equivalent to `H → 0`, because `(max share)² ≤ H ≤ max share`.
  - `tendsto_dim_sub_ht_of_bounded`: clusters of at most `s` units and `K' → ∞`.
- `tendsto_dim_sub_ht_singletons`: singleton clusters on `Fin (k + 1)`, with any
  bounded outcomes and any interference. This shows that the hypotheses are satisfiable.
- **Counterexample: many clusters, no convergence** (`giant_gap_le`,
  `giant_counterexample`). Put `N` units in one cluster with outcome 1 and `N` more
  units in singleton clusters with outcome 0. There is no interference and no effect,
  so the average effect and `E τ̂_HT` are 0. `K' = N + 1 → ∞`, but `H ≥ 1/4`.
  - **Lean:** `E[DIM | both arms] ≤ (3p − 1)/2 + (1 − p)^{N+1}/2` whenever the right
    side is `≤ 0`. At `p = 1/4` this is at most `−1/16` for every `N ≥ 7`. So for every
    `p < 1/3` the gap does not tend to 0.
  - **Exactly (Python):** the gap tends to `p/(1 + p) − (1 − p)/(2 − p)`, which is
    `−8/35 ≈ −0.229` at `p = 1/4` and nonzero for every `p ≠ 1/2`. At `p = 1/2`,
    flipping every assignment negates DIM, so this zero-effect example is unbiased.
    With effect `y₁ = 1`, `y₀ = 0` on the big cluster, the gap tends to
    `p/(1 + p) − 1/2 = −1/6` instead (`test_giant_counterexample`,
    `test_giant_limit_nonzero_except_half` in `tests/test_exact_hajek_gap.py`).

## 2. EKU Appendix (balanced design): the proof is wrong

**Design:** `N_C` equal-size clusters, half of them treated by complete randomization.

**The fixed-clustering formula is correct.** Lean `E_tauHat_balanced` proves it for
any number `n₁` of treated clusters, not only `N_C/2`, with `p = n₁/K`:

```
E[τ̂_HT] = (1/N) Σ_ij B_ij (1[same] − 1[different]/(K − 1)),
bias    = −(K/(K − 1)) · cutMass(B, C)/N          (`bias_balanced`).
```

With equal-size clusters, HT at `p = n₁/K` equals the difference in means, because
both group sizes are fixed (`dim_eq_tauHat_of_card`, pointwise). Both arms are then
always nonempty (`Pr_bothArms_balanced`), so the difference in means has exactly
HT's bias (`bias_dim_balanced`). Whether clustering reduces it is the same
condition as for HT (`abs_bias_dim_balanced_le_iff`, below), and the fixed-clustering
counterexample below applies to it unchanged (`balanced_dim_fixed_counterexample`).
So Holtz et al.'s Proposition 1 does not carry over to the balanced design for
either estimator.

**A fixed clustering can increase bias,** as EKU acknowledge in the text. With 4 units,
spillovers only on the pairs {0,2} and {1,3}, and clusters {0,1},{2,3}, the bias is
−2 against −4/3 for balanced independent assignment
(`balanced_fixed_counterexample`).

**The random-clustering step has an arithmetic error.** EKU average over a uniformly
random equal-size clustering and write, for `i ≠ j`,

```
Pr(C(i) = C(j)) = (N/N_C − 1)/N.
```

The correct value is `(N/N_C − 1)/(N − 1)`: the other `N/N_C − 1` members of `i`'s
cluster are drawn from the other `N − 1` units. Enumerating all equal-size
clusterings of 8 units into 4 clusters gives 1/7, while EKU's formula gives 1/8.

**Consequences:**

- **With the correct probability, the reduction is exactly zero.** The cross-pair
  coefficient becomes `(qK − 1)/(K − 1) = −1/(N − 1)`, which is identical to balanced
  independent assignment (`balanced_random_eq_indep`). A clustering drawn without
  regard to `B` can't reduce bias, as expected.
- **With EKU's own (wrong) probability, the conclusion still doesn't follow.** Their
  closed form `−N_C/((N_C − 1)N)` is *more* negative than independent assignment's
  `−1/(N − 1)` whenever `N_C < N`, so it implies more bias, not less. On the 8-unit
  example it gives −0.293 against −0.197.

**The correct statement:** under the balanced design, bias reduction depends entirely
on the clustering capturing `B`. It needs
`(K/(K − 1))·cutMass(B, C) ≤ (N/(N − 1))·cutMass(B, id)`, and nothing guarantees
that for an arbitrary clustering. EKU's closing remark, that meaningful reduction
"depends only on the clustering's relationship to the values B_ij", survives. The
theorem as stated does not.

## 3. Holtz et al. Proposition 2: false

**The claim:** suppose `B, P ∈ [0, 1]` entrywise and `P_ij = f(B_ij)` with `f`
convex and increasing. Then `Q_C1(P) ≤ Q_C2(P) ⇒ Q_C1(B) ≤ Q_C2(B)`.

**A counterexample** (`holtz_convex_proxy_counterexample`):

- Take `f(x) = x²` and 4 units with `B_01 = B_23 = 0.6`, `B_02 = 1`, `B_13 = 0.1`, all
  other entries 0.
- Let C1 = {0,2},{1,3} and C2 = {0,1},{2,3}.
- Then `Q_C1(P) = 0.72 ≤ 1.01 = Q_C2(P)`, but `Q_C1(B) = 1.2 > 1.1 = Q_C2(B)`.

**Why it fails:** a convex `f` overweights large entries. A clustering that cuts one
large spillover then looks worse under `P` than one that cuts several moderate ones,
even when the moderate ones add up to more. Composing sums with a nonlinear
monotone map doesn't preserve their order. For every `B`, the order is preserved only
when `f` is linear through the origin; that case is `quality_order_linear_proxy`.

**For practice:** the Airbnb proxy, co-occurrence of PDP views, supports only the
weaker, model-conditional claim in their footnote 10. Ranking clusterings by
`Q_C(P)` is sound only if `P ∝ B`. This is the same issue clustersel faces with a
validation graph standing in for spillovers (a held-out `b_n` is `cutMass` for
`B_ij = φ A_ij/d_i`).

## Relevance to clustersel

- **M3 is a special case of M12a.** `bias_linearOutcome_equal` (bias `−φ·b_n`) is
  `bias_linB` with `B_ij = φ·A_ij/deg_i` off the diagonal.
- **Nested candidate menus.** Under one-signed spillovers, coarsening never
  increases bias, so nested candidates such as Louvain resolution levels and
  agglomerative merges are ordered by bias with no data. Only variance and power
  need the validation window. Selection is informative only because variance moves
  the other way.
- **Negative spillovers.** Holtz et al.'s marketplace setting (competition) keeps
  the guarantee. Mixed-sign spillovers, such as complements and substitutes in one
  market, do not.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index"). Assigned 2026-12-10 when the paper was tagged. Only Eckles, Karrer & Ugander's results are tagged (`Papers/EcklesKarrerUgander/Paper.lean`); Holtz et al.'s Propositions 1 and 2 are in the same folder but belong to another paper and are not tagged.

| Result | Verdict | Severity | Why |
|---|---|---|---|
| EKU Appendix (balanced design) | corrected | moderate | The fixed-clustering formula is right, but the random-clustering step has a wrong co-membership probability and the stated reduction is exactly zero. Moderate is our judgment: the headline claim fails (the bias reduction is exactly zero), but it is an appendix result; the paper's main message (Theorem 2.1) survives. |
| EKU Theorem 2.1 | asStated | remark | True under a weaker assumption than stated (no monotonicity), for every clustering rather than "some" mapping. |
