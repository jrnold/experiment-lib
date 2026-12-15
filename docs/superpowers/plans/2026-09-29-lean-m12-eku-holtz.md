# Lean M12: when cluster randomization reduces bias (Eckles et al.; Holtz et al.)

**Date:** 2026-09-29
**Status:** awaiting owner approval
**Sources:**

- Eckles, Karrer & Ugander (2017), arXiv 1404.7530: Theorem 2.1
  (`prop:linear_bias_reduction_design`) and Appendix "Bias reduction from design:
  balanced linear case" (`prop:linear_bias_reduction_design_balanced`). Checked
  against the arXiv LaTeX.
- Holtz, Lobel, Lobel, Liskovich & Aral (2025), *Management Science* 71(1):390–406:
  Proposition 1, Definition 1 and Proposition 2 (pp. 394–396). Checked against the
  published PDF. Their proof of Proposition 1 is in Online Appendix C, which I could
  not retrieve, so the check below covers the statements only.

## What the papers claim

- **EKU Theorem 2.1.** Take a linear model `E[Y_i(z)] = a_i + Σ_j B_ij z_j` with
  `B_ij ≥ 0`. Under Bernoulli(p) cluster randomization, the absolute bias of
  `τ_ITR` is at most its bias under independent Bernoulli(p) assignment. The
  theorem says "for some mapping", but the proof and a footnote show it holds for
  every mapping.
- **EKU Appendix (balanced).** The same claim for balanced GCR, where exactly
  `N_C/2` of the equal-size clusters are treated. It is proved by averaging over a
  uniformly random equal-size clustering.
- **Holtz et al. Proposition 1.** The claim of Theorem 2.1 when the diagonal entries
  of `B` share a sign and the off-diagonal entries share a sign, possibly the
  opposite one. It is stated for the difference-in-means estimator.
- **Holtz et al. Definition 1.** Cluster quality is `Q_C(B) = |Σ_ij B_ij 1[C(i) ≠ C(j)]|`.
- **Holtz et al. Proposition 2.** Suppose `B, P ∈ [0,1]` entrywise and
  `P_ij = f(B_ij)` with `f` convex and increasing. Then
  `Q_C1(P) ≤ Q_C2(P) ⇒ Q_C1(B) ≤ Q_C2(B)`.

## What the pre-check found (exact enumeration, `scratchpad/verify.py`)

1. **Theorem 2.1 and Proposition 1 hold exactly for Horvitz–Thompson, for any `p`.**
   The data are 300 random `B` with 6 units, off-diagonal entries of one sign, and an
   arbitrary diagonal. `max(|bias_gcr| − |bias_ind|) = 0`. Three things follow.
   - `E[τ̂_HT] = (1/N) Σ_ij B_ij 1[C(i)=C(j)]`, which is also EKU's `τ_ITR`. So the
     bias is `−Q_C(B)/N` in signed form: Holtz's quality measure *is* the bias.
   - Neither EKU's monotonicity assumption nor Holtz's diagonal-sign assumption is
     needed. Only the off-diagonal sign condition matters.
   - With mixed-sign off-diagonal entries the claim fails. With 3 units, GCR has
     bias 1/3 and independent assignment has bias 0.
2. **The EKU balanced appendix is wrong as proved.**
   - For a *fixed* clustering, balanced GCR can increase the bias (EKU say so in
     the text). With 4 units, `B` on the cross pairs only and clusters {0,1},{2,3}:
     the GCR bias is −2 and the balanced independent bias is −4/3. EKU's
     fixed-clustering formula (coefficient `−1/(N_C−1)` on cross-cluster pairs) is
     correct.
   - For a *random* clustering, the proof uses `Pr(C(i)=C(j)) = (N/N_C − 1)/N`. The
     correct value is `(N/N_C − 1)/(N − 1)`, confirmed by enumerating all
     equal-size clusterings of 8 units into 4 clusters: 1/7, against EKU's 1/8.
     With the correct value, E[GCR] equals balanced independent assignment
     **exactly** (−0.19745 in both cases). A clustering that ignores `B` reduces
     no bias, as intuition suggests.
   - With EKU's own (wrong) value their closed form gives *more* bias than
     independent assignment (−0.293 vs −0.197), so their conclusion does not follow
     even from their own algebra.
3. **Holtz et al. Proposition 2 is false.** Take `f(x) = x²` and 4 units with
   `B_01 = B_23 = 0.6`, `B_02 = 1`, `B_13 = 0.1`, clustering C1 = {0,2},{1,3} and
   C2 = {0,1},{2,3}. Then `Q_C1(P) = 0.72 ≤ 1.01 = Q_C2(P)`, but
   `Q_C1(B) = 1.2 > 1.1 = Q_C2(B)`. Order is preserved for every `B` only when `f` is
   linear through the origin (`f(x) = c·x` with `c > 0`).

## Theorems (new file `ClusterSel/BiasReduction.lean`)

These reuse `design`, `tauHat` and `gate` from `Estimator.lean`, the pair lemmas
`E_pair_design`, `E_cross_design` and `E_own_cross_design`, and `completeRandomization`
with `completeRandomization_incl_pair` from Causalean.

### M12a: Bernoulli cluster randomization (EKU Theorem 2.1, Holtz Proposition 1)

- `linB (a : U → ℝ) (B : U → U → ℝ)`: the outcome `μ i z = a i + Σ_j B i j · [z j]`.
- `gate_linB`: `gate (linB a B) = (1/N) Σ_ij B_ij`.
- `E_tauHat_linB`: for `0 < p < 1` and any `a`,
  `E[tauHat] = (1/N) Σ_ij B_ij · 1[clus i = clus j]`.
- `bias_linB`: the bias is `−(1/N) Σ_ij B_ij · 1[clus i ≠ clus j]`, that is
  `−cutMass B clus / N`, with `|bias| = Q_C(B)/N`.
- `abs_bias_le_indep` (**main result**): if `∀ i ≠ j, 0 ≤ B i j`, or
  `∀ i ≠ j, B i j ≤ 0`, then `|bias clus| ≤ |bias id|`. The diagonal is unrestricted.
  EKU 2.1 and Holtz Proposition 1 are corollaries.
- `abs_bias_antitone_coarsen` (extension): under the same sign condition, if
  `clus₂` coarsens `clus₁` (`clus₁ i = clus₁ j → clus₂ i = clus₂ j`), then
  `|bias clus₂| ≤ |bias clus₁|`. This covers nested menus such as Louvain
  resolution levels, and `abs_bias_le_indep` is the special case `clus₁ = id`.
- `mixed_sign_counterexample`: the 3-unit instance from pre-check 1, showing the sign
  condition can't be dropped.

### M12b: balanced cluster randomization (EKU Appendix)

- `balancedDesign K`: complete randomization of `K/2` of the `K` clusters.
- `E_tauHat_balanced`: for a fixed clustering with an even number `K ≥ 2` of
  clusters, `E[tauHat] = (1/N) Σ_ij B_ij (1[same] − 1[diff]/(K−1))`, which is EKU's
  fixed-clustering formula. At `p = 1/2` the HT estimator is the difference in
  means, since the group sizes are fixed only when the clusters are equal-sized.
  That assumption is needed and will be stated.
- `balanced_fixed_counterexample`: the 4-unit instance where balanced GCR increases
  the absolute bias.
- `balanced_random_eq_indep`: suppose a random clustering into `K` clusters of size
  `m` has `Pr(C(i) = C(j)) = (m−1)/(N−1)` for every `i ≠ j`. Then the expected
  estimate averaged over clusterings equals that of balanced independent
  assignment. The co-membership probability is taken as a hypothesis.
- *Stretch:* prove that the uniform distribution over equal-size clusterings has
  that co-membership probability. This needs a distribution on partitions that
  neither Mathlib nor Causalean provides, so it's optional.

### M12c: cluster quality with a proxy matrix (Holtz Proposition 2)

- `holtz_prop2_counterexample`: the pre-check 3 instance, stated with `f x = x²`
  (convex and increasing on [0,1]).
- `quality_order_linear_proxy`: the correct version. If `P = c • B` with `c > 0`,
  then `Q_C1(P) ≤ Q_C2(P) ↔ Q_C1(B) ≤ Q_C2(B)`.

## Python mirrors

Following the M2–M9 convention, add exact-enumeration tests to
`tests/test_exact_bias.py`:

- the HT expectation formula for random `B`;
- the sign-condition inequality and the coarsening monotonicity;
- the three counterexamples;
- the balanced fixed-clustering formula;
- equality of random balanced clustering with independent assignment (all
  equal-size clusterings of 8 units into 4 clusters).

Any `clustersel` helper, such as `cut_mass(B, labels)`, is added only if a test
needs it.

## Write-up

- Add `docs/notes/eku-holtz-proof-check.md`, in the style of
  `viviano-proof-check.md`. It records the three findings and the exact counterexamples.
- Update `lean/README.md` (the M12 row) and `future-analysis.md` §5.
- Update the lit-review sentences that repeat the flawed claims:
  - "Holtz et al. state an adapted version covering opposite-signed spillovers, but
    the notes did not reconcile the two conditions." This is now reconciled: only
    the off-diagonal sign matters.
  - The report's description of Proposition 2 as usable for ranking clusterings.

## Relevance to clustersel

- The M3 linear-exposure model is `linB` with `B_ij = φ·A_ij/deg_i` (plus the direct
  effect on the diagonal). So `bias_linB` is the matrix form of `−φ·b_n`, and
  `abs_bias_antitone_coarsen` says that under one-signed spillovers, merging
  clusters never hurts bias. The variance side of the trade-off lives in M4.
- The coarsening result also makes precise when the bias ranking of nested
  candidates is known without data.

## Out of scope

- The literal ratio difference-in-means estimator under Bernoulli designs, whose
  group sizes are random. It has O(1/K) ratio bias, already flagged in
  future-analysis §5, so M12a is stated for HT, which equals `τ_ITR` exactly.
- Holtz et al.'s Online Appendix C proof, which I couldn't retrieve.

## Order and size

1. M12a, the largest share of value; mostly reuses the M3 lemmas.
2. M12c, which is small.
3. M12b, which needs the complete-randomization pair algebra.
4. Python mirrors and notes.

Then run `lake build` and check that the axioms are the standard three.
