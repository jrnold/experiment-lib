# Proof check: average direct and indirect effects (Hu, Li & Wager)

**Date:** 2026-10-01
**Source:** Hu, Li & Wager, "Average direct and indirect causal effects under interference",
*Biometrika* 109(4), 1165–1172, 2022; doi:10.1093/biomet/asac008; arXiv:2104.03802. Citation
checked against Crossref (title, authors, volume, issue, pages) and the arXiv listing. LaTeX
`main.tex` from the arXiv source (the Biometrika-class manuscript), read in full:

- §1–2: Assumption 1, Definitions 1–4 (ADE, AIE, AOE, infinitesimal policy effect), Theorem 1,
  Remark 1;
- §3: the Hudgens–Halloran direct effect, `τ_IE(π, π')`, exposure-mapping contrasts, `τ_AMR`, and
  Remark 2 (the `1/n` scaling);
- §4: Examples 1–3; §5 (Discussion) and its three plotted settings (Figure 1);
- Appendix A (HT estimators, condition (A.2), Theorem 2) and Appendix B (proofs of Theorems 1–2
  and the derivations for Examples 1–3).

**Numbering.** Definitions 1–4 are `defi:ADE`, `defi:AIE`, `defi:AOE`, `defi:NUDGE`; Theorem 1
is `theo:overall`, Theorem 2 `theo:unbiased`. Remark 1 is the "accurate estimation" remark in §2,
Remark 2 the scaling remark in §3. Equations are cited by label (`exam1`, `exam3_targets2`,
`eq:HT-AIE`, `eq:network`, called (A.2) below).

**Method.**

- **Read by hand:** every statement and every proof in Appendix B.
- **Lean (M22):** paper-independent `lean/ClusterSel/BernoulliPoly.lean` (Bernoulli expectations
  as polynomials in `π`, their partial and diagonal derivatives) and `DirectIndirect.lean` (the
  estimands for any design, the `linB` and HT building blocks); paper-specific `HuLiWager.lean`
  (Theorems 1–2, §3, Remark 2), `HuLiWagerExamples.lean` (Examples 1–2 and the project bridge)
  and `HuLiWagerExample3.lean`. They build on Causalean's `DesignBased` designs (Bernoulli,
  complete randomization, compound two-stage), its Sävje–Aronow–Hudgens layer
  (`UnknownInterference.EATE`, `htEst_unbiased`, `E_htSummand`), and the project's
  `BiasReduction.lean` (M12, `linB`) and `LinearExposure.lean` (M3). All sorry-free; every main
  theorem depends only on `propext`, `Classical.choice`, `Quot.sound` (45 declarations checked
  with `#print axioms`).
- **Numerical checks:** `tests/test_exact_hu_li_wager.py` (45 tests, all passing). Designs are
  explicit probability tables over all assignments of 2–6 units, outcomes are random integer
  tables, everything in `fractions.Fraction`; derivatives of `E_π[Ȳ]` are taken on its exact
  polynomial.

**Modeling choices.**

- *Potential outcomes* are `y j z` for the full assignment `z : U → Bool`, as in Causalean's
  `UnknownInterference`. The pair effect `pairEffect y i j z = Yⱼ(wᵢ = 1; z₋ᵢ) − Yⱼ(wᵢ = 0; z₋ᵢ)`
  is the paper's building block; `ade`, `aie`, `aoe` take any `FiniteDesign (U → Bool)`, so
  non-Bernoulli designs (Example 3, cluster randomization) are covered.
- *Bernoulli expectations off `[0, 1]`.* Definition 4 differentiates `π ↦ E_π[Ȳ]`, which needs
  `π` in an open set. `bernPoly π f` is the same sum of products for every real `π`
  (`bernPoly_eq_E` on `[0, 1]ⁿ`), and `infEffect` differentiates it.
- *Structural models.* Noise `εᵢ` with `E(εᵢ | W) = 0` is read, as the paper says, structurally:
  `εᵢ` is part of the fixed potential outcome and does not depend on `w`.
- *Condition (A.2)* is imposed only for `i ≠ j` (`RespectsGraph`). Read literally for `i = j`
  with `E_ii = 0` it would rule out direct effects; the estimator never uses `j = i`.

## Summary

  | Claim                                                                             | Kind           | Verdict                                                                                                                                                                                                  |
  | --------------------------------------------------------------------------------- | -------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
  | Definition 3: `τ_AOE = τ_ADE + τ_AIE`                                             | identity       | **True** (`aoe_eq_ade_add_aie`)                                                                                                                                                                          |
  | §2: without interference, `τ_ADE` is the ATE and `τ_AIE = 0`                      | identity       | **True**, any design (`ade_sutva`, `aie_eq_zero_of_noInterference`)                                                                                                                                      |
  | §2: `τ_ADE` is Sävje et al.'s estimand                                            | identity       | **True** (`ade_eq_EATE`: Causalean's `EATE`)                                                                                                                                                             |
  | **Theorem 1**: `τ_AOE(π) = τ_INF(π)` in a Bernoulli design                        | identity       | **True** (`infEffect_eq_aoe`); also for every real `π` as polynomials (`infEffect_eq_sum_margEffect`)                                                                                                        |
  | §2: with constant `π`, `τ_INF = d/dπ₀ E_{π₀}[Ȳ]`                                  | identity       | **True** (`infEffect_const`, `deriv_bernPoly_const_eq_aoe`)                                                                                                                                                       |
  | Appendix A: HT estimator of `τ_ADE` is unbiased (Bernoulli)                       | unbiasedness   | **True** (`hlw_ht_ade_unbiased`, via Causalean `htEst_unbiased`)                                                                                                                                         |
  | **Theorem 2**: HT estimator of `τ_AIE` is unbiased under (A.2) (Bernoulli)        | unbiasedness   | **True** (`E_htAIE_eq_aie_of_respectsGraph`); (A.2) is needed (`htAIE_biased_of_missing_edge`); vacuous with the complete graph (`E_htAIE_eq_aie_complete`)                                                                          |
  | §3: `τ_HH,DE = τ_ADE` in a Bernoulli design                                       | identity       | **True** for `π ∈ (0, 1)ⁿ` (`hhDE_bernoulli`)                                                                                                                                                            |
  | §3: under complete randomization `τ_HH,DE ≠ 0` is possible with no direct effects | existence      | **True** (`hh_crd_counterexample`: `τ_ADE = 0`, `τ_HH,DE = −1/2`)                                                                                                                                        |
  | §3: display of `τ_IE(π, π')`                                                      | definition     | **Typo**: both terms use `E_π`, so it is identically zero (`ieContrast_self`); intended `E_π − E_π'`                                                                                                     |
  | §3: normalizing like `τ_AMR` "would invalidate Theorem 1"                         | counterexample | **True** (`amr_normalization_counterexample`)                                                                                                                                                            |
  | **Remark 2**: `Yᵢ(w) = (∑wⱼ − nπ)/√(nπ(1 − π))` gives `τ_AIE = √n`                | identity       | **False.** `τ_AIE = (n − 1)/√(nπ(1 − π))` (`remark_aie`); `n = 4`, `π = 1/2` gives `3`, not `2` (`remark_aie_counterexample`). The point (it diverges like `√n`) stands                                  |
  | Example 1: `τ_ADE = β₂`, `τ_AIE = β₃`, any design                                 | identity       | **True when every unit has a neighbour** (`ade_aie_limOutcome`); in general `τ_AIE = β₃ · #{units with a neighbour}/n` (`aie_limOutcome_eq`). The model's `0/0` makes this an implicit assumption, not an error |
  | Example 2: `τ_ADE = mean βᵢ`, `τ_AIE = (1/n)∑ᵢ∑_{j≠i} νᵢⱼ`, any design            | identity       | **True** (`ade_aie_satOutcome`; the model is M12's `linB`, `satOutcome_eq_linB`)                                                                                                                               |
  | Example 3 (`exam3_targets2`), two-stage design                                    | identity       | **True** (`ade_aie_twoStage_expoOutcome`), and for any design treating at most one unit per cluster with equal marginals (`ade_expoOutcome_eq`, `aie_expoOutcome_eq`)                                                                |
  | Example 3: intermediate line of the AIE derivation                                | derivation     | **Wrong coefficient** on `τ_SPILL,0`; equals the right one only at `ρ = 1/2` (`printed_spill_coef_eq_iff`). The final display is right                                                                   |
  | Example 3: "`τ_ADE` is approximately `τ_SPILL,0` times …"                         | text           | **Typo** for `τ_AIE/(m − 1)`                                                                                                                                                                             |
  | Consistency / CLT                                                                 | asymptotics    | **None in the paper.** Its remarks defer to Sävje et al. and Li & Wager (2022, AoS)                                                                                                                      |
  | *New:* cluster HT bias under `linB` is `−AIE_cross`                               | identity       | `ht_bias_linB_eq_neg_aieCross`, `E_tauHat_linB_eq` (§6)                                                                                                                                                  |
  | *New:* AIE, cross-cluster AIE, AOE − GATE under the linear exposure model         | identity       | `aie_linearOutcome`, `aieCross_linearOutcome`, `aoe_linearOutcome_sub_gate`, `bias_linearOutcome_eq_aieCross` (§6)                                                                                       |

## 1. Definitions 1–3 — consistent

- `τ_AOE = τ_ADE + τ_AIE` splits the double sum into its diagonal and off-diagonal parts
  (`aoe_eq_ade_add_aie`).
- Without interference (`sutvaOutcome`), every off-diagonal pair effect is zero, so
  `τ_AIE = 0`, and `τ_ADE` is the ATE (`ade_sutva`), for every design.
- `τ_ADE` is `D.E (ACATE y)`, Causalean's `EATE` for Sävje, Aronow & Hudgens (`ade_eq_EATE`).
  So Causalean's SAH results (unbiasedness, consistency under restricted interference) apply to
  `ade` directly.

## 2. Theorem 1 — true, and true as a polynomial identity

The proof writes `E_π'[Yᵢ]` as affine in `π'_k` and differentiates. In Lean:

- `bernPoly_update`: `bernPoly (π with πₖ = t) f = t·E_π[f(wₖ = 1)] + (1 − t)·E_π[f(wₖ = 0)]`
  for every real `π`, `t`. The key step (`sum_prod_erase_ite`) sums the other coordinates'
  weights against `f` on the slice `zₖ = b`; the off-slice sum equals the on-slice sum by flipping
  coordinate `k`.
- So the partial derivative is the switch effect `margEffect π f k`, at every point
  (`hasDerivAt_bernPoly_update`), and `τ_INF(π) = ∑ₖ margEffect` (`infEffect_eq_sum_margEffect`).
- `margEffect π Ȳ k = (1/n) ∑ⱼ E_π[pairEffect k j]` on `[0, 1]ⁿ` (`margEffect_meanOutcome`), which
  gives `infEffect_eq_aoe`.
- Constant probabilities: the derivative of `t ↦ E_t[Ȳ]` is computed by the product rule on
  `∏ᵢ wᵢ(t)` (`hasDerivAt_bernPoly_const`); it is the same sum of switch effects. So
  `τ_INF(t·1) = d/dt E_t[Ȳ]` (`infEffect_const`) and both equal `τ_AOE` (`deriv_bernPoly_const_eq_aoe`).

The paper states Theorem 1 "in a Bernoulli design" with no range on `π`; it holds on `[0, 1]ⁿ` and, read polynomially, for
all real `π`. Python: `test_theorem1_partials`, `test_theorem1_constant_pi`,
`test_theorem1_any_real_pi` (also checks that `E_π[Ȳ]` is affine in each `πₖ`).

## 3. Appendix A and Theorem 2 — true

- **HT for the ADE.** The paper credits Sävje et al. Causalean proves it (`htEst_unbiased`);
  `hlw_ht_ade_unbiased` restates it for `ade`.
- **Theorem 2.** For every pair, `E[Wᵢ Yⱼ/πᵢ − (1 − Wᵢ) Yⱼ/(1 − πᵢ)] = E[pairEffect i j]`
  (`E_htPair`). This is Causalean's `E_htSummand` applied to the outcome `y j`, because unit `i`'s
  coin is independent of the rest. Pairs without an edge have zero pair effect by (A.2), so
  summing over edges gives `τ_AIE` (`E_htAIE_eq_aie_of_respectsGraph`). The proof in Appendix B is correct.
- **(A.2) is needed.** If unit 1's outcome is unit 0's treatment and the analyst's graph omits
  `0 → 1`, the estimator is identically zero while `τ_AIE = 1/2` (`htAIE_biased_of_missing_edge`).
- Unbiasedness needs `π ∈ (0, 1)ⁿ` (the estimator divides by `πᵢ` and `1 − πᵢ`).

Python: `test_theorem2_ht_aie_unbiased` (random directed graphs, outcomes respecting them),
`test_theorem2_needs_graph_condition`.

## 4. §3: alternative definitions

- **Hudgens–Halloran direct effect.** With `E[Yᵢ | Wᵢ = b] = E[1(Wᵢ = b) Yᵢ]/P(Wᵢ = b)` (`armMean`),
  a Bernoulli design gives `E[1(Wᵢ = b) g(W)] = P(Wᵢ = b)·E[g(W with wᵢ = b)]`
  (`E_ind_mul_bernoulli`), so `τ_HH,DE = τ_ADE` (`hhDE_bernoulli`, `π ∈ (0, 1)ⁿ`).
- **Complete randomization.** Two units, exactly one treated, unit 0's outcome equal to unit 1's
  treatment, unit 1's outcome zero. No direct effects (`τ_ADE = 0`), but `E[Y₀ | W₀ = 1] = 0`,
  `E[Y₀ | W₀ = 0] = 1`, so `τ_HH,DE = −1/2` (`hh_crd_counterexample`).
- **`τ_IE(π, π')`.** The display reads `E_π{Yᵢ(wᵢ = 0; W₋ᵢ)} − E_π{Yᵢ(wᵢ = 0; W₋ᵢ)}`, which is zero
  for every outcome (`ieContrast_self`). The second expectation should be under `π'`.
- **`τ_AMR` normalization.** Three units, each adding 1 to the others' outcomes: `τ_AIE = 2`, the
  normalized version `1`, `τ_ADE = 0`, so `τ_ADE + normalized = 1 ≠ 2 = τ_INF` under every
  Bernoulli design (`amr_normalization_counterexample`).
- Not formalized: exposure-mapping contrasts `μ(k)`, `τ(k, k')` (they are M16's Aronow–Samii
  estimands).

Python: `test_hh_equals_ade_bernoulli`, `test_hh_crd_counterexample`, `test_ie_corrected_and_printed`,
`test_amr_normalization_breaks_theorem1`.

## 5. Remark 2 and §4 examples

- **Remark 2 — the formula is wrong.** Every pair effect of
  `Yᵢ(w) = (∑ⱼ wⱼ − nπ)/√(nπ(1 − π))` is `1/√(nπ(1 − π))`, so
  `τ_AIE = (n − 1)/√(nπ(1 − π))` under every design (`remark_aie`), not `√n`. At `n = 4`,
  `π = 1/2` the scale is `1` and `τ_AIE = 3 ≠ 2` (`remark_aie_counterexample`). The remark's
  point, that `τ_AIE` grows like `√n`, holds. Its other claims (`Yᵢ` is approximately standard
  normal; `Ȳ` does not concentrate) are distributional and were not formalized.
- **Example 1.** Pair effects: `β₂` on oneself, `β₃ E_ji/dⱼ` from `i` to `j` (`pairEffect_limOutcome`).
  Summing over `i` first gives `β₃` for each unit with `dⱼ > 0`, so
  `τ_AIE = β₃ · #{j : dⱼ > 0}/n` (`aie_limOutcome_eq`) and `τ_AIE = β₃` when every unit has a
  neighbour (`ade_aie_limOutcome`), for every design. The appendix writes `β₃ E_ij/∑_{j≠i} E_ij`, with
  `i` and `j` swapped relative to the model; the sum is the same.
- **Example 2.** The saturated model is `linB` with `B_ii = βᵢ`, `B_ij = νᵢⱼ`
  (`satOutcome_eq_linB`); then `pairEffect_linB` (`= B_ji`) gives both formulas for every design
  (`ade_aie_satOutcome`, via `ade_linB`, `aie_linB'`). Not formalized: "the individual parameters are not
  identifiable".
- **Example 3.** Proved in two steps.
  - *General form.* For any design that treats at most one unit per cluster
    (`AtMostOnePerCluster`), treats each unit with probability `q`, and clusters of size `m`:
    exposure is the cluster-mates' treated count (`nbrInd_eq_sum`), with mean `(m − 1)q`; within a
    cluster, unit `i`'s effect on `j` is `1(Wⱼ) τ_SPILL,1,j + 1(no cluster-mate of i treated)
    τ_SPILL,0,j` on the support (`pairEffect_expo_same_cluster`); across clusters it is zero. So
    `τ_ADE = (m − 1)q τ_SELF,1 + (1 − (m − 1)q) τ_SELF,0` and
    `τ_AIE = (m − 1)(q τ_SPILL,1 + (1 − (m − 1)q) τ_SPILL,0)` (`ade_expoOutcome_eq`, `aie_expoOutcome_eq`).
  - *The paper's design.* `twoStageDesign`: Causalean's complete randomization of `R` of `K`
    clusters, compounded with a uniform member per cluster, pushed to unit assignments. It treats
    at most one unit per cluster (`twoStage_atMostOne`) and each unit with probability
    `(R/K)/m` (`twoStage_marg`, from `E_compound_factor` and `completeRandomization_incl`). With
    `ρ = R/K`, `q = ρ/m`, `(m − 1)q = ρ − ρ/m` and `1 − (m − 1)q = 1 − ρ + ρ/m`, which is
    `exam3_targets2` (`ade_aie_twoStage_expoOutcome`).
  - *The derivation's intermediate line.* The AIE line has `τ_SPILL,0` coefficient
    `(m − 1)P(Cᵢ = 1) + P(Wᵢ = 0, Cᵢ = 1) = (m − 1)ρ + ρ(m − 1)/m`. The right one is
    `(m − 1){P(Cᵢ = 0) + P(Wᵢ = 1)} = (m − 1)(1 − ρ + ρ/m)`. They differ by `(m − 1)(2ρ − 1)`,
    so they agree only at `ρ = 1/2` (`printed_spill_coef_eq_iff`). The final line is right.
  - The following sentence says "`τ_ADE` is approximately `τ_SPILL,0` times the probability of
    control"; it means `τ_AIE/(m − 1)`.

Python: `test_example1_linear_in_means`, `test_example1_isolated_unit`, `test_example2_saturated`,
`test_example3_formulas` (four `(K, m, R)` designs, enumerated), `test_example3_printed_intermediate_line`,
`test_remark_scaling`.

Not checked: the Figure 1 curves (Settings 2–3 are nonlinear; Setting 1 is Example 1 with
`β₂ = 2/3`, `β₃ = 100/300`, so its flat curves follow from `ade_aie_limOutcome`).

## 6. What this means for the project

The AIE gives `b_n` a causal reading.

- **`linB` (M12).** The cross-cluster AIE, `(1/n) ∑ᵢ ∑_{j : C(j) ≠ C(i)} E[pairEffect i j]`, is
  `cutMass(B, C)/n` under every design (`aieCross_linB`). M12's bias is `−cutMass/n`, so **the
  cluster HT bias is exactly minus the cross-cluster AIE** (`ht_bias_linB_eq_neg_aieCross`). The
  HT estimator targets `ADE + AIE − AIE_cross`, the direct effect plus the within-cluster indirect
  effect (`E_tauHat_linB_eq`). The GATE is the AOE for linear outcomes (`aoe_linB`).
- **Linear exposure model (M3, Viviano et al. Example 1).** For any unit-level design with
  marginals `p` (Bernoulli or cluster randomization, `unitDesign_marg`), with `s` the share of
  units that have a neighbour (`nbrShare`):
  - `τ_ADE = τd + (φ₁ − φ₀)p s` and `τ_AIE = (φ₁p + φ₀(1 − p)) s` (`ade_linearOutcome`,
    `aie_linearOutcome`). With `φ₁ = φ₀ = φ` the AIE is `φ s`, Example 1's `β₃`.
  - The cross-cluster AIE is `(φ₁p + φ₀(1 − p))·b_n` (`aieCross_linearOutcome`).
  - The HT bias is `−(φ₁(1 − p) + φ₀p)·b_n` (M3), which is
    `−AIE_cross − (φ₁ − φ₀)(1 − 2p)·b_n` (`bias_linearOutcome_eq_aieCross`). So "bias = minus
    the cut indirect effect" holds exactly when `φ₁ = φ₀`
    (`bias_linearOutcome_equal_eq_neg_aieCross`) or `p = 1/2`. Otherwise the bias weights the
    spillovers with `1 − p` and `p` swapped.
  - `AOE − GATE = (φ₁ − φ₀)(2p − 1) s` (`aoe_linearOutcome_sub_gate`). The policy-relevant AOE
    and the project's GATE coincide at `p = 1/2` (the outcome is quadratic in the assignment, and
    a quadratic's secant slope over `[0, 1]` is its slope at the midpoint), and not otherwise
    when `φ₁ ≠ φ₀`.
- **For the write-up.** Under equal spillovers, `b_n` is the fraction of the average indirect
  effect that the clustering cuts, and choosing a clustering trades the bias `φ b_n` (the cut
  AIE) against variance. This is a design-free reading of the bias, since `τ_AIE` is defined
  from a single experiment.

Python: `test_bridge_linear_exposure` (path, star with an isolated unit, 5-cycle; Bernoulli and
cluster designs; `p ∈ {1/4, 1/2, 2/3}`), `test_bridge_linB_bias_is_cross_aie`.

## Severities

The results index (`ExperimentLib/Papers/HuLiWager/Paper.lean` tags,
`docs/notes/results-index.md`) records a verdict and a severity per result. This list is the source
for the severities; the tags must agree with it. Results not listed have severity `none`.
Definitions of the levels are in the README ("Results index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Remark 2 | corrected | minor | The printed `τ_AIE = √n` is wrong (`(n − 1)/√(nπ(1 − π))`), but the remark's point, that the AIE grows like `√n`, stands: a wrong constant in a remark. |
| Example 3, intermediate line | falseCounterexample | minor | The coefficient on `τ_SPILL,0` in the derivation is wrong except at `ρ = 1/2`; the final display is right. No repair is proved, since the final line is. |
| §3 `τ_IE` display | asStated | nit | Both terms use `E_π`, so the display is identically zero; the intended `E_π − E_π'` is obvious. A typo. |
| Example 1 | asStated | remark | The `0/0` for a unit with no neighbour makes "every unit has a neighbour" an implicit assumption; `aie_limOutcome_eq` gives the general value. Not an error. |

The "Example 3" and `τ_ADE` wording typos ("approximately `τ_SPILL,0` times …" for `τ_AIE/(m − 1)`) are
not tagged.

## Not formalized or not checked

- Remark 2's distributional claims; the exposure-mapping contrasts of §3 (covered by M16); Example
  2's identifiability remark; Figure 1.
- Asymptotics: the paper has none. Consistency of the HT AIE estimator under bounded or growing
  degree would follow the pattern of M16 / Causalean's SAH consistency and the dependency-graph
  CLT (`ClusterSel.Deps.GrowingDegreeCLT`), but it is not a claim of this paper and was not
  attempted.

## Files

- `lean/ClusterSel/BernoulliPoly.lean`: `bernPoly`, `margEffect`, `bernPoly_update`, derivatives.
- `lean/ClusterSel/DirectIndirect.lean`: `pairEffect`, `ade`, `aie`, `aoe`, `aieCross`, `linB`
  lemmas, `htPair`, `E_htPair`, `E_ind_mul_bernoulli`.
- `lean/ClusterSel/HuLiWager.lean`: Theorems 1–2, §3, Remark 2.
- `lean/ClusterSel/HuLiWagerExamples.lean`: Examples 1–2, the `linB` and linear exposure bridges.
- `lean/ClusterSel/HuLiWagerExample3.lean`: Example 3.
- `tests/test_exact_hu_li_wager.py`.
