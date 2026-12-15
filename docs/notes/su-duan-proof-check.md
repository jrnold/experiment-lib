# Proof check: Su & Duan, "Improving Ego-Cluster for Network Effect Measurement" (arXiv:2308.05945v3)

Source: arXiv v3 (21 May 2024, the KDD '24 version), LaTeX source in
`~/data/experiment-lib/papers/2308.05945/src/egoCluster.tex` (e-print `src.tar.gz` beside it), with
the compiled PDF `2308.05945v3.pdf` used only to confirm equation and lemma numbers and the
figures. Licence: arXiv non-exclusive distribution 1.0.

Read from: LaTeX source (arXiv 2308.05945v3, `egoCluster.tex`, and the figure files
`algorithm.png`, `loss_rate.png` and `unbiased_correction.png` from the same e-print)

Lean: `ExperimentLib/Papers/SuDuan/` (namespace `ExperimentLib.SuDuan`). Python mirror:
`tests/test_exact_su_duan.py`.

Numbering. The paper's only theorem environment is Lemma A.1 (appendix A, "Proof"; the counter is
per section). Equations are numbered (1) to (17) through the whole paper; the align of the 14-day
loss rate is unnumbered. The PDF confirms (6) is the loss rate, (8) to (13) the bias correction,
and (14) to (17) the appendix displays.

## Summary

The paper is an applied description of LinkedIn's second ego-cluster tool. Its mathematical
content is the alter-assignment rule (Equation (14)), the loss-rate diagnostics (Equations (6),
(15) and (16)), the optimality claim for the rule (Lemma A.1), and a post-stratified correction
for viewer-side experiments run on the traffic the ego clusters leave behind (Equations (8) to
(13)). The rule and its worked example are right, the post-stratified means are unbiased under the
setup the paper's Figure 6 draws, and the variance of each arm's post-stratified mean (Equations
(11) and (12)) is right when `Var(·)` is read as the variance of a stratum mean.

Findings, most severe first:

1. **Equation (13) understates the variance of the lift (major).** The delta-method variance
   divides `Var_T` by `n_T`. If `Var(reserve)_T` in Equation (11) is the variance of the stratum
   mean, this divides by the sample size twice. If it is the unit-level variance, then
   `Var_T / n_T = (w² σ_R² + (1 − w)² σ_L²) / (n_R + n_L)`, while the variance of the
   post-stratified mean is `w² σ_R² / n_R + (1 − w)² σ_L² / n_L`, which is strictly larger
   whenever both strata are sampled and one weighted variance is nonzero. With `w = 1/2`, equal
   variances and equal strata the printed value is half the true one. Either way the p-values and
   the bias-corrected MDE of Table 4 come out too small. Verified in Lean
   (`varPostStrat_eq`, `paperVarRatio_lt_varRatio`, `paperVarRatio_lt_of_varOfMean`) and by exact
   enumeration in the mirror test.
2. **Lemma A.1 is false for the paper's own loss rate (moderate).** The rule of Equation (14)
   minimizes the total misaligned edge weight `∑_i ∑_{j misaligned} e_{j,i}`, and the proof's last
   sentence says so. The proof's middle step says the "overall Ego Cluster loss rate", the simple
   average (16) of the per-ego ratios (15), increases when an alter leaves its majority side. It
   need not: (16) weights alter `j`'s edge to ego `i` by `1 / W_i`, where `W_i` is the total edge
   weight into ego `i`, so the minimizer of (16) is the majority rule on the normalized weights
   `e_{j,i} / W_i`. Counterexample: treatment ego 0, control ego 1; alter 0 has weights 2 and 1,
   alter 1 has weight 98 to ego 0 only. The rule puts alter 0 in treatment, giving loss rate
   `(0 + 1)/2 = 1/2`; moving it to control gives `(2/100 + 0)/2 = 1/100`. Verified in Lean
   (`lossRate_not_minimized_by_majority`, with the true total-weight version
   `totalLoss_le_of_isMajority` and the repair `lossRate_le_of_isMajority_normalized`) and in the
   mirror test.
3. **Two loss-rate definitions disagree (minor).** The text before Equation (6) and Figure 4
   count an alter as misaligned for ego `i` when it is connected to some ego of the other variant;
   Equation (15) counts it when the alter itself is assigned the other variant. The first does not
   depend on the alter assignment at all, so under it Lemma A.1 would say nothing. In Figure 4
   alters D, E and F each tie (one impression to each side), and breaking all three ties toward
   treatment gives ego A loss rate 0 under (15) against the printed 3/8. Verified in Lean
   (`figure4_connectedLossRate`, `figure4_egoLossRate`) and the mirror test.
4. **The leftover count `n_1` is described two ways (minor).** The text says `n_1` "now also
   includes the reserved part `n_R`", but Figure 6 draws the reserve inside the ego-cluster block,
   disjoint from `P¹`, and only that reading makes Equations (8) and (9) unbiased. Under the
   literal reading (leftover mean over `P¹ ∪ P^R`, `n_1 = |P¹| + n_R`) the estimate is biased:
   with every ego-cluster outcome 1 and every leftover outcome 0, `n_E = 2`, `|P¹| = 2` and
   `n_R = 1`, its mean is `3/5` against a population mean of `1/2`. Verified by hand and in the
   mirror test; the Lean formalizes the figure's reading (`integral_postStratMean`).
5. **Typos (nit).** Equation (15)'s denominator sums `e_{j,i}` over egos `i ∈ c` and `i ∈ t`
   with `j` free; the next sentence ("the total edge value of the ego") and Figure 4 show it is
   `∑_j e_{j,i}`. Equation (14) uses a strict inequality and so leaves ties undefined; the text
   breaks them at random. Outside the outline: Equation (2) sums over `i = i`.

## Paper outline

Written before any Lean. Statements are verbatim from `egoCluster.tex` (line numbers in the
evidence fields); `[...]` marks omitted prose.

```yaml
estimand: |
  Two targets. (i) Clustering: for a fixed random assignment of egos to treatment t or control c,
  the "spillover" of an alter assignment, measured by the loss rate (15)-(16), or the total
  misaligned edge weight. (ii) Viewer-side correction: the full-population means
  Mean_T and Mean_C of the viewer metric over the ego-cluster traffic P^2 and the leftover
  traffic P^1, and the relative lift \Delta\% = (Mean_T - Mean_C)/Mean_C with its variance.
settings:
  clustering:
    random: "the variant of each ego (step 1, random assignment of egos to treatment or control) and the tie-breaks of step 3; Lemma A.1 is a claim for each fixed ego assignment"
    fixed: "the directed alter-to-ego network with nonnegative edge values e_{j,i} (network action counts from alter j to ego i, zero when there is none)"
    law: "egos assigned to t or c at random; each alter then assigned to the variant with the larger aggregated edge value, ties broken uniformly at random"
    results: ["Equation (6)", "Equation (14)", "Equation (15)", "Equation (16)", "Lemma A.1", "Figure 3"]
  viewer-correction:
    random: "which ego-cluster units are set aside as the reserve P^R, and the treatment/control split of the viewer experiment within P^R and within the leftover P^1; for the variances, the outcomes of the sampled units"
    fixed: "the populations P^2 (ego-cluster traffic, n_E units) and P^1 (leftover traffic, n_1 units) and, design-based, their outcomes"
    law: "P^R a simple random sample of P^2, then each of P^R and P^1 split at random into treatment and control; for the variances, the sampled outcomes within a stratum and arm are independent with a common variance"
    results: ["Equation (8)", "Equation (9)", "Equation (11)", "Equation (12)", "Equation (13)"]
results:
  - label: "Equation (6)"
    kind: definition
    source: own
    statement: |
      The loss rate measures the spillover degree between clusters across different variant
      groups. For each ego-cluster, it is calculated as the ratio of the total number of weighted
      alters that are also connected with other egos with different variant groups to the total
      number of alters in this ego network. Aggregating each ego's loss rate provides the overall
      loss rate of the clusters. Applying (\ref{eq:lossrate}), the loss rate in ego A is 3/8
      assuming all alters have the same impressions upon egos in Figure \ref{fig:loss rate},
      because only alter D, E and F can cause spillover on Ego A since they are connected to egos
      from different variant groups.
      \begin{equation} \label{eq:lossrate}
      loss\ rate =  \frac{total\ weighted\ misaligned\ alters}{total\ alters\ in\ each\ ego\ network}
      \end{equation}
    inherits: []
    depends_on: ["Equation (15)"]
    readings:
      - choice: "what makes an alter of ego i misaligned"
        reading: "the text and Figure 4 (loss_rate.png): alter j has an edge to some ego of the other variant; weighted by e_{j,i}"
        evidence: "lines 405 and 419; Figure 4 marks D, E and F as 'connected to egos with different variants', with no alter assignment shown. This differs from Equation (15), which uses the alter's own assigned variant (finding 3)"
  - label: "Equation (14)"
    kind: definition
    source: own
    statement: |
      The proposed algorithm aggregates the edge values from each alter to its connected egos
      based on ego's treatment or control variant group and assign the variant label to whichever
      variant that has higher edge aggregation value.
      alter j variant is
      \begin{equation}
      alter\ j\ variant = \{variant\ A: \sum_{i \in variant\ A} e_{j, i} > \sum_{i \in variant\ B} e_{j, i} \}
      \end{equation}
    inherits: []
    depends_on: []
    readings:
      - choice: "ties, which the strict inequality leaves unassigned"
        reading: "any assignment with \\sum_{i in own variant} e_{j,i} at least \\sum_{i in other variant} e_{j,i} (IsMajority); a tie may go either way"
        evidence: "step 3 of the algorithm (line 332): 'with ties broken uniformly randomly'"
  - label: "Equation (15)"
    kind: definition
    source: own
    statement: |
      loss rate of an ego from t is
      \begin{equation} \label{eq:lossrate2}
      LossRate_{i \in t} = \frac{\sum_{j \in c} e_{j, i}}{\sum_{i \in c} e_{j, i} + \sum_{i \in t} e_{j, i}}
      \end{equation}
      where t refers to treatment variant and c refers to control variant. As shown in Figure
      \ref{fig:loss rate}, the loss rate for an ego is the ratio of the total edge value of
      misaligned alters assigned to different variant ego to the total edge value of the ego.
    inherits: []
    depends_on: ["Equation (14)"]
    readings:
      - choice: "the denominator, printed as a sum over egos i with j free"
        reading: "W_i = \\sum_j e_{j,i}, the total edge value into ego i over all alters"
        evidence: "the next sentence, 'the total edge value of the ego', and Figure 4's denominator 8 (all eight alters of ego A)"
      - choice: "j in c"
        reading: "alters assigned (by Equation (14)) to the variant other than ego i's; symmetric for an ego in c"
        evidence: "'misaligned alters assigned to different variant ego' (line 773) and the proof's use of 'if it is assigned to treatment group'"
  - label: "Equation (16)"
    kind: definition
    source: own
    statement: |
      And the final loss rate of the Ego Cluster solution is the simple average of loss rate of
      all egos.
      \begin{equation}
      LossRate_{egoCluster} =  \frac{\sum_{i \in c, t} LossRate_i}{N_c + N_t}
      \end{equation}
    inherits: []
    depends_on: ["Equation (15)"]
    readings:
      - choice: "N_c + N_t"
        reading: "the number of egos"
        evidence: "the sum runs over egos i in c and t, and the text says 'simple average of loss rate of all egos'"
  - label: "Lemma A.1"
    kind: result
    source: own
    statement: |
      Given a directed social network graph G, the algorithm discussed in section
      \ref{sec:algorithm} will minimize the spillover effect for cluster creations in an A/B
      experiment.
      [proof, lines 778-785:] Without loss of generality, assume alter k, who would be assigned
      treatment variant group based on the proposed algorithm, is now assigned as control variant
      group. [...]
      \begin{equation}
      \sum_{i \in c} e_{k, i} < \sum_{i \in t} e_{k, i}
      \end{equation}
      From the loss rate calculation (\ref{eq:lossrate2}), the total loss that the alter k makes
      would be $\sum_{i \in c} e_{k, i}$ if it is assigned to treatment group [...]. The loss will
      increase to $\sum_{i \in t} e_{k, i}$ if alter k is assigned to control group. With all
      other condition unchanged, the overall Ego Cluster loss rate will increase due to overall
      higher loss impact from the new alter assignment.
      The conclusion is that any other treatment assignment of alters from the current proposal
      would increase the total loss in the Ego Cluster system.
    inherits: []
    depends_on: ["Equation (14)", "Equation (15)", "Equation (16)"]
    readings:
      - choice: "what 'the spillover effect' that is minimized is, over which assignments"
        reading: "not settled: the proof names both the overall loss rate (16) and 'the total loss', the sum over egos of misaligned edge weight. Minimization is over all alter assignments, for a fixed ego assignment"
        evidence: "the two readings differ in truth: the total loss is minimized, the loss rate (16) is not (finding 2), so this is a finding, not a reading"
  - label: "Figure 3"
    kind: result
    source: own
    statement: |
      This alter has viewed (or engaged based on other network type actions) 5 egos — 3
      treatment egos and 2 control egos. The alter will be assigned to the control variant group
      because its total impression count is 11, exceeding the count of 6 for the treatment ego
      group. Subsequently, the alter will be further assigned to the top ego among this two-ego
      control group, as it has an impression count of 6, which is more than the count of 5 for
      the other control ego.
    inherits: []
    depends_on: ["Equation (14)"]
    readings:
      - choice: "the edge values"
        reading: "from algorithm.png: 2, 2, 2 to the three treatment egos and 6, 5 to the two control egos"
        evidence: "the figure file in the e-print"
  - label: "Equation (8)"
    kind: result
    source: own
    statement: |
      We define $n_R$ as the total reserved population, $n_E$ as the total Ego Cluster traffic,
      and $n_1$ as the total Ego Cluster leftover traffic, which now also includes the reserved
      part $n_R$. We have the following derived formula to calculate the bias-corrected metric
      measurement by including the "corrected" weights on metric performance.
      \begin{equation}
          \begin{split}
              Mean_{T} = {Mean(reserve)}_{T} * \frac{n_E}{n_E + n_1}  + \\
              {Mean(leftover)}_{T} * \frac{n_1}{n_E + n_1}
          \end{split}
      \end{equation}
      [line 614:] This offline analysis demonstrates that while the MDE increases due to a
      smaller sample size, the estimate is unbiased as a result of the method correction.
    inherits: []
    depends_on: []
    readings:
      - choice: "the strata and n_1"
        reading: "the reserve P^R is a simple random sample of P^2 (n_E units, the reserve included); Mean(leftover) averages the leftover traffic P^1, disjoint from P^R, with n_1 = |P^1|"
        evidence: "Figure 6 (unbiased_correction.png) draws the reserve inside the ego-cluster block and P^1 separately; only this reading makes the weights the population shares and the estimate unbiased, as line 614 claims. The sentence 'which now also includes the reserved part' contradicts it (finding 4)"
      - choice: "what 'unbiased' is a claim about"
        reading: "the expectation over the reserve draw and the viewer-experiment randomization of Mean_T equals the mean of the treated potential outcome over P^2 and P^1 together"
        evidence: "the purpose stated at lines 536-541: leftover traffic does not represent the overall user population"
  - label: "Equation (9)"
    kind: result
    source: own
    statement: |
      \begin{equation}
          \begin{split}
              Mean_{C} = {Mean(reserve)}_{C} * \frac{n_E}{n_E + n_1}  + \\
              {Mean(leftover)}_{C} * \frac{n_1}{n_E + n_1}
          \end{split}
      \end{equation}
    inherits: []
    depends_on: ["Equation (8)"]
    readings:
      - choice: "as for Equation (8)"
        reading: "the control-arm copy of Equation (8)"
        evidence: "identical display with C for T"
  - label: "Equation (11)"
    kind: result
    source: own
    statement: |
      \begin{equation}
          \begin{split}
              Var_{T} = {Var(reserve)}_{T} * (\frac{n_E}{n_E + n_1})^2  + \\
              {Var(leftover)}_{T} * (\frac{n_1}{n_E + n_1})^2
          \end{split}
      \end{equation}
    inherits: []
    depends_on: ["Equation (8)"]
    readings:
      - choice: "what Var(reserve)_T is"
        reading: "(a) the variance of the stratum mean Mean(reserve)_T; then Equation (11) is the variance of Mean_T, true when the two stratum means are independent. (b) the unit-level variance of the metric in the stratum; then (11) is a definition and only (13) makes a claim"
        evidence: "the paper does not say; (a) is the only reading under which (11) is a variance claim, and both readings are checked against (13) (finding 1)"
  - label: "Equation (12)"
    kind: result
    source: own
    statement: |
      \begin{equation}
          \begin{split}
              Var_{C} = {Var(reserve)}_{C} * (\frac{n_E}{n_E + n_1})^2  + \\
              {Var(leftover)}_{C} * (\frac{n_1}{n_E + n_1})^2
          \end{split}
      \end{equation}
    inherits: []
    depends_on: ["Equation (9)", "Equation (11)"]
    readings:
      - choice: "as for Equation (11)"
        reading: "the control-arm copy of Equation (11)"
        evidence: "identical display with C for T"
  - label: "Equation (13)"
    kind: result
    source: own
    statement: |
      \begin{equation}
           \Delta\% = (Mean_{T} - Mean_{C}) / Mean_{C}
      \end{equation}
      \begin{equation}
           Var_{\Delta\%} = \frac{Var_{T}}{Mean_{C}^2 * n_{T}} +\frac{Mean_{T}^2 * Var_{C}}{Mean_{C}^4 * n_{C}}
      \end{equation}
      Through the metric lift change and the variance of the metric lift change, we can then
      calculate the p-value based on the classic two-sample t-test formula.
    inherits: []
    depends_on: ["Equation (11)", "Equation (12)"]
    readings:
      - choice: "n_T and n_C"
        reading: "the numbers of treatment and control units in the viewer experiment on P^R and P^1 together (n_T = n_{R,T} + n_{L,T})"
        evidence: "N_T and N_C are the treatment and control counts in Section 2 (line 254); the section defines no stratum-level arm counts"
      - choice: "the target of Var_{\\Delta\\%}"
        reading: "the first-order delta-method variance of \\Delta\\% = Mean_T/Mean_C - 1 for independent arms, V_T/Mean_C^2 + Mean_T^2 V_C/Mean_C^4, where V_T and V_C are the variances of the arm estimates Mean_T and Mean_C"
        evidence: "the printed form is this delta-method formula with V_T = Var_T/n_T, the standard one when Var_T is a unit-level variance of a simple mean"
symbols:
  - name: "n_E, n_1, n_R"
    meaning: "sizes of the ego-cluster traffic P^2 (reserve included), the leftover traffic P^1, and the reserve P^R (line 561; see the reading of Equation (8))"
  - name: "w"
    meaning: "not the paper's: the note writes w = n_E/(n_E + n_1) for the reserve weight in (8)-(12)"
  - name: "e_{j,i}"
    meaning: "edge value from alter j to ego i, zero when there is no action (proof of Lemma A.1)"
  - name: "W_i"
    meaning: "not the paper's: the total edge value into ego i, \\sum_j e_{j,i}, the corrected denominator of (15)"
```

## Findings

### 1. Equation (13) understates the variance of the lift (major)

**Printed.** `Var_{Δ%} = Var_T / (Mean_C² n_T) + Mean_T² Var_C / (Mean_C⁴ n_C)` with `Var_T` from
Equation (11), `Var_T = Var(reserve)_T w² + Var(leftover)_T (1 − w)²`, `w = n_E/(n_E + n_1)`.

**What is true.** `Mean_T = w X̄_R + (1 − w) X̄_L`, where `X̄_R` averages the `n_R` treated reserve
units and `X̄_L` the `n_L` treated leftover units. With independent outcomes of common variance
`σ_R²` and `σ_L²` within the two strata,
`Var(Mean_T) = w² σ_R² / n_R + (1 − w)² σ_L² / n_L` (`varPostStrat_eq`, from Mathlib's
`IndepFun.variance_sum` and `variance_const_mul`). The delta-method variance of
`Δ% = Mean_T / Mean_C − 1` for independent arms is
`Var(Mean_T)/Mean_C² + Mean_T² Var(Mean_C)/Mean_C⁴` (`varRatio`).

- Reading (b), `Var(reserve)_T = σ_R²` (unit level), `n_T = n_R + n_L`. The printed first term is
  `(a² + b²)/(n_R + n_L)` with `a = w σ_R`, `b = (1 − w) σ_L`, and the true one is
  `a²/n_R + b²/n_L`. Since `n_R, n_L < n_R + n_L`, the printed term is strictly smaller whenever
  `a ≠ 0` or `b ≠ 0` (`paperVarRatio_lt_varRatio`). Witness: `w = 1/2`, `σ_R = σ_L = 1`,
  `n_R = n_L = m`: printed `1/(4m)`, true `1/(2m)` (before dividing by `Mean_C²`), so the
  printed variance is half. With a small reserve (`w = 0.2`, `n_R / n_T = 0.05`, equal `σ`) the
  printed variance is 0.68 against 1.47 times `σ²/n_T`.
- Reading (a), `Var(reserve)_T = Var(X̄_R)`. Then (11) is `Var(Mean_T)` (`variance_postStrat`) and
  (13) divides it by `n_T` again, so it is smaller by the factor `n_T` (and `n_C` for the second
  term) (`paperVarRatio_lt_of_varOfMean`, for `n_T, n_C ≥ 2` and a positive variance).

No reading of the symbols makes (13) the variance of `Δ%`. Severity major: (13) is the formula the
paper gives for p-values, and the bias-corrected MDEs in Table 4 rest on it; a reader using it
gets anticonservative tests. Mirror test: `test_eq13_*` enumerates i.i.d. two-point outcomes
exactly.

A design-based reading (finite strata, sampling without replacement) adds finite-population
corrections `(1 − n_R/n_E)`, which only lower the true variance by those factors; with the
reserve and samples small relative to the strata the comparison is unchanged. The Lean takes the
i.i.d. reading, which is the one the unit-level formula suggests.

### 2. Lemma A.1 is false for the loss rate (16); true for the total loss (moderate)

**Printed.** The rule of Equation (14) "will minimize the spillover effect". The proof shows that
moving alter `k` from its majority side `t` to `c` raises the loss it contributes from
`∑_{i∈c} e_{k,i}` to `∑_{i∈t} e_{k,i}`, then says "the overall Ego Cluster loss rate will
increase", and concludes that any other assignment "would increase the total loss".

**What is true.** Write `x_j` for alter `j`'s variant and `z_i` for ego `i`'s. The total loss
`L(x) = ∑_i ∑_j [x_j ≠ z_i] e_{j,i} = ∑_j ∑_{i : z_i ≠ x_j} e_{j,i}` is a sum of one term per
alter, and each term is smallest when `x_j` is the majority side. So the rule minimizes `L`, with
any tie-breaking, over all alter assignments (`totalLoss_le_of_isMajority`), and a single move off
a strict majority raises it strictly (`totalLoss_lt_update`, the proof's step (17)). No
nonnegativity of the weights is needed.

The paper's loss rate (16) is `(1/|G|) ∑_i (1/W_i) ∑_j [x_j ≠ z_i] e_{j,i}`, the total loss for
the normalized weights `e_{j,i}/W_i` (`lossRate_eq_totalLoss_normalize`). Its minimizer is the
majority rule on normalized weights (`lossRate_le_of_isMajority_normalized`), which differs from
(14) when egos have different total weights. Counterexample (`lossRate_not_minimized_by_majority`):
egos 0 (treatment) and 1 (control); alter 0 has `e = (2, 1)`, alter 1 has `e = (98, 0)`. Rule (14)
puts both alters in treatment (strictly), so ego 0 has loss 0/100 and ego 1 has loss 1/1: loss
rate 1/2. Moving alter 0 to control gives 2/100 and 0/1: loss rate 1/100.

The statement does not say which spillover measure it minimizes; the paper's diagnostics
(Table 3, the "loss rate at T0") and the proof's middle step use (16), and under that reading the
claim and that step are false. Severity moderate: the rule's optimality for total misaligned
weight survives, but a reader would believe the reported loss rate is the minimum attainable.

### 3. The loss-rate definitions of Section 4.4 and Equation (15) disagree (minor)

The text before Equation (6) counts, for ego `i`, the weighted alters "that are also connected
with other egos with different variant groups"; Figure 4 marks D, E and F because "they are
connected to egos from different variant groups" and gets 3/8. Equation (15) counts alters
assigned to the other variant. The first measure does not involve the alter assignment, so under
it the algorithm cannot change the loss rate and Lemma A.1 would be empty. In Figure 4 each of D,
E and F has one impression to ego A (treatment) and one to ego C (control), a tie under (14).
Breaking the three ties toward treatment is a valid outcome of the algorithm, and gives ego A a
loss rate of 0 under (15), against 3/8 under the text's definition (`figure4_connectedLossRate`,
`figure4_egoLossRate`). The two agree on ego A only when all three ties go to control. Severity
minor: the appendix fixes the measure used in the lemma, but the numbers in Figure 4 and the
prose definition describe a different one.

### 4. The leftover count `n_1` (minor)

The paper says `n_1` "now also includes the reserved part `n_R`", while Figure 6 draws `P^R`
inside the ego-cluster block and `P¹` beside it. With `P^R` a simple random sample of `P²` and
`Mean(leftover)` over `P¹` alone, `w = n_E/(n_E + n_1)` is the population share of `P²` and
`E[Mean_T] = (∑_{P²} y + ∑_{P¹} y)/(n_E + n_1)` (`integral_postStratMean`,
`integral_postStratMean_popShare`). Under the literal reading the leftover mean averages `P¹ ∪ P^R`
and the weights count the reserve twice. With all `P²` outcomes 1, all `P¹` outcomes 0, `n_E = 2`,
`|P¹| = 2`, `n_R = 1`, the expectation is `(n_E + n_R)/(n_E + |P¹| + n_R) = 3/5` against the
population mean `1/2` (mirror test `test_literal_n1_reading_biased`, exact enumeration). Severity
minor: a definition slip whose intended meaning the figure and the unbiasedness claim make plain.

### 5. Typos (nit)

Equation (15)'s denominator `∑_{i∈c} e_{j,i} + ∑_{i∈t} e_{j,i}` sums over egos with the alter
index free; the intended denominator is `W_i = ∑_j e_{j,i}`. Equation (14)'s strict inequality
leaves ties unassigned (the text breaks them at random). Outside the outline, Equation (2) has
the summation index `i = i`, and Equation (5) writes `Y_{ego}` inside a sum over alters `i`
without saying it is the ego of alter `i`.

### Checked and correct

- Figure 3: treatment total `2 + 2 + 2 = 6`, control total `6 + 5 = 11`, so the alter goes to
  control and then to the control ego with weight 6 (`figure3_assignment`).
- Equations (8) and (9) under the figure's reading: unbiased for the population mean
  (`integral_postStratMean_popShare`).
- Equations (11) and (12) under reading (a): `Var(w X̄_R + (1 − w) X̄_L) = w² Var X̄_R +
  (1 − w)² Var X̄_L` for independent stratum means (`variance_postStrat`).

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Equation (14), Lemma A.1 | `IsMajority`: own-side aggregate at least the other side's, ties either way | (14) is strict and leaves ties open | stated elsewhere in the paper (step 3: ties broken at random) |
| Lemma A.1 (step (17)) | strict majority at the moved alter | the strict increase needs a strict inequality | stated in the proof (17) |
| Equation (15) | `W_i = ∑_j e_{j,i}`; `x / 0 = 0` for an ego with no edges | the printed denominator has the wrong index; an ego with no alters has no defined rate | implied (finding 5); an ego with `W_i = 0` gets rate 0, regularity |
| Equation (8), (9) | treated reserve units a uniform `m`-subset of `P²`, treated leftover units a uniform `k`-subset of `P¹`, `1 ≤ m ≤ n_E`, `1 ≤ k ≤ n_1` | the design is described only in words and Figure 6 | implied by the setting (a simple random reserve split at random is a uniform subset of `P²`); nonempty arms are regularity the means presuppose |
| Equation (11), (12) | `X̄_R`, `X̄_L` independent and square-integrable | the variance of a sum needs it | implied by the setting (disjoint strata randomized separately); regularity |
| Equation (13) | outcomes within a stratum and arm pairwise independent, common variance; `n_R, n_L ≥ 1` | to compute the true variance the formula is compared with | the setting's i.i.d. reading; regularity |
| Equation (13) | `Mean_C ≠ 0` | the ratio and its variance divide by it | regularity the expressions presuppose |

## What is formalized

| Label | Lean (alias in `Paper.lean`) | Verdict | Severity |
|---|---|---|---|
| Equation (6) | `connectedLossRate`, `figure4_connectedLossRate`, `figure4_egoLossRate` | asStated | minor |
| Equation (14) | `aggWeight`, `IsMajority` | asStated | nit |
| Equation (15) | `egoLossRate` | asStated | nit |
| Equation (16) | `lossRate` | asStated | none |
| Lemma A.1 | `lossRate_not_minimized_by_majority` (counterexample), `totalLoss_le_of_isMajority`, `totalLoss_lt_update`, `lossRate_le_of_isMajority_normalized` (repair) | corrected | moderate |
| Figure 3 | `figure3_assignment` | asStated | none |
| Equations (8), (9) | `integral_postStratMean`, `integral_postStratMean_popShare` | asStated | minor |
| Equations (11), (12) | `variance_postStrat` | asStated | none |
| Equation (13) | `paperVarRatio_lt_varRatio`, `paperVarRatio_lt_of_varOfMean`, `varPostStrat_eq` (repair) | corrected | major |

## What is not formalized, and why

Every outline result has a Lean declaration. Not in the outline, and not formalized: the network
stability rate (7) and the 14-day loss rates (Table 2), which are descriptive diagnostics with no
claim; the empirical tables; the first-order delta method itself (the Lean compares the printed
formula with the delta-method variance, it does not prove the approximation); and the bias
statement after Equation (5) ("Bias will always exist"), which is informal.

## Upstream search

Log: `~/data/experiment-lib/logs/upstream-search/2026-12-15-su-duan.txt` (all runs append to it).

- **Expectation of a without-replacement sample sum:** present, PaperLib
  `ProbabilityTheory.integral_sum_uniformSubsetMeasure`
  (`PaperLib/Statistics/SurveySampling/CentralLimit.lean`), with the uniform subset measure of
  `PaperLib/Statistics/SurveySampling/HorvitzThompson.lean`. Used for Equations (8) and (9).
- **Variance of a sum of pairwise independent variables, and of a scaled variable:** present,
  Mathlib `ProbabilityTheory.IndepFun.variance_sum`, `IndepFun.variance_add`,
  `variance_const_mul` (`Mathlib/Probability/Moments/Variance.lean`). Used for Equations (11) to
  (13). TauCeti's `integral_finiteMean_sub_sq` (`TauCeti/Probability/Moments/SampleMean.lean`)
  states the same for an unweighted mean; the post-stratified mean has two weights, so the
  Mathlib lemmas are applied directly.
- **Post-stratified (stratified) mean and its variance:** partial. PaperLib
  `PaperLib.Quadrature.variance_stratifiedMCEstimator` and `integral_sum_stratified`
  (`PaperLib/NumericalAnalysis/Quadrature/Stochastic/Basic.lean`) give unbiasedness and variance
  additivity for stratified Monte Carlo estimators of integrals over strata of a measure space,
  not for a finite population sampled without replacement with the population-share weights of
  Equation (8); `DengXuKohaviWalker/Stratification.lean` has a stratified estimator but is a
  paper folder, which a paper may not import. Searched with `stratif\w*`, `post.?stratif\w*`,
  `simple random sampling`, `sample mean`, `variance_sum`. The two-line proofs here use the
  Mathlib and PaperLib lemmas above instead.
- **Delta-method variance of a ratio or relative lift:** not needed as a theorem; the finding
  compares the printed formula with the first-order delta-method variance, written out as
  `varRatio`. PaperLib has the delta method (`PaperLib/Statistics/Asymptotic/DeltaMethod.lean`,
  `PaperLib/Probability/Moments/DeltaMethod.lean`), and `DengKnoblichLu` (a paper folder) the
  relative-lift variance. Terms: `delta.?method`, `relative (lift|change|difference)`,
  `ratio of (means|expectations)`.
- **Majority assignment and its optimality (Lemma A.1, total-loss reading):** partial, and a
  duplicate. `ExperimentLib/Papers/SuYan/AlterOptimality.lean` proves the same fact for Su and
  Yan (2026), `SuYan.totalLoss_argmax_le` and `SuYan.olr_argmax_le`, with a fixed tie-break
  (ties to treatment) and a surviving-ego set; it is a paper folder, so it cannot be imported
  here, and `totalLoss_le_of_isMajority` is proved again (any tie-break). Both should move to a
  subject folder. PaperLib's `PaperLib/Combinatorics/Digraph/MajorityColoring.lean` (majority
  colorings of edge-weighted multigraphs) is a different objective. Terms: `ego.?cluster\w*`,
  `egos?`, `alters?`, `majority`, `loss rate`, `label propagation`.
- **Loss rate (16), its normalized-weight form and minimizer, the connected-alter rate:**
  absent (same terms; only `SuYan` matches, whose loss rate is weight-aggregated, see below).

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-15-su-duan.txt` (the script's log of
both runs) and `su-duan-run2.txt` (the full output of the second run).

### Relation to Su and Yan (2026)

Su and Yan's appendix theorem says the same rule minimizes the "overall loss rate", and
`SuYan.olr_argmax_le` proves it. That is consistent with finding 2: Su and Yan define the overall
loss rate as total misaligned weight over total weight (`SuYan.olr`), a fixed multiple of the
total loss, while Equation (16) here is the simple average of per-ego ratios, which the rule does
not minimize.

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.SuDuan.Paper`: builds with no errors or
  warnings in the paper's files; no `sorry`.
- `scripts/axcheck.sh SuDuan`: 20 of 20 aliases use only `propext`, `Classical.choice` and
  `Quot.sound`.
- `tests/test_exact_su_duan.py` (9 tests, exact `Fraction` arithmetic): the Lemma A.1
  counterexample and 300 random instances (the rule always minimizes the total loss, the
  normalized rule always minimizes (16), the raw rule often does not); Figures 3 and 4;
  unbiasedness of (8) by enumerating every pair of subsets; the literal-`n_1` bias (3/5 against
  1/2); the variance of the post-stratified mean by enumerating i.i.d. two-point outcomes,
  against (11) under reading (a) and the printed (13) under reading (b).
- `scripts/check-outline-coverage.py --require`: passes.
- Review (step 9): not yet run; the "Statement grades" section is left to the reviewer.

## Upstream results used

PaperLib `ProbabilityTheory.integral_sum_uniformSubsetMeasure`,
`isProbabilityMeasure_uniformSubsetMeasure`; Mathlib `IndepFun.variance_sum`,
`IndepFun.variance_fun_add`, `variance_const_mul`, `integral_map`, `integrable_map_measure`.
