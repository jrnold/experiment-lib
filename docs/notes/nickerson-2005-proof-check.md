# Proof check: Nickerson, "Scalable Protocols Offer Efficient Design for Field Experiments" (doi:10.1093/pan/mpi015)

Source: Political Analysis 13(3):233-252, 2005, the published version
(`~/data/experiment-lib/papers/nickerson-2005/nickerson2005.pdf`), licence: Oxford University Press
for the Society for Political Methodology, all rights reserved.

Read from: PDF text extraction. The equations, propositions, and appendix proofs were checked
against page images of pp. 236 to 240, 242 to 246, 250, and 251. The quotations from pp. 247 and
248 were checked against the extracted text only.

Lean: `ExperimentLib/Papers/Nickerson2005/` (namespace `ExperimentLib.Nickerson2005`):
`Variance.lean` (equations (5) to (9) and Propositions 1 to 6), `Identification.lean` (equations
(2) and (4), and the placebo comparison), and `Paper.lean` (the index). Exact mirror:
`tests/test_exact_nickerson_2005.py`.

## Summary

All six propositions hold. Propositions 1, 2, and 6 also hold with their converses. Two claims in
the text are false as printed, and one formula needs a condition the paper leaves out.

1. **The remark after equation (7) is false when more than half the subjects are assigned to
   treatment** (moderate). It says that the rolling protocol's variance rises as less of the
   protocol is carried out. With `T = 4/5`, stopping at `P = 5/8` leaves two equal groups, and the
   variance is 36% *lower* than after finishing. The remark holds while the share actually treated
   is at most one half. A researcher who planned `T > 1/2` would wrongly keep going. Verified in
   Lean and in the mirror test.
2. **The estimator in equation (4) is not unbiased** (minor). It divides by the application rate
   observed in the treatment group, which is random. With two of three subjects assigned to
   treatment and no effect at all, its mean is `1/3`. Dividing by the population rate restores
   unbiasedness. Verified in Lean and in the mirror test.
3. **Equation (5) treats the application rate as known** (minor). For the estimator the paper
   uses, the large-sample variance has `Var(Y - δD)` in place of `Var(Y)` in the treatment group.
   Verified by hand, with one exact example in the mirror test.
4. **Propositions 1 and 2 say the application rate "declines by" an amount that is really the
   factor it is multiplied by** (minor). Read literally, Proposition 1 is false.
5. **Two proof slips** (nit): Proposition 3's proof checks only limits, and Proposition 5's covers
   only a fully carried out protocol. Both propositions are true.

## Paper outline

```yaml
estimand: "the effect of treatment on those treated (TOT), and the variance of its estimate"
settings:
  assignment:
    random: "which subjects are assigned to treatment"
    fixed: "each subject's outcome with and without treatment, and whether they would be treated"
    law: "complete randomization, n1 of N subjects assigned"
    results: ["Equation (2)", "Equation (4)", "Footnote 7"]
  sampling:
    random: "the outcomes of the N subjects, independent with common variance"
    fixed: "group sizes NT and N(1 - T), and the application rate A"
    law: "independent draws"
    results: ["Equation (5)"]
  formulas:
    random: "nothing: the variance formulas are compared as functions of their arguments"
    fixed: "sigma^2 > 0, 0 < A, 0 < N, 0 < T < 1, 0 < P <= 1"
    law: "none"
    results: ["Equation (5), conclusions", "Footnote 11", "Proposition 1", "Proposition 2", "Equation (6)", "Equation (7)", "Equation (8)", "Equations (6) and (8), remarks", "Equation (7), remark", "Proposition 3", "Proposition 4", "Equation (9)", "Proposition 5", "Section 6, equal power", "Proposition 6"]
  placebo:
    random: "a subject drawn from a population, with assignment to treatment or placebo"
    fixed: "the population law"
    law: "assignment independent of potential outcomes and completion"
    results: ["Section 6, unbiasedness"]
results:
  - label: "Equations (1) and (3)"
    kind: "definition"
    source: "own"
    statement: |
      Y_i = B_i + \delta T_i. (1)
      Y = \alpha (B_C + \delta T) + (1 - \alpha) B_{\sim C}. (3)
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (2)"
    kind: "result"
    source: "own"
    statement: |
      \delta_{ITT} = \bar{Y}^{T=1} - \bar{Y}^{T=0}. (2)
      This estimated intent-to-treat effect provides an unbiased estimate of the effect of the
      assignment to a treatment regime.
    inherits: []
    depends_on: ["Equations (1) and (3)"]
    readings:
      - choice: "what is random"
        reading: "the assignment only, by complete randomization of fixed potential outcomes"
        evidence: "the paper derives the claim from random assignment alone (p. 236)"
  - label: "Equation (4)"
    kind: "result"
    source: "own"
    statement: |
      Equation (4) solves for \delta and provides an unbiased estimator for the treatment effect
      upon those subjects treated (TOT).
      \delta_{TOT} = (\bar{Y}^{T=1} - \bar{Y}^{T=0}) / \hat{\alpha}. (4)
    inherits: []
    depends_on: ["Equation (2)", "Footnote 7"]
    readings:
      - choice: "what alpha-hat is"
        reading: "the share of the treatment group actually treated"
        evidence: "footnote 7"
      - choice: "whether anyone in the control group is treated"
        reading: "nobody is, so the application rate is the treatment group's rate"
        evidence: "alpha is defined net of the control group's rate (p. 236), but footnote 7 estimates it from the treatment group alone"
  - label: "Footnote 7"
    kind: "result"
    source: "own"
    statement: |
      One can use the sample to estimate \alpha by calculating the percentage of subjects in the
      treatment group actually treated.
    inherits: []
    depends_on: []
    readings:
      - choice: "in what sense it estimates alpha"
        reading: "it is unbiased for the population rate under complete randomization"
        evidence: "the text says those who would comply are equally common in both groups on average (p. 236)"
  - label: "Equation (5)"
    kind: "result"
    source: "own"
    statement: |
      Var(\delta_{TOT})_E = \sigma^2 / (A^2 N T (1 - T)), (5)
      where \sigma^2 = the variance of the estimand, Y; A = the application rate; N = the total
      number of subjects in the experiment; and T = the percentage of subjects assigned to the
      treatment group (with 1 - T being assigned to the control group).
    inherits: []
    depends_on: ["Equation (4)"]
    readings:
      - choice: "the variance of which estimator"
        reading: "the difference in means divided by a known A, with one variance in both groups"
        evidence: "the formula is exact for that estimator and has a single sigma^2"
  - label: "Equation (5), conclusions"
    kind: "result"
    source: "own"
    statement: |
      First, as the total number of subjects, N, in the experiment decreases, the variance
      increases. ... Second, since 0 \le A \le 1, as the application rate decreases, the variance
      of the estimate increases. ... Third, the further the proportion of subjects in the
      treatment group moves away from 0.5 (a 50-50 split between treatment and control), the
      greater the variance of the estimated treatment effect.
    inherits: []
    depends_on: ["Equation (5)"]
    readings: []
  - label: "Footnote 11"
    kind: "result"
    source: "own"
    statement: |
      The benefit of adding subjects to an experiment (increasing N) always outweighs the balance
      between treatment and control ratio. This is because it adding subjects to either the
      treatment or the control group increases the precision of the experimental estimate.
    inherits: []
    depends_on: ["Equation (5)"]
    readings: []
  - label: "Proposition 1"
    kind: "result"
    source: "own"
    statement: |
      There is a trade-off between increasing the number of subjects in an experiment and lowering
      the application rate. That is, adding subjects to an experiment increases the statistical
      precision only when a sufficient proportion of the new subjects can be given the correct
      treatment. Specifically, an experiment with N+n subjects will have more power than an
      experiment with N subjects only when the application rate does not decline by more than
      \sqrt{N/(N + n)}.
    inherits: []
    depends_on: ["Equation (5)"]
    readings:
      - choice: "'does not decline by more than r'"
        reading: "the new rate is A X with X > r"
        evidence: "the appendix sets the new rate to AX and compares X with r (p. 250)"
      - choice: "'more power'"
        reading: "smaller variance"
        evidence: "every proof compares variances"
  - label: "Proposition 2"
    kind: "result"
    source: "own"
    statement: |
      There is a trade-off between the treatment/control ratio and the application rate. That is,
      subjects should be shifted from the control group to the treatment group only when the
      application rate is not significantly lowered. Specifically, moving n subjects from the
      control to the treatment group increases statistical power only when the application rate
      declines by less than \sqrt{t(N - t)/(t + n)(N - t - n)}, where t is the number of subjects
      in the treatment group.
    inherits: []
    depends_on: ["Equation (5)"]
    readings:
      - choice: "'declines by less than r'"
        reading: "the new rate is A X with X > r"
        evidence: "the appendix, as for Proposition 1 (p. 250)"
      - choice: "the scope of the slash"
        reading: "t(N - t) divided by the product (t + n)(N - t - n)"
        evidence: "equation (A2)"
  - label: "Equation (6)"
    kind: "definition"
    source: "own"
    statement: |
      Var(\delta_{TOT})_S = \sigma^2 / (P^2 A^2 N T (1 - T)) (6)
    inherits: []
    depends_on: ["Equation (5)"]
    readings: []
  - label: "Equation (7)"
    kind: "definition"
    source: "own"
    statement: |
      Var(\delta_{TOT})_R = \sigma^2 / (A^2 N P T (1 - P T)). (7)
    inherits: []
    depends_on: ["Equation (5)"]
    readings: []
  - label: "Equation (8)"
    kind: "definition"
    source: "own"
    statement: |
      Var(\delta_{TOT})_M = \sigma^2 / (A^2 P N T (1 - T)). (8)
    inherits: []
    depends_on: ["Equation (5)"]
    readings: []
  - label: "Equations (6) and (8), remarks"
    kind: "result"
    source: "own"
    statement: |
      As the percent of the protocol implemented decreases, P, the precision of the estimate
      decreases. (after (6))
      Once again as P decreases (i.e., problems increase or participation decreases) in Eq. (8)
      the variance of the estimate rises. (after (8))
    inherits: []
    depends_on: ["Equation (6)", "Equation (8)"]
    readings: []
  - label: "Equation (7), remark"
    kind: "result"
    source: "own"
    statement: |
      Because P is strictly positive and less than or equal to one, Eq. (7) has the intuitive
      result that the overall variance of the estimator increases as P decreases.
    inherits: []
    depends_on: ["Equation (7)"]
    readings: []
  - label: "Proposition 3"
    kind: "result"
    source: "own"
    statement: |
      For 0 < P < 1, the rolling protocol estimate of the treatment effect exhibits less variance
      (hence more statistical precision) than the estimate under the standard protocol.
    inherits: []
    depends_on: ["Equation (6)", "Equation (7)"]
    readings: []
  - label: "Proposition 4"
    kind: "result"
    source: "own"
    statement: |
      For 0 < P < 1, the estimate of the treatment effect upon those treated using the matched
      protocol exhibits less variance (hence more statistical precision) than using the standard
      protocol but more variance than the rolling protocol, assuming
      \sigma^2_{matched} = \sigma^2_{standard}.
    inherits: []
    depends_on: ["Equation (6)", "Equation (7)", "Equation (8)"]
    readings: []
  - label: "Section 6, unbiasedness"
    kind: "result"
    source: "own"
    statement: |
      Examining the two sets of subjects who complete the treatment and placebo regimes provides
      an unbiased estimate of the treatment effect, assuming that (1) the two treatments have
      identical compliance profiles; (2) the placebo does not affect the dependent variable; and
      (3) the same type of person drops out of the experiment for the two groups.
    inherits: []
    depends_on: []
    readings:
      - choice: "assumptions (1) and (3)"
        reading: "a subject would complete the treatment exactly when they would complete the placebo"
        evidence: "(1) gives equal completion rates and (3) says the same people complete; the text asks for 'the set of subjects who will sit through' both (p. 247)"
      - choice: "'unbiased estimate'"
        reading: "the difference of conditional means in the population equals the effect on completers"
        evidence: "the claim is about comparing the two sets of completers, with no sampling model given"
  - label: "Equation (9)"
    kind: "definition"
    source: "own"
    statement: |
      Var(\delta_{TOT})_C = \sigma^2 / (P N_c T (1 - T)). (9)
      The notation N_c is used to signify that the population of subjects in the placebo-controlled
      protocol is not identical to the other three protocols discussed.
    inherits: []
    depends_on: ["Equation (5)"]
    readings: []
  - label: "Proposition 5"
    kind: "result"
    source: "own"
    statement: |
      Given an equal number of treated subjects with identical variance in the dependent variable,
      when subjects are difficult to treat (i.e., application rates are low), the
      placebo-controlled protocol offers more statistical power than the standard, matched, or
      rolling protocols.
    inherits: []
    depends_on: ["Equation (6)", "Equation (7)", "Equation (8)", "Equation (9)"]
    readings:
      - choice: "'an equal number of treated subjects'"
        reading: "N_c = A N T, so placebo contacts count as treated"
        evidence: "the appendix substitutes a = ANT for the whole placebo sample (p. 251); footnote 26 gives the cost of contacts as the reason"
      - choice: "'application rates are low'"
        reading: "below some positive threshold that depends on T (and P)"
        evidence: "the appendix gives the threshold T for P = 1"
  - label: "Section 6, equal power"
    kind: "result"
    source: "own"
    statement: |
      Notice that the two protocols have the same power when treatment/control ratio equals the
      application rate. This is true for all values of T and A, provided that each type of
      experiment contains an equal number of treated subjects.
    inherits: []
    depends_on: ["Equation (5)", "Equation (9)"]
    readings:
      - choice: "'treatment/control ratio'"
        reading: "T, the share assigned to treatment"
        evidence: "the paper calls T the treatment/control ratio throughout (p. 239)"
  - label: "Proposition 6"
    kind: "result"
    source: "own"
    statement: |
      Given an equal number of subjects receiving a treatment with equal variance in the dependent
      variable:
      (1) The placebo-controlled protocol generates a more efficient estimate of the treatment
      effect than the standard protocol when T > PA;
      (2) The placebo-controlled protocol generates a more efficient estimate of the treatment
      effect than the matched protocol when T > A;
      (3) The placebo-controlled protocol generates a more efficient estimate of the treatment
      effect than the rolling protocol when A(1 - PT) < T(1 - T).
    inherits: []
    depends_on: ["Equation (6)", "Equation (7)", "Equation (8)", "Equation (9)"]
    readings:
      - choice: "'an equal number of subjects receiving a treatment'"
        reading: "N_c = A N T, as in Proposition 5"
        evidence: "the appendix, before (A7) (p. 251)"
  - label: "Table 1, Figures 1 to 3, and Section 7"
    kind: "result"
    source: "own"
    statement: |
      With only 30% of the necessary resources, the standard protocol can accurately reject the
      null hypothesis, H_0 = 0, only 26% of the time. In contrast, the matched protocol can do so
      57% of the time, the rolling 75%, and the placebo 72%.
    inherits: []
    depends_on: ["Equation (6)", "Equation (7)", "Equation (8)", "Equation (9)"]
    readings: []
symbols:
  - name: "T"
    meaning: "an assignment indicator in equations (1) to (4), and the share assigned to treatment from equation (5) on"
  - name: "a"
    meaning: "in the proofs of Propositions 5 and 6, the number of contacts A N T; not the application rate"
```

## Findings

### 1. The rolling protocol's variance can fall as the protocol falls short (moderate)

The variance (7) depends on `P` through `PT(1 - PT)`, which is largest at `PT = 1/2`. If
`T > 1/2`, cutting the protocol short moves the split towards one half before it moves away, so the
variance first falls. `varR_lt_full_of_half_lt` proves that for every `T` strictly between `1/2`
and `1`, stopping at `P = 1/(2T)` beats finishing. `varR_lt_of_lt` proves the repaired remark: the
variance rises as `P` falls from `P'` whenever `P' T ≤ 1/2`. Moderate, because it is a secondary
claim and Propositions 3, 4, and 6 do not use it. The paper's examples have `T` near one half.

### 2. Equation (4) is not unbiased (minor)

The estimator is a ratio with a random denominator. The witness (`ratioEst_biased`) has three
subjects, two of whom would be treated if assigned; treatment does nothing, and the third
subject's outcome is 1. Assigning two subjects gives three equally likely draws, with estimates
`-1`, `1`, and `1`, so the mean is `1/3`. The denominator is never zero, so the failure is not an
artifact of an undefined ratio. `E_itt_div_appRate` proves unbiasedness with the population rate.
Minor, because the ratio is the standard Wald estimator, which is consistent.

### 3. Equation (5) ignores the estimated application rate (minor)

`variance_diffMeans_div` proves (5) for independent outcomes with one variance in both groups and
a known rate `A`. For the ratio with an estimated rate, the delta method gives

`Var ≈ [Var(Y - δD | T=1)/(NT) + Var(Y | T=0)/(N(1-T))] / A²`,

where `D` marks treatment. The two agree when `δ = 0`. This was derived by hand. The mirror test
has an example in which the treatment-group term is 0 and the formula reports a positive one. The
comparisons in Propositions 1 to 6 are about formula (5), as in the paper.

### 4. "Decline by" in Propositions 1 and 2 (minor)

The proofs write the new application rate as `AX` and compare `X` with the square root (p. 250).
So the condition is that the rate falls *to* no less than that fraction of its old value. A reader
who computes the drop itself gets the wrong answer: with `N = n = 100` and the rate cut in half,
the drop of 50% is less than `√(1/2) ≈ 71%`, but the variance rises
(`prop1_literal_counterexample`). The proof settles the meaning, so this is a reading and not a
false result.

### 5. Proof slips (nit)

- **Proposition 3** (p. 250). The proof bounds `(1 - T)/(P(1 - PT))` by its limits as `T → 0` and
  `T → 1` without saying that it is monotone in `T`. It is decreasing, so the bound holds. The Lean
  goes through Proposition 4.
- **Proposition 5** (p. 251). The proof concludes that `T > A` is enough against all three
  protocols, using formulas with no `P`. That is right at `P = 1`. For `P < 1` it fails against the
  rolling protocol (`rate_lt_share_not_enough`: `T = 1/2`, `A = 2/5`, `P = 3/10`), consistent with
  Proposition 6(3). `exists_threshold_varC_lt` proves the proposition for every `P`, with the
  threshold `T(1 - T)`.
- The proofs of Propositions 1 and 2 cite "Eq. (1)" for equation (5), and one line in the proof of
  Proposition 2 prints `1 - t + n/N` for `1 - (t + n)/N`.

### Remark: what "equal number of treated subjects" means

The comparison sets the *total* number of contacts equal, placebo contacts included. If only
subjects who receive the treatment were counted, the placebo-controlled protocol would beat the
standard one at every application rate below 1 (`varC_lt_varTOT_of_equal_treatment`). The
conditions on `T` and `A` in Propositions 5 and 6 come entirely from charging for placebo contacts.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| All variance comparisons | `σ² > 0`, `A > 0`, `N > 0`, `0 < T < 1`, `P > 0` | the formulas divide by these | implied by the setting |
| Propositions 1, 2 | `X > 0` | at `X = 0` nobody is treated and the variance is undefined | degenerate case |
| Proposition 2 | `0 < t + n < N` | both groups must be nonempty | implied by the setting |
| Equation (2) | `0 < n₁ < N` | both groups must be nonempty | implied by the setting |
| Equation (4), repaired | someone would be treated | the effect on the treated is undefined otherwise | implied by the setting |
| Equation (5) | the application rate is known | the formula has no term for estimating it | omitted by the paper (finding 3) |
| Equation (5) | independent outcomes, one variance in both groups | the formula has a single `σ²` | presupposed by the formula |
| Section 6, unbiasedness | assignment independent of outcomes and completion, jointly | random assignment | implied by the setting |
| Section 6, unbiasedness | measurable, integrable outcomes; both groups have positive probability | conditional means exist | regularity |

## What is formalized

| Result | Lean | Verdict | Severity |
|---|---|---|---|
| Equation (2) | `E_itt` | asStated | |
| Equation (4) | `ratioEst_biased`, `E_itt_div_appRate` | corrected | minor |
| Footnote 7 | `E_treated_rate` | asStated | |
| Equation (5) | `variance_diffMeans_div` | conditional | minor |
| Equation (5), conclusions | `varTOT_lt_of_subjects_lt`, `varTOT_lt_of_rate_lt`, `varTOT_lt_of_share` | asStated | |
| Footnote 11 | `varTOT_add_treated_lt`, `varTOT_add_control_lt` | asStated | |
| Proposition 1 | `varTOT_add_subjects_lt_iff`, `prop1_literal_counterexample` | asStated | minor |
| Proposition 2 | `varTOT_shift_subjects_lt_iff` | asStated | minor |
| Equations (6) to (9) | `varS`, `varR`, `varM`, `varC` | asStated | |
| Equations (6) and (8), remarks | `varS_lt_of_lt`, `varM_lt_of_lt` | asStated | |
| Equation (7), remark | `varR_lt_full_of_half_lt`, `varR_lt_of_lt` | corrected | moderate |
| Proposition 3 | `varR_lt_varS` | asStated | nit |
| Proposition 4 | `varM_lt_varS`, `varR_lt_varM` | asStated | |
| Section 6, unbiasedness | `placeboContrast_eq_tot`, `placeboContrast_eq`, `placeboContrast_composition` | asStated | |
| Proposition 5 | `exists_threshold_varC_lt`, `varC_lt_of_rate_lt_share`, `rate_lt_share_not_enough`, `varC_lt_varTOT_of_equal_treatment` | asStated | nit |
| Section 6, equal power | `varC_eq_varTOT_iff` | asStated | |
| Proposition 6 | `varC_lt_varS_iff`, `varC_lt_varM_iff`, `varC_lt_varR_iff` | asStated | |

## What is not formalized, and why

- **Equations (1) and (3)** define a group-mean model. The Lean uses each subject's potential
  outcomes, which the paper also appeals to (it cites Angrist, Imbens, and Rubin 1996).
- **Table 1, Figures 1 to 3, and Section 7** report data and computed power. With an outcome
  variance of `1/4`, which the paper does not state, the four power figures of Section 7 come to
  26%, 56%, 76%, and 72%, against the printed 26%, 57%, 75%, and 72%.

## Upstream search

Log: `~/data/experiment-lib/logs/upstream-search/`, slug `nickerson-2005`.

- **Unbiased difference in means under complete randomization:** present, `E_diffInMeans_eq_sate`
  and `E_treatedMean` (`vendor/Causalean/Experimentation/DesignBased/Estimators/DifferenceInMeans.lean`).
- **Variance of a weighted sum of independent variables:** present,
  `IndepFun.variance_sum_mul` (`ExperimentLib/ForMathlib/Probability/Moments/VarianceSum.lean`).
- **Conditional means under independence:** present, `setAverage_preimage_inter_of_indepFun`
  (`ExperimentLib/ForMathlib/Probability/Independence/SetAverage.lean`).
- **Placebo comparison:** partial, `atet_eq_placebo_contrast`
  (`ExperimentLib/Papers/JohnsonLewisNubbemeyer/Identification.lean`), Lemma 1 of the ghost ads
  paper. It covers the case with no bias; `placeboContrast_eq` gives the bias when the assumptions
  fail.
- **The protocol variances and their comparisons:** absent. Searches for `Nickerson` and
  `placebo` found nothing related beyond the ghost ads files.

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.Nickerson2005.Paper` succeeds with no `sorry`.
- Mirror test: exact comparisons on a grid of `(P, A, T)`, enumeration of complete randomization
  for equations (2) and (4), and the Section 7 power figures.

## Upstream results used

`E_diffInMeans_eq_sate`, `E_treatedMean`, `completeRandomization` (Causalean);
`IndepFun.variance_sum_mul`, `setAverage_preimage_inter_of_indepFun` (this library's `ForMathlib`).
