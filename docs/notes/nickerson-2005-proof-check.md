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

The comparisons of the four protocols (Propositions 3 to 6) hold, Proposition 6 with converses.
Four statements are false as printed, all with easy repairs, and none of them affects those
comparisons.

1. **The remark after equation (7) is false when more than half the subjects are assigned to
   treatment** (minor). It says that the rolling protocol's variance rises as less of the protocol
   is carried out. With `T = 4/5`, stopping at `P = 5/8` leaves two equal groups, and the variance
   is 36% *lower* than after finishing. The remark holds while treatment has been attempted for at
   most half the subjects. Verified in Lean and in the mirror test.
2. **The estimator in equation (4) is not unbiased** (minor). It divides by the application rate
   observed in the treatment group, which is random. With two of three subjects assigned to
   treatment and no effect at all, its mean is `1/3`. Dividing by the population rate, which an
   experimenter does not observe, restores unbiasedness. Verified in Lean and in the mirror test.
3. **Propositions 1 and 2 state their thresholds for the wrong quantity** (minor). They bound how
   much the application rate may "decline by", but the printed square roots are the least factor
   the rate may be *multiplied by*. Read as printed, both are false. Read as the appendix proves
   them, both hold as equivalences. Verified in Lean and in the mirror test.
4. **Equation (5) is exact only for a known application rate** (nit). With an estimated
   rate it still holds in large samples if draws are independent, nobody in the control group is
   treated, the effect is the same for everyone treated, and `σ²` is the untreated outcome variance. Known-rate case verified in Lean; the rest by hand and in the mirror test.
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
    random: "which subjects are assigned to treatment and which to the placebo"
    fixed: "each subject's outcomes, and whether they would complete the treatment and the placebo"
    law: "complete randomization, given that both groups contain someone who completes"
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
      where \sigma^2 = the variance of the estimand, Y; A = the application rate (i.e., the
      percentage of subjects in the treatment group to whom the treatment is actually applied minus
      the percentage of subjects in the control group to whom the treatment is applied); N = the
      total number of subjects in the experiment; and T = the percentage of subjects assigned to the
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
    readings:
      - choice: "'always outweighs the balance'"
        reading: "adding subjects to either group, with the other group unchanged, lowers the variance"
        evidence: "the second sentence; a larger but unbalanced experiment can do worse than a different, smaller, balanced one"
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
        reading: "unbiased under complete randomization, given that neither group of completers is empty"
        evidence: "the same sense as equations (2) and (4); the difference is undefined when a group is empty"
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
      - choice: "'the two protocols'"
        reading: "the standard and placebo-controlled protocols of Figure 2, both carried out in full"
        evidence: "the sentence describes Figure 2 (p. 245)"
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

### 1. The rolling protocol's variance can fall as the protocol falls short (minor)

The variance (7) depends on `P` through `PT(1 - PT)`, which is largest at `PT = 1/2`. If
`T > 1/2`, cutting the protocol short moves the split towards one half before it moves away, so the
variance first falls. `varR_lt_full_of_half_lt` proves that for every `T` strictly between `1/2`
and `1`, stopping at `P = 1/(2T)` beats finishing. `varR_lt_of_lt` proves the repaired remark: the
variance rises as `P` falls from `P'` whenever `P' T ≤ 1/2`. Minor, because the remark lacks a
hypothesis and Propositions 3, 4, and 6 do not use it.

### 2. Equation (4) is not unbiased (minor)

The estimator is a ratio with a random denominator. The witness (`ratioEst_biased`) has three
subjects, two of whom would be treated if assigned; treatment does nothing, and the third
subject's outcome is 1. Assigning two subjects gives three equally likely draws, with estimates
`-1`, `1`, and `1`, so the mean is `1/3`. The denominator is never zero, so the failure is not an
artifact of an undefined ratio. `E_itt_div_appRate` proves unbiasedness with the population rate,
which the experimenter does not observe. In practice the claim to make is consistency, which is
standard for this ratio (the Wald estimator) and is not proved here. The same claim recurs on
p. 239 ("biased only when the assumptions ... are violated") and p. 243 ("both protocols yield
unbiased results").

The placebo comparison of Section 6 does not have this problem. If the same subjects complete either
regime, the placebo has no effect, and both groups of completers are nonempty, the difference in their sample means is exactly unbiased
(`mean_completerEst`).

### 3. Propositions 1 and 2 state their thresholds for the wrong quantity (minor)

Proposition 1 says that more subjects give more power "only when the application rate does not
decline by more than `√(N/(N+n))`". The proof writes the new rate as `AX` and compares `X`, the
factor that is kept, with the square root (p. 250). As printed, the proposition says that a drop
larger than the square root cannot improve power, and it can: going from 100 to 1000 subjects
while the rate halves is a drop of `0.5 > √0.1 ≈ 0.32`, and the variance falls by 60%
(`prop1_literal_counterexample`). Proposition 2 fails in the same way when 45 of 100 subjects join
a treatment group of 5 and the rate halves (`prop2_literal_counterexample`). The repairs are
`varTOT_add_subjects_lt_iff` and `varTOT_shift_subjects_lt_iff`. Minor, because the appendix makes
the intended meaning plain.

### 4. Equation (5) is exact only for a known application rate (nit)

`variance_diffMeans_div` proves (5) for independent outcomes with one variance in both groups and
a known rate `A`. For the ratio with an estimated rate, with independent draws and nobody treated
in the control group, the delta method gives

`Var ≈ [Var(Y - δD | T=1)/(NT) + Var(Y | T=0)/(N(1-T))] / A²`,

where `D` marks treatment. If the effect is the same for everyone who takes the treatment,
then `Y - δD` is the untreated outcome, and the formula is (5) with `σ²` the untreated outcome
variance. With effects that vary
across subjects it need not hold. This was derived by hand, and the mirror test checks both cases
on exact examples.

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

### Remark: numbers in the text

Two figures in the text do not match the counts beside them. Page 241 speaks of a "30% shortfall in
volunteers" where 1209 of 3577 numbers, or 34%, were attempted. The Denver text reports 283 and 273
contacts, 556 in all, and Table 1 has 562 subjects for that design.

### Remark: what "equal number of treated subjects" means

The comparison sets the *total* number of contacts equal, placebo contacts included. If only
subjects who receive the treatment were counted, the placebo-controlled protocol would beat the
standard one at every application rate below 1 (`varC_lt_varTOT_of_equal_treatment`, for `P = 1`). So for the
standard and matched protocols, and for the rolling protocol at `P = 1`, the conditions on `T` and
`A` come entirely from charging for placebo contacts. Against the rolling protocol with `P < 1` a
condition remains, `A(1 - PT) < 1 - T` (by hand).

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| All variance comparisons | `σ² > 0`, `A > 0`, `N > 0`, `0 < T < 1`, `P > 0` | the formulas divide by these | implied by the setting |
| Propositions 1, 2 | `X > 0` | at `X = 0` nobody is treated and the variance is undefined | degenerate case |
| Proposition 2 | `0 < t + n < N` | both groups must be nonempty | implied by the setting |
| Equation (2) | `0 < n₁ < N` | both groups must be nonempty | implied by the setting |
| Equation (4), repaired | nobody in the control group is treated | the paper's `α` allows it, but footnote 7 estimates `α` from the treatment group alone | reading |
| Equation (4), repaired | `0 < n₁ < N` | both groups must be nonempty | implied by the setting |
| Equation (4), repaired | someone would be treated | the effect on the treated is undefined otherwise | implied by the setting |
| Equation (5) | the application rate is known | the formula has no term for estimating it | omitted by the paper (finding 4) |
| Equation (5) | independent outcomes, one variance in both groups | the formula has a single `σ²` | presupposed by the formula |
| Section 6, unbiasedness | neither group of completers is empty | the difference in means is undefined otherwise | implied by the setting |
| Section 6, population version | assignment independent of outcomes and completion, jointly | random assignment | implied by the setting |
| Section 6, population version | measurable, integrable outcomes; both groups have positive probability | conditional means exist | regularity |
| Section 6, population version | someone completes, with positive probability | otherwise both sides use the convention that a mean over a null set is 0 | not a Lean hypothesis; the identity has no content without it |

## What is formalized

| Result | Lean | Verdict | Severity |
|---|---|---|---|
| Equation (2) | `E_itt` | asStated | |
| Equation (4) | `ratioEst_biased`, `E_itt_div_appRate` | corrected | minor |
| Footnote 7 | `E_treated_rate` | asStated | |
| Equation (5) | `variance_diffMeans_div` | conditional | nit |
| Equation (5), conclusions | `varTOT_lt_of_subjects_lt`, `varTOT_lt_of_rate_lt`, `varTOT_lt_of_share` | asStated | |
| Footnote 11 | `varTOT_add_treated_lt`, `varTOT_add_control_lt` | asStated | |
| Proposition 1 | `varTOT_add_subjects_lt_iff`, `prop1_literal_counterexample` | corrected | minor |
| Proposition 2 | `varTOT_shift_subjects_lt_iff`, `prop2_literal_counterexample` | corrected | minor |
| Equations (6) to (9) | `varS`, `varR`, `varM`, `varC` | asStated | |
| Equations (6) and (8), remarks | `varS_lt_of_lt`, `varM_lt_of_lt` | asStated | |
| Equation (7), remark | `varR_lt_full_of_half_lt`, `varR_lt_of_lt` | corrected | minor |
| Proposition 3 | `varR_lt_varS` | asStated | nit |
| Proposition 4 | `varM_lt_varS`, `varR_lt_varM` | asStated | |
| Section 6, unbiasedness | `mean_completerEst`, `placeboContrast_eq_tot`, `placeboContrast_eq`, `placeboContrast_composition` | asStated | |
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
- **Placebo comparison in the population:** partial, `atet_eq_placebo_contrast` and
  `atetPSA_eq_atet_sub` (`ExperimentLib/Papers/JohnsonLewisNubbemeyer/Identification.lean`), Lemma 1
  of the ghost ads paper and its bias from the placebo's own effect. `placeboContrast_eq` adds the
  term for different completers. Papers may not import each other, so it is proved here directly.
- **Placebo comparison in a sample (difference in means between completers):** absent.
- **Effect on the treated from a ratio, in the population:** present,
  `waldRatio_eq_localAvgTreatmentEffect` (PaperLib, `Statistics/Causal/InstrumentalVariable.lean`),
  the Angrist, Imbens, and Rubin theorem. It is about population means, so it does not bear on
  finite-sample bias.
- **The protocol variances and their comparisons:** absent. Searches for `Nickerson` and
  `placebo` found nothing related beyond the ghost ads files.

## Statement grades

```yaml
- alias: "eq_2"
  label: "Equation (2)"
  grade: "regularity"
  back_translation: |
    Setting: a finite population U of N units, a number n1 with n1 positive and n1 < N, any C : U to {true,false}, any real Y1, Y0 on U.
    S is drawn uniformly from all subsets of U of size n1 (complete randomization). Let a(i) = Y1(i) if C(i), else Y0(i).
    D(S) = (1/n1) sum_{i in S} a(i) - (1/(N-n1)) sum_{i not in S} Y0(i).
    Conclusion: E_S[D(S)] = (1/N) sum_{i in U} (a(i) - Y0(i)).
- alias: "eq_4_counterexample"
  label: "Equation (4)"
  grade: "counterexample"
  back_translation: |
    U = {0,1,2}, n1 = 2, S uniform on the three 2-element subsets. C = (true,true,false), Y1 = Y0 = (0,0,1).
    r(S) = mean of 1{C} over S; D(S) as in Equation (2); estimator D(S)/r(S).
    Conclusion (conjunction): r(S) is nonzero for every S; E_S[D(S)/r(S)] = 1/3; and the effect on the treated
    sum_{C(i)} (Y1(i)-Y0(i)) / #{C} equals 0.
- alias: "eq_4_repaired"
  label: "Equation (4)"
  grade: "repair"
  back_translation: |
    U finite with N units, 0 < n1 < N, C, Y1, Y0 arbitrary with at least one unit having C true. S uniform on size n1 subsets.
    Let p = #{i : C(i)}/N (population application rate) and D(S) as in Equation (2).
    Conclusion: E_S[D(S)/p] = sum_{C(i)} (Y1(i)-Y0(i)) / #{i : C(i)}.
- alias: "fn_7"
  label: "Footnote 7"
  grade: "regularity"
  back_translation: |
    U finite with N units, 0 < n1 <= N, any C. S uniform on size n1 subsets.
    Conclusion: E_S[(1/n1) sum_{i in S} 1{C(i)}] = #{i : C(i)}/N.
- alias: "eq_5"
  label: "Equation (5)"
  grade: "extra hypothesis"
  back_translation: |
    (Omega, mu) a measure space, n1, n0 positive integers, sigma2 and A real (A unrestricted). Y_i, i in a treatment block of n1
    and a control block of n0, are square integrable, pairwise independent, each with variance sigma2 (means unrestricted).
    Conclusion: Var( (mean of the n1 treatment Y - mean of the n0 control Y) / A ) = sigma2 / (A^2 N T (1-T)),
    with N = n1+n0 and T = n1/N. (At A = 0 both sides are 0 by the division convention.)
- alias: "eq_5_subjects"
  label: "Equation (5), conclusions"
  grade: "regularity"
  back_translation: |
    Write V(A,N,T) = sigma2/(A^2 N T (1-T)). For all 0 < sigma2, 0 < A, 0 < N < N', 0 < T < 1:
    V(A,N',T) < V(A,N,T).
- alias: "eq_5_rate"
  label: "Equation (5), conclusions"
  grade: "regularity"
  back_translation: |
    For all 0 < sigma2, 0 < N, 0 < A < A', 0 < T < 1: V(A',N,T) < V(A,N,T), where V(A,N,T) = sigma2/(A^2 N T (1-T)).
- alias: "eq_5_share"
  label: "Equation (5), conclusions"
  grade: "regularity"
  back_translation: |
    For all 0 < sigma2, 0 < A, 0 < N, T real and 0 < T' < 1 with |T - 1/2| < |T' - 1/2|: V(A,N,T) < V(A,N,T').
- alias: "fn_11_treatment"
  label: "Footnote 11"
  grade: "regularity"
  back_translation: |
    For all real sigma2, A, t, c, 0 < m: V(A, t+m+c, (t+m)/(t+m+c)) < V(A, t+c, t/(t+c)).
    That is, adding m to the treatment group of size t (control size c fixed) strictly lowers the variance.
- alias: "fn_11_control"
  label: "Footnote 11"
  grade: "regularity"
  back_translation: |
    For all real sigma2, A, t, c, 0 < m: V(A, t+c+m, t/(t+c+m)) < V(A, t+c, t/(t+c)).
- alias: "prop_1"
  label: "Proposition 1"
  grade: "repair"
  back_translation: |
    For all 0 < sigma2, 0 < A, 0 < N, 0 <= n, 0 < T < 1, 0 < X:
    V(A X, N+n, T) < V(A, N, T) if and only if sqrt(N/(N+n)) < X.
- alias: "prop_1_literal"
  label: "Proposition 1"
  grade: "counterexample"
  back_translation: |
    A numerical fact: sqrt(100/(100+900)) < 1 - 1/2, and with sigma2 = 1, T = 1/2, writing V(A,N,T) = sigma2/(A^2 N T (1-T)):
    V(1/2, 1000, 1/2) < V(1, 100, 1/2). So 900 subjects are added, the rate falls by the proportion 1/2, which exceeds
    sqrt(100/1000), and the variance still falls.
- alias: "prop_2_literal"
  label: "Proposition 2"
  grade: "counterexample"
  back_translation: |
    A numerical fact with N = 100, t = 5, n = 45, rate factor 1/2: sqrt( 5 (100-5) / ((5+45)(100-5-45)) ) < 1 - 1/2, and
    1/((1/2)^2 (5+45)(1 - (5+45)/100)) < 1/(1^2 * 100 * (5/100)(1 - 5/100)).
    So the rate falls by the proportion 1/2, which exceeds the threshold, and the shift of 45 subjects still lowers the variance.
- alias: "prop_2"
  label: "Proposition 2"
  grade: "repair"
  back_translation: |
    For all 0 < sigma2, 0 < A, 0 < X and reals N, t, n with 0 < t < N and 0 < t+n < N (n may have either sign):
    sigma2/((A X)^2 (t+n) (1 - (t+n)/N)) < sigma2/(A^2 N (t/N)(1 - t/N))
    if and only if sqrt( t (N-t) / ((t+n)(N-t-n)) ) < X.
- alias: "eq_6"
  label: "Equation (6)"
  grade: "matched"
  back_translation: |
    Definition: varS(sigma2,P,A,N,T) = sigma2 / (P^2 A^2 N T (1-T)), for all reals.
- alias: "eq_7"
  label: "Equation (7)"
  grade: "matched"
  back_translation: |
    Definition: varR(sigma2,P,A,N,T) = sigma2 / (A^2 N (P T)(1 - P T)), for all reals.
- alias: "eq_8"
  label: "Equation (8)"
  grade: "matched"
  back_translation: |
    Definition: varM(sigma2,P,A,N,T) = sigma2 / (A^2 (P N) T (1-T)), for all reals.
- alias: "eq_6_remark"
  label: "Equations (6) and (8), remarks"
  grade: "regularity"
  back_translation: |
    For all 0 < sigma2, 0 < A, 0 < N, 0 < T < 1 and 0 < P < P': varS(P') < varS(P).
- alias: "eq_8_remark"
  label: "Equations (6) and (8), remarks"
  grade: "regularity"
  back_translation: |
    For all 0 < sigma2, 0 < A, 0 < N, 0 < T < 1 and 0 < P < P': varM(P') < varM(P).
- alias: "eq_7_remark_counterexample"
  label: "Equation (7), remark"
  grade: "counterexample"
  back_translation: |
    For all 0 < sigma2, 0 < A, 0 < N, 1/2 < T < 1: the value P = 1/(2T) lies in (0,1) and varR(1/(2T)) < varR(1).
- alias: "eq_7_remark_repaired"
  label: "Equation (7), remark"
  grade: "repair"
  back_translation: |
    For all 0 < sigma2, 0 < A, 0 < N, 0 < T and 0 < P < P' with P' T <= 1/2: varR(P') < varR(P).
- alias: "prop_3"
  label: "Proposition 3"
  grade: "regularity"
  back_translation: |
    For all 0 < sigma2, 0 < A, 0 < N, 0 < T < 1, 0 < P < 1: varR < varS at the same parameters.
- alias: "prop_4_standard"
  label: "Proposition 4"
  grade: "regularity"
  back_translation: |
    For all 0 < sigma2, 0 < A, 0 < N, 0 < T < 1, 0 < P < 1: varM < varS at the same parameters.
- alias: "prop_4_rolling"
  label: "Proposition 4"
  grade: "regularity"
  back_translation: |
    For all 0 < sigma2, 0 < A, 0 < N, 0 < T < 1, 0 < P < 1: varR < varM at the same parameters.
- alias: "sec_6_unbiased"
  label: "Section 6, unbiasedness"
  grade: "regularity"
  back_translation: |
    U a finite set of subjects, n1 a natural number, C a subset of U, Y1, Y0, YP real on U with YP = Y0 on C.
    Let F be the family of subsets S of U with exactly n1 elements such that both S intersect C and C minus S are nonempty,
    and assume F is nonempty. For S in F let d(S) = mean of Y1 over S intersect C minus mean of YP over C minus S.
    Conclusion: the uniform average of d(S) over F equals the mean of Y1 - Y0 over C.
    (The uniform average over F is the expectation under complete randomization of n1 subjects conditional on both groups being nonempty.)
- alias: "sec_6_population"
  label: "Section 6, unbiasedness"
  grade: "side result"
  back_translation: |
    Probability space; Z, CT, CP : Omega -> {true,false}, Y1, Y0, YP real. Z, CT, Y1, Y0 measurable, Y1 and Y0 integrable.
    Z is independent of the triple (Y1, Y0, CT). CP = CT, YP = Y0. P(Z = true) and P(Z = false) are nonzero.
    Observed outcome Y = Y1 if Z else YP. E[. | event] is the integral over the event divided by its probability (0 if null).
    Conclusion: E[Y | Z, CT] - E[Y | not Z, CP] = E[Y1 - Y0 | CT].
- alias: "sec_6_bias"
  label: "Section 6, unbiasedness"
  grade: "side result"
  back_translation: |
    Probability space; Z, CT, CP, Y1, YP measurable, Y1, Y0, YP integrable; Z independent of (Y1,CT) and Z independent of (YP,CP);
    both values of Z have nonzero probability. With Y = Y1 if Z else YP:
    E[Y | Z, CT] - E[Y | not Z, CP] = E[Y1 - Y0 | CT] + (E[Y0 | CT] - E[Y0 | CP]) - E[YP - Y0 | CP].
- alias: "sec_6_composition"
  label: "Section 6, unbiasedness"
  grade: "side result"
  back_translation: |
    Probability space; Z, CT, CP, Y0 measurable, Y0 integrable, Z independent of (Y0,CT,CP), both values of Z have nonzero probability.
    With observed outcome Y0 in both arms: E[Y0 | Z, CT] - E[Y0 | not Z, CP] = E[Y0 | CT] - E[Y0 | CP].
- alias: "eq_9"
  label: "Equation (9)"
  grade: "matched"
  back_translation: |
    Definition: varC(sigma2,P,Nc,T) = sigma2 / (P Nc T (1-T)), for all reals.
- alias: "prop_5"
  label: "Proposition 5"
  grade: "regularity"
  back_translation: |
    For all 0 < sigma2, 0 < P <= 1, 0 < N, 0 < T < 1 there is 0 < a0 such that for every A with 0 < A < a0:
    varC(P, Nc = A N T, T) is strictly less than each of varS(P,A,N,T), varM(P,A,N,T), varR(P,A,N,T).
- alias: "prop_5_appendix"
  label: "Proposition 5"
  grade: "side result"
  back_translation: |
    For all 0 < sigma2, 0 < N, 0 < T < 1, 0 < A < T: at P = 1, varC(1, A N T, T) is strictly less than each of
    varS(1,A,N,T), varM(1,A,N,T), varR(1,A,N,T).
- alias: "prop_5_shortfall"
  label: "Proposition 5"
  grade: "side result"
  back_translation: |
    A numerical fact: 2/5 < 1/2 and, with sigma2 = 1, P = 3/10, A = 2/5, N = 1000, T = 1/2:
    varR < varC(Nc = A N T = 200).
- alias: "prop_5_other_reading"
  label: "Proposition 5"
  grade: "side result"
  back_translation: |
    For all 0 < sigma2, 0 < A < 1, 0 < N, 0 < T < 1: varC(P = 1, Nc = A N, T) < sigma2/(A^2 N T (1-T)).
- alias: "sec_6_equal_power"
  label: "Section 6, equal power"
  grade: "regularity"
  back_translation: |
    For all 0 < sigma2, 0 < A, 0 < N, 0 < T < 1: varC(P = 1, Nc = A N T, T) = sigma2/(A^2 N T (1-T)) if and only if T = A.
- alias: "prop_6_standard"
  label: "Proposition 6"
  grade: "regularity"
  back_translation: |
    For all 0 < sigma2, 0 < P, 0 < A, 0 < N, 0 < T < 1: varC(P, A N T, T) < varS(P,A,N,T) if and only if P A < T.
- alias: "prop_6_matched"
  label: "Proposition 6"
  grade: "regularity"
  back_translation: |
    For all 0 < sigma2, 0 < P, 0 < A, 0 < N, 0 < T < 1: varC(P, A N T, T) < varM(P,A,N,T) if and only if A < T.
- alias: "prop_6_rolling"
  label: "Proposition 6"
  grade: "regularity"
  back_translation: |
    For all 0 < sigma2, 0 < P <= 1, 0 < A, 0 < N, 0 < T < 1: varC(P, A N T, T) < varR(P,A,N,T)
    if and only if A (1 - P T) < T (1 - T).
```

## Proof sketches

```yaml
- label: "Equation (2)"
  sketch: |
    Take the potential outcome under assignment to be Y1 for subjects who would be treated and Y0
    otherwise, and the outcome under control to be Y0. The intent-to-treat difference is then an
    ordinary difference in means under complete randomization, so `E_diffInMeans_eq_sate` gives
    its expectation as the average of the two potential outcomes' difference over all N subjects.
- label: "Equation (4)"
  sketch: |
    The counterexample has three subjects, the first two of whom would be treated if assigned, no
    treatment effect, outcomes (0, 0, 1), and two subjects assigned to treatment. Enumerating the
    three equally likely assignments gives estimates -1, 1 and 1, with a nonzero denominator each
    time, so the mean is 1/3 while the effect on the treated is 0; the printed unbiasedness fails
    because the random denominator is correlated with the numerator. The repair divides by the
    population rate `appRate`, which is a constant: it factors out of the expectation, `E_itt`
    supplies the numerator, and the average effect of assignment divided by the share who would be
    treated is `tot`. This repaired quantity uses a rate the experimenter does not observe, and it
    assumes nobody in the control group is treated.
- label: "Footnote 7"
  sketch: |
    The treated share of the treatment group is the treated-arm mean of the indicator that a
    subject would be treated. `E_treatedMean` says its expectation under complete randomization is
    the population mean of that indicator, which is the application rate.
- label: "Equation (5)"
  sketch: |
    For independent outcomes with common variance and a known rate A, write the difference of
    group means divided by A as one weighted sum, with weight 1/(n1 A) on treated subjects and
    -1/(n0 A) on controls. `IndepFun.variance_sum_mul` turns its variance into the sum of squared
    weights times the common variance, and algebra gives the printed formula with N = n1 + n0 and
    T = n1/N. The estimator of equation (4), with an estimated rate, is not covered.
- label: "Equation (5), conclusions"
  sketch: |
    Each comparison has the same positive numerator, so it reduces to comparing denominators. More
    subjects or a higher rate make the denominator larger. For the share, a larger distance from
    one half gives a larger square, hence a smaller value of T(1 - T).
- label: "Footnote 11"
  sketch: |
    With group sizes t and c, `varTOT_groups` rewrites equation (5) as the variance over A squared
    times (1/t + 1/c). Adding subjects to either group strictly lowers its reciprocal and leaves
    the other unchanged.
- label: "Proposition 1"
  sketch: |
    As printed the claim is false: going from 100 to 1000 subjects while the rate halves is a drop
    of 1/2, above the threshold of about 0.32, and numerical evaluation shows that the variance
    falls. For the repair, cancel the common numerator and the common positive factor A squared
    T(1 - T) from the two variances. The new variance is smaller exactly when N < X squared (N +
    n), which is the same as X exceeding the square root of N/(N + n). Here X is the factor
    multiplying the application rate, as in the appendix, where the printed statement speaks of
    the size of its drop.
- label: "Proposition 2"
  sketch: |
    The printed statement fails as Proposition 1 does: moving 45 of 100 subjects into a treatment
    group of 5 while the rate halves is a drop of 1/2, above the threshold of about 0.44, and the
    variance falls. For the repair, both denominators factor as A squared over N times a product:
    t(N - t) before the move, and X squared (t + n)(N - t - n) after it. Cancelling the common
    factor, the variance falls exactly when X squared exceeds the ratio of the two products, and
    `Real.sqrt_lt'` states this with a square root.
- label: "Equation (6)"
  sketch: |
    This is a definition: equation (5) with application rate PA.
- label: "Equation (7)"
  sketch: |
    This is a definition: equation (5) with treatment share PT.
- label: "Equation (8)"
  sketch: |
    This is a definition: equation (5) with PN subjects.
- label: "Equations (6) and (8), remarks"
  sketch: |
    The standard protocol is equation (5) at rate PA, so a smaller P is a lower rate and
    `varTOT_lt_of_rate_lt` applies. The matched protocol is equation (5) with PN subjects, so a
    smaller P means fewer subjects and `varTOT_lt_of_subjects_lt` applies.
- label: "Equation (7), remark"
  sketch: |
    The rolling protocol is equation (5) with share PT, and by `varTOT_lt_of_share` the variance
    is smaller the closer PT is to one half. The printed claim therefore fails for every T above
    one half: stopping at P = 1/(2T) gives two equal groups and less variance than finishing. The
    repair assumes P'T is at most one half, so that lowering P from P' moves PT further below one
    half and the variance rises.
- label: "Proposition 3"
  sketch: |
    The Lean chains the two halves of Proposition 4: the rolling variance is below the matched
    variance (`varR_lt_varM`), which is below the standard variance (`varM_lt_varS`). This
    replaces the appendix's argument from the limits of a factor as T goes to 0 and to 1.
- label: "Proposition 4"
  sketch: |
    All three variances share the numerator, so each inequality compares denominators. The matched
    denominator exceeds the standard one because P squared is less than P when P is below 1. The
    rolling denominator exceeds the matched one because 1 - PT is greater than 1 - T.
- label: "Section 6, unbiasedness"
  sketch: |
    Average the difference in completers' means over the assignments that leave neither group of
    completers empty. Swapping two completers maps this family of assignments to itself, so every
    completer has the same total weight in the average of the treatment-group mean
    (`sum_mean_eq_of_swap`). The weights add up to the number of assignments, so that average is
    the plain mean of treated outcomes over all completers, and the placebo group works the same
    way. With no placebo effect, the difference is the effect on completers. The population
    version uses `setAverage_preimage_inter_of_indepFun` to remove the conditioning on assignment,
    and splitting each mean around the untreated outcome gives the bias when the assumptions fail.
- label: "Equation (9)"
  sketch: |
    This is a definition: equation (5) with application rate 1 and P times Nc subjects.
- label: "Proposition 5"
  sketch: |
    Set the number of placebo subjects to ANT, so that the designs make the same number of
    contacts, and take T(1 - T) as the threshold for A. Below it, A < T and A(1 - PT) < T(1 - T),
    so the three equivalences of Proposition 6 give all three comparisons for every P up to 1. A
    second alias shows that A < T suffices when P = 1, a third gives a case with A < T and P < 1
    where the rolling protocol wins, and a fourth shows that if placebo contacts were not charged
    the placebo design would beat the standard one at every rate below 1 (stated at P = 1).
- label: "Section 6, equal power"
  sketch: |
    At P = 1 and ANT placebo subjects, the two variances have the same numerator and denominators
    that differ only by exchanging one factor of A for one factor of T. Clearing denominators
    shows they are equal exactly when T = A.
- label: "Proposition 6"
  sketch: |
    With ANT placebo subjects, each comparison reduces to comparing denominators after cancelling
    a common positive factor. What remains is PA against T for the standard protocol, A against T
    for the matched protocol, and A(1 - PT) against T(1 - T) for the rolling protocol. Each step
    is reversible, so the Lean proves the converses as well.
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.Nickerson2005.Paper` succeeds with no `sorry`.
- `scripts/axcheck.sh Nickerson2005` reports only the standard axioms.
- Review: a second agent re-derived the findings from the paper, and a third back-translated every
  alias from the Lean alone. They found that the first counterexample to Proposition 1 refuted only
  its converse, that Section 6 had been proved only in the population, and several overstatements in
  prose. All were fixed, and the changed statements were graded again. The proof sketches of
  Propositions 1 and 2 and Section 6 were revised by the author of the Lean after the review.
- Mirror test: exact comparisons on a grid of `(P, A, T)`, enumeration of complete randomization
  for equations (2) and (4), and the Section 7 power figures.

## Upstream results used

`E_diffInMeans_eq_sate`, `E_treatedMean`, `completeRandomization` (Causalean);
`IndepFun.variance_sum_mul`, `setAverage_preimage_inter_of_indepFun` (this library's `ForMathlib`).
