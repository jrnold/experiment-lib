# Proof check: Johnson, Lewis, and Nubbemeyer, "Ghost Ads: Improving the Economics of Measuring Online Ad Effectiveness" (SSRN 2620078)

Lean: `ExperimentLib/Papers/JohnsonLewisNubbemeyer/` (namespace
`ExperimentLib.JohnsonLewisNubbemeyer`): `Identification.lean` (Lemma 1, equations (1) to (4),
the PSA bias of Section 3.1.3, Lemmas 3 and 4), `Precision.lean` (Lemma 2), `Arithmetic.lean`
(Appendix A and footnote 7), `Paper.lean`. Shared code: `ExperimentLib/ForMathlib/Probability/
Independence/SetAverage.lean` (conditional means on events under independence, and the law of
total expectation over a two-set partition) and `ExperimentLib/ForMathlib/Probability/Moments/
VarianceSum.lean` (the variance of a weighted sum of pairwise independent variables). Python
mirror: `tests/test_exact_johnson_lewis_nubbemeyer.py`.

Source: SSRN working paper 2620078, version dated January 12, 2017 (59 pages), PDF in
`~/data/experiment-lib/papers/ssrn-2620078/ssrn-2620078.pdf` (page images at 110 dpi in
`pages/`), licence: SSRN, all rights reserved, so `formalPapers := .ineligible`. Not on arXiv.

Read from: PDF text extraction. Every statement in the outline was transcribed from the page
images: Lemma 1 (p. 10), the ATET display (p. 9), equations (1) to (4) (pp. 11 to 13), Lemma 2
(p. 20), Lemmas 3 and 4 and equation (5) (pp. 23 and 24), footnote 7 (p. 33), Appendix A
(p. 50), and the proofs in Web Appendix B (pp. 51 to 53). The findings below were checked
against those pages.

## Summary

The paper's identification results hold under the reading its proofs use, and its precision
comparison holds as stated. Lemma 1 (the placebo design identifies the ATET), equations (1),
(3) and (4), the bias sign of PSA estimates in Section 3.1.3, the ATET decomposition of
Lemma 3, and the Wald-type formula (5) of Lemma 4 are proved in Lean for a general probability
space, with outcomes that need only be integrable. Lemma 2 is proved in the paper's own sampling
model (independent draws, fixed stratum counts): the variance ratio is exactly
`1 + ((1 - α)/α) K`, it exceeds one, and it is `O(1/α)`. Appendix A's variance bound and the
power calculation of footnote 7 are proved. What is off:

1. **Lemmas 3 and 4, Assumption A3** (minor): A3 as printed ("`D̂` and `Z` are statistically
   independent"), with the paper's randomization assumption (`Z` independent of
   `[Y(1), Y(0)]` and `[D(T), D(C)]`), does not give what both proofs use, the independence of
   `Z` from `D̂` and `D(T)` jointly. On 16 equally likely atoms with `Z` independent of `D̂` and
   of `(Y(1), Y(0), D(T))`, both lemmas fail: `ATET = 0` while the right side of Lemma 3 is
   `1/3`, and `LATE_PGA = 1/3` while the right side of (5) is `0`. The text calls `D̂` a
   "predetermined" prediction, so the intended assumption is joint independence; the Lean
   states it that way. Verified exactly in the mirror test.
2. **Lemma 2, proof** (nit): the proof defines `Var[y | Z = z, ξ₁ = 1, ξ₂ = e] ≡ σ_{z,e}` and
   then uses `σ²_{z,e}` as that variance, and calls the less refined estimator `ITT₂` where it
   means `ITT₁` (p. 51).
3. **Lemma 2, variance convention** (remark): the proof's variance formulas hold the stratum
   counts (`ατN` exposed among `τN` treated) fixed. Under independent sampling with random
   counts, each arm's variance gains a between-stratum term `α(1 - α)(μ_{z,1} - μ_{z,0})²`, and
   the ratio becomes `1 + ((1 - α)/α) K + (1 - α) M / A₁` with `M ≥ 0`. The inequality and
   the order `O(1/α)` survive; the exact ratio and the claim that equal variances give a ratio
   of `1/α` become lower bounds. Proved in Lean (`varianceRatio_iid_eq`) and checked exactly in
   the mirror.
4. **Section 5.3, cost claims** (nit, not formalized): "save 58% of its ad budget" is
   `1 - 3/7 = 57.1%`; the "$45,000 cost of a PSA test" is `$30,500 × 10/7 = $43,571`; "costs
   fall 83%" uses the rounded share `p = 6%` (`p = 5.56%` gives 84%). Checked in the mirror.

## Paper outline

```yaml
estimand: "ATET = E[Y(1) - Y(0) | D = 1], the average effect of ad exposure on the exposed"
settings:
  superpopulation-tc:
    random: "a consumer drawn from the population; the assignment Z in {T, C}"
    fixed: "nothing; potential outcomes Y(1), Y(0), potential exposure D(T), eligibility xi and the prediction D-hat are random variables on the same space"
    law: "Z independent of the potential outcomes; D(C) = 0 (one-sided noncompliance); realized D = D(Z), Y = Y(D)"
    results: ["Section 2.1, assumptions", "Display on p. 9", "Equation (2)", "Equation (3)", "Lemma 3", "Lemma 4"]
  superpopulation-placebo:
    random: "a consumer drawn from the population; the assignment Z in {T, C^P}"
    fixed: "nothing; Y(1), Y(0), Y(P), D(T), D(C^P) are random variables"
    law: "Z independent of the potential outcomes; D(C^P) in {0, P}; realized D = D(Z), Y = Y(D)"
    results: ["Lemma 1", "Equation (1)", "Equation (4)", "Section 3.1.3, PSA bias"]
  sampling-lemma-2:
    random: "the outcomes of the sampled consumers"
    fixed: "the sample sizes: N xi_1-eligible consumers, tau N treated, alpha tau N of them xi_2-eligible (likewise alpha (1 - tau) N in control); the exposure rates"
    law: "independent draws; a consumer in arm z and xi_2-stratum e has outcome variance sigma_{z,e}^2"
    results: ["Lemma 2"]
  finite-list:
    random: "nothing"
    fixed: "outcomes y_1, ..., y_N"
    law: "none (algebra on a finite list)"
    results: ["Appendix A", "Footnote 7", "Section 5.3, cost claims"]
results:
  - label: "Section 2.1, assumptions"
    kind: assumption
    source: own
    statement: |
      Let D_i \in \{0, 1\} be the active treatment received by consumer i ... We denote i's
      realized outcome by Y_i \equiv Y_i(D_i). ... Let Z_i \in \{T, C\} denote i's treatment
      assignment ... If assigned to the control group, i is held out from receiving the focal ad:
      D_i(C) = 0. ... We assume that treatment assignment can only affect outcomes through the
      active treatment (the exclusion restriction), so that we can write Y_i(D_i) as a function
      of the active treatment alone. We assume that Z_i is assigned randomly so that Z_i is
      statistically independent of potential outcomes [Y_i(1), Y_i(0)] and [D_i(T), D_i(C)]. We
      implicitly assume that Y_i(D_i) does not depend on the treatment other consumers are
      assigned and that there are no different forms of each treatment with different potential
      outcomes. This is the Stable Unit Treatment Value Assumption (SUTVA).
    inherits: []
    depends_on: []
    readings:
      - choice: "independence of Z from [Y(1), Y(0)] and from [D(T), D(C)]: separately or jointly"
        reading: "jointly, with any further pre-treatment variable the result uses (the eligibility xi, the prediction D-hat): Z is independent of the whole tuple"
        evidence: "the proofs condition Y(0) on D(T) (p. 9, p. 51) and on D-hat (p. 53); for D-hat see Finding 1"
      - choice: "exclusion restriction and SUTVA"
        reading: "the realized outcome is Y = Y(D) with D = D(Z), a function of the unit's own assignment only"
        evidence: "the text's Y_i = Y_i(D_i)"
  - label: "Display on p. 9"
    kind: result
    source: own
    statement: |
      Now, we return to the problem of computing ATET. With random assignment,
      ATET = E[Y(1)|Z = T, D(T) = 1] - E[Y(0)|Z = C, D(T) = 1].
    inherits: ["Section 2.1, assumptions"]
    depends_on: []
    readings:
      - choice: "ATET = E[Y(1) - Y(0) | D = 1] conditions on realized D"
        reading: "D = 1 is the event Z = T and D(T) = 1, since D(C) = 0"
        evidence: "Section 2.1 defines D_i(C) = 0 and the realized treatment D_i = D_i(Z_i)"
      - choice: "independence of Z from [Y(1), Y(0)] and from [D(T), D(C)]: separately or jointly"
        reading: "Z is independent of (Y(1), Y(0), D(T)) jointly"
        evidence: "the display conditions Y(0) on D(T) = 1, which needs the joint statement"
  - label: "Lemma 1"
    kind: result
    source: own
    statement: |
      Lemma 1. Given randomization, the exclusion restriction and SUTVA as well as for all i
      A1: (perfect blind) D_i(C^P) = P and D_i(T) = 1 or D_i(C^P) = 0 = D_i(T) and
      A2: (no placebo effect) Y_i(P) = Y_i(0),
      then ATET = E[Y|Z = T, D = 1] - E[Y|Z = C^P, D = P].
    inherits: ["Section 2.1, assumptions"]
    depends_on: ["Display on p. 9"]
    readings:
      - choice: "joint or separate independence"
        reading: "Z independent of (Y(1), Y(0), Y(P), D(T), D(C^P)) jointly"
        evidence: "the proof (p. 51) conditions Y(0) on D(T) = 1 and on D(C^P) = P"
      - choice: "the proof's first step compares Z = C with Z = C^P, but the placebo design has no arm C"
        reading: "ATET is E[Y(1) - Y(0) | Z = T, D(T) = 1]; the Lean shows directly that it equals the observable contrast"
        evidence: "under independence both conditional means equal E[Y(0) | D(T) = 1], which is what the step uses"
  - label: "Equation (1)"
    kind: result
    source: own
    statement: |
      Letting the PSA play the role of P in Lemma 1, the ad effect is given by
      (1) ATET_{PSA} = E[Y|Z = T, D = 1] - E[Y|Z = C^{PSA}, D = PSA].
    inherits: ["Section 2.1, assumptions"]
    depends_on: ["Lemma 1"]
    readings: []
  - label: "Equation (2)"
    kind: definition
    source: own
    statement: |
      ITT measures the experimental difference among eligible consumers, denoted by the
      indicator xi, regardless of ad exposure given by
      (2) ITT = E[Y|Z = T, xi = 1] - E[Y|Z = C, xi = 1].
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (3)"
    kind: result
    source: "cited: Imbens and Angrist (1994); with D(C) = 0 this is Bloom's (1984) identity"
    statement: |
      Imbens & Angrist (1994) show that ITT and ATET are related by:
      (3) ATET_{ITT} = ITT / Pr(D = 1|Z = T, xi = 1).
    inherits: ["Section 2.1, assumptions"]
    depends_on: ["Equation (2)", "Display on p. 9"]
    readings:
      - choice: "what ATET_ITT is asserted to equal"
        reading: "ATET = ITT / Pr(D = 1 | Z = T, xi = 1)"
        evidence: "the next sentence: ITT's difference is the effect among the exposed, which is ATET; the difference among the unexposed is zero"
      - choice: "conditions on xi"
        reading: "D(T) = 1 implies xi = 1, and Z is independent of (Y(1), Y(0), D(T), xi) jointly"
        evidence: "p. 12: xi' is a pre-condition to exposure and orthogonal to treatment assignment"
  - label: "Equation (4)"
    kind: result
    source: own
    statement: |
      The Ghost Ad control group is equivalent to the ITT control group, so Assumption A2 is
      satisfied. The conditions of Lemma 1 are satisfied, so the Ghost Ad methodology yields the
      ATET estimator
      (4) ATET_{GA} = E[Y|Z = T, D = 1] - E[Y|Z = C^{GA}, D = GA].
    inherits: ["Section 2.1, assumptions"]
    depends_on: ["Lemma 1"]
    readings:
      - choice: "what the ghost-ad construction guarantees"
        reading: "a control consumer is logged as D = GA exactly when D(T) = 1 (A1 by construction) and has the ITT control outcome Y(0) (A2)"
        evidence: "Section 3: the simulated auction records the would-be focal ad; control consumers see the ads they would see absent the focal advertiser"
  - label: "Section 3.1.3, PSA bias"
    kind: result
    source: own
    statement: |
      The bias of the PSA estimates (eq. 1) depend on the sign of the net externality of the
      displaced advertisers. If competing advertisers pull customers away on net, PSA estimates
      will be too low. ... If the displaced ads instead have positive spillovers, then PSA
      estimates will be too high because they eliminate this favorable externality.
    inherits: ["Section 2.1, assumptions"]
    depends_on: ["Lemma 1", "Equation (1)"]
    readings:
      - choice: "net externality"
        reading: "the sign of E[Y(P) - Y(0) | D(T) = 1]: competitors pull customers away on net when it is positive"
        evidence: "Y(0) is the outcome with the displaced (competing) ads, Y(P) the outcome with the PSA; A2 fails exactly by this difference"
  - label: "Lemma 2"
    kind: result
    source: own
    statement: |
      Lemma 2. A) For eligibility criterion xi and exposure rate
      alpha = Pr[D = 1|Z = T, xi = 1],
      Var(\widehat{ATET}_{ITT}) > Var(\widehat{ATET}_{GA}) and
      Var(\widehat{ATET}_{ITT})/Var(\widehat{ATET}_{GA}) is O(1/alpha).
      B) Given the more refined eligibility criterion xi_2 = 1 \implies xi_1 = 1,
      Var(\widehat{ATET}_{ITT_1}) > Var(\widehat{ATET}_{ITT_2}).
    inherits: ["Section 2.1, assumptions"]
    depends_on: ["Equation (3)", "Equation (4)"]
    readings:
      - choice: "the variance of an estimator"
        reading: "independent draws with the stratum counts fixed: N xi_1-eligible, tau N treated, alpha tau N of them xi_2-eligible, alpha (1 - tau) N likewise in control"
        evidence: "the proof (p. 51) writes Var(\\widehat{ITT}_2) = sigma_{T,1}^2/(alpha tau N) + sigma_{C,1}^2/(alpha (1 - tau) N)"
      - choice: "the exposure rate in the rescaled estimator"
        reading: "ATET_ITT hat = ITT hat / alpha with alpha known, not estimated"
        evidence: "the proof takes Var(ITT hat / alpha) = Var(ITT hat) / alpha^2"
      - choice: "Part A as a case of Part B"
        reading: "xi_2 = D(T), whose exposure rate is 1, so ATET_GA hat = ITT_2 hat"
        evidence: "p. 52: by replacing xi_1 with generic xi and xi_2 with D(T)"
      - choice: "O(1/alpha)"
        reading: "with the outcome variances and tau held fixed, the ratio is bounded by a constant times 1/alpha as alpha tends to 0, and alpha times the ratio tends to K"
        evidence: "p. 52: the limit of the ratio over 1/alpha is K"
      - choice: "strict inequality"
        reading: "needs alpha below 1 and some unexposed stratum with positive variance (K positive)"
        evidence: "the proof's 1 + ((1 - alpha)/alpha) K exceeds 1 exactly then"
  - label: "Lemma 3"
    kind: result
    source: own
    statement: |
      Lemma 3. A3: If \widehat{D} and Z are statistically independent, then
      ATET = LATE_{PGA} \cdot Pr[\widehat{D} = 1|Z = T, D = 1] + \varepsilon
      where
      LATE_{PGA} \equiv E[Y|Z = T, D = 1, \widehat{D} = 1] - E[Y(0)|Z = C, D(T) = 1, \widehat{D} = 1]
      \varepsilon \equiv LATE_{\widehat{D}=0} \cdot Pr[\widehat{D} = 0|Z = T, D = 1]
      LATE_{\widehat{D}=0} \equiv E[Y|Z = T, D = 1, \widehat{D} = 0] - E[Y(0)|Z = C, D(T) = 1, \widehat{D} = 0].
    inherits: ["Section 2.1, assumptions"]
    depends_on: ["Display on p. 9"]
    readings:
      - choice: "A3: independence of D-hat and Z alone, or of Z from (D-hat, D(T), Y(1), Y(0)) jointly"
        reading: "joint: Z independent of (Y(1), Y(0), D(T), D-hat)"
        evidence: "p. 23 calls D-hat a predetermined prediction; the proof (p. 53) uses the independence of Z from D-hat and D(T); the pairwise reading makes the lemma false (Finding 1)"
  - label: "Lemma 4"
    kind: result
    source: own
    statement: |
      Lemma 4. Given the independence of \widehat{D} and Z,
      (5) LATE_{PGA} = (E[y|Z = T, \widehat{D} = 1] - E[y|Z = C, \widehat{D} = 1]) / Pr[D = 1|Z = T, \widehat{D} = 1].
    inherits: ["Section 2.1, assumptions"]
    depends_on: ["Lemma 3"]
    readings:
      - choice: "independence"
        reading: "joint, as in Lemma 3"
        evidence: "the proof (p. 53) uses the independence of Z from D(T) and D-hat"
  - label: "Footnote 7"
    kind: result
    source: own
    statement: |
      Denote the average experimental difference by delta and the number of users by N. Assume
      the variance of the outcome sigma^2 is equal across treatment groups. For the
      t-statistic = delta/SE(delta) to be the same when the treatment effect doubles, we find that
      the proportion of users in the treatment group p = 5.6% solves
      2 delta/(sigma/\sqrt{N p (1-p)}) = delta/(sigma/\sqrt{N*0.3*0.7}).
    inherits: []
    depends_on: []
    readings:
      - choice: "which root"
        reading: "the root below one half, p = (1 - \\sqrt{0.79})/2"
        evidence: "the text's 6/94 design"
  - label: "Appendix A"
    kind: result
    source: own
    statement: |
      Var(\sum_{i=1}^N y_i) = N * Var(y) = N ( (1/N) \sum y_i^2 - ((1/N) \sum y_i)^2 )
      = \sum y_i^2 - (1/N) (\sum y_i)^2.
      We derive a conservative approximation for this variance using the following logic
      Var(\sum_{i=1}^N y_i) \le \sum_{i=1}^N y_i^2 = \sum_{i=1}^{N^0} (y_i^0)^2
      where the squared sum of non-zero outcomes is observed.
    inherits: []
    depends_on: []
    readings:
      - choice: "Var(y)"
        reading: "the population variance of y_1, ..., y_N with divisor N; Var(sum) = N Var(y) for independent draws"
        evidence: "the second line expands Var(y) with divisor N"
  - label: "Section 5.3, cost claims"
    kind: result
    source: own
    statement: |
      If Sportsing had to pay for PSAs for the 30% control group, the experiment's cost would
      rise by 43%. ... Sportsing can obtain the same statistical power with a 30/70
      treatment-control design rather than the current 70/30 design and save 58% of its ad
      budget. ... shrinking the treatment group to a 6/94 design ... Now, costs fall 83% to only
      $5,000, almost an order of magnitude lower than the $45,000 cost of a PSA test.
    inherits: []
    depends_on: ["Footnote 7"]
    readings:
      - choice: "cost model"
        reading: "ad cost is proportional to the treated share times spend per user; the budget is $30,500"
        evidence: "the text's 43% equals 0.3/0.7"
symbols:
  - name: "D"
    meaning: "realized exposure D(Z); D = 1 only in the treatment group since D(C) = 0 (p. 8)"
  - name: "sigma_{z,e}"
    meaning: "defined on p. 51 as the variance Var[y | Z = z, xi_1 = 1, xi_2 = e] but used as a standard deviation (sigma^2_{z,e} is the variance); the Lean uses sigma^2_{z,e} for the variance"
  - name: "K"
    meaning: "((1 - tau) sigma^2_{T,0} + tau sigma^2_{C,0}) / ((1 - tau) sigma^2_{T,1} + tau sigma^2_{C,1}) (p. 52)"
  - name: "y"
    meaning: "the realized outcome Y; the paper writes y and Y interchangeably"
```

## Findings

### 1. Lemmas 3 and 4 need joint independence (minor)

Printed (p. 23): "A3: If `D̂` and `Z` are statistically independent, then ...". The paper's
randomization assumption (p. 9) makes `Z` independent of `[Y(1), Y(0)]` and `[D(T), D(C)]`. The
proofs (p. 53) use "the independence of `Z` from `D̂` and `D(T)`" to equate
`Pr[D̂ = 1 | Z = C, D(T) = 1]` with `Pr[D̂ = 1 | Z = T, D(T) = 1]`, and they condition `Y(0)` on
`D(T)` and `D̂` together. Pairwise independence does not give this.

Counterexample: let `Z, A, V, U` be independent fair bits, `D(T) = A`, `Y(1) = Y(0) = V` (no ad
effect), and `D̂ = Z xor A` when `U = 0`, `D̂ = V` when `U = 1`. Then `Pr[D̂ = 1 | Z] = 1/2`, so
`D̂` is independent of `Z`, and `Z` is independent of `(Y(1), Y(0), D(T))`. Every cell the lemmas
condition on has positive probability. `ATET = 0`, but `LATE_PGA = 1/3`,
`Pr[D̂ = 1 | Z = T, D = 1] = 1/4`, `LATE_{D̂=0} = 1/3`, so the right side of Lemma 3 is `1/3`. In
(5) the numerator is `3/4 - 3/4 = 0`, so the right side is `0 ≠ LATE_PGA`.

What is true: both lemmas hold when `Z` is independent of `(Y(1), Y(0), D(T), D̂)` jointly. The
paper calls `D̂` "a predetermined binary prediction of `D(T)`" (p. 23), and a variable fixed
before assignment is jointly independent of it under randomization, so this is the intended
assumption and the proof's own wording names it. By `docs/proof-check-guide.md` this is a slip in
a hypothesis whose meaning the proof makes plain: verdict `asStated` under the joint reading,
severity minor. In practice the simulated auction runs before the real one, which is what makes
the joint reading plausible; the paper's Section 5.2 balance tests check `D̂`'s balance across
arms, which tests only the pairwise statement.

Checked exactly in the mirror test (`test_lemma_3_4_fail_under_pairwise_a3`); the Lean proofs
(`atet_eq_latePGA_mul_add`, `latePGA_eq_wald`) take the joint independence.

### 2. Lemma 2, notation in the proof (nit)

On p. 51 the proof writes `Var[y | Z = z, ξ₁ = 1, ξ₂ = e] ≡ σ_{z,e}` and then uses `σ²_{z,e}`
as that variance; and it introduces "the less refined `ITT₂` estimator variance", meaning
`ITT₁`. Neither affects the argument.

### 3. Lemma 2, variance with random stratum counts (remark)

The proof's formulas treat the counts of exposed and unexposed consumers in each arm as fixed
(`ατN` and `(1 - α)τN` in treatment). Under that model the variance of the arm mean is
`(ασ²_{z,1} + (1 - α)σ²_{z,0}) / n_z`, and the printed ratio
`Var(ATET_ITT₁)/Var(ATET_ITT₂) = 1 + ((1 - α)/α) K` is exact (`varianceRatio_eq`).

If instead the ITT sample is an independent sample from the eligible population, so that the
number of exposed consumers in each arm is random, each draw has variance
`ασ²_{z,1} + (1 - α)σ²_{z,0} + α(1 - α)Δ_z²`, where `Δ_z = μ_{z,1} - μ_{z,0}` is the
difference between the mean outcomes of the two strata in arm `z`. Then the ratio is
`1 + ((1 - α)/α) K + (1 - α) M / A₁`, with `M = (1 - τ)Δ_T² + τΔ_C²` and
`A₁ = (1 - τ)σ²_{T,1} + τσ²_{C,1}`, the denominator of `K` (`varianceRatio_iid_eq`;
`varianceRatio_le_iid` gives the lower bound). The extra term is nonnegative and
bounded as `α → 0`, so Lemma 2's inequality and the order `O(1/α)` hold under both models. The
exact ratio and the remark that equal variances give a ratio of `1/α` (p. 52) are lower bounds
under independent sampling: targeted (exposed) consumers typically differ in mean outcome from
the rest, so `Δ_z ≠ 0`. This strengthens the paper's point. Remark, not an error, since the
proof's fixed-count model is stated through its formulas. Checked exactly in the mirror
(`test_lemma_2_iid_between_term`).

The strict inequality needs `α < 1` and a positive variance among the eligible but unexposed
(`K > 0`); at `α = 1` the two estimators coincide. These are degenerate exclusions (ledger).

### 4. Section 5.3, cost arithmetic (nit, not formalized)

With cost proportional to the treated share: a 30/70 design costs `3/7` of the 70/30 design,
a saving of `57.1%`, printed 58%. Paying for PSAs for the control group raises the cost by
`3/7 = 42.9%` (printed 43%, correct), to `$30,500 × 10/7 = $43,571`, printed "$45,000". The
concentrated test costs `2 × 0.06 / 0.7 = 17.1%` of the original with the rounded share 6%
(a fall of 83%, as printed; `$5,229`, printed "only $5,000"); with the exact share
`p = 0.0556` from footnote 7 the fall is 84%. All rounding-level; checked in the mirror
(`test_section_5_3_costs`).

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| All identification results | `Z` independent of the tuple of potential outcomes (and of `ξ`, `D̂`) jointly | the proofs condition outcomes on `D(T)` (and `ξ`, `D̂`) | stated (randomization, p. 9); joint for `D̂` is Finding 1 |
| All identification results | `μ {Z = T} ≠ 0`, `μ {Z = C} ≠ 0` | conditional means on the arms | implied by the setting (both arms are used) |
| All identification results | measurability of `Z`, `D(T)`, `D̂`, `ξ` and the outcomes; integrability of `Y(1)`, `Y(0)` (and `Y(P)`) | expectations must exist | regularity the expectations presuppose |
| Equation (3) | `D(T) = 1 → ξ = 1` | eligibility is a precondition to exposure | stated (p. 12) |
| Equation (3) | `Pr(D = 1 | Z = T, ξ = 1) ≠ 0` | denominator | regularity |
| Lemma 4 | `Pr[D = 1 | Z = T, D̂ = 1] ≠ 0` | denominator of (5) | regularity |
| Lemma 2 | draws pairwise independent and square integrable, with variance `σ²_{z,e}` by arm and stratum; stratum counts fixed | the variance of the estimators | the proof's model (p. 51) |
| Lemma 2 | `0 < τ < 1`, `0 < α`, `0 < N` | the counts are positive | implied by the setting |
| Lemma 2 | `α < 1` and `K > 0` for the strict inequality; `A₁ > 0` for the ratio | otherwise the two variances coincide, or the ratio is `0/0` | degenerate exclusion (remark) |
| Lemma 2 B | `α₁ = α α₂` for the exposure rates of the two ITT estimators | rescaling | implied by `D = 1 → ξ₂ = 1 → ξ₁ = 1` (proved: `prob_chain`) |
| Footnote 7 | `0 < p < 1`, `δ ≠ 0`, `σ, N > 0` | positivity of the standard errors; `p < 1/2` picks the root | implied by the text's 6/94 design |
| Appendix A | `N > 0` (a nonempty list) | divisor | implied |

## What is formalized

All in namespace `ExperimentLib.JohnsonLewisNubbemeyer`; the aliases are in `Paper.lean`.

| Label | Lean | Verdict | Severity |
|---|---|---|---|
| Section 2.1, assumptions | `outcome`, `atet` (definitions; randomization is a hypothesis of each theorem) | `asStated` | none |
| Display on p. 9 | `atet_eq_of_indep` | `asStated` | none |
| Lemma 1 | `atet_eq_placebo_contrast` | `asStated` | none |
| Equation (1) | `atet_eq_placebo_contrast` (PSA as the placebo), `placeboContrast` | `specialization` | none |
| Equation (2) | `itt` (definition) | `asStated` | none |
| Equation (3) | `atet_eq_itt_div` | `asStated` | none |
| Equation (4) | `atet_eq_ghostAd_contrast` | `asStated` | none |
| Section 3.1.3, PSA bias | `atetPSA_eq_atet_sub`, `atetPSA_lt_atet_iff`, `atet_lt_atetPSA_iff` | `asStated` | none |
| Lemma 2 | A: `variance_atetITT_gt_atetGA`, `varianceRatio_atetGA`, `varianceRatio_GA_isBigO`, `tendsto_mul_varianceRatio`; B: `variance_atetITT1_gt_atetITT2`, `varianceRatio_atetITT`, `prob_chain`; side results `varianceRatio_eq_inv_of_eq`, `varianceRatio_iid_eq` | `asStated` | nit |
| Lemma 3 | `atet_eq_latePGA_mul_add` | `asStated` | minor |
| Lemma 4 | `latePGA_eq_wald` | `asStated` | minor |
| Footnote 7 | `footnote7_iff`, `footnote7_iff_root`, `footnote7_root_bounds` | `asStated` | none |
| Appendix A | `appendixA_identity`, `appendixA_le`, `appendixA_sum_sq_nonzero` | `asStated` | none |

Lemma 2 is proved in the sampling model of `Precision.lean`: a `Fintype` of sampled consumers,
each with an arm and a `ξ₂`-stratum, pairwise independent square-integrable outcomes whose
variance depends only on the cell, and the paper's cell counts as hypotheses. The variances of
the two estimators (`variance_ittHat1`, `variance_ittHat2`) are derived from
`IndepFun.variance_sum_mul`, not assumed. Appendix A's first equality,
`Var(Σ yᵢ) = N Var(y)`, is the independent-sum variance (Mathlib's `IndepFun.variance_sum`);
the Lean proves the algebra that follows it, on a finite list.

## What is not formalized, and why

- **Section 5.3, cost claims**: arithmetic on the empirical budget, checked in the mirror test
  (Finding 4); tagged `paper_not_formalized` with severity nit.
- **Section 5, empirical estimates (Tables 1 and 2)**: estimates from the experiment's data.
- The qualitative discussion (Sections 3.1.1, 4.1, 4.2, 6 and Web Appendix C) makes no claim
  with exact mathematical content beyond the results above.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-15-ghost-ads.txt` and
`2026-12-15-ghost-ads-2.txt`.

- **Wald ratio equals the local average treatment effect** (equation (3), Lemma 4): partial.
  `ProbabilityTheory.waldRatio_eq_localAvgTreatmentEffect` in PaperLib
  `Statistics/Causal/InstrumentalVariable.lean` proves the Angrist, Imbens, and Rubin theorem for
  unconditional arm averages. Equation (3) conditions on eligibility `ξ` and Lemma 4 on `D̂`, and
  both target the effect on the exposed; using it would need independence under the conditional
  measure `μ[|ξ = 1]`, which neither Mathlib nor PaperLib states in that form. Its helper
  `setAverage_realized_eq_integral` (the arm average of an independent variable) is private. We
  prove the conditional version in `SetAverage.lean`.
- **Conditional mean on an event under independence** (`E[g(W) | Z ∈ A, W ∈ B] =
  E[g(W) | W ∈ B]`): partial. Mathlib has `IndepFun.integral_fun_mul_eq_mul_integral` and
  `iIndepFun.cond` (independence is preserved by conditioning on a product event), not the
  set-average identity. Proved as `ProbabilityTheory.setAverage_preimage_inter_of_indepFun`.
- **Law of total expectation over a two-set partition for set averages**: absent as a set-average
  statement (searched `'law of total (expectation|variance)'`, `'total expectation'`,
  `'set.?average'`); Mathlib has `integral_inter_add_sdiff` and `measure_smul_setAverage`, from
  which it is proved (`setAverage_eq_add_sdiff`).
- **Variance of a weighted sum of pairwise independent variables**: partial.
  `ProbabilityTheory.IndepFun.variance_sum` (Mathlib, `Probability/Moments/Variance.lean`) is the
  unweighted sum; with `variance_const_mul` it gives `IndepFun.variance_sum_mul`. PaperLib
  `Probability/Moments/VarianceSumBounds.lean` has `variance_avg_eq_div_of_iIndepFun` (equal
  weights, mutual independence) and `variance_sum_mul_le` (a bound, not the identity).
- **Principal strata** (Lemma 3's split by `D̂`): partial. PaperLib
  `Statistics/Causal/PrincipalStratification.lean`, `setAverage_realizedOutcome_inter_stratum_eq`,
  needs conditional unconfoundedness and a standard Borel space; our transport lemma
  (`setAverage_arm`) is the special case of an assignment independent of the whole tuple.
- **Law of total variance for mixtures** (Finding 3): TauCeti `Probability/Moments/Mixture.lean`
  has it for mixture measures; the remark only needs the two-point algebra, checked in the
  mirror, and `varianceRatio_iid_eq` takes the mixture variance as its formula.
- **Imbens–Angrist, Bloom, noncompliance, treatment on the treated, placebo, perfect blind,
  ghost ads, intent to treat**: no other matches (searched those terms, log above). Causalean's
  design-based estimators are finite-population (randomization of a fixed population), not the
  superpopulation model the paper uses.

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.JohnsonLewisNubbemeyer.Paper`: builds, no
  warnings in the paper or the two ForMathlib files.
- `scripts/axcheck.sh JohnsonLewisNubbemeyer`: 29/29 aliases use only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Mirror test: `uv run -q --with pytest --with scipy --with numpy --with mpmath pytest
  tests/test_exact_johnson_lewis_nubbemeyer.py -q` passes (exact `Fraction` arithmetic; random
  cases with an empty conditioning cell are skipped).
- `scripts/check-note-outline.py` and `scripts/check-outline-coverage.py --require` pass.
- Verified by hand and in the mirror: Findings 1, 3, and 4. Finding 2 read from the page image of
  p. 51. Nothing is only suspected.

## Upstream results used

- Mathlib: `IndepFun.integral_fun_mul_eq_mul_integral`, `IndepFun.measure_inter_preimage_eq_mul`,
  `IndepFun.variance_sum`, `variance_const_mul`, `integral_inter_add_sdiff`,
  `measure_smul_setAverage`.
