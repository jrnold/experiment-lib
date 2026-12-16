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

### 1. Lemmas 3 and 4, and Equation (3), need joint independence (minor)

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

The counterexample's `D̂ = Z xor A` is a function of `Z`, which the paper's own description rules
out ("does not depend on the experimental treatment assignment `Z`", p. 23). That is why the
review kept `asStated` rather than `corrected`: the printed pairwise statement is false, but the
paper's text fixes the intended joint reading. The statement grader preferred `corrected`; the
re-derivation reviewer preferred `asStated`, and we follow the latter.

Equation (3) has the same slip (found in review). With `Z, A, W` independent fair bits,
`D(T) = A`, `Y(1) = Y(0) = W`, and `ξ = 1` if `A = 1`, else `ξ = Z xor W`: `Z` is independent of
`ξ` and of `(A, W)`, and `D(T) = 1` implies `ξ = 1`, yet `ATET = 0` while `ITT = -1/3`,
`Pr[D = 1 | Z = T, ξ = 1] = 2/3`, and the right side of (3) is `-1/2` (verified by exact
enumeration). Again `ξ` depends on `Z`, contrary to the paper's "pre-condition to exposure and
orthogonal to treatment assignment" (p. 12); under joint independence (3) holds. Equation (3)
moves from severity none to minor.

### 2. Lemma 2, notation in the proof (nit)

On p. 51 the proof writes `Var[y | Z = z, ξ₁ = 1, ξ₂ = e] ≡ σ_{z,e}` and then uses `σ²_{z,e}`
as that variance; and it introduces "the less refined `ITT₂` estimator variance", meaning
`ITT₁`. Neither affects the argument.

### 3. Lemma 2, variance with random stratum counts (remark)

(Review qualification: the comparison below sets an unconditional `Var(ITT₁)` against a
stratum-conditional `Var(ITT₂)` and drops `E[1/n]` terms of order `1/N`, so it holds to first
order in `1/N`; "lower bounds" below should be read in that sense. The Lean takes the mixture
variance as a formula, `varITT1iid`, rather than deriving it.)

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
| Equation (3) | `Z` independent of `(Y(1), Y(0), D(T), ξ)` jointly | pairwise fails (Finding 1) | implied by "orthogonal to treatment assignment" (p. 12) |
| Equation (4) | `GA := (Z = C) ∧ D(T)`: the ghost-ad indicator is the control unit's counterfactual exposure | A1 (the ghost-ad log records exactly the would-be exposures) is built into the definition; whether the platform logs it correctly is empirical | stated as A1 (p. 13) |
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

- **Variance of a weighted sum of independent coordinates: present (found in review).**
  TauCeti `variance_weighted_coordinate_sum` gives the `Fintype` form of
  `ForMathlib/Probability/Moments/VarianceSum.lean`'s `IndepFun.variance_sum_mul`; consolidating
  onto it is a follow-up.

## Statement grades

```yaml
- alias: "sec_2_1_outcome"
  label: "Section 2.1, assumptions"
  grade: "matched"
  back_translation: |
    For maps Z, DT : Omega -> Bool (Z = true is T) the realized exposure is D = Z && DT, that is
    D(T) = DT and D(C) = 0, and the realized outcome is Y = Y(1) if D = 1 and Y(0) otherwise. This
    is the exclusion restriction (Y depends on Z only through D), one-sided noncompliance, and
    SUTVA (each unit's outcome is a function of its own coordinates). The independence of Z from
    the potential outcomes is not part of the definition; every theorem takes it as a hypothesis.
- alias: "sec_2_1_atet"
  label: "Section 2.1, assumptions"
  grade: "matched"
  back_translation: |
    ATET = E[Y(1) - Y(0) | D = 1], the set average of Y1 - Y0 over {Z = T and DT = 1} (mu-average
    over that set; Mathlib's convention gives 0 on a null set, where the paper's conditional mean
    is undefined). This is the paper's ATET with D = 1 unfolded using D(C) = 0.
- alias: "display_p9"
  label: "Display on p. 9"
  grade: "regularity"
  back_translation: |
    Let mu be a probability measure, Z, DT measurable Bool maps, Y(1), Y(0) measurable and
    integrable, Pr[Z = T] > 0, Pr[Z = C] > 0, and Z independent of the triple (Y(1), Y(0), D(T))
    (joint independence). Then ATET = E[Y(1) | Z = T, D(T) = 1] - E[Y(0) | Z = C, D(T) = 1].
    The paper's Section 2.1 prints independence of Z from [Y(1), Y(0)] "and" [D(T), D(C)]; the joint
    reading is what the display needs (it conditions Y(0) on D(T)) and is the natural reading of
    "Z independent of the potential outcomes". Side conditions are measurability, integrability
    and positive arm probabilities.
- alias: "lemma_1"
  label: "Lemma 1"
  grade: "regularity"
  back_translation: |
    Z in {T, C^P} (Bool), Y(1), Y(0), Y(P) real, D(T), D(C^P)=P-indicator Bool, Z independent of
    the 5-tuple (Y(1), Y(0), Y(P), D(T), DP) jointly, A1 for every omega (DP and DT, or neither),
    A2 for every omega (Y(P) = Y(0)). Realized exposure: focal if Z = T and DT; placebo if
    Z = C^P and DP; none otherwise; Y is Y(1), Y(P), Y(0) accordingly. Conclusion: E[Y(1) - Y(0) |
    focal] = E[Y | Z = T, focal] - E[Y | Z = C^P, placebo]. Side conditions: measurability,
    integrability of Y(1), Y(0), positive arm probabilities. Matches the printed lemma.
- alias: "eq_1"
  label: "Equation (1)"
  grade: "regularity"
  back_translation: |
    The same theorem as Lemma 1, for a general placebo P. Equation (1) is the instance P = PSA, so
    the Lean statement is at least as general as the paper's.
- alias: "eq_1_def"
  label: "Equation (1)"
  grade: "matched"
  back_translation: |
    placeboContrast = E[Y | Z = T, D = focal] - E[Y | Z = C^P, D = placebo] with Y the realized
    outcome of the placebo design: the right side of equation (1) with the PSA replaced by a
    generic placebo.
- alias: "sec_3_1_3_bias"
  label: "Section 3.1.3, PSA bias"
  grade: "regularity"
  back_translation: |
    Under joint independence of Z from (Y(1), Y(0), Y(P), D(T), DP), perfect blinding A1 (but no
    A2), integrable Y(1), Y(0), Y(P) and positive arm probabilities:
    ATET_PSA = ATET - E[Y(P) - Y(0) | D(T) = 1]. The paper states only the sign of the bias in
    words; this is the exact quantity behind it, so the Lean is more precise.
- alias: "sec_3_1_3_too_low"
  label: "Section 3.1.3, PSA bias"
  grade: "regularity"
  back_translation: |
    Same hypotheses. ATET_PSA is below ATET if and only if E[Y(P) - Y(0) | D(T) = 1] is positive. Reading: "competing
    advertisers pull customers away on net" is E[Y(P) - Y(0) | D(T) = 1] positive (Y(0) is the outcome
    with the displaced competitors' ads, Y(P) with a neutral PSA). The Lean states the iff, which
    contains the paper's one-way claim.
- alias: "sec_3_1_3_too_high"
  label: "Section 3.1.3, PSA bias"
  grade: "regularity"
  back_translation: |
    Same hypotheses. ATET is below ATET_PSA if and only if E[Y(P) - Y(0) | D(T) = 1] is negative, read as "the
    displaced ads have positive spillovers". Contains the paper's one-way claim.
- alias: "eq_2"
  label: "Equation (2)"
  grade: "matched"
  back_translation: |
    ITT = E[Y | Z = T, xi = 1] - E[Y | Z = C, xi = 1] for any Bool xi and real Y, as set averages.
- alias: "eq_3"
  label: "Equation (3)"
  grade: "regularity"
  back_translation: |
    Probability mu, Z, DT, xi measurable Bool, Y(1), Y(0) integrable, Z independent of the 4-tuple
    (Y(1), Y(0), D(T), xi) jointly, D(T) = 1 implies xi = 1 for every omega, positive arm
    probabilities, and Pr[D = 1 | Z = T, xi = 1] != 0. Then ATET = ITT / Pr[D = 1 | Z = T, xi = 1]
    with ITT of equation (2) applied to the realized outcome. Side conditions are regularity. The
    joint independence of Z with xi is a reading of p. 12 ("pre-condition to exposure and
    orthogonal to treatment assignment"); see the flag in the report: a pairwise reading makes
    (3) false in the same way as Lemmas 3 and 4.
- alias: "eq_4"
  label: "Equation (4)"
  grade: "regularity"
  back_translation: |
    With the ghost-ad log defined as GA = 1 exactly when Z = C and D(T) = 1 (A1 by construction)
    and control outcomes Y(0) (A2, the ghost-ad control group is the ITT control group), under
    Z independent of (Y(1), Y(0), D(T)) jointly and positive arm probabilities,
    ATET = E[Y | Z = T, D = 1] - E[Y | Z = C, GA = 1]. A1 and A2 are encoded in the definitions
    (ghostAd, outcome), not taken as hypotheses; that is the paper's Section 3 claim that the ghost
    log records the counterfactual exposed.
- alias: "lemma_2_A"
  label: "Lemma 2"
  grade: "regularity"
  back_translation: |
    Sampling model of the proof: finitely many units i with outcomes X_i in L2, pairwise
    independent, Var(X_i) = sigma2(arm_i, stratum_i); the cell counts are exactly alpha*tau*N,
    (1-alpha)*tau*N, alpha*(1-tau)*N, (1-alpha)*(1-tau)*N with tau strictly between 0 and 1, N positive, alpha strictly between 0 and 1,
    and (1-tau) sigma2_{T,0} + tau sigma2_{C,0} positive (K's numerator positive). Strata are
    xi_2 = D(T). Then Var(ITT2 hat) is below Var(ITT1 hat / alpha), that is Var(ATET_GA hat) is below
    Var(ATET_ITT hat) with the known rate alpha. The paper states a strict inequality; the Lean
    needs alpha below 1 and K positive (without them the ratio is 1 and the printed strict inequality is
    false). Graded regularity as a nondegeneracy the strict ">" presupposes; this is a judgement
    call (see the report).
- alias: "lemma_2_A_ratio"
  label: "Lemma 2"
  grade: "regularity"
  back_translation: |
    Same model, alpha positive and (1-tau) sigma2_{T,1} + tau sigma2_{C,1} positive (the denominator of K).
    Var(ITT1 hat / alpha) / Var(ITT2 hat) = 1 + ((1 - alpha)/alpha) K. This is the displayed ratio
    on p. 52 under the paper's fixed-count convention.
- alias: "lemma_2_A_isBigO"
  label: "Lemma 2"
  grade: "matched"
  back_translation: |
    For any real K, the function alpha |-> 1 + ((1 - alpha)/alpha) K is O(1/alpha) along alpha -> 0+.
    This is the paper's O(1/alpha) claim for the closed-form ratio with K (so tau and the
    variances) held fixed, which is how the paper's own proof (p. 52) reads it. The statement is
    about the formula; its use for the actual variance ratio goes through lemma_2_A_ratio, and the
    two are not composed in one Lean statement.
- alias: "lemma_2_A_limit"
  label: "Lemma 2"
  grade: "side result"
  back_translation: |
    For any real K, alpha * (1 + ((1 - alpha)/alpha) K) -> K as alpha -> 0+. The limit step in the
    paper's proof of the O(1/alpha) claim, not a claim of the lemma itself.
- alias: "lemma_2_B"
  label: "Lemma 2"
  grade: "regularity"
  back_translation: |
    Same sampling model with strata xi_2 inside the xi_1-eligible sample, exposure rates alpha_1
    and alpha_2 any reals with alpha_2 nonzero and alpha_1 = alpha * alpha_2, alpha strictly between 0 and 1, and
    K's numerator positive. Then Var(ITT2 hat / alpha_2) is below Var(ITT1 hat / alpha_1). The rates are
    free reals, not tied to probabilities, so the Lean is more general than the paper's.
    The strict inequality needs the same nondegeneracy as lemma_2_A.
- alias: "lemma_2_B_ratio"
  label: "Lemma 2"
  grade: "regularity"
  back_translation: |
    Same, with alpha positive and K's denominator positive:
    Var(ITT1 hat / alpha_1) / Var(ITT2 hat / alpha_2) = 1 + ((1 - alpha)/alpha) K.
- alias: "lemma_2_B_rates"
  label: "Lemma 2"
  grade: "side result"
  back_translation: |
    For events with C inside B and mu(A cap B) != 0: Pr[C | A] = Pr[B | A] * Pr[C | A cap B].
    The chain rule behind alpha_1 = alpha * alpha_2 in the proof. The Lean variance theorems take
    alpha_1 = alpha * alpha_2 as a hypothesis and do not derive it from this lemma.
- alias: "lemma_2_equal_variances"
  label: "Lemma 2"
  grade: "matched"
  back_translation: |
    If all four sigma2 values equal s > 0 and alpha > 0, then 1 + ((1 - alpha)/alpha) K = 1/alpha
    (K = 1). The paper's remark that equal variances give a ratio of 1/alpha, for the formula.
- alias: "lemma_2_iid"
  label: "Lemma 2"
  grade: "side result"
  back_translation: |
    If the stratum counts are random (independent sampling), each arm's variance gains the
    between-stratum term alpha(1-alpha) Delta_z^2 and the ratio equals 1 + ((1 - alpha)/alpha) K +
    (1 - alpha) M / A_1 with M >= 0. Not a version of Lemma 2; a check of the variance convention
    that shows the printed exact ratio is a lower bound under random counts.
- alias: "lemma_3"
  label: "Lemma 3"
  grade: "regularity"
  back_translation: |
    Probability mu, Z, DT, Dhat measurable Bool, Y(1), Y(0) integrable, positive arm
    probabilities, and Z independent of the 4-tuple (Y(1), Y(0), D(T), Dhat) jointly. Then
    ATET = LATE_PGA * Pr[Dhat = 1 | Z = T, D = 1] + LATE_0 * Pr[Dhat = 0 | Z = T, D = 1] with
    LATE_PGA = E[Y | Z = T, D = 1, Dhat = 1] - E[Y(0) | Z = C, D(T) = 1, Dhat = 1] and LATE_0 the same
    with Dhat = 0. The conclusion is the printed one; the hypothesis is stronger than the printed
    A3 ("Dhat and Z are statistically independent") combined with Section 2.1, which gives only
    Z independent of (Y(1), Y(0), D(T)) and of Dhat separately. The printed statement is false:
    the note's 16-atom example has both separate independences, every conditioning cell of positive
    probability, ATET = 0 and right side 1/3. The Lean is the repair that finding 1 describes. It
    is not a faithful version of the printed text, because the printed hypotheses do not entail the
    joint independence; calling Dhat "predetermined" supports it as the intended assumption.
- alias: "lemma_4"
  label: "Lemma 4"
  grade: "regularity"
  back_translation: |
    Same hypotheses as lemma_3 plus Pr[D = 1 | Z = T, Dhat = 1] != 0. Then LATE_PGA = (E[Y | Z = T,
    Dhat = 1] - E[Y | Z = C, Dhat = 1]) / Pr[D = 1 | Z = T, Dhat = 1], numerator the ITT contrast of
    (2) with eligibility Dhat. Again joint independence, stronger than the printed "independence
    of Dhat and Z"; under the pairwise reading the note's example gives LATE_PGA = 1/3 and right
    side 0. Repair, graded against finding 1.
- alias: "fn_7"
  label: "Footnote 7"
  grade: "regularity"
  back_translation: |
    For p strictly between 0 and 1, delta nonzero, sigma and N positive: 2 delta / (sigma / sqrt(N p (1 - p))) =
    delta / (sigma / sqrt(N * 0.3 * 0.7)) if and only if 4 p (1 - p) = 0.21. The footnote's equation,
    with the nondegeneracy its expressions presuppose, reduced to the quadratic.
- alias: "fn_7_roots"
  label: "Footnote 7"
  grade: "matched"
  back_translation: |
    4 p (1 - p) = 0.21 if and only if p = (1 - sqrt 0.79)/2 or p = (1 + sqrt 0.79)/2. Contains the
    root below one half that the footnote's 6/94 design uses, and the symmetric root.
- alias: "fn_7_value"
  label: "Footnote 7"
  grade: "matched"
  back_translation: |
    (1 - sqrt 0.79)/2 lies strictly between 0.0555 and 0.0556, so the root rounds to 5.6%. With fn_7 this is the
    footnote's p = 5.6% (the exact root is 5.56%; the paper's value is a rounding). The link to the
    original t-statistic equation is the composition with fn_7 and fn_7_roots, not one statement.
- alias: "app_A_identity"
  label: "Appendix A"
  grade: "regularity"
  back_translation: |
    For a nonempty finite list y of N reals, N * ((1/N) sum y_i^2 - ((1/N) sum y_i)^2) =
    sum y_i^2 - (sum y_i)^2 / N. The second and third lines of the displayed chain, with Var(y)
    the divisor-N population variance. The first line, Var(sum y_i) = N Var(y) for independent
    draws, is not formalized; the Lean reads Var(sum y_i) as N Var(y), as the note's finite-list
    setting does (see the report).
- alias: "app_A_le"
  label: "Appendix A"
  grade: "matched"
  back_translation: |
    For any finite list, sum y_i^2 - (sum y_i)^2 / N is at most sum y_i^2. The conservative bound
    Var(sum y_i) at most sum y_i^2 with Var(sum y_i) taken as N Var(y).
- alias: "app_A_nonzero"
  label: "Appendix A"
  grade: "matched"
  back_translation: |
    sum y_i^2 equals the sum of y_i^2 over the indices with y_i != 0: the observed sum of squared
    non-zero outcomes.
```

## Proof sketches

```yaml
- label: "Section 2.1, assumptions"
  sketch: |
    The aliases `sec_2_1_outcome` and `sec_2_1_atet` are definitions, so there is no proof. `exposed Z DT ω`
    is `Z ω && DT ω` (one-sided noncompliance: `D(C) = 0`, so `D = 1` exactly when assigned to treatment
    and `D(T) = 1`), `outcome` is `Y(1)` on the exposed and `Y(0)` otherwise (exclusion restriction and
    SUTVA), and `atet` is the set average of `Y(1) - Y(0)` over `{D = 1}`. Randomization is not part of
    the definitions: each theorem takes `IndepFun Z (tuple of potential outcomes, D(T) and any further
    pre-treatment variable)`, read jointly, which is what the paper's proofs use when they condition
    `Y(0)` on `D(T)` (the printed sentence lists the two vectors separately).
- label: "Display on p. 9"
  sketch: |
    `atet_eq_of_indep`. Write `{D = 1} = {Z = T} ∩ {D(T) = 1}` (`setOf_exposed`). The transport lemma
    `setAverage_arm`, a specialization of `setAverage_preimage_inter_of_indepFun` (conditioning on an
    event of `Z` does not change the mean of a function of a variable independent of `Z`), gives
    `E[Y(1) | Z = T, D(T) = 1] = E[Y(1) | D(T) = 1]` and
    `E[Y(0) | Z = C, D(T) = 1] = E[Y(0) | D(T) = 1]`. The difference of the two is
    `E[Y(1) - Y(0) | D(T) = 1]` by linearity of the set average (`average_sub`), which is `ATET`. The
    printed display is the same two-line argument; the Lean adds the nonzero arm probabilities and
    integrability of `Y(1)` and `Y(0)` as regularity.
- label: "Lemma 1"
  sketch: |
    `atet_eq_placebo_contrast`. A1 makes `D(C^P) = D(T)` pointwise, so the placebo-exposed control
    consumers are `{Z = C^P, D(T) = 1}` and the focal-exposed are `{Z = T, D(T) = 1}`. A2 sets
    `Y(P) = Y(0)`. The proof first proves the general identity `atetPSA_eq_atet_sub` (see Section 3.1.3),
    which needs A1 only, and then substitutes A2 so that the bias term `E[Y(P) - Y(0) | D(T) = 1]`
    vanishes. The printed proof (p. 51) starts by equating `E[Y(0) | Z = C, D(T) = 1]` with the same mean
    given `Z = C^P`, although the placebo design has no arm `C`; the Lean skips that step and compares
    `Y(P)` in `C^P` with `Y(0)` in the population of `{D(T) = 1}` through independence directly.
- label: "Equation (1)"
  sketch: |
    Equation (1) is Lemma 1 with the PSA playing the role of the placebo `P`, so `eq_1` is
    `atet_eq_placebo_contrast` and `eq_1_def` is the definition `placeboContrast`, the observable contrast
    `E[Y | Z = T, D = 1] - E[Y | Z = C^PSA, D = PSA]`. Under the stated A1 and A2 it equals `ATET`
    (Lemma 1); without A2 it equals `ATET` minus the displaced-ads term (Section 3.1.3). The specialization
    is by name only: the Lean has one placebo model and nothing PSA-specific.
- label: "Equation (2)"
  sketch: |
    `itt` is a definition: the difference of the two arm set averages of `Y` over `{ξ = 1}`. No proof.
    It is reused with `ξ = D̂` for the numerator of equation (5).
- label: "Equation (3)"
  sketch: |
    `atet_eq_itt_div`. Let `W = (Y(1), Y(0), D(T), ξ)` with `Z ⫫ W`. The auxiliary lemma `itt_eq_mul`
    splits each arm mean on `{ξ = 1}` into `{D(T) = 1}` and `{D(T) = 0}`. On `{D(T) = 0}` both arms
    have outcome `Y(0)`, so by `setAverage_arm` the two arm means agree and cancel (the unexposed
    contribute zero experimental difference). What remains is `E[Y(1) - Y(0) | ξ = 1, D(T) = 1] *
    Pr[D(T) = 1 | ξ = 1]`. Exposure requires eligibility (`D(T) = 1 -> ξ = 1`), so `{ξ = 1} ∩ {D(T) = 1} =
    {D(T) = 1}` and the first factor is `ATET`. `prob_arm` gives
    `Pr[D = 1 | Z = T, ξ = 1] = Pr[D(T) = 1 | ξ = 1]`, so dividing by it (nonzero by hypothesis) recovers
    `ATET`. This is the Bloom (1984) argument for one-sided noncompliance; the Wald route of PaperLib's
    `waldRatio_eq_localAvgTreatmentEffect` is not used because it is stated for unconditional arm averages.
- label: "Equation (4)"
  sketch: |
    `atet_eq_ghostAd_contrast`. The ghost-ad indicator is defined as `GA = (Z = C) ∧ (D(T) = 1)`, which
    is the platform guarantee of A1, and control outcomes are `Y(0)`, which is A2 (the ghost-ad control
    group is the ITT control group). Then `{Z = T, D = 1} = {Z = T, D(T) = 1}` and
    `{Z = C, GA = 1} = {Z = C, D(T) = 1}`, the outcome on each cell is `Y(1)` respectively `Y(0)`
    (`setAverage_congr_fun`), and the claim is the display on p. 9 (`atet_eq_of_indep`). So the Lean
    result is a restatement of the display under the two defining properties of the logged variable; the
    empirical claim that the platform logs `GA` correctly is not provable and is part of the definition.
- label: "Section 3.1.3, PSA bias"
  sketch: |
    `atetPSA_eq_atet_sub`. Under A1 alone, `D(C^P) = D(T)` pointwise. The treated cell is
    `{Z = T, D(T) = 1}` with outcome `Y(1)`; the placebo cell is `{Z = C^P, D(T) = 1}` with outcome
    `Y(P)`. Transport across arms (`setAverage_arm`, with the tuples `(Y(1), Y(0), D(T))` and
    `(Y(1), Y(P), D(T))`) turns the contrast into `E[Y(1) | D(T) = 1] - E[Y(P) | D(T) = 1]`, which equals
    `ATET - E[Y(P) - Y(0) | D(T) = 1]` by linearity. The two sign statements `atetPSA_lt_atet_iff` and
    `atet_lt_atetPSA_iff` are `linarith` on this identity: the contrast is below `ATET` iff
    `E[Y(P) - Y(0) | D(T) = 1] > 0` (competitors pull customers away on net, the PSA control does better than
    the true counterfactual) and above iff it is negative (positive spillovers). The paper states the signs
    in words; the Lean pins the sign convention to `Y(P) - Y(0)`.
- label: "Lemma 2"
  sketch: |
    The model is a `Fintype` of units with pairwise independent square-integrable outcomes, cell variance
    `σ²_{z,e}` depending on arm `z` and `ξ₂`-stratum `e`, and cell counts `ατN`, `(1-α)τN`, `α(1-τ)N`,
    `(1-α)(1-τ)N`. Both `ITT₁ hat` and `ITT₂ hat` are weighted sums `Σ c_i X_i` with weights depending on arm
    and stratum (`ittHat1_eq_sum`, `ittHat2_eq_sum`), so `IndepFun.variance_sum_mul` (the ForMathlib lemma
    `Var(Σ c_i X_i) = Σ c_i² Var(X_i)`) and a count regrouping (`sum_eq_sum_cnt`) give the paper's formulas
    `varITT1` and `varITT2` (`variance_ittHat1`, `variance_ittHat2`). Rescaling by a known exposure rate divides
    the variance by its square (`variance_div_const`), `prob_chain` gives `α₁ = α α₂` for nested eligibility
    criteria, and clearing denominators (`field_simp`) turns the ratio into `1 + ((1 - α)/α) K`
    (`varianceRatio_eq`). The ratio exceeds one when `α < 1` and `K > 0` (`varITT2_lt_varITT1`); it is `O(1/α)`
    because `α(1 + ((1 - α)/α)K) = α + (1 - α)K` tends to `K` (`varianceRatio_GA_isBigO`,
    `tendsto_mul_varianceRatio`); equal variances give `K = 1` and ratio `1/α`. Part A is Part B with
    `ξ₂ = D(T)` and `α₂ = 1`. The side result `varianceRatio_iid_eq` takes the mixture variance with random
    stratum counts as a formula, `ασ²_{z,1} + (1-α)σ²_{z,0} + α(1-α)Δ_z²`, and shows the ratio gains the
    nonnegative term `(1-α)M/A₁`, so the printed ratio is a lower bound in that model; it compares the
    unconditional ITT₁ variance with the stratum-conditional ITT₂ variance, so it is first-order in `1/N`.
- label: "Lemma 3"
  sketch: |
    `atet_eq_latePGA_mul_add`, with `Z ⫫ (Y(1), Y(0), D(T), D̂)` jointly. By `setAverage_arm`, the cell
    averages `E[Y | Z = T, D = 1, D̂ = b] - E[Y(0) | Z = C, D(T) = 1, D̂ = b]` equal
    `E[Y(1) - Y(0) | D(T) = 1, D̂ = b]` for `b = 0, 1` (`latePGA_eq_setAverage`), and `prob_dh_exposed` gives
    `Pr[D̂ = b | Z = T, D = 1] = Pr[D̂ = b | D(T) = 1]`. The law of total expectation over the partition of
    `{D(T) = 1}` by `D̂` (`setAverage_eq_add_sdiff`) then writes `ATET = E[Y(1) - Y(0) | D(T) = 1]` as the
    `Pr[D̂ = 1 | D(T) = 1]`-weighted sum of the two cell effects, which is `LATE_PGA * Pr[D̂ = 1 | ...] + ε`.
    The paper's proof (p. 52) splits each arm mean on `D̂` and equates the conditional probabilities across arms
    "by the independence of Z from D̂ and D(T)"; that step needs the joint independence and fails under the
    printed pairwise A3 (16-atom example, `ATET = 0` against right side `1/3`, in the mirror test). The Lean
    takes the joint reading.
- label: "Lemma 4"
  sketch: |
    `latePGA_eq_wald`, under the same joint independence. `itt_eq_mul` with `ξ = D̂` gives
    `E[Y | Z = T, D̂ = 1] - E[Y | Z = C, D̂ = 1] = E[Y(1) - Y(0) | D̂ = 1, D(T) = 1] * Pr[D(T) = 1 | D̂ = 1]`:
    among `{D̂ = 1}` the unexposed consumers have outcome `Y(0)` in both arms and the two arm means cancel,
    which is the paper's step "the experimental difference among unexposed consumers is zero in expectation".
    `prob_arm` identifies `Pr[D = 1 | Z = T, D̂ = 1]` with `Pr[D(T) = 1 | D̂ = 1]`, and
    `latePGA_eq_setAverage` identifies `LATE_PGA` with `E[Y(1) - Y(0) | D(T) = 1, D̂ = 1]`. Dividing by the
    nonzero probability gives equation (5). The paper's route (law of iterated expectations over `D`) is the
    same computation; the Lean replaces it with the one lemma `itt_eq_mul` shared with equation (3).
- label: "Footnote 7"
  sketch: |
    Pure algebra. With `SE(δ) = σ/√(N p (1-p))`, equating the two t-statistics (`footnote7_iff`) and
    cancelling `δ, σ` gives `2√(N p (1-p)) = √(N * 0.3 * 0.7)`; squaring and cancelling `N` gives
    `4p(1-p) = 0.21`, and conversely. The quadratic `p² - p + 0.0525 = 0` factors as
    `(p - (1 - √0.79)/2)(p - (1 + √0.79)/2)` (`footnote7_iff_root`), and the root below one half lies in
    `(0.0555, 0.0556)` because `0.8888 < √0.79 < 0.889` (`footnote7_root_bounds`), so the printed 5.6% is
    correctly rounded.
- label: "Appendix A"
  sketch: |
    Algebra on a finite list. `appendixA_identity` expands `N * ((1/N) Σ y² - ((1/N) Σ y)²)` to
    `Σ y² - (Σ y)²/N` (`field_simp`); `appendixA_le` drops the nonnegative term `(Σ y)²/N`; and
    `appendixA_sum_sq_nonzero` filters out the zero terms of `Σ y²`, which is why only the nonzero outcomes
    are needed. The first equality `Var(Σ y_i) = N Var(y)` is the variance of a sum of independent draws
    (Mathlib's `IndepFun.variance_sum`); it is not proved here, and the "variance" in the bound is the
    plug-in population variance of the list, as the second displayed line uses it.
```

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
