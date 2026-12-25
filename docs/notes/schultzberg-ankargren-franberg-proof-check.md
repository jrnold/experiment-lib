# Proof check: Schultzberg, Ankargren & Frånberg, "Risk-aware product decisions in A/B tests with multiple metrics" (arXiv:2402.11609)

Lean: `ExperimentLib/Papers/SchultzbergAnkargrenFranberg/` (namespace
`ExperimentLib.SchultzbergAnkargrenFranberg`; the index is
`ExperimentLib.SchultzbergAnkargrenFranberg.Paper`). It has no `sorry`. `#print axioms` on
the `Paper.lean` aliases shows only `propext`, `Classical.choice` and `Quot.sound`. The glob
`ExperimentLib.Papers.SchultzbergAnkargrenFranberg.+` is in `lakefile.toml`. Python mirror:
`tests/test_exact_schultzberg_ankargren_franberg.py` (exact `Fraction` checks of the event
inequalities on random finite spaces, the seven counterexamples, the paragraph on over-powered
guardrails, the repaired design's condition, and Tables 7 and 8; floating-point checks of Table 6,
Figure 2, Lemma A.2's printed region, simulation entries, the familywise error of Appendix D, and
normal realizations of two counterexamples). Linear: JRN-676.

Source: arXiv v1 (2024-02-18), LaTeX source, CC BY 4.0, so the paper is eligible for
formal-papers. The source and a compiled PDF are in
`~/data/experiment-lib/papers/2402.11609/`. Lemmas, propositions, definitions and
remarks are numbered within sections (Lemmas 3.1, 3.2, A.1, A.2; Propositions 3.1, 4.1, A.1;
Definitions 3.1, 3.2; Remark A.1); Decision Rules 1–2, Figures 1–2 and Tables 1–12 have their own
counters (Tables 10–12 are in Appendix D). The appendix proposition has no label in the source; the compiled PDF numbers it A.1.

Read from: LaTeX source. This line and the outline below come from a backfill that read the v1
LaTeX (`src/schultzberg_ankargren_fra__nberg_20240204.tex`) on 2026-12-24; the original check
also records reading the LaTeX source (the Source paragraph above).

## Summary

The paper's main message holds, and Lean proves it with no assumption on the joint law of the
tests. For Decision Rule 1 (ship if some success metric is superior and every guardrail is
non-inferior), testing success metrics at `α/S` and guardrails at `α` bounds the type I error by
`α`, and designing one success test and every guardrail test for power `1 − β/(G + 1)` bounds the
type II error by `β` (Proposition 3.1). Guardrails need a `β` correction, not an `α` correction.
Lean proves a slightly stronger form: the type I bound holds when either the success null or any
single guardrail null holds, and the power bound needs only one powered success metric.

What is wrong, most severe first. Each item says what it rests on.

1. **Proposition 4.1's power claim is false as printed (moderate; Lean).** Its type I part is right:
   extra deterioration and quality tests can only lower the probability of shipping. The power proof
   bounds each such test's rejection probability, conditional on the success and guardrail
   rejections, by the test's marginal level `α₋/(S + G + D + Q)`, and a level does not bound a
   conditional probability. With four quality tests that reject inside the success region, the
   printed design ships with probability `59/100` where it promises `3/5`. The statement also prints
   `α` in `β*` where the proof derives `α₋`, and that breaks the claim even with an independent
   quality test when `α < α₋`. The proof's `β* = (β − α₋)/((1 − α₋)(G + 1))` is right when the
   deterioration and quality block is independent of the success and guardrail block, and
   `β* = (β − α₋)/(G + 1)` is right under any dependence. At the paper's values (`α₋ = 0.05`,
   `β = 0.2`) the union bound limits the shortfall to `α₋(β − α₋)/(1 − α₋) ≈ 0.008`, so the practical
   damage is small.
2. **Proposition A.1, the appendix refinement, is false in both parts (moderate; Lean).** Its
   inflated `α* = α/((1 − α₋/N)S)` exceeds the type I bound when a further deterioration metric has
   improved. Its `φ = (D + S + Q − 1)α₋/N` counts `S − 1` of the success metrics' deterioration
   tests, which is negative when `S = D = Q = 0` and too few when `S = 2`: with two success metrics
   and no other test the power is `71/90` where `4/5` is promised. Lean has five counterexamples and
   a repaired version for `S > 0` and for `S = 0`.
3. **Lemma A.2's conclusion is right and its derivation is wrong (moderate; Lean for the
   conclusion, hand derivation and a numerical check for the error).** The critical value is derived
   from a rejection probability of `1 − α₊` under the null, and the resulting region
   `T > c_{1−α₊}` does not move with the non-inferiority margin.
4. **Smaller slips.** Lemmas 3.1 and 3.2 state their hypotheses on whole union sets, where they are
   not satisfied (minor). The paragraph after Proposition A.1 gives a `φ` for over-powered guardrails
   that leaves out the quality tests (minor; wrong only when `Q > 0`). Appendix D's correction, which
   the paper presents as approximate, exceeds the nominal level by about `0.008` in the paper's own
   strongly correlated setting (minor). The simulation section swaps the definitions of Block 1 and
   Block 2 (nit). The rest are typos.

## Paper outline

Statements are copied by line range from the v1 LaTeX (comment lines dropped, macros unexpanded:
`\btheta`, `\bxi`, `\bpsi`, `\bkappa` are bold theta, xi, psi, kappa). "Standing assumptions" is
not a numbered item of the paper. Some table lines are broken at a space so that the
outline checker does not read `< ... >` as a template placeholder. This block was written after the
Lean, by a backfill.

```yaml
estimand: "Error rates of the shipping decision: Pr(ship) at most alpha under the success or guardrail nulls, and Pr(ship) at least 1 - beta under the alternative, for metric effects delta."
settings:
  testing:
    random: "the experiment data, through the rejection events of the individual tests"
    fixed: "the metric effects delta (theta) and the design"
    law: "unspecified joint law of the tests; each test valid with its stated level and power"
    results: ["Standing assumptions", "Table 2", "Definition 3.1", "Definition 3.2", "Lemma 3.1", "Lemma 3.2", "Decision Rule 1", "Proposition 3.1", "Decision Rule 2", "Proposition 4.1", "Proposition A.1"]
  independent_or_perfectly_correlated:
    random: "the test statistics"
    fixed: "the metric effects and the design"
    law: "independent or perfectly linearly dependent test statistics"
    results: ["Section 3.4, power decay", "Table 7", "Table 8"]
  one_metric:
    random: "one metric's test statistic T"
    fixed: "delta and the margin nu"
    law: "distribution function F of T; the non-inferiority statistic is a shift of T"
    results: ["Lemma A.1", "Lemma A.2"]
  normal:
    random: "normally distributed test statistics"
    fixed: "the alternative effects"
    law: "normal with unit variance"
    results: ["Remark A.1"]
  simulation:
    random: "multivariate normal data with known variance, group sequential deterioration tests"
    fixed: "effects and covariance structure per scenario"
    law: "Monte Carlo replications"
    results: ["Tables 3-5", "Table 9", "Appendix D"]
results:
  - label: "Standing assumptions"
    kind: "assumption"
    source: "own"
    statement: |2
      Throughout this paper, and without loss of generality, we only consider experiments with two groups to simplify notation.
      In addition, we only consider one-sided tests, although more than one one-sided test might be applied to each metric. We limit ourselves to one-sided tests as there must be an intended direction for a change in the metric to map to a measurable improvement in the product. For simplicity, we assume that all metrics improve when they increase. Moreover, we assume that each statistical hypothesis test is valid and achieves its type I and type II error rates exactly if the experiment is designed accordingly.
       Throughout the paper, we assume that the aim of the statistical analysis of an experiment is to make a binary decision regarding the success of the treatment. This decision can be e.g. whether or not to go ahead with the next step of validation for a medical treatment, or whether or not to ship a product change. Our goal is to bound the type I and type II error for this decision in repeated experimentation. We will focus on the product decision example, but the results are applicable in a wider, more general setting.
    inherits: []
    depends_on: []
    readings: []
  - label: "Table 2"
    kind: "definition"
    source: "own"
    statement: |2
      The different categories of metrics serve different purposes, which by extension means that their associated statistical hypotheses are different. Table \ref{tab:hypothesis_general} displays the hypotheses for these categories of metrics used in the decision rules considered in this paper.
      \begin{table*}[hbt]
          \centering
          \begin{tabular}{r|llll}
          \toprule
          & && Effect used for& \\
             Metric  & Null  & Alternative &  power analysis & Status quo\\
               \midrule
              Success & $\delta \leq 0$  & $\delta > 0$ & $\delta = MDE$&  $\delta = 0$\\
              Guardrail & $\delta \leq -NIM$ & $\delta > -NIM$ &$\delta = 0$&$\delta = 0$\\
              Deterioration & $\delta \geq 0$ & $\delta < 0$ & N/A  & $\delta = 0$\\
              \bottomrule
          \end{tabular}
          \caption{Hypotheses for the the three main types of metrics considered in the decision rules, where $\delta$ is the estimand, like the average treatment effect, of interest. The hypotheses of the quality tests are left out because they typically are not using the same kind of estimands as the others with varying hypotheses as a consequence. The minimum detectable effect (MDE) is the effect size used for success metrics when designing the experiment. The non-inferiority margin (NIM) is the tolerance level of regression used in the non-inferiority tests used for guardrail metrics. Status quo is not a hypothesis in the traditional sense, but a scenario of interest later in the paper. }
          \label{tab:hypothesis_general}
      \end{table*}
      While the hypotheses are similar–––and to some degree even opposites of one another–––they give rise to distinct interpretations. For example, the alternative of the non-inferiority test for which we design the experiment to be powered is the null hypothesis for the superiority test, which means that under the null hypothesis a guardrail metric has deteriorated by $NIM$ (non-inferiority margin). We also consider a third hypothesis-like scenario, the "status quo" in which no metric has moved, to facilitate our discussion. The status quo scenario is thus under the alternative for the non-inferiority and under the null hypothesis for the superiority tests and deterioration tests.
    inherits: ["Standing assumptions"]
    depends_on: []
    readings: []
  - label: "Definition 3.1"
    kind: "definition"
    source: "own"
    statement: |2
      \begin{definition}[At-least-one testing for superiority]
      A composite hypothesis for superiority that is rejected if at least one of the $S$ subhypotheses is rejected is described by
      \begin{align*}
          H_0^{(\mathcal{S})}: \bigcap_{i=1}^S H_{0, i}^{(\mathcal{S})} \text{ versus } H_{\mathcal{A}}^{(\mathcal{S})}: \bigcup_{i=1}^S H_{\mathcal{A}, i}^{(\mathcal{S})}
      \end{align*}
      where
      \begin{align*}
          H_{0, i}^{(\mathcal{S})}: \delta_i \leq 0 \text{ versus } H_{\mathcal{A}, i}^{(\mathcal{S})}: \delta_i > 0
      \end{align*}\label{def:sup}
      \end{definition}
    inherits: ["Standing assumptions"]
    depends_on: []
    readings: []
  - label: "Definition 3.2"
    kind: "definition"
    source: "own"
    statement: |2
      \begin{definition}[All-or-none testing for non-inferiority]
      A composite hypothesis for non-inferiority that is rejected if all the $G$ subhypotheses is rejected is described by
      \begin{align*}
          H_{0}^{(\mathcal{G})}: \bigcup_{j=1}^G H_{0,j}^{(\mathcal{G})} \text{ versus } H_{\mathcal{A}}^{(\mathcal{G})}: \bigcap_{j=1}^G H_{\mathcal{A}, j}^{(\mathcal{G})}.
      \end{align*}
      where
      \begin{align*}
          H_{0, j}^{(\mathcal{G})}: \delta_j \leq -\epsilon_j \text{ versus } H_{\mathcal{A}, j}^{(\mathcal{G})}: \delta_j > -\epsilon_j.
      \end{align*}
      \label{def:noninf}
      \end{definition}
    inherits: ["Standing assumptions"]
    depends_on: []
    readings: []
  - label: "Lemma 3.1"
    kind: "result"
    source: "own"
    statement: |2
      The error bounding of the decision rules that we propose in this paper heavily relies on the bounding of error rates for UI and IU testing. Therefore, we establish this more formally below. Let $\theta$ be the parameter of interest, and let $\theta_0$ be the parameter value under $H_0$ and let $\theta_\mathcal{A}$ be the parameter value under $H_\mathcal{A}$ for which the power is $1-\beta$.
      For tests that rely on the UI principle, only the individual type I error rate needs to be corrected to bound the overall type I and type II error rates. We formalize this in Lemma \ref{lemma:sig_pow_union_intersec}.
      \begin{lemma}[Significance and power level adjustments for union-intersection testing.]\label{lemma:sig_pow_union_intersec}
      Consider a UI testing problem of $M$ hypotheses on the form
      \begin{align*}
          H_0: \bigcap_{i=1}^M H_{0, i} \text{ versus } H_{\mathcal{A}}: \bigcup_{i=1}^M H_{\mathcal{A}, i}
      \end{align*}
      with target nominal type I and type II error rates $\alpha$ and $\beta$. Let $\btheta \in \mathbb{R}^M$ be the $M$-dimensional parameter being tested, and let $\Theta_0$ and $\Theta_{\mathcal{A}}$ be the parameter spaces corresponding to the null and alternative hypotheses, respectively, such that the rejection regions of the tests satisfy
      \begin{align*}
          \mathrm{Pr}(H_{0,i} \text{ is rejected} \mid \btheta \in \Theta_0)&=\frac{\alpha}{M}\\
          \mathrm{Pr}(H_{0,i} \text{ is rejected} \mid \btheta \in \Theta_{\mathcal{A}})&=1-\beta.
      \end{align*}
      Then, the overall test of $H_0$ satisfies
      \begin{align*}
          \mathrm{Pr}(H_0 \text{ is rejected} \mid  \btheta \in \Theta_0) &\leq \alpha \\
          \mathrm{Pr}(H_0 \text{ is rejected} \mid \btheta \in \Theta_{\mathcal{A}})&\geq 1-\beta.
      \end{align*}
      \label{lemma:UI}
      \end{lemma}
    inherits: ["Standing assumptions"]
    depends_on: ["Definition 3.1"]
    readings:
      - choice: "which parameter set Theta_A is, since the power equality is asked of every i"
        reading: "a set on which every test has power 1 - beta, not all of the union alternative"
        evidence: "line 262 takes theta_A to be the value under H_A for which the power is 1 - beta, and the proof of Proposition 3.1 (line 399) restricts to a part Theta_{beta,A} of Theta_A where all tests reach that power; the proof of this lemma uses only min_i Pr(not R_i) <= beta"
      - choice: "whether levels and powers are exact"
        reading: "upper bounds on levels and lower bounds on powers suffice"
        evidence: "the proof uses Pr(R_i) <= alpha/M (line 293); line 143 assumes exact rates at the design points"
  - label: "Lemma 3.2"
    kind: "result"
    source: "own"
    statement: |2
      \begin{lemma}[Significance and power level adjustments for intersection-union testing.]\label{lemma:sig_pow_intersec_union}
      Consider an intersection union testing problem of $M$ hypotheses on the form
      \begin{align*}
          H_0: \bigcup_{i=1}^M H_{0, i} \text{ versus } H_{\mathcal{A}}: \bigcap_{i=1}^M H_{\mathcal{A}, i}
      \end{align*}
      with target nominal type I and type II error rates $\alpha$ and $\beta$. Let $\btheta\in \mathbb{R}^M$ be the $M$-dimensional parameter being tested, and let $\Theta_0$ and $\Theta_{\mathcal{A}}$ be the parameters spaces under the null and alternative hypotheses, respectively, such that the rejection regions of the tests satisfy
      \begin{align*}
          \mathrm{Pr}(H_{0,i} \text{ is rejected} \mid \btheta \in \Theta_0)&=\alpha\\
          \mathrm{Pr}(H_{0,i} \text{ is rejected} \mid \btheta \in \Theta_{\mathcal{A},i})&=1-\frac{\beta}{M}.
      \end{align*}
      Then, the overall test of $H_0$ satisfies
      \begin{align*}
          \mathrm{Pr}(H_0 \text{ is rejected} \mid \btheta \in \Theta_0) &\leq \alpha \\
          \mathrm{Pr}(H_0 \text{ is rejected} \mid \btheta \in \Theta_{\mathcal{A}})&\geq 1-\beta.
      \end{align*}
      \label{lemma:IU}
      \end{lemma}
    inherits: ["Standing assumptions"]
    depends_on: ["Definition 3.2"]
    readings:
      - choice: "which parameter set Theta_0 is, since the level equality is asked of every i"
        reading: "a set on which every test has level at most alpha, not all of the union null"
        evidence: "the proof of Proposition 3.1 (line 399) defines Theta_0 that way; the proof of this lemma uses only min_i Pr(R_i | Theta_0) (line 355)"
  - label: "Decision Rule 1"
    kind: "definition"
    source: "own"
    statement: |2
      \begin{decisionrule}\label{dr1}
      Ship the change if and only if:
      \begin{enumerate}
          \item at least one success metric is significantly superior
          \item all guardrail metrics are significantly non-inferior.
      \end{enumerate}
      That is, ship if and only if the global superiority/non-inferiority null hypothesis is rejected in favor of the alternative hypothesis.
      \end{decisionrule}
      We can now establish how to adjust Decision Rule \ref{dr1} to ensure that family-wise type I or type II error rates are not inflated. The decision rule consists of two levels of testing and can be mathematically stated as:
      \begin{align*}
          H_0^{(\mathcal{S})}\bigcup H_0^{(\mathcal{G})} \text{ versus } H_{\mathcal{A}}^{(\mathcal{S})}\bigcap H_{\mathcal{A}}^{(\mathcal{G})}.
      \end{align*}
      The testing problem is thus an intersection-union test consisting of $G+1$ hypotheses---$G$ hypotheses for the guardrail metrics, and one additional composite hypothesis concerning the at-least-one test for superiority. By applying Lemma \ref{lemma:UI} and \ref{lemma:IU}, we can establish the necessary adjustments for the decision rule, formalized in Proposition \ref{prop:alpha_beta_under_correction}.
    inherits: ["Standing assumptions", "Table 2"]
    depends_on: ["Definition 3.1", "Definition 3.2"]
    readings: []
  - label: "Proposition 3.1"
    kind: "result"
    source: "own"
    statement: |2
      \begin{proposition}\label{prop:alpha_beta_under_correction}
          Let $\alpha$ and $\beta$ be the nominal type I and type II rates that the decision rule should satisfy, and let there be $G$ guardrail metrics, and $S$ success metrics, where $S>0$. If
          \begin{enumerate}
              \item each guardrail metric is tested using the significance level $\alpha$ and designed for the power level $1-\dfrac{\beta}{G+1}$
              \item each success metric is tested using the significance level $\frac{\alpha}{S}$ and designed for the power level $1-\dfrac{\beta}{G+1}$,
          \end{enumerate}
          then the error rates for Decision Rule \ref{dr1} are at most $\alpha$ and $\beta$.
      \end{proposition}
      Proposition \ref{prop:alpha_beta_under_correction} assumes the existence of at least one success metric. If there is none, Lemma \ref{lemma:sig_pow_intersec_union} can be used directly to see that the same result holds, but with individual power levels $1-\beta/G$.
    inherits: ["Standing assumptions", "Table 2"]
    depends_on: ["Decision Rule 1", "Lemma 3.1", "Lemma 3.2"]
    readings:
      - choice: "the parameter sets behind 'error rates at most alpha and beta'"
        reading: "type I with both composite nulls holding, type II on the parts Theta_{beta,A} where the individual tests reach their design power"
        evidence: "the proof states exactly these two probabilities (lines 399, 400, and 417)"
  - label: "Section 3.4, power decay"
    kind: "result"
    source: "own"
    statement: |2
      Power corrections (or, equivalently, "beta corrections") have, to the best of our knowledge, not been discussed in the online experimentation literature. However, the importance of adjusting power in the presence of IU testing is known in the statistical literature (\citealp{Kong2004};~\citealp{Offen2007};~\citealp[ch. 4]{dmitrienko2009}). These corrections are crucial to ensure appropriate levels of power when using non-inferiority tests, since the goal is to find evidence for non-inferiority in all tests simultaneously. The intuition for power corrections for multiple guardrails tested with non-inferiority tests is analogous to standard multiple-testing corrections of type I error rates. If, e.g., all guardrail metrics are independent and each guardrail metric has a NIM for which the power is 80\%, then the probability that at least one of them is not significantly non-inferior under the alternative quickly goes towards one as the number of guardrail metrics increase. Under independence, the number of significant guardrail metrics out of a total of $G$ guardrail metrics is distributed as $\mathrm{Bin}(G,0.8)$. The power for the decision rule, assuming only independent guardrail metrics, is simply $0.8^G$, which decays quickly in $G$.
      Figure \ref{fig:power_corr_illustration} displays how the power of the decision rule drops. Already at 10 guardrail metrics, the simultaneous power is less than 11\% without adjustment.
      \caption{Power for simultaneous rejection of all non-inferiority null hypotheses when the number of guardrail metrics increase and the power level is not adjusted appropriately. All metrics are independent, and individually powered to 80 percent.}\label{fig:power_corr_illustration}
    inherits: ["Standing assumptions"]
    depends_on: ["Definition 3.2"]
    readings:
      - choice: "where the paper states this"
        reading: "the text and Figure 1 on power corrections for non-inferiority testing, Section 3.4 of the v1 PDF"
        evidence: "compiled.pdf numbers the subsection starting at line 372 as 3.3 and the one starting at line 432 as 3.4"
  - label: "Decision Rule 2"
    kind: "definition"
    source: "own"
    statement: |2
      \begin{decisionrule}\label{dr2}
      Ship the change if and only if:
      \begin{enumerate}
          \item at least one success metric is significantly superior
          \item all guardrail metrics are significantly non-inferior
          \item none of the success, guardrail or deterioration metrics are significantly inferior
          \item none of the quality tests are significantly rejecting quality
      \end{enumerate}
      That is, ship if and only if the global superiority/non-inferiority null hypothesis is rejected in favor of the alternative hypothesis, the inferiority null hypothesis is not rejected for any metric, and no quality test is significant.
      \end{decisionrule}
    inherits: ["Standing assumptions", "Table 2"]
    depends_on: ["Decision Rule 1"]
    readings:
      - choice: "the first clause when S = 0"
        reading: "dropped, so the rule ships when every guardrail is non-inferior and no deterioration or quality test rejects"
        evidence: "Propositions 4.1 and A.1 give a beta* for S = 0; with the clause kept the rule would never ship and could have no power"
  - label: "Proposition 4.1"
    kind: "result"
    source: "own"
    statement: |2
      \begin{proposition}\label{prop:alpha_beta_under_correction_with_deterioration_and_quality}
          Let $\alpha$ and $\beta$ be the nominal type I and type II rates that the decision rule should satisfy, and let there be $G$ guardrail metrics, $S$ success metrics, $D$ deterioration metrics in addition to the success and guardrail metrics, and $Q$ be quality metrics/tests. Let $\alpha_-$ be the total nominal type I rate for the deterioration and quality tests where $\alpha_-<\beta$. If
          \begin{enumerate}
              \item each deterioration and quality test is performed with significance level $\alpha_-^*= \frac{\alpha_-}{S+G+D+Q}$
              \item each success metric is tested using a superiority test using the significance level $\alpha^*=\frac{\alpha}{S}$
              \item each guardrail metric is tested using a non inferiority test and the significance level $\alpha$
              \item all superiority and non-inferiority tests are designed for the power level
               \begin{align*}
                  \beta^*=\begin{cases}
                  \frac{\beta - \alpha}{(1 -\alpha)(G+1)} &   S>0\\
                  \frac{\beta - \alpha}{(1 -\alpha)G}&   S=0 \end{cases}
              \end{align*}
          \end{enumerate}
         then the error rates for Decision Rule \ref{dr2} are at most $\alpha$ and $\beta$.
      \end{proposition}
    inherits: ["Standing assumptions", "Table 2"]
    depends_on: ["Decision Rule 2", "Proposition 3.1"]
    readings:
      - choice: "'designed for the power level beta*'"
        reading: "type II error beta*, that is, power 1 - beta*"
        evidence: "the proof designs each test for power 1 - beta* (line 556); Proposition 3.1 uses '1 - beta/(G+1)' as the power level"
      - choice: "alpha or alpha_- in the display for beta*"
        reading: "the statement prints alpha; the proof derives alpha_-"
        evidence: "lines 554 and 556"
      - choice: "dependence between the deterioration and quality tests and the success and guardrail tests"
        reading: "none assumed"
        evidence: "no hypothesis in the statement restricts it; line 537 calls the bound on the conditional probabilities a worst case, and line 905 says 'without any assumptions on the data generating process'; independence appears only in the simulation design (line 584)"
  - label: "Lemma A.1"
    kind: "result"
    source: "own"
    statement: |2
      \begin{lemma}\label{lemma:fpr_and_power_success_with_deterioration}
          Suppose $\alpha$ and $\alpha_{-}$ are the nominal significance levels used for the superiority and inferiority tests, respectively, for a single success metric. Let both tests be based on the test statistic $T:\mathbb{R}^n\mapsto\mathbb{R}$. Let $R$ represent the event that the inferiority test is accepted and the superiority test is rejected. If $1-\alpha > \alpha_{-}$, then $Pr(R \mid \btheta \in \Theta_0) = \alpha$ and $Pr(R \mid \btheta \in \Theta_\mathcal{A}) = 1-\beta$, i.e., the type I and type II error rates for the shipping decision is unaffected by the inferiority test.
      \end{lemma}
    inherits: ["Standing assumptions", "Table 2"]
    depends_on: []
    readings:
      - choice: "strict or weak inequality between 1 - alpha and alpha_-"
        reading: "strict, as printed; the Lean allows equality, which is stronger"
        evidence: "lines 729 and 752 print the strict inequality; line 855 (Proposition A.1) uses the weak one"
      - choice: "the power written as Pr(R | Theta_A) = 1 - beta"
        reading: "beta is the type II error"
        evidence: "line 729; the last display of the proof writes beta (line 747)"
  - label: "Lemma A.2"
    kind: "result"
    source: "own"
    statement: |2
      \begin{lemma}\label{lemma:fpr_and_power_non_inf_deterioration}
          Suppose $\alpha_{+}$ and $\alpha_{-}$ are the nominal significance levels used for the non-inferiority and inferiority test, respectively, for a single guardrail metric. Let the non-inferiority test be based on the test statistic $T_\delta:\mathbb{R} \mapsto\mathbb{R}$, and the inferiority test be based on the test statistic $T:\mathbb{R} \mapsto \mathbb{R}$, with the property $T_\delta = T + m(\delta)$ where $m: \mathbb{R} \mapsto \mathbb{R}$, $m(0) = 0$, $m(-\delta) = -m(\delta)$ and represents the shift in $T(x)$ under the alternative. Let the non-inferiority test have type II error $Pr(R \mid \theta \in \{0\}) = 1-\beta$ when the non-inferiority margin is $\nu$. Let $R$ represent the event that the inferiority test is accepted and the non-inferiority test is rejected i.e. the shipping decision. If $\alpha_{-} < \beta$, then $Pr(R \mid \theta \in \Theta_0^{\mathcal{G}}) = \alpha_{+}$ and $Pr(R \mid \theta \in \Theta_{\mathcal{A}}^{\mathcal{G}}) = 1-\beta$, i.e., the type I and type II error rates for the shipping decision is unaffected by the inferiority test.
      \end{lemma}
    inherits: ["Standing assumptions", "Table 2"]
    depends_on: []
    readings:
      - choice: "the law under which alpha_- < beta compares two rejection probabilities"
        reading: "the law at delta = 0"
        evidence: "the statement gives the non-inferiority power at theta = 0 and the proof conditions on theta = 0 (lines 787 to 791)"
  - label: "Proposition A.1"
    kind: "result"
    source: "own"
    statement: |2
      \begin{proposition}
          Let $\alpha$ and $\beta$ be the nominal type I and type II rates that the decision rule should satisfy, and let there be $G$ guardrail metrics, $S$ success metrics, $D$ deterioration tests in addition to those for the success and guardrail metrics, and $Q$ quality metrics/tests. Let $\phi=\frac{D+S+Q-1}{S+G+D+Q}\alpha_{-}$. Moreover, for the guardrail metrics, let the non-inferiority and deterioration tests be based on the test statistics $T_\delta:\mathbb{R}^n\mapsto\mathbb{R}$, and $T:\mathbb{R}^n\mapsto\mathbb{R}$, where $T_\delta = T + m(\delta)$. If
          \begin{enumerate}
              \item $\alpha_-$ is chosen such that $\alpha_- \leq 1-\alpha$, and $\alpha_- \leq \beta$
              \item each deterioration test is performed with significance level
              $\alpha_-^*= \frac{\alpha_-}{S+G+D+Q}$
              \item each success metric is tested using a superiority test using the significance level
              \begin{align*}
                  \alpha^*=\begin{cases}
                  \frac{\alpha}{(1- \frac{1}{S+G+D+Q}\alpha_-)S} & \text{ if } S+D\geq 2\\
                  \frac{\alpha}{S}& \text{ otherwise } \end{cases}
              \end{align*}
              \item each guardrail metric is tested using a non-inferiority test and the significance level $\alpha$
              \item all superiority and non-inferiority tests are designed for the power level
              \begin{align*}
                  \beta^*=\begin{cases}
                  \frac{\beta - \phi}{(1 -\phi)(G+1)} & \text{ if } S>0\\
                  \frac{\beta - \phi}{(1 -\phi)G}& \text{ if } S=0 \end{cases}
              \end{align*}
          \end{enumerate}
         then the error rates for Decision Rule \ref{dr2} are at most $\alpha$ and $\beta$.
      \end{proposition}
    inherits: ["Standing assumptions", "Table 2"]
    depends_on: ["Decision Rule 2", "Proposition 4.1", "Lemma A.1", "Lemma A.2"]
    readings:
      - choice: "the status of the D further deterioration metrics"
        reading: "no assumption under the global null; at their null boundary under the alternative"
        evidence: "line 916 says they are assumed under their null for the global alternative; the global null of line 488 constrains only success and guardrail metrics"
      - choice: "'designed for the power level beta*'"
        reading: "type II error beta*"
        evidence: "as in Proposition 4.1"
  - label: "Remark A.1"
    kind: "result"
    source: "own"
    statement: |2
      \begin{remark}\label{remark:power_dr2}
       If in the updated proposition, the test statistics of the deterioration tests and superiority tests for the success metrics are normally distributed, and the correction of $\beta$ is replaced with
       \begin{align*}
                  \beta^*=\begin{cases}
                  \frac{\beta - \phi^*}{(1 -\phi^*)(G+1)} &   S>0\\
                  \frac{\beta - \phi^*}{(1 -\phi^*)G}&   S=0 \end{cases},
              \end{align*}
      where $\phi^* = \frac{D+Q}{S+G+D+Q}\alpha_{-}$, the type II error rate is $\lessapprox \beta$.
      \end{remark}
    inherits: ["Standing assumptions"]
    depends_on: ["Proposition A.1"]
    readings:
      - choice: "the meaning of 'lessapprox beta'"
        reading: "an approximation with no stated error bound"
        evidence: "the proof argues from numerical values in Table 6"
  - label: "Table 7"
    kind: "result"
    source: "own"
    statement: |2
      Although Proposition \ref{prop:alpha_beta_under_correction} guarantees that the risks are bounded, Tables \ref{tab:casesFPR} and \ref{tab:casesPower} provide further insights into how tight these bounds are under a few specific scenarios. Table \ref{tab:casesFPR} displays the global type I error rate with and without the corrections of Decision Rule \ref{dr1} under independence or perfect linear dependence. We assume that without correction $\alpha$ is used for all tests.
      \begin{table}[!hbt]
          \centering
          \begin{tabular}{cc|lll}
          \toprule
              \multicolumn{2}{c}{Metrics used} & & \multicolumn{2}{c}{Global type 1 error rate}\\
              \cline{1-2} \cline{4-5}
              Guardrail & \multicolumn{1}{c}{Success} & Covariance & Without correction & With correction \\
              \midrule
              \checkmark & x & Perfectly correlated & $\alpha$ & $\alpha$ \\
              \checkmark & x &Independent & $\alpha^G$ &$\alpha^G$ \\
              x & \checkmark& Perfectly correlated & $\alpha$ & $\frac{\alpha}{S}$ \\
              x & \checkmark &Independent & $1-(1-\alpha)^S$ & $1-(1-\frac{\alpha}{S})^S \lesssim \alpha$ \\
              \checkmark& \checkmark&All independent & $\alpha^{G}\times \left(1-(1-\alpha)^S\right)$ & $\alpha^{G}\times \left(1-(1-\frac{\alpha}{S})^S\right) \lesssim \alpha^{G+1}$ \\
              \checkmark& \checkmark&All perfectly correlated & $\alpha$ & $\frac{\alpha}{S}$\\
               \bottomrule
          \end{tabular}
          \caption{Type I error rate for Decision Rule \ref{dr1} under different settings of success and guardrail metrics with different covariance structures for the test statistics, and, the type I error rate in terms of the intended overall type I error rate under the applied correction. All cases are under the hypotheses null for all tests. The notation $a\lesssim b$ means $a<b+\epsilon$ where
      $\epsilon>0$.}\label{tab:casesFPR}
      \end{table}
    inherits: ["Standing assumptions"]
    depends_on: ["Decision Rule 1"]
    readings:
      - choice: "the caption's definition of a lesssim b, namely a less than b + epsilon for some positive epsilon"
        reading: "a <= b"
        evidence: "read literally with an existential epsilon it holds for every pair"
  - label: "Table 8"
    kind: "result"
    source: "own"
    statement: |2
      Table \ref{tab:casesPower} presents the global power rates with and without the corrections of Decision Rule \ref{dr1} under independence or perfect linear dependence. We assume that without correction all tests are design to achieve $\beta$.
      \begin{table}[!hbt]
          \centering
          \begin{tabular}{cc|lll}
          \toprule
              \multicolumn{2}{c}{Metrics used} & & \multicolumn{2}{c}{Global true positive rate}\\
              \cline{1-2} \cline{4-5}
              Guardrail & \multicolumn{1}{c}{Success} & Covariance & Without correction & With correction \\
              \midrule
              \checkmark & x & Perfect corr. & $1-\beta$ & $1-\frac{\beta}{G}$ \\
              \checkmark & x & Independent & $(1-\beta)^G<1-\beta $ &$(1-\frac{\beta}{G})^G \gtrsim 1-\beta$ \\
              x & \checkmark& Perfect corr. & $1-\beta$ & $1-\beta$ \\
              x & \checkmark &Independent & $1-\beta^S$ & $1-\beta^S$ \\
              \checkmark& \checkmark&Independent & $(1-\beta)^G (1-\beta^S) < 1-\beta \forall
      G>1 $ & $ (1-\frac{\beta}{G+1})^G \left(1-\left(\frac{\beta}{G+1}\right)^S\right) > 1-\beta $ \\
              \checkmark& \checkmark&Perfect corr. & $1-\beta$ & $1-\frac{\beta}{G+1}$\\
               \bottomrule
          \end{tabular}
          \caption{True positive rate (power) for Decision Rule \ref{dr1} under different settings of success and guardrail metrics with different covariance structures for the test statistics, and, the true positive rate in terms of the intended overall true positive rate under the applied correction. All cases are under the hypotheses null for all tests. The notation $a\gtrsim b$ means $a>b+\epsilon$ where $\epsilon>0$.}\label{tab:casesPower}
      \end{table}
    inherits: ["Standing assumptions"]
    depends_on: ["Decision Rule 1"]
    readings:
      - choice: "'a gtrsim b means a > b + epsilon where epsilon > 0'"
        reading: "a > b, for G at least 2 in the guardrail-only independent row"
        evidence: "with some positive epsilon the definition says a > b; at G = 1 the two sides of that row are equal"
      - choice: "'under the hypotheses null' for a table of powers"
        reading: "under the alternative"
        evidence: "the column is the global true positive rate"
  - label: "Tables 3-5"
    kind: "result"
    source: "own"
    statement: |2
      To make the simulation more relevant, all deterioration and quality tests use Group Sequential Tests (GST). All non-inferiority and superiority tests use fixed-horizon $z$-tests. See Appendix \ref{app:seq_test} for a discussion about combining sequential tests and fixed horizon tests for the same metric. For the GSTs, we analyze the results 10 times during the data collection at evenly spaced intervals. We generate data from a multivariate normal distribution, and treat the variance as known in the tests to be able to keep the sample size small. We use $S=G=5$ and $D=Q=2$, and repeat the simulation 100,000 times for each setting. In all scenarios, $\alpha^+=\alpha^-=0.05$ and $\beta=0.2$.
      \begin{table*}[t]
      \begin{tabular}{rrlllll}
        \hline
      Covariance & Correction & $R_\mathcal{S}$ & $R_\mathcal{G}$ & $R_\mathcal{D,S}\bigcup R_\mathcal{D,G}$ & $R_\mathcal{D}\bigcup R_\mathcal{Q}$ & Decision Rule 2 \\
        \hline
      \multirow{3}{*}{Independent} & None & 0.227 & 0.000 & 0.999 & 0.186 & 0.000 \\
         & Only Alpha & 0.049 & 0.000 & 0.866 & 0.014 & 0.000 \\
         & Prop. 4.1 & 0.049 & 0.000 & 0.999 & 0.014 & 0.000 \\
         \cline{2-7}
        \multirow{3}{*}{Dependent} & None & 0.063 & 0.040 & 0.773 & 0.186 & 0.032 \\
         & Only Alpha & 0.014 & 0.040 & 0.376 & 0.014 & 0.014 \\
         & Prop. 4.1 & 0.014 & 0.040 & 0.771 & 0.014 & 0.014 \\
         \cline{2-7}
        \multirow{3}{*}{Block 1} & None & 0.227 & 0.040 & 0.825 & 0.186 & 0.006 \\
         & Only Alpha & 0.050 & 0.040 & 0.388 & 0.014 & 0.002 \\
         & Prop. 4.1 & 0.050 & 0.040 & 0.776 & 0.014 & 0.002 \\
        \cline{2-7}
        \multirow{3}{*}{Block 2} & None & 0.063 & 0.000 & 0.999 & 0.186 & 0.000 \\
         & Only Alpha & 0.014 & 0.000 & 0.865 & 0.014 & 0.000 \\
         & Prop. 4.1 & 0.014 & 0.000 & 0.999 & 0.014 & 0.000 \\
         \hline
      \end{tabular}
          \caption{Simulation results of the type I error rates under the null hypotheses of the non-inferiority and the superiority tests, respectively. The rejection of the deterioration, non-inferiority, and superiority tests are presented along with the rejection rate of Decision Rule \ref{dr2}.}
          \label{tab:sim_h0}
      \end{table*}
      \begin{table*}[t]
          \centering
      \begin{tabular}{rrlllll}
        \hline
      Covariance & Correction & $R_\mathcal{S}$ & $R_\mathcal{G}$ & $R_\mathcal{D,S}\bigcup R_\mathcal{D,G}$ & $R_\mathcal{D}\bigcup R_\mathcal{Q}$ & Decision Rule 2 \\
        \hline
      \multirow{3}{*}{Independent} & None & 0.227 & 0.328 & 0.399 & 0.184 & 0.047 \\
         & Only Alpha & 0.050 & 0.328 & 0.035 & 0.015 & 0.016 \\
         & Prop. 4.1 & 0.050 & 0.877 & 0.035 & 0.015 & 0.042 \\
         \cline{2-7}
        \multirow{3}{*}{Dependent} & None & 0.062 & 0.765 & 0.068 & 0.184 & 0.051 \\
         & Only Alpha & 0.013 & 0.765 & 0.006 & 0.015 & 0.013 \\
         & Prop. 4.1 & 0.013 & 0.966 & 0.006 & 0.015 & 0.013 \\
         \cline{2-7}
        \multirow{3}{*}{Block 1} & None & 0.228 & 0.765 & 0.272 & 0.184 & 0.113 \\
         & Only Alpha & 0.048 & 0.765 & 0.023 & 0.015 & 0.036 \\
         & Prop. 4.1 & 0.048 & 0.966 & 0.023 & 0.015 & 0.045 \\
         \cline{2-7}
        \multirow{3}{*}{Block 2} & None & 0.062 & 0.329 & 0.272 & 0.184 & 0.016 \\
         & Only Alpha & 0.013 & 0.329 & 0.023 & 0.015 & 0.004 \\
         & Prop. 4.1 & 0.013 & 0.878 & 0.023 & 0.015 & 0.011 \\
         \hline
      \end{tabular}
          \caption{Simulation results of the rejection rates under the alternative hypothesis of the non-inferiority and the null hypothesis of superiority tests. The rejection rates of the deterioration, non-inferiority, and superiority tests are presented along with the rejection rate of Decision Rule \ref{dr2}.}
          \label{tab:sim_statusQuo}
      \end{table*}
      \begin{table*}[t]
      \centering
      \begin{tabular}{rrlllll}
        \hline
      Covariance & Correction & $R_\mathcal{S}$ & $R_\mathcal{G}$ & $R_\mathcal{D,S}\bigcup R_\mathcal{D,G}$ & $R_\mathcal{D}\bigcup R_\mathcal{Q}$ & Decision Rule 2\\
        \hline
      \multirow{3}{*}{Independent} & None & 1.000 & 0.328 & 0.229 & 0.184 & 0.255 \\
         & Only Alpha & 1.000 & 0.328 & 0.018 & 0.014 & 0.323 \\
         & Prop. 4.1 & 1.000 & 0.874 & 0.017 & 0.014 & 0.859 \\
         \cline{2-7}
        \multirow{3}{*}{Dependent} & None & 0.832 & 0.766 & 0.064 & 0.184 & 0.618 \\
         & Only Alpha & 0.832 & 0.766 & 0.005 & 0.014 & 0.756 \\
         & Prop. 4.1 & 0.980 & 0.966 & 0.005 & 0.014 & 0.952 \\
         \cline{2-7}
        \multirow{3}{*}{Block 1} & None & 1.000 & 0.766 & 0.067 & 0.184 & 0.616 \\
         & Only Alpha & 1.000 & 0.766 & 0.005 & 0.014 & 0.756 \\
         & Prop. 4.1 & 1.000 & 0.966 & 0.005 & 0.014 & 0.952 \\
         \cline{2-7}
        \multirow{3}{*}{Block 2} & None & 0.832 & 0.329 & 0.227 & 0.184 & 0.213 \\
         & Only Alpha & 0.832 & 0.329 & 0.017 & 0.014 & 0.270 \\
         & Prop. 4.1 & 0.980 & 0.874 & 0.017 & 0.014 & 0.842 \\
         \hline
      \end{tabular}
      \caption{Simulation results of the type I error rate under the alternative hypotheses of the non-inferiority and the superiority tests, respectively. The rejection rates of the deterioration, non-inferiority, and superiority tests are presented along with the rejection rate of Decision Rule \ref{dr2}.}\label{tab:sim_h1}
      \end{table*}
    inherits: ["Standing assumptions"]
    depends_on: ["Decision Rule 2", "Proposition 4.1", "Remark A.1"]
    readings:
      - choice: "which beta correction the rows labelled Prop. 4.1 use"
        reading: "Proposition 4.1's, not Remark A.1's"
        evidence: "line 567 says Proposition 4.1 with Remark A.1, line 597 says always Proposition 4.1; the reported R_G of 0.874 to 0.878 is Proposition 4.1's 0.875, and Remark A.1 would give 0.853"
  - label: "Table 9"
    kind: "result"
    source: "own"
    statement: |2
      Here, we simply estimate the type I error rate and power of the superiority test and non-inferiority test with deterioration, respectively, by Monte Carlo simulation. One hundred intermittent analyses are performed for the deterioration test using GST\footnote{The simulation code is available in the online supplementary material, and it is easy to to exchange the GST for any other sequential test.}. The alternatives and NIM are selected to yield 80\% power for the fixed-horizon tests without deterioration. One million replications were performed for each setting.
      \begin{table}[hbt!]
      \centering
      \begin{tabular}{rrrcllll}
      \# Analyses &Metric & Hyp. & Design & sig. decision & sig. deteriorating  & sig. super. & sig. both directions \\
        \hline
      100&success & H0 & $\alpha=.05$ & 0.04956 & 0.04974 & 0.04961 & 0.00005 \\
      100&  success & H1 & $\alpha=.05,\beta=.2$ & 0.80077 & 0.00119 & 0.80135 & 0.00058 \\
      100&  guardrail & H0 & $\alpha=.05,\beta=.2$ & 0.04792 & 0.72853 & 0.04901 & 0.00109 \\
      100&  guardrail & H1 & $\alpha=.05,\beta=.2$ & 0.79278 & 0.04939 & 0.80069 & 0.00791 \\
      100&  guardrail & H0 & $\alpha=.05,\beta=.05$ & 0.04399 & 0.91578 & 0.04901 & 0.00502 \\
      100&  guardrail & H1 & $\alpha=.05,\beta=.05$ & 0.92964 & 0.04939 & 0.94997 & 0.02033 \\
         \hline
      10&success & H0 & $\alpha=.05$ & 0.04982 & 0.05011 & 0.04985 & 0.00002 \\
       10& success & H1 & $\alpha=.05,\beta=.2$ & 0.79924 & 0.00060 & 0.79939 & 0.00015 \\
      10&  guardrail & H0 & $\alpha=.05,\beta=.2$ & 0.04883 & 0.73604 & 0.04985 & 0.00101 \\
      10&  guardrail & H1 & $\alpha=.05,\beta=.2$ & 0.79263 & 0.05011 & 0.79939 & 0.00676 \\
       10& guardrail & H0 & $\alpha=.05,\beta=.05$ & 0.04458 & 0.92031 & 0.04985 & 0.00526 \\
       10& guardrail & H1 & $\alpha=.05,\beta=.05$ & 0.93043 & 0.05011 & 0.94983 & 0.01940 \\
         \hline
      \end{tabular}
      \caption{False and true positive rates for the deterioration tests, the superiority test and non-inferiority test under the null and alternatives of the superiority and non-inferiority test. The "sig. decision" column displays the proportion of replications that had no significant deterioration and rejected the null hypothesis of the superiority or non-inferiority test, respectively. }\label{tab: MC_sup_and_noninf_with_deterioration}
      \end{table}
    inherits: ["Standing assumptions"]
    depends_on: ["Lemma A.1", "Lemma A.2"]
    readings: []
  - label: "Appendix D"
    kind: "result"
    source: "own"
    statement: |2
      One method that fulfills our conditions is Nyholt's method for calculating the so-called effective number of independent tests in a set of tests with arbitrary covariance structure \citep{nyholt2004}. This method is frequently applied in high-dimensional genome testing, and has been refined by several, see e.g. \cite{li2005adjusting, galwey2009new}. Nyholt's method is simple, the effective number of independent tests is given by
      \begin{equation}
      M_{E} = 1 + (M-1)\left( 1-\frac{V_\lambda}{M} \right),
      \end{equation}
      where $M$ is the total number of tests and $V_\lambda$ is the sample variance of the eigenvalues of the covariance matrix.
      We can incorporate the efficient number of independent tests in our design to be less conservative. Let $M_{E}(\boldsymbol{\Sigma})$ be the effective number of independent tests for a covariance matrix $\boldsymbol{\Sigma}$. Then we can simply update $\alpha^*=\frac{\alpha}{M_{E}(\boldsymbol{\Sigma}_\mathcal{S})}$ and similarly
      \begin{align*}
          \beta^*=\begin{cases}
          \frac{\beta - \phi}{(1 -\phi)(M_{E}(\boldsymbol{\Sigma}_\mathcal{G})+1)} &   S>0\\
          \frac{\beta - \phi}{(1 -\phi)M_{E}(\boldsymbol{\Sigma}_\mathcal{G})}&   S=0. \end{cases}
      \end{align*}
    inherits: ["Standing assumptions"]
    depends_on: ["Proposition A.1"]
    readings:
      - choice: "which matrix Sigma is"
        reading: "the covariance matrix, as printed"
        evidence: "lines 1077 and 1078"
symbols:
  - name: "alpha_-"
    meaning: "total nominal level of the deterioration and quality tests; alpha_-^* = alpha_- / (S+G+D+Q) each"
  - name: "beta"
    meaning: "type II error of the decision; 1 - beta is power, though Lemmas A.1 and A.2 end with '= beta' for the power"
  - name: "D"
    meaning: "number of deterioration metrics beyond the success and guardrail metrics"
  - name: "R_(D)"
    meaning: "in line 491 all deterioration tests including those of success and guardrail metrics; in line 531 also used with superscript d for the D further metrics only"
  - name: "alpha_+"
    meaning: "non-inferiority level in Lemma A.2 and Table 6, the alpha of the other results"
```

## Setting as formalized

- **Tests.** Every test is its rejection event, a set in a probability space `(Ω, μ)`. A level is
  `μ(R) ≤ α` under the null; a power is `μ(R) ≥ 1 − β` under the alternative. Nothing is assumed
  about how the events depend on each other. The power results also assume the relevant events
  are measurable (to use `μ(Rᶜ) = 1 − μ(R)`); the type I results need nothing.
- **Composite tests.** `anyRej s R = ⋃_{i∈s} Rᵢ` (Definition 3.1) and `allRej s R = ⋂_{i∈s} Rᵢ`
  (Definition 3.2).
- **Decision rules.** `ship1 S Rs G Rg = anyRej S Rs ∩ allRej G Rg` (Decision Rule 1).
  `ship2 … K Rd = ship1 … ∩ (anyRej K Rd)ᶜ` (Decision Rule 2), where `K` indexes all
  `N = S + G + D + Q` deterioration and quality tests: one per success metric, one per guardrail,
  `D` further deterioration metrics and `Q` quality tests. `ship2G` is Decision Rule 2 with no
  success metrics, the `S = 0` case the propositions also cover: the rule's first clause is dropped,
  because kept literally it would never let the rule ship.
- **Independent and perfectly dependent tests** (Tables 7 and 8). Independence is Mathlib's
  `iIndepSet` for all rejection events together. `PerfectlyDependent` says every test rejects when
  one common statistic exceeds the test's own critical value, which is what statistics
  `aᵢ + bᵢT` with `bᵢ > 0` give (`perfectlyDependent_of_affine`).
- **Normal tests.** Only Remark A.1 and the simulations assume normal statistics. Lemmas A.1 and
  A.2 use one real statistic `T : Ω → ℝ` with threshold rejection regions and no distributional
  assumption.

## Findings

### Proposition 4.1: the power claim needs independence (moderate)

Printed: with deterioration and quality tests at `α₋/N` each, success tests at `α/S`, guardrail
tests at `α`, and all superiority and non-inferiority tests designed for type II error
`β* = (β − α)/((1 − α)(G + 1))` (`G` in place of `G + 1` when `S = 0`), Decision Rule 2 has type I
error at most `α` and type II error at most `β`.

1. **The conditional bound is not implied by the levels.** The proof bounds
   `P(R_k | R_S ∩ R_G)` by `α₋/N` for each deterioration or quality test `k`, calling it "a worst
   case scenario". A test's level bounds `P(R_k)` under its null, and the conditional probability
   given another event can be anything up to `min(1, P(R_k)/P(R_S ∩ R_G))`. Lean,
   `printed_power_counterexample`: on 100 equally likely points with `α = α₋ = 1/5` (the statement
   leaves `α` free, so the printed `β*`, written with `α`, coincides with the derived one),
   `β = 2/5`, `S = 1`, `G = D = 0`, `Q = 4`, the success test has the printed power `3/4`, every
   deterioration and quality test has level `1/25`, the success metric's own deterioration test is
   disjoint from its superiority region (as Lemma A.1 says it is), and the four quality tests reject
   inside the success region. Decision Rule 2 ships with probability `59/100 < 3/5`. Python replays
   it exactly.
2. **The statement prints `α` for `α₋` in `β*`.** The proof derives
   `β* = (β − α₋)/((1 − α₋)(G + 1))`. When `α < α₋` the printed `β*` is larger, and the claim fails
   even under independence. Lean, `printed_alpha_power_counterexample`: `α = 1/10`, `α₋ = 3/10`,
   `β = 2/5`, `S = Q = 1`, `G = D = 0`, so the printed `β*` is `1/3`; the quality test is independent
   of the success test, and the decision has power `17/30 < 3/5`. The simulation uses
   `α = α₋ = 0.05`, so it cannot tell the two apart.
3. **Repair (Lean).** `P(A ∩ (⋃ₖ Dₖ)ᶜ) ≥ P(A) − ∑ₖ P(Dₖ)` always holds, so `β* = (β − α₋)/(G + 1)`
   for `S > 0` (`le_measure_ship2`) and `β* = (β − α₋)/G` for `S = 0` (`le_measure_ship2G`) give power
   `1 − β` under any dependence. The proof's `β*` gives power `1 − β` when "no deterioration or
   quality test rejects" is independent of Decision Rule 1's event, or positively dependent on it
   (`le_measure_ship2_of_indep`, `le_measure_ship2G_of_indep`; `ship2_indep_of_indepSet` derives the
   product form from Mathlib's `IndepSet`). Independence is plausible for quality tests such as
   sample ratio mismatch and for deterioration metrics unrelated to the success and guardrail
   metrics, but nothing in the proposition assumes it. By the union bound the proof's design falls
   short of `1 − β` by at most `α₋(β − α₋)/(1 − α₋)` (hand derivation, the algebra checked exactly in
   Python; I do not show the bound is attained, and the first counterexample falls short by `1/100`
   where the bound is `1/20`). At `α₋ = 0.05`, `β = 0.2` it is `0.0079`.
4. **Typo (nit, by reading).** The proof defines `ψ = R_S ∩ R_G; ξ` with the null `ξ` where the
   power part needs the alternative `κ`.

The type I part is correct as printed (`measure_ship2_le_of_success`,
`measure_ship2_le_of_guardrail`, and `measure_ship2G_le_of_guardrail` for `S = 0`).

### Proposition A.1: both parts false (moderate)

Printed: with `φ = (D + S + Q − 1)α₋/N`, `α₋ ≤ 1 − α`, `α₋ ≤ β`, deterioration tests at `α₋/N`,
success tests at `α* = α/((1 − α₋/N)S)` when `S + D ≥ 2`, guardrails at `α`, and type II error
`β* = (β − φ)/((1 − φ)(G + 1))` (`G` when `S = 0`), Decision Rule 2 has error rates at most `α`
and `β`.

1. **Type I.** The proof bounds `P(no deterioration or quality rejection | ψ)` by
   `min_k P(no rejection of k | ψ) = 1 − α₋/N`. Each `P(no rejection of k)` is at least
   `1 − α₋/N` under that test's null, not at most, so the inequality runs the wrong way. The
   further deterioration metrics need not even sit at their nulls' boundary: a metric that has
   improved rejects with probability near `0`. Lean, `printed_level_counterexample`: `α = 9/100`,
   `α₋ = 1/5`, `S = D = 1`, `G = Q = 0`, so `α* = 1/10`; the success metric sits at its null
   boundary, its own deterioration test rejects on a disjoint event of probability `1/10`, and the
   further deterioration metric never rejects. The type I error is `1/10 > α`. In normal terms
   (Python), an independent further metric with a standardized improvement of 4 rejects with
   probability below `10⁻⁴`, and the type I error is above `0.0999`. Putting the further metric at
   its boundary does not rescue the claim: if it rejects on a third disjoint event of probability
   `1/10`, the type I error is again `1/10` (exact, Python); if it is also independent, the rate is
   exactly `α`. The statement writes `S + G + D + Q` where the proof's `α*` uses `S + G + D` (nit).
   Repair: Proposition 4.1's `α* = α/S` (`measure_ship2_le_of_success`).
2. **Type II, `S = 2` and nothing else.** `φ` counts `S − 1` of the success metrics' deterioration
   tests, on the argument that one success metric is superior and by Lemma A.1 cannot also be
   inferior. Which metric that is varies with the data, so each of the `S` tests can reject beside
   another metric's superiority. Lean, `twoSuccess_power_counterexample`: `S = 2`, `G = D = Q = 0`,
   `α₋ = β = 1/5`, so `φ = 1/10` and `β* = 1/9`. On 90 equally likely points both metrics are
   superior on 71, and on 9 points each one metric is superior while the other is inferior. Both
   success tests have power `8/9`, both deterioration tests have level `1/10` and are disjoint from
   their own metric's superiority region, and the decision has power `71/90 < 4/5`. No quality test
   is involved. Scope: the deterioration tests here reject at their full level `α₋/N` under the
   alternative, which their level allows and the proof itself assumes as the worst case. z-tests at
   the effect they are powered for reject far less often, which is the subject of Remark A.1.
3. **Type II, `S = 0` with no other tests.** The count `S − 1` is `−1` when `S = 0`. With `G = 1`,
   `S = D = Q = 0`, `α₋ = β = 1/5`: `φ = −1/5` and `β* = 1/3 > β`. Lean,
   `noSuccess_power_counterexample`: the one guardrail has power `2/3`, its deterioration test
   has level `1/5` and is disjoint from the non-inferiority region, and the decision has power
   `2/3 < 4/5`. Python realizes it with one z-test at `δ = 0`: non-inferiority rejects for
   `Z > z_{1/3} ≈ −0.43`, deterioration for `Z < z_{1/5} ≈ −0.84`.
4. **Type II, `S = 0`, independent.** With `G = D = 1`, `S = Q = 0`, `α₋ = β = 1/5`: `φ = 0` and
   `β* = 1/5`. Lean, `noSuccess_indep_power_counterexample`: the guardrail has power `4/5`, the
   further deterioration metric (level `1/10`) is independent of it, and the decision has power
   `18/25 < 4/5`. The `−1` in `φ` is wrong for `S = 0` even under the independence that rescues
   Proposition 4.1.
5. **Type II, `S = 1`, dependent.** Here the count `S − 1 = 0` is right, but the proof's conditional
   bounds have the flaw of Proposition 4.1. Lean, `dependent_power_counterexample`: `α₋ = 3/10`,
   `β = 2/5`, `S = 1`, `G = D = 0`, `Q = 2`, so `φ = 1/5` and `β* = 1/4`; two quality tests reject
   inside the success region and the decision has power `11/20 < 3/5`.
6. **Repair (Lean).** Tests whose rejection event is disjoint from Decision Rule 1's event drop out
   of the union bound (`inter_compl_ge_of_disjoint`). With `φ'` the total level of the rest,
   `β* = (β − φ')/(G + 1)` for `S > 0` (`le_measure_ship2_of_disjoint`) and `β* = (β − φ')/G` for
   `S = 0` (`le_measure_ship2G_of_disjoint`) give power `1 − β` under any dependence. The guardrails'
   own deterioration tests drop out through Lemma A.2, which leaves `φ' = (S + D + Q)α₋/N`
   (`le_measure_ship2_of_sameStatistic`), but only when their level `α₋/N` is below the guardrails'
   type II error `β*`.
   - For `S ≥ 2` and `G ≥ 1` this is the condition `β > (1 + 1/N)α₋`
     (`level_lt_repaired_beta_iff`; equality also works when `T` has a continuous, strictly
     increasing distribution function). The paper's `α₋ ≤ β` is not enough for the repaired design:
     with `S = G = 5`, `D = Q = 2`, and `α₋ = β = 1/20`, `β* = 1/336` is below the level `1/280`, and
     the two rejection regions of a guardrail overlap.
   - For `S = 1` the one success metric's deterioration test drops out as well, by Lemma A.1, so
     `φ' = (D + Q)α₋/N` and `β ≥ α₋` is enough. The same holds for `S = 0`. (Hand derivation, checked
     exactly in Python for `S = 1`.)

### The `φ` for over-powered guardrails omits the quality tests (minor)

After the proof, the appendix says that if guardrails may have type II error below `α₋`, so that
Lemma A.2 no longer applies, `φ` should be `(S − 1 + G + D)/(S + G + D) α₋`. This is a remark outside
the proposition. `Q` is missing from the numerator and from the denominator, although each test's
level is `α₋/(S + G + D + Q)`, so the formula looks left over from the case without quality metrics
(the proof's `α*` has the same `S + G + D`). It agrees with the count `(S − 1 + G + D + Q)α₋/N` when
`Q = 0`, and is smaller, so too optimistic, exactly when `Q > 0`. (The `S − 1`
is a separate problem, for every `Q`, when `S ≠ 1`: Proposition A.1, points 2 and 3.) Exact computation (Python, not in Lean): with `S = G = 1`,
`D = 0`, `Q = 4`, `α₋ = β = 1/5`, and quality tests independent of the rest, the printed `φ = 1/10`
gives power `104/135 ≈ 0.770 < 4/5`, and the count with `Q`, `φ = 1/6`, gives enough.

### Lemmas 3.1 and 3.2: hypotheses stated on whole union sets (minor)

Lemma 3.1 (union–intersection) assumes `P(H₀,ᵢ rejected | θ ∈ Θ_A) = 1 − β` for every `i`. On the
whole union alternative some coordinates are under their nulls, where a valid test `i` rejects with
probability at most `α/M`, so valid tests cannot satisfy the hypothesis for all `i` on all of `Θ_A`.
Lemma 3.2 (intersection–union) assumes `P(H₀,ᵢ rejected | θ ∈ Θ₀) = α` for every `i` on the union null
`Θ₀`, where some metrics may be under their alternatives and useful tests reject with probability
above `α`. The hypotheses can hold on the subsets the proof of Proposition 3.1 uses (`Θ₀` there is the
part where every test has level at most `α`, and `Θ_{β,A}` the part where every test reaches its
power), but then the conclusions cover only those subsets. The proofs need less: `min_i P(not Rᵢ) ≤ β`,
that is, one powered test, for Lemma 3.1, and the one test whose null holds for Lemma 3.2. Both
lemmas also state levels and powers as equalities where inequalities are meant. Lean states each part
with the hypothesis the proof uses (`measure_anyRej_le`, `le_measure_anyRej`, `measure_allRej_le`,
`le_measure_allRej`) and proves it with no assumption on the joint law. The conclusions are as
printed. The finding about the hypotheses is by reading.

### Proposition 3.1: correct; Lean proves a stronger form (remark)

The proof conditions on both nulls holding (`θ^S ∈ Θ₀^S` and `θ^G ∈ Θ₀^G`), but Decision Rule 1's
null is their union. Lean proves the type I bound under each piece separately: under the success
null (`measure_ship1_le_of_success`) and under any single guardrail null (`measure_ship1_le_of_guardrail`).
The power bound needs one success test with power `1 − β/(G + 1)`, not all of them
(`le_measure_ship1`). The remark after the proposition (no success metrics, power `1 − β/G` per
guardrail) is `le_measure_allRej_of_guardrails`.

### Lemma A.2: right conclusion, wrong derivation (moderate)

If the deterioration test's size at `δ = 0` is below the non-inferiority test's type II error there,
the two rejection regions are disjoint. That is correct, and it needs no distributional assumption:
if the deterioration threshold `b` exceeded the non-inferiority threshold `a`, then
`{T ≤ a} ⊆ {T < b}` and `β ≤ α₋` (Lean, `noninferiority_inter_compl_deterioration`).

The printed derivation of the critical value is wrong (hand derivation, with a numerical check in
Python). It solves `Pr(T_{−ν} > c) = 1 − α₊`, where the rejection probability at the null boundary is
`α₊`, and then writes `c_{1−α₊} = F⁻¹(1 − α₊)` as if it had solved the right equation. It ends with the
rejection region `T > c_{1−α₊}`, with the same `F` that gives `c_{α₋}` at `δ = 0`. That is the
superiority test's region: it does not depend on the margin `ν`, and its type II error at `δ = 0` is
`1 − α₊`, not `β`, so the next step, which sets `Pr(T < c_{1−α₊} | θ = 0)` equal to `β`, fails. The
region with level `α₊` at `δ = −ν` is `T > c_{1−α₊} − m(ν)`, and with it the argument goes through. The
region would be right if `c_{1−α₊}` meant a quantile of `T` at `δ = −ν`, but the proof has one `F` and
does not say so. I grade this moderate because a proof step is wrong and a reader could copy the
printed critical value; nothing downstream depends on it, since only the disjointness is used.

The lemma also states the type II error as `Pr(R | θ = 0) = 1 − β` (that is the power) and ends with
`= β` for the power. Figure 2's margin `3.9712σ = (z_{0.95} + z_{0.99})σ` checks (Python).

### Lemma A.1 (nit)

Superiority (`T > c_{1−α}`) and deterioration (`T < c_{α₋}`) tests on one statistic cannot both reject
when `1 − α > α₋`, the condition the lemma prints. Correct; Lean proves it for any nondecreasing
quantile map and with equality allowed (`superiority_inter_compl_deterioration`), so the weak
inequality that Proposition A.1 assumes suffices. The proof's last display writes `= β` for the
power `1 − β`.

### Remark A.1: approximation, reproduced (minor)

Remark A.1 claims type II error `≲ β` with `φ* = (D + Q)α₋/N` when the statistics are normal,
arguing that the other success metrics' deterioration tests almost never reject under the
alternative. It is an approximation and inherits the conditioning flaw of Proposition A.1; it is
not formalized. Table 6 reproduces to all six printed decimals (Python) with `α₊ = 0.1`,
`α* = α₊/S`, `α₋* = α₋/S`, `β* = β`, i.e. `G = D = Q = 0`, which the caption does not say. The text
says the largest entry is "only 0.02"; the table's largest entry is `0.010188`.

### Tables 7 and 8 (nit)

Every entry is right, and Lean proves each as the probability of a rejection event. For independent
tests (`rates_of_independent`), all `G` guardrails reject with probability `p^G`, some success test
rejects with probability `1 − (1 − q)^S`, and Decision Rule 1 ships with probability
`p^G(1 − (1 − q)^S)`, where `p` and `q` are the per-test rejection probabilities of the guardrails and
success metrics. For perfectly dependent tests (`rates_of_perfectlyDependent`) the three are `p`,
`q`, and `min(p, q)`. The stated bounds are proved beside them: `1 − (1 − α/S)^S ≤ α` and
`α^G(1 − (1 − α/S)^S) ≤ α^{G+1}` (Table 7), and `(1 − x)^G(1 − x^S) > 1 − β` for `x = β/(G + 1)` and
`(1 − β)^G(1 − β^S) < 1 − β` (Table 8). Slips, all by reading:

- Table 8's guardrail-only independent row prints `(1 − β)^G < 1 − β` and `(1 − β/G)^G ≳ 1 − β`, where
  its caption defines `a ≳ b` as `a > b + ε` with `ε > 0`, a strict inequality. Both hold for `G ≥ 2`
  and are equalities at `G = 1`. In the row with both kinds of metric the uncorrected inequality
  holds for `G ≥ 1`, not only the printed `G > 1`.
- Table 7's caption defines `a ≲ b` as `a < b + ε` for some `ε > 0`, which every pair with `a ≤ b`
  satisfies and which, for a free `ε`, says nothing. An earlier version of this note said the same of
  Table 8's caption; that was wrong.
- Table 8's caption says "under the hypotheses null" for a table of powers.

Section 3.4's `0.8^10 < 0.11` (Figure 1) is `measure_allRej_eq_pow`.

### Appendix D: Nyholt's method (minor)

Not formalized (a heuristic).

- **The correction can exceed the nominal level.** `α/M_E` carries no familywise guarantee, so
  Decision Rule 2 loses the type I bound of Proposition 4.1. With five success metrics at correlation
  `0.99`, `M_E = 1.080` and the familywise error is `0.0582` at `α = 0.05` (numerical integration,
  Python). The paper's own tables show it: `R_S` is `0.059` and `0.058` for the Dependent and Block 2
  rows, and Decision Rule 2 ships in `0.056` of the Dependent replications under the status quo. The
  text describes the rates only as "closer to the intended rates". I keep this minor because the
  appendix presents the method as an approximation and the excess is under one percentage point.
- **The matrix.** The paper takes the eigenvalues of the covariance matrix. Nyholt (2004) uses the
  correlation matrix (from his published formula; I did not reread the paper for this review). With
  covariances the count changes with the metrics' units: three uncorrelated metrics with variances
  1, 1, and 4 count as one test (Python).
- Its `β*` reuses Proposition A.1's `φ`, so it inherits that proposition's errors.

## Simulations

Not formalized, and I did not rerun them. Checks against closed forms and one-dimensional integrals
(Python):

- `R_S` with no correction under independence is `1 − 0.95⁵ = 0.226`, and `R_G` without a `β`
  correction is `0.8⁵ = 0.328`.
- `R_G` under Proposition 4.1 with `G = 5` is `(1 − 0.15/(0.95 · 6))⁵ = 0.875`, against the reported
  `0.874`–`0.878` (Monte Carlo error with 100,000 replications is about `0.001`). Remark A.1's `β*`
  would give `0.853` and Proposition A.1's `0.861`, so the design is Proposition 4.1's, as the results
  section says, and not "Proposition 4.1 with Remark A.1", as the design section says (nit).
- **Blocks 1 and 2 are swapped (nit).** The text defines Block 1 as correlated success metrics with
  independent guardrails. In all three tables Block 1 has the `R_S` of independent success metrics
  (`0.227`, `0.228`, `1.000`) and the `R_G` of correlated guardrails (`0.040`, `0.765`, `0.766`), and
  Block 2 the reverse. The discussion of the `H₀` results follows the tables, and that of the `H₁`
  results follows the definition.
- **"Only Alpha" (nit).** The text defines it as `α* = α/(S + G) = 0.005`, which would give
  `R_S = 0.025` under independence. The reported `0.049` to `0.050` is `α/S = 0.01`.

The simulations do not contradict the counterexamples. Only the additional deterioration and quality
metrics are generated independently of the rest; the success and guardrail deterioration tests share
their metrics with the superiority and non-inferiority tests. The shared tests cost little power
here: in the independent `H₁` row, `R_G` times one minus the additional tests' rejection rate is
`0.874 · 0.986 = 0.862`, and the reported decision rate is `0.859`. Two more slips, by reading: the caption of the
`H₁` table says "type I error rate" for a table of powers, and Appendix A says that the type I error
of Decision Rule 1 is close to zero when the deterioration tests almost always reject, where it means
Decision Rule 2.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Power parts of Lemma 3.2 and Propositions 3.1, 4.1, and A.1; Tables 7 and 8 (independent rows) | the rejection events used are measurable | `P(Rᶜ) = 1 − P(R)` | regularity |
| Lemma 3.1, Lemma 3.2 | levels are upper bounds and powers lower bounds; one powered test (3.1) or one test with a true null (3.2) | the proofs use only this | weaker than printed |
| Lemma 3.1 type I; Lemma 3.2 power | `0 ≤ α`; `0 ≤ β` | the bound for an empty family | implied by the setting |
| Proposition 4.1, corrected | total level of the deterioration and quality tests at most `α₋` under the alternative | the union bound | stated (levels `α₋/N`, no metric deteriorates) |
| Proposition 4.1, corrected, `S = 0` | `α₋ ≤ β` | `β*` must be nonnegative | stated |
| Proposition 4.1 with the proof's `β*` | the deterioration and quality block is independent of, or positively dependent on, Decision Rule 1's event | the claim fails without it | omitted by the paper (finding) |
| same | `α₋ < 1`, `β ≤ 1` | division by `1 − α₋` | implied by the setting |
| Proposition A.1, repaired | the dropped tests never reject together with Decision Rule 1 | otherwise they must be counted | derived from Lemma A.2 when `α₋/N < β*`; for the repaired `β*`, `β > (1 + 1/N)α₋` (`S ≥ 2`) |
| Lemma A.1 | critical values come from one nondecreasing quantile map | orders the two thresholds | implied by the setting |
| Lemma A.2 | thresholds `a` and `b` on one statistic | states the two regions | stated |
| Tables 7 and 8 | independence of all rejection events, or one common statistic | the rows' settings | stated |
| Table 8, guardrails only | `G ≥ 2` for the strict inequalities | equality at `G = 1` | boundary case omitted by the paper (nit) |

## What is formalized

| Result | Lean | Verdict |
|---|---|---|
| Definitions 3.1, 3.2 | `anyRej`, `allRej` | as stated |
| Decision Rules 1, 2 | `ship1`, `ship2` (`ship2G` for `S = 0`) | as stated |
| Lemma 3.1 | `measure_anyRej_le`, `le_measure_anyRej` | as stated (minor) |
| Lemma 3.2 | `measure_allRej_le`, `le_measure_allRej` | as stated (minor) |
| Proposition 3.1 | `measure_ship1_le_of_success`, `measure_ship1_le_of_guardrail`, `le_measure_ship1`, `le_measure_allRej_of_guardrails` | as stated (remark) |
| Section 3.4, Figure 1 | `measure_allRej_eq_pow` | as stated |
| Proposition 4.1 | type I: `measure_ship2_le_of_success`, `measure_ship2_le_of_guardrail`, `measure_ship2G_le_of_guardrail`; two counterexamples; `le_measure_ship2`, `le_measure_ship2_of_indep`, `le_measure_ship2G`, `le_measure_ship2G_of_indep` | corrected (moderate) |
| Lemma A.1 | `superiority_inter_compl_deterioration` | as stated (nit) |
| Lemma A.2 | `noninferiority_inter_compl_deterioration` | as stated (moderate) |
| Proposition A.1 | five counterexamples; `measure_ship2_le_of_success`, `measure_ship2_le_of_guardrail`, `le_measure_ship2_of_disjoint`, `le_measure_ship2_of_sameStatistic`, `le_measure_ship2G_of_disjoint` | corrected (moderate) |
| Table 7 | `rates_of_independent`, `rates_of_perfectlyDependent`, `typeI_success_of_independent`, `typeI_both_of_independent` | as stated (nit) |
| Table 8 | `rates_of_perfectlyDependent`, `power_guardrails_of_independent`, `power_both_of_independent`, `power_uncorrected_of_independent` | as stated (nit) |

## What is not formalized, and why

- **Remark A.1:** an approximation with no stated error bound; Table 6 is reproduced in Python.
- **Table 2:** the hypotheses enter only through levels and powers.
- **Tables 3–5, Appendix C, and Table 9:** Monte Carlo results.
- **Appendix D:** a heuristic.
- **The `φ` for over-powered guardrails** has no number in the paper and no Lean; it is checked in
  Python.

## Upstream search

Logs in `~/data/experiment-lib/logs/upstream-search/`: `2026-12-24-schultzberg-ankargren-franberg.txt`
(this revision) and `2026-12-24-sankarfranberg-rederive.txt` (the reviewer's).

- **Bonferroni's bound for at-least-one testing (Lemma 3.1, type I):** present for p-values,
  `Statistics.fwer_bonferroniRejectionSet_le`
  (`PaperLib/Statistics/MultipleTesting/Bonferroni.lean`). Not used: the paper's tests are rejection
  events, and the event form is two lines from Mathlib's `measureReal_biUnion_finset_le`.
- **Level of an intersection–union test (Lemma 3.2, type I):** present,
  `Statistics.Testing.iut_isLevel_max` (`ExperimentLib/Statistics/Testing/IntersectionUnion.lean`),
  for a family of laws indexed by a parameter. The statement here is for one law and is one line of
  monotonicity. PaperLib has a p-value form in
  `PaperLib/Statistics/Multivariate/MahalanobisCalibration.lean`.
- **Lower bound for the probability of an intersection:** present and used,
  `MeasureTheory.one_sub_sum_le_measureReal_iInter` (`ExperimentLib/ForMathlib`).
- **Probability of a union of independent events:** present and used,
  `ProbabilityTheory.iIndepSet.measureReal_biUnion_eq_one_sub_prod`
  (`PaperLib/Probability/Independence/BorelCantelli.lean`).
- **Union of some independent events intersected with others (Tables 7 and 8, both kinds of
  metric):** partial. The result above gives the union alone; `real_ship1_of_iIndepSet` is proved here
  from Mathlib's `iIndepSet_iff`.
- **Bernoulli's inequality:** present and used, Mathlib's `one_add_mul_le_pow`.
- **Perfectly dependent (comonotone) rejection events:** partial.
  `PaperLib/Probability/ConvexOrder/ComonotoneMax.lean` treats sums and maxima of comonotone random
  variables, not nested events. Terms `comonoton` and `perfectly (correlated|dependent)`.
- **Decision rules with guardrails, non-inferiority tests:** absent outside this folder. Terms
  `guardrail` and `non.?inferiority`.
- **Nyholt's effective number of tests:** absent. Terms `Nyholt` and `effective number`.

## Statement grades

A fresh-context reader graded the aliases as they stood before 2026-12-24. The author of this
revision graded the statements added or changed since, and a second fresh reader agreed with those
grades: every alias of
Proposition 4.1 except `prop_4_1_II_counterexample`, `prop_4_1_II_corrected`, and
`prop_4_1_II_indepSet`; for Proposition A.1, `prop_A_1_I_repaired`, `prop_A_1_I_repaired_guardrail`,
`prop_A_1_II_counterexample_twoS`, `prop_A_1_II_repaired_same_statistic`, and
`prop_A_1_II_repaired_noS`; and every alias of Tables 7 and 8.

```yaml
- alias: "def_3_1"
  label: "Definition 3.1"
  grade: "matched"
  back_translation: |
    Definition. For a finite set s of tests with rejection events R_i, the composite at-least-one
    test rejects on the union of R_i over i in s (empty if s is empty). Null and alternative
    hypotheses are not part of the definition.
- alias: "def_3_2"
  label: "Definition 3.2"
  grade: "matched"
  back_translation: |
    Definition. The all-or-none composite test rejects on the intersection of R_i over i in s (the
    whole space if s is empty). Null and alternative hypotheses are not part of the definition.
- alias: "lemma_3_1_I"
  label: "Lemma 3.1"
  grade: "matched"
  back_translation: |
    On a probability space, let s be a finite set, alpha nonnegative, and P(R_i) at most alpha/|s|
    for every i in s. Then the probability of the union of the R_i is at most alpha, under any joint
    law.
- alias: "lemma_3_1_II"
  label: "Lemma 3.1"
  grade: "matched"
  back_translation: |
    If one test i in s has P(R_i) at least 1 - beta, then the probability of the union of R_j over j
    in s is at least 1 - beta.
- alias: "lemma_3_2_I"
  label: "Lemma 3.2"
  grade: "matched"
  back_translation: |
    If one test i in s has P(R_i) at most alpha, then the probability of the intersection of R_j
    over j in s is at most alpha.
- alias: "lemma_3_2_II"
  label: "Lemma 3.2"
  grade: "regularity"
  back_translation: |
    Let every R_i (i in s) be measurable, beta nonnegative, and P(R_i) at least 1 - beta/|s| for
    every i in s. Then the probability of the intersection of the R_i is at least 1 - beta, under
    any joint law.
- alias: "decision_rule_1"
  label: "Decision Rule 1"
  grade: "matched"
  back_translation: |
    Definition. Ship on the event that at least one success test in S rejects and every guardrail
    test in G rejects. With S empty this event is empty.
- alias: "prop_3_1_I_success"
  label: "Proposition 3.1"
  grade: "matched"
  back_translation: |
    Let alpha be nonnegative and each success test i in S have P(Rs_i) at most alpha/|S|. Then the
    probability of shipping under Decision Rule 1 is at most alpha, whatever the guardrail events.
- alias: "prop_3_1_I_guardrail"
  label: "Proposition 3.1"
  grade: "matched"
  back_translation: |
    If one guardrail test j in G has P(Rg_j) at most alpha, then the probability of shipping under
    Decision Rule 1 is at most alpha.
- alias: "prop_3_1_II"
  label: "Proposition 3.1"
  grade: "regularity"
  back_translation: |
    Let one success test i in S and all guardrail tests be measurable, each with probability of
    rejection at least 1 - beta/(|G|+1). Then the probability of shipping under Decision Rule 1 is
    at least 1 - beta, under any joint law.
- alias: "prop_3_1_II_no_success"
  label: "Proposition 3.1"
  grade: "regularity"
  back_translation: |
    With guardrails only: let every Rg_j (j in G) be measurable, beta nonnegative, and P(Rg_j) at
    least 1 - beta/|G|. Then the probability that all guardrail tests reject is at least 1 - beta.
- alias: "sec_3_3"
  label: "Section 3.4, power decay"
  grade: "matched"
  back_translation: |
    Let the family of guardrail rejection events be mutually independent and P(Rg_j) = p for every j
    in a finite set G. Then the probability that all of G reject is p^|G|. In addition, as a numeral
    inequality, (4/5)^10 is less than 11/100.
- alias: "decision_rule_2"
  label: "Decision Rule 2"
  grade: "matched"
  back_translation: |
    Definition. Ship on the Decision Rule 1 event intersected with the event that no test in a
    finite family K (the deterioration and quality tests) rejects. K is arbitrary. With S empty the
    event is empty.
- alias: "prop_4_1_I"
  label: "Proposition 4.1"
  grade: "matched"
  back_translation: |
    Let alpha be nonnegative and let each success test i in S have P(Rs_i) at most alpha/|S|. Then
    Decision Rule 2 ships with probability at most alpha, whatever the guardrail, deterioration, and
    quality events are.
- alias: "prop_4_1_I_guardrail"
  label: "Proposition 4.1"
  grade: "matched"
  back_translation: |
    If one guardrail test j in G has P(Rg_j) at most alpha, then Decision Rule 2 ships with
    probability at most alpha, whatever the other events are.
- alias: "prop_4_1_I_noS"
  label: "Proposition 4.1"
  grade: "matched"
  back_translation: |
    If one guardrail test j in G has P(Rg_j) at most alpha, then the event that every guardrail test
    rejects and no test in K rejects (Decision Rule 2 with its success clause dropped) has
    probability at most alpha.
- alias: "prop_4_1_II_counterexample"
  label: "Proposition 4.1"
  grade: "counterexample"
  back_translation: |
    On 100 equally likely points, with alpha_- = 1/5, beta = 2/5, one success test, no guardrails,
    and five deterioration or quality tests: the success test rejects with probability 3/4 = 1 -
    (beta - alpha_-)/(1 - alpha_-), each of the five rejects with probability alpha_-/5, the first
    is disjoint from the success rejection, and Decision Rule 2 ships with probability 59/100, below
    1 - beta = 3/5.
- alias: "prop_4_1_II_counterexample_alpha"
  label: "Proposition 4.1"
  grade: "counterexample"
  back_translation: |
    On 60 equally likely points, with alpha = 1/10, alpha_- = 3/10, beta = 2/5, one success test, no
    guardrails, and two deterioration or quality tests: the success test rejects with probability
    2/3 = 1 - (beta - alpha)/(1 - alpha), each of the two rejects with probability alpha_-/2, the
    first is disjoint from the success rejection, the second is independent of it, and Decision Rule
    2 ships with probability 17/30, below 1 - beta = 3/5.
- alias: "prop_4_1_II_corrected"
  label: "Proposition 4.1"
  grade: "repair"
  back_translation: |
    Let one success test i in S and all guardrail tests be measurable, each with probability of
    rejection at least 1 - (beta - alpha_-)/(|G|+1), and let the probabilities of the tests in K sum
    to at most alpha_-. Then Decision Rule 2 ships with probability at least 1 - beta, under any
    joint law. The case S = 0 is prop_4_1_II_corrected_noS.
- alias: "prop_4_1_II_corrected_noS"
  label: "Proposition 4.1"
  grade: "repair"
  back_translation: |
    Let alpha_- be at most beta, all guardrail tests measurable with probability of rejection at
    least 1 - (beta - alpha_-)/|G|, and let the probabilities of the tests in K sum to at most
    alpha_-. Then the event that every guardrail test rejects and no test in K rejects has
    probability at least 1 - beta, under any joint law.
- alias: "prop_4_1_II_indep"
  label: "Proposition 4.1"
  grade: "repair"
  back_translation: |
    Let alpha_- be below 1, beta at most 1, one success test i in S and all guardrail tests
    measurable with probability of rejection at least 1 - (beta - alpha_-)/((1 - alpha_-)(|G|+1)),
    let the probabilities of the tests in K sum to at most alpha_-, and let P(ship under Rule 2) be
    at least P(ship under Rule 1) times P(no test in K rejects), with equality under independence.
    Then Decision Rule 2 ships with probability at least 1 - beta.
- alias: "prop_4_1_II_indep_noS"
  label: "Proposition 4.1"
  grade: "repair"
  back_translation: |
    Let alpha_- be below 1 and at most beta, beta at most 1, all guardrail tests measurable with
    probability of rejection at least 1 - (beta - alpha_-)/((1 - alpha_-)|G|), let the probabilities
    of the tests in K sum to at most alpha_-, and let P(all guardrails reject and no test in K
    rejects) be at least the product of the two probabilities. Then that event has probability at
    least 1 - beta.
- alias: "prop_4_1_II_indepSet"
  label: "Proposition 4.1"
  grade: "side result"
  back_translation: |
    If the Decision Rule 1 event and the event that no test in K rejects are independent, then the
    probability of shipping under Decision Rule 2 is the product of their probabilities.
- alias: "lemma_A_1_disjoint"
  label: "Lemma A.1"
  grade: "matched"
  back_translation: |
    For any statistic T, any nondecreasing q on the reals, and alpha_- at most 1 - alpha, the event
    that T exceeds q(1 - alpha) and T is not below q(alpha_-) equals the event that T exceeds q(1 -
    alpha). Hence, under every law, adding the deterioration test leaves the probability of
    rejection by the superiority test unchanged.
- alias: "lemma_A_2_disjoint"
  label: "Lemma A.2"
  grade: "matched"
  back_translation: |
    Let T be a statistic, a and b reals, and mu_0 a finite measure such that mu_0(T below b) is
    strictly less than mu_0(T at most a). Then b is at most a, and the event that T exceeds a and T
    is not below b equals the event that T exceeds a. Hence, under every law, adding the
    deterioration test leaves the probability of rejection by the non-inferiority test unchanged.
- alias: "prop_A_1_I_counterexample"
  label: "Proposition A.1"
  grade: "counterexample"
  back_translation: |
    On 10 equally likely points, with alpha = 9/100, alpha_- = 1/5, one success test, no guardrails,
    and two deterioration tests: the success test rejects with probability 1/10 = alpha/(1 -
    alpha_-/2), each deterioration test with probability at most alpha_-/2 (the second never), the
    first is disjoint from the success rejection, and Decision Rule 2 ships with probability greater
    than alpha.
- alias: "prop_A_1_I_repaired"
  label: "Proposition A.1"
  grade: "repair"
  back_translation: |
    Let alpha be nonnegative and let each success test i in S have P(Rs_i) at most alpha/|S|. Then
    Decision Rule 2 ships with probability at most alpha, whatever the guardrail, deterioration, and
    quality events are.
- alias: "prop_A_1_I_repaired_guardrail"
  label: "Proposition A.1"
  grade: "matched"
  back_translation: |
    If one guardrail test j in G has P(Rg_j) at most alpha, then Decision Rule 2 ships with
    probability at most alpha, whatever the other events are.
- alias: "prop_A_1_II_counterexample_noS"
  label: "Proposition A.1"
  grade: "counterexample"
  back_translation: |
    On 15 equally likely points, with alpha_- = beta = 1/5, phi = -alpha_-, no success test, one
    guardrail and its deterioration test: the guardrail rejects with probability 2/3 = 1 - (beta -
    phi)/(1 - phi), the deterioration test with probability alpha_-, the two are disjoint, and the
    rule without a success requirement ships with probability 2/3, below 1 - beta = 4/5.
- alias: "prop_A_1_II_counterexample_indep"
  label: "Proposition A.1"
  grade: "counterexample"
  back_translation: |
    On 50 equally likely points, with alpha_- = beta = 1/5, phi = 0, no success test, one guardrail,
    and two deterioration tests: the guardrail rejects with probability 4/5 = 1 - beta, each
    deterioration test with probability alpha_-/2, the first is disjoint from the guardrail
    rejection, the second is independent of it, and the rule without a success requirement ships
    with probability 18/25, below 4/5.
- alias: "prop_A_1_II_counterexample_dep"
  label: "Proposition A.1"
  grade: "counterexample"
  back_translation: |
    On 20 equally likely points, with alpha_- = 3/10, beta = 2/5, phi = 1/5, one success test, no
    guardrails, and three deterioration or quality tests: the success test rejects with probability
    3/4 = 1 - (beta - phi)/(1 - phi), each of the three with probability alpha_-/3, the first is
    disjoint from the success rejection, and Decision Rule 2 ships with probability 11/20, below 1 -
    beta = 3/5.
- alias: "prop_A_1_II_counterexample_twoS"
  label: "Proposition A.1"
  grade: "counterexample"
  back_translation: |
    On 90 equally likely points, with alpha_- = beta = 1/5, phi = 1/10, two success tests, no
    guardrails, and two deterioration tests: each success test rejects with probability 8/9 = 1 -
    (beta - phi)/(1 - phi), each deterioration test with probability alpha_-/2, deterioration test i
    is disjoint from success test i for i = 1, 2, and Decision Rule 2 ships with probability 71/90,
    below 1 - beta = 4/5.
- alias: "prop_A_1_II_repaired"
  label: "Proposition A.1"
  grade: "repair"
  back_translation: |
    Let one success test i in S and all guardrail tests be measurable, each with probability of
    rejection at least 1 - (beta - phi)/(|G|+1); let every test in K but not in K' be disjoint from
    the Decision Rule 1 event; and let the probabilities of the tests in K' sum to at most phi. Then
    Decision Rule 2 with family K ships with probability at least 1 - beta, under any joint law. The
    case S = 0 is prop_A_1_II_repaired_noS.
- alias: "prop_A_1_II_repaired_same_statistic"
  label: "Proposition A.1"
  grade: "repair"
  back_translation: |
    As prop_A_1_II_repaired, but in place of disjointness: for every test k in K but not in K' there
    are a guardrail j in G, a statistic T, and reals a and b such that guardrail j rejects when T
    exceeds a, test k rejects when T is below b, and P(T below b) is strictly less than P(T at most
    a). Then Decision Rule 2 with family K ships with probability at least 1 - beta.
- alias: "prop_A_1_II_repaired_noS"
  label: "Proposition A.1"
  grade: "repair"
  back_translation: |
    Let phi be at most beta, all guardrail tests measurable with probability of rejection at least 1
    - (beta - phi)/|G|, every test in K but not in K' disjoint from the event that all guardrails
    reject, and let the probabilities of the tests in K' sum to at most phi. Then the event that
    every guardrail test rejects and no test in K rejects has probability at least 1 - beta.
- alias: "table_7_success"
  label: "Table 7"
  grade: "regularity"
  back_translation: |
    Let S be nonempty, the success rejection events mutually independent and measurable, alpha at
    most 1, and P(Rs_i) = alpha/|S| for every i in S. Then the probability that some test in S
    rejects equals 1 - (1 - alpha/|S|)^|S|, and is at most alpha.
- alias: "table_7_both"
  label: "Table 7"
  grade: "regularity"
  back_translation: |
    Let S be nonempty, all success and guardrail rejection events mutually independent, the success
    events measurable, alpha between 0 and 1, P(Rg_j) = alpha for j in G, and P(Rs_i) = alpha/|S|
    for i in S. Then Decision Rule 1 ships with probability alpha^|G| (1 - (1 - alpha/|S|)^|S|),
    which is at most alpha^(|G|+1).
- alias: "table_7_independent"
  label: "Table 7"
  grade: "regularity"
  back_translation: |
    Let all success and guardrail rejection events be mutually independent, the success events
    measurable, P(Rg_j) = p for j in G, and P(Rs_i) = q for i in S. Then all of G reject with
    probability p^|G|, some test in S rejects with probability 1 - (1 - q)^|S|, and Decision Rule 1
    ships with probability p^|G| (1 - (1 - q)^|S|). With p = alpha and q = alpha or alpha/|S| these
    are the independent entries.
- alias: "table_7_perfect"
  label: "Table 7"
  grade: "matched"
  back_translation: |
    Suppose there are one statistic T and a critical value for each success and guardrail test such
    that each test rejects exactly when T exceeds its critical value, P(Rg_j) = p for j in G, and
    P(Rs_i) = q for i in S. Then all of G reject with probability p (G nonempty), some test in S
    rejects with probability q (S nonempty), and Decision Rule 1 ships with probability min(q, p)
    (both nonempty). With p = alpha and q = alpha or alpha/|S| these are the perfectly correlated
    entries.
- alias: "table_8_guardrail"
  label: "Table 8"
  grade: "side result"
  back_translation: |
    For real beta at most 1 and integer G at least 1, 1 - beta is at most (1 - beta/G)^G. A real
    inequality only.
- alias: "table_8_guardrail_power"
  label: "Table 8"
  grade: "regularity"
  back_translation: |
    Let the guardrail rejection events be mutually independent, G nonempty, beta in (0, 1], and
    P(Rg_j) = 1 - beta/|G| for each j in G. Then the probability that all of G reject equals (1 -
    beta/|G|)^|G|, is at least 1 - beta, and is strictly greater than 1 - beta when |G| is at least
    2.
- alias: "table_8_both"
  label: "Table 8"
  grade: "regularity"
  back_translation: |
    Let S and G be nonempty, all success and guardrail rejection events mutually independent, the
    success events measurable, beta in (0, 1), and every test's probability of rejection 1 - x with
    x = beta/(|G|+1). Then Decision Rule 1 ships with probability (1 - x)^|G| (1 - x^|S|), which is
    strictly greater than 1 - beta.
- alias: "table_8_uncorrected"
  label: "Table 8"
  grade: "regularity"
  back_translation: |
    Let all success and guardrail rejection events be mutually independent, the success events
    measurable, beta in (0, 1), and every test's probability of rejection 1 - beta. Then all of G
    reject with probability (1 - beta)^|G|, strictly less than 1 - beta when |G| is at least 2; some
    test in S rejects with probability 1 - beta^|S|; and Decision Rule 1 ships with probability (1 -
    beta)^|G| (1 - beta^|S|), strictly less than 1 - beta when |G| is at least 1.
- alias: "table_8_perfect"
  label: "Table 8"
  grade: "matched"
  back_translation: |
    Suppose there are one statistic T and a critical value for each success and guardrail test such
    that each test rejects exactly when T exceeds its critical value, P(Rg_j) = p for j in G, and
    P(Rs_i) = q for i in S. Then all of G reject with probability p (G nonempty), some test in S
    rejects with probability q (S nonempty), and Decision Rule 1 ships with probability min(q, p)
    (both nonempty). With p = q = 1 - b and b equal to beta, beta/|G|, or beta/(|G|+1), every entry
    is 1 - b.
```

## Proof sketches

```yaml
- label: "Definition 3.1"
  sketch: |
    Nothing to prove. The at-least-one test is defined as `anyRej`, the union over a finite index
    set of the individual rejection events; nulls and alternatives are not part of the definition.
- label: "Definition 3.2"
  sketch: |
    Nothing to prove. The all-or-none test is defined as `allRej`, the intersection over a finite
    index set of the individual rejection events.
- label: "Lemma 3.1"
  sketch: |
    Type I is the union bound (Mathlib's `measureReal_biUnion_finset_le`) followed by summing M
    levels of at most α/M, with no assumption on the joint law (`measure_anyRej_le`). Power is
    monotonicity: one test with power 1 − β is contained in the union (`le_measure_anyRej`). The
    paper bounds the complement of the union by its smallest member, which is the same step, and its
    hypothesis on every test is not needed.
- label: "Lemma 3.2"
  sketch: |
    Type I is monotonicity: the intersection is contained in the rejection event of the one test
    whose null holds, so it has probability at most α (`measure_allRej_le`). Power is Bonferroni's
    lower bound for an intersection, `one_sub_sum_le_measureReal_iInter`, applied to measurable
    events that each have probability at least 1 − β/M (`le_measure_allRej`). Neither part uses
    independence.
- label: "Decision Rule 1"
  sketch: |
    Nothing to prove. `ship1` is the intersection of the at-least-one event over success tests and
    the all-or-none event over guardrail tests. With no success metrics the event is empty, so that
    case is handled by the guardrail intersection alone.
- label: "Proposition 3.1"
  sketch: |
    Type I splits the union null. Under the success null, `ship1` lies in the union of the success
    rejections, which has probability at most α by `measure_anyRej_le`; under one guardrail null it
    lies in that guardrail's rejection event. For power, the complement of `ship1` lies in the
    failure of one chosen success test together with the failures of the G guardrail tests, so the
    union bound gives at most (G + 1) β/(G + 1) = β (`le_measure_ship1`). The paper proves type I
    only with both nulls holding. With no success metrics the bound is `le_measure_allRej`.
- label: "Section 3.4, power decay"
  sketch: |
    For mutually independent rejection events the probability of the intersection is the product
    (`real_allRej_of_iIndepSet`), so G tests of power p jointly reject with probability p to the
    power G. The inequality 0.8^10 below 0.11 is checked numerically.
- label: "Decision Rule 2"
  sketch: |
    Nothing to prove. `ship2` is `ship1` intersected with the complement of the union of all
    deterioration and quality rejection events, over an arbitrary finite index set.
- label: "Proposition 4.1"
  sketch: |
    Type I is monotonicity: `ship2` is contained in `ship1`, whose level is Proposition 3.1's
    (`measure_ship2_le_of_success`, `measure_ship2_le_of_guardrail`). The power claim fails on 100
    equally likely points where four quality tests reject inside the success region, giving 59/100
    against a target of 3/5 (`printed_power_counterexample`), because the proof bounds conditional
    rejection probabilities by marginal levels. The α printed for α₋ in β* fails separately, with an
    independent quality test (`printed_alpha_power_counterexample`). The repair subtracts the union
    bound over the extra tests from the power of `ship1`, so β* = (β − α₋)/(G + 1) works under any
    dependence (`le_measure_ship2`). If "no extra test rejects" is independent of `ship1`, the two
    probabilities multiply and the proof's β* = (β − α₋)/((1 − α₋)(G + 1)) is enough
    (`le_measure_ship2_of_indep`). With no success metrics the same two arguments start from the
    guardrail intersection and G replaces G + 1 (`le_measure_ship2G`, `le_measure_ship2G_of_indep`).
- label: "Lemma A.1"
  sketch: |
    Both tests threshold the same statistic. Since α₋ is at most 1 − α and the quantile map is
    nondecreasing, the deterioration threshold is at most the superiority threshold, so a statistic
    above the latter is not below the former.
- label: "Lemma A.2"
  sketch: |
    Suppose the deterioration threshold b exceeded the non-inferiority threshold a. Then the event
    that T is at most a would lie inside the event that T is below b, so the type II error at δ = 0
    would be at most the deterioration size, against the hypothesis. Hence b is at most a and the
    two rejection regions are disjoint under every law. This avoids the paper's computation of the
    critical value, which starts from a rejection probability of 1 − α₊ under the null and ends with
    a region that does not depend on the margin.
- label: "Proposition A.1"
  sketch: |
    Type I fails on 10 equally likely points where a further deterioration metric never rejects: the
    inflated α* makes Decision Rule 2 ship with probability 1/10 against α = 9/100
    (`printed_level_counterexample`). Power fails on four finite spaces. With two success metrics
    and no other test, each metric's deterioration test rejects beside the other's superiority, so
    the count S − 1 in φ is one short (`twoSuccess_power_counterexample`). With no success metrics
    the count is −1 (two spaces, one with the extra test independent), and with one success metric
    quality tests reject inside the success region. The type I repair is Proposition 4.1's α/S. The
    power repair drops the tests that cannot reject together with `ship1` and applies the union
    bound to the rest (`le_measure_ship2_of_disjoint`, and `le_measure_ship2G_of_disjoint` without
    success metrics); Lemma A.2 supplies the disjointness for a guardrail's own deterioration test
    when its level is below the guardrail's type II error (`le_measure_ship2_of_sameStatistic`).
- label: "Table 7"
  sketch: |
    For independent tests, the event that all guardrails reject and no success test does is an
    intersection of independent events and complements, so its probability is a product; subtracting
    it from the probability that all guardrails reject gives that of `ship1`
    (`real_ship1_of_iIndepSet`). PaperLib's `iIndepSet.measureReal_biUnion_eq_one_sub_prod` gives
    the success-only row. Bernoulli's inequality (`one_add_mul_le_pow`) gives (1 − α/S)^S at least 1
    − α, and multiplying by α^G gives the bound for both kinds of metric. For perfectly dependent
    tests every rejection event is an upper level set of one statistic, so the events are nested:
    the intersection is the event with the largest critical value, the union the one with the
    smallest, and `ship1` the smaller of the two (`rates_of_perfectlyDependent`).
- label: "Table 8"
  sketch: |
    The entries are those of Table 7 with rejection probability 1 − b (`rates_of_independent`).
    Bernoulli's inequality gives (1 − β/G)^G at least 1 − β; for G at least 2, splitting off one
    factor leaves a positive square term and the inequality is strict
    (`one_sub_lt_one_sub_div_pow`). For both kinds of metric with x = β/(G + 1), the proof uses (1 −
    x)^G at least 1 − Gx and x^S at most x, and then (1 − Gx)(1 − x) exceeds 1 − β. The uncorrected
    entry follows from (1 − β)^G at most 1 − β and a success factor below one. For perfectly
    dependent tests every rejection event is an upper level set of one statistic, so the events are
    nested: the intersection is the event with the largest critical value, the union the one with
    the smallest, and `ship1` the smaller of the two (`rates_of_perfectlyDependent`).
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.SchultzbergAnkargrenFranberg.Paper` builds with
  no `sorry`; `scripts/axcheck.sh SchultzbergAnkargrenFranberg` passes for all 44 aliases.
- The Python mirror passes (600 tests), as do the outline, coverage, grades, and sketches checks.

Verified in Lean and replayed exactly in Python: all seven counterexamples, the repairs of
Propositions 4.1 and A.1 with the condition on the repaired design, and the entries and bounds of
Tables 7 and 8. Verified in Lean: Lemmas 3.1, 3.2, A.1, and A.2, and Proposition 3.1. Verified in
Python only: the `φ` for over-powered guardrails and the boundary variant of the type I failure
(exact); Table 6, Figure 2's margin, Lemma A.2's printed region, the simulation entries, the block
swap, and the familywise error of Appendix D (floating point). By reading or hand derivation only:
the typos, the captions, the "only 0.02" sentence, and Nyholt's use of the correlation matrix.

Reviewed on 2026-12-24 by a re-derivation from the LaTeX source and a back-translation of the tagged
statements; reports in `~/data/experiment-lib/logs/jrn-714/batch-8/`. The review added the `S = 2`
counterexample, the condition on the repaired Proposition A.1, the missing `Q`, the block swap, and
the level of Appendix D's correction. The missing `S = 0` repairs and the unproved table entries it
listed are now proved.
