# Proof check: Wong, Lewis & Wardrop, "Efficient Computation of Linear Model Treatment Effects in an Experimentation Platform" (arXiv:1910.01305), with Wong, Forsell, Lewis, Mao & Wardrop, "You Only Compress Once" (arXiv:2102.11297)

Lean: `ExperimentLib/Papers/WongLewisWardrop/` (namespace
`ExperimentLib.WongLewisWardrop`). Sorry-free; `scripts/axcheck.sh` finds only `propext`,
`Classical.choice`, and `Quot.sound` under all 40 aliases in `Paper.lean` (105 theorems in the
folder). Built by the `ExperimentLib.Papers.WongLewisWardrop.+` glob in
`lakefile.toml`. Python mirror: `tests/test_exact_wong_lewis_wardrop.py` (exact `Fraction` checks
of the identities on small random datasets and of the counterexamples; the logistic
log-likelihood in floating point; 46 tests pass).

This note covers two papers. `Paper.lean` and its metadata index the first one. The results index
keys a paper by its folder, so the second paper has no `Paper.lean` of its own; its results are
listed in the YOCO section below with that paper's section numbers. Findings W1 to W4 are about the
2019 paper and findings Y1 to Y4 about YOCO. The YOCO findings have no tags, so no verdict or
severity in the index records them.

| Paper | Files | Source |
|---|---|---|
| Wong, Lewis & Wardrop (2019), 1910.01305 | `Population.lean`, `TwoSample.lean`, `Counterfactual.lean`, `Multiresponse.lean`, `Paper.lean` | arXiv v2 (13 October 2019, the latest, checked 2026-12-12), `~/data/experiment-lib/papers/1910.01305/src/main.tex` |
| Wong, Forsell, Lewis, Mao & Wardrop (2021), 2102.11297 (YOCO) | `YocoCompression.lean`, `YocoCluster.lean` | arXiv v3 (3 March 2021, the latest), `~/data/experiment-lib/papers/2102.11297/src/main_v2.tex` |

Both are under the arXiv non-exclusive licence (so `formalPapers := .ineligible`). Neither has
numbered theorems. The first has one Claim, four numbered equations (Definitions 1), and
computational identities stated in prose. The second states its identities as displays inside
Sections 4, 5, and 7 and Appendix A.

Read from: LaTeX source. This backfill read the LaTeX of both papers on 2026-12-24. The source
table above shows that the original check had the same two files (versions checked 2026-12-12);
how it read them is not otherwise recorded.

## Summary

Both papers are correct in substance. Every identity I formalized holds exactly, most of them
with no rank or distributional assumption. I found four errors in printed formulas, all local: the
interaction-model variance in the 2019 paper, and the logistic covariance and two entries of the
balanced-panel matrices in YOCO. Two more misplaced transposes in YOCO are under its smaller points.
The proof of the 2019 paper's Claim also covers less than the
Claim.

Wong, Lewis & Wardrop (2019), 1910.01305:

- **W1. The variance of the ATE in the interaction model has the wrong cross term (minor).**
  Section 3.1 prints `Var(β̂₁) + w̄² Var(β̂₃) + 2 w̄² Cov(β̂₁, β̂₃)`. The cross term is
  `2 w̄ Cov(β̂₁, β̂₃)`. The printed expression can be negative. The paper's own general formula
  `K Cov(β̂) Kᵀ` gives the right answer, so a system built on Definitions 1 is unaffected.
- **W2. The Claim's proof covers the point estimate only (remark).** The Claim also says that
  inference on `β₁ = 0` "reduces to the two-sample t-test". That is true for Student's pooled
  test with the homoskedastic OLS covariance, and I prove it. With the HC0 covariance of Section
  3.2 the same regression gives an unequal-variance statistic instead.
- **W3. Eq. (4) is the variance for a fixed `ΔM` (remark).** When `ΔM` contains covariates, as in
  the interaction model, `K Cov(β̂) Kᵀ` is the variance given the covariates.
- **W4. User fixed effects absorb a treatment that is constant within user (remark).** The panel
  regression of Section 3.3 identifies the ATE only if treatment varies within user.

Wong, Forsell, Lewis, Mao & Wardrop (2021), YOCO, 2102.11297:

- **Y1. The logistic covariance is printed as the Fisher information (minor).** Section 7.3 gives
  `V(β̂) = M̃ᵀ W M̃`. That matrix is the information; the covariance is its inverse. The weight
  is also printed with `s⁻¹` where `s` is meant.
- **Y2. Two balanced-panel entries do not conform (nit).** Section 5.3.3 prints the `(1,2)` block
  as `(1_Cᵀ M̃₁)(M̃₂ᵀ 1_C)`; it is `(M̃₁ᵀ 1_C)(1_Tᵀ M̃₂)`. The `(1,3)` block has an extra transpose.
- **Y3. "Homoskedastic ... covariances are special cases of cluster robust covariances where
  `n = C`" holds for the error structure, not for the estimator (remark).** With one
  observation per cluster the cluster-robust meat is the EHW meat, not `σ̂² MᵀM`.
- **Y4. Section 7.2's EHW meat does not carry over to frequency weights (remark).** It uses `w²`,
  which is right for the weights the section defines. For frequency weights, which the section
  mentions as an exception for `σ̂²` only, the meat needs `w`.

What each finding rests on: W1, W2, Y1, Y3, and Y4 are verified in Lean and by exact computation.
The `(1,2)` block of Y2 is verified in Lean; its `(1,3)` block is verified by exact computation
only. W3 is a reading, with its extra term derived by hand and confirmed on one enumerated
example. W4 is derived by hand and confirmed by an exact rank computation.

## Paper outline

Backfilled on 2026-12-24, after the Lean was written. Statements are copied from the LaTeX by line
range (given in a comment on each entry), with the papers' macros unexpanded. Labels without a
"YOCO" prefix belong to 1910.01305. Entries with the prefix belong to 2102.11297 and are the
definitions and assumptions that Section 5.3 relies on.

```yaml
estimand: "ATE = E[y | X = 1] - E[y | X = 0], estimated by ATE-hat = (1/n) 1_n^T Delta M beta-hat, with CATE(g) the same average over the users in g."
settings:
  experiment:
    random: "Users are assigned to control (X = 0) or treatment (X = 1) at random; the error epsilon is mean zero."
    fixed: "The model coefficients alpha, beta."
    law: "A randomized and controlled experiment with a linear model for y. No assignment law is specified."
    results: ["Section 2.1, average treatment effect", "Section 2.1, Claim", "Section 2.2, consistency", "Section 3, additive model"]
  computation:
    random: "Nothing; these are algebraic statements about one dataset."
    fixed: "The model matrix M, the outcomes y (or Y), and the groups."
    law: "None."
    results: ["Section 3, model matrix", "Definitions 1, counterfactual model matrix", "Equation (1)", "Equation (2)", "Equation (3)", "Section 3.1, interaction model estimate", "Section 3.1, CATE", "Section 5.1, multiresponse regression", "Section 5.2, sparse data structures", "Section 5.3, compression to sufficient statistics", "Section 5.4, aggregating without materializing", "Section 5.5, sorting", "YOCO Section 4, conditionally sufficient statistics", "YOCO Section 5, bread"]
  covariance:
    random: "The coefficient estimate beta-hat, through the errors."
    fixed: "Delta M and the group indicator (our reading; see Equation (4))."
    law: "Unspecified in 1910.01305 beyond the choice of covariance estimator. YOCO Section 2 assumes E[epsilon | M] = 0 and E[epsilon epsilon^T | M] = Omega."
    results: ["Equation (4)", "Section 3.1, interaction model variance", "Section 3.1, CATE", "Section 3.2, HC-robust covariance", "Section 3.3, clustered covariance", "YOCO Section 2, linear model and sandwich covariance", "YOCO Section 5.1, homoskedastic covariance", "YOCO Section 5.2, heteroskedasticity-consistent covariance", "YOCO Section 7.1, multiple outcomes"]
results:
  - label: "Section 2.1, average treatment effect"
    # arXiv:1910.01305v2, src/main.tex, lines 131-134
    kind: "definition"
    source: "own"
    statement: |2
      Suppose we have a randomized and controlled experiment in which users experience one of: the control experience, denoted $X = 0$, or the treatment experience, $X = 1$. If the outcome of interest is $y$, then the average treatment effect, ATE, is defined as
      $$ATE = \E[X = 1]{y} - \E[X = 0]{y}$$ which is a difference in counterfactual scores.
      The standard way of estimating the ATE given a sample of $n$ users, divided into $n_C$ users in the control group and $n_T$ in the treatment group, is an empirical difference:
      $$\widehat{ATE} = \frac{1}{n_T} \sum_{i: X_i = 1} y_{i} - \frac{1}{n_C} \sum_{i: X_i = 0} y_{i}.$$
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 2.1, Claim"
    # arXiv:1910.01305v2, src/main.tex, lines 139
    kind: "result"
    source: "own"
    statement: |2
      \textbf{Claim}: Assume a linear model with the form $y = \alpha + X\beta_1 + \epsilon$, where $\alpha$ is an intercept, $X$ is a binary indicator variable with $X=1$ denoting the treatment experience and $X=0$ the control experience, and finally $\epsilon$ is a mean-zero random error. The average treatment effect is the difference in counterfactual scores $ATE = \E[X = 1]{y} - \E[X = 0]{y} = \beta_1$. The OLS estimator for $\beta_1$, $\hat{\beta}_1$, and inference on the hypothesis $H_0: \beta_1 = 0$ reduces to the two-sample t-test for the difference in means.
    inherits: ["Section 2.1, average treatment effect"]
    depends_on: []
    readings:
      - choice: "Which two-sample t-test and which covariance \"inference ... reduces to\" refers to."
        reading: "Student's pooled test, with the homoskedastic OLS covariance on n - 2 degrees of freedom."
        evidence: "The text names no variance assumption. Section 3.2 introduces HC-robust covariances later, as an extension of the default OLS covariance. YOCO Section 3.1 repeats the equivalence without naming a test."
      - choice: "What makes ATE equal to beta_1, given only that epsilon is mean zero."
        reading: "E[epsilon | X] = 0, supplied by randomization of X."
        evidence: "Section 2.1 opens with a randomized and controlled experiment, and Section 2.2 states that X is randomized."
      - choice: "Whether both arms must be nonempty."
        reading: "n_T > 0 and n_C > 0."
        evidence: "The displayed difference in means divides by n_T and n_C."
  - label: "Section 2.2, consistency"
    # arXiv:1910.01305v2, src/main.tex, lines 154
    kind: "result"
    source: "own"
    statement: |2
      In order for counterfactual scoring with OLS to produce a consistent estimate for the ATE, we need to rely on a property that makes estimates on a subset of coefficients consistent. Given a model $y = \alpha + \sum_k W_k \beta_{w, k} + \epsilon$, an OLS estimated coefficient $\hat{\beta}_{w, i}$ is consistent for $\beta_{w, i}$ if $\E[W_1, W_2, \ldots]{W_i^T \epsilon} = 0$ and the covariate matrix is full rank (\cite{woolridgeIdentification}). In a randomized and controlled experiment the estimated coefficient on $X$ is consistent by construction: $X$ is randomized so it is uncorrelated with all possible variables. Therefore, in the model $y = \alpha + X\beta_1 + \epsilon$, $\hat{\beta}_1$ is consistent for $\beta_1$ and $\widehat{ATE}$ is consistent for ATE.
    inherits: ["Section 2.1, average treatment effect"]
    depends_on: ["Section 2.1, Claim"]
    readings:
      - choice: "The meaning of the displayed condition, which uses the macro \\E[c]{v}."
        reading: "E[W_i^T epsilon | W_1, W_2, ...] = 0."
        evidence: "The preamble defines \\E[c]{v} as E[v | c]."
  - label: "Section 3, model matrix"
    # arXiv:1910.01305v2, src/main.tex, lines 160-162
    kind: "assumption"
    source: "own"
    statement: |2
      OLS can take advantage of a general covariate matrix, $M$, in order to reduce the variance of the treatment effect (\cite{gelman}). Suppose the covariate matrix has two types of covariates: the treatment indicator variable, $X$, and other exogenous covariates, $W$, so $M = \begin{bmatrix}
      1 & X & W
      \end{bmatrix}$ is the matrix concatenation of an intercept, $X$, and $W$ and is size $n \times p$. Then, we assume a linear model $y = \alpha + X{\beta}_1 + W{\beta}_2 + \epsilon.$ Although the model has been extended beyond the t-test equivalent, the ATE on $y$ due to $X$ is identified and can still be computed by scoring the model with two counterfactual inputs: the user has been treated, and the user has not been treated. In both scenarios we hold all other covariates for a user fixed.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 3, additive model"
    # arXiv:1910.01305v2, src/main.tex, lines 164-170
    kind: "result"
    source: "own"
    statement: |2
      \begin{align*}
          ATE &= \E[X = 1, W = W]{y} - \E[X = 0, W = W]{y} \\
              &= \alpha + \beta_1 + \beta_2 \E{W} - \alpha - \beta_2 \E{W} \\
              &= \beta_1
      \end{align*}

      In this extension, the ATE is estimated using $\widehat{ATE} = \hat{\beta}_1$ and the variance of the estimated ATE is $\Var{\widehat{ATE}} = \Var{\hat{\beta}_1}$.
    inherits: ["Section 2.1, average treatment effect", "Section 3, model matrix"]
    depends_on: ["Equation (4)"]
    readings:
      - choice: "What \"randomized X\" contributes to the displayed derivation, which uses E[W] in both arms."
        reading: "W has the same distribution in both arms, and E[epsilon | X, W] = 0."
        evidence: "Line 160 calls W exogenous and line 172 says X is randomized."
  - label: "Definitions 1, counterfactual model matrix"
    # arXiv:1910.01305v2, src/main.tex, lines 185
    kind: "definition"
    source: "own"
    statement: |2
        \caption{The fundamental equations for computing average treatment effects. $M(F=f,\ \textellipsis)$ is the model matrix where feature $F$ is set to have value $f$. $1_n^T$ is a size $n$ row vector of ones.}
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (1)"
    # arXiv:1910.01305v2, src/main.tex, lines 177-178
    kind: "definition"
    source: "own"
    statement: |2
            \Delta M &= M^{Treatment} - M^{Control} \\
            &= M(X = 1, W) - M(X = 0, W) \nonumber \\
    inherits: ["Section 3, model matrix"]
    depends_on: ["Definitions 1, counterfactual model matrix"]
    readings: []
  - label: "Equation (2)"
    # arXiv:1910.01305v2, src/main.tex, lines 179
    kind: "definition"
    source: "own"
    statement: |2
            \Delta \hat{y} &= \Delta M \hat{\beta} \\
    inherits: ["Section 3, model matrix"]
    depends_on: ["Equation (1)"]
    readings: []
  - label: "Equation (3)"
    # arXiv:1910.01305v2, src/main.tex, lines 180-181
    kind: "definition"
    source: "own"
    statement: |2
            \widehat{ATE} &= \frac{1}{n} 1_n^T \Delta \hat{y} \\
            K &= \left(\frac{1}{n} 1_n^T \Delta M\right) \nonumber \\
    inherits: ["Section 3, model matrix"]
    depends_on: ["Equation (2)"]
    readings: []
  - label: "Equation (4)"
    # arXiv:1910.01305v2, src/main.tex, lines 182
    kind: "result"
    source: "own"
    statement: |2
            \Var{\widehat{ATE}} &= K \Cov{\hat{\beta}} K^T
    inherits: ["Section 3, model matrix"]
    depends_on: ["Equation (3)"]
    readings:
      - choice: "What is random in Var and Cov, and whether K is random."
        reading: "beta-hat is random and K is a constant matrix (Delta M is held fixed, so the variance is conditional on the covariates)."
        evidence: "The identity Var(K beta-hat) = K Cov(beta-hat) K^T needs a constant K. Line 162 holds the other covariates of each user fixed. The text never says that the variance is conditional."
  - label: "Section 3.1, interaction model estimate"
    # arXiv:1910.01305v2, src/main.tex, lines 193, 198-210
    kind: "result"
    source: "own"
    statement: |2
      Suppose the model contains interaction terms, for example $y = \alpha + X\beta_1 + W\beta_2 + (X \cdot W)\beta_3 + \epsilon$, where $(X \cdot W)$ is a feature that interacts $X$ and $W$. The average treatment effect is no longer $\beta_1$. The $\widehat{ATE}$ and its variance are now
      $\widehat{ATE} = \frac{1}{n} 1_n^T \Delta \hat{y}$. The treatment matrix has four column components,
      $M^{Treatment} = \begin{bmatrix}
      1 & X & W & (X \cdot W)
      \end{bmatrix}$.
      By setting all $X$ variables to 1 we have
      $M^{Treatment} = \begin{bmatrix}
      1 & 1 & W & W
      \end{bmatrix}$ and setting all $X$ variables to 0 we have
      $M^{Control} = \begin{bmatrix}
      1 & 0 & W & 0
      \end{bmatrix}$. Then $\Delta M = \begin{bmatrix}
      0 & 1 & 0 & W
      \end{bmatrix}$, and $\widehat{ATE} = \frac{1}{n}1_n^T\Delta M \hat{\beta} = \hat{\beta}_1 + (\frac{1}{n} \sum_i w_i) \hat{\beta}_3$ giving the average treatment effect above. The ATE and the variance on the ATE are computed the same as before in terms of $\Delta M$.
    inherits: ["Section 2.1, average treatment effect", "Section 3, model matrix"]
    depends_on: ["Equation (1)", "Equation (2)", "Equation (3)"]
    readings: []
  - label: "Section 3.1, interaction model variance"
    # arXiv:1910.01305v2, src/main.tex, lines 193-197
    kind: "result"
    source: "own"
    statement: |2
      Suppose the model contains interaction terms, for example $y = \alpha + X\beta_1 + W\beta_2 + (X \cdot W)\beta_3 + \epsilon$, where $(X \cdot W)$ is a feature that interacts $X$ and $W$. The average treatment effect is no longer $\beta_1$. The $\widehat{ATE}$ and its variance are now
      $
          \Var{\widehat{ATE}} = \Var{\hat{\beta}_1} + (\frac{1}{n} \sum_i w_i)^2 \Var{\hat{\beta}_3} + 2 (\frac{1}{n} \sum_i w_i)^2 \Cov[\hat{\beta}_3]{\hat{\beta}_1}
      $,
      which shows that the treatment effect depends on the value of $w_i$. This can still be written in the general form,
    inherits: ["Section 2.1, average treatment effect", "Section 3, model matrix"]
    depends_on: ["Section 3.1, interaction model estimate", "Equation (4)"]
    readings:
      - choice: "The argument order of the printed covariance."
        reading: "The macro \\Cov[beta_3]{beta_1} prints Cov(beta_1-hat, beta_3-hat)."
        evidence: "The preamble defines \\Cov[a]{b} as Cov(b, a). The order does not change the value."
  - label: "Section 3.1, CATE"
    # arXiv:1910.01305v2, src/main.tex, lines 212-217, 221
    kind: "result"
    source: "own"
    statement: |2
      By including the interaction term, we can also query the model for the conditional average treatment effect, CATE. The CATE is the average treatment effect for a specific group of users. In the simplest implementation, we filter the $\Delta y$ vector to the users in the group, and then recompute an average. Let $u$ be a vector of users, and $g$ be a group of users, then
      \begin{align*}
          S &= \frac{1}{|g|} (1_n \cdot 1(u \in g)) \\
          \widehat{CATE}(g) &= S^T \Delta y \\
          \Var{\widehat{CATE}(g)} &= (S^T \Delta M) \Cov{\hat{\beta}} (S^T \Delta M)^T.
      \end{align*}
      The computation for ATE and CATE are similar where we could design an engineering system that responds to live analysis queries very efficiently. We can fit one model for both ATE and CATE queries, in fact the ATE can be thought of as the CATE computed over all users, $g = U$. When evaluating the treatment effect, the difference between an ATE query and a CATE query is simply the vector multiplier $\frac{1}{|g|} (1_n \cdot 1(u \in g))$. For different CATE queries, we iterate through multiple groups, but that also only creates a small change to $\frac{1}{|g|} (1_n \cdot 1(u \in g))^T$. This insight leads to an engineering simplicity: compute counterfactual scores first, and then aggregate on the fly.
    inherits: ["Section 3, model matrix"]
    depends_on: ["Equation (1)", "Equation (2)", "Equation (4)", "Section 3.1, interaction model estimate"]
    readings:
      - choice: "The meaning of S = (1/|g|) (1_n . 1(u in g))."
        reading: "S is the n-vector with i-th entry 1(u_i in g)/|g|."
        evidence: "Line 212 filters to the users in the group and averages, and line 221 takes g = U to give the ATE."
      - choice: "Whether Delta y in S^T Delta y is the fitted Delta y-hat."
        reading: "It is Delta y-hat."
        evidence: "Line 228 creates the Delta y-hat vector, and the variance beside it uses Delta M Cov(beta-hat)."
  - label: "Section 3.2, HC-robust covariance"
    # arXiv:1910.01305v2, src/main.tex, lines 240
    kind: "result"
    source: "own"
    statement: |2
      Introducing interaction terms in the regression allows us to model heterogeneity in treatment effects, where the treatment effect is a function of $X$ and $W$. Likewise, we can make the covariance matrix a function of $X$ and $W$ as well by using heteroskedasticity-robust (HC-robust) covariances (\cite{white1980heteroskedasticity}). Estimating regression coefficients with HC-robust estimated covariances does not change the point estimates of the regression parameters, hence point estimates of the ATE and CATE do not change. However, HC-robust covariances do change $\Cov{\hat{\beta}}$, changing the variance of the treatment effects. We can still have a unified compute strategy by abstracting functions for different types of $\Cov{\hat{\beta}}$, leaving the rest of the linear algebra the same. Furthermore, since point estimates do not change, the structure of our engineering system can still prebuild the $\Delta \hat{y}$ vector, and different variances only get computed during the live query.
    inherits: ["Section 3, model matrix"]
    depends_on: ["Equation (4)"]
    readings:
      - choice: "The force of \"HC-robust covariances do change Cov(beta-hat)\"."
        reading: "The estimator of Cov(beta-hat) differs in general, not for every dataset."
        evidence: "The sentence contrasts it with the point estimates, which never change."
  - label: "Section 3.3, clustered covariance"
    # arXiv:1910.01305v2, src/main.tex, lines 244-253
    kind: "result"
    source: "own"
    statement: |2
      In addition to measuring heterogeneity in treatment effects across groups, we may be interested in measuring heterogeneity across time. To see treatment effects through time, we record multiple observations per user in the experiment, forming a longitudinal study. The treatment effect can vary in time due to the treatment’s diminishing effect or interactions with other experiments.

      We may be interested in estimating a regression with user-level fixed effects, time effects, heterogeneous treatment effects, and treatment effects that vary over time. We use the regression below as a leading example:

      \begin{align*}
        y_{i,t} &= \beta_0 + \alpha_i + f(t)\beta_t + X_{i,t}\beta_1 + W_{i,t}\beta_2\\
                            &\qquad + (X_{i, t} \cdot W_{i,t})\beta_3 + (X_{i, t} \cdot f(t))\beta_4 + \ldots + \epsilon_{i, t}.
      \end{align*}

      In this case, the point estimate of the ATE can still be computed by taking the difference in potential outcomes. $\widehat{ATE} = \frac{1}{n} \sum_i \sum_t y_{i, t}(X_{i, t} = 1, W_{i,t} = W_{i,t})-\frac{1}{n} \sum_i \sum_t y_{i, t}(X = 0, W_{i,t} = W_{i, t})$ which can be written in the generalized form where $M$ is a longitudinal matrix. Because the observations in $M$ are not i.i.d., we can use clustered covariances (\cite{clusteredvcov}) to prevent overconfidence in the estimate of the ATE due to autocorrelation within users. Using clustered covariances only changes $\Cov{\hat{\beta}}$; we can be future-proof to longitudinal regression by leaving the variance of the treatment effect in terms of the covariance of the regression parameters.
    inherits: ["Section 3, model matrix"]
    depends_on: ["Equation (4)"]
    readings:
      - choice: "The meaning of n in the panel display (1/n) sum_i sum_t."
        reading: "n is the number of rows of the longitudinal matrix M."
        evidence: "Line 253 says the estimate can be written in the general form, which averages over the rows of M."
  - label: "Section 5.1, multiresponse regression"
    # arXiv:1910.01305v2, src/main.tex, lines 273
    kind: "result"
    source: "own"
    statement: |2
      Suppose an engineering system is estimating causal effects for the treatment variable $X$ on $m$ different outcomes which are analyzed with the same features: $X$ and $W$. Instead of fitting $m$ OLS models, we fit one multiresponse OLS model. The fitting process for one outcome, $\hat{\beta} = (M^T M)^{-1} M^T y$, can be extended when all models use the same $M$ matrix by replacing the matrix-vector multiplication $M^T y$ with the matrix-matrix multiplication $M^T Y$, where $Y$ is the concatenation of all outcome vectors. $\hat{\beta}$ will return a matrix of coefficients that has dimensions $p \times m$ and is the concatenation of all estimated coefficients. Likewise, to compute the covariance matrices, we compute and save $(M^T M)^{-1}$ exactly once for all $m$ outcomes. Finally, we need the estimated residuals, which is computed in a vectorized way as $\hat{\epsilon} = Y - M\hat{\beta}$.
    inherits: ["Section 3, model matrix"]
    depends_on: []
    readings: []
  - label: "Section 5.2, sparse data structures"
    # arXiv:1910.01305v2, src/main.tex, lines 277
    kind: "result"
    source: "own"
    statement: |2
      The model matrix, $M$ can have many zeros in it. In practice, the dummy variable encoding of a categorical variable (\cite{dummyvariable}) in the data will already make $M$ sparse. The storage can be optimized by using sparse matrix data structures, for example the compressed sparse column format. Furthermore, the linear algebra to estimate OLS can be accelerated using sparse linear algebra. For example, the multiplication $M^T M$ in OLS normally runs $np^2$ floating point operations, but if the sparsity rate of $M$ is $s$, then an optimized sparse linear algebra library only needs to compute $(n \cdot s)p^2$ operations. $M^T M$ where $M$ has categorical variables with many levels also tends to be sparse, so it can be inverted using a sparse Cholesky decomposition. Golub and Van Loan's \textit{Matrix Computations} (\cite{golub}) shares many matrix factorization algorithms to solve large sparse linear systems efficiently. Implementations are also found in numerical libraries such as Eigen (\cite{eigenweb}).
    inherits: ["Section 3, model matrix"]
    depends_on: []
    readings: []
  - label: "Section 5.3, compression to sufficient statistics"
    # arXiv:1910.01305v2, src/main.tex, lines 281
    kind: "result"
    source: "own"
    statement: |2
      For statistical tests using distributions from the exponential family (\cite{efron1978geometry, hipp1974sufficient}), we compress the data to the sufficient statistics, which by definition are the minimal information needed to recover the distribution of the data. OLS is based on the normal distribution, which has sufficient statistics $n$, $\sum y$, and $\sum y^2$. \cite{compression} show how to adapt the fitting process for OLS to use sufficient statistics, and how to get good compression rates without biasing the treatment effect.
    inherits: ["Section 3, model matrix", "YOCO Section 2, linear model and sandwich covariance", "YOCO Section 4, conditionally sufficient statistics"]
    depends_on: ["YOCO Section 5, bread", "YOCO Section 5.1, homoskedastic covariance", "YOCO Section 5.2, heteroskedasticity-consistent covariance", "YOCO Section 7.1, multiple outcomes"]
    readings:
      - choice: "Which compression method the sentence cites."
        reading: "Grouping rows with equal feature vectors and storing counts, sum y, and sum y^2, as in YOCO Section 4."
        evidence: "Line 318 of the checklist describes this grouping. The bibliography entry cited is an unpublished 2019 paper by Wong and Wardrop with a different title, so arXiv:2102.11297 is its successor and not the cited text."
  - label: "Section 5.4, aggregating without materializing"
    # arXiv:1910.01305v2, src/main.tex, lines 285-303
    kind: "result"
    source: "own"
    statement: |2
      In the four fundamental equations, we described aggregating the $\Delta \hat{y} = \Delta M \hat{\beta}$ vector to estimate the treatment effect. For 0-1 treatment variables it is not necessary to materialize $\Delta \hat{y}$; in fact it is an extremely expensive operation. Since $\Delta \hat{y}$ will be aggregated, we can directly compute the necessary parts for that aggregation.

      For $\widehat{ATE} = \frac{1}{n} 1_n^T \Delta \hat{y} = \frac{1}{n} 1_n^T \Delta M \hat{\beta}$, we first isolate $\frac{1}{n} 1_n^T \Delta M$ by taking the column means of $\Delta M$, yielding a length $p$ row vector. If the model is in the form $y = \alpha + X\beta_1 + W\beta_2$ then $\Delta M = \begin{bmatrix}
      0 & 1 & 0
      \end{bmatrix}$ and the column means of $\Delta M$ are
      $\frac{1}{n} 1_n^T \Delta M = \begin{bmatrix}
      0 & 1 & 0
      \end{bmatrix}$. This vector can be constructed without materializing any copies of the model matrix. By multiplying this with $\hat{\beta}$ the result will isolate the $\hat{\beta}_1$ coefficient specifically, which is the $\widehat{ATE}$.

      In the case of CATE(g), we compute the average treatment effect for a particular group, $g$. For each $g$, $\widehat{CATE}(g) = \frac{1}{|g|} 1_{|g|}^T \Delta M_g \hat{\beta}$, where $\Delta M_g$ is the submatrix of $\Delta M$ containing the rows pertaining to users in group $g$.
      If the model is in the form $y = \alpha + X\beta_1 + W\beta_2 + (X \cdot W)\beta_3$ then $\Delta M = \begin{bmatrix}
      0 & 1 & 0 & W
      \end{bmatrix}$ and the column means of $\Delta M_g$ are
      $\frac{1}{|g|} 1_{|g|}^T \Delta M_g = \begin{bmatrix}
      0 & 1 & 0 & \bar{W}_g
      \end{bmatrix}$.
      This is a fast operation since it does not require manipulating the data and constructing counterfactual matrices. When fitting the OLS model, a model matrix, $M$, was already constructed which can be partitioned by $g$ and used to directly compute $\bar{W}_g$.

      The variance of the treatment effect is also computed very efficiently from the column means of $\Delta M$. No counterfactual model matrices are needed.
    inherits: ["Section 3, model matrix"]
    depends_on: ["Equation (1)", "Equation (2)", "Equation (3)", "Equation (4)"]
    readings: []
  - label: "Section 5.5, sorting"
    # arXiv:1910.01305v2, src/main.tex, lines 307-309
    kind: "result"
    source: "own"
    statement: |2
      From optimization 5.4, when computing $CATE(g)$ we need to be able to identify the relevant submatrix in $\Delta M$ to aggregate, which reduces to finding the row numbers in $M$ for users in $g$. When querying for multiple groups, the search for the users can be expensive. To optimize this we can sort the data according to the grouping variables $g_1, g_2, \ldots$, which will allow us to find relevant users for group $g$ quickly.

      By sorting we pay an upfront cost of $O(nlog(n))$. After the data has been sorted, users for a group $g$ are in consecutive rows. Using a single pass over the sorted data we identify the relevant submatrices of $\Delta M$ to aggregate for any group quickly. Suppose there are $G$ groups we wish to compute the CATE for. The cost with sorting is $O(nlog(n) + n)$. Without sorting, each group needs to scan the entire dataset to find relevant users and the complexity is $O(nG)$. When $G$ is sufficiently large, the gain from forming consecutive rows outweighs the cost of sorting.
    inherits: ["Section 3, model matrix"]
    depends_on: ["Section 5.4, aggregating without materializing"]
    readings: []
  - label: "YOCO Section 2, linear model and sandwich covariance"
    # arXiv:2102.11297v3, src/main_v2.tex, lines 180, 182-195
    kind: "assumption"
    source: "cited: arXiv:2102.11297v3 (Wong, Forsell, Lewis, Mao, and Wardrop), Section 2"
    statement: |2
      For the remainder of the paper, consider the setting in which there are $n$ observations consisting of vectors $\begin{pmatrix}\mathbf{y}_i^\top & \mathbf{m}_i^\top\end{pmatrix}$ where $\mathbf{y}_i$ is a length $o$ column vector of outcomes, and $\mathbf{m}_i$ is a length $p$ column vector of covariates. These observations are stacked into the outcome matrix, $\mathbf{y}\in\mathbb{R}^{n \times o}$, and the feature matrix, $\mathbf{M} \in \mathbb{R}^{n \times p}$. For the remainder of the text we focus on the case where $o=1$ and the outcome matrix $\mathbf{y}$ is simply a column vector, but the results trivially extend to the $o > 1$ case.
      We wish to estimate the linear model,
      \begin{align*}
          \mathbf{y} = \mathbf{M} \bm{\beta} + \bm{\varepsilon},
      \end{align*}
      where the first two moments of $\bm{\varepsilon}$ have the following structure:
      \begin{align*}
          \mathbb{E}[\bm{\varepsilon}|\mathbf{M}]&=0\text{, and}\\ \mathbb{E}[\bm{\varepsilon}\bm{\varepsilon}^\top|\mathbf{M}]&=\mathbf{\Omega}.
      \end{align*}
      Using ordinary least squares (OLS), the estimate of $\bm{\beta}$ and its covariance are
          \begin{align*}
              \hat{\bm{\beta}} &= (\mathbf{M}^\top \mathbf{M})^{-1} (\mathbf{M}^\top \mathbf{y}) \text{ and}\\
              \mathbb{V}(\hat{\bm{\beta}}) &= (\mathbf{M}^\top \mathbf{M})^{-1} (\mathbf{M}^\top \Omega \mathbf{M}) (\mathbf{M}^\top \mathbf{M})^{-1}.
          \end{align*}
    inherits: []
    depends_on: []
    readings: []
  - label: "YOCO Section 4, conditionally sufficient statistics"
    # arXiv:2102.11297v3, src/main_v2.tex, lines 238-248
    kind: "definition"
    source: "cited: arXiv:2102.11297v3 (Wong, Forsell, Lewis, Mao, and Wardrop), Section 4, Equation (1)"
    statement: |2
      GLMs model the parameters of an exponential distribution that condition on a vector of features. We extend the concept of sufficient statistics to conditionally sufficient statistics. Given a feature matrix $\mathbf{M}$, and a feature vector $\mathbf{m}^*$, $T(\mathbf{y} | \mathbf{m}^*) = \{\sum\limits_{i | \mathbf{m}_i = \mathbf{m}^*} y_i,\; \allowbreak
        \sum\limits_{i | \mathbf{m}_i = \mathbf{m}^*} y_i^2,\; \allowbreak
        \sum\limits_{i | \mathbf{m}_i = \mathbf{m}^*} 1\}$ are conditionally sufficient statistics.
      From $n$ data points, a linear model can be learned by first stacking unique feature vectors $\mathbf{\tilde{m}}_1^\top \ldots \mathbf{\tilde{m}}_G^\top$ into a feature matrix $\tilde{\mathbf{M}}$, and then stacking the sum, sum of squares, and counts for each distinct response vector into column vectors $\tilde{\mathbf{y}}'$, $\tilde{\mathbf{y}}''$, and $\tilde{\mathbf{n}}$.
      When data is stored in a database, we can accomplish this by grouping by the features and computing three aggregates.
      We can then estimate the weighted linear model:
      \begin{equation}
      \frac{\tilde{\mathbf{y}}'}{\tilde{\mathbf{n}}} = \tilde{\mathbf{M}} \bm{\beta} + \bm{\varepsilon}
      \label{eq:group_regression}
      \end{equation}
      with weights $\tilde{\mathbf{n}}$, and where $\frac{\tilde{\mathbf{y}}'}{\tilde{\mathbf{n}}}$ uses element-wise division. This compressed regression is equivalent to group regression and operates on $G$ compressed records instead of $n$ or $\dot{n}$, as illustrated with an example in Table~\ref{tab:compression}. Weighted least squares (WLS) coefficient estimates of this compressed model are mathematically equivalent and numerically identical to the OLS coefficients of the uncompressed model. The computational complexity for estimating least squares is linear in the number of compressed records, so the time to estimate the model can be significantly reduced using conditionally sufficient statistics.
    inherits: ["YOCO Section 2, linear model and sandwich covariance"]
    depends_on: []
    readings: []
  - label: "YOCO Section 5, bread"
    # arXiv:2102.11297v3, src/main_v2.tex, lines 356-358
    kind: "definition"
    source: "cited: arXiv:2102.11297v3 (Wong, Forsell, Lewis, Mao, and Wardrop), Section 5"
    statement: |2
      The ``bread'' of the sandwich can be computed from compressed records as
      $$\mathbf{\Pi}=(\mathbf{M}^\top \mathbf{M})^{-1} = (\tilde{\mathbf{M}}^\top \text{diag}(\tilde{\mathbf{n}}) \tilde{\mathbf{M}})^{-1}.$$
      As this is independent of $\mathbf{\Omega}$ we will only discuss compression strategies for computing the ``meat'' matrix, $\mathbf{\Xi}=\mathbf{M}^\top \Omega \mathbf{M}$, below.
    inherits: ["YOCO Section 2, linear model and sandwich covariance"]
    depends_on: ["YOCO Section 4, conditionally sufficient statistics"]
    readings: []
  - label: "YOCO Section 5.1, homoskedastic covariance"
    # arXiv:2102.11297v3, src/main_v2.tex, lines 363-379
    kind: "definition"
    source: "cited: arXiv:2102.11297v3 (Wong, Forsell, Lewis, Mao, and Wardrop), Section 5.1"
    statement: |2
      In the textbook OLS case where errors are assumed to be i.i.d., $\mathbf{\Omega} = \sigma^2 I_n$ and thus homoskedastic, which leads to
      \begin{align*}
          \mathbf{\Xi}_\text{OLS} &=\sigma^2 \mathbf{M}^\top \mathbf{M}\\
          &=\sigma^2\mathbf{\Pi}^{-1}.
      \end{align*}
      As $\mathbf{\Pi}$ is just the bread matrix we focus on estimating $\sigma^2$. Let $\hat{\mathbf{y}}=\mathbf{M}\hat{\bm{\beta}}$ be the fitted values and $\bm{e}=\mathbf{y}-\hat{\mathbf{y}}$ the residuals, the sample equivalent of $\bm{\varepsilon}$. The estimator for $\sigma^2$ can then be written as $\hat{\sigma}^2 = \frac{\sum\limits_i e_i^2}{n-p}$ where $\sum\limits_i e_i^2$ is commonly known as the residual sum of squares, RSS.

      The RSS can be partitioned into $G$ sums representing the RSS for the $G$ unique feature vectors, $\mathbf{\tilde{m}}_1^\top \ldots \mathbf{\tilde{m}}_G^\top$. The compression of $\mathbf{M}$ to $\tilde{\mathbf{M}}$ creates groups where features are identical within a group, so observations in a group have the same fitted outcome, $\hat{y}_{g, i} = \hat{y}_{g}\, \forall i \in g$. We can define $\hat{\tilde{\mathbf{y}}}=\tilde{\mathbf{M}}\hat{\bm{\beta}}$ and reduce the RSS to

      \begin{align*}
      RSS &= \sum\limits_{g = 1}^{G} \sum\limits_{i = 1}^{\tilde{n}_g} (y_{g, i}-\hat{y}_{g,i})^2 \\
        %&= \sum\limits_{g = 1}^{G} \big(\hat{y}_g^2 \tilde{n}_g - 2\hat{y}_{g} \bar{y}_g \tilde{n}_g + \sum\limits_{i = 1}^{\tilde{n}_g} y_{g, i}^2\big) \\
        &= \sum\limits_{g = 1}^{G} \left(\hat{\tilde{y}}_g^2 \tilde{n}_g - 2\hat{\tilde{y}}_{g} \sum\limits_{i = 1}^{\tilde{n}_g} y_{g,i} + \sum\limits_{i = 1}^{\tilde{n}_g} y_{g, i}^2\right) \\
        %&= \sum\limits_{g = 1}^{G} \left[(\hat{y}_g - \bar{y}_g)^2 \tilde{n}_g - \bar{y}_g^2 \tilde{n}_g + \sum\limits_{i = 1}^{\tilde{n}_g} y_{g, i}^2\right] \\
        &= \sum\limits_{g = 1}^{G} \left(\hat{\tilde{y}}_g^2 \tilde{n}_g - 2\hat{\tilde{y}}_{g} \tilde{y}'_g + \tilde{y}''_g\right) = \sum\limits_{g = 1}^{G} \widetilde{RSS}_g,
      \end{align*}
      an operation that only requires the sufficient statistics but can fully recover $\hat{\sigma}^2$.
    inherits: ["YOCO Section 2, linear model and sandwich covariance"]
    depends_on: ["YOCO Section 4, conditionally sufficient statistics", "YOCO Section 5, bread"]
    readings: []
  - label: "YOCO Section 5.2, heteroskedasticity-consistent covariance"
    # arXiv:2102.11297v3, src/main_v2.tex, lines 383-390
    kind: "definition"
    source: "cited: arXiv:2102.11297v3 (Wong, Forsell, Lewis, Mao, and Wardrop), Section 5.2"
    statement: |2
      Heteroskedasticity-consistent covariances are needed when errors are assumed to be i.i.d. only when conditioning on the features. This gives us the following structure of the covariance matrix and its standard Eicker-Huber-White (EHW) \citep{eicker1967heteroskedasticity,huber1967heteroskedasticity,white1980heteroskedasticity} estimator:
      \begin{align*}
          \mathbf{\Xi}_\text{EHW} &=\mathbf{M}^\top \text{diag}(\bm{\sigma}^2) \mathbf{M},\\
          \hat{\mathbf{\Xi}}_\text{EHW} &= \mathbf{M}^\top\text{diag}\left(\mathbf{e}^2\right)\mathbf{M}\\
          &= \tilde{\mathbf{M}}^\top\text{diag}\left(\tilde{\mathbf{e}}''\right)\tilde{\mathbf{M}},
      \end{align*}
      where $\tilde{\mathbf{e}}''$ stacks the residual sum of squares for each group,
      $\widetilde{RSS}_g$, described above.
    inherits: ["YOCO Section 2, linear model and sandwich covariance"]
    depends_on: ["YOCO Section 4, conditionally sufficient statistics", "YOCO Section 5, bread", "YOCO Section 5.1, homoskedastic covariance"]
    readings: []
  - label: "YOCO Section 7.1, multiple outcomes"
    # arXiv:2102.11297v3, src/main_v2.tex, lines 747-748
    kind: "definition"
    source: "cited: arXiv:2102.11297v3 (Wong, Forsell, Lewis, Mao, and Wardrop), Section 7.1"
    statement: |2
      Consider the multiple outcome variables case where $o > 1$. We observe $\begin{pmatrix}\mathbf{y}_i^\top & \mathbf{m}_i^\top\end{pmatrix}$ where $\mathbf{y}_i^\top$ is a row vector of outcomes for each observation. We can compress as above, keeping track of sufficient statistics per outcome variable. Finally, $\hat{\bm{\beta}} \in \mathbb{R}^{p \times o}$ can be estimated simultaneously for multiple outcome variables by horizontally concatenating $\tilde{\mathbf{y}}'$ from each outcome and estimating the model
      $\frac{\tilde{\mathbf{y}}'}{\tilde{\mathbf{n}}} = \tilde{\mathbf{M}} \hat{\bm{\beta}} + \bm{\varepsilon}.$
    inherits: ["YOCO Section 2, linear model and sandwich covariance"]
    depends_on: ["YOCO Section 4, conditionally sufficient statistics"]
    readings: []
symbols:
  - name: "\\E[c]{v}"
    meaning: "E[v | c]. The optional argument is the condition."
  - name: "\\Cov[a]{b}"
    meaning: "Cov(b, a); without the optional argument, \\Cov{b} is the covariance matrix Cov(b)."
  - name: "n"
    meaning: "Number of observations (rows of M). Section 2.1 calls them users; Section 3.3 has several rows per user."
  - name: "1_n^T"
    meaning: "A row vector of n ones."
  - name: "W"
    meaning: "Covariates other than treatment in 1910.01305. In YOCO, W is a weight matrix and W_C the cluster indicator matrix."
  - name: "tilde y', tilde y'', tilde n"
    meaning: "YOCO's group sums of y, group sums of y^2, and group counts. The primes are not transposes."
```

## Setting as formalized

- **Regression.** Observations `ι`, features `M : Matrix ι κ ℝ`, outcomes `y : ι → ℝ`.
  `olsCoef M y = (MᵀM)⁻¹ Mᵀy` uses Mathlib's total inverse, so statements about it need no rank
  hypothesis; `NormalEq M y β` is `MᵀM β = Mᵀy`. `covHomo` is `RSS/(n − p) · (MᵀM)⁻¹`, `covEHW`
  is the HC0 sandwich, and `meatNW` is the cluster-robust meat. The covariance results hold for
  any coefficient vector `β`, not only the fitted one.
- **Compression.** `IsCompression M grp Mt` says row `i` of `M` is row `grp i` of `Mt`.
  `gsum grp a g` is the sum of `a` over group `g`; `gcount`, `gmean` are the counts and means.
  YOCO groups by distinct feature rows. Nothing needs the rows of `Mt` to be distinct, so any
  grouping with constant features works, including grouping by features and cluster.
- **Two-sample regression.** Treatment is `z : ι → Bool`, and the arms are the two groups of the
  compression `grp = z` with `Mt2 = [[1, 0], [1, 1]]`. `n_T = gcount z true`. Both arms nonempty
  is the hypothesis `0 < gcount z b`.
- **Counterfactual scoring.** `deltaM`, `deltaScore` (the paper's `Δŷ`), `sel g` (the paper's
  `S`), `cateHat`, `ateHat`, and `colMeans ΔM g = Sᵀ ΔM` are stated for any feature index `κ`.
  The two worked models take a block `W : Matrix ι q ℝ` of covariates: `addM x W = [1 x W]` and
  `intM x W = [1 x W x·W]`. The variance that Section 3.1 displays has one covariate, and
  `Var_ateHat_int` is stated for that case; `Var_cateHat_int` is the version for a block.
- **Conditional means.** In `Population.lean` the treatment is a random `X : Ω → Bool` on any
  probability space, `armMean μ X y b` is `E[y | X = b]` (the mean under `μ` conditioned on that
  event), and `popATE` is the difference between arms.
- **Variance.** `β̂` is a random vector on any probability space, with finite second moments,
  `covMat μ b` is its covariance matrix, and `teVar K Σ = K Σ Kᵀ`. The paper applies Eq. (4) with an
  estimated covariance; then it is a definition.

## Results: Wong, Lewis & Wardrop (2019)

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| §2.1 Claim | `ATE = E[y given X = 1] − E[y given X = 0] = β₁` | correct with `E[ε given X] = 0` | `ate_simple`, `score_diff_twoSample` |
| §2.1 Claim | `β̂₁ = Cov(x, y)/Var(x)` is the difference in means | correct; needs both arms nonempty | `slopeOLS_eq_diffMeans`, `olsCoef_twoSample` |
| §2.1 Claim | inference reduces to the two-sample t-test | correct for the pooled test; not proved in the paper (finding W2) | `rss_twoSample`, `covHomo_twoSample`, `tStat_twoSample` |
| §2.2 | OLS consistency under exogeneity | not formalized (asymptotic, cited) | none |
| Eq. (1) | `ΔM = M^Treatment − M^Control` | definition | `deltaM` |
| Eq. (2) | `Δŷ = ΔM β̂` | correct | `deltaScore_eq_sub` |
| Eq. (3) | `ATÊ = n⁻¹ 1ᵀ Δŷ` | correct | `ateHat_eq_colMeans` |
| Eq. (4) | `Var(ATÊ) = K Cov(β̂) Kᵀ` | correct for fixed `ΔM` (finding W3) | `Var_dot`, `Var_ateHat`, `E_dot`, `E_cateHat` |
| §3 | additive model: `ATE = β₁` | correct with `E[ε given X] = 0` and `W` independent of `X` | `armMean_add`, `ate_add` |
| §3 | additive model: `ATÊ = β̂₁`, `Var = Var(β̂₁)` | correct | `deltaM_add`, `ateHat_add`, `cateHat_add`, `Var_ateHat_add` |
| §3.1 | interaction model: `ΔM = [0 1 0 W]`, `ATÊ = β̂₁ + w̄ β̂₃` | correct | `deltaM_int`, `ateHat_int` |
| §3.1 | variance in the interaction model | cross term wrong (finding W1) | `teVar_int`, `Var_ateHat_int`, `Var_cateHat_int`, `printedVarInt_eq_iff`, `printed_var_counterexample` |
| §3.1 | `CATÊ(g) = Sᵀ Δŷ`, its variance, ATE as the CATE of all users | correct | `cateHat_eq_gavg`, `Var_cateHat`, `ateHat_eq_cateHat_univ`, `cateHat_int` |
| §3.2 | HC-robust covariances change the variance, not the estimate | correct: shown on one dataset, and worked for the two-sample regression | `hc_changes_covariance`, `covEHW_twoSample` |
| §3.3 | clustered covariances change only `Cov(β̂)` | not formalized here (finding W4); see YOCO §5.3 | none |
| §5.1 | multiresponse regression | correct | `olsCoefMulti_col`, `residMulti_col`, `covHomo_col` |
| §5.2 | sparse `MᵀM` costs `(n·s)p²` | not formalized (cost model) | none |
| §5.3 | compress to `n`, `∑y`, `∑y²` per distinct row | correct (cites an unpublished 2019 predecessor of YOCO) | `normalEq_iff_wNormalEq`, `olsCoef_eq_wlsCoef`, `covHomo_compress`, `covEHW_compress`, `olsCoefMulti_compress` |
| §5.4 | aggregate from the column means of `ΔM` | correct, for any `ΔM` | `cateHat_eq_colMeans`, `colMeans_apply`, `colMeans_add`, `colMeans_int` |
| §5.5 | sorting costs `O(n log n + n)` against `O(nG)` | not formalized (remark) | none |

## Findings: Wong, Lewis & Wardrop (2019)

### W1. The interaction-model variance (minor)

Section 3.1: "The `ATÊ` and its variance are now
`Var(ATÊ) = Var(β̂₁) + (n⁻¹∑wᵢ)² Var(β̂₃) + 2 (n⁻¹∑wᵢ)² Cov(β̂₁, β̂₃)`." The estimate is
`β̂₁ + w̄ β̂₃` (`ateHat_int`), so the variance is
`Var(β̂₁) + w̄² Var(β̂₃) + 2 w̄ Cov(β̂₁, β̂₃)` (`Var_ateHat_int`, and `teVar_int` for the
quadratic form; `Var_cateHat_int` is the version for a block of covariates and any group). The printed cross term has `w̄²` where `w̄` belongs.

The two expressions agree exactly when `w̄ = 0`, `w̄ = 1`, or the covariance is zero
(`printedVarInt_eq_iff`). Otherwise the printed one is wrong in either direction, and it can be
negative: on a fair coin with `β̂₁ = ±1`, `β̂₃ = −β̂₁`, and `w̄ = 2`, the estimate `−β̂₁` has
variance `1` and the printed expression is `1 + 4 − 8 = −3` (`printed_var_counterexample`). A
mean `w̄ = 2` arises in a model of full rank from, for example, values `1` and `3` in both arms. On
random fitted interaction models the printed value differs from `K Σ̂ Kᵀ` for every group tried
(`test_interaction_model`).

Severity minor. It is a transposed exponent in an illustrative display. The paper's recommended
computation is `K Cov(β̂) Kᵀ` with `K = [0 1 0 w̄]`, which is right, and the text goes on to
say that the general form spares developers from combining coefficients and covariances by
hand. The sentence also
announces "the `ATÊ` and its variance" and displays only the variance; the estimate follows a few
lines later. Verified in Lean and Python.

### W2. What the Claim's proof covers (remark)

The Claim has three parts: `ATE = β₁` in the model `y = α + Xβ₁ + ε`, the OLS slope is the
difference in means, and "inference on the hypothesis `H₀: β₁ = 0` reduces to the two-sample
t-test". The proof establishes the second part, and its algebra is right
(`slopeOLS_eq_diffMeans` follows the paper's own route through `Cov(x, y)/Var(x)`). It needs
`n_T, n_C > 0`, which the paper leaves implicit. The first part needs `E[ε | X] = 0`, which
randomization supplies, and with it I prove it (`ate_simple`). "Mean-zero random error" alone is not
enough: with `ε = X − E[X]` the difference in conditional means is `β₁ + 1` (exact computation,
`test_population_ate`).

The third part is asserted without proof. I prove it for the homoskedastic OLS covariance: the
fitted values are the arm means, so the residual sum of squares is the within-arm sum of squares
(`rss_twoSample`), the `(1,1)` entry of `σ̂²(MᵀM)⁻¹` is `s_p²(1/n_T + 1/n_C)` with
`s_p² = (SS_T + SS_C)/(n − 2)` (`covHomo_twoSample`), and the t-statistics coincide
(`tStat_twoSample`). This is the statistic of Student's equal-variance test. That
its null distribution is `t` on `n − 2` degrees of freedom needs normal errors, and is not in
this Lean.

Welch's unequal-variance test is the other common two-sample t-test, and the Claim does not say
which is meant. The regression reproduces an unequal-variance statistic only with a robust covariance: with HC0 the
variance of `β̂₁` is `SS_T/n_T² + SS_C/n_C²` (`covEHW_twoSample`), which is Welch's
`s_T²/n_T + s_C²/n_C` with divisors `n_g` in place of `n_g − 1`. The Python test checks that the
HC2 variant gives Welch's variance exactly (`test_claim_two_sample`); that fact is standard and is
not in Lean. Welch's degrees of freedom are a separate approximation that the regression does not
supply.

### W3. Eq. (4) holds for a fixed `ΔM` (remark)

`Var(K β̂) = K Cov(β̂) Kᵀ` is exact when `K` is not random (`Var_dot`). In the additive model
`K = [0 1 0]` is a constant. In the interaction model `K = [0 1 0 w̄]` contains the sample mean of
the covariate, so the formula is the variance given the covariates, the variance of the estimate
of the sample average effect `β₁ + w̄ β₃`. As an estimate of `β₁ + E[W] β₃` it omits the
variability of `w̄`. The paper does not say which estimand it has in mind. By the law of total
variance, when `β̂` is conditionally unbiased, the unconditional variance is
`E[K Cov(β̂ | W) Kᵀ] + β₃² Var(w̄)`, and `Var(w̄) = Var(W)/n` for iid covariates. This is a hand
derivation, confirmed on one exactly enumerated example (`test_unconditional_variance`), and is not
in Lean.

### W4. User fixed effects and treatment (remark)

Section 3.3's leading example has user fixed effects `αᵢ` and a treatment `X_{i,t}`, and says "the
point estimate of the ATE can still be computed". If treatment is constant within user, as in the
experiment of Section 2.1 with no pre-period rows, `X` is a sum of user dummies. Moving `β₁` by `c`
and the effects of the treated users by `−c` leaves every fitted value unchanged, so neither `β₁`
nor the ATE is identified. With treatment that varies within some user (pre-period data or a
crossover) the coefficient is identified. The paper writes `X_{i,t}` and does not say which case it
means, so this is a caveat and not an error. Derived by hand; `test_user_fixed_effects_rank` checks
by exact computation that four users over two periods give a design one short of full rank, and full
rank once one user switches. Not in Lean.

### Smaller points

- Section 2.2: "`X` is randomized so it is uncorrelated with all possible variables" is true of
  pre-treatment variables. A covariate measured after assignment can be correlated with `X`. The
  displayed exogeneity condition `E[Wᵢᵀε | W₁, W₂, …] = 0` is also loosely written.
- Section 3.1 writes `CATÊ(g) = Sᵀ Δy` for `Sᵀ Δŷ`.
- Section 3.3 writes `ATÊ = n⁻¹ ∑ᵢ ∑ₜ (…)` for panel data. With `n` the number of users this is a
  sum over periods, not a mean. It agrees with the general form if `n` is the number of rows.
- Section 5.4 says the shortcut applies "for 0-1 treatment variables". `cateHat_eq_colMeans`
  holds for any `ΔM`. What the binary case adds is that the column means of `ΔM` are known
  without building `ΔM`.
- The optimized checklist (Section 5) fits on compressed rows and then takes "the column means of
  `ΔM`". Over compressed rows these must be weighted by the counts: four users with
  `(x, w) = (0,0), (1,0), (0,0), (1,1)` have `w̄ = 1/4`, and the plain mean over the three distinct
  rows is `1/3` (exact computation). The text can be read as meaning the uncompressed `M`. CATE groups
  that `M` does not determine must also be part of the compression key.
- Section 5.2's count `(n·s)p²` needs `s` to be the share of nonzero entries. "Sparsity rate" often
  means the share of zeros. From reading only.
- Section 5.5: after sorting by `(g₁, g₂, …)`, only the joint cells and the groups defined by the
  leading variables are consecutive. A group defined by `g₂` alone is not (exact computation).
- Section 5.5 compares `O(n log n + n)` with `O(nG)`. A single hashing pass groups the rows in
  `O(n)`, so sorting is one good choice, not the only one. Not formalized.

## Results: Wong et al. (2021), YOCO

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| §4, Eq. (1) | WLS of group means with weights `ñ` gives the OLS coefficients | correct, with no rank condition | `sum_mul_comp`, `moment_compress`, `normalEq_iff_wNormalEq`, `olsCoef_eq_wlsCoef`, `normalEq_olsCoef` |
| §4 | the covariance from WLS on group means is not the OLS covariance | correct (example) | Python `test_yoco_group_regression_variance_is_lossy` |
| §5 | bread: `MᵀM = M̃ᵀ diag(ñ) M̃` | correct | `gram_compress`, `bread_compress` |
| §5.1 | `RSS = ∑_g (ŷ_g² ñ_g − 2 ŷ_g ỹ'_g + ỹ''_g)`, homoskedastic covariance | correct, for any `β` | `gsum_wsq_resid`, `rss_compress`, `card_eq_sum_count`, `covHomo_compress` |
| §5.2 | EHW meat `Mᵀ diag(e²) M = M̃ᵀ diag(ẽ'') M̃` | correct, for any `β` | `meatEHW_compress`, `covEHW_compress` |
| §5.3 | cluster-robust meat `= ∑_c M_cᵀ e_c e_cᵀ M_c` | correct | `meatNW_eq_score`, `clusterScore_apply`, `meatNW_apply` |
| §5.3 | homoskedastic and EHW are the case `n = C` | EHW only (finding Y3) | `meatNW_id` |
| §5.3.1 | within-cluster compression with `ẽ' = ỹ' − ñ ⊙ M̃β̂` | correct | `gsum_resid`, `clusterScore_within_compress`, `meatNW_within_compress` |
| §5.3.2 | between-cluster compression with sums of outer products | correct | `meatNW_between_group` |
| §5.3.3 | `Π`, `β̂`, and the meat from `K¹_c`, `K²_c` | correct | `sum_K1`, `sum_K2`, `K2_sub_K1`, `meatNW_static` |
| §5.3.3 | blocks of `K¹_c`, `K¹_c β̂`, `K²_c` with static features | top blocks correct; row 3 of `K¹_c β̂` lacks a transpose (finding Y2); lower blocks not in Lean | `K1_inl_inl`, `K1_inl_inr`, `fitted_static`, `K1_mulVec_inl`, `K2_inl` |
| §5.3.3 | balanced panel `∑_c K¹_c` | `(1,2)` and `(1,3)` blocks misprinted (finding Y2) | `panel_gram_inl_inr`, `panel_gram_inr_inr`, `kron_gram` |
| App. A | Kronecker reductions | items on `M₃ᵀM₃` and `M₃ᵀ diag(y) W_C` proved; the `Matrix`/`Vec` reshapes are not in Lean; item 2 is misprinted (smaller points) | `kron_gram`, `kron_score` |
| §6 | binning keeps the treatment-effect estimator consistent | not formalized (asymptotic, informal) | none |
| §7.1 | several outcomes | correct | `olsCoefMulti_compress` |
| §7.2 | weighted statistics: coefficients, `WSS`, EHW meat with `w²` | identities correct; the `w²` meat does not cover frequency weights (finding Y4) | `wGram_compress`, `wlsCoef_compress`, `wss_compress`, `meatEHWw_compress`, `meatEHW_replicate`, `freq_weight_counterexample` |
| §7.3 | logistic log-likelihood from `(ỹ', ñ)` | correct, for any real `y` | `logLikelihood_compress` |
| §7.3 | logistic covariance | printed formula is the information (finding Y1) | `logitInfo_compress`, `logit_printed_counterexample` |

## Findings: Wong et al. (2021), YOCO

### Y1. The logistic covariance (minor)

Section 7.3: "The covariance matrix of the logistic regression parameters is
`V(β̂) = M̃ᵀ W^LR M̃`, where `W^LR` is a diagonal matrix with g-th diagonal entry equal to
`s⁻¹(m̃_gᵀβ)(1 − s⁻¹(m̃_gᵀβ)) ñ_g`." Two slips.

- `M̃ᵀ W M̃` with `W_gg = s_g(1 − s_g) ñ_g` is the Fisher information, and the covariance estimate
  is its inverse. `logitInfo_compress` proves that the full-data information
  `∑ᵢ sᵢ(1 − sᵢ) mᵢmᵢᵀ` equals this compressed matrix, so the compression claim itself is right.
  `logit_printed_counterexample` is the smallest case: intercept only, eight observations,
  `β = 0`. The printed matrix is `2`; the variance of the fitted logit is `1/2`.
- `s⁻¹` has no reading that works. The inverse function of `s` is the logit, which is undefined
  at a linear predictor outside `(0, 1)`. The reciprocal `1/s` exceeds one, so `1 − 1/s` is
  negative. The weight is `s(1 − s)`.

Severity minor: a reader who codes the display gets standard errors that grow with the sample
size. Verified in Lean (information identity and the counterexample) and Python. The `s⁻¹` reading is argued in prose only: the Lean `logitPrintedCov` already uses `s`, so the counterexample shows only that the information is not the covariance.

### Y2. The balanced-panel `(1,2)` and `(1,3)` blocks (nit)

Section 5.3.3 gives the `(1,2)` block of `∑_c K¹_c` as `(1_Cᵀ M̃₁)(M̃₂ᵀ 1_C)`. `M̃₂` has `T`
rows, so `M̃₂ᵀ 1_C` needs `T = C`, and the product of a `1 × p₁` row and a `p₂ × 1` column is not
a `p₁ × p₂` block. The block is the outer product `(M̃₁ᵀ 1_C)(1_Tᵀ M̃₂)`
(`panel_gram_inl_inr`); the transposes and the subscript of the second ones vector are
misplaced. The `(2,2)` block `C · M̃₂ᵀM̃₂` and the `(3,3)` block
`(M̃₁ᵀM̃₁) ⊗ (M̃₂ᵀM̃₂)` are right (`panel_gram_inr_inr`, `kron_gram`).

The `(1,3)` block is printed `M̃₁ᵀ([1_Tᵀ(M̃₁,c ⊗ M̃₂)])ᵀ`. The bracket stacks `C` rows of length
`p₁p₂`, as a comment in the source also says ("these stack vertically"), so it conforms with `M̃₁ᵀ`
without the outer transpose: the block is `M̃₁ᵀ[1_Tᵀ(M̃₁,c ⊗ M̃₂)]`. An earlier version of this note
called the printed block correct; that was wrong. Row 3 of `[K¹_c β̂]` has the opposite slip: the same
bracket multiplies `diag(M̃₁β̂₁)` and needs a transpose there. The `(2,3)` block is right as printed.
These statements rest on exact computation (`test_yoco_panel_transposes`) and are not in Lean. The
`(1,2)`, `(2,2)`, and `(3,3)` blocks are verified in Lean and Python.

### Y3. `n = C` gives EHW, not the homoskedastic estimate (remark)

"Homoskedastic and heteroskedasticity-consistent covariances are special cases of cluster robust
covariances where `n = C`." As a statement about `Ω` it is right: a diagonal matrix is block
diagonal with blocks of size one. As a statement about estimators it holds for EHW only. With
one observation per cluster the cluster-robust meat is `Mᵀ diag(e²) M` (`meatNW_id`), which
differs from `σ̂² MᵀM` in general (`test_yoco_cluster_within`).

### Y4. Frequency weights in the Section 7.2 sandwich (remark)

Section 7.2 begins: "Other than frequency weights, a regression problem may have analytic weights,
probability weights, or importance weights. Without loss of generality, we denote these types of
weights as `w`." For those weights the EHW meat is `∑ wᵢ² eᵢ² mᵢmᵢᵀ`, as printed
(`meatEHWw_compress`). The section then brings frequency weights in, "With the exception when `w`
are frequency weights, `σ̂²` should be `WSS/(∑ᵢ wᵢ − p)`", and prints the meat right after with no
matching exception. A frequency weight stands for `wᵢ` equal observations, and the EHW meat of those
observations is `∑ wᵢ eᵢ² mᵢmᵢᵀ` (`meatEHW_replicate`). Intercept only, with `y = 0, 2` and weights
`2, 2`, the `w²` meat gives variance `1/2`, and the four observations give `1/4`
(`freq_weight_counterexample`). YOCO's Section 3.3 has the right form for frequency weights,
`√W Ω̇ √W`.

I grade this a remark because the section's own definition of `w` leaves frequency weights out; what
is missing is a second exception. The re-derivation review proposed minor. Verified in Lean and
Python.

### Smaller points

- Appendix A item 2 reduces to `(M̃₂ᵀM̃₂) Matrix(β̂₃, p₂, p₁) M̃₁`, which does not conform; the last
  factor is `M̃₁ᵀ`, as in Section 5.3.3. In that section's `[K²_c]`, `Vec(M̃₂ᵀ y_c M̃₁,cᵀ)` should be
  `Vec(M̃₂ᵀ y_c M̃₁,c)`, since `M̃₁,c` is a row. Both by exact computation
  (`test_yoco_panel_transposes`).
- Section 5.3.3's list of what to compute "in addition to `M̃₁` and `ỹ'`" leaves out the cluster
  counts `ñ`, which `K¹_c` uses. Section 4 stacks the statistics "for each distinct response vector",
  meaning feature vector. From reading only.
- Section 5.3.3 writes `Π = ([K¹_c] I_{pC×p})⁻¹`; the multiplier is `1_C ⊗ I_p`. The third term of
  the expanded meat drops the brackets and the subscript, `(K¹β̂ [K²_c]ᵀ)ᵀ`.
- Section 5.3.2's efficiency condition `G¹ ≤ C/(T + 2)` follows from counting
  `G¹T + G¹(T² + T) ≤ CT`. Checked by hand.
- The identities for `RSS`, the EHW meat, and the cluster meats hold for every `β`, so they also
  serve for restricted or iterated fits. The paper states them at `β̂`.

## Not formalized

- **Asymptotics.** Consistency of OLS (1910.01305 §2.2) and consistency after binning
  (2102.11297 §6). Both are cited or argued informally, and neither is a new result.
- **Cost models.** Sparse operation counts, sorting costs, compression rates, and benchmarks.
- **Reshaping identities.** The `(1,3)` and `(2,3)` blocks of `∑_c K¹_c`, the lower blocks of `[K¹_c β̂]` and the `Matrix(·)`/`Vec(·)` forms in
  YOCO §5.3.3 and Appendix A items 2 and 3. They restate `K¹_c β̂` and `K²_c`, whose defining
  identities (`K2_sub_K1`, `meatNW_static`) are proved; the reshaped forms would need a fixed
  vectorization convention that the paper does not pin down.
- **The unconditional variance** of the interaction-model ATE (finding W3), and the
  non-identification under user fixed effects (finding W4).
- **The null distribution of the t-statistic** (finding W2).
- **Welch's test.** The HC2 equivalence and the Welch-Satterthwaite degrees of freedom.

## Assumption ledger

Hypotheses the Lean carries that the paper does not state, or leaves implicit.

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| §2.1 Claim, `claim_ate`; §3, `sec_3_arm`, `sec_3_pop` | `E[ε given X] = 0` | the conditional means include the error's | "mean-zero random error" in the paper; supplied by randomization |
| same | `X` measurable, `ε` (and `W`) integrable, each arm of positive probability | the conditional means must exist | regularity |
| §3, `sec_3_arm`, `sec_3_pop` | `W` independent of `X` | the display replaces `E[W given X]` by `E[W]` | the paper calls `W` exogenous and `X` randomized |
| §2.1 Claim, estimate and inference | `n_T > 0` and `n_C > 0` | division by the arm sizes | implicit in the paper |
| §2.1 Claim, `claim_se`, `claim_tstat` | none beyond both arms nonempty | with `n = 2` or `s_p² = 0` both sides divide by zero and are `0` in Lean | meaningful only for `n > 2` and `s_p² > 0` |
| Eq. (4), §3.1 variances | `ΔM` (so `K`) is not random | finding W3 | not said in the paper |
| Eq. (4), §3.1 variances | `β̂` has finite second moments | the variances must exist | regularity |
| §3, §3.1, §5.4 worked models | the set of users, or the group `g`, is nonempty | the average divides by its size | regularity |
| §3.1, `sec_3_1_var` | one covariate | the paper's display has one; `Var_cateHat_int` has a block | as displayed |
| §5.3, `sec_5_3_coef` | none; with `MᵀM` singular both sides are `0` | Mathlib's inverse is total | OLS estimates only when `MᵀM` is invertible; `sec_5_3_normal` has no such caveat |

## Upstream search

Runs of `scripts/find-upstream.py`; logs in `~/data/experiment-lib/logs/upstream-search/`:
`2026-12-24-wlw-review.txt` and `2026-12-24-wlw-review-compress.txt` (the reviewer), and
`2026-12-24-wlw-fixes.txt`.

- **Present:**
  - The variance of a linear combination: Mathlib `covariance_fun_sum_fun_sum` and `covariance_self`
    (`Probability/Moments/Covariance.lean`, `Variance.lean`), used for `Var_dot`. It replaces
    Causalean's `FiniteDesign.Var_linear_comb`, which covers finite probability spaces only.
  - The conditional expectation of an independent variable: Mathlib `condExp_indep_eq`
    (`Probability/ConditionalExpectation.lean`), used for `armMean_add`.
  - The pooled variance and two-sample t-statistic: PaperLib `pooledSampleVar` and
    `twoSampleTStatistic` (`Statistics/TwoSampleTest/PooledVariance.lean`). `TwoSample.lean` has its
    own `pooledVar` and `tStatPooled`, because PaperLib takes the arms as two separately indexed
    samples and the regression has one sample split by `z`. No bridge lemma is proved.
  - The HC0 sandwich: PaperLib `hcCovMatrix 0` (`Statistics/LinearModel/RobustVariance.lean`).
    `covEHW` is the same matrix at any coefficient vector, which the compression identities need;
    PaperLib's is at the OLS estimate. No bridge lemma is proved.
  - The OLS estimate: PaperLib `multipleOlsEstimate` (`Statistics/LinearModel/MultipleOLS.lean`),
    used as `olsCoef`.
- **Partial:**
  - Simple regression: PaperLib `olsSlope` and `olsSlopeSE` (`Statistics/LinearModel/SimpleOLS.lean`)
    have no statement for a binary regressor, which is what the Claim is about.
  - Weighted least squares: PaperLib `LinearAlgebra/Matrix/WeightedLeastSquares.lean` works with the
    objective and has no compression by groups.
  - Regression on groups: TauCeti `Statistics/LinearModel/OneWay.lean` decomposes sums of squares for
    a one-way layout, without general features or covariances.
- **Absent:**
  - Compression of a regression to group statistics (terms `grouped data|group means regression`,
    `frequency weights`, `conditionally sufficient`, `aggregated? data`,
    `replicat(ed|ion) weights|f-weights`; logs `wlw-review-compress` and `wlw-fixes`).
  - The cluster-robust covariance (terms `cluster.?robust`, `clustered (covariance|standard errors)`,
    and `Liang.?Zeger`, run as one pattern; the one PaperLib hit is about Rayleigh-Ritz eigenvalue bounds; log `wlw-fixes`).

## Statement grades

Graded by `docs/proof-check-guide.md`, section 2. A fresh-context reviewer graded the aliases on
2026-12-24. The grades and back-translations changed after that review were written by the agent
that changed the Lean. A second reader then graded them from the Lean on 2026-12-24 and agreed
with every grade. They are: `claim_ate`, `claim_score`,
`eq_4_dot`, `eq_4`, the four Section 3 aliases, the Section 3.1 aliases other than `sec_3_1_var_quad`,
`sec_3_1_var_iff`, `sec_3_1_cate`, and `sec_3_1_ate_is_cate`, both Section 3.2 aliases,
`sec_5_4_add`, and `sec_5_4_int`.

```yaml
- alias: "claim_slope"
  label: "Section 2.1, Claim"
  grade: "regularity"
  back_translation: |
    Setting: finite set of units i (n = |units|), z_i in {T,C}, x_i = 1[z_i = T], real outcomes
    y_i; n_b = number of units in arm b, ybar_b = (sum of y in arm b)/n_b (0 if the arm is
    empty), SS_b = sum over arm b of (y_i - ybar_b)^2. M = the n x 2 matrix with rows (1, x_i).
    If n_T > 0 and n_C > 0 then [(1/n) sum x_i y_i - xbar ybar] / [(1/n) sum x_i^2 - xbar^2] =
    ybar_T - ybar_C.
- alias: "claim_coef"
  label: "Section 2.1, Claim"
  grade: "regularity"
  back_translation: |
    Setting: finite set of units i (n = |units|), z_i in {T,C}, x_i = 1[z_i = T], real outcomes
    y_i; n_b = number of units in arm b, ybar_b = (sum of y in arm b)/n_b (0 if the arm is
    empty), SS_b = sum over arm b of (y_i - ybar_b)^2. M = the n x 2 matrix with rows (1, x_i).
    If n_T > 0 and n_C > 0 then (M'M)^-1 M'y = (ybar_C, ybar_T - ybar_C).
- alias: "claim_ate"
  label: "Section 2.1, Claim"
  grade: "regularity"
  back_translation: |
    (Omega, P) is any probability space, X: Omega -> {0,1} is measurable with both values of
    positive probability, eps is integrable with E[eps | X] = 0 almost surely, and E[y | X = b]
    is the mean of y under P conditioned on the event X = b. For all real alpha and beta_1, with
    y = alpha + X beta_1 + eps: E[y | X = 1] - E[y | X = 0] = beta_1.
- alias: "claim_score"
  label: "Section 2.1, Claim"
  grade: "side result"
  back_translation: |
    For every beta = (beta_0, beta_1) in R^2, with the two-row matrix whose row for C is (1,0)
    and for T is (1,1): (row_T . beta) - (row_C . beta) = beta_1.
- alias: "claim_rss"
  label: "Section 2.1, Claim"
  grade: "side result"
  back_translation: |
    Setting: finite set of units i (n = |units|), z_i in {T,C}, x_i = 1[z_i = T], real outcomes
    y_i; n_b = number of units in arm b, ybar_b = (sum of y in arm b)/n_b (0 if the arm is
    empty), SS_b = sum over arm b of (y_i - ybar_b)^2. M = the n x 2 matrix with rows (1, x_i).
    For every z and y (no arm need be nonempty): with b = (ybar_C, ybar_T - ybar_C), sum_i (y_i
    - (M b)_i)^2 = SS_T + SS_C.
- alias: "claim_se"
  label: "Section 2.1, Claim"
  grade: "regularity"
  back_translation: |
    Setting: finite set of units i (n = |units|), z_i in {T,C}, x_i = 1[z_i = T], real outcomes
    y_i; n_b = number of units in arm b, ybar_b = (sum of y in arm b)/n_b (0 if the arm is
    empty), SS_b = sum over arm b of (y_i - ybar_b)^2. M = the n x 2 matrix with rows (1, x_i).
    If n_T > 0 and n_C > 0 then, with b = (ybar_C, ybar_T - ybar_C), the (1,1) (slope) entry of
    [sum_i (y_i - (Mb)_i)^2 / (n - 2)] (M'M)^-1 equals [(SS_T + SS_C)/(n_T + n_C - 2)] (1/n_T +
    1/n_C).
- alias: "claim_tstat"
  label: "Section 2.1, Claim"
  grade: "regularity"
  back_translation: |
    Setting: finite set of units i (n = |units|), z_i in {T,C}, x_i = 1[z_i = T], real outcomes
    y_i; n_b = number of units in arm b, ybar_b = (sum of y in arm b)/n_b (0 if the arm is
    empty), SS_b = sum over arm b of (y_i - ybar_b)^2. M = the n x 2 matrix with rows (1, x_i).
    If n_T > 0 and n_C > 0 then bhat_1 / sqrt(V_11) = (ybar_T - ybar_C) / sqrt(s_p^2 (1/n_T +
    1/n_C)), where bhat = (M'M)^-1 M'y, V = [RSS(bhat)/(n-2)] (M'M)^-1, and s_p^2 = (SS_T +
    SS_C)/(n - 2).
- alias: "eq_1"
  label: "Equation (1)"
  grade: "matched"
  back_translation: |
    Definition, not a proposition: ΔM := Mtr - Mco for two arbitrary real units-by-features
    matrices.
- alias: "eq_2"
  label: "Equation (2)"
  grade: "matched"
  back_translation: |
    For all real matrices Mtr, Mco (units x features) and vectors beta: (Mtr - Mco) beta = Mtr
    beta - Mco beta.
- alias: "eq_3"
  label: "Equation (3)"
  grade: "matched"
  back_translation: |
    ΔM is an arbitrary real units-by-features matrix (not tied to any model), beta a real
    feature vector, g a finite set of units; Δy = ΔM beta; S_g(i) = 1[i in g]/|g|; CATE(g) =
    sum_i S_g(i) Δy_i; ATE = (1/n) sum_i Δy_i; 1/0 = 0. For all ΔM and beta: ATE = K . beta,
    where K = S_all' ΔM, that is K_k = (1/n) sum_i ΔM_ik.
- alias: "eq_4_dot"
  label: "Equation (4)"
  grade: "regularity"
  back_translation: |
    (Omega, P) is any probability space, b: Omega -> R^features a random coefficient vector
    whose coordinates have finite second moments, and Sigma_jk = Cov(b_j, b_k). For every fixed
    vector K: Var(K . b) = K' Sigma K.
- alias: "eq_4"
  label: "Equation (4)"
  grade: "regularity"
  back_translation: |
    (Omega, P) is any probability space, b: Omega -> R^features a random coefficient vector
    whose coordinates have finite second moments, and Sigma_jk = Cov(b_j, b_k). For every fixed
    Delta M (not depending on omega): Var((1/n) sum_i (Delta M b)_i) = K' Sigma K with K_k =
    (1/n) sum_i Delta M_ik.
- alias: "sec_3_arm"
  label: "Section 3, additive model"
  grade: "regularity"
  back_translation: |
    (Omega, P) is any probability space, X: Omega -> {0,1} is measurable with both values of
    positive probability, eps is integrable with E[eps | X] = 0 almost surely, and E[y | X = b]
    is the mean of y under P conditioned on the event X = b. W: Omega -> R^q is measurable, with
    integrable coordinates, and independent of X. For all alpha, beta_1, beta_2 and b in {0,1}
    with P(X = b) > 0, with y = alpha + X beta_1 + W . beta_2 + eps: E[y | X = b] = alpha + b
    beta_1 + E[W] . beta_2.
- alias: "sec_3_pop"
  label: "Section 3, additive model"
  grade: "regularity"
  back_translation: |
    (Omega, P) is any probability space, X: Omega -> {0,1} is measurable with both values of
    positive probability, eps is integrable with E[eps | X] = 0 almost surely, and E[y | X = b]
    is the mean of y under P conditioned on the event X = b. W: Omega -> R^q is measurable, with
    integrable coordinates, and independent of X. For all alpha, beta_1, beta_2, with y = alpha
    + X beta_1 + W . beta_2 + eps: E[y | X = 1] - E[y | X = 0] = beta_1.
- alias: "sec_3_ate"
  label: "Section 3, additive model"
  grade: "regularity"
  back_translation: |
    For a nonempty finite set of units. W is any real units-by-q matrix of covariates (q
    finite), and the columns are intercept, treatment, and the q covariates. For every
    coefficient vector beta, with Delta M = [1, 1, W] - [1, 0, W]: (1/n) sum_i (Delta M beta)_i
    = beta_1, the coefficient on treatment.
- alias: "sec_3_var"
  label: "Section 3, additive model"
  grade: "regularity"
  back_translation: |
    For a nonempty finite set of units. W is any real units-by-q matrix of covariates (q
    finite), and the columns are intercept, treatment, and the q covariates. For any measure and
    any random coefficient vector b, with Delta M = [1, 1, W] - [1, 0, W]: Var((1/n) sum_i
    (Delta M b)_i) = Var(b_1).
- alias: "sec_3_1_deltaM"
  label: "Section 3.1, interaction model estimate"
  grade: "matched"
  back_translation: |
    W is any real units-by-q matrix of covariates (q finite), and the columns are intercept,
    treatment, the q covariates, and the q interactions. Coefficients: beta_1 on treatment,
    beta_3 in R^q on the interactions. [1, 1, W_i, W_i] - [1, 0, W_i, 0] = [0, 1, 0, W_i] row by
    row.
- alias: "sec_3_1_ate"
  label: "Section 3.1, interaction model estimate"
  grade: "regularity"
  back_translation: |
    For a nonempty finite set of units. W is any real units-by-q matrix of covariates (q
    finite), and the columns are intercept, treatment, the q covariates, and the q interactions.
    Coefficients: beta_1 on treatment, beta_3 in R^q on the interactions. For every beta, with
    Delta M the difference of the two counterfactual matrices: ATE = beta_1 + sum_j Wbar_j
    beta_3j, where Wbar_j = (1/n) sum_i W_ij.
- alias: "sec_3_1_var"
  label: "Section 3.1, interaction model variance"
  grade: "repair"
  back_translation: |
    (Omega, P) is any probability space, b: Omega -> R^features a random coefficient vector
    whose coordinates have finite second moments, and Sigma_jk = Cov(b_j, b_k). For a nonempty
    set of units and one covariate w, with Delta M the difference of the interaction model's
    counterfactual matrices: Var(ATE(Delta M, b)) = Var(b_1) + wbar^2 Var(b_3) + 2 wbar Cov(b_1,
    b_3).
- alias: "sec_3_1_var_quad"
  label: "Section 3.1, interaction model variance"
  grade: "repair"
  back_translation: |
    For every real m and every real 4 x 4 matrix Sigma with Sigma_31 = Sigma_13: (0,1,0,m) Sigma
    (0,1,0,m)' = Sigma_11 + m^2 Sigma_33 + 2 m Sigma_13.
- alias: "sec_3_1_var_iff"
  label: "Section 3.1, interaction model variance"
  grade: "side result"
  back_translation: |
    Define P(m, Sigma) = Sigma_11 + m^2 Sigma_33 + 2 m^2 Sigma_31. For every real m and 4 x 4
    Sigma with Sigma_31 = Sigma_13: P(m, Sigma) = (0,1,0,m) Sigma (0,1,0,m)' if and only if m =
    0 or m = 1 or Sigma_13 = 0.
- alias: "sec_3_1_var_counterexample"
  label: "Section 3.1, interaction model variance"
  grade: "counterexample"
  back_translation: |
    Let omega be a fair coin (a probability measure on two points), b = (0,1,0,-1) on heads and
    (0,-1,0,1) on tails, Sigma = Cov(b), K = (0,1,0,2). Then Var(K . b) = 1, K' Sigma K = 1, and
    P(2, Sigma) = Sigma_11 + 4 Sigma_33 + 8 Sigma_31 = -3.
- alias: "sec_3_1_cate"
  label: "Section 3.1, CATE"
  grade: "matched"
  back_translation: |
    ΔM is an arbitrary real units-by-features matrix (not tied to any model), beta a real
    feature vector, g a finite set of units; Δy = ΔM beta; S_g(i) = 1[i in g]/|g|; CATE(g) =
    sum_i S_g(i) Δy_i; ATE = (1/n) sum_i Δy_i; 1/0 = 0. For every ΔM, beta, g: sum_i S_g(i) Δy_i
    = (1/|g|) sum_{i in g} Δy_i.
- alias: "sec_3_1_cate_var"
  label: "Section 3.1, CATE"
  grade: "regularity"
  back_translation: |
    (Omega, P) is any probability space, b: Omega -> R^features a random coefficient vector
    whose coordinates have finite second moments, and Sigma_jk = Cov(b_j, b_k). Delta M is any
    fixed real units-by-features matrix, g a finite set of units, S_g(i) = 1[i in g]/|g|. Then
    Var(S_g' (Delta M b)) = (S_g' Delta M) Sigma (S_g' Delta M)'.
- alias: "sec_3_1_ate_is_cate"
  label: "Section 3.1, CATE"
  grade: "matched"
  back_translation: |
    ΔM is an arbitrary real units-by-features matrix (not tied to any model), beta a real
    feature vector, g a finite set of units; Δy = ΔM beta; S_g(i) = 1[i in g]/|g|; CATE(g) =
    sum_i S_g(i) Δy_i; ATE = (1/n) sum_i Δy_i; 1/0 = 0. For every ΔM and beta: ATE = CATE(all
    units).
- alias: "sec_3_1_cate_int"
  label: "Section 3.1, CATE"
  grade: "side result"
  back_translation: |
    W is any real units-by-q matrix of covariates (q finite), and the columns are intercept,
    treatment, the q covariates, and the q interactions. Coefficients: beta_1 on treatment,
    beta_3 in R^q on the interactions. For every beta and nonempty group g: CATE(g) = beta_1 +
    sum_j Wbar_gj beta_3j, where Wbar_gj is the mean of W_ij over g.
- alias: "sec_3_1_cate_int_var"
  label: "Section 3.1, CATE"
  grade: "side result"
  back_translation: |
    (Omega, P) is any probability space, b: Omega -> R^features a random coefficient vector
    whose coordinates have finite second moments, and Sigma_jk = Cov(b_j, b_k). W is any real
    units-by-q matrix of covariates (q finite), and the columns are intercept, treatment, the q
    covariates, and the q interactions. Coefficients: beta_1 on treatment, beta_3 in R^q on the
    interactions. For nonempty g: Var(CATE(g)) = Var(b_1) + sum_j sum_k Wbar_gj Wbar_gk
    Cov(b_3j, b_3k) + 2 sum_j Wbar_gj Cov(b_1, b_3j).
- alias: "sec_3_2_change"
  label: "Section 3.2, HC-robust covariance"
  grade: "matched"
  back_translation: |
    Six units, the first two treated, with outcomes 0, 2 in the treated arm and 0, 0, 0, 0 in
    the control arm, and M = [1 x]. Then (M'M)^-1 M'y = (0, 1); at this estimate the slope entry
    of [RSS/(n - p)] (M'M)^-1 is 3/8, and the slope entry of (M'M)^-1 M' diag(e^2) M (M'M)^-1 is
    1/2.
- alias: "sec_3_2_hc0"
  label: "Section 3.2, HC-robust covariance"
  grade: "side result"
  back_translation: |
    Setting: finite set of units i (n = |units|), z_i in {T,C}, x_i = 1[z_i = T], real outcomes
    y_i; n_b = number of units in arm b, ybar_b = (sum of y in arm b)/n_b (0 if the arm is
    empty), SS_b = sum over arm b of (y_i - ybar_b)^2. M = the n x 2 matrix with rows (1, x_i).
    If n_T > 0 and n_C > 0 then, with b = (ybar_C, ybar_T - ybar_C) and e = y - Mb, the (1,1)
    entry of (M'M)^-1 (M' diag(e^2) M) (M'M)^-1 equals SS_T/n_T^2 + SS_C/n_C^2.
- alias: "sec_5_1_coef"
  label: "Section 5.1, multiresponse regression"
  grade: "matched"
  back_translation: |
    For any real M (units x features), Y (units x outcomes) and outcome j: column j of (M'M)^-1
    (M'Y) equals (M'M)^-1 (M' Y_{.j}).
- alias: "sec_5_1_resid"
  label: "Section 5.1, multiresponse regression"
  grade: "matched"
  back_translation: |
    For any M, Y, any coefficient matrix B (features x outcomes) and outcome j: column j of Y -
    MB equals Y_{.j} - M B_{.j}.
- alias: "sec_5_1_cov"
  label: "Section 5.1, multiresponse regression"
  grade: "matched"
  back_translation: |
    For any M, Y, B and outcome j: the homoskedastic covariance formula for outcome j at
    coefficients B_{.j} equals [RSS_j / (n - p)] (M'M)^-1, where RSS_j = sum_i (Y_ij - (M
    B_{.j})_i)^2, n = number of units, p = number of features (real subtraction).
- alias: "sec_5_3_normal"
  label: "Section 5.3, compression to sufficient statistics"
  grade: "matched"
  back_translation: |
    Setting: n x p real matrix M, a map grp from units to a finite set of groups and a matrix Mt
    (groups x p) such that row i of M equals row grp(i) of Mt for all i (groups need not have
    distinct rows and may be empty). n_g = group size, s1_g = sum of y in g, s2_g = sum of y^2
    in g. A^-1 is Mathlib's total matrix inverse (zero matrix if det A = 0). For every y and
    beta: M'M beta = M'y if and only if (Mt' diag(n) Mt) beta = Mt' (n_g * m_g)_g, where m_g =
    s1_g/n_g (0 if n_g = 0).
- alias: "sec_5_3_coef"
  label: "Section 5.3, compression to sufficient statistics"
  grade: "matched"
  back_translation: |
    Setting: n x p real matrix M, a map grp from units to a finite set of groups and a matrix Mt
    (groups x p) such that row i of M equals row grp(i) of Mt for all i (groups need not have
    distinct rows and may be empty). n_g = group size, s1_g = sum of y in g, s2_g = sum of y^2
    in g. A^-1 is Mathlib's total matrix inverse (zero matrix if det A = 0). For every y:
    (M'M)^-1 M'y = (Mt' diag(n) Mt)^-1 Mt' (n_g m_g)_g.
- alias: "sec_5_3_homo"
  label: "Section 5.3, compression to sufficient statistics"
  grade: "matched"
  back_translation: |
    Setting: n x p real matrix M, a map grp from units to a finite set of groups and a matrix Mt
    (groups x p) such that row i of M equals row grp(i) of Mt for all i (groups need not have
    distinct rows and may be empty). n_g = group size, s1_g = sum of y in g, s2_g = sum of y^2
    in g. A^-1 is Mathlib's total matrix inverse (zero matrix if det A = 0). For every y and
    beta, with f = Mt beta: [sum_i (y_i - (M beta)_i)^2/(n - p)] (M'M)^-1 = [sum_g (f_g^2 n_g -
    2 f_g s1_g + s2_g) / (sum_g n_g - p)] (Mt' diag(n) Mt)^-1.
- alias: "sec_5_3_ehw"
  label: "Section 5.3, compression to sufficient statistics"
  grade: "matched"
  back_translation: |
    Setting: n x p real matrix M, a map grp from units to a finite set of groups and a matrix Mt
    (groups x p) such that row i of M equals row grp(i) of Mt for all i (groups need not have
    distinct rows and may be empty). n_g = group size, s1_g = sum of y in g, s2_g = sum of y^2
    in g. A^-1 is Mathlib's total matrix inverse (zero matrix if det A = 0). For every y and
    beta, with f = Mt beta and r_g = f_g^2 n_g - 2 f_g s1_g + s2_g: (M'M)^-1 M' diag((y - M
    beta)^2) M (M'M)^-1 = B (Mt' diag(r) Mt) B, with B = (Mt' diag(n) Mt)^-1.
- alias: "sec_5_3_multi"
  label: "Section 5.3, compression to sufficient statistics"
  grade: "matched"
  back_translation: |
    Setting: n x p real matrix M, a map grp from units to a finite set of groups and a matrix Mt
    (groups x p) such that row i of M equals row grp(i) of Mt for all i (groups need not have
    distinct rows and may be empty). n_g = group size, s1_g = sum of y in g, s2_g = sum of y^2
    in g. A^-1 is Mathlib's total matrix inverse (zero matrix if det A = 0). For any outcome
    matrix Y (units x outcomes): (M'M)^-1 M'Y = (Mt' diag(n) Mt)^-1 Mt' Ysum, where Ysum_{g j} =
    sum of Y_ij over group g.
- alias: "sec_5_4"
  label: "Section 5.4, aggregating without materializing"
  grade: "matched"
  back_translation: |
    ΔM is an arbitrary real units-by-features matrix (not tied to any model), beta a real
    feature vector, g a finite set of units; Δy = ΔM beta; S_g(i) = 1[i in g]/|g|; CATE(g) =
    sum_i S_g(i) Δy_i; ATE = (1/n) sum_i Δy_i; 1/0 = 0. For every ΔM, beta, g: sum_i S_g(i) (ΔM
    beta)_i = (S_g' ΔM) . beta.
- alias: "sec_5_4_add"
  label: "Section 5.4, aggregating without materializing"
  grade: "regularity"
  back_translation: |
    W is any real units-by-q matrix of covariates (q finite), and the columns are intercept,
    treatment, and the q covariates. For every nonempty group g, with Delta M = [1, 1, W] - [1,
    0, W]: the column means of Delta M over g are 0 for the intercept, 1 for treatment, and 0
    for every covariate.
- alias: "sec_5_4_int"
  label: "Section 5.4, aggregating without materializing"
  grade: "regularity"
  back_translation: |
    W is any real units-by-q matrix of covariates (q finite), and the columns are intercept,
    treatment, the q covariates, and the q interactions. Coefficients: beta_1 on treatment,
    beta_3 in R^q on the interactions. For every nonempty group g, with Delta M the difference
    of the two counterfactual matrices: the column means of Delta M over g are 0, 1, 0, and
    Wbar_g, where Wbar_gj is the mean of W_ij over g.
```

## Proof sketches

How the Lean proof of each formalized label goes, and where it leaves the paper's.

```yaml
- label: "Section 2.1, Claim"
  sketch: |
    The arms are used as the two groups of a compression of M = [1 x], so M'M = [[n, n_T], [n_T,
    n_T]] and M'y = (sum y, sum_T y) (`gram_M2`, `moment_M2`), and inverting the 2 by 2 matrix
    (`inv_sat`) gives (ybar_C, ybar_T - ybar_C) (`olsCoef_twoSample`); the printed ratio Cov(x,
    y)/Var(x) is reduced to the same difference directly (`slopeOLS_eq_diffMeans`). Fitted
    values are the arm means, so the RSS is SS_T + SS_C (`rss_twoSample`), the slope entry of
    RSS/(n - 2) (M'M)^-1 is s_p^2 (1/n_T + 1/n_C) (`covHomo_twoSample`), and the OLS and pooled
    t-statistics are equal (`tStat_twoSample`), a part the paper asserts without proof. The
    population part is the additive model without covariates (`ate_simple`, from `ate_add`): if
    E[eps | X] = 0 then eps averages to zero within each arm (`armMean_eq_of_condExp`), so the
    arm means are alpha + beta_1 and alpha.
- label: "Equation (1)"
  sketch: |
    A definition, `deltaM`: the entrywise difference of two arbitrary model matrices. Nothing is
    proved under this label.
- label: "Equation (2)"
  sketch: |
    `deltaScore_eq_sub`: matrix-vector multiplication distributes over the difference
    M^Treatment - M^Control (`Matrix.sub_mulVec`).
- label: "Equation (3)"
  sketch: |
    The ATE is the conditional effect of the group of all users (`ateHat_eq_cateHat_univ`), and
    associativity S'(Delta M b) = (S' Delta M) b moves the average onto the columns of Delta M
    (`cateHat_eq_colMeans`), giving K b (`ateHat_eq_colMeans`).
- label: "Equation (4)"
  sketch: |
    For a random coefficient vector with finite second moments and a constant K, the variance is
    the covariance of sum_k K_k b_k with itself, and Mathlib's `covariance_fun_sum_fun_sum`
    expands it into the double sum of K_j K_k Cov(b_j, b_k) (`Var_dot`). `Var_ateHat` rewrites
    the ATE as K b with K the column means of a fixed Delta M and applies it.
- label: "Section 3, additive model"
  sketch: |
    Population part: within the arm X = b the treatment is constant. A variable whose
    conditional expectation given X is a constant has that constant as its mean in each arm
    (`armMean_eq_of_condExp`); this gives 0 for the error and, by `condExp_indep_eq` and
    independence, E[W] for the covariates. Hence E[y | X = b] = alpha + b beta_1 + E[W] . beta_2
    (`armMean_add`), the paper's display, and the difference is beta_1 (`ate_add`). Estimate:
    with a block W, [1 1 W] - [1 0 W] is the constant row (0, 1, 0) (`deltaM_add`), its average
    over a nonempty group is itself (`colMeans_add`), and so the ATE is b_1 (`ateHat_add`). The
    variance statement follows because the two random variables are the same (`Var_ateHat_add`).
- label: "Section 3.1, interaction model estimate"
  sketch: |
    With a block W, subtracting the control rows (1, 0, W_i, 0) from the treatment rows (1, 1,
    W_i, W_i) gives (0, 1, 0, W_i) (`deltaM_int`). Averaging the columns gives (0, 1, 0, Wbar)
    (`colMeans_int`), and pairing with b gives b_1 + Wbar . b_3 (`ateHat_int`).
- label: "Section 3.1, interaction model variance"
  sketch: |
    Eq. (4) with K = (0, 1, 0, Wbar) expands to Var(b_1) + Wbar Cov(b_3) Wbar' + 2 Wbar Cov(b_3,
    b_1) for a block of covariates (`Var_cateHat_int`, using symmetry of the covariance matrix);
    with one covariate this is Var(b_1) + wbar^2 Var(b_3) + 2 wbar Cov(b_1, b_3)
    (`Var_ateHat_int`). `teVar_int` is the same expansion for any symmetric 4 by 4 matrix. The
    printed cross term 2 wbar^2 Cov differs from this by 2 wbar (wbar - 1) Cov, so the two agree
    only if wbar is 0 or 1 or the covariance is zero (`printedVarInt_eq_iff`). The
    counterexample takes b_1 = -b_3 = plus or minus 1 on a fair coin and wbar = 2: the variance
    is 1 and the printed expression is -3 (`printed_var_counterexample`).
- label: "Section 3.1, CATE"
  sketch: |
    Pairing S with a vector is its average over the group (`sel_dotProduct`), so S' Delta y is
    the group mean (`cateHat_eq_gavg`) and the ATE is the case of all users. Associativity
    writes it as (S' Delta M) b (`cateHat_eq_colMeans`), and the variance identity for a
    constant vector (`Var_dot`) gives `Var_cateHat`. In the interaction model the column means
    over g are (0, 1, 0, Wbar_g), giving `cateHat_int` and `Var_cateHat_int`.
- label: "Section 3.2, HC-robust covariance"
  sketch: |
    Grouping by arm compresses the EHW meat to [[SS_T + SS_C, SS_T], [SS_T, SS_T]]
    (`meatEHW_twoSample`, through `gram_compress`), and the sandwich with the explicit 2 by 2
    inverse has slope entry SS_T/n_T^2 + SS_C/n_C^2 (`covEHW_twoSample`); the homoskedastic
    entry is s_p^2 (1/n_T + 1/n_C) (`covHomo_twoSample`). On six units with two treated, SS_T =
    2, and SS_C = 0 these are 1/2 and 3/8, at the one estimate (0, 1) (`hc_changes_covariance`).
    The estimate does not change because neither covariance enters its formula.
- label: "Section 5.1, multiresponse regression"
  sketch: |
    Column j of (M'M)^-1 (M'Y) is (M'M)^-1 (M' y_j) by the definition of matrix multiplication
    (`olsCoefMulti_col`), and likewise for the residual matrix Y - M B (`residMulti_col`). Each
    outcome's homoskedastic covariance is by definition a scalar times the same (M'M)^-1
    (`covHomo_col`).
- label: "Section 5.3, compression to sufficient statistics"
  sketch: |
    When row i of M equals row grp(i) of a small matrix Mt, a sum over observations of a_i times
    a function of the row is a sum over groups of the group total of a_i (`sum_mul_comp`). This
    turns M'M and M'y into Mt' diag(n) Mt and Mt' (group sums of y) (`bread_compress`,
    `moment_compress`), so the normal equations and coefficient formulas agree
    (`normalEq_iff_wNormalEq`, `olsCoef_eq_wlsCoef`; when M'M is singular the formulas agree
    only because both inverses are zero). Expanding (y_i - fit_g)^2 within each group recovers
    the RSS and the EHW meat from n, sum y and sum y^2 (`covHomo_compress`, `covEHW_compress`),
    and the same moment identity column by column handles several outcomes
    (`olsCoefMulti_compress`).
- label: "Section 5.4, aggregating without materializing"
  sketch: |
    Associativity, S'(Delta M b) = (S' Delta M) b, shows that the group effect needs only the
    column means of Delta M over g (`cateHat_eq_colMeans`, for any Delta M). With a block W of
    covariates those means are (0, 1, 0) in the additive model and (0, 1, 0, Wbar_g) in the
    interaction model (`colMeans_add`, `colMeans_int`), because the constant columns average to
    themselves (`gavg_const`).
```
