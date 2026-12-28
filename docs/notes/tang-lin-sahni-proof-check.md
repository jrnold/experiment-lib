# Proof check: Tang, Lin & Sahni, "Business Policy Experiments using Fractional Factorial Designs: Consumer Retention on DoorDash" (arXiv:2311.14698)

Lean: `ExperimentLib/Papers/TangLinSahni/` (namespace `ExperimentLib.TangLinSahni`).
Built by the `ExperimentLib.Papers.TangLinSahni.+` glob in `lakefile.toml`. Python mirror:
`tests/test_exact_tang_lin_sahni.py` (exact `Fraction` checks of the counting claims, the
eight-arm design, the contrast variances and the rank computations; float checks of the printed
tables).

Source: arXiv v2 (29 November 2023, the latest version, checked 2026-12-12), LaTeX source in
`~/data/experiment-lib/papers/2311.14698/src/crm.tex` and the PDF beside it, licence
CC BY-NC-ND 4.0 (so `formalPapers := .ineligible`). The paper has no theorems. Its mathematical
content is seventeen numbered equations (the numbering below is the PDF's), the variance and
sensitivity claims of Section 2.3.1, the eight-arm design of Figure 2, and five tables.

Read from: LaTeX source (`src/crm.tex`); this backfill read it on 2026-12-24, with Figure 2 from
`src/pict/mega_illustration.pdf`. The original check cites the LaTeX source and the PDF beside it
and takes equation numbers from the PDF; which statements it read from which is unrecorded.

## Summary

The method is sound and the design is a good one. The eight arms of Figure 2 are an orthogonal
main-effect plan for the `2 × 3 × 2 × 2` policy space: every pair of factors has proportional
frequencies, so with equal arms each factor's difference in means is unbiased under the additive
model and the four contrasts are uncorrelated. Discount Level 2 is exactly the Spread × Messaging
interaction, so an interaction of size `γ` between those two factors is counted in full as a
Discount effect, as the paper's remark on resolution III designs warns.

Eight claims are wrong as printed or need a condition. None changes the paper's qualitative message
that the factorial design is more sensitive than a 24-arm test, and the estimates in its tables do
not rest on them.

1. **The sample-size formula (17) lacks a factor of 2 (moderate; Lean).** For two levels with `n`
   units each, the one-sided test has the intended power exactly when `n ≥ 2((z_α + z_β)σ/d)²`. At
   the printed `n` the power is strictly lower: about 0.55 instead of 0.80 at a one-sided 5% level
   (the number is computed in Python).
2. **The nearest-neighbour estimator (10) is not "unbiased due to the independence" of the
   characteristics and the assignment (moderate; Lean).** With units at `x = 0, 1, 3`, no effect for
   any unit, one unit drawn at random for policy `A`, and `K = 1`, the estimate at `x = 0` has mean
   1.
3. **"38% of the MDE" is the variance ratio (minor; Lean).** `9/24 = 0.375` is the ratio of
   variances. The MDE ratio is its square root, `0.61`.
4. **"A 267% increase in the speed" is an increase of 167% (minor; Lean).** `24/9 = 2.67` is the
   ratio of the speeds. The Conclusion repeats the number.
5. **The variance formula assumes balanced levels, and the paper's design is not balanced (minor;
   Lean, with equal arms inferred from Table 1).** `2σ²L_f/I` needs `I/L_f` units per level. The
   design has Discount Levels 1, 2, 3 in `2, 4, 2` of its eight arms, so Level 3 against Level 1 has
   variance `8σ²/I`, not `6σ²/I`. The `t` column of Table 1 shows the `√8 : √6 : 2` pattern.
6. **"The ratio is less than 1 when a factor has at least 2 different levels" is false (minor;
   Lean).** One two-level factor, or two of them, give ratio one. The correct condition is three
   or more factors of at least two levels (or two factors, not both with two levels).
7. **Adjusted ERUPT is not "the same" as the mean of the matched units (minor; Lean).** They differ by
   the factor `m/(eN)`, so they are equal only when `m = eN` or the matched outcomes sum to zero.
8. **Table 1's text calls Level 3 the "most statistically significant" Discount coefficient (minor;
   read off the table).** Level 3 has the larger coefficient, but Level 2 has the larger `t` (3.648
   against 3.253).

Nits: the full model (3) as written has more coefficients than `n = 24` (107 counting each set of
factors once, 909 as summed over ordered tuples); Table 1's "Std err" column is `3.14` times its
"Coef" column; the text's "1%" gain over the best in-sample arm is 0.15% in Table 5 (suspected, since
the 1% may be against an observed arm mean); a dangling reference to "(7)"; the direction of the effect
in (9) and (10); an index typo in (1).

## Paper outline

Added by the backfill of 2026-12-24, after the Lean, from `src/crm.tex` (and Figure 2 from
`src/pict/mega_illustration.pdf`). Statements are copied by line range; comment lines are
dropped.

```yaml
estimand: "the effect of each of the n = prod_f L_f candidate policies on the metric Y_i relative to a control policy, built from factor-level effects beta_fl (and lambda_fl for heterogeneity)"
settings:
  policy-space:
    random: "nothing"
    fixed: "factors, levels, and the set of implemented arms"
    law: "combinatorial and linear-model identities"
    results: ["Equation (1)", "Equation (2)", "Equation (3)", "Equation (4)", "Section 2.2, aliasing of main effects", "Figure 2"]
  sensitivity:
    random: "the outcome noise and the difference-in-means estimators"
    fixed: "factor-level effects and the number of units I"
    law: "I units; equal allocation over the n policies (A/B) or over the levels of each factor; common outcome variance sigma^2"
    results: ["Section 2.3.1, variance of the A/B testing estimator", "Section 2.3.1, variance of the factorial estimator", "Equation (5)", "Section 2.3.1, MDE ratio below one", "Section 2.3.1, MDE of the 2 x 3 x 2 x 2 case", "Section 2.3.1, speed of the 2 x 3 x 2 x 2 case", "Equation (17)"]
  heterogeneity:
    random: "units (X_i, W_i, Y_i)"
    fixed: "the coefficients beta, lambda, gamma"
    law: "randomized assignment, independent of X_i (line 291), with targeting probability e(X_i)"
    results: ["Equation (6)", "Equation (7)", "Equation (8)", "Equation (9)", "Equation (10)", "Equation (11)", "Equation (12)", "Equation (13)", "Equation (14)", "Equation (15)", "Equation (16)"]
  experiment:
    random: "assignment of users to the eight arms and the held-out arm, and user outcomes"
    fixed: "the arms"
    law: "arm sizes are not reported; a no-promo control group is also included (line 524 footnote)"
    results: ["Figure 2", "Section 5.3, out-of-sample arm", "Table 1", "Table 2", "Table 3", "Table 4", "Table 5"]
results:
  - label: "Section 2.1, notation"
    kind: "definition"
    source: "own"
    statement: |2
      Here, we introduce some terminology and notation used throughout the paper.

      \begin{itemize}
        \item Variant: One variant is a unique candidate business policy
        \item Factor: One factor is a feature or attribute of a policy
        \item Level: Value of a factor. A factor often has two or more levels
        \item $n$: Total number of potential variants
        \item $I$: Total number of experimentation units
        \item $i$: Unit of experimentation; $i=1,2,...,I$
        \item $Y_i$: The primary business metric of unit $i$
        \item $F$: Total number of factors
        \item $L_f, f=1,2,3...,F$: The number of levels of the factor $f$
        \item $W_{ifl}, f=1,2,3...F, l=1,2,3...L_f$: The binary variable denoting if the unit $i$ 's factor $f$ is on level $l$
      \end{itemize}
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (1)"
    kind: "result"
    source: "own"
    statement: |2
      Given the notation, we can express the total number of potential variants as the product of the number of levels of each factor,

      \begin{equation}n = \prod_{l=1}^{F} L_f\end{equation}
    inherits: []
    depends_on: ["Section 2.1, notation"]
    readings:
      - choice: "the product index"
        reading: "n = prod_{f=1}^{F} L_f"
        evidence: "the printed index l is a slip: L_f is indexed by the factor f (line 134) and line 199 writes prod_{f=1}^{F} L_f"
  - label: "Equation (2)"
    kind: "definition"
    source: "own"
    statement: |2
      Our framework allows us to write $Y_i$ as a function of factors and levels. For example, a linear function looks like below


      \begin{align}
      Y_i &= \sum_{f=1}^{F}\sum_{l=1}^{L_f} W_{ifl} \beta_{fl} \notag \\
      &+ \sum_{f_1=1}^{F}\sum_{l_1=1}^{L_{f_1}} \left( \sum_{f_2=1,f_2\ne f_1}^{F}\sum_{l_2=1}^{L_{f_2}} W_{if_1l_1} \times W_{if_2l_2} \beta_{f_1l_1,f_2l_2} \right) \notag \\
      &+ \sum_{f_1=1}^{F}\sum_{l_1=1}^{L_{f_1}} \left( \sum_{f_2=1,f_2\ne f_1}^{F}\sum_{l_2=1}^{L_{f_2}} \left( \sum_{f_3=1,f_3\ne f_1, f_2}^{F}\sum_{l_3=1}^{L_{f_3}} \right. \right.\\
      &\left.\left.  W_{if_1l_1} \times W_{if_2l_2} \times W_{if_3l_3} \beta_{f_1l_1,f_2l_2,f_3l_3} \vphantom{\int_1^2} \right) \right) \notag \\
      & ... \notag \\
    inherits: []
    depends_on: ["Section 2.1, notation"]
    readings:
      - choice: "what carries the number (2)"
        reading: "it is the number LaTeX puts on the third line of the full-model display, not a separate equation"
        evidence: "line 148 is the one line of the align block without notag or a label"
  - label: "Equation (3)"
    kind: "result"
    source: "own"
    statement: |2
      \begin{align}
      Y_i &= \sum_{f=1}^{F}\sum_{l=1}^{L_f} W_{ifl} \beta_{fl} \notag \\
      &+ \sum_{f_1=1}^{F}\sum_{l_1=1}^{L_{f_1}} \left( \sum_{f_2=1,f_2\ne f_1}^{F}\sum_{l_2=1}^{L_{f_2}} W_{if_1l_1} \times W_{if_2l_2} \beta_{f_1l_1,f_2l_2} \right) \notag \\
      &+ \sum_{f_1=1}^{F}\sum_{l_1=1}^{L_{f_1}} \left( \sum_{f_2=1,f_2\ne f_1}^{F}\sum_{l_2=1}^{L_{f_2}} \left( \sum_{f_3=1,f_3\ne f_1, f_2}^{F}\sum_{l_3=1}^{L_{f_3}} \right. \right.\\
      &\left.\left.  W_{if_1l_1} \times W_{if_2l_2} \times W_{if_3l_3} \beta_{f_1l_1,f_2l_2,f_3l_3} \vphantom{\int_1^2} \right) \right) \notag \\
      & ... \notag \\
      &+ \epsilon_i \label{eq:fullmodel}
      \end{align}

      where $i = 1,2,3..., I$, $I$ is the total number of units(users), $\epsilon_i$ is the error independent of $W_{ijk}$. Note that this model allows every combination of factor levels to have its own unique impact on $Y$. Consequently, the number of unknowns ($\beta$s) here will be the same as the number of the total number of potential variants which is $n$, so to estimate this ``full'' model we will need an experiment that implements all potential variants.
    inherits: []
    depends_on: ["Section 2.1, notation", "Equation (2)"]
    readings:
      - choice: "how to count the unknowns"
        reading: "the claim is that the full model has n free parameters"
        evidence: "line 154 says so; read literally, the display has ordered tuples of factors and no baseline coding, so it has more coefficients than n"
  - label: "Equation (4)"
    kind: "assumption"
    source: "own"
    statement: |2
      This framework allows us to make systematic assumptions about the interaction among factors that appear in lines two and three in equation \eqref{eq:fullmodel}. Given our purpose to simplify the implementation of the experiment, we make assumptions about the interaction terms and assume the factors to be additive with no interactions, that is,

      \begin{equation} Y_i = \sum_{f=1}^{F}\sum_{l=1}^{L_f} W_{ifl} \beta_{fl} + \epsilon_i \quad (i = 1,2,3... I) \label{eq:ourmodel}\end{equation}
    inherits: []
    depends_on: ["Section 2.1, notation"]
    readings: []
  - label: "Section 2.2, aliasing of main effects"
    kind: "result"
    source: "own"
    statement: |2
      In cases where we assume no interaction effect among factors as in the model \eqref{eq:ourmodel}, all we need to do is identify the main effects. In such cases, we are good with a Resolution III experiment design \cite{box2005statistics} that aliases the main effects with two-factor interactions, i.e. the main effects are indistinguishable from the effects of two-factor interactions. \\
    inherits: ["Equation (4)"]
    depends_on: []
    readings:
      - choice: "what aliasing means quantitatively"
        reading: "a two-factor interaction can be confounded with a main effect, so a departure from additivity enters the main-effect contrast"
        evidence: "the sentence itself: the main effects are indistinguishable from the effects of two-factor interactions"
  - label: "Section 2.3.1, variance of the A/B testing estimator"
    kind: "result"
    source: "own"
    statement: |2
      Without breaking down the $n$ policies into factors, we typically assign all $I$ units equally under each policy, and one of the $n$ policies is used as the control or the baseline policy. In this setting, a natural way to estimate the treatment effect of any given policy is via a difference-in-means estimator, where we use the average of all units whose policy is the given policy minus the average of all units whose policy is the control policy. The variance of the estimator is $\frac{2\sigma^2}{I} n$, where $\sigma$ is the standard deviation of the outcome metric assumed to be the same across experimental groups in this discussion. \\
    inherits: []
    depends_on: ["Section 2.1, notation"]
    readings:
      - choice: "allocation and variance"
        reading: "I/n units per policy, common outcome variance sigma^2, variance 2 sigma^2 n / I"
        evidence: "stated on line 192"
  - label: "Section 2.3.1, variance of the factorial estimator"
    kind: "result"
    source: "own"
    statement: |2
      After breaking down policies into $F$ factors, we can estimate the treatment effect of any policy over the control policy as the sum of the difference between their associated factors. For the $f$th factor, the variance of the difference-in-means estimator between two different levels is $\frac{2\sigma^2}{I/L_f}$. Hence, the variance of the sum of these difference-in-means estimators is equal to $\frac{2 \sigma^2}{I}(\sum_{f=1}^{F} L_f)$. \\
    inherits: ["Equation (4)"]
    depends_on: ["Section 2.1, notation", "Section 2.3.1, variance of the A/B testing estimator"]
    readings:
      - choice: "units per level"
        reading: "every level of factor f has I/L_f units"
        evidence: "the printed variance 2 sigma^2/(I/L_f) presupposes it; line 192 states equal allocation across policies for the A/B comparison, and line 524 speaks of independently randomized factors"
      - choice: "covariance between factors"
        reading: "the factor contrasts are uncorrelated"
        evidence: "the word Hence adds variances; lines 102 and 106 call the design orthogonal and line 524 says factors are independently randomized"
      - choice: "common variance"
        reading: "sigma is the same in every group"
        evidence: "line 192: assumed to be the same across experimental groups in this discussion"
  - label: "Equation (5)"
    kind: "result"
    source: "own"
    statement: |2
      From the above argument, we can get the ratio of the variances of the two estimators as follows:

      \begin{equation}
      \frac{n}{\sum_{f=1}^{F} L_f} = \frac{\prod_{f=1}^{F} L_f}{\sum_{f=1}^{F} L_f}
      \end{equation}
    inherits: []
    depends_on: ["Section 2.3.1, variance of the factorial estimator", "Section 2.3.1, variance of the A/B testing estimator", "Equation (1)"]
    readings: []
  - label: "Section 2.3.1, MDE ratio below one"
    kind: "result"
    source: "own"
    statement: |2
      Using the fact that the Minimum Detectable Effect (MDE) is linearly proportional to the standard error of the estimator, the ratio of the MDE of our framework to a typical policy A/B testing framework is $\sqrt{\frac{\sum_{f=1}^{F} L_f}{\prod_{f=1}^{F} L_f}} $. The ratio is less than $1$ when a factor has at least $2$ different levels, which means that our framework allows us to detect a much smaller effect than the policy A/B testing framework.
    inherits: []
    depends_on: ["Equation (5)"]
    readings:
      - choice: "the quantifier in \"when a factor has at least 2 different levels\""
        reading: "when every factor has at least two levels"
        evidence: "weakest reading under which the claim is close to true; line 128 says a factor often has two or more levels. It is still false for F = 1 with two levels and for 2 x 2"
  - label: "Section 2.3.1, MDE of the 2 x 3 x 2 x 2 case"
    kind: "result"
    source: "own"
    statement: |2
      In our use case where we break policies into $4$ factors with $2,3,2,2$ levels, respectively, we are able to detect an MDE which is $38\%$ of the MDE the the A/B testing framework.  \\
    inherits: []
    depends_on: ["Section 2.3.1, MDE ratio below one"]
    readings: []
  - label: "Section 2.3.1, speed of the 2 x 3 x 2 x 2 case"
    kind: "result"
    source: "own"
    statement: |2
      One can also look at the gain from the perspective of reduced sample size in order to detect the same MDE in our framework. A similar exercise like above shows that to get the same MDE, the ratio of the sample size required by our framework versus the A/B testing framework is $\frac{\sum_{f=1}^{F} L_f}{\prod_{f=1}^{F} L_f}$. In our empirical context, this implies a 267\% increase in the speed of measuring the same MDE.\\

      In our business context, our framework enables us to discover a policy with 5\% incremental profit, with a 267\% higher experimentation speed and 67\% lower setup cost, relative to the status quo.
    inherits: []
    depends_on: ["Equation (5)"]
    readings:
      - choice: "speed"
        reading: "speed is inversely proportional to the sample size needed for a given MDE"
        evidence: "line 204 derives it from the sample size ratio sum L_f / prod L_f"
  - label: "Equation (6)"
    kind: "definition"
    source: "own"
    statement: |2
      \begin{equation}
          Y_i = \sum_{f=1}^{F}\sum_{l=1}^{L_f} W_{ifl}\left( \beta_{fl} +\lambda_{fl}'X_i \right) + \gamma'X_i + \epsilon_i \label{eq:HTEmodel}
      \end{equation}
    inherits: []
    depends_on: ["Section 2.1, notation"]
    readings: []
  - label: "Equation (7)"
    kind: "definition"
    source: "own"
    statement: |2
      Specifically, we can test the null hypothesis that all interaction terms $\lambda$'s are equal to $0$;
      \begin{equation}
      H_0: \lambda_{11} = \lambda_{12} = ... = \lambda_{FL_F} = 0 \label{eq:hettest}
      \end{equation}
    inherits: []
    depends_on: ["Equation (6)"]
    readings: []
  - label: "Equation (8)"
    kind: "definition"
    source: "own"
    statement: |2
      Indirect estimation models are trained to minimize the loss function based on the observed and predicted metric values, such as the squared error. In our application that is:

      \begin{align}
      L(\hat{\beta})=&E[(Y_i - \hat{Y_i}(X_i, \{ W_{ifl}, f=1,2...F, l=1,2,...L_f \}))^2] \notag \\
      &=E\left[\left(Y_i - \sum_{f=1}^{F}\sum_{l=1}^{L_f} W_{ifl}\left( \beta_{fl} + \lambda_{fl}'X_i \right) - \gamma' X_i \right)^2\right]
      \end{align}
    inherits: []
    depends_on: ["Equation (6)"]
    readings: []
  - label: "Equation (9)"
    kind: "definition"
    source: "own"
    statement: |2
      Having obtained an estimate of the regression above, we can predict the conditional average treatment effect based on the predicted expected outcome difference as:

      \begin{align}
      \hat{\tau}(X_i,  W^A, W^B) =  \sum_{f=1}^{F}\sum_{l=1}^{L_f} ( W_{fl}^A - W_{fl}^B) (\hat{\beta}_{fl} + \hat{\lambda_{fl}}'X_i )
      \end{align}

      where $W^A$ and $W^B$ are two sets of indicators representing two different policies $A$ and $B$ in the factor-level space; $\hat{\gamma}$, and $\hat{\lambda}$ are the estimated parameters; $\hat{\tau}(X_i,  W^A, W^B)$ denotes the estimated effect of switching from policy $A$ to $B$ for a unit $i$ with characteristics $X_i$. \\
    inherits: []
    depends_on: ["Equation (6)"]
    readings:
      - choice: "direction of the effect"
        reading: "the display is the effect of A relative to B"
        evidence: "the display subtracts W^B from W^A; the sentence after it says from policy A to B"
  - label: "Equation (10)"
    kind: "result"
    source: "own"
    statement: |2
      The direct estimation models predict the conditional average treatment effect (CATE) directly. Say, we want to estimate the treatment effect of policy $B$ relative to $A$. We can use machine-learning methods to predict this effect. For example, we can use causal K-nearest-neighbors (KNN); for any user characteristics $X_i$, we find a set of $K$ nearest neighbors in the $X$ space which are given policy $A$ represented by $W^A$ in the factor-level space in the experiment, and similar set what was given the policy $B$ represented by $W^B$. We then estimate the CATE using the difference-in-means estimator:

      \begin{align}
      \hat{\tau}(X_i,  W^A, W^B) = \frac{1}{K} \sum_{u \in N_K(X_i, W^A)} Y_u - \frac{1}{K} \sum_{u \in N_K(X_i, W^B)} Y_u
      \end{align}

      Here $N_K(X_i, W^A)$ is the set of the K nearest neighbors with the policy $A$. Note that the estimator above is unbiased due to the independence between user characteristics $X_i$ and the policy assignment. Also, note that when the hyper-parameter $K$ uses the largest possible value,  $N_K(X_i, W^A)$ becomes all units received $A$, similarly, $N_K(X_i, W^B)$ becomes all units that received $B$. The estimator becomes equivalent to the estimator given by (7). \\
    inherits: []
    depends_on: []
    readings:
      - choice: "the estimator cited as (7)"
        reading: "the difference in means over all units on A and on B"
        evidence: "equation (7) is the null hypothesis of no heterogeneity"
  - label: "Equation (11)"
    kind: "result"
    source: "own"
    statement: |2
      To tune hyper-parameter $K$, a loss function based on the actual treatment effect is infeasible because we do not observe the true treatment effect. Hence, we can use transformed outcome loss. We first transform the metric $Y_i$ to $Y_i^*$ as

      \begin{equation}
      Y_i^* = \frac{W_i-Prob(w = W^A |  X_i)}{Prob(w = W^A |  X_i)(1-Prob(w = W^A |  X_i))}Y_i
      \end{equation}

      Given that the transformed outcome is an unbiased estimator of CATE given unconfoundedness \cite{hitsch2018heterogeneous}, we can choose $K$ by minimizing the squared error between $Y_i^*$ and $\hat{\tau}(X_i,  W^A, W^B) $
    inherits: []
    depends_on: []
    readings:
      - choice: "the meaning of W_i and the units used"
        reading: "W_i is the indicator that unit i has policy A, applied to units on A or B only"
        evidence: "the formula is the binary-treatment transformed outcome; line 285 compares two policies. The paper does not say how units on other arms are treated"
  - label: "Equation (12)"
    kind: "definition"
    source: "own"
    statement: |2
      For each instance in the characteristics space, $X_i = x$, our framework can predict the outcome from adopting different policies represented by $\{ W_{ifl}, f=1,2...F, l=1,2,...L_f \}$. Hence across all predictions we are able to identify the optimal policy that maximizes the desired outcome. Denote the opitmal policy by $ W^{*}_i $,\\

      \begin{equation}
        W^{*}_i = \arg \max_{W_{ifl}}  \hat{Y_i}(X_i, \{ W_{ifl}, f=1,2...F, l=1,2,...L_f \})
      \end{equation}
    inherits: []
    depends_on: ["Equation (6)"]
    readings: []
  - label: "Equation (13)"
    kind: "definition"
    source: "own"
    statement: |2
      One simple way is as follows. For each feature, after we select the optimal policy $W^{*}_{i}$ that maximizes the predicted metric value, we can also record the prediction associated with the optimal policy $\hat{Y_i}(X_i,  W^{*}_i)$. With those, we can simply evaluate the model performance by taking the average of the metric across all users.

      \begin{equation}
      \sum_{i \in D_{test}} \hat{Y_i}(X_i,  W^{*}_i) / |D_{test}|
      \end{equation}

      $D_{test}$ is the set of experimental units in the data. The advantage of this evaluation is that it utilizes all the data we have. However, because the evaluation is purely based on predictions, it requires the model to be unbiased to get a reasonable evaluation.
    inherits: []
    depends_on: ["Equation (12)"]
    readings: []
  - label: "Equation (14)"
    kind: "result"
    source: "own"
    statement: |2
      The second evaluation procedure only considers users whose assigned policy happens to be the same as the predicted optimal policy by chance. The evaluation is given by

      \begin{equation}
      \sum_{i \in D_{test}} \frac{Y_i I\{ W_{i} = W^*_{i}\}}{e(X_i,W^*_i)} / |D_{test}|
      \end{equation}

      where $e(X_i,W^*_i) = \Pr(W_{i} = W^*_{i}  | X_i)$. \\

      As shown from above, it takes the observed metric value of each user whose observed policy is the same as the model suggested policy and inversely weights the metric with the targeting probability based on feature $X_i$. When the observational data comes from a uniformly randomized experiment, the targeting probability becomes a constant $e(X_i) = e$. In this case the adjusted ERUPT gives the same evaluation as the simple average across users whose observed policy is the same as the model suggested policy. \\
    inherits: []
    depends_on: ["Equation (12)"]
    readings:
      - choice: "what \"the same evaluation\" means"
        reading: "equality of (14) with the mean of Y over units with W_i = W_i^* when e(X_i) = e"
        evidence: "line 376 states it without a limit or an expectation"
  - label: "Equation (15)"
    kind: "result"
    source: "own"
    statement: |2
      If maintaining a personalized model does not provide a net benefit we can apply the model (\ref{eq:ourmodel}), get an estimate for each $\hat{\beta}_{fl}$, and define the single optimal policy which sets the level of each factor as

      \begin{equation}
      f_{l^{*}} = \arg \max_{l \in (1,2,...L_f)}  \hat{\beta}_{fl} \quad (f = 1,2,...F)
      \end{equation}
    inherits: ["Equation (4)"]
    depends_on: []
    readings:
      - choice: "best"
        reading: "the level maximizing each factor coefficient gives the best policy under the additive model"
        evidence: "line 399: define the single optimal policy"
  - label: "Equation (16)"
    kind: "definition"
    source: "own"
    statement: |2
      Alternatively, we can apply the personalization model (\ref{eq:HTEmodel}) and get an estimate for each  $\hat{\beta}_{fl}$ and  $\hat{\lambda}_{fl}$, then we can define the optimal policy for each user characteristics $X_i$ as

      \begin{equation}
      f_{l^{*}} | X_i = \arg \max_{l \in (1,2,...L_f)}  \hat{\beta}_{fl} + X_i \hat{\lambda}_{fl} \quad (f = 1,2,...F)
      \end{equation}
    inherits: []
    depends_on: ["Equation (6)"]
    readings: []
  - label: "Section 5.1, factors and levels"
    kind: "definition"
    source: "own"
    statement: |2
      \item Promo Spread: There are many ways one can deliver a long-duration, say a 4 week, promotion. A straightforward and commonly used way is to provide and communicate the whole promotion incentive upfront to consumers via email or mobile push notifications. The consumers can then use their promotion any time in the next 4 weeks. We call this "Upfront". This could drive attention and lead to a spike in ordering when we first announce it. However, that initial hype may not last long and may not drive sustainable engagement. As opposed to Upfront, Spread promo is where the same offered incentive is divided into two halves that are given in sequence. So consumers receive two 2-week long offers; one in week 1, and another in week 3. This can change the amount of attention consumers give to the incentive and times when they do so.

      \item Discount: Discount is the type of monetary incentive we can offer. It can take various formats such as ``free delivery'', ``percentages off'', ``dollars off'' or a combination of them. In this experiment, we picked three discounts with similar expected value but different formats towards which consumers could have different perceptions.  The total discount value was decided based on historical experiments on the same targeted population.

      \item Triggering Timing: Triggering timing is \emph{when} we trigger the marketing campaign to consumers. Campaigns may be triggered by consumer events, for example, when consumers experience a bad delivery, or consumers stop ordering for an extended period of time. There are two types of triggering timing of interest here:
      \begin{itemize}
              \item Ongoing: Start the campaign as soon as the consumer becomes eligible
              \item Weekday trigger only: trigger only on weekdays. For consumers who happen to become eligible over the weekends, we trigger the campaign on the next Monday.
           \end{itemize}

      \item Messaging: Email and push notifications are the primary channels used to communicate offers to consumers. While push notification usually contains short messages, email content can be rich, which gives two options:
      \begin{itemize}
              \item Generic promo messaging: the email speaks only about the promotion being offered, which is a relatively plain email.
              \item Merchant Recommendation: the email provides some recommendations to the consumer in addition to the offer.
           \end{itemize}
    inherits: []
    depends_on: ["Section 2.1, notation"]
    readings: []
  - label: "Figure 2"
    kind: "result"
    source: "own"
    statement: |2
      To solve this problem, we apply fractional factorial design shown in figure \ref{fig:DOE} to shrink the number of variants from 24 to 8, which makes the execution manageable while retaining the ability to make inferences about the untested variants by making modeling assumptions.

      \caption{Experimental Treatment Arms Implemented} \label{fig:DOE}
    inherits: ["Equation (4)"]
    depends_on: ["Section 5.1, factors and levels"]
    readings:
      - choice: "the arms, given only as an image"
        reading: "T1 (Upfront, L2, Ongoing, Generic); T2 (Spread, L1, Ongoing, Generic); T3 (Spread, L3, Weekday, Generic); T4 (Upfront, L2, Weekday, Generic); T5 (Upfront, L3, Ongoing, Merchant Rec); T6 (Spread, L2, Ongoing, Merchant Rec); T7 (Upfront, L1, Weekday, Merchant Rec); T8 (Spread, L2, Weekday, Merchant Rec)"
        evidence: "read from src/pict/mega_illustration.pdf; the In sample column of Table 5 marks the same eight policies"
      - choice: "arm sizes"
        reading: "equal arms"
        evidence: "not stated; inferred from the standard error ratios implied by Table 1"
  - label: "Section 5.3, out-of-sample arm"
    kind: "result"
    source: "own"
    statement: |2
      Evaluation of the 16 policies excluded from the experiment relies on modeling assumptions of no significant interaction terms. Such effects are likely to be small, according to the team's priors but no theory guarantees this. To empirically test this, we launch a 9th experimental arm, referred to as the ``out of sample'' arm, which is randomly chosen from the excluded 16. The idea is to compare the observed effect of this variant relative to others, and the corresponding model predicted effect to validate our framework's assumptions. The 9th arm was implemented after the other eight, and ran concurrently for a subset of the time period. So for validation comparisons below, we will use a subset of the data when all arms were concurrently active. \\

      As we described in Section \ref{subsubsec:eval}, we conducted a joint test to check if there is a statistically significant difference between our framework's predictions and observed data. Given that we have a total of eight in-sample variants and one out-of-sample variant, there are eight differences in total; $\forall i$ predicted profit change going from arm $i$ to out-of-sample arm, denoted as arm 9, versus the observed change. As a result of the joint test of differences, we obtain a p-value of $0.80$, which means that there is no detectable difference between the predictions of our framework and the observed data. This supports the validity of our framework end-to-end, especially our assumption of no interaction effects. \\
    inherits: ["Equation (4)"]
    depends_on: ["Figure 2"]
    readings:
      - choice: "which arm is held out and how the joint test is computed"
        reading: "not determined"
        evidence: "line 536 says it is randomly chosen from the excluded 16; line 310 says t-tests followed by a joint test"
  - label: "Equation (17)"
    kind: "result"
    source: "own"
    statement: |2
      Using the Promo Spread factor as an example, we first use business tradeoffs to choose a minimum detectable effect (\textit{d}) of the success metric and calculate the sample size needed for each level of this factor using the following formula:

      \begin{equation}
      n = \left[ \frac{(z_{1-\alpha}+z_{1-\beta})\sigma}{d} \right]^2
      \end{equation}


      where $\sigma$ is the standard deviation of the dependent variable. Given that Promo Spread has two levels, the total sample size needed is \textit{n} $\times$ 2. We repeat this sample-size calculation process for the other three factors and go with the largest sample size required.
    inherits: []
    depends_on: []
    readings:
      - choice: "n"
        reading: "units in each of the two levels, for a difference in means with common standard deviation sigma"
        evidence: "line 559: the sample size needed for each level; line 566: total n x 2"
      - choice: "sidedness"
        reading: "one-sided level alpha with power 1 - beta"
        evidence: "the display uses z_{1-alpha}"
  - label: "Table 1"
    kind: "result"
    source: "own"
    statement: |2
      We begin our analysis by estimating the impact of our factor levels on the business outcome metric, average profits per user, by estimating the $\hat{\beta_{fl}}$'s that are the estimates of the parameters in \eqref{eq:ourmodel} using a linear regression. Table \ref{reg:factormodel} shows these estimates, with the first level of each factor as the omitted baseline. \\

      \begin{table}
      \tiny
      \centering
      \begin{tabular}{m{3.5cm}cccc}
                 \textbf{Variable Name}                                    & \textbf{Coef} & \textbf{Std err} & \textbf{t} & \textbf{P$> |$t$|$}\\
      \midrule
      Intercept                              & 7.35231 & 23.08625 &     61.032   &          0.000        \\

      Promo Spread [Upfront]            & 0.12905 & 0.40522 &      1.414   &          0.157             \\

      Discount [Level2]                  & 0.40757 & 1.27977 &      3.648   &          0.000            \\

      Discount [Level3]                  & 0.41950 & 1.31723 &      3.253   &          0.001        \\

      Trigger Timing [weekday]  & -0.01350 & -0.04239 &     -0.147   &          0.883        \\

      Messaging [Merchant Recs]                  & -0.02732 & -0.08578 &     -0.298   &          0.766\\
      \bottomrule
       \multicolumn{5}{l}{Notes: Variables are represented as ``Factor[Level]''.} \\
       \multicolumn{5}{l}{We use data on the eight experimental arms for this estimation.}
      \end{tabular}
      \caption{Regression of Average profits per user on factor levels.}
      \label{reg:factormodel}
      \end{table}
    inherits: []
    depends_on: ["Equation (4)", "Figure 2"]
    readings: []
  - label: "Table 2"
    kind: "result"
    source: "own"
    statement: |2
      \begin{table}
      \tiny
      \centering
      \begin{tabular}{m{3.5cm}lcccccc}
      \textbf{Variable Name} & \textbf{coef} & \textbf{std err} & \textbf{t} & \textbf{P$> |$t$|$} \\
      \midrule
      Intercept                                                          & 1.25977 & 0.21980 &      5.734   &          0.000  \\

      Promo [upfront]                                         & 0.26784 & 0.16642 &      1.602   &          0.109  \\

      Discount[level3]             & 0.93321 & 0.23550 &      3.951   &          0.000   \\

      Discount[level2]           & 0.63302 & 0.20410 &      3.089   &          0.002     \\

      Trigger Timing[weekday only]                            & 0.36361 & 0.16642 &      2.176   &          0.030      \\

      Messaging[mxrec]                                           & 0.01256 & 0.16642 &      0.076   &          0.940    \\

      avg-order-spend                                                   & 0.23864 & 0.00628 &     33.103   &          0.000      \\

      Promo[upfront]$\times$avg-order-spend                          & -0.00534 & 0.00628 &     -0.998   &          0.318  \\

      avg-order-spend$\times$Discount[level3]  & -0.01947 & 0.00628 &     -2.520   &          0.012      \\

      avg-order-spend$\times$Discount[level2]  & -0.00848 & 0.00628 &     -1.237   &          0.216       \\

      Trigger Timing[weekday only]$\times$avg-order-spend                 & -0.01476 & 0.00628 &     -2.681   &          0.007       \\

      Messaging[mxrec]$\times$avg-order-spend                               & -0.00126 & 0.00628 &     -0.212   &          0.832      \\
      \bottomrule
       \multicolumn{5}{l}{Notes: Variables are represented as ``Factor[Level]''.} \\
       \multicolumn{5}{l}{We use data on the eight experimental arms for this estimation.}
      \end{tabular}
      \caption{Regression of Average profits per user on factor levels interacting with avg-order-spend.}
      \label{reg:interactionmodel}
      \end{table}
    inherits: []
    depends_on: ["Equation (6)"]
    readings: []
  - label: "Table 3"
    kind: "result"
    source: "own"
    statement: |2
      \begin{table}
      \centering
      \resizebox{\columnwidth}{1.1cm}{
      \begin{tabular}{lllllr}
      \toprule
      avg-order-spend & \multicolumn{4}{c}{Factors} & Predicted Profit  \\
      & Promo Spread & Discount & Trigger Timing & Messaging & \\
      \midrule
      $[0, 10]$ &      upfront &   level3 &      weekday only &   mxrex & $2.837 + 0.1975 \times avg-order-spend$ \\
      $[11, 24]$  &      upfront &   level3 &      weekday only &   generic & $2.824 + 0.1986 \times avg-order-spend$\\
      $[25, 26]$ &      upfront &   level3 &           ongoing &   generic & $2.461 + 0.2134 \times avg-order-spend$\\
      $[27, 48]$   &      upfront &   level2 &           ongoing &   generic & $2.160 + 0.2247 \times avg-order-spend$\\
      $[49, 75]$  &       spread &   level2 &           ongoing &   generic & $1.893 + 0.2301 \times avg-order-spend$ \\
      $[76, \infty]$  &       spread &   level1 &           ongoing &   generic & $1.260+ 0.2385 \times avg-order-spend$\\
      \bottomrule
      \end{tabular}
      }
      \caption{Optimal Policies given avg-order-spend}
      \label{tab:htepolicy}
      \end{table}
    inherits: []
    depends_on: ["Table 2"]
    readings: []
  - label: "Table 4"
    kind: "result"
    source: "own"
    statement: |2
      \begin{table}[!hbt]
      \centering
      \resizebox{\columnwidth}{3.1cm}{%
      \begin{tabular}{lllllll}
       \hline
         & Coefficient & Standard Error & Z & P-value & [0.025 & 0.975] \\ [0.5ex]
       \hline\hline
      Intercept                                                                     & 2.17916 & 0.48042 &  4.546   &  0.000  & 1.24030 & 3.11802 \\
      C(promo\_spread){[}T.upfront{]}                                               & 0.40161 & 0.34854 &  1.156   &  0.248  & -0.27946 & 1.08330 \\
      C(discount){[}Level 2{]}                                              & -0.37303 & 0.53066 &  -0.704  &  0.482  & -1.41300 & 0.66568 \\
      C(discount){[}Level 3{]}                                          & 0.17239 & 0.42390 &  0.408   &  0.683  & -0.65626 & 1.00166 \\
      C(triggering\_timing){[}T.weekday only{]}                                     & -0.02512 & 0.34854 &  -0.072  &  0.943  & -0.70650 & 0.65626 \\
      C(messaging){[}T.mxrec{]}                                                     & 0.58435 & 0.34854 &  1.681   &  0.093  & -0.09734 & 1.26542 \\
      avg-order-spend                                                                 & 0.21760 & 0.00942 &  21.420  &  0.000  & 0.19782 & 0.23864 \\
      C(promo\_spread){[}T.upfront{]}:avg-order-spend                                 & -0.00973 & 0.00628 &  -1.256  &  0.209  & -0.02512 & 0.00628 \\
      C(discount){[}Level 2{]}:avg-order-spend                                & 0.02386 & 0.01256 &  2.041   &  0.041  & 0.00000 & 0.04710 \\
      C(discount){[}Level 3{]}:avg-order-spend                            & 0.01382 & 0.00942 &  1.606   &  0.108  & -0.00314 & 0.03140 \\
      C(triggering\_timing){[}T.weekday only{]}:avg-order-spend                       & -0.00973 & 0.00628 &  -1.281  &  0.200  & -0.02512 & 0.00628 \\
      C(messaging){[}T.mxrec{]}:avg-order-spend                                       & -0.00471 & 0.00628 &  -0.611  &  0.541  & -0.01884 & 0.00942 \\
      resurrected\_dow                                                              & 0.13345 & 0.05024 &  2.707   &  0.007  & 0.03768 & 0.22922 \\
      C(promo\_spread){[}T.upfront{]}:resurrected\_dow                              & 0.02041 & 0.03768 &  0.553   &  0.580  & -0.05338 & 0.09420 \\
      C(discount){[}Level 2{]}:resurrected\_dow                             & -0.06939 & 0.05338 &  -1.302  &  0.193  & -0.17270 & 0.03454 \\
      C(discount){[}Level 3{]}:resurrected\_dow                         & -0.07065 & 0.04396 &  -1.550  &  0.121  & -0.16014 & 0.01884 \\
      C(triggering\_timing){[}T.weekday only{]}:resurrected\_dow                    & -0.01570 & 0.03768 &  -0.423  &  0.672  & -0.08792 & 0.05652 \\
      C(messaging){[}T.mxrec{]}:resurrected\_dow                                    & 0.00126 & 0.03768 &  0.037   &  0.971  & -0.07222 & 0.07222 \\
      churn\_tenure                                                                 & -0.00408 & 0.00000 &  -8.944  &  0.000  & -0.00628 & -0.00314 \\
      C(promo\_spread){[}T.upfront{]}:churn\_tenure                                 & 0.00029 & 0.00031 &  0.920   &  0.358  & -0.00000 & 0.00000 \\
      C(discount){[}Level 2{]}:churn\_tenure                                & 0.00031 & 0.00000 &  0.965   &  0.335  & -0.00000 & 0.00000 \\
      C(discount){[}Level 3{]}:churn\_tenure                            & -0.00003 & 0.00000 &  -0.076  &  0.939  & -0.00000 & 0.00000 \\
      C(triggering\_timing){[}T.weekday only{]}:churn\_tenure                       & 0.00010 & 0.00031 &  0.321   &  0.748  & -0.00000 & 0.00000 \\
      C(messaging){[}T.mxrec{]}:churn\_tenure                                       & -0.00063 & 0.00031 &  -1.559  &  0.119  & -0.00000 & 0.00012 \\
      promo\_lifetime\_orders                                                       & 0.13408 & 0.01256 &  11.266  &  0.000  & 0.10990 & 0.15700 \\
      C(promo\_spread){[}T.upfront{]}:promo\_lifetime\_orders                       & 0.00785 & 0.00942 &  0.855   &  0.393  & -0.00942 & 0.02512 \\
      C(discount){[}Level 2{]}:promo\_lifetime\_orders                      & 0.03799 & 0.01256 &  2.956   &  0.003  & 0.01256 & 0.06280 \\
      C(discount){[}Level 3{]}:promo\_lifetime\_orders                  & 0.01790 & 0.00942 &  1.659   &  0.097  & -0.00314 & 0.04082 \\
      C(triggering\_timing){[}T.weekday only{]}:promo\_lifetime\_orders             & 0.00314 & 0.00942 &  0.341   &  0.733  & -0.01570 & 0.02198 \\
      C(messaging){[}T.mxrec{]}:promo\_lifetime\_orders                             & -0.00816 & 0.00942 &  -0.893  &  0.372  & -0.02512 & 0.00942 \\
      orders\_prechurn30d                                                           & 1.04688 & 0.15386 &  6.736   &  0.000  & 0.74104 & 1.35020 \\
      C(promo\_spread){[}T.upfront{]}:orders\_prechurn30d                           & -0.21446 & 0.11304 &  -1.915  &  0.056  & -0.43332 & 0.00628 \\
      C(discount){[}Level 2{]}:orders\_prechurn30d                          & -0.41354 & 0.16642 &  -2.493  &  0.013  & -0.73790 & -0.08792 \\
      C(discount){[}Level 3{]}:orders\_prechurn30d                      & -0.16768 & 0.14444 &  -1.156  &  0.248  & -0.45216 & 0.11618 \\
      C(triggering\_timing){[}T.weekday only{]}:orders\_prechurn30d                 & 0.16579 & 0.11304 &  1.480   &  0.139  & -0.05338 & 0.38622 \\
      C(messaging){[}T.mxrec{]}:orders\_prechurn30d                                 & -0.01068 & 0.11304 &  -0.094  &  0.925  & -0.22922 & 0.20724 \\
      num\_visits\_during\_l30d\_ofchurn                                            & -0.31902 & 0.08164 &  -3.972  &  0.000  & -0.47728 & -0.16014 \\
      C(promo\_spread){[}T.upfront{]}:num\_visits\_during\_l30d\_ofchurn            & -0.02229 & 0.05966 &  -0.371  &  0.711  & -0.14130 & 0.09734 \\
      C(discount){[}Level 2{]}:num\_visits\_during\_l30d\_ofchurn           & -0.15135 & 0.08792 &  -1.734  &  0.083  & -0.32342 & 0.01884 \\
      C(discount){[}Level 3{]}:num\_visits\_during\_l30d\_ofchurn       & -0.08886 & 0.07222 &  -1.222  &  0.222  & -0.23236 & 0.05338 \\
      C(triggering\_timing){[}T.weekday only{]}:num\_visits\_during\_l30d\_ofchurn  & -0.05087 & 0.05966 &  -0.842  &  0.400  & -0.16956 & 0.06908 \\
      C(messaging){[}T.mxrec{]}:num\_visits\_during\_l30d\_ofchurn                  & -0.18338 & 0.05966 &  -3.030  &  0.002  & -0.30144 & -0.06594 \\
      num\_email\_during\_l30d\_ofchurn                                             & -0.06782 & 0.01884 &  -3.655  &  0.000  & -0.10362 & -0.03140 \\
      C(promo\_spread){[}T.upfront{]}:num\_email\_during\_l30d\_ofchurn             & 0.01225 & 0.01570 &  0.842   &  0.400  & -0.01570 & 0.04082 \\
      C(discount){[}Level 2{]}:num\_email\_during\_l30d\_ofchurn            & -0.01947 & 0.01884 &  -0.964  &  0.335  & -0.05966 & 0.01884 \\
      C(discount){[}Level 3{]}:num\_email\_during\_l30d\_ofchurn        & -0.01005 & 0.01570 &  -0.583  &  0.560  & -0.04396 & 0.02198 \\
      C(triggering\_timing){[}T.weekday only{]}:num\_email\_during\_l30d\_ofchurn   & 0.01099 & 0.01570 &  0.771   &  0.441  & -0.01570 & 0.03768 \\
      C(messaging){[}T.mxrec{]}:num\_email\_during\_l30d\_ofchurn                   & -0.00440 & 0.01570 &  -0.311  &  0.756  & -0.03140 & 0.02512 \\
      num\_push\_during\_l30d\_ofchurn                                              & -0.05118 & 0.00942 &  -4.988  &  0.000  & -0.07222 & -0.03140 \\
      C(promo\_spread){[}T.upfront{]}:num\_push\_during\_l30d\_ofchurn              & 0.00220 & 0.00942 &  0.265   &  0.791  & -0.01256 & 0.01884 \\
      C(discount){[}Level 2{]}:num\_push\_during\_l30d\_ofchurn             & 0.00220 & 0.01256 &  0.182   &  0.856  & -0.01884 & 0.02512 \\
      C(discount){[}Level 3{]}:num\_push\_during\_l30d\_ofchurn         & -0.00597 & 0.00942 &  -0.652  &  0.515  & -0.02512 & 0.01256 \\
      C(triggering\_timing){[}T.weekday only{]}:num\_push\_during\_l30d\_ofchurn    & -0.00879 & 0.00942 &  -1.079  &  0.281  & -0.02512 & 0.00628 \\
      C(messaging){[}T.mxrec{]}:num\_push\_during\_l30d\_ofchurn                    & 0.01005 & 0.00942 &  1.237   &  0.216  & -0.00628 & 0.02512 \\
      \end{tabular}%
      }
      \caption{HTE Interaction Test Results}
      \label{table:1}
      \end{table}
    inherits: []
    depends_on: ["Equation (6)"]
    readings: []
  - label: "Table 5"
    kind: "result"
    source: "own"
    statement: |2
      \begin{table}
      \centering
      \resizebox{\columnwidth}{3.1cm}{
      \begin{tabular}{cccccc}
      \toprule
      Promo\_spread & Discount & Triggering timing & Messaging &  Predicted Profit & In sample \\
      \midrule
      Upfront  &  Level3  &  Ongoing  &  Generic  & 7.90091 &  False \\

      Upfront  &  Level2  &  Ongoing  &  Generic  & 7.88897 &  True \\

      Upfront  &  Level3  &  weekday only  &  Generic  & 7.88752 &  False \\

      Upfront  &  Level2  &  weekday only  &  Generic  & 7.87558 &  True \\

      Upfront  &  Level3  &  Ongoing  &  Mxrec  & 7.87374 &  True \\

      Upfront  &  Level2  &  Ongoing  &  Mxrec  & 7.86181 &  False \\

      Upfront  &  Level3  &  weekday only  &  Mxrec  & 7.86036 &  False \\

      Upfront  &  Level2  &  weekday only  &  Mxrec  & 7.84842 &  False \\

      Spread  &  Level3  &  Ongoing  &  Generic  & 7.77188 &  False \\

      Spread  &  Level2  &  Ongoing  &  Generic  & 7.75994 &  False \\

      Spread  &  Level3  &  weekday only  &  Generic  & 7.75849 &  True \\

      Spread  &  Level2  &  weekday only  &  Generic  & 7.74656 &  False \\

      Spread  &  Level3  &  Ongoing  &  Mxrec  & 7.74472 &  False \\

      Spread  &  Level2  &  Ongoing  &  Mxrec  & 7.73278 &  True \\

      Spread  &  Level3  &  weekday only  &  Mxrec  & 7.73133 &  False \\

      Spread  &  Level2  &  weekday only  &  Mxrec  & 7.71939 &  True \\

      Upfront  &  Level1  &  Ongoing  &  Generic  & 7.48146 &  False \\

      Upfront  &  Level1  &  weekday only  &  Generic  & 7.46807 &  False \\

      Upfront  &  Level1  &  Ongoing  &  Mxrec  & 7.45429 &  False \\

      Upfront  &  Level1  &  weekday only  &  Mxrec  & 7.44091 &  True \\

      Spread  &  Level1  &  Ongoing  &  Generic  & 7.35242 &  True \\

      Spread  &  Level1  &  weekday only  &  Generic  & 7.33904 &  False \\

      Spread  &  Level1  &  Ongoing  &  Mxrec  & 7.32526 &  False \\

      Spread  &  Level1  &  weekday only  &  Mxrec  & 7.31188 &  False \\
      \bottomrule
      \end{tabular}
      }
      \caption{Predicted Profit from All policies}
      \label{tab:policypred}
      \end{table}

      Its predicted profit is greater than the highest among the eight experimental arms by 1\% and higher than the control group by 5\%.
    inherits: []
    depends_on: ["Table 1"]
    readings:
      - choice: "scale of the metric"
        reading: "values are rescaled by one undisclosed constant, so ratios are unchanged"
        evidence: "line 592: all the metric values and treatment effects are multiplied by an undisclosed constant"
symbols:
  - name: "n"
    meaning: "number of candidate policies (Section 2.1); in equation (17), units per level"
  - name: "I"
    meaning: "total number of experimental units; I{.} in equation (14) is an indicator"
  - name: "W_i"
    meaning: "the observed policy of unit i in equation (14); a binary indicator in equation (11)"
  - name: "sigma"
    meaning: "standard deviation of the outcome, assumed common across groups (line 192)"
  - name: "e"
    meaning: "e(X_i, W_i^*) = Pr(W_i = W_i^* | X_i), constant under uniform randomization (line 376)"
  - name: "tau-hat(X_i, W^A, W^B)"
    meaning: "as displayed in (9) and (10), policy A minus policy B"
```

## Setting as formalized

- `Orthogonal.lean`: arms `a : A` carry `n a` units (a real weight) and a level `lev f a : K` of each
  factor `f`. `lvlN n φ l` is the number of units at level `l` of the factor `φ`, and `lvlMean n φ l y`
  the mean of the arm means `y` over those units. `Orth n φ ψ` says `N_{lm} N = N_l N_m` for all
  levels (proportional frequencies). `unitCoef n φ l l' a = 1{φ a = l}/N_l − 1{φ a = l'}/N_{l'}` is
  the weight the difference in means puts on each unit of arm `a`. This file has the identities for
  noiseless arm means and for sums of weights.
- `Variance.lean`: units `u : U` have random outcomes `Y u`, and the assignment is fixed, so `Orthogonal.lean`
  is used with one unit per index. `AdditiveModel` is Eq. (4) with its indicators and errors.
  `Uncorrelated Y σ² P` says the outcomes are square integrable and uncorrelated, with common variance
  `σ²`. `diffMeans` is the difference in means between two levels and `policyDiff` its sum over the
  factors. The expectations and variances are Mathlib's.
- `design : Fin 8 → Fin 4 → Fin 3` is Figure 2: rows T1 to T8, columns Promo Spread (`0` Spread,
  `1` Upfront), Discount (`0, 1, 2` for Levels 1 to 3), Trigger Timing (`0` Ongoing, `1` Weekday),
  and Messaging (`0` Generic, `1` Merchant Recommendation). I read it off the figure; Table 5's
  "In sample" column marks the same eight policies (`test_design_matches_table_5_in_sample_column`).
  The design results take the same number of units in every arm. The paper does not report arm
  sizes; the standard errors implied by Table 1's `t` column fit equal arms to within 1% (finding 5).
- `SampleSize.lean`: the one-sided test rejects when the estimate exceeds `z_α` standard errors,
  and the estimate is normally distributed. `Φ` is PaperLib's `stdNormalCDF`.
- `Estimators.lean`: the nearest-neighbour estimator of (10) for given neighbour sets, and the
  transformed outcome of (11) on a probability space with a σ-algebra of characteristics.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (1) | `n = ∏ L_f` | correct; index typo (nit) | `card_policies` |
| Eq. (3) | full model has `n` unknowns | more than `n` as written (107 per set, 909 ordered); `n` with baseline coding (nit) | `full_param_count`, `full_param_count_usecase`, `reduced_param_count` |
| Eq. (4) | additive model | assumption, formalized; 9 coefficients, 6 identified (remark) | `AdditiveModel`, `additive_shift`; Python rank |
| §2.2 | resolution III aliases main effects with two-factor interactions | in part: the bias formula, and the confounding on Figure 2's design only (remark) | `aliasing_bias` |
| §2.3.1 | A/B estimator has variance `(2σ²/I) n` | correct | `variance_abTest` |
| §2.3.1 | factorial estimator has variance `(2σ²/I)∑L_f` | true under proportional frequencies (stated in the introduction) and balanced levels (not stated), for policies that differ in every factor (finding 5) | `integral_diffMeans`, `integral_policyDiff`, `cov_diffMeans`, `variance_diffMeans`, `variance_policyDiff`, `variance_policyDiff_balanced`, `design_variance_discount_13`, `design_variance_policy_13` |
| Eq. (5) | variance ratio `n/∑L_f` | correct under the same conditions (remark) | `variance_ratio_policy` |
| §2.3.1 | ratio below one "when a factor has at least 2 different levels" | false as printed (finding 6) | `sum_le_prod`, `sum_lt_prod`, `two_factor_lt`, `ratio_one_factor`, `ratio_two_by_two`, `ratio_above_one` |
| §2.3.1 | MDE is 38% of the A/B MDE | 61% (finding 3) | `mde_ratio_usecase` |
| §2.3.1, §7 | 267% increase in speed | 167% increase (finding 4) | `speed_usecase` |
| Eqs. (6)–(9) | heterogeneous-effect model, null hypothesis, loss, predicted effects | definitions; a nit in (9) | none |
| Eq. (10) | nearest-neighbour estimator is unbiased | false (finding 2) | `knn_biased` |
| Eq. (11) | transformed outcome is unbiased for the CATE | true when `A` and `B` are the only arms, with overlap (remark) | `condExp_transformedOutcome`, `transformed_outcome_three_arms` |
| Eqs. (12)–(13) | best predicted policy and its average | definitions | none |
| Eq. (14) | adjusted ERUPT | each term unbiased; not equal to the matched mean (finding 7) | `erupt_unbiased`, `erupt_eq`, `erupt_eq_matched_mean_iff`, `erupt_ne_matched_mean` |
| Eq. (15) | best level of each factor | correct under additivity | `argmax_additive` |
| Eq. (16) | per-unit best level | definition | none |
| Figure 2 | the eight-arm design | orthogonal main-effect plan, with Discount confounded with interactions | `design_injective`, `design_orth`, `design_contrast_unbiased`, `design_count`, `alias_spread_messaging`, `alias_timing_messaging`, `aliased_interaction`, `design_interaction_mean`, `design_alias_bias_level_2`, `design_alias_bias_level_3`, `design_alias_bias_spread` |
| Eq. (17) | sample size per level | factor 2 missing (finding 1) | `sample_size_power`, `sample_size_printed_power` |
| §5.3, §6.1 | validation with a ninth arm | tests 3 of 18 interaction dimensions (remark) | Python |
| Table 1 | regression on factor levels | wrong claim about significance (finding 8); scaled "Std err" column | Python |
| Tables 2–5 | regressions and predictions | consistent up to rounding; the "1%" of Table 5's text is suspected | Python |

Non-vacuity: with independent standard normal outcomes, `witness_variance_two_level` and
`witness_variance_policy` instantiate the variance results on Figure 2's design,
`witness_variance_balanced` and `witness_variance_ratio` on the full `2 × 3 × 2 × 2` factorial (variance
`18/24`, ratio `24/9`), and `witness_sample_size` instantiates (17). No witness is given for
`condExp_transformedOutcome`; a fair coin independent of everything satisfies its hypotheses.

## Findings

### 1. The sample-size formula (17) lacks a factor of 2 (moderate)

Section 5.4.2 computes "the sample size needed for each level" of a two-level factor as
`n = ((z_{1−α} + z_{1−β})σ/d)²`. The difference in means of two levels with `n` units each has variance
`2σ²/n` (`variance_two_levels`). For a normally distributed estimate the one-sided test therefore has
power `Φ(d/(σ√(2/n)) − z_α)`, which reaches `Φ(z_β) = 1 − β` if and only if `n ≥ 2((z_α + z_β)σ/d)²`
(`sample_size_power`). At the printed `n` the power is `Φ((z_α + z_β)/√2 − z_α)`, strictly less
than `1 − β` (`sample_size_printed_power`): 0.545 for a one-sided 5% test and 0.508 for a two-sided
one, against the intended 0.80 (`test_sample_size`). Put another way, the printed `n` detects `√2 d`
(`sample_size_printed`). The formula as printed is the one-sample formula. Severity moderate: a
reader who uses it runs a test with little better than even odds, but no result of the paper depends
on it, and I do not know which formula the experiment used. The inequalities are verified in Lean;
the numerical powers in Python.

### 2. The nearest-neighbour estimator is not unbiased (moderate)

After (10): "Note that the estimator above is unbiased due to the independence between user
characteristics `X_i` and the policy assignment." It is not. Take three units with characteristics
`0, 1, 3` and outcome `Y = X` under both policies, so that every unit's effect is zero. Draw one unit at
random for policy `A` and give the others `B`, so the assignment is independent of the
characteristics. With `K = 1` the estimate at `X_i = 0` is `0 − 1`, `1 − 0`, or `3 − 0`, with mean 1
(`knn_biased`; `test_knn_is_biased` enumerates it). The step that fails is from "assignment independent
of `X`" to "the two neighbourhoods are alike": the `K` nearest units on `A` and the `K` nearest on `B`
have different characteristics, and here the smaller arm has to reach further. The bias is present
even though the effect is the same for every unit, so it is not a matter of averaging the effect
over the neighbourhood (an earlier version of this note said that the claim holds for that average; it
does not). The estimator is unbiased when every neighbour has `X_u = X_i`, or, at the largest `K`, for
the average effect rather than the effect at `X_i` (hand derivation; the test checks the second in the
example). Severity moderate: a secondary claim about one of the estimators the paper mentions; the
paper's own estimates use the regression model (6). Verified in Lean.

### 3. "38% of the MDE" is the variance ratio (minor)

Section 2.3.1 derives the variance ratio `∑L_f/∏L_f` and the MDE ratio `√(∑L_f/∏L_f)`, then
says "in our use case where we break policies into 4 factors with 2, 3, 2, 2 levels,
respectively, we are able to detect an MDE which is 38% of the MDE" of the A/B test. `9/24` is
`0.375`; its square root is `0.612` (`mde_ratio_usecase`). The detectable effect is 61% of the
A/B test's, not 38%. The next paragraph's sample-size ratio `9/24` is right. Severity minor: an
arithmetic slip against the paper's own formula, in a headline number. Verified in Lean.

### 4. The speed increases by 167%, not 267% (minor)

Section 2.3.1 says the sample-size ratio "implies a 267% increase in the speed of measuring the same
MDE", and the Conclusion repeats "a 267% higher experimentation speed". `24/9 = 2.67`, so the design is
2.67 times as fast, an increase of 167% (`speed_usecase`). The "67% lower setup cost" (`1 − 8/24`) is
right. Severity minor: the same kind of slip as finding 3, in a number the paper repeats. Verified in
Lean.

### 5. The variance formula needs a balanced design (minor)

"For the `f`th factor, the variance of the difference-in-means estimator between two different
levels is `2σ²/(I/L_f)`. Hence, the variance of the sum of these difference-in-means estimators
is equal to `(2σ²/I)(∑ L_f)`." Three conditions are used and not restated there.

- **Uncorrelated contrasts.** "Hence" needs zero covariance between the factors' estimators. That
  holds when every pair of factors has proportional frequencies (`cov_diffMeans`), and the same
  condition makes each difference in means unbiased under the additive model
  (`integral_diffMeans`). The paper does state this elsewhere: the introduction describes "a
  fractional factorial orthogonal experiment design" and appeals to "the orthogonality of the assigned
  factors", and Section 5.2 to "independently randomized" factors. Without it the estimator is biased:
  dropping arm T8 from the design gives a Promo Spread contrast that picks up the Discount effect
  (`test_contrast_biased_without_orthogonality`).
- **Balanced levels.** A contrast has variance `σ²(1/N_l + 1/N_{l'})` (`variance_diffMeans`), which is
  `2σ²L_f/I` when both levels have `I/L_f` units (`variance_policyDiff_balanced`). The formula
  presupposes this, a full factorial with equal arms satisfies it, and nothing in the paper gives it
  for Figure 2.
- **Policies that differ in every factor.** A factor on which the two policies agree contributes
  nothing, so in general the sum runs over the differing factors only (`variance_policyDiff`). This
  one favours the paper: its formula is the worst case.

The paper's own design meets the first condition (`design_orth`) and not the second. Eight equal
arms cannot split three ways, and Figure 2 puts Discount Levels 1, 2, 3 in `2, 4, 2` arms
(`design_count`). So with equal arms the Discount contrasts have variance `6σ²/I` for Level 2
against Level 1 or Level 3 (weights in `design_var_discount_12` and `design_var_discount_23`), and
`8σ²/I` for Level 3 against Level 1 (`design_variance_discount_13`). A policy contrast through Levels 1
and 3 that changes every factor has variance `20σ²/I`, not `18σ²/I` (`design_variance_policy_13`);
against the A/B test's `48σ²/I` that is a ratio of `5/12`, not `3/8`.

Table 1 fits this reading. The standard errors implied by `Coef/t` are `0.0913`, `0.1117`,
`0.1290`, `0.0918`, `0.0917` for Upfront, Level 2, Level 3, Weekday, and Merchant
Recommendation. Their ratios to the first are `1.224` and `1.413` for the Discount levels, and
OLS on the design with equal arms gives `√6/2 = 1.225` and `√8/2 = 1.414`; the intercept's
`1.320` matches `√7/2 = 1.323` (`test_ols_variances_match_contrasts_and_table_1`). Severity
minor: an unstated hypothesis, and the formula understates the variance of one contrast by a quarter.
The general statements and the design's variances are verified in Lean; the equal-arms assumption is
inferred from Table 1, not stated in the paper. A footnote also mentions a no-promo control group,
which would change the arm sizes if it were counted.

### 6. When the ratio is below one (minor)

"The ratio is less than 1 when a factor has at least 2 different levels." With one two-level
factor `∑L_f = ∏L_f = 2` (`ratio_one_factor`); with two, both are `4` (`ratio_two_by_two`); with
levels `(2, 1)` a factor has two levels and the ratio `∑L_f/∏L_f` is `3/2` (`ratio_above_one`; this one
refutes only the literal "a factor", the first two also refute the reading "every factor"). What is
true: if every factor has at least two levels then `∑L_f ≤ ∏L_f` (`sum_le_prod`), strictly when there
are at least three factors (`sum_lt_prod`) or two factors that are not both two-level
(`two_factor_lt`). So equality holds only for a single factor and for `2 × 2`. Verified in Lean;
Python also enumerates up to four factors and five levels.

### 7. Adjusted ERUPT and the matched mean (minor)

After (14): "When the observational data comes from a uniformly randomized experiment, the
targeting probability becomes a constant `e`. In this case the adjusted ERUPT gives the same
evaluation as the simple average across users whose observed policy is the same as the model
suggested policy." With `m` matched units of `N`, (14) is the matched mean times `m/(eN)`
(`erupt_eq`). The two agree exactly when `m = eN` or the matched outcomes sum to zero
(`erupt_eq_matched_mean_iff`). With two units, both matched, `e = 1/2`, and `Y = 1`, (14) is `2` and
the matched mean is `1` (`erupt_ne_matched_mean`). Each term of (14) is unbiased for the outcome under
the recommended policy (`erupt_unbiased`). Since `m/(eN) → 1` by the law of large numbers, the two agree
in the limit (hand derivation); the matched mean is the self-normalized version. The rest is verified
in Lean.

### 8. Which Discount level is most significant (minor)

Section 6.2: "Within the Discount factor, Level 3 ... has the largest and most statistically
significant coefficient." In Table 1 Level 3 has coefficient `0.41950` with `t = 3.253`, and Level 2
has `0.40757` with `t = 3.648`. Level 3 is the largest and Level 2 the most significant. The reason is
finding 5: Level 3 is in two arms and Level 2 in four, so its contrast with Level 1 has a larger
variance. Read off the table (`test_table_1_most_significant_coefficient`).

### 9. Remarks

- **Eq. (11) is a two-arm formula.** With `e = P(W = W^A | X)`, unconfoundedness, and overlap, the
  transformed outcome is conditionally unbiased for the CATE when `A` and `B` are the only arms
  (`condExp_transformedOutcome`). In the eight-arm experiment the units not in `A` are in seven other
  arms, and the same formula estimates `A` against the pooled rest (`transformed_outcome_three_arms`, with
  constant outcomes). It should be applied to the units of `A` and `B` only, with `e = P(A | A or B, X)`.
  The paper does not say which is meant.
- **What the ninth arm can test.** The additive model has 6 parameters, the policy means have 24,
  so interactions span 18 dimensions. The eight arms leave 2 lack-of-fit contrasts, and a ninth
  arm adds one. The "eight differences" of Section 6.1.1 (predicted against observed change from
  each arm to the ninth) span exactly 3 dimensions for every choice of ninth arm
  (`test_validation_ranks`, exact computation), so a joint test of them has 3 degrees of freedom, and
  the validation covers 3 of the 18 interaction directions. The paper does not say which arm was
  held out or how the joint test was computed, so I cannot check the reported `p = 0.80`.
- **Confounding in the concrete design.** Discount is at Level 2 exactly when Promo Spread and
  Messaging differ (`alias_spread_messaging`), and among the other arms it is at Level 3 exactly
  when Trigger Timing and Messaging differ (`alias_timing_messaging`). A Discount main effect and
  a Spread × Messaging interaction give the same eight arm means and differ at (Upfront, Level 1,
  Ongoing, Generic) (`aliased_interaction`). Discount is the factor the paper finds most
  important, so its estimate rests fully on the no-interaction assumption. Resolution itself is not
  defined in Lean.
- **The size of the aliasing bias.** If the arm means are additive plus `γ x_a`, a factor's
  difference in means between levels `l` and `l'` is `β_{fl} − β_{fl'}` plus `γ` times the
  difference between the means of `x` at the two levels (`aliasing_bias`, under pairwise
  proportional frequencies). The formula `τ + Δπ · ḡ` of `lean/HashBias/Aliasing.lean` in the separate
  `experiment-design` repository has the same form; nothing is imported from it. On the design, the
  Spread × Messaging indicator has mean `0, 1, 0` at Discount Levels 1, 2, 3
  (`design_interaction_mean`), so the Level 2 against Level 1 contrast is `β₂ − β₁ + γ`
  (`design_alias_bias_level_2`), while Level 3 against Level 1 and the Promo Spread contrast are
  unbiased (`design_alias_bias_level_3`, `design_alias_bias_spread`).
- **Eq. (4) is over-parametrized.** Its `∑L_f = 9` indicator coefficients have rank 6 on the
  policy space (`test_additive_model_rank`, exact computation): a constant can move between factors
  (`additive_shift`). Table 1 uses the six-parameter baseline coding.
- **Rescaled tables.** Section 6 says all metric values are multiplied by an undisclosed constant.
  Table 1's "Std err" column is `3.14` times its "Coef" column, and the standard errors of Tables 2 and
  4 are whole multiples of `0.00314` (all but the smallest in Table 4), which suggests that the
  constant is `3.14` and that they were rounded to three decimals before scaling. That rounding
  accounts for the apparent mismatch between Table 2's standard errors and its `t` column
  (`test_table_2_std_errs_are_consistent_with_t`), which an earlier version of this note reported as a
  nit.

### 10. Nits

- Eq. (3): "the number of unknowns (`β`s) here will be the same as ... `n`". The display has a
  coefficient for every level combination of every ordered tuple of distinct factors: 909 terms in the
  paper's case if the pattern continues (`test_full_model_counts_ordered_and_reduced`), and
  `∏(1 + L_f) − 1 = 107` counting each set of factors once (`full_param_count`). With one level of each
  factor as the baseline, and an intercept, exactly `n` coefficients are left (`reduced_param_count`),
  and the products of indicators span the `n`-dimensional space of policy means
  (`test_full_model_dimension_is_n`). That is what the sentence means.
- Eq. (1) has the product over `l = 1, …, F` of `L_f`. The third line of the full model carries a
  stray equation number (2).
- Eq. (9): `τ̂(X_i, W^A, W^B)` is `A` minus `B`, the effect of switching from `B` to `A`; the text
  says "from policy `A` to `B`". Before Eq. (10) the text asks for the effect "of policy `B`
  relative to `A`", and the display is again `A` minus `B`.
- Eq. (10): "the estimator becomes equivalent to the estimator given by (7)". Equation (7) is the
  null hypothesis of no heterogeneity; the difference in means is meant.
- Table 1: the "Std err" column is `3.14` times the "Coef" column to the last digit, including two
  negative entries (`test_table_1_std_err_column_is_scaled_coef`), so it does not hold standard
  errors. The `t` column is unaffected.
- Section 6.2 (suspected): the best policy's "predicted profit is greater than the highest among the
  eight experimental arms by 1%". In Table 5 it is `7.90091` against `7.88897`, a gain of 0.15%. The
  1% may be against the best observed arm mean, which the paper does not report.

### Checked and correct

Eq. (1); the per-factor argmax of (15) under additivity (`argmax_additive`), whose argument applies to
(16) unit by unit; the 67% set-up saving; the orthogonality of Figure 2. Table 5 equals Table 1's
fitted values to rounding and its "In sample" column equals Figure 2
(`test_table_5_matches_table_1_and_design`). Table 3's intercepts and slopes follow from Table 2 to
rounding, and the Weekday effect changes sign at an average order spend of 24.6, "about $25" as the
text says (`test_table_3_matches_table_2`).

## Assumption ledger

Hypotheses the Lean carries that the paper does not state where it makes the claim.

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| §2.3.1 variances, Eqs. (5) and (17) | unit outcomes are square integrable and uncorrelated, with common variance `σ²` | the variance of a mean of `N` units is `σ²/N` | the common variance is stated; the rest is implied by the printed formulas |
| §2.3.1, Eq. (5), §2.2 | every pair of factors has proportional frequencies | unbiasedness and zero covariances | stated elsewhere (the introduction calls the design orthogonal); true of Figure 2 with equal arms (`design_orth`) |
| §2.3.1 (printed formula), Eq. (5) | the levels compared have `I/L_f` units | the printed `2σ²/(I/L_f)` | presupposed, never stated, and false for Discount in Figure 2 (finding 5) |
| §2.3.1 (printed formula), Eq. (5) | the two policies differ in every factor | otherwise the sum runs over the differing factors | omitted; the printed formula is the worst case |
| §2.3.1, unbiasedness | the errors are integrable with mean zero | the expectation of a difference in means | implied by Eq. (4) |
| Figure 2, §2.3.1 on the design | equal arms | counts of units from counts of arms | not stated; inferred from Table 1's `t` column |
| Eq. (5) | `σ² ≠ 0`, and the two experiments have the same number of units and the same `σ²` | the ratio of the variances | implied by the comparison |
| Eq. (11) | every unit has policy `A` or `B` | with other arms the formula compares `A` with the pooled rest | omitted (remark) |
| Eq. (11) | `δ ≤ P(A \| X) ≤ 1 − δ` for some `δ > 0`; integrable outcomes; a standard Borel space | integrability of the weighted outcome; regular conditional independence | regularity; overlap is presupposed by the division |
| Eq. (14) | `e ≠ 0`, `N ≠ 0`, `m ≠ 0` | denominators | regularity |
| Eq. (17) | the difference in means is normally distributed, with mean `d > 0`; `z_α + z_β > 0` | power is stated with normal quantiles | implied by the use of `z`; exact for normal outcomes (`witness_sample_size`), an approximation otherwise |
| Eq. (3), corrected | every factor has at least one level | natural-number subtraction | regularity |

## Upstream search

Run with `scripts/find-upstream.py`, on 2026-12-24, by the reviewer (`-s tls-review`, `-s tls-review2`)
and again for the fixes (`-s tang-lin-sahni`, log
`~/data/experiment-lib/logs/upstream-search/2026-12-24-tang-lin-sahni.txt`; terms: variance_sum,
difference in means, proportional frequen, orthogonal array, fractional factorial,
nearest.?neighbou?r, transformed outcome, sample size, minimum detectable, power, propensity).

| Ingredient | Verdict | Evidence |
|---|---|---|
| Covariance and variance of a linear combination | present | Mathlib `Probability/Moments/Covariance.lean` (`covariance_fun_sum_fun_sum`), used in `Uncorrelated.covariance_linear`. This repo's `IndepFun.variance_sum_mul` assumes pairwise independence, which is more than needed here |
| Conditional unbiasedness of inverse-probability weighting | present | PaperLib `Statistics/Causal/PotentialOutcome.lean` (`condExp_horvitzThompsonContrast_ae_eq`), used for (11) |
| Normal tail probabilities and `Φ` strictly increasing | present | PaperLib `Probability/Distributions/StdNormal/Basic.lean` (`measureReal_Ioi_gaussianReal_eq_stdNormalCDF`, `strictMono_stdNormalCDF`), used for (17) |
| Mean of an inverse-probability term, (14) | present | `ExperimentLib/Statistics/Causal/PropensityWeighting.lean` (`integral_indicator_mul_div_propensityScore_of_le`), measure-theoretic. `erupt_unbiased` is a one-line finite sum, kept because (14) needs no probability space here |
| `K` nearest neighbours | present | PaperLib `Statistics/Nonparametric/NearestNeighbors.lean` (`knnSet`). It is empty under ties; `IsNearest` allows any choice of neighbours, so the counterexample does not depend on a tie rule |
| Proportional frequencies (orthogonal main-effect plan) | partial | PaperLib `Combinatorics/OrthogonalArray/Basic.lean` (`IsOrthogonalArray`): one shared alphabet, equal frequencies, and no contrasts or variances. Figure 2 has mixed levels and an unbalanced factor. No match for `proportional frequen` |
| Difference-in-means variance under a fixed assignment with several factors | partial | Causalean `DesignBased/Estimators/DifferenceInMeans.lean` treats complete randomization with fixed outcomes and two arms |
| Sample-size formula and minimum detectable effect | absent | `minimum detectable` has no match; `sample size` matches other subjects, and in this repo `Papers/FeitBerman/SampleSize.lean`, whose hypothesis-test sample size is used for its regret |

## Not formalized

- Eqs. (6)–(9), (12), (13) and (16): model definitions and estimators with no exact claim beyond
  those above.
- §2.2 for a general resolution III design: resolution is not defined in Lean. The aliasing-bias
  formula is general, and the confounding is proved for Figure 2.
- The rank statements (additive model rank 6, the three testable interaction directions): exact
  `Fraction` rank computations in Python, not Lean.
- The numerical powers of finding 1 (floating-point computation in Python).
- The regression tables, the validation figures and the reported p-values: the data are not
  public.

## Review

Independent re-derivation, outline check, back-translation and grading on 2026-12-24 (reports in
`~/data/experiment-lib/logs/jrn-714/batch-9/tang-lin-sahni-*.md`). The re-derivation found the error
in (10) and the Table 1 text, overturned the Table 2 nit, and raised the severity of (17) and of the 267%
claim. The grading found that the variance statements of Section 2.3.1, (5), (11), and (17) were
algebra about sums of weights with no random outcome; `Variance.lean`, `SampleSize.lean`, and
`Estimators.lean` were written in response. The back-translations and grades of the statements
that are new or changed since then were written by the agent that made the changes, not by a
fresh reader. They are: `eq_3_reduced`, `eq_4_model`, `sec_2_3_1_var_ab`, all `sec_2_3_1_` aliases about
unbiasedness, covariance, and variance, `eq_5`, `eq_10_counterexample`, `eq_11`, `eq_14_iff`,
`eq_14_counterexample`, `eq_17`, and `eq_17_printed`. A second reader then graded them from the Lean on 2026-12-24
and agreed with every grade.

## Statement grades

Back-translated from the Lean (step 9), then compared with the Paper outline. "Review" says which
entries were written by a fresh reader. In the Figure 2 entries the levels are coded from 0, so
level 1 of factor 1 is the paper's Discount Level 2.

```yaml
- alias: "eq_1"
  label: "Equation (1)"
  grade: "matched"
  back_translation: |
    For every finite index set of factors and every L: factors -> naturals, the number of functions
    choosing for each f an element of {0..L_f-1} equals prod_f L_f. (A zero L_f gives 0 = 0.)
- alias: "eq_3"
  label: "Equation (3)"
  grade: "side result"
  back_translation: |
    For every finite set s of factors and every L into the naturals: (sum over nonempty subsets t of
    s of prod_{f in t} L_f) + 1 = prod_{f in s} (1 + L_f). Remarks: Counting identity only. No model
    or coefficient vector is defined, and the statement does not compare the count with prod L_f.
- alias: "eq_3_usecase"
  label: "Equation (3)"
  grade: "counterexample"
  back_translation: |
    (1+2)(1+3)(1+2)(1+2) - 1 = 107 and 2*3*2*2 = 24, in the naturals. Remarks: Numeral arithmetic;
    not formally tied to eq_3 or to any design. Natural subtraction does not truncate here.
- alias: "eq_3_reduced"
  label: "Equation (3)"
  grade: "repair"
  back_translation: |
    For every finite set s of factors with L_f >= 1 on s: the sum over all subsets t of s (the empty
    set included) of prod_{f in t} (L_f - 1) equals prod_{f in s} L_f. That is the number of
    coefficients with an intercept and one baseline level per factor; it equals the number of
    policies. Counting identity only: no regression model appears.
- alias: "eq_4_model"
  label: "Equation (4)"
  grade: "matched"
  back_translation: |
    A definition. Given levels lev_f(u), coefficients beta_f(l), errors eps_u and outcomes Y_u, all
    random variables on one space: for every unit u and every sample point, Y_u = sum_f sum_l
    1{lev_f(u) = l} beta_f(l) + eps_u. All factors share one finite level set, and a level that no
    unit of a factor has contributes nothing. No condition on the errors is part of the definition.
- alias: "eq_4"
  label: "Equation (4)"
  grade: "side result"
  back_translation: |
    Finite factor set, any level set K shared by all factors, beta: factor x level -> reals, a
    policy p: factor -> level, two distinct factors f0, f1 and a real c. Then sum_f (beta_f(p f) + c
    1{f=f0} - c 1{f=f1}) = sum_f beta_f(p f). This holds for every p. Remarks: The hypothesis f0 !=
    f1 is unused (true without it). Shows invariance under one kind of shift only.
- alias: "sec_2_2_alias"
  label: "Section 2.2, aliasing of main effects"
  grade: "weaker"
  back_translation: |
    Setting: a finite set A of arms with real weights n_a (units per arm; no sign restriction),
    levels in a set K. For a factor phi: A -> K, N_phi(l) = sum of n_a over arms with phi a = l;
    M_phi(l; y) = (sum over those arms of n_a y_a)/N_phi(l); c^phi_{l,l'}(a) = 1{phi a=l}/N_phi(l) -
    1{phi a=l'}/N_phi(l'). Orth(phi,psi): for all l, m, (weight of arms with phi=l and psi=m) *
    (total weight) = N_phi(l) N_psi(m). K and the factor set finite. Suppose every pair of distinct
    factors is Orth, total weight != 0, and factor f has N(l) != 0 and N(l') != 0. For every beta,
    gamma in R and x: A -> R, with y_a = sum_g beta_g(lev_g a) + gamma x_a: M_f(l;y) - M_f(l';y) =
    beta_f(l) - beta_f(l') + gamma (M_f(l;x) - M_f(l';x)). Remarks: x is arbitrary: no interaction,
    two-factor structure or resolution III appears. Deterministic identity on arm means; nothing is
    random.
- alias: "sec_2_3_1_var_ab"
  label: "Section 2.3.1, variance of the A/B testing estimator"
  grade: "regularity"
  back_translation: |
    The Y_u are square integrable and pairwise uncorrelated, each with variance s2, on a probability
    space. Each unit has a policy pol(u); p and q are distinct policies, each with |U|/n units, n a
    nonzero natural number. Then the variance of (mean of Y over the units on p) - (mean over the
    units on q) is (2 s2/|U|) n. The equal split is assumed only for p and q. Uncorrelated outcomes
    are what the printed formula presupposes.
- alias: "sec_2_3_1_unbiased"
  label: "Section 2.3.1, variance of the factorial estimator"
  grade: "side result"
  back_translation: |
    Units U (finite, nonempty) with a fixed level lev_f(u) of each factor; N_f(l) is the number of
    units at level l; D_f(l, l') is the mean of Y over the units at level l minus the mean over
    those at l'. Orth: for every two distinct factors f, g and all l, m, (units with lev_f = l and
    lev_g = m) * |U| = N_f(l) N_g(m). Y follows the additive model with integrable errors of mean
    zero, Orth holds, and N_f(l), N_f(l') are nonzero. Then E D_f(l, l') = beta_f(l) - beta_f(l').
- alias: "sec_2_3_1_unbiased_policy"
  label: "Section 2.3.1, variance of the factorial estimator"
  grade: "side result"
  back_translation: |
    Units U (finite, nonempty) with a fixed level lev_f(u) of each factor; N_f(l) is the number of
    units at level l; D_f(l, l') is the mean of Y over the units at level l minus the mean over
    those at l'. Orth: for every two distinct factors f, g and all l, m, (units with lev_f = l and
    lev_g = m) * |U| = N_f(l) N_g(m). Y follows the additive model with integrable errors of mean
    zero, Orth holds, and every N_f(p f), N_f(q f) is nonzero. Then E sum_f D_f(p f, q f) = sum_f
    beta_f(p f) - sum_f beta_f(q f).
- alias: "sec_2_3_1_cov"
  label: "Section 2.3.1, variance of the factorial estimator"
  grade: "side result"
  back_translation: |
    Units U (finite, nonempty) with a fixed level lev_f(u) of each factor; N_f(l) is the number of
    units at level l; D_f(l, l') is the mean of Y over the units at level l minus the mean over
    those at l'. Orth: for every two distinct factors f, g and all l, m, (units with lev_f = l and
    lev_g = m) * |U| = N_f(l) N_g(m). The Y_u are square integrable and pairwise uncorrelated, each
    with variance s2, on a probability space. If the two factors phi and psi satisfy the
    proportional-frequency identity and the four level counts are nonzero, then Cov(D_phi(l, l'),
    D_psi(m, m')) = 0.
- alias: "sec_2_3_1_var"
  label: "Section 2.3.1, variance of the factorial estimator"
  grade: "extra hypothesis"
  back_translation: |
    Units U (finite, nonempty) with a fixed level lev_f(u) of each factor; N_f(l) is the number of
    units at level l; D_f(l, l') is the mean of Y over the units at level l minus the mean over
    those at l'. Orth: for every two distinct factors f, g and all l, m, (units with lev_f = l and
    lev_g = m) * |U| = N_f(l) N_g(m). The Y_u are square integrable and pairwise uncorrelated, each
    with variance s2, on a probability space. For l != l' with N(l), N(l') nonzero: Var D(l, l') =
    s2 (1/N(l) + 1/N(l')). This is the printed 2 s2/(I/L_f) when both counts are I/L_f, which the
    paper does not state and its own design violates.
- alias: "sec_2_3_1_var_policy"
  label: "Section 2.3.1, variance of the factorial estimator"
  grade: "extra hypothesis"
  back_translation: |
    Units U (finite, nonempty) with a fixed level lev_f(u) of each factor; N_f(l) is the number of
    units at level l; D_f(l, l') is the mean of Y over the units at level l minus the mean over
    those at l'. Orth: for every two distinct factors f, g and all l, m, (units with lev_f = l and
    lev_g = m) * |U| = N_f(l) N_g(m). The Y_u are square integrable and pairwise uncorrelated, each
    with variance s2, on a probability space. If Orth holds and every N_f(p f), N_f(q f) is nonzero,
    then Var sum_f D_f(p f, q f) = s2 times the sum, over the factors with p f != q f, of 1/N_f(p f)
    + 1/N_f(q f). General in the counts.
- alias: "sec_2_3_1_var_balanced"
  label: "Section 2.3.1, variance of the factorial estimator"
  grade: "extra hypothesis"
  back_translation: |
    Units U (finite, nonempty) with a fixed level lev_f(u) of each factor; N_f(l) is the number of
    units at level l; D_f(l, l') is the mean of Y over the units at level l minus the mean over
    those at l'. Orth: for every two distinct factors f, g and all l, m, (units with lev_f = l and
    lev_g = m) * |U| = N_f(l) N_g(m). The Y_u are square integrable and pairwise uncorrelated, each
    with variance s2, on a probability space. If Orth holds, p f != q f for every factor, the L_f
    are nonzero naturals and N_f(p f) = N_f(q f) = |U|/L_f for every f, then Var sum_f D_f(p f, q f)
    = (2 s2/|U|) sum_f L_f. This is the printed formula with balance and "differ in every factor" as
    added hypotheses. L_f is not tied to the size of the level set.
- alias: "sec_2_3_1_discount_13"
  label: "Section 2.3.1, variance of the factorial estimator"
  grade: "side result"
  back_translation: |
    Eight arms with the levels of Figure 2, m >= 1 units in each, s2 nonzero. The Y_u are square
    integrable and pairwise uncorrelated, each with variance s2, on a probability space. Then the
    difference in means between Discount Levels 3 and 1 has variance 8 s2/(8m), and this is not 2
    s2/(8m/3). Shows that the balance hypothesis is needed on the paper's design.
- alias: "sec_2_3_1_policy_13"
  label: "Section 2.3.1, variance of the factorial estimator"
  grade: "side result"
  back_translation: |
    Eight arms with the levels of Figure 2, m >= 1 units in each, s2 nonzero. The Y_u are square
    integrable and pairwise uncorrelated, each with variance s2, on a probability space. Then the
    sum of the four differences in means from (Spread, Level 1, Ongoing, Generic) to (Upfront, Level
    3, Weekday, Merchant Recommendation) has variance 20 s2/(8m), and this is not (2 s2/(8m)) (2 + 3
    + 2 + 2).
- alias: "eq_5"
  label: "Equation (5)"
  grade: "extra hypothesis"
  back_translation: |
    Two experiments with the same number I of units and uncorrelated outcomes of the same nonzero
    variance s2. In the first, policies p and q have I/prod_f L_f units each. In the second, every
    pair of factors has proportional frequencies and the levels p f and q f have I/L_f units each.
    The policies differ in every factor and the L_f are nonzero naturals. Then Var(difference in
    means between p and q in the first) / Var(sum of the factors' differences in means in the
    second) = prod_f L_f / sum_f L_f. The added hypotheses are those of the balanced variance
    formula.
- alias: "sec_2_3_1_ratio_le"
  label: "Section 2.3.1, MDE ratio below one"
  grade: "repair"
  back_translation: |
    For every nonempty finite set s and L into the naturals with L_f >= 2 on s: sum_{f in s} L_f <=
    prod_{f in s} L_f. Remarks: Non-strict (equality occurs), stated on counts; no variance or ratio
    appears.
- alias: "sec_2_3_1_ratio_lt"
  label: "Section 2.3.1, MDE ratio below one"
  grade: "repair"
  back_translation: |
    If s has at least 3 elements and L_f >= 2 on s: sum_{f in s} L_f < prod_{f in s} L_f.
- alias: "sec_2_3_1_ratio_two_factor"
  label: "Section 2.3.1, MDE ratio below one"
  grade: "repair"
  back_translation: |
    For naturals a, b >= 2 not both equal to 2: a + b < a b.
- alias: "sec_2_3_1_ratio_one_factor"
  label: "Section 2.3.1, MDE ratio below one"
  grade: "counterexample"
  back_translation: |
    For the single factor with 2 levels, sum L = prod L (2 = 2). Remarks: Concrete numeric instance.
- alias: "sec_2_3_1_ratio_two_by_two"
  label: "Section 2.3.1, MDE ratio below one"
  grade: "counterexample"
  back_translation: |
    For two factors with 2 levels each, sum L = prod L (4 = 4). Remarks: Concrete numeric instance.
- alias: "sec_2_3_1_ratio_above_one"
  label: "Section 2.3.1, MDE ratio below one"
  grade: "counterexample"
  back_translation: |
    For two factors with 2 and 1 levels, prod L = 2 < sum L = 3. Remarks: Concrete instance; one
    factor has a single level.
- alias: "sec_2_3_1_mde"
  label: "Section 2.3.1, MDE of the 2 x 3 x 2 x 2 case"
  grade: "repair"
  back_translation: |
    (2+3+2+2)/(2*3*2*2) = 0.375 as reals, and 0.61 < sqrt(9/24) < 0.62. Remarks: Arithmetic only.
    That the MDE ratio is the square root of the variance ratio, and anything about '38%', is not
    stated.
- alias: "sec_2_3_1_speed"
  label: "Section 2.3.1, speed of the 2 x 3 x 2 x 2 case"
  grade: "repair"
  back_translation: |
    As reals: 24/9 = 8/3, 24/9 - 1 = 5/3, and 1 - 8/24 = 2/3. Remarks: Arithmetic only; 'speed',
    'set-up cost' and the printed 267% do not appear.
- alias: "eq_10_counterexample"
  label: "Equation (10)"
  grade: "counterexample"
  back_translation: |
    Units 0, 1, 2 with x = 0, 1, 3, and outcome x_u whichever policy unit u has. For each of the
    three assignments a (unit a on A, the other two on B) let NA(a) and NB(a) be sets of one nearest
    neighbour of the point 0 among the units on A and on B. Such sets exist, and for every choice of
    them the average over the three assignments of (Y over NA(a)) - (Y over NB(a)) is 1. The effect
    at 0 is 0, since the outcome does not depend on the policy, and the assignment is uniform
    whatever the x. So the estimator is biased although the assignment is independent of the
    characteristics.
- alias: "eq_11"
  label: "Equation (11)"
  grade: "extra hypothesis"
  back_translation: |
    A probability space (standard Borel) with a sub-sigma-algebra G (the characteristics), a binary
    treatment W (true is A, false is B) and integrable potential outcomes Y(A), Y(B). W is
    conditionally independent of (Y(A), Y(B)) given G, and for some delta > 0 the propensity e = P(W
    = A | G) lies in [delta, 1 - delta] almost surely. With Y the realized outcome, E[(1{W = A} -
    e)/(e (1 - e)) Y | G] = E[Y(A) - Y(B) | G] almost surely. The added hypothesis is that A and B
    are the only policies; the overlap condition is presupposed by the division.
- alias: "eq_11_three_arms"
  label: "Equation (11)"
  grade: "side result"
  back_translation: |
    For reals with eA != 0, eA != 1 and eA+eB+eC = 1: eA ((1-eA)/(eA(1-eA)) yA) + eB
    ((0-eA)/(eA(1-eA)) yB) + eC ((0-eA)/(eA(1-eA)) yC) = yA - (eB yB + eC yC)/(1-eA). Remarks: The
    sum-to-one hypothesis is unused. No nonnegativity on eA, eB, eC. Does not state that the right
    side differs from yA - yB.
- alias: "eq_14"
  label: "Equation (14)"
  grade: "side result"
  back_translation: |
    Finite set W, e, y: W -> R, a point w* with e(w*) != 0: sum_w e(w) (y(w) 1{w=w*} / e(w*)) =
    y(w*). Remarks: e need not be a probability (no positivity or sum to one). One term for one
    unit; the average over N units (the ERUPT estimator) and its mean are not stated.
- alias: "eq_14_eq"
  label: "Equation (14)"
  grade: "repair"
  back_translation: |
    For a finite set M of units, Y: units -> R, reals e != 0, N != 0, with |M| != 0: (sum_{i in M}
    Y_i/e)/N = (|M|/(e N)) ((sum_{i in M} Y_i)/|M|). Remarks: N is a free nonzero real, not tied to
    M or a sample. Pure algebra; 'matched' has no formal meaning (M is arbitrary).
- alias: "eq_14_iff"
  label: "Equation (14)"
  grade: "repair"
  back_translation: |
    For a finite nonempty set M of units, reals Y_i, and reals e, N nonzero: (sum_{i in M} Y_i/e)/N
    = (sum_{i in M} Y_i)/|M| if and only if |M| = e N or sum_{i in M} Y_i = 0. M stands for the
    matched units and N for the number of units.
- alias: "eq_14_counterexample"
  label: "Equation (14)"
  grade: "counterexample"
  back_translation: |
    With two units, both matched, e = 1/2 and Y = 1: (sum of 1/(1/2))/2 = 2, (sum of 1)/2 = 1, and
    the two are not equal.
- alias: "eq_15"
  label: "Equation (15)"
  grade: "matched"
  back_translation: |
    Finite factor set, levels K, beta: factor x level -> R, and a choice l* with beta_f(l) <=
    beta_f(l*_f) for all f, l. Then for every policy p: sum_f beta_f(p f) <= sum_f beta_f(l*_f).
    Remarks: The hypothesis is that l* already maximises each factor; the conclusion is termwise
    summation. Existence of l* is not claimed.
- alias: "fig_2_injective"
  label: "Figure 2"
  grade: "matched"
  back_translation: |
    Fixed design: 8 arms (0..7), 4 factors (0..3), levels in {0,1,2}. Rows (f0,f1,f2,f3): 1100,
    0000, 0210, 1110, 1201, 0101, 1011, 0111. lev_f(a) is the entry. The map from arms to rows is
    injective: the eight rows are distinct.
- alias: "fig_2_orth"
  label: "Figure 2"
  grade: "matched"
  back_translation: |
    Fixed design: 8 arms (0..7), 4 factors (0..3), levels in {0,1,2}. Rows (f0,f1,f2,f3): 1100,
    0000, 0210, 1110, 1201, 0101, 1011, 0111. lev_f(a) is the entry. For every real k and distinct
    factors f, g, Orth(lev_f, lev_g) with all weights k (see definition: N_{lm} N = N_l N_m).
    Remarks: Holds trivially at k = 0; k unrestricted. 'Equal arms' is by construction of the
    weights.
- alias: "fig_2_unbiased"
  label: "Figure 2"
  grade: "regularity"
  back_translation: |
    Fixed design: 8 arms (0..7), 4 factors (0..3), levels in {0,1,2}. Rows (f0,f1,f2,f3): 1100,
    0000, 0210, 1110, 1201, 0101, 1011, 0111. lev_f(a) is the entry. Every arm has weight k. Let k
    != 0, beta arbitrary, f a factor and l, l' levels with cnt_f(l), cnt_f(l') != 0, where cnt rows
    are f0:(4,4,0), f1:(2,4,2), f2:(4,4,0), f3:(4,4,0). With y_a = sum_g beta_g(lev_g a): M_f(l;y) -
    M_f(l';y) = beta_f(l) - beta_f(l'). Remarks: Noiseless identity, not an expectation. k may be
    negative.
- alias: "fig_2_count"
  label: "Figure 2"
  grade: "side result"
  back_translation: |
    Fixed design: 8 arms (0..7), 4 factors (0..3), levels in {0,1,2}. Rows (f0,f1,f2,f3): 1100,
    0000, 0210, 1110, 1201, 0101, 1011, 0111. lev_f(a) is the entry. For every factor f and level l
    in {0,1,2}, the number of arms with lev_f = l is cnt_f(l): (4,4,0), (2,4,2), (4,4,0), (4,4,0).
- alias: "fig_2_alias_sm"
  label: "Figure 2"
  grade: "side result"
  back_translation: |
    Fixed design: 8 arms (0..7), 4 factors (0..3), levels in {0,1,2}. Rows (f0,f1,f2,f3): 1100,
    0000, 0210, 1110, 1201, 0101, 1011, 0111. lev_f(a) is the entry. For every arm: lev_1 = 1 if and
    only if lev_0 != lev_3.
- alias: "fig_2_alias_tm"
  label: "Figure 2"
  grade: "side result"
  back_translation: |
    Fixed design: 8 arms (0..7), 4 factors (0..3), levels in {0,1,2}. Rows (f0,f1,f2,f3): 1100,
    0000, 0210, 1110, 1201, 0101, 1011, 0111. lev_f(a) is the entry. For every arm with lev_1 != 1:
    lev_1 = 2 if and only if lev_2 != lev_3.
- alias: "fig_2_resolution"
  label: "Figure 2"
  grade: "side result"
  back_translation: |
    Fixed design: 8 arms (0..7), 4 factors (0..3), levels in {0,1,2}. Rows (f0,f1,f2,f3): 1100,
    0000, 0210, 1110, 1201, 0101, 1011, 0111. lev_f(a) is the entry. (i) On every arm, 1{lev_1 = 1}
    = 1{lev_0 != lev_3}. (ii) At the policy (1,0,0,0) these two indicator functions differ. (iii)
    (1,0,0,0) is not one of the eight rows. Remarks: One confounded pair of functions; resolution is
    not defined.
- alias: "fig_2_interaction_mean"
  label: "Figure 2"
  grade: "side result"
  back_translation: |
    Fixed design: 8 arms (0..7), 4 factors (0..3), levels in {0,1,2}. Rows (f0,f1,f2,f3): 1100,
    0000, 0210, 1110, 1201, 0101, 1011, 0111. lev_f(a) is the entry. Every arm has weight k. For k
    != 0 and each level l of factor 1: M_1(l; 1{lev_0 != lev_3}) = (0,1,0)_l.
- alias: "fig_2_alias_bias_level_2"
  label: "Figure 2"
  grade: "side result"
  back_translation: |
    Fixed design: 8 arms (0..7), 4 factors (0..3), levels in {0,1,2}. Rows (f0,f1,f2,f3): 1100,
    0000, 0210, 1110, 1201, 0101, 1011, 0111. lev_f(a) is the entry. Every arm has weight k. Let k
    != 0, beta arbitrary, gamma real, y_a = sum_g beta_g(lev_g a) + gamma 1{lev_0 != lev_3}(a). Then
    M_1(1;y) - M_1(0;y) = beta_1(1) - beta_1(0) + gamma.
- alias: "fig_2_alias_bias_level_3"
  label: "Figure 2"
  grade: "side result"
  back_translation: |
    Fixed design: 8 arms (0..7), 4 factors (0..3), levels in {0,1,2}. Rows (f0,f1,f2,f3): 1100,
    0000, 0210, 1110, 1201, 0101, 1011, 0111. lev_f(a) is the entry. Every arm has weight k. Let k
    != 0, beta arbitrary, gamma real, y_a = sum_g beta_g(lev_g a) + gamma 1{lev_0 != lev_3}(a). Then
    M_1(2;y) - M_1(0;y) = beta_1(2) - beta_1(0).
- alias: "fig_2_alias_bias_spread"
  label: "Figure 2"
  grade: "side result"
  back_translation: |
    Fixed design: 8 arms (0..7), 4 factors (0..3), levels in {0,1,2}. Rows (f0,f1,f2,f3): 1100,
    0000, 0210, 1110, 1201, 0101, 1011, 0111. lev_f(a) is the entry. Every arm has weight k. Let k
    != 0, beta arbitrary, gamma real, y_a = sum_g beta_g(lev_g a) + gamma 1{lev_0 != lev_3}(a). Then
    M_0(1;y) - M_0(0;y) = beta_0(1) - beta_0(0).
- alias: "eq_17"
  label: "Equation (17)"
  grade: "repair"
  back_translation: |
    The Y_u are square integrable and pairwise uncorrelated, each with variance sigma^2, on a
    probability space. Two levels have n units each (n > 0, sigma > 0). D, the difference in means
    between them, has a Gaussian law with mean d > 0, and z_a + z_b > 0. Then P(D > z_a sqrt(Var D))
    >= Phi(z_b) if and only if n >= 2 ((z_a + z_b) sigma/d)^2. The variance 2 sigma^2/n is derived
    in the proof, not assumed; the Gaussian law is assumed. The power is that of the one-sided test
    with known variance.
- alias: "eq_17_printed"
  label: "Equation (17)"
  grade: "counterexample"
  back_translation: |
    In the setting of eq_17 with n = ((z_a + z_b) sigma/d)^2 units per level: P(D > z_a sqrt(Var D))
    = Phi((z_a + z_b)/sqrt 2 - z_a), and this is strictly less than Phi(z_b). So the printed n never
    has the intended power.
```

## Proof sketches

```yaml
- label: "Equation (1)"
  sketch: |
    A policy is a dependent function choosing one of `L f` levels for each factor `f`. Its
    cardinality is the product of the `L f` (`Fintype.card_pi`).
- label: "Equation (3)"
  sketch: |
    Expand `∏ (1 + L_f)` as a sum over all sets of factors of `∏_{f ∈ t} L_f`
    (`Finset.prod_one_add`) and split off the empty set, so with one coefficient per level
    combination of each nonempty set there are `∏ (1 + L_f) − 1` of them. At `2 × 3 × 2 × 2` that is
    `107` against `24` policies. The printed sums run over ordered tuples of factors, which gives
    still more (`909`, Python); the Lean counts each set once. The repair drops a baseline level
    from each factor and keeps an intercept: the same expansion with `L_f − 1` in place of `L_f`
    gives `∏ (1 + (L_f − 1)) = ∏ L_f`.
- label: "Equation (4)"
  sketch: |
    The model is a definition (`AdditiveModel`). For the shift, split the sum over factors into the
    original coefficients, the added indicator and the subtracted indicator. Each indicator sum
    equals `c`, so they cancel. Level coefficients can therefore move between factors without
    changing any policy mean.
- label: "Section 2.2, aliasing of main effects"
  sketch: |
    A level mean is linear in the arm means, so split `y = additive + γ x` (`lvlMean_add`,
    `lvlMean_mul_left`). The additive part gives the coefficient difference by `contrast_unbiased`,
    which uses proportional frequencies of every pair of factors. What is left is `γ` times the
    difference of the level means of `x`.
- label: "Section 2.3.1, variance of the A/B testing estimator"
  sketch: |
    The difference in means is a linear combination of the unit outcomes (`diffMeans_eq`). For
    uncorrelated outcomes its variance is `σ²` times the sum of squared weights
    (`Uncorrelated.variance_linear`, from Mathlib's `covariance_fun_sum_fun_sum`), which is `1/N_p +
    1/N_q` because no unit has both policies (`var_contrast`). With `N_p = N_q = I/n` this is
    `(2σ²/I) n`.
- label: "Section 2.3.1, variance of the factorial estimator"
  sketch: |
    The difference in means is a linear combination of the unit outcomes (`diffMeans_eq`). For
    unbiasedness, take expectations and use the identity for noiseless means (`contrast_unbiased`):
    the factor's own term returns its coefficient, and proportional frequencies make every other
    term the same at both levels. For uncorrelated outcomes with variance `σ²`, the covariance of
    two linear combinations is `σ²` times the sum of products of their weights
    (`Uncorrelated.covariance_linear`). Proportional frequencies make each cell count a product of
    margins, so this sum is zero for two factors (`cov_zero`); for one factor it is `1/N_l +
    1/N_l'`, because the two levels are disjoint (`var_contrast`). Expanding the square of the sum
    of contrasts leaves the diagonal (`var_policy_contrast`), and `N = I/L_f` gives the printed
    formula. On Figure 2 the Discount counts `2, 4, 2` give `8σ²/I` for Level 3 against Level 1 and
    `20σ²/I` for a policy contrast through those levels, so the printed formula needs a balance that
    the paper's design lacks.
- label: "Equation (5)"
  sketch: |
    Apply `variance_abTest` to the experiment with one arm per policy and
    `variance_policyDiff_balanced` to the factorial experiment. The common factor `2σ²/I` cancels
    and leaves `∏ L_f / ∑ L_f`.
- label: "Section 2.3.1, MDE ratio below one"
  sketch: |
    The printed condition fails for one two-level factor and for `2 × 2`, where sum and product are
    equal, and for levels `(2, 1)`, where the sum is larger. The repair asks every factor to have at
    least two levels: induction on the set of factors, using that the product so far is at least
    `2`, gives `∑ L_f ≤ ∏ L_f`. Removing one factor when there are at least three leaves a product
    of at least `4`, which gives the strict inequality, and the two-factor case is done directly.
- label: "Section 2.3.1, MDE of the 2 x 3 x 2 x 2 case"
  sketch: |
    The variance ratio is `9/24 = 0.375`. The MDE ratio is its square root, which squaring the
    bounds places between `0.61` and `0.62`, so the printed `38%` is the variance ratio.
- label: "Section 2.3.1, speed of the 2 x 3 x 2 x 2 case"
  sketch: |
    The sample-size ratio is `24/9 = 8/3`, so the increase in speed is `5/3`, or 167%, not the
    printed 267%. The set-up saving `1 − 8/24 = 2/3` is as printed.
- label: "Equation (10)"
  sketch: |
    Three units have `x = 0, 1, 3` and outcome `x` under both policies, so the effect is zero. The
    only unit on `A` is its own nearest neighbour. Among the units on `B`, the nearest to `0` is
    unit 1 when unit 0 is on `A`, and unit 0 otherwise; the minimality condition rules out the other
    choices. The three estimates are `0 − 1`, `1 − 0` and `3 − 0`, with mean `1`. The printed
    argument goes from independence of the assignment to unbiasedness, but the nearest units on `A`
    and on `B` still have different characteristics.
- label: "Equation (11)"
  sketch: |
    Where `0 < e < 1`, `(W − e)/(e(1 − e)) Y` equals the inverse-probability contrast `1{A} Y/e −
    1{B} Y/(1 − e)` (`transformedOutcome_eq`). PaperLib's `condExp_horvitzThompsonContrast_ae_eq`
    gives its conditional expectation under unconfoundedness and overlap. The paper cites the result
    and gives no proof. With a third arm and constant outcomes, writing out the mean gives `A`
    against the probability-weighted pool of the other two arms, so the formula needs the units of
    `A` and `B` only.
- label: "Equation (14)"
  sketch: |
    Only the recommended policy survives the indicator, and its probability cancels, so one term has
    mean `y(w*)` when `e(w*) ≠ 0`. With constant `e`, rearranging shows the estimator is the matched
    mean times `m/(eN)`; cross-multiplying, the two are equal exactly when `m = eN` or the matched
    outcomes sum to zero. Two matched units with `e = 1/2` and `Y = 1` give `2` against a matched
    mean of `1`. The printed sentence replaces the realized share of matched units with its
    expectation `e`.
- label: "Equation (15)"
  sketch: |
    Each factor's coefficient at its best level is at least its coefficient at the policy's level.
    Sum over factors.
- label: "Figure 2"
  sketch: |
    The design is an explicit `8 × 4` table, so distinctness, level counts, proportional frequencies
    and the two interaction identities are checked by `decide`. Unbiasedness is `contrast_unbiased`.
    The Spread × Messaging indicator has mean `0, 1, 0` at the three Discount levels, so by
    `aliasing_bias` an interaction of size `γ` enters Level 2 against Level 1 in full and leaves
    Level 3 against Level 1 and the Promo Spread contrast unchanged. A Discount Level 2 effect and
    that interaction agree on all eight arms and differ at a policy outside the design.
- label: "Equation (17)"
  sketch: |
    With `n` units at each level, `variance_diffMeans` gives the variance `2σ²/n`
    (`variance_two_levels`). A normally distributed estimate with mean `d` exceeds `z_α` standard
    errors with probability `Φ(d/SE − z_α)` (`power_eq`, from PaperLib's
    `measureReal_Ioi_gaussianReal_eq_stdNormalCDF`). Since `Φ` is strictly increasing
    (`strictMono_stdNormalCDF`), this is at least `Φ(z_β)` exactly when `d ≥ (z_α + z_β)σ√(2/n)`,
    and squaring gives `n ≥ 2((z_α + z_β)σ/d)²`. At the printed `n` the standard error is `√2 d/(z_α
    + z_β)`, so the power is `Φ((z_α + z_β)/√2 − z_α)`, which is smaller because `√2 > 1`. The
    printed formula uses the variance `σ²/n` of one mean instead of the difference of two.
```
