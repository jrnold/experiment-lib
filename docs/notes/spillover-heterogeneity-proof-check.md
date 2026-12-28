# Proof check: Shirani, Luo, Overman, Xiong & Bayati, "Can we validate counterfactual estimations in the presence of general network interference?" (arXiv:2502.01106v2)

Source: arXiv:2502.01106v2, LaTeX in `~/data/experiment-lib/papers/2502.01106/eprint`, downloaded
2026-12-24. Licence: arXiv non-exclusive distribution.

Read from: LaTeX source (§3 and §4.2 in full, and the parts of §4 and of Appendices B and C that the
findings use). The first check, of 2026-12-06, read the LaTeX of §§3.2, 3.3, and 4.2, and did not record the
version.

**Scope (decision of 2026-12-05).** Only the one-step variance result: the variance that random
spillover strengths add to the difference in means, for any weight law with given first two
moments, any design, any clustering, and sparse graphs. State evolution and causal message passing
are out of scope.

**Lean files**, in `ExperimentLib/Papers/SpilloverHeterogeneity/`:

- `SpilloverHeterogeneity.lean`: the exact one-step moments.
- `Dynamic.lean`: the paper's recursion, eqs. (4.6) and (4.7) at any period, the counterexample, the
  non-vanishing limit, and the bias and added-variance corollaries.
- `SpilloverHeterogeneityCLT.lean`: order bounds, consistency, and CLTs.
- `Witness.lean`: models that satisfy the hypotheses.
- `Paper.lean`: the tagged index.

## Summary

At one step the paper's variance formulas hold exactly, and Lean proves them without the Gaussian
law. The random interference matrix adds `(σ²/N)‖g‖²` to the variance of one unit's outcome and
`(σ²/N)‖g‖²(1/n_T + 1/n_C)` to that of the difference in means. The mean weights drive the bias, a
mean spillover common to all units cancels, and subtracting it does not reduce the added variance.

What is wrong:

1. **Eq. (4.7) leaves out carried noise at later periods (moderate).** The paper says that the
   variance inflation "is approximately" `(σ²/N)‖g_t‖²(1/n_T + 1/n_C)`. If the direct term `h_t`
   depends on the past outcome and the matrix persists, noise from earlier periods arrives through
   `h_t(Y_t)`, and the formula omits it. With `N = 4`, `σ² = 3`, and `h_t = Y_t`, the variance at
   time 2 is `9/2` and the formula gives `3/2`. With the same treatments in both periods the ratio
   is 4 for every `N`. A reader who uses (4.7) for a multi-period experiment with carryover would get
   the wrong variance, too small in these examples. Verified in Lean and by exact enumeration.
2. **Proposition 3.1 is false as printed (moderate; not formalized).** The coefficient of the
   interaction term should not carry the factor `M + M_t`; the recursion for the sample mean fails
   under staggered rollout (`1/4` against `3/16`); and two distinct treatment probabilities do not
   identify Algorithm 1's four coefficients. Each has an instance checked by exact computation at
   finite `N`; the step to the limit in `N` is by hand.
3. **Remarks.** Subtracting `μ Ḡ_t` cannot reduce the bias of the difference in means, because it
   does not change that estimator. The noise that "does not vanish" is per unit; the inflation of
   the difference in means is of order `1/N`. The text before (4.7) prints `τ̂^DM_t` for
   `τ̂^DM_{t+1}` (nit).

An earlier version of this note said that the scoped mathematics had no errors, and listed as a
finding that the cancellation of `μ Ḡ` needs row-constant means. Both are withdrawn. Finding 1
contradicts the first. As for the second, the paper states the condition: "while supposing
`μ^{ij} ≡ μ` for all `i, j`".

## Paper outline

First written on 2026-12-24, after the original Lean. Statements are copied from the v2 LaTeX, with
comment lines dropped. Labels are those of `Paper.lean`. Proposition 3.1 was added the same day for
finding 2, and the readings of eqs. (4.6) and (4.7) were extended for finding 1.

```yaml
estimand: "The variance that the random interference matrix adds to the difference in means at time t+1, (sigma^2/N) ||g_t||^2 (1/n_T + 1/n_C)."
settings:
  one-step:
    random: "the interference matrices A and B_t, and the observation noise"
    fixed: "the messages g_t, the direct terms h_t, the covariates, and the assignment (conditioned on)"
    law: "independent Gaussian entries with means mu^{ij}/N and variance sigma^2/N (B_t: mu_t^{ij}/N and sigma_t^2/N); zero-mean noise"
    results: ["Outcome model", "Assumption (Gaussian interference structure)", "Theorem 4.2 (Unit-level decomposition rule)", "Gaussian weights as such", "Eq. var_endogenous_noise", "Eq. var_inflation_DM", "Cancellation of the mean spillover", "Mean drives bias, variance drives variance", "Subtracting the mean spillover", "Variance does not vanish", "CLT for DM around its overall mean"]
  design:
    random: "the treatment matrix, independently of everything else"
    fixed: "the model functions and the unit attributes"
    law: "a general experimental design; Bernoulli in the main text"
    results: ["Randomized treatment assumption", "Definition (difference in means)"]
  dynamic:
    random: "the interference matrices, the treatments, the coefficients of g_t and h_t, and the noise"
    fixed: "the marginal treatment probabilities p_t"
    law: "N to infinity with a fixed number of periods; dependence across periods is allowed"
    results: ["Proposition 3.1"]
  simulation:
    random: "the interference matrix, initial outcomes, assignment, and noise"
    fixed: "N = 500, eight periods, the functions g and h, mu, sigma, and the noise standard deviation"
    law: "Bernoulli(0.25) for four periods, then Bernoulli(0.75)"
    results: ["§4.2 simulation and §4.3 to §5 methods"]
results:
  - label: "Randomized treatment assumption"
    kind: "assumption"
    source: "own"
    statement: |
      Under the randomized treatment assumption, which specifies that $\Mtreatment{}{}$ is random and independent of all other variables, each subpopulation $\batch$ constitutes a random sample from the experimental population.
    inherits: []
    depends_on: []
    readings:
      - choice: "What the treatment assignment is independent of."
        reading: "The assignment matrix is independent of the interference matrices, the noise, the covariates, and the initial outcomes."
        evidence: "The sentence says independent of all other variables. It is stated while defining subpopulations in Section 4, and the one-step variance over designs needs it."
  - label: "Outcome model"
    kind: "definition"
    source: "own"
    statement: |
      Let $\Mtreatment{t}{} := [\Vtreatment{}{0}{}| \ldots| \Vtreatment{}{t}{}]$ denote the treatment assignments up to time $t$; we represent by $\VoutcomeD{}{}{t}(\Mtreatment{t}{}) = \big(\outcomeD{}{1}{t}(\Mtreatment{t}{}), \ldots, \outcomeD{}{N}{t}(\Mtreatment{t}{})\big)^\top$ the potential outcome vector at time $t$. Consider unknown functions $\outcomeg{t}{}$ and $\outcomeh{t}{}$ which operate component-wise, and the expressions $\outcomeg{t}{}\big(\VoutcomeD{}{}{t}(\Mtreatment{t}{}), \Vtreatment{}{t+1}{}, \covar\big)$ and $\outcomeh{t}{}\big(\VoutcomeD{}{}{t}(\Mtreatment{t}{}), \Vtreatment{}{t+1}{}, \covar \big)$ represent the corresponding column vectors. Given $\VoutcomeD{}{}{0}(\Mtreatment{0}{})$ as the initial outcome vector, we consider the following specification for potential outcomes for $t=0,1,\ldots,T-1$:
      \begin{align}
          \label{eq:outcome_function_matrix}
          \VoutcomeD{}{}{t+1}(\Mtreatment{t+1}{}) =
          \big(\IM+\IMatT{t}\big)\outcomeg{t}{}\left(\VoutcomeD{}{}{t}(\Mtreatment{t}{}) ,\Vtreatment{}{t+1}{}, \covar\right)
          +
          \outcomeh{t}{}\left(\VoutcomeD{}{}{t}(\Mtreatment{t}{}) ,\Vtreatment{}{t+1}{}, \covar\right)
          +
          \Vnoise{}{t},
      \end{align}
      where $\IM$ and $\IMatT{t}$ are $N\times N$ unknown matrices capturing the fixed and time-dependent interference effects, respectively. Additionally, $\Vnoise{}{t} = \big(\noise{1}{t},\ldots,\noise{N}{t}\big)^\top$ is the zero-mean random variable  accounting for observation noise. Denoting by $\IMatl{ij}$ and $\IMatTl{ij}{t}$ the element in the $i^{th}$ row and $j^{th}$ column of $\IM$ and $\IMatT{t}$, respectively, the value $\IMatl{ij}+\IMatTl{ij}{t}$ quantifies the impact of unit $j$ on unit $i$ at time $t$.
    inherits: ["Randomized treatment assumption"]
    depends_on: []
    readings:
      - choice: "Which case the variance results cover."
        reading: "The recursion is stated for every period. The variance results take one period whose messages g_t(Y_t, W_{t+1}, X) and direct terms h_t(Y_t, W_{t+1}, X) do not depend on the interference matrices A and B_t, which always holds at t = 0."
        evidence: "For t >= 1, Y_t depends on the same A, and Theorem 4.2 treats the dependence. The scope decision of 2026-12-05 keeps the one-step case."
  - label: "Proposition 3.1"
    kind: "result"
    source: "own"
    statement: |
      Suppose that Eq. \eqref{eq:simple_function_structure} holds and for each unit~$i$ and time~$t$, and the empirical distributions of $(\mu^{i1}, \ldots, \mu^{iN})$ and
      $(\mu^{i1}_t, \ldots, \mu^{iN}_t)$
      converge weakly to the distributions of random variables $\MIM{}{}$ and $\MIM{t}{}$, respectively, as $N \rightarrow \infty$. Additionally, assume the following holds for all $t$:
      \begin{align}
      \label{eq:simple_example_quantities}
          \ABE := \E[(\MIM{}{}+\MIM{t}{}) \ABE_t],
          \quad
          \ACE := \E[(\MIM{}{}+\MIM{t}{}) \ACE_t],
          \quad
          \ADE := \E[(\MIM{}{}+\MIM{t}{}) \ADE_t],
          \quad
          \APE := \E[(\MIM{}{}+\MIM{t}{}) \APE_t].
      \end{align}
      Then, the sample mean of outcomes $\sum_{i=1}^N\outcomeD{}{i}{t}(\Mtreatment{t}{})/N$ converges almost surely to a deterministic limit as $N \to \infty$. Denoting this limit by $\AVO{}{}{t}$, it satisfies the following dynamics:
      \begin{align}
          \label{eq:simple_SE_function}
          \AVO{}{}{t+1}
          =\outcomef{}(\AVO{}{}{t},\expr_{t+1})\,,
      \end{align}
      where $\outcomef{}(a,b)=\ABE + \ACE a + \ADE b +
      \APE ab$, that plays the role of the time-invariant function characterizing the evolution of outcomes over time. Moreover, if $\OMtreatment{}{}$ and $\OMtreatment{}{}'$ share identical columns for treatment assignment at time~$t=0$ and the set of marginal expectations of $\expd_T$, $\{\expr_0, \ldots, \expr_T\}$, contains at least two distinct values, Algorithm~\ref{alg:example_algorithm} provides consistent estimator for counterfactual evolutions.
    inherits: ["Outcome model"]
    depends_on: []
    readings:
      - choice: "The functions g_t and h_t."
        reading: "Eq. (3.5): g_t = delta_t + gamma_t Y_t + theta_t W_{t+1} and h_t = lambda_t Y_t W_{t+1}, with the four coefficients of eq. (3.6) in the same order."
        evidence: "The display that the proposition cites."
      - choice: "Which designs the proposition covers."
        reading: "Any design with marginal treatment probabilities p_t, including dependence across periods."
        evidence: "Section 3.1 says the assignments may be arbitrarily correlated for any two distinct units and any time periods, and names staggered roll-out designs. The proposition adds no restriction."
  - label: "Assumption (Gaussian interference structure)"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[Gaussian interference structure]
          \label{asmp:Gaussian Interference Matrice}
          For all $i,j$, the element $\IMatl{ij}$ in the $i^{th}$ row and $j^{th}$ column of $\IM$ is an independent Gaussian random variable with mean $\mu^{ij}/N$ and variance $\sigma^2/N$. Similarly, $\IMatTl{ij}{t}$, the element in the $i^{th}$ row and $j^{th}$ column of $\IMatT{t}$, is an independent Gaussian random variable with mean $\mu^{ij}_t/N$ and variance $\sigma^2_t/N$.
      \end{assumption}
    inherits: []
    depends_on: []
    readings:
      - choice: "Whether the two matrices are independent of each other and of the rest of the model."
        reading: "All entries of A and B_t are mutually independent and independent of treatment, covariates, initial outcomes, and noise."
        evidence: "The appendix restates the assumption with i.i.d. entries independent of other components of the model, and its proof uses that independence."
  - label: "Appendix Gaussian assumption and independence"
    kind: "assumption"
    source: "own"
    statement: |
      Above, $\IMatMean{t}$ is the matrix with the element $(\mu^{ij} + \mu_t^{ij})/N$ in the $i^{th}$ row and $j^{th}$ column. With a slight abuse of notation, we consider the entries of matrices $\IM$ and $\IMatT{t}$ to have zero mean. Formally, we state the following assumption regarding the interference matrices.
      \begin{assumption}
          \label{asmp:apndx_Gaussian Interference Matrice}
          Entries of $\IM$ are i.i.d. Gaussian variables with zero mean and variance $\sigma^2/N$. Similarly, for any $t$, entries of $\IMatT{t}$ are i.i.d. Gaussian variables with zero mean and variance $\sigma^2_t/N$, independent of other components of the model.
      \end{assumption}
      Based on the fact that the time-dependent interference matrix $\IMatT{t}$ and the noise vector $\Vnoise{}{t}$ are independent of everything else in the model
    inherits: []
    depends_on: ["Assumption (Gaussian interference structure)"]
    readings:
      - choice: "Zero mean here against mean mu^{ij}/N in Assumption 3.1."
        reading: "The appendix moves the means into a separate matrix M_t with entries (mu^{ij}+mu_t^{ij})/N and keeps A and B_t centred."
        evidence: "The sentence before the appendix assumption says so."
  - label: "Theorem 4.2 (Unit-level decomposition rule)"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[Unit-level decomposition rule]
          \label{thm:outcome_decomposition}
          Suppose Assumption~\ref{asmp:Gaussian Interference Matrice} holds. For any unit~$i$ and fixed $t \in \{0, \ldots, T-1\}$, we have
          \begin{equation}
              \label{eq:outcome_decomposition_rule}
              \begin{aligned}
              \outcomeD{}{i}{t+1}(\Mtreatment{t+1}{}) =
              \;&\frac{1}{N} \sum_{j=1}^N \left(\mu^{ij}+\mu_t^{ij}\right) \outcomeg{t}{}\left(\outcomeD{}{j}{t}(\Mtreatment{t}{}), \treatment{j}{t+1}{}, \Vcovar{j} \right) +
              \outcomeh{t}{}\left(\outcomeD{}{i}{t}(\Mtreatment{t}{}), \treatment{i}{t+1}{}, \Vcovar{i} \right)
              \\
              &+
              \sqrt{\sigma^2+\sigma_t^2} \norm{\outcomeg{t}{}\left(\VoutcomeD{}{}{t}(\Mtreatment{t}{}) ,\Vtreatment{}{t+1}{}, \covar\right)} \sumvec{i}{t}  + \noise{i}{t},
              \end{aligned}
          \end{equation}
          where $\sumvec{i}{t}$ is a random variable such that $\Sumvec{}{t} := \left(\sumvec{1}{t}, \ldots, \sumvec{N}{t}\right)^\top = \sum_{i=0}^{t} \NPC{i}{t} \Vec{Z}_i$, with
           $\Vec{Z}_0, \Vec{Z}_1, \ldots, \Vec{Z}_{T-1} \in \R^N$ are i.i.d. random vectors following $\Nc(0,\frac{1}{N}\I_N)$ distribution and
          $\VNPC{}{t} = (\NPC{0}{t}, \ldots, \NPC{t}{t}, 0, \ldots, 0)^\top \in \R^N$ denotes a random vector that is correlated with $\Vec{Z}_0, \Vec{Z}_1, \ldots, \Vec{Z}_{t}$ and satisfies $\normWO{\VNPC{}{t}} = 1$. Furthermore,
          \begin{equation*}
              \Wc_1\left(\law\left(\Sumvec{}{t}\right),\Nc\left(0,\frac{1}{N} \I\right)\right) \leq c \sqrt{\frac{t \log N}{N}},
          \end{equation*}
          where $c$ is a constant independent of $N$ and $t$, $\law(\Sumvec{}{t})$ denotes the probability distribution of~$\Sumvec{}{t}$, and $\Wc_1$ is Wasserstein-1 distance.
      \end{theorem}
    inherits: ["Outcome model", "Assumption (Gaussian interference structure)"]
    depends_on: ["Appendix Gaussian assumption and independence"]
    readings:
      - choice: "The number of the theorem."
        reading: "This is Theorem 4.2 of the v2 source, which numbers theorems by section."
        evidence: "mypaper.tex calls TheoremsNumberedBySection, and this is the second theorem environment of Section 4."
  - label: "Gaussian weights as such"
    kind: "assumption"
    source: "own"
    statement: |
      For all $i,j$, the element $\IMatl{ij}$ in the $i^{th}$ row and $j^{th}$ column of $\IM$ is an independent Gaussian random variable with mean $\mu^{ij}/N$ and variance $\sigma^2/N$.
    inherits: []
    depends_on: ["Assumption (Gaussian interference structure)"]
    readings:
      - choice: "Whether this is a separate statement in the paper."
        reading: "It is not. The label records that the Gaussian law in Assumption 3.1 is not instantiated in Lean, which uses only its first two moments."
        evidence: "Paper.lean paper_not_formalized docstring; the paper has no result of this name."
  - label: "Simplified decomposition (Section 4.2)"
    kind: "definition"
    source: "own"
    statement: |
      We now discuss several implications of Theorem~\ref{thm:outcome_decomposition}. For expositional clarity, we assume a time-invariant network structure and set $\mu^{ij}_t=0$ and $\sigma_t=0$ for all $t$, while supposing $\mu^{ij}\equiv \mu$ for all~$i,j$. Then, the only heterogeneity in the network structure arises from i.i.d.\ Gaussian random variables with variance $\sigma^2/N$, while $\mu$ reflects the average intensity of interactions (see Assumptions~\ref{asmp:Gaussian Interference Matrice}). Omitting the explicit outcome--treatment dependence in the notation, Eq.~\eqref{eq:outcome_decomposition_rule} reduces to
      \begin{equation}
      \label{eq:obs_simplified_decomp}
          \outcomeD{}{i}{t+1}
          =
          \underbrace{\mu \,\bar G_t}_{\text{global interference}}
          \;+\;
          \underbrace{\outcomeh{t}{}\big(\outcomeD{}{i}{t}, \treatment{i}{t+1}{}, \Vcovar{i}\big)}_{\text{unit/direct term}}
          \;+\;
          \underbrace{\sigma \,\norm{\outcomeg{t}{}\!\left(\VoutcomeD{}{}{t},\Vtreatment{}{t+1}{},\covar\right)} \sumvec{i}{t}}_{\text{network heterogeneity noise}}
          \;+\;
          \noise{i}{t},
      \end{equation}
      where $\displaystyle \bar G_t := \frac{1}{N}\sum_{j=1}^N \outcomeg{t}{}\!\big(\outcomeD{}{j}{t}, \treatment{j}{t+1}{}, \Vcovar{j}\big)$. By Theorem~\ref{thm:outcome_decomposition}, we can approximately view $\sumvec{i}{t}$ as an additive, mean-zero perturbation with variance of order $1/N$.
    inherits: ["Assumption (Gaussian interference structure)"]
    depends_on: ["Theorem 4.2 (Unit-level decomposition rule)"]
    readings:
      - choice: "Standing simplification for the rest of the discussion."
        reading: "mu_t^{ij} = 0, sigma_t = 0, and mu^{ij} = mu for all i, j."
        evidence: "Stated in the first lines of the passage."
  - label: "Definition (difference in means)"
    kind: "definition"
    source: "own"
    statement: |
      \[
      \widehat{\tau}^{\,\mathrm{DM}}_{t+1}
      =
      \frac{1}{n_\Tc}\sum_{i\in \Tc}\outcomeD{}{i}{t+1}
      -
      \frac{1}{n_\Cc}\sum_{i\in \Cc}\outcomeD{}{i}{t+1},
      \]
      with $\Tc$ and $\Cc$ representing the treatment and control groups, respectively.
    inherits: []
    depends_on: []
    readings:
      - choice: "Which assignment defines the two groups."
        reading: "T and C are the units treated and untreated at time t+1, with sizes n_T and n_C, both nonempty."
        evidence: "The estimator is indexed t+1 and the displayed averages divide by n_T and n_C."
  - label: "Eq. var_endogenous_noise"
    kind: "result"
    source: "own"
    statement: |
      Consequently, the third term in \eqref{eq:obs_simplified_decomp} behaves like additional noise with variance
      \begin{equation}
      \label{eq:var_endogenous_noise}
          \frac{\sigma^2}{N}\,
          \norm{\outcomeg{t}{}\!\left(\VoutcomeD{}{}{t},\Vtreatment{}{t+1}{},\covar\right)}^2.
      \end{equation}
    inherits: ["Assumption (Gaussian interference structure)", "Simplified decomposition (Section 4.2)"]
    depends_on: ["Theorem 4.2 (Unit-level decomposition rule)"]
    readings:
      - choice: "What the variance conditions on."
        reading: "The variance is over the interference matrix, given the messages g_t and the assignment."
        evidence: "The norm of g_t is treated as a constant in the display. At t = 0 this is exact; for t >= 1 g_t can depend on the same matrix and the claim rests on the approximation of Theorem 4.2. The Lean states the condition on g_t as a hypothesis."
  - label: "Variance does not vanish"
    kind: "result"
    source: "own"
    statement: |
      Note that $\norm{\outcomeg{t}{}\!\left(\VoutcomeD{}{}{t}, \Vtreatment{}{t+1}{}, \covar\right)}^2$ also scales with $N$, implying that the term in Eq.~\eqref{eq:var_endogenous_noise} does not vanish as $N \to \infty$.
    inherits: ["Simplified decomposition (Section 4.2)"]
    depends_on: ["Eq. var_endogenous_noise"]
    readings:
      - choice: "Which term does not vanish."
        reading: "The per-unit noise variance of eq. var_endogenous_noise, not the variance of the difference in means."
        evidence: "The sentence names the term in that equation."
      - choice: "Nondegeneracy needed for the norm to be of order N."
        reading: "The average of g_t(...)^2 over units has a positive limit."
        evidence: "Appendix assumption on initials (asmp:BL-bound on initials) takes the limit of (sigma^2+sigma_0^2)/N times the sum of g_0^2 to be a positive deterministic number."
  - label: "Cancellation of the mean spillover"
    kind: "result"
    source: "own"
    statement: |
      In Eq.~\eqref{eq:obs_simplified_decomp}, the global interference term is equal to $\mu\,\bar G_t$ for every $i$ and cancels in the difference.
    inherits: ["Simplified decomposition (Section 4.2)"]
    depends_on: ["Definition (difference in means)"]
    readings:
      - choice: "Which means the cancellation covers."
        reading: "mu^{ij} = mu for all i, j, so the mean spillover is the same number for every unit."
        evidence: "The passage opens by supposing mu^{ij} equal to mu for all i, j. The paper claims no cancellation for general mu^{ij}."
  - label: "Eq. var_inflation_DM"
    kind: "result"
    source: "own"
    statement: |
      Using \eqref{eq:var_endogenous_noise} and the approximation $\sumvec{i}{t}\stackrel{\mathrm{approx}}{\sim} \Nc(0,1/N)$, the interference-induced variance inflation of $\widehat{\tau}^{\,\mathrm{DM}}_t$ is approximately
      \begin{equation}
      \label{eq:var_inflation_DM}
          \frac{\sigma^2}{N}\,
          \norm{\outcomeg{t}{}\!\left(\VoutcomeD{}{}{t},\Vtreatment{}{t+1}{},\covar\right)}^2
          \left(\frac{1}{n_\Tc}+\frac{1}{n_\Cc}\right),
      \end{equation}
      in addition to the variance contributed by observation noise $\noise{i}{t}$.
    inherits: ["Assumption (Gaussian interference structure)", "Simplified decomposition (Section 4.2)"]
    depends_on: ["Eq. var_endogenous_noise", "Definition (difference in means)", "Cancellation of the mean spillover"]
    readings:
      - choice: "The time index of the estimator."
        reading: "The formula is the inflation of the estimator at time t+1, although the text prints t."
        evidence: "The estimator just defined has index t+1 and the formula uses g_t, which drives the outcomes at t+1. A typo."
      - choice: "Sense of \"approximately\"."
        reading: "Given the assignment, the weight-driven variance of the difference in means is (sigma^2/N) times the squared norm of g_t times (1/n_T + 1/n_C), with an error that comes from approximating the Sumvec entries as N(0,1/N)."
        evidence: "The paper derives the formula from that approximation. At t = 0 Theorem 4.2 has Sumvec equal to Z_0, which is exactly N(0, I/N), and the formula is exact. For t >= 1 with h_t depending on Y_t the display also leaves out noise that h_t(Y_t) carries, which the approximation does not account for (finding 1)."
  - label: "Mean drives bias, variance drives variance"
    kind: "result"
    source: "own"
    statement: |
      That means the heterogeneity of the (unknown) interference, captured by $\sigma$, acts as extra noise even when the estimator ignores interference. However, the price of ``ignoring'' $\mu\,\bar G_t$ is that $\widehat{\tau}^{\,\mathrm{DM}}_{t+1}$ incurs a bias in estimating any counterfactual $\CFE{\OMtreatment{}{}'}{}{t+1}$, depending on the magnitude of $\mu\,\bar G_t$ at treatment level $\OMtreatment{}{}'$.
      These observations lead to the following takeaways. First, $\mu$ primarily drives \emph{bias}, whereas $\sigma$ primarily drives \emph{variance} through network heterogeneity noise.
    inherits: ["Simplified decomposition (Section 4.2)"]
    depends_on: ["Eq. var_inflation_DM", "Cancellation of the mean spillover"]
    readings:
      - choice: "Meaning of \"primarily drives\"."
        reading: "At one step the expectation of the difference in means over the matrix depends on the weights through their means only, and the added variance through their variances only."
        evidence: "Eq. obs_simplified_decomp puts mu only in a mean term and sigma only in a centred noise term."
  - label: "Subtracting the mean spillover"
    kind: "result"
    source: "own"
    statement: |
      Second, structural knowledge of the average interaction term captured by $\mu$ enables us to estimate and subtract the first term in \eqref{eq:outcome_decomposition_rule} and reducing bias. However, this does not reduce the variance contribution in \eqref{eq:var_inflation_DM}, as it originates from $\sigma$ and the near-Gaussian perturbations~$\Sumvec{}{t}$.
    inherits: ["Simplified decomposition (Section 4.2)"]
    depends_on: ["Eq. var_inflation_DM", "Mean drives bias, variance drives variance"]
    readings:
      - choice: "Which variance is unchanged."
        reading: "The weight-driven variance given the assignment, as in eq. var_inflation_DM."
        evidence: "The sentence refers to that equation."
      - choice: "Which estimator has its bias reduced."
        reading: "Not the difference in means: subtracting a term common to all units leaves it unchanged. The sentence is read as being about estimators that model the interaction term, such as Algorithm 1."
        evidence: "The sentence names no estimator, and the paper later says that strategies like Algorithm 1 address the bias by modeling the interference structure."
  - label: "CLT for DM around its overall mean"
    kind: "result"
    source: "own"
    statement: |
      Then, $\widehat{\tau}^{\,\mathrm{DM}}_{t+1}$ behaves ``as if'' there were no interference but with \textit{inflated noise}.
    inherits: ["Simplified decomposition (Section 4.2)"]
    depends_on: ["Cancellation of the mean spillover"]
    readings:
      - choice: "Whether the paper states a central limit theorem for the difference in means."
        reading: "It states none. This label records a Lean extension that was not done; the quoted sentence is the nearest text."
        evidence: "A search of the source finds no CLT claim for the difference in means."
  - label: "§4.2 simulation and §4.3 to §5 methods"
    kind: "result"
    source: "own"
    statement: |
      We consider a simple outcome specification where
      $\outcomeh{t}{}\big(
      \outcomeD{}{i}{t}(\Mtreatment{t}{}),
      \treatment{i}{t+1}, \Vcovar{i}
      \big)=1-1.2\treatment{i}{t+1}$
      and
      $\outcomeg{t}{}\big(
      \outcomeD{}{i}{t}(\Mtreatment{t}{}),
      \treatment{i}{t+1}, \Vcovar{i}
      \big)=\treatment{i}{t+1}$.
      The experiment runs for eight time periods with a population of $N=500$ units. The treatment assignment for each unit follows a Bernoulli distribution, with probability $0.25$ for the first four periods and $0.75$ for the remaining four periods. Finally, the standard deviation of the observation noise is set to $\sigma_\epsilon=0.1$.

      We perform two sets of simulations on the effect of interference matrix parameters $\mu$ and~$\sigma$ and display the results in Figure~\ref{fig:dm_simulation}. In the first set (left panel), we fix $\mu=0.04$ and vary $\sigma \in \{0.1,,0.2,,0.4,,0.8,,1.6\}$. In the second set (right panel), we fix $\sigma=0.5$ and vary $\mu \in \{0.01,,0.02,,0.04,,0.08,,0.16,,0.32\}$. For each configuration, we compute the ground‑truth TTE and the DM estimate at the final time period.
      The simulation results in Figure~\ref{fig:dm_simulation} empirically validate our theoretical findings. The left panel shows that when $\mu$ is fixed and $\sigma$ increases, the variance of the DM estimator grows, while its squared bias remains constant. This demonstrates that network heterogeneity, parameterized by~$\sigma$, inflates the variance of simple estimators. In contrast, the right panel shows that when $\sigma$ is fixed and $\mu$ increases, the squared bias grows, dominating the MSE.
      Strategies like Algorithm~\ref{alg:example_algorithm} address this bias by modeling the unknown interference structure.
    inherits: []
    depends_on: ["Definition (difference in means)"]
    readings:
      - choice: "What the label covers."
        reading: "The simulation of Section 4.2 (Figure dm_simulation) and the methods of Sections 4.3 to 5. None is formalized."
        evidence: "The paper_not_formalized docstring names both; the figure itself sits in Section 4.2, not in 4.3 to 5."
symbols:
  - name: "A, B_t"
    meaning: "fixed and time-dependent interference matrices (macros IM and IMatT); B_t is not A_t"
  - name: "sigma^2/N"
    meaning: "variance of one entry of A; sigma^2 itself is N times that"
  - name: "||g_t||^2"
    meaning: "squared Euclidean norm of the N-vector of messages, not divided by N"
  - name: "Sumvec_t, sumvec_t^i"
    meaning: "near-Gaussian vector with law close to N(0, I/N), and its ith entry; variance 1/N, not 1"
  - name: "bar G_t"
    meaning: "average of the messages over all N units"
  - name: "n_T, n_C"
    meaning: "numbers of treated and control units"
```

## Findings

### 1. Eq. (4.7) omits noise carried through the direct term (moderate)

**Printed.** "Using (4.6) and the approximation `ξ_t^i ~ N(0, 1/N)`, the interference-induced
variance inflation of `τ̂^DM_t` is approximately" `(σ²/N)‖g_t(Y_t, W_{t+1}, X)‖²(1/n_T + 1/n_C)`, "in
addition to the variance contributed by observation noise" (`Main_results.tex:205-214`), for a
general period `t`.

**What holds.** If neither `g_t(Y_t, …)` nor `h_t(Y_t, …)` depends on the interference matrix, the
formula is exact given the assignment (`var_dim_outcomePath`). That is always so at `t = 0`
(`var_dim_outcomePath_one`), where the paper's approximation is not needed, and at every period of
the paper's own simulation, where `g = w` and `h = 1 − 1.2w` ignore past outcomes
(`var_dim_simulation`).

**What fails.** For `t ≥ 1`, `h_t(Y_t)` can carry the noise of earlier periods. Take a persistent
matrix `A` with mean-zero entries, `B_t = 0`, `Y_0 = 0`, `g_t = W_{t+1}`, `h_t = Y_t`, and no
observation noise. Then `Y_2 = A(W_1 + W_2)`, and the variance of the difference in means has
`‖W_1 + W_2‖²` where (4.7) has `‖W_2‖²` (`var_dim_carried`). With `N = 4`, `σ² = 3`,
`W_1 = (1,1,0,0)`, and `W_2 = (1,0,1,0)`, that is `9/2` against `3/2`.

**Why the word "approximately" does not cover it.** The approximation that the paper names is that of
`ξ_t` by a normal vector, whose error Theorem 4.2 bounds by a rate that vanishes in `N`. With
`W_1 = W_2` the variance is four times (4.7) for every `N` (`var_dim_carried_const`). Reading (4.7)
as conditional on `Y_t` does not help: in the same example `Y_2 = 2Y_1`, so the conditional variance
is zero and (4.7) is positive (by hand).

**Eq. (4.6) is not affected**: it is the variance of the third term of (4.5) alone. Lean proves it
under the condition that the messages `g_t` are free of the matrix (`var_networkNoise`); `h_t` may
depend on it. For other periods the paper's claim is approximate and rests on Theorem 4.2, which was
not checked.

**Severity.** Moderate: the formula is a secondary claim, the paper calls it approximate, and the
conclusion that `σ` inflates the variance survives. The verdict is `conditional`, with the one-step
condition as the added hypothesis.

**Basis.** Lean, for two-point entries. The mirror test repeats the numbers over all `2^16` sign
matrices in exact arithmetic. That Gaussian entries give the same variances is by hand: the outcomes
are linear in the matrix, so only its second moments enter.

### 2. Proposition 3.1 is false as printed (moderate, not formalized)

The proposition takes `g_t = δ_t + γ_t Y_t + θ_t W_{t+1}` and `h_t = λ_t Y_t W_{t+1}` (eq. (3.5))
and claims `ν_{t+1} = δ + γν_t + θp_{t+1} + λν_t p_{t+1}` for the limit `ν_t` of the sample mean.

- **(i) The interaction coefficient.** Eq. (3.6) sets `λ = E[(M + M_t)λ_t]`. But `λ_t Y_t W_{t+1}`
  is the direct term `h_t`, and the outcome model multiplies only `g_t` by the interference matrix
  (`Problem_Setup.tex:52-57`), so the coefficient should be `E[λ_t]`. Instance: `μ^{ij} = 2`,
  `σ = 0`, `λ_t = 1`, the other coefficients zero, `Y_0 = 1`, and `p_1 = 1/2`. The sample mean at
  time 1 is `1/2`, and (3.7) gives `1`. The appendix's version of the example takes the coefficients
  of `h` without the factor (`APPENDICES.tex:3786-3797`).
- **(ii) The recursion.** Eq. (3.7) replaces the average of `Y_t W_{t+1}` by the product of the
  averages. That needs `Y_t` and `W_{t+1}` to be uncorrelated across units, and `Y_t` depends on
  `W_t`. The paper allows assignments to be "arbitrarily correlated" across time periods and names
  staggered roll-out designs (`Problem_Setup.tex:34`). Instance: `Y_{t+1} = Y_t W_{t+1}`, `Y_0 = 1`,
  `W_1 ≤ W_2`, `p_1 = 1/4`, and `p_2 = 3/4`. Then `Y_2 = W_1`, whose mean is `1/4`, and (3.7) gives
  `3/16`. Assignments that are independent across periods avoid this.
- **(iii) Identification.** The proposition says that Algorithm 1 is consistent when
  `{p_0, …, p_T}` contains two distinct values. Instance: `p_0 = 0` and `p_t = 1/2` for `t ≥ 1`, with
  `μ = 1`, `h = 0`, `σ = 0`, and `Y_0 = 0`. The regressor `p_{t+1}` is then constant, and the design
  matrix with columns `1, ν_t, p_{t+1}, ν_t p_{t+1}` has rank 2. The models `g = w` and `g = 1/2`
  give the same outcomes for every unit when exactly half the units are treated each period, but
  under treatment of everyone the outcomes are `1` and `1/2`. So no estimator can be consistent under
  both. The missing hypothesis is the one that Proposition C.1 states, that `X'X` is invertible
  (the limiting matrix must be invertible too). The text after Proposition C.1 says that two
  distinct values among the probabilities that enter the regression "should suffice"
  (`APPENDICES.tex:4072`). That excludes this instance but is not enough either: with `T = 2` there
  are two equations for four coefficients (by hand). Two values can suffice: the test has a model
  with `1/4` for four periods, then `3/4` for four, whose design matrix has rank 4.

**Severity.** Moderate: the proposition is illustrative, and the formal route is Theorem B.1 and
Appendix C, but Algorithm 1 is what a practitioner would copy, and (ii) and (iii) affect it.

**Basis.** Each instance is computed exactly in the mirror test on finite populations whose treated
shares equal the `p_t`. That the same values hold in the limit is by hand: with `σ = 0`, repeating
the pattern of units leaves the sample means unchanged. The corrected coefficient and the sufficient
condition in (ii) are also by hand. Nothing here is in Lean.

### 3. Subtracting the mean spillover does not change the difference in means (remark)

The paper says that knowing `μ` "enables us to estimate and subtract the first term in (4.4) and
reducing bias", and that this does not reduce the variance contribution in (4.7). The second part is
right. The first part names no estimator. For the difference in means with `μ^{ij} ≡ μ`, the first
term is common to all units, so subtracting it changes nothing (`dim_sub_common`), and the bias
remains. We read the sentence as being about estimators that model the interaction term, as
Algorithm 1 does, so this is a remark and not an error. Basis: Lean.

### 4. "Does not vanish" is about per-unit noise (remark)

The paper says so itself: the term in (4.6) does not vanish. Lean proves that it tends to
`σ²c > 0` when `σ² > 0` and `‖g‖²/N → c > 0`. The next sentence speaks of "this persistence of noise"
for the difference in means. That inflation is (4.6) times `1/n_T + 1/n_C`, so it is of order `1/N`
when both arms are a fixed share of `N` and `‖g‖²` is of order `N`, the same order as the
contribution of observation noise. Basis: Lean (`tendsto_unit_noise`, `hetVar_dense_bounds`).

### 5. Time index (nit)

The sentence before (4.7) names `τ̂^DM_t`; the estimator just defined is `τ̂^DM_{t+1}`, and the
formula uses `g_t`, which enters the outcomes at `t + 1`. Not tagged separately.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Eqs. (4.6) and (4.7), "Mean drives bias, variance drives variance" | The messages `g_t` of the period do not depend on the interference matrix | The variance is computed with `‖g_t‖²` fixed | Omitted by the paper for `t ≥ 1` |
| Eq. (4.7), "Mean drives bias, variance drives variance" | The direct terms `h_t` of the period do not depend on the matrix | Otherwise earlier noise is carried in, and the formula fails | Omitted by the paper (finding 1); witness `var_dim_simulation` |
| Every variance result | Distinct entries are uncorrelated, with the stated variances | Rows and entries add up | Weaker than Assumption 3.1 |
| Every result over the weights | The weights live on a finite probability space (`FiniteDesign`) | The library's designs are finite | A Gaussian matrix is not an instance |
| Eqs. (4.6) and (4.7) | Initial outcomes, covariates, and observation noise are fixed | The variance is over the matrix only | Implied: the appendix takes the matrices independent of them (`APPENDICES.tex:357`, `:524`) |
| Eq. (4.7) over a design, and the bias results | The weights are independent of the assignment | Law of total variance | Stated in the paper (`Main_results.tex:6`) |
| Eq. (4.7) given the assignment | Both arms are nonempty | The formula divides by `n_T` and `n_C` | Presupposed by the formula |
| Eq. (4.7) over a design, and the bias results | The difference in means is `0` when an arm is empty | `dim` is a total function | Convention. The paper's Bernoulli design can draw an empty arm, where its estimator is undefined |
| Cancellation, `bias_dim_tte_rowConst` | `∑ₖ mᵢₖ gₖ` is the same for every unit | The mean spillover must be common | Implied by the paper's `μ^{ij} ≡ μ` |
| `bias_dim_tte_rowConst` | The population is nonempty | Averages divide by `N` | Presupposed |
| Variance does not vanish | `σ² > 0` and `‖g‖²/N → c > 0` | A positive limit | The reading of "also scales with `N`"; Assumption B.2 (iii) states such a limit at `t = 0` |

The extensions that the paper does not have (CLTs, consistency, graphs) carry hypotheses of their
own, in their docstrings.

## What is formalized

| Result | Verdict | Severity | Main declarations |
|---|---|---|---|
| Outcome model, eq. (3.2) | asStated | none | `outcomePath`, `outcomePath_succ`, `var_linEst_spill` |
| Eq. (4.6), `var_endogenous_noise` | conditional | none | `var_networkNoise`, `var_unit_spill` |
| Eq. (4.7), `var_inflation_DM` | conditional | moderate (finding 1) | `var_dim_outcomePath`, `var_dim_outcomePath_one`, `var_inflation_DM_counterexample`, `var_dim_carried_const`, `var_dim_spill` |
| Cancellation of the mean spillover | asStated | none | `dim_add_common`, `dim_spill_rowConstMean` |
| Mean drives bias, variance drives variance | conditional | none | `bias_dim_tte`, `bias_dim_tte_rowConst`, `var_dim_added` |
| Subtracting the mean spillover | asStated | remark (finding 3) | `var_dim_sub_common`, `dim_sub_common` |
| Variance does not vanish | asStated | remark (finding 4) | `tendsto_unit_noise`, `hetVar_dense_bounds` |

"Mean drives bias, variance drives variance" is `conditional` because the paper states it for a
general period and the Lean covers one step, as for (4.6) and (4.7). It carries no finding, since the
paper says "primarily drives". Results not listed have severity `none`, apart from Proposition 3.1
(moderate).

Extensions that the paper does not have, and that are not tagged:

- **Sparse graphs:** `hetVar_graph`, `hetVar_graph_arms`, `E_hetVar_graph_balanced` and its variants,
  `hetVar_graph_bounds`.
- **Reweighting:** no reweighting beats the difference in means when every unit has the same noise
  (`reweight_hetVar_ge`, `hetVar_le_reweight`), but on a sparse graph one can remove the term
  (`reweight_sparse_removes`).
- **Asymptotics:** Chebyshev consistency (`tendsto_pr_dev_dim_spill`), a CLT given the assignment
  (`clt_dim_spill_cond`, `clt_dim_spill_bounded`), and a joint CLT for the conditionally standardized
  statistic (`clt_dim_spill_mix`). The entries are independent, so Causalean's fixed-degree
  `stein_cdf_clt_of_depGraph` suffices.
- **Outcome noise and unit-level random strengths:** `var_dim_spill_noise_cond`,
  `var_dim_unitCoef_cond`. The first has no nontrivial witness for its joint hypotheses on weights
  and noise; zero noise satisfies them.

## What is not formalized, and why

- **Assumption 3.1 and Gaussian weights.** A Gaussian matrix is not a `FiniteDesign`. The label for
  the assumption points to `twoPoint_moments`, a substitute: independent two-point weights realize
  every mean and every nonnegative variance.
- **Theorem 4.2**, the unit-level decomposition rule and its Wasserstein bound. It needs approximate
  message passing, which the scope excludes. Its proof was not checked.
- **Proposition 3.1.** Out of scope, and false as printed (finding 2).
- **A CLT for the difference in means around its overall mean.** The paper states none.
- **The simulation of §4.2 and the methods of §§4.3 to 5.**
- **The other numbered results**, out of scope and not checked: Assumptions 3.2 and 3.3, Theorems 3.1
  and 4.1, Corollary 4.1, Assumptions B.1 to B.3, Lemmas B.1 to B.7, Theorem B.1, Corollary B.1,
  Assumptions C.1 to C.5, Theorem C.1, Proposition C.1, Assumption D.1, Theorems E.1 and E.2, and
  Lemmas E.1 and E.2. The numbers were derived by counting the environments of the v2 source, which
  numbers by section; `Paper.lean` gives the LaTeX label or the subject of each.

## Upstream search

Logs are in `~/data/experiment-lib/logs/upstream-search/`, dated 2026-12-24, with the slugs given.

- **Variance of a linear combination over a finite design: present.** Causalean's
  `FiniteDesign.Var_linear_comb`, used in `spill_var_sum_uncorr` (`spillover-fixes-var`).
- **Law of total variance over a design and independent weights: present** in this library,
  `var_mixDesign` in `Core/Design/MixtureDesign.lean`.
- **CLT for the difference in means around its overall mean: partial.** PaperLib's
  `tendstoInDistribution_diffInMeans_div_sqrt_creSubsetMeasure`
  (`Probability/CentralLimitTheorem/FinitePopulationCLT.lean`) covers complete randomization with
  fixed potential outcomes. It lacks outcomes that depend on other units' assignments, the balanced
  cluster design with such spillovers, and the combination with the weight noise
  (`spillover-fixes-clt`).
- **Approximate message passing and state evolution: absent.** Terms: `approximate message
  passing`, `state evolution`, `Bolthausen`, `AMP` (`spillover-fixes-amp`). The hits for the first
  term are this paper's own files, those for the second are unrelated uses of the words, and those
  for Bolthausen that we looked at are his combinatorial CLT and coalescents.
- **Conditioning a Gaussian matrix on linear observations (Lemma B.2): partial.** PaperLib has
  orthogonal invariance of a standard Gaussian vector, `map_mulVec_stdRealVecMeasure`
  (`Probability/RandomMatrixUniversality/BBP/GaussianHouseholder.lean`), but we did not find the
  conditional law (`spillover-fixes-gauss`). Not needed within the scope.

## Statement grades

The entries for aliases that existed before 2026-12-24 start from an independent back-translation of
that date. The agent that applied the review wrote the entries for the new and re-pointed aliases,
and changed one-step entries from "matched" to "extra hypothesis"; a second fresh reader then checked those
(24 of 25 agreed, one changed to "regularity").

```yaml
- alias: outcomeModel
  label: "Outcome model"
  grade: matched
  back_translation: |
    Definition. Given matrices A and B_t, componentwise functions g_t and h_t, covariates x_i,
    noise e_i^t, initial outcomes y_i, and treatments w_i^t in any type, set Y_i^0 = y_i and
    Y_i^{t+1} = sum_j (A_ij + B^t_ij) g_t(Y_j^t, w_j^{t+1}, x_j) + h_t(Y_i^t, w_i^{t+1}, x_i) +
    e_i^t.
- alias: outcomeModel_period
  label: "Outcome model"
  grade: side result
  back_translation: |
    Y^{t+1} equals the one-step form sum_k M_ik G_k + a_i with M = A + B_t, G_k = g_t(Y_k^t,
    w_k^{t+1}, x_k), and a_i = h_t(Y_i^t, w_i^{t+1}, x_i) + e_i^t.
- alias: outcome_model_linEst
  label: "Outcome model"
  grade: side result
  back_translation: |
    If distinct weight entries are uncorrelated with Var M_ik = s2_ik, then for every fixed unit
    assignment d and fixed real vector w, Var(sum_i w_i Y_i(d)) = sum_k g_k(d)^2 sum_i w_i^2
    s2_ik, where the messages g_k(d) do not depend on the weights.
- alias: assumption_gaussian
  label: "Assumption (Gaussian interference structure)"
  grade: substitute
  back_translation: |
    For all real means m_ik and all s2_ik >= 0, the weights m_ik + sqrt(s2_ik) e_ik, with e_ik
    independent fair signs, have means m_ik, variances s2_ik, and zero covariance between
    distinct entries. Nothing Gaussian is stated.
- alias: eq_var_endogenous_noise
  label: "Eq. var_endogenous_noise"
  grade: extra hypothesis
  back_translation: |
    In the recursion, at any period t, suppose the entries of A + B_t are uncorrelated with
    common variance sigma2/N and the messages g_t(Y_j^t, w_j^{t+1}, x_j) equal the same G_j for
    every draw of the matrices. Then for every unit i and all constants m_ij, Var(sum_j (A_ij +
    B^t_ij - m_ij) G_j) = (sigma2/N) sum_j G_j^2. The paper does not state the condition on the
    messages.
- alias: eq_var_endogenous_noise_outcome
  label: "Eq. var_endogenous_noise"
  grade: side result
  back_translation: |
    For uncorrelated weights with variances s2_ik and messages and fixed parts free of the
    weights, Var(Y_i(d)) = sum_k g_k(d)^2 s2_ik for every unit i and assignment d.
- alias: eq_var_endogenous_noise_rows
  label: "Eq. var_endogenous_noise"
  grade: side result
  back_translation: |
    If weights in different rows are uncorrelated, then for every fixed d and w, Var(sum_i w_i
    Y_i(d)) = sum_i w_i^2 Var(sum_k M_ik g_k(d)).
- alias: eq_var_endogenous_noise_rowConst
  label: "Eq. var_endogenous_noise"
  grade: side result
  back_translation: |
    If z has both arms and sum_k g_k(d)^2 s2_ik = r0 for every unit i, then the formula hetVar =
    sum_k g_k(d)^2 sum_i c_i(z)^2 s2_ik equals r0 (1/n_T + 1/n_C). No random variable occurs.
- alias: eq_var_inflation_DM
  label: "Eq. var_inflation_DM"
  grade: extra hypothesis
  back_translation: |
    In the recursion, at any period t, suppose the entries of A + B_t are uncorrelated with
    common variance sigma2/N, the messages equal the same G_j and the direct terms h_t(Y_i^t,
    w_i^{t+1}, x_i) the same a_i for every draw of the matrices, and w^{t+1} has both arms. With
    the noise fixed, the difference in means of Y^{t+1} has variance (sigma2/N)(sum_j
    G_j^2)(1/n_T + 1/n_C) over the matrices. The paper does not state the condition on the
    messages and direct terms.
- alias: eq_var_inflation_DM_first
  label: "Eq. var_inflation_DM"
  grade: extra hypothesis
  back_translation: |
    The same formula for Y^1, with G_j = g_0(y_j, w_j^1, x_j), for any g_0 and h_0. The extra
    hypothesis is that the period is the first.
- alias: eq_var_inflation_DM_counterexample
  label: "Eq. var_inflation_DM"
  grade: side result
  back_translation: |
    N = 4, independent mean-zero entries of A equal to plus or minus sqrt(3/4), B = 0, no noise,
    Y^0 = 0, g_t = w^{t+1}, h_t = Y^t, w^1 = (1,1,0,0), w^2 = (1,0,1,0). The variance of the
    difference in means of Y^2 is 9/2, and (3/4)||w^2||^2 (1/n_T + 1/n_C) = 3/2. This shows that
    the hypothesis on the direct terms is needed.
- alias: eq_var_inflation_DM_carried_const
  label: "Eq. var_inflation_DM"
  grade: side result
  back_translation: |
    In the same model for any N, uncorrelated entries of variance sigma2/N, and w^1 = w^2 with
    both arms, the variance of the difference in means of Y^2 is 4 (sigma2/N) ||w^2||^2 (1/n_T +
    1/n_C).
- alias: eq_var_inflation_DM_design
  label: "Eq. var_inflation_DM"
  grade: extra hypothesis
  back_translation: |
    One step. For every design D of the cluster assignment, independent of weights with means m,
    variances s2, and zero covariance between distinct entries, Var(DM) = E_D[sum_k g_k(d)^2
    sum_i c_i(z)^2 s2_ik] + Var_D(DM under the mean weights). The messages and fixed parts do
    not depend on the weights, and DM is 0 when an arm is empty.
- alias: eq_var_inflation_DM_balanced
  label: "Eq. var_inflation_DM"
  grade: side result
  back_translation: |
    One step, clusters of equal size s, exactly n1 of K clusters treated uniformly (0 < n1 < K),
    and weight variances sigma2/N: Var(DM) = (sigma2/N)(1/(s n1) + 1/(s (K - n1))) E_D||g(d)||^2
    + Var_D(DM under the means).
- alias: eq_var_inflation_DM_complete
  label: "Eq. var_inflation_DM"
  grade: side result
  back_translation: |
    One step, n_T of N units treated uniformly (0 < n_T < N), and weight variances sigma2/N:
    Var(DM) = (sigma2/N)(1/n_T + 1/(N - n_T)) E||g(d)||^2 + Var(DM under the mean weights).
- alias: cancellation_weights
  label: "Cancellation of the mean spillover"
  grade: side result
  back_translation: |
    For every clustering and assignment, the difference-in-means weights c_i sum to zero.
- alias: cancellation_common
  label: "Cancellation of the mean spillover"
  grade: matched
  back_translation: |
    Adding to every unit's outcome the same function b(d) leaves the difference in means
    unchanged, at every assignment.
- alias: cancellation_rowConstMean
  label: "Cancellation of the mean spillover"
  grade: matched
  back_translation: |
    If the mean spillover sum_k m_ik g_k(d) is the same b(d) for every unit, then at every
    assignment the difference in means of the outcomes under the mean weights equals the
    difference in means of the fixed parts a alone.
- alias: bias_means
  label: "Mean drives bias, variance drives variance"
  grade: extra hypothesis
  back_translation: |
    One step. For every design D and independent weights with means m, E[DM(Y(M), z) -
    GATE(Y(M))] = E_D[DM(Y(m), z)] - GATE(Y(m)). The weight variances do not enter. The messages
    and fixed parts do not depend on the weights.
- alias: bias_tte
  label: "Mean drives bias, variance drives variance"
  grade: extra hypothesis
  back_translation: |
    The same with GATE replaced by avg_i Y_i(d2) - avg_i Y_i(d1) for any two unit-level
    treatment vectors d1 and d2.
- alias: bias_rowConst
  label: "Mean drives bias, variance drives variance"
  grade: extra hypothesis
  back_translation: |
    One step, a nonempty population, and mean spillover sum_k m_ik g_k(d) = b(d) for every unit:
    the expected error of DM for avg Y(d2) - avg Y(d1) is E_D[DM(a)] - (avg a(d2) - avg a(d1)) -
    (b(d2) - b(d1)).
- alias: bias_E_cond
  label: "Mean drives bias, variance drives variance"
  grade: extra hypothesis
  back_translation: |
    One step. With weight means m, for every fixed assignment z, E[DM(Y(M), z)] = DM(Y(m), z).
- alias: variance_added
  label: "Mean drives bias, variance drives variance"
  grade: extra hypothesis
  back_translation: |
    One step. With weight means m, variances s2, and zero covariance between distinct entries,
    for every design D, Var(DM) - Var_D(DM under the mean weights) = E_D[sum_k g_k(d)^2 sum_i
    c_i(z)^2 s2_ik]. The right side does not involve m.
- alias: variance_only
  label: "Mean drives bias, variance drives variance"
  grade: side result
  back_translation: |
    Under the same hypotheses, Var_D(DM under the mean weights) <= Var(DM).
- alias: subtract_common
  label: "Subtracting the mean spillover"
  grade: matched
  back_translation: |
    For any random outcomes Y and any random b(d) common to all units, on a finite probability
    space and at every assignment z, Var(DM(Y - b, z)) = Var(DM(Y, z)). Nothing is assumed about
    how Y or b depends on the weights.
- alias: subtract_common_estimate
  label: "Subtracting the mean spillover"
  grade: side result
  back_translation: |
    For fixed outcomes and any b(d) common to all units, DM(Y - b, z) = DM(Y, z).
- alias: subtract_mean_no_help
  label: "Subtracting the mean spillover"
  grade: side result
  back_translation: |
    One step. With distinct weights uncorrelated and Var M_ik = s2_ik, for every fixed z and
    every weight-free part a, Var(DM) = sum_k g_k(d)^2 sum_i c_i(z)^2 s2_ik. The right side
    involves neither the means nor a.
- alias: variance_not_vanishing
  label: "Variance does not vanish"
  grade: regularity
  back_translation: |
    For finite populations V_n, real messages G_n, sigma2 > 0, and c > 0 with ||G_n||^2/|V_n| ->
    c, the sequence (sigma2/|V_n|) ||G_n||^2 tends to sigma2 c, sigma2 c > 0, and the sequence
    does not tend to 0.
- alias: variance_not_vanishing_unit
  label: "Variance does not vanish"
  grade: side result
  back_translation: |
    Under the same limits, with uncorrelated weights of variance sigma2/|V_n| and messages free
    of the weights, the variance of one chosen unit's outcome tends to sigma2 c.
- alias: variance_dim_bounds
  label: "Variance does not vanish"
  grade: side result
  back_translation: |
    For sigma2 >= 0, z with both arms, 0 < a <= n_T, n_C, s2_ik = sigma2/N, and G = ||g(d)||^2:
    4 sigma2 G / N^2 <= hetVar <= 2 sigma2 G / (a N).
- alias: variance_order_bounds
  label: "Variance does not vanish"
  grade: side result
  back_translation: |
    For s2 >= 0, z with both arms, 0 < a <= n_T, n_C, and R = sum_i sum_k g_k(d)^2 s2_ik: R/N^2
    <= hetVar <= R/a^2.
```

## Proof sketches

```yaml
- label: "Outcome model"
  sketch: |
    `outcomePath` is the recursion (3.2), and its witness `outcomePath_example` is a path in
    which every outcome grows by one each period. `outcomePath_succ` rewrites one period as
    `spillOutcome`, `∑_k M_ik G_k + a_i`, by unfolding. The tagged fact `var_linEst_spill` gives
    the variance of `∑_i w_i Y_i` when the messages are free of the weights: rows are
    uncorrelated, so `var_linEst_spill_rows` splits it into `∑_i w_i² Var(∑_k M_ik g_k)`, and
    `spill_var_sum_uncorr` applied within each row turns that into `∑_k g_k² ∑_i w_i² s²_ik`.
- label: "Eq. var_endogenous_noise"
  sketch: |
    Because the messages of the period are the same `G` for every draw, unit `i`'s centred
    spillover is `∑_j M_ij G_j` minus a constant, which is `spillOutcome` with a fixed part.
    `var_unit_spill` computes its variance by applying `var_linEst_spill` to the estimator that
    puts weight one on unit `i`, and with `s² = σ²/N` this is `(σ²/N)‖G‖²` (`var_networkNoise`).
    The paper instead reads the variance off the decomposition of Theorem 4.2, whose noise
    vector is close to `N(0, I/N)`; the Lean proof needs no Gaussian law, but it needs the
    messages to be free of the matrix.
- label: "Eq. var_inflation_DM"
  sketch: |
    At a period whose messages and direct terms are free of the matrix, `outcomePath_succ` turns
    the outcomes into `spillOutcome`. The difference in means is `∑_i c_i Y_i`
    (`dim_eq_sum_dimWeight`), so `var_dim_spill_cond` gives `hetVar = ∑_k G_k² ∑_i c_i² s²_ik`,
    and `hetVar_dense` evaluates it with `∑_i c_i² = 1/n_T + 1/n_C`. Over a design,
    `var_dim_spill` adds the law of total variance (`var_mixDesign`). For the counterexample,
    `h_t = Y_t` and a persistent `A` make `Y_2 = A(W_1 + W_2)`, so `var_dim_carried` has `‖W_1 +
    W_2‖²` where the printed formula has `‖W_2‖²`: 6 against 2 with the chosen treatments, which
    gives `9/2` against `3/2`. The printed argument goes wrong when it takes the third term of
    (4.5) as the only one that varies with the matrix; `h_t(Y_t)` varies too.
- label: "Cancellation of the mean spillover"
  sketch: |
    The weights `c_i` sum to `1` over treated and `−1` over control units
    (`sum_dimWeight_arms`), and are all zero if an arm is empty, so `∑_i c_i = 0`
    (`sum_dimWeight_eq_zero`). Writing the difference in means as `∑_i c_i μ_i` then shows that
    a term common to all units drops out (`dim_add_common`). `dim_spill_rowConstMean` applies
    this with the common term `∑_k m_ik g_k = b`.
- label: "Mean drives bias, variance drives variance"
  sketch: |
    Linearity gives `E[∑_i c_i Y_i] = ∑_i c_i Y_i(m)` given the assignment (`E_dim_spill_cond`).
    Averaging over the design (`E_mixDesign`) and treating the population averages the same way
    (`E_popMean_spill`) gives `bias_dim_tte`, and `bias_dim_spill` is the all-treated against
    all-control case. With a common mean spillover, `dim_spill_rowConstMean` removes it from the
    difference in means but not from the target, which leaves the change in `b`
    (`bias_dim_tte_rowConst`). For the variance, `var_dim_added` subtracts the variance under
    the mean weights from `var_dim_spill`, and what is left is `E_z[hetVar]`.
- label: "Subtracting the mean spillover"
  sketch: |
    `dim_sub_common` applies `dim_add_common` to `−b`, so subtracting a common term leaves the
    difference in means unchanged draw by draw. `var_dim_sub_common` takes variances of both
    sides, so nothing is needed about how the outcomes or `b` depend on the matrix. For general
    means at one step, `var_dim_spill_cond` computes the variance as `hetVar`, in which neither
    the means nor the weight-free part appears.
- label: "Variance does not vanish"
  sketch: |
    `(σ²/N)‖G‖²` is `σ²` times the average squared message, so it tends to `σ² c` when the
    average tends to `c`; uniqueness of limits and `σ² c > 0` rule out the limit zero
    (`tendsto_unit_noise`). `tendsto_var_unit_spill` transfers this to one unit's outcome
    through `var_unit_spill`. The bounds on the difference in means use `1/N² ≤ c_i² ≤ 1/a²`
    (`dimWeight_sq_bounds`), and `hetVar_dense_bounds` starts from `hetVar_dense`.
```

## Verification

- **Lean.** `scripts/lake-locked.sh build ExperimentLib.Papers.SpilloverHeterogeneity.Paper` and
  `scripts/axcheck.sh SpilloverHeterogeneity` pass: every alias uses only the standard axioms, none
  is flagged vacuous, and every label about a sequence has a witness.
- **Mirror test.** `tests/test_exact_spillover_heterogeneity.py` checks the general formulas in
  floating point by enumerating assignments and weights, and findings 1 to 3 in exact rational
  arithmetic.
- **Review.** An independent agent re-derived the results from the LaTeX on 2026-12-24, and another
  back-translated the Lean as it then stood. Their findings were checked against the source and the
  Lean before being applied. `Dynamic.lean` was written afterwards and has not had an independent
  review.

## Upstream results used

- Causalean: `FiniteDesign.Var_linear_comb`, `FiniteDesign.Cov_prod_apply_of_ne`,
  `FiniteDesign.Var_prod_apply`, and `stein_cdf_clt_of_depGraph`.
- PaperLib: the standard normal distribution function, `ProbabilityTheory.stdNormalCDF`.
