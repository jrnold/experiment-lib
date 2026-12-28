# Proof check: Cortez, Eichhorn & Yu, "Staggered Rollout Designs Enable Causal Inference Under Interference Without Network Knowledge" (arXiv:2205.14552v4, NeurIPS 2022)

Lean: `ExperimentLib/Papers/CortezEichhornYu/` (namespace `CortezEichhornYu`), sorry-free,
standard axioms only. Built by the `ExperimentLib.Papers.CortezEichhornYu.+` glob in
`lakefile.toml`; `ExperimentLib.lean` does not import it. Python mirror:
`tests/test_exact_cortez_eichhorn_yu.py` (31 test functions, 36 cases, exact rational arithmetic).

Read from: LaTeX source. This backfill read it on 2026-12-24 (arXiv v4 e-print in
`~/data/experiment-lib/papers/2205.14552/`, sections in `neurips/`). The original check cites a
line of `a1_varcalc.tex`, so it used the LaTeX at least there; how it read the rest is unrecorded.

## Summary

No numbered result of the paper is false. Theorem 1 (staggered Bernoulli) and Theorem 2 (staggered
complete randomization) are proved in Lean, both halves, and so are Corollary 1 for both designs,
the bias half of Theorem 3, the general variance lemma, the remark that sparse networks have
vanishing variance, and the appendix theorem that extra rollout stages do not help a linear model.
The noise is any family of pairwise independent, square-integrable, mean-zero variables with
variance `σ²`, which includes the paper's Gaussian noise. The `O(·)` bounds have explicit constants:

- Theorem 1: `Var ≤ 4(T+1)² d_in d_out Y² / (n Δ^{2T}) + 4(T+1) σ² / (n Δ^{2T})`;
- Theorem 2: `Var ≤ 4(T+1)² Y² (d_in d_out/n + β²/n) (n/Δ_k)^{2T} + 4(T+1) σ² (n/Δ_k)^{2T}/n`,
  which implies the paper's form with `β²/k_1`;
- Theorem 3's bias: `|E TTÊ(k̂/n) − TTE| ≤ |TTE| · T · (1 − Δ)^n ≤ |TTE| · T · e^{−Δn}`.

Our `Δ^{2T}` equals the paper's `Δ^{2β}` only when `T = β`.

What is wrong or missing in the paper, most severe first:

1. **The baseline `DM(λ)` in the experiments section is misprinted (minor, finding 13).** The formula
   compares a count of treated neighbours with a share `λ ∈ [0, 1]`, so at `λ = 0.75` it keeps every
   unit with one treated neighbour. The text describes a share of the neighbourhood.
2. **Theorem 2's covariance display is right only for `t ≤ t'` (minor, finding 3).** The proof does
   not say so. Symmetry repairs it.
3. **Lemma `crazy_bound`'s expansion (minor, finding 2)** sums to `b − 1` instead of `b`, and works
   for constant `a, b` only, while Theorem 2 uses the lemma with sizes up to `β`. The lemma holds
   uniformly with constant 1 when `a ≤ pn`.
4. **The appendix theorem's proof (minor, finding 6)** finds a critical point and does not show that
   it is a minimum. The minimizer is unique only when the network constant is positive.
5. **Small slips** in the proofs of Theorem 3 (finding 4), Lemma `inv_bin_bound` (finding 5), and
   elsewhere (finding 14). They are nits.

Sharper facts, which are not errors: unbiasedness needs neither `p_0 = 0` nor `T = β` (finding 1);
the disjoint-set covariance in Theorem 2 is at most `β²/n`, not just `O(β²/k_1)` (finding 11); and
with a fixed number of stages the variance vanishes as soon as `d_in d_out/n → 0`, which is weaker
than the paper's `d = o(log n)` (finding 8).

Findings 1 to 3, 6, 8 (except where it says otherwise), 9, 10, 11, and 12 rest on Lean; 13 and the
numerical parts of 2 and 4 on exact computation; 5, 7, 14, and the rest of 4 on reading and hand
derivation. Theorem 3's variance bound was checked by hand in outline only.

## Paper outline

Added on 2026-12-24, after the Lean was written. Statements are cut from the files in `neurips/`
by line range, with comments dropped and the authors' edit macros resolved (`\mcreplace`
gives its second argument, `\mcedit` its argument). Labels are those of `Paper.lean`. The
compiled arXiv v4 numbers the results differently, because theorems, lemmas, corollaries, and
definitions share one counter: Theorem 1 here is Theorem 2 there, Theorem 2 is Theorem 3,
Corollary 1 is Corollary 4, Theorem 3 is Theorem 5, Lemmas gen_var_bound, bern_interp_bound,
crazy_bound, and inv_bin_bound are Lemmas 6 to 9, and the appendix theorem is Theorem 10.

Line ranges:

- Setup: estimand: s2_setup.tex 8-15
- Assumption 1: s2_setup.tex 19-21
- Assumption 2: s2_setup.tex 34-39
- Setup: outcome bounds: s2_setup.tex 53, s2_setup.tex 61-65
- Assumption 3: s2_setup.tex 75-78
- Setup: designs: s2_setup.tex 68-73, s3_agnostic.tex 19, s3_agnostic.tex 28
- Definition 1: s3_agnostic.tex 32-39
- Setup: PI estimator: s3_agnostic.tex 42-48, s3_agnostic.tex 50
- Theorem 1: s3_agnostic.tex 51-54
- Theorem 2: s3_agnostic.tex 56-59
- Remark after Theorem 2: s3_agnostic.tex 61
- Corollary 1: s3_agnostic.tex 62-68
- Theorem 3 bias: s3_agnostic.tex 72-74
- Theorem 3 variance: s3_agnostic.tex 72-74
- Lemma gen_var_bound: a1_varcalc.tex 5-22
- Lemma bern_interp_bound: a1_varcalc.tex 81-83
- Lemma crazy_bound: a1_varcalc.tex 119-124
- Lemma inv_bin_bound: a1_varcalc.tex 215-224
- Appendix extra points theorem: a2_overfitting.tex 6-13

```yaml
estimand: 'TTE = (1/n) sum_i (Y_i(1) - Y_i(0)), the average outcome with everyone treated minus with no one treated'
settings:
  staggered-bernoulli:
    random: 'the nested assignment vectors z^t, and the observation noise'
    fixed: 'the network and the coefficients c_{i,S}'
    law: 'u_i iid uniform, z^t_i = 1 if u_i is at most p_t; noise iid N(0, sigma^2)'
    results: ['Theorem 1', 'Remark after Theorem 2', 'Corollary 1', 'Theorem 3 bias', 'Theorem 3 variance', 'Lemma gen_var_bound', 'Lemma bern_interp_bound', 'Appendix extra points theorem']
  staggered-crd:
    random: 'the nested assignment vectors z^t, and the observation noise'
    fixed: 'the network and the coefficients c_{i,S}'
    law: 'k_t units treated by stage t, drawn sequentially without replacement; noise iid N(0, sigma^2)'
    results: ['Theorem 2', 'Remark after Theorem 2', 'Corollary 1', 'Lemma gen_var_bound', 'Lemma crazy_bound']
  binomial:
    random: 'a single count X'
    fixed: 'n and p'
    law: 'X is Binomial(n, p)'
    results: ['Lemma inv_bin_bound']
results:
  - label: 'Setup: estimand'
    kind: 'definition'
    source: 'own'
    statement: |
      Consider a population of $n$ individuals, and assume that the network interference can be represented via an unknown directed graph with edge set $E \subset [n]\times [n]$. An edge $(j,i) \in E$ represents that individual $i$ is affected by the treatment assignment of individual $j$; as such, self-loops are expected. The in-neighborhood of individual $i$ is denoted by $\cN_i = \{ j \in [n] : (j,i) \in E \}$, and we let $\din$ denote the maximum in-degree, $\dout$ the maximum out-degree, and $\dmax = \max \{ \din, \dout\}$. We posit that the outcome of individual $i$ as a function of the entire population's exposure to treatment can be expressed by the potential outcomes function $Y_i : \{0,1\}^n \to \mathbb{R}$.
      Our task is to estimate the total treatment effect ($\TTE$), which represents the difference in average outcomes when the entire population is fully under treatment as opposed to fully under control, denoted as
      \begin{equation} \label{eq:TTE_Ydefn}
          \TTE := \tfrac{1}{n} \textstyle\sum_{i=1}^n \big( Y_i({\bf 1}) - Y_i({\bf 0}) \big).
      \end{equation}
    inherits: []
    depends_on: []
    readings: []
  - label: 'Assumption 1'
    kind: 'assumption'
    source: 'own'
    statement: |
      \begin{assumption}[Neighborhood Interference]
          $Y_i(\bz)$ only depends on the treatment of individuals in $\cN_i$ (including $i$). Equivalently, $Y_i(\bz) = Y_i(\bz')$ for any $\bz$ and $\bz'$ such that $z_j = z_j'$ for all $j \in \cN_i$.
      \end{assumption}
    inherits: []
    depends_on: ['Setup: estimand']
    readings: []
  - label: 'Assumption 2'
    kind: 'assumption'
    source: 'own'
    statement: |
      \begin{assumption}[Low Polynomial Degree]
          The potential outcomes model has polynomial degree at most $\beta$, i.e. there exist coefficients $\{c_{i,\cS}\}_{i \in [n], \cS \subseteq[n]}$ such that for all $i$ and $\bz$,
          \begin{equation} \label{eq:ppom}
              Y_i(\bz) = \sum_{\cS \subseteq\cN_i, |\cS| \leq \beta} c_{i,\cS} \cdot \Ind \big( \cS \textrm{ \emph{treated}} \big) = \sum_{\cS \subseteq\cN_i, |\cS| \leq \beta} c_{i,\cS} \prod_{j \in \cS} z_j.
          \end{equation}
      \end{assumption}
    inherits: []
    depends_on: ['Assumption 1']
    readings:
      - choice: 'whether the coefficients are supported on the in-neighborhoods'
        reading: 'c_{i,S} enters only for S contained in N_i with |S| at most beta'
        evidence: 'the display sums over those S only'
  - label: 'Setup: outcome bounds'
    kind: 'definition'
    source: 'own'
    statement: |
      We let $Y_{\max}$ denote an upper bound on the absolute treatment effects for each individual, i.e. $$Y_{\max} := \max_{i \in [n]} \textstyle\sum_{\cS \subseteq\cN_i, |\cS| \leq \beta} |c_{i,\cS}|.$$ It follows that the magnitude of the outcomes $Y_i(\bz)$ are bounded by $Y_{\max}$ for any treatment vector $\bz$.
      We let $L_j$ denote the absolute effect or influence that individual $j$ has on the population outcomes,
      \begin{equation*}
          L_j := \textstyle\sum_{i : j \in \cN_i} \textstyle\sum_{\cS \subseteq \cN_i, |\cS| \leq \beta, j \in \cS} |c_{i,\cS}|.
      \end{equation*}
      Our boundedness assumption and the finiteness of our network imply the boundedness of the $L_j$. We denote the upper bound on the absolute effect or influence of any individual by $L_{\max} := \max_{j} \big\{ L_j \big\}$.
    inherits: []
    depends_on: ['Assumption 2']
    readings: []
  - label: 'Assumption 3'
    kind: 'assumption'
    source: 'own'
    statement: |
      Another assumption we make is that observations of outcomes are perturbed by iid Gaussian noise.
      \begin{assumption}
          We observe $\Yobs = Y_i(\bz^t) + \eps_{i,t} \ $ for $\ \eps_{i,t} \overset{\text{iid}}{\sim} N(0,\sigma^2)$.
      \end{assumption}
    inherits: []
    depends_on: []
    readings:
      - choice: 'dependence between the noise and the treatment assignment'
        reading: 'the noise is independent of the assignment'
        evidence: 'the law-of-total-variance step in the proof of Lemma gen_var_bound drops the cross term'
  - label: 'Setup: designs'
    kind: 'definition'
    source: 'own'
    statement: |
      \paragraph{Randomized Experiment Design.}
      As it may be costly and/or detrimental to expose the entire population to treatment, we wish to estimate the total treatment effect after treating only a small random subset of individuals. In particular we assume that there may be an experimental budget that limits the proportion of individuals who may be treated. We will focus on two standard randomized designs. In Bernoulli design, a treatment vector $\bz$ is obtained by independently sampling each coordinate from a Bernoulli($p$) distribution, so that the probability that a subset of individuals $\cS$ are all treated is $p^{|\cS|}$. We assume that $p > \frac{1}{n}$ so that at least one individual is treated in expectation. In completely randomized design, a treatment vector $\bz$ is obtained by uniformly sampling a subset of $k$ individuals to treat for some fixed $k$. Here, the probability that a subset of individuals $\cS$ are all treated is
      \begin{equation} \label{eq:bracket_def}
          \prod_{i=0}^{|\cS|-1} \frac{k-i}{n-i} =: \Big[ \tfrac{k}{n} \Big]^{|\cS|}.
      \end{equation}
      Throughout the paper, we utilize a \textit{staggered rollout} experimental design. Treatment is assigned to individuals in $T$ stages throughout the experiment. Overall, the individuals' outcomes are measured $T+1$ times: a baseline measurement before treatment, as well as a measurement after each treatment round. We'll use $\bz^t$ to denote the vector of treatment assignment in round $t$, and assume that each entry $z_i^t$ is monotone increasing with $t$ (individuals cannot be un-treated). This monotonicity requirement introduces significant correlation between the treatment vectors. Monotonicity is a constraint in many real-world scenarios where the experimental designer only has the option to introduce treatment to new individuals. For example, treatments in  medication trials can have life-altering, irreversible effects, and the exposure of individuals to an advertising campaign cannot be “taken back.” In other domains, such as the rollout of new interfaces on social media platforms, treatments are temporary or reversible and it may make sense to remove the monotonicity requirement.
      To implement a staggered rollout Bernoulli design with treatment probabilities $p_1 < p_2 < \hdots < p_T$ we independently sample $u_i \sim U[0,1]$ for each individual $i$. Then, for each $t \in [T]$, we define treatment vector $\bz^t$ with $\bz^t_i = \Ind \big( u_i \leq p_t \big)$. This both ensures that the marginal distribution of the treatment vector at stage $t$ is equivalent to the Bernoulli($p_t$) randomized design, and that the treatment assignments are monotone over the rounds.
      To implement a complete staggered rollout design, we sample a treatment vector from CRD($k_1$) at stage 1, and at stage $t > 1$, we sample a treatment vector from CRD($k_t - k_{t-1}$) out of the remaining untreated individuals. The marginal distribution of the treatment vector at state $t$ will be equivalent to the completely randomized design with parameter $k_t$.
    inherits: []
    depends_on: []
    readings:
      - choice: 'the joint law across stages'
        reading: 'nested assignments: one uniform draw per unit (Bernoulli) or sequential sampling among the untreated (CRD)'
        evidence: 'the two staggered constructions in Section 3'
  - label: 'Definition 1'
    kind: 'definition'
    source: 'own'
    statement: |
      \begin{definition}[Lagrange Interpolation]
          Given a dataset $\big\{ (x_t,y_t) \big\}_{t=0}^{T}$ with distinct $x$-coordinates, the unique polynomial $F$ of degree at most $T$ with $F(x_t) = y_t$ for each $t$ is given by
          \[
              F(x) = \sum_{t=0}^{T} \ell_{t,\bx}(x) \cdot y_t,
              \hspace{40pt}
              \ell_{t,\bx}(x) = \prod_{\substack{s=0 \\ s\not=t}}^{T} \frac{x-x_s}{x_t-x_s}.
          \]
      \end{definition}
    inherits: []
    depends_on: []
    readings: []
  - label: 'Setup: PI estimator'
    kind: 'definition'
    source: 'own'
    statement: |
      \begin{equation} \label{eq:bern_poly}
          \widehat{\TTE}_{\text{PI}}(\bx) := \begin{cases}
              \sum_{t=0}^{T} \Big( \ell_{t,\bx}(1) - \ell_{t,\bx}(0) \Big) \Big( \tfrac{1}{n} \sum_{i=1}^{n} \Yobs \Big) & x_0 < x_1 < \hdots < x_T, \\
              0 & x_t = x_{t-1} \textrm{ for some } t \in [T].
          \end{cases}
      \end{equation}
      The separation into cases ensures that the Lagrange coefficients are well-defined. We assume that the degree $\beta$ is known such that the experimenter can select $T = \beta$. We also assume that $\bx$ is monotone, and define $\Delta_{\bx} = \min_{t=1..m} \big\{ x_t - x_{t-1} \big\}$. We can apply this estimator in both the Bernoulli and completely randomized design settings.
      For a potential outcomes model with degree $\beta$, we let the notation BRD$(\bp)$ refer to a staggered rollout Bernoulli design with distinct treatment probabilities $\bp = (p_0, p_1, \hdots, p_\beta)$. We let CRD$(\bk)$ refer to a staggered rollout completely randomized design with distinct treatment counts $\bk = (k_0, k_1, \hdots, k_\beta)$.
    inherits: []
    depends_on: ['Definition 1', 'Assumption 3', 'Setup: designs']
    readings:
      - choice: 'the index range of Delta_x, printed as t = 1..m'
        reading: 'm = T'
        evidence: 'x has entries x_0 to x_T'
  - label: 'Theorem 1'
    kind: 'result'
    source: 'own'
    statement: |
      \begin{theorem} \label{thm:ga_bern_var}
          Consider a potential outcomes model with degree $\beta$. Under a \emph{BRD}$(\bp)$ with $p_0=0$, the estimator $\widehat{\TTE}_{\text{\normalfont PI}}(\bp)$
          is unbiased with variance $$O \Big( \tfrac{\dmax^2 \beta^2}{n} Y_{\max}^2 \Delta_{\bp}^{-2\beta} + \tfrac{\sigma^2 \beta}{n} \Delta_{\bp}^{-2\beta} \Big).$$
      \end{theorem}
    inherits: ['Assumption 1', 'Assumption 2', 'Assumption 3']
    depends_on: ['Setup: PI estimator', 'Setup: outcome bounds', 'Lemma gen_var_bound', 'Lemma bern_interp_bound']
    readings:
      - choice: 'the meaning of d'
        reading: 'd = max(d_in, d_out)'
        evidence: 'Section 2 defines it'
      - choice: 'which quantities the O() constant may depend on'
        reading: 'it is uniform in n, d, beta, Y_max, sigma, and the probabilities'
        evidence: 'all of them are displayed in the bound'
  - label: 'Theorem 2'
    kind: 'result'
    source: 'own'
    statement: |
      \begin{theorem} \label{thm:ga_cr_var}
          Consider a potential outcomes model with degree $\beta$. Under a \emph{CRD}$(\bk)$ with $k_0=0$, the $\TTE$ estimator  $\widehat{\TTE}_{\text{\normalfont PI}}(\bk/n)$
          is unbiased with variance $$O \Big( \beta^2 \; Y_{\max}^2 \Big( \tfrac{d^2}{n} + \tfrac{\beta^2}{k_1} \Big) \cdot \big(\tfrac{n}{\Delta_{\bk}}\big)^{2\beta} + \frac{\sigma^2 \beta}{n}\big(\tfrac{n}{\Delta_{\bk}}\big)^{2\beta} \Big).$$
      \end{theorem}
    inherits: ['Assumption 1', 'Assumption 2', 'Assumption 3']
    depends_on: ['Setup: PI estimator', 'Setup: outcome bounds', 'Lemma gen_var_bound', 'Lemma bern_interp_bound', 'Lemma crazy_bound']
    readings:
      - choice: 'the meaning of Delta_k'
        reading: 'the smallest gap k_t - k_{t-1}, so that n/Delta_k is 1/Delta of the fractions k/n'
        evidence: 'the proof substitutes p = k/n in Lemma bern_interp_bound'
  - label: 'Remark after Theorem 2'
    kind: 'result'
    source: 'own'
    statement: |
      Proofs of both of these theorems are given in Appendix~\ref{ap:var_calcs}. Notably, families of networks with $d = o(\log n)$ have variance asymptotically approaching 0. As such, our results can generally handle sparse networks. A key technical piece of the analysis is handling the strong correlation in the observations across measurements due to the monotonicity enforced by the staggered rollout design. In the case of a linear potential outcomes model, we can strengthen both of these variance bounds, which match the results from \citep{YuAiroldiBorgsChayes22}, differing only in an additive term coming from observation noise.
    inherits: ['Assumption 1', 'Assumption 2', 'Assumption 3']
    depends_on: ['Theorem 1', 'Theorem 2']
    readings:
      - choice: 'what is held fixed'
        reading: 'Y_max and sigma are bounded, and either beta and the design gaps are fixed, or beta and the number of stages grow with d; in the growing case only evenly spaced stages are proved'
        evidence: 'beta can be as large as d, and d = o(log n) is the natural rate only then; the printed bounds, with Delta at most 1/beta, do not control that case for an arbitrary schedule (finding 8)'
      - choice: 'which designs the sentence covers'
        reading: 'both, with k_1 growing in the completely randomized case'
        evidence: 'it follows "both of these theorems", and the CRD bound has the term beta^2/k_1'
  - label: 'Corollary 1'
    kind: 'result'
    source: 'own'
    statement: |
      \begin{corollary} \label{cor:lin_bounds}
          For a linear potential outcomes model:
          \begin{itemize}
              \item The estimator $\widehat{\TTE}_{\text{\normalfont PI}}(\bp)$ under \emph{BRD}$(0,p)$ has variance at most $\frac{1-p}{np} \cdot L_{\max}^2 + \frac{2\sigma^2}{np^2}$.
              \item The estimator $\widehat{\TTE}_{\text{\normalfont PI}}(\bk/n)$ under \emph{CRD}$(0,k)$ has variance at most $\frac{n-k}{(n-1)k} \cdot L_{\max}^2 + \frac{2\sigma^2n}{k^2}$.
          \end{itemize}
      \end{corollary}
    inherits: ['Assumption 1', 'Assumption 2', 'Assumption 3']
    depends_on: ['Setup: PI estimator', 'Setup: outcome bounds']
    readings:
      - choice: 'whether n = 1 is allowed in the CRD part'
        reading: 'n at least 2'
        evidence: 'the bound divides by n - 1'
  - label: 'Theorem 3 bias'
    kind: 'result'
    source: 'own'
    statement: |
      \begin{theorem} \label{thm:ga_varred}
          Consider a potential outcomes model with degree $\beta$. Under a staggered rollout Bernoulli design with treatment probabilities $\bp = (p_0=0, \hdots, p_\beta)$, $\widehat{\TTE}_{\text{\normalfont PI}}(\hat{\bk}/n)$ has bias decaying exponentially in $n$ and variance $O \Big( \beta^2 \; Y_{\max}^2 \Big( \tfrac{d^2}{n} + \tfrac{\beta^2}{p_1n} \Big) \cdot \Delta_{\bp}^{-2\beta} \ + \ \tfrac{\beta \sigma^2}{n} \Delta_{\bp}^{-2\beta} \Big)$.
      \end{theorem}
    inherits: ['Assumption 1', 'Assumption 2', 'Assumption 3']
    depends_on: ['Setup: PI estimator', 'Theorem 2']
    readings:
      - choice: 'which part of the theorem this label covers'
        reading: 'the bias claim only'
        evidence: 'Paper.lean splits bias and variance'
      - choice: 'the value of the estimator when two realized counts tie'
        reading: 'zero'
        evidence: 'the second case of the PI estimator'
  - label: 'Theorem 3 variance'
    kind: 'result'
    source: 'own'
    statement: |
      \begin{theorem} \label{thm:ga_varred}
          Consider a potential outcomes model with degree $\beta$. Under a staggered rollout Bernoulli design with treatment probabilities $\bp = (p_0=0, \hdots, p_\beta)$, $\widehat{\TTE}_{\text{\normalfont PI}}(\hat{\bk}/n)$ has bias decaying exponentially in $n$ and variance $O \Big( \beta^2 \; Y_{\max}^2 \Big( \tfrac{d^2}{n} + \tfrac{\beta^2}{p_1n} \Big) \cdot \Delta_{\bp}^{-2\beta} \ + \ \tfrac{\beta \sigma^2}{n} \Delta_{\bp}^{-2\beta} \Big)$.
      \end{theorem}
    inherits: ['Assumption 1', 'Assumption 2', 'Assumption 3']
    depends_on: ['Setup: PI estimator', 'Theorem 2', 'Theorem 3 bias']
    readings:
      - choice: 'which part of the theorem this label covers'
        reading: 'the variance bound only'
        evidence: 'Paper.lean splits bias and variance'
      - choice: 'the regime'
        reading: 'n sufficiently large with delta of order 1/log n'
        evidence: 'the last step of the proof'
  - label: 'Lemma gen_var_bound'
    kind: 'result'
    source: 'own'
    statement: |
      \begin{lemma} \label{eq:gen_var_bound}
          Suppose we have $\Yobs = Y_i(\bz^t) + \eps_{i,t} \ $ for iid noise $\eps_{i,t} \sim N(0,\sigma^2)$
          and our estimator has the form
          \[
              \widehat{\TTE} = \frac{1}{n} \sum_{t=0}^{\beta} \sum_{i=1}^{n} \alpha_{i,t} \cdot \Yobs,
          \]
          with each $|\alpha_{i,t}| = O(\alpha)$. Further suppose that for any $t,t' \in 0, \hdots, \beta$ and two subsets $\cS, \cS'$ of cardinality at most $\beta$,
          \[
              \bigg| \emph{\Cov} \Big[ \prod_{j \in \cS} z^t_j , \prod_{j' \in \cS'} z^{t'}_{j'} \Big] \bigg| \leq \begin{cases}
                  B_1 & \cS \cap \cS' \not= \varnothing, \\
                  B_2 & \cS \cap \cS' = \varnothing.
              \end{cases}
          \]
          Then,
          \[
              \emph{Var} \Big[ \widehat{\TTE} \Big] = O \bigg( \alpha^2 \beta^2 Y_{\max}^2 \Big( \tfrac{d^2}{n} \max \{ B_1, B_2 \} + B_2 \Big) + \tfrac{\sigma^2 \beta}{n}\alpha^2 \bigg).
           \]
      \end{lemma}
    inherits: ['Assumption 1', 'Assumption 2', 'Assumption 3']
    depends_on: ['Setup: outcome bounds']
    readings:
      - choice: 'the dependence of alpha_{i,t} on the assignment'
        reading: 'the weights are deterministic'
        evidence: 'the proof takes them outside the covariance'
  - label: 'Lemma bern_interp_bound'
    kind: 'result'
    source: 'own'
    statement: |
      \begin{lemma} \label{lem:bern_interp_bound}
          $\max\limits_{t \in \{0 \hdots \beta\}} \big\{ | \ell_{t,\bp}(1) - \ell_{t,\bp}(0) | \big\} = O \Big( \Delta_{\bp}^{-\beta} \Big).$
      \end{lemma}
    inherits: []
    depends_on: ['Definition 1', 'Setup: PI estimator']
    readings:
      - choice: 'which quantities the O() constant may depend on'
        reading: 'it may depend on beta but not on p'
        evidence: 'the proof bounds two products of beta factors, each at most 1/Delta_p^beta'
  - label: 'Lemma crazy_bound'
    kind: 'result'
    source: 'own'
    statement: |
      \begin{lemma} \label{lem:crazy_bound}
          For any constants $a,b \in \mathbb{N}$ and any $p \in (0,1]$,
          \[
             \Bigg| \frac{\Big[ \tfrac{pn-a}{n-a} \Big]^b}{\Big[ \tfrac{pn}{n} \Big]^b} - 1 \Bigg| = O \Big(\frac{ab}{pn}\Big).
          \]
      \end{lemma}
    inherits: []
    depends_on: ['Setup: designs']
    readings:
      - choice: 'what "constants a, b" and O() quantify over'
        reading: 'the implied constant is uniform in a, b, p and n on the range where the brackets are defined'
        evidence: 'the proof of Theorem 2 applies it with a and b up to beta and keeps the beta dependence'
      - choice: 'the range of a and b'
        reading: 'a and b at most pn, and a + b at most n'
        evidence: 'the brackets are treatment probabilities, so pn - a is a count and the denominators are nonzero; with a > pn the uniform bound fails (n = 100, pn = 1, a = 99, b = 1)'
  - label: 'Lemma inv_bin_bound'
    kind: 'result'
    source: 'own'
    statement: |
      \begin{lemma} \label{lem:inv_bin_bound}
          Suppose $X \sim \textrm{Binom}(n,p)$, and define
          \[
              Y = \begin{cases}
                  0 & X=0, \\
                  \frac{1}{X^\beta} & X > 0.
              \end{cases}
          \]
          Then, $\E \big[ Y \big] < (1 +o(1)) (np)^{-\beta}$.
      \end{lemma}
    inherits: []
    depends_on: []
    readings:
      - choice: 'the variable of o(1)'
        reading: 'np tends to infinity'
        evidence: 'the statement names none; with np held fixed the bound can fail, since P(X = 1) need not be below (np)^(-beta)'
  - label: 'Appendix extra points theorem'
    kind: 'result'
    source: 'own'
    statement: |
      \begin{restatable}{theorem}{extrapts}
      \label{thm:extra_points_dont_help}
          Suppose that the potential outcomes model is linear, and a staggered rollout Bernoulli design is implemented with a set of $T+1$ distinct treatment probabilities $p_0 < p_1 < \hdots < p_T$. Then, the unbiased estimator for $\TTE$ of the form
          \[
              \widehat{\TTE} = \frac{1}{n} \sum_{i=1}^{n} \sum_{t=0}^{T} \alpha_t Y_i(\bz^t)
          \]
          that minimizes variance has $\alpha_0 = \frac{-1}{p_T-p_0}$, $\alpha_T = \frac{1}{p_T-p_0}$ and $\alpha_1, \hdots, \alpha_{T-1} = 0$.
      \end{restatable}
    inherits: ['Assumption 1', 'Assumption 2', 'Setup: designs']
    depends_on: ['Setup: estimand']
    readings:
      - choice: 'whether observation noise is present'
        reading: 'none, Assumption 3 is not inherited'
        evidence: 'the text before the theorem says "under perfect observations (i.e. no observation noise)"'
      - choice: 'the class over which the estimator is unbiased'
        reading: 'every linear model on the network'
        evidence: 'the proof matches coefficients of c_{i,emptyset} and c_{ij}'
symbols:
  - name: 'd'
    meaning: 'max(d_in, d_out)'
  - name: '[k/n]^a'
    meaning: 'the falling-factorial ratio prod_{i<a} (k-i)/(n-i), not (k/n)^a'
  - name: 'Y_max'
    meaning: 'bound on sum_S |c_{i,S}| over all units, not a bound on one coefficient'
  - name: 'beta'
    meaning: 'model degree; the paper takes the number of rollout stages T equal to it'
  - name: 'Delta_p, Delta_k'
    meaning: 'smallest gap between consecutive stage probabilities or counts'
```

## Setting as formalized

`Model.lean`, `Design.lean`, `Lagrange.lean`, `Noise.lean`.

- **Outcomes.**
  - `Model U` has coefficients `c i S`, and `Y i z = Σ_S c i S · ∏_{j∈S} z_j`.
  - `HasDegree β` says `c i S = 0` when `|S| > β`.
  - `Supported N` says `c i S ≠ 0` implies `S ⊆ N i`.
  - `tte = (1/n) Σ_i (Y_i(1) − Y_i(0))`.
  - `absSum i = Σ_S |c i S|` plays the role of `Y_max`.
- **Staggered BRD.**
  - A `Schedule T` is monotone `p_0 ≤ ⋯ ≤ p_T` in `[0, 1]`.
  - Each unit draws an entry stage `v ∈ Fin (T+2)` independently with `P(v ≤ t) = p_t`
    (`stageDesign`, then `design U = prodDesign`). `v = T+1` means never treated.
  - Stage-`t` treatment is `treat t s i = [s_i ≤ t]`, which is monotone in `t`.
    This matches the paper's "individuals cannot be un-treated".
- **Staggered CRD** (`CRD.lean`).
  - A `Counts T` is monotone `k_0 ≤ ⋯ ≤ k_T`, with `k_T ≤ n`.
  - `Counts.design` is uniform over entry-stage vectors with `#{v_i ≤ t} = k_t` for every `t ≤ T`.
  - `support_nonempty` builds one such vector by ranking units.
- **Estimator.**
  - `est M x T z = Σ_{t≤T} w_t · (1/n) Σ_i Y_i(z^t)`, with `w_t = ℓ_t(1) − ℓ_t(0)` on the nodes
    `x_0, …, x_T` (`lag`, `wt`).
  - With general weights, `estW M α T z` is the same sum with `w_t` replaced by `α_t`.
  - `genEst M α z ε = (1/n) Σ_i Σ_{t≤T} α_{i,t} (Y_i(z^t) + ε_{i,t})` has weights that may differ
    across units (`GeneralVariance.lean`).
- **Noise** (`Noise.lean`).
  - `Noise K E` is a probability measure on `E` with real variables `ε k`, `k ∈ K`, that are square
    integrable and pairwise independent, with mean zero and variance `σ²`. Here `K` is the set of
    pairs (unit, stage). Neither a common law nor joint independence is needed.
  - `Noise.gaussian K v` is the paper's Assumption 3: independent `N(0, v)` variables.
  - `joint D ν` is the product of the design's measure and the noise's measure, so the noise is
    independent of the assignment. Means and variances under it are Mathlib's `∫` and `Var[·; ·]`.
  - `estObs` is `est` on `Y + ε`.

## Claims

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Thm `thm:ga_bern_var`, unbiasedness | BRD, distinct `p`, degree `β`: `E TTÊ = TTE` | Holds; `p_0 = 0` and `T = β` not needed (finding 1) | `unbiased_bernoulli`, generic `unbiased_of_marginals`; noise `unbiased_bernoulli_obs` |
| Thm `thm:ga_bern_var`, variance | `O(d²β²Y²Δ^{−2β}/n + σ²βΔ^{−2β}/n)` | Holds with explicit constant `4(T+1)² d_in d_out` (finding 7) | exact `var_est_eq`; `var_est_le`, `var_est_le_deg`, `var_bernoulli_le`; noise `var_estObs`, `var_bernoulli_obs_le` |
| Thm `thm:ga_cr_var`, unbiasedness | CRD, distinct `k`: `E TTÊ(k/n) = TTE` | Holds; same generalization | `unbiased_crd` (via `Counts.E_mono`, `E_mono_mul_inv`); noise `unbiased_crd_obs` |
| Thm `thm:ga_cr_var`, variance | `O(β²Y²(d²/n + β²/k_1)(n/Δ_k)^{2β} + …)` | Holds with explicit constants; covariance display valid for `t ≤ t'` only (finding 3); `B₂` is at most `β²/n`, sharper than stated (finding 11) | cross-stage moments `Counts.choose_mul_E_mono_pair`, `E_mono_pair_q`, `cov_mono_pair`; `B₂`: `abs_cov_mono_pair_le`, `abs_cov_mono_disjoint_le`; bound `var_crd_le`, noise `var_crd_obs_le`, paper's form `var_crd_obs_le_paper` |
| Cor `cor:lin_bounds`, BRD | `Var ≤ (1−p)/(np) L² + 2σ²/(np²)` | Holds, with the exact value | `var_linear_bernoulli_eq`, `var_linear_bernoulli_le`, `var_linear_bernoulli_obs_le` |
| Cor `cor:lin_bounds`, CRD | `Var ≤ (n−k)/((n−1)k) L² + 2σ²n/k²` | Holds, with the exact value; needs `n ≥ 2` (finding 10) | pair covariance `Counts.cov_ind`; `var_sum_ind`, `var_linear_crd_eq`, `var_linear_crd_le`, `var_linear_crd_obs_le` |
| Thm `thm:ga_varred` (`k̂` estimator), bias | bias decays exponentially in `n` | Holds exactly: bias `= −TTE · P(E₁ᶜ)`, `\|bias\| ≤ \|TTE\| T (1 − Δ)^n`, attained at `T = 1` (finding 12) | `E_estHat`, `bias_estHat`, `Schedule.prob_tie`, `abs_bias_estHat_le`, `abs_bias_estHat_le_exp`; noise `E_estHatObs`, `abs_bias_estHatObs_le_exp` |
| Thm `thm:ga_varred` (`k̂` estimator), variance | `O(β²Y²(d²/n + β²/(p_1 n))Δ_p^{−2β} + …)` | Proof sketch checked; slips (finding 4) | Not formalized |
| Lemma `eq:gen_var_bound` | generic variance bound | Holds, with `(T + 1)²` for `β²`; `\|M_i\| ≤ d_in d_out` correct (finding 9) | `var_genEst_le`, noiseless `var_genEst_noiseless_le`; interpolation weights with `B₁ = 1`: `var_est_le`, `var_est_le_cov`, `var_est_le_cov_deg`; count `card_overlap_le` |
| Lemma `lem:bern_interp_bound` | `max_t \|w_t\| = O(Δ^{−β})` | Holds: `\|w_t\| ≤ 2/Δ^T` | `abs_lag_le`, `abs_wt_le`, `sum_abs_wt_le`, `sum_wt_sq_le` |
| Lemma `lem:crazy_bound` | `\|[(pn−a)/(n−a)]^b/[pn/n]^b − 1\| = O(ab/(pn))` | True with constant 1 for `a, b ≤ pn` and `a + b ≤ n`; the proof has a slip and is not uniform in `a, b` (finding 2) | `crazy_bound`, `crazy_bound_bracket`; difference form `scaled_crazy_bound` |
| Lemma `lem:inv_bin_bound` | inverse-binomial moment | True for `np → ∞`; the proof's last line has a typo; unused (finding 5) | Not formalized |
| Thm `thm:extra_points_dont_help` (App.) | endpoint weights minimize variance among unbiased weightings | Holds; proof incomplete (finding 6) | `stageVar_ge`, `stageVar_endpoint`, `stageVar_eq_min_iff`, `extra_points_dont_help`, `extra_points_unique` |
| Remark after Thm 2 | variance tends to 0 when `d = o(log n)` | Holds for both designs, proved for evenly spaced stages when the degree grows; stronger than needed when the number of stages is fixed (finding 8) | fixed `T`: `variance_tendsto_bernoulli_obs`, `variance_tendsto_crd_obs`, `consistent_bernoulli`, `consistent_bernoulli_obs`, `consistent_crd_obs`; `T ≤ d` growing: `variance_tendsto_bernoulli_growing`, `variance_tendsto_crd_growing`; tails `tail_bernoulli`, `tail_bernoulli_obs`, `tail_crd_obs` |

Other results:

- `unbiased_linear_iff` says that a weighting is unbiased for every linear model exactly when
  `Σα = 0` and `Σα p = 1`. This makes precise the "unbiased" of the appendix theorem.
- `var_estW_linear` gives `Var = (1/n²) Σ_j (Σ_i c_{ij})² · stageVar α` for any weights.
- `E_mono_pair_mul_inv` (`ExchangePair.lean`) is the two-set extension of `E_mono_mul_inv`:
  for a permutation-invariant design, a permutation-invariant `h` and disjoint `S, S'`,
  `C(n, a) C(n − a, b) E[∏_S [P] ∏_{S'} [Q] h]` is the mean of the count of disjoint pairs. When
  `P` implies `Q` that count is `C(K_P, a) C(K_Q − a, b)` (`E_mono_pair_nested`).
- `E_est_mul_of_marginals` is `unbiased_of_marginals` given an event: if the monomial means
  weighted by `h ≥ 0` are `Q_{|S|}(x_t) E[h]`, then `E[TTÊ · h] = TTE · E[h]`.

## Findings

1. **Unbiasedness needs less than stated.** Theorems 1 and 2 assume `p_0 = 0` (respectively
   `k_0 = 0`) and exactly `β + 1` stages. The proof works for any distinct nodes and any
   `T ≥ β`.
   - The expected stage-`t` average is a polynomial of degree at most `β` in `p_t` (or in
     `k_t/n`). Lagrange interpolation on `T + 1 ≥ β + 1` distinct nodes reproduces it exactly
     (`sum_wt_eval`).
   - Python checks `p_0 = 1/5` and `T = 3 > β = 2`; Lean instantiates this case in
     `WitnessGeneral.lean` (`Deg2.unbiased`, `Deg2.variance`).
   - With `T < β` the estimator can be biased (`test_biased_when_beta_exceeds_T`).
   - Basis: Lean, with an exact computation for `T < β`. Severity: remark.
2. **Lemma `crazy_bound`.** The statement is for constants `a, b`, and there the proof's binomial
   expansion of `∏(1 + O(a/pn))` is valid once `pn` is large. Two things need repair.
   - The sum should run to `j = b`, not `b − 1`. As printed it is empty for `b = 1` and would give
     ratio 1; the ratio at `n = 6`, `pn = 3`, `a = b = 1` is `4/5`.
   - Theorem 2 uses the lemma with `a, b` up to `β` and keeps `β` in the bound, so it needs the
     bound uniformly in `a` and `b`. The step from `Σ_j O(ab/(pn))^j` to `O(ab/(pn))` needs
     `ab/(pn)` small. Where it is not small, `|ratio − 1| ≤ 1` already gives the claim.
   - Lean proves the uniform version with constant 1: for `a, b ≤ k = pn`, `a + b ≤ n`, and `k > 0`,
     `0 ≤ 1 − ratio ≤ ab/k` (`crazy_bound`, `crazy_bound_bracket`). The proof is a union bound:
     `C(k, b) ≤ C(k − a, b) + a C(k − 1, b − 1)` (`choose_le_choose_sub_add`), and
     `C(k − 1, b − 1) = (b/k) C(k, b)`. Exact enumeration for `n < 25` attains the constant.
   - The condition `a ≤ pn` is needed for uniformity: at `n = 100`, `pn = 1`, `a = 99`, `b = 1` the
     printed bracket is negative and `|ratio − 1| = 9801`, against `ab/(pn) = 99`. The bracket is a
     probability only when `pn − a` is a count, so this is the setting, not an error.
   - Basis: Lean, and exact computation for the last bullet and the value `4/5`. Severity: minor. An
     earlier version of this note said moderate; the printed step is valid for the constants of the
     statement, and the uniform version has a short repair.
3. **Theorem 2's covariance display.** The display uses `[k_t/n]^{|S|} [(k_{t'} − |S|)/(n −
   |S|)]^{|S'|}` for the joint moment. That is right for `t ≤ t'`, so the units in `S` are
   already among the `k_{t'}` treated at `t'`.
   - It is not symmetric in `t` and `t'`.
   - The bound follows by symmetry (WLOG `t ≤ t'`), but the proof does not say so.
   - Lean proves the display for `t ≤ t'` (`Counts.E_mono_pair_q`) from nested two-set
     exchangeability: `C(n, a) C(n − a, b) E[∏_S z^t ∏_{S'} z^{t'}] = C(k_t, a) C(k_{t'} − a, b)`
     (`Counts.choose_mul_E_mono_pair`). `abs_cov_mono_disjoint_le` covers `t > t'` through
     `Cov_comm`. Python finds pairs with `t > t'` where the display gives the wrong joint
     moment (`test_crd_cross_stage_moments`).
   - Basis: Lean for the display and the repair, exact computation for the failure at `t > t'`.
     Severity: minor.
4. **Theorem 3 (`k̂` estimator) proof slips.** None changes the `O(·)` conclusion. Severity: nit.
   - `Δ_p − δp` should be `Δ_p − 2δp_T` (hand derivation).
   - The two-sided Chernoff bound `P(|k̂_t − p_t n| ≥ δ p_t n) ≤ e^{−δ² p_t n/3}` lacks its factor 2.
     As a general inequality it fails: `n = 1`, `p = 1/2`, `δ = 1` gives `1` on the left and
     `e^{−1/6}` on the right (exact computation).
   - An unconditional variance bound is used to bound conditional variances. This is valid only
     because the bound is a supremum over assignments (hand derivation).
   - The paper's `|ℓ_t(1) − ℓ_t(0)| ≤ n^β` is right, although it gives no argument. The nodes are
     integers over `n` with `k_0 = 0`. For `t ≥ 1`, `ℓ_t(0) = 0` and each factor of `ℓ_t(1)` is at
     most `n`; for `t = 0`, `|ℓ_0(1)| ≤ (n − 1)^β`, and subtracting 1 stays within `n^β` (hand
     derivation; exact check over all counts with `n ≤ 9`, `T ≤ 5`).
   - The Chernoff bound `e^{−Δn/2}` for ties is valid but loose: the exact tail is
     `(1 − Δ_t)^n ≤ e^{−Δn}` (Lean, `Schedule.prob_tie`).
   - With `δ = 1/log n` the bound on `P(E₂ᶜ)` decays like `e^{−cn/log² n}`, slightly slower than
     exponentially (hand derivation).
5. **Lemma `inv_bin_bound`.** The statement has no typo; the proof does. Severity: nit; basis:
   reading and hand derivation, and floating-point computation for `np = 10`.
   - The last line of the proof has `np^{−β}` for `(np)^{−β}` (`a1_varcalc.tex` line 243).
   - Nothing in the paper uses the lemma.
   - The proof's last step needs `exp(−3δ²np/(6 + 2δ)) < (np)^{−2β}` with `δ = 1/log n`, which holds
     only when `np ≳ log³ n`; "large enough `n`" hides this. The lemma itself needs `np → ∞`, which
     fixed `p` gives: with `np = 10` held fixed and `β = 1`, `E[Y]` is `0.1130` at `n = 10000` and in
     the Poisson limit, above `(np)^{−1} = 0.1`.
6. **Appendix theorem ("extra points don't help").** The proof sets the gradient of a Lagrangian
   to zero but does not argue that the critical point is a minimum. It is one, because the
   quadratic form `stageVar` is PSD. The formalization replaces the Lagrangian with a
   completing-the-square argument.
   - Write `X = Σ_t α_t[v ≤ t]` and `J = [1 ≤ v ≤ T]`.
   - The constraints give `XJ = X` and `E X = 1`.
   - So `0 ≤ E(X − cJ)² = stageVar α + 1 − c`, with `c = 1/(p_T − p_0)` (`E_sq_dev`).

   Further points:
   - The lower bound needs only `p_0 < p_T`. Coincident intermediate probabilities are allowed.
   - Uniqueness needs strictly increasing `p`.
   - Uniqueness also needs a positive network constant `Σ_j (Σ_i c_{ij})²`. When the constant is
     zero, every unbiased weighting has variance 0.
   - "Unbiased" must mean unbiased for every linear model (`unbiased_linear_iff`).
   - The proof writes `α_T` where it means `α_t`, and see finding 14.
   - Basis: Lean. Severity: minor, for the missing minimum argument. The positive network constant is
     a degenerate case: "the unbiased estimator that minimizes variance" presupposes a single one.
7. **Constant in Theorem 1.** Our bound has `(T + 1)²`, where the paper has `β²`. The paper's `β²`
   comes from the double sum over stages `t, t′`; it bounds each `Σ_S |c_{i,S}|` by `Y_max`, as we do
   (`a1_varcalc.tex` lines 40 to 43). There are `T + 1 = β + 1` stages, so `(T + 1)²` is the exact
   count and the two agree up to `O(·)` for `β ≥ 1`. An earlier version of this note said that `β²`
   came from bounding `Σ_S |c_{i,S}|` by `β Y_max`; that was wrong. Basis: reading. Severity: remark.
8. **Consistency rate.** The paper remarks that networks with `d = o(log n)` have vanishing variance.
   - With a fixed number of stages, a fixed schedule (or count gaps at least `c n`), and bounded `Y`
     and `σ²`, `d_in d_out / n → 0` suffices under either design (`variance_tendsto_bernoulli_obs`,
     `variance_tendsto_crd_obs`, `consistent_bernoulli_obs`, `consistent_crd_obs`). For example,
     `d = o(√n)` is enough.
   - The degree `β` can be as large as `d`. With `T = β` stages the gaps are at most `1/β`, so
     Theorem 1's printed bound contains at least `β^{2β}/n`, which `d = o(log n)` does not control.
     The remark therefore does not follow from the printed bounds when `β` grows with `d`.
   - It is still true for evenly spaced stages that end at a treated share at least `c > 0`. There
     `Σ_t |w_t| ≤ 2(2/δ)^T/T! ≤ 2(2e/c)^T` (`sum_abs_wt_even_le`, `sum_abs_wt_even_le_exp`), and
     with `T ≤ d` and `d = o(log n)` the variance tends to 0 under both designs
     (`variance_tendsto_bernoulli_growing`, `variance_tendsto_crd_growing`).
   - When `β` grows with `d`, `d_in d_out/n → 0` looks insufficient. For disjoint cliques of size
     `d`, `Y_i = ∏_{j ∈ N_i} z_j`, and `p_t = t/(2d)`, the variance is `(d/n) V_d`, and `V_d` more
     than doubles at each step for `d ≤ 12` (exact computation). That `V_d` grows exponentially for
     all `d` is a hand argument, not proved.
   - Basis: Lean, except where the bullet says otherwise. Severity: remark.
9. **Lemma `gen_var_bound`.** The lemma holds for arbitrary weights `|α_{i,t}| ≤ a`, general `B₁` and
   `B₂`, and noise: `Var ≤ a²(T+1)² Y² (d_in d_out/n · max{B₁, B₂} + B₂) + (T+1) σ² a²/n`
   (`var_genEst_le`).
   - The count `|M_i| ≤ d_in d_out` of units whose neighbourhoods overlap `N_i` is correct
     (`card_overlap_le`).
   - Monomials on disjoint sets have zero covariance under BRD (`cov_mono_disjoint`).
   - At `β = 0` the printed bound is 0, because both terms carry a factor `β`, while one stage of
     noise has variance up to `σ² a²/n`. The bound needs `β ≥ 1`, or `β + 1` in place of `β`.
   - Basis: Lean, and hand derivation for `β = 0`. Severity: none; `β = 0` is a degenerate case.
10. **Corollary, CRD part.** The CRD variance `(n − k)/((n − 1)k)` uses
    `Cov(z_j, z_{j'}) = −k(n − k)/(n²(n − 1))`, which needs `n ≥ 2` (`Counts.cov_ind`).
    - The exact variance is `(n − k)/(k n² (n − 1)) · (n Σ_j L̃_j² − (Σ_j L̃_j)²)`, with
      `L̃_j = Σ_i c_{ij}` (`Counts.var_linear_crd_eq`).
    - Dropping `−(Σ_j L̃_j)² ≤ 0` and using `|L̃_j| ≤ L_max` gives the paper's bound
      (`var_linear_crd_le`). Noise adds exactly `2σ²n/k²` (`var_linear_crd_obs_le`).
    - The witness `WitnessCRD.linear_crd_exact` has variance `1/4` on two units.
    - Basis: Lean. Severity: remark, since `n = 1` is a degenerate case.
11. **Theorem 2's `B₂` is at most `β²/n`.** The paper bounds the covariance of monomials on disjoint
    sets by `[k_t/n]^a [k_{t'}/n]^b · |ratio − 1|`, bounds the two brackets by 1, and applies
    `crazy_bound`, getting `B₂ = O(β²/k_1)`.
    - Keeping the factor `[k_{t'}/n]^b` gives `0 ≤ [k_{t'}/n]^b − [(k_{t'} − a)/(n − a)]^b ≤ ab/n`
      (`scaled_crazy_bound`), by the union bound of finding 2 divided by `C(n, b)`. The only
      conditions are `a ≤ k_{t'}` and `a + b ≤ n`. Disjointness gives the second, and when `a > k_t`
      the covariance is zero.
    - So `|Cov| ≤ β²/n` for every pair of stages and every `β` (`abs_cov_mono_disjoint_le`).
    - Theorem 2 then reads `Var ≤ 4(T+1)² Y² (d_in d_out/n + β²/n) (n/Δ_k)^{2T} + 4(T+1) σ²
      (n/Δ_k)^{2T}/n` (`var_crd_le`, `var_crd_obs_le`). The paper's form with `β²/k_1` follows from
      `k_1 ≤ n` (`var_crd_obs_le_paper`).
    - Like Theorem 1, neither `k_0 = 0` nor `T = β` is needed, and the constant is `(T+1)²`, not `β²`
      (finding 7).
    - An earlier version of this note had `β²/(n − β + 1)` and asked for `2β ≤ n + 2` in the paper's
      form. Neither is needed.
    - Basis: Lean. Severity: remark.
12. **Theorem 3's bias is exact.** Let `E₁ = {k̂_0 < ⋯ < k̂_T}`. The estimator is 0 off `E₁`.
    - BRD is permutation invariant (`Schedule.permInvariant`), so given `k̂ = c` the stage
      moments are those of CRD(`c`). By `E_mono_mul_inv` with `h = [k̂ = c]`, for a model of
      degree `β ≤ T` and any schedule, `E[TTÊ(k̂/n)] = TTE · P(E₁)` (`E_estHat`). The bias is
      `−TTE · P(E₁ᶜ)` (`bias_estHat`), as the paper says.
    - A tie between stages `t` and `t + 1` means no unit enters at `t + 1`, so
      `P(k̂_{t+1} = k̂_t) = (1 − (p_{t+1} − p_t))^n` (`Schedule.prob_tie`).
    - With gaps at least `Δ`, `|bias| ≤ |TTE| · T · (1 − Δ)^n ≤ |TTE| · T · e^{−Δn}`
      (`abs_bias_estHat_le`, `_exp`). This replaces the paper's Chernoff `e^{−Δn/2}`
      (finding 4).
    - Noise leaves the mean unchanged, although the weights depend on the assignment (`E_estHatObs`,
      `abs_bias_estHatObs_le_exp`).
    - The bound is attained at `T = 1`: with `p = (0, 1/2)`, two units and TTE 1,
      `E[TTÊ(k̂/n)] = 3/4` (`WitnessCRD.E_estHat'`, `bias_tight`). With one gap the union bound
      over ties is exact; for `T ≥ 2` it need not be.
    - Basis: Lean. Severity: remark.
13. **The baseline `DM(λ)` compares a count with a share.** Section 4 (`s4_experiments.tex`, the
    display after "This estimator is given by") defines `U_i` as the number of treated individuals in
    `N_i \ {i}`, takes `λ ∈ [0, 1]`, and keeps unit `i` when `1(U_i ≥ λ)`. The text says the unit
    counts when "at least `λ` of the individual's neighborhood" has its treatment.
    - With the paper's `λ = 0.75`, `1(U_i ≥ λ) = 1(U_i ≥ 1)` for every neighbourhood size. With 10
      other neighbours and 1 treated, the printed indicator is 1 and the described one is 0.
    - The formula should read `U_i ≥ λ (|N_i| − 1)`, and the same for the control count `Ũ_i`.
    - No numbered result uses `DM(λ)`. A reader who codes the baseline from the formula gets a
      different estimator. The authors' code was not checked, so whether the figures use the formula
      or the text is unknown.
    - Basis: reading, and exact computation for the indicator
      (`test_dm_lambda_indicator_count_against_fraction`). Severity: minor. It has no result label.
14. **Other slips (nits, by reading).** None changes a numbered result.
    - The simulation model's `c̃_{ij} = v_j |N_i| / Σ_{k:(k,j)∈E} |N_k|` normalizes over the
      in-neighbours of `j`. The text says `v_j` is shared among the out-neighbours, so with `(j, i) ∈ E`
      meaning that `j` affects `i`, the sum should run over `(j, k) ∈ E`.
    - In the appendix proof, the first line of the derivative with respect to `α_1` has a term
      `− 2p_1 Σ` that should be `+ 2p_1 Σ`, as in the next line. The proof also calls an equality "the
      second inequality".
    - Theorem 2's unbiasedness display writes `F_C(k/n)` without the stage index of `k_t`.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorems 1 and 2, `unbiased_*` | distinct nodes, `β ≤ T` | interpolation at `T + 1` nodes | stated in the paper (BRD(`p`) and CRD(`k`) have distinct entries, `T = β`) |
| All noisy results | noise independent of the assignment | the law of total variance drops the cross term | implied by the setting; the proof of Lemma `gen_var_bound` uses it |
| Theorem 2, `var_crd_*` | `n ≥ 1`, `k_T ≤ n` | the design exists | implied by the setting |
| Theorem 2, `var_crd_obs_le_paper` | `T ≥ 1`, `k_1 > 0` | the bound divides by `k_1` | presupposed by the display; follows from `k_0 = 0` and distinct counts when `β ≥ 1` |
| Corollary 1, CRD | `n ≥ 2` | the bound divides by `n − 1` | presupposed by the display (finding 10) |
| Corollary 1 | `p > 0`, `k > 0` | the bounds divide by them | presupposed by the display |
| Theorem 3 bias | gaps at least `Δ`; in the exponential form `Δ ≤ 1` | rate of decay | definition of `Δ_p`; `Δ ≤ 1` holds because the `p_t` are in `[0, 1]` and `T ≥ 1` |
| Lemma `crazy_bound` | `a, b ≤ k`, `a + b ≤ n`, `k > 0` | the brackets are probabilities with nonzero denominators | presupposed by the expression (finding 2) |
| Lemma `gen_var_bound` | deterministic weights | the proof takes them out of the covariance | implied by the paper's proof |
| Appendix theorem, `extra_points_dont_help` | `T ≥ 1` | two distinct endpoints | implied by "extra points" |
| Appendix theorem, `extra_points_unique` | `n ≥ 1`, `Σ_j (Σ_i c_{ij})² > 0` | otherwise every unbiased weighting has variance 0 | presupposed by "the estimator that minimizes variance" (finding 6) |
| Remark, fixed `T` | `n → ∞`, bounded `Y` and `σ²`; fixed schedule, or CRD count gaps at least `c n` | the constants in the bounds must not grow | reading recorded in the outline |
| Remark, growing `T` | evenly spaced stages ending at a share at least `c`; `T ≤ d`; `β ≤ d` | `Δ^{−2β}` is not controlled in general | reading recorded in the outline (finding 8) |

## Not formalized

- **Theorem 3 (`k̂`), variance.** The bias half is proved (finding 12). The variance bound is
  asymptotic: it conditions on a concentration event for `k̂` with tuning `δ = 1/log n`, bounds
  conditional variances with Theorem 2 at random nodes `k̂/n`, and holds only for "sufficiently
  large `n`". An explicit version would need a Chernoff bound for `k̂` and the law of total
  variance over count vectors. Both exist upstream ("Upstream search"); the argument was not
  assembled here.
- **Lemma `inv_bin_bound`.** Unused (finding 5).
- **Experiments.** Simulations; findings 13 and 14 are the only claims checked there.

## Upstream search

Searched with `scripts/find-upstream.py`; logs in `~/data/experiment-lib/logs/upstream-search/`:
`2026-12-24-cortez-eichhorn-yu-rederiv.txt` and `2026-12-24-cortez-eichhorn-yu-fixes.txt`.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Variance of a sum of independent variables | present, used | `ProbabilityTheory.IndepFun.variance_sum`, `variance_add_prod` (Mathlib, `Probability/Moments/Variance.lean`) |
| Chebyshev's inequality | present, used | `FiniteDesign.chebyshev` (Causalean); `ProbabilityTheory.meas_ge_le_variance_div_sq` (Mathlib) |
| A finite design as a measure | present, used | `FiniteDesign.toMeasure`, `integral_toMeasure`, `variance_toMeasure` (Causalean, `Stat/FiniteDesign/FiniteDesignMeasure.lean`) |
| Binomial Chernoff bounds (Theorem 3 variance) | present, not used | `measureReal_sum_ge_one_add_mul_le_exp_div_three`, `measureReal_sum_le_one_sub_mul_le_exp` (PaperLib, `Probability/Concentration/MultiplicativeChernoff.lean`) |
| Law of total variance on a finite mixture (Theorem 3 variance) | present, not used | `var_mixDesign` (`ExperimentLib/Core/Design/MixtureDesign.lean`) |
| BRD as a mixture of CRDs over the count vector | partial | `E_mono_mul_inv` (`Exchange.lean`) and `reweightDesign` (`ExperimentLib/Statistics/DesignBased/Reweight.lean`) give conditional moments, not a mixture identity |
| Inverse moments of a positive binomial (Lemma `inv_bin_bound`) | partial | `ProbabilityTheory.binomialInvSum_sub_asymp_le` (PaperLib, `Probability/Moments/SubGaussianMoments.lean`) is the case `β = 1` with `p` fixed; `lintegral_inv_one_add_sum_le` (LMLExplore, `Probability/Independence/InverseSum.lean`) bounds `E[1/(1 + S)]`. Neither has a general power |
| Joint moments of a staggered CRD across stages | partial | single-stage pair moments are in Causalean's `Experimentation/TwoStageInterference/CompleteRandomization.lean`. Proved in `ExchangePair.lean` and `CRDVariance.lean` |
| Variance of a linear statistic under complete randomization (Corollary 1) | present, not used | `variance_sampleTotal_uniformSubsetMeasure` (PaperLib, `Statistics/SurveySampling/BlockDesign.lean`), a measure on subsets rather than a `Counts` design; `docs/notes/upstream-map.md` lists the fact as a candidate for merging |
| Lagrange interpolation | present, used | `Lagrange.eq_interpolate`, `Lagrange.basis` (Mathlib) |
| The ratio bound of Lemma `crazy_bound`, and the weight sum on evenly spaced nodes | not found | terms `falling factorial ratio\|descFactorial.{0,30}div`, `inverse moment`, `sampling without replacement`, `Lebesgue constant`, `equidistant\|equispaced\|evenly spaced` (second log), judged from file titles. Each is a short proof from Mathlib's binomial coefficients |

## Modules

| File | Lines | Content |
|---|---|---|
| `Model.lean` | 132 | `mono`, `Model`, `HasDegree`, `Supported`, `tte`, `absSum`, `influence`, `Y_depends_only` |
| `Lagrange.lean` | 167 | `lag`, `wt`, `sum_wt_eval`, `sum_wt_pow`, `abs_wt_le`, `sum_abs_wt_le`, `wt_two_nodes` |
| `Design.lean` | 186 | `Schedule`, `stageDesign`, `design`, `treat`, `E_mono`, `E_mono_mul` |
| `Unbiased.lean` | 114 | `est`, `E_est`, `unbiased_of_marginals`, `unbiased_bernoulli` |
| `Variance.lean` | 314 | `cov_mono`, `var_est_eq`, `var_est_le`, `card_overlap_le`, `var_bernoulli_le` |
| `Noise.lean` | 282 | `Noise`, `Noise.gaussian`, `joint`, `integral_joint`, `variance_joint`, `estObs`, `E_estObs`, `var_estObs`, `unbiased_bernoulli_obs`, `var_bernoulli_obs_le` |
| `Linear.lean` | 308 | β = 1: `var_estW_linear`, `unbiased_linear_iff`, `var_linear_bernoulli_eq/_le/_obs_le` |
| `ExtraPoints.lean` | 281 | `stageVar_ge`, `stageVar_endpoint`, `stageVar_eq_min_iff`, `extra_points_dont_help`, `extra_points_unique` |
| `Exchange.lean` | 157 | `PermInvariant`, `E_comp_perm`, `sum_mono_powersetCard`, `E_mono_mul_inv`, `E_mono_inv` |
| `CRD.lean` | 255 | `crdPoly`, `Counts`, `Counts.design`, `support_nonempty`, `choose_mul_E_mono`, `unbiased_crd` |
| `Asymptotic.lean` | 283 | `tail_bernoulli`, `tail_bernoulli_obs`, `tail_crd_obs`, `variance_tendsto_bernoulli_obs`, `variance_tendsto_crd_obs`, `consistent_bernoulli`, `consistent_bernoulli_obs`, `consistent_crd_obs` |
| `ExchangePair.lean` | 223 | `mono_map_perm`, `exists_perm_map_pair`, `sum_mono_powersetCard_of`, `sum_pair_mono`, `E_mono_pair_mul_inv`, `E_mono_pair_inv`, `E_mono_pair_nested` |
| `CrazyBound.lean` | 219 | `q`, `q_eq_bracket`, `q_succ`, `choose_le_choose_sub_add`, `q_sub_le`, `crazy_bound`, `crazy_bound_bracket`, `scaled_crazy_bound` |
| `CRDVariance.lean` | 425 | `Counts.choose_mul_E_mono_pair`, `E_mono_q`, `E_mono_pair_q`, `cov_mono_pair`, `abs_cov_mono_pair_le`, `abs_cov_mono_disjoint_le`; `var_est_le_cov`, `var_est_le_cov_deg`; `unbiased_crd_obs`, `var_crd_le`, `var_crd_obs_le`, `var_crd_obs_le_paper` |
| `GeneralVariance.lean` | 254 | Lemma `gen_var_bound`: `genEst`, `var_genEst_noiseless_le`, `var_genEst_le`, `estObs_eq_genEst` |
| `GrowingDegree.lean` | 337 | `prod_abs_sub`, `sum_abs_wt_even_le`, `sum_abs_wt_even_le_exp`, `growth_tendsto`, `variance_tendsto_bernoulli_growing`, `variance_tendsto_crd_growing` |
| `CRDLinear.lean` | 264 | `Var_congr_support`, `Counts.E_ind`, `E_ind_pair`, `var_ind`, `cov_ind`, `var_sum_ind`, `var_linear_crd_eq`, `var_linear_crd_le`, `var_linear_crd_obs_le` |
| `RealizedCounts.lean` | 481 | `E_est_mul_of_marginals`, `Schedule.permInvariant`, `estHat`, `E_estHat`, `bias_estHat`, `Schedule.prob_tie`, `abs_bias_estHat_le`, `abs_bias_estHat_le_exp`; noise `estHatObs`, `E_estHatObs`, `abs_bias_estHatObs_le_exp` |
| `Witness.lean` | 182 | two units, `T = 1`, `p = (0, 1/2)`, `Y_i = z_i` (TTE 1), standard Gaussian noise, CRD counts `(0, 1)` |
| `WitnessGeneral.lean` | 375 | `Deg2`: three units, `β = 2`, `T = 3`, `p = (1/5, 2/5, 3/5, 4/5)`, `Y_i = z_i + z_i z_{i+1}` (`unbiased`, `variance`); `Seq`: tails on two units, consistency for both designs along growing edgeless populations, and `growing_bernoulli`, `growing_crd` with `k + 1` stages on `2(k+1)2^{(k+1)²}` units |
| `WitnessCRD.lean` | 260 | `crazy_value`, `crazy` (`k = 4`, `n = 6`, `a = 1`, `b = 2`: `1/4 ≤ 1/2`); counts `(0, 1, 2)` on three units: `cross_moment` (`1/6`), `cross_cov` (`−1/18`), `cross_cov_le` (`1/3`); `Y_0 = z_0` under CRD(0, 1): `linear_crd_exact` (`1/4`), `linear_crd_le`, `linear_crd_obs` (`≤ 5`), `variance_crd` (`≤ 64`), `variance_crd_paper` (`≤ 112`, Gaussian noise); `Y_0 = z_0`, `Y_1 = z_1` under counts `(0, 1, 2)` (exact variance `2/9`): `variance_crd_two_stage` (`≤ 1944`); `E_estHat'`, `E_estHatObs'` (`3/4`), `bias_tight`, `bias_obs_le` |
| `WitnessApplied.lean` | 71 | `bern_interp_model`; `gen_var_model`; `gen_var_general` (weights that vary across units, Gaussian noise, `≤ 7`) |

## Statement grades

Back-translated by a reviewer who read only the Lean, then updated by the session that changed the
statements on 2026-12-24. A separate reader then checked the entries for new or changed statements;
two grades of the remark after Theorem 2 were changed on that advice.

```yaml
- alias: thm_1_unbiased
  label: "Theorem 1"
  grade: side result
  back_translation: |
    For a finite set U of n units, T in N, any BRD schedule p with p_0, ..., p_T pairwise distinct,
    and any model c of degree at most beta ≤ T:  E_BRD[ est_p(z^0..z^T) ] = TTE.
    No network hypothesis, no p_0 = 0, no T = beta, no noise. The expectation is over entry stages.
    Here U is a finite set of n units, the model has a coefficient c_{i,S} for every unit i and set
    S of units, Y_i(z) = sum_S c_{i,S} prod_{j in S} z_j, TTE = (1/n) sum_i (Y_i(1) - Y_i(0)), and
    A_i = sum_S |c_{i,S}|.
    BRD: p_t is nondecreasing in [0,1]; each unit independently draws an entry stage v with P(v ≤ t)
    = p_t, and z^t_i = 1{v_i ≤ t}.
    est_x = sum_{t≤T} w_t (1/n) sum_i Y_i(z^t), with w_t = l_t(1) - l_t(0) and l_t the Lagrange
    basis on the nodes x_0..x_T; estObs_x adds noise eps_{i,t} to each Y_i(z^t).
    This is the noiseless step of the noisy statement.
- alias: thm_1_unbiased_marginals
  label: "Theorem 1"
  grade: side result
  back_translation: |
    Let D be any finite design on a finite Omega, Z_t(omega) in {0,1}^U any stage assignments, c a
    model of degree at most beta ≤ T, and x_0..x_T distinct reals. Suppose there are real
    polynomials
    Q_m (m in N), deg Q_m ≤ m for all m, with Q_|S|(1) - Q_|S|(0) = 1{S nonempty} for all |S| ≤
    beta,
    and E_D[prod_{j in S} Z_{t,j}] = Q_|S|(x_t) for all t ≤ T and all |S| ≤ beta.
    Then E_D[ est_x(Z_0..Z_T) ] = TTE.
- alias: thm_1_unbiased_obs
  label: "Theorem 1"
  grade: matched
  back_translation: |
    Under the hypotheses of thm_1_unbiased, with noise variables that are square integrable and
    pairwise independent over (unit, stage), with mean 0 and variance sigma^2, on any probability
    space, independent of the assignment (Gaussian noise included):
    E[ estObs_p ] = TTE, the expectation being over the assignment and the noise.
- alias: thm_1_var_eq
  label: "Theorem 1"
  grade: side result
  back_translation: |
    For any finite design D, any stage assignments Z_t, any model c, any nodes x (not necessarily
    distinct) and any T:
    Var_D(est_x) = sum over k=(i,t,S), l=(i',t',S') of a_k a_l Cov_D(prod_S Z_t, prod_S' Z_t'),
    where a_(i,t,S) = w_t c_{i,S} / n and t, t' range over 0..T.
- alias: thm_1_var_le
  label: "Theorem 1"
  grade: side result
  back_translation: |
    Let c be supported on in-neighbourhoods N, D any finite design, Z_t any stage assignments, x any
    nodes. Suppose Cov_D(prod_S Z_t, prod_S' Z_t') = 0 for all t, t' ≤ T and all disjoint S, S' (any
    size). Then
    Var_D(est_x) ≤ (1/n)^2 (sum_{t≤T} |w_t|)^2 sum_{i,i'} 1{N_i meets N_i'} A_i A_i',
    with A_i = sum_S |c_{i,S}|. The hypothesis is on disjoint sets of treated units, not on units
    with disjoint neighbourhoods.
- alias: thm_1_var_le_deg
  label: "Theorem 1"
  grade: side result
  back_translation: |
    Under the hypotheses of thm_1_var_le, and if |N_i| ≤ d_in for all i, |{i : j in N_i}| ≤ d_out
    for
    all j, and A_i ≤ Y for all i:
    Var_D(est_x) ≤ (sum_{t≤T} |w_t|)^2 Y^2 d_in d_out / n.
- alias: thm_1_var
  label: "Theorem 1"
  grade: side result
  back_translation: |
    BRD schedule p with p_t + Delta ≤ p_{t+1} for all t < T and 0 < Delta; c supported on N with
    in-degree ≤ d_in, out-degree ≤ d_out, and A_i ≤ Y. Then
    Var_BRD(est_p) ≤ 4 (T+1)^2 d_in d_out Y^2 / (n Delta^{2T}).
    This is the noiseless step of the noisy statement.
- alias: thm_1_var_estObs
  label: "Theorem 1"
  grade: side result
  back_translation: |
    For any finite design D, stage assignments Z_t, model, nodes x and T, with noise variables that
    are square integrable and pairwise independent over (unit, stage), with mean 0 and variance
    sigma^2, on any probability space, independent of the assignment (Gaussian noise included):
    Var(estObs_x) = Var_D(est_x) + (sigma^2 / n) sum_{t≤T} w_t^2.
- alias: thm_1_var_obs
  label: "Theorem 1"
  grade: matched
  back_translation: |
    Under the hypotheses of thm_1_var (a BRD schedule with gaps ≥ 0 < Delta, coefficients supported
    on N, in-degree ≤ d_in, out-degree ≤ d_out, A_i ≤ Y), with noise variables that are square
    integrable and pairwise independent over (unit, stage), with mean 0 and variance sigma^2, on any
    probability space, independent of the assignment (Gaussian noise included):
    Var(estObs_p) ≤ 4 (T+1)^2 d_in d_out Y^2 / (n Delta^{2T}) + 4 (T+1) sigma^2 / (n Delta^{2T}).
    With T = beta ≥ 1 this is the paper's bound; at beta = 0 both sides are finite and the estimator
    is 0.
- alias: thm_2_unbiased
  label: "Theorem 2"
  grade: side result
  back_translation: |
    n ≥ 1 units; monotone counts k_0 ≤ ... ≤ k_T with k_T ≤ n and k_t/n pairwise distinct (t ≤ T);
    model of degree at most beta ≤ T. Under CRD(k), E[ est_{k/n}(z^0..z^T) ] = TTE.
    No network, no k_0 = 0, no T = beta, no noise.
    Here U is a finite set of n units, the model has a coefficient c_{i,S} for every unit i and set
    S of units, Y_i(z) = sum_S c_{i,S} prod_{j in S} z_j, TTE = (1/n) sum_i (Y_i(1) - Y_i(0)), and
    A_i = sum_S |c_{i,S}|.
    CRD(k): entry stages uniform among assignments with exactly k_t units treated by stage t, for
    nondecreasing k_t ≤ n.
    est_x = sum_{t≤T} w_t (1/n) sum_i Y_i(z^t), with w_t = l_t(1) - l_t(0) and l_t the Lagrange
    basis on the nodes x_0..x_T; estObs_x adds noise eps_{i,t} to each Y_i(z^t).
    This is the noiseless step of the noisy statement.
- alias: thm_2_unbiased_obs
  label: "Theorem 2"
  grade: matched
  back_translation: |
    Under the hypotheses of thm_2_unbiased (n ≥ 1, counts k_t ≤ n with distinct k_t/n, degree ≤ beta
    ≤ T), with noise variables that are square integrable and pairwise independent over (unit,
    stage), with mean 0 and variance sigma^2, on any probability space, independent of the
    assignment (Gaussian noise included):
    E[ estObs_{k/n} ] = TTE.
- alias: thm_2_cross_moment
  label: "Theorem 2"
  grade: side result
  back_translation: |
    CRD(k) with k_T ≤ n; disjoint S, S' with |S| = a, |S'| = b; stages t ≤ t' ≤ T. Then
    E[prod_S z^t prod_S' z^{t'}] = q(k_t, n, a) * q(k_{t'} - a, n - a, b),
    with q(k,n,b) = C(k,b)/C(n,b).
    CRD(k): entry stages uniform among assignments with exactly k_t units treated by stage t, for
    nondecreasing k_t ≤ n.
    q(k,n,b) = C(k,b)/C(n,b).
- alias: thm_2_cov
  label: "Theorem 2"
  grade: side result
  back_translation: |
    Same setting (S, S' disjoint, t ≤ t' ≤ T):
    Cov(prod_S z^t, prod_S' z^{t'}) = q(k_t,n,a) [ q(k_{t'} - a, n - a, b) - q(k_{t'}, n, b) ].
    CRD(k): entry stages uniform among assignments with exactly k_t units treated by stage t, for
    nondecreasing k_t ≤ n.
    q(k,n,b) = C(k,b)/C(n,b).
- alias: thm_2_cov_disjoint
  label: "Theorem 2"
  grade: side result
  back_translation: |
    CRD(k) with k_T ≤ n; disjoint S, S' with |S|, |S'| ≤ beta; any t, t' ≤ T:
    |Cov(prod_S z^t, prod_S' z^{t'})| ≤ beta^2 / n. No condition links beta and n.
- alias: thm_2_var
  label: "Theorem 2"
  grade: side result
  back_translation: |
    n ≥ 1; CRD(k), k_T ≤ n, k_t + Delta ≤ k_{t+1} for t < T with 0 < Delta (in counts); c supported
    on N with in/out-degrees ≤ d_in, d_out, A_i ≤ Y, degree ≤ beta. Then
    Var(est_{k/n}) ≤ 4(T+1)^2 Y^2 ( d_in d_out / n + beta^2/n ) (n/Delta)^{2T}.
    This is the noiseless step of the noisy statement.
- alias: thm_2_var_obs
  label: "Theorem 2"
  grade: matched
  back_translation: |
    Under the hypotheses of thm_2_var, with noise variables that are square integrable and pairwise
    independent over (unit, stage), with mean 0 and variance sigma^2, on any probability space,
    independent of the assignment (Gaussian noise included):
    Var(estObs_{k/n}) ≤ [bound of thm_2_var] + 4(T+1) sigma^2 (n/Delta)^{2T} / n.
    The term beta^2/n is at most the paper's beta^2/k_1.
- alias: thm_2_var_paper
  label: "Theorem 2"
  grade: regularity
  back_translation: |
    Under the hypotheses of thm_2_var_obs, with T ≥ 1 and k_1 > 0:
    Var(estObs_{k/n}) ≤ 4(T+1)^2 Y^2 ( d_in d_out / n + beta^2 / k_1 ) (n/Delta)^{2T}
                         + 4(T+1) sigma^2 (n/Delta)^{2T} / n.
    The added conditions make beta^2/k_1 meaningful; with k_0 = 0 and distinct counts they hold for
    beta ≥ 1.
- alias: cor_1_bern_eq
  label: "Corollary 1"
  grade: side result
  back_translation: |
    T = 1, p_0 = 0, p = p_1 > 0 (p ≤ 1), model of degree ≤ 1. Under BRD,
    Var(est_p) = (1 - p)/(n^2 p) * sum_j (sum_i c_{i,{j}})^2. No noise.
    Here U is a finite set of n units, the model has a coefficient c_{i,S} for every unit i and set
    S of units, Y_i(z) = sum_S c_{i,S} prod_{j in S} z_j, TTE = (1/n) sum_i (Y_i(1) - Y_i(0)), and
    A_i = sum_S |c_{i,S}|.
    BRD: p_t is nondecreasing in [0,1]; each unit independently draws an entry stage v with P(v ≤ t)
    = p_t, and z^t_i = 1{v_i ≤ t}.
    est_x = sum_{t≤T} w_t (1/n) sum_i Y_i(z^t), with w_t = l_t(1) - l_t(0) and l_t the Lagrange
    basis on the nodes x_0..x_T; estObs_x adds noise eps_{i,t} to each Y_i(z^t).
- alias: cor_1_bern
  label: "Corollary 1"
  grade: side result
  back_translation: |
    Same setting, and influence L_j = sum_i sum_{S containing j} |c_{i,S}| ≤ L for every j:
    Var(est_p) ≤ (1 - p)/(n p) * L^2. No noise.
    This is the noiseless step of the noisy statement.
- alias: cor_1_bern_obs
  label: "Corollary 1"
  grade: regularity
  back_translation: |
    T = 1, p_0 = 0, p = p_1 > 0, model of degree ≤ 1, influence L_j ≤ L for every j, with noise
    variables that are square integrable and pairwise independent over (unit, stage), with mean 0
    and variance sigma^2, on any probability space, independent of the assignment (Gaussian noise
    included):
    Var(estObs_p) ≤ (1 - p) L^2/(n p) + 2 sigma^2/(n p^2).
- alias: cor_1_crd_eq
  label: "Corollary 1"
  grade: side result
  back_translation: |
    n ≥ 2, T = 1, counts k_0 = 0 < k = k_1 ≤ n, model of degree ≤ 1, L~_j = sum_i c_{i,{j}}. Under
    CRD, Var(est_{k/n}) = (n - k)/(k n^2 (n - 1)) * ( n sum_j L~_j^2 - (sum_j L~_j)^2 ). No noise.
    Here U is a finite set of n units, the model has a coefficient c_{i,S} for every unit i and set
    S of units, Y_i(z) = sum_S c_{i,S} prod_{j in S} z_j, TTE = (1/n) sum_i (Y_i(1) - Y_i(0)), and
    A_i = sum_S |c_{i,S}|.
    CRD(k): entry stages uniform among assignments with exactly k_t units treated by stage t, for
    nondecreasing k_t ≤ n.
    est_x = sum_{t≤T} w_t (1/n) sum_i Y_i(z^t), with w_t = l_t(1) - l_t(0) and l_t the Lagrange
    basis on the nodes x_0..x_T; estObs_x adds noise eps_{i,t} to each Y_i(z^t).
- alias: cor_1_crd
  label: "Corollary 1"
  grade: side result
  back_translation: |
    Same setting with influence L_j ≤ L for all j: Var(est_{k/n}) ≤ (n - k)/((n - 1) k) * L^2.
    This is the noiseless step of the noisy statement.
- alias: cor_1_crd_obs
  label: "Corollary 1"
  grade: regularity
  back_translation: |
    n ≥ 2, T = 1, counts k_0 = 0 < k = k_1 ≤ n, model of degree ≤ 1, influence L_j ≤ L for every j,
    with noise variables that are square integrable and pairwise independent over (unit, stage),
    with mean 0 and variance sigma^2, on any probability space, independent of the assignment
    (Gaussian noise included):
    Var(estObs_{k/n}) ≤ (n - k) L^2/((n - 1) k) + 2 sigma^2 n / k^2.
- alias: thm_3_E
  label: "Theorem 3 bias"
  grade: side result
  back_translation: |
    n ≥ 1, any BRD schedule p (ties allowed), model of degree ≤ beta ≤ T. Let khat_t = number of
    units with entry stage ≤ t, and E1 = {khat_0 < khat_1 < ... < khat_T}. Let estHat = est with
    nodes
    khat_t/n and weights computed from them on E1, and 0 off E1. Then E[estHat] = TTE * P(E1).
    Here U is a finite set of n units, the model has a coefficient c_{i,S} for every unit i and set
    S of units, Y_i(z) = sum_S c_{i,S} prod_{j in S} z_j, TTE = (1/n) sum_i (Y_i(1) - Y_i(0)), and
    A_i = sum_S |c_{i,S}|.
    BRD: p_t is nondecreasing in [0,1]; each unit independently draws an entry stage v with P(v ≤ t)
    = p_t, and z^t_i = 1{v_i ≤ t}.
    est_x = sum_{t≤T} w_t (1/n) sum_i Y_i(z^t), with w_t = l_t(1) - l_t(0) and l_t the Lagrange
    basis on the nodes x_0..x_T; estObs_x adds noise eps_{i,t} to each Y_i(z^t).
- alias: thm_3_bias
  label: "Theorem 3 bias"
  grade: side result
  back_translation: |
    Same hypotheses: E[estHat] - TTE = -TTE * P(not E1).
- alias: thm_3_bias_le
  label: "Theorem 3 bias"
  grade: side result
  back_translation: |
    Same, with p_t + Delta ≤ p_{t+1} for all t < T:
    |E[estHat] - TTE| ≤ |TTE| * T * (1 - Delta)^n.
    This is the noiseless step of the noisy statement.
- alias: thm_3_bias_exp
  label: "Theorem 3 bias"
  grade: side result
  back_translation: |
    Same, with also Delta ≤ 1: |E[estHat] - TTE| ≤ |TTE| * T * exp(-Delta n).
    This is the noiseless step of the noisy statement.
- alias: thm_3_E_obs
  label: "Theorem 3 bias"
  grade: side result
  back_translation: |
    n arbitrary, any BRD schedule and model, with noise variables that are square integrable and
    pairwise independent over (unit, stage), with mean 0 and variance sigma^2, on any probability
    space, independent of the assignment (Gaussian noise included). Let estHatObs be the estimator
    with nodes khat_t/n on the noisy outcomes, and 0 when two consecutive counts tie. Then
    E[estHatObs] = E[estHat], the noiseless mean.
- alias: thm_3_bias_exp_obs
  label: "Theorem 3 bias"
  grade: matched
  back_translation: |
    n ≥ 1, a BRD schedule with p_t + Delta ≤ p_{t+1} for t < T and Delta ≤ 1, model of degree ≤ beta
    ≤ T, with noise variables that are square integrable and pairwise independent over (unit,
    stage), with mean 0 and variance sigma^2, on any probability space, independent of the
    assignment (Gaussian noise included):
    |E[estHatObs] - TTE| ≤ |TTE| * T * exp(-Delta n).
- alias: gen_var
  label: "Lemma gen_var_bound"
  grade: matched
  back_translation: |
    Estimator (1/n) sum_i sum_{t≤T} alpha_{i,t} (Y_i(Z_t) + eps_{i,t}) with fixed weights
    |alpha_{i,t}| ≤ a, under any finite design D and any stage assignments Z_t, with noise variables
    that are square integrable and pairwise independent over (unit, stage), with mean 0 and variance
    sigma^2, on any probability space, independent of the assignment (Gaussian noise included). The
    model has degree ≤ beta and coefficients supported on N, with in/out-degrees ≤ d_in, d_out and
    A_i ≤ Y. Suppose |Cov_D(prod_S Z_t, prod_S' Z_t')| ≤ B1 when S and S' intersect and ≤ B2 when
    they are disjoint, for all t, t' ≤ T and |S|, |S'| ≤ beta. Then
    Var ≤ a^2 (T+1)^2 Y^2 ( (d_in d_out / n) max(B1, B2) + B2 ) + (T+1) sigma^2 a^2 / n.
    With T = beta ≥ 1 this is the paper's bound.
- alias: gen_var_noiseless
  label: "Lemma gen_var_bound"
  grade: side result
  back_translation: |
    The same without noise: Var_D ≤ a^2 (T+1)^2 Y^2 ( (d_in d_out / n) max(B1, B2) + B2 ).
- alias: gen_var_overlap
  label: "Lemma gen_var_bound"
  grade: side result
  back_translation: |
    For any neighbourhoods N_i on a finite U with |N_i| ≤ d_in and |{i : j in N_i}| ≤ d_out, and any
    unit i: #{i' : N_i and N_i' intersect} ≤ d_in d_out.
- alias: gen_var_cov
  label: "Lemma gen_var_bound"
  grade: side result
  back_translation: |
    c supported on N and of degree ≤ beta; D any finite design; Z_t any stage assignments; x any
    nodes;
    B ≥ 0 with |Cov_D(prod_S Z_t, prod_S' Z_t')| ≤ B for all t, t' ≤ T and disjoint S, S' of size
    ≤ beta. Then
    Var_D(est_x) ≤ (1/n)^2 (sum_t |w_t|)^2 sum_{i,i'} (1{N_i meets N_i'} + B) A_i A_i'. The weights
    are the Lagrange weights (the same for all units), the bound for overlapping pairs is fixed at
    1, and there is no noise.
    Here U is a finite set of n units, the model has a coefficient c_{i,S} for every unit i and set
    S of units, Y_i(z) = sum_S c_{i,S} prod_{j in S} z_j, TTE = (1/n) sum_i (Y_i(1) - Y_i(0)), and
    A_i = sum_S |c_{i,S}|.
    est_x = sum_{t≤T} w_t (1/n) sum_i Y_i(z^t), with w_t = l_t(1) - l_t(0) and l_t the Lagrange
    basis on the nodes x_0..x_T; estObs_x adds noise eps_{i,t} to each Y_i(z^t).
    A special case of gen_var, tagged beside it.
- alias: gen_var_cov_deg
  label: "Lemma gen_var_bound"
  grade: side result
  back_translation: |
    Under the hypotheses of gen_var_cov with in/out-degrees ≤ d_in, d_out and A_i ≤ Y:
    Var_D(est_x) ≤ (sum_t |w_t|)^2 Y^2 ( d_in d_out / n + B ).
    A special case of gen_var, tagged beside it.
- alias: gen_var_disjoint
  label: "Lemma gen_var_bound"
  grade: side result
  back_translation: |
    Under BRD, for disjoint sets of units S, S' and stages t, t' ≤ T:
    Cov(prod_S z^t, prod_S' z^{t'}) = 0.
- alias: bern_interp_lag
  label: "Lemma bern_interp_bound"
  grade: side result
  back_translation: |
    x_0..x_T in [0,1] with x_t + Delta ≤ x_{t+1} (t < T), 0 < Delta; any y in [0,1] and t ≤ T:
    |l_t(y)| ≤ 1/Delta^T. The bound holds at every y in [0,1], not only at the nodes.
    l_t(y) = prod_{s≤T, s!=t} (y - x_s)/(x_t - x_s) and w_t = l_t(1) - l_t(0).
- alias: bern_interp_wt
  label: "Lemma bern_interp_bound"
  grade: matched
  back_translation: |
    Same node hypotheses, t ≤ T: |w_t| = |l_t(1) - l_t(0)| ≤ 2/Delta^T.
- alias: bern_interp_sum
  label: "Lemma bern_interp_bound"
  grade: side result
  back_translation: |
    Same node hypotheses: sum_{t≤T} |w_t| ≤ 2(T+1)/Delta^T.
- alias: bern_interp_sq
  label: "Lemma bern_interp_bound"
  grade: side result
  back_translation: |
    Same node hypotheses: sum_{t≤T} w_t^2 ≤ 4(T+1)/Delta^{2T}.
- alias: crazy
  label: "Lemma crazy_bound"
  grade: regularity
  back_translation: |
    Naturals with a ≤ k, b ≤ k ≤ n, a + b ≤ n and k > 0: | q(k-a,n-a,b)/q(k,n,b) - 1 | ≤ a b / k,
    where q(k,n,b) = C(k,b)/C(n,b) is the paper's bracket [k/n]^b. The constant 1 does not depend on
    a, b, k or n. The conditions make the brackets probabilities with nonzero denominators.
- alias: crazy_bracket
  label: "Lemma crazy_bound"
  grade: regularity
  back_translation: |
    Under the same conditions, with desc(y,b) = prod_{i<b}(y - i):
    | [desc(k-a,b)/desc(n-a,b)] / [desc(k,b)/desc(n,b)] - 1 | ≤ a b / k.
- alias: crazy_scaled
  label: "Lemma crazy_bound"
  grade: side result
  back_translation: |
    a ≤ k ≤ n and a + b ≤ n:
    0 ≤ q(k,n,b) - q(k-a,n-a,b) ≤ a b / n.
- alias: extra_ge
  label: "Appendix extra points theorem"
  grade: side result
  back_translation: |
    BRD schedule with p_0 < p_T; weights alpha with sum_{t≤T} alpha_t = 0 and
    sum_{t≤T} alpha_t p_t = 1. Then V(alpha) ≥ 1/(p_T - p_0) - 1, where V(alpha) is the variance of
    sum_t alpha_t 1{v ≤ t} for one unit's entry stage v.
    BRD: p_t is nondecreasing in [0,1]; each unit independently draws an entry stage v with P(v ≤ t)
    = p_t, and z^t_i = 1{v_i ≤ t}.
    estW_alpha = sum_{t≤T} alpha_t (1/n) sum_i Y_i(z^t); V(alpha) is the variance of sum_t alpha_t
    1{v ≤ t} for one unit's entry stage v.
- alias: extra_endpoint
  label: "Appendix extra points theorem"
  grade: side result
  back_translation: |
    T ≥ 1 and p_0 < p_T: the endpoint weights (alpha_0 = -1/(p_T - p_0), alpha_T = 1/(p_T - p_0),
    others 0) have V = 1/(p_T - p_0) - 1.
- alias: extra_min_iff
  label: "Appendix extra points theorem"
  grade: side result
  back_translation: |
    T ≥ 1, p_t < p_{t+1} for all t < T, and alpha with sum alpha_t = 0, sum alpha_t p_t = 1:
    V(alpha) = 1/(p_T - p_0) - 1  iff  alpha_t equals the endpoint weight for every t ≤ T.
- alias: extra_dont_help
  label: "Appendix extra points theorem"
  grade: matched
  back_translation: |
    Model of degree ≤ 1, T ≥ 1, p_0 < p_T, fixed weights alpha with sum alpha_t = 0 and
    sum alpha_t p_t = 1. Under BRD, Var(estW_endpoint) ≤ Var(estW_alpha), where
    estW_alpha = sum_t alpha_t (1/n) sum_i Y_i(z^t).
    Here U is a finite set of n units, the model has a coefficient c_{i,S} for every unit i and set
    S of units, Y_i(z) = sum_S c_{i,S} prod_{j in S} z_j, TTE = (1/n) sum_i (Y_i(1) - Y_i(0)), and
    A_i = sum_S |c_{i,S}|.
    estW_alpha = sum_{t≤T} alpha_t (1/n) sum_i Y_i(z^t); V(alpha) is the variance of sum_t alpha_t
    1{v ≤ t} for one unit's entry stage v.
- alias: extra_unique
  label: "Appendix extra points theorem"
  grade: regularity
  back_translation: |
    Also with p strictly increasing, n ≥ 1 and sum_j (sum_i c_{i,{j}})^2 > 0:
    Var(estW_alpha) = Var(estW_endpoint)  iff  alpha_t = endpoint_t for all t ≤ T.
    The positive network constant is presupposed by "the unbiased estimator that minimizes
    variance": when it is 0 every unbiased weighting has variance 0.
- alias: extra_linear_iff
  label: "Appendix extra points theorem"
  grade: side result
  back_translation: |
    n ≥ 1, any schedule and weights alpha:
    (E_BRD[estW_alpha] = TTE for every model on U of degree ≤ 1)
    iff (sum_{t≤T} alpha_t = 0 and sum_{t≤T} alpha_t p_t = 1).
- alias: extra_var_linear
  label: "Appendix extra points theorem"
  grade: side result
  back_translation: |
    Model of degree ≤ 1, any weights alpha, any schedule:
    Var_BRD(estW_alpha) = (1/n)^2 * sum_j (sum_i c_{i,{j}})^2 * V(alpha).
- alias: remark_var_bern
  label: "Remark after Theorem 2"
  grade: matched
  back_translation: |
    Populations U_k of size n_k → infinity; models c_k supported on N_k with in/out-degrees ≤
    d_in(k), d_out(k); one Y with A_i ≤ Y; noise variables that are square integrable and pairwise
    independent over (unit, stage), with mean 0 and variance sigma^2, on any probability space,
    independent of the assignment (Gaussian noise included) with sigma_k^2 ≤ sigma^2 for all k. One
    fixed BRD schedule and T with gaps ≥ 0 < Delta. If d_in(k) d_out(k)/n_k → 0 then Var(estObs_p) →
    0 (no condition on the degree of the model).
    If d = o(log n) then d^2/n → 0, so this contains the paper's claim for a fixed schedule.
- alias: remark_var_crd
  label: "Remark after Theorem 2"
  grade: matched
  back_translation: |
    Populations U_k of size n_k → infinity; models c_k supported on N_k with in/out-degrees ≤
    d_in(k), d_out(k); one Y with A_i ≤ Y; noise variables that are square integrable and pairwise
    independent over (unit, stage), with mean 0 and variance sigma^2, on any probability space,
    independent of the assignment (Gaussian noise included) with sigma_k^2 ≤ sigma^2 for all k. n_k
    ≥ 1, fixed T, models of degree ≤ beta, counts with k_T ≤ n_k and gaps ≥ c n_k, c > 0. If d_in(k)
    d_out(k)/n_k → 0 then Var(estObs_{k/n}) → 0.
- alias: remark_var_bern_growing
  label: "Remark after Theorem 2"
  grade: extra hypothesis
  back_translation: |
    Populations U_k of size n_k → infinity; models c_k supported on N_k with in- and out-degrees ≤
    d(k); one Y with A_i ≤ Y; T_k ≤ d(k) stages; noise variables that are square integrable and
    pairwise independent over (unit, stage), with mean 0 and variance sigma^2, on any probability
    space, independent of the assignment (Gaussian noise included) with sigma_k^2 ≤ sigma^2 for all
    k. n_k ≥ 1, BRD with p_t = t delta_k for t ≤ T_k and p_{T_k} ≥ c > 0. If d(k)/log n_k → 0 then
    Var(estObs_p) → 0.
- alias: remark_var_crd_growing
  label: "Remark after Theorem 2"
  grade: extra hypothesis
  back_translation: |
    Populations U_k of size n_k → infinity; models c_k supported on N_k with in- and out-degrees ≤
    d(k); one Y with A_i ≤ Y; T_k ≤ d(k) stages; noise variables that are square integrable and
    pairwise independent over (unit, stage), with mean 0 and variance sigma^2, on any probability
    space, independent of the assignment (Gaussian noise included) with sigma_k^2 ≤ sigma^2 for all
    k. n_k ≥ 1, models of degree ≤ d(k), CRD counts k_t = t m_k for t ≤ T_k with c n_k ≤ k_{T_k} ≤
    n_k, c > 0. If d(k)/log n_k → 0 then Var(estObs_{k/n}) → 0.
- alias: remark_weights_even
  label: "Remark after Theorem 2"
  grade: side result
  back_translation: |
    Nodes x_t = t delta for t ≤ T with delta > 0 and 0 < c ≤ T delta ≤ 1:
    sum_{t≤T} |w_t| ≤ 2 (2e/c)^T.
- alias: remark_tail
  label: "Remark after Theorem 2"
  grade: side result
  back_translation: |
    BRD with p_0..p_T distinct and gaps ≥ 0 < Delta; model of degree ≤ beta ≤ T supported on N with
    in/out-degrees ≤ d_in, d_out and A_i ≤ Y; eps > 0. Then
    P(|est_p - TTE| ≥ eps) ≤ 4(T+1)^2 d_in d_out Y^2 / (n Delta^{2T}) / eps^2.
    Here U is a finite set of n units, the model has a coefficient c_{i,S} for every unit i and set
    S of units, Y_i(z) = sum_S c_{i,S} prod_{j in S} z_j, TTE = (1/n) sum_i (Y_i(1) - Y_i(0)), and
    A_i = sum_S |c_{i,S}|.
    BRD: p_t is nondecreasing in [0,1]; each unit independently draws an entry stage v with P(v ≤ t)
    = p_t, and z^t_i = 1{v_i ≤ t}.
    est_x = sum_{t≤T} w_t (1/n) sum_i Y_i(z^t), with w_t = l_t(1) - l_t(0) and l_t the Lagrange
    basis on the nodes x_0..x_T; estObs_x adds noise eps_{i,t} to each Y_i(z^t).
- alias: remark_tail_obs
  label: "Remark after Theorem 2"
  grade: side result
  back_translation: |
    The bound of remark_tail with noise variables that are square integrable and pairwise
    independent over (unit, stage), with mean 0 and variance sigma^2, on any probability space,
    independent of the assignment (Gaussian noise included):
    P(|estObs_p - TTE| ≥ eps) ≤ [4(T+1)^2 d_in d_out Y^2/(n Delta^{2T}) + 4(T+1) sigma^2/(n
    Delta^{2T})] / eps^2.
- alias: remark_tail_crd_obs
  label: "Remark after Theorem 2"
  grade: side result
  back_translation: |
    n ≥ 1; CRD(k) with gaps ≥ 0 < Delta, degree ≤ beta ≤ T, network and outcome bounds as in
    thm_2_var, with noise variables that are square integrable and pairwise independent over (unit,
    stage), with mean 0 and variance sigma^2, on any probability space, independent of the
    assignment (Gaussian noise included):
    P(|estObs_{k/n} - TTE| ≥ eps) ≤ [bound of thm_2_var_obs] / eps^2.
- alias: remark_consistent
  label: "Remark after Theorem 2"
  grade: side result
  back_translation: |
    A sequence of finite populations U_k (size n_k); one fixed schedule and T with distinct p_t and
    gaps ≥ 0 < Delta; models c_k of degree ≤ beta ≤ T supported on N_k with in/out-degrees
    ≤ d_in(k), d_out(k); one Y with A_i ≤ Y for all k, i. If d_in(k) d_out(k)/n_k → 0, then for
    every
    eps > 0, P_BRD(U_k)(|est_p - TTE(c_k)| ≥ eps) → 0.
    Consistency is a consequence of the paper's remark, which is about the variance.
- alias: remark_consistent_obs
  label: "Remark after Theorem 2"
  grade: side result
  back_translation: |
    Populations U_k of size n_k → infinity; models c_k supported on N_k with in/out-degrees ≤
    d_in(k), d_out(k); one Y with A_i ≤ Y; noise variables that are square integrable and pairwise
    independent over (unit, stage), with mean 0 and variance sigma^2, on any probability space,
    independent of the assignment (Gaussian noise included) with sigma_k^2 ≤ sigma^2 for all k. One
    fixed BRD schedule with distinct p_t and gaps ≥ 0 < Delta, degree ≤ beta ≤ T. If d_in(k)
    d_out(k)/n_k → 0 then for every eps > 0, P(|estObs_p - TTE_k| ≥ eps) → 0.
- alias: remark_consistent_crd
  label: "Remark after Theorem 2"
  grade: side result
  back_translation: |
    Populations U_k of size n_k → infinity; models c_k supported on N_k with in/out-degrees ≤
    d_in(k), d_out(k); one Y with A_i ≤ Y; noise variables that are square integrable and pairwise
    independent over (unit, stage), with mean 0 and variance sigma^2, on any probability space,
    independent of the assignment (Gaussian noise included) with sigma_k^2 ≤ sigma^2 for all k. n_k
    ≥ 1, fixed T, degree ≤ beta ≤ T, counts with gaps ≥ c n_k, c > 0. If d_in(k) d_out(k)/n_k → 0
    then for every eps > 0, P(|estObs_{k/n} - TTE_k| ≥ eps) → 0.
```

## Proof sketches

```yaml
- label: "Theorem 1"
  sketch: |
    Unbiasedness is `unbiased_of_marginals`: under `Schedule.E_mono` the stage-`t` monomial mean is
    `p_t^{|S|}`, a polynomial of degree at most `β ≤ T`, so Lagrange interpolation (`sum_wt_eval`)
    returns its value at 1 minus its value at 0. For the variance, the estimator is rewritten as one
    linear combination of monomials indexed by unit, stage, and set, so `var_est_eq` is a double sum
    of covariances. Monomials on disjoint sets are uncorrelated (`cov_mono_disjoint`), every
    covariance is at most 1 in absolute value, and at most `d_in d_out` neighbourhoods overlap a
    given one (`card_overlap_le`), which with `sum_abs_wt_le` gives `4(T+1)² d_in d_out Y²/(n
    Δ^{2T})`. Noise enters linearly and lives on its own factor of a product measure, so Mathlib's
    variance of a sum of independent variables adds exactly `(σ²/n) Σ_t w_t²` (`var_estObs`), for
    any mean-zero noise with variance `σ²`.
- label: "Theorem 2"
  sketch: |
    Exchangeability (`E_mono_inv`) gives the stage moment `[k_t/n]^{|S|}`, which `crdPoly` writes as
    a polynomial of degree at most `|S|` in `k_t/n`, so `unbiased_of_marginals` applies. For
    disjoint sets and `t ≤ t'`, nested two-set exchangeability (`E_mono_pair_nested`) gives the
    joint moment, and `scaled_crazy_bound`, a union bound over the `b`-subsets that meet an `a`-set,
    bounds the covariance by `ab/n ≤ β²/n`; the case `t > t'` follows from symmetry of the
    covariance. This keeps the factor `[k_{t'}/n]^b` that the paper drops, so the bound has `n`
    where the paper has `k_1`. The variance then follows from `var_est_le_cov_deg` with the Lagrange
    weights at nodes with gaps `Δ/n`, noise is added by `var_estObs`, and the paper's form with
    `β²/k_1` follows from `k_1 ≤ n`.
- label: "Corollary 1"
  sketch: |
    With a linear model the estimator is a constant plus a linear form in the stage-1 treatment
    indicators, with coefficients given by the total effects `Σ_i c_{ij}` and the two-node weights
    (`wt_two_nodes`). Under the Bernoulli design the units are independent, so `var_estW_linear`
    factors the variance into the sum of squared total effects times a one-unit stage variance.
    Under complete randomization, `var_sum_ind` uses the pair covariance `−k(n − k)/(n²(n − 1))`
    (`cov_ind`) to give the exact variance. Both bounds use `|Σ_i c_{ij}| ≤ L_j` (and, for complete
    randomization, drop a nonpositive square), and `var_estObs` adds the noise term.
- label: "Theorem 3 bias"
  sketch: |
    The estimator with realized counts is split over the possible count vectors. On each strictly
    increasing vector `c`, BRD is permutation invariant, so `E_mono_mul_inv` shows that the monomial
    means weighted by the event `k̂ = c` are the complete-randomization moments at `c`, and
    `E_est_mul_of_marginals` (interpolation under the reweighted design) gives `TTE · P(k̂ = c)`.
    Summing over `c` gives `E[TTÊ(k̂/n)] = TTE · P(k̂_0 < ⋯ < k̂_T)` exactly. A tie between stages
    `t` and `t + 1` means that no unit enters at `t + 1`, with probability `(1 − (p_{t+1} − p_t))^n`
    (`prob_tie`), and a union bound and `1 − Δ ≤ e^{−Δ}` give the decay, in place of the paper's
    Chernoff bound. With noise the weights depend on the assignment, but the noise has mean zero
    given the assignment, so the mean is unchanged (`E_estHatObs`).
- label: "Lemma gen_var_bound"
  sketch: |
    Expand the noiseless estimator over units, stages, and sets, with coefficients `α_{i,t}
    c_{i,S}/n`, so its variance is a double sum of covariances. Two sets that intersect force the
    two neighbourhoods to intersect, so each covariance is at most `[N_i ∩ N_{i'} ≠ ∅] max{B₁, B₂} +
    B₂`. The double sum factors through units (`sum_sum_factor`), each unit's coefficient mass is at
    most `a(T + 1)Y/n`, and at most `d_in d_out` neighbourhoods meet a given one
    (`card_overlap_le`). The noise is a separate independent linear combination (`variance_joint`),
    with variance `σ² Σ_{i,t} α_{i,t}²/n² ≤ (T + 1) σ² a²/n`.
- label: "Lemma bern_interp_bound"
  sketch: |
    With increasing nodes whose consecutive gaps are at least `Δ`, any two nodes are at least `Δ`
    apart (`abs_sub_ge`). Each of the `T` factors of a Lagrange basis value at a point of `[0, 1]`
    is then at most `1/Δ` in absolute value (`abs_lag_le`). The triangle inequality gives `|w_t| ≤
    2/Δ^T`, and summing over stages gives the bounds on `Σ_t |w_t|` and `Σ_t w_t²`.
- label: "Lemma crazy_bound"
  sketch: |
    Write `q(k, n, b) = C(k, b)/C(n, b)` for the paper's bracket. A union bound over the `b`-subsets
    of `k` points that meet a given `a`-set gives `C(k, b) ≤ C(k − a, b) + a C(k − 1, b − 1)`
    (`choose_le_choose_sub_add`, by induction on `a` with Pascal's rule), and `C(k − 1, b − 1) =
    (b/k) C(k, b)`. Since `C(n − a, b) ≤ C(n, b)`, the ratio is at least `C(k − a, b)/C(k, b) ≥ 1 −
    ab/k`; it is at most 1 by induction on `b` (`q_sub_le`). This replaces the paper's binomial
    expansion, whose sum stops one term early and which is not uniform in `a` and `b`. Dividing the
    same union bound by `C(n, b)` gives the difference form with `ab/n`.
- label: "Appendix extra points theorem"
  sketch: |
    For a linear model, `var_estW_linear` factors the variance into a network constant times the
    variance of the one-unit path value `X = Σ_t α_t [v ≤ t]`. With `J` the indicator of entering
    during the rollout, the unbiasedness constraints give `XJ = X` and `E X = 1`, so `E(X − cJ)² ≥
    0` with `c = 1/(p_T − p_0)` yields the lower bound `c − 1`, which the endpoint weights attain.
    Equality forces `X = cJ` at every entry stage of positive probability, and differencing `X`
    recovers the weights, so the minimizer is unique when the probabilities strictly increase and
    the network constant is positive. This completes the square where the paper sets a Lagrangian
    gradient to zero.
- label: "Remark after Theorem 2"
  sketch: |
    With a fixed number of stages, the explicit variance bounds are constants times `d_in d_out/n`,
    `β²/n`, and `σ²/n`, because the gaps of the fractions stay above a constant; each tends to 0,
    and Chebyshev's inequality turns this into consistency. When the number of stages grows, the
    bound `2/Δ^T` on each weight is too large. On evenly spaced nodes `∏_{s ≠ t} |t − s| = t!(T −
    t)!` (`prod_abs_sub`), so summing over `t` gives `Σ_t |w_t| ≤ 2(2/δ)^T/T! ≤ 2(2e/c)^T` by the
    binomial theorem and `T^T/T! ≤ e^T`. The variance is then at most a constant times `A^{2d}
    d²/n`, which tends to 0 when `d = o(log n)` (`growth_tendsto`).
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.CortezEichhornYu.Paper` succeeds.
- `scripts/axcheck.sh CortezEichhornYu`: 95 of 95 aliases use only `propext`, `Classical.choice`, and
  `Quot.sound`; none is flagged vacuous; no witness is missing.
  `scripts/check-witness-deps.py --only CortezEichhornYu`: 9 labels checked, none failed.
- `uv run -q --with pytest --with pytest-xdist --with scipy --with numpy --with mpmath pytest
  tests/test_exact_cortez_eichhorn_yu.py -q -n 2`: 36 passed. The checks are:
  - Lagrange identities;
  - BRD unbiasedness, including `p_0 > 0` and `T > β`, and bias when `T < β`;
  - the exact variance equals the flat covariance sum;
  - Theorem 1's bound;
  - the noise variance with Rademacher noise and with an asymmetric two-point law;
  - the β = 1 exact variance;
  - `var_estW_linear`;
  - the extra-points bound and its uniqueness over 200 random unbiased weightings;
  - CRD marginals and CRD unbiasedness;
  - Lemma `crazy_bound` with constant 1, its failure for `a > pn`, and the difference form with `ab/n`;
  - CRD cross-stage moments, covariances, and the bound `ab/n`, including the asymmetry for `t > t'`;
  - Theorem 2's bound, with noise and in the paper's form (a smoke test: the `(n/Δ)^{2T}` factor
    makes it loose), and the sharp steps of its proof;
  - Lemma `gen_var_bound` with random weights that vary across units and the realized `B₁` and `B₂`,
    under both designs;
  - the CRD pair covariance and Corollary 1 for CRD;
  - Theorem 3's bias identity, tie probabilities, and bias bound, the weight bound `n^T`, and the
    missing factor 2;
  - the weight sum on evenly spaced nodes, and the clique example of finding 8 for `d ≤ 12`;
  - the `DM(λ)` indicator of finding 13.
- Review of 2026-12-24: one agent re-derived the results from the LaTeX, and another back-translated
  the tagged statements from the Lean. Their findings were checked against the LaTeX and the Lean
  before they were applied. A separate reader then checked the statements added afterwards.
- Not checked: the authors' simulation code and figures, and the NeurIPS proceedings version.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index"). Assigned 2026-12-10 when the paper was tagged, and revised after the review of 2026-12-24.

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Theorem 2 | asStated | minor | The covariance display is valid only for `t ≤ t'` and the proof does not say so (finding 3); repaired by symmetry. |
| Lemma `crazy_bound` | asStated | minor | The expansion's sum stops one term early, and the uniform version that Theorem 2 needs is not argued (finding 2). Was moderate. |
| Appendix extra points theorem | asStated | minor | The proof finds a critical point without showing it is a minimum; uniqueness needs a positive network constant (finding 6). |
| Theorem 3 variance (not formalized) | notFormalized | nit | Proof slips; none changes the `O(·)` conclusion (finding 4). |
| Lemma `inv_bin_bound` (not formalized) | notFormalized | nit | A typo in the proof's last line, and a last step that needs `np ≳ log³ n`; the lemma is unused (finding 5). |
| Corollary 1 | asStated | remark | The CRD part needs `n ≥ 2`, a degenerate case (finding 10). Was minor. |
| Theorem 1, Theorem 3 bias | asStated | remark | Not errors: unbiasedness without `p_0 = 0` or `T = β`, the constant `(T+1)²` (finding 7), and the exact bias (finding 12). |
| Remark after Theorem 2 | conditional | remark | With a growing degree it is proved for evenly spaced stages, a schedule the paper does not fix (finding 8). With a fixed number of stages, `d_in d_out / n → 0` suffices. |
| Lemma `gen_var_bound`, Lemma `bern_interp_bound` | asStated | none | Hold as printed. |

Finding 13 (minor) and finding 14 (nits) concern text without a result label, so no tag carries them.
