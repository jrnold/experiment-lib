# Proof check: Lu, Shi, Fang, Zhang & Ding, "Design-based causal inference in bipartite experiments" (arXiv:2501.09844)

Lean: `ExperimentLib/Papers/LuShiFangZhangDing/` (namespace
`ExperimentLib.LuShiFangZhangDing`). Sorry-free; every alias uses only `propext`,
`Classical.choice` and `Quot.sound` (`scripts/axcheck.sh LuShiFangZhangDing`). Built by the
`ExperimentLib.Papers.LuShiFangZhangDing.+` glob in `lakefile.toml`; `ExperimentLib.lean`
does not import it. `Paper.lean` indexes the numbered results by the paper's numbering
(`Paper.thm_3_3_a`, `Paper.lemma_4_1`, `Paper.example_4_counterexample`, ...). Python mirror:
`tests/test_exact_lu.py` (exact `Fraction` enumeration of Bernoulli designs on random overlapping
graphs, and the exact and simulated checks of findings 5 and 8).

Source: arXiv v2 (the latest version on 2026-12-10), LaTeX source
(`~/data/experiment-lib/papers/2501.09844/tex/main_and_supp_no_format.tex`), licence
CC BY-NC-SA 4.0. Numbering was read from a compiled `.aux`
(`~/data/experiment-lib/lu-scratch/texbuild/`). Theorems, lemmas, propositions,
remarks and definitions are numbered within sections (A, B, C in the supplement). Assumptions,
examples and equations have global counters, so the unit and cluster examples are **Examples 4
and 5**, the `Λ` matrices are eq. (1), `v_n` is eq. (2), the equality condition of Theorem 3.3 is
eq. (4), and the positive-semidefiniteness result is **Proposition C.1**. Supplement equations
restart at A.1 and run on across sections (B.6, B.9, C.25, ...).

Read from: LaTeX source. This backfill read the LaTeX on 2026-12-21 (identical to the arXiv v2
e-print downloaded that day; v2 was still the latest). The original check also read the LaTeX
source, per the Source paragraph above.

## Summary

Two theorems are false as printed. **Theorem 4.1**, the asymptotic theory of the feasible
covariate-adjusted estimator, is false in all three parts (major, finding 8). **Theorem 3.3(b)**,
the ratio consistency of the variance estimator, is false without a non-degeneracy condition that
its proof uses and its statement omits (moderate, finding 5). The counterexamples to Theorem 3.3(b)
and to Theorem 4.1(a) and (c) are proved in Lean. The one to Theorem 4.1(b) rests on a hand
derivation, exact arithmetic for its algebra, and simulation.

The finite-population algebra behind the paper is correct: the variance `v_n` of eq. (2) is the
exact variance of the HT linearization, `v_{n,UB} ≥ v_n` with the stated equality condition
(Theorem 3.3(a)), `Λ₁`, `Λ₀` and the block matrix `Λ` are positive semidefinite (Proposition C.1),
Lemma 4.1 holds, Lemma B.1 holds, and Theorem 3.1 holds with an explicit Chebyshev bound.
Theorem 3.2, the central limit theorem, is not formalized; the re-derivation review found it true
by hand.

Findings, in the order of the Findings section:

1. **Examples 4 and 5 print the wrong sign (moderate).** Both reductions of `v_n` print
   `{Ỹᵢ(1)/p − Ỹᵢ(0)/(1 − p)}²`; the paper's own eq. (2) (with `+2Ỹ(1)ᵀΛ_τỸ(0)`, also used in the
   supplement proof) gives `+`.
2. **`v̂₁` can be negative (minor).** So `v̂_{n,UB} = (v̂₁^{1/2} + v̂₀^{1/2})²` is undefined on an
   event of positive probability in finite samples.
3. **Example 4 (continued) misses a degenerate case (minor).**
4. **Remark 4.2 needs every outcome unit to have an intervention unit (minor).**
5. **Theorem 3.3(b) is false as printed (moderate).** With unit randomization and two units that
   carry all the variation, `v̂_{n,UB}/v_{n,UB} = 1/2` with probability `1/2` for every `n`. Adding
   Theorem 3.2's non-degeneracy condition repairs it (hand derivation).
6. **"PSD ensures solutions exist" (§4.1) is imprecise, not wrong (remark).** Existence comes from
   `c ⊥ ker Ω_{n,xx}`, not from positive semidefiniteness. Lean proves existence, so the optimum
   claims hold with no condition on `Ω_{n,xx}`.
7. **Slips in the proofs (nits)** that change no true statement.
8. **Theorem 4.1(a), (b) and (c) are false as printed (major).** Parts (a) and (c) fail when a few
   clusters are heavy. All three parts fail, even under the rate condition of part (b), when
   `Ω_{n,xx}` is nonsingular but its limit is singular: `β̂` then diverges, and `τ̂(β̂₁, β̂₀)` need
   not be consistent. The theorem also needs a non-degenerate residual variance.

Confirmed as stated: `Λ_τ` is not positive semidefinite in general (`lamT_not_psd`).

## Paper outline

Backfilled on 2026-12-21, after the Lean was written; statements are extracted from the LaTeX by
line range, with comment lines removed.

```yaml
estimand: "tau = n^{-1} sum_i {Y_i(1_m) - Y_i(0_m)}, the total treatment effect over the n outcome units"
settings:
  finite-population:
    random: "the assignment vector Z of the m intervention units"
    fixed: "the bipartite graph, potential outcomes and covariates"
    law: "Z_k i.i.d. Bernoulli(p)"
    results: ["Section 3.1", "Equation (2)", "Example 4", "Example 5", "Theorem 3.3(a)", "Section 3.4, nonnegativity of v̂₁", "Section 3.4, Λ_τ not PSD", "Example 4 (continued)", "Example 5 (continued)", "Lemma 4.1", "Section 4.1, Ω PSD and optimum", "Section 4.1, existence of solutions", "Remark 4.2", "Lemma B.1", "Lemma B.2", "Equation (B.9)", "Proposition C.1"]
  asymptotic-sequence:
    random: "Z in each finite population"
    fixed: "the sequence of graphs, potential outcomes and covariates"
    law: "Z_k i.i.d. Bernoulli(p); m tends to infinity and n grows with m (line 399)"
    results: ["Theorem 3.1", "Theorem 3.2", "Theorem 3.3(b)", "Proposition 4.1", "Theorem 4.1"]
  super-population:
    random: "the potential outcomes, drawn independently from a bivariate normal with diagonal covariance"
    fixed: "the graph, with bounded maximum degrees"
    law: "i.i.d. N((0,0), diag(sigma_1^2, sigma_0^2))"
    results: ["Remark 3.1"]
  random-polynomial:
    random: "i.i.d. mean-zero variables Z-tilde_k"
    fixed: "the coefficient arrays"
    law: "i.i.d. with variance sigma^2; m tends to infinity"
    results: ["Lemma A.1", "Theorem A.1"]
  martingale-array:
    random: "a zero-mean square-integrable martingale array"
    fixed: "nothing"
    law: "as in Proposition A.1"
    results: ["Proposition A.1"]
results:
  - label: "Section 2, setup and estimand"
    kind: "definition"
    source: "own"
    statement: |2
      Consider a finite population with $m$ intervention units and $n$ outcome units. In bipartite experiments, the treatment is randomly assigned at the intervention unit level, while the outcomes of interest are measured at the outcome unit level. On the intervention unit side, the $m$ units are randomly assigned to treatment or control arms. Let $Z_k$ denote the binary treatment status of intervention unit $k$, where $Z_k$ equals $1$ if intervention unit $k$ is assigned to treatment and $0$ otherwise. Each outcome unit $i$ has $2^m$ potential outcomes $Y_i(\bz)$, where $\bz=(z_1,\ldots,z_m)\in\{0,1\}^{m}$ with $z_k=0,1$ for $k=1,\ldots,m$. The observed outcome is $Y=Y(\bZ)$, where $\bZ = (Z_1,\ldots,Z_m)\in\{0,1\}^{m}$ represents the assigned treatment vector.
      We focus on the total treatment effect
      \begin{equation*}
          \tau = n^{-1}\sumi \left\{ \Yt{i} - \Yc{i} \right\},
      \end{equation*}
      where $\bOne$ and $\bZero$ represent the all-treated and all-control treatment assignment vectors, respectively. The parameter $\tau$ captures the difference in the average potential outcomes when all intervention units are treated versus when none are treated. It is of policy interest because it quantifies the overall impact of an intervention when applied universally across all intervention units. In many real-world applications, policymakers are concerned with understanding the aggregate consequences of fully implementing a treatment. It is a widely studied estimand in settings with interference, such as spatial experiments \citep{yu2022estimating, harshaw2023design} and temporal experiments \citep{liang2025randomization}. Define $\mu_1=n^{-1}\sumi\Yt{i}$ and $\mu_0=n^{-1}\sumi\Yc{i}$, so that $\tau=\mu_1-\mu_0$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 2.3, bipartite graph"
    kind: "definition"
    source: "own"
    statement: |2
      In bipartite experiments, intervention units and outcome units are connected through a bipartite graph, represented by a known, fixed $m\times n$ adjacency matrix $\bG$. The $(k,i)$-th entry $\G_{ki}$ equals $1$ if outcome unit $i$ is connected to intervention unit $k$, and $0$ otherwise, for $k=1,\ldots,m$ and $i=1,\ldots,n$.
      Define $\cG_{+i} \subset \{1,\ldots,m\}$ as the subset of indices of intervention units connected to outcome unit $i$, i.e., $k\in \cG_{+i}$ if and only if $\G_{ki}=1$. Let $\G_{+i} = |\cG_{+i}| = \sumk \G_{ki}$ denote the number of intervention units connected to $i$, thus $\max_{1\leq i\leq n}\G_{+i}$ is the maximum number of connections any outcome unit has. Define $\cG_{k+} \subset \{1,\ldots,n\}$ as the subset of indices of outcome units connected to intervention unit $k$, i.e., $i\in\cG_{k+}$ if and only if $G_{ki}=1$. Let $\G_{k+} = |\cG_{k+}| = \sumi G_{ki}$ denote the number of outcome units connected to intervention unit $k$, thus $\max_{1\leq k\leq m}\G_{k+}$ is the maximum number of outcome units any intervention unit is connected to.
    inherits: []
    depends_on: []
    readings: []
  - label: "Example 1"
    kind: "definition"
    source: "own"
    statement: |2
      \begin{example}[Power plant]\label{eg::power-plant}
          \cite{zigler2021bipartite} studied the causal effect of installing selective noncatalytic reduction systems in upwind power plants on neighborhood hospitalization rates. The treatment is whether the installation is implemented and the intervention units are the upwind power plants. The outcome is the hospitalization rate, and the outcome units are the zip code-level areas. In their setting, a neighborhood may be affected by the treatment of multiple power plants, while a power plant may affect multiple neighborhoods. We will revisit this example in Section~\ref{sec::application}.
      \end{example}
    inherits: []
    depends_on: []
    readings: []
  - label: "Example 2"
    kind: "definition"
    source: "own"
    statement: |2
      \begin{example}[Facebook Group]
          \cite{shi2024scalable} considered a bipartite experiment in Meta for testing new features on Facebook Group. The new features are randomized over Facebook user groups and outcomes are measured by user-level engagement. The outcome of each user is affected by interventions on a set of groups they belong to, while the treatment in each group affects all users within that group.
      \end{example}
    inherits: []
    depends_on: []
    readings: []
  - label: "Example 3"
    kind: "definition"
    source: "own"
    statement: |2
      \begin{example}[Amazon market]\label{eg::amazon}
          \cite{harshaw2023design} studied a bipartite experiment on the Amazon marketplace to evaluate the impact of new pricing mechanisms randomized across items on the level of customer satisfaction. The treatment is the implementation of new pricing mechanisms and the intervention units are the items in the marketplace. The outcome is the satisfaction level and the outcome units are Amazon customers. In this setting, items with new pricing mechanisms may influence multiple customers who view them, while each customer may encounter multiple items subject to different pricing strategies.
      \end{example}
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |2
      \begin{assumption}
      \label{assump::exposure}
          $Y_i(\bz) = Y_i(\bz_{\cG_{+i}})$, where $\bz_{\cG_{+i}}$ denotes the subvector of $\bz$ corresponding to the intervention units in $\cG_{+i}$.
      \end{assumption}
    inherits: []
    depends_on: ["Section 2.3, bipartite graph"]
    readings: []
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |2
      \begin{assumption}\label{assump::BR}
          $Z_i$,\ldots,$Z_m$ are independently and identically distributed as $\textup{Bernoulli}(p)$.
      \end{assumption}
    inherits: []
    depends_on: []
    readings:
      - choice: "The display reads Z_i, ..., Z_m"
        reading: "Z_1, ..., Z_m are i.i.d. Bernoulli(p)"
        evidence: "line 387 lets Z_k be assigned at the intervention-unit level and section 2.2 indexes intervention units by k = 1..m"
  - label: "Assumption 3"
    kind: "assumption"
    source: "own"
    statement: |2
      \begin{assumption}
      \label{assump::Y-X-max}
      The potential outcomes and the covariates are bounded.
      \end{assumption}
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 4"
    kind: "assumption"
    source: "own"
    statement: |2
      \begin{assumption}
      \label{assump::Dmax}
      $\Smax = O(1)$ and $\Dmax = o(n)$.
      \end{assumption}
    inherits: []
    depends_on: ["Section 2.3, bipartite graph"]
    readings: []
  - label: "Assumption 5"
    kind: "assumption"
    source: "own"
    statement: |2
      \begin{assumption}
      \label{assump::sparse}
      Define two intervention units, $k_1$ and $k_2$, as connected if there exists at least one outcome unit linked to both. We assume that for any intervention unit $k$, the total number of intervention units connected to $k$ is bounded by an absolute constant $\B$:
      $$\sum_{\ell\in[m] \backslash \{k\}}\indicator\{k,\ell\textup{ are connected} \} \leq \B, \quad (k = 1,\dots, m).$$
      \end{assumption}
    inherits: []
    depends_on: ["Section 2.3, bipartite graph"]
    readings: []
  - label: "Section 3.1, Hajek estimator"
    kind: "definition"
    source: "own"
    statement: |2
      We first propose the H\'{a}jek estimator for $\tau$ in bipartite experiments. Let $T_i=  \prod_{k\in \mathcal{G}_{+i}} Z_k$ and $C_i= \prod_{k\in \mathcal{G}_{+i}} (1-Z_k)$
      denote the indicators that all intervention units connected to outcome unit $i$ were assigned to the treatment and control arms, respectively. Under Assumption \ref{assump::BR}, we have $E(T_i) = p^{\G_{+i}}$ and $E(C_i) = (1-p)^{\G_{+i}}$. A natural Horvitz--Thompson-type estimator $n^{-1} \sumi T_i Y_i / p^{\G_{+i}} - n^{-1}\sumi C_i Y_i / (1-p)^{\G_{+i}}$ is unbiased for $\tau$. However, it is often unstable in finite samples. So we focus on the following H\'{a}jek-type weighting estimator $\hat\tau = \hat\mu_1 - \hat\mu_0$, where
      \begin{eqnarray*}
          \hat\mu_1 &=& n^{-1} \sumi \frac{T_i Y_i}{p^{\G_{+i}}} \Big/ n^{-1}\sumi
          \frac{T_i}{p^{\G_{+i}}}, \\
          \hat\mu_0 &=& n^{-1}\sumi \frac{C_i Y_i}{(1-p)^{\G_{+i}}} \Big/ n^{-1}\sumi \frac{C_i}{(1-p)^{\G_{+i}}}.
      \end{eqnarray*}
    inherits: ["Assumption 2"]
    depends_on: ["Section 2, setup and estimand", "Section 2.3, bipartite graph"]
    readings:
      - choice: "T_i and C_i when G_{+i} is empty"
        reading: "the empty product, so T_i = C_i = 1"
        evidence: "the display defines them as products; the paper does not treat the case"
  - label: "Section 3.1"
    kind: "result"
    source: "own"
    statement: |2
      Under Assumption \ref{assump::BR}, we have $E(T_i) = p^{\G_{+i}}$ and $E(C_i) = (1-p)^{\G_{+i}}$. A natural Horvitz--Thompson-type estimator $n^{-1} \sumi T_i Y_i / p^{\G_{+i}} - n^{-1}\sumi C_i Y_i / (1-p)^{\G_{+i}}$ is unbiased for $\tau$.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Section 3.1, Hajek estimator"]
    readings: []
  - label: "Theorem 3.1"
    kind: "result"
    source: "own"
    statement: |2
      \begin{theorem}[Consistency of $\hat\tau$]
      \label{thm::consistency}
          Under Assumptions~\ref{assump::exposure}--\ref{assump::Dmax}, $\hat\tau$ converges in probability to $\tau$.
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: ["Section 3.1, Hajek estimator"]
    readings: []
  - label: "Equation (1)"
    kind: "definition"
    source: "own"
    statement: |2
      We introduce additional notation for the potential outcomes. Let $\tilde{Y}_i(\bz)=Y_i(\bz)-n^{-1}\sumi Y_i(\bz)$ denote the centered potential outcomes for outcome unit $i$, and let $\tilde{\bY}(\bz)=(\tilde{Y}_1(\bz), \ldots, \tilde{Y}_n(\bz))^{\T}$ denote the vector of all centered potential outcomes under treatment assignment $\bz$. Define the following matrices for $i,j=1,\ldots,n$:
      \begin{eqnarray}
          (\Lambda_1)_{i,j} = p^{-|\cG_{+i} \cap \cG_{+j}|} - 1, \
          (\Lambda_0)_{i,j} = (1-p)^{-|\cG_{+i} \cap \cG_{+j}|} - 1, \
          (\Lambda_{\tau})_{i,j} = \indicator\{\cG_{+i} \cap \cG_{+j} \neq \varnothing\}. \label{eqn::lambda_matrics}
      \end{eqnarray}
    inherits: []
    depends_on: ["Section 2.3, bipartite graph", "Section 2, setup and estimand"]
    readings: []
  - label: "Equation (2)"
    kind: "definition"
    source: "own"
    statement: |2
      Define
      \begin{eqnarray}
          v_n &=& n^{-2}\left\{ \tilde\bY(\bOne)^{\T} \Lambda_1\tilde\bY(\bOne) + \tilde\bY(\bZero)^{\T} \Lambda_0
      \tilde\bY(\bZero) +
      2 \tilde\bY(\bOne)^{\T} \Lambda_{\tau} \tilde\bY(\bZero) \right\}. \label{eqn::asym_var}
      \end{eqnarray}
    inherits: []
    depends_on: ["Equation (1)"]
    readings:
      - choice: "What v_n is the variance of"
        reading: "the exact variance of the linearization n^{-1} sum_i T_i Ytilde_i(1)/p^{G_{+i}} - n^{-1} sum_i C_i Ytilde_i(0)/(1-p)^{G_{+i}}, called the asymptotic variance of tau-hat"
        evidence: "Step I of the proof of Theorem 3.2 derives it this way (lines 1369 to 1401)"
  - label: "Theorem 3.2"
    kind: "result"
    source: "own"
    statement: |2
      \begin{theorem}[Asymptotic normality of $\hat\tau$]
      \label{thm::asym_dist}
      Under Assumptions~\ref{assump::exposure}--\ref{assump::sparse}, if $v_n$ is non-degenerate in the sense that $m^{-1/2}(\Dmax/n)^{-2}v_n\rightarrow \infty$, we have
      \begin{eqnarray*}
      v_n^{-1/2}(\hat\tau - \tau) & \rightarrow & \cN(0, 1)
      \end{eqnarray*}
      in distribution.
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5"]
    depends_on: ["Section 3.1, Hajek estimator", "Equation (2)"]
    readings: []
  - label: "Example 4"
    kind: "result"
    source: "own"
    statement: |2
      \begin{example}[Bernoulli randomization over units]
      \label{exmp::cre}
      In classic Bernoulli randomization where the randomization units are identical to the outcome units,
      $$
      \cG_{+i} \cap \cG_{+j}=
      \begin{cases}
      1, & \text { if } i=j, \\
      0, & \text { if } i\neq j.
      \end{cases}
      $$
      Thus $\Lambda_1, \Lambda_0, \Lambda_{\tau}$ are all diagonal matrices and the asymptotic variance in~\eqref{eqn::asym_var} reduces to
      \begin{eqnarray*}
          v_n &=& n^{-2}p(1-p) \sumi \left\{ \frac{\tilde Y_i(1)}{p} - \frac{\tilde Y_i(0)}{1-p}\right\}^2,
      \end{eqnarray*}
      which recovers the classic results in \citet[][Theorem 1]{miratrix2013adjusting}. Moreover, the formula of $v_n$ is also identical to the classic results by \cite{neyman1923application} under complete randomization, which is a slightly different treatment regime from Bernoulli randomization but has equivalent asymptotic variance \citep{hajek1960limiting}.

      In this setting, $\Dmax = 1$ and $n = m$, the regularity condition requires $v_n$ to have a larger order than $n^{-3/2}$. This is automatically satisfied according to the standard results in the literature \citep[e.g.,][]{li2017general}, which typically gives the rate of $v_n = O(n^{-1})$ under mild assumptions on the potential outcomes.
      \end{example}
    inherits: ["Assumption 2"]
    depends_on: ["Equation (1)", "Equation (2)"]
    readings:
      - choice: "Sign between the two terms in the reduced v_n"
        reading: "the paper prints a minus; Equation (2) gives a plus"
        evidence: "Lambda_tau is the identity here and Equation (2) has +2 (finding 1)"
  - label: "Example 5"
    kind: "result"
    source: "own"
    statement: |2
      \begin{example}[Bernoulli randomization over clusters]
      \label{exmp::cluster}
      In a cluster randomization setting with $m$ clusters and the treatment assignment indicators $Z_k$'s are independent and identically distributed as $\textup{Bern}(p)$, we have
      $$
      \cG_{+i} \cap \cG_{+j}= \begin{cases}1, & \text { if } i,j \text{ belong to the same intervention unit}, \\ 0, & \text { otherwise}.\end{cases}
      $$
      If we order the outcome units according to the clusters they belong to, the matrices in~\eqref{eqn::lambda_matrics} take the following block-diagonal forms:
      \begin{equation}
          \Lambda_{\tau} \ =\
          \begin{pmatrix}
          1_{n_1\times n_1} & 0 & \cdots & 0 \\
          0 & 1_{n_2\times n_2} & \cdots & 0 \\
          \vdots & \vdots & & \vdots \\
          0 & 0 & \cdots & 1_{n_m\times n_m}
          \end{pmatrix}, \quad
          \Lambda_1 \ =\ \frac{1-p}{p}\Lambda_{\tau}, \quad
          \Lambda_0 \ =\ \frac{p}{1-p}\Lambda_{\tau},
          \label{eqn::lambdas_cluster}
      \end{equation}
      where $n_k$ is the total number of outcome units in cluster $k$ for $k=1,\ldots, m$. Therefore, the asymptotic variance in~\eqref{eqn::asym_var} simplifies to
      \begin{eqnarray*}
          v_n &=& n^{-2}p(1-p)\sumk \left[  \sum_{i\in\cG_{k+}} \left\{\frac{\tilde Y_i(1)}{p} - \frac{\tilde Y_i(0)}{1-p}\right\} \right]^{2},
      \end{eqnarray*}
      which aligns with the result in Theorem 1 of \cite{su2021model}. While \cite{su2021model} considered complete randomization at the cluster level, these two assignment regimes result in asymptotically equivalent variances, similar to the reasons discussed in Example~\ref{exmp::cre}.

      In this setting, the regularity condition requires $m^{3/2}(\max_{1\leq k\leq m}\G_{k+}/\bar{\G}_{\cdot +})^{-2} v_n \rightarrow \infty$, where $\bar{\G}_{\cdot +}=m^{-1}\sumk \G_{k+}$ is the average cluster size. If the clusters are balanced in size, it reduces to $m^{3/2}v_n\rightarrow\infty$.
      \end{example}
    inherits: ["Assumption 2"]
    depends_on: ["Equation (1)", "Equation (2)"]
    readings:
      - choice: "Sign between the two terms in the reduced v_n"
        reading: "the paper prints a minus; Equation (2) gives a plus"
        evidence: "Lambda_tau is the block matrix of ones and Equation (2) has +2 (finding 1)"
  - label: "Remark 3.1"
    kind: "result"
    source: "own"
    statement: |2
      \begin{remark}
      \label{rmk::regularity_condition_super_population}
          We use a super population model to aid the interpretation of the regularity condition $m^{-1/2}(\Dmax/n)^{-2}v_n\rightarrow \infty$. Consider a special case where $\Dmax$ and $\Smax$ are both finite, and thus $m$ and $n$ are of the same order. The potential outcomes $(Y_i(\bOne), Y_i(\bZero))$ are generated independently from a bivariate normal distribution $\cN((0,0)^\T, \textup{diag}\{\sigma_1^2, \sigma_0^2\})$. We show in the supplementary material that
          \begin{eqnarray*}
              n v_n - \left[n^{-1}\sigma_1^2\sum_{i=1}^n (p^{-\G_{+i}} - 1) + n^{-1}\sigma_0^2\sum_{i=1}^n \{(1-p)^{-\G_{+i}} - 1\}\right] \rightarrow 0
          \end{eqnarray*}
          almost surely.
          This suggests that $v_n \asymp n^{-1}$. Thus, the regularity condition is satisfied because with a bounded $\Dmax$, we have
          \begin{eqnarray*}
              m^{-1/2}\left(\Dmax/n\right)^{-2}v_n
              \asymp m^{1/2}
              \rightarrow \infty.
          \end{eqnarray*}
      \end{remark}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Theorem 3.2", "Equation (2)"]
    readings: []
  - label: "Section 3.4, variance bound and estimator"
    kind: "definition"
    source: "own"
    statement: |2
      we construct an upper bound, $v_{n,\textup{UB}}$, on $v_n$, which is estimable.
      we derive an upper bound for $v_n$, given by $v_{n,\textup{UB}}=(v_1^{1/2}+v_0^{1/2})^2$, where
      \begin{eqnarray*}
          v_1 = n^{-2}\tilde\bY(\bOne)^{\T} \Lambda_1 \tilde\bY(\bOne), \quad v_0 = n^{-2}\tilde\bY(\bZero)^{\T} \Lambda_0 \tilde\bY(\bZero).
      \end{eqnarray*}
      Our proposed variance estimator is $\hat v_{n,\textup{UB}} = (\hat v_1^{1/2} + \hat v_0^{1/2})^2$,
      where
      \begin{equation*}
          \hat v_1 = n^{-2}\sum_{i,j} \frac{T_iT_j(Y_i - \hat\mu_1)(Y_j - \hat\mu_1)(\Lambda_1)_{i,j}}{p^{|\cG_{+i} \cup \cG_{+j}|}}, \quad \hat v_0 = n^{-2}\sum_{i,j} \frac{C_iC_j(Y_i - \hat\mu_0)(Y_j - \hat\mu_0)(\Lambda_0)_{i,j}}{(1-p)^{|\cG_{+i} \cup \cG_{+j}|}}.
      \end{equation*}
    inherits: []
    depends_on: ["Equation (1)", "Section 3.1, Hajek estimator"]
    readings:
      - choice: "v-hat_1 or v-hat_0 negative, where the square root is undefined"
        reading: "the paper does not treat it"
        evidence: "no truncation is defined anywhere (finding 2)"
  - label: "Theorem 3.3(a)"
    kind: "result"
    source: "own"
    statement: |2
      (a) The proposed upper bound satisfies $v_{n,\textup{UB}}\geq v_n$, with equality if and only if
          \begin{eqnarray}\label{eqn::consistent_var_est}
              \tilde\bY(\bOne)^{\T}\Lambda_{\tau}\tilde\bY(\bZero) &=& \{\tilde\bY(\bOne)^{\T}\Lambda_{1}\tilde\bY(\bOne)\}^{1/2} \{\tilde\bY(\bZero)^{\T}\Lambda_{0}\tilde\bY(\bZero)\}^{1/2}.
          \end{eqnarray}
    inherits: []
    depends_on: ["Equation (2)", "Equation (1)", "Section 3.4, variance bound and estimator"]
    readings: []
  - label: "Theorem 3.3(b)"
    kind: "result"
    source: "own"
    statement: |2
      (b) Assume Assumptions~\ref{assump::exposure}--\ref{assump::sparse}. The ratio $\hat v_{n,\textup{UB}}/v_{n,\textup{UB}}$ converges in probability to 1.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5"]
    depends_on: ["Section 3.4, variance bound and estimator", "Theorem 3.3(a)"]
    readings:
      - choice: "Non-degeneracy of plim v-hat_1 and plim v-hat_0"
        reading: "the statement lists none; the proof adds one (line 1635)"
        evidence: "the statement is false without one (finding 5)"
  - label: "Section 3.4, nonnegativity of v̂₁"
    kind: "definition"
    source: "own"
    statement: |2
      Our proposed variance estimator is $\hat v_{n,\textup{UB}} = (\hat v_1^{1/2} + \hat v_0^{1/2})^2$,
      where
      \begin{equation*}
          \hat v_1 = n^{-2}\sum_{i,j} \frac{T_iT_j(Y_i - \hat\mu_1)(Y_j - \hat\mu_1)(\Lambda_1)_{i,j}}{p^{|\cG_{+i} \cup \cG_{+j}|}}, \quad \hat v_0 = n^{-2}\sum_{i,j} \frac{C_iC_j(Y_i - \hat\mu_0)(Y_j - \hat\mu_0)(\Lambda_0)_{i,j}}{(1-p)^{|\cG_{+i} \cup \cG_{+j}|}}.
      \end{equation*}
    inherits: []
    depends_on: ["Section 3.4, variance bound and estimator"]
    readings:
      - choice: "The label covers a passage longer than a statement"
        reading: "the paper makes no nonnegativity claim; the block quotes the definition whose square root presupposes it"
        evidence: "the passage is prose with no single displayed claim"
  - label: "Section 3.4, Λ_τ not PSD"
    kind: "result"
    source: "own"
    statement: |2
      However, in bipartite experiments with a general bipartite graph, $\Lambda_\tau$ is not guaranteed to be positive semi-definite, making the previous inequality invalid.
    inherits: []
    depends_on: ["Equation (1)"]
    readings:
      - choice: "Meaning of not guaranteed"
        reading: "there is a graph for which Lambda_tau is not positive semidefinite"
        evidence: "the sentence contrasts with the two special cases where it always is"
  - label: "Example 4 (continued)"
    kind: "result"
    source: "own"
    statement: |2
      \begin{continuance}{exmp::cre}
      In the classic Bernoulli randomized experiment setting, condition~\eqref{eqn::consistent_var_est} reduces to
      \begin{equation*}
          \sumi \tilde Y_i(1) \tilde Y_i(0) = \left\{\sumi \tilde Y_i(1)^2 \sumi \tilde Y_i(0)^2\right\}^{1/2}, \label{eqn::consistent_var_est_cre}
      \end{equation*}
      which is equivalent to $\tilde Y_i(1) = \zeta_1 \tilde Y_i(0)$ for all $i=1,\ldots, n$ for some positive constant $\zeta_1>0$. Such type of condition from the Cauchy--Schwarz inequality also appeared in~\cite{imai2008variance} and Problem 4.5 of~\cite{ding2024first}. A special case satisfying $\tilde Y_i(1) = \zeta_1 \tilde Y_i(0)$ with $\zeta_1=1$ corresponds to the constant treatment effect scenario \citep{neyman1923application}, where $Y_i(1) - Y_i(0) = \tau$ for all outcome units $i=1,\ldots, n$.
      \end{continuance}
    inherits: ["Assumption 2"]
    depends_on: ["Example 4", "Theorem 3.3(a)"]
    readings:
      - choice: "The degenerate case Ytilde(0) = 0 with Ytilde(1) not 0, or the reverse"
        reading: "the statement as printed, with no exclusion"
        evidence: "the text states an equivalence with zeta_1 > 0 and names no non-degeneracy condition (finding 3)"
  - label: "Example 5 (continued)"
    kind: "result"
    source: "own"
    statement: |2
      \begin{continuance}{exmp::cluster}
      In the cluster experiment setting, condition~\eqref{eqn::consistent_var_est} reduces to
      $$\sumk \left\{\sum_{i\in \cG_{k+}} \tilde Y_i(1)\right\}\left\{\sum_{i\in\cG_{k+}}\tilde Y_i(0)\right\} = \left[\sumk \left\{\sum_{i\in\cG_{k+}}\tilde Y_i(1)\right\}^2 \sumk\left\{\sum_{i\in\cG_{k+}}\tilde Y_i(0)\right\}^2\right]^{1/2},$$
      which is equivalent to $\sum_{i\in\cG_{k+}}\tilde Y_i(1) = \zeta_2 \sum_{i\in\cG_{k+}}\tilde Y_i(0)$ for all $k = 1,\ldots,m$ for some positive constant $\zeta_2>0$. \cite{aronow2017estimating} discussed a similar condition. A special case that satisfies this condition is when the cluster-specific average treatment effect on each cluster is a constant, i.e., $\G_{k+}^{-1}\{\sum_{i\in\cG_{k+}}Y_i(1) - \sum_{i\in\cG_{k+}}Y_i(0)\} = \tau$ for all $k=1,\ldots, m$.
      \end{continuance}
    inherits: ["Assumption 2"]
    depends_on: ["Example 5", "Theorem 3.3(a)"]
    readings: []
  - label: "Equation (5)"
    kind: "definition"
    source: "own"
    statement: |2
      Define the asymptotic variance function
      \begin{eqnarray}
          v_n(\beta_1,\beta_0) &=& n^{-2}\left[
          \{\tilde\bY(\bOne) - \bX \beta_1\}^{\T} \Lambda_1\{\tilde\bY(\bOne) - \bX \beta_1 \} + \{\tilde\bY(\bZero) - \bX \beta_0\}^{\T} \Lambda_0\{\tilde\bY(\bZero) - \bX \beta_0 \}\right. \notag\\
          && \quad\ + \left.
          2 \{\tilde\bY(\bOne) - \bX \beta_1\}^{\T} \Lambda_{\tau}
          \{\tilde\bY(\bZero) - \bX \beta_0\} \right]. \label{eqn::asym_var_X}
      \end{eqnarray}
    inherits: []
    depends_on: ["Equation (1)", "Section 3.1, Hajek estimator"]
    readings: []
  - label: "Proposition 4.1"
    kind: "result"
    source: "own"
    statement: |2
      \begin{proposition}[Consistency and asymptotic distribution of $\hat\tau(\beta_1,\beta_0)$]
      \label{prop::asym_dist_cov_adj}
          Under Assumptions~\ref{assump::exposure}--\ref{assump::Dmax}, for any fixed $(\beta_1,\beta_0)$, $\hat\tau(\beta_1,\beta_0)$ converges in probability to $\tau$. Further, if Assumption~\ref{assump::sparse} holds and $v_n(\beta_1,\beta_0)$ is non-degenerate in the sense that $m^{-1/2}(\Dmax/n)^{-2}v_n(\beta_1,\beta_0)\rightarrow \infty$, we have
      \begin{eqnarray*}
          v_n(\beta_1,\beta_0)^{-1/2}\left\{\hat\tau(\beta_1,\beta_0) - \tau\right\} \rightarrow \cN(0,1)
      \end{eqnarray*}
      in distribution.
      \end{proposition}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: ["Equation (5)", "Section 3.1, Hajek estimator"]
    readings: []
  - label: "Lemma 4.1"
    kind: "result"
    source: "own"
    statement: |2
      Define the efficiency gain function as $L(\beta_1, \beta_0) = v_{n}-v_{n}(\beta_1,\beta_0)$, which represents the difference in asymptotic variance between $\hat\tau$ and $\hat\tau(\beta_1,\beta_0)$.
      \begin{lemma}
      \label{lemma::L_beta1_beta0}
      We can write the efficiency gain function as
      \begin{eqnarray*}
          L(\beta_1, \beta_0) &=&
          -n^{-2}
          \begin{pmatrix}
          \beta_1 \\
          \beta_0
          \end{pmatrix}^{\T}
          \begin{pmatrix}
          \bX^{\T} \Lambda_1 \bX & \bX^{\T} \Lambda_\tau \bX \\
          \bX^{\T} \Lambda_\tau \bX & \bX^{\T} \Lambda_0 \bX
          \end{pmatrix}
          \begin{pmatrix}
          \beta_1 \\
          \beta_0
          \end{pmatrix} +
          2n^{-2}
          \begin{pmatrix}
          \bX^{\T}\Lambda_1 \tilde \bY(\bOne) + \bX^{\T}\Lambda_\tau \tilde \bY(\bZero) \\
          \bX^{\T}\Lambda_0 \tilde \bY(\bZero) + \bX^{\T}\Lambda_\tau \tilde \bY(\bOne)
          \end{pmatrix}^{\T}
          \begin{pmatrix}
          \beta_1 \\
          \beta_0
          \end{pmatrix}.
      \end{eqnarray*}
      \end{lemma}
    inherits: []
    depends_on: ["Equation (2)", "Equation (5)"]
    readings: []
  - label: "Equation (6)"
    kind: "definition"
    source: "own"
    statement: |2
      Thus, we maximize $L(\beta_1,\beta_0)$ to obtain the optimal covariate-adjusted estimator:
      \begin{eqnarray}
          \max_{\beta_1,\beta_0}  L(\beta_1, \beta_0). \label{eqn::oracle-opt}
      \end{eqnarray}
    inherits: []
    depends_on: ["Lemma 4.1"]
    readings: []
  - label: "Equation (7)"
    kind: "definition"
    source: "own"
    statement: |2
      To handle cases where $\Omega_{n,xx}$ is not full-rank, we use the Moore--Penrose pseudoinverse of $\Omega_{n,xx}$ to obtain a particular solution, denoted as $(\tilde\beta_1,\tilde\beta_0)$:
      \begin{eqnarray}
          \begin{pmatrix}
          \tilde\beta_1 \\
          \tilde\beta_0
          \end{pmatrix} &=&
          \begin{pmatrix}
          \bX^{\T} \Lambda_1 \bX & \bX^{\T} \Lambda_\tau \bX \\
          \bX^{\T} \Lambda_\tau \bX & \bX^{\T} \Lambda_0 \bX
          \end{pmatrix}^{\dagger}
          \begin{pmatrix}
          \bX^{\T}\Lambda_1 \tilde \bY(\bOne) + \bX^{\T}\Lambda_\tau \tilde \bY(\bZero) \\
          \bX^{\T}\Lambda_0 \tilde \bY(\bZero) + \bX^{\T}\Lambda_\tau \tilde \bY(\bOne)
          \end{pmatrix}, \label{eqn::oracle_solution}
      \end{eqnarray}
      where $M^{\dagger}$ denotes the Moore--Penrose pseudoinverse of a matrix $M$.
    inherits: []
    depends_on: ["Equation (6)", "Equation (1)"]
    readings:
      - choice: "Choice among maximizers"
        reading: "the Moore-Penrose solution"
        evidence: "the display defines it"
  - label: "Section 4.1, Ω PSD and optimum"
    kind: "result"
    source: "own"
    statement: |2
      Define the matrix
      \begin{eqnarray*}
          \Omega_{n,xx} &=&
          \begin{pmatrix}
          \bX^{\T} \Lambda_1 \bX & \bX^{\T} \Lambda_\tau \bX \\
          \bX^{\T} \Lambda_\tau \bX & \bX^{\T} \Lambda_0 \bX
          \end{pmatrix}.
      \end{eqnarray*}
      In Proposition~\ref{prop::psd} in the Supplementary Material, we show that $\Omega_{n,xx}$ is positive semi-definite, ensuring that solutions to the optimization problem~\eqref{eqn::oracle-opt} exist. When $\Omega_{n,xx}$ is full-rank, the solution to~\eqref{eqn::oracle-opt} is unique and has a closed-form expression. When $\Omega_{n,xx}$ is not full-rank, there could exist multiple solutions. The non-uniqueness of the optimal covariate-adjusted estimators has been previously documented by \cite{li2020rerandomization} in the complete randomization setting. The proposed Lin's estimator \citep{lin2013agnostic} is one of the multiple optimal solutions.
      The formulation of~\eqref{eqn::oracle-opt} ensures an improvement in asymptotic variance because by definition of $(\tilde\beta_1,\tilde\beta_0)$, $L(\tilde\beta_1,\tilde\beta_0) \geq L(0,0) \geq 0$. Therefore, the covariate adjustment estimator $\hat\tau(\tilde\beta_1,\tilde\beta_0)$ has an asymptotic variance no larger that of $\hat\tau$, i.e., $v_n(\tilde\beta_1,\tilde\beta_0)\leq v_n$.
    inherits: []
    depends_on: ["Equation (5)", "Equation (6)", "Equation (7)", "Proposition C.1"]
    readings: []
  - label: "Section 4.1, existence of solutions"
    kind: "result"
    source: "own"
    statement: |2
      In Proposition~\ref{prop::psd} in the Supplementary Material, we show that $\Omega_{n,xx}$ is positive semi-definite, ensuring that solutions to the optimization problem~\eqref{eqn::oracle-opt} exist.
    inherits: []
    depends_on: ["Proposition C.1", "Equation (6)"]
    readings:
      - choice: "Why positive semidefiniteness gives existence"
        reading: "existence also needs the linear term to be orthogonal to the kernel of Omega_{n,xx}"
        evidence: "a concave quadratic need not attain a maximum (finding 6)"
  - label: "Section 4.2, feasible coefficients"
    kind: "definition"
    source: "own"
    statement: |2
      In this subsection, we construct an estimator for the population-level solution in~\eqref{eqn::oracle_solution}. Since $(\tilde\beta_1,\tilde\beta_0)$ depends on unobserved potential outcomes, we estimate it using a sample analogue based on inverse probability weighting, similar to the variance estimation in Section~\ref{sec::variance-estimation}. Specifically, we define the estimator
      \begin{eqnarray*}
          \begin{pmatrix}
          \hat\beta_1 \\
          \hat\beta_0
          \end{pmatrix} &=&
          \begin{pmatrix}
          \bX^{\T} \Lambda_1 \bX & \bX^{\T} \Lambda_\tau \bX \\
          \bX^{\T} \Lambda_\tau \bX & \bX^{\T} \Lambda_0 \bX
          \end{pmatrix}^{\dagger}
          \begin{pmatrix}
          \sum_{i,j} \frac{T_iT_j X_i (Y_j - \hat\mu_1) (\Lambda_1)_{i,j}}{p^{|\cG_{+i} \cup \cG_{+j}|}} + \sum_{i,j} \frac{C_iC_j X_i (Y_j - \hat\mu_0) (\Lambda_\tau)_{i,j}}{(1-p)^{|\cG_{+i} \cup \cG_{+j}|}} \\
          \sum_{i,j} \frac{T_iT_j X_i (Y_j - \hat\mu_1) (\Lambda_\tau)_{i,j}}{p^{|\cG_{+i} \cup \cG_{+j}|}} + \sum_{i,j} \frac{C_iC_j X_i (Y_j - \hat\mu_0) (\Lambda_0)_{i,j}}{(1-p)^{|\cG_{+i} \cup \cG_{+j}|}}
          \end{pmatrix}.
      \end{eqnarray*}
    inherits: []
    depends_on: ["Equation (7)", "Section 3.1, Hajek estimator", "Equation (1)"]
    readings: []
  - label: "Assumption 6"
    kind: "assumption"
    source: "own"
    statement: |2
      \begin{assumption}
      \label{assump::limit_values}
      There exists a universal constant $\delta\ge 0$ such that, as $m\to\infty$, the following convergence holds:
      \begin{eqnarray*}
          m^{-(1+\delta)}
          \begin{pmatrix}
              \tilde \bY(\bOne) &
              \bX
          \end{pmatrix}^{\T}
          \Lambda_1
          \begin{pmatrix}
              \tilde \bY(\bOne) &
              \bX
          \end{pmatrix}
          &\rightarrow&
          \begin{pmatrix}
              \Omega_{yy, 11} & \Omega_{yx, 11}\\
              \Omega_{yx,11}^{\T} & \Omega_{xx, 11}
          \end{pmatrix} \ =:\ \Omega_{11}, \\
          m^{-(1+\delta)}
          \begin{pmatrix}
              \tilde \bY(\bZero) &
              \bX
          \end{pmatrix}^{\T}
          \Lambda_0
          \begin{pmatrix}
              \tilde \bY(\bZero) &
              \bX
          \end{pmatrix}
          &\rightarrow&
          \begin{pmatrix}
              \Omega_{yy, 00} & \Omega_{yx, 00}\\
              \Omega_{yx, 00}^{\T} & \Omega_{xx, 00}
          \end{pmatrix} \ =:\ \Omega_{00}, \\
          m^{-(1+\delta)}
          \begin{pmatrix}
              \tilde \bY(\bOne) &
              \bX
          \end{pmatrix}^{\T}
          \Lambda_\tau
          \begin{pmatrix}
              \tilde \bY(\bZero) &
              \bX
          \end{pmatrix}
          &\rightarrow&
          \begin{pmatrix}
              \Omega_{yy, 10} & \Omega_{yx, 10}\\
              \Omega_{yx, 01}^{\T} & \Omega_{xx, 10}
          \end{pmatrix} \ =:\ \Omega_{10},
      \end{eqnarray*}
      where $\Omega_{yy,zz}>0$ and $\Omega_{xx,zz}$ are positive definite matrices for $z=0,1$.
      \end{assumption}
    inherits: []
    depends_on: ["Equation (1)"]
    readings: []
  - label: "Theorem 4.1"
    kind: "result"
    source: "own"
    statement: |2
      \begin{theorem}[Asymptotic properties of $\hat\tau(\hat\beta_1,\hat\beta_0)$ and variance estimato r $\hat v_{n,\textup{UB}}(\hat\beta_1, \hat\beta_0)$]
      \label{thm::cov_adj_clt}
      Assume Assumptions~\ref{assump::exposure}--\ref{assump::Dmax} and~\ref{assump::limit_values}.

      (a) $v_n(\tilde\beta_1,\tilde\beta_0)^{-1/2}\{\hat\tau(\hat\beta_1,\hat\beta_0)-\hat\tau(\tilde\beta_1,\tilde\beta_0)\}=o_{P}(1)$.

      (b) If $m^{1/2+\delta}/(\Dmax)^2\to\infty$, then $\hat\tau(\hat\beta_1,\hat\beta_0)$ converges in probability to $\tau$. Further, if Assumption~\ref{assump::sparse} holds, we have
      \begin{eqnarray*}
          \left\{v_n(\tilde\beta_1,\tilde\beta_0)\right\}^{-1/2}\left\{\hat\tau(\hat\beta_1,\hat\beta_0) - \tau\right\} & \rightarrow & \cN(0, 1)
      \end{eqnarray*}
      in distribution.

      (c) If Assumption~\ref{assump::sparse} holds, then $\hat v_{n,\textup{UB}}(\hat\beta_1, \hat\beta_0)$ is a conservative variance estimator of the asymptotic variance. This follows from the facts that $\hat v_{n,\textup{UB}}(\hat\beta_1, \hat\beta_0) / v_{n,\textup{UB}}(\tilde\beta_1,\tilde\beta_0)$ converges in probability to 1 and that $v_{n,\textup{UB}}(\tilde\beta_1,\tilde\beta_0) \geq v_n(\tilde\beta_1,\tilde\beta_0)$.
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 6"]
    depends_on: ["Section 4.2, feasible coefficients", "Equation (7)", "Section 3.4, variance bound and estimator", "Assumption 5"]
    readings:
      - choice: "Which parts assume m^{1/2+delta}/(max_k G_{k+})^2 -> infinity"
        reading: "part (b) only"
        evidence: "the condition is printed inside (b); (a) and (c) state none (finding 8)"
      - choice: "Limit of the full matrix Omega_{n,xx}"
        reading: "it may be singular"
        evidence: "Assumption 6 makes only the diagonal blocks Omega_{xx,zz} positive definite"
  - label: "Remark 4.1"
    kind: "result"
    source: "own"
    statement: |2
      \begin{remark}[On the formulation of the optimization problem]
          We focus on maximizing the asymptotic efficiency gain of the covariate-adjusted estimator relative to the unadjusted estimator $\hat\tau$. By the formulation in~\eqref{eqn::oracle-opt}, the proposed covariate adjustment strategy ensures a reduction in asymptotic variance. However, the estimated variance may become even larger after covariate adjustment due to the conservatives of the variance estimator. Despite the possibility, such an occurrence is unlikely under realistic data-generating processes. Indeed, we observe a reduction in both the asymptotic variance and the estimated variance in all settings of our simulation study in Section~\ref{sec::simulation}.

          An alternative approach would be to directly minimize the variance estimator. However, such a strategy provides no guarantee of reducing the asymptotic variance itself and does not ensure better asymptotic power.

          A more structured approach is to impose constraints on the optimization problem. One option is to maximize the asymptotic variance reduction, $L(\beta_1,\beta_0)$, subject to the constraint that the estimated variance does not increase. Another option is to minimize the estimated variance subject to the constraint that the true asymptotic variance does not increase, i.e., $L(\beta_1,\beta_0)\geq 0$. Both constrained optimization problems are feasible because they involve convex objective functions and convex constraints. However, they are more computationally challenging. Given these considerations, we adopt the current optimization formulation as it is the simplest choice that provides theoretical guarantees.
      \end{remark}
    inherits: []
    depends_on: ["Lemma 4.1", "Equation (6)"]
    readings: []
  - label: "Remark 4.2"
    kind: "result"
    source: "own"
    statement: |2
      \begin{remark}[Regression-assisted analysis of the estimators]
          The unadjusted estimator $\hat\tau$ is identical to the coefficient of $T_i$ in a weighted least squares regression of $Y_i$ on $T_i$ with weights $T_i/p^{\G_{+i}}+C_i/(1-p)^{\G_{+i}}$. A natural extension of the regression approach to incorporate covariates information is to include $X_i$ in the weighted least squares regression model, with or without interaction with $T_i$, as discussed in \cite{zhao2022reconciling} and \cite{gao2023causal}. However, while such regression-based estimators may appear intuitive, they do not provide theoretical guarantees for efficiency improvement. Moreover, the corresponding robust standard errors do not have design-based properties without strong assumptions. Nevertheless, developing regression-based estimators and robust standard errors that retain valid design-based properties remains an important area in analyzing bipartite experiments.
      \end{remark}
    inherits: ["Assumption 2"]
    depends_on: ["Section 3.1, Hajek estimator"]
    readings:
      - choice: "Whether the regression has an intercept"
        reading: "an intercept and T_i"
        evidence: "without one the coefficient is not the difference of weighted means"
      - choice: "Outcome units with no intervention unit"
        reading: "the paper does not exclude them"
        evidence: "G_{+i} = 0 is allowed by the setup (finding 4)"
  - label: "Section 5"
    kind: "definition"
    source: "own"
    statement: |2
      \section{Numerical examples}
      \label{sec::simulation}
      \subsection{Simulated bipartite experiments}
      In this subsection, we conduct simulation studies to evaluate the finite-sample performance of our proposed estimators. The simulation starts by generating a bipartite graph consisting of two types of nodes: intervention unit nodes and outcome unit nodes.
    inherits: []
    depends_on: []
    readings:
      - choice: "The label covers a passage longer than a statement"
        reading: "the opening of the simulation section only, as an excerpt; no numerical claim is in scope"
        evidence: "the passage is prose with no single displayed claim"
  - label: "Section 6"
    kind: "definition"
    source: "own"
    statement: |2
      \section{Discussion}\label{sec::discussion}
      We propose a design-based causal inference framework for bipartite experiments. We generalize the classic stable unit treatment value assumption to the bipartite experiment setting and provide point and variance estimators for estimating the total treatment effect. These estimators are based on theoretical results that guarantee the consistency and asymptotic normality of the point estimator and the conservativeness of the variance estimator. We also propose covariate adjustment strategies that improve the efficiency of the point estimator.
      This framework extends the design-based causal inference frameworks for completely randomized experiments and cluster randomized experiments.

      There are several directions for further research. First, we focus on the total treatment effect, which compares all versus nothing treatment regimes. A natural extension is to consider more general causal parameters of interest. Second, our covariate adjustment strategy mainly focuses on the outcome-unit-level covariates. When intervention-unit-level covariates are also available, as an ad-hoc strategy, we can incorporate them by summarizing them at the outcome-unit level, for instance, by taking the average or sum of the covariate values across the intervention units connected to each outcome unit. However, a more rigorous and systematic method for incorporating intervention-unit-level covariates requires additional research. Third, a growing body of work has also explored experimental design under bipartite interference \citep{viviano2023causal, ugander2013graph, pouget2019variance, harshaw2023design}. We can explore optimal treatment assignment strategies and clustering methods to maximize the efficiency of the proposed estimator. We leave them for future research.
    inherits: []
    depends_on: []
    readings:
      - choice: "The label covers a passage longer than a statement"
        reading: "the whole discussion section"
        evidence: "the passage is prose with no single displayed claim"
  - label: "Definition A.1"
    kind: "definition"
    source: "own"
    statement: |2
      \begin{definition}[Random polynomial]\label{def::Gamma}
      Let $\tilde Z_k$'s be independently and identically distributed (i.i.d.) copies of a random variable $\tilde Z$ with mean zero and variance $\sigma^2$. Let $\{a_{k_1\dots k_s}: k_1,\dots,k_s\in[m], ~ k_1\neq \dots \neq k_s\}$ be a set of $s$-dimensional arrays with $s=1,\dots,S$. Assume they are symmetric in their indices, i.e.,
      \begin{eqnarray*}
          a_{k_1\dots k_s} &=& a_{k'_1\dots k'_s} \quad \text{if} \quad
          \{k_1,\dots,k_s\}
          =
          \{k'_1,\dots,k'_s\}.
      \end{eqnarray*}
      A random polynomial is defined as follows:
      \begin{eqnarray}
        \Gamma &=& \sum_{k_1\in[m]} a_{k_1}\tilde Z_{k_1}
        +
        \sum_{(k_1k_2) \subset [m]}a_{k_1k_2}\tilde Z_{k_1}\tilde Z_{k_2}+\dots+ \sum_{(k_1\dots k_S)\subset[m]} a_{k_1\dots k_S}\tilde Z_{k_1}\cdots \tilde Z_{k_S}. \label{eqn::Gamma}
      \end{eqnarray}
      \end{definition}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma A.1"
    kind: "result"
    source: "own"
    statement: |2
      \begin{lemma}[Mean and variance of the random polynomial]\label{lemma::mean-var-Gamma}
          For the random polynomial in~\eqref{eqn::Gamma}, we have $E(\Gamma) = 0$ and
      \begin{eqnarray*}
      v_\Gamma \ =\  \var(\Gamma) &=& \sum_{k_1\in[m]} a_{k_1}^2\sigma^2
      +
      \sum_{(k_1k_2)\subset[m]} a_{k_1k_2}^2 \sigma^4
      +
      \dots
      +
      \sum_{(k_1 \dots k_S) \subset [m]}a_{k_1\dots k_S}^2 \sigma^{2S}.
      \end{eqnarray*}
      \end{lemma}
    inherits: []
    depends_on: ["Definition A.1"]
    readings: []
  - label: "Theorem A.1"
    kind: "result"
    source: "own"
    statement: |2
      \begin{theorem}
      \label{thm::Gamma-CLT}
      Assume that:
      (a) $\tilde Z$ has a bounded fourth moment: $E{\tilde Z^4} \leq \nu^4_4$;

      (b) The elements of the array $a$'s are bounded by some constant $\bar a_m$ that possibly depends on $m$;

      (c) There exists a universal constant $\B$ such that for all $k\in[m]$ and $s\in[S]$,
          \begin{eqnarray*}
              \sum_{(k_1 \ldots k_s)\subset[m]\backslash \{k\}}\indicator\{|a_{kk_1\dots k_s}|\neq 0 \} &\leq& \B;
          \end{eqnarray*}

      (d) ${v_\Gamma}/{(m^{1/2} \bar{a}_m^2)} \rightarrow \infty$ as $m\rightarrow\infty$.

      Then $v_\Gamma^{-1/2}\Gamma \rightarrow \cN(0, 1)$ in distribution as $m\rightarrow\infty$.
      \end{theorem}
    inherits: []
    depends_on: ["Definition A.1", "Lemma A.1", "Proposition A.1"]
    readings: []
  - label: "Proposition A.1"
    kind: "result"
    source: "cited: Hall and Heyde (2014), Theorem 3.2"
    statement: |2
      \begin{proposition}[Theorem 3.2 of \cite{hall2014martingale}]
      \label{prop::martingale_clt}
      Let $\left\{S_{n i}, \cF_{n i}, 1 \leq i \leq k_n, n \geq 1\right\}$ be a zero-mean, square-integrable martingale array with nested $\sigma$-fields: $\cF_{n, i} \subseteq \cF_{n+1, i}$, for $1 \leq  i \leq k_n$, $n \geq 1$. Denote the differences $\Delta_{n i} = S_{n i} - S_{n (i-1)}$ with $S_{n 0} = 0$. Suppose the following conditions hold:

      (a) Squared sum convergence:
          \begin{eqnarray}
              \sum_{i=1}^{k_n} E(\Delta_{n i}^2\mid \cF_{n, i-1} ) &\rightarrow& \eta^2 \label{eqn::squared_sum_convergence}
          \end{eqnarray}
          in probability as $n\rightarrow\infty$ for an almost surely finite random variable $\eta^2$.

      (b) Lindeberg condition: for all $\varepsilon>0$,
          \begin{eqnarray}
              \sum_{i=1}^{k_n} E(\Delta_{n i}^2 \indicator\left\{\left|\Delta_{n i}\right|>\varepsilon\right\} \mid \cF_{n, i-1}) &\rightarrow& 0 \label{eqn::lindeberg}
          \end{eqnarray}
          in probability as $n\rightarrow\infty$.

          Then $S_{n k_n}=\sum_{i=1}^{k_n} \Delta_{n i}$ converges in distribution to some random variable with characteristics function $E\{\exp(-1/2 \eta^2 t^2 )\}$, where the expectation is taken over $\eta$.
      \end{proposition}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma B.1"
    kind: "result"
    source: "own"
    statement: |2
      \begin{lemma}
      \label{lemma::double_sum_ab_rate}
      For any two vectors $\{a_i\}_{i=1}^{n}$ and $\{b_i\}_{i=1}^{n}$, we have
      \begin{eqnarray*}
          \left|n^{-2}\sumij a_ib_j \left(p^{-|\cGijcap|} - 1\right)\right| &\leq & n^{-1}\left(p^{-\Smaxsupp} - 1\right) \left(\maxi |a_i|\right)\left(\maxi |b_i|\right) \Smaxsupp \Dmaxsupp.
      \end{eqnarray*}
      \end{lemma}
    inherits: []
    depends_on: ["Section 2.3, bipartite graph"]
    readings: []
  - label: "Lemma B.2"
    kind: "result"
    source: "own"
    statement: |2
      \begin{lemma}
      \label{lemma::mean_var_ab_rate}
      We have
      \begin{eqnarray}
          && \left|E\left\{n^{-2}\sumij \frac{T_iT_j a_ib_j \left(p^{-|\cGijcap|} - 1\right)}{p^{|\cGijcup|}}\right\}\right| \notag \\
          &\leq & n^{-1}\left(p^{-\Smaxsupp} - 1\right) \left(\maxi |a_i|\right)\left(\maxi |b_i|\right) \Smaxsupp \Dmaxsupp, \label{eqn::mean_ab_rate}
      \end{eqnarray}
      and
      \begin{eqnarray}
          && \var\left\{n^{-2}\sumij \frac{T_iT_j a_ib_j \left(p^{-|\cGijcap|} - 1\right)}{p^{|\cGijcup|}}\right\} \notag \\
          &\leq &n^{-3}p^{-4\Smaxsupp} \left(\maxi a_i^2\right)\left(\maxi b_i^2\right) \Smaxsupp^3 \Dmaxsupp^3\left(p^{-\Smaxsupp} - 1\right)^2. \label{eqn::var_ab_rate}
      \end{eqnarray}
      Similar results also hold for the quantities defined by $C_i$'s.
      \end{lemma}
    inherits: ["Assumption 2"]
    depends_on: ["Lemma B.1"]
    readings: []
  - label: "Equation (B.9)"
    kind: "result"
    source: "own"
    statement: |2
      By the definitions of $\hat\mu_1$ and $\hat\mu_0$, we have:
      \begin{eqnarray}
          \hat\mu_1 - \mu_1 &=& n^{-1} \sumi \frac{T_i (Y_i - \mu_1)}{p^{\G_{+i}}} \Big/ n^{-1}\sumi
          \frac{T_i}{p^{\G_{+i}}}, \label{eqn::center-mu-1}\\
          \hat\mu_0 - \mu_0 &=& n^{-1}\sumi \frac{C_i (Y_i - \mu_0)}{(1-p)^{\G_{+i}}} \Big/ n^{-1}\sumi \frac{C_i}{(1-p)^{\G_{+i}}}.
          \label{eqn::center-mu-0}
      \end{eqnarray}
    inherits: []
    depends_on: ["Section 3.1, Hajek estimator"]
    readings: []
  - label: "Proposition C.1"
    kind: "result"
    source: "own"
    statement: |2
      \begin{eqnarray}\label{eqn::Lambda}
      \Lambda =
      \begin{pmatrix}
          \Lambda_1 & \Lambda_\tau \\
          \Lambda_\tau & \Lambda_0
      \end{pmatrix}
      \end{eqnarray}
      Define $\Theta = (\theta_{ij})_{i,j\in[n]}$ with $\theta_{ij} = |\cGijcap|$. For each pair $i,j\in[n]$, $\theta_{ij}$ is the number of intervention units connected to both outcome units $i$ and $j$. Theorem~\ref{thm::asym_dist} involves the matrices $\Lambda_1$ and $\Lambda_0$. Moreover, for a function $f(\cdot):\mathbb R \to \mathbb R$, we denote $f([\Theta]) = (f(\theta_{ij}))_{i,j\in[n]}$ as the element-wise mapping of the matrix $\Theta$ with $f$.
      \begin{proposition}[Positive semi-definiteness of $p^{-[\Theta]}$ and $(1-p)^{-[\Theta]}$] \label{prop::psd}
      We have the following results:

      (a) the matrices $p^{-[\Theta]}$ and $(1-p)^{-[\Theta]}$ are both positive semi-definite matrices.

      (b) the following matrix, denoted by $\Lambda$, is positive semi-definite:
      \begin{align}
          \begin{pmatrix}
              \Lambda_1 & \Lambda_\tau \\
              \Lambda_\tau & \Lambda_0
          \end{pmatrix}.
      \end{align}
      \end{proposition}
    inherits: []
    depends_on: ["Equation (1)"]
    readings: []
symbols:
  - name: "B"
    meaning: "the constant bounding the intervention-unit graph degree (Assumption 5, Theorem A.1); the macro \\B prints B"
  - name: "S, D"
    meaning: "max_i G_{+i} and max_k G_{k+}; written with \\bar{D}_O and \\bar{D}_I in the supplement (line 1278)"
  - name: "v_n"
    meaning: "asymptotic variance of tau-hat (Equation (2)), not of a sample"
  - name: "v-hat"
    meaning: "in the supplement proof of Theorem 3.3, short for v-hat_{n,UB} (line 1593)"
  - name: "n, m"
    meaning: "outcome units and intervention units; Proposition A.1 reuses n as the array index"
```

## Setting as formalized

Intervention units `N` and outcome units `M` are finite types; `S : M → Finset N` is `𝒢_{+i}`.
The design is PSIM's Bernoulli design `bern p` (a product of coins). Only `Y(𝟏)` and `Y(𝟎)` enter
`τ`, `τ̂` and every result, so the potential outcomes are two vectors `y1`, `y0` (Assumption 1 is
not needed as a definition). `allA S a i` is `T_i` (`a = true`) or `C_i`; `ipw = allA/π^{|S i|}`;
`ht` is the HT mean, `muHat` the Hájek mean, `tauHat = μ̂₁ − μ̂₀`. `lam S p a` is `Λ₁`/`Λ₀`,
`lamT S` is `Λ_τ`, `vQ x y = n⁻²(xᵀΛ₁x + yᵀΛ₀y + 2xᵀΛ_τy)`, `vN = vQ` at the centred outcomes.
Asymptotic results take a sequence `Exp` of finite experiments; `StandingAssumptions` collects
Assumptions 1 to 5 with `m → ∞`, and `LimitValues` is Assumption 6. Covariates are `X : Matrix M ι ℝ`
with centred columns.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Examples 1–3 | motivating applications | prose | not formalized |
| Assumptions 1–5 | interference, Bernoulli, bounded outcomes, `S = O(1)`, `D = o(n)`, sparsity | definitions / hypotheses | `bern`; hypotheses `hB`, `hS`, `hD`; Assumption 5 is used only in `StandingAssumptions`, which the counterexamples satisfy |
| §3.1 | `E T_i = p^{G_{+i}}`, HT unbiased | correct | `E_allA`, `E_allA_mul`, `E_ht`, `E_ht_sub` |
| Theorem 3.1 | consistency of `τ̂` | correct | `pr_abs_tauHat_sub_tau_ge_le` (explicit `(64B²/ε² + 4)(κ₁ + κ₀) S D / n`), `tendstoInProb_tauHat` |
| Eq. (2) | `v_n` | correct: exact variance of the linearization | `Var_ht_sub` |
| Theorem 3.2 | CLT for `τ̂` | not yet formalized (the martingale CLT it needs is in PaperLib); a substitute Kolmogorov bound for the linearization, aliased `Paper.thm_3_2_substitute_linearization`, `_rate`, `_limit` | `ht_kolmogorov_of_bound`, `ht_kolmogorov`, `ht_kolmogorov_rate`, `ht_clt`, `ht_lin_kolmogorov` |
| Example 4 | `v_n` for unit randomization | sign error (finding 1) | `vQ_unit_eq` (corrected), `printed_sign_counterexample` |
| Example 5 | `v_n` for cluster randomization | sign error (finding 1) | `vQ_clusterS_eq` (corrected), `printedVQ_sub_vQ` |
| Remark 3.1 | super-population interpretation | not formalized | — |
| Theorem 3.3(a) | `v_{n,UB} ≥ v_n`, equality iff (4) | correct | `vN_le_vUB_and_eq_iff`, exact gap `vUBQ_sub_vQ`, `abs_qf_lamT_le` |
| Theorem 3.3(b) | `v̂_{n,UB}/v_{n,UB} → 1` | false as printed (finding 5) | `not_tendstoInProb_vhatUB_div_vUB`; side results `E_vhatO` (fixed residuals) and `E_vhatCons_ge` (an oracle) |
| §3.4 | `v̂_{n,UB}` | definition; `v̂₁` can be negative (finding 2) | `vhatUB`; `vhat_neg`, `pr_vhat_neg` |
| §3.4 prose | `Λ_τ` need not be PSD | correct | `lamT_not_psd` |
| Example 4 (continued) | condition (4) iff `Ỹ(1) = ζ₁Ỹ(0)`, `ζ₁ > 0` | misses degenerate case (finding 3) | `proportional_degenerate_counterexample` |
| Example 5 (continued) | cluster analogue | same degenerate case (cluster totals) | not separately formalized |
| Proposition 4.1 | consistency of `τ̂(β₁, β₀)`; variance `v_n(β₁, β₀)` | correct (consistency and exact variance) | `pr_abs_tauHatAdj_sub_tau_ge_le`, `tendstoInProb_tauHatAdj`, `var_adj_lin`; the CLT part is not formalized (`ht_kolmogorov` applies to the pseudo-outcomes) |
| Lemma 4.1 | `L = −n⁻²βᵀΩβ + 2n⁻²cᵀβ` | correct | `gain_eq_quadratic` |
| §4.1 prose | `Ω` PSD; solutions exist; `L(β̃) ≥ L(0, 0) ≥ 0`, `v_n(β̃) ≤ v_n` | correct; "PSD ensures existence" imprecise (finding 6) | `omega_posSemidef`, `cvec_orth_ker`, `omega_mulVec_betaTilde`, `exists_omega_mulVec_eq_cvec`, `betaTilde_optimal`, `L_le_vN` |
| Theorem 4.1 | feasible `β̂` | false as printed (finding 8) | `not_tendstoInProb_tauHatAdj_betaHat` for (a) and (c); (b) not in Lean; side result `E_chat` (residuals about the true means) |
| Remark 4.1 | choice of objective | prose | — |
| Remark 4.2 | `τ̂` is a WLS coefficient | needs no isolated outcome units (finding 4) | `wlsCoef_eq_tauHat`, `wlsCoef_isLeastSquares`, `wlsCoef_isolated_counterexample` |
| Def. A.1, Lemma A.1, Theorem A.1, Prop. A.1 | random polynomials, martingale CLT | not yet formalized; PaperLib has the martingale CLT with a constant limiting variance | — |
| Lemma B.1 | double-sum bound | correct | `abs_qf_lam_le` |
| Lemma B.2 | mean (B.6) and variance (B.7) bounds | mean correct; variance not formalized | `abs_E_ipwQuad_le` |
| Eq. (B.9) | `μ̂_a − μ_a = ĤT_a(Y − μ_a)/ĤT_a(1)` | correct | `muHat_sub_mean` |
| Proposition C.1 | `p^{−[Θ]}`, `(1 − p)^{−[Θ]}`, block `Λ` PSD | correct | `posSemidef_powTheta`, `posSemidef_lamBlock` (block matrix `Λ = n²·Cov` of the HT means) |

## Findings

Each finding ends with what it rests on. An earlier independent review confirmed findings 1 to 4 and
6 by its own exact enumeration, and the re-derivation review of 2026-12-21 confirmed them again.

1. **Examples 4 and 5, sign error (moderate).** Reading: `v_n` as defined in eq. (2), which has
   `+2Ỹ(1)ᵀΛ_τỸ(0)`; the supplement's proof of Theorem 3.2 uses the same sign, and it is the
   variance of `ĤT₁ − ĤT₀` (`Var_ht_sub`), in line with Neyman's formula. For unit (or cluster)
   randomization the reduction is `n⁻² p(1 − p) ∑_k {∑_{i∈k} (Ỹᵢ(1)/p + Ỹᵢ(0)/(1 − p))}²`
   (`vQ_clusterS_eq`, `vQ_unit_eq`). The printed minus form differs by
   `−4n⁻² ∑_k (∑_{i∈k} Ỹᵢ(1))(∑_{i∈k} Ỹᵢ(0))` (`printedVQ_sub_vQ`). Counterexample
   (`printed_sign_counterexample`): two units, `p = 1/2`, `Y(1) = Y(0) = (1, −1)` (no effect): `v_n = 2`,
   which is the exact variance, while the printed formula gives `0`. Severity moderate: the
   theorems use eq. (2) and are unaffected, but a reader computing the variance from the examples
   (or checking against Miratrix et al.) gets a wrong value, too small when the arms are positively
   correlated. The agreement with Miratrix et al. and Su & Ding that the paper claims
   was not checked against those papers. Rests on Lean and exact computation.
2. **`v̂₁ < 0` (minor).** `v̂₁` reweights `Λ₁` by `1/p^{|𝒢_{+i} ∪ 𝒢_{+j}|}` and centres at the
   random `μ̂₁`, so it need not be non-negative though `Λ₁` is PSD. Witness (`vhat_neg`,
   `pr_vhat_neg`): `𝒢_{+0} = {0}`, `𝒢_{+1} = {1, 2}`, `𝒢_{+2} = {0, 1, 2}`, `p = 1/2`,
   `Y(𝟏) = (0, 0, 1)`, all units treated (probability `1/8`): `μ̂₁ = 4/7`, `v̂₁ = −40/441`. Python
   finds no negative value with two intervention units and two outcome units. Severity minor: under
   the non-degeneracy condition of Theorem 3.2 the event's probability should vanish (suspected, not
   proved), but an implementation must truncate (`max(v̂₁, 0)`). `E_vhatCons_ge` is no substitute: it
   concerns `2(v̂₁ + v̂₀)` with residuals about the unknown true means. Rests on Lean and exact
   computation.
3. **Example 4 (continued), degenerate case (minor).** Reading: "equivalent to
   `Ỹ(1) = ζ₁Ỹ(0)` for some `ζ₁ > 0`". With `Ỹ(0) = 0 ≠ Ỹ(1)` condition (4) holds (`0 = √q₁·0`)
   and `v_{n,UB} = v_n`, but no `ζ₁` exists (`proportional_degenerate_counterexample`). Correct
   statement: one of `Ỹ(1)`, `Ỹ(0)` is a non-negative multiple of the other. The same applies to
   the cluster totals in Example 5 (continued). The counterexample is in Lean and the exact tests;
   the corrected statement and the cluster case are hand derivations.
4. **Remark 4.2 (minor).** Reading: the coefficient of `T_i` in a WLS regression of `Y_i` on
   `(1, T_i)` with weights `T_i/p^{G_{+i}} + C_i/(1 − p)^{G_{+i}}` is the difference of the
   weighted means of `Y` over `T_i = 1` and `T_i = 0` (`wlsCoef`; `wlsCoef_isLeastSquares` proves
   that it is the slope of every weighted least squares fit when both groups have nonzero weight). It
   equals `τ̂` when every
   `𝒢_{+i}` is nonempty (`wlsCoef_eq_tauHat`). An isolated outcome unit has `T_i = C_i = 1`: it enters
   both Hájek means but only the treated group of the regression, with weight 2. Counterexample
   (`wlsCoef_isolated_counterexample`): `𝒢 = (∅, {0}, {1})`, `p = 1/2`, `Z = (1, 0)`, `Y = (1, 0, 0)`:
   coefficient `1/2`, `τ̂ = 0`. The paper never rules out isolated outcome units (`G_{+i} = 0`).
   The counterexample relies on two conventions: the empty product, so `T_i = C_i = 1` when
   `𝒢_{+i} = ∅` (the paper defines `T_i = ∏_{k∈𝒢_{+i}} Z_k` in §3.1 and does not treat the empty
   case), and an implicit intercept in the regression (the remark names only `T_i` as a
   regressor; without an intercept the coefficient is a different quantity). Rests on Lean and
   exact computation.
5. **Theorem 3.3(b) is false as printed (moderate).** The statement assumes only Assumptions 1 to 5.
   Take unit randomization (`m = n`, `𝒢_{+i} = {i}`), `p = 1/2`, and `Y(𝟏) = Y(𝟎)` equal to `1` for
   one unit, `−1` for a second and `0` for the rest. Then `v₁ = v₀ = 2/n²` and
   `v_{n,UB} = v_n = 8/n² > 0`. When the two units get the same arm (probability `1/2`), both Hájek
   means are exactly 0, that arm's estimator is `4/n²` and the other's is 0, so
   `v̂_{n,UB}/v_{n,UB} = 1/2` for every `n`. The estimator is then half the true variance. Lean proves
   the assumptions, the value `1/2` with probability at least `1/4` (both units treated), and that
   the ratio does not converge to 1 (`not_tendstoInProb_vhatUB_div_vUB`); the probability `1/2` is an
   exact computation. The two units can be replaced by two clusters of size `d` with `d = o(n)`, so
   the failure does not need bounded degrees: the ratio is the same (exact computation).

   Where the proof fails: it shows `v̂₁ = v₁ + o_P(D/n)` with `D = max_k G_{k+}`, and then divides by
   `v₁` "under the regularity condition that the weighted covariance matrix of the potential
   outcomes [is] non-degenerated", which the theorem does not state. The proof prints
   `plim(v̂₁) = O_P(n⁻¹D)`, an upper bound; the division needs a lower bound of that order.

   Repair (hand derivation, not in Lean): add Theorem 3.2's condition `m^{−1/2}(D/n)^{−2}v_n → ∞`.
   Let `n₀ ≤ mD` be the number of outcome units that have an intervention unit; the others do not
   enter `Λ₁` or `Λ₀`. Each weighted quadratic form has variance at most a constant times
   `n₀D³/n⁴ ≤ m(D/n)⁴ = o(v_n²)`, and replacing `μ_a` by `μ̂_a` adds an error of order at most
   `(n₀D/n²)^{3/2} ≤ m^{1/2}(D/n)² = o(v_n)`, so `v̂_a − v_a = o_P(v_n)`. This is the condition the paper's interval needs anyway, so its main
   conclusion survives, hence moderate. The counterexample does not satisfy it:
   `m^{−1/2}(D/n)^{−2}v_n = 8m^{−1/2} → 0`.
6. **§4.1 existence (imprecise, remark).** The paper says that `Ω_{n,xx}` is positive semidefinite,
   "ensuring that solutions to the optimization problem exist". Positive semidefiniteness makes every
   solution of the first-order condition a maximum; a concave quadratic whose linear term has a
   component in the kernel has no maximum. Here `c ⊥ ker Ω_{n,xx}` (`cvec_orth_ker`), because
   `n⁻² cᵀw` is a covariance with a variable of variance `n⁻² wᵀΩ_{n,xx}w = 0`. So a solution exists
   (`exists_omega_mulVec_eq_cvec`), and the paper's `β̃ = Ω_{n,xx}†c` is one
   (`omega_mulVec_betaTilde`). Rests on Lean.
7. **Slips in the proofs (nits).** Found by reading and expanding the displays (hand derivation).
   The statements of Lemma 4.1 and Theorem 3.3(a) are proved in Lean. In the proof of Lemma 4.1 (supplement, "Proof of Lemma 4.1"),
   the display for `n²v_n(β₁, β₀)` has `−{Ỹ(𝟎) − Xβ₀}ᵀΛ₀{Ỹ(𝟎) − Xβ₀}`; eq. (5) and the rest of
   the proof use `+`, and `gain_eq_quadratic` holds with `+`. In the proof of Theorem 3.3(a) the chain
   ends `≤ plim(v̂₁) + plim(v̂₀) + 2plim(v̂₁)^{1/2}plim(v̂₀)^{1/2} = plim(v̂) = v_n`; the last
   quantity should be `v_{n,UB}` (the left side is `avar(τ̂) = v_n`).
   Further slips, none of which affects a true statement:
   - Proof of Lemma 4.1, last display: the linear terms `β₁ᵀXᵀ{...}` and `β₀ᵀXᵀ{...}` lack the factor
     2 that the lemma has. The display for `v_n(β*₁, β*₀)` in the proof of Theorem 4.1 drops the same
     factor.
   - Proof of Proposition C.1(b): the arithmetic-geometric mean step gives `2|AB|`, and the three
     displayed sums drop the 2, without which they do not give positive semidefiniteness.
   - Proof of Theorem 4.1: `n⁻¹∑T_iX_i/p^{G_{+i}} = O_P(κ/n²)` should be `O_P(κ^{1/2}/n)`, and the
     denominators are `1 + O_P((D/n)^{1/2})`. The conclusion drawn from them,
     `o_P(κ^{1/2}/n)`, does follow once `β̂` converges.
   - Proof of Theorem 4.1: "the regularity condition `D/n = o(m^{−5/6})`" appears nowhere in the
     theorem, and part (c) prints `n^{−3/2}D^{−3/2}` for `n^{−3/2}D^{3/2}`.
   - Example 4 calls the condition of Theorem 3.2 automatic because `v_n = O(n⁻¹)`; the condition
     needs a lower bound on `v_n`.
   - Assumption 2 prints `Z_i, …, Z_m` for `Z₁, …, Z_m`; Step I of the proof of Theorem 3.2 prints
     `μ̂₂` for `μ̂₀`; the last bound in the proof of Theorem 3.1 has `max aᵢ` without absolute values.
8. **Theorem 4.1 is false as printed (major).** There are two independent failures and a missing
   condition.

   *Heavy clusters: (a) and (c).* Parts (a) and (c) do not assume `m^{1/2 + δ}/D² → ∞`, which part (b)
   does, and they need it. Take cluster randomization with `p = 1/2` and `m = t³` clusters: six of size
   `t²` and the others of size 1. On the heavy clusters let `X = (1, −1, 0, 0, 0, 0)`,
   `Y(𝟏) = (1, 1, −1, −1, 0, 0)` and `Y(𝟎) = (0, 0, 0, 0, 1, −1)`, and let everything be 0 on the single
   units. Assumptions 1 to 5 hold, and Assumption 6 holds with `δ = 1/3`: the scaled matrices do not
   depend on `t`, with `Ω_{yy,11} = 4`, `Ω_{yy,00} = 2` and `Ω_{xx,zz} = 2`. Here `c = 0`, so `β̃ = 0`,
   and `v_n(β̃) = 6t⁴/n²`. When the heavy clusters are assigned `(1, 0, 1, 0, 1, 1)`, which has
   probability `1/64` for every `t`, both Hájek means are 0 and `β̂₁ = β̂₀ = 1/2` exactly. Then
   `|τ̂(β̂) − τ̂(β̃)| ≥ (4/5) v_n(β̃)^{1/2}`, so (a) fails, and
   `v̂_{n,UB}(β̂) = (3 + √5)t⁴/n²`, which is below `v_n(β̃)` and under half of
   `v_{n,UB}(β̃) = (6 + 4√2)t⁴/n²`, so both claims of (c) fail. Rests on Lean
   (`not_tendstoInProb_tauHatAdj_betaHat`) and exact computation.

   *Rank drop: (a), (b) and (c), with the rate condition.* The proof uses `β̂ − β* = o_P(1)` with
   `β* = Ω_xx†Ω_yx`, which needs the pseudoinverse to be continuous at the limit. Assumption 6 makes
   only the diagonal blocks `Ω_{xx,zz}` positive definite, so the full limit `Ω_xx` can be singular
   while `Ω_{n,xx}` is not. Take `p = 1/2` and `N` gadgets (`N` even), each with two intervention units
   and three outcome units with neighbourhoods `{1}`, `{2}` and `{1, 2}`; let `X = ±(−1, −1, 1)` with
   half of the gadgets of each sign, `Y(𝟏) = (1, −1, 0)` and `Y(𝟎) = (2, −2, 0)`. Add two outcome units,
   each with its own intervention unit, with `X = (η, −η)` and `Y = 0`. All degrees are at most 2, so
   the rate condition holds, and Assumption 6 holds with `δ = 0`. On a gadget the statistic
   `ĤT₁(X) − ĤT₀(X)` is identically 0, so `w = (1, 1)` is in the kernel of its block of `Ω_{n,xx}`; the
   two extra units give `wᵀΩ_{n,xx}w = 8η² > 0`. But on a gadget `wᵀĉ = ±4(Z₁ − Z₂)` when `μ̂_a = 0`,
   so `wᵀĉ` is of order `N^{1/2}` and `β̂` of order `N^{1/2}/η²`, while `β̃ = 0` and
   `n v_n(β̃) → 6`. With `η = 1` the difference in (a) stays of the order of `v_n(β̃)^{1/2}`: it
   exceeds a tenth of it with probability 0.46 at `N = 10⁴` and 0.48 at `N = 10⁶`. With
   `η = N^{−1/4}` the median of `|τ̂(β̂) − τ|` is 0.05 at `N = 10⁴` and 0.04 at `N = 10⁶`, where
   `v_n(β̃)^{1/2}` is 0.014 and 0.0014: `τ̂(β̂)` is not consistent, so (b) fails. The residuals contain
   `Xβ̂`, so (c) fails as well: with `η = 1` the median of `v̂_{n,UB}(β̂)/v_{n,UB}(β̃)` is 120 at
   `N = 10⁴` and 13,400 at `N = 10⁶` (simulation, mirror test only). The order of the error follows
   because `μ̂₁(X) − μ̂₀(X)` in the direction `w` is a product of two terms of order `N^{−1/2}`, which
   multiplied by `N^{1/2}/η²` is of order 1. Rests on a hand derivation, exact computation of the
   gadget identities, `Ω_{n,xx}`, `β̃` and `v_n`, and simulation; the inconsistency was simulated by
   three separate programs (the reviewer's, the lead's `lead_lu_check.py`, and the mirror test). Not in Lean.

   *Residual variance.* `Y(z) = Xβ_z` satisfies Assumption 6 with `v_n(β̃) = 0`, so the normalization
   in (a) and (b) is undefined. Proposition 4.1 lists a non-degeneracy condition and Theorem 4.1 does
   not. By itself this is a degenerate case, and it is part of the repair.

   *Repair (hand derivation, not in Lean).* For all of (a) to (c) assume (i)
   `m^{1/2 + δ}/D² → ∞`, (ii) `rank Ω_{n,xx} = rank Ω_xx` for large `m`, and (iii) a positive limit of
   `m^{−(1 + δ)}n²v_n(β̃)`. By (i) and the variance bound of Lemma B.2, `ĉ/m^{1 + δ}` has variance of
   order `nD³/m^{2 + 2δ} ≤ (D²/m^{1/2 + δ})² → 0`; by (ii) the pseudoinverses converge; so
   `β̂ − β̃ → 0`, and `ĤT_a(X) = O_P(m^{(1 + δ)/2}/n)` gives (a). Pure unit and cluster randomization
   satisfy (ii) whenever `Ω_{xx,11}` is positive definite, because the kernel of `Ω_{n,xx}` is then the
   same for every `n` (at `p = 1/2` it is `β₁ = −β₀`).

   Severity major: the theorem is the justification for the proposed adjusted estimator and its
   interval, and its consistency can fail.

## Severities

The results index (`Paper.lean` tags, `docs/papers.json`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Examples 4, 5 | corrected | moderate | Finding 1: the printed sign gives a wrong variance for the examples; the theorems use eq. (2) and survive. |
| Theorem 4.1 | falseCounterexample | major | Finding 8: (a) and (c) have a Lean counterexample, (b) a hand-derived and simulated one; the repair is not in Lean. |
| Theorem 3.3(b) | falseCounterexample | moderate | Finding 5: Lean counterexample; the conclusion survives under Theorem 3.2's condition (hand derivation). |
| Section 3.4, nonnegativity of `v̂₁` | asStated | minor | Finding 2: `v̂₁` can be negative with positive probability, so `v̂_{n,UB}` needs truncation in finite samples. The paper does not claim nonnegativity outright, so the verdict is `asStated`, and the label's main alias is the definition `vhatUB`. |
| Example 4 (continued) | falseCounterexample | minor | Finding 3: the stated equivalence misses `Ỹ(0) = 0 ≠ Ỹ(1)`; a counterexample is proved, the repair is stated in the note only. |
| Remark 4.2 | corrected | minor | Finding 4: needs no isolated outcome units; counterexample and repair proved. |
| Section 4.1, existence of solutions | asStated | remark | Finding 6: not an error, "PSD ensures solutions exist" is imprecise; `c ⊥ ker Ω` is what makes it solvable, and existence is proved. |
| Lemma 4.1, Theorem 3.3(a) | asStated | nit | Finding 7: a stray sign in the proof of Lemma 4.1, `v_n` for `v_{n,UB}` in the proof of Theorem 3.3(a); the statements hold. Theorem 3.3(a) is tagged `nit` for its proof typo. |
| Theorem 3.2 | notFormalized | none | Not proved as printed; the aliases name the Kolmogorov-bound substitute. |
| Proposition 4.1, Lemma B.2 | partialProof | none | Proposition 4.1: consistency is proved, the normal limit is not. Lemma B.2: the mean bound is proved, the variance bound is not. |

## The CLT bound (a substitute, not Theorem 3.2)

`CLT.lean` writes `L = ĤT₁(x) − ĤT₀(y)` as a sum over outcome units whose `i`-th term reads only
`𝒢_{+i}`, so overlapping neighbourhoods form a dependency graph (Harshaw's
`Saturation.blockDepGraph`) with degree at most `1 + S D` (`depCount_le`; Assumption 5 is not
needed). Rinott's theorem gives, for every `s`,
`|Pr[(L − E L)/√Var L ≤ s] − Φ(s)| ≤ rinottErr(1 + SD, n, B(p^{−S} + (1 − p)^{−S} + 2)/(n√Var L))`
(`ht_kolmogorov`), and if `n Var L ≥ c(1 + SD)` the bound is `C(K, c)√((1 + SD)/n)`
(`ht_kolmogorov_rate`, `ht_clt`). At `x = Ỹ(1)`, `y = Ỹ(0)`, `Var L = v_n` (`ht_lin_kolmogorov`).
The hypotheses are satisfiable with interference: on the witness graph with `Y(𝟏) = (0, 0, 1)`,
`Y(𝟎) = 0`, `v_n = 16/81 > 0` and `n v_n ≥ (16/189)(1 + SD)` (`witness_clt_hyps`, `witness_clt`).
This is complementary to Theorem 3.2, not the same result: it covers the HT linearization, not the
Hájek ratio (the Slutsky step is not formalized), and its condition `n v_n ≳ 1 + SD`,
`D = o(n)` neither implies nor follows from the paper's `m^{−1/2}(D/n)^{−2} v_n → ∞`.

## Witnesses

`Witness.lean`: three intervention units and three outcome units, `𝒢_{+0} = {0}`,
`𝒢_{+1} = {1, 2}`, `𝒢_{+2} = {0, 1, 2}`, `p = 1/2`. Units 1 and 2 have at least two intervention
units each and overlapping neighbourhoods, `S = 3`, `D = 2` (`witness_interference`). Theorem 3.1's
bound is instantiated on it (`witness_pr_tauHat_le_bound`; with three units the bound exceeds 1, so
this shows only that the hypotheses hold together); it carries finding 2. `WitnessApplied.lean`
applies Theorem 3.1, the limit form of the Theorem 3.2 substitute, and Proposition 4.1 along unit
randomization of `s + 1` units, where the conclusions are not trivial bounds. Python checks every
identity and inequality on 12 random graphs with interference, `p ∈ {1/2, 1/3}`.

## Not formalized

- **Theorem 3.2 as printed**, Definition A.1, Lemma A.1, Theorem A.1, Proposition A.1: not yet
  formalized. The martingale CLT they need is not in Mathlib but is in PaperLib ("Upstream search");
  an earlier version of this note gave its absence as the reason. The remaining work is the
  random-polynomial representation, the two moment bounds in the proof of Theorem A.1, and the Slutsky
  step to the Hájek ratio. The Kolmogorov bound above is a substitute.
- **The normal limit in Proposition 4.1**, which rests on Theorem 3.2.
- **The counterexample to Theorem 4.1(b), and the repairs of Theorems 3.3(b) and 4.1** (findings 5
  and 8). The repairs need the variance part of Lemma B.2.
- **Lemma B.2, variance part** (eq. (B.7)): a fourth-moment count, checked by hand by the re-derivation
  review.
- **§4.1, other remarks**: that Lin's estimator is one of the optima, and that several optima can exist
  when `Ω_{n,xx}` is singular.
- **Remark 3.1** (super-population, almost-sure limits), **Remark 4.1**, Examples 1–3, §5–6.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| All | `0 < p < 1` | the weights divide by `p` and `1 − p` | implied by the setting |
| Most | at least one outcome unit (`Nonempty M`) | the means divide by `n` | implied by the setting |
| Equation (B.9) | `ĤT_a(1) ≠ 0` | the Hájek ratio divides by it | regularity: the paper's ratio is undefined otherwise |
| Section 3.4, `v̂_{n,UB}` | none; `Real.sqrt` is 0 on negative arguments | Lean functions are total | regularity: the paper's expression is undefined there (finding 2) |
| Hájek means | none; Lean sets the ratio to 0 when no unit is in the arm | Lean division is total | regularity: the paper's ratio is undefined there |
| Proposition 4.1 | the pseudo outcomes `Y − Xβ` are bounded by a common constant | Theorem 3.1 is applied to them | implied by Assumption 3 and fixed `β` |
| Theorem 3.2 substitutes | `v_n > 0`, or the floor `c(1 + SD) ≤ n Var` | the bound divides by the variance | not the paper's condition; the aliases are substitutes |
| Remark 4.2 | every outcome unit has an intervention unit | an isolated unit is in both arms | omitted by the paper (finding 4) |
| `wlsCoef_isLeastSquares` | both groups have nonzero total weight | the coefficient is not identified otherwise | regularity |

## Upstream search

Searched with `scripts/find-upstream.py`; logs in `~/data/experiment-lib/logs/upstream-search/`:
`2026-12-21-lu-rederivation.txt`, `2026-12-21-lu-rederivation-2.txt` and `2026-12-21-lu-fixes.txt`.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Martingale array CLT, constant limiting variance (Proposition A.1 as Theorem A.1 uses it) | present | PaperLib `Probability/CentralLimitTheorem/MartingaleLindeberg.lean`, `ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_of_condLindeberg` (statement read); also `HallHeyde.lean` and `McLeishOptional.lean` beside it |
| Proposition A.1 with a random limit `η²` | partial | the same theorem, which takes a constant limit; PaperLib's stable-convergence files (`StableConvergence.lean`, `MatrixSlutsky.lean`) were not read |
| CLT for random polynomials under a sparsity condition (Theorem A.1) | not settled | terms `random polynomial`, `multilinear polynomial`, `Rademacher chaos`, `homogeneous sum`, `de Jong`, `degenerate U`: the listed titles are about algebra, moment bounds and graph permutation tests; PaperLib's `DissociatedArrayCLT.lean` and `DependencyGraph.lean` were not read against the statement |
| Dependency-graph normal approximation (the substitute) | present | PaperLib, through `ExperimentLib/Probability/RinottError.lean` (`rinottErr`) and `Core/Design/SaturationDesign.lean` (`Saturation.blockDepGraph`) |
| Moore-Penrose inverse of a real symmetric matrix | partial | `ForMathlib/LinearAlgebra/Matrix/MoorePenroseReal.lean` has the definition and uniqueness, not existence; PaperLib `LinearAlgebra/Matrix/GeneralizedInverse.lean` proves existence but, per that file, does not build on this Mathlib pin. `Oracle.lean` proves existence for symmetric matrices from Mathlib's spectral theorem |
| `range A = (ker A)ᗮ` for symmetric `A` | present | Mathlib `LinearMap.orthogonal_ker` (`Analysis/InnerProductSpace/Adjoint.lean`); not used, because the proof through `β̃` also gives eq. (7) |
| Variance of a weighted quadratic form (Lemma B.2, eq. (B.7)) | not searched | the re-derivation is a direct count |

## Modules

- `Setting.lean`: `allA`, `ipw`, `ht`, `muHat`, `tauHat`, `lam`, `lamT`, `qf`, `vQ`, `vN`, `vUB`.
- `Moments.lean`: moments of `T_i`, `C_i`; unbiasedness; covariances; eq. (2).
- `Conservative.lean`: Theorem 3.3(a), Proposition C.1, `v̂` and its mean.
- `Consistency.lean`: Lemma B.1, eq. (B.9), Theorem 3.1.
- `CovAdj.lean`: Proposition 4.1, Lemma 4.1, solutions of the first-order condition, `c ⊥ ker Ω`,
  Lemma B.2 mean, `E_chat`.
- `Oracle.lean`: `β̃` of eq. (7), existence of a solution, the unconditional optimum.
- `AsymptoticCounterexamples.lean`: `StandingAssumptions`, `LimitValues`, `β̂`, and the
  counterexamples to Theorems 3.3(b) and 4.1.
- `CLT.lean`: the Kolmogorov bound.
- `Examples.lean`: Examples 4–5 and continuations, `Λ_τ` not PSD, Remark 4.2.
- `Witness.lean`: the interference witness and `v̂₁ < 0`.
- `WitnessApplied.lean`: the sequence witnesses.
- `Paper.lean`: aliases by paper numbering.

## Statement grades

Back-translated from the Lean alone by a reviewer who had not seen the paper or this note
(2026-12-21), then compared with the Paper outline. The agent that fixed the findings wrote the entries
for the aliases that are new or changed since then (`thm_3_3_b_counterexample`, `sec_3_4_vhatUB`,
`sec_4_1_optimum`, `sec_4_1_solvable`, `thm_4_1_counterexample`, `remark_4_2_wls`) and changed
`thm_3_3_b_core`, `thm_3_3_conservative` and `thm_4_1_core` from substitute to side result, because
their labels now have a counterexample. A second reader then graded these nine from the Lean and
agreed (`~/data/experiment-lib/logs/jrn-714/batch-2/new-statement-grades.md`).

```yaml
# Common notation. N = intervention units; M = outcome units, n = |M|; S_i = intervention units of i
# (may be empty); G_i = |S_i|; degree of k = #{i : k in S_i}. z has i.i.d. Bernoulli(p) entries;
# pi_1 = p, pi_0 = 1-p. T_i = 1{z = 1 on S_i}, C_i = 1{z = 0 on S_i}; I_1i = T_i, I_0i = C_i.
# HT_a(y) = n^-1 sum_i I_ai y_i / pi_a^G_i; mu_a(y) = HT_a(y)/HT_a(1) (0 if HT_a(1) = 0);
# tauhat = mu_1(y1) - mu_0(y0); tau = mean(y1) - mean(y0); ytilde = y - mean(y).
# (L1)_ij = p^-|S_i n S_j| - 1; (L0)_ij = (1-p)^-|S_i n S_j| - 1; (Lt)_ij = 1{S_i n S_j nonempty}.
# V(x,y) = n^-2 (x'L1 x + y'L0 y + 2 x'Lt y); v_n = V(ytilde1, ytilde0); v_a(x) = n^-2 x'L_a x;
# v_UB = (sqrt v_1(ytilde1) + sqrt v_0(ytilde0))^2; V_UB(x,y) the same at x, y. kappa_a = pi_a^-S - 1.
# Phi = standard normal CDF. R(k,n,b) = (2 pi)^-1/2 k b + 16 sqrt(n) k^(3/2) b^2 + 10 n k^2 b^3.
- alias: sec_3_1_E_T
  label: "Section 3.1"
  grade: matched
  back_translation: |
    For every p in [0,1], arm a in {0,1} and outcome unit i: E[I_{ai}] = pi_a^{G_i}.
    (For S_i empty both sides are 1.)
- alias: sec_3_1_ht_unbiased
  label: "Section 3.1"
  grade: matched
  back_translation: |
    For every 0 < p < 1 and all vectors y1, y0 in R^M: E[HT_1(y1) - HT_0(y0)] = tau.
    This is the Horvitz-Thompson difference, not the Hajek tauhat.
- alias: thm_3_1_finite
  label: "Theorem 3.1"
  grade: matched
  back_translation: |
    Let M be nonempty, 0 < p < 1, |y1_i| ≤ B and |y0_i| ≤ B for all i, G_i ≤ S for all i, every
    intervention unit's degree ≤ D (S, D natural numbers), and 0 < eps. Then
    Pr(|tauhat - tau| ≥ eps) ≤ (64 B^2/eps^2 + 4) (kappa_1 + kappa_0) S D / n.
- alias: thm_3_1
  label: "Theorem 3.1"
  grade: matched
  back_translation: |
    Take a sequence s = 0,1,2,... of finite experiments (N_s, M_s nonempty, graph S_s, outcomes
    y1_s, y0_s), a fixed p in (0,1), a constant B with |y1_{s,i}|, |y0_{s,i}| ≤ B, a fixed natural
    S with G_{s,i} ≤ S, and naturals D_s bounding every intervention degree at stage s with
    D_s / n_s → 0. Then for every 0 < eps, Pr_s(|tauhat_s - tau_s| ≥ eps) → 0.
    An intervention-unit-free outcome unit (S_i empty) is allowed with y1_i != y0_i; the paper's case y1_i = y0_i is included.
- alias: eq_2
  label: "Equation (2)"
  grade: matched
  back_translation: |
    For every 0 < p < 1 and arbitrary (not necessarily centred) x, y in R^M:
    Var(HT_1(x) - HT_0(y)) = n^-2 (x'L1 x + y'L0 y + 2 x'Lt y).
    At x = ytilde1, y = ytilde0 the right side is v_n by definition. Nothing is said about the
    variance or asymptotic variance of tauhat.
- alias: thm_3_2_substitute_linearization
  label: "Theorem 3.2"
  grade: substitute
  back_translation: |
    Let M be nonempty, 0 < p < 1, |y1_i|, |y0_i| ≤ B, G_i ≤ S, intervention degrees ≤ D, and
    0 < v_n. Put L = HT_1(ytilde1) - HT_0(ytilde0). Then for every real s,
    |Pr(L / sqrt(v_n) ≤ s) - Phi(s)| ≤ R(1 + S D, n, b),
    b = 2B (p^{-S} + (1-p)^{-S} + 2) / (n sqrt(v_n)).
- alias: thm_3_2_substitute_rate
  label: "Theorem 3.2"
  grade: substitute
  back_translation: |
    Let M be nonempty, 0 < p < 1, x, y arbitrary vectors with |x_i|, |y_i| ≤ B, G_i ≤ S,
    intervention degrees ≤ D, 0 < c, and the variance floor c (1 + S D) ≤ n V(x,y). Then for every s,
    |Pr((HT_1(x) - HT_0(y) - (mean x - mean y)) / sqrt(V(x,y)) ≤ s) - Phi(s)|
      ≤ C sqrt((1 + S D)/n),
    where K = B (p^{-S} + (1-p)^{-S} + 2) and
    C = (2 pi)^{-1/2} K / sqrt(c) + 16 K^2 / c + 10 K^3 / c^{3/2}.
- alias: thm_3_2_substitute_limit
  label: "Theorem 3.2"
  grade: substitute
  back_translation: |
    Take a sequence t of experiments (M_t nonempty) with vectors x_t, y_t bounded by B, fixed
    p in (0,1), fixed S with G_{t,i} ≤ S, degree bounds D_t, a constant 0 < c with
    c (1 + S D_t) ≤ n_t V_t(x_t,y_t) for EVERY t, and (1 + S D_t)/n_t → 0. Then
    sup over s of |Pr((HT_1(x_t) - HT_0(y_t) - (mean x_t - mean y_t)) / sqrt(V_t) ≤ s) - Phi(s)|
    tends to 0 (stated as: for all 0 < eps, eventually in t, for all s, the difference is ≤ eps).
    The potential outcomes stored in the experiment are not used; x_t, y_t are separate inputs.
- alias: example_4
  label: "Example 4"
  grade: repair
  back_translation: |
    Unit randomization: N = M and S_i = {i}. For 0 < p < 1 and arbitrary x, y in R^M:
    V(x,y) = p (1-p) sum_i (x_i/p + y_i/(1-p))^2 / n^2.
- alias: example_4_counterexample
  label: "Example 4"
  grade: counterexample
  back_translation: |
    Take two units, S_i = {i}, p = 1/2, y = (1,-1). Then (1) v_n at y1 = y0 = y equals 2;
    (2) Var(HT_1(ytilde) - HT_0(ytilde)) = 2; (3) the expression
    p (1-p) sum_i (ytilde_i/p - ytilde_i/(1-p))^2 / n^2 equals 0.
- alias: example_5
  label: "Example 5"
  grade: repair
  back_translation: |
    Cluster randomization: a map c from M to a finite set K of intervention units, S_i = {c(i)}
    (empty clusters allowed). Let X_k = sum of x_i over i with c(i) = k, Y_k likewise. For
    0 < p < 1 and arbitrary x, y:
    V(x,y) = p (1-p) sum_k (X_k/p + Y_k/(1-p))^2 / n^2.
- alias: example_5_printed_sub
  label: "Example 5"
  grade: side result
  back_translation: |
    Same cluster setting, 0 < p < 1, arbitrary x, y:
    p (1-p) sum_k (X_k/p - Y_k/(1-p))^2 / n^2  -  V(x,y)  =  -4 sum_k X_k Y_k / n^2.
- alias: thm_3_3_a
  label: "Theorem 3.3(a)"
  grade: matched
  back_translation: |
    Let M be nonempty, 0 < p < 1, any y1, y0. Then v_n ≤ v_UB, and v_UB = v_n if and only if
    ytilde1' Lt ytilde0 = sqrt(ytilde1' L1 ytilde1) sqrt(ytilde0' L0 ytilde0).
- alias: thm_3_3_a_gap
  label: "Theorem 3.3(a)"
  grade: side result
  back_translation: |
    Let M be nonempty, 0 < p < 1, x, y arbitrary. Then
    V_UB(x,y) - V(x,y) = 2 (sqrt(x'L1 x) sqrt(y'L0 y) - x'Lt y) / n^2.
- alias: thm_3_3_b_counterexample
  label: "Theorem 3.3(b)"
  grade: counterexample
  back_translation: |
    For s = 0,1,2,... let n = s+2, N = M = {0,...,n-1}, S_i = {i}, y1 = y0 = (1,-1,0,...,0), p = 1/2.
    Then (1) an isolated outcome unit has y1_i = y0_i, the outcomes are bounded, G_i is bounded, there
    are D_s bounding the intervention degrees with D_s/n_s -> 0, each intervention unit shares an
    outcome unit with at most a constant number of others, and |N| -> infinity; (2) v_n > 0 for all s;
    (3) for all s, Pr(vhat_UB / v_UB = 1/2) >= 1/4, where vhat_UB = (sqrt vhat_1 + sqrt vhat_0)^2 has
    residuals about the Hajek means (sqrt of a negative number read as 0); (4) it is not true that
    Pr(|vhat_UB / v_UB - 1| >= eps) -> 0 for every eps > 0.
- alias: thm_3_3_b_core
  label: "Theorem 3.3(b)"
  grade: side result
  back_translation: |
    For 0 < p < 1, arm a and any FIXED (non-random) vector e:
    E[ n^-2 sum_{i,j} I_{ai} I_{aj} e_i e_j (L_a)_{ij} / pi_a^{|S_i u S_j|} ] = n^-2 e'L_a e.
- alias: thm_3_3_conservative
  label: "Theorem 3.3(b)"
  grade: side result
  back_translation: |
    Define the oracle estimator W = 2 (q_1(ytilde1) + q_0(ytilde0)), where q_a(e) is the weighted
    quadratic form of thm_3_3_b_core and ytilde uses the true means. For M nonempty and 0 < p < 1:
    E[W] - v_n = (sqrt v_1(ytilde1) - sqrt v_0(ytilde0))^2 + (v_UB - v_n), and v_UB ≤ E[W].
- alias: sec_3_4_vhatUB
  label: "Section 3.4, nonnegativity of v̂₁"
  grade: regularity
  back_translation: |
    The definition vhat_UB(z) = (sqrt vhat_1(z) + sqrt vhat_0(z))^2, where vhat_a(z) =
    n^-2 sum_{i,j} I_{ai} I_{aj} (y_i - mu_a(y))(y_j - mu_a(y)) (L_a)_{ij} / pi_a^{|S_i u S_j|} and y is the
    arm's outcome vector. It is the paper's estimator wherever both square roots are defined; the
    square root of a negative number is read as 0, and mu_a(y) as 0 when no unit is in arm a.
- alias: sec_3_4_vhat_neg
  label: "Section 3.4, nonnegativity of v̂₁"
  grade: side result
  back_translation: |
    On the graph with 3 intervention and 3 outcome units, S_0 = {0}, S_1 = {1,2}, S_2 = {0,1,2},
    with p = 1/2 and y1 = (0,0,1): let vhat1 = q_1(e) with e_i = y1_i - mu_1(y1) (residuals about
    the Hajek mean, at the realized z). Then Pr(vhat1 < 0) ≥ 1/8.
- alias: sec_3_4_lamT_not_psd
  label: "Section 3.4, Λ_τ not PSD"
  grade: matched
  back_translation: |
    For the graph S_0 = {0}, S_1 = {0,1}, S_2 = {1} (two intervention units) and x = (1,-1,1):
    x' Lt x = -1.
- alias: example_4_continued
  label: "Example 4 (continued)"
  grade: counterexample
  back_translation: |
    Two units, S_i = {i}, p = 1/2, y1 = (1,-1), y0 = 0. Then
    (1) ytilde1' Lt ytilde0 = sqrt(ytilde1' L1 ytilde1) sqrt(ytilde0' L0 ytilde0) (both sides 0);
    (2) v_UB = v_n; (3) there is no 0 < zeta with ytilde1_i = zeta ytilde0_i for all i.
    Only the failure of the printed equivalence is stated; no corrected equivalence is proved.
- alias: prop_4_1_finite
  label: "Proposition 4.1"
  grade: weaker
  back_translation: |
    Let M be nonempty, 0 < p < 1, X an M x iota matrix (iota finite) with every column summing to 0,
    beta1, beta0 fixed vectors, and |y1 - X beta1|_i ≤ B, |y0 - X beta0|_i ≤ B, G_i ≤ S,
    intervention degrees ≤ D, 0 < eps. With tauhat(beta) = tauhat computed from the outcomes
    y1 - X beta1, y0 - X beta0:
    Pr(|tauhat(beta) - tau| ≥ eps) ≤ (64 B^2/eps^2 + 4)(kappa_1 + kappa_0) S D / n.
- alias: prop_4_1
  label: "Proposition 4.1"
  grade: weaker
  back_translation: |
    Sequence of experiments as in thm_3_1, with column-centred X_s (fixed number of columns), fixed
    beta1, beta0, adjusted outcomes uniformly bounded, G uniformly bounded by S, degree bounds D_s
    with D_s/n_s → 0, fixed p in (0,1). Then for all 0 < eps,
    Pr_s(|tauhat_s(beta1,beta0) - tau_s| ≥ eps) → 0.
- alias: prop_4_1_var
  label: "Proposition 4.1"
  grade: side result
  back_translation: |
    For 0 < p < 1, any matrix X, beta1, beta0, y1, y0:
    Var(HT_1(ytilde1 - X beta1) - HT_0(ytilde0 - X beta0)) = V(ytilde1 - X beta1, ytilde0 - X beta0),
    the right side being the definition of v_n(beta1, beta0).
- alias: lemma_4_1
  label: "Lemma 4.1"
  grade: matched
  back_translation: |
    Define L(beta1,beta0) = v_n - V(ytilde1 - X beta1, ytilde0 - X beta0),
    Omega = [[X'L1 X, X'Lt X], [X'Lt X, X'L0 X]],
    c = (X'(L1 ytilde1 + Lt ytilde0), X'(L0 ytilde0 + Lt ytilde1)), beta = (beta1,beta0).
    Then for every real p and all X, y1, y0, beta: L(beta1,beta0) = (-beta' Omega beta + 2 c'beta)/n^2.
- alias: sec_4_1_omega_psd
  label: "Section 4.1, Ω PSD and optimum"
  grade: matched
  back_translation: |
    For M nonempty, 0 < p < 1 and any X: Omega (as in lemma_4_1) is symmetric positive semidefinite.
- alias: sec_4_1_optimum
  label: "Section 4.1, Ω PSD and optimum"
  grade: matched
  back_translation: |
    For M nonempty, 0 < p < 1, any X, y1, y0, let bt = Omega^+ c with Omega^+ the Moore-Penrose inverse.
    Then L(beta) ≤ L(bt) for all beta; L(0,0) = 0; 0 ≤ L(bt); V(ytilde1 - X bt1, ytilde0 - X bt0) ≤ v_n;
    and if Omega is invertible, every maximizer of L equals bt. Nothing is said about Lin's estimator,
    which the passage mentions with a citation.
- alias: sec_4_1_solvable
  label: "Section 4.1, existence of solutions"
  grade: matched
  back_translation: |
    For M nonempty, 0 < p < 1, any X, y1, y0: there is bt = (bt1,bt0) with Omega bt = c and
    L(beta) ≤ L(bt) for all beta.
- alias: thm_4_1_counterexample
  label: "Theorem 4.1"
  grade: counterexample
  back_translation: |
    For s = 0,1,2,... let t = s+2 and p = 1/2. There are t^3 intervention units: six have t^2 outcome
    units each and the others have one each, and every outcome unit has one intervention unit. On the
    outcome units of the six, y1 = (1,1,-1,-1,0,0), y0 = (0,0,0,0,1,-1) and the single covariate is
    x = (1,-1,0,0,0,0); all three are 0 elsewhere. Let bt = Omega^+ c and bh = Omega^+ chat, with chat as in
    thm_4_1_core but with residuals y_a - mu_a(y_a) about the Hajek means. Then:
    (1) conditions (1) of thm_3_3_b_counterexample hold; (2) x is centred and |x_i| ≤ 1;
    (3) with W_a = (ytilde_a, x), the matrices m^-(4/3) W_1'L1 W_1, m^-(4/3) W_0'L0 W_0 and
    m^-(4/3) W_1'Lt W_0 converge, the first two limits have a positive outcome entry and a positive
    definite covariate block; (4) v_n(bt) > 0;
    (5) for all s, with probability at least 1/64, both |tauhat(bh) - tauhat(bt)| / sqrt(v_n(bt)) ≥ 4/5
    and vhat_UB(bh) ≤ (9/10) v_n(bt), the residuals of vhat_UB(bh) being y_a - mu_a(y_a) - x bh_a;
    (6) (tauhat(bh) - tauhat(bt)) / sqrt(v_n(bt)) does not converge to 0 in probability;
    (7) vhat_UB(bh) / v_UB(bt) does not converge to 1 in probability.
    Part (b) of the theorem is not addressed: m^(1/2+1/3) / t^4 does not tend to infinity.
- alias: thm_4_1_core
  label: "Theorem 4.1"
  grade: side result
  back_translation: |
    Let Q_a(K,x,e) = sum_{i,j} I_{ai} I_{aj} x_i K_{ij} e_j / pi_a^{|S_i u S_j|}. For column l of X,
    set chat_{1,l} = Q_1(L1, X_l, ytilde1) + Q_0(Lt, X_l, ytilde0) and
    chat_{0,l} = Q_1(Lt, X_l, ytilde1) + Q_0(L0, X_l, ytilde0). For 0 < p < 1 and every component:
    E[chat] = c.
    The residuals are y1 - mean(y1) and y0 - mean(y0), not the paper's y - muhat_a in betahat.
- alias: remark_4_2
  label: "Remark 4.2"
  grade: repair
  back_translation: |
    Let M be nonempty, every S_i nonempty, p any real, y any vector (read as observed outcomes),
    z any assignment. Let w_i = T_i/p^{G_i} + C_i/(1-p)^{G_i}, and define
    W = (sum T_i w_i y_i)/(sum T_i w_i) - (sum (1-T_i) w_i y_i)/(sum (1-T_i) w_i).
    Then W = mu_1(y) - mu_0(y).
    That W is the least squares slope is the separate alias remark_4_2_wls.
- alias: remark_4_2_wls
  label: "Remark 4.2"
  grade: side result
  back_translation: |
    With 0 < p < 1, w_i and W as in remark_4_2, any y and z, sum T_i w_i != 0 and
    sum (1-T_i) w_i != 0: some a makes (a, W) a minimizer over (a,b) of
    sum_i w_i (y_i - a - b T_i)^2, and every minimizer (a,b) has b = W.
- alias: remark_4_2_counterexample
  label: "Remark 4.2"
  grade: counterexample
  back_translation: |
    With S_0 = empty, S_1 = {0}, S_2 = {1}, p = 1/2, z = (1,0), y = (1,0,0): W (as in remark_4_2)
    equals 1/2, and tauhat computed with y1 = y0 = y equals 0.
- alias: lemma_B_1
  label: "Lemma B.1"
  grade: matched
  back_translation: |
    For 0 < p < 1, arm a, vectors x, y with |x_i| ≤ A, |y_i| ≤ B, G_i ≤ S, intervention degrees
    ≤ D: |x' L_a y| ≤ n kappa_a A B S D.
- alias: lemma_B_2_mean
  label: "Lemma B.2"
  grade: weaker
  back_translation: |
    Under the hypotheses of lemma_B_1 with M nonempty (fixed x, y):
    |E[ n^-2 Q_a(L_a, x, y) ]| ≤ kappa_a A B S D / n, with Q_a as in thm_4_1_core.
- alias: eq_B_9
  label: "Equation (B.9)"
  grade: regularity
  back_translation: |
    For any real p, arm a, vector y and assignment z with HT_a(1)(z) != 0:
    mu_a(y) - mean(y) = HT_a(y - mean y) / HT_a(1).
    The hypothesis HT_a(1)(z) != 0 is the condition under which the paper's ratio is defined.
- alias: prop_C_1_a
  label: "Proposition C.1"
  grade: matched
  back_translation: |
    For M nonempty, 0 < p < 1 and each arm a, the M x M matrix with entries pi_a^{-|S_i n S_j|} is
    symmetric positive semidefinite.
- alias: prop_C_1_b
  label: "Proposition C.1"
  grade: matched
  back_translation: |
    For M nonempty and 0 < p < 1, the block matrix [[L1, Lt], [Lt, L0]] is symmetric positive
    semidefinite.
```

## Proof sketches

```yaml
- label: "Section 3.1"
  sketch: |
    `E_allA` reads E T_i and E C_i off the probability that every coin in the neighbourhood lands
    one way (`PSIM.Pr_all`). Dividing by that probability makes each weighted indicator have mean
    one (`E_ipw`), so by linearity each Horvitz–Thompson mean has expectation equal to the
    population mean (`E_ht`), and `E_ht_sub` subtracts the two arms.
- label: "Theorem 3.1"
  sketch: |
    The variance of a Horvitz–Thompson mean is a double sum over pairs (`Var_ht`), and at most SD
    outcome units overlap any one unit, giving a bound of order SD/n (`abs_qf_lam_le`,
    `var_ht_le`). By `muHat_sub_mean` the Hájek error is the HT mean of the centred outcomes over
    the HT mean of one, so it is small unless the numerator or the denominator is far from its
    mean; Chebyshev bounds both (`pr_muHat_le`). A union bound over the arms gives the finite
    inequality, and a squeeze with D/n tending to zero gives convergence in probability
    (`tendstoInProb_tauHat`).
- label: "Equation (2)"
  sketch: |
    `E_allA_mul` gives the joint moments of the arm indicators, so the covariance of two weighted
    indicators is an entry of Λ₁ or Λ₀ within an arm and minus an entry of Λ_τ across arms
    (`Cov_ipw`). Bilinearity gives the covariance of two HT means (`Cov_ht`), and expanding the
    variance of their difference gives `Var_ht_sub`.
- label: "Theorem 3.2"
  sketch: |
    This is a substitute for the HT linearization, not the paper's theorem. The statistic is a
    sum over outcome units whose i-th term reads only the coins in the neighbourhood of i, so the
    terms form a dependency graph (`Saturation.blockDepGraph`) of degree at most 1 + SD
    (`depCount_le`). The Stein bound for such sums (`DepGraph.abs_map_depSum_Iic_sub_le`) gives
    the Kolmogorov bound, a variance floor turns it into a √((1 + SD)/n) rate
    (`ht_kolmogorov_rate`), and the rate tends to zero along a sequence (`ht_clt`). The paper uses
    a martingale CLT for random polynomials and then Slutsky's theorem for the Hájek ratio.
- label: "Example 4"
  sketch: |
    Unit randomization is cluster randomization with the identity cluster map, so `vQ_unit_eq`
    specializes `vQ_clusterS_eq` and each cluster total is a single value. The result has a plus
    sign where the paper prints a minus. On two units with p = 1/2 and both outcome vectors equal
    to (1, −1), the variance is 2 and the printed expression is 0
    (`printed_sign_counterexample`).
- label: "Example 5"
  sketch: |
    Two outcome units share the one intervention unit exactly when they are in the same cluster,
    so each of Λ₁, Λ₀ and Λ_τ is a constant on same-cluster pairs and zero elsewhere. Each
    quadratic form is then that constant times a sum of products of cluster totals (`qf_cluster`),
    and field algebra completes the square with a plus sign (`vQ_clusterS_eq`). The printed minus
    form differs from it by −4n⁻² times the sum over clusters of the products of the two totals
    (`printedVQ_sub_vQ`).
- label: "Theorem 3.3(a)"
  sketch: |
    Λ_τ need not be positive semidefinite, so Cauchy–Schwarz is applied to the covariance of the
    two HT means, which is minus the Λ_τ form over n² (`Cov_ht_tf`, `abs_qf_lamT_le`). The gap
    between the bound and v_n is then exactly 2n⁻² times the difference between the product of the
    square roots and the cross form (`vUBQ_sub_vQ`), which is nonnegative and vanishes exactly
    under condition (4) (`vQ_le_vUBQ`).
- label: "Theorem 3.3(b)"
  sketch: |
    The counterexample is unit randomization with p = 1/2 and Y(1) = Y(0) = (1, −1, 0, …, 0). The
    design is a cluster design, so the Hájek means and the weighted forms reduce to sums over
    intervention units (`muHat_cluster`, `vhatO_cluster`). If the first two units are both treated,
    both Hájek means are 0, the treated term is 4/n² and the control term is 0 (`pairExp_vhatUB`),
    while the bound is 8/n² (`pairExp_vUB`), so the ratio is 1/2. That event has probability 1/4 for
    every n (`half_pow_le_pr`), so the ratio cannot converge to 1
    (`not_tendstoInProb_vhatUB_div_vUB`). The printed proof divides an error of order o_P(D/n) by v₁,
    which needs v₁ to be of order D/n; the statement does not assume it. `E_vhatO` and
    `E_vhatCons_ge` are side results about residuals centred at the true means.
- label: "Section 3.4, nonnegativity of v̂₁"
  sketch: |
    The main alias is the definition of the estimator (`vhatUB`). On a graph with three intervention
    and three outcome units and all units treated, the Hájek mean is 4/7 (`muHat_witness`) and direct
    computation gives a first variance term of −40/441 (`vhat_neg`). The all-treated assignment has
    probability 1/8, so that term is negative with at least that probability (`pr_vhat_neg`).
- label: "Section 3.4, Λ_τ not PSD"
  sketch: |
    On the path with neighbourhoods {0}, {0, 1} and {1}, the two end units do not overlap. The
    quadratic form at (1, −1, 1) is −1 by direct expansion (`lamT_not_psd`).
- label: "Example 4 (continued)"
  sketch: |
    Take two units, p = 1/2, centred treated outcomes (1, −1) and centred control outcomes zero.
    Both sides of condition (4) are zero, so Theorem 3.3(a) gives equality of the bound and v_n,
    yet no positive multiple of the zero vector equals (1, −1)
    (`proportional_degenerate_counterexample`). The printed equivalence with a positive constant
    fails in this degenerate case; the nonnegative-proportionality repair is not proved in Lean.
- label: "Proposition 4.1"
  sketch: |
    Centred covariates leave the estimand unchanged when the outcomes are replaced by the adjusted
    outcomes (`tau_pseudo`), so consistency is Theorem 3.1 applied to them
    (`pr_abs_tauHatAdj_sub_tau_ge_le`, `tendstoInProb_tauHatAdj`). The variance formula is
    `Var_ht_sub` at the adjusted centred vectors (`var_adj_lin`). The normal limit is not
    formalized.
- label: "Lemma 4.1"
  sketch: |
    Expand the quadratic form at the adjusted vectors by bilinearity, use the symmetry of Λ₁, Λ₀
    and Λ_τ to merge the cross terms, and identify the quadratic part with the block matrix
    (`omega_quad`) and the linear part with the coefficient vector (`cvec_dot`). The identity is
    `gain_eq_quadratic`.
- label: "Section 4.1, Ω PSD and optimum"
  sketch: |
    The quadratic form of the block matrix is n² times a variance of HT means of the fitted
    covariate values, through `lamBlock_quad` and Proposition C.1(b), so it is positive
    semidefinite (`omega_posSemidef`). The Moore–Penrose coefficients solve the first-order
    condition (`omega_mulVec_betaTilde`). Completing the square (`quad_max`) shows that a solution
    maximizes the gain, and the gain at zero is zero, so the adjusted variance is at most v_n
    (`normal_eq_max`, `betaTilde_optimal`). If the matrix is invertible, two maximizers differ by a
    vector with zero quadratic form, hence in the kernel, hence zero.
- label: "Section 4.1, existence of solutions"
  sketch: |
    If a vector is in the kernel of the block matrix, the HT statistic built from its fitted
    values has zero variance, so by Cauchy–Schwarz its covariance with the unadjusted HT statistic,
    which is the linear coefficient paired with the vector over n², is zero (`cvec_orth_ker`). A real
    symmetric matrix has a Moore–Penrose inverse by the spectral theorem
    (`isMoorePenrose_moorePenrose_of_isHermitian`). The residual c − ΩΩ†c is in the kernel, so it is
    orthogonal to c and to the range of Ω, hence to itself, hence zero (`omega_mulVec_betaTilde`,
    `exists_omega_mulVec_eq_cvec`). The paper argues from positive semidefiniteness alone, which does
    not suffice.
- label: "Theorem 4.1"
  sketch: |
    The counterexample to (a) and (c) is a cluster design with p = 1/2 and t³ clusters, six of size t²
    that carry the outcomes and the covariate. All forms reduce to sums over clusters
    (`qf_same_cluster`, `ipwQuad_cluster`), so the scaled matrices of Assumption 6 are constant
    (`heavy_limitValues`), Ω_{n,xx} is a constant 2 × 2 matrix with an explicit pseudoinverse
    (`omega_heavy`, `moorePenrose_const`), and the oracle coefficients are 0 (`betaTilde_heavy`). On one
    assignment of the six clusters, of probability 1/64, both Hájek means vanish and the estimated
    coefficients are exactly 1/2 (`betaHat_heavy`). The estimator then moves by at least 4/5 of a
    standard deviation, by the arithmetic–harmonic mean inequality for the arm sizes, and the variance
    estimate is at most 9/10 of the true variance (`heavy_event`). The printed proof needs ĉ/m^{1+δ} to
    concentrate, which fails when a few clusters dominate and holds under the rate condition that only
    part (b) states. Part (b) fails for another reason, a rank drop in the limit of Ω_{n,xx}, not in Lean
    (finding 8). `E_chat` is a side result about residuals centred at the true means.
- label: "Remark 4.2"
  sketch: |
    The coefficient is defined as the difference of the two weighted group means, and
    `wlsCoef_isLeastSquares` shows it is the slope of every weighted least squares fit: the criterion
    equals a constant plus the two group weights times squared distances from the group means. When
    every outcome unit has a neighbour, T_i and C_i are never both one, so the treated group weights
    reduce to the treated HT weights and the control group weights to the control HT weights
    (`wlsCoef_eq_tauHat`). With one isolated unit, which is in both arms, the coefficient is 1/2 while
    the Hájek estimator is 0 (`wlsCoef_isolated_counterexample`).
- label: "Lemma B.1"
  sketch: |
    Each entry of Λ_a lies between 0 and π_a^(−S) − 1 and vanishes unless the two neighbourhoods
    overlap (`lam_bounds`). A unit overlaps at most SD units (`card_overlap_le`), so each row of
    the double sum is bounded, and summing the n rows gives `abs_qf_lam_le`.
- label: "Lemma B.2"
  sketch: |
    Only the mean bound is proved. Unbiasedness of the weighted bilinear form (`E_ipwQuad`)
    reduces the expectation to the deterministic form, which Lemma B.1 bounds
    (`abs_E_ipwQuad_le`).
- label: "Equation (B.9)"
  sketch: |
    The HT mean is linear, so the HT mean of the centred outcomes is the HT mean of the outcomes
    minus the population mean times the HT mean of one (`ht_linear`). Dividing by the latter,
    assumed nonzero, gives `muHat_sub_mean`.
- label: "Proposition C.1"
  sketch: |
    Part (a) writes the power matrix as Λ_a plus the all-ones matrix; Λ_a is positive semidefinite
    because its form is n² times the variance of an HT mean (`qf_lam_nonneg`). Part (b) writes the
    block form as n² times the variance of the difference of the two HT means (`lamBlock_quad`,
    `Var_ht_sub`). The paper instead uses a binomial expansion into Gram matrices and an
    arithmetic–geometric mean bound.
```

## Review

Re-derivation (2026-12-21; report
`~/data/experiment-lib/logs/jrn-714/batch-2/lu-rederivation.md`): reproduced the main results from the
LaTeX before reading the findings, confirmed findings 1 to 7, and found the failures of Theorems 3.3(b)
and 4.1. The heavy-cluster witness for Theorem 4.1 in Lean is a variant of the reviewer's, chosen so
that the bad event has exact values. The lead checked the witnesses by hand and the rank-drop one with
separate code. Back-translation: `lu-backtranslation.md` and `lu-grades-report.md` in the same folder.

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.LuShiFangZhangDing.Paper` succeeds. No full
  `lake build` was run for the 2026-12-21 changes, which touch only this folder.
- `scripts/axcheck.sh LuShiFangZhangDing`: every alias uses only `propext`, `Classical.choice` and
  `Quot.sound`, and none is flagged vacuous.
- `uv run -q --with pytest --with pytest-xdist --with scipy --with numpy --with mpmath pytest
  tests/test_exact_lu.py -q -n 2`: 231 passed.

## Licence

CC BY-NC-SA 4.0. Not eligible for formal-papers, which needs CC BY or CC0.
