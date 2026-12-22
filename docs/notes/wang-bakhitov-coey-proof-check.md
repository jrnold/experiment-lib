# Proof check: Wang, Bakhitov & Coey, "Experimentation on Endogenous Graphs" (arXiv:2410.09267)

Lean: `ExperimentLib/Papers/WangBakhitovCoey/` (namespace
`ExperimentLib.WangBakhitovCoey`; the index is `ExperimentLib.WangBakhitovCoey.Paper`).
It has no `sorry`. The axiom check on the 49 `Paper.lean` aliases allows only `propext`,
`Classical.choice` and `Quot.sound`. The existing
`ExperimentLib.Papers.WangBakhitovCoey.+` glob in `lakefile.toml` builds it. Python mirror:
`tests/test_exact_wang_bakhitov_coey.py` (exact `Fraction` enumeration of Bernoulli designs on
random small endogenous graphs: Theorems 1 and 2 (i), Lemma 3, Remarks 1 and 3, the examples, the
test, the counterexamples and the witness). Linear: JRN-671.

Source: arXiv v2 (updated 2026-01-17; v1 2024-10-11), LaTeX source, arXiv non-exclusive
distribution licence 1.0, so the paper is ineligible for formal-papers. A copy and `SOURCE.md` are
in `~/data/experiment-lib/papers/2410.09267/`. Definitions 1–3, Remarks 1–3, Examples
1–3, Theorems 1–3 and Corollaries 1–2 have separate counters; Lemmas 1–4 are in Appendix B. The
numbered displays are (1) the TTE under the linear model, (2) `β̂`, (3) `Ŵ`, (4) `μ̂` (inside
Theorem 1), (5) the test statistic `μ̃`, (6) the unipartite estimator, and (7)–(16) steps of the
appendix proofs.

Read from: LaTeX source. This backfill read the LaTeX on 2026-12-21. The original check also read
the LaTeX source, as the Source line above records.

## Summary

The paper's main idea holds up. Under `r`-driven edges and an anchor instrument, the product
estimator `μ̂ = n⁻¹ ∑_a β̂_a Ŵ_a` is unbiased for the TTE, and the product step needs no sample
splitting: `z_a` reads only the instrument's randomization units `V_a`, and `Ŵ_a` is constant in
them (the anchor edges always exist and `c = 𝟙_G`), so the two factors separate exactly. Lean
proves this identity (`E_y_zeta_WHat`) and Theorem 1 for every finite instance.

What is wrong, most severe first. Unless a line says otherwise, it is proved in Lean.

1. **§3, the exogeneity test's power (major).** The test rejects when the binomial log likelihood
   `W` is large. In the paper's own example (edges form iff the randomization unit is treated) with
   `p ≤ 1/2`, the observed `W` is the smallest value it can take, so the test never rejects,
   whatever `α < 1` and the size of the graph. The paper says the test has power there. The printed
   test is still valid: its size is at most `α`. The repair is to look at both tails. Looking only
   at the lower tail isn't enough: in the paper's second example with `p = 1/4`, `W` is too large
   (exact computation).
2. **Theorem 1, Corollary 1 (minor).** Conditions (e) and (f) are meant to make `Cov(x_a, z_a)`
   nonzero, but `Cov(x_a, z_a) = p(1 − p) ∑_r w_ar u_ar` can vanish when `w` or `u` has mixed signs.
   Then `β̂` is undefined. This happens even with the paper's default `w = (1/2, 1/2)` if
   `u = (1, −1)`, which Theorem 1 allows. Nonnegative `w` and `u` are unaffected. The fix is
   `∑_r w_ar u_ar ≠ 0` for every `a`.
3. **Theorem 2, Lemma 3 (minor).** Condition (c) bounds `|w_ar|`; the proof needs the bound on
   `w_ar`. As printed, Lemma 3's bound fails at an instance where the estimator is defined, and
   `Var μ̂` can grow with `n_a` (exact computation). With the signed (c), Lean proves (i) as an
   explicit variance bound and (ii) as a finite Kolmogorov bound (Rinott) and a CLT along
   sequences, at the paper's rates `d_𝒜³ d_𝓡/n_a` and `d_𝒜¹⁰ d_𝓡⁴/n_a`.
4. **Theorem 3 (minor).** "Reject if `|μ̃| ≥ c_α`" can have size 1, because the null law has atoms.
   With `>` for `≥`, or with the randomization p-value, the test is valid.
5. **Remark 3 (minor)** needs `r`-driven edges. **Example 3 (minor):** all four case values are
   wrong, and the expectation is `y₂/2`, not `y₂/16`. **Example 2 (nit)** drops a factor `1/2`.
6. **Corollary 2 (minor, by hand)** has hypotheses that contradict Remark 2's self-loop convention,
   and inherits point 3.
7. **§5's variance proxy (remark, by hand and exact computation)** can be too small: in one simple
   design the nominal 95% interval covers 76% of the time in the limit.

Not formalized: Theorem 3's power claim (true with the signed (c), by a hand derivation),
Corollary 2, Appendix A's variance estimator and the simulations.

## Paper outline

Backfilled on 2026-12-21, after the Lean was written, from the LaTeX alone. Each statement is
copied by line range (the comment under each label), with TeX comment lines dropped.

```yaml
estimand: "mu = (1/n_a) sum_a [Y_a(1) - Y_a(0)], the total treatment effect"
settings:
  graphs:
    random: "the assignment vector T only"
    fixed: "potential outcomes Y_a and edge potential outcomes E_ar, as functions of T"
    law: "any assignment; no law is needed"
    results: ["§2 setup", "Definition 1", "Definition 2", "Remark 1", "Remark 2", "Remark 3", "§3 edge formation models", "Definition 3", "§4.1 linear model", "Eq. (1)", "§4.3 neighbor sets", "§6 unipartite model"]
  bernoulli:
    random: "T only"
    fixed: "Y_a, E_ar, and the weights w, u, c"
    law: "independent Bernoulli(p) treatments"
    results: ["§2 HT estimator", "§2 ERL = HT", "Eq. (2)", "Eq. (3)", "Lemma 2", "Theorem 1", "Corollary 1", "Eq. (5)", "Theorem 3 (null law)"]
  examples:
    random: "T only"
    fixed: "outcomes, constant in T, and the stated edge rules"
    law: "independent Bernoulli(1/2)"
    results: ["Example 1", "Example 2", "Example 3"]
  pairwise:
    random: "T only"
    fixed: "the functions s_ar and v_ar"
    law: "pairwise independent treatments with marginal probability p"
    results: ["Lemma 1"]
  design_test:
    random: "T only"
    fixed: "the graph, under H_0 (edges do not depend on T)"
    law: "the experiment design"
    results: ["§3 exogeneity test"]
  endogenous_test:
    random: "T only"
    fixed: "edge potential outcomes that depend on T (H_0 fails)"
    law: "the experiment design; independent Bernoulli(p) in the statistic"
    results: ["§3 exogeneity test (power)"]
  sequence:
    random: "T only, in each experiment of the sequence"
    fixed: "a sequence of finite experiments with growing n_a, p, W_l, W_h and M constants"
    law: "independent Bernoulli(p)"
    results: ["Lemma 3", "Theorem 2", "Theorem 3", "Theorem 3 (power)", "Corollary 2"]
  dependency:
    random: "the variables a_i"
    fixed: "n"
    law: "mean-zero variables with finite fourth moments and dependency degree D"
    results: ["Lemma 4"]
  strong_null:
    random: "T only"
    fixed: "y, e^pre and e^post, independent of T"
    law: "the experiment design"
    results: ["Appendix A"]
results:
  - label: "§2 setup"
    # arxiv.tex 208-208; arxiv.tex 222-222
    kind: "definition"
    source: "own"
    statement: |2-
      There are $n_a$ analysis units $a \in \mathcal{A}$ and $n_r$ randomization units $r \in \mathcal{R}$. The treatment assignment random vector is denoted by $\mathbf{T} = (T_1,T_2,\ldots,T_{n_r})$. For each analysis unit $a$, the potential outcome function $Y_a:\{0,1\}^{n_r}  \to \mathbb{R}$ maps treatment assignment vectors to outcomes. Throughout, the object of interest is the total treatment effect (TTE), $\mu = \frac{1}{n_a}\sum_a [Y_a(\mathbf{1}) -  Y_a(\mathbf{0})]$. All randomness comes from treatment assignment. In the usual bipartite experimentation setting, the graph is defined so that an edge exists between an analysis unit and a randomization unit if the potential outcomes of the analysis unit depend on the treatment of the randomization unit. The next definition formalizes this.
      Formally, potential outcomes for edges are a function of treatment assignments. Each pair $(a,r) \in \mathcal{A} \times \mathcal{R}$ has a corresponding edge potential outcome function $E_{ar}:\{0,1\}^{n_r} \to \{0,1\} $, i.e.\ specifying whether the corresponding edge exists as a function of the treatment assignment vector. Let $\mathcal{R}_a(\mathbf{T}) = \{r \in \mathcal{R}:E_{ar}(\mathbf{T}) = 1\}$ denote the randomization units $a$ is connected to under the treatment $\mathbf{T}$. We assume that as long as a treatment assignment does not change the randomization units that analysis unit $a$ is connected to and does not change the treatment assignments to those randomization units, it cannot change $a$'s outcome. This gives the definition of an endogenous bipartite interference graph.
    inherits: []
    depends_on: []
    readings: []
  - label: "Definition 1"
    # arxiv.tex 210-212
    kind: "definition"
    source: "own"
    statement: |2-
      \begin{defi} \label{def:bg}
      A bipartite interference graph is a triple $(\mathcal{A},\mathcal{R},E)$ of analysis units $\mathcal{A}$, randomization units $\mathcal{R}$, and an adjacency matrix $E$ with representative element $e_{ar} \in \{0,1\}$. For all $a \in \mathcal{A}$, potential outcomes satisfy $Y_a(\mathbf{T}) = Y_a(\mathbf{T'})$ for all $\mathbf{T},\mathbf{T'}$ with $T_r = T_r'$ for all $r \in \mathcal{R}$ such that $e_{ar} = 1$.
      \end{defi}
    inherits: []
    depends_on: ["§2 setup"]
    readings: []
  - label: "Definition 2"
    # arxiv.tex 224-226
    kind: "definition"
    source: "own"
    statement: |2-
      \begin{defi} \label{def:ebg}
      An endogenous bipartite interference graph is a triple $(\mathcal{A},\mathcal{R},E)$ of analysis units $\mathcal{A}$, randomization units $\mathcal{R}$, and an adjacency matrix $E$ with representative element $E_{ar} : \{0,1\}^{n_r} \rightarrow \{0,1\}$. For all $a \in \mathcal{A}$, potential outcomes satisfy $Y_a(\mathbf{T}) = Y_a(\mathbf{T'})$ for all $\mathbf{T},\mathbf{T'}$ with $\mathcal{R}_a(\mathbf{T}) = \mathcal{R}_a(\mathbf{T'})$ and $T_r = T_r'$ for $r \in \mathcal{R}_a(\mathbf{T})$.
      \end{defi}
    inherits: []
    depends_on: ["§2 setup"]
    readings: []
  - label: "Remark 1"
    # arxiv.tex 230-232
    kind: "result"
    source: "own"
    statement: |2-
      \begin{remark}
      Definition~\ref{def:ebg} generalizes Definition~\ref{def:bg}, with the latter corresponding to the special case of the former where $\mathcal{R}_a(\mathbf{T})$ is constant.
      \end{remark}
    inherits: []
    depends_on: ["Definition 1", "Definition 2"]
    readings:
      - choice: "what \"constant\" means"
        reading: "R_a(T) is the same for every T, that is, no E_ar depends on T"
        evidence: "Definition 1 asks for an adjacency matrix invariant to T"
  - label: "Remark 2"
    # arxiv.tex 234-236
    kind: "definition"
    source: "own"
    statement: |2-
      \begin{remark}
      Definition~\ref{def:ebg} also encompasses the case of endogenous unipartite experimentation, which is the special case of $\mathcal{A} = \mathcal{R}$. In this case, we typically assume $E_{aa} = 1$ for all $a$, so that each unit's treatment assignment is allowed to affect itself. The interference graph is allowed to be directed, in the sense that $E_{aa'}$ need not necessarily equal $E_{a'a}$ for $a \ne a'$.
      \end{remark}
    inherits: []
    depends_on: ["Definition 2"]
    readings: []
  - label: "Remark 3"
    # arxiv.tex 238-240
    kind: "result"
    source: "own"
    statement: |2-
      \begin{remark}
      Given any endogenous bipartite interference graph $(\mathcal{A},\mathcal{R},E)$, it is always possible to find \emph{some} (exogenous) bipartite interference graph $(\mathcal{A},\mathcal{R},E')$ consistent with $(\mathcal{A},\mathcal{R},E)$. Trivially, we can take $E'$ to be the fully connected bipartite graph $\mathcal{A} \times \mathcal{R}$. Somewhat less trivially, we can define $E'$ as the set of edges $(a,r)$ such that there exists a treatment realization $\mathbf{T}$ satisfying $E_{ar}(\mathbf{T}) = 1$. In principle, conventional methods for causal inference on networks could be applied on the graph $(\mathcal{A},\mathcal{R},E')$. This observation is of limited value to practitioners, if $E'$ is unobserved and they only observe a particular, treatment-dependent realization $E(\mathbf{T})$ of endogenous edges.
      \end{remark}
    inherits: []
    depends_on: ["Definition 1", "Definition 2"]
    readings: []
  - label: "§2 HT estimator"
    # arxiv.tex 252-258
    kind: "definition"
    source: "own"
    statement: |2-
      Treating the realized graph $E(\mathbf{T})$ observed in the setting of Definition \ref{def:ebg} as fixed can bias otherwise unbiased estimators, including the Horvitz-Thompson (HT) inverse propensity weighted estimator (\citet{horvitz1952generalization}). We assume that treatment assignments are independent Bernoulli random variables with probability $p$. The HT estimator of the TTE is

      \begin{align*}
          \hat{\mu}_\text{HT} &= \frac{1}{n_a} \sum_{a = 1}^{n_a} y_a \left[ \frac{\prod_{r \in \mathcal{R}_a(\mathbf{T})} T_r }{p^{|\mathcal{R}_a(\mathbf{T})|}} - \frac{\prod_{r \in \mathcal{R}_a(\mathbf{T})} (1 - T_r) }{(1 - p)^{|\mathcal{R}_a(\mathbf{T})|}} \right],
      \end{align*}
      where the term in the square brackets is defined to be zero if $\mathcal{R}_a(\mathbf{T}) = \emptyset$.
      The first term simply sums up outcomes $y_a$ for the ``fully treated'' analysis units, i.e.\ those units $a$ such that all their corresponding randomization units are treated ($\prod_{r \in \mathcal{R}_a(\mathbf{T})} T_r = 1$), and rescales by the factor $p^{-|\mathcal{R}_a(\mathbf{T})|}$ to account for the probability of that event. This gives the estimate of the average outcomes under $\mathbf{T} = \mathbf{1}$, and analogously the second term gives the estimate of average outcomes under $\mathbf{T} = \mathbf{0}$. By standard arguments \cite{aronow2017estimating}, this is an unbiased estimate of the TTE under graph exogeneity, where $\mathcal{R}_a(\mathbf{T})$ does not vary with $\mathbf{T}$.
    inherits: []
    depends_on: ["§2 setup", "Definition 2"]
    readings: []
  - label: "§2 ERL = HT"
    # arxiv.tex 260-260
    kind: "result"
    source: "own"
    statement: |2-
      Under graph endogeneity, this unbiasedness property no longer holds. We illustrate mechanisms by which bias can arise in the following minimal examples. There is a single randomization unit in each, implying the HT estimator and the exposure reweighted linear (ERL) estimator of \citet{harshaw2021design} are identical, so these examples also demonstrate bias in the ERL estimator.
    inherits: []
    depends_on: ["§2 HT estimator"]
    readings:
      - choice: "which ERL estimator, and what it is with no edge"
        reading: "ERL on the realized (post-treatment) graph, with the unit term set to 0 when R_a(T) is empty"
        evidence: "the sentence follows the HT display, which defines that term as zero; the ERL_post formula is in §5"
  - label: "Example 1"
    # arxiv.tex 262-264
    kind: "result"
    source: "own"
    statement: |2-
      \begin{example}\label{exmp1}
      $\mathcal{R} = \{r_1\}$ and $\mathcal{A} = \{a_1\}$. Unit $r_1$ forms an edge with $a_1$ if and only if $T_1 = 1$. Outcomes for $a_1$ are $y\ne0$ regardless of the treatment assignment, and $T_1\sim\text{Bernoulli}(1/2)$. The HT estimator is $\frac{T_1 y}{1/2}$. This is $y$ in expectation, which is biased for the TTE of zero. In this example the number of edges varies with the treatment assignment, but that is not necessary for bias to exist, as the next example shows.
      \end{example}
    inherits: []
    depends_on: ["§2 HT estimator"]
    readings: []
  - label: "Example 2"
    # arxiv.tex 266-268
    kind: "result"
    source: "own"
    statement: |2-
      \begin{example}\label{exmp2}
      $\mathcal{R} = \{r_1\}$ and $\mathcal{A} = \{a_1, a_2\}$. Unit $r_1$ forms an edge with $a_1$ if $T_1 = 1$, and with $a_2$ otherwise. Outcomes for $a_1$ and $a_2$ are $y_1$ and $y_2$ regardless of the treatment assignment, and $T_1\sim\text{Bernoulli}(1/2)$. The HT estimator is $\frac{T_1 y_1}{1/2} - \frac{(1 - T_1) y_2}{1/2}$ which has expectation $y_1 - y_2$, and again is biased for the TTE of zero. In this example, edge formation induces correlation between treatment intensity and analysis unit potential outcomes, generating bias.
      \end{example}
    inherits: []
    depends_on: ["§2 HT estimator"]
    readings: []
  - label: "Example 3"
    # arxiv.tex 272-283
    kind: "result"
    source: "own"
    statement: |2-
      \begin{example}\label{exmp3}
      $\mathcal{R} = \mathcal{A} = \{a_1, a_2\}$. Outcomes for $a_1$ and $a_2$ are $y_1$ and $y_2$ regardless of treatment assignment, and $T_1$, $T_2$ are independent $\text{Bernoulli}(1/2)$ draws. A directed edge runs from $a_1$ to $a_2$ if and only if $T_1 = 1$. The HT estimator is
      \begin{align*}
      \hat{\mu}_\text{HT} = \begin{cases}
      -y_1 / 2 - y_2 / 2 &\text{if $T_1 = T_2 = 0$}\\
      -y_1 / 2 + y_2 / 2 &\text{if $T_1 = 0, T_2 = 1$}\\
      y_1 / 2 &\text{if $T_1 = 1, T_2 = 0$}\\
      y_1 / 2 + y_2 / 4 &\text{if $T_1 = T_2 = 1$},\\
      \end{cases}
      \end{align*}
      with expectation $y_2 / 16$, and is biased for the TTE of zero.
      \end{example}
    inherits: []
    depends_on: ["§2 HT estimator", "Remark 2"]
    readings:
      - choice: "whether each unit has a self-loop"
        reading: "E_aa = 1, so R_a1(T) contains a_1 and R_a2(T) contains a_2 (and a_1 when T_1 = 1)"
        evidence: "Remark 2 calls this typical; the printed value at T = (0, 0) has a term in y_1, which needs R_a1 nonempty"
  - label: "§3 edge formation models"
    # arxiv.tex 287-294
    kind: "assumption"
    source: "own"
    statement: |2-
      Just as estimating total treatment effects under exogenous interference requires imposing some additional structure on the interference mechanism \citep{basse2018limitations}, we will need to rule out arbitrary dependence of edges on treatment assignments. Let $S_{ar}$ be a subset of $\mathcal{R}$ satisfying $E_{ar}(\mathbf{T}) = E_{ar}(\mathbf{T'})$ for all $\mathbf{T}, \mathbf{T}'$ such that $T_s = T_s'$ for all $s \in S_{ar}$. That is, whether the edge $(a,r)$ exists depends only on the treatment assignments to the randomization units in $S_{ar}$. Examples of various edge formation assumptions follow.

      \begin{itemize}
          \item \emph{Unrestricted edges}. $S_{ar} = \mathcal{R}$. Edges can depend arbitrarily on treatments.
          \item \emph{Exogenous edges}. $S_{ar} = \emptyset$. Edges are unaffected by treatments, as per Definition \ref{def:bg}.    \item \emph{r-driven edges}. $S_{ar} = \{r\}$. Edges depend only on the randomization unit's treatment status. This can be interpreted as a SUTVA (Stable Unit Treatment Value Assumption) assumption on edge formation: edge outcomes depend only on the treatment assignment to the randomization unit in question, not by treatment assignments to other units.
          \item \emph{$S_a$-driven edges}. $S_{ar} = S_a \subset \mathcal{R}$. Analysis unit $a's$ edge formation depends only on treatment assignments to a subset of randomization units.
          \item \emph{$S_r$-driven edges}. $S_{ar} = S_r \subset \mathcal{R}$. Randomization unit $r's$ edge formation depends only on treatment assignments to a subset of randomization units.
      \end{itemize}
    inherits: []
    depends_on: ["§2 setup"]
    readings: []
  - label: "§3 exogeneity test"
    # arxiv.tex 304-308; arxiv.tex 312-312
    kind: "result"
    source: "own"
    statement: |2-
      Define the null hypothesis as $H_0: S_{ar}=\emptyset$ for all $a,r$, and
      consider the following test statistic based on the binomial likelihood for each analysis unit's number of treated edges:
      \begin{equation*}
      W(\mathbf T, E(\mathbf T))=\sum_a \log \left[{\sum_r e_{ar} \choose \sum_r e_{ar} T_r}p^{\sum_r e_{ar} T_r} (1 - p)^{\sum_r e_{ar} (1 - T_r)} \right].
      \end{equation*}
      Under $H_0$, $E(\mathbf T)$ is independent of $\mathbf T$, and the conditional distribution of $W$ given $E$ can be simulated by resampling $\mathbf T$ according to the experiment design. Following the usual randomization inference logic, we obtain a valid statistical test by rejecting the null if the value of $W$ is larger than the upper $\alpha^{\textrm{th}}$ quantile of this null conditional distribution.
    inherits: []
    depends_on: ["§3 edge formation models"]
    readings:
      - choice: "the rejection region"
        reading: "reject when W exceeds (strictly) the upper alpha quantile of the law of W(T, e) over T from the design, with e the observed graph held fixed"
        evidence: "the text says \"larger than the upper alpha quantile of this null conditional distribution\""
  - label: "§3 exogeneity test (power)"
    # arxiv.tex 315-315
    kind: "result"
    source: "own"
    statement: |2-
      This test has power against a variety of departures from exogenous edges, including but not limited to $r$-driven edges. If treated randomization units disproportionately form new edges, this will lead to analysis units having more treated units than would be expected compared to the binomial benchmark. And if analysis units are more likely to form additional edges based on the treatment intensity of their existing edges, this will similarly lead to a departure from the binomial benchmark.\footnote{To build intuition for the former case, imagine units form edges if and only if they are treated. Then for all analysis units that have any edges, they are all maximally treated. For the latter case, imagine analysis units will form an edge with a single predetermined randomization unit, and then form another edge with another randomization unit if and only if the previous unit was treated. Then there will be no analysis units connected to a single treated randomization unit.} It is however not powered to detect all conceivable departures from exogenous edges, and there are somewhat contrived examples of endogenous edges which will not be detected by this test.\footnote{Consider the case where there is a single analysis unit and two randomization units, and $e_{11} = \mathbf{1}(T_2 = 1)$. The treatment intensity for the analysis unit conditional on an edge existing is indeed binomial, despite the fact that whether an edge exists in the first place depends on the other randomization unit.}
    inherits: ["§3 exogeneity test"]
    depends_on: ["§3 exogeneity test", "§3 edge formation models"]
    readings:
      - choice: "what \"has power against\" a departure asserts"
        reading: "in the example of the first footnote (edges form iff treated), the test rejects with probability larger than its size"
        evidence: "the footnote gives that example as the intuition for the first departure the test is said to detect"
  - label: "§4.1 linear model"
    # arxiv.tex 328-332
    kind: "definition"
    source: "own"
    statement: |2-
      We specify the outcome model $y_a = \alpha_a + \beta_a x_a$, where $x_a = \sum_r T_r e_{ar}w_{ar}$ is the weighted number of treated edges $a$ is connected to in the realized, post-treatment graph, and $w_{ar}$'s are known weights. The $w_{ar}$'s are a modeling choice, and we recommend the default choice of
      \begin{equation*}
      w_{ar}=1/(\text{\# pre-treatment edges connected to }a).
      \end{equation*}
      The researcher might choose to incorporate domain knowledge into these weights based on how they expect a node to be affected by others (e.g., a user may be more affected by friends with whom they message frequently, or a buyer may be more affected by a seller they have frequently bought from in the past). These weights play the same role as the weights in the outcome model of \citet{harshaw2021design}. This outcome model satisfies the restrictions on potential outcomes stipulated in Definition~\ref{def:ebg}, and is a generalization of the linear exposure-response model in \citet{harshaw2021design} to endogenous bipartite graphs. Outcomes are linear in the number of treated randomization units the analysis unit is exposed to, but the linear response is allowed to vary across analysis units. Treatments only affect outcomes through the observed edges, but the set of observed edges is potentially treatment dependent. By definition, the TTE is
    inherits: []
    depends_on: ["Definition 2"]
    readings: []
  - label: "Eq. (1)"
    # arxiv.tex 333-337
    kind: "result"
    source: "own"
    statement: |2-
      \begin{equation}
      \mu =  \frac{1}{n_a}\sum_a [Y_a(\mathbf{1}) - Y_a(\mathbf{0})]=\frac{1}{n_a}\sum_a\mathcal W_a(\mathbf 1)\beta_a,
      \label{equation:gate}
      \end{equation}
      where $\mathcal W_a(\mathbf 1)=\sum_rw_{ar}E_{ar}(\mathbf 1) $.
    inherits: ["§4.1 linear model"]
    depends_on: ["§4.1 linear model"]
    readings: []
  - label: "Eq. (2)"
    # arxiv.tex 343-347
    kind: "result"
    source: "own"
    statement: |2-
      Considering $\beta_a$ first, \citet{harshaw2021design} propose $y_a(x_a - \mathbb{E}{x_a})/{\textrm{Var}(x_a)}$ as an unbiased estimator in the exogenous bipartite graph case. This estimator is no longer feasible because the expectation and variance of $x_a$ are unknown, due to the endogenous nature of the graph edges. Moreover, as the examples in Section~\ref{sec:bias} show, naively applying this estimator assuming the realized graph is exogenous will lead to bias. To remedy this issue, we borrow from the literature on instrumental variables. Let $z_a^u = \sum_r T_r u_{ar}$ be a weighted exposure variable, where $u_{ar}$'s are fixed weights chosen by the researcher. If $\textrm{Cov}(x_a, z^u_a)$ is known and non-zero, we have a class of unbiased estimators for $\beta_a$,
      \begin{equation}
      \left\{\hat\beta_a^u=y_a(z^u_a - \mathbb{E}{z^u_a})/\textrm{Cov}(x_a, z^u_a)\mid u:\mathcal A\times\mathcal R\to\mathbb R\right\}.
      \label{equation:beta_hat}
      \end{equation}
    inherits: ["§4.1 linear model"]
    depends_on: ["§4.1 linear model"]
    readings:
      - choice: "when the estimator exists"
        reading: "Cov(x_a, z_a^u) is known and nonzero"
        evidence: "the sentence introducing the display says so"
  - label: "Eq. (3)"
    # arxiv.tex 349-356
    kind: "result"
    source: "own"
    statement: |2-
      For $\mathcal W_a(\mathbf 1)$, let
      $$ \widehat{\mathcal W_{ar}(\mathbf 1)}^c = \frac{T_r w_{ar}(e_{ar} - c_{ar})}{p}+w_{ar}c_{ar}.$$
      Under $r$-driven edges it follows that $\mathbb{E}[\widehat{\mathcal W_{ar}(\mathbf 1)}^c] = w_{ar}\mathbb{E}[e_{ar} \mid T_r = 1] = w_{ar}E_{ar}(\mathbf{1})$, and so a class of unbiased augmented inverse probability weighted estimators is
      \begin{equation}
      \left\{\widehat{\mathcal W_a(\mathbf 1)}^c=\sum_r \widehat{\mathcal W_{ar}(\mathbf 1)}^c
       \mid c:\mathcal A\times\mathcal R\to\mathbb R\right\}.
      \label{equation:w_hat}
      \end{equation}
    inherits: ["§4.1 linear model", "§3 edge formation models"]
    depends_on: ["§4.1 linear model", "§3 edge formation models"]
    readings: []
  - label: "Definition 3"
    # arxiv.tex 374-376; arxiv.tex 379-379
    kind: "definition"
    source: "own"
    statement: |2-
      \begin{defi}[Anchor Subgraph]
      In Definition~\ref{def:ebg}, we say $G\subset\mathcal A\times\mathcal R$ is an anchor subgraph, if $E_{ar}(\mathbf T)=1$ for any $\mathbf T\in\{0,1\}^{n_r}$, $(a,r)\in G$.
      \end{defi}
      An anchor subgraph is a set of edges that would exist under any treatment.\footnote{For our Theorem~\ref{theorem:unbiased} and Theorem~\ref{theorem:consistent}, we can relax this assumption to requiring only $E_{ar}(\mathbf{1})=1$ under $r$-driven edges. Thus the existence of a known set of edges in the pre-experiment graph which satisfy the anchor subgraph property can be seen as a milder version of a ``compliance''-type assumption familiar from the instrumental variables literature \citep{angrist1996identification}, which in this setting would amount to requiring that all pre-treatment edges exist after the treatment has been applied.}  A subgraph in the pre-experiment data may plausibly satisfy this property, in which case we can use it to construct an instrument for the endogenous $x_a$'s.
    inherits: []
    depends_on: ["Definition 2"]
    readings: []
  - label: "Lemma 1"
    # appendices/proofs_pure_content.tex 9-18
    kind: "result"
    source: "own"
    statement: |2-
      \begin{lemma}
      In the setting of Definition 2, when the treatment assignments are pairwise independent with marginal probability $p$,
      \begin{align*}
      \text{Cov}\left(\sum_rs_{ar}(T_r)T_r, \sum_rv_{ar}(T_r)T_r\right) \\
      =p(1-p)&\sum_rs_{ar}(1)v_{ar}(1),
      \end{align*}
      where $s_{ar}$, $v_{ar}$: $\{0,1\}\to\mathbb R$ are any deterministic functions.
      \label{lemma:cov}
      \end{lemma}
    inherits: ["Definition 2"]
    depends_on: ["Definition 2"]
    readings:
      - choice: "the arguments of s_ar and v_ar"
        reading: "each is a function of T_r alone, as under r-driven edges"
        evidence: "the statement types them as maps from {0,1}"
  - label: "Lemma 2"
    # appendices/proofs_pure_content.tex 30-39
    kind: "result"
    source: "own"
    statement: |2-
      \begin{lemma}
      In the setting of Definition 2, suppose $G$ is an anchor sub-graph. If (a) edges are $r$-driven; (b) the treatment assignments are independent Bernoulli random variables with probability $p$; (c) $\{(a,r)\mid u_{ar}\ne0\}\subset G$; (d) $c_{ar}=\mathbb I((a,r)\in G)$; (e) $w_{ar}\ne0$ for all $(a,r)$; and (f) $|\{r\mid u_{ar}\ne0\}|>0$ for all $a$, then
      \begin{equation*}
      \textrm{Cov}\left(\widehat{\mathcal{W}_a(\mathbf{1})}^c,  \hat\beta_a^u\right)=0,
      \end{equation*}
      where $\hat\beta_a^u$ and $\widehat{\mathcal{W}_a(\mathbf{1})}^c$ are from equations (2) and (3).
      \label{lemma:w-a-z}
      \end{lemma}
    inherits: ["§4.1 linear model"]
    depends_on: ["Definition 3", "Eq. (2)", "Eq. (3)", "§4.1 linear model"]
    readings:
      - choice: "the range of condition (e)"
        reading: "Lemma 2 says all (a, r); Theorem 1 says all (a, r) in G"
        evidence: "the two printed statements differ; the proof of Lemma 2 does not use (e)"
  - label: "§4.3 neighbor sets"
    # arxiv.tex 400-400
    kind: "definition"
    source: "own"
    statement: |2-
      Let $R_a=\{r\in\mathcal R\mid E_{ar}(\mathbf{1})=1\}$ be the set of randomization units connected to $a$ under treatment, and $A_r=\{a\in\mathcal A\mid E_{ar}(\mathbf{1})=1\}$ the set of analysis units connected to $r$ under treatment. Let $V_a=\{r\in\mathcal R\mid u_{ar}\ne0\}$ be the set of randomization units connected to $a$ in the anchor subgraph. To see the time complexity of computing \eqref{equation:mu-hat}, we note that
    inherits: []
    depends_on: ["Definition 3"]
    readings:
      - choice: "the index set of A_r"
        reading: "A_r = {a : E_ar(1) = 1}"
        evidence: "the text defines it as a set of analysis units"
  - label: "Theorem 1"
    # arxiv.tex 390-398
    kind: "result"
    source: "own"
    statement: |2-
      \begin{theorem}
      In the setting of Definition~\ref{def:ebg}, suppose $G$ is a known anchor subgraph. If (a) edges are $r$-driven; (b) the treatment assignments are independent Bernoulli random variables with probability $p$; (c) $\{(a,r)\mid u_{ar}\ne0\}\subset G$; (d) $c_{ar}=\mathbb I((a,r)\in G)$; (e) $w_{ar}\ne0$ for all $(a,r) \in G$; and (f) $|\{r\mid u_{ar}\ne0\}|>0$ for all $a$, then
      \begin{equation}
      \hat\mu^{u,c}=\frac{1}{n_a}\sum_a\hat\beta^u_a\cdot\widehat{\mathcal W_a(\mathbf 1)}^c
      \label{equation:mu-hat}
      \end{equation}
      is an unbiased estimator of the TTE in \eqref{equation:gate}.
      \label{theorem:unbiased}
      \end{theorem}
    inherits: ["§4.1 linear model"]
    depends_on: ["Definition 3", "§4.1 linear model", "§3 edge formation models", "Eq. (1)", "Eq. (2)", "Eq. (3)"]
    readings: []
  - label: "Lemma 3"
    # appendices/proofs_pure_content.tex 71-79
    kind: "result"
    source: "own"
    statement: |2-
      \begin{lemma}
      Under the assumptions of Theorem 2, we have
      \begin{equation}
      |\hat\mu^{u,c}_a|=|\hat\beta^u_a\widehat{\mathcal W_a(\mathbf 1)}^c|\le\frac{MW_h|R_a|}{p^2(1-p)W_l}.
      \label{equation:mu-hat-bound}
      \end{equation}
      \label{lemma:estimator-bound}
      \end{lemma}
    inherits: ["Theorem 2"]
    depends_on: ["Theorem 2", "§4.3 neighbor sets"]
    readings: []
  - label: "Theorem 2"
    # arxiv.tex 410-416
    kind: "result"
    source: "own"
    statement: |2-
      \begin{theorem}
      We maintain the assumptions in Theorem~\ref{theorem:unbiased}, and further assume (a) $|V_a|>0$; (b) $u_{ar}\ge0$; (c) $W_l/|R_a|\le|w_{ar}|\le W_h/|R_a|$ for $r\in R_a$; and (d) $|y_a|\le M$, where $p$, $1-p$, $W_l$, $W_h$, $M$ are constants bounded away from $0$ and $\infty$. Then, letting $d_{\mathcal A}=\max_{a\in \mathcal A}|R_a|$ and $d_{\mathcal R}=\max_{r\in \mathcal R}|A_r|$, \begin{enumerate}%[label=(\roman*)]
          \item $\text{Var}(\hat\mu^{u,c})=O(d_{\mathcal A}^3d_{\mathcal R}/n_a)$, and thus $\hat\mu^{u,c}$ is consistent if $d_{\mathcal A}^3d_{\mathcal R}/n_a\to0$;
          \item if $n_a\text{Var}(\hat\mu^{u,c})$ is bounded away from zero and $d_{\mathcal A}^{10}d_{\mathcal R}^4/n_a\to0$, then ${(\hat\mu^{u,c}-\mu})/{\sqrt{\text{Var}(\hat\mu^{u,c})}}$ converges in distribution to $\mathcal N(0,1)$.
      \end{enumerate}
      \label{theorem:consistent}
      \end{theorem}
    inherits: ["Theorem 1", "§4.1 linear model"]
    depends_on: ["Theorem 1", "§4.3 neighbor sets"]
    readings:
      - choice: "the asymptotic regime"
        reading: "a sequence of finite experiments with n_a to infinity, with p, W_l, W_h and M fixed or bounded away from 0 and infinity"
        evidence: "the text before the theorem and the phrase \"constants bounded away from 0 and infinity\""
  - label: "Eq. (5)"
    # arxiv.tex 423-423; arxiv.tex 429-436
    kind: "definition"
    source: "own"
    statement: |2-
      Based on the estimators of \eqref{equation:beta_hat}, we can construct a test for the sharp null $H_0^\text{sharp}$: $\beta_a=0$ for all $a$. Under $H_0^\text{sharp}$, $y_a=\alpha_a$ is independent of $\mathbf T$. Define a modified variant of \eqref{equation:mu-hat},
      \begin{equation}
      \begin{aligned}
      \tilde\mu^{u,c}&=\frac1{n_a}\sum_a\hat\beta_a^u\sum_r(w_{ar}c_{ar})\\
      &=\frac1{n_a}\sum_a\frac{y_a(z_a^u(\mathbf T)-\mathbb Ez_a^u)}{\text{Cov}(x_a,z_a^u)}\sum_r(w_{ar}c_{ar}),
      \end{aligned}
      \label{equation:mu-tilde-for-test}
      \end{equation}
      where the dependence of $z_a^u$ on $\mathbf T$ is explicit. Under $H_0^\text{sharp}$ and the assumptions of Theorem~\ref{theorem:unbiased}, all randomness in $\tilde\mu^{u,c}$ is from $z_a^u(\mathbf T)$, the distribution of which is known.
    inherits: ["§4.1 linear model"]
    depends_on: ["Eq. (2)"]
    readings: []
  - label: "Theorem 3"
    # arxiv.tex 437-443
    kind: "result"
    source: "own"
    statement: |2-
      \begin{theorem}
      We maintain the assumptions in Theorem~\ref{theorem:consistent}. Define the sharp null $H_0^\textnormal{sharp}$: $\beta_a=0$ for all $a$. The $H_0^\textnormal{sharp}$-null distribution of $|\tilde\mu^{u,c}|$ in \eqref{equation:mu-tilde-for-test} conditional on $\{y_a: a\in\mathcal A\}$ is known. Denote $c_\alpha$ as its $\alpha$-upper quantile, $\alpha\in(0,1)$. Rejecting if $|\tilde\mu^{u,c}| \ge c_\alpha$ is a valid size-$\alpha$ test for $H_0^\textnormal{sharp}$, and the power goes to $1$ if $d_{\mathcal A}^3d_{\mathcal R}/n_a\to0$ and
      \begin{equation*}
          \liminf\left|\frac1{n_a}\sum_a\beta_a\sum_r(w_{ar}c_{ar})\right|>0.
      \end{equation*}
      \label{theorem:test}
      \end{theorem}
    inherits: ["Theorem 2"]
    depends_on: ["Theorem 2", "Eq. (5)"]
    readings:
      - choice: "the upper alpha quantile of a discrete law"
        reading: "the smallest c with Pr_0(|mu-tilde| > c) at most alpha"
        evidence: "standard usage; the paper does not define it, and its proof notes that randomization may be needed for exact level"
  - label: "Theorem 3 (null law)"
    # arxiv.tex 445-451
    kind: "result"
    source: "own"
    statement: |2-
      The time complexity to calculate \eqref{equation:mu-tilde-for-test} is $\Theta\left(\sum_a|V_a|\right)$. The exact $c_\alpha$ is expensive to compute, but noting that $\text{E}[\tilde\mu^{u,c}\mid \{y_a: a\in\mathcal A\}, H_0^\text{sharp}]=0$, we can obtain a more conservative cutoff based on $\text{Var}(\tilde\mu^{u,c}\mid \{y_a: a\in\mathcal A\}, H_0^\text{sharp})$, the time complexity to calculate which is also $\Theta\left(\sum_a|V_a|\right)$, because we have
      \begin{equation*}
      \text{Var}(\tilde\mu^{u,c}\mid \{y_a: a\in\mathcal A\}, H_0^\text{sharp})
      =\frac{1}{p(1-p)}\sum_r\left(\sum_a\frac{y_aC_au_{ar}}{n_aU_a}\right)^2,
      \end{equation*}
      where $C_a=\sum_rw_{ar}c_{ar}$ and $U_a=\sum_rw_{ar}u_{ar}$.
    inherits: ["Theorem 2"]
    depends_on: ["Eq. (5)", "Theorem 3"]
    readings: []
  - label: "Theorem 3 (power)"
    # arxiv.tex 438-441
    kind: "result"
    source: "own"
    statement: |2-
      We maintain the assumptions in Theorem~\ref{theorem:consistent}. Define the sharp null $H_0^\textnormal{sharp}$: $\beta_a=0$ for all $a$. The $H_0^\textnormal{sharp}$-null distribution of $|\tilde\mu^{u,c}|$ in \eqref{equation:mu-tilde-for-test} conditional on $\{y_a: a\in\mathcal A\}$ is known. Denote $c_\alpha$ as its $\alpha$-upper quantile, $\alpha\in(0,1)$. Rejecting if $|\tilde\mu^{u,c}| \ge c_\alpha$ is a valid size-$\alpha$ test for $H_0^\textnormal{sharp}$, and the power goes to $1$ if $d_{\mathcal A}^3d_{\mathcal R}/n_a\to0$ and
      \begin{equation*}
          \liminf\left|\frac1{n_a}\sum_a\beta_a\sum_r(w_{ar}c_{ar})\right|>0.
      \end{equation*}
    inherits: ["Theorem 2"]
    depends_on: ["Theorem 3"]
    readings: []
  - label: "§6 unipartite model"
    # arxiv.tex 550-554
    kind: "definition"
    source: "own"
    statement: |2-
      An endogenous unipartite interference graph is the special case of Definition~\ref{def:ebg}, where the analysis and randomization units are the same: $\mathcal{A} = \mathcal{R}$. This definition allows for \emph{directed} interference, in the sense that $E_{ar}$ may not equal $E_{ra}$. We specify the outcome model for all $a$ as $y_a = \alpha_a + \beta_a x_a + \gamma_a T_a$, where $x_a = \sum_r T_r e_{ar}w_{ar}$ and we impose $w_{aa} = 0$. Thus, $\beta_a x_a$ is the indirect effect on $a's$ outcome coming from the treatment of others, and $\gamma_a T_a$ is the direct effect coming from $a$ itself being treated. The TTE is $\frac{1}{n_a}\sum_a [\mathcal{W}_a(\mathbf{1})\beta_a + \gamma_a]$. Let $\hat\gamma_a = T_a y_a / p - (1 - T_a) y_a / (1 - p)$. The previous result on unbiasedness in the bipartite setting can be directly applied to construct a class of unbiased estimators in the unipartite setting. We employ the previously developed bipartite estimator to estimate the indirect effect and use $\hat\gamma_a$ as an unbiased estimator of the direct effect. Summing the two gives an unbiased estimator of the TTE, $\hat\mu^{u,c}_{uni}$, defined as
      \begin{equation}
      \label{equation:uni}
      \hat\mu^{u,c}_{uni}=\frac{1}{n_a}\sum_a\hat\mu_{a,uni}^{u,c}=\frac{1}{n_a}\sum_a \left[ \hat\beta^u_a\cdot\widehat{\mathcal W_a(\mathbf 1)}^c + \hat\gamma_a \right].
      \end{equation}
    inherits: []
    depends_on: ["Definition 2", "Theorem 1"]
    readings: []
  - label: "Corollary 1"
    # arxiv.tex 556-558
    kind: "result"
    source: "own"
    statement: |2-
      \begin{corollary} \label{corollary:unipartite-unbiasedness}
      Under the assumptions of Theorem~\ref{theorem:unbiased}, with the outcome model $y_a = \alpha_a + \beta_a x_a + \gamma_a T_a$, if $w_{aa} = u_{aa} = 0$ for all $a$, an unbiased estimator of the TTE is $\hat\mu^{u,c}_{uni}$.
      \end{corollary}
    inherits: ["Theorem 1", "§6 unipartite model"]
    depends_on: ["Theorem 1", "§6 unipartite model"]
    readings:
      - choice: "self-loops in the anchor subgraph"
        reading: "G has no (a, a)"
        evidence: "condition (e) of Theorem 1 asks w_ar nonzero on G, and the corollary sets w_aa = 0"
  - label: "Corollary 2"
    # arxiv.tex 562-567
    kind: "result"
    source: "own"
    statement: |2-
      \begin{corollary} \label{corollary:unipartite-consistent}
      Under the assumptions of Theorem~\ref{theorem:consistent}, with the outcome model $y_a = \alpha_a + \beta_a x_a + \gamma_a T_a$, if $w_{aa} = u_{aa} = 0$ for all $a$, then \begin{enumerate}%[label=(\roman*)]
          \item $\text{Var}(\hat\mu^{u,c}_{uni})=O(d_{\mathcal A}^3d_{\mathcal R}/n_a)$, and thus $\hat\mu^{u,c}$ is consistent if $d_{\mathcal A}^3d_{\mathcal R}/n_a\to0$;
          \item if $n_a\text{Var}(\hat\mu^{u,c}_{uni})$ is bounded away from zero and $d_{\mathcal A}^{10}d_{\mathcal R}^4/n_a\to0$, then ${(\hat\mu^{u,c}-\mu})/{\sqrt{\text{Var}(\hat\mu^{u,c}_{uni})}}$ converges in distribution to $\mathcal N(0,1)$.
      \end{enumerate}
      \end{corollary}
    inherits: ["Theorem 2", "§6 unipartite model"]
    depends_on: ["Theorem 2", "Corollary 1", "§6 unipartite model"]
    readings: []
  - label: "Lemma 4"
    # appendices/proofs_pure_content.tex 161-168
    kind: "result"
    source: "cited: Ross (2011), Lemma 3.6 as the paper numbers it"
    statement: |2-
      \begin{lemma}[Lemma~3.6 in \cite{ross2011fundamentals}]
      Let $a_1,a_2,\dots,a_n$ be random variables with zero mean and finite fourth-moments. Define $X=\left(\frac1n\sum_{i=1}^na_i\right)/\sigma$, where $\sigma^2=\text{Var}\left(\frac1n\sum_{i=1}^na_i\right)$. Then for a standard normal random variable $Z\sim\mathcal N(0,1)$, we have
      \begin{equation}
      d_W(X,Z)\le\frac{D^2}{\sigma^3n^3}\sum_{i=1}^n\mathbb E[|a_i|^3]+\sqrt{\frac{28}\pi}\frac{D^{3/2}}{n^2\sigma^2}\sqrt{\sum_{i=1}^n\mathbb E[a_i^4]},
      \end{equation}
      where $D$ is the maximum dependency degree of the random variables and $d_W (\cdot, \cdot)$ is the Wasserstein distance.
      \label{lemma:wasserstein}
      \end{lemma}
    inherits: []
    depends_on: []
    readings: []
  - label: "Appendix A"
    # appendices/variance_estimate.tex 1-19
    kind: "definition"
    source: "own"
    statement: |2-
      \section{Variance and Confidence Interval for ERL Estimators}
      \label{sec:variance-estimate}
      Let
      \begin{equation*}
      x_a^\text{pre}(\mathbf T)=\frac{\sum_{r\in\mathcal R}e_{ar}^\text{pre}T_r}{\sum_{r\in\mathcal R}e_{ar}^\text{pre}}
      \end{equation*}
      and
      \begin{equation*}
      x_a^\text{post}(\mathbf T)=\frac{\sum_{r\in\mathcal R}e_{ar}^\text{pre}T_r}{\sum_{r\in\mathcal R}e_{ar}^\text{post}},
      \end{equation*}
      where $e_{ar}^\text{pre}$ and $e_{ar}^\text{post}$ are the pre-treatment and post-treatment edge between $a$ and $r$. The ERL estimators \citep{harshaw2021design} are defined as
      \begin{equation*}
      \hat\mu^\text{pre}=\frac1{n_a}\sum_a\frac{y_a(x_a^\text{pre}(\mathbf T)-p)}{p(1-p)/(\sum_{r\in\mathcal R}e_{ar}^\text{pre})}
      \end{equation*}
      and
      \begin{equation*}
      \hat\mu^\text{post}=\frac1{n_a}\sum_a\frac{y_a(x_a^\text{pre}(\mathbf T)-p)}{p(1-p)/(\sum_{r\in\mathcal R}e_{ar}^\text{post})}
      \end{equation*}
      In stead of using the variance estimator proposed in \citet{harshaw2021design}, we calculate $\text{Var}(\hat\mu^\text{pre}\mid\mathbf y, \mathbf e^\text{pre})$ and $\text{Var}(\hat\mu^\text{post}\mid\mathbf y, \mathbf e^\text{post})$ under the strong null, where $(\mathbf y, \mathbf e^\text{pre}, \mathbf e^\text{post})$ is independent of $\mathbf T$, and use them to construct confidence intervals based on asymptotic normality in our simulations in Section~\ref{sec:simulation}.
    inherits: []
    depends_on: ["§2 setup"]
    readings: []
symbols:
  - name: "e_ar, E_ar(T)"
    meaning: "e_ar is a fixed adjacency entry in Definition 1, and the realized edge E_ar(T) elsewhere; e_ar(1) in the proofs is the edge under full treatment"
  - name: "A"
    meaning: "the set of analysis units in §2; in the proof of Lemma 2, the set of anchor randomization units of a"
  - name: "R_a, R_a(T)"
    meaning: "R_a(T) is the realized neighbor set; R_a (§4.3) is the neighbor set under T = 1"
  - name: "V_a"
    meaning: "the support of u_a, {r : u_ar != 0}; described as the anchor neighbors, which need only contain it"
  - name: "W"
    meaning: "calligraphic W_a(1) = sum_r w_ar E_ar(1) is a weighted degree; W(T, E(T)) is the §3 test statistic; W_l, W_h are the weight bounds of Theorem 2"
  - name: "d_A, d_R"
    meaning: "maximum of |R_a| over analysis units, and of |A_r| over randomization units"
  - name: "c"
    meaning: "c_ar is the augmentation constant of Eq. (3); c_alpha is the critical value of Theorem 3"
  - name: "mu-tilde"
    meaning: "the testing statistic of Eq. (5), not the estimator of Theorem 1"
```

## Setting as formalized

- **Graph.** Analysis units `A` and randomization units `R`, both `Fintype`. Edge potential
  outcomes `E a r : (R → Bool) → Bool`. `r`-driven edges: `E a r` reads only `T_r` (`RDriven`).
  Anchor subgraph `G`: every edge of `G` exists under every assignment (`IsAnchor`, Definition 3);
  the footnote's weaker form, existence under `𝟏`, is `AnchorAtOne`, and Theorem 1 uses only it.
- **Outcomes.** The linear model `y_a = α_a + β_a x_a`, `x_a = ∑_r T_r e_ar(T) w_ar` (`yLin`,
  `xExp`). It satisfies Definition 2 (`yLin_isEndog`).
- **Design.** `FiniteDesign` from Causalean. Lemma 1 and eq. (2) hold for any design whose
  treatments have mean `p` and are pairwise uncorrelated; the rest uses independent
  Bernoulli(`p`), `0 < p < 1` (`bern`).
- **Estimators.** `β̂_a = y_a (z_a − E z_a)/Cov(x_a, z_a)` with the exact design covariance, as in
  eq. (2) (`betaHat`); `Ŵ_a` as in eq. (3) (`WHat`); `μ̂` (`muHat`), `μ̃` (`muTilde`), `μ̂_uni`
  (`muHatUni`). Lean's `x/0 = 0` makes `β̂ ≡ 0` when the covariance vanishes, which is how the
  counterexample evaluates `E μ̂`.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Def 1, Def 2 | exogenous and endogenous interference graphs | As stated | `IsExogInterference`, `IsEndogInterference` |
| Remark 1 | constant edges: Definition 2 is Definition 1 | As stated | `endog_iff_exog_of_const` |
| Remark 2 | unipartite case, self-loops `E_aa = 1` | Convention; not formalized | — |
| Remark 3 | `E′ = {(a, r) : ∃T, E_ar(T) = 1}` is a consistent exogenous graph | **Corrected**: false in general, true for `r`-driven edges (finding 5) | `everEdge_exog_counterexample`, `isExogInterference_everEdge_of_rDriven` |
| §2 | ERL on the realized graph is HT with one randomization unit | As stated | `erlPost_eq_htEndog` |
| Example 1 | `E μ̂_HT = y ≠ 0 = μ` | As stated | `Ex1.E_htEndog_and_tte` |
| Example 2 | `E μ̂_HT = y₁ − y₂` | **Corrected** to `(y₁ − y₂)/2` (finding 6) | `Ex2.E_htEndog_and_tte` |
| Example 3 | `E μ̂_HT = y₂/16` | **Corrected** to `y₂/2` (finding 6) | `Ex3.E_htEndog_and_tte`, `Ex3.htEndog_cases`, `Ex3.htEndog_all_true` |
| §3 exogeneity test | rejecting when `W` exceeds its upper `α` quantile is valid | As stated (size at most `α`) | `exog_upper_rule_valid`, `exog_test_valid` |
| §3 exogeneity test (power) | the test has power against treated units forming more edges | **Corrected**: power 0 in the paper's example for `p ≤ 1/2`; use both tails (finding 1) | `exog_upper_rule_power_zero`, `exog_two_sided_valid`, `exog_two_sided_power` |
| Def 3 | anchor subgraph | As stated | `IsAnchor` |
| Eq. (1) | `μ = n⁻¹ ∑_a W_a(𝟏) β_a` | As stated | `tte_linear` |
| Lemma 1 | `Cov(x_a, z_a) = p(1 − p) ∑_r w_ar u_ar e_ar(𝟏)` | As stated, for any mean-`p` pairwise uncorrelated design | `cov_sum_mul_ind_eq`, `cov_x_zU_anchor` |
| Eq. (2), (3) | `E β̂_a = β_a`, `E Ŵ_a = W_a(𝟏)` | As stated (given `Cov ≠ 0`) | `E_betaHat`, `E_WHat` |
| Lemma 2 | `Cov(Ŵ_a, β̂_a) = 0` | As stated, where `β̂_a` is defined; (e) and (f) not used | `cov_WHat_betaHat_eq_zero`, `E_y_zeta_WHat` |
| Thm 1 | `μ̂` is unbiased under (a)–(f) | **Corrected**: add `∑_r w_ar u_ar ≠ 0` (finding 2) | `E_muHat_eq`, `E_muHat_eq_tte_of_isAnchor`, `Thm1CE.muHat_undefined_counterexample`, `Thm1SignedUCE.cov_eq_zero_counterexample`; witness `E_muHat_eq_tte_seq` |
| Cor 1 | unipartite unbiasedness | **Corrected** as Theorem 1 | `E_muHatUni_eq_tte`, `Cor1CE.cov_eq_zero_counterexample`; witness `E_muHatUni_eq_tte_uni` |
| Lemma 3 | `|μ̂_a| ≤ M W_h |R_a|/(p²(1 − p) W_l)` | **Corrected**: signed (c) (finding 3) | `abs_muA_le`, `abs_muA_le_dA`, `Lemma3CE.bound_counterexample` |
| Lemma 4 | Ross's Wasserstein bound | **Conditional**: pairwise, symmetric neighbourhoods; from PaperLib, not used for Theorem 2 | `PairDependency.IsPairDependencyNeighborhood.wassersteinEDist_one_sum_div_gaussianReal_le_ross` |
| Thm 2 (i) | `Var μ̂ = O(d_𝒜³ d_𝓡/n_a)` | **Corrected**: signed (c); explicit constant `K² d_𝒜³ d_𝓡/n_a` | `var_muHat_le`, `pr_abs_muHat_sub_ge_le`; witness `var_muHat_le_seq` |
| Thm 2 (ii) | CLT if `n_a Var μ̂ ≥ c` and `d_𝒜¹⁰ d_𝓡⁴/n_a → 0` | **Corrected**: signed (c); finite Kolmogorov bound and the CLT along sequences | `kolmogorov_dist_muHat_le`, `rinottErr_rate`, `eventually_kolmogorov_dist_muHat_le`; witness `eventually_kolmogorov_dist_muHat_le_seq` |
| Thm 3 | "reject if `|μ̃| ≥ c_α`" is size `α` | **Corrected** to `>` or the p-value rule (finding 4) | `strict_quantile_test_valid`, `pval_test_valid`, `pval_valid`, `Thm3CE.upperQuantile_rule_not_level` |
| Thm 3 (null law) | `μ̃` under the sharp null has mean `0`; the variance display | As stated | `E_muTilde_null`, `var_muTilde_null`, `muTilde_null` |
| Thm 3 (power) | power `→ 1` | Not formalized; needs the signed (c) (finding 3), and has a proof typo (finding 8) | — |
| Cor 2 | unipartite consistency | Hypotheses unsatisfiable under the Remark 2 self-loop convention (finding 7); not formalized | — |
| Appendix A | ERL variance and confidence interval | Not formalized; typos (finding 8) | — |

## Findings

1. **The §3 exogeneity test has no power in the paper's own example (major).** The statistic is a log
   likelihood, `W = ∑_a log[C(n_a, k_a) p^{k_a} (1 − p)^{n_a − k_a}]`, where `n_a` is the realized
   degree and `k_a` the number of treated neighbours. The paper rejects when `W` is larger than the
   upper `α` quantile of its null law given the graph, and says that the test "has power against a
   variety of departures", first of all when "treated randomization units disproportionately form new
   edges". Its footnote's example is that edges form if and only if the unit is treated. Then every
   neighbour is treated, `k_a = n_a`, and `W = ∑_a n_a log p`. For `p ≤ 1/2` this is the minimum of
   `W` over every reassignment, since `C(n, k) p^k (1 − p)^{n − k} ≥ p^n`. A minimum never exceeds
   an upper quantile, so the test rejects with probability 0, for every `α < 1` and any numbers of
   units (Lean: `exog_upper_rule_power_zero`).

   *Size is a separate matter, and it is fine.* Under `H₀`, `Pr(W > c_α) ≤ α` for any design and any
   statistic (Lean: `exog_upper_rule_valid`; `exog_test_valid` for the p-value form). So the
   sentence calling the test valid is true, and only the power claim fails.

   *Which tail.* The first departure puts `W` in the lower tail when `p ≤ 1/2`, but not every
   departure does. In the footnote's second example (an edge to `r₁` always, and one to `r₂` iff `r₁`
   is treated), units with one edge are always untreated, which is the likelier outcome when
   `p < 1/2`, and `W` is too large. With 16 disjoint copies, `p = 1/4` and `α = 0.05`, the upper-tail
   test has power 0.21, the lower-tail test 0.03, and the two-sided test 0.14 (exact computation, in
   the mirror test). So the printed rule isn't powerless against everything. At `p = 1/2` one copy's
   `W` given its degree has exactly its null law, so no test based on `W` detects this departure
   (exact computation). And in the first example with `p > 1/2` and neighbourhoods of size one, `W`
   is at its maximum, so the printed rule does reject (exact computation at `p = 3/4`).

   *Repair.* Take twice the smaller of the two one-sided randomization p-values. That test has level
   `α` for any design and statistic (Lean: `exog_two_sided_valid`), and in the first example with
   `p ≤ 1/2` it rejects at every assignment with `d` treated units and
   `2(p^d + (1 − p)^d) ≤ α` (Lean: `exog_two_sided_power`).

   *Severity.* The README's `major` covers an error that "changes what a reader would conclude or
   compute". A reader who runs this test computes the wrong rejection region, and in the case the
   paper is about (treatment creating edges) concludes that the graph is exogenous. The argument for
   `moderate` is that no theorem or simulation in the paper uses the test, so its main conclusions
   survive.

2. **Theorem 1's conditions do not make `β̂` well defined when `w` or `u` has mixed signs (minor).**
   The text says (e) and (f) "guarantee that the instrument `z_a^u` has some non-zero correlation
   with the treatment intensity `x_a`". By Lemma 1 the covariance is `p(1 − p) ∑_r w_ar u_ar` on the
   anchor graph, and (e) and (f) don't stop the sum from cancelling. Two instances, both in Lean,
   with one analysis unit, every edge always present, `α = 0`, `β = 1`, and `p = 1/2`:
   - `w = (1, −1, 1)`, `u = (1, 1, 0)`: (a)–(c) of Theorem 2 hold too (`|w_ar| = 1 = 3/|R_a|`,
     `u ≥ 0`). `Cov(x, z) = 0` and the TTE is 1 (`Thm1CE.muHat_undefined_counterexample`).
   - `w = (1/2, 1/2)`, the paper's default, and `u = (1, −1)`, which Theorem 1 allows: again
     `Cov(x, z) = 0` and the TTE is 1 (`Thm1SignedUCE.cov_eq_zero_counterexample`).

   The estimator does not exist in these cases. The Lean statement `E μ̂ = 0` in the first relies on
   the convention `x/0 = 0`. The failure needs a mixed sign in `w` or in `u`. The paper recommends
   `w_ar = 1/(# pre-treatment edges) > 0`, and Theorem 2 (b) assumes `u ≥ 0`, but Theorem 1 does
   not. Positive `w` with `u ≥ 0` and `V_a ≠ ∅` satisfies the missing condition (`sumWU_pos`). So the
   claim is false as stated, but not for natural choices, hence minor. The fix is
   `∑_r w_ar u_ar ≠ 0` for every `a`, which is what the proof uses. With it, Lean proves Theorem 1
   (`E_muHat_eq`) under only the footnote's anchor condition `E_ar(𝟏) = 1`. Corollary 1 has the same
   gap (Lean: `Cor1CE.cov_eq_zero_counterexample`, four units, `u ≥ 0`) and the same fix
   (`E_muHatUni_eq_tte`). Lemma 2 allows the same instances; it is read as a claim about `β̂_a` where
   eq. (2) defines it, that is where `Cov(x_a, z_a) ≠ 0`.

3. **Theorem 2's condition (c) should bound `w_ar`, not `|w_ar|` (minor).** The proof of Lemma 3
   bounds `|∑_r w_ar u_ar| ≥ (W_l/|R_a|) ∑_r u_ar`, which holds when `w_ar ≥ W_l/|R_a|` on `V_a` but
   not for mixed signs. Finding 2's first instance satisfies every hypothesis of Theorem 2 and the
   estimator is undefined. The failure doesn't depend on that degenerate case. With
   `w = (1, −(1 + ε), 1)/3`, `u = (1, 1, 0)`, `α = 0`, `β = 1`, and `p = 1/2`, (c) holds with `W_l = 1`
   and `W_h = 1 + ε`, the estimator is defined and unbiased, and its variance is about `4/(9ε²)`.
   - Lemma 3 fails at `ε = 1/100`: `|μ̂_a| = 130.68` at `T = 𝟏`, above the printed bound 24.24 (Lean:
     `Lemma3CE.bound_counterexample`).
   - Theorem 2 (i) fails along `n` disjoint copies with `ε = 1/n`: `d_𝒜 = 3` and `d_𝓡 = 1`, but
     `Var μ̂` is about `4n/9` (exact computation for `n` up to 10,000; the limit is by hand).

   Lean assumes `W_l ≤ |R_a| w_ar` wherever `u_ar ≠ 0` and `|R_a| |w_ar| ≤ W_h` on `R_a`
   (`ConsistencyHyp`), and proves Lemma 3 (`abs_muA_le`), Theorem 2 (i) with the constant
   `K = M W_h/(p²(1 − p) W_l)` (`var_muHat_le`: `Var μ̂ ≤ K² d_𝒜³ d_𝓡/n_a`), and Theorem 2 (ii)
   through Rinott's Kolmogorov bound for dependency graphs with degree `d_𝒜 d_𝓡`
   (`kolmogorov_dist_muHat_le`). The bound is at most `C a⁵ b²/√n` for `a = d_𝒜`, `b = d_𝓡`
   (`rinottErr_rate`), so it vanishes when the paper's `d_𝒜¹⁰ d_𝓡⁴/n_a → 0`
   (`eventually_kolmogorov_dist_muHat_le`). That gives the theorem's convergence in distribution.
   The paper's proof goes through a Wasserstein bound, which Lean does not prove for `μ̂`; neither
   bound at this rate implies the other. The paper's rates are right. Two typos in the proof: the
   dependency set `I(i)` is written with `j ∈ 𝓡` for `j ∈ 𝒜`, and Lemma 3's proof sets
   `c = 𝟙(r ∈ V_a)` where Theorem 1 (d) has `c = 𝟙_G` (the bound holds for either). Theorem 3's
   power claim and Corollary 2 maintain Theorem 2's assumptions, so they need the signed (c) as well.

4. **Theorem 3's rejection rule is not level `α` (minor).** "Reject if `|μ̃| ≥ c_α`" with `c_α` the
   upper `α` quantile of the null law rejects with probability `Pr(|μ̃| ≥ c_α)`, which exceeds `α`
   when the law has a large enough atom at `c_α`. With one analysis unit, one randomization unit,
   `y = 1` and `w = u = c = 1`, `|μ̃| ≡ 2` under the null, so `c_α = 2` and the test rejects with
   probability 1 for every `α ∈ (0, 1)` (Lean: `Thm3CE.upperQuantile_rule_not_level`). `μ̃` takes at
   most `2^{n_r}` values, so its law always has atoms. The proof concedes the point ("randomization
   may be needed to achieve exact level-α. This concern goes away in the limit"), but the theorem
   does not, and the second sentence is false under the stated assumptions: with `y = (1, 0, …, 0)`,
   one private anchor unit each and `p = 1/2`, `|μ̃| ≡ 2/n_a` and the size is 1 at every `n_a` (by
   hand, and exact computation for small `n_a`). The smallest repair is `>` for `≥`
   (Lean: `strict_quantile_test_valid`). Rejecting when the randomization p-value
   `Pr_0(|μ̃′| ≥ |μ̃|)` is at most `α` is also valid, for any design and statistic (Lean: `pval_valid`,
   `pval_test_valid`). Under the sharp null `μ̃ = ∑_r (T_r − p) b_r`, `E μ̃ = 0`, and the variance
   display after the theorem is right (Lean: `muTilde_null`, `E_muTilde_null`, `var_muTilde_null`).

5. **Remark 3 needs `r`-driven edges (minor).** The remark says `E′`, the edges that form under
   some assignment, is an exogenous graph consistent with `E`. Definition 2 lets `y_a` depend on
   which edges form, and an edge `(a, r) ∈ E′` can form or not depending on a treatment outside
   `E′_a`. Then two assignments that agree on `E′_a` give different outcomes, and Definition 1
   fails for `E′` (Lean: `everEdge_exog_counterexample`, two randomization units, the edge to the
   first forms iff the second is treated). For `r`-driven edges the remark holds (Lean:
   `isExogInterference_everEdge_of_rDriven`). The remark's trivial choice, the complete graph, is
   always consistent (by hand).

6. **Examples 2 and 3 print the wrong expectations (nit, minor).** Read with self-loops `E_aa = 1`
   (Remark 2) and HT's bracket set to `0` when `𝓡_a(T) = ∅`. Example 2 drops the `1/n_a = 1/2`:
   `E μ̂_HT = (y₁ − y₂)/2`; the conclusion (biased iff `y₁ ≠ y₂`) is unchanged (Lean:
   `Ex2.E_htEndog_and_tte`; nit). In Example 3 the printed case values multiply by `p^{|𝓡_a|}` where
   HT divides, and drop the `1/2`, so all four are wrong. The printed `y₂/16` is the average of the
   printed cases, so the error is in the cases, not in the averaging. The correct values at
   `T = (0, 0), (0, 1), (1, 0), (1, 1)` are `−y₁ − y₂`, `−y₁ + y₂`, `y₁` and `y₁ + 2y₂` (Lean:
   `Ex3.htEndog_cases`), so `E μ̂_HT = y₂/2`, not `y₂/16`. The bias is 8 times what the paper reports,
   and the qualitative point (biased iff `y₂ ≠ 0`) stands (Lean: `Ex3.E_htEndog_and_tte`; minor).
   Example 1 is right (`Ex1.E_htEndog_and_tte`), and so is the claim that ERL on the realized graph
   is HT with one randomization unit (`erlPost_eq_htEndog`). The text says each example has a single
   randomization unit, but Example 3 has two. Its conclusion still holds there: at `p = 1/2` with
   these degrees, ERL equals HT at all four assignments (exact computation;
   nit).

7. **Corollary 2's hypotheses are unsatisfiable under the Remark 2 self-loop convention
   `E_aa = 1`, and it inherits finding 3 (minor; by hand).** Corollary 2 keeps Theorem 2's (c),
   `W_l/|R_a| ≤ |w_ar|` for `r ∈ R_a`, and imposes `w_aa = 0`. Under the convention `E_aa = 1`,
   `a ∈ R_a`, so (c) forces `w_aa ≠ 0`: no instance satisfies the corollary. Remark 2 calls the
   convention typical, not required. Without self-loops the hypotheses are satisfiable, but then
   Definition 2 rules out a direct effect `γ_a ≠ 0` unless an edge's presence reveals `T_a`. The
   evident fix is to range (c) over `R_a \ {a}`, so this part alone would be a nit. It also has to be
   signed, as in finding 3, and that makes the severity minor. With both changes Theorem 2's proof
   applies to the summands `β̂_a Ŵ_a + γ̂_a` with `|γ̂_a| ≤ M/(p(1 − p))` added to Lemma 3's bound.
   Part (ii) also standardizes `μ̂^{u,c}` where it means `μ̂_uni` (nit). Not formalized.

8. **Typos (nit).** Theorem 3's power proof ends with a probability "`→ 1`" that should be
   "`→ 0`" (the probability of not rejecting). Appendix A's `x_a^post` has `e^pre` in its numerator,
   and its `μ̂^post` uses `x_a^pre` where §5 has `x_a^post`. Eq. (14) bounds `|∑_r w_ar c_ar|` by
   `(W_h/|R_a|)|V_a|`, which needs `c` supported on `V_a`, the same slip as finding 3's second typo.

9. **§5's variance proxy can be too small (remark; by hand and exact computation).** §5 builds
   confidence intervals for `μ̂` from the null variance of `μ̃` "as a proxy", and reports "only modest
   under-coverage" in simulations. No theorem claims more. The proxy can fail badly without any
   endogeneity. Take `n` independent pairs, each edge an anchor, `w = u = α = β = 1`, and `p = 1/10`.
   Then `μ̂ = μ̃` at every assignment, `n Var μ̂ = 361/9`, and the proxy's mean is `130/9` (exact), so
   the nominal 95% interval covers 76% of the time in the limit (by the law of large numbers for the
   proxy and the CLT for `μ̂`). At `p = 1/2` the same design is conservative.

## Severities

| Result | Verdict | Severity | Why |
|---|---|---|---|
| §3 exogeneity test (power) | corrected | major | The printed rejection region gives power 0 in the paper's own example; a reader would compute the wrong test and conclude exogeneity (finding 1). |
| Thm 1, Cor 1 | corrected | minor | The estimator can be undefined under the printed conditions, but only for mixed-sign `w` or `u` (finding 2). |
| Thm 2, Lemma 3 | corrected | minor | `|w|` for `w` in (c); the proof's step needs the sign (finding 3). |
| Thm 3 | corrected | minor | The printed rule's size can be 1; `>` for `≥` repairs it, and the proof mentions randomization (finding 4). |
| Remark 3 | corrected | minor | Needs `r`-driven edges (finding 5). |
| Example 3 | corrected | minor | Expectation off by a factor 8 (finding 6). |
| Example 2 | corrected | nit | A dropped `1/n_a` (finding 6). |
| Lemma 4 | conditional | remark | A cited result; the Lean version asks for pairwise, symmetric neighbourhoods. |
| Cor 2 | notFormalized | minor | Hypotheses unsatisfiable under the self-loop convention, and (c) must be signed (finding 7). |
| Thm 3 (power) | notFormalized | minor | Inherits the unsigned (c) (finding 3); a proof typo (finding 8). |
| Appendix A | notFormalized | nit | Typos (finding 8). |

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 1, Corollary 1 | `∑_r w_ar u_ar ≠ 0` for every `a` | `β̂_a` divides by `p(1 − p) ∑_r w_ar u_ar` | Omitted by the paper (finding 2) |
| Eq. (2) | `Cov(x_a, z_a) ≠ 0` | the same division | Stated in the paper |
| Lemma 2 | none added; `β̂_a = 0` in Lean if the covariance is 0 | | (e) and (f) are not used |
| Lemma 3, Theorem 2 | `W_l ≤ \|R_a\| w_ar` on `V_a` | lower bound on the denominator of `β̂_a` | Replaces the printed `\|w_ar\|` (finding 3). Asked only on `V_a`, where the paper has `R_a`, so it is not a strict strengthening |
| Theorem 2 (ii) | `p`, `W_l`, `W_h` and `M` fixed along the sequence | uniform constants | The paper says "constants bounded away from 0 and ∞", read as constants. If `p` may vary, `eventually_kolmogorov_dist_muHat_le` is narrower; `kolmogorov_dist_muHat_le` covers each `n` |
| Theorem 2 (ii) | `d_𝒜, d_𝓡 ≥ 1`; nonempty `𝒜` | rate arithmetic | Implied by the setting (`V_a ≠ ∅`) |
| Remark 3 | `r`-driven edges | finding 5 | Omitted by the paper |
| §2 ERL = HT | `0 < p < 1` | denominators | Regularity |
| Theorem 3, §3 tests | `α ≥ 0` | | Implied (`α ∈ (0, 1)`) |
| §3 power, both directions | `0 < p ≤ 1/2` | `p^n` is the smallest binomial probability | A choice of instance; the finding is stated for `p ≤ 1/2` only |
| Lemma 4 | symmetric neighbourhoods, and each pair `(aᵢ, aⱼ)` independent of the variables outside both | used in the proof of the bound | Extra; the paper only speaks of the "dependency degree". Independent families satisfy it (`isPairDependencyNeighborhood_singleton_of_iIndepFun`), as do strong dependency graphs |

Theorems 1 and 2 use only the footnote's anchor condition `E_ar(𝟏) = 1` on `G`. `d_𝒜` and `d_𝓡` are
any bounds on `|R_a|` and `|A_r|`.

## Not formalized

- **Theorem 3's power.** Not proved in Lean. By hand it holds with the signed (c): the null second
  moment of `μ̃` is `O(d_𝒜³ d_𝓡/n_a)` (eq. (15)), so `α c_α² ≤ E_0 μ̃²` gives `c_α → 0`, and `μ̃ − E μ̃ → 0`
  in probability by eqs. (14) and (16) and Chebyshev, while `|E μ̃|` stays away from 0. A Lean proof
  would need Theorem 2's variance argument again for `μ̃`.
- **Corollary 2.** See finding 7.
- **Remark 2.** A convention.
- **Appendix A and §5.** The ERL variance estimator, confidence intervals and the simulations. The §3
  t-test for `r`-driven edges was read, not checked further.

## Upstream search

Logs are in `~/data/experiment-lib/logs/upstream-search/`.

- **Ross's local-dependence Wasserstein bound (Lemma 4): present.** PaperLib's
  `ProbabilityTheory.IsPairDependencyNeighborhood.wassersteinEDist_one_sum_div_gaussianReal_le_ross`
  (`PaperLib/Probability/SteinMethod/DependencyGraph.lean`), with constant `√26`. PaperLib removed
  that module in v4.37.0, so `lemma_4` points to the attributed copy in
  `ExperimentLib/Probability/CentralLimitTheorem/PairDependencyW1.lean`. It is stated for the sum:
  with `σ` there equal to `n` times the paper's `σ`, and `√26 ≤ √28`, it is the paper's display. The
  same lemma in the paper's normalization is `Bipartite.ross_wasserstein_le` in
  `ExperimentLib/Papers/Harshaw/Ross.lean`, which this folder may not import. (Log:
  `2026-12-21-wbc-rederive-wasserstein.txt`.)
- **Kolmogorov bound for dependency graphs (Theorem 2 (ii)): present.** Causalean's
  `DepGraph.abs_map_depSum_Iic_sub_le` (Rinott), used through
  `ExperimentLib/Probability/RinottError.lean`.
- **Validity of randomization p-values (`pval_valid`): partial.** PaperLib's
  `ProbabilityTheory.measureReal_randomizationPValue_le`
  (`PaperLib/Statistics/Resampling/PermutationTest.lean`) is for a law invariant under a finite group
  and counts orbit points. A Bernoulli(`p`) design with `p ≠ 1/2` isn't invariant under such a group,
  and the p-value here weights assignments by the design, so it doesn't apply. LMLExplore's
  `EValues/Null/SuperUniform.lean` studies the class of super-uniform laws and doesn't prove that a
  given p-value is in it. (Logs: `2026-12-21-wbc-rederive-pvalue.txt`,
  `2026-12-21-wbc-exogeneity.txt`.)
- **Upper quantiles (`upperQuantile_strict_valid`): partial.** TauCeti's
  `MeasureTheory.Measure.upperQuantile` (`TauCeti/Probability/Quantile.lean`) is a quantile of a
  measure on `ℝ`. Using it means turning the finite design into a measure; the direct proof is short.
- **A binomial log-likelihood test and two-sided randomization p-values: absent.** Terms
  `binomial likelihood`, `two.?sided p`, `randomi[sz]ation test`, and `randomi[sz]ation inference`
  (log `2026-12-21-wbc-exogeneity.txt`) give nothing for them outside this folder.

## Modules

| File | Contents |
|---|---|
| `Setting.lean` | Definitions 1–3, Remarks 1 and 3, the linear model, eq. (1) |
| `Unbiased.lean` | Lemma 1, eqs. (2)–(3), Lemma 2, Theorem 1 and Corollary 1 with their counterexamples |
| `Examples.lean` | HT and ERL on the realized graph, Examples 1–3 |
| `Test.lean` | p-value validity, Theorem 3, its counterexample, the null mean and variance, the §3 test in p-value form |
| `ExogeneityTest.lean` | strict quantile rules, the §3 statistic, the printed test's validity and lack of power, the two-sided repair |
| `Lemma3Counterexample.lean` | Lemma 3 as printed fails where the estimator is defined |
| `Consistency.lean` | Lemma 3, Theorem 2 (variance, Chebyshev, Kolmogorov, CLT) |
| `Witness.lean` | witnesses for Theorems 1 and 2 and Corollary 1 |
| `Paper.lean` | the index, by the paper's numbering |

The witness for Theorems 1 and 2 (`Seq`) is genuinely endogenous: each analysis unit has two
private randomization units, the edge to the first always exists (the anchor) and the edge to the
second forms iff that unit is treated. With `w = 1/2`, `u = 𝟙` on the anchor, `α = 0`, `β = 1`
and `p = 1/2`, every hypothesis of Theorem 2 holds with `W_l = W_h = M = 1`, `d_𝒜 = 2`,
`d_𝓡 = 1`, `μ = 1` and `n_a Var μ̂ = 21/2` exactly (`Seq.nvar`).

## Re-check of the prior notes

The bipartite-experiments survey (`jrnold-projects/bipartite-experiments/docs/notes/phase4-estimator-survey.md`, §2.6) checked `Cov(x_a, z_a) = p(1 − p) ∑_r w_ar u_ar` under `r`-driven edges and anchor support.
That is right (Lemma 1); the survey did not note that the sum can vanish under the printed
conditions (finding 2), which matters only for mixed-sign `w` or `u`.

## Statement grades

Grades from the back-translation review of 2026-12-21, which covered the 34 aliases tagged then. The
entries for the aliases added or changed after it (`example_2`, `example_3`, `example_3_cases`,
`thm_1_counterexample_signed_u`, `cor_1_counterexample`, `lemma_3_counterexample`, `lemma_4`,
`thm_3_strict`, `thm_3_mean`, `exog_test_printed`, `exog_test`, `exog_power_counterexample`,
`exog_two_sided`, and `exog_two_sided_rejects`) were written by the agent that applied the review. A
second reader then graded them from the Lean and agreed
(`~/data/experiment-lib/logs/jrn-714/batch-2/new-statement-grades.md`).

```yaml
# Notation used in the back-translations. A: analysis units, R: randomization units, both finite,
# n = |A|. T: assignment in {0,1}^R; 1 all treated, 0 all control. E_ar(T): whether edge (a,r)
# forms. r-driven: E_ar(T) depends only on T_r. Anchor-at-1: G_ar implies E_ar(1) = 1.
# x_a = sum_r T_r E_ar(T) w_ar, y_a = alpha_a + beta_a x_a, z_a = sum_r u_ar T_r,
# W_a = sum_r w_ar E_ar(1), bhat_a = y_a (z_a - E z_a)/Cov(x_a, z_a),
# What_a = sum_r [T_r w_ar (E_ar(T) - c_ar)/p + w_ar c_ar], muhat = (1/n) sum_a bhat_a What_a.
# Division by zero is 0 in Lean.
- alias: def_1
  label: "Definition 1"
  grade: "matched"
  back_translation: |
    Definition. For a fixed bipartite graph e and outcomes Y_a(T): for all a, T, T', if T and T'
    agree on every r with e_ar = 1, then Y_a(T) = Y_a(T').
- alias: def_2
  label: "Definition 2"
  grade: "matched"
  back_translation: |
    Definition. For edge potential outcomes E_ar(T) and outcomes Y_a(T): for all a, T, T', if
    E_ar(T) = E_ar(T') for every r, and T_r = T'_r for every r with E_ar(T) = 1, then
    Y_a(T) = Y_a(T').
- alias: remark_1
  label: "Remark 1"
  grade: "matched"
  back_translation: |
    If E_ar(T) = e_ar for all a, r, T, then for any Y, Definition 2 for E holds if and only if
    Definition 1 for e holds.
- alias: remark_3_rdriven
  label: "Remark 3"
  grade: "repair"
  back_translation: |
    If E is r-driven and Y satisfies Definition 2 for E, then Y satisfies Definition 1 for the
    graph e' = {(a,r) : E_ar(T) = 1 for some T}.
- alias: remark_3_counterexample
  label: "Remark 3"
  grade: "counterexample"
  back_translation: |
    One analysis unit and two randomization units, E_a0(T) = T_1, E_a1 = 0, Y_a(T) = T_1. Y
    satisfies Definition 2 for E and does not satisfy Definition 1 for
    e' = {(a,r) : E_ar(T) = 1 for some T} = {(a,0)}.
- alias: erl_eq_ht
  label: "§2 ERL = HT"
  grade: "regularity"
  back_translation: |
    With a single randomization unit and 0 < p < 1, for any A, E, Y, and realized T, the ERL
    estimator on the realized graph equals the Horvitz-Thompson estimator on the realized graph.
    Both set the term of a unit with no realized edge to 0.
- alias: example_1
  label: "Example 1"
  grade: "matched"
  back_translation: |
    One analysis unit, one randomization unit, the edge forms if and only if T = 1, constant
    outcome y (any real), p = 1/2. Then E[HT] = y and the TTE of the constant outcome is 0.
- alias: example_2
  label: "Example 2"
  grade: "repair"
  back_translation: |
    Two analysis units and one randomization unit; edge 0 forms if and only if T = 1 and edge 1
    if and only if T = 0; constant outcomes y_0, y_1; p = 1/2. Then E[HT] = (y_0 - y_1)/2, the TTE
    is 0, and E[HT] differs from the TTE if and only if y_0 != y_1.
- alias: example_3
  label: "Example 3"
  grade: "repair"
  back_translation: |
    Two analysis and two randomization units; each unit has a self-loop, and unit 1 is also
    linked to randomization unit 0 if and only if T_0 = 1; constant outcomes y_0, y_1; T_0, T_1
    independent Bernoulli(1/2). Then E[HT] = y_1/2, the TTE is 0, and E[HT] differs from the TTE
    if and only if y_1 != 0.
- alias: example_3_cases
  label: "Example 3"
  grade: "repair"
  back_translation: |
    In the Example 3 design with constant outcomes and p = 1/2, for every T the HT estimator is
    -y_0 - y_1 at T = (0,0), -y_0 + y_1 at (0,1), y_0 at (1,0), and y_0 + 2 y_1 at (1,1).
- alias: example_3_case11
  label: "Example 3"
  grade: "repair"
  back_translation: |
    In the Example 3 design with constant outcomes and p = 1/2, at T = (1,1) the HT estimator
    equals y_0 + 2 y_1.
- alias: def3
  label: "Definition 3"
  grade: "matched"
  back_translation: |
    Definition. G is an anchor subgraph of E if E_ar(T) = 1 for every T whenever G_ar = 1.
- alias: eq_1
  label: "Eq. (1)"
  grade: "matched"
  back_translation: |
    For any E, w, alpha, beta, the TTE of the linear outcome is (1/n) sum_a W_a beta_a.
- alias: eq_1_endog
  label: "Eq. (1)"
  grade: "side result"
  back_translation: |
    For any E, w, alpha, beta, the linear outcome satisfies Definition 2 for E.
- alias: lemma_1
  label: "Lemma 1"
  grade: "matched"
  back_translation: |
    For any design on {0,1}^R with E[T_r] = p for all r and Cov(T_r, T_r') = 0 for r != r', and
    any functions s_r, v_r of T_r:
    Cov(sum_r s_r(T_r) T_r, sum_r v_r(T_r) T_r) = p(1-p) sum_r s_r(1) v_r(1).
- alias: lemma_1_anchor
  label: "Lemma 1"
  grade: "side result"
  back_translation: |
    If E is r-driven, G is anchor-at-1, the design is Bernoulli(p) with 0 <= p <= 1, and u is
    supported on G, then for every a: Cov(x_a, z_a) = p(1-p) sum_r w_ar u_ar.
- alias: eq_2
  label: "Eq. (2)"
  grade: "matched"
  back_translation: |
    For any design, the linear outcome, and a unit a with Cov(x_a, z_a) != 0: E[bhat_a] = beta_a,
    with z_a centred at its design mean.
- alias: eq_3
  label: "Eq. (3)"
  grade: "matched"
  back_translation: |
    If E is r-driven and the design is Bernoulli(p) with 0 < p <= 1, then for any w, c, and a:
    E[What_a] = W_a.
- alias: lemma_2
  label: "Lemma 2"
  grade: "matched"
  back_translation: |
    If E is r-driven, G is anchor-at-1, the design is Bernoulli(p) with 0 < p <= 1, u is
    supported on G, c_ar = 1{G_ar}, and the outcome is linear, then for every a:
    Cov(What_a, bhat_a) = 0. When Cov(x_a, z_a) = 0, bhat_a is identically 0 in Lean and the
    conclusion is trivial.
- alias: lemma_2_product
  label: "Lemma 2"
  grade: "side result"
  back_translation: |
    Under the hypotheses of lemma_2, for any h(T) that depends only on the coordinates outside
    V_a = {r : u_ar != 0}: E[(y_a + h)(z_a - E z_a) What_a] = beta_a Cov(x_a, z_a) W_a.
- alias: thm_1
  label: "Theorem 1"
  grade: "repair"
  back_translation: |
    If E is r-driven, G is anchor-at-1, the design is Bernoulli(p) with 0 < p < 1, u is supported
    on G, c_ar = 1{G_ar}, sum_r w_ar u_ar != 0 for every a, and the outcome is linear, then
    E[muhat] = (1/n) sum_a W_a beta_a.
- alias: thm_1_anchor
  label: "Theorem 1"
  grade: "repair"
  back_translation: |
    Under the hypotheses of thm_1 with G an anchor subgraph (edges exist under every T):
    E[muhat] equals the TTE of the linear outcome.
- alias: thm_1_counterexample
  label: "Theorem 1"
  grade: "counterexample"
  back_translation: |
    One analysis unit, three randomization units, all edges always present, G complete,
    w = (1,-1,1), u = (1,1,0), alpha = 0, beta = 1, p = 1/2, c_ar = 1{G_ar}. E is r-driven, G is
    an anchor subgraph, u >= 0 is supported on G and not identically 0, w != 0, and |w_ar| = 1.
    Yet Cov(x_a, z_a) = 0 (so bhat_a is undefined), E[muhat] = 0 with x/0 = 0, and TTE = 1.
- alias: thm_1_counterexample_signed_u
  label: "Theorem 1"
  grade: "counterexample"
  back_translation: |
    One analysis unit, two randomization units, all edges always present, G complete,
    w = (1/2, 1/2), u = (1, -1), alpha = 0, beta = 1, p = 1/2. E is r-driven, G is an anchor
    subgraph, u is supported on G and not identically 0, and w > 0. Yet Cov(x_a, z_a) = 0 and
    TTE = 1.
- alias: cor_1
  label: "Corollary 1"
  grade: "repair"
  back_translation: |
    Analysis and randomization units are the same set; y_a = alpha_a + beta_a x_a + gamma_a T_a;
    the hypotheses of thm_1 hold, and w_aa = u_aa = 0. Then the expectation of
    (1/n) sum_a [bhat_a What_a + T_a y_a/p - (1-T_a) y_a/(1-p)] equals the TTE of y.
- alias: cor_1_counterexample
  label: "Corollary 1"
  grade: "counterexample"
  back_translation: |
    Four units, every edge (self-loops included) always present, G the edges a != r; for the
    units a+1, a+2, a+3 (mod 4), w_a = (1, -1, 1) and u_a = (1, 1, 0); w_aa = u_aa = 0; p = 1/2.
    E is r-driven, G is an anchor subgraph, w != 0 on G, u >= 0 is supported on G and not
    identically 0 for any a. Yet Cov(x_a, z_a) = 0 for every a, and the TTE of y_a = x_a is 1.
- alias: lemma_3
  label: "Lemma 3"
  grade: "repair"
  back_translation: |
    Let H be: E r-driven; G anchor-at-1; u >= 0, supported on G, and not identically 0 for any a;
    0 < p < 1; W_l positive; W_l <= |R_a| w_ar (signed) whenever u_ar != 0; |R_a| |w_ar| <= W_h
    whenever E_ar(1) = 1; and |y_a(T)| <= M, where R_a = {r : E_ar(1) = 1}. Under H, with
    Bernoulli(p) and c_ar = 1{G_ar}, for every a and T:
    |bhat_a What_a| <= K |R_a|, K = M W_h/(p^2 (1-p) W_l).
- alias: lemma_3_dA
  label: "Lemma 3"
  grade: "side result"
  back_translation: |
    Under H (as in lemma_3), if |R_a| <= d_A for all a, then |bhat_a What_a| <= K d_A for every
    a and T.
- alias: lemma_3_counterexample
  label: "Lemma 3"
  grade: "counterexample"
  back_translation: |
    One analysis unit, three randomization units, all edges always present, G complete,
    w = (1, -1.01, 1)/3, u = (1, 1, 0), alpha = 0, beta = 1, p = 1/2. E is r-driven, G is an anchor
    subgraph, u >= 0 is supported on G and not identically 0, |R_a| = 3, 1/3 <= |w_ar| <= 1.01/3,
    |y_a| <= 1, and Cov(x_a, z_a) != 0. Yet at T = 1,
    |bhat_a What_a| > M W_h |R_a|/(p^2 (1-p) W_l) with M = W_l = 1 and W_h = 1.01.
- alias: lemma_4
  label: "Lemma 4"
  grade: "extra hypothesis"
  back_translation: |
    Let X_i, i in a finite set, be random variables on a probability space with finite fourth
    moments and mean 0, and let N_i be sets of size at most D with i in N_i, j in N_i if and only if
    i in N_j, X_i independent of (X_k : k not in N_i), and (X_i, X_j) independent of
    (X_k : k in neither N_i nor N_j). If s > 0 and s^2 = E[(sum_i X_i)^2], then
    W_1(law of sum_i X_i/s, N(0,1)) <= D^2/s^3 sum_i E|X_i|^3
    + sqrt(26) D^(3/2)/(sqrt(pi) s^2) sqrt(sum_i E X_i^4). With s = n sigma this is the paper's
    display with 26 for 28. The symmetry and the pairwise independence are extra.
- alias: thm_2_var
  label: "Theorem 2"
  grade: "repair"
  back_translation: |
    Under H (as in lemma_3), with |R_a| <= d_A for all a and |{a : E_ar(1) = 1}| <= d_R for all
    r: Var(muhat) <= K^2 d_A^3 d_R/n.
- alias: thm_2_chebyshev
  label: "Theorem 2"
  grade: "repair"
  back_translation: |
    Under H, the degree bounds, n > 0, and eps > 0:
    Pr[|muhat - TTE| >= eps] <= K^2 d_A^3 d_R/(n eps^2).
- alias: thm_2_kolmogorov
  label: "Theorem 2"
  grade: "repair"
  back_translation: |
    With A nonempty, under H, the degree bounds, and Var(muhat) > 0: for every s,
    |Pr[(muhat - TTE)/sqrt(Var muhat) <= s] - Phi(s)| <= err(k, n, B), where k = d_A d_R,
    B = 2 K d_A/(n sqrt(Var muhat)), and
    err(k,n,B) = k B/sqrt(2 pi) + 16 sqrt(n) k^(3/2) B^2 + 10 n k^2 B^3.
- alias: thm_2_clt
  label: "Theorem 2"
  grade: "repair"
  back_translation: |
    Take a sequence of experiments with nonempty A_t, and p, W_l, W_h, M fixed along it, each
    satisfying H with degree bounds d_A,t, d_R,t >= 1. If n_t Var(muhat_t) >= c > 0 for every t
    and d_A,t^10 d_R,t^4/n_t -> 0, then sup over s of
    |Pr[(muhat_t - TTE_t)/sqrt(Var muhat_t) <= s] - Phi(s)| tends to 0.
- alias: thm_3
  label: "Theorem 3"
  grade: "repair"
  back_translation: |
    For any design, E, w, u, c, alpha, and level a >= 0, let
    mut = (1/n) sum_a bhat_a sum_r w_ar c_ar. (i) For every T, mut computed from the linear
    outcome with beta = 0 equals mut computed from the constant outcomes alpha_a. (ii) With
    S = |mut| from the outcomes alpha_a and pv(T) = D{T' : S(T') >= S(T)}: Pr[pv(T) <= a] <= a.
- alias: thm_3_strict
  label: "Theorem 3"
  grade: "repair"
  back_translation: |
    For any design, E, w, u, c, alpha, and level a >= 0: (i) as in thm_3; (ii) with S = |mut| from
    the constant outcomes alpha_a and c_a = inf{c : Pr[c < S] <= a}: Pr[c_a < S] <= a.
- alias: thm_3_counterexample
  label: "Theorem 3"
  grade: "counterexample"
  back_translation: |
    One analysis and one randomization unit, edge always present, w = u = c = 1, outcome
    constant 1, p = 1/2. For every a in [0,1), with S = |mut| and c_a = inf{c : Pr[S > c] <= a}:
    c_a = 2 and Pr[S >= c_a] = 1.
- alias: thm_3_mean
  label: "Theorem 3 (null law)"
  grade: "matched"
  back_translation: |
    If E is r-driven, G is anchor-at-1, the design is Bernoulli(p) with 0 < p < 1, u is supported
    on G, and the outcomes are constants alpha_a, then for any w and c: E[mut] = 0.
- alias: thm_3_null
  label: "Theorem 3 (null law)"
  grade: "side result"
  back_translation: |
    If E is r-driven, G is anchor-at-1, the design is Bernoulli(p) with 0 < p < 1, u is supported
    on G, and the outcomes are constants alpha_a, then for any w, c, and every T:
    mut(T) = sum_r (T_r - p) b_r, b_r = (1/n) sum_a alpha_a C_a u_ar/(p(1-p) U_a), with
    C_a = sum_r w_ar c_ar and U_a = sum_r w_ar u_ar.
- alias: thm_3_var
  label: "Theorem 3 (null law)"
  grade: "matched"
  back_translation: |
    Under the hypotheses of thm_3_null:
    Var(mut) = (1/(p(1-p))) sum_r (sum_a alpha_a C_a u_ar/(n U_a))^2.
- alias: exog_test_printed
  label: "§3 exogeneity test"
  grade: "matched"
  back_translation: |
    Suppose E_ar(T) = e_ar for all a, r, T. For any design D, any statistic W(T, graph), and
    a >= 0, let q(T) = inf{c : D{T' : c < W(T', E(T))} <= a}. Then Pr[q(T) < W(T, E(T))] <= a.
- alias: exog_test
  label: "§3 exogeneity test"
  grade: "side result"
  back_translation: |
    Suppose E_ar(T) = e_ar for all a, r, T. For any design D, any statistic W(T, graph), and
    a >= 0: (i) W(T, E(T)) = W(T, e) for every T; (ii) with
    pv(T) = D{T' : W(T', e) >= W(T, e)}, Pr[pv(T) <= a] <= a. (The p-value form of the test.)
- alias: exog_power_counterexample
  label: "§3 exogeneity test (power)"
  grade: "counterexample"
  back_translation: |
    A and R nonempty, E_ar(T) = T_r, Bernoulli(p) with 0 < p <= 1/2, 0 <= a < 1, and
    W(T, e) = sum_a log[C(n_a, k_a) p^(k_a) (1-p)^(m_a)], where n_a, k_a and m_a count the
    neighbours, treated neighbours and untreated neighbours of a in e. E is r-driven and does depend
    on T. For every T, W(T, E(T)) <= inf{c : Pr[c < W(T', E(T))] <= a}, so the test that rejects when
    W is larger than the upper a quantile has rejection probability 0.
- alias: exog_two_sided
  label: "§3 exogeneity test (power)"
  grade: "repair"
  back_translation: |
    Suppose E_ar(T) = e_ar for all a, r, T. For any design, any statistic W(T, graph), and a >= 0,
    let p2(T) be twice the smaller of D{T' : W(T', E(T)) >= W(T, E(T))} and
    D{T' : W(T', E(T)) <= W(T, E(T))}. Then Pr[p2(T) <= a] <= a.
- alias: exog_two_sided_rejects
  label: "§3 exogeneity test (power)"
  grade: "repair"
  back_translation: |
    A nonempty, E_ar(T) = T_r, Bernoulli(p) with 0 < p <= 1/2, W the binomial log likelihood, and d
    the number of treated units in T. Then D{T' : W(T', E(T)) <= W(T, E(T))} <= p^d + (1-p)^d, so
    p2(T) <= a whenever 2(p^d + (1-p)^d) <= a.
```

## Proof sketches

```yaml
- label: "Definition 1"
  sketch: |
    A definition, `IsExogInterference`: for a fixed adjacency `e`, `Y_a(T) = Y_a(T')` whenever `T`
    and `T'` agree on the neighbours of `a`. There is nothing to prove.
- label: "Definition 2"
  sketch: |
    A definition, `IsEndogInterference`: `Y_a(T) = Y_a(T')` whenever every edge `E_ar` takes the
    same value at `T` and `T'` and the two assignments agree on the realized neighbours. There is
    nothing to prove.
- label: "Remark 1"
  sketch: |
    When `E_ar(T) = e_ar` for every `T`, the hypothesis of Definition 2 that the realized
    neighbourhoods coincide holds automatically, and agreement on the realized neighbours is
    agreement on the neighbours in `e`. Each direction of `endog_iff_exog_of_const` is then a
    rewrite.
- label: "Remark 3"
  sketch: |
    The printed claim fails: with two randomization units, let the edge to the first form exactly
    when the second is treated and let the outcome be the number of edges. The outcome satisfies
    Definition 2, but the graph of edges that can form contains only the first unit, and the outcome
    moves with the second (`everEdge_exog_counterexample`). The repair assumes `r`-driven edges:
    two assignments that agree on the ever-formed neighbours then give every edge of `a` the same
    value (an edge that never forms is absent under both), so Definition 2 applies
    (`isExogInterference_everEdge_of_rDriven`).
- label: "§2 ERL = HT"
  sketch: |
    With one randomization unit a realized neighbourhood is empty or that unit. An empty one makes
    both terms zero by the stated convention. Otherwise both terms reduce to the same function of
    `T`, checked at `T = 0` and `T = 1` (`erlPost_eq_htEndog`).
- label: "Example 1"
  sketch: |
    Expand the expectation over the two assignments of the single unit (`E_unit`). The edge forms
    only under treatment, where the estimator is `2y`, so the mean is `y`; the outcome is constant,
    so the total treatment effect is zero.
- label: "Example 2"
  sketch: |
    Evaluate the estimator at both assignments: it is `y₁` under treatment and `−y₂` under control,
    each after dividing by the two analysis units. Averaging gives `(y₁ − y₂)/2`, half the printed
    value, which drops the factor `1/n_a`. The outcomes are constant, so the treatment effect is zero
    (`Ex2.E_htEndog_and_tte`).
- label: "Example 3"
  sketch: |
    With self-loops, the first unit's neighbourhood is itself and the second's gains the first unit
    when it is treated. A case check shows that the estimator is linear in the two treatment
    indicators (`htEndog_eq`), so its mean is `y₂/2` (`Ex3.E_htEndog_and_tte`) and its four
    values follow (`htEndog_cases`). All four printed case values are wrong: they multiply by `p^{|R_a|}` where the
    estimator divides and drop `1/n_a`, which gives the printed `y₂/16`.
- label: "Definition 3"
  sketch: |
    A definition, `IsAnchor`: every edge of `G` exists under every assignment. There is nothing to
    prove.
- label: "Eq. (1)"
  sketch: |
    At the all-control assignment the exposure is zero and at the all-treated one it is the weighted
    degree, so the intercepts cancel and each unit contributes `β_a W_a(1)` (`tte_linear`). The
    linear outcome also satisfies Definition 2, since each summand depends only on whether the edge
    exists and, if it does, on that unit's treatment (`yLin_isEndog`).
- label: "Lemma 1"
  sketch: |
    Since `s_r(T_r) T_r = s_r(1) T_r`, both sums are linear in the treatment indicators. Expand the
    covariance bilinearly: cross terms vanish because the indicators are pairwise uncorrelated, and
    each diagonal term has variance `p(1 − p)` (`cov_sum_mul_ind_eq`). Under `r`-driven edges and an
    instrument supported on anchor edges this gives `p(1 − p) ∑_r w_ar u_ar` (`cov_x_zU_anchor`).
- label: "Eq. (2)"
  sketch: |
    Substitute the linear model into `E[y_a (z_a − E z_a)]`. The intercept term has mean zero and
    the slope term is `β_a Cov(x_a, z_a)` (`E_y_zeta`), so dividing by a nonzero covariance gives
    `β_a`. This holds for any design.
- label: "Eq. (3)"
  sketch: |
    Under `r`-driven edges `T_r e_ar(T) = T_r E_ar(1)`, so each summand of the roll-out degree is an
    affine function of `T_r`. Its mean under Bernoulli(`p`) is `w_ar E_ar(1)` for every choice of
    `c` (`E_WHat`).
- label: "Lemma 2"
  sketch: |
    Split the randomization units into the instrument's support `V_a` and its complement. Every
    `V_a` term of the roll-out degree is the constant `w_ar`, so that estimator reads only the
    complement, and the exposure splits the same way. Factoring expectations of the two blocks under
    the product design (`bern_E_block`) and using `E(z_a − E z_a) = 0` gives
    `E[y_a (z_a − E z_a) Ŵ_a] = β_a Cov(x_a, z_a) W_a(1)` (`E_y_zeta_WHat`), from which the zero
    covariance follows. The paper instead conditions on `T_{V_a}`; conditions (e) and (f) are not
    used.
- label: "Theorem 1"
  sketch: |
    The printed conditions allow `∑_r w_ar u_ar = 0`, for example `w = (1, −1, 1)` with
    `u = (1, 1, 0)`, or the default `w = (1/2, 1/2)` with `u = (1, −1)`. Then the slope estimator divides
    by zero (`Thm1CE.muHat_undefined_counterexample`, `Thm1SignedUCE.cov_eq_zero_counterexample`); the
    paper's step "by assumptions (e) and (f) this covariance is non-zero" is what fails. Assuming the sum
    is nonzero for every unit, the covariance is nonzero by `cov_x_zU_anchor`. Each summand's mean is then
    `β_a W_a(1)` by the product identity `E_y_zeta_WHat`, and averaging and applying eq. (1) gives the
    total treatment effect (`E_muHat_eq`).
- label: "Corollary 1"
  sketch: |
    The indirect part repeats Theorem 1: the direct effect `γ_a T_a` enters the product identity as
    an extra term that does not read `V_a`, because `u_aa = 0`. For the direct-effect estimator,
    `w_aa = 0` makes the exposure independent of `T_a`, so the two block expectations factor and
    `E γ̂_a = γ_a` (`E_muHatUni_eq_tte`). The correction `∑_r w_ar u_ar ≠ 0` is needed here too: on four
    units with `w = (1, −1, 1)` and `u = (1, 1, 0)` on the other three units, every covariance is zero
    (`Cor1CE.cov_eq_zero_counterexample`).
- label: "Lemma 3"
  sketch: |
    With `W_l ≤ |R_a| w_ar` on the instrument's support and `u ≥ 0`, the denominator satisfies
    `|R_a| ∑_r w_ar u_ar ≥ W_l ∑_r u_ar`, which gives `|β̂_a| ≤ M |R_a|/(p(1 − p) W_l)`. A term by
    term bound on the roll-out degree, split by whether the edge is in `R_a` and in `G`, gives
    `|Ŵ_a| ≤ W_h/p`. The product is the lemma (`abs_muA_le`). The printed bound on `|w_ar|` does
    not give the first step: with `w = (1, −1.01, 1)/3` and `u = (1, 1, 0)` the denominator is nearly
    zero and the summand at `T = 𝟏` exceeds the bound (`Lemma3CE.bound_counterexample`).
- label: "Lemma 4"
  sketch: |
    The Lean alias is a copy of PaperLib's theorem, so this is its route rather than the paper's, which
    cites Ross. Rescale to variance one. Stein's equation for a Lipschitz test function bounds the
    Wasserstein distance by two terms: a Taylor remainder, which local dependence bounds by the third
    moments, and the deviation of `∑_i X_i ∑_{j ∈ N_i} X_j` from its mean, which Cauchy–Schwarz and
    the pairwise independence bound by the fourth moments
    (`integral_sum_neighborhood_mul_sub_sq_le`). The constant found is `√8`, which is relaxed to `√26`
    (`wassersteinEDist_one_sum_div_gaussianReal_le_ross`).
- label: "Theorem 2"
  sketch: |
    The printed condition (c) bounds `|w_ar|`, which allows `∑_r w_ar u_ar` to vanish, so the proof
    assumes the signed lower bound on the instrument's support. Each summand reads only `T_{R_a}`
    (`muA_reads`), is bounded by Lemma 3, and shares units with at most `d_A d_R` summands
    (`depCount_le`). The local-dependence variance bound `Saturation.var_sum_le_of_local` and
    Chebyshev give part (i). For part (ii) Rinott's Kolmogorov bound for dependency graphs
    (`DepGraph.abs_map_depSum_Iic_sub_le`) replaces the paper's Wasserstein bound from Ross, and
    `rinottErr_rate` shows it is at most a constant times `d_A^5 d_R^2/√n_a`.
- label: "Theorem 3"
  sketch: |
    "Reject if `|μ̃| ≥ c_α`" is not level `α` when the null law has atoms: with one unit of each kind
    and `y = 1`, `|μ̃|` is identically 2 and the rule always rejects
    (`upperQuantile_rule_not_level`). The first repair replaces `≥` by `>`. Take the assignment with the
    smallest statistic among those above the quantile; some `c` with `Pr[S > c] ≤ α` lies strictly below
    its value, so every rejecting assignment has `S > c` (`upperQuantile_strict_valid`). The second repair
    rejects when the randomization p-value is at most `α`: the assignments with p-value at most `α` all
    lie at or above the one with the smallest statistic, so their probability is at most its p-value
    (`pval_valid`). Under the sharp null the observed statistic is the one computed from `y_a = α_a`
    (`pval_test_valid`).
- label: "Theorem 3 (null law)"
  sketch: |
    Under the sharp null the outcome is the intercept, the design mean of `z_a` is `p ∑_r u_ar`, and
    the covariance is given by `cov_x_zU_anchor`. Exchanging the two sums writes the statistic as
    `∑_r (T_r − p) b_r` (`muTilde_null`), whose mean is zero because `E T_r = p` (`E_muTilde_null`). Lemma 1 applied to the coefficients `b_r` then gives the
    variance display (`var_muTilde_null`).
- label: "§3 exogeneity test"
  sketch: |
    Under the null the realized graph does not depend on the assignment, so the null law computed on the
    observed graph is the same at every assignment. Validity of the printed rule is then the strict
    quantile lemma `upperQuantile_strict_valid`, for any statistic (`exog_upper_rule_valid`). The p-value
    form is `pval_valid` (`exog_test_valid`). Both are about size only.
- label: "§3 exogeneity test (power)"
  sketch: |
    Let edges form iff the randomization unit is treated. Every realized neighbour is treated, so each
    unit's binomial probability is `p^{n_a}` (`binomTerm_of_all_treated`). For `p ≤ 1/2` that is the
    smallest value the term can take, because `C(n, k) ≥ 1` and `1 − p ≥ p` (`pow_deg_le_binomTerm`), so
    the observed statistic is the null minimum and never exceeds an upper quantile at level `α < 1`
    (`not_upperQuantile_lt_of_forall_le`). The paper gives no argument for power; it notes a departure
    from the binomial benchmark without saying in which direction. The repair uses both tails: a union
    bound at level `α/2` each gives validity (`pvalTwo_valid`). In the example another assignment does as
    badly only if it treats all or none of the `d` treated units, since otherwise the inequality is strict
    (`pow_deg_lt_binomTerm`), which has probability at most `p^d + (1 − p)^d` (`bern_Pr_block_const_le`).
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.WangBakhitovCoey.Paper`: succeeds (7,417 jobs). The remaining
  warnings in the folder are deprecations and one style lint.
- `scripts/axcheck.sh WangBakhitovCoey`: 49/49 aliases, 0 failed, 0 vacuous, 0 missing witnesses.
- `tests/test_exact_wang_bakhitov_coey.py`: 184 passed.
- Review: re-derivation from the LaTeX and back-translation on 2026-12-21, by separate agents; their
  fixes are applied here. The re-derivation found findings 1 and 9. It took departures from
  exogeneity to make `W` small in general, which the second footnote example contradicts, so the
  repair here is two-sided rather than lower-tailed.
