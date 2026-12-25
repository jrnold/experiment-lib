# Proof check: Lu, Shi & Ding, "Estimating within-cluster and between-cluster spillover effects in randomized saturation designs" (arXiv:2603.19573)

Lean: `ExperimentLib/Papers/LuShiDing/` (namespace `ExperimentLib.LuShiDing`). `Paper.lean` indexes
the results by the paper's numbering, with 52 `paper_result` and 12 `paper_witness` aliases; all 64
use only `propext`, `Classical.choice`, and `Quot.sound` (`scripts/axcheck.sh LuShiDing`). Python
mirror: `tests/test_exact_lu_shi_ding.py` (30 tests; what each finding rests on is said there).

Source: arXiv v2 (latest on 2026-12-11), LaTeX source in
`~/data/experiment-lib/papers/2603.19573/src/rsd_20260524.tex`, licence
CC BY-NC-SA 4.0 (so `formalPapers := .ineligible`). Main-text equations run (1)–(4): (1)–(2)
define `S` and `H`, (3) is `DE`, (4) is the non-degeneracy condition. The supplement has Lemmas
A.1–A.3 and Theorem S1.

Read from: LaTeX source. The outline backfill read it on 2026-12-24; the original check also used
the LaTeX source, as the paragraph above records.

## Summary

The main conclusions hold for the Horvitz–Thompson (HT) estimators, and most are proved. The HT
estimators are unbiased, Theorem 4.1 is an exact identity for them, both the HT and the Hájek
estimators are consistent under Assumptions 1–4, the Hájek linearization behind Theorem 4.1 holds,
and the HT parts of Corollary 5.1 hold when the joint exposure probabilities are bounded away from
zero. Not proved: the joint central limit theorem for the eight estimators, normality of the Hájek
estimators, and their variance estimators.

Errors, most serious first:

1. **The proofs use a dependency graph that is too small (moderate).** Exposures of villages
   `2m + 1` steps apart can be dependent under the two-stage design, and the proofs of Lemma A.1,
   Theorem 4.2, and Theorem S1 use range `2m`. The conclusions survive. The norm bound of Lemma A.1
   is true as printed, by a different argument (both facts are proved in Lean).
2. **Theorem S1's displayed `V̄` is a product of variances, not of standard deviations (minor).** As
   printed it falls below the variance; with square roots the inequality holds (Lean). The theorem
   also omits the hypothesis `πᵢⱼ > 0`.
3. **Remark 5.1's first sentence is false as printed (minor).** A bounded number of pairs with
   `πᵢⱼ = 0` does not prevent consistent variance estimation (exact computation and a hand
   argument).
4. **Lemma A.3's proof undercounts tuples (nit),** and there are notational slips in the proofs (nit).

Remarks: Corollary 5.1's `πᵢⱼ > 0` fails for some cells in sublocations of two or three villages; the
Cauchy–Schwarz estimator is conservative only asymptotically; Assumption 3's display does not bound
how many villages can be close to one village; the propensities reported in the application do not
match the stated design.

## Paper outline

Backfilled on 2026-12-24, after the Lean, from the LaTeX source. Statements are copied by line
range with TeX comments dropped; a few lines are broken so that the outline check does not read
inequalities as template placeholders.

```yaml
estimand: "bar Y(a,s,h;Gamma) = n^{-1} sum_i gamma_i(a,s,h) Y_i(a,s,h) and its contrasts (conditional, in-policy, and policy-specific direct, within-cluster, and between-cluster indirect effects)"
settings:
  finite_design:
    random: "the assignment vector A (first-stage saturations, then village treatments)"
    fixed: "potential outcomes, sublocations, closeness sets, weights"
    law: "the Design Mechanism; a general policy psi in Sections 2.3 and 3.2"
    results: ["Design Mechanism", "Section 1, exposure mapping", "Section 1, village network", "Equation (1)", "Equation (2)", "Equation (3)", "Section 2.2, WIE display", "Section 2.2, BIE display", "Section 2.2, H independent of (A,S)", "Section 2.3, policy-specific estimands", "Section 3, propensity score", "Section 3.1, unbiasedness", "Section 3.2, unbiasedness", "Section 3.1, Hájek decomposition", "Section 4.2, Lambda matrices and centred outcomes", "Theorem 4.1", "Section 5.1, variance estimator", "Remark 5.1", "Section 5.3"]
  asymptotic_sequence:
    random: "the assignment vector A"
    fixed: "a sequence of finite populations and networks indexed by n"
    law: "the Design Mechanism, with n growing and Delta and m fixed"
    results: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Theorem 4.2", "Equation (4)", "Corollary 5.1", "Lemma A.1", "Theorem S1", "Section 5.1, conservative estimator"]
  dependency_graph:
    random: "variables indexed by the vertices of a dependency graph"
    fixed: "the graph and the constants c"
    law: "any law for which the graph is a dependency graph"
    results: ["Lemma A.2", "Lemma A.3"]
  application:
    random: "none modelled: an observed experiment"
    fixed: "the Egger et al. data"
    law: "propensity scores by 100,000 Monte Carlo draws"
    results: ["Section 6"]
results:
  - label: "Design Mechanism"
    kind: "definition"
    source: "own"
    statement: |  # tex lines 293
      The randomized saturation design we analyze includes two stages. In the first stage, the sublocations are randomly assigned to high- and low-saturation clusters with probability $1/2$ each. In the second stage, for villages in sublocations assigned to high saturation clusters, $A_i=1$ with probability $2/3$, and for villages in sublocations assigned to low saturation clusters, $A_i=1$ with probability $1/3$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 1, exposure mapping"
    kind: "definition"
    source: "own"
    statement: |  # tex lines 301-303, 304-311
      d_i(\bA) = (A_{i}, S_{i}, H_{i}),
      \]
      where $A_i$ is the village $i$'s own treatment, $S_i$ summarizes the treatment status of other villages in the same sublocation as village $i$, capturing within-sublocation exposure, and $H_i$ summarizes the treatment status of nearby villages located in different sublocations, capturing between-sublocation exposure. $d_i(\cdot)$ is also a function of the administrative sublocation and geographical relationship, which are treated as fixed. The randomized saturation design determines $A_i$. We define $S_i$ and $H_i$ below. For each village $i$, we write $S_i$ as
      \[
      S_{i} = f_i\{A_{j}: k_j=k_i, j\neq i\},
      \]
      which is a function of the treatment assignments of other villages within the same sublocation. The mapping $f_i$ is allowed to vary across units because different villages may differ in which within-sublocation neighboring treatments matter and how those treatments are aggregated into their potential outcomes. Similarly, we write $H_i$ as
      \[
      H_{i} = g_i\{A_j: k_j\neq k_i, ~ j\in\cG_{i}\},
      \]
      which is a function of the treatment assignments of nearby villages outside $i$'s sublocation. The mapping $g_i$ may also vary across units, allowing the relevant between-sublocation exposure structure to vary across villages. Under a correctly specified exposure mapping $d_i(\cdot)$, we assume that $Y_i(\ba)=Y_i(\ba^{\prime})$ whenever $d_i(\ba)=d_i(\ba^{\prime})$. That is, once the exposure mapping values are fixed, further details of the full assignment vector do not affect village $i$'s outcome. We may therefore write the potential outcome as $Y_i(a,s,h)$ for $(a,s,h)$ in the support of the exposure mapping.
    inherits: []
    depends_on: []
    readings:
      - choice: "how S_i and H_i are defined when there are no sublocation mates or no nearby village outside the sublocation"
        reading: "Assumption 2 excludes such villages"
        evidence: "the ratios in (1) and (2) are 0/0 there, and S_i or H_i is then constant, so some pi_i(a,s,h) is 0"
  - label: "Section 1, village network"
    kind: "definition"
    source: "own"
    statement: |  # tex lines 322
      Based on the definitions in~\eqref{eqn::Si_example} and~\eqref{eqn::Hi_example}, village exposures are dependent if the corresponding villages are either in the same sublocation or geographically close. To formalize this dependence structure, we define an aggregated village network, denoted by $\cB$, together with its induced graph. We say that village $j$ is connected to village $i$ in the network if either (i) the two villages belong to the same sublocation, that is, $k_j=k_i$, or (ii) village $j$ is geographically close to village $i$, that is, $j\in \cG_i$. This relation induces a graph whose nodes are villages, with an edge between two nodes if and only if the corresponding villages are connected. Let $\bB$ denote the adjacency matrix of this graph, so that $\bB_{ij}=1$ if villages $i$ and $j$ are connected, and $\bB_{ij}=0$ otherwise. We say that villages $i$ and $j$ are within graph distance $m$ if there exists a path between them of length at most $m$ in this graph.
    inherits: []
    depends_on: ["Section 1, exposure mapping"]
    readings:
      - choice: "whether closeness is symmetric"
        reading: "symmetric: B is the adjacency matrix of an undirected graph"
        evidence: "line 322 puts an edge between two nodes iff the villages are connected"
  - label: "Equation (1)"
    kind: "definition"
    source: "own"
    statement: |  # tex lines 315
      S_{i} &=& \indicator\left\{\frac{\sum_{j\neq i}\indicator\{k_j=k_i\} A_{j}}{\sum_{j\neq i}\indicator\{k_j=k_i\}} > \frac{1}{2}\right\}, \label{eqn::Si_example} \\
    inherits: []
    depends_on: ["Section 1, exposure mapping"]
    readings: []
  - label: "Equation (2)"
    kind: "definition"
    source: "own"
    statement: |  # tex lines 316
      H_{i} &=& \indicator \left\{\frac{\sumj \indicator\{k_j\neq k_i, j\in\cG_{i}\}A_{j}}{\sumj \indicator\{k_j\neq k_i, j\in\cG_{i}\}} > \frac{1}{2}\right\}. \label{eqn::Hi_example}
    inherits: []
    depends_on: ["Section 1, exposure mapping"]
    readings: []
  - label: "Equation (3)"
    kind: "definition"
    source: "own"
    statement: |  # tex lines 382-387
      \begin{eqnarray}
      \de &=& n^{-1}\sumi E\left\{Y_{i}(1,S_{i},H_{i})\mid A_i=1\right\} - n^{-1}\sumi E\left\{Y_{i}(0,S_{i},H_{i})\mid A_{i}=0\right\} \label{eq::DE} \\
      &=& n^{-1}\sumi \sum_{s=0,1} \sum_{h=0,1} \pr(S_i=s,H_i=h\mid A_i=1)Y_i(1,s,h) \notag\\
      &&- n^{-1}\sumi \sum_{s=0,1} \sum_{h=0,1} \pr(S_i=s,H_i=h\mid A_i=0)Y_i(0,s,h), \notag
      \end{eqnarray}
      where the expectations in~\eqref{eq::DE} are taken with respect to the conditional distribution of $(S_i,H_i)$ given $A_i=a$, for $a=0,1$. $\de$ represents the \textit{marginal direct effect} of treatment $A_{i}$, marginalizing over the distribution of treatments for all other villages. Therefore, by definition, $\de$ depends on the treatment assignment mechanism through the conditional distributions $\pr(S_i, H_i\mid A_i)$.
    inherits: []
    depends_on: ["Design Mechanism", "Section 1, exposure mapping", "Equation (1)", "Equation (2)"]
    readings: []
  - label: "Section 2.2, WIE display"
    kind: "definition"
    source: "own"
    statement: |  # tex lines 391-395
      \begin{eqnarray*}
      \wie(a) &=& n^{-1}\sumi E\left\{Y_{i}(a,1,H_{i})\mid (A_{i},S_{i}) = (a,1)\right\} - n^{-1}\sumi E\left\{Y_{i}(a,0,H_{i})\mid (A_{i},S_{i}) = (a,0)\right\} \\
      &=& n^{-1}\sumi \sum_{h=0,1}\pr(H_i=h\mid A_i=a,S_i=1)Y_i(a,1,h) \\
      &&- n^{-1}\sumi \sum_{h=0,1}\pr(H_i=h\mid A_i=a,S_i=0)Y_i(a,0,h).
      \end{eqnarray*}
    inherits: []
    depends_on: ["Design Mechanism", "Equation (1)", "Equation (2)"]
    readings: []
  - label: "Section 2.2, BIE display"
    kind: "definition"
    source: "own"
    statement: |  # tex lines 401-405
      \begin{eqnarray*}
      \bie(a) &=& n^{-1}\sumi E\left\{Y_{i}(a,S_{i},1)\mid (A_{i},H_{i}) = (a,1)\right\} - n^{-1}\sumi E\left\{Y_{i}(a,S_{i},0)\mid (A_{i},H_{i}) = (a,0)\right\} \\
      &=& n^{-1}\sumi \sum_{s=0,1} \pr(S_i=s\mid A_i=a,H_i=1)Y_i(a,s,1) \\
      &&- n^{-1}\sumi \sum_{s=0,1}\pr(S_i=s\mid A_i=a,H_i=0)Y_i(a,s,0).
      \end{eqnarray*}
    inherits: []
    depends_on: ["Design Mechanism", "Equation (1)", "Equation (2)"]
    readings: []
  - label: "Section 2.2, H independent of (A,S)"
    kind: "result"
    source: "own"
    statement: |  # tex lines 391-395, 401-405
      \begin{eqnarray*}
      \wie(a) &=& n^{-1}\sumi E\left\{Y_{i}(a,1,H_{i})\mid (A_{i},S_{i}) = (a,1)\right\} - n^{-1}\sumi E\left\{Y_{i}(a,0,H_{i})\mid (A_{i},S_{i}) = (a,0)\right\} \\
      &=& n^{-1}\sumi \sum_{h=0,1}\pr(H_i=h\mid A_i=a,S_i=1)Y_i(a,1,h) \\
      &&- n^{-1}\sumi \sum_{h=0,1}\pr(H_i=h\mid A_i=a,S_i=0)Y_i(a,0,h).
      \end{eqnarray*}
      \begin{eqnarray*}
      \bie(a) &=& n^{-1}\sumi E\left\{Y_{i}(a,S_{i},1)\mid (A_{i},H_{i}) = (a,1)\right\} - n^{-1}\sumi E\left\{Y_{i}(a,S_{i},0)\mid (A_{i},H_{i}) = (a,0)\right\} \\
      &=& n^{-1}\sumi \sum_{s=0,1} \pr(S_i=s\mid A_i=a,H_i=1)Y_i(a,s,1) \\
      &&- n^{-1}\sumi \sum_{s=0,1}\pr(S_i=s\mid A_i=a,H_i=0)Y_i(a,s,0).
      \end{eqnarray*}
    inherits: []
    depends_on: ["Design Mechanism", "Section 2.2, WIE display", "Section 2.2, BIE display"]
    readings:
      - choice: "the paper states no independence of H_i and (A_i, S_i)"
        reading: "the formalization's own remark: it simplifies the two displays quoted here"
        evidence: "no sentence outside TeX comments asserts it; lines 425-430, which discuss a related simplification, are commented out"
  - label: "Section 2.3, policy-specific estimands"
    kind: "definition"
    source: "own"
    statement: |  # tex lines 435-441
      In this section, we further define estimands that are specific to a hypothetical treatment assignment mechanism that could differ from the observed one, similar to \cite{hudgens2008toward}. For a specific treatment assignment policy $\psi$, define the policy-specific direct effect $\de_{\psi}$, within-cluster indirect effect $\wie_{\psi}$, and between-cluster indirect effect $\bie_{\psi}$ as follows
      \begin{eqnarray*}
      \de_{\psi} &=& n^{-1}\sumi E_{\psi}\{Y_i(1,S_i,H_i)\mid A_i=1\} - n^{-1}\sumi E_{\psi}\{Y_i(0,S_i,H_i)\mid A_i=0\}, \\
      \wie_{\psi}(a) &=& n^{-1}\sumi E_{\psi}\left\{Y_{i}(a,1,H_{i})\mid (A_{i},S_{i}) = (a,1)\right\} - n^{-1}\sumi E_{\psi}\left\{Y_{i}(a,0,H_{i})\mid (A_{i},S_{i}) = (a,0)\right\}, \\
      \bie_{\psi}(a) &=& n^{-1}\sumi E_{\psi}\left\{Y_{i}(a,S_{i},1)\mid (A_{i},H_{i}) = (a,1)\right\} - n^{-1}\sumi E_{\psi}\left\{Y_{i}(a,S_{i},0)\mid (A_{i},H_{i}) = (a,0)\right\},
      \end{eqnarray*}
      where the expecatation $E_{\psi}(\cdot \mid \cdot)$ is taken under the distribution induced by policy $\psi$. Thus, in the definition of $\de_{\psi}$, the expectations average over the conditional distribution of $(S_i,H_i)$ given $A_i=a$ for $a=0,1$. In the definition of $\wie_{\psi}$, they average over the conditional distribution of $H_i$ given $(A_{i},S_{i}) = (0,s)$ for $s=0,1$, and similarly for $\bie_{\psi}$. In particular, if we take $\psi$ as the treatment policy implemented in the study, the above effects recover the in-policy causal estimands we defined in the previous section.
    inherits: []
    depends_on: ["Section 1, exposure mapping"]
    readings: []
  - label: "Section 3, propensity score"
    kind: "definition"
    source: "own"
    statement: |  # tex lines 449
      We start by introducing the propensity score. For a given exposure mapping level $(a,s,h)$, define the propensity score as $\pscore{i}(a,s,h)=\pr(A_{i}=a, S_{i}=s, H_{i}=h)$. These propensity scores are determined by both the experimental design and the village network structure. In principle, they depend deterministically on the treatment assignment mechanism and definition of the exposure mapping, but analytically calculating them can be infeasible as the treatment space grows. A practical alternative is to approximate these probabilities using Monte Carlo simulation: we draw $A$ from the treatment assignment mechanism, and calculate $A, S, H$ according to \eqref{eqn::Si_example} and \eqref{eqn::Hi_example}. Then we can estimate $\pi_i$ by the empirical frequency of simulated exposures. We next introduce the inverse propensity score weighted estimators in the following subsections.
    inherits: []
    depends_on: ["Design Mechanism", "Section 1, exposure mapping"]
    readings:
      - choice: "whether pr averages over the first-stage saturation draw or conditions on it"
        reading: "unconditional: both stages of the Design Mechanism are random"
        evidence: "line 330 makes treatment assignment the only randomness and line 449 draws A from the treatment assignment mechanism; line 542 ('conditional on the randomization') and the pr(A_i=1) spread in the application (line 729, std 0.167) point the other way, see the entry for Assumption 4"
  - label: "Section 3.1, unbiasedness"
    kind: "result"
    source: "own"
    statement: |  # tex lines 453-464
      \begin{eqnarray*}
      \bar{Y}(a,s,h) &=& n^{-1}\sumi Y_{i}(a,s,h),
      \end{eqnarray*}
      for given $(a,s,h)$. Consider the Horvitz--Thompson estimator
      \begin{eqnarray*}
      \hat{Y}^{\horthom}(a,s,h) &=& n^{-1}\sumi\frac{ \bbI_{i}(a,s,h)}{ \pscore{i}(a,s,h)}Y_{i},
      \end{eqnarray*}
      and the H\'{a}jek estimator
      \begin{eqnarray*}
      \hat{Y}^{\haj}(a,s,h) &=& n^{-1}\sumi\frac{ \bbI_{i}(a,s,h) }{ \pscore{i}(a,s,h)}Y_{i} \Big / n^{-1}\sumi\frac{ \bbI_{i}(a,s,h)}{ \pscore{i}(a,s,h)},
      \end{eqnarray*}
      where $\bbI_{i}(a,s,h)=\indicator\{A_{i}=a,S_{i}=s,H_{i}=h\}$ is the indicator for the exposure mapping level $(a,s,h)$. Under randomization, the estimator $\hat{Y}^{\horthom}(a,s,h)$ is unbiased to $\bar{Y}(a,s,h)$. The H\'{a}jek estimator $\hat{Y}^{\haj}(a,s,h)$ is not unbiased in finite samples but is consistent to $\hat{Y}^{\haj}(a,s,h)$ and generally has more stable finite sample performance. Therefore, the corresponding Horvitz--Thompson estimators are unbiased, and the H\'{a}jek estimators are consistent.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: ["Section 3, propensity score"]
    readings:
      - choice: "the conditions for consistency, which the sentence does not give"
        reading: "consistency is asymptotic; it is proved under Assumptions 1-4, those of Theorem 4.2"
        evidence: "the sentence gives no asymptotic regime; Section 4 states Assumptions 1-4 before its consistency result, Theorem 4.2"
      - choice: "the positivity needed for unbiasedness"
        reading: "pi_i(a,s,h) > 0 for all i"
        evidence: "the estimator divides by pi_i; Assumption 2 is stated later, in Section 4.1"
      - choice: "'consistent to hat Y^haj' in line 464"
        reading: "consistent for bar Y(a,s,h)"
        evidence: "a typo: an estimator is not consistent for itself"
  - label: "Section 3.2, unbiasedness"
    kind: "result"
    source: "own"
    statement: |  # tex lines 475, 477-479, 487-497
      We next propose to use a policy-specific re-weighting to estimate the policy-specific effects. Under different policies, the joint distribution of $(A_i,S_i,H_i)$ will, in general, differ. For a given policy of interest, the policy-specific causal effects are defined as marginal expectations of the potential outcomes, where the marginalization is taken with respect to the policy-induced distribution of $(A_i,S_i,H_i)$, as defined in Sections~\ref{subsec::in_policy_estimand}~and~\ref{subsec::policy_specific_estimand}. Each estimand involves a reweighted average of potential outcomes $\bar{Y}(a,s,h;\Gamma) = n^{-1} \sumi \gamma_i(a,s,h)Y_i(a,s,h)$  indexed by $\Gamma = \{\gamma_i(a,s,h): i = 1,\dots,n; a,s,h = 0,1\}$, where the weights depend on the distribution of $(A_i,S_i,H_i)$ under a specific policy. Accordingly, to estimate these effects, we construct a class of reweighting estimators that account for the policy-induced exposure distribution.
      \begin{eqnarray*}
      \hat{Y}^{\horthom}(a,s,h;\Gamma) &=& n^{-1}\sumi\frac{ \bbI_{i}(a,s,h)\gamma_i(a,s,h)}{ \pscore{i}(a,s,h)}Y_{i},
      \end{eqnarray*}
      \begin{eqnarray*}
      \gamma_{i,\psi}^{\de}(a,s,h) &=& \pr_{\psi}(S_i=s,H_i=h\mid A_i=a), \\
      \gamma_{i,\psi}^{\wie}(a,s,h) &=& \pr_{\psi}(H_i=h\mid A_i=a, S_i=s), \\
      \gamma_{i,\psi}^{\bie}(a,s,h) &=& \pr_{\psi}(S_i=s\mid A_i=a, H_i=h).
      \end{eqnarray*}
      These probabilities describe the distribution of $(S_i,H_i)$ under a specific policy $\psi$, which serve as reweighting terms in our estimators. For either the Horvitz--Thompson or H\'{a}jek estimator ($*\in\{\horthom,\haj\}$), we then define the corresponding estimators for the policy-specific causal effects as:
      \begin{eqnarray*}
      \hat{\de}_{\psi}^{*} &=& \sum_{s,h=0,1} \{\hat{Y}^{*}(1,s,h;\Gamma_{\psi}^{\de})  - \hat{Y}^{*}(0,s,h;\Gamma_{\psi}^{\de})\}, \\
      \hat{\wie}_{\psi}^{*}(a) &=& \sum_{h=0,1} \{\hat{Y}^{*}(a,1,h;\Gamma_{\psi}^{\wie}) - \hat{Y}^{*}(a,0,h;\Gamma_{\psi}^{\wie})\}, \\
      \hat{\bie}_{\psi}^{*}(a) &=& \sum_{s=0,1} \{\hat{Y}^{*}(a,s,1;\Gamma_{\psi}^{\bie}) - \hat{Y}^{*}(a,s,0;\Gamma_{\psi}^{\bie})\}.
      \end{eqnarray*}
    inherits: ["Assumption 2"]
    depends_on: ["Section 2.3, policy-specific estimands", "Section 3.1, unbiasedness"]
    readings:
      - choice: "Section 3.2 defines the estimators but states no unbiasedness"
        reading: "the Horvitz-Thompson contrasts are unbiased for the Section 2.3 estimands"
        evidence: "line 464 states it for the conditional-effect estimators only; the policy-specific version follows by linearity"
  - label: "Section 3.1, Hájek decomposition"
    kind: "result"
    source: "own"
    statement: |  # tex lines 1025-1029, 1031-1042
      \hat{Y}^{\haj}(a,s,h;\Gamma) - \bar{Y}(a,s,h;\Gamma)
      =
      \frac{ n^{-1}\sumi \frac{\bbI_{i}(a,s,h)\gamma_i(a,s,h)}{\pscore{i}(a,s,h)}Y_{i}^{\haj} }
      { n^{-1}\sumi \frac{\bbI_{i}(a,s,h)\gamma_i(a,s,h)}{\pscore{i}(a,s,h)}\Big/ n^{-1}\sumi \gamma_i(a,s,h) }.
      \]
      \begin{eqnarray*}
      A_n(a,s,h) &=& n^{-1}\sum_{i=1}^n
      \frac{\bbI_i(a,s,h)\,\gamma_i(a,s,h)}{\pi_i(a,s,h)} Y_i^{\haj}(a,s,h), \\
      B_n(a,s,h) &=& n^{-1}\sum_{i=1}^n
      \frac{\bbI_i(a,s,h)\,\gamma_i(a,s,h)}{\pi_i(a,s,h)} \Big/ n^{-1}\sumi \gamma_i(a,s,h).
      \end{eqnarray*}
      Accordingly, we have $E\{A_n(a,s,h)\} = 0$ and $E\{B_n(a,s,h)\}=1$. We then have
      \begin{eqnarray*}
      \hat{Y}^{\haj}(a,s,h;\Gamma) - \bar{Y}(a,s,h;\Gamma) - A_n(a,s,h)&=& \frac{A_n(a,s,h)\cdot \{1-B_n(a,s,h)\}}{B_n(a,s,h)}.
      \end{eqnarray*}
    inherits: []
    depends_on: ["Section 3, propensity score", "Section 4.2, Lambda matrices and centred outcomes"]
    readings:
      - choice: "where the paper states it"
        reading: "in the supplement's proof of Theorem 4.1, not in Section 3.1"
        evidence: "lines 1023-1042 are the only display of A_n and B_n"
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |  # tex lines 517
      There exists a constant $C_Y < \infty$ such that $|Y_i(a,s,h)| \leq C_Y$ for all $i = 1, \ldots, n$ and all $(a,s,h) \in \{0,1\}^3$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |  # tex lines 522
      There exist constants $0 < \underline{c}_{\pi} < \overline{c}_{\pi} < 1$ such that $\underline{c}_{\pi} \leq \pscore{i}(a,s,h) \leq \overline{c}_{\pi}$ for all $i = 1, \ldots, n$ and all $(a,s,h) \in \{0,1\}^3$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 3"
    kind: "assumption"
    source: "own"
    statement: |  # tex lines 533-534
      There exists a finite constant $\Delta < \infty$ such that each unit has at most $\Delta$ neighbors:
      $\max_{i=1,\dots,n}(|\{j: k_j = k_i\} \cup \cG_{i}|) \le \Delta$.
    inherits: []
    depends_on: ["Section 1, village network"]
    readings:
      - choice: "whether unit i counts among its own neighbours"
        reading: "it does: {j : k_j = k_i} contains i"
        evidence: "the display in line 534 does not exclude j = i"
      - choice: "whether the display also bounds the number of units close to i"
        reading: "yes, through symmetric closeness"
        evidence: "line 322 defines an undirected graph; with asymmetric closeness sets the display bounds the out-degree only (finding 7)"
  - label: "Assumption 4"
    kind: "assumption"
    source: "own"
    statement: |  # tex lines 540, 542
      The definition of exposure mappings $d_i(\ba)$ satisfies a bounded dependence condition: there exists a positive integer $m$, such that the form $d_i(\ba)$ only depends on the treatment status $a_j$ for village $j$ within distance $m$ of village $i$ on the village network graph $\cB$.
      Assumption \ref{ass:dependence} describes how far dependence can propagate in the interference structure. It implies that units sufficiently far apart in the network behave independently, which is another key requirement for applying the dependency graph central limit theorems. Intuitively, the dependence induced by randomization does not extend indefinitely: units outside each other's $2m$-step neighborhoods cannot influence each other's exposure conditions. In our empirical setting, the bounded dependence assumption holds with $m = 1$ because each village's exposure depends only on its own sublocation and immediate neighbors, and any units separated by two or more steps behave independently conditional on the randomization.
    inherits: []
    depends_on: ["Section 1, village network"]
    readings:
      - choice: "the randomness under which units two or more steps apart 'behave independently'"
        reading: "not settled by the paper: the Lean takes the unconditional two-stage design, which the central limit theorem needs and under which the range is 2m + 1; conditional on the first stage the range 2m is right, but 'two or more steps' is still off by one (finding 1)"
        evidence: "line 542 says 'conditional on the randomization'; lines 293, 330, and 449 describe an unconditional two-stage design; lines 1153 and 1192 use the 2m graph for the unconditional law"
  - label: "Section 4.2, Lambda matrices and centred outcomes"
    kind: "definition"
    source: "own"
    statement: |  # tex lines 547-562, 570-575
      For readability, we first introduce the asymptotic variances of the reweighted estimators in this section before formally proving the asymptotic distribution results. These asymptotic variances will serve as building blocks for the asymptotic distribution results in the next subsection. Let $\bGamma(a,s,h)=\diag\{\gamma_i(a,s,h)\}$ denote the $n\times n$ diagonal matrix with diagonal terms equal to the weights $\gamma_i(a,s,h)$ for $i=1,\ldots,n$. To characterize dependence induced by the randomization design, we further define two $n\times n$ matrices, $\bLambda(a,s,h)$ and $\bLambda(a,s,h;\ashprime)$, which will be crucial in defining the asymptotic variances:
      \begin{itemize}
      \item For $(a,s,h)$, the $(i,j)$-th entries are:
      \begin{eqnarray*}
      \bLambda_{ij}(a,s,h) =
      \indicator\{j=i\} \frac{1 - \pscore{i}(a, s, h)}{\pscore{i}(a, s, h)} + \indicator\{j\neq i\}\frac{\pscore{ij}(a, s, h; a, s, h) - \pscore{i}(a, s, h)\pscore{j}(a, s, h)}{\pscore{i}(a, s, h)\pscore{j}(a, s, h)},
      \end{eqnarray*}
      where $\pscore{ij}(a,s,h;a,s,h)=\pr(A_i=A_j=a,S_i=S_j=s,H_i=H_j=h)$ is the second-order inclusion probabilities for a given exposure mapping level $(a,s,h)$.
      \item For $(a,s,h) \neq (\ashprime)$, the $(i,j)$-th entries are:
      \begin{eqnarray*}
      \bLambda_{ij}(a,s,h;\ashprime) =
      -\indicator\{j=i\}+ \indicator\{j\neq i\}\frac{\pscore{ij}(a, s, h; \ashprime) - \pscore{i}(a, s, h)\pscore{j}(\ashprime)}{\pscore{i}(a, s, h)\pscore{j}(\ashprime)},
      \end{eqnarray*}
      where $\pscore{ij}(a, s, h; \ashprime)=\pr(A_i=a,S_i=s,H_i=h,A_j=a^{\prime},S_j=s^{\prime},H_j=h^{\prime})$ is the second-order inclusion probabilities for a pair of different exposure mapping levels $(a,s,h) \neq (\ashprime)$.
      \end{itemize}
      In addition, the asymptotic variance depends on whether the potential outcomes are centered, and if so, around what quantity. The Horvitz--Thompson estimator uses the raw potential outcomes and therefore has a variance expression directly in terms of $Y_i(a,s,h)$, so we define $Y_i^{\horthom}(a,s,h)=Y_i(a,s,h)$. In contrast, the H\'{a}jek estimator normalizes the weights by an estimated denominator, which induces additional dependence across units. It is therefore convenient to rewrite the H\'{a}jek estimator as an inverse propensity score weighting estimator applied to centered potential outcomes. Accordingly, for the H\'{a}jek form we define
      \begin{eqnarray*}
      Y_i^{\haj}(a,s,h) =
      Y_i(a,s,h) - \frac{n^{-1}\sumi \gamma_i(a,s,h)Y_i(a,s,h)}{n^{-1}\sumi\gamma_i(a,s,h)}.
      \end{eqnarray*}
      Let $\bY^{*}(a,s,h)=(Y_1^{*}(a,s,h),\ldots,Y_n^{*}(a,s,h))^{\T}$ denote the vector of potential outcomes for all units for $*\in\{\horthom,\haj\}$.
    inherits: []
    depends_on: ["Section 3, propensity score"]
    readings: []
  - label: "Theorem 4.1"
    kind: "result"
    source: "own"
    statement: |  # tex lines 578-586
      For a reweighting regime $\Gamma$ and $*\in\{\horthom,\haj\}$, under Assumptions~\ref{ass:bounded}--\ref{ass:dependence}, the asymptotic variance of $\hat{Y}^{*}(a,s,h;\Gamma)$ at a fixed treatment and exposure mapping level $(a,s,h)$ is
      \begin{equation*}
      \avar\{\hat{Y}^{*}(a,s,h;\Gamma)\} = n^{-2} \bY^{*}(a,s,h)^{\T} \bGamma(a,s,h) \bLambda(a,s,h) \bGamma(a,s,h) \bY^{*}(a,s,h),
      \end{equation*}
      and the asymptotic covariance for a given pair $(a,s,h)\neq (a^{\prime},s^{\prime},h^{\prime})$ is
      \begin{equation*}
      \acov\{\hat{Y}^{*}(a,s,h;\Gamma), \hat{Y}^{*}(a',s',h';\Gamma)\} = n^{-2} \bY^*(a,s,h)^{\T} \bGamma(a,s,h)\bLambda(a,s,h;\ashprime) \bGamma(a',s',h')\bY^*(\ashprime),
      \end{equation*}
      where $\avar(\cdot)$ and $\acov(\cdot, \cdot)$ denote the asymptotic variance and asymptotic covariance, respectively.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: ["Section 4.2, Lambda matrices and centred outcomes"]
    readings:
      - choice: "what 'asymptotic variance' means"
        reading: "the exact variance of the HT estimator; for Hajek, the variance of the linearization A_n"
        evidence: "the proof (lines 1005-1021 and 1025-1059) computes exactly these"
  - label: "Equation (4)"
    kind: "assumption"
    source: "own"
    statement: |  # tex lines 599
      \avar(\hat{\bY}^{*}_{\Gamma}) = \Theta(n^{-1}).
    inherits: []
    depends_on: ["Theorem 4.1"]
    readings:
      - choice: "Theta(1/n) for an 8-by-8 covariance matrix"
        reading: "all eigenvalues are of order 1/n"
        evidence: "line 1139 uses avar^{-1/2} w = Theta(n^{1/2}) for unit vectors w"
  - label: "Theorem 4.2"
    kind: "result"
    source: "own"
    statement: |  # tex lines 596-614
      Suppose Assumptions~\ref{ass:bounded}--\ref{ass:dependence} hold. Let $$\hat{\bY}^{*}_{\Gamma} = (\hat{Y}^{*}(a,s,h;\Gamma))^\T_{(a,s,h)\in\{0,1\}^3}, \quad \bar{\bY}_{\Gamma} = (\bar{Y}(a,s,h;\Gamma))^\T_{(a,s,h)\in\{0,1\}^3}$$
      denote the vectors of estimators and average weighted potential outcomes across all exposure combinations under the weighting regime $\Gamma$, for $*\in\{\horthom, \haj\}$. Also, assume that the asymptotic variances of the estimators are non-degenerate:
      \begin{align}\label{eqn:non-degeneracy}
      \avar(\hat{\bY}^{*}_{\Gamma}) = \Theta(n^{-1}).
      \end{align}
      Then as $n \to \infty$:
      \begin{enumerate}
      \item \textbf{Consistency:} For any weight function $\Gamma$ and any exposure $(a,s,h)$, we have for $*\in\{\horthom, \haj\}$,
      \begin{equation*}
      \hat{\bY}^{*}_\Gamma -  \bar{\bY}_\Gamma \xrightarrow{p} 0.
      \end{equation*}
      Consequently, all proposed estimators for the causal effects, including the conditional effects, the in-policy marginal effects, and the policy-specific effects, are consistent for their respective population estimands.
      \item \textbf{Asymptotic normality:} The joint vector of estimators satisfies
      \begin{equation*}
      \acov(\hat{\bY}^{*}_{\Gamma})^{-1/2}\left(\hat{\bY}^{*}_{\Gamma} - \bar{\bY}_\Gamma\right) \xrightarrow{d} N\left(0, I_8\right)
      \end{equation*}
      for $*\in\{\horthom, \haj\}$, where $I_8$ is the identity matrix of dimension 8.
      \end{enumerate}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: ["Theorem 4.1", "Equation (4)"]
    readings:
      - choice: "no bound on the weights Gamma is stated"
        reading: "gamma_i(a,s,h) is uniformly bounded"
        evidence: "the policy weights of Section 3.2 are probabilities, and the proof bounds the sup norm of Gamma (lines 1097-1098)"
  - label: "Section 5.1, variance estimator"
    kind: "definition"
    source: "own"
    statement: |  # tex lines 629-636
      Define the aggregated vector $\hat{\bY}^{*} = (\hat{Y}_1^{*}, \ldots, \hat{Y}_n^{*})^{\T}$, where for $*\in\{\horthom,\haj\}$,  $\hat{Y}_i^{\horthom} = \bbI_{i}(a,s,h) Y_i / \pscore{i}(a,s,h)$, and $\hat{Y}_i^{\haj} = \bbI_{i}(a,s,h) \tilde{Y}_i / \pscore{i}(a,s,h)$ where
      $$\tilde{Y}_i = Y_i - \frac{\hat{Y}^{\haj}(a,s,h;\Gamma)}{n^{-1}\sumi \gamma_i(a,s,h)}.$$
      Here the centering for the H\'{a}jek estimator involves a summation of weights $\gamma_i(a,s,h)$ in the denominator for targeting a general weighting scheme, while Horvitz--Thompson does not involve such centering or scaling. Next, define the $n\times n$ matrix $\bOmega(a,s,h)$ with $(i,j)$-th entries:
      $$\bOmega_{ij}(a,s,h) = \frac{\pscore{ij}(a,s,h;a,s,h)-\pscore{i}(a,s,h)\pscore{j}(a,s,h)}{\pscore{ij}(a,s,h;a,s,h)}.$$
      Then we construct the following variance estimator for $\avar\{\hat{Y}^{*}(a,s,h;\Gamma)\}$ for $*\in\{\horthom,\haj\}$:
      \begin{eqnarray*}
      \hat{\textup{se}}^2\{\hat{Y}^{*}(a,s,h;\Gamma)\} &=& n^{-2} (\hat{\bY}^{*})^{\T} \bGamma(a,s,h) \bOmega(a,s,h) \bGamma(a,s,h) \hat{\bY}^{*}.
      \end{eqnarray*}
    inherits: []
    depends_on: ["Section 4.2, Lambda matrices and centred outcomes"]
    readings: []
  - label: "Section 5.1, conservative estimator"
    kind: "result"
    source: "own"
    statement: |  # tex lines 642-649
      reveals that the two variance components are identifiable but the covariance is not. For valid inference, we obtain an upper bound that is identifiable based on the observed data for the covariance term. We use the fact that $\cov^2\{\hat{Y}^{*}(1,s,h), \hat{Y}^{*}(0,s,h)\}\leq \var\{\hat{Y}^{*}(1,s,h)\} \var\{\hat{Y}^{*}(0,s,h)\}$ guaranteed by the Cauchy--Schwarz inequality, with equality holding when the two estimators $\hat{Y}^{*}(1,s,h)$ and $\hat{Y}^{*}(0,s,h)$ are perfectly correlated.
      This motivates the following conservative variance estimator for $*\in\{\horthom,\haj\}$,
      \begin{equation*}
      \hat\var\{\hat{\de}^{*}(s,h)\} = \left[\hat{\textup{se}}\{\hat{Y}^{*}(1,s,h)\} + \hat{\textup{se}}\{\hat{Y}^{*}(0,s,h)\} \right]^2.
      \end{equation*}
      We can similarly construct conservative variance estimators for other conditional causal effects. Such a Cauchy--Schwarz type of variance estimator has been proposed and studied before in design-based inference. For example, \cite{neyman1923application} recommended choosing the Cauchy--Schwarz-based variance estimator as a conservative variance approximation to the truth in the non-interference setting, which is the sharpest given second-order moments of the potential outcomes. Problem 4.5 of \cite{ding2024first} also discusses the properties of this variance estimator. Our proposal here extends a similar construction to the interference case.
      For policy-specific causal effects $\hat{\de}{}^{*} = \sum_{s,h} \{\hat{Y}^{*}(1,s,h;\Gamma^{\de}_{\psi}) - \hat{Y}^{*}(0,s,h;\Gamma^{\de}_{\psi})\}$, we use $\hat\var(\hat{\de}^{*}) = [\sum_{a=0,1}\sum_{s=0,1}\sum_{h=0,1}\hat{\textup{se}}\{\hat{Y}^{*}(a,s,h;\Gamma^{\de}_{\psi})\}]^2$ as a variance estimator, by applying the Cauchy--Schwarz inequality to all covariance terms $\cov\{\hat{Y}^{*}(a,s,h;\Gamma^{\de}_{\psi}), \hat{Y}^{*}(a',s',h';\Gamma^{\de}_{\psi})\}$. We can similarly construct variance estimators for other policy-specific causal effects. These estimators are generally not consistent for variance estimation, but they are conservative by construction so that they guarantee valid asymptotic coverage for inference.
    inherits: []
    depends_on: ["Section 5.1, variance estimator"]
    readings:
      - choice: "whether 'conservative' is a finite-sample claim"
        reading: "asymptotic"
        evidence: "line 649 says the estimators guarantee valid asymptotic coverage"
  - label: "Corollary 5.1"
    kind: "result"
    source: "own"
    statement: |  # tex lines 654-667
      Under Assumptions~\ref{ass:bounded}--\ref{ass:dependence}, and further assuming that the second-order inclusion probabilities are positive: $\pscore{ij}(a,s,h;a,s,h) > 0$, and the asymptotic variances of the estimators are non-degenerate: $\avar(\hat{\bY}^{\horthom}_{\Gamma}) = \Theta(n^{-1})$, $\avar(\hat{\bY}^{\haj}_{\Gamma}) = \Theta(n^{-1})$, we have
      \begin{enumerate}
      \item  The variance estimators $\hat{\var}\{\hat{Y}^{*}(a,s,h;\Gamma)\}$ for $* \in \{\horthom, \haj\}$ is consistent:
      \begin{equation*}
      n\left[\hat{\var}\{\hat{Y}^{*}(a,s,h;\Gamma)\} - \avar\{\hat{Y}^{*}(a,s,h;\Gamma)\}\right] = o_p(1),
      \end{equation*}
      and therefore for a single exposure configuration $(a,s,h)$, the confidence interval
      \begin{equation*}
      \hat{Y}^{*}(a,s,h;\Gamma) \pm z_{\alpha/2} \cdot \widehat{\textup{se}}\{\hat{Y}^{*}(a,s,h;\Gamma)\}
      \end{equation*}
      achieves asymptotic coverage rate $1 - \alpha$ for $* \in \{\horthom, \haj\}$, where $z_{\alpha/2}$ denotes the upper $\alpha/2$ quantile of the standard normal distribution.
      \item For conditional causal effects and policy-specific causal effects, the conservative variance estimator based on the Cauchy--Schwarz bound provides asymptotically valid confidence intervals with asymptotic coverage rate at least $1 - \alpha$. In general, the actual coverage may exceed the nominal level due to the conservativeness of the bound.
      \end{enumerate}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: ["Theorem 4.1", "Theorem 4.2", "Equation (4)", "Section 5.1, variance estimator", "Section 5.1, conservative estimator"]
    readings:
      - choice: "which pairs need pi_ij > 0"
        reading: "all pairs i, j and every cell (a,s,h) used"
        evidence: "line 654 states no restriction; Remark 5.1 treats the case where some pair has pi_ij = 0"
      - choice: "whether pi_ij > 0 is uniform in n"
        reading: "bounded below by a constant along the sequence"
        evidence: "the estimator divides by pi_ij; the paper says only 'positive', see the assumption ledger"
  - label: "Remark 5.1"
    kind: "result"
    source: "own"
    statement: |  # tex lines 671
      If the second-order inclusion probability $\pscore{ij}(a,s,h;a,s,h) = 0$ for some pair $(i,j)$, the variance of $\hat{Y}^{*}(a,s,h)$ cannot be consistently estimated either. We can construct conservative estimators for the variance term using the idea of  \cite{aronow2017estimating}.
    inherits: []
    depends_on: ["Section 5.1, variance estimator", "Corollary 5.1"]
    readings:
      - choice: "'for some pair': one pair, or enough pairs to matter in the limit"
        reading: "as printed, at least one pair along the sequence"
        evidence: "line 671; under this reading the first sentence is false (finding 3)"
  - label: "Section 5.3"
    kind: "definition"
    source: "own"
    statement: |  # tex lines 679-683
      Let $X_i$ denote the vector of centered pre-treatment covariates for unit $i$, including a constant term in the first position. For each exposure configuration $(a,s,h)\in\{0,1\}^3$, we define a covariate-adjusted estimator of the average potential outcome $\bar{Y}(a,s,h;\Gamma)$ as
      \begin{eqnarray*}
      \hat{Y}^{\textup{ca}}(a,s,h;\Gamma) &=& n^{-1}\sumi \left[\frac{\indicator_i(a,s,h)\gamma_i(a,s,h)}{\pscore{i}(a,s,h)}\bigl\{Y_i-\hat\beta(a,s,h)^{\T}X_i\bigr\} + \gamma_i(a,s,h)\hat\beta(a,s,h)^{\T}X_i\right],
      \end{eqnarray*}
      where $\hat\beta(a,s,h)$ is the ordinary least squares coefficient obtained by regressing $Y_i$ on $X_i$ within the subsample with $(A_i,S_i,H_i)=(a,s,h)$. The estimator $\hat{Y}^{\textup{ca}}(a,s,h)$ combines inverse propensity score weighting with regression adjustment. This type of estimator is standard in the literature \citep{scharfstein1999adjusting, bang2005doubly}. A detailed discussion is also available in Chapter 12 of \citet{ding2024first}. This augmented inverse propensity score weighting estimator intuitively improves the efficiency if the covariates are predictive of the outcome. However, we do not pursue the rigorous theoretical guarantee in the current work. Developing rigorous theory would be an interesting future direction.
    inherits: []
    depends_on: ["Section 3, propensity score"]
    readings: []
  - label: "Section 6"
    kind: "result"
    source: "own"
    statement: |  # tex lines 696
      Overall, three messages emerge from our re-analysis. First, spillovers are not only within sublocations: nearby treated villages in other sublocations also affect outcomes. Second, treatment effects are highly heterogeneous across exposure environments, so averaging over exposure can mask substantively important patterns. Third, the within- and between-sublocation channels interact: favorable local spillovers under high sublocation saturation can be weakened or reversed when geographic exposure is also high.
    inherits: []
    depends_on: []
    readings:
      - choice: "this is an empirical analysis, with no mathematical claim to formalize"
        reading: "out of scope"
        evidence: "lines 689-881 report estimates"
  - label: "Lemma A.1"
    kind: "result"
    source: "own"
    statement: |  # tex lines 938-941
      \begin{eqnarray*}
      \|\bLambda(a,s,h)\|_{\textup{op}} \leq \Delta^{2m} \cdot \left(\frac{1}{\underline{c}_{\pi}} + \frac{1}{\underline{c}_{\pi}^2}\right) < \infty, \\
      \|\bLambda(a,s,h;a',s',h')\|_{\textup{op}} \leq \Delta^{2m} \cdot \left(\frac{1}{\underline{c}_{\pi}} + \frac{1}{\underline{c}_{\pi}^2}\right) < \infty.
      \end{eqnarray*}
    inherits: ["Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: ["Section 4.2, Lambda matrices and centred outcomes"]
    readings:
      - choice: "the statement is an operator-norm bound; the row count Delta^{2m} is in its proof (line 953)"
        reading: "the claim is the norm inequality, which the Lean proves for any two-stage saturation design with symmetric closeness; the row count is a step of the printed proof"
        evidence: "lines 937-960"
  - label: "Lemma A.2"
    kind: "result"
    source: "cited: chen2004normal, Theorem 2.7"
    statement: |  # tex lines 967-970
      Let $D$ denote the maximal degree of $\mathcal{G}_{\textup{Dep}}$, that is, the maximal number of edges incident to a single vertex. Let $\{V_i, i \in \mathcal{V}\}$ be random variables indexed by the vertices of a dependency graph $\mathcal{G}_{\textup{Dep}} = (\mathcal{V}, \mathcal{E})$. Put $W = \sumi V_i$. Assume that $E(W^2) = 1$, $E(V_i) = 0$ and $E(|V_i|^p) \leq \theta^p$ for $i \in \mathcal{V}$ and for some $2 < p \le 3$ and $\theta
      > 0$. Then for any $z\in\mathbb{R}$,
      \begin{eqnarray*}
      |\pr(W \leq z) - \Phi(z)| \leq 75 D^{5(p-1)}|V|\theta^p.
      \end{eqnarray*}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma A.3"
    kind: "result"
    source: "own"
    statement: |  # tex lines 975-978
      Let $\cG_{\textup{Dep}} = (\mathcal{V}, \mathcal{E})$ be a dependency graph, with adjacency matrix $K_n$ (with diagonal values as $1$) and maximum degree $D$. Let $(U_i, V_i)_{i\in\mathcal{V}}$ be a sequence of random variable pairs following $\cG_{\textup{Dep}}$, with mean zero and bounded fourth moments $\max\{E(U_i^4), E(V_i^4)\} \le \bar{\sigma}^4$. Let $(c_i)_{i\in\mathcal{V}}$ be a sequence of constants, with absolute values upper bounded by $\bar{c}$. Then,
      \begin{eqnarray*}
      \var\left\{\sumij (K_n)_{ij} \cdot c_{ij} U_i V_j\right\} \leq n D^3 \bar{c}^2 \bar{\sigma}^4.
      \end{eqnarray*}
    inherits: []
    depends_on: []
    readings: []
  - label: "Theorem S1"
    kind: "result"
    source: "own"
    statement: |  # tex lines 1173-1189
      Assume Assumptions \ref{ass:bounded}--\ref{ass:dependence}. Assume the nondegeneracy of asymptotic variance. Then the variance estimators under a single level $(a,s,h)$ for both Horvitz--Thompson and Hajek estimators are consistent:
      \begin{eqnarray*}
      \frac{\hat{\var}\{\hat{Y}^{*}(a,s,h;\Gamma)\}}{\avar\{\hat{Y}^{*}(a,s,h;\Gamma)\}} = 1 + O_p(n^{-1/2}), \text{ for } *\in\{\horthom, \haj\}.
      \end{eqnarray*}
      Moreover, for any linear combination of the single-level estimators under weight $w$, define a variance estimator
      \begin{eqnarray*}
      \hat{\var}(w^\T \hat{\bY}^*_{\Gamma}) = \sum_{a,s,h;a',s',h'} |w(a,s,h)| |w(a',s',h')|\cdot  \hat{\var}\{\hat{Y}^*(a,s,h)\}^{1/2} \cdot \hat{\var}\{\hat{Y}^*(a',s',h')\}^{1/2}.
      \end{eqnarray*}
      Then we have that the variance estimator is conservative:
      \begin{eqnarray*}
      \frac{\hat{\var}(w^\T \hat{\bY}^*_{\Gamma})}{\bar{\var}(w^\T \hat{\bY}^*_{\Gamma})} = 1 + o_p(1),\quad \bar{\var}(w^\T \hat{\bY}^*_{\Gamma}) \ge \var(w^\T  \hat{\bY}^{*}_{\Gamma}).
      \end{eqnarray*}
      where
      \begin{eqnarray*}
      \bar{\var}(w^\T \hat{\bY}^*_{\Gamma}) = \sum_{a,s,h;a',s',h'} |w(a,s,h)| |w(a',s',h')| \cdot \avar\{\hat{Y}^*(a,s,h)\} \cdot \avar\{\hat{Y}^*(a',s',h')\}.
      \end{eqnarray*}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: ["Theorem 4.1", "Equation (4)", "Section 5.1, variance estimator"]
    readings:
      - choice: "the display of bar var (line 1188) omits square roots"
        reading: "a typo for (sum |w| avar^{1/2})^2; the printed display is kept here"
        evidence: "the estimator in line 1180 and the proof in line 1252 take square roots"
symbols:
  - name: "Delta"
    meaning: "bound on |{j : k_j = k_i} union G_i| (Assumption 3), which includes i; the note's and Lean's (Delta+1)^3 uses Delta as a bound on close units, a different quantity"
  - name: "G_i"
    meaning: "villages geographically close to i; not the dependency graph G_Dep of the appendix"
  - name: "D"
    meaning: "maximum degree of the dependency graph in Lemmas A.2 and A.3; K_n has ones on the diagonal"
  - name: "Gamma"
    meaning: "weights gamma_i(a,s,h) in Sections 3 to 5; Gamma_1, Gamma_2 are vertex sets in Lemma A.2"
  - name: "H_i"
    meaning: "between-sublocation exposure; B is the village network adjacency, B_n the Hajek denominator"
  - name: "avar, acov"
    meaning: "asymptotic variance and covariance (Theorem 4.1), exact for HT"
```

## Setting as formalized

- Exposures `dᵢ : Ω → Bool × Bool × Bool` on any finite design `D`, with weights `γᵢ(e)` and outcomes
  `Yᵢ(e)`. `htW D d γ y e` is `Ŷᴴᵀ(e; Γ)`, `hajW` the Hájek estimator, `target γ y e` is `Ȳ(e; Γ)`,
  `lam` is `Λ`, `avar` is the paper's asymptotic covariance, and `seSq` is `ŝe²`. These are built on
  Causalean's Aronow and Samii layer (`htMean`, `htVarEst`).
- The saturation design is `Saturation.satDesign` (`Core/Design/SaturationDesign.lean`), and the
  Design Mechanism is `eggerDesign`, which treats the villages of a sublocation independently given
  its saturation. The background text (tex l.278, "two-thirds of villages") could also describe a
  fixed number of treated villages. The results from `Neighborhoods.lean` on allow any within-cluster
  law; the numerical examples use independent treatments.
- `threshExpo` is eqs. (1)–(2). `DependsWithin cl G m d` is Assumption 4 for any `m`, over the balls
  of the village network. `SeqAssumptions` collects Assumptions 1–4 along a sequence.
- `Δ` has two meanings in the Lean. In `card_ball_le`, `depCount_ball_le`, `opNorm_lam_le`, and
  `SeqAssumptions` it is the paper's: a bound on `|{j : k_j = k_i} ∪ 𝒢ᵢ|`, which counts `i`. In
  `depCount_foot_le_sym` and `tendsto_cdf_std_htW_sat_of_degree` clusters have at most `Δ + 1` units and
  `|𝒢ᵢ| ≤ Δ`. So `Δ^{2m+1}` and `(Δ + 1)³` are the same kind of count in two conventions.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Design Mechanism | two-stage design | as stated | `Saturation.eggerDesign`, `Saturation.Pr_treat_egger` |
| Eqs. (1)–(2) | threshold `S`, `H` | definitions | `threshExpo` |
| Eq. (3), §2.2 | `DE`, `WIE(a)`, `BIE(a)` displays | as stated | `DE_eq`, `WIE_eq`, `BIE_eq` |
| §2.2 under the design | `H ⊥ (A, S)` | as stated; the formalization's own remark | `indep_H_AS`, `BIE_sat`, `WIE_sat` |
| §3.1 | HT unbiased, Hájek consistent | as stated | `E_htW`, `tendstoInProb_hajW` |
| §3.2 | `D̂E_ψ`, `ŴIE_ψ`, `B̂IE_ψ` unbiased | as stated | `E_DEhat`, `E_WIEhat`, `E_BIEhat` |
| Proof of Thm 4.1 | `A_n/B_n`, `E A_n = 0`, `E B_n = 1`, remainder | as stated | `hajW_sub_target`, `E_hajek_num_den`, `hajW_sub_target_sub` |
| Assumptions 1–3 | bounded outcomes, positivity, degree | hypotheses | `SeqAssumptions` |
| Assumption 4 | text after it: range of dependence | corrected, moderate (finding 1) | `lam_eq_zero_of_not_mem_ball`, `depCount_ball_le`; `Range.cov_H0_H5`, `Range.H0_eq_S3`, `Range.overlap6` |
| Theorem 4.1 | variance and covariance formulas | as stated, remark | `Cov_htW`, `Var_lin_htW`, `hajW_linearization` |
| Theorem 4.2 | consistency, joint CLT | partial, moderate: part 1 for both estimators; part 2 for HT, one fixed direction | `tendstoInProb_htW`, `tendstoInProb_hajW`, `tendsto_cdf_std_htW_ball` |
| Eq. (4) | non-degeneracy | hypothesis `hσv` in direction `w` | none |
| Corollary 5.1 | `n ŝe²` consistent, intervals cover | partial, remark: HT only | `tendstoInProb_nn_seSq`, `wald_coverage_se`, `wald_coverage_vhatCS` |
| Remark 5.1 | `πᵢⱼ = 0` | partial, minor (finding 3) | `Var_htW_le_E_seSqAS`, `E_seSq_bias` |
| §5.1 | `(∑ \|w\| ŝe)²` conservative | partial, remark: HT only | `wald_coverage_vhatCS`; `coin_E_vhat_lt_var` |
| §5.3 | covariate adjustment | not formalized | none |
| Lemma A.1 | `‖Λ‖ ≤ Δ^{2m}(1/c + 1/c²)` | as stated; the printed proof is wrong, moderate | `opNorm_lam_le`; `Range.lam_0_5_ne_zero` |
| Lemma A.2 | Chen and Shao bound (cited) | not formalized | none |
| Lemma A.3 | variance of a double sum | not formalized; the proof's count is too small | none |
| Theorem S1 | `V̂/V̄ → 1`, `V̄ ≥ Var` | corrected, minor: only the inequality is proved | `var_sum_htW_le_vbar`; `WitnessReplicated.printed_vbar_lt` |

Non-vacuity: `WitnessReplicated.seqAssumptions` shows that Assumptions 1–4 hold together on the
four-village Design Mechanism example replicated `n + 1` times (`m = 1`, `Δ = 3`, `c = 1/9`), and the
other theorems of that file apply the consistency, linearization, central limit, and coverage results
to it. `Witness.witness_clt` and `WitnessSat.witness_clt_sat` do the same for the earlier versions of
the central limit theorem.

## Findings

### 1. The dependency range is `2m + 1`, not `2m` (moderate)

The text after Assumption 4 (tex l.542) says that "units outside each other's $2m$-step neighborhoods
cannot influence each other's exposure conditions", and that with `m = 1` "any units separated by two
or more steps behave independently conditional on the randomization". The last words allow two
readings.

- **Unconditional law of the two-stage design.** This is the reading that the proofs need. The proof
  of Lemma A.1 counts `Δ^{2m}` nonzero entries per row of `Λ` (l.953), the proof of Theorem 4.2 takes
  `𝟙{ℬ^{2m} > 0}` as the dependency graph (l.1153), and the proof of Theorem S1 sums over
  `K_n = 𝟙{ℬ^{2m} > 0}` (l.1192), all for the unconditional `Λ`. The range is then `2m + 1`: exposure
  `i` reads villages up to `m` steps away, and those share their sublocation's saturation draw with
  villages one step further.
- **Conditional on the saturations.** The range `2m` is then right, but "two or more steps" is still
  wrong; it should be three or more.

Counterexample, in Lean (`DependencyRange.lean`) and the mirror test: sublocations `{0,1}`, `{2,3}`,
`{4,5}`, with `0 ↔ 2`, `1 ↔ 4`, and `3 ↔ 5` close, under the Design Mechanism and eqs. (1)–(2). Every
exposure probability is at least `1/9` (`Range.overlap6`), so Assumption 2 holds, and Assumption 4
holds with `m = 1`.

- Villages `0` and `5` are three steps apart (`Range.dist_0_5`), `H₀ = A₂`, `H₅ = A₃`, and
  `Cov(1{H₀ = 1}, 1{H₅ = 1}) = 5/18 − 1/4 = 1/36` (`Range.cov_H0_H5`), so some `Λ₀₅(e; e') ≠ 0`
  (`Range.lam_0_5_ne_zero`).
- Villages `0` and `3` are two steps apart and `H₀ = S₃ = A₂` for every assignment (`Range.H0_eq_S3`).
  Given any saturation vector the covariance is `2/9` (mirror test).

An earlier version of this note used the same network without `1 ↔ 4`. There `H₁` and `H₄` are
constant, which violates Assumption 2.

Repair (Lean, any `m`, any two-stage design, symmetric closeness): `Λᵢⱼ(e; e') = 0` when `j` is more
than `2m + 1` steps from `i` (`lam_eq_zero_of_not_mem_ball`), and at most `Δ^{2m+1}` units read a
cluster that `i` reads (`depCount_ball_le`). With that graph the central limit theorem goes through
(`tendsto_cdf_std_htW_ball`), because `Δ` and `m` are fixed. The identity at l.1192–1195 drops nonzero
terms, but the estimator itself uses all of `Ω` and is unaffected.

**Lemma A.1 is true as printed** (`opNorm_lam_le`), although the row count in its proof is not. View
`xᵀ Λ z` as a covariance of two weighted sums of exposure indicators. If each of a set of summands reads
some independent clusters, and no cluster is read by more than `D` of them, the variance of the sum is
at most `D` times the sum of the variances (`Var_sum_le_cover`, from the Hoeffding decomposition). A
cluster is read by at most `Δ^{m+1}` units (`card_readers_le`), so
`‖Λ‖ ≤ Δ^{m+1}(1/c − 1) ≤ Δ^{2m}(1/c + 1/c²)` for `m ≥ 1`. The severity is moderate because the
support claim, a step in three proofs, is wrong; no printed theorem fails because of it.

### 2. Theorem S1's displayed `V̄` is missing square roots (minor)

The statement (tex l.1188) prints `V̄ = ∑ₑ∑ₑ' |wₑ||wₑ'| avar(e) avar(e')`, a product of variances. It
is not an upper bound. On `K` copies of the four-village example (sublocations `{0,1}`, `{2,3}`, with
`0 ↔ 2` and `1 ↔ 3` close) take `Γ ≡ 1`, `w = 𝟙_{(1,1,1)}`, and `Yᵢ(a,s,h) = 2` if
`i + 4a + 2s + h` is a multiple of 3 and `1` otherwise, with `i = 0, …, 3`. The variance is
`487/(80K)` and the printed `V̄` is its square, so `V̄` is smaller for `K ≥ 7`
(`(487/560)² < 487/560` at `K = 7`; Lean: `WitnessReplicated.printed_vbar_lt`). Assumptions 1–4 hold
(Lean: `seqAssumptions_yN`), and all joint probabilities at the cell are positive. Non-degeneracy
holds too: on one copy the covariance matrices of the eight HT estimators and of the eight linearized
Hájek estimators both have rank 8 (exact computation, in the mirror test), and `K` copies divide them
by `K`. Constant outcomes would not do, since with `Y ≡ 1` the eight HT estimators satisfy a linear
identity and the matrix has rank 5. The printed `V̂/V̄ → 1` fails for the same reason: numerator and denominator are of orders
`1/n` and `1/n²`. The proof (l.1252) uses `V̄ = (∑ₑ |wₑ| √avar(e))²`, for which `Var ≤ V̄` holds with no
assumptions (`var_sum_htW_le_vbar`). Minor, since the display is false but the proof has the right
quantity.

The theorem also assumes only Assumptions 1–4 and non-degeneracy, not `πᵢⱼ > 0`. Assumption 2 allows
`πᵢⱼ = 0`, where `Ωᵢⱼ` divides by zero. With `0/0 = 0`, `n(E ŝe² − Var) = 3` at the cell `(0,1,0)` on
copies of the four-village example with the same outcomes (exact computation), so Step 1 of the proof fails
there. Theorem S1 needs the hypothesis of Corollary 5.1. Its consistency claims are not formalized.

### 3. Remark 5.1 is false as printed (minor)

The remark (l.671) says that if `πᵢⱼ(a,s,h; a,s,h) = 0` "for some pair `(i, j)`", the variance "cannot be
consistently estimated either". One pair does not matter in the limit. Take one four-village block,
which has pairs with `πᵢⱼ = 0` at the cell `(0,1,0)`, and `K` disjoint copies of a block of twelve
villages: two sublocations of six, with village `k` of the first close to villages `k`, `k + 1`, and
`k + 2` (mod 6) of the second, and conversely. In the large block every `πᵢ(e) ≥ 49/486` and every
`πᵢⱼ(e; e) > 0` (exact enumeration, mirror test). The rest is a hand argument. The bias of `ŝe²` is
`n⁻²` times the sum of `YᵢYⱼ` over the zero pairs (`E_seSq_bias`), a bounded number of bounded terms, so
`n` times the bias tends to zero; and `Var(n ŝe²) = O(1/n)` because blocks are independent and there
are two block types. So `n ŝe²` is consistent.

The remark is right in spirit when zero pairs make up a fixed share of the population and their
products do not cancel, as on copies of the four-village example (finding 2). Its second sentence, that
a conservative estimator exists, is proved in expectation for HT: the Aronow–Samii correction gives
`Var ≤ E V̂` (`Var_htW_le_E_seSqAS`). Minor, because it is a loosely worded remark that nothing uses.

### 4. Lemma A.3's proof undercounts tuples (nit)

The proof counts tuples `(i, j, r, s)` with `i ~ j`, `r ~ s`, and one of `i, j` adjacent to one of
`r, s`, and bounds them by `nD³` through the path `i → j → r → s`. There are four choices of the
adjacent pair, so the argument gives at most `4nD³`. On a cycle with self-loops (`D = 3`) the count is
`39n > 27n` (exact computation). The lemma holds with the larger constant. Whether the printed
inequality itself can fail is undecided.

### 5. Slips in the proofs (nit, found by hand)

- The consistency proof writes `Δ²` where its argument gives `Δ^{2m}`.
- `Var(B_n)` has the prefactor `n⁻¹` at l.1045 and `n⁻²` at l.1049; `n⁻²` is right.
- The cross term at l.1216–1221 needs a factor 2.
- Lemma A.3, stated for mean-zero variables, is applied to exposure indicators at l.1201 and l.1227.
  The conclusion follows by the same count after centring.

### 6. Corollary 5.1's hypothesis fails in small sublocations (remark)

Corollary 5.1 assumes `πᵢⱼ(a,s,h; a,s,h) > 0` for all pairs. With two villages in a sublocation, `Sᵢ` is
the mate's treatment, so mates never share a cell with `a ≠ s`, half of the cells
(`witness_joint_zero_mates`, for the four-village example). With three, two mates never share a cell
with `(a, s) = (0, 1)` (exact computation). Villages that are each other's only close village never
share a cell with `a ≠ h` (`witness_joint_zero_near`); with more close villages this can be possible, as
in the twelve-village block of finding 3. Remark 5.1 is the paper's only comment on this.

The corollary also needs `πᵢⱼ` bounded below uniformly. A pair with small `πᵢⱼ` contributes a term of
order `1/πᵢⱼ` to `Var(n² ŝe²)`. Under the Design Mechanism with bounded degree there are finitely many
local configurations, so positivity already gives a uniform bound (hand argument).

### 7. Assumption 3's display does not bound in-degree (remark)

The display bounds `|{j : k_j = k_i} ∪ 𝒢ᵢ|`. If closeness is not symmetric, one village can be close to
all others. Take sublocations of two, let every village outside sublocation 0 have `𝒢ᵢ = {0}`, and let
the villages of sublocation 0 be close to one village of sublocation 1. Then the display gives 3 and
every `πᵢ(e) ≥ 1/9`, but `Hᵢ = A₀` for all villages outside sublocation 0. With `Y ≡ 1`, `Ŷᴴᵀ(0,0,1)`
is at most `18/n` when `A₀ = 0`, which has probability 1/2, while `Ȳ = 1` (exact computation for six and
eight villages; the general case by hand). So Theorem 4.2 needs symmetric closeness, which the
undirected graph `ℬ` of l.322 suggests. It matters for closeness sets of the form "the nearest `k`
villages", which are not symmetric.

### 8. The Cauchy–Schwarz estimator is not conservative in finite samples (remark)

On the four-village example with the contrast `(1,1,1)` versus `(0,0,1)` and `Y ≡ 1`,
`E V̂ ≈ 6.1 < 38/5 = Var` (enumeration, with floating-point square roots). The Lean example is a one-unit
coin, `E V̂ = 2 < 4 = Var` (`coin_E_vhat_lt_var`), which violates Assumption 2. The paper claims asymptotic
validity, which holds for HT (`wald_coverage_vhatCS`).

### 9. The application's propensities do not match the design (remark, use suspected)

The propensity table (l.729) reports a standard deviation of 0.167 for `P(Aᵢ = 1)` across villages.
Under the stated design this probability is `1/2` for every village (`Pr_treat_egger`), and Monte Carlo
error with 100,000 draws is about 0.0016. So the simulated propensities are not those of the two-stage
design as described. What was simulated is not determined; conditioning on the realized saturations
would give the values 1/3 and 2/3.

### 10. Smaller remarks

- Theorem 4.1 is an exact finite-population identity for HT (`Cov_htW`); the assumptions are used only
  for the Hájek linearization, whose remainder is negligible even without the variance floor
  (`hajW_linearization`).
- A village with no sublocation-mates has constant `S`, and one with no close village outside its
  sublocation has constant `H`, so Assumption 2 excludes both.
- Section 5.3's "weighted averages" of the covariate-adjusted estimators with policy probabilities are
  ambiguous when the weights differ across units (suspected, not checked further).

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Lemma A.1, Theorems 4.1–4.2, Corollary 5.1 | closeness is symmetric | bounds how many units read a cluster (finding 7) | implied by the undirected graph `ℬ` (l.322) |
| Theorems 4.1–4.2, Corollary 5.1 | `\|γᵢ(e)\| ≤ C_γ` | bounded summands | used in the paper's proof (l.1097), not in the statement; policy weights are probabilities |
| Hájek consistency and linearization | `n⁻¹ ∑ γᵢ(e) ≥ g₀ > 0` | the denominator stays away from zero | presupposed by dividing by it; automatic for `γ ≡ 1` |
| Corollary 5.1 | `πᵢⱼ(e; e) ≥ c₂ > 0` uniformly | `ŝe²` divides by `πᵢⱼ` | the paper states only `πᵢⱼ > 0` (finding 6) |
| Theorem 4.2(2), Corollary 5.1 | `Var T_n ≥ σ²/n` in the direction `w` | non-degenerate limit | implied by eq. (4) for `w ≠ 0` |
| Asymptotic results | every population is nonempty | division by `n` | regularity |
| `tendsto_cdf_std_htW` | `M_n⁴/n → 0` | rate for the Stein bound | automatic with fixed `Δ` and `m` |

## Not formalized

- Theorem 4.2(2) as a joint statement for the eight estimators, and for the Hájek estimators. The Lean
  has one fixed direction `w` for HT; the printed standardization by `acov^{-1/2}` needs directions that
  vary with `n`.
- Corollary 5.1 for the Hájek estimators, whose `ŝe` uses estimated residuals, and the exact limit
  `1 − α` for a single cell (the Lean proves `≥`).
- The consistency claims of Theorem S1.
- Lemma A.2 (cited), Lemma A.3, Section 5.3 (no theorem is claimed), and Section 6 (data analysis).

## Upstream search

Logs in `~/data/experiment-lib/logs/upstream-search/`: `2026-12-24-lu-shi-ding-rederive.txt`,
`-rederive2.txt`, `-fixes.txt`, and `-fixes2.txt` (same date prefix).

- HT moments and the Aronow–Samii estimator: present and used, Causalean `E_htMean`, `E_htVarEst`,
  `E_htVarEst_eq_addBias`, and `E_htVarEst_add_htA2_ge`
  (`Experimentation/ExposureMappingInterference/Variance/Conservative.lean`).
- Convergence in probability, Wald coverage with a conservative variance: present and used, Causalean
  `InProb.lean` and `conservative_wald_liminf_of_feasible_studentized_cdf` (`WaldCoverage.lean`).
- Central limit theorem on a dependency graph: present and used, `localSum_clt`
  (`ExperimentLib/Core/Design/SaturationDesign.lean`).
- Hoeffding decomposition on a product design: present and used,
  `ExperimentLib/Core/Probability/Hoeffding.lean`.
- Variance of a sum whose summands read overlapping blocks (`Var_sum_le_cover`): partial.
  `Var_sum_le_sum_card_mul_Var` (`Statistics/DesignBased/DependencyVariance.lean`) uses the number of
  dependent summands, which is too large here, and the Efron–Stein inequalities found bound the variance
  of one function. The version proved here is general and could move to `Statistics/DesignBased/`.
- Operator-norm bound for `Λ`: partial. `Matrix.IsHermitian.l2_opNorm_le_sup_rowAbsSum`
  (PaperLib `Analysis/Matrix/GershgorinOpNorm.lean`) covers Hermitian matrices through row sums, which
  gives `Δ^{2m+1}` and not the printed constant.
- Joint central limit theorem for the 8-vector: present in part, `Mathlib/Probability/CramerWold.lean`;
  the assembly for a triangular array with standardization by `acov^{-1/2}` was not attempted.
- Lemma A.2: partial, `ExperimentLib/Probability/CentralLimitTheorem/DependencyGraphW1.lean` (a
  Wasserstein bound, not the Kolmogorov bound with constant `75 D^{5(p−1)}`).

## Statement grades

A reviewer who read only the Lean back-translated the earlier statements. The author of the later
changes updated this block to the final Lean, so the entries for new and changed statements have not
been graded independently. Notation: `T(e;gamma,y)` is the HT estimator, `V(e,e')` its printed
covariance formula, `L_ij` an entry of `Λ`, `y^c` the Hájek-centred outcomes, and `se2` is `ŝe²`.

```yaml
- alias: design_mechanism_def
  label: "Design Mechanism"
  grade: matched
  back_translation: |
    A definition: each cluster independently draws high or low with probability 1/2, then each of
    its units is treated independently with probability 2/3 (high) or 1/3 (low).
- alias: design_mechanism
  label: "Design Mechanism"
  grade: side result
  back_translation: |
    For any finite U, any finite K and any cluster map cl: U → K, under the Egger design (each
    cluster high or low w.p. 1/2, then units independently treated w.p. 2/3 or 1/3), every unit i
    has Pr(A_i = 1) = 1/2.
- alias: eq_1
  label: "Equation (1)"
  grade: matched
  back_translation: |
    A definition, not a theorem. Given cl and G, the local exposure map threshExpo has S_i = 1 iff
    #mates(i) < 2 * #{treated mates of i}, mates(i) = {j ≠ i : cl j = cl i}, and H_i = 1 iff
    #out(i) < 2 * #{treated members of out(i)}, out(i) = {j in G_i : cl j ≠ cl i}. That is,
    strictly more than half are treated. A_i = z_i is supplied by the exposure triple.
- alias: eq_2
  label: "Equation (2)"
  grade: matched
  back_translation: |
    The same definition as eq_1 (threshExpo): S_i = 1 iff strictly more than half of i's
    cluster-mates are treated; H_i = 1 iff strictly more than half of the members of G_i lying in
    other clusters are treated.
- alias: eq_3
  label: "Equation (3)"
  grade: matched
  back_translation: |
    For any design D_psi on Ω, any exposure map d and outcomes y, define DE = n^-1 sum_i (
    E[y_i(1,S_i,H_i) | A_i = 1] - E[y_i(0,S_i,H_i) | A_i = 0] ), with E[X | B] = E[X 1_B] / Pr(B).
    Then DE = n^-1 sum_i sum_{s,h} ( g_i(1,s,h) y_i(1,s,h) - g_i(0,s,h) y_i(0,s,h) ), g_i(a,s,h) =
    pi_i(a,s,h) / Pr(A_i = a), all probabilities under D_psi.
- alias: sec_2_2_wie
  label: "Section 2.2, WIE display"
  grade: matched
  back_translation: |
    For any design, exposure map, y and a in {0,1}, define WIE(a) = n^-1 sum_i ( E[y_i(a,1,H_i) |
    A_i=a, S_i=1] - E[y_i(a,0,H_i) | A_i=a, S_i=0] ). Then WIE(a) = n^-1 sum_i sum_h ( g_i(a,1,h)
    y_i(a,1,h) - g_i(a,0,h) y_i(a,0,h) ), where g_i(a,s,h) = pi_i(a,s,h) / Pr(A_i=a, S_i=s).
- alias: sec_2_2_bie
  label: "Section 2.2, BIE display"
  grade: matched
  back_translation: |
    For any design, exposure map, y and a, define BIE(a) = n^-1 sum_i ( E[y_i(a,S_i,1) | A_i=a,
    H_i=1] - E[y_i(a,S_i,0) | A_i=a, H_i=0] ). Then BIE(a) = n^-1 sum_i sum_s ( g_i(a,s,1)
    y_i(a,s,1) - g_i(a,s,0) y_i(a,s,0) ), where g_i(a,s,h) = pi_i(a,s,h) / Pr(A_i=a, H_i=h).
- alias: sec_2_2_indep
  label: "Section 2.2, H independent of (A,S)"
  grade: matched
  back_translation: |
    For every saturation design (any sat_k, any within-cluster designs W), every local exposure
    map, unit i and (a,s,h): pi_i(a,s,h) = Pr(A_i=a, S_i=s) * Pr(H_i=h).
- alias: sec_2_2_bie_sat
  label: "Section 2.2, H independent of (A,S)"
  grade: regularity
  back_translation: |
    For any saturation design and local exposure map, y and a: if Pr(H_i = h) ≠ 0 for EVERY unit i
    and both h, then BIE(a) = n^-1 sum_i sum_s ( Pr(A_i=a,S_i=s) / Pr(A_i=a) ) ( y_i(a,s,1) -
    y_i(a,s,0) ), BIE(a) being the difference of conditional expectations given (A_i=a, H_i=h) as
    above.
- alias: sec_2_2_wie_sat
  label: "Section 2.2, H independent of (A,S)"
  grade: regularity
  back_translation: |
    For any saturation design and local exposure map, y and a: if Pr(A_i=a, S_i=s) ≠ 0 for every
    unit i and both s, then WIE(a) = n^-1 sum_i sum_h Pr(H_i=h) ( y_i(a,1,h) - y_i(a,0,h) ).
- alias: sec_3_1_unbiased
  label: "Section 3.1, unbiasedness"
  grade: matched
  back_translation: |
    For any design, exposure map, weights gamma, outcomes y and cell e: if pi_i(e) ≠ 0 for all i,
    then E T(e;gamma,y) = Ybar(e;gamma).
- alias: sec_3_1_hajek_consistent
  label: "Section 3.1, unbiasedness"
  grade: regularity
  back_translation: |
    With mean weight n^-1 sum_i gamma_i(e) ≥ g0 > 0, for every cell e: Hajek(e) - Ybar(e;gamma) →
    0 in probability, under Assumptions 1-4 (bounded outcomes, pi ≥ c > 0 for all eight cells,
    |{k_j = k_i} u G_i| ≤ Delta, d_i reads only units within m steps) with symmetric closeness,
    nonempty populations with n → infinity, a sequence of two-stage saturation designs with any
    level laws and any within-cluster laws, and |gamma| ≤ C_g. With gamma = 1 this is the
    section's Hajek estimator.
- alias: sec_3_2_de
  label: "Section 3.2, unbiasedness"
  grade: matched
  back_translation: |
    Let D (implemented) and D_psi (policy) be designs on the same Ω with the same exposure map d.
    Assume pi_i^D(e) ≠ 0 for every unit and all eight cells. With g_i(a,s,h) =
    pi_i^{psi}(a,s,h)/Pr_psi(A_i=a), the estimator DEhat = sum_{s,h} ( T(1,s,h; g,y) - T(0,s,h;
    g,y) ) (T computed with pi under D) satisfies E_D DEhat = DE_psi, the conditional-expectation
    estimand under D_psi (see eq_3).
- alias: sec_3_2_wie
  label: "Section 3.2, unbiasedness"
  grade: matched
  back_translation: |
    Same D, D_psi, d; pi_i^D(e) ≠ 0 for all i, e. With g_i(a,s,h) =
    pi_i^{psi}(a,s,h)/Pr_psi(A_i=a,S_i=s) and WIEhat(a) = sum_h ( T(a,1,h; g,y) - T(a,0,h; g,y) ),
    E_D WIEhat(a) = WIE_psi(a), for each a.
- alias: sec_3_2_bie
  label: "Section 3.2, unbiasedness"
  grade: matched
  back_translation: |
    Same D, D_psi, d; pi_i^D(e) ≠ 0 for all i, e. With g_i(a,s,h) =
    pi_i^{psi}(a,s,h)/Pr_psi(A_i=a,H_i=h) and BIEhat(a) = sum_s ( T(a,s,1; g,y) - T(a,s,0; g,y) ),
    E_D BIEhat(a) = BIE_psi(a), for each a.
- alias: sec_3_1_hajek
  label: "Section 3.1, Hájek decomposition"
  grade: matched
  back_translation: |
    Define Hajek(e) = (n^-1 sum_i gamma_i(e)) * T(e;gamma,y) / T(e;gamma,1), and the centred
    outcomes y^c_i(e) = y_i(e) - (sum_j gamma_j(e)y_j(e)) / (sum_j gamma_j(e)). At any assignment
    w where T(e;gamma,1)(w) ≠ 0, if sum_i gamma_i(e) ≠ 0 and n ≠ 0: Hajek(e)(w) - Ybar(e;gamma) =
    T(e;gamma,y^c)(w) / ( T(e;gamma,1)(w) / (n^-1 sum_i gamma_i(e)) ).
- alias: sec_3_1_hajek_means
  label: "Section 3.1, Hájek decomposition"
  grade: regularity
  back_translation: |
    For any design with pi_i(e) ≠ 0 for all i, sum_i gamma_i(e) ≠ 0 and n ≠ 0: E A_n = 0 and E B_n
    = 1, where A_n = T(e;gamma,y^c) and B_n = T(e;gamma,1)/(n^-1 sum_i gamma_i(e)).
- alias: sec_3_1_hajek_remainder
  label: "Section 3.1, Hájek decomposition"
  grade: regularity
  back_translation: |
    At any assignment with T(e;gamma,1) ≠ 0: Hajek - Ybar - A_n = A_n (1 - B_n)/B_n.
- alias: assumption_4_range
  label: "Assumption 4"
  grade: repair
  back_translation: |
    For any two-stage saturation design, symmetric closeness, and exposures that read only units
    within m steps in the network (same cluster or close): L_ij(e,e') = 0 for all cells when j is
    not within 2m+1 steps of i. The exposures use the unconditional law; a degenerate first stage
    is allowed.
- alias: assumption_4
  label: "Assumption 4"
  grade: repair
  back_translation: |
    Under any saturation design and local exposure map, for units i, j and cells e, e': if the set
    of clusters {cl x : x in foot(i)} is disjoint from {cl x : x in foot(j)}, then L_ij(e,e') = 0,
    i.e. Cov(1_i(e), 1_j(e'))/(pi_i(e)pi_j(e')) = 0.
- alias: assumption_4_counterexample
  label: "Assumption 4"
  grade: counterexample
  back_translation: |
    Six units, clusters {0,1},{2,3},{4,5}; closeness 0-2, 1-4, 3-5 (symmetric); threshold map;
    Egger design. Then Cov(1{H_0=1}, 1{H_5=1}) = 1/36.
- alias: assumption_4_distance_two
  label: "Assumption 4"
  grade: counterexample
  back_translation: |
    Six units, clusters {0,1},{2,3},{4,5}; closeness 0-2, 1-4, 3-5 (symmetric); threshold map;
    Egger design. Units 0 and 3 are not adjacent, 0~2 and 2~3, and H_0 = S_3 for every assignment.
- alias: assumption_4_distance
  label: "Assumption 4"
  grade: side result
  back_translation: |
    In the graph on the six units with i ~ j iff i ≠ j and (same cluster, or j in G_i, or i in
    G_j): 0 and 5 are not adjacent, no k is adjacent to both, and 0~2, 2~3, 3~5. So their distance
    is 3.
- alias: assumption_4_overlap
  label: "Assumption 4"
  grade: side result
  back_translation: |
    Six units, clusters {0,1},{2,3},{4,5}; closeness 0-2, 1-4, 3-5 (symmetric); threshold map;
    Egger design. Then 1/9 ≤ pi_i(e) ≤ 8/9 for all six units and all eight cells.
- alias: assumption_4_row_count_ball
  label: "Assumption 4"
  grade: side result
  back_translation: |
    With symmetric closeness and |{k_j = k_i} u G_i| ≤ Delta for all i: at most Delta^(2m+1) units
    j (including i) have a ball of radius m meeting a cluster that i's ball of radius m meets.
- alias: assumption_4_row_count
  label: "Assumption 4"
  grade: side result
  back_translation: |
    For any cl, G: if every cluster has at most C units, every |G_i| ≤ Delta, and every unit lies
    in at most Delta_in of the sets G_j, then for every i the number of j such that j = i or the
    footprint clusters of i and j intersect is at most (1 + Delta)(C + C*Delta_in).
- alias: assumption_4_row_count_sym
  label: "Assumption 4"
  grade: side result
  back_translation: |
    If G is symmetric (j in G_i iff i in G_j), every cluster has at most Delta+1 units and every
    |G_i| ≤ Delta, then for every i the number of j equal to i or with intersecting footprint
    clusters is at most (Delta+1)^3.
- alias: thm_4_1
  label: "Theorem 4.1"
  grade: matched
  back_translation: |
    For any design, exposure map, gamma, y and cells e, e' (equal or not): Cov( T(e;gamma,y),
    T(e';gamma,y) ) = V(e,e') = n^-2 sum_ij (gamma y)_i(e) L_ij(e,e') (gamma y)_j(e'). Exact
    finite-sample identity with no assumptions. The outcomes y are arbitrary, so the identity also
    applies to the Hájek-centred outcomes y^c_i(e) = y_i(e) - sum_j gamma_j(e) y_j(e) / sum_j
    gamma_j(e): it gives the covariance of the linearization A_n. It says nothing about the Hájek
    estimator itself or its remainder.
- alias: thm_4_1_lin
  label: "Theorem 4.1"
  grade: side result
  back_translation: |
    For any w: {0,1}^3 → R: Var( sum_e w_e T(e;gamma,y) ) = sum_e sum_e' w_e w_e' V(e,e'). No
    assumptions.
- alias: thm_4_1_hajek
  label: "Theorem 4.1"
  grade: regularity
  back_translation: |
    With mean weight ≥ g0 > 0: (Hajek(e) - Ybar(e;gamma) - A_n) / sqrt(V^c(e,e)) → 0 in
    probability, where A_n = T(e;gamma,y^c), V^c is V at the centred outcomes y^c, and 0/0 = 0,
    under Assumptions 1-4 (bounded outcomes, pi ≥ c > 0 for all eight cells, |{k_j = k_i} u G_i| ≤
    Delta, d_i reads only units within m steps) with symmetric closeness, nonempty populations
    with n → infinity, a sequence of two-stage saturation designs with any level laws and any
    within-cluster laws, and |gamma| ≤ C_g. No lower bound on V^c is assumed.
- alias: thm_4_2_consistency_ht
  label: "Theorem 4.2"
  grade: regularity
  back_translation: |
    For every cell e: T(e;gamma,y) - Ybar(e;gamma) → 0 in probability, under Assumptions 1-4
    (bounded outcomes, pi ≥ c > 0 for all eight cells, |{k_j = k_i} u G_i| ≤ Delta, d_i reads only
    units within m steps) with symmetric closeness, nonempty populations with n → infinity, a
    sequence of two-stage saturation designs with any level laws and any within-cluster laws, and
    |gamma| ≤ C_g.
- alias: thm_4_2_consistency_hajek
  label: "Theorem 4.2"
  grade: regularity
  back_translation: |
    With mean weight n^-1 sum_i gamma_i(e) ≥ g0 > 0, for every cell e: Hajek(e) - Ybar(e;gamma) →
    0 in probability, under Assumptions 1-4 (bounded outcomes, pi ≥ c > 0 for all eight cells,
    |{k_j = k_i} u G_i| ≤ Delta, d_i reads only units within m steps) with symmetric closeness,
    nonempty populations with n → infinity, a sequence of two-stage saturation designs with any
    level laws and any within-cluster laws, and |gamma| ≤ C_g.
- alias: thm_4_2_consistency
  label: "Theorem 4.2"
  grade: weaker
  back_translation: |
    Product design over finitely many independent blocks K; each d_i is a function of the blocks
    in R_i only; |y_i(e)| ≤ C_Y, |gamma_i(e)| ≤ C_g, pi_i(e) ≥ c > 0 for all i and all eight e;
    depCount_R(i) ≤ M for all i; n > 0; eps > 0. Then for any w Pr( |sum_e w_e T(e) - sum_e w_e
    Ybar(e)| ≥ eps ) ≤ M ((sum_e |w_e|) C_g C_Y / c)^2 / (n eps^2).
- alias: thm_4_2_clt
  label: "Theorem 4.2"
  grade: weaker
  back_translation: |
    Sequence of product block designs, exposure maps with read-sets R_{n,i}, populations U_n
    nonempty. Uniform constants: |y| ≤ C_Y, |gamma| ≤ C_g, pi_{n,i}(e) ≥ c > 0 (all eight cells);
    depCount ≤ M_n with M_n^4/|U_n| → 0. For a fixed w and T_n = sum_e w_e T_n(e), assume there is
    sigma > 0 with Var T_n ≥ sigma^2/|U_n| for every n. Then for every real x, Pr( (T_n - E
    T_n)/sqrt(Var T_n) ≤ x ) → Phi(x), the standard normal CDF.
- alias: thm_4_2_clt_ball
  label: "Theorem 4.2"
  grade: weaker
  back_translation: |
    For a fixed w with Var T_n ≥ sigma^2/n for every n, T_n = sum_e w_e T(e): Pr((T_n - sum_e w_e
    Ybar(e))/sqrt(Var T_n) ≤ x) → Phi(x) for every x, under Assumptions 1-4 (bounded outcomes, pi
    ≥ c > 0 for all eight cells, |{k_j = k_i} u G_i| ≤ Delta, d_i reads only units within m steps)
    with symmetric closeness, nonempty populations with n → infinity, a sequence of two-stage
    saturation designs with any level laws and any within-cluster laws, and |gamma| ≤ C_g. HT
    only, one direction at a time.
- alias: thm_4_2_clt_sat
  label: "Theorem 4.2"
  grade: weaker
  back_translation: |
    As thm_4_2_clt, for a sequence of saturation designs (cl_n, G_n, sat_n, W_n) with local
    exposure maps: the read-sets are the clusters of foot(i), and depCount of these ≤ M_n with
    M_n^4/|U_n| → 0. Under uniform bounds on y and gamma, pi ≥ c > 0 for all cells, and Var T_n ≥
    sigma^2/|U_n|, the standardized T_n = sum_e w_e T_n(e) has CDF tending to Phi.
- alias: thm_4_2_clt_sat_deg
  label: "Theorem 4.2"
  grade: weaker
  back_translation: |
    As thm_4_2_clt_sat, but instead of M_n: a fixed Delta with G_n symmetric, every cluster of
    size ≤ Delta+1 and every |G_{n,i}| ≤ Delta for all n, and |U_n| → infinity. Then (same uniform
    boundedness, pi ≥ c > 0 and variance floor) the standardized T_n converges in distribution to
    N(0,1).
- alias: cor_5_1_consistency
  label: "Corollary 5.1"
  grade: weaker
  back_translation: |
    For one cell e with pi_ij(e,e) ≥ c2 > 0 for all i ≠ j and all n: n se2(e) - n V(e,e) → 0 in
    probability, under Assumptions 1-4 (bounded outcomes, pi ≥ c > 0 for all eight cells, |{k_j =
    k_i} u G_i| ≤ Delta, d_i reads only units within m steps) with symmetric closeness, nonempty
    populations with n → infinity, a sequence of two-stage saturation designs with any level laws
    and any within-cluster laws, and |gamma| ≤ C_g. HT only.
- alias: cor_5_1_coverage
  label: "Corollary 5.1"
  grade: weaker
  back_translation: |
    For one cell e with pi_ij(e,e) ≥ c2 > 0 uniformly, Var T(e) ≥ sigma^2/n, z ≥ 0 and Phi(z) = 1
    - alpha/2: liminf Pr(|Ybar(e) - T(e)| ≤ z se(e)) ≥ 1 - alpha, under Assumptions 1-4 (bounded
    outcomes, pi ≥ c > 0 for all eight cells, |{k_j = k_i} u G_i| ≤ Delta, d_i reads only units
    within m steps) with symmetric closeness, nonempty populations with n → infinity, a sequence
    of two-stage saturation designs with any level laws and any within-cluster laws, and |gamma| ≤
    C_g. HT only, and an inequality where the paper claims a limit.
- alias: cor_5_1_coverage_cs
  label: "Corollary 5.1"
  grade: weaker
  back_translation: |
    For fixed w with pi_ij(e,e) ≥ c2 > 0 uniformly at every cell with w_e ≠ 0, Var(sum_e w_e T(e))
    ≥ sigma^2/n, z ≥ 0 and Phi(z) = 1 - alpha/2: liminf Pr(|sum_e w_e Ybar(e) - sum_e w_e T(e)| ≤
    z sum_e |w_e| se(e)) ≥ 1 - alpha, under Assumptions 1-4 (bounded outcomes, pi ≥ c > 0 for all
    eight cells, |{k_j = k_i} u G_i| ≤ Delta, d_i reads only units within m steps) with symmetric
    closeness, nonempty populations with n → infinity, a sequence of two-stage saturation designs
    with any level laws and any within-cluster laws, and |gamma| ≤ C_g. HT only.
- alias: cor_5_1_core
  label: "Corollary 5.1"
  grade: side result
  back_translation: |
    For any design, exposure map, gamma, y and single cell e: if pi_i(e) ≠ 0 for all i and
    pi_ij(e,e) ≠ 0 for all i ≠ j, then E se2(e) = Var T(e;gamma,y).
- alias: cor_5_1_joint_zero
  label: "Corollary 5.1"
  grade: side result
  back_translation: |
    Four units, clusters {0,1},{2,3}; G_0={2}, G_1={3}, G_2={0}, G_3={1}; threshold map; Egger
    design. For all a, h: pi_01((a, not a, h), (a, not a, h)) = 0.
- alias: remark_5_1_conservative
  label: "Remark 5.1"
  grade: weaker
  back_translation: |
    If pi_i(e) ≠ 0 for all i: Var T(e) ≤ E[ se2(e) + n^-2 sum_i sum_{j ≠ i, pi_ij(e,e) = 0} (
    1_i(e)(gamma_i y_i)^2/(2 pi_i) + 1_j(e)(gamma_j y_j)^2/(2 pi_j) ) ]. HT only; it says nothing
    about the remark's first sentence.
- alias: remark_5_1
  label: "Remark 5.1"
  grade: side result
  back_translation: |
    If pi_i(e) ≠ 0 for all i (no condition on pairs), then E se2(e) = Var T(e;gamma,y) + n^-2
    sum_i sum_{j ≠ i} 1{pi_ij(e,e) = 0} (gamma_i y_i)(gamma_j y_j) (all at e).
- alias: sec_5_1_coverage
  label: "Section 5.1, conservative estimator"
  grade: weaker
  back_translation: |
    For fixed w with pi_ij(e,e) ≥ c2 > 0 uniformly at every cell with w_e ≠ 0, Var(sum_e w_e T(e))
    ≥ sigma^2/n, z ≥ 0 and Phi(z) = 1 - alpha/2: liminf Pr(|sum_e w_e Ybar(e) - sum_e w_e T(e)| ≤
    z sum_e |w_e| se(e)) ≥ 1 - alpha, under Assumptions 1-4 (bounded outcomes, pi ≥ c > 0 for all
    eight cells, |{k_j = k_i} u G_i| ≤ Delta, d_i reads only units within m steps) with symmetric
    closeness, nonempty populations with n → infinity, a sequence of two-stage saturation designs
    with any level laws and any within-cluster laws, and |gamma| ≤ C_g. HT only.
- alias: sec_5_1_not_finite_conservative
  label: "Section 5.1, conservative estimator"
  grade: side result
  back_translation: |
    One unit, fair coin: d = (1,1,1) on heads, (0,0,1) on tails; gamma = 1, y = 1; w = +1 at
    (1,1,1), -1 at (0,0,1), 0 elsewhere. Then E[ (sum_e |w_e| se(e))^2 ] = 2 and Var( sum_e w_e
    T(e) ) = 4.
- alias: lemma_A_1
  label: "Lemma A.1"
  grade: regularity
  back_translation: |
    For any two-stage saturation design, symmetric closeness, |{k_j = k_i} u G_i| ≤ Delta,
    exposures that read only units within m ≥ 1 steps, and pi_i(e) ≥ c > 0 for all units and
    cells: for any cells e, e' (equal or not) the l2 operator norm of the matrix L(e,e') is at
    most Delta^(2m) (1/c + 1/c^2).
- alias: lemma_A_1_counterexample
  label: "Lemma A.1"
  grade: side result
  back_translation: |
    Six units, clusters {0,1},{2,3},{4,5}; closeness 0-2, 1-4, 3-5 (symmetric); threshold map;
    Egger design. There exist cells e, e' with L_05(e,e') ≠ 0.
- alias: lemma_A_1_support
  label: "Lemma A.1"
  grade: side result
  back_translation: |
    Under any saturation design with local exposure map: if the cluster sets of foot(i) and
    foot(j) are disjoint, then L_ij(e,e') = 0 for all e, e'.
- alias: lemma_A_1_row_count
  label: "Lemma A.1"
  grade: side result
  back_translation: |
    With G symmetric, clusters of size ≤ Delta+1 and |G_i| ≤ Delta: for each i, at most
    (Delta+1)^3 units j (including i) have footprint clusters meeting those of i.
- alias: thm_S1
  label: "Theorem S1"
  grade: repair
  back_translation: |
    For any design, exposure map, gamma, y, w: Var( sum_e w_e T(e) ) ≤ Vbar = sum_e sum_e'
    |w_e||w_e'| sqrt(V(e,e)) sqrt(V(e',e')), that is (sum_e |w_e| sd(T(e)))^2.
- alias: thm_S1_counterexample
  label: "Theorem S1"
  grade: counterexample
  back_translation: |
    Four-village Egger design with threshold map, replicated n+1 times; gamma = 1, w =
    indicator of (1,1,1), and y_i(a,s,h) = 2 if 3 divides i + 4a + 2s + h (i the village's number,
    0 to 3) and 1 otherwise. Then Var(sum_e w_e T(e)) = 487/(80(n+1)), sum_e sum_e' |w_e||w_e'| V(e,e)
    V(e',e') is its square, and for n ≥ 6 the second is strictly smaller than the first.
```

## Proof sketches

Written by the re-derivation reviewer and updated to the final Lean by the author of the changes.

```yaml
- label: "Design Mechanism"
  sketch: |
    The design is a definition, `Saturation.eggerDesign`. `Saturation.Pr_treat_egger` rewrites the
    Design Mechanism as a two-stage Bernoulli saturation design, applies `Pr_treat_bern` (the
    treatment probability is the mean of the within-cluster rate over the first-stage draw), and
    evaluates the fair coin: (2/3 + 1/3)/2 = 1/2.
- label: "Equation (1)"
  sketch: |
    A definition, `threshExpo`: the within-cluster exposure is 1 when twice the number of treated
    cluster-mates exceeds the number of mates, which avoids dividing by zero. The only proof is
    locality: the value depends on the treatments of cluster-mates alone, since the filtered set
    of treated mates is unchanged when those agree.
- label: "Equation (2)"
  sketch: |
    The same definition, `threshExpo`, for the between-cluster exposure over close units in other
    clusters. Its locality proof shows that it reads no other treatment.
- label: "Equation (3)"
  sketch: |
    `E_fun_expo` writes the expectation of any function of a unit's exposure as a sum over the
    eight cells weighted by their probabilities. Applying it to each conditional expectation
    (`condE_eq`) and expanding the sum gives `DE_eq`, for any policy.
- label: "Section 2.2, WIE display"
  sketch: |
    As for eq. (3): `condE_eq` turns each conditional expectation given own treatment and
    within-cluster exposure into a sum over cells divided by the probability of the event
    (`WIE_eq`).
- label: "Section 2.2, BIE display"
  sketch: |
    As for eq. (3): `condE_eq` turns each conditional expectation given own treatment and
    between-cluster exposure into a sum over cells divided by the probability of the event
    (`BIE_eq`).
- label: "Section 2.2, H independent of (A,S)"
  sketch: |
    Own treatment and within-cluster exposure read only the unit's cluster, and between-cluster
    exposure reads only other clusters (`AS_readsOnly`, `H_readsOnly`). Clusters are independent
    under a saturation design, so `E_mul_of_disjoint` factors the cell probability (`indep_H_AS`,
    `indep_H_A`). The weights then cancel, giving `BIE_sat` and `WIE_sat`. The paper does not
    state this independence.
- label: "Section 3.1, unbiasedness"
  sketch: |
    `E_htW` is Causalean's `E_htMean` at the weighted outcomes: each exposure indicator has mean
    equal to the cell probability, which cancels the inverse weight when it is positive. For Hájek
    consistency (`tendstoInProb_hajW`), the variance of the numerator and of the denominator is of
    order 1/n (`Var_htW_le`), Chebyshev's inequality gives convergence of each, and the ratio
    converges because the denominator tends to 1.
- label: "Section 3.2, unbiasedness"
  sketch: |
    Each reweighted Horvitz-Thompson mean is unbiased for the weighted average (`E_htW`), with
    weights computed under the policy. Linearity of expectation and the display identities
    `DE_eq`, `WIE_eq`, and `BIE_eq` identify the sum of those averages with the estimand
    (`E_DEhat`, `E_WIEhat`, `E_BIEhat`).
- label: "Section 3.1, Hájek decomposition"
  sketch: |
    The Horvitz-Thompson mean of the centred outcomes equals that of the raw outcomes minus the
    weighted average times that of the constant 1 (`htW_yHaj`). Substituting and clearing the
    nonzero denominators gives the ratio identity at each assignment (`hajW_sub_target`). The
    centred outcomes have weighted average zero, so unbiasedness gives the two expectations
    (`E_hajek_num_den`), and `hajW_sub_target_sub` is algebra.
- label: "Assumption 4"
  sketch: |
    Counterexample to the range stated after the assumption: on six villages in three pairs with
    every exposure probability at least 1/9, villages 0 and 5 are at distance 3 (`dist_0_5`), and
    their between-cluster exposures are the treatments of two villages in the same sublocation,
    which share a saturation draw, so their covariance is 1/36 (`cov_H0_H5`). Villages 0 and 3 are
    at distance 2 and share an exposure value (`H0_eq_S3`). Repair: an exposure reads only the
    clusters within m steps, so two exposures that read no common cluster are independent; if they
    do share one, the triangle inequality puts the units within 2m + 1 steps
    (`mem_ball_of_common_cluster`, `lam_eq_zero_of_not_mem_ball`). A ball of radius r has at most
    Delta^r units (`card_ball_le`), which gives the row count.
- label: "Theorem 4.1"
  sketch: |
    The Horvitz-Thompson estimator is a linear combination of exposure indicators, so its
    covariance is the double sum of indicator covariances (`Cov_htW`); no assumption is used. At
    the centred outcomes this is the variance of the Hájek numerator A_n. The remainder is A_n
    (1/B_n - 1): A_n over its standard deviation is bounded in probability, and B_n tends to 1 in
    probability, so the remainder over the standard deviation tends to 0 (`hajW_linearization`).
- label: "Theorem 4.2"
  sketch: |
    Consistency: the variance of each Horvitz-Thompson mean is at most a constant over n, by the
    cluster-reading bound behind Lemma A.1 (`Var_htW_le`), and Chebyshev's inequality finishes;
    the Hájek ratio follows (`tendstoInProb_htW`, `tendstoInProb_hajW`). Normality in one
    direction: the combination is an average of bounded summands, each reading only the clusters
    within m steps, and at most Delta^(2m+1) summands share a cluster with a given one, so the
    dependency-graph Stein CLT applies under a variance floor (`tendsto_cdf_std_htW_ball`). The
    paper applies a Chen-Shao bound on a graph of range 2m, which is too short under the two-stage
    design. The joint and Hájek normality statements are not proved.
- label: "Corollary 5.1"
  sketch: |
    With positive joint probabilities the Aronow-Samii estimator is unbiased (`E_seSq`). Written
    as a sum over units, each row only involves units within 2m + 1 steps, since other pairs have
    product probabilities (`seSq_eq_sum_row`), so it is bounded and reads clusters within 3m + 1
    steps; the variance of n times the estimator is then of order 1/n (`tendstoInProb_nn_seSq`).
    Square roots and finite sums preserve the limit, Cauchy-Schwarz puts the limit of the summed
    standard errors above the true standard deviation, and the one-direction CLT gives coverage of
    at least 1 - alpha (`wald_coverage_vhatCS`, with one cell as `wald_coverage_se`). The Hájek
    version is not proved.
- label: "Remark 5.1"
  sketch: |
    Second sentence, in expectation: Causalean's `E_htVarEst_add_htA2_ge` shows that Young's
    inequality on each pair with zero joint probability more than replaces the missing product
    (`Var_htW_le_E_seSqAS`). `E_seSq_bias` gives the exact bias without the correction. The first
    sentence is false as printed; the counterexample (a bounded number of zero pairs in a growing
    population) is in finding 3, not in Lean.
- label: "Section 5.1, conservative estimator"
  sketch: |
    Asymptotic coverage is the general-contrast case of Corollary 5.1 (`wald_coverage_vhatCS`). In
    finite samples the estimator can be too small: on one unit with a fair coin between two cells
    and outcomes equal to 1, each standard error is nonzero only when its cell occurs, so the
    squared sum has mean 2, while the variance of the contrast is 4 (`coin_E_vhat_lt_var`).
- label: "Lemma A.1"
  sketch: |
    The bilinear form of the matrix is a covariance of two weighted sums of exposure indicators
    (`qform_lam_eq_Cov`), so by Cauchy-Schwarz it is enough to bound the variance of one such sum.
    In the Hoeffding decomposition over clusters, the component at a nonempty set of clusters only
    receives terms from units that read all of them, hence at most as many as read one cluster,
    and orthogonality gives a variance of at most that number times the sum of the variances
    (`Var_sum_le_cover`). All readers of a cluster are within m + 1 steps of any of its members,
    so there are at most Delta^(m+1) of them (`card_readers_le`), and m + 1 is at most 2m
    (`opNorm_lam_le`). The printed proof counts Delta^(2m) nonzero entries per row, which
    `lam_0_5_ne_zero` refutes at distance 3.
- label: "Theorem S1"
  sketch: |
    Cauchy-Schwarz applied to each covariance bounds the variance of a linear combination by the
    squared weighted sum of standard deviations (`var_lin_le_cs`, `var_sum_htW_le_vbar`). The
    printed bound multiplies variances instead. On copies of the four-village example at the cell
    (1,1,1) the outcomes are 1, 1, 2, 1. The cell probability is 5/36, so the matrix has 31/5 on its
    diagonal and 3 elsewhere within a copy, the quadratic form is 7 * 31/5 + 18 * 3 = 487/5, and
    the variance is 487/(80(n+1)). Its square is smaller from seven copies on
    (`printed_vbar_lt`). The consistency claims of the theorem are not proved.
```

## Verification

- Lean build of `ExperimentLib.Papers.LuShiDing.Paper`, `scripts/axcheck.sh LuShiDing` (64 of 64 aliases,
  no vacuity flag, no missing witness), and the mirror test (30 tests).
- Review: an independent re-derivation from the LaTeX and a separate back-translation of the Lean
  (2026-12-24). Their findings are applied above. A second fresh reader then graded the statements
  added in response. It found that the first Theorem S1 counterexample (constant outcomes) broke the
  theorem's non-degeneracy condition. The present one was checked exactly by the lead, not by a third
  reader.
