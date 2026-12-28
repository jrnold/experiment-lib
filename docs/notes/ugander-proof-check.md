# Proof check: Ugander, Karrer, Backstrom & Kleinberg (2013), "Graph cluster randomization"

**Date:** 2026-09-30; revised 2026-12-24 after two reviews.
**Source:** "Graph cluster randomization: network exposure to multiple universes", KDD 2013,
arXiv:1305.6979 v1, the only arXiv version. The published KDD text (doi:10.1145/2487575.2487695)
was not read, so every finding is about the arXiv text.

Read from: LaTeX source (`~/data/experiment-lib/papers/1305.6979/src/fp1186-ugander.tex`, arXiv v1),
read in full on 2026-12-24. The original check of 2026-09-30 records that it also read the LaTeX
source in full; it left no local copy.

- Numbering: the theorem counter runs within sections. Definition 2.1 is the fractional
  `q`-core; Propositions 3.1–3.3 are in §3; Definition 4.1 and Propositions 4.2–4.4 are in §4.

**Method.**

- **Read by hand:** every statement and proof.
- **Exact computation:** `tests/test_exact_ugander.py`, which enumerates all cluster assignments
  with exact rationals on small graphs. A few checks on larger graphs (Propositions 4.2 to 4.4 on
  cycle powers and a torus) use closed forms in floating point.
- **Lean, shared:** `ExperimentLib/Core/Exposure/Exposure.lean` (exposure conditions, the HT
  estimator for any `FiniteDesign Ω` with a unit-assignment map `a : Ω → U → Bool`, and its
  variance), `ExperimentLib/Core/Exposure/ExposureCluster.lean` (exposure probabilities under
  cluster randomization), `ExperimentLib/Core/Exposure/ThreeNet.lean` (3-net clusterings and
  Proposition 4.2), `ExperimentLib/Core/GraphBall.lean` (hop balls and restricted growth), and
  `ExperimentLib/Core/Graph.lean`.
- **Lean, this paper:** `ExperimentLib/Papers/UganderKarrerBackstromKleinberg/`, with
  `Ugander.lean` (§3 and Proposition 4.3), `UganderGrowth.lean` (Proposition 4.4),
  `UganderAsymptotic.lean` (§4.1, exactly and for every `p`), `SignedVariance.lean` (the bound of
  Proposition 3.3 without a sign condition), `CoreExposure.lean` (§2), `VertexRemark.lean` (the
  remark after Proposition 4.3), and the index `Paper.lean`.

**Conventions.** `Graph.N` is irreflexive. The paper's neighborhoods are closed (`i ∪ Nᵢ`,
`B₁(i)`), so the Lean code uses `Graph.cnbhd i = insert i (N i)` throughout. `Sᵢ = clusSet G clus i`
is the set of clusters meeting `B₁(i)`.

## Summary

Every numbered proposition except 3.1 holds as stated, and 3.1 holds with a corrected base case.
The errors, most serious first. Lean proves the counterexample and the repair in items 1, 2, 4, and
5, and the counterexample in item 3.

1. **Proposition 3.1's base case is wrong (moderate, finding 1).** Two adjacent units in singleton
   clusters with `k = 1` have exposure probabilities `p²` and `(1−p)²`; the printed recursion gives
   `0` and `1 − p`. Someone who implements the printed recursion gets wrong probabilities.
2. **The §4.1 cycle variances are half the true values (moderate, finding 2).** The constants are
   `15` and `c + 4 + 8/c`, not `15/2` and `c/2 + 2 + 4/c`. That `c = 3` is best survives.
3. **The proof of Proposition 3.3 uses a false "only if" (moderate, finding 3).** Two units can share
   a cluster and still have independent exposures, at absolute `k = 1`. The proposition holds.
4. **The arbitrary-degree remark after Proposition 4.3 is too large by a factor of `n` (minor,
   finding 4).** With no edges the variance is `4/n`, and the printed right side is a constant.
   The factor should be `1/n²`.
5. **"max(degree, `k`)-core exposure" should be `min` (minor, finding 7).** With `max`, a unit of
   degree below `k` is never exposed.
6. Nits: "strictly stronger" (finding 7, Lean); the one-sided bound on the outcomes in the cycle-power
   bound (finding 2, exact computation); the reading of the fractional core of `G[V']` (finding 7,
   exact computation); and typos and loose constants (findings 3 to 5 and 7, by reading).

  | Result                                                      | Verdict                                                            | Lean                                                                                                                      |
  | ----------------------------------------------------------- | ------------------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------- |
  | §2 exposure conditions (full, absolute `k`, fractional `q`) | Correct                                                            | `threshExp`, `fullExp`, `absExp`, `fracExp`; `fullExp_iff_threshExp`, `threshExp_mono`, `fracExp_one`, `absExp_of_deg_le` |
  | §2 core exposure ⊆ neighborhood exposure                    | Correct                                                            | `coreExp`, `exists_max_core`, `threshExp_of_coreExp`                                                                                         |
  | §2 component exposure ⊆ neighborhood exposure; equals fractional 1-core exposure | Correct | `componentExp`, `threshExp_of_componentExp`, `coreExp_deg_iff_componentExp`; converse fails: `fullExp_not_componentExp_path` |
  | §2 core exposure is "strictly stronger" | Not always: 1-core and 1-neighborhood exposure coincide | `coreExp_one_iff_threshExp_one`; repair `coreExp_contained_strict_path` |
  | §2 "max(degree, `k`)-core" | **Should be `min`** | `not_coreExp_max_of_deg_lt`; repair `coreExp_min_of_all` |
  | §3 HT estimator is unbiased                                 | Correct                                                            | `htExp`, `E_htExp`                                                                                                        |
  | §3.1 full-exposure probability `p^\|Sᵢ\|`                   | Correct, but `σ⁰`/`σ¹` are swapped in the text                     | `expProb_fullExp_true`, `expProb_fullExp_false`, joint: `jointProb_fullExp_*`                                             |
  | **Proposition 3.1** (dynamic program)                       | **Base case is wrong**; correct with `f(0, T) = 1[T ≤ 0]`          | `published_expProb_counterexample`; corrected: `expProb_threshExp_treat_eq`, `expProb_threshExp_control_eq`, `Pr_wsum_ge`        |
  | Proposition 3.2 (core ≤ neighborhood)                       | Correct                                                            | `expProb_coreExp_le_threshExp`                                                                                                        |
  | Eqs. (3)–(5) (variance)                                     | Correct, with typos in the definition of `π^{xy}_{ij}`             | `var_htExp_decomp`, `var_hatY`, `cov_hatY`; all-pairs form `var_htExp`                                                    |
  | Proposition 3.3 (`O(1/n)` variance)                         | Correct; one step of the proof is false                            | `var_htExp_le_of_bounded_degree` (explicit constant); `shared_cluster_indep_counterexample`                                                   |
  | §4.1 cycle, `Var = (15/2)Ȳ²/n` and `(c/2 + 2 + 4/c)Ȳ²/n`    | **Off by a factor of 2**: exactly `15Ȳ²/n` and `(c + 4 + 8/c)Ȳ²/n` | `ugander_cycle_singleton`, `ugander_cycle_blocks`; refuted: `ugander_cycle_singleton_published_false`, `ugander_cycle_blocks_published_false`, `not_isBigO_cycleSingletonVar_published`, `not_isBigO_cycleBlockVar_published`; any `p`: `var_cycle_singleton`, `var_cyclePow_blocks` |
  | §4.1 cycle, `c = 3` minimizes the variance                  | Correct (the factor of 2 does not move the minimizer)              | `var_cycle_three_lt` (variances at a common `n`), `cycleConst_three_lt` (constants); the paper's bracket: `ugander_cycle_bracket` |
  | §4.1 cycle powers, `Var ≤ Y_M²(p⁻² − 1)(3d + 2)/n`          | Correct for `\|Y¹\| ≤ Y_M` and `Y⁰ = 0`, with slack; exact value found | `ugander_cycle_power_bound` (witness `ugander_cycle_power_bound_witness`); exact: `ugander_cycle_power_exact`             |
  | Proposition 4.2 (`κ³` clusters per neighborhood)            | Correct                                                            | `card_clusSet_le_pow_three`, `ThreeNet`, `ThreeNet.exists_`                                                                        |
  | Remark after 4.2 (`κ⁶` without regularity)                  | Correct (proof only sketched in the paper)                         | `card_clusSet_le_pow_six`                                                                                                |
  | Proposition 4.3 (exponential lower bound)                   | Correct; statement and proof use different constants, both valid   | `le_var_htExp_fullExp` (sharper), `le_var_htExp_fullExp_sub_one`, `le_var_htExp_fullExp_sub_two`                |
  | Remark after 4.3 (arbitrary degrees)                        | **Too large by a factor of `n`**; correct with `1/n²`              | `vertexRemark_published_false`, `var_edgeless`; repair `var_fullExp_vertex_ge` |
  | Proposition 4.4 (linear upper bound)                        | Correct; one exponent is looser than it needs to be                | `var_htExp_threeNet_le` (paper's constant), `var_htExp_threeNet_le_floor`, `var_htExp_threeNet_fullExp_le`, `var_htExp_threeNet_le_of_maxDeg`      |

## Paper outline

```yaml
estimand: |
  \tau(\vec z = \vec 1, \vec z' = \vec 0) = \frac{1}{n}{\sum_{i=1}^n \left[ Y_i(\vec{z} = \vec 1 )-Y_i(\vec{z}' = \vec 0)\right]}.
settings:
  cluster:
    random: "the cluster-level assignment, hence the unit assignment Z"
    fixed: "the graph, the clustering, and the responses Y_i(sigma^x_i)"
    law: "independent Bernoulli(p) per cluster, p in (0,1); vertex randomization is singleton clusters"
    results: ["§3 Horvitz–Thompson unbiasedness", "§3.1 full-exposure probability", "Proposition 3.1", "Proposition 3.2", "§3.1 Monte Carlo core-exposure probabilities", "Equations (3)–(5)", "Proposition 3.3", "§4.1 cycle variances", "§4.1 cycle, c = 3 is optimal", "§4.1 cycle powers bound", "Figure 2(c)", "Proposition 4.3", "Remark after Proposition 4.3", "Proposition 4.4"]
  graph:
    random: "nothing"
    fixed: "the graph, and the set of treated units for the pointwise exposure statements"
    law: "none; deterministic statements about a graph or one assignment vector"
    results: ["§2 exposure conditions", "Definition 2.1", "§2 core exposure conditions", "§2 component exposure", "§3.1 max-degree core exposure", "§2 core exposure strictly stronger", "§2 core exposure implies neighborhood exposure", "Definition 4.1", "§4.2 greedy marking procedure", "Proposition 4.2", "Remark after Proposition 4.2"]
results:
  - label: "§2 exposure model"
    kind: "assumption"
    source: "own"
    statement: |
      let
      $\sigma^x_i$ be the set of all assignment vectors $\vec{z}$
      for which $i$ experiences outcome $x$.
      We refer to $\sigma^x_i$ as an {\em exposure condition} for $i$;
      essentially, $\sigma^x_i$ consists of a set of assignment vectors
      that are ``indistinguishble'' from $i$'s point of view, in that
      their effects on $i$ are the same.
      Our interest is in the particular exposure conditions
      $\sigma^1_i$ and $\sigma^0_i$, which we define to be the sets that contain $\vec{z}= \vec 1$
      and $\vec{z}= \vec 0$ respectively.
      In this way, we are assuming that for all $\vec z_1 \in \sigma^1_i$,
      we have $Y_i(\vec z = \vec z_1) = Y_i(\vec{z}=\vec 1)$, and for all
      $
      \vec z_0 \in \sigma^0_i$, we have $Y_i(\vec z = \vec z_0) = Y_i(\vec{z}=\vec 0)
      Note that it is possible that $\vec{z}=\vec 1$ and $\vec{z}=\vec 0$ belong to the same exposure condition and that $\sigma^1_i=\sigma^0_i$, which corresponds to a treatment that has no effects.
    inherits: []
    depends_on: []
    readings: []
  - label: "§2 exposure conditions"
    kind: "definition"
    source: "own"
    statement: |
      \item {\em Full neighborhood exposure:}
      Vertex $i$ experiences full neighborhood exposure to a treatment condition if $i$ and all $i$'s neighbors receive that treatment condition.
      \item {\em Absolute $k$-neighborhood exposure:}
      Vertex $i$ of degree $d$, where $d \ge k$, experiences absolute $k$-neighborhood exposure to a treatment condition if $i$ and $\ge k$ neighbors of $i$ receive that treatment condition.
      \item {\em Fractional $q$-neighborhood exposure:}
      Vertex $i$ of degree $d$ experiences fractional $q$-neighborhood exposure to a treatment condition if $i$ and $\ge \! qd$ neighbors of $i$ receive that treatment condition.
      \end{itemize}
      \vspace{-0.1cm}
      The $k$-absolute and $q$-fractional neighborhood exposures can be considered relaxations of the full neighborhood exposure for vertex $i$ in that
      they require fewer neighbors of $i$ to have a fixed treatment condition for $i$ to be considered as belonging to that exposure condition.  In fact, the set of assignment vectors that correspond to $k$-absolute and $q$-fractional neighborhood exposures are each nested under the parameters $k$ and $q$ respectively.  Increasing $k$ or $q$ decreases the set of assignment vectors until reaching full neighborhood exposure for vertex $i$.
    inherits: ["§2 exposure model"]
    depends_on: []
    readings:
      - choice: "absolute k-exposure of a vertex with degree d < k"
        reading: "full neighborhood exposure is used, so the threshold is min(k, d)"
        evidence: "the paragraph after the list says \"for these vertices we consider full neighborhood exposure instead\""
  - label: "Definition 2.1"
    kind: "definition"
    source: "own"
    statement: |
      Recall that the $k$-core of a graph $G=(V,E)$ is the maximal subgraph of $G$ in which all vertices have degree at least $k$ \cite{Bollobas2001}. Similarly, the heterogeneous $\mathbf{k}$-core of a graph $G=(V,E)$, parameterized by a vector $\mathbf{k} = (k_1,\ldots,k_{|V|})$, is the maximal subgraph $H=(V',E')$ of $G$ in which each vertex $v_i \in V'$ has degree at least $k_i$ \cite{CLDG2012}. Using the definition of heterogeneous $\mathbf{k}$-core, we introduce the following natural fractional analog.
      \begin{definition}[Fractional $q$-core]
      The fractional $q$-core is the maximal subgraph $H=(V',E')$ of $G=(V,E)$ in which each vertex $v_i \in V'$ is connected to at least a fraction $q$ of the vertices it was connected to in $G$. Thus, for all $v_i \in V'$, $\deg_H(v_i)  \ge q \deg_G(v_i)$.
      Equivalently, if $d_i$ is the degrees of vertex $i$, the fractional $q$-core is the heterogenous $\mathbf{k}$-core of $G$ for $\mathbf{k}=(qd_1,\ldots,qd_{|V|})$.
      \end{definition}
    inherits: []
    depends_on: []
    readings: []
  - label: "§2 core exposure conditions"
    kind: "definition"
    source: "own"
    statement: |
      \item {\em Absolute $k$-core exposure:}
      Vertex $i$ with degree $d \ge k$ experiences absolute $k$-core exposure to a treatment condition if $i$ belongs to the
      $k$-core of the graph $G[V']$, the subgraph of $G$ induced on the vertices $V'$ that receive that treatment condition.
      \item {\em Fractional $q$-core exposure:}
      Vertex $i$ experiences fractional $q$-core exposure to a treatment condition if $i$ belongs to the fractional $q$-core of the graph $G[V']$, the subgraph of $G$ induced on the vertices $V'$ that receive that treatment condition.
    inherits: ["§2 exposure model"]
    depends_on: ["Definition 2.1"]
    readings:
      - choice: "degrees behind the fractional core of G[V']"
        reading: "each vertex of the core keeps at least q d_i neighbors, with d_i its degree in G"
        evidence: "with degrees taken in G[V'], as Definition 2.1 applied to G[V'] literally says, G[V'] is its own fractional q-core for every q <= 1, so core exposure would mean only that i is treated; the paper calls core exposure stronger than neighborhood exposure, and Proposition 3.2 would fail"
  - label: "§2 component exposure"
    kind: "definition"
    source: "own"
    statement: |
      \item {\em Component exposure:}
      Vertex $i$ experiences component exposure to a treatment condition if $i$ and all of the vertices in its connected component receive that treatment condition.
      Component exposure is perhaps the strongest requirement for network exposure imaginable, and it is only feasible if the interference graph being studied is comprised of many disconnected components. We include it here specifically to note that the fractional $q$-core exposure for $q=1$ reduces to component exposure.
    inherits: ["§2 exposure model"]
    depends_on: ["Definition 2.1"]
    readings: []
  - label: "§3.1 max-degree core exposure"
    kind: "result"
    source: "own"
    statement: |
      Again like the neighborhood exposure case, absolute core exposure requires heterogeneity in $k$ across users for it to be a useful condition for all users.  A parsimonious solution analogous to the solution for $k$-neighborhood exposure may be to consider heterogeneous max(degree, $k$)-core exposure.
    inherits: []
    depends_on: ["§2 core exposure conditions", "§2 exposure conditions"]
    readings:
      - choice: "which section the sentence is in"
        reading: "it is in section 2 (Core Exposure), not section 3.1 as the label says"
        evidence: "the sentence precedes the section heading \"Randomization and Estimation\""
  - label: "§2 core exposure strictly stronger"
    kind: "result"
    source: "own"
    statement: |
      Core exposure conditions are strictly stronger than the associated neighborhood exposure conditions above.
    inherits: []
    depends_on: ["§2 core exposure conditions", "§2 exposure conditions"]
    readings:
      - choice: "range of q and k in the claim"
        reading: "q > 0, and k homogeneous across units with degree at least k"
        evidence: "the introduction says \"fix a fraction $q > 0$\"; the exposure list requires d >= k"
  - label: "§2 core exposure implies neighborhood exposure"
    kind: "result"
    source: "own"
    statement: |
      In fact, every assignment vector in which a vertex $i$ would be component or core exposed corresponds to neighborhood exposure, but not vice versa.  So the assignment vectors of core and component exposure are entirely contained in those of the associated neighborhood exposure.
    inherits: []
    depends_on: ["§2 core exposure conditions", "§2 exposure conditions"]
    readings: []
  - label: "§3 graph cluster randomization"
    kind: "assumption"
    source: "own"
    statement: |
      To reduce the variance of this Horvitz-Thompson estimator,
      we introduce a general {\em graph cluster randomization} approach,
      creating graph clusters and randomizing assignment
      at the cluster level
      rather than at the vertex level, with clusters assigned independently.
      Connected vertices
      will then be assigned to the same treatment condition
      more often than would happen with independent assignment,
      increasing the expected number of users who are network
      exposed to a condition at the cost of increased correlations between users' exposure conditions.

      Let the vertices be partitioned into $n_c$ clusters $C_1,\ldots,C_{n_c}$.
      Let $N_i \subseteq V$ denote the neighbors of $i$ in the graph $G$, and let
      $S_i  = \{ C_j : (i \cup N_i) \cap C_j \neq \emptyset \}$
      denote the set of clusters that contain $i$ or a neighbor of $i$;
      we call $S_i$ the set of clusters to which $i$ is {\em connected}.
    inherits: []
    depends_on: []
    readings:
      - choice: "law of the cluster assignments"
        reading: "each cluster is treated independently with probability p"
        evidence: "section 3.1 introduces independent Bernoulli(p) variables X_1, ..., X_s, one per cluster"
  - label: "§3 Horvitz–Thompson unbiasedness"
    kind: "result"
    source: "own"
    statement: |
      In general, these probabilities will be different for each user and each treatment condition, and knowing these probabilities makes it possible to correct for allocation bias during randomization. In particular, it becomes possible to use the Horvitz-Thompson estimator, $\hat{\tau}$, to obtain an unbiased estimate of $\tau$, here given by
      \begin{eqnarray}
      \hat{\tau}(Z) = \frac{1}{n}{\sum_{i=1}^n \left( \frac{Y_i(Z)\mathbf{1}[Z \in \sigma^1_i]}{\Pr(Z \in \sigma^1_i)} -\frac{Y_i(Z)\mathbf{1}[Z \in \sigma^0_i]}{\Pr(Z \in \sigma^0_i)}\right)},
      \end{eqnarray}
      where $\mathbf{1}[x]$ is the indicator function. Assuming the probabilities are positive, the expectation over $Z$ clearly gives $\tau$, though note that this does assume that the exposure conditions are not misspecified.
    inherits: ["§2 exposure model"]
    depends_on: []
    readings: []
  - label: "§3.1 full-exposure probability"
    kind: "result"
    source: "own"
    statement: |
      As a simple example, for the full neighborhood exposure condition,
      the probability
      of network exposure to treatment simply becomes $\Pr(Z \in \sigma^0_i) = p^{|S_i|}$
       and to control becomes $\Pr(Z \in \sigma^1_i) = (1-p)^{|S_i|}$.
    inherits: ["§3 graph cluster randomization", "§2 exposure model"]
    depends_on: ["§2 exposure conditions"]
    readings:
      - choice: "superscripts of the two exposure conditions"
        reading: "sigma^1 (treatment) has probability p^{|S_i|} and sigma^0 (control) has (1-p)^{|S_i|}"
        evidence: "the words \"to treatment\" and \"to control\" and the definition of sigma^1 and sigma^0 in section 2"
  - label: "§3.1 cluster weights"
    kind: "definition"
    source: "own"
    statement: |
      Consider the challenge of computing the probability that vertex $i$ with degree $d_i$ is treated and more than $k$ of its neighboring vertices are treated under cluster randomization. This applies when considering both absolute and fractional neighborhood exposures. First, let us reindex the clusters such that if $i$ is connected to $|S_i| = s$ clusters, $i$ itself resides on cluster $s$, and we let $j=1,\ldots,s-1$ denote the other connected clusters. Let $w_{i1},\ldots,w_{is}$ be the number of connections $i$ has to each cluster, and let the Bernoulli$(p)$ random variables $X_1,\ldots,X_s$ denote the independent coin tosses associated with each cluster. Then:
      \begin{align*}
      \Pr[ Z \in \sigma^1_i ]
      =& \Pr \left [ X_s = 1 \right ] \cdot \Pr \left [ \textstyle{\sum_{j=1}^{s-1}} w_{ij} X_j \ge k - w_{is} \right ], \\
      \Pr[ Z \in \sigma^0_i ]
      =& \Pr \left [ X_s = 0 \right ] \cdot \Pr \left [ \textstyle{\sum_{j=1}^{s-1}} w_{ij} X_j \le d_i - k \right ].
      \end{align*}
    inherits: ["§3 graph cluster randomization"]
    depends_on: ["§2 exposure conditions"]
    readings:
      - choice: "\"more than k\" here against \"at least k\" in Proposition 3.1"
        reading: "the condition is at least k treated neighbors"
        evidence: "both displayed probabilities and the proposition use >= k"
  - label: "Proposition 3.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}
      The probability that vertex $i$ is treated and $\ge k$ neighboring vertices are treated under independent cluster randomization is given by
      $$\Pr[Z \in \sigma_i^1] = pf(s{-}1,k{-}w_{is};p,\vec w)$$
       where
      \begin{eqnarray*}
      f(1,T;p,\vec w_i) &=& p \mathbf{1}[T< w_{i1}], \\
      f(j, T; p,\vec w_i) &=& p f(j-1,T-w_{ij}; p, \vec w_i  ) \\
      && + (1-p) f(j-1,T;p, \vec w_i).
      \end{eqnarray*}
      The probability that vertex $i$ is in control and $\ge k$ neighboring vertices are in control under independent cluster randomization is given by
      $$\Pr[Z \in \sigma_i^0] = (1-p)[1-f(s - 1,d_i-k+1;p,\vec w)].$$
      \end{proposition}
    inherits: ["§3 graph cluster randomization", "§2 exposure model"]
    depends_on: ["§3.1 cluster weights", "§2 exposure conditions"]
    readings: []
  - label: "Proposition 3.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition} The probability vertex $i$ is network exposed to a
      treatment condition under core exposure is less than or equal to the
      probability under the analogous neighborhood exposure:
      \begin{eqnarray*}
      \Pr( Z \in \sigma_i^x | k\text{-core}) &\le& Pr( Z \in \sigma_i^x | k\text{-nhood}), \\
      \Pr( Z \in \sigma_i^x | \text{ frac } q\text{-core}) &\le& Pr( Z \in \sigma_i^x | \text{ frac } q\text{-nhood}).
      \end{eqnarray*}
      \end{proposition}
    inherits: ["§3 graph cluster randomization", "§2 exposure model"]
    depends_on: ["§2 exposure conditions", "§2 core exposure conditions"]
    readings: []
  - label: "§3.1 Monte Carlo core-exposure probabilities"
    kind: "result"
    source: "own"
    statement: |
      It is possible that a useful direct estimate of the core exposure probabilities can be obtained
      via Monte Carlo sampling of the randomization, but we do not explore that possibility here.
    inherits: ["§3 graph cluster randomization"]
    depends_on: ["§2 core exposure conditions"]
    readings: []
  - label: "Equations (3)–(5)"
    kind: "result"
    source: "own"
    statement: |
      The variance of the effect estimator where
      $$\hat{Y}^x(Z)=\frac{1}{n} \sum_i \left[Y_i(Z)\mathbf{1}[Z \in \sigma^{x}_i]/\Pr(Z \in \sigma^{x}_i)\right]$$
       is given by
      \begin{eqnarray}
      \label{htvar}
      \nonumber
      \Var[ \hat{\tau} (Z)]&=  \left [
      \Var[\hat{Y}^1(Z)] +
      \Var[\hat{Y}^0(Z)] \right. -
      \\ & \left. 2 \Cov[\hat{Y}^1(Z), \hat{Y}^0(Z)]
      \right ].
      \end{eqnarray}
      Assuming the exposure conditions are properly specified, namely assuming that $Y_i(\vec z)$ is constant for all $\vec z \in \sigma^x_i$, we can introduce the notation $Y_i(\sigma^x_i) := Y_i(\vec z \in \sigma^x_i)$. Using the further notation $\pi_i^x := Pr[Z \in \sigma^x_i]$ and $\pi_{ij}^{xy} := Pr[Z \in (^x_i \cup \sigma^y_j)]$ we obtain
      \begin{eqnarray} \nonumber
      \Var [ \hat{Y}^x(Z)]
      &=& \frac{1}{n^2}
       \Bigg [
      \sum_{i=1}^{n} \frac{1-\pi_i^x}{\pi_i^x} Y_i(\sigma^x_i)^2 + \\
      && \sum_{i=1}^{n} \sum_{\substack{j=1 \\ j\ne i}}^n \frac{ \pi_{ij}^{xx} - \pi_i^x \pi_j^x}{\pi_i^x \pi_j^x} Y_i(\sigma^x_i) Y_j(\sigma^x_j) \Bigg ]
      ,
      \end{eqnarray}
      and
      \begin{eqnarray}
      \nonumber
      \Cov[\hat{Y}^1(Z), \hat{Y}^0(Z)]  =
      \frac{1}{n^2} \Bigg[ \sum_{i=1}^{n} \sum_{\substack{j=1 \\ j\ne i}}^n  \frac{ \pi_{ij}^{10} - \pi_i^1 \pi_j^0}{\pi_i^1 \pi_j^0} Y_i(\sigma^1_i) Y_j(\sigma^0_j) -  &\\
       \sum_{i=1}^n Y_i(\sigma^1_i)Y_i(^0_i) \Bigg ]. \hspace{1cm}&
      \label{eq:covar}
      \end{eqnarray}
    inherits: ["§2 exposure model"]
    depends_on: ["§3 Horvitz–Thompson unbiasedness"]
    readings:
      - choice: "the union sign in the definition of pi^{xy}_{ij}"
        reading: "pi^{xy}_{ij} = Pr[Z in sigma^x_i intersected with sigma^y_j]"
        evidence: "section 3.2 earlier writes joint exposure as an intersection"
      - choice: "the diagonal term of the covariance, printed with Y_i(^0_i)"
        reading: "Y_i(sigma^0_i), and sigma^1_i and sigma^0_i are disjoint"
        evidence: "neighborhood exposure requires i itself to receive the condition"
  - label: "Proposition 3.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}
      Assume the potential outcomes $Y_i(\cdot)$ are all $O(1)$ in $n$.
      If $G$ has maximum degree $O(1)$ and the size of each
      cluster is $O(1)$, then the variance of the Horvitz-Thompson estimator
      for full, $k$-neighborhood, and $q$-fractional neighborhood exposure under
      graph cluster randomization is $O(1/n)$.
      \end{proposition}
    inherits: ["§3 graph cluster randomization", "§2 exposure model"]
    depends_on: ["§2 exposure conditions", "Equations (3)–(5)"]
    readings:
      - choice: "sign of the outcomes"
        reading: "|Y_i| bounded uniformly in n, any sign"
        evidence: "the statement says the potential outcomes are O(1) and states no sign condition"
  - label: "Figure 2(c)"
    kind: "result"
    source: "own"
    statement: |
      (c) Simulated variance of the estimator for $k$th powers of the cycle graph for $k=1,\ldots,5$ as a function of the number of vertices per cluster. For each $k$ the variance for cluster size $c=2k+1$ grows linearly in $k$.
    inherits: []
    depends_on: []
    readings: []
  - label: "§4.1 cycle setting"
    kind: "assumption"
    source: "own"
    statement: |
      First we will consider a simple  graph consisting of a single cycle with $n$ vertices.
      For this graph, we consider the full neighborhood exposure model, where we are interested
      in the average treatment effect between $\sigma^1_i$,
      when a vertex is treated and both of their neighbors are treated,
      and $\sigma^0_i$, when a vertex is not treated and neither of their neighbors are treated.
      For the fixed responses of the vertices to treatment and control, we assume that
      all vertices uniformly respond $Y_i(\sigma^1_i) = \bar Y$ to network exposure to the treatment
      and $Y_i(\sigma^0_i)=0$ to network exposure to the control.
      The cycle graph clearly admits an intuitively obvious
      clustering using the cycle structure,
      with contiguous blocks
      of $c$ vertices randomized together.
      As a last assumption, assume that clusters are selected
      under a balanced randomization with $p=1/2$.
    inherits: ["§3 graph cluster randomization", "§2 exposure model"]
    depends_on: ["§2 exposure conditions"]
    readings:
      - choice: "\"balanced randomization with p=1/2\""
        reading: "independent fair coin per block, not a fixed number of treated blocks"
        evidence: "the singleton case uses \"three independent coins\" and the listed joint probabilities"
  - label: "§4.1 cycle variances"
    kind: "result"
    source: "own"
    statement: |
      First, consider the case of each vertex being its own cluster. The probability of being exposed and both of
      one's neighbors being exposed is equal to the probability of seeing three independent
      coins come up heads. When the randomization is balanced (e.g. $p=1/2$), we
      obtain $\pi_{i}=1/8, \forall i$.
      Note that the co-assignment probabilities depend on whether vertices $i$ and $j$
      are neighbors or share a neighbor. From this we derive $\pi_{ij} = 1/16$ if $|i-j|=1$
      and $\pi_{ij} = 1/32$ if $|i-j|=2$, and if $|i-j|>2$, the probabilities are independent.
      We obtain $\Var( \hat{\tau} (Z)) =(15/2)\bar Y^2\frac{1}{n} + O(1/n^2)$.

      Now, consider randomizing blocks of $c\ge 2$ vertices, where $c$ does not depend on $n$.
      The calculations for this case are expansive but straight-forward.
      We consider a single one of the equivalent cyclically shifted possibilities.
      The calculation requires handling $c=2$ and $c \ge 3$ separately, but
      the expression for $c \ge 3$ as a function of $c$ holds for $c=2$ as well, so
      we omit the special case for brevity.
      The variance calculation depends on distance $\Delta = |i-j|$ up to $\Delta =c+1$, and
      for $c\ge3$ this evaluates to:
      \begin{align*}
      \Var[ \hat{\tau} (Z)]
      = \frac{\bar Y^2}{n^2}
      \Bigg [
      \left( n +\frac{4n}{c} \right)
      +
      \underbrace{
      \frac{2n}{c}
      (c+2)
      }_{\Delta=1}
      + \hspace{2cm}
      \\
      \underbrace{
      \frac{2n}{c} \sum_{k=2}^{c-2} (c - k + 2 )
      }_{1<\Delta<c-1}
      +
      \underbrace{
      \frac{2n}{c} 3
      }_{\Delta=c-1}
      +
      \underbrace{
      \frac{2n}{c} 2
      }_{\Delta=c}
      +
      \underbrace{
      \frac{2n}{c}
      }_{\Delta=c+1}
      \Bigg ] + O\left (\frac{1}{n^2} \right ).
      \end{align*}
      This reduces to
      $\Var( \hat{\tau} (Z)) =
      \left (\frac{c}{2} + 2 + \frac{4}{c} \right ) \bar Y^2 \frac{1}{n} + O(1/n^2)$,
      which holds for all $c \ge 2$.
    inherits: ["§4.1 cycle setting"]
    depends_on: ["Equations (3)–(5)"]
    readings:
      - choice: "divisibility and size of n"
        reading: "c divides n and n is large relative to c, with c fixed"
        evidence: "blocks of c tile the cycle and the text says c does not depend on n"
  - label: "§4.1 cycle, c = 3 is optimal"
    kind: "result"
    source: "own"
    statement: |
      Combining these calculations, the asymptotic variance of the estimator for all $c$
      is plotted in Figure 2. Notice that the variance is minimized when randomizing
      clusters of size $c=3$, which corresponds exactly to the size of neighborhoods
      on the simple cycle.
    inherits: ["§4.1 cycle setting"]
    depends_on: ["§4.1 cycle variances"]
    readings:
      - choice: "what is compared across c"
        reading: "the variances at the same n, for fixed block sizes that divide n, with n large relative to c"
        evidence: "the sentence before it compares \"the asymptotic variance of the estimator for all c\", and c does not depend on n"
  - label: "§4.1 cycle powers bound"
    kind: "result"
    source: "own"
    statement: |
      The $k$th power of a cycle graph consists of a cycle where each vertex is connected
      to the $k$ nearest neighbors on each side, yielding a regular graph where all vertices
      have degree $d=2k$.

      When deriving this upper bound, it is no longer necessary to assume a uniform response
      $Y_i(\sigma^1_i) = \bar Y$, and instead we simply assume that the responses are upper bounded
      by some value $Y_i(\sigma^1_i) \le Y_M$.

      When clusters have size $c=d+1$, each vertex can be connected to at most $2$ clusters,
      meaning that $ 1/\pi_i \le 1/p^2$ for all $i$. So
      \begin{eqnarray*} %\nonumber
      \label{powervar1}
      \Var [ \hat{\tau} (Z)]
      &\le&
      \frac{Y_M^2}{n^2}
       \Bigg [
      \sum_{i=1}^{n} (p^{-2}-1) +
      \sum_{i=1}^{n} \sum_{\substack{j=1 \\ j\ne i}}^n (\frac{ \pi_{ij}}{\pi_i \pi_j} - 1) \Bigg ].
      \end{eqnarray*}
      Now each vertex
      has a non-independent joint assignment probability
      (such that $\pi_{ij} \neq \pi_{i} \pi_{j}$) with at most $3d+1$ other
      vertices:
      up to $2d+1$ other vertices when they are adjacent to two clusters,
      the $d/2$ to the left of the left cluster, and
      the $d/2$ to the right of the right cluster.
      The joint assignment probability $\pi_{ij}$ is at most $p^2$, since
      two vertices can not both be at the center of a cluster.
      For each $i$, the sum indexed by $j$ then can be bounded, producing
      \begin{eqnarray*} %\nonumber
      \label{powervar2}
      \Var [ \hat{\tau} (Z)]
      \le
      Y_M^2 (p^{-2} - 1)(3d+2)\frac{1}{n} .
      \end{eqnarray*}
    inherits: ["§3 graph cluster randomization", "§2 exposure model"]
    depends_on: ["§2 exposure conditions", "§4.1 cycle setting"]
    readings:
      - choice: "sign of the treatment responses and the control response"
        reading: "|Y_i(sigma^1_i)| <= Y_M and Y_i(sigma^0_i) = 0"
        evidence: "the control response is carried over from the cycle setting; with only the printed upper bound the display fails (all responses -1 and Y_M = 0 give a zero bound and positive variance), and the first display of the derivation needs Y_i Y_j <= Y_M^2"
  - label: "Definition 4.1"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}
      A graph $G=(V,E)$ is a restricted-growth graph if for all vertices $v \in V$ and all $r > 0$,
      we have $|B_{r+1}(v)| \leq \kappa |B_r(v)|$.
      \end{definition}
    inherits: []
    depends_on: []
    readings: []
  - label: "§4.2 d-regular case"
    kind: "assumption"
    source: "own"
    statement: |
      Consider a restricted-growth graph $G = (V,E)$;
      we will present the case in which
      $G$ is $d$-regular, but as we note below, the
      regularity can be relaxed to
      arbitrary degree distributions at the cost of a weaker
      but still constant bound on the number of connected clusters.
    inherits: []
    depends_on: ["Definition 4.1"]
    readings: []
  - label: "§4.2 greedy marking procedure"
    kind: "definition"
    source: "own"
    statement: |
      To build a 3-net clustering, we will iteratively identify vertices $v_1,
      v_2, ...$, `marking' vertices as we do this.
      Afterwards we will identify clusters $C_1, C_2, ...$ to go with these vertices.
      More explicitly, we perform the following procedure consisting of two principle stages:

      \vspace{-0.1cm}
      \begin{itemize}[leftmargin=11pt]
      \itemsep2pt
      \parskip1pt
      \parsep2pt
      \labelsep4pt

      \item Initially all vertices are unmarked.

      \item  While there are unmarked vertices, in step $j$ find an arbitrary
      unmarked vertex $v$, selecting $v$ to be vertex $v_j$ and marking all vertices
      in $B_2(v_j)$.

      \item Suppose $k$ such vertices are defined, and let $S = \{v_1, v_2, ..., v_k\}$.

      \item For every vertex $w$ of $G$, assign $w$ to the closest vertex $v_i \in S$,
      breaking ties consistently (e.g. in order of lowest index).

      \item For every $v_j$, let $C_j$ be the set of all vertices assigned to $v_j$.

      \end{itemize}

      The sets $C_1, \ldots, C_k$ are then our 3-net clustering.
    inherits: []
    depends_on: []
    readings: []
  - label: "Proposition 4.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}
      \label{claim2}
      Consider any 3-net clustering of a graph $G=(V,E)$. For all $w \in V$, the neighborhood $B_1(w)$ has a non-empty
      intersection with at most $\kappa^3$ distinct clusters.
      \end{proposition}
    inherits: ["Definition 4.1", "§4.2 d-regular case"]
    depends_on: ["§4.2 greedy marking procedure"]
    readings:
      - choice: "hypotheses of the statement"
        reading: "G is d-regular with restricted growth kappa"
        evidence: "the text before it says \"we will present the case in which G is d-regular\", and the proof uses both"
  - label: "Remark after Proposition 4.2"
    kind: "result"
    source: "own"
    statement: |
      The above result is formulated for $d$-regular graphs.
      But in fact one can show a weaker bound depending only on $\kappa$
      as in Proposition \ref{claim2} even for arbitrary restricted-growth graphs,
      without any requirement on the degrees.
      This weaker bound of $\kappa^6$ can be established by observing
      that any restricted-growth graph exhibits a ``bounded gradient''
      on the vertex degrees,
      whereby vertices that are near each other in the graph
      must have similar degrees.
      Combining this fact with
      proof of Proposition \ref{claim2} leads to the desired bound.
    inherits: ["Definition 4.1"]
    depends_on: ["Proposition 4.2", "§4.2 greedy marking procedure"]
    readings: []
  - label: "§4.3 standing assumptions"
    kind: "assumption"
    source: "own"
    statement: |
      Throughout this section we assume that all responses obey upper bounds and
      positive lower bounds, $Y_i^x \in [Y_m,Y_M]$ for both
      exposure to treatment and control, $x=0,1$.
      The reason for the positive lower bounds is that without them
      the users could all be responding zero to all treatments, making the variance zero
      regardless of the treatment scheme. We also assume the randomization probability $p$ is
      not degenerate, i.e. $p \in (0,1)$.
      We present the results for $d$-regular graphs to keep expressions
      manageable, but analogous results can be derived for arbitrary degrees.
    inherits: []
    depends_on: []
    readings: []
  - label: "Proposition 4.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}
      The variance of the HT estimator under full neighborhood exposure
      for vertex randomization
      of a graph with $n$ vertices
      is lower bounded by an exponential function in the degree $d$ of the graph,
       $\Var [ \hat{\tau} (Z)] \ge O(1/n) (p^{-(d+1)}+(1-p)^{-(d+1)}-1)$.
      \end{proposition}
    inherits: ["§4.3 standing assumptions", "§2 exposure model"]
    depends_on: ["§2 exposure conditions", "Equations (3)–(5)"]
    readings:
      - choice: "O(1/n) in a lower bound"
        reading: "Omega(1/n): the variance is at least a positive constant over n times the bracket"
        evidence: "the sentence says \"lower bounded\" and the proof ends with (Y_m^2/n) times the bracket"
      - choice: "the constant subtracted"
        reading: "the statement has -1 and the last line of the proof has -2; the proof gives the -2 form"
        evidence: "the two displays differ; both follow from the diagonal terms"
  - label: "Remark after Proposition 4.3"
    kind: "result"
    source: "own"
    statement: |
      For graphs with arbitrary degree distributions, this bound becomes
       $
      \Var [ \hat{\tau} (Z)] \ge O(1/n) \sum_{i=1}^n (p^{-(d_i+1)}+(1-p)^{-(d_i+1)}-2)
       $, which is exponential in the degree of each vertex, meaning
       that even a single high degree vertices can easily
       explode the variance.
    inherits: ["§4.3 standing assumptions", "§2 exposure model"]
    depends_on: ["Proposition 4.3"]
    readings:
      - choice: "O(1/n) in a lower bound"
        reading: "Omega(1/n): a positive constant over n times the sum"
        evidence: "as in Proposition 4.3, whose proof ends with (Y_m^2/n) times the bracket"
  - label: "Proposition 4.4"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}
      The variance of the HT estimator under full, $q$-fractional, or $k$-absolute
      neighborhood exposure for a 3-net cluster randomization
      of a restricted-growth graph
      is upper bounded by a function linear in the degree $d$ of the graph.
      \end{proposition}
    inherits: ["§4.3 standing assumptions", "§2 exposure model", "Definition 4.1", "§4.2 d-regular case"]
    depends_on: ["Proposition 4.2", "§4.2 greedy marking procedure", "§2 exposure conditions", "Equations (3)–(5)"]
    readings:
      - choice: "what is held fixed in \"linear in d\""
        reading: "Var <= (C/n)(d+1) with C depending on p, kappa, Y_M only"
        evidence: "the last display of the proof has that form"
symbols:
  - name: "S_i"
    meaning: "the set of clusters meeting i together with its neighbors N_i (closed neighborhood), section 3"
  - name: "s and X_s"
    meaning: "s = |S_i|, with i's own cluster indexed s; w_ij counts the neighbors of i in cluster j (section 3.1)"
  - name: "d"
    meaning: "the common degree; in section 4.1 powers of the cycle d = 2k, while k is also the absolute exposure threshold in sections 2 and 3"
  - name: "B_r(v)"
    meaning: "vertices within r hops of v, including v (section 4)"
```

## Findings

### 1. Proposition 3.1's base case is wrong

**The statement.** "The probability that vertex `i` is treated and `≥ k` neighboring vertices
are treated under independent cluster randomization is given by
`Pr[Z ∈ σ¹ᵢ] = p f(s−1, k−w_{is}; p, w)`", where

- `f(1, T) = p·1[T < w_{i1}]`, and
- `f(j, T) = p f(j−1, T−w_{ij}) + (1−p) f(j−1, T)`.

For control it gives `Pr[Z ∈ σ⁰ᵢ] = (1−p)[1 − f(s−1, dᵢ−k+1)]`.

**The two-line derivation above it is right.** It shows `Pr[Z ∈ σ¹ᵢ] = Pr[X_s = 1] · Pr[∑_{j<s} w_{ij}X_j ≥ k − w_{is}]`
and gives the tail recursion. So `f(j, T)` must be `Pr[∑_{l ≤ j} w_l X_l ≥ T]`, whose base case is
`f(1, T) = p·1[T ≤ w₁] + (1−p)·1[T ≤ 0]`. The printed base case has two errors:

- it uses `<` instead of `≤`;
- it drops the `(1−p)·1[T ≤ 0]` term. When `T ≤ 0` (for example when `i`'s own cluster
  already holds `k` of its neighbors) the tail probability is 1, not `p`.

Also, `f(0, ·)` is never defined, so the proposition doesn't cover `s = 1` (all of `i`'s
neighbors in its own cluster).

**Counterexample** (`published_expProb_counterexample`). Take two adjacent vertices, each its
own cluster, and absolute `k = 1` exposure at vertex 0. Then `s = 2`, `w_{is} = 0` and
`w_{i1} = 1`.

  |           | True probability | Published formula              |
  | --------- | ---------------- | ------------------------------ |
  | Treatment | `p²`             | `p f(1, 1) = p·p·1[1 < 1] = 0` |
  | Control   | `(1−p)²`         | `(1−p)[1 − f(1, 1)] = 1 − p`   |

**No reading of the text rescues it** (by hand). The prose above says "more than `k`" neighbors.

- Under that reading `f(j, T) = Pr[∑ > T]` and the base case is right for `T ≥ 0`. The
  treatment value `0` in the table above is then correct for "more than 1 neighbor", but the
  proposition says "`≥ k`" and its own derivation uses `≥ k − w_{is}`.
- Then the treatment formula computes "more than `k`" rather than the stated `≥ k`, and its
  argument `k − w_{is}` can be negative, where that base case fails.
- The control formula is wrong under either reading (it gives `1 − p`, not `(1−p)²`).

**The fix.** Use the base case `f(0, T) = 1[T ≤ 0]` and keep the paper's recursion. This is
`tailProb` in `ExperimentLib/Core/Exposure/ExposureCluster.lean`, which peels the head of a list, so the paper's cluster
order is simply reversed.

- `Pr_wsum_ge` proves that it equals the direct sum over all cluster assignments, for any list
  of distinct clusters and any integer threshold.
- `expProb_threshExp_treat_eq` proves `π¹ᵢ = p·f(s−1, ⌈tᵢ⌉ − w_{is})` for any threshold `tᵢ`: absolute
  `min(k, dᵢ)` or fractional `q dᵢ`.
- `expProb_threshExp_control_eq` proves `π⁰ᵢ = (1−p)[1 − f(s−1, dᵢ − ⌈tᵢ⌉ + 1)]`.
- `test_prop_3_1_corrected` checks both against enumeration for five exposure types on an
  irregular 8-vertex graph.

The `O(d_max · s)` runtime claim is unaffected.

### 2. The §4.1 cycle variances are half the true values

**The setting.** The paper takes the `n`-cycle, full neighborhood exposure, `p = 1/2`,
`Yᵢ(σ¹) = Ȳ` and `Yᵢ(σ⁰) = 0`, and reports:

- singleton clusters: `Var(τ̂) = (15/2)Ȳ²/n + O(1/n²)`;
- blocks of `c ≥ 2`: `(c/2 + 2 + 4/c)Ȳ²/n + O(1/n²)`.

**The true values are twice these.** Exact enumeration, the closed form and Lean agree.

- Singleton clusters give exactly `15Ȳ²/n` for every `n ≥ 5` (`ugander_cycle_singleton`). The
  diagonal gives `8 − 1 = 7`, the two neighbors at distance 1 give `2·(16/4 − 1) = 6`, and the
  two at distance 2 give `2·(8/4 − 1) = 2`. For any `p` the constant is
  `(p⁻³ − 1) + 2(p⁻² − 1) + 2(p⁻¹ − 1)` (`var_cycle_singleton`).
- Blocks give exactly `(c + 4 + 8/c)Ȳ²/n` when `c | n` and `n/c ≥ 3` (`ugander_cycle_blocks`).
- Neither formula has an `O(1/n²)` term: `n·Var` is constant in `n`. So the published
  "`(15/2)Ȳ²(1/n) + O(1/n²)`" is false, not just loose: `Var − (15/2)Ȳ²/n` is exactly
  `(15/2)Ȳ²/n`, which is not `O(1/n²)` (`not_isBigO_cycleSingletonVar_published`, and
  `not_isBigO_cycleBlockVar_published` for blocks). The correct limits are
  `n·Var → 15Ȳ²` and `(c + 4 + 8/c)Ȳ²` (`tendsto_cycleSingletonVar`, `tendsto_cycleBlockVar`).

**The size conditions are sharp.** The note previously said `n/c ≥ 4`; `n/c ≥ 3` suffices.

- With two blocks (`n/c = 2`) the block on the left and the block on the right are the same, so
  the formula fails: at `p = 1/2`, `n·Var/Ȳ²` is `12, 11, 11, 57/5` for `c = 2, 3, 4, 5`,
  against `10, 29/3, 10, 53/5`.
- Singleton clusters need `n ≥ 5`, so that the vertices at distance 2 are distinct: `n·Var/Ȳ²`
  is `21` at `n = 3` and `16` at `n = 4`.
- `test_var_cycle_singleton` and `test_var_cyclePow_blocks` check that the formulas hold exactly
  in these ranges and fail outside them.

**Where the factor goes missing.** The paper's own bracketed sum for `c ≥ 3`,
`(n + 4n/c) + (2n/c)(c+2) + (2n/c)∑_{k=2}^{c−2}(c−k+2) + 6n/c + 4n/c + 2n/c`, does equal
`n(c + 4 + 8/c)` (`ugander_cycle_bracket`). The factor of 2 is lost in "This reduces to".

**What survives.** The error is the same factor for every `c ≥ 2`, and the singleton constant
is also doubled, so these still hold:

- Figure 2(b), which normalizes by the `c = 1` variance;
- the claim that `c = 3` is optimal on the cycle: at every common `n` with at least three blocks in
  each clustering, blocks of 3 have strictly smaller variance than blocks of any other size
  (`var_cycle_three_lt`). The true constants are `15` at `c = 1` and
  `c + 4 + 8/c` for `c ≥ 2`, which is `10, 29/3, 10` at `c = 2, 3, 4`; `c = 3` is the strict
  minimizer over all integers `c ≥ 1` (`cycleConst_three_lt`).

`test_cycle_variance_is_twice_the_published_constant`, `test_ugander_cycle_blocks_and_published`, and
`test_cycle_c3_beats_every_other_block_size` check this.

**The cycle-power bound is correct, with room to spare.** It is
`Var ≤ Y_M²(p⁻² − 1)(3d+2)/n` for blocks of `d + 1` on the `k`-th power of the cycle (`d = 2k`).
Lean proves it for `|Yᵢ(σ¹)| ≤ Y_M` and `Yᵢ(σ⁰) = 0`, for any number of blocks
(`ugander_cycle_power_bound`).

- **The print bounds `Yᵢ(σ¹)` only from above (nit).** If every `Yᵢ(σ¹) = −1` and `Y_M = 0`, the bound
  is zero and the variance is positive: `29/54` at `n = 18`, `k = 1`, `p = 1/2` (exact computation).
  The derivation bounds `YᵢYⱼ` by `Y_M²`, so `|Yᵢ(σ¹)| ≤ Y_M` is what is meant.
- **Zero control outcomes are needed.** They carry over from the cycle example. With
  `Yᵢ(σ¹) = Yᵢ(σ⁰) = 1` in the same case, `n·Var = 100/3` against the bound's `24` (exact
  computation).
- **Exact value.** With uniform outcomes,
  `Var = Ȳ²[(p⁻¹ − 1)(2d + 1)² + (p⁻¹ − 1)²d²]/((d + 1)n)` (`ugander_cycle_power_exact`). At
  `p = 1/2`, `n·Var/Ȳ² = (5d² + 4d + 1)/(d + 1)`, which is `29/3, 97/5, 205/7` for `d = 2, 4, 6`,
  against the bound's `3(3d + 2) = 24, 42, 60`. The bound grows like `9d`, the truth like `5d`.
- **Why the bound holds.** With `x = p⁻¹ − 1`,
  `(x² + 2x)(3d + 2)(d + 1) − [x(2d + 1)² + x²d²] = x²(2d² + 5d + 2) + x(2d² + 6d + 3) ≥ 0`.
- **General blocks.** The same proof gives the exact variance for any block size `c ≥ 2k` on
  the `k`-th power (`var_cyclePow_blocks`):
  `Var = Ȳ²[(p⁻¹ − 1)(c + d)² + (p⁻¹ − 1)²d²]/(cn)`. At `p = 1/2` this is
  `(c + 2d + 2d²/c)Ȳ²/n`, minimized near `c ≈ √2·d`, not at the paper's `c = d + 1`.
- `test_ugander_cycle_power_exact_and_bound`, `test_cycle_power_bound_signed_and_few_blocks` (signed
  outcomes and one to four blocks), and
  `test_cycle_power_bound_needs_two_sided_bound_and_zero_control` check this exactly;
  `test_cycle_power_bound` repeats the bound in floating point.

**How the Lean proof works.** `ZMod n` is relabeled as `ZMod (n/c) × Fin c` (block, offset;
`blockPt`), so translation by a block is an automorphism. The double sum
`∑ᵢⱼ((1 + x)^{|Sᵢ ∩ Sⱼ|} − 1)` becomes `n/c` times a sum over offset pairs of
`∑_δ((1 + x)^{|A ∩ (δ + B)|} − 1)`. The cluster sets `A` have only four shapes, `{0}`, `{−1, 0}`,
`{0, 1}` and `{−1, 0, 1}`, and an inclusion–exclusion over their points reduces each sum to sizes
and self-overlaps (`corr_single`, `corr_pair`, `corr_triple`).

### 3. The proof of Proposition 3.3 claims an "if and only if" that fails

**The claim.** The proof says "`π^{xx}_{ij} = πˣᵢπˣⱼ` if and only if `i` and `j` have no common
cluster neighbors". It adds that whenever `|Sᵢ ∩ Sⱼ| > 0`, `π^{xx}_{ij} > πˣᵢπˣⱼ` and
`π¹⁰ᵢⱼ < π¹ᵢπ⁰ⱼ` for full, `k`-neighborhood and `q`-fractional exposure.

**Only the "if" direction holds in general.** Take absolute `k = 1` exposure, edges `0–1`, `0–2`, and
`3–4`, and clusters `A = {0, 1}` and `C = {2, 3, 4}`. Then `S₀ = {A, C}` and `S₃ = {C}` share `C`.
Unit 0's neighbor in its own cluster already meets the threshold, so its exposure is the coin of `A`,
and unit 3's exposure is the coin of `C`. The two are independent, so
`π^{xy}₀₃ = πˣ₀πʸ₃` for all four pairs of arms and every `p`
(`shared_cluster_indep_counterexample`, in Lean; `test_prop_3_3_proof_iff_is_false`, exactly). This
refutes the equality claim and both strict inequalities. Fractional `q = 1/2` gives the same events
here (exact computation), and `test_prop_3_3_proof_iff_fails_without_degenerate_threshold` has an
absolute `k = 2` example. For full exposure the claim is right when `p ∈ (0, 1)`, from the closed forms
`π¹¹ᵢⱼ = p^{|Sᵢ∪Sⱼ|}` and `π¹⁰ᵢⱼ = 0` when `Sᵢ ∩ Sⱼ ≠ ∅`.

An earlier version of this note used `k = 0`, a degenerate threshold.

**Two slips in the same proof (nit).** "`πˣᵢ` is `O(1)`" should say that `1/πˣᵢ` is `O(1)`. "They are
all positive" holds only for nonnegative outcomes, which the proposition does not assume.

**The proposition itself is fine.** It only needs the "if" direction, which is
`cov_htUnit_eq_zero`: local exposure conditions and disjoint cluster sets give uncorrelated HT
terms.

**The Lean version replaces `O(·)` with an explicit bound** (`var_htExp_le_of_bounded_degree`). With degrees at
most `Δ`, clusters of at most `c` units, and outcomes with `|Y| ≤ Y_M`, of either sign,

`Var(τ̂) ≤ Y_M²((Δ+1)²c + 1)[(p^{-(Δ+1)} − 1) + ((1−p)^{-(Δ+1)} − 1) + 2]/n`.

The count `(Δ+1)²c` of dependent units is the proof's argument made exact
(`card_depSet_le_bounded`). No sign is needed because the covariance of two dependent units is at
most the average of their variances (`var_htExp_cluster_abs_le`, `test_signed_outcomes_prop_3_3`).

### 4. Proposition 4.3's constants, and the remark after it

**The remark for arbitrary degrees is too large by a factor of `n` (minor).** It prints
`Var ≥ O(1/n) ∑ᵢ (p^{-(dᵢ+1)} + (1−p)^{-(dᵢ+1)} − 2)`. In the regular case `n` equal terms times
`1/n²` give the `1/n`; the remark keeps the `1/n` and the sum. Take a graph with no edges, `p = 1/2`,
and every outcome 1. Then `Var = 4/n` (`var_edgeless`), while `(1/n) ∑ᵢ (…) = 2` for every `n`, so no
constant `c > 0` makes the printed bound true for all `n` (`vertexRemark_published_false`, in Lean;
`test_remark_after_prop_4_3_needs_one_over_n_squared`, exactly). The correct bound has `1/n²`:
`Var ≥ (Y_m²/n²)∑ᵢ(p^{-(dᵢ+1)} + (1−p)^{-(dᵢ+1)})` (`var_fullExp_vertex_ge`), with equality in this
example. The sentence it supports, that one unit of high degree can dominate the variance, survives.
An earlier version of this note said that the Lean bound matches the remark; it does not.

**Statement and proof disagree on the constant.** The statement reads
`Var ≥ O(1/n)(p^{-(d+1)} + (1−p)^{-(d+1)} − 1)`, while the proof ends with
`(Y_m²/n)(p^{-(d+1)} + (1−p)^{-(d+1)} − 2)`. `O` should be `Ω`.

**Both bounds hold, and a sharper one does too.** The proof drops the diagonal of eq. (5), which
contributes `+2∑ᵢ Y¹ᵢY⁰ᵢ/n² ≥ 2Y_m²/n`. Keeping it gives
`Var ≥ (Y_m²/n)(p^{-(d+1)} + (1−p)^{-(d+1)})` (`le_var_htExp_fullExp`). The stated and proved
forms follow as `le_var_htExp_fullExp_sub_one` and `le_var_htExp_fullExp_sub_two`.

**The sharp form is attained.** With no edges and constant outcomes it holds with equality.

**A generalization.** The lower bound holds for any clustering, with `|Sᵢ|` in place of `d + 1`
(`var_htExp_fullExp_ge`).

**The only assumption used is `Y_m ≥ 0`.** The paper assumes `Y_m > 0`.

**Positive association comes from closed forms.** The proof needs `π^{xx}_{ij} ≥ πᵢπⱼ` and
`π^{xy}_{ij} ≤ πˣᵢπʸⱼ`. For full exposure these follow from the exact joint probabilities
`p^{|Sᵢ∪Sⱼ|}`, `(1−p)^{|Sᵢ∪Sⱼ|}` and `1[Sᵢ ∩ Sⱼ = ∅]p^{|Sᵢ|}(1−p)^{|Sⱼ|}`, with no Harris
inequality (`fullExp_assoc_*`).

### 5. Proposition 4.4: correct, with a loose exponent

**Every step of the proof checks out:**

- `π¹ᵢ ≥ p^{κ³}` (Proposition 4.2 plus nesting under full exposure);
- dependent units lie in `B₆(i)`, so at most `κ⁵(d+1)` of them (`depSet_subset_ball_six`,
  `card_depSet_le`);
- `π¹¹ᵢⱼ ≤ p` (`jointProb_threshExp_true_le`);
- `−(π¹⁰/(π¹π⁰) − 1) ≤ 1`.

**The exponent is looser than needed** (by hand). From these bounds the ratio is
`π¹¹ᵢⱼ/(π¹ᵢπ¹ⱼ) ≤ p/p^{2κ³} = p^{1−2κ³}`, while the paper writes `p^{−2κ³−1}`. That is larger
when `p < 1`, so the stated bound is still valid.

**Proved as stated** (`var_htExp_threeNet_le`). The Lean version sums the paper's three bounds:

`Var ≤ (Y_M²/n)[(p^{-κ³} − 1) + κ⁵(d+1)(p^{−2κ³−1} − 1)] + (same with 1 − p) + (2Y_M²/n)[κ⁵(d+1) + 1]`.

It holds for any threshold exposures with thresholds at most the degree: full, absolute `k` and
fractional `q ≤ 1`. `var_htExp_threeNet_fullExp_le` specializes it to full exposure.

**A sharper bound** (`var_htExp_threeNet_le_floor`) uses `π_ij ≤ min(πᵢ, πⱼ)`, so the ratio
`π_ij/(πᵢπⱼ)` is at most `p^{−⌊κ³⌋}`:

`Var ≤ (Y_M²/n)(κ⁵(d+1) + 1)[(p^{−⌊κ³⌋} − 1) + ((1−p)^{−⌊κ³⌋} − 1) + 2]`.

**Where regularity enters.** The proofs use `d`-regularity only through `|B₁(v)| = d + 1`.
The paper's closing remark, that a linear bound holds for arbitrary degrees, is
`var_htExp_threeNet_le_of_maxDeg`: `κ⁶` clusters per neighborhood (`card_clusSet_le_pow_six`, via
the "bounded gradient" `d_w + 1 ≤ κ³(d_c + 1)` for `c ∈ B₃(w)`) and `κ⁵(Δ+1)` dependent units.

**Where boundedness enters.** Outcomes are assumed in `[0, Y_M]`. The paper assumes
`[Y_m, Y_M]` with `Y_m > 0`. The upper bound needs only nonnegativity, because negative
pairwise terms are bounded by zero (`mul_mul_le_of_bounds`).

`test_prop_4_4_bounds` checks the chain `Var ≤ sharp ≤ paper` on a torus and two cycle powers
under the greedy 3-net clustering.

### 6. Proposition 4.2 and the 3-net clustering

**The proof is correct.** `ThreeNet` records the output of the greedy marking:

- centers are pairwise outside each other's 2-balls;
- 2-balls cover the graph;
- each vertex is assigned to a nearest center.

**The two intermediate claims are proved:**

- `C_j ⊆ B₂(v_j)` (`ThreeNet.mem_ball_two_assign`);
- `B₁(v_i) ∩ B₁(v_j) = ∅` (`ThreeNet.disjoint_cnbhd`).

**The counting step is `ThreeNet.sum_deg_le_card_ball_four`.** The closed neighborhoods of the
centers of clusters meeting `B₁(w)` are disjoint subsets of `B₄(w)`.

**`ThreeNet.exists_` shows the hypotheses can be met.** A 3-net clustering exists on every
finite graph: take a maximal 2-separated set of centers.

The greedy procedure itself is not formalized; any run of it yields a `ThreeNet`.

### 7. Smaller points

- **§3.1.** "the probability of network exposure to treatment simply becomes
  `Pr(Z ∈ σ⁰ᵢ) = p^{|Sᵢ|}` and to control becomes `Pr(Z ∈ σ¹ᵢ) = (1−p)^{|Sᵢ|}`": the superscripts
  are swapped.
- **Eq. (4) preamble.** `π^{xy}_{ij} := Pr[Z ∈ (^x_i ∪ σ^y_j)]` should be `σˣᵢ ∩ σʸⱼ`, and eq.
  (5) has `Yᵢ(^0_i)`. Both are typos.
- **Eq. (5)'s diagonal term `−∑ᵢ Y¹ᵢY⁰ᵢ`** needs `σ¹ᵢ ∩ σ⁰ᵢ = ∅`. That holds for every
  neighborhood condition (`i` itself must be treated or control), but not in the "no effect" case
  `σ¹ᵢ = σ⁰ᵢ` allowed in §2. The all-pairs formula `var_htExp` needs no disjointness; `cov_hatY`
  assumes it.
- **The fractional core of `G[V']` (nit).** §2 defines fractional `q`-core exposure as membership in
  "the fractional `q`-core of the graph `G[V']`", and Definition 2.1 measures degrees in the graph
  whose core is taken. Read literally, degrees are those of `G[V']`, so `G[V']` is its own fractional
  `q`-core for every `q ≤ 1` and every treated unit is core exposed. Proposition 3.2 would then fail
  (`test_fractional_core_with_induced_degrees_is_just_treatment`, exact computation). The intended
  reading, degrees in `G`, is plain, and `coreExp` uses it through the thresholds `q dᵢ`.
- **"max(degree, `k`)-core" (minor).** "A parsimonious solution … may be to consider heterogeneous
  max(degree, `k`)-core exposure" should be `min`, by analogy with neighborhood exposure. With `max`, a
  unit of degree below `k` is exposed under no assignment (`not_coreExp_max_of_deg_lt`); with `min`,
  every unit is exposed when all receive the condition (`coreExp_min_of_all`).
- **"Core exposure conditions are strictly stronger" (nit)** than neighborhood exposure. Containment
  holds (`threshExp_of_coreExp`), and it is strict for some conditions, such as `q = 1` on a path
  (`coreExp_contained_strict_path`). It is not always strict: absolute 1-core exposure and absolute
  1-neighborhood exposure are the same condition on every graph, because a unit and one treated
  neighbor already have minimum degree one (`coreExp_one_iff_threshExp_one`).
- **Component exposure.** `componentExp` asks that `i` and every unit it can reach receive the
  condition. It implies every neighborhood exposure (`threshExp_of_componentExp`), and it is
  fractional `q`-core exposure at `q = 1`, as the paper says (`coreExp_deg_iff_componentExp`).
- **Definition 2.1.** The heterogeneous `k`-core is the maximal subgraph. `coreExp` defines
  membership as "some `W ∋ i` of `x`-units in which every `v ∈ W` has `≥ t_v` neighbors in `W`".
  `exists_max_core` proves that a largest such `W` exists and that `coreExp` is membership in it;
  `test_core_exposure_definition_and_prop_3_2` checks it against peeling.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Prop 3.1 | corrected | moderate | The printed base case gives wrong probabilities (`0` for `p²`, `1 − p` for `(1−p)²`), so a reader implementing the dynamic program gets wrong exposure probabilities. Not `major`: the repair is one line (`f(0, T) = 1[T ≤ 0]`) and the `O(d_max · s)` runtime claim and the derivation above the recursion are right. |
| §4.1 cycle variances | corrected | moderate | Both constants are half the true values and the `O(1/n²)` remainder is false, so the printed variance numbers are wrong. Not `major`: the same factor hits every `c ≥ 2` and the `c = 1` constant, so Figure 2(b) and the conclusion that `c = 3` is optimal survive. |
| Prop 3.3 | asStated | moderate | The proposition is right but its proof claims `π_ij = πᵢπⱼ` iff `Sᵢ ∩ Sⱼ = ∅`, and the "only if" fails for absolute `k = 1` exposure. A wrong proof step with the conclusion intact. |
| §3.1 full-exposure probability | asStated | nit | `σ⁰` and `σ¹` are swapped in the text. |
| Eqs (3)–(5) | asStated | nit | `π^{xy}_{ij}` is defined with `∪` for `∩`, and (5) has `Yᵢ(^0_i)`; typos only. |
| Prop 4.3 | asStated | nit | The statement writes `O` for `Ω` and statement and proof end with different constants; both are valid and a sharper bound holds. |
| Prop 4.4 | asStated | remark | Every step checks out; one exponent is looser than needed and a sharper bound is proved. |
| §4.1 cycle powers bound | asStated | nit | The outcomes are bounded only from above in the print; the derivation needs `\|Y¹\| ≤ Y_M`. The bound then holds with room to spare, and the exact value is found. |
| Remark after Prop 4.3 | corrected | minor | The factor is `1/n²`, not `1/n`. A side remark; the point it makes survives. |
| §3.1 `max`-degree core exposure (the sentence is in §2) | corrected | minor | Should read `min`; with `max` a vertex of degree below `k` can never be exposed. Easy to repair. |
| §2 core exposure strictly stronger | corrected | nit | Containment holds but is not always strict. |
| Def 2.1 | asStated | nit | Applied literally to `G[V']`, the fractional core uses induced degrees and is trivial; degrees in `G` are meant. |

## Not formalized, and why

- **Monte Carlo core-exposure probabilities** (§3.1). The paper only mentions these.
- **The greedy marking procedure** of §4.2, as an algorithm. `ThreeNet` records its output
  properties; `ThreeNet.exists_` constructs one non-algorithmically.
- **Figure 2(c)** (simulated variance for cycle powers). This is a simulation, not a claim.

## Assumption ledger

| Result | Hypothesis in the Lean | Why it is needed | Status |
|---|---|---|---|
| Every variance result | `p ∈ (0, 1)`, fixed as `n` grows | exposure probabilities bounded away from zero | stated in §4.3, implied in §3 |
| Unbiasedness, eqs. (3)–(5) | nonzero exposure probabilities | the estimator divides by them | stated ("assuming the probabilities are positive") |
| Eqs. (4)–(5), covariance | `σ¹ᵢ ∩ σ⁰ᵢ = ∅` | the diagonal term `−∑ᵢ Y¹ᵢY⁰ᵢ` | implied by neighborhood exposure; the "no effect" case of §2 is excluded |
| Propositions 3.3 and 4.4, component containment | thresholds at most the degree | exposure is possible | implied: `min(k, dᵢ)`, and `q dᵢ` with `q ≤ 1` |
| Proposition 3.3 | `\|Y\| ≤ Y_M` | `O(1)` outcomes made explicit | stated |
| §4.1 cycle variances and `c = 3` | `c ∣ n` and `n/c ≥ 3`, or `n ≥ 5` for singletons | distinct neighboring blocks | regularity: `c` is fixed and `n` grows |
| §4.1 cycle powers bound | `\|Yᵢ(σ¹)\| ≤ Y_M` | the print's one-sided bound does not suffice | reading (finding 2) |
| §4.1 cycle powers bound | `Yᵢ(σ⁰) = 0` | with nonzero control outcomes the bound can fail | carried over from the cycle example (finding 2) |
| §4.1 cycle powers bound | `(d+1) ∣ n` | contiguous blocks of `d + 1` tile the cycle | implied by the setting |
| §4.1 cycle powers, exact value | at least three blocks | distinct neighboring blocks | our own result, not the paper's |
| Proposition 4.3 and the remark after it | `Y ≥ Y_m ≥ 0` | off-diagonal terms are nonnegative | weaker than the paper's `Y_m > 0` |
| Proposition 4.4 | `0 ≤ Y ≤ Y_M` | drops negative pair terms | weaker than the paper's `[Y_m, Y_M]` with `Y_m > 0` |
| Definition 2.1, Proposition 3.2 | fractional thresholds use degrees in `G` | induced degrees make the condition trivial | reading (finding 7) |

## Upstream search

Searched with `scripts/find-upstream.py`; logs in `~/data/experiment-lib/logs/upstream-search/`:
`2026-12-24-ugander-rv-components.txt`, `2026-12-24-ugander-rv-core.txt`, and
`2026-12-24-ugander-fix-exposure.txt`.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Exposure mappings and the HT estimator | present, bridged | Causalean `ExposureMappingInterference`; `ExperimentLib/Core/Exposure/ExposureMapping.lean` shows that this estimator is an instance |
| Variance of a sum over dependent pairs (Proposition 3.3) | present, used | `Var_sum_le_sum_card_mul_Var` (`ExperimentLib/Statistics/DesignBased/DependencyVariance.lean`) |
| Connected components (component exposure) | present, not used | Mathlib `SimpleGraph.ConnectedComponent` (`Mathlib/Combinatorics/SimpleGraph/Connectivity/Connected.lean`). The paper code uses `ExperimentLib.Graph`, so it states reachability with Mathlib's `Relation.ReflTransGen` |
| Heterogeneous core (Definition 2.1) | partial | PaperLib `kCoreVerts` (`Combinatorics/SimpleGraph/KCore.lean`): one natural number `k` for all vertices, on `SimpleGraph`; `coreExp` needs a real threshold per vertex |
| Weighted Poisson-binomial tail (Proposition 3.1) | partial | TauCeti `poissonBinomialMeasure` (`Probability/Distributions/PoissonBinomial/Basic.lean`) and cslib-frontier `Probability/PoissonBinomial.lean`: laws of unweighted success counts, not the integer-weighted tail |
| Restricted-growth graphs (Definition 4.1) | absent | term `restricted.?growth`: PaperLib's `RestrictedGrowth` files are about set partitions |
| 3-net clusterings (§4.2) | absent for this graph type | term `3-net` matches only this library; for metric spaces Mathlib has `Metric.IsSeparated` (`Topology/MetricSpace/MetricSeparated.lean`) |

## Reviews

On 2026-12-24 one agent re-derived the results from the LaTeX source, and another back-translated the
Lean statements and graded them. Applying the reviews added the finding on the remark after
Proposition 4.3, replaced the degenerate witness against the proof of Proposition 3.3, dropped the sign
condition from Proposition 3.3 and the sign and block-count conditions from the cycle-power bound,
and added the component-exposure half of §2, the comparison of variances behind `c = 3`, and the
three core-exposure checks of finding 7. The grades of the statements added or changed in that pass
were written by the agent that made the changes. A second reader then graded them from the Lean on 2026-12-24
and disagreed on one, `sec_4_1_cycle_power_bound`, now corrected. Not checked: the published KDD version, Figure 1, and the simulation in Figure 2(c).

## Statement grades

```yaml
- alias: sec_2_full_iff_thresh
  label: "§2 exposure conditions"
  grade: matched
  back_translation: |
    For any graph, condition x, unit i and assignment z: every unit of the closed neighborhood
    B1(i) receives x iff z_i = x and at least d_i neighbors of i receive x. Absolute-k and
    fractional-q exposure are definitions (thresholds min(k, d_i) and q d_i), not part of this
    theorem.
- alias: sec_2_thresh_mono
  label: "§2 exposure conditions"
  grade: matched
  back_translation: |
    If t_i <= t'_i for all i, threshold exposure to x at t' (z_i = x and at least t'_i neighbors
    with x) implies threshold exposure to x at t.
- alias: def_2_1
  label: "Definition 2.1"
  grade: matched
  back_translation: |
    Definition. i is core exposed to x at thresholds t under z iff some finite set W containing i
    has, for every v in W, z_v = x and at least t_v neighbors inside W. With z constant and t_v =
    q d_v (degrees in G) this is membership in the fractional q-core.
- alias: def_2_1_maximal
  label: "Definition 2.1"
  grade: matched
  back_translation: |
    Finite U, any graph, thresholds t, condition x, assignment z: there is a set W whose members
    all receive x and have at least t_v neighbors in W, which contains every other set with that
    property, and i is core exposed iff i is in W.
- alias: sec_2_core_imp_nbhd
  label: "§2 core exposure implies neighborhood exposure"
  grade: matched
  back_translation: |
    Core exposure to x at thresholds t implies threshold neighborhood exposure to x at t, for
    every graph, unit, and assignment.
- alias: sec_2_component_imp_nbhd
  label: "§2 core exposure implies neighborhood exposure"
  grade: matched
  back_translation: |
    If t_v <= d_v for all v, and i and every unit joined to i by a path receive x, then i receives
    x and at least t_i of its neighbors do.
- alias: sec_2_not_vice_versa
  label: "§2 core exposure implies neighborhood exposure"
  grade: matched
  back_translation: |
    On the path 0 - 1 - 2 with 0 and 1 treated and 2 in control: every unit of B1(0) is treated,
    but not every unit reachable from 0 is, and 0 is not core exposed at the thresholds 1 * d_v.
- alias: sec_2_component
  label: "§2 component exposure"
  grade: matched
  back_translation: |
    Definition. i is component exposed to x under z iff z_j = x for every j reachable from i by a
    finite (possibly empty) chain of neighbors.
- alias: sec_2_one_core_iff_component
  label: "§2 component exposure"
  grade: matched
  back_translation: |
    Finite U: core exposure at the thresholds 1 * d_v, degrees in G, holds iff component exposure
    does, for every unit, condition, and assignment.
- alias: sec_2_core_not_strict
  label: "§2 core exposure strictly stronger"
  grade: counterexample
  back_translation: |
    On every graph, core exposure at the constant threshold 1 holds iff threshold neighborhood
    exposure at the constant threshold 1 does. So absolute 1-core exposure is not strictly
    stronger than absolute 1-neighborhood exposure on any graph.
- alias: sec_2_core_contained
  label: "§2 core exposure strictly stronger"
  grade: repair
  back_translation: |
    For every graph, thresholds t, and condition x, core exposure at t implies threshold exposure
    at t; and on the path 0 - 1 - 2 some unit and assignment have fractional 1-neighborhood
    exposure to treatment without core exposure at the thresholds 1 * d_v.
- alias: sec_2_max_core_infeasible
  label: "§3.1 max-degree core exposure"
  grade: counterexample
  back_translation: |
    If d_i < k, then i is core exposed at the thresholds max(d_v, k) under no assignment.
- alias: sec_2_min_core_feasible
  label: "§3.1 max-degree core exposure"
  grade: repair
  back_translation: |
    Finite U: when every unit receives x, every unit is core exposed to x at the thresholds
    min(d_v, k), for every k.
- alias: sec_3_ht_unbiased
  label: "§3 Horvitz–Thompson unbiasedness"
  grade: matched
  back_translation: |
    Finite U, any finite design, any exposure families E1, E0, outcomes properly specified, all
    exposure probabilities nonzero: the expectation of the HT estimator equals
    (1/n) sum_i (Y_i(all treated) - Y_i(all control)).
- alias: sec_3_1_prob_treat
  label: "§3.1 full-exposure probability"
  grade: matched
  back_translation: |
    Independent Bernoulli(p) cluster randomization, p in [0,1]: the probability that every unit of
    B1(i) is treated is p^{|S_i|}, S_i the clusters meeting B1(i).
- alias: sec_3_1_prob_control
  label: "§3.1 full-exposure probability"
  grade: matched
  back_translation: |
    Same setting: the probability that every unit of B1(i) is in control is (1-p)^{|S_i|}.
- alias: prop_3_1_counterexample
  label: "Proposition 3.1"
  grade: counterexample
  back_translation: |
    With f the recursion as printed (f(1,T) = p 1[T < w_1]; f(0,.) set to 0, unused): on two
    adjacent units in singleton clusters, absolute k = 1 exposure at unit 0, p in (0,1]:
    Pr(treatment exposure) = p^2 while p f(1,1) = 0; Pr(control exposure) = (1-p)^2 while
    (1-p)(1 - f(1,1)) = 1-p (these differ for p < 1). The repaired recursion gives p^2 and (1-p)^2.
- alias: prop_3_1_treat
  label: "Proposition 3.1"
  grade: repair
  back_translation: |
    p in [0,1], any graph and clustering, real thresholds k_i. Pr(i treated and at least k_i
    neighbors treated) = p * tail((w_ic)_{c in S_i minus own}, ceil(k_i) - w_{i,own}), where w_ic
    counts neighbors of i in cluster c, tail([], T) = 1[T <= 0], and
    tail(w::ws, T) = p tail(ws, T-w) + (1-p) tail(ws, T).
- alias: prop_3_1_control
  label: "Proposition 3.1"
  grade: repair
  back_translation: |
    Same setting: Pr(i in control and at least k_i neighbors in control) =
    (1-p) (1 - tail((w_ic)_{c in S_i minus own}, d_i - ceil(k_i) + 1)).
- alias: prop_3_1_recursion
  label: "Proposition 3.1"
  grade: side result
  back_translation: |
    Proof step: for a duplicate-free list of clusters, natural weights and integer T,
    Pr(sum_c w_c 1[c treated] >= T) equals the recursion tail with base case 1[T <= 0].
- alias: prop_3_2
  label: "Proposition 3.2"
  grade: matched
  back_translation: |
    Any finite design, graph, real thresholds t, condition x, unit i:
    Pr(i core exposed to x at t) <= Pr(i threshold neighborhood exposed to x at t). Thresholds are
    fixed numbers, so the fractional case uses t_v = q d_v with degrees in G.
- alias: eq_3_5_decomp
  label: "Equations (3)–(5)"
  grade: matched
  back_translation: |
    Under proper specification, Var(tau-hat) = Var(Y-hat^1) + Var(Y-hat^0)
    - 2 Cov(Y-hat^1, Y-hat^0).
- alias: eq_3_5_var_mean
  label: "Equations (3)–(5)"
  grade: regularity
  back_translation: |
    All pi_i nonzero: Var((1/n) sum_i 1[E_i] y_i / pi_i) = (1/n^2) [sum_i (1-pi_i)/pi_i y_i^2
    + sum_i sum_{j != i} (pi_ij - pi_i pi_j)/(pi_i pi_j) y_i y_j].
- alias: eq_3_5_cov_means
  label: "Equations (3)–(5)"
  grade: regularity
  back_translation: |
    E1_i and E0_i disjoint for every unit, all pi^1_i and pi^0_i nonzero:
    Cov(Y-hat^1, Y-hat^0) = (1/n^2) [sum_i sum_{j != i}
    (pi^10_ij - pi^1_i pi^0_j)/(pi^1_i pi^0_j) y1_i y0_j - sum_i y1_i y0_i].
- alias: eq_3_5_var_all_pairs
  label: "Equations (3)–(5)"
  grade: regularity
  back_translation: |
    Under proper specification with all probabilities nonzero: Var(tau-hat) = (1/n^2) sum over all
    ordered pairs (i,j), including i = j, of y1_i y1_j c^11_ij - y1_i y0_j c^10_ij
    - y0_i y1_j c^01_ij + y0_i y0_j c^00_ij, with c^xy_ij = pi^xy_ij/(pi^x_i pi^y_j) - 1.
- alias: prop_3_3
  label: "Proposition 3.3"
  grade: matched
  back_translation: |
    p in (0,1), degrees <= Delta, clusters of at most c units, threshold exposures with thresholds
    at most the degree, properly specified outcomes with |y1_i|, |y0_i| <= Y_M: Var(tau-hat) <=
    Y_M^2 ((Delta+1)^2 c + 1) [(p^-(Delta+1) - 1) + ((1-p)^-(Delta+1) - 1) + 2] / n.
- alias: prop_3_3_proof_iff_false
  label: "Proposition 3.3"
  grade: side result
  back_translation: |
    Check on a proof step: units 0..4, edges 0-1, 0-2, 3-4, clusters {0,1} and {2,3,4}, absolute k
    = 1 exposure, p in [0,1]. Units 0 and 3 have degree at least 1, S_0 and S_3 intersect, and
    pi^xy_03 = pi^x_0 pi^y_3 for all four pairs of arms.
- alias: prop_3_3_proof_if
  label: "Proposition 3.3"
  grade: side result
  back_translation: |
    Proof step: for local exposure conditions and S_i, S_j disjoint, the HT terms of i and j have
    zero covariance.
- alias: sec_4_1_cycle_singleton
  label: "§4.1 cycle variances"
  grade: repair
  back_translation: |
    n >= 5 cycle, singleton clusters, p = 1/2, full exposure, outcomes properly specified with
    y1 = Ybar, y0 = 0: Var(tau-hat) = 15 Ybar^2 / n exactly.
- alias: sec_4_1_cycle_singleton_false
  label: "§4.1 cycle variances"
  grade: side result
  back_translation: |
    Same setting with Ybar != 0: n Var(tau-hat) != (15/2) Ybar^2 at each n >= 5. By itself this
    does not contradict a statement with an O(1/n^2) remainder.
- alias: sec_4_1_cycle_singleton_not_bigO
  label: "§4.1 cycle variances"
  grade: counterexample
  back_translation: |
    Ybar != 0, n = N+5: Var(tau-hat) - (15/2) Ybar^2 / n is not O(1/n^2) as N -> infinity.
- alias: sec_4_1_cycle_blocks
  label: "§4.1 cycle variances"
  grade: repair
  back_translation: |
    n = m c, m >= 3, c >= 2, contiguous blocks of c, p = 1/2, full exposure, y1 = Ybar, y0 = 0:
    Var(tau-hat) = (c + 4 + 8/c) Ybar^2 / n exactly.
- alias: sec_4_1_cycle_blocks_false
  label: "§4.1 cycle variances"
  grade: side result
  back_translation: |
    Same setting with Ybar != 0: n Var(tau-hat) = 2 (c/2 + 2 + 4/c) Ybar^2, hence differs from
    (c/2 + 2 + 4/c) Ybar^2 at each such n.
- alias: sec_4_1_cycle_blocks_not_bigO
  label: "§4.1 cycle variances"
  grade: counterexample
  back_translation: |
    c >= 2 fixed, Ybar != 0, n = (N+3)c: Var(tau-hat) - (c/2 + 2 + 4/c) Ybar^2 / n is not
    O(1/n^2) as N -> infinity.
- alias: sec_4_1_cycle_bracket
  label: "§4.1 cycle variances"
  grade: side result
  back_translation: |
    Algebraic identity for natural c >= 3: (1 + 4/c) + (2/c)(c+2)
    + (2/c) sum_{k=2}^{c-2}(c-k+2) + 6/c + 4/c + 2/c = c + 4 + 8/c (the printed bracket
    divided by n).
- alias: sec_4_1_c_three_optimal
  label: "§4.1 cycle, c = 3 is optimal"
  grade: regularity
  back_translation: |
    n = m c = 3 m3 with m, m3 >= 3, c >= 1, c != 3, the n-cycle, p = 1/2, full exposure, outcomes
    properly specified with y1 = Ybar != 0 and y0 = 0: Var(tau-hat) with contiguous blocks of 3 is
    strictly smaller than with contiguous blocks of c. For c = 1 the blocks are single vertices.
    (At least three blocks is the large-n regime of the paper.)
- alias: sec_4_1_c_three_constants
  label: "§4.1 cycle, c = 3 is optimal"
  grade: side result
  back_translation: |
    For the function K(1) = 15, K(c) = c + 4 + 8/c otherwise: K(3) is smaller than K(c) for every c >= 1 other
    than 3. Arithmetic only.
- alias: sec_4_1_cycle_power_bound
  label: "§4.1 cycle powers bound"
  grade: "regularity"
  back_translation: |
    k >= 1, n = m(2k+1) with m >= 1, k-th cycle power, blocks of 2k+1, p in (0,1), full exposure,
    proper specification, |y1_i| <= Y_M, y0_i = 0: Var(tau-hat) <= Y_M^2 (p^-2 - 1)(3d+2)/n with d
    = 2k. Lean assumes |Y1| <= Y_M where the paper bounds Y1 only from above.
- alias: sec_4_1_cycle_power_exact
  label: "§4.1 cycle powers bound"
  grade: side result
  back_translation: |
    Same graph, blocks and design, at least three blocks, y1 = Ybar, y0 = 0: Var(tau-hat) =
    Ybar^2 [(1/p - 1)(2d+1)^2 + (1/p - 1)^2 d^2] / ((d+1) n).
- alias: prop_4_2
  label: "Proposition 4.2"
  grade: matched
  back_translation: |
    For any 3-net clustering (centers at pairwise distance at least 3, 2-balls cover, each unit
    assigned to a nearest center, any tie-break) of a d-regular graph with
    |B_{r+1}(v)| at most kappa |B_r(v)| for r = 1, 2, ...: every B1(w) meets at most kappa^3
    clusters.
- alias: prop_4_2_exists
  label: "Proposition 4.2"
  grade: side result
  back_translation: |
    Every graph on a finite vertex set has a 3-net clustering.
- alias: remark_prop_4_2_general
  label: "Remark after Proposition 4.2"
  grade: matched
  back_translation: |
    For any 3-net clustering of a restricted-growth graph, with no degree condition, every B1(w)
    meets at most kappa^6 clusters.
- alias: prop_4_3
  label: "Proposition 4.3"
  grade: matched
  back_translation: |
    Finite d-regular graph, vertex randomization, p in (0,1), full exposure, proper specification,
    y1_i, y0_i >= Ym >= 0: Var(tau-hat) >= (Ym^2/n)(p^-(d+1) + (1-p)^-(d+1)).
- alias: prop_4_3_stated
  label: "Proposition 4.3"
  grade: matched
  back_translation: |
    Same hypotheses: Var(tau-hat) >= (Ym^2/n)(p^-(d+1) + (1-p)^-(d+1) - 1).
- alias: prop_4_3_proof
  label: "Proposition 4.3"
  grade: side result
  back_translation: |
    Last display of the proof: Var(tau-hat) >= (Ym^2/n)(p^-(d+1) + (1-p)^-(d+1) - 2).
- alias: prop_4_3_any_clustering
  label: "Proposition 4.3"
  grade: matched
  back_translation: |
    Any graph and clustering: Var(tau-hat) >= (1/n^2) sum_i Ym^2 (p^-|S_i| + (1-p)^-|S_i|) under
    the same outcome hypotheses. Singleton clusters give the proposition.
- alias: remark_prop_4_3_false
  label: "Remark after Proposition 4.3"
  grade: counterexample
  back_translation: |
    For every c > 0 there is n >= 1 such that on the graph with n units and no edges, under vertex
    randomization with p = 1/2, full exposure, and all outcomes 1, Var(tau-hat) < (c/n) sum_i
    (p^-(d_i+1) + (1-p)^-(d_i+1) - 2).
- alias: remark_prop_4_3_edgeless
  label: "Remark after Proposition 4.3"
  grade: side result
  back_translation: |
    In that example Var(tau-hat) = 4/n for every n (both sides are 0 at n = 0, by the convention
    x/0 = 0).
- alias: prop_4_3_vertex
  label: "Remark after Proposition 4.3"
  grade: repair
  back_translation: |
    Any graph, vertex randomization, p in (0,1), full exposure, proper specification, y1_i, y0_i
    >= Ym >= 0: Var(tau-hat) >= (1/n^2) sum_i Ym^2 (p^-(d_i+1) + (1-p)^-(d_i+1)).
- alias: prop_4_4
  label: "Proposition 4.4"
  grade: matched
  back_translation: |
    3-net clustering of a d-regular restricted-growth graph, p in (0,1), threshold exposures with
    thresholds at most the degree, proper specification, outcomes in [0, Y_M]: Var(tau-hat) <=
    (Y_M^2/n)[(p^-k3 - 1) + kappa^5 (d+1)(p^-(2 k3 + 1) - 1)] + (the same with 1-p)
    + (2 Y_M^2/n)(kappa^5 (d+1) + 1), k3 = kappa^3. Linear in d for fixed kappa, p, Y_M.
- alias: prop_4_4_sharp
  label: "Proposition 4.4"
  grade: matched
  back_translation: |
    Same hypotheses, m = floor(kappa^3): Var(tau-hat) <= (Y_M^2/n)(kappa^5 (d+1) + 1)
    [(p^-m - 1) + ((1-p)^-m - 1) + 2].
- alias: prop_4_4_full
  label: "Proposition 4.4"
  grade: side result
  back_translation: |
    The prop_4_4 bound specialized to full exposure in both arms (one of the three exposure types
    in the claim).
- alias: prop_4_4_general
  label: "Proposition 4.4"
  grade: matched
  back_translation: |
    As prop_4_4_sharp with maximum degree Delta in place of regularity and m = floor(kappa^6):
    Var(tau-hat) <= (Y_M^2/n)(kappa^5 (Delta+1) + 1)[(p^-m - 1) + ((1-p)^-m - 1) + 2].
```

## Proof sketches

```yaml
- label: "§2 exposure conditions"
  sketch: |
    Exposure is "i receives x and at least t_i neighbors do" (`threshExp`). Full exposure is the
    case t_i = d_i (`fullExp_iff_threshExp`): one direction filters all of N(i), and the other uses
    that a subset of N(i) with d_i elements is N(i). Nesting (`threshExp_mono`) is transitivity of
    the inequality on the threshold. Absolute-k and fractional-q exposure are thresholds by
    definition, min(k, d_i) and q d_i.
- label: "Definition 2.1"
  sketch: |
    A definition, `coreExp`: unit i lies in some set W of units that all receive x and in which
    every v has at least t_v neighbors inside W. The fractional thresholds are q d_v with degrees
    in the original graph. `exists_max_core` takes the set of all core-exposed units: each member
    keeps its neighbors from its own witnessing set, which lies inside, so the set has the
    property itself, and it contains every other set that does.
- label: "§2 core exposure implies neighborhood exposure"
  sketch: |
    For core exposure (`threshExp_of_coreExp`), take the witnessing set W: unit i receives x
    because it is in W, and its neighbors inside W all receive x, so at least t_i neighbors do.
    Component exposure covers the unit and its neighbors, so it gives full neighborhood exposure
    and hence every threshold at most the degree (`threshExp_of_componentExp`, through
    `threshExp_of_fullExp`). For the failure of the converse, treat units 0 and 1 of the path 0 -
    1 - 2: unit 0 is fully exposed, but unit 2 is in its component
    (`fullExp_not_componentExp_path`).
- label: "§2 component exposure"
  sketch: |
    `componentExp` asks that every unit reachable from i receive x. If i is in a set W where every
    member keeps all its neighbors, W is closed under taking neighbors, so induction along a path
    puts every reachable unit in W. Conversely the set of reachable units is itself such a W. This
    is `coreExp_deg_iff_componentExp`, the paper's remark that q = 1 gives component exposure.
- label: "§2 core exposure strictly stronger"
  sketch: |
    Counterexample: if i receives x and has a neighbor j that does, the set {i, j} already has
    minimum degree one, so 1-neighborhood exposure implies 1-core exposure on every graph
    (`coreExp_one_iff_threshExp_one`). The paper's claim fails for this pair of conditions because
    it asserts strictness for all of them. The repair (`coreExp_contained_strict_path`) keeps the
    containment and shows strictness for q = 1 on a path.
- label: "§3.1 max-degree core exposure"
  sketch: |
    A core-exposed unit needs at least max(d_i, k) neighbors inside W but has only d_i neighbors,
    which is impossible when d_i < k (`not_coreExp_max_of_deg_lt`). With min(d_i, k) the set of
    all units works when everyone receives the condition (`coreExp_min_of_all`).
- label: "§3 Horvitz–Thompson unbiasedness"
  sketch: |
    Proper specification lets the outcome Y_i(Z) be replaced by Y_i(all treated) on the treatment
    exposure event and by Y_i(all control) on the control event (`htExp_eq_sum_htUnit`). Linearity
    of expectation then leaves, for each unit, pi/pi times the outcome in each arm, which is the
    outcome when both probabilities are nonzero (`E_htExp`).
- label: "§3.1 full-exposure probability"
  sketch: |
    Unit i is fully exposed to x exactly when every cluster in S_i, the clusters meeting its closed
    neighborhood, is assigned x (`fullExp_lift_iff`). Independence of the cluster coins gives
    p^|S_i| for treatment and (1-p)^|S_i| for control (`expProb_fullExp_true`,
    `expProb_fullExp_false`).
- label: "Proposition 3.1"
  sketch: |
    Counterexample: two adjacent units in singleton clusters with k = 1, where exposure means both
    units get the condition, so the probabilities are p^2 and (1-p)^2, while the printed base case
    gives f(1, 1) = 0 and hence 0 and 1-p. Repair: take f(0, T) = 1[T <= 0] with the paper's
    recursion (`tailProb`); induction over the list of clusters, splitting on the first coin, shows
    it is the tail probability of the weighted count (`Pr_wsum_ge`). The number of treated
    neighbors splits into the own-cluster term and the weighted count over the other clusters of
    S_i, which are independent; the control case uses that treated and control neighbors add to
    d_i and takes the complement.
- label: "Proposition 3.2"
  sketch: |
    Core exposure implies neighborhood exposure assignment by assignment (`threshExp_of_coreExp`),
    so monotonicity of probability gives the inequality under any design
    (`expProb_coreExp_le_threshExp`).
- label: "Equations (3)–(5)"
  sketch: |
    Proper specification writes the estimator as the difference of the two exposure-mean
    estimators, and the variance of a difference gives (3) (`var_htExp_decomp`). Expanding each
    variance and the covariance as double sums of indicator covariances, pi_ij - pi_i pi_j, gives
    (4) and (5) (`var_hatY`, `cov_hatY`); in (5) the diagonal is -y1_i y0_i because a unit cannot
    be in both exposure events. The all-pairs form `var_htExp` writes each covariance of unit terms
    with four ratios pi_ij/(pi_i pi_j) - 1 and needs no disjointness.
- label: "Proposition 3.3"
  sketch: |
    Units whose cluster sets are disjoint have exposures that depend on disjoint coins, so their
    HT terms are uncorrelated (`cov_htUnit_eq_zero`). With degrees at most Delta and at most c
    units per cluster, each unit shares a cluster set with at most (Delta+1)^2 c units
    (`card_depSet_le_bounded`). The variance of one unit's term is at most Y_M^2 [(p^-(Delta+1) -
    1) + ((1-p)^-(Delta+1) - 1) + 2] (`var_htUnit_threshExp_le`), and the variance of a sum is at
    most the sum over units of the number of dependent units times the variance
    (`Var_sum_le_sum_card_mul_Var`), which gives K/n for outcomes of either sign
    (`var_htExp_cluster_abs_le`). The paper instead bounds each term of the double sum and takes
    the terms to be positive, which needs nonnegative outcomes. The proof's "only if" is false: at
    absolute k = 1 a unit with a neighbor in its own cluster ignores the other cluster it touches
    (`shared_cluster_indep_counterexample`). The bound uses only the "if" direction.
- label: "§4.1 cycle variances"
  sketch: |
    With zero control outcomes the variance is the double sum of p^(-|S_i ∩ S_j|) - 1 times
    Ybar^2/n^2 (`var_htExp_fullExp_ctrl_zero`). Writing vertices as (block, offset) makes the sum
    translation invariant; each cluster set is one, two, or three consecutive blocks, and
    inclusion-exclusion evaluates the sum over shifts (`sum_cyclePow_blocks`,
    `sum_cycle_singleton`). At p = 1/2 this gives exactly 15 Ybar^2/n for singletons (n at least 5)
    and (c+4+8/c) Ybar^2/n for blocks (at least 3 blocks), twice the printed constants, so the
    printed expansions fail even up to O(1/n^2). The paper's bracketed sum is correct
    (`ugander_cycle_bracket`); the factor is lost in the line that simplifies it.
- label: "§4.1 cycle, c = 3 is optimal"
  sketch: |
    The exact variances are K(c) Ybar^2/n with K(1) = 15 and K(c) = c + 4 + 8/c
    (`ugander_cycle_singleton`, `ugander_cycle_blocks`); blocks of one vertex are the singleton
    clustering. The constants are compared case by case: 29/3 at c = 3 against 15, against 10 at c
    = 2, and, for c at least 4, after multiplying through by c (`cycleConst_three_lt`). Dividing
    by the common n gives `var_cycle_three_lt`.
- label: "§4.1 cycle powers bound"
  sketch: |
    The variance is the double sum of y_i y_j (p^(-|S_i ∩ S_j|) - 1) over n^2. The last factor is
    nonnegative and y_i y_j is at most Y_M^2, so each term is at most Y_M^2 times the factor. With
    at least three blocks the block computation evaluates the remaining sum exactly
    (`sum_cyclePow_blocks`), and a polynomial inequality in 1/p - 1 gives the printed bound; with
    one or two blocks every |S_i ∩ S_j| is at most 2 and n is at most 3d+2
    (`ugander_cycle_power_bound`). This differs from the paper, which counts 3d+1 dependent
    vertices and bounds each term. With constant outcomes the same sum is the exact variance
    (`ugander_cycle_power_exact`).
- label: "Proposition 4.2"
  sketch: |
    Each cluster lies within two hops of its center, so a cluster meeting B_1(w) has its center in
    B_3(w) (`ThreeNet.mem_ball_three`). The closed neighborhoods of distinct centers are disjoint
    and lie in B_4(w) (`ThreeNet.sum_deg_le_card_ball_four`), and restricted growth gives
    |B_4(w)| <= kappa^3 (d+1), so there are at most kappa^3 such clusters
    (`card_clusSet_le_pow_three`). Existence of a 3-net takes a largest set of centers whose
    2-balls do not contain one another (`ThreeNet.exists_`).
- label: "Remark after Proposition 4.2"
  sketch: |
    For a center c within three hops of w, B_1(w) lies in B_4(c), so d_w + 1 <= kappa^3 (d_c + 1)
    (`deg_add_one_le_of_mem_ball_three`). The centers' neighborhoods are disjoint in B_4(w), whose
    size is at most kappa^3 (d_w + 1). Combining the two gives at most kappa^6 clusters
    (`card_clusSet_le_pow_six`).
- label: "Proposition 4.3"
  sketch: |
    Full exposures in the same arm are positively associated and opposite arms negatively, from the
    closed forms of the joint probabilities (`fullExp_assoc_true`, `fullExp_assoc_cross`), so every
    off-diagonal term of the variance is nonnegative when outcomes are (`var_htExp_ge`). The
    diagonal, including the cross term between arms, is at least
    Y_m^2 (1/pi1_i + 1/pi0_i), giving (1/n^2) times a sum over units of
    Y_m^2 (p^(-|S_i|) + (1-p)^(-|S_i|)) (`var_htExp_fullExp_ge`). Vertex randomization has
    |S_i| = d_i + 1; the stated and proved constants -1 and -2 are weaker corollaries.
- label: "Remark after Proposition 4.3"
  sketch: |
    Counterexample: with no edges each unit is its own cluster set, so nothing is dependent and
    the variance is 4/n at p = 1/2 with unit outcomes; the upper half is
    `var_htExp_cluster_abs_le` with no dependent units, and the lower half is
    `le_var_htExp_fullExp` at d = 0 (`var_edgeless`). The printed right side is 2c for every n, so
    it exceeds the variance once n > 2/c (`vertexRemark_published_false`). The paper's step fails
    because the 1/n of the regular case already contains the sum over n equal terms. The repair
    keeps 1/n^2 outside the sum (`var_fullExp_vertex_ge`, from `var_htExp_fullExp_ge` with |S_i| =
    d_i + 1).
- label: "Proposition 4.4"
  sketch: |
    Proposition 4.2 bounds each cluster set by kappa^3, so exposure probabilities are at least
    p^(kappa^3) and (1-p)^(kappa^3), and dependent pairs lie within six hops, at most
    kappa^5 (d+1) per unit (`card_depSet_le`). The general bound `var_htExp_cluster_le` uses
    pi_ij <= pi_i, so the pairwise ratio is at most 1/p^m with m the floor of kappa^3
    (`var_htExp_threeNet_le_floor`). Since 1/p^m <= p^(-2 kappa^3 - 1), this implies the paper's
    constants (`var_htExp_threeNet_le`), which the paper gets from pi_ij <= p. With arbitrary
    degrees, m is the floor of kappa^6.
```
