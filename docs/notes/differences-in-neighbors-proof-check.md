# Proof check: Peng, Ye & Zheng, "Differences-in-Neighbors for Network Interference in Experiments"

**Date:** 2026-12-06
**Source:** arXiv:2503.02271. I read the LaTeX (main text and the appendix proofs of the
variance theorem and the cluster bias theorem) with the arXiv MCP tools.

Read from: LaTeX source (arXiv v1, `~/data/experiment-lib/papers/2503.02271/src`), read by the
backfill on 2026-12-24 to write the source line and outline. The original check (2026-12-06) also
read the LaTeX, with the arXiv MCP tools, as the Source line says.

**Method.**

- **Read by hand:** Sections 2 to 5 and the appendix proofs.
- **Exact enumeration:** `tests/test_exact_differences_in_neighbors.py` (25 tests,
  `fractions.Fraction`; all pass). Thirteen of them were added on 2026-12-24 for findings 3, 6, and
  9 to 12.
- **Lean**, in `ExperimentLib/Papers/DifferencesInNeighbors/`:
  - `DifferencesInNeighbors.lean`: estimators, the first-order expansion, the discrete bias
    bounds, the block lemma, the cluster estimator, Horvitz–Thompson, and the multiplicative model.
  - `Smooth.lean`: Assumption 2, the step from it to second differences, Corollary 1, Lemma 1 and
    Theorem 3 under Assumption 2, and the multiplicative model's `L`.
  - `DifferencesInNeighborsCLT.lean`: the first variance bound, the counterexample to the main-text
    sketch, and a CLT.
  - `VarianceBounds.lean`: variance bounds for DM, DN, and HT at the unit and cluster level.
  - `VarianceCounterexamples.lean`: the counterexamples to Theorem 4 and to the DM and HT variances.
  - `Witness.lean`: witnesses.
- **Reviewed 2026-12-24** (JRN-714): the results were re-derived, the statements back-translated,
  and the findings below revised. Each finding says what it rests on.

**Conventions.** Bernoulli(`p`) designs with a common `p ∈ (0, 1)`; potential outcomes
`y i z` indexed by the full assignment; the ATE is `gate y`. The paper's `f_i^b` is
`condOut y i b`, the outcome with `z_i` overwritten by `b`. Smoothness is stated per unit
(`εᵢ`) and only on distinct neighbor pairs, which is weaker than the hypothesis of Theorem 1 (all
pairs in `[N]`), so the Lean theorems are stronger. Assumption 2 is `SmoothInterference G y δ L`:
there are `gᵢᵇ` with `fᵢᵇ(z) = gᵢᵇ(δz)` whose mixed second partials in distinct neighbors exist on
`[0, δ]^N` (one-sided at the faces) and are at most `L`. Throughout, `q = 1/(p(1 − p))`.

## Summary

The bias theory is right: Theorem 1, Corollary 1, Lemma 1, and Theorem 3 hold, and are proved in Lean
from the paper's assumptions. The cluster variance bound, **Theorem 4, is false**: `d_C` limits how
many clusters a unit sees, not how many units see a cluster. It holds after replacing `1/|C|` by
`n/N`, with `n` the most units whose closed cluster neighborhood contains one cluster. The
Horvitz–Thompson estimator is misprinted and biased. Several variance entries of Tables 1 and 2 lack a
degree or cluster-size factor.

| Result | Verdict | Lean |
| --- | --- | --- |
| §2.1, directed graphs | Needs a reading: weights attach to out-neighbors, and the out-degree must be bounded (finding 10) | Not formalized |
| Eq. DN-p-probability = eq. DN-assignment-view (credit assignment) | Correct | `dn_eq_dnNbr` |
| Eq. DN-equal-probability (`p = 1/2`) | Correct | `dn_half_eq_ht_add_htAIE` |
| Eq. basic-property (moments of `η`, `ξ`) | Correct | `coin_eta`, `coin_abs_eta`, `coin_xi`, `coin_eta_sq`, `coin_xi_sq` |
| §3.3, DN is unbiased for the first-order expansion | Correct, and needs no interference assumption | `E_dn`, `E_dnWeight_mul`, `E_fd_eq_margEffect` |
| Theorem 1 (`\|ATE − E DN\| ≤ d²ε`) | Correct but loose. Sharp bound `((1−p)² + p²) C(dᵢ, 2) εᵢ`, attained on every graph | `dn_bias_le`, `dn_bias_le_d_sq`, `dn_bias_eq`, `dn_bias_tight`, `abs_taylorRem_le` |
| Corollary 1 (`d²δ²L`) | Correct | `dn_bias_le_smooth`, `SmoothInterference.sdiff_le` |
| Multiplicative model, "`L = O(δ²)`" | **False**; `L = O(1/d²)` and `ε = O(δ²/d²)` | `multG_counterexample`; repaired: `multG_mixedPartialLe`, `multModel_eps_le` |
| Low-order polynomial model, bound on `L` | Correct up to missing absolute values and a `≤`/`=` slip in `S_i^k` (by hand) | Not formalized |
| HT estimator (§3.1) | **Biased as printed**: the products run over `Nᵢ`, not `Nᵢ ∪ {i}` | `htPrinted_counterexample`; repaired: `htClosed_unbiased`, `E_htEstS` |
| Theorem 2 (`dn-variance`) | True for `d ≥ 1`. Lean has `(d + 1)⁴ q² Y²/N`, cruder than the printed `d⁴ + d³q + dq²`. The main-text sketch's zero-covariance claim is false; the appendix's case split is right | `var_dn_le_sq`, `var_dn_le`, `cov_adjacent_counterexample`, `card_depSet_le` |
| Lemma 1 (cluster block lemma) | Correct, also in absolute value | `abs_blockDiff_condOut_le`, `abs_blockDiff_le`, `abs_blockDiff_le_const` |
| §4, definition of `N_i^C` | **Main text and appendix disagree**; the main-text version is biased | `dnCluster_mainText_bias`; repaired: `dnCluster_unbiased_of_sdiff_eq_zero` |
| Theorem 3 (`thm:dn-cluster-bias`) | Correct with the appendix's `N_i^C`; sharper constant | `dnCluster_bias_le_smooth`, `dnCluster_bias_le`, `dnCluster_bias_le_cut_sq`, `dnCluster_bias_eq`, `abs_sdiff_clusOut_le` |
| Theorem 4 (`thm:dn-cluster-variance`) | **False**: variance `4 + 4/m` against a bound of order `1/m` | `dnCluster_variance_counterexample`, `var_dnCluster_hub`; repaired: `var_dnCluster_le`, `var_dnCluster_le_card` |
| Tables 1 and 2 | **Five variance entries are false**, and the cluster DN bias entry fails as a lower bound. The unit DN bias entry is right for `d ≥ 2` | `var_dm_complete`, `var_htClosed_complete`, `dnCluster_unbiased_of_card_le_one`, `dn_bias_tight_smooth`; repaired: `var_dm_le`, `var_htClosed_le`, `var_dmCluster_le`, `var_htCluster_le` |
| §5, `Var(DM) ≤ Y²/(Np(1 − p))` | **False**: a factor of the degree is missing | `dm_variance_counterexample`; repaired: `var_dm_le` |
| §5 small-world rates and optimal cluster sizes | Optimal sizes correct (`m* ∝ (δ²N)^{1/3}` for DM, `(δ⁴N)^{1/3}` for DN; by hand) | Not formalized |
| §6, second difference of the outcome model | Wrong: `c₁c₂²∏(1 + c₂zₗ)`, not `c₂²` (finding 12) | Not formalized |
| Asymptotic normality | Not in the paper | `dn_clt` (added) |

## Paper outline

Written by the backfill of 2026-12-24, after the Lean, from the v1 LaTeX. Statements are copied
from the source by line range, with TeX comments removed. Labels are those of `Paper.lean`.

```yaml
estimand: "ATE = (1/N) sum_i (f_i(1) - f_i(0)), the difference between global treatment and global control"
settings:
  unit_bernoulli:
    random: "the treatment vector z only"
    fixed: "the graph and the potential outcome functions f_i"
    law: "z_i iid Bernoulli(p)"
    results: ["Eq. DN-assignment-view", "Eq. DN-equal-probability", "Eq. basic-property", "§3.3 first-order expansion", "HT estimator", "Theorem 1", "Corollary 1", "Theorem 2", "Tables 1 and 2"]
  cluster_bernoulli:
    random: "the cluster treatments only"
    fixed: "the graph, the partition into clusters, and the potential outcome functions"
    law: "each cluster treated with probability p, independently; every unit takes its cluster treatment"
    results: ["Lemma 1", "Theorem 3", "Theorem 4", "Tables 1 and 2"]
  small_world:
    random: "the treatments; the graph is a random small-world draw and the rates are stated up to log factors"
    fixed: "d, q, and the outcome functions; the paper does not say whether rates hold in expectation or with high probability over graphs"
    law: "G(N, d, q) with d = O(log^c N) and p = 1/2"
    results: ["§5 DM variance bound", "§5 small-world rates and optimal cluster sizes"]
  experiments:
    random: "treatments, random graphs, and in one study added noise"
    fixed: "outcome models or a ridesharing simulator"
    law: "Monte Carlo under unit-level and cluster-level Bernoulli designs"
    results: ["§6 experiments"]
results:
  - label: "§2.1 interference graph"
    kind: "definition"
    source: "own"
    statement: |2-
      We consider the problem of experimenting on a population of $N$ units under potential network interference. We model the interference between units in this population as a undirected graph $G = ([N], E)$, where we have that an edge $(i, j)$ exists in $E$ if a treatment applied to unit $i$ can impact outcomes for unit $j$. As such, we will be interested in the neighbors of any given node, where neighbors of $i$ are denoted as $\mathcal{N}_{i}  =\{ j \in [N]: (j, i) \in E \}.$
      We will find it useful to treat direct treatment effects separately from interference effects, and as such we will assume no self loops: i.e., $i \notin \mathcal{N}_{i}$. Note also that all the estimators and results in this paper generalize immediately to directed interference graphs; however, for simplicity of exposition, we will restrict our attention here to undirected graphs. Several bounds we discuss will depend on the maximum degree of the graph, which we denote as $d = \max_{i} |\mathcal{N}_i|.$
    inherits: []
    depends_on: []
    readings:
      - choice: "what the directed-graph sentence claims"
        reading: "for a directed graph, eq. DN-p-probability sums over the out-neighbors of i, eq. DN-assignment-view over the in-neighbors N_i, and d bounds both degrees"
        evidence: "with N_i the in-neighbors in both forms, eq. DN-p-probability is biased on one edge and Theorem 2 fails on a star (finding 10); the results are stated and proved for undirected graphs only"
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |2-
      \begin{assumption}[Neighborhood Interference]
      \label{ass:neighborhood}
      For all $i \in [N]$, and treatment vectors $z, z'$, if $z_{j} = z'_{j}$ for all $j \in \{i\} \cup \mathcal{N}_{i}$, then $f_{i}(z) = f_{i}(z')$.
      \end{assumption}
    inherits: []
    depends_on: ["§2.1 interference graph"]
    readings: []
  - label: "§2.1 ATE"
    kind: "definition"
    source: "own"
    statement: |2-
       We can now state our problem. An experimenter designs a treatment assignment policy $\pi$, which defines a distribution over treatment vectors. The experimenter draws a random treatment vector $z \sim \pi$, and subsequently observes the outcomes $Y_1 \ldots Y_{N}$ where $Y_i = f_{i}(z)$. Based on these observations, the experimenter's goal is to estimate the {\it average treatment effect} (ATE), i.e., the difference in outcomes between global treatment and global control, averaged over all units. This is defined as:

        \begin{equation*}
          {\rm ATE} = \frac{1}{N} \sum_{i=1}^{N} (f_{i}({\vec 1}) - f_{i}({\vec 0}))
        \end{equation*}
        where {$\vec 1$}, {$\vec 0$} respectively denote the vectors of all ones and all zeros.
    inherits: []
    depends_on: []
    readings: []
  - label: "§2.2 outcome parameterization"
    kind: "definition"
    source: "own"
    statement: |2-
      First, in many real-world experiments, the outcome $Y_i$ at node $i$ can be expected to depend most heavily on the direct treatment $z_i$, which can both induce a direct treatment effect as well as mediate the effect of interference. To make this dependence clear, without loss of generality, we define the conditional outcome functions $f^0(z_{\mathcal{N}_i})$ and $f^1(z_{\mathcal{N}_i})$ such that

      \begin{equation}
      \label{eqn:outcome}
        f_{i}(z) = \begin{cases}
        f_{i}^{0}( z_{\mathcal{N}_{i}}) &\text{~if~}  z_{i} = 0 \\
        f_{i}^{1}( z_{\mathcal{N}_{i}})&\text{~if~} z_{i} =1 \end{cases}
      \end{equation}

      Second, we will assume that each conditional outcome function $f_i^{z_i}$ can be re-parameterized as $f_i^{z_i}(z_{\mathcal{N}_i}) = g^{z_i}_{i}(\delta z_{\mathcal{N}_i})$, for some function $g^{z_i}_i : [0, 1]^n\mapsto \mathbb{R}$, and $\delta > 0$. Here $\delta$ is a parameter that scales the magnitude of the interference that any individual neighbor has on the outcome $Y_{i}$. Again, this suffers no loss of generality. However, in our subsequent analysis, we will be interested in how the bias of various estimators scales in terms of the interference strength $\delta$. As such, we will be most interested in outcome functions for which scaling $\delta$ has a natural interpretation; we provide several examples at the end of this section.
    inherits: ["Assumption 1"]
    depends_on: ["§2.1 interference graph"]
    readings:
      - choice: "the domain and dimension of g_i^z"
        reading: "g_i^z takes the neighbors of i, scaled by delta, so x lies in [0, delta]^{|N_i|}"
        evidence: "line 39 writes [0,1]^n and Assumption 2 writes [0, delta]^N, but g_i^z is only ever applied to delta z_{N_i}"
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |2-
      \begin{assumption}[Smooth interference]
        \label{ass:smooth}
        For any node $i$, and neighbors $j, k \in \mathcal{N}_{i}$ where $j\neq k$, and for any treatment $z_{i} \in \{0, 1\}$, the second-order derivatives of $g_{i}^{z_{i}}(x)$ at any $x \in [0, \delta]^{N}$ are bounded as
        \begin{equation*}
          \left\vert \frac{\partial g_{i}^{z_{i}}}{\partial x_{j} \partial x_{k}} \right\vert \leq L.
        \end{equation*}
        \end{assumption}
    inherits: ["Assumption 1"]
    depends_on: ["§2.2 outcome parameterization"]
    readings:
      - choice: "the display writes a first-derivative symbol over two variables"
        reading: "the mixed second partial of g_i^{z_i} in x_j and x_k is at most L in absolute value"
        evidence: "the sentence says second-order derivatives, and the proof of Corollary 1 integrates it over x_j and x_k"
  - label: "§3 Bernoulli design"
    kind: "definition"
    source: "own"
    statement: |2-
      We begin by introducing our proposed estimators for the ATE, and their analysis, under a simple Bernoulli randomization design where $z_{i} \overset{\rm iid}{\sim} {\rm Bernoulli}(p)$.
    inherits: []
    depends_on: []
    readings: []
  - label: "§3 DM estimator"
    kind: "definition"
    source: "own"
    statement: |2-
        \begin{equation}
          \label{eq:naive}
          {\rm ATE}_{\rm DM}
          = \frac{1}{N}\sum_{i=1}^{N} \left(\frac{z_i}{p} -  \frac{1-z_i}{1-p}\right) Y_i
        \end{equation}
    inherits: ["§3 Bernoulli design"]
    depends_on: []
    readings: []
  - label: "§3 DN estimator"
    kind: "definition"
    source: "own"
    statement: |2-
      \begin{align}\label{eq:DN-p-probability}
          {\rm ATE}_{\rm DN} = \frac{1}{N}\sum_{i=1}^{N} \left(\frac{z_i}{p} -  \frac{1-z_i}{1-p}\right) \left(\sum_{j \in \mN_i}  Y_{j} \cdot \xi_{j} + Y_i\right)
      \end{align}
      where $\xi_{j} = \frac{z_j(1-p)}{p} + \frac{(1-z_j)p}{1-p}$ is a propensity score correction. When $p=1/2$ for all nodes, we have $\xi_{j}=1$ and this simplifies to an intuitive form:
    inherits: ["Assumption 1", "§3 Bernoulli design"]
    depends_on: ["§2.1 interference graph"]
    readings: []
  - label: "Eq. DN-assignment-view"
    kind: "result"
    source: "own"
    statement: |2-
      \paragraph{Credit Assignment.} Whereas equation \cref{eq:DN-p-probability} takes the perspective of the treatment $z_{i}$, and measures its impact on $i$'s neighbors, we can equivalently write the DN estimator as ``assigning credit'' for the outcome $Y_{i}$ to each of the treatments $\{ z_{j}: j \in \mathcal{N}_{i}\}$ that contributed to that outcome. This alternative view will be useful in the subsequent analysis:

      \begin{align}\label{eq:DN-assignment-view}
          {\rm ATE}_{\rm DN} = \frac{1}{N} \sum_{i=1}^{N}  \left(\left(\frac{z_i}{p} - \frac{1-z_i}{1-p}\right) +\xi_{i}\sum_{j \in \mN_{i}}\left(\frac{z_j}{p} - \frac{1-z_j}{1-p}\right)\right)Y_{i}
      \end{align}
    inherits: ["Assumption 1", "§3 Bernoulli design"]
    depends_on: ["§3 DN estimator"]
    readings: []
  - label: "Eq. DN-equal-probability"
    kind: "result"
    source: "own"
    statement: |2-
      where $\xi_{j} = \frac{z_j(1-p)}{p} + \frac{(1-z_j)p}{1-p}$ is a propensity score correction. When $p=1/2$ for all nodes, we have $\xi_{j}=1$ and this simplifies to an intuitive form:
      \begin{align}\label{eq:DN-equal-probability}
          {\rm ATE}_{\rm DN} = \frac{1  }{N}\sum_{i=1}^{N} \left(\frac{z_i}{p} -  \frac{1-z_i}{1-p}\right) \left(\sum_{j \in \mN_i \cup \{i\}} Y_{j}\right)
      \end{align}

      That is, we use the difference between the aggregated outcomes of node $i$ and its neighbors; hence the name \textit{Differences-in-Neighbors}.
    inherits: ["Assumption 1", "§3 Bernoulli design"]
    depends_on: ["§3 DN estimator"]
    readings:
      - choice: "whether this asserts more than the algebraic simplification"
        reading: "only that at p = 1/2 every xi_j is 1 and DN takes the displayed form"
        evidence: "the text states no unbiasedness claim here and never mentions the average overall effect"
  - label: "Eq. basic-property"
    kind: "result"
    source: "own"
    statement: |2-
      \[\eta_{i} = \frac{z_i}{p} - \frac{1 - z_i}{1-p}\qquad \xi_{i} = \frac{z_i(1-p)}{p} + \frac{(1-z_i)p}{1-p}\]
      Simple calculation gives us:
      \begin{equation}
      \label{basic-property}
          \mathbb{E}[\eta] = 0
          \quad \mathbb{E}[|\eta|] = 2 \quad \mathbb{E}[\xi] = 1\quad \mathbb{E}(\eta^2) = \frac{1}{p(1-p)}\quad \mathbb{E}(\xi^2) = \frac{3p^2-3p+1}{p(1-p)}
      \end{equation}
    inherits: ["§3 Bernoulli design"]
    depends_on: []
    readings:
      - choice: "which unit eta and xi belong to"
        reading: "the moments hold for eta_i and xi_i of every unit i, over the Bernoulli(p) coin z_i"
        evidence: "the display drops the subscript of the definitions just above it, and the appendix repeats the same moments"
  - label: "§3.2 epsilon-smooth"
    kind: "definition"
    source: "own"
    statement: |2-
      We will state this bound in terms of a {\it discrete} notion of the ``smoothness'' of the outcome function, defined as follows. First, for any $z \in \{0,1\}^{n}$, for any $j, k \in[n]$, let $z^{(z_j=a,z_k=b)}$ denote $z$ with its $j^{\rm th}$ and $k^{\rm th}$ elements replaced by $a, b$ respectively. Then, for a function $h : \{0, 1\}^{n} \mapsto \mathbb{R}$, we define the second-order finite differences as

      \begin{equation*}
      \Delta_{jk}h(z) = h(z^{(z_{j}=1, z_{k}=1)})
      - h(z^{(z_{j}=0, z_{k}=1)})
      - h(z^{(z_{j}=1, z_{k}=0)})
      + h(z^{(z_{j}=0, z_{k}=0)})
      \end{equation*}

      \textit{Finally, we say that $h$ is $\epsilon$-smooth if for any $z\in\{0,1\}^{N}$ and $j, k \in [N]$},
      \begin{align*}
          |\Delta_{jk} h(z) | \leq \epsilon.
      \end{align*}
    inherits: []
    depends_on: []
    readings:
      - choice: "whether j = k is included"
        reading: "only j different from k is used; distinct neighbors of i suffice"
        evidence: "the proof of Theorem 1 sums over j, k in N_i with j different from k and says the diagonal second derivatives vanish"
  - label: "§3.3 first-order expansion"
    kind: "result"
    source: "own"
    statement: |2-
        Here, we analyze a single node $i$, and denote by $f(z)$ the outcomes for node $i$, omitting the subscript $i$ for simplicity. Let $Z \in \{0, 1\}^{|\mathcal{N}_{i}|}$ be a random vector of treatment assignments where $Z_{j} \overset{\rm iid}{\sim}. {\rm Bernoulli}(p)$. Let $p = \{ p : j \in \mathcal{N}_{i}\}$ denote the vector of treatment probabilities, and define the expected outcomes $F^{1}(w) = {\sf E}[f^{1}(Z) ]$ and $F^{0}(w) = {\sf E}[f^{0}(Z) ]$ where expectations are taken over the treatment assignments.

      Now, we construct a first-order Taylor approximation for $F^1(1)$ around $F^1({p})$. This gives:
      \begin{align*}
          F^1({p}) + (1-{p})^\top \nabla F^1(p)
          &= F^1({p}) + \sum_{j\in \mN_i} (1-p)\frac{\partial F^{1}}{\partial w_{j}} \Big\vert_{w=p}\\
          &= F^1({p}) + \sum_{j\in \mN_i} (1-p)\left({\sf E}[f^{1}(Z) |  Z_j = 1] - {\sf E}[f^{1}(Z) | Z_j = 0]\right)
      \end{align*}

      Similarly, we can approximate $F^{0}(0)$ as:
      \begin{align*}
          F^0({p}) + (1-{p})^{\top} \nabla F^0(p) &= F^0({p}) + \sum_{j\in \mN_i} (0-p)\left({\sf E}[f^{0}(Z) | Z_j = 1] - \E[f^{0}(Z) | Z_j = 0]\right)
      \end{align*}

      Taken together, we have a first-order approximation of node $i$'s contribution to the ATE:

      \begin{align*}
        F^{1}(1) - F^{0}(0)
        &\approx
        F^1({p}) + \sum_{j\in \mN_i} (1-p)\left({\sf E}[f^{1}(Z) |  Z_j = 1] - {\sf E}[f^{1}(Z) | Z_j = 0]\right) \\
      &\quad  - F^0({p}) - \sum_{j\in \mN_i} (0-p)\left({\sf E}[f^{0}(Z) | Z_j = 1] - {\sf E}[f^{0}(Z) | Z_j = 0]\right)
      \end{align*}


      Taking single-sample estimates of each expectation in the first-order approximation to the ATE, and rearranging these terms, then immediately yields the DN estimator. In summary: {\it the DN estimator is a unbiased estimate of a first order approximation to the ATE}.
    inherits: ["Assumption 1", "§3 Bernoulli design"]
    depends_on: ["§3 DN estimator", "§2.1 ATE"]
    readings:
      - choice: "the gradient term in the approximation of F^0(0)"
        reading: "it is F^0(p) + (0-p)^T grad F^0(p)"
        evidence: "the left side of that line prints (1-p), but its right side and the combined display use (0-p)"
      - choice: "what DN is unbiased for"
        reading: "E[DN] equals the average over i of the displayed first-order expression, under Bernoulli(p)"
        evidence: "line 254 calls DN an unbiased estimate of a first order approximation to the ATE"
  - label: "HT estimator"
    kind: "result"
    source: "own"
    statement: |2-
      To begin, we need to introduce one more common estimator: the Horvitz-Thompson (HT) estimator, which eliminates interference bias via importance sampling:

      \[
      {\rm ATE_{\rm HT}} = \frac{1}{N}\sum_{i=1}^{N} \left(\prod_{j \in \mathcal{N}_i}\frac{z_{j}}{p} -  \prod_{j \in \mathcal{N}_i} \frac{1 - z_{j}}{1 - p} \right) Y_i.
      \]
    inherits: ["Assumption 1", "§3 Bernoulli design"]
    depends_on: ["§2.1 ATE"]
    readings:
      - choice: "whether the products include unit i"
        reading: "as printed, over N_i only, with N_i excluding i"
        evidence: "line 5 assumes no self loops, so i is not in N_i; the claim of no interference bias then fails (finding 1)"
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{theorem}
          \label{th:general-bias}
          Suppose that $f^{1}_{i}$ and $f^{0}_{i}$ are $\epsilon$-smooth for all nodes $i \in [N]$. Then,
          \begin{align*}
              | {\rm ATE} - {\sf{E}}[ {\rm ATE}_{\rm DN}]| \leq d^{2} \epsilon
          \end{align*}
      \end{theorem}
    inherits: ["Assumption 1", "§3 Bernoulli design"]
    depends_on: ["§3 DN estimator", "§2.1 ATE", "§3.2 epsilon-smooth", "§2.1 interference graph"]
    readings:
      - choice: "which d"
        reading: "d is the maximum degree"
        evidence: "line 5 defines d = max_i |N_i|"
  - label: "Multiplicative outcome model"
    kind: "result"
    source: "own"
    statement: |2-
      \paragraph{Multiplicative outcome models} Consider the multiplicative effects model
      $$f^{z_{i}}(z_{\mathcal{N}_i}) = c_{0} \prod_{j \in \mathcal{N}_{i}} \left(1 + \frac{\delta}{|\mathcal{N}_i|} c_{ij} z_{j}\right).$$
      Here, we have $L$ bounded as $O(\delta^2)$.
    inherits: ["Assumption 1"]
    depends_on: ["§2.2 outcome parameterization", "Assumption 2"]
    readings:
      - choice: "what L = O(delta^2) bounds"
        reading: "L of Assumption 2, the second derivatives of g in the x = delta z parameterization"
        evidence: "the text says L is bounded, and L is defined only in Assumption 2; the other reading (epsilon = delta^2 L) makes it true (finding 3)"
  - label: "Low-order polynomial model"
    kind: "result"
    source: "own"
    statement: |2-
      \paragraph{Low-order outcome models} \cite{Cortez_Rodriguez_2023} proposes a general class of outcome functions, where interference effects depend on interactions between up to $\beta$ of a node's neighbors. Such models can be expressed as degree-$\beta$ polynomial models of the form $f^{z_{i}}( z_{\mathcal{N}_{i}}) = c_{0} + \sum_{k=1}^{\beta} \sum_{S \in \mathcal{S}_{i}^{k}} c_{k, \mathcal{S}} \prod_{j \in S} \delta z_{j}$,
      where $\mathcal{S}_{i}^{k} = \{ S \subseteq \mathcal{N}_{i} : |S| \leq k \}$ is the set of size $k$ subsets of neighbors of $i$. Under this general model, we have that $L$ is bounded by the coefficients corresponding to higher-order interactions between treatments; i.e., $L \leq \sum_{k = 2}^{\beta} \delta^{k - 2} \sum_{S \in \mathcal{S}^{k}_{i}} c_{k, S}$.
    inherits: ["Assumption 1"]
    depends_on: ["§2.2 outcome parameterization", "Assumption 2"]
    readings:
      - choice: "which subsets S_i^k holds"
        reading: "subsets of size exactly k"
        evidence: "the words say size k subsets; the set-builder says |S| <= k, which counts lower-order subsets again"
  - label: "Corollary 1"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{corollary}
          \label{dn-bias}
          For an outcome model satisfying \cref{ass:smooth}, ${\rm ATE}_{\rm DN}$ has bias bounded as
          \begin{align*}
              | {\rm ATE} - {\sf{E}}[ {\rm ATE}_{\rm DN}]| \leq d^2\delta^2 L.
          \end{align*}
      \end{corollary}
    inherits: ["Assumption 1", "§3 Bernoulli design"]
    depends_on: ["Assumption 2", "§2.2 outcome parameterization", "Theorem 1"]
    readings: []
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{theorem}
          \label{dn-variance}
          \begin{align*}
              {\rm Var}({\rm ATE}_{\rm DN})\leq O\left(\frac{Y_{\max}^2}{N}\cdot \left(d^4+\frac{d^3}{p(1-p)}+ \frac{d}{p^2(1-p)^2}\right)\right)
          \end{align*}
      \end{theorem}
    inherits: ["Assumption 1", "§3 Bernoulli design"]
    depends_on: ["§3 DN estimator"]
    readings:
      - choice: "what Y_max bounds"
        reading: "the absolute value of every potential outcome"
        evidence: "the text calls it the maximum potential outcome (Theorem 4), and a variance bound needs a two-sided bound"
      - choice: "the d in the bound"
        reading: "the maximum degree"
        evidence: "line 5 defines it"
      - choice: "d = 0"
        reading: "d is at least 1"
        evidence: "at d = 0 the printed bound is 0, and with no edges and y_i = z_i the variance is (1-p)/(pN); the appendix's final polynomial has the missing term q"
  - label: "§4 cluster randomization"
    kind: "definition"
    source: "own"
    statement: |2-
      In this section, we extend the DN (Difference-in-Neighbors) estimator from unit-level randomization to cluster-level randomization designs, enabling a bias-variance tradeoff curve across varying cluster granularity. This allow us to surpass the limitations of traditional clustering approaches. To formalize this, let \(\mathcal{C} = \{C_{1}, C_{2}, \dotsc, C_{|\mathcal{C}|}\}\) denote a partition of the node set $[N]$. Under cluster-level randomization, each cluster \(C_{i}\) is assigned treatment with probability \(p\), independent of other clusters. Let \(z_{C_i}\) represent the treatment assignment indicator for cluster \(C_i\).
    inherits: ["Assumption 1"]
    depends_on: []
    readings: []
  - label: "§4 definition of N_i^C"
    kind: "definition"
    source: "own"
    statement: |2-
      To address this limitation, we propose a novel estimator that computes DN at the individual level while aggregating neighbor information at the cluster level. Specifically, for each node \(i\), let \(\mN_i^C\) denote the set of clusters containing at least one neighbor of node \(i\). The proposed estimator is defined as:

      \begin{align}\label{eq:DN-clustering}
      {\rm ATE}_{\rm DN-Cluster} = \frac{1}{N} \sum_{i=1}^{N}  \left(\left(\frac{z_i}{p} - \frac{1-z_i}{1-p}\right) +\xi_{i}\sum_{C_j \in \mN_i^C}\left(\frac{z_{C_j}}{p} - \frac{1-z_{C_j}}{1-p}\right)\right)Y_{i},
      \end{align}

      Define $\mN_i^C$ as the cluster neighbors of node $i$, and let $C_i$ denote the cluster that contains $i$ itself. Note that here we adopt the definition of $\mN_i^C$ such that $C_i\notin \mN_i^C$. We first prove the following lemma that relates cluster level second order finite difference to unit level second order finite difference.
    inherits: ["Assumption 1"]
    depends_on: ["§4 cluster randomization", "§2.1 interference graph"]
    readings:
      - choice: "whether the own cluster C_i belongs to N_i^C (the main text and the appendix differ)"
        reading: "C_i is excluded, as the appendix says"
        evidence: "the appendix proof of Theorem 3 adopts it, and with C_i included the estimator is biased without interference (finding 2)"
  - label: "Lemma 1"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{lemma}
          Let $C_j,C_k$ denote two neighbor clusters of $i$, and $C_j,C_k \neq C_i$. Suppose that the two clusters  contain $m,n$ number of neighbors of $i$ respectively, i.e. $|C_j\cap \mN_i| = m, |C_k \cap \mN_i| = n$, then
          \[f^a_i(z^{1_m, 1_n}) - f_i^a(z^{1_m,0_n}) - f_i^a(z^{0_m,1_n}) + f_i^a(z^{0_m,0_n}) \leq mn\cdot L \delta^2\]
          for $a\in\{0,1\}$ and any $z\in \{0,1\}^{\mN_i}$, where $1_m, 0 _m$ and $1_n,0_n$ denote the $1$ and $0$ vectors of dimensions $m$ and $n$.
      \end{lemma}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["§2.2 outcome parameterization", "§4 cluster randomization"]
    readings:
      - choice: "one-sided or absolute value"
        reading: "one-sided, as printed; the absolute-value version is what the Theorem 3 bound on |bias| uses"
        evidence: "the statement has no bars, the appendix proof of Theorem 3 bounds an absolute value, and the induction holds in absolute value"
      - choice: "the meaning of N here and in its proof"
        reading: "m and n count neighbors of i in the two clusters; the M and N of the induction are not the population size"
        evidence: "the statement introduces m and n for those counts"
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |2-
      We can show that the estimator \({\rm ATE}_{\rm DN-Cluster}\) exhibits second-order bias with a reduced dependence on degree compared to the unit-level design due to the clustering structure. Formally, let $d_i$ be the degree of node $i$ and \(d_{i}^{C}\) denote the number of neighbors of node \(i\) that belong to the same cluster. We establish the following theorem:

      \begin{theorem}
          \label{thm:dn-cluster-bias}
          The bias of the cluster-level DN estimator satisfies:
          \[
          | {\rm ATE} - \mathbb{E}[ {\rm ATE}_{\rm DN-Cluster}]| = O\left(\frac{\sum_{i=1}^{N}(d_i-d^{C}_i)^2}{N}\delta^2\right),
          \]
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2", "§4 cluster randomization"]
    depends_on: ["§4 definition of N_i^C", "§3 DN estimator", "§2.1 ATE", "§2.2 outcome parameterization", "Lemma 1"]
    readings:
      - choice: "the constant in O()"
        reading: "a universal constant, not depending on the graph, clustering, or N; the appendix gives constant L"
        evidence: "the appendix proof ends with (d_i - d_i^C)^2 L delta^2"
  - label: "Tables 1 and 2"
    kind: "result"
    source: "own"
    statement: |2-
          \begin{table}[htbp]
            \centering
            \begin{tabular}{c|cc}
              Estimator & Bias & Variance \\
              \hline
              DM & $\Theta(d \delta)$ & $\Theta(\frac{1}{N})$\\
              DN & $\Theta(d^2\delta^{2})$ & $O(\frac{d^{4}}{N})$ \\
              HT & 0 & $\Theta(\frac{2^{d}}{N})$
            \end{tabular}
            \caption{Summary of bias and variance results for DM, DN, and HT estimators. DN simultaneously achieves bias second order in the strength of interference, while paying a variance cost polynomial in the degree $d$.}
            \label{tab:results-summary}
          \end{table}

      \begin{table}[htbp]
            \centering
            \begin{tabular}{c|cc}
              Cluster-Level Estimator & Bias & Variance \\
              \hline
              DM & $\Theta\left(\frac{\sum_{i}\left(d_i - d^{C}_i\right)}{N} \delta\right)$ & $\Theta\left(\frac{1}{|\mathcal{C}|}\right)$\\
              DN & $\Theta\left(\frac{\sum_{i}\left(d_i - d^{C}_i\right)^2}{N}\delta^{2}\right)$ & $O\left(\frac{d_{C}^{4}}{|\mathcal{C}|}\right)$ \\
              HT & 0 & $\Theta\left(\frac{2^{d_C}}{|\mathcal{C}|}\right)$
            \end{tabular}
            \caption{Summary of bias and variance results for the DM, DN, and HT estimators in the cluster setting. Here, \(d_{i}\) denotes the degree of node \(i\) in the original graph \(G\), and \(d_{i}^{C}\) represents the number of neighbors of \(i\) that belong to the same cluster as \(i\). \(|\mathcal{C}|\) is the total number of clusters, and \(d_{C} = \max_{i} |\mathcal{N}^{C}_i|\), where \(\mathcal{N}^{C}_i\) is the set of clusters connected to node \(i\). The results illustrate how clustering reduces the bias of the DM estimator by increasing \(d_{i}^{C}\), while simultaneously increasing the variance from \(1/N\) to \(1/|\mathcal{C}|\). Additionally, the DN estimator exhibits similar behavior but with a bias of \(O(\delta^2)\) instead of $O(\delta)$. This highlights how DN introduces a distinct bias-variance tradeoff that can be combined with clustering design.}
            \label{tab:results-summary-cluster}
          \end{table}
    inherits: ["Assumption 1", "§3 Bernoulli design", "§4 cluster randomization"]
    depends_on: ["§3 DM estimator", "§3 DN estimator", "HT estimator", "§4 definition of N_i^C"]
    readings:
      - choice: "whether Theta asserts a matching lower bound"
        reading: "Theta is read as printed, an upper and a lower bound of that order"
        evidence: "it is the standard meaning and the tables use O for the DN variance, so the two are distinguished (finding 4)"
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{theorem}
          \label{thm:dn-cluster-variance}
          The variance of the cluster-level DN estimator satisfies:
          \[
          {\rm Var}({\rm DN-Cluster})\leq O\left(\frac{Y_{\max}^2}{|\mathcal{C}|}\cdot\left(d_{C}^4 +\frac{d_{C}^3}{p(1-p)}\right)\right),
          \]
          where \(d_C\) denotes the cluster-level degree of the nodes and \(Y_{\max}\) is the maximum potential outcome.
      \end{theorem}
    inherits: ["Assumption 1", "§4 cluster randomization"]
    depends_on: ["§4 definition of N_i^C", "Theorem 2"]
    readings:
      - choice: "d_C and the clusters"
        reading: "d_C = max_i |N_i^C|; the clusters are any partition of the units, with no restriction on their sizes or on how many units neighbor a cluster"
        evidence: "the caption of the cluster table defines d_C, section 4 says only that C is a partition of [N], and the theorem states no further condition"
  - label: "§5.1 small-world model"
    kind: "definition"
    source: "own"
    statement: |2-
      A small-world network $G(N, d, q)$ is generated through the following steps:
      \begin{enumerate}
          \item \textbf{Initialization}: Start with a $d$-regular ring graph, where each node is connected to its $d/2$ nearest neighbors on both the left and right.
          \item \textbf{Rewiring}: For each node and each of its rightward $d/2$ edges, with probability $q$, replace the edge with a random connection to another node chosen uniformly at random.
      \end{enumerate}

      An example of such a network is shown in Fig.~\ref{fig:sw-curve}. When $q=0$, the graph remains a ring with a diameter of $L=O(N)$. When $q=1$, the graph becomes an Erdős–Rényi random graph with a diameter of $L=O(\log(N))$. For small values of $q$, the diameter decreases sharply while the clustering properties remain similar to those of a ring graph, capturing the "small-world" effect observed in real-world networks \cite{watts1998collective}. In our experiments, we consider the canonical scenario where $d=O(\log^{c}(N))$ for $c \geq 1$ and set $p=1/2$ to simplify the analysis.
    inherits: []
    depends_on: []
    readings: []
  - label: "§5 DM variance bound"
    kind: "result"
    source: "own"
    statement: |2-
              \item \textbf{Variance}: The variance is bounded by $\frac{Y_{\max}^2}{Np(1-p)}$, which is on the order of $O\left(\frac{Y_{\max}^2}{N}\right)$.
    inherits: ["Assumption 1", "§3 Bernoulli design"]
    depends_on: ["§5.1 small-world model", "§3 DM estimator"]
    readings:
      - choice: "which graphs and outcomes the bound covers"
        reading: "every outcome with neighborhood interference bounded by Y_max, on a small-world graph; the ring with d = 2 and q = 0 is one"
        evidence: "section 5 says that the results hold for any graph with degree d scaling logarithmically in N"
  - label: "§5 small-world rates and optimal cluster sizes"
    kind: "result"
    source: "own"
    statement: |2-
          \item \textbf{DM Estimator}:
          \begin{itemize}
              \item \textbf{Bias}: The bias of the DM method is $\tilde{O}(\delta)$, as derived in \cref{sec:DN-unit}.
              \item \textbf{Variance}: The variance is bounded by $\frac{Y_{\max}^2}{Np(1-p)}$, which is on the order of $O\left(\frac{Y_{\max}^2}{N}\right)$.
          \end{itemize}

          \item \textbf{DN Estimator}:
          \begin{itemize}
              \item \textbf{Bias}: By Theorem~\ref{dn-bias}, the bias is $\tilde{O}(\delta^2)$.
              \item \textbf{Variance}: By Theorem~\ref{dn-variance}, the variance is bounded by $O\left(\frac{Y_{\max}^2}{N}\cdot \left(\frac{d^3}{p(1-p)}+ d^4\right)\right) = \tilde{O}\left(\frac{Y_{\max}^2}{N}\right)$.
          \end{itemize}

          \item \textbf{HT Estimator}:
          \begin{itemize}
              \item \textbf{Bias}: The bias is $0$ due to propensity score adjustment.
              \item \textbf{Variance}: The variance is $O\left(Y_{\max}^2 N^{\log^{c-1}(N)}\right)$.
          \end{itemize}
      \end{enumerate}

      \begin{table}[h!]
      \centering
      \caption{Small-World Network: Comparison of Bias and Variance for Unit-Level Randomization. The DN estimator achieves a second-order bias reduction compared to DM. Its variance is exponentially smaller than that of unbiased estimators and only logarithmically larger than that of the DM estimator.}
      \label{tab:unit_level_comparison}
      \begin{tabular}{|l|c|c|}
      \hline
      \textbf{Estimator} & \textbf{Bias} & \textbf{Variance} \\
      \hline
      DM & $\tilde{O}(\delta)$ & $O\left(\frac{Y_{\max}^2}{N}\right)$ \\
      \hline
      DN & $\tilde{O}(\delta^2)$ & $\tilde{O}\left(\frac{Y_{\max}^2}{N}\right)$ \\
      \hline
      HT & $0$ & $O\left(Y_{\max}^2 N^{\log^{c-1}(N)}\right)$ \\
      \hline
      \end{tabular}
      \end{table}

      Next, we investigate the impact of clustering on the bias-variance tradeoff for small-world networks. For simplicity, we consider clusters formed by grouping every $m$ adjacent nodes in the ring graph. The results are summarized in Table~\ref{tab:clustering_comparison}.

          \item \textbf{DM Estimator}:
          \begin{itemize}
              \item \textbf{Bias}: The bias depends on the number of edges crossing clusters. For the ring graph, $\tilde{O}((1-q)\frac{1}{m})$ edges cross clusters, and the new random edges contribute $\tilde{O}(q)$. Thus, the bias is $\tilde{O}(\delta(\frac{1}{m} + q))$ for $q \leq \frac{1}{2}$.
              \item \textbf{Variance}: The variance scales linearly with the inverse of the number of clusters, yielding $O\left(\frac{Y_{\max}^2m}{N}\right)$.
          \end{itemize}

          \item \textbf{DN Estimator}:
          \begin{itemize}
              \item \textbf{Bias}: By Theorem~\ref{thm:dn-cluster-bias}, the bias depends on the out-cluster degree of each node. It is given by:
              \[
              \frac{\sum_{i=1}^{N} (d_i - d_i^{C})^2}{N} = \tilde{O}\left(\frac{1}{m}\delta^2\right) + \tilde{O}\left(q\delta^2\right) = \tilde{O}\left(\left(\frac{1}{m}+q\right)\delta^2\right).
              \]
              \item \textbf{Variance}: By Theorem~\ref{thm:dn-cluster-variance}, the variance is $\tilde{O}\left(\frac{Y_{\max}^2m}{N}\right)$.
          \end{itemize}

          \item \textbf{HT Estimator}:
          \begin{itemize}
              \item \textbf{Bias}: The bias remains $0$ due to propensity score correction.
              \item \textbf{Variance}: The variance grows exponentially with the number of cluster neighbors $d_{C}$, resulting in $\tilde{O}\left(\frac{Y_{\max}^2m N^{q\log^{c-1}(N)}}{N}\right)$. While this bound may theoretically perform well for sufficiently small $q$, it is sensitive to scenarios where a small fraction of nodes have slightly higher degrees. In practice, the HT estimator often exhibits prohibitively large variance, as observed in our experiments.
          \end{itemize}
      \end{enumerate}

      \textbf{Bias-Variance Tradeoff.}
      Compared to the DM method, which is commonly used in practice, the DN estimator with clustering design offers a superior bias-variance tradeoff. For example, when $q=0$, the optimal cluster size $m$ to minimize the RMSE of the DM estimator is $m^{*} := (\delta^2 N)^{1/3}$, yielding:
      \[
      RMSE^{*}(DM) = \frac{\delta^{1/3}}{N^{1/3}}.
      \]

      In contrast, the optimal cluster size for the DN estimator is $m^{*} = (\delta^{4}N)^{1/3}$, resulting in:

      \[
      RMSE^{*}(DN) = \frac{\delta^{2/3}}{N^{1/3}} \ll RMSE^{*}(DM).
      \]

      \begin{table}[h!]
      \centering
      \caption{Small-world Network: Comparison of Bias and Variance for Clustering Design. Every cluster consists of $m$ adjacent nodes. DN is exhibiting a new frontier of bias-variance curve when optimizing the cluster design, see experiments in Figure~\ref{fig:sw-curve}.}
      \label{tab:clustering_comparison}
      \begin{tabular}{|l|c|c|}
      \hline
      \textbf{Estimator} & \textbf{Bias} & \textbf{Variance} \\
      \hline
      DM (Cluster size $m$) & $\tilde{O}\left(\frac{1}{m}\delta + q\delta \right)$ & $O\left(\frac{Y_{\max}^2 m}{N}\right)$ \\
      \hline
      DN (Cluster size $m$) & $\tilde{O}\left(\frac{1}{m}\delta^2 + q\delta^2 \right)$ & $\tilde{O}\left(\frac{Y_{\max}^2 m}{N}\right)$\\
      \hline
      HT (Cluster size $m$) & $0$ & $O\left(\frac{Y_{\max}^2 m N^{q\log^{c-1}(N)}}{N}\right)$\\
      \hline
      \end{tabular}
      \end{table}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["§5.1 small-world model", "§3 DM estimator", "§3 DN estimator", "HT estimator", "Theorem 2", "Theorem 3", "Theorem 4", "Corollary 1"]
    readings: []
  - label: "§6 experiments"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{enumerate}
          \item The DN estimator achieves large bias reductions relative to DM and large variance reductions relative to HT, both with and without clustering; the end result is substantially reduced error compared to either incumbent.
          \item DN estimation works together with clustering to reduce bias. As a result, optimal cluster sizes are smaller (thus more clusters) when DN is used for estimation, as compared with DM.
      \end{enumerate}

      \begin{equation}
          \label{eqn:experiment}
          f_i(z) = c_{0}\sum_{j=\mN_i \cup\{i\}} \frac{z_iz_j}{|\mN_i|} + c_1\prod_{j\in \mN_i\cup\{i\}}\left(1+c_2 z_j\right)
      \end{equation}
      Note that based on this outcome model, the finite second order difference (Equation~\ref{assum:second-order-finite-difference}) is controlled exactly by $c_2$, since $\Delta f_{jk} = (1+c_2)^2 - 2(1+c_2) +1 = c_2^2$. This parameter thus scales the smoothness of the outcome function. Under both the Erdos-Renyi random graph and a small world graph setting, we perform estimation for number of nodes $N=5000,10000,15000$, representing the individuals in a network. For each $N$, we run $5$ random graphs each for $1000$ trials. We compare DN under unit-level Bernoulli treatment with DM across different clusterings generated by \cite{CPM} at varying resolution levels.
    inherits: ["Assumption 1"]
    depends_on: ["§3 DM estimator", "§3 DN estimator", "HT estimator", "§4 cluster randomization"]
    readings: []
symbols:
  - name: "d"
    meaning: "maximum degree max_i |N_i| (line 5 of the formulation)"
  - name: "d_i, d_i^C"
    meaning: "degree of i, and the number of its neighbors in its own cluster"
  - name: "d_C"
    meaning: "max_i |N_i^C|, the largest number of neighboring clusters"
  - name: "N_i^C"
    meaning: "the set of neighboring clusters; the main text includes the own cluster, the appendix excludes it"
  - name: "delta"
    meaning: "interference strength in f_i^z(z_{N_i}) = g_i^z(delta z_{N_i})"
  - name: "L, epsilon"
    meaning: "L bounds second partials of g; epsilon bounds second finite differences of f, and the paper takes epsilon = L delta^2"
  - name: "p"
    meaning: "treatment probability; in the proof of Theorem 1 also the vector with every entry p"
  - name: "N, n, m"
    meaning: "N is the population size; n is reused as a dimension (lines 39 and 150) and in Lemma 1 as a count of neighbors in a cluster"
  - name: "q"
    meaning: "rewiring probability in the small-world model; 1/(p(1-p)) in the appendix proof of Theorem 2"
  - name: "eta_i, xi_i"
    meaning: "eta_i = z_i/p - (1-z_i)/(1-p); xi_i = z_i(1-p)/p + (1-z_i)p/(1-p)"
```

## Findings

### 1. The printed HT estimator is biased (confirmed)

The paper writes `(1/N) ∑ᵢ (∏_{j ∈ Nᵢ} zⱼ/p − ∏_{j ∈ Nᵢ} (1 − zⱼ)/(1 − p)) Yᵢ`. Under
neighborhood interference its expectation is `(1/N) ∑ᵢ (E[yᵢ(z^{Nᵢ=1})] − E[yᵢ(z^{Nᵢ=0})])`
(`E_htEstS`), which leaves `zᵢ` random. With `yᵢ = zᵢ` on any graph the expectation is `0`
and the ATE is `1` (`htPrinted_counterexample`). With the products over `Nᵢ ∪ {i}` the
estimator is unbiased (`htClosed_unbiased`, through `E_prod_ipw_mul`). Table 1's "bias 0"
holds only for the repaired estimator.

### 2. The main-text `N_i^C` includes the own cluster (confirmed)

§4 defines `N_i^C` as "the set of clusters containing at least one neighbor of node `i`",
which includes `C_i` whenever a neighbor shares `i`'s cluster. The appendix proof says
"we adopt the definition of `N_i^C` such that `C_i ∉ N_i^C`". The two give different
estimators. With the main-text set, `ξᵢ ηᵢ` multiplies the same cluster coin twice, and the
estimator is biased without interference: two adjacent units in one cluster, `yᵢ = zᵢ`, give
`E = 1/p` against `ATE = 1` (`dnCluster_mainText_bias`, Lean). The appendix version gives `1`. With
the appendix definition (`nbrClusters`) the estimator is unbiased on every graph and clustering when
the outcomes have no second differences on neighbor pairs, which covers outcomes without interference
and linear outcomes (`dnCluster_unbiased_of_sdiff_eq_zero`, Lean), and Theorem 3 holds.

### 3. The multiplicative-model claim is false (confirmed)

The paper's model is `f(z) = c₀ ∏_{j ∈ Nᵢ} (1 + (δ/|Nᵢ|) cᵢⱼ zⱼ)`, and it says `L = O(δ²)`.
In the paper's parameterization `f = g(δz)`, `g(x) = c₀ ∏ (1 + cᵢⱼ xⱼ/|Nᵢ|)`, so
`∂²g/∂xⱼ∂xₖ = c₀ cᵢⱼ cᵢₖ/|Nᵢ|² ∏_{l ≠ j,k} (1 + cᵢₗ xₗ/|Nᵢ|)` (by hand). On `[0, δ]^N` this is
`O(c²e^{δc}/d²)`: it does not shrink with `δ`. The `δ²` enters through Corollary `dn-bias`.
The correct statement is `L ≤ |c₀| (c/d)² e^{δc}` (`multG_mixedPartialLe`), so `ε = δ²L = O(δ²/d²)`;
the direct discrete bound is `|Δⱼₖ f| ≤ |c₀| (δc/d)² e^{δc}` for `|aₗ| ≤ δc/d` (`multModel_eps_le`,
from the exact second difference `sdiff_multModel`). So `d²ε ≤ |c₀|(δc)² e^{δc}` and the bias bound
does not grow with the degree.

The printed claim fails already with two neighbors, `c₀ = 1`, and `cᵢⱼ = 1`: then `Δf = δ²/4`, so any
`L` that satisfies Assumption 2 is at least `1/4` for every `δ > 0`, and no constant `K` makes
`L = Kδ²` valid on `δ ∈ (0, 1]` (`multG_counterexample`). All of this is in Lean. If the authors meant
`ε` where they wrote `L`, the claim is true.

### 4. The `Θ` entries of Tables 1 and 2 are not proved as lower bounds (confirmed)

Theorems 1 to 4 are all `≤` or `O` statements, and nothing in the paper proves a lower bound for any
`Θ` entry. For the unit-level DN bias, `Θ(d²δ²)`, Lean supplies one: on every graph, for every `δ` and
`L`, some outcome satisfies Assumptions 1 and 2 with
`ATE − E[DN] = (1/N) ∑ᵢ ((1 − p)² + p²) C(dᵢ, 2) L δ²` (`dn_bias_tight_smooth`; in `ε` form,
`dn_bias_tight`). So the worst-case bias over these outcomes is of order `d²δ²` on `d`-regular graphs
with `d ≥ 2`; at `d = 1` it is 0. The DM bias entry `Θ(dδ)` is not formalized. By hand: the linear
outcome `δ ∑ⱼ zⱼ` attains `dδ`, and the upper bound needs a bound on the first differences, which
Assumption 2 does not give. Finding 11 lists the entries that are false.

### 5. Theorem 1 is loose by a factor of at least 2

The proof bounds the Taylor remainder by `(a − p)ᵀ H(p′)(a − p)`. The Lagrange remainder is
`½ (a − p)ᵀ H(p′)(a − p)`; the paper drops the `½`, and its sum over ordered pairs `j ≠ k` is
otherwise right. The sharp bound is `((1 − p)² + p²) C(dᵢ, 2) εᵢ` (`dn_bias_le`, Lean), at most
`d²ε/2`; at `p = 1/2` it is `d(d − 1)ε/4`. The Lean proof avoids the mean-value step: `F^b` is
multilinear, and inserting one coordinate at a time gives an exact identity (`taylorRem_insert`).
Adding `k` to the block, the remainder of `g` is that of `g(z^{k=b})` plus
`(b − p)² ∑_{j ∈ S} E[Δⱼₖ g]`. This is harmless for the paper's conclusion.

### 6. The variance sketch's zero-covariance claim is false; the appendix proof is right (revised)

The main-text sketch of Theorem 2 says the covariance of the terms of `i` and `j` vanishes if they do
"not share any neighbor nodes". Term `i` depends on the coins of `{i} ∪ Nᵢ`, so adjacent units are
dependent even with no common neighbor: on one edge with `yᵢ = zᵢ` and `p = 1/2`, `Cov = 3`
(`cov_adjacent_counterexample`, Lean; `8` at `p = 1/3`, exact computation).

An earlier version of this note put this error in the proof, said the count of dependent units
should be `(d + 1)²` rather than `d²`, and said the dependence on `p` could not be checked. All three
were wrong and are withdrawn. The appendix proof treats adjacent pairs as their own case, then
non-adjacent pairs with a common neighbor, and sets the covariance to zero only for the rest, which
is correct. The count of at most `d + d(d − 1) = d²` other units is right. The full calculation with
its dependence on `p` is there. Re-derived by hand, it has local slips that do not change the order:

- In the adjacent case, a common neighbor of `i` and `j` contributes up to `q + 4`, not 8 (exact
  computation).
- The last sum runs over `M_i ∩ N_i`, where `M_i ∖ N_i` is meant.
- The final polynomial is below the sum of the paper's own case bounds by `qd(q − 1)` (exact
  computation).

The printed bound is 0 at `d = 0`, but with no edges and `yᵢ = zᵢ` the variance is `(1 − p)/(pN)`
(`Witness.var_sqrt_dn_empty`, Lean). The appendix's final polynomial has the term `q` that the theorem
drops. This matters only at `d = 0`.

Lean proves `Var(DN) ≤ (d + 1)⁴ q² Y²/N` (`var_dn_le_sq`), which improves the earlier
`(d + 1)⁴ q⁴ Y²/N` (`var_dn_le`; `κ = 1/p + 1/(1 − p) = q`). At fixed `p` this is the paper's order in
`d` and `N`, and at fixed `d` its order in `p`. It does not separate `d⁴`, `d³q`, and `dq²`, so the
verdict stays partial.

### 7. `E[DN]` equals the AOE only at `p = 1/2` (observation)

At `p = 1/2`, DN is the sum of two HT estimators and is unbiased for Hu, Li &
Wager's `τ_AOE = τ_INF` (`dn_half_unbiased_aoe`). For other `p` the first-order terms have
weights `(1 − p, p)` on `(∂f¹, ∂f⁰)`, while the AOE has `(p, 1 − p)`. Exact enumeration at
`p = 1/3` found `E[DN] ≠ AOE` in 15 of 20 random graphs. For `yᵢ = zᵢ zⱼ` on one edge,
`E[DN] = 1 = ATE` while `AOE = 2p`. This is not an error in the paper, which targets the ATE.

### 8. Minor

- The low-order polynomial bound `L ≤ ∑ₖ δ^{k−2} ∑_S c_{k,S}` needs `|c_{k,S}|`, and
  `S_i^k` is defined with `|S| ≤ k` but described as "size `k` subsets".
- Theorem 1 asks for smoothness on all pairs `j, k ∈ [N]`; only distinct neighbor pairs of
  `i` are used. The Lean hypothesis is the weaker one.
- The appendix lemma is stated one-sided (`≤ mn·Lδ²`); its induction works in absolute value,
  and Lean proves that version (`abs_blockDiff_condOut_le`; with pair weights, `abs_blockDiff_le`).
- §3.3 writes the expansion of `F⁰(0)` with `(1 − p)ᵀ∇F⁰(p)` on the left and `(0 − p)` on the right;
  the right side is meant. `F¹(w) = E[f¹(Z)]` is defined with `Z ~ Bern(p)` where `Bern(w)` is meant.
- §5 says the DN variance is "exponentially smaller than that of any unbiased estimator". The paper
  proves no lower bound over unbiased estimators, and DN is itself unbiased for linear outcomes. Not
  checked further.
- §6 says that cluster level 3 has resolution 0.1; the caption's own list gives 0.7 for C3.

### 9. Theorem 4, the variance of DN-Cluster, is false (new, major)

The paper states `Var(DN-Cluster) ≤ O(Y²/|C| · (d_C⁴ + d_C³/(p(1 − p))))` without a proof. It puts no
condition on the clusters: §4 says only that they partition the units, and `d_C = max_i |N_i^C|`.

*Counterexample.* A hub cluster `{h₁, …, h_m}`, and leaf clusters `B₁, …, B_m` of `m` units each, with
`h_l` adjacent to every unit of `B_l` and no other edges. All `m + 1` clusters have size `m`, and each
unit has exactly one cluster neighbor, so `d_C = 1` under either definition of `N_i^C`. With `Y ≡ 1`
and `p = 1/2` the estimator is `η_H + (1/m) ∑_l η_l`, and its variance is `4 + 4/m` for every `m ≥ 1`
(`var_dnCluster_hub`). The printed bound is a constant times `5/(m + 1)`. So no constant works, even
restricted to clusters of equal size, `p = 1/2`, and outcomes without interference
(`dnCluster_variance_counterexample`). Both are in Lean, and the mirror test repeats the variance for
`m ≤ 6`.

*What fails.* `d_C` limits how many clusters one unit sees. The variance also depends on how many units
see one cluster, and here every unit sees the hub cluster. In Theorem 2 the graph is symmetric and the
degree bounds both numbers; for units and clusters it does not.

*A second gap.* The bound also drops Theorem 2's term `d/(p(1 − p))²`. With two adjacent singleton
clusters and `Y ≡ 1`, where DN-Cluster is DN, the ratio of the variance to the printed expression is
above 16, 190, and 1990 at `p = 0.1`, `0.01`, and `0.001` (exact computation).

*Repair* (`var_dnCluster_le`, Lean). Let `n` be the most units whose closed cluster neighborhood
`{C_i} ∪ N_i^C` contains one cluster. Then `Var(DN-Cluster) ≤ (d_C + 1)³ q² Y² · n/N`. If
`n/N ≤ K/|C|`, the variance is at most `K (d_C + 1)³ q² Y²/|C|` (`var_dnCluster_le_card`), the printed
order in `|C|`. For §5, by hand: clusters of `m` adjacent nodes in a graph with maximum degree
polylogarithmic in `N` have `n ≤ m(1 + max degree)`, so the rate `Õ(Y²m/N)` survives.

### 10. The directed-graph sentence needs a reading (new, minor)

§2.1 says "all the estimators and results in this paper generalize immediately to directed
interference graphs", with `N_i = {j : (j, i) ∈ E}` the in-neighbors. Exact computations:

- Take one edge `1 → 2`, `Y₁ = 0`, and `Y₂ = z₁`, so the ATE is `1/2`. Eq. DN-p-probability as
  printed, summing over in-neighbors, has expectation 0. If the weight of a unit attaches to the
  outcomes of its out-neighbors, the expectation is `1/2`, and so is that of the credit-assignment
  form over in-neighbors.
- Let one unit affect all the others and `Y ≡ 1`. The largest in-degree is 1, but the variance is
  `19/4`, `71/16`, and `155/36` at `N = 4`, `8`, and `12`. Theorem 2 needs the out-degree bounded
  too.

With both changes the claim is reasonable, and the paper's own words (the impact of `zᵢ` on the units
it affects) point to the first. The Lean covers undirected graphs only.

### 11. Variance entries of Tables 1 and 2, and the DM bound of §5 (new)

§5 says the DM variance "is bounded by" `Y²/(Np(1 − p))`. On the triangle, which is the ring with
`d = 2`, with `yᵢ` the product of the other units' signs `s = 2z − 1`, the variance is 4 and the bound
is `4/3` (`dm_variance_counterexample`, Lean). On one edge with `Y₁ = s₂` and `Y₂ = s₁` it is 4 against
2, and on even rings with units matched in pairs `8/N` against `4/N` (exact computation). DM terms of
adjacent units are correlated through interference. The repair is
`Var(DM) ≤ (d + 1)² Y²/(Np(1 − p))` (`var_dm_le`, Lean). With `d` logarithmic in `N` the `Õ` rate of §5
survives, hence minor; the `O(Y²/N)` printed there does not.

The variance entries of the tables, read as orders uniform in the graph:

| Entry | Status | Evidence | Repair (Lean) |
|---|---|---|---|
| DM, `Θ(1/N)` | False: 4 for every `N` on the complete graph | `var_dm_complete`, Lean | `var_dm_le` |
| DN, `O(d⁴/N)` | True at fixed `p` | `var_dn_le_sq`, Lean | |
| HT, `Θ(2^d/N)` | False for the unbiased estimator: `4 · 2^d` on the complete graph on `d + 1` units at `p = 1/2` | `var_htClosed_complete`, Lean | `var_htClosed_le` |
| Cluster DM, `Θ(1/\|C\|)` | False: half the units in one cluster, the rest singletons, no edges, `Y ≡ 1` give `1 + 1/m` with `\|C\| = m + 1` | exact computation, `m ≤ 9` | `var_dmCluster_le` |
| Cluster DN, `O(d_C⁴/\|C\|)` | False | finding 9, Lean | `var_dnCluster_le` |
| Cluster HT, `Θ(2^{d_C}/\|C\|)` | False: the cluster DM example, where HT and DM agree | exact computation, `m ≤ 9` | `var_htCluster_le` |

At fixed `d` the entries `1/N` and `2^d/N` are right as upper bounds; what is missing is a factor of the
degree, which the other entries display. The cluster entries fail even with no edges.

The cluster DN bias entry, `Θ((1/N) ∑ᵢ (dᵢ − dᵢᶜ)² δ²)`, is a correct upper bound (Theorem 3) but not
the order of the worst case on every clustered graph. If no unit has two cluster neighbors, the bias is
0 for every outcome, however large the cut degrees (`dnCluster_unbiased_of_card_le_one`, Lean); the hub
graph is an example.

The repairs are upper bounds. Matching lower bounds, and the DM bias entries, are not proved.

### 12. The second difference in §6 (new, minor)

§6 says the second difference of its outcome model is `(1 + c₂)² − 2(1 + c₂) + 1 = c₂²`. For distinct
neighbors `j, k` of `i` it is `c₁ c₂² ∏ (1 + c₂ zₗ)` over the other units `l` of `Nᵢ ∪ {i}` (by hand).
With three neighbors, all units treated, `c₁ = 1`, and `c₂ = 1/5` it is `36/625`, not `1/25` (exact
computation). At degree 20 and `c₂ = 0.2` the product reaches `1.2¹⁹ ≈ 32`, so `c₂` alone does not
control the smoothness. The model still grows less smooth as `c₂` grows, which is how §6 uses it.

## Asymptotics

The paper states no limit theorem; its asymptotic content is the `O(·)` rates, which the
finite-sample bounds above cover. `dn_clt` adds asymptotic normality: for `N = n + 1` units,
fixed `p`, outcomes bounded by `Y` with neighborhood interference, degrees `dₙ` with
`(dₙ + 1)¹⁴/N → 0`, and `sd(√N · DN) ≥ σ_min > 0`, the CDF of `(DN − E DN)/sd(DN)` converges
to `Φ`. The proof uses the growing-degree dependency-graph CLT of `Core/Probability/GrowingDegreeCLT.lean`
with dependency neighborhoods of size `(dₙ + 1)²` and summands of size `(dₙ + 1)κ²Y/(σ_min√N)`.
The exponent 14 comes from the second Stein rate `m²NB³ ∝ (d + 1)⁷/√N` and is not tuned.

## Witnesses

`Papers/DifferencesInNeighbors/Witness.lean`:

- The triangle with the extremal outcome satisfies the hypotheses of `dn_bias_le_d_sq`
  (`dn_bias_le_d_sq_witness`), and its bias is `((1 − p)² + p²) ε ≠ 0` (`dn_bias_k3`).
- Singleton clusters on the triangle (cut degree 2) satisfy `dnCluster_bias_le_cut_sq`
  (`dnCluster_bias_witness`), and the corrected HT estimator is unbiased there
  (`htClosed_witness`).
- The extremal outcome at level `L δ²` satisfies Assumption 2 on the triangle (`k3_smooth_witness`);
  Corollary 1, Theorem 3, and Lemma 1 are applied to it (`corollary_1_witness`,
  `dnCluster_bias_smooth_witness`, `blockDiff_witness`).
- The repaired Theorem 4 is applied to singleton clusters on the complete graph on three units,
  with `d = 2` and `n = 3` (`var_dnCluster_witness`).
- `dn_clt_witness`: `n + 1` units, no edges, `yᵢ = zᵢ`; `Var(√N · DN) = (1 − p)/p` at every
  `n` (`var_sqrt_dn_empty`). It has no interference, so it shows only that the hypotheses are
  jointly satisfiable, not that they hold with growing degree.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| All results | `0 < p < 1` | The weights divide by `p` and `1 − p` | Presupposed by the expressions |
| All results | A finite set of units and an undirected graph without self-loops | The paper's setting (§2.1); for directed graphs see finding 10 | Stated |
| Corollary 1, Theorem 3 | `L ≥ 0` | Without two neighbors anywhere Assumption 2 is empty and allows a negative `L` | Regularity: `L` bounds an absolute value |
| Corollary 1, Lemma 1, Theorem 3 | The mixed partial of `gᵢᵇ` exists on `[0, δ]^N`, one-sided at the faces | Assumption 2 bounds it there | Presupposed by Assumption 2. Continuity and integrability, which the paper's integral uses, are not assumed |
| Theorem 3, §4, Theorem 4 | `C_i ∉ N_i^C` | The main-text definition gives a biased estimator (finding 2) | Stated in the appendix |
| Theorem 2, Theorem 4, tables, §5 | `\|yᵢ(z)\| ≤ Y` for all `i` and `z` | A variance bound needs a two-sided bound | Reading of `Y_max` |
| Theorem 4 (repaired) | Each cluster is in the closed cluster neighborhood of at most `n` units | False without it, for any bound in `d_C` and `\|C\|` | Omitted by the paper (finding 9) |
| `sec_4_appendix_unbiased` | Zero second differences on neighbor pairs | With interactions the bias is that of Theorem 3 | Part of the repaired claim |

## Upstream search

Searched with `scripts/find-upstream.py`; logs in `~/data/experiment-lib/logs/upstream-search/`:
`2026-12-24-din-review-thm4.txt`, `2026-12-24-din-review-rest.txt`, and `2026-12-24-din-fixes.txt`.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Variance of a sum with dependency neighborhoods | present, used | `Var_sum_le_sum_card_mul_Var`, `Var_le_E_sq` (`ExperimentLib/Statistics/DesignBased/DependencyVariance.lean`, `Variance.lean`). `var_dn_le` and `abs_Cov_le` in `DifferencesInNeighborsCLT.lean` predate them and duplicate `Var_sum_le_sq_mul_sum_card` and `abs_Cov_le_sq_of_abs_le`; a cleanup, not done here |
| Factorization over disjoint coins | present, used | `FiniteDesign.E_prod_block_mul` (Causalean) |
| Second difference bounded by a mixed partial | partial | Mathlib has the one-variable step, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` (used twice) and `intervalIntegral.integral_eq_sub_of_hasDerivAt` (the paper's route). Terms `mixed partial` and `second.?difference` (third log), judged from file titles, gave no two-coordinate version on a box |
| Variance of the DN-Cluster estimator | absent | terms `cluster (randomization\|design).*variance`, `variance.*cluster`, `cluster.*variance`, `dependency neighbou?rhood` (first and third logs). The hits are other estimators; the nearest is `var_tauC_le` (`Papers/JiangWang/JiangWangUpper.lean`), for cluster-arm Horvitz–Thompson under a linear model |
| CLT for sums with growing dependency degree | present, used | `design_cdf_clt_of_depGraph_growing` (`ExperimentLib/Statistics/DesignBased/GrowingDegreeCLT.lean`) |
| Random graphs (§5) | partial | Erdős–Rényi designs in `ExperimentLib/Core/Design/ErdosRenyi.lean`. Watts–Strogatz is absent: `Watts.?Strogatz` and `small.?world` hit only this paper's files (second and third logs) |

## Not formalized, and why

- **The separate `p` terms of Theorem 2**, `d⁴ + d³q + dq²`. The appendix's calculation was checked by
  hand (finding 6); Lean has `(d + 1)⁴ q²`. The case-by-case covariance bounds are elementary but long.
- **§2.1, directed graphs.** `Graph` is undirected; the claims in finding 10 are exact computations.
- **The DM bias entries and matching lower bounds** for the variance entries of the tables. The paper
  proves none of them.
- **The cluster DM and HT counterexamples** of finding 11 are exact computations, not Lean.
- **§5, small-world networks.** The rates are `Õ` statements about a Watts–Strogatz graph, which the
  library does not have. The RMSE-optimal cluster sizes were checked by hand.
- **The low-order polynomial model.** Checked by hand.
- **§6 experiments.** Not rerun.

## Open items

- A cluster CLT.
- A CLT witness with growing degree and interference (needs a variance lower bound for a
  growing family, as in `Papers/JiangWang/Witness.lean`).

## Statement grades

The entries for the statements added on 2026-12-24 (Corollary 1, Theorem 4, §5, and the aliases that use
Assumption 2 or `n`) were written with those statements. A separate reader (2026-12-24)
checked them and agreed with each grade.

```yaml
- alias: eq_dn_assignment_view
  label: "Eq. DN-assignment-view"
  grade: matched
  back_translation: |
    For every graph, every real p, every outcome schedule y and every assignment z (pointwise,
    no interference assumption):
    DN(z) = (1/n) Σ_i η(z_i) [ Σ_{j∈N_i} y_j(z) ξ(z_j) + y_i(z) ].
    No interference or 0 < p < 1 assumption is used.
- alias: eq_dn_half
  label: "Eq. DN-equal-probability"
  grade: matched
  back_translation: |
    For every graph, y and z, at p = 1/2:
    DN(z) = HT(z) + HTAIE(z), where
    HT(z) = (1/n) Σ_i [z_i y_i(z)/(1/2) − (1−z_i) y_i(z)/(1/2)],
    HTAIE(z) = (1/n) Σ_i Σ_{j∈N_i} [z_i y_j(z)/(1/2) − (1−z_i) y_j(z)/(1/2)].
    Pointwise identity, no interference assumption.
- alias: eq_basic_eta
  label: "Eq. basic-property"
  grade: matched
  back_translation: |
    For 0 < p < 1: p η(1) + (1−p) η(0) = 0.
- alias: eq_basic_abs_eta
  label: "Eq. basic-property"
  grade: matched
  back_translation: |
    For 0 < p < 1: p |η(1)| + (1−p) |η(0)| = 2.
- alias: eq_basic_xi
  label: "Eq. basic-property"
  grade: matched
  back_translation: |
    For 0 < p < 1: p ξ(1) + (1−p) ξ(0) = 1.
- alias: eq_basic_eta_sq
  label: "Eq. basic-property"
  grade: matched
  back_translation: |
    For 0 < p < 1: p η(1)² + (1−p) η(0)² = 1/(p(1−p)).
- alias: eq_basic_xi_sq
  label: "Eq. basic-property"
  grade: matched
  back_translation: |
    For 0 < p < 1: p ξ(1)² + (1−p) ξ(0)² = (3p² − 3p + 1)/(p(1−p)).
- alias: sec_3_3_E_dn
  label: "§3.3 first-order expansion"
  grade: matched
  back_translation: |
    For 0 < p < 1, every graph and every y (no interference assumption), under Design(p):
    E DN = (1/n) Σ_i { E f_i^1 − E f_i^0
                        + Σ_{j∈N_i} [ (1−p) E ∂_j f_i^1 + p E ∂_j f_i^0 ] }.
- alias: sec_3_3_weight
  label: "§3.3 first-order expansion"
  grade: matched
  back_translation: |
    On any finite coordinate set V, for 0 < p < 1, a coordinate o, a block S with o ∉ S and any
    Y : {0,1}^V → R:
    E{ [η(z_o) + ξ(z_o) Σ_{v∈S} η(z_v)] Y(z) }
      = E Y(z, o←1) − E Y(z, o←0)
        + Σ_{v∈S} [ (1−p) E ∂_v Y(·, o←1) + p E ∂_v Y(·, o←0) ].
    Y is an arbitrary function, so with o = i, S = N_i, Y = y_i this is the single-node form of the claim.
- alias: sec_3_3_margEffect
  label: "§3.3 first-order expansion"
  grade: side result
  back_translation: |
    For 0 ≤ p ≤ 1, any g : {0,1}^U → R and coordinate j:
    E ∂_j g = P(p,…,p; g(·, j←1)) − P(p,…,p; g(·, j←0)),
    where P(π; h) = Σ_z Π_i [π_i if z_i = 1 else 1−π_i] h(z). The right side is the upstream
    definition margEffect.
    No derivative appears in the statement; margEffect is defined as this difference.
- alias: ht_E_printed
  label: "HT estimator"
  grade: side result
  back_translation: |
    For 0 < p < 1, ANY family of finite sets S_i ⊂ U and any y, define
    HT_S(z) = (1/n) Σ_i [ Π_{j∈S_i} 1{z_j=1}/p − Π_{j∈S_i} 1{z_j=0}/(1−p) ] y_i(z).
    Then E HT_S = (1/n) Σ_i [ E y_i(z^{S_i=1}) − E y_i(z^{S_i=0}) ].
- alias: ht_printed_counterexample
  label: "HT estimator"
  grade: counterexample
  back_translation: |
    For 0 < p < 1, every nonempty U and every graph on U, with y_i(z) = z_i:
    E HT_N = 0 (HT_S above with S_i = N_i) and GATE = 1.
- alias: ht_closed_unbiased
  label: "HT estimator"
  grade: repair
  back_translation: |
    For 0 < p < 1, every graph and every y satisfying Interference(y):
    E HT_S = GATE with S_i = {i} ∪ N_i.
- alias: thm_1_taylor
  label: "Theorem 1"
  grade: side result
  back_translation: |
    On any finite coordinate set V, for 0 ≤ p ≤ 1, b ∈ {0,1}, pair weights w with
    w_jl = w_lj for all j, l, any block S and any g : {0,1}^V → R with |Δ_jl g(z)| ≤ w_jl for
    all distinct j, l ∈ S and all z:
    |R_b(S, g)| ≤ (b − p)² (1/2) Σ_{j∈S} Σ_{l∈S, l≠j} w_jl.
- alias: thm_1_insert
  label: "Theorem 1"
  grade: side result
  back_translation: |
    For 0 ≤ p ≤ 1, b ∈ {0,1}, k ∉ S and any g:
    R_b(S ∪ {k}, g) = R_b(S, g(·, k←b)) + (b − p)² Σ_{j∈S} E Δ_jk g.
    The remainder on the right is that of g with k fixed to b.
- alias: thm_1_sharp
  label: "Theorem 1"
  grade: matched
  back_translation: |
    For 0 < p < 1, every graph, y with Interference(y), and reals ε_i such that for every unit i,
    b ∈ {0,1}, distinct j, k ∈ N_i and every z: |Δ_jk f_i^b(z)| ≤ ε_i. Then
    |GATE − E DN| ≤ (1/n) Σ_i ((1−p)² + p²) · (d_i (d_i − 1)/2) · ε_i.
    (Real arithmetic; the coefficient is 0 for d_i = 0 or 1, where ε_i is unconstrained.)
    The coefficient is at most d^2 eps/2 for a common eps and maximum degree d; that consequence is not part of the statement.
- alias: thm_1
  label: "Theorem 1"
  grade: matched
  back_translation: |
    For 0 < p < 1, every graph, y with Interference(y), a natural number d with d_i ≤ d for all
    i, a real ε ≥ 0 with |Δ_jk f_i^b(z)| ≤ ε for all i, b, distinct j, k ∈ N_i and z:
    |GATE − E DN| ≤ d² ε.
- alias: thm_1_exact
  label: "Theorem 1"
  grade: side result
  back_translation: |
    For 0 < p < 1, every graph and y with Interference(y):
    GATE − E DN = (1/n) Σ_i [ R_1(N_i, f_i^1) − R_0(N_i, f_i^0) ].
- alias: mult_model_sdiff
  label: "Multiplicative outcome model"
  grade: side result
  back_translation: |
    For any c0, coefficients a_l, finite set S, distinct j, k ∈ S and any z, with
    f(z) = c0 Π_{l∈S} (1 + a_l z_l):
    Δ_jk f(z) = c0 a_j a_k Π_{l∈S∖{j,k}} (1 + a_l z_l).
- alias: mult_model_eps
  label: "Multiplicative outcome model"
  grade: repair
  back_translation: |
    For c0 real, natural d ≥ 1, |S| ≤ d, reals δ ≥ 0, c ≥ 0 with |a_l| ≤ δc/d for l ∈ S,
    distinct j, k ∈ S and any z, with f as above:
    |Δ_jk f(z)| ≤ |c0| (δc/d)² exp(δc).
    This is the discrete bound eps = O(delta^2/d^2) of the finding; nothing about the continuous constant L is stated.
- alias: mult_model_L
  label: "Multiplicative outcome model"
  grade: repair
  back_translation: |
    For c0 real, natural d ≥ 1, |S| ≤ d, reals δ ≥ 0, c ≥ 0 with |b_l| ≤ c/d for l ∈ S and distinct
    j, k ∈ S, the function g(x) = c0 Π_{l∈S} (1 + b_l x_l) has on [0, δ]^V a partial derivative in x_k,
    which has a partial derivative in x_j, at most |c0| (c/d)² exp(δc) in absolute value.
    The paper's model is b_l = c_l/|N_i|.
- alias: mult_model_counterexample
  label: "Multiplicative outcome model"
  grade: counterexample
  back_translation: |
    Let g(x) = (1 + x_0/2)(1 + x_1/2). (i) For every δ > 0 and L, if the mixed partial of g in x_0, x_1
    exists on [0, δ]² and is at most L in absolute value, then L ≥ 1/4. (ii) There is no real K such
    that for every δ ∈ (0, 1] the mixed partial is at most K δ² on [0, δ]².
- alias: corollary_1
  label: "Corollary 1"
  grade: regularity
  back_translation: |
    For 0 < p < 1, every graph, y with Interference(y), natural d with d_i ≤ d for all i, δ ≥ 0, L ≥ 0,
    and functions g_i^b with f_i^b(z) = g_i^b(δ z) such that for all i, b and distinct j, k ∈ N_i the
    mixed second partial of g_i^b in x_j, x_k exists on [0, δ]^U and is at most L in absolute value:
    |GATE − E DN| ≤ d² δ² L.
    L ≥ 0 is not printed; it is forced as soon as some unit has two neighbors. The paper has δ > 0.
- alias: corollary_1_sdiff
  label: "Corollary 1"
  grade: side result
  back_translation: |
    For δ ≥ 0 and y satisfying Assumption 2 with (δ, L) as in corollary_1: for all i, b, distinct
    j, k ∈ N_i and every z, |Δ_jk f_i^b(z)| ≤ L δ². This is a step of the paper's proof.
- alias: thm_2
  label: "Theorem 2"
  grade: weaker
  back_translation: |
    For 0 < p < 1, every graph, y with Interference(y), natural d with d_i ≤ d, and real Y with
    |y_i(z)| ≤ Y for all i, z, under Design(p):
    Var(DN) ≤ (d+1)⁴ (1/p + 1/(1−p))⁴ Y² / n.
    (n = 0: both sides 0.)
    Since 1/p + 1/(1-p) = 1/(p(1-p)), the bound is (d+1)^4 Y^2 / (n p^4 (1-p)^4): the order in d and n of the paper, with a weaker dependence on p.
- alias: thm_2_sq
  label: "Theorem 2"
  grade: weaker
  back_translation: |
    For 0 < p < 1, every graph, y with Interference(y), natural d with d_i ≤ d, and real Y with
    |y_i(z)| ≤ Y for all i, z, under Design(p):
    Var(DN) ≤ (d+1)⁴ (1/(p(1−p)))² Y² / n.
    The paper has d⁴ + d³/(p(1−p)) + d/(p(1−p))² in place of (d+1)⁴/(p(1−p))².
- alias: thm_2_adjacent_counterexample
  label: "Theorem 2"
  grade: side result
  back_translation: |
    On the two-unit graph with one edge, N_0 ∩ N_1 = ∅ (open neighborhoods), and under
    Design(1/2) with y_i(z) = z_i, the unnormalized DN summands
    T_i = [η(z_i) + ξ(z_i) Σ_{j∈N_i} η(z_j)] z_i satisfy Cov(T_0, T_1) = 3.
- alias: thm_2_depSet
  label: "Theorem 2"
  grade: side result
  back_translation: |
    For any graph with d_i ≤ d for all i, and any unit i:
    |⋃_{k∈{i}∪N_i} ({k} ∪ N_k)| ≤ (d+1)².
- alias: lemma_1_smooth
  label: "Lemma 1"
  grade: matched
  back_translation: |
    For a graph, any map c : U → C, y satisfying Assumption 2 with (δ, L), δ ≥ 0, a unit i, b ∈ {0,1},
    distinct clusters c1 ≠ c2, and every z: with A = {j ∈ N_i : c(j) = c1} and B = {j ∈ N_i : c(j) = c2},
    |f_i^b(z^{A=1,B=1}) − f_i^b(z^{A=0,B=1}) − f_i^b(z^{A=1,B=0}) + f_i^b(z^{A=0,B=0})| ≤ |A| |B| L δ².
    The paper bounds the signed quantity from above; this bounds its absolute value.
- alias: lemma_1
  label: "Lemma 1"
  grade: side result
  back_translation: |
    On any coordinate set V, for h : {0,1}^V → R, disjoint finite blocks A, B, weights w with
    |Δ_jk h(z)| ≤ w_jk for all j ∈ A, k ∈ B and all z: for every z,
    |h(z^{A=1,B=1}) − h(z^{A=0,B=1}) − h(z^{A=1,B=0}) + h(z^{A=0,B=0})|
      ≤ Σ_{j∈A} Σ_{k∈B} w_jk.
    The hypothesis is a bound on discrete second differences; the smoothness of g (Assumption 2, constants L and delta) does not appear.
- alias: lemma_1_const
  label: "Lemma 1"
  grade: side result
  back_translation: |
    Same setting with |Δ_jk h(z)| ≤ ε for all j ∈ A, k ∈ B, z: the block second difference is at
    most |A| |B| ε in absolute value at every z.
    The hypothesis is a bound on discrete second differences; Assumption 2 (L, delta) does not appear.
    The label is formalized by lemma_1_smooth, which derives the hypothesis from Assumption 2.
- alias: sec_4_mainText_bias
  label: "§4 definition of N_i^C"
  grade: counterexample
  back_translation: |
    For 0 < p < 1, two adjacent units both in the single cluster, y_i(z) = z_i, one Bernoulli(p)
    cluster coin Z. Define, for cluster sets NC_i,
    DNC(Z) = (1/n) Σ_i [η(Z_{c(i)}) + ξ(Z_{c(i)}) Σ_{c∈NC_i} η(Z_c)] y_i(z(Z)), z_u = Z_{c(u)}.
    Then: (i) with NC_i = all clusters containing a neighbor of i (own included), E DNC = 1/p;
    (ii) with NC_i = those minus i's own cluster (here empty), E DNC = 1; (iii) GATE = 1.
- alias: sec_4_appendix_unbiased
  label: "§4 definition of N_i^C"
  grade: repair
  back_translation: |
    For 0 < p < 1, every graph, clustering and y with Interference(y) such that Δ_jk f_i^b(z) = 0 for all
    i, b, distinct j, k ∈ N_i and z, with NC_i the clusters other than i's own that contain a neighbor
    of i: E DNC = GATE. Outcomes without interference are included.
- alias: thm_3_smooth
  label: "Theorem 3"
  grade: regularity
  back_translation: |
    For 0 < p < 1, a graph, a clustering, y with Interference(y) and Assumption 2 with (δ, L), δ ≥ 0,
    L ≥ 0, and NC_i excluding the own cluster:
    |GATE − E DNC| ≤ ((1/n) Σ_i cut_i²) L δ², where cut_i = |{j ∈ N_i : c(j) ≠ c(i)}| = d_i − d_i^C.
    This is the printed bound with the constant L that the appendix gives; L ≥ 0 is not printed.
- alias: thm_3_exact
  label: "Theorem 3"
  grade: side result
  back_translation: |
    For 0 < p < 1, a graph, a finite set C of clusters and any map c : U → C, y with
    Interference(y), cluster coins Z i.i.d. Bernoulli(p), NC_i = {c(j) : j ∈ N_i} ∖ {c(i)},
    DNC as above and g_i^b(Z) = y_i(z(Z with coordinate c(i) set to b)):
    GATE − E DNC = (1/n) Σ_i [ R_1(NC_i, g_i^1) − R_0(NC_i, g_i^0) ]
    (R_b over the cluster coordinates).
- alias: thm_3_sdiff
  label: "Theorem 3"
  grade: side result
  back_translation: |
    For a graph, clustering c, y with Interference(y), one unit i and real ε_i with
    |Δ_jk f_i^b(z)| ≤ ε_i for both b, all distinct j, k ∈ N_i and all z: for each b, distinct
    clusters c1, c2 both different from c(i), and every Z,
    |Δ_{c1 c2} g_i^b(Z)| ≤ m_i(c1) m_i(c2) ε_i, where m_i(c) = |{j ∈ N_i : c(j) = c}|.
- alias: thm_3
  label: "Theorem 3"
  grade: side result
  back_translation: |
    For 0 < p < 1, graph, clustering, y with Interference(y), reals ε_i with
    |Δ_jk f_i^b(z)| ≤ ε_i (all i, b, distinct j, k ∈ N_i, z), and NC_i excluding the own
    cluster:
    |GATE − E DNC| ≤ (1/n) Σ_i ((1−p)² + p²) · (1/2) Σ_{c∈NC_i} Σ_{c'∈NC_i, c'≠c}
                       m_i(c) m_i(c') ε_i.
    Smoothness is a bound eps_i on discrete second differences; Assumption 2 (L, delta) does not appear.
- alias: thm_3_cut
  label: "Theorem 3"
  grade: side result
  back_translation: |
    Same hypotheses as thm_3, plus ε_i ≥ 0 for all i:
    |GATE − E DNC| ≤ (1/n) Σ_i cut_i² ε_i, where cut_i = |{j ∈ N_i : c(j) ≠ c(i)}|.
    Smoothness is a bound eps_i on discrete second differences; Assumption 2 (L, delta) does not appear.
    The label is formalized by thm_3_smooth, which derives the hypothesis from Assumption 2.
- alias: thm_4_counterexample
  label: "Theorem 4"
  grade: counterexample
  back_translation: |
    There is no real K such that, at p = 1/2, for every finite U and C, graph on U, surjective c : U → C
    with all clusters of equal size, y with Interference(y), natural d with |NC_i| ≤ d for all i, and Y with
    |y_i(z)| ≤ Y: Var(DNC) ≤ K (Y²/|C|) (d⁴ + d³/(p(1−p))).
    NC_i excludes the own cluster.
- alias: thm_4_hub
  label: "Theorem 4"
  grade: side result
  back_translation: |
    For m ≥ 1, take units (none, l) and (l', j) with l, l', j ∈ {1..m}, clusters given by the first
    coordinate (m + 1 clusters of m units), and edges between (none, l) and (l, j) for all l, j. With
    y ≡ 1 and p = 1/2, Var(DNC) = 4 + 4/m.
- alias: thm_4
  label: "Theorem 4"
  grade: repair
  back_translation: |
    U and C finite, c : U → C, NC_i the clusters other than i's own that contain a neighbor of i.
    For 0 < p < 1, y with Interference(y), natural d with |NC_i| ≤ d for all i, natural n such that every
    cluster k satisfies |{i : k ∈ {c(i)} ∪ NC_i}| ≤ n, and |y_i(z)| ≤ Y:
    Var(DNC) ≤ (d+1)³ (1/(p(1−p)))² Y² · n/|U|.
- alias: thm_4_balanced
  label: "Theorem 4"
  grade: repair
  back_translation: |
    Under the hypotheses of thm_4 and n/|U| ≤ K/|C| for a real K:
    Var(DNC) ≤ (d+1)³ (1/(p(1−p)))² Y² · K/|C|.
- alias: tables_1_2_dn_bias_tight
  label: "Tables 1 and 2"
  grade: weaker
  back_translation: |
    For 0 < p < 1, every graph and every real ε, take y_i(z) = (ε if z_i = 1 else −ε) ·
    T_i(T_i − 1)/2, with T_i the number of treated neighbors of i. Then
    GATE − E DN = (1/n) Σ_i ((1−p)² + p²) · (d_i(d_i−1)/2) · ε.
    That this outcome satisfies interference and |Delta| <= |eps| is proved in untagged lemmas, not stated here.
    This is one entry of the tables, as a lower bound in ε.
- alias: tables_1_2_dn_bias_smooth
  label: "Tables 1 and 2"
  grade: weaker
  back_translation: |
    For 0 < p < 1, every graph, every real δ and every L ≥ 0 there is y with Interference(y) and
    Assumption 2 with (δ, L) such that
    GATE − E DN = (1/n) Σ_i ((1−p)² + p²) · (d_i(d_i−1)/2) · L δ².
    This is one entry of the tables, the lower bound for the unit-level DN bias.
- alias: tables_1_2_dn_cluster_bias_zero
  label: "Tables 1 and 2"
  grade: side result
  back_translation: |
    For 0 < p < 1, a graph, a clustering with |NC_i| ≤ 1 for every i, and any y with Interference(y):
    E DNC = GATE. No smoothness is assumed.
- alias: tables_1_2_dm_counterexample
  label: "Tables 1 and 2"
  grade: counterexample
  back_translation: |
    For n ≥ 1, on the complete graph on n units with y_i(z) = Π_{j≠i} (2z_j − 1): Interference(y) holds,
    |y_i| ≤ 1, and at p = 1/2 Var(DM) = 4, where DM(z) = (1/n) Σ_i η(z_i) y_i(z).
- alias: tables_1_2_ht_counterexample
  label: "Tables 1 and 2"
  grade: counterexample
  back_translation: |
    For n ≥ 1, on the complete graph on n units (degree n − 1) with y ≡ 1 and p = 1/2, the
    Horvitz–Thompson estimator with products over {i} ∪ N_i has variance 2^(n+1).
- alias: tables_1_2_dm
  label: "Tables 1 and 2"
  grade: repair
  back_translation: |
    For 0 < p < 1, every graph, y with Interference(y), natural d with d_i ≤ d, and |y_i(z)| ≤ Y:
    Var(DM) ≤ (d+1)² · Y²/(|U| p(1−p)), with DM(z) = (1/|U|) Σ_i η(z_i) y_i(z).
- alias: tables_1_2_ht
  label: "Tables 1 and 2"
  grade: repair
  back_translation: |
    Same hypotheses as tables_1_2_dm, for the Horvitz–Thompson estimator with products over {i} ∪ N_i:
    Var(HT) ≤ (d+1)² (p^{−(d+1)} + (1−p)^{−(d+1)}) Y²/|U|.
- alias: tables_1_2_dm_cluster
  label: "Tables 1 and 2"
  grade: repair
  back_translation: |
    Under the hypotheses of thm_4, for (1/|U|) Σ_i η(Z_{c(i)}) y_i(z(Z)):
    variance ≤ (d+1) (1/(p(1−p))) Y² · n/|U|.
- alias: tables_1_2_ht_cluster
  label: "Tables 1 and 2"
  grade: repair
  back_translation: |
    Under the hypotheses of thm_4, for the Horvitz–Thompson estimator with products over the clusters
    {c(i)} ∪ NC_i: variance ≤ (d+1) (p^{−(d+1)} + (1−p)^{−(d+1)}) Y² · n/|U|.
- alias: sec_5_dm_variance_counterexample
  label: "§5 DM variance bound"
  grade: counterexample
  back_translation: |
    On the complete graph on 3 units (the ring with d = 2) with y_i(z) = Π_{j≠i} (2z_j − 1):
    Interference(y) holds, |y_i| ≤ 1, and at p = 1/2, 1²/(3 · p(1−p)) < Var(DM).
- alias: sec_5_dm_variance
  label: "§5 DM variance bound"
  grade: repair
  back_translation: |
    For 0 < p < 1, every graph, y with Interference(y), natural d with d_i ≤ d, and |y_i(z)| ≤ Y:
    Var(DM) ≤ (d+1)² · Y²/(|U| p(1−p)), with DM(z) = (1/|U|) Σ_i η(z_i) y_i(z).
```

## Proof sketches

```yaml
- label: "Eq. DN-assignment-view"
  sketch: |
    `dn_eq_dnNbr` expands both forms into the sum of the own-outcome terms `ηᵢ Yᵢ` and a double sum
    over ordered neighbor pairs. `sum_nbr_swap`, which uses the symmetry of the graph, exchanges
    the two indices in one double sum and so matches it with the other. The identity is pointwise in
    the assignment. On a directed graph the exchange also turns in-neighbors into out-neighbors.
- label: "Eq. DN-equal-probability"
  sketch: |
    At `p = 1/2` every `ξ` equals 1 (`xi_half`), so `dn_half_eq_ht_add_htAIE` matches the own terms with
    Causalean's `htEst` and the neighbor terms, after `sum_nbr_swap`, with `htAIE`. Together these are the
    displayed sum over `Nᵢ ∪ {i}`.
- label: "Eq. basic-property"
  sketch: |
    Each moment is the two-point average `p h(1) + (1 − p) h(0)` (`coinMean`), evaluated by unfolding `η`
    and `ξ` and clearing denominators.
- label: "§3.3 first-order expansion"
  sketch: |
    `E_dnWeight_mul` splits one unit's weight into the own term and one term per neighbor. The own
    term gives `E f¹ − E f⁰` (`E_eta_mul`); for a neighbor term it first conditions on the own coin
    (`E_bool_mul`), which leaves the factors `1 − p` and `p`, and then applies `E_eta_mul` to the
    neighbor's coin, using that the graph has no self-loops. `E_dn` averages over units, with no
    interference assumption, and `E_fd_eq_margEffect` identifies the expected finite difference with
    the upstream `margEffect`.
- label: "HT estimator"
  sketch: |
    `E_prod_ipw_mul` shows by induction on the block that the product of inverse-propensity
    indicators turns `E[⋯ X]` into `E[X]` with the block set to its target, and `E_htEstS` applies
    it to both products. For the printed sets `Nᵢ` the unit's own coin stays random: with
    `yᵢ = zᵢ` the two terms have the same expectation and cancel, while the ATE is 1
    (`htPrinted_counterexample`). With `Nᵢ ∪ {i}` neighborhood interference makes each term the
    global treatment or global control outcome (`htClosed_unbiased`).
- label: "Theorem 1"
  sketch: |
    Instead of the paper's mean-value form of the remainder, `taylorRem_insert` adds one coordinate
    to the block at a time and shows that the remainder gains `(b − p)² ∑ E[Δⱼₖ g]`; induction
    gives `abs_taylorRem_le`. `dn_bias_eq` writes the bias as the average difference of the two
    remainders, from `E_dn` and interference. `dn_bias_le` bounds each by
    `(b − p)² C(dᵢ, 2) εᵢ`, and `dn_bias_le_d_sq` uses `(1 − p)² + p² ≤ 1` to reach `d²ε`.
- label: "Multiplicative outcome model"
  sketch: |
    `multG_mixedPartialLe` computes the partials of `g(x) = c₀ ∏ (1 + bₗ xₗ)`, which is affine in each
    coordinate, and bounds the remaining product by `(1 + δc/d)^d ≤ e^{δc}`. `sdiff_multModel` and
    `multModel_eps_le` do the same for second differences. For the counterexample, two neighbors with unit
    coefficients give a second difference of `δ²/4`; by `abs_mixed_diff_le` it is at most `Lδ²`, so
    `L ≥ 1/4` for every `δ`, which contradicts `L ≤ Kδ²` for small `δ`.
- label: "Corollary 1"
  sketch: |
    `abs_mixed_diff_le` applies the mean value inequality twice: along coordinate `j` it bounds the change
    of the partial in `k` by `Lδ`, and along coordinate `k` it then bounds the second difference of `g` by
    `Lδ²`. The paper integrates the mixed partial instead, which needs it to be integrable.
    `SmoothInterference.sdiff_le` transfers the bound to `fᵢᵇ(z) = gᵢᵇ(δz)`, and `dn_bias_le_d_sq`
    (Theorem 1) with `ε = Lδ²` finishes.
- label: "Theorem 2"
  sketch: |
    Unit `i`'s term depends only on the coins of its closed neighborhood, which has at most `d + 1`
    elements, and each coin lies in at most `d + 1` closed neighborhoods. `var_avg_le_of_sets` then bounds
    the variance by `(d + 1)² V/N` with `V` a bound on the second moment of a term, using that terms on
    disjoint coins are uncorrelated and `Var_sum_le_sum_card_mul_Var`. By Cauchy–Schwarz and the moments of
    `η` and `ξ`, `V = (d + 1)² q² Y²` (`E_sq_dn_le`), which gives `var_dn_le_sq`; `var_dn_le` is an earlier
    version with a sup bound on the terms. The appendix instead bounds the covariances case by case and
    keeps a finer dependence on `p`. `cov_adjacent_counterexample` shows on one edge that the main-text
    sketch's condition, no shared neighbor, does not give zero covariance.
- label: "Lemma 1"
  sketch: |
    `blockDiff_insert` splits the second difference of the blocks `insert a A` and `B` into that of
    `{a}` and `B` plus that of `A` and `B`. Induction on one block, the symmetry `blockDiff_comm`,
    and induction on the other reduce it to single pairs, where it is `Δⱼₖ`
    (`blockDiff_singleton`). This gives `abs_blockDiff_le` with pair weights and in absolute value;
    the paper inducts jointly on the two block sizes.
    `abs_blockDiff_condOut_le` applies it to the neighbors of `i` in two clusters, with the pairwise bound
    `Lδ²` from Assumption 2 (`SmoothInterference.sdiff_le`).
- label: "§4 definition of N_i^C"
  sketch: |
    Take two adjacent units in one cluster with `yᵢ = zᵢ`. With the main-text set, which contains the own
    cluster, the weight `η + ξη` multiplies the same coin twice and equals `1/p²` when treated, so the
    expectation is `1/p` although the ATE is 1 (`dnCluster_mainText_bias`). With the appendix's set, which
    excludes the own cluster, `dnCluster_bias_le_cut_sq` at `ε = 0` gives zero bias whenever the second
    differences vanish (`dnCluster_unbiased_of_sdiff_eq_zero`).
- label: "Theorem 3"
  sketch: |
    `E_dnCluster` applies `E_dnWeight_mul` to the cluster coins, so `dnCluster_bias_eq` writes the
    bias as a difference of first-order remainders over the neighboring clusters. `lift_update3`
    turns a cluster second difference into a block second difference of `yᵢ`, and
    `abs_blockDiff_le`, with weight `εᵢ` on pairs of neighbors of `i` and zero elsewhere, bounds it
    by `mᵢ(c) mᵢ(c') εᵢ` (`abs_sdiff_clusOut_le`). `abs_taylorRem_le` then gives
    `dnCluster_bias_le`, and `pairBound_prod_le` with `sum_nbrMass` gives the cut-degree form
    `dnCluster_bias_le_cut_sq`.
    `dnCluster_bias_le_smooth` takes `εᵢ = Lδ²` from Assumption 2 (`SmoothInterference.sdiff_le`).
- label: "Theorem 4"
  sketch: |
    On the hub graph with `Y ≡ 1` and `p = 1/2` every `ξ` is 1, and collecting the coefficient of each
    cluster's coin turns the estimator into `η_H + (1/m) ∑ η_l`. `var_sum_eta` gives the variance
    `4 + 4/m`, and `m` large refutes any constant, because `d_C = 1` while every unit sees the hub cluster.
    The repair applies `var_avg_le_of_sets` to the cluster coins: a term depends on at most `d_C + 1`
    clusters, each cluster enters at most `n` terms, and one term has second moment at most
    `(d_C + 1)² q² Y²` (`E_sq_dn_le`).
- label: "Tables 1 and 2"
  sketch: |
    The DN bias entry: the outcome `±ε C(Tᵢ, 2)`, with `Tᵢ` the number of treated neighbors, has constant
    second differences `±ε`, so `taylorRem_eq_of_sdiff_const` makes both remainders exact
    (`dn_bias_tight`); at `ε = Lδ²` it satisfies Assumption 2 (`tightOutcome_smooth`). The DM entry fails on
    the complete graph, where with `yᵢ = ∏_{j ≠ i} sⱼ` every term equals `2 ∏ sⱼ`, which has mean 0 and square
    4. The HT entry fails there with `Y ≡ 1`, where every term is the same difference of two products with
    disjoint supports, so the variance is `2ⁿ + 2ⁿ`. The repaired bounds all come from `var_avg_le_of_sets`
    with the second moments `E_sq_dm_le` and `E_sq_ht_le`. With at most one cluster neighbor per unit no
    pair of clusters enters the remainder, so the cluster DN bias is 0.
- label: "§5 DM variance bound"
  sketch: |
    On three mutually adjacent units with `yᵢ` the product of the other two signs, each term of DM is
    `2 s₁s₂s₃`, so the terms are perfectly correlated and the variance is 4, against `4/3`
    (`var_dm_complete`). The printed bound treats the terms as uncorrelated. `var_dm_le` allows for the
    dependence: a term depends on at most `d + 1` coins, each coin enters at most `d + 1` terms, and a term
    has second moment at most `qY²`.
```

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Theorem 4 | corrected | major | The bound is false: equal clusters with `d_C = 1` and constant outcomes give a variance of `4 + 4/m` against a bound of order `1/m`. A reader would conclude that many clusters make the variance small when one cluster can dominate it. |
| HT estimator | corrected | major | The printed estimator (products over `Nᵢ`) is biased: with `yᵢ = zᵢ` its expectation is `0` and the ATE is `1`. Table 1's "bias 0" holds only for the repaired estimator, so a reader who implements the printed formula gets a biased estimate. |
| Multiplicative outcome model | corrected | moderate | The claim `L = O(δ²)` is false in the `g(x)` parameterization (`L = O(1/d²)`, `ε = O(δ²/d²)`). The conclusion that the bias bound does not grow with the degree survives, and is stronger. |
| §4 definition of `N_i^C` | corrected | moderate | The main text and the appendix define `N_i^C` differently, and the main-text version is biased even without interference (`dnCluster_mainText_bias`). The appendix settles it, and Theorem 3 holds with its version. |
| Tables 1 and 2 | corrected | moderate | The DM and HT variance entries lack a degree factor and the cluster variance entries a cluster-size condition. The upper bounds are repaired; the comparison of DN's second-order bias with DM and HT survives at the unit level. |
| Theorem 2 | partialProof | minor | The main-text sketch's zero-covariance claim is false, and the appendix has constant slips; the theorem and its order hold for `d ≥ 1`. Lean has a cruder dependence on `p`. |
| §5 DM variance bound | corrected | minor | The bound lacks a degree factor, which is logarithmic in the paper's regime. |
| §2.1 interference graph | notFormalized | minor | "Generalize immediately" to directed graphs needs weights on out-neighbors and a bound on the out-degree. |
| §6 experiments | notFormalized | minor | The second difference of the outcome model is misstated. The simulations do not depend on it. |
| Low-order polynomial model | notFormalized | nit | Missing absolute values and a `≤`/`=` slip in `S_i^k`. |
| Lemma 1 | asStated | nit | Stated one-sided; the induction works in absolute value, which is what Lean proves and Theorem 3 uses. |
| Theorem 1, Theorem 3 | asStated | remark | Not errors: Theorem 1 is loose by a factor of at least 2 (finding 5), Theorem 3 has a sharper constant. |
