# Proof check: Zigler & Papadogeorgou, "Bipartite causal inference with interference" (arXiv:1807.08660)

Lean: `ExperimentLib/Papers/ZiglerPapadogeorgou/` (namespace `ExperimentLib.ZP`).
Sorry-free; every tagged alias uses only `propext`, `Classical.choice`, and `Quot.sound` (see
Verification). The modules are built by the
`ExperimentLib.Papers.ZiglerPapadogeorgou.+` glob in `lakefile.toml`;
`ExperimentLib.lean` does not import them. `Paper.lean` indexes the results by the paper's
numbering (`Paper.eq_6`, `Paper.sec_5_2_unbiased`, `Paper.eq_13_counterexample`, ...). Python
mirror: `tests/test_exact_zigler_papadogeorgou.py` (exact `Fraction` enumeration).

Every finding is about arXiv v1, the only arXiv version read. The published version (Statistical
Science 2021) was not read, so nothing here says whether it keeps or fixes these points.

Source: arXiv v1, LaTeX source
(`~/data/experiment-lib/papers/1807.08660/tex/Bipartite_Interference_Draft.tex`; macros in
`commands-book.tex`). Licence: arXiv non-exclusive distribution licence (verified on the arXiv abs page:
arxiv.org/licenses/nonexclusive-distrib/1.0). The paper is largely
conceptual. It numbers its displayed equations (1)–(16) and two assumptions (Assumption 1,
positivity; Assumption 2, ignorability), and states no numbered theorems. Structured SUTVA (§3.2)
and the unbiasedness claim of §5.2 are unnumbered. The text after `\end{document}` (draft
`𝒫`-indexed definitions, grant text, interference functions `g`) is dead and was ignored.

Read from: LaTeX source. The 2026-12-24 backfill read the LaTeX source on that date. The original check
also records reading the LaTeX source (the "Source:" paragraph above); it records no date for it. The
super-population assumptions and theorems that l. 321 cites were read in the LaTeX source of the
cited paper (Papadogeorgou, Mealli, and Zigler, arXiv:1711.01280,
`~/data/experiment-lib/papers/1711.01280/src/main.tex`) on the same date. The figure values in
findings 6 and 7 were read from the vector paths of `results3.pdf` in the source, with the α axis
calibrated on its printed tick labels.

## Summary

The mathematics is linear and mostly right as stated. The §5.2 claim that the cluster IPTW
estimator is unbiased when the propensity score is known holds, and more broadly than stated: for
any interference sets (with the propensity of `A_{T_j}`), with positivity needed only where the
weights are nonzero, and with any dependence between clusters. Under ignorability and positivity it
also identifies the super-population mean on a finite joint law. The paper asserts this with
citations and gives no proof.

The §5.2 asymptotic claims with a known propensity (l. 294 and l. 321: eq. (16) is consistent and
asymptotically normal as `K → ∞`) also hold, in two forms:

- **Super-population.** Line 321 invokes "superpopulation (of clusters) versions" of Assumptions 1
  and 2 as stated in Papadogeorgou et al. 2017 (arXiv:1711.01280). There the clusters are iid,
  treatment is ignorable, the propensity is above some `ρ > 0`, and the theorem also assumes a
  bounded outcome. Under those assumptions, for covariates and potential outcomes in any measurable
  spaces (continuous covariates included) and countably many size classes, eq. (16) is strongly
  consistent for `E[Ȳ^k(A_{i*} = a, α)]` and `√K(Ŷ − E[Ȳ^k]) → N(0, Var Ŷ^k)`
  (`GeneralSuper.consistent`, `GeneralSuper.asymp_normal`), and the same holds for the contrasts
  (13)–(14). On finitely many cluster types the printed Assumptions 1 and 2 are enough, with no
  floor (`ae_tendsto_clusterIPW`, `clusterIPW_asymp_normal`).
- **Design-based.** For a fixed population of `K` clusters with independent assignment across
  clusters, a known cluster propensity at least `ρ > 0` and bounded outcomes, the standardized
  eq. (16) is within `rinottErr(1, K, (2B/ρ)/(K√Var Ŷ))` of `N(0, 1)` in Kolmogorov distance, for
  every `K`. Under `Var Ŷ ≥ c/K` this is `O(1/√K)`, which gives the CLT uniformly over
  populations.

With an estimated parametric propensity score (l. 321) the claim is proved only in part
(`partialProof`): the general statement for a correctly specified parametric model is not proved.
In general (`EstimatedPropensity.lean`), stacking `θ = (β, τ)` with the score `ψ = (s_β, g_β − τ)`
gives `√K(τ̂ − τ₀) → N(0, v M vᵀ)`, `v` the `τ`-row of `V⁻¹`, `V = E ∂ψ`, `M = E ψψᵀ` (the
sandwich), given Causalean's regularity and two assumed inputs, consistency of `θ̂` and an
`o_p(K^{-1/2})` estimating-equation residual. Two instances, both with one interventional unit per
cluster, discharge every hypothesis:

- **Saturated logistic model** (`EstimatedSaturated.lean`): one parameter per size class and
  covariate value, so the propensity may depend on the covariates. On finitely many cluster types,
  when every cell has both treatments possible, this model is correctly specified (`sat_spec`).
  Under ignorability, with every size class possible and both treatments possible at every
  covariate value, eq. (16) with the estimated propensity score is consistent and
  `√K`-asymptotically normal for the super-population estimand, with limiting variance `Var g − ∑_c
  Ḡ_c²/(q_c p_c(1 − p_c)) ≤ Var g`. These hypotheses imply Assumption 1 (`positivity_of`) but are
  stronger than it: every covariate value must have positive mass and every size class must be
  possible, so covariate values of zero mass are excluded. (Review, 2026-12-10.)
- **Intercept-only logistic model** (`EstimatedPropensity.lean`): the same propensity for every
  cluster, so correct specification means a constant true propensity and ignorability is
  trivial. Limiting variance `Var g − Ḡ²/(p̄(1 − p̄)) ≤ Var g`.

In both instances the estimated root is exact (`σ(β̂_c) = Ā_c`). The fitted parameter converges
almost surely, and the estimator of the estimand is proved consistent in probability. The variance
reduction (estimating the propensity score does not increase the asymptotic variance, the effect
discussed by Hirano, Imbens and Ridder 2003, Econometrica 71(4):1161–1189,
doi:10.1111/1468-0262.00442, and Lunceford and Davidian 2004, Statistics in Medicine
23(19):2937–2960, doi:10.1002/sim.1903; both verified on Crossref) is proved for these two
instances only, not for the general layer.

One moderate finding, two minor slips in §6, one sign nit, and two remarks:

1. **Eqs. (13) and (14) are different, cluster-averaged estimands (moderate, interpretive; Lean).**
   The paper defines its population average potential outcome as `Ȳ(A_{i*} = a, α) = K⁻¹ ∑_k Ȳ^k`
   (§5.1), and eq. (16) is unbiased for it by design. The per-zip-code effects (8)–(9) differ from
   (13)–(14) in general: `D̄E^*(α) = ∑_k (|M^k|/M) DE^{k*}(α)`. The defects are the text's claim
   that (8)–(9) "can be constructed from (11) and (12) as" (13)–(14), and §6's reading of the
   cluster-averaged estimate as "fewer hospitalizations on average per zip code". Both hold when
   cluster sizes are equal, or when the cluster effects are uncorrelated with cluster size, and
   fail otherwise (counterexamples for the direct and the indirect effect). An unbiased estimator
   of the per-zip-code (8) exists.
2. **§6 reads the indirect effect with the opposite sign to eq. (4) (minor; read from the source).**
   Eq. (4) is the mean at `α` minus the mean at `α'`. The text's "56.4 fewer" for a move from 10%
   to 45.8% is then `IE(0.1, 0.458) = 56.4`, but the figure plots `−56.4`. Under eq. (4) the plotted
   sign would mean 56.4 more.
3. **§6's significance claim contradicts its figure (minor; read from the source).** The direct
   effect is said to be significant "for all `α ≥ 0.1`". The plotted band contains zero from about
   `α = 0.42` up to the largest plotted `α`, 0.458.
4. **The sentence after eq. (1) has the arms reversed (nit; by inspection).**
5. **Assumption 1 as printed is weaker than what the asymptotics use (remark; Lean).** A propensity
   that is positive but not bounded away from zero allows an infinite variance. The claim at l. 321
   invokes the cited super-population assumption, which has a floor, so the claim itself stands.
6. **Remark on a prose gloss (remark; Lean).** §5.1 glosses `Ȳ^k(A_{i*} = a, α)` as the cluster
   average "when `p*` receives treatment `a` and all other `p_i` in the cluster receive allocation
   program `α`". Eq. (10) is a per-unit average with `p*_{i(j)}` depending on `j`, and the paper
   never claims a single allocation program. When a plant is key for one zip code and an ordinary
   member of another's interference set, no single allocation of the plants produces all the
   key-associated laws (Definition 6 of the 2025 follow-up).

The remaining notation slips are listed under Findings, which are numbered separately.

**Index tags.** `Paper.lean` tags eqs. (13) and (14) `corrected` with severity `moderate`: the
finding is interpretive, but §6 reads the cluster-averaged estimate as a per-zip-code effect, which
changes what a reader would conclude when cluster sizes vary. The known-propensity asymptotics are
`conditional` with severity `remark`: the general theorem assumes a bounded outcome, which the cited
theorem states and l. 321 does not mention. The estimated-propensity asymptotics are `partialProof`
with severity `remark`: only the saturated and intercept-only logistic models are proved, with one
plant per cluster and finitely many cluster types. Eq. (1) (arms reversed in the text) and eq. (12)
(dropped `α'`) are `asStated` with severity `nit`, the §5.1 gloss is `asStated` with severity
`remark`, and `§6 Data analysis` is `notFormalized` with severity `minor`.

## Paper outline

Statements are copied from `tex/Bipartite_Interference_Draft.tex` by line, or by sentence within a
line; comment lines and the text after `\end{document}` are left out. Macros are left as printed.
This block was added by the 2026-12-24 backfill, after the Lean existed.

```yaml
estimand: "Key-associated direct and indirect effects under partial interference, built from \\bar{Y}(A_{i^*}=a, \\alpha) = \\sum_k \\bar{Y}^k(A_{i^*}=a, \\alpha) / K; the individual, M-indexed and key-associated effects of eqs. (1)-(9) are also defined"
settings:
  definitions:
    random: "nothing; the averages weight counterfactual allocations by pi"
    fixed: "potential outcomes and the interference mapping"
    law: "the researcher-specified pi(s | A_i = a; alpha)"
    results: ["Potential outcomes", "Interference mapping", "§3.2 Structured SUTVA", "§3.2 Partial interference", "Cluster partial interference", "Figure 1", "§3.2 No interference (T = diag)", "§3.1", "Allocation strategy", "Key-associated unit", "§4.2 Outcome-indexed effects", "§4.3 Intervention-indexed effects", "§5.1 Cluster average gloss", "§6 Bernoulli allocation", "Equation (1)", "Equation (2)", "Equation (3)", "Equation (4)", "Equation (5)", "Equation (6)", "Equation (7)", "Equation (8)", "Equation (9)", "Equation (10)", "Equation (11)", "Equation (12)", "Equation (13)", "Equation (14)"]
  known-propensity:
    random: "the cluster treatment vectors (reading; the draft does not say)"
    fixed: "potential outcomes and covariates (reading)"
    law: "the known cluster propensity f(A^k | W^k, X^k)"
    results: ["Equation (15)", "Equation (16)", "§5.2 Unbiasedness", "Assumption 1"]
  superpopulation:
    random: "clusters, with their covariates, potential outcomes and treatments"
    fixed: "nothing stated"
    law: "iid clusters with ignorability, propensity above some rho > 0 and bounded outcomes (the cited paper, arXiv:1711.01280), with K to infinity"
    results: ["Assumption 2", "§5.2 Asymptotics, known propensity", "§5.2 Asymptotics, estimated propensity"]
  application:
    random: "observed treatments and outcomes of one data set"
    fixed: "473 power plants, 50 clusters"
    law: "observational data, fitted logistic propensity with a cluster random effect"
    results: ["§6 Data analysis"]
results:
  - label: "Potential outcomes"
    kind: "definition"
    source: "own"
    statement: |
      The defining feature of the bipartite structure is the presence of two distinct types of observational units.  First, define the set of {\it interventional units}, $\mathcal{P} = \{p_1, p_2, \ldots, p_P\}$ to be the available observational units upon which interventions either occur or not.  In the motivating example, $\mathcal{P}$ is a set of $P = 473$ power plants located across the U.S..  For each $p_i \in \mathcal{P}$, let  $A_i=1,0$ denote the presence, absence of an intervention at the $i^{th}$ interventional unit, for example, an indicator of whether a power plant installs a SnCR system.   Let $\bA = (A_1, A_2, \ldots, A_P)$ denote a vector of possible treatment assignments to each of the interventional units in $\mathcal{P}$, with $\ba \in \mathcal{A}(P)$ representing one vector of $2^P$ possible treatment allocations.
      Let $\mathcal{M} = \{m_1, m_2, \ldots, m_M\}$, denote a set of $M$ units of a second type, termed {\it outcome units}.
      Defining potential outcomes for the bipartite setting is notationally analogous to settings of one level of observational unit.  Let  $Y_j(\ba)$ denote the potential outcome that would be observed at outcome unit $m_j$ under treatment allocation $\ba$, for example, the number of CVD hospitalizations that would occur at the $j^{th}$ zip code under a specific allocation of SnCR systems on power plants.  In the most general setting, a unique $Y_j(\ba)$ is defined for every possible $\ba \in \mathcal{A}(P)$. The unique feature of these definitions in the bipartite setting is that $Y_j(\ba)$ are defined for $j=1,2,\ldots M$, but $\ba$ is a vector of length $P$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Interference mapping"
    kind: "definition"
    source: "own"
    statement: |
      For each outcome unit, let the {\it interference set} be the set of interventional units for which the presence or absence of the intervention may affect outcomes \citep{liu_inverse_2016}, a notion that will be made formal with a reformulated statement of SUTVA.  Let  $t_j^\top = (t_{j1}, t_{j2}, \ldots, t_{jP})$, where $t_{ji}= 1 (0)$ if $p_i$ is in the interference set for $m_j$.  Define the {\it interference mapping} as  $T = (t_1, t_2, \ldots, t_M)^\top$, where $T$ is a $M \times P$ matrix denoting the interference sets for all $m_j \in \mathcal{M}$.  This definition of $T$ essentially amounts to what is often considered as an ``adjacency matrix,'' even though the entries of $T$ in this case can encode more complex relationships between the $p_i, m_j$ than spatial adjacency.  For notational simplicity, we will let $p_i \in \intsetj$ denote all $i$ such that $t_{ji}=1$ and use this to refer to all interventional units in the interference set for a given $m_j$.  In the power plant example, the set of $p_i \in \intsetj$ can be thought of as the set of power plants that are ``upwind'' from the $j^{th}$ location, and we will refer to it as such. Similarly, we will let $m_j \in \intseti$ denote all $j$ such that $t_{ji}=1$ and use this to refer to all outcome units that contain $p_i$ in their interference set.  In the power plant example, this can be thought of as all locations that are ``downwind'' from the $i^{th}$ power plant.
    inherits: []
    depends_on: ["Potential outcomes"]
    readings: []
  - label: "§3.2 Structured SUTVA"
    kind: "assumption"
    source: "own"
    statement: |
      Let $\Aintsub$ denote the subvector of treatment assignments for the interventional units in the interference set for unit $m_j$, that is, the elements $A_i$ corresponding to $p_i \in \intsetj$.  Let $\Aintsubnoti$ be the treatment assignment subvector for interventional units {\it not} in the interference set for $m_j$. We reformulate the usual SUTVA as follows to formalize the meaning of the interference mapping:\\
      {\it Assumption:} Structured SUTVA: For a specified interference mapping, $T$:% and for any $\ba, \ba \in \mathcal{A}$:
      \begin{itemize}
      \item[(i)] $Y_j(\bA) = Y_j(\bA')$ for all $j$ if $\bA = \bA'$,
      \item[(ii)] $Y_j(\bA) = Y_j(\bA')$ for all $j$ when $\Aintsub = \bA'_{\{T_j=1\}}$ or equivalently, $Y_j(\Aintsub, \Aintsubnoti) = Y_j(\Aintsub)$
      \end{itemize}
      Part (ii) of structured SUTVA clarifies that potential outcomes for unit $m_j$ need only be considered in terms of the treatment assignment vector of the $p_i \in \intsetj$.  To simplify notation in the subsequent, we will use the subscript $(-i)$ denoting ``not $i$'' to implicitly refer to all interventional units in a given interference set except for $p_i$.  For example, $Y_j(A_i=a, A_{\noti} = \ba_{\noti})$ will refer to the potential outcome at $m_j$ if $p_i$ receives treatment $a$ and the remainder of interventional units in $\intsetj$, denoted with $\pnoti$, receive treatment vector $\ba_{\noti}$.
    inherits: ["Potential outcomes", "Interference mapping"]
    depends_on: []
    readings: []
  - label: "§3.2 Partial interference"
    kind: "assumption"
    source: "own"
    statement: |
      The structure depicted in Figure \ref{mapping}\subref{partial} corresponds to a bipartite version of the so-called {\it partial interference} assumption \citep{hudgens_toward_2008, sobel_what_2006}, where: 1) units are divided into non-overlapping clusters consisting of $\ge 1$ outcome unit and $\ge 1$ interventional unit; and 2) outcome-unit potential outcomes are allowed to depend only on the treatments assigned to interventional units within the same cluster.  Figure \ref{mapping}\subref{partial} corresponds to $T  = \left( \begin{smallmatrix} 1 & 1 & 0  \\ 1 & 1 & 0  \\ 0 & 0 & 1  \\ 0 & 0 & 1 \end{smallmatrix} \right)$, and this setting is generally defined by specifying $\intsetj$ as a $P$-vector with $i^{th}$ element equal to 1 for each of the $p_i$ in the same cluster, maintaining the feature that $\intsetj = T_{j'}$ when $m_j$ and $m_{j'}$ are in the same cluster and otherwise $\intsetj^\top T_{j'} = 0$.
    inherits: ["Interference mapping", "§3.2 Structured SUTVA"]
    depends_on: []
    readings: []
  - label: "Cluster partial interference"
    kind: "assumption"
    source: "own"
    statement: |
      Consider a partition of $\mathcal{P}$ into $K$ non-overlapping clusters of interventional units: $\{P^1, P^2, \ldots, P^K\}$, each of size $\pclustsize$.  For example, power plants could be clustered according to geographic proximity.   Consider a corresponding grouping of $\mathcal{M}$ into exactly $K$ non-overlapping clusters $\{M^1, M^2, \ldots, M^K\}$, where each $M^k$ consists of $\mclustsize$ outcome units that are linked in some fashion to the interventional units in $P^k$. For example, $M^k$ could consist of all of zip code locations within a certain distance of at least one of the power plants in $P^k$. Partial interference in this case assumes that potential outcomes at $m_j \in M^k$ depend only on the treatments assigned to  $p_i \in P^k$.  In the terminology of Section \ref{sec:InterferenceMappings}, this amounts to an interference mapping where $T$ has a block structure such that, for $k=1,2,\ldots,K$, $\intsetj$ is the same for all $m_j \in M^k$, with $t_{ji}=1$ for all $p_i \in P^k$ and $t_{ji}=0$ otherwise. Recall that this implies $\intsetj^\top  T_l = 0$ for all $m_j \in M^k, m_l \in M^{k'}$, denoting no common interventional units in the interference sets for two outcome units in different clusters. For simplicity, assume that for each $k=1,2,\ldots,K$, both $M^k$ and $P^k$ contain at least one unit of their respective type.
    inherits: ["§3.2 Structured SUTVA"]
    depends_on: ["§3.2 Partial interference"]
    readings: []
  - label: "Figure 1"
    kind: "result"
    source: "own"
    statement: |
      Several familiar settings can be formulated via $T$ and Structured SUTVA. To aid illustration, Figure \ref{mapping} schematically depicts three bipartite interference mappings for a simple setting with $M=4$ and $P=3$, where ovals surrounding units represent membership in interference sets.
      A setting where outcome units are clustered hierarchically such that each $m_j \in \mathcal{M}$ is subject to exactly one $A_i$ (e.g., students grouped within classrooms) and there is no interference is pictured in Figure \ref{mapping}\subref{SUTVA}. The mapping in this setting is $T  = \left( \begin{smallmatrix} 1 & 0 & 0  \\ 1 & 0 & 0  \\ 0 & 1 & 0  \\ 0 & 0 & 1 \end{smallmatrix} \right)$.  More generally, this type of setting corresponds to $\intsetj$ having exactly one element equal to 1, with every $\intsetj = T_{j'}$ when $m_j$ and $m_{j'}$ are in the same cluster and otherwise $\intsetj^\top T_{j'} = 0$.
      Figure \ref{mapping}\subref{partial} corresponds to $T  = \left( \begin{smallmatrix} 1 & 1 & 0  \\ 1 & 1 & 0  \\ 0 & 0 & 1  \\ 0 & 0 & 1 \end{smallmatrix} \right)$
      Figure \ref{mapping}\subref{general} depicts a more general interference structure that cannot be described by non-overlapping clusters as in the partial interference case, corresponding to $T  = \left( \begin{smallmatrix} 1 & 1 & 0  \\ 1 & 1 & 0  \\ 0 & 1 & 0  \\ 0 & 1 & 1 \end{smallmatrix} \right)$.  Using Figure \ref{mapping}\subref{general} as an example, the set of upwind power plants for unit $m_1$ is $T_1 = (1,1,0)$, and the set of downwind zip codes for unit $p_2$ is $T^\top_2 = (1,1,1,1)$.
    inherits: []
    depends_on: ["Interference mapping", "§3.2 Partial interference"]
    readings: []
  - label: "§3.2 No interference (T = diag)"
    kind: "result"
    source: "own"
    statement: |
      Note that formulation of interference mappings in the standard single-unit setting could proceed analogously, but with $T$ as $M \times M$ (or $P \times P$),  This would include the most standard setting of no interference, corresponding to $T = diag\{1\}_{M\times M}$.
    inherits: ["§3.2 Structured SUTVA"]
    depends_on: ["Interference mapping"]
    readings: []
  - label: "§3.1"
    kind: "definition"
    source: "own"
    statement: |
      In many circumstances, the bipartite structure of the data can be simplified by projecting onto the space of one type of observational unit.  Projecting to the space of $\mathcal{M}$ could follow from linking each $m_j \in \mathcal{M}$ to exactly one $p_i \in \mathcal{P}$ by, for example, assuming that each $m_j$ adopts the treatment status of the closest $p_i$.  Such a reduction would extend the definition of the treatment (originally defined on $\mathcal{P}$) to the level of $\mathcal{M}$, and subsequent development could proceed as though $\mathcal{M}$ were the only observational units.  A similar projection to the space of $\mathcal{P}$ could follow by aggregating measures originally defined at the level of $\mathcal{M}$.  For example, one could consider the CVD hospitalizations among all zip codes within a certain distance of each $p_i \in \mathcal{P}$, and proceed as though $\mathcal{P}$ were the only observational units \citep{papadogeorgou_adjusting_2018, papadogeorgou_causal_2017, kim_bayesian_2017}.  Such simplifications might be appropriate in settings for which it is self-evident which single interventional unit corresponds to a given outcome unit, such as in settings where observations are hierarchically clustered (e.g., students within classrooms).
      Other simplifications to the bipartite structure could follow from changing the definition of the intervention (and the subsequent question of interest).  For example, the intervention could be re-defined to pertain to each $m_j$ as some function of the interventions on $\mathcal{P}$. One such possibility in the power plant example would be defining a zip-code level treatment as a function of the treatment statuses of several power plants, such as the proportion of upwind power plants that installed a SnCR system.  This would be similar to a so-called ``exposure mapping,'' \citep{aronow_estimating_2017} which in this case would transform the goal of estimating causal effects of the intervention inherently defined at the level of $\mathcal{P}$ to estimating effects of the new re-defined treatment at the level of $\mathcal{M}$, which may not correspond to any practicable intervention.
      The development herein is designed to formulate causal estimands when no such simplification is appropriate, as in the power plant example where assigning each zip code to one power plant (or vice versa) would be too simplistic in light of the realities of air pollution transport and interest lies in the effects of specific interventions on individual power plants.
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (1)"
    kind: "definition"
    source: "own"
    statement: |
      In principal, causal effects can be defined as comparisons between $Y_j(\ba), Y_j(\ba')$ for any two $\{\ba, \ba'\} \in \mathcal{A}(P)$, that is, any two intervention allocations in the space of possible allocations. As a starting point for development, denote the most primitive individual-level causal effects as:
      \begin{equation}
       Y_j(A_i=a, \bA_{\noti}=\ba_{\noti}) - Y_j(A_i=a', \bA_{\noti} = \ba'_{\noti}), \label{ind_ce}
      \end{equation}
      which denotes the causal effect on outcome unit $m_j$ of treatment allocation $\ba$ with $a_i=a$ {\it versus} treatment allocation $\ba'$ with $a'_i = a'$.  A key feature of the bipartite setting highlighted in (\ref{ind_ce}) is the natural definition of individual effect for every $(p_i,m_j)$ pair for $m_j \in \mathcal{M}$ and $p_i \in \mathcal{P}$.  For example, setting $a=0, a'=1$, and $\ba_{\noti} = \ba'_{\noti}$ in (\ref{ind_ce}) yields a quantity akin to a ``direct'' effect on outcome unit $m_j$ of treating (vs. not treating) interventional unit $p_i$ while holding the treatment status of all other $\pnoti$ fixed at $\ba_{\noti}$. $P$ such ``direct'' effects could be defined for outcome unit $m_j$.
    inherits: ["§3.2 Structured SUTVA"]
    depends_on: ["Potential outcomes", "Interference mapping"]
    readings:
      - choice: "for which pairs (p_i, m_j) the effect is defined"
        reading: "eq. (1) is used for p_i in T_j; off T_j a change of A_i alone has zero effect"
        evidence: "Structured SUTVA; the text says every (p_i, m_j) pair, while eq. (2) conditions on p_i in T_j"
      - choice: "which arm is a in the direct-effect example"
        reading: "a = 1, a' = 0"
        evidence: "eq. (1) is Y_j(a) - Y_j(a') and the text calls the example 'treating (vs. not treating)', but prints a=0, a'=1"
  - label: "Allocation strategy"
    kind: "definition"
    source: "own"
    statement: |
      We extend this convention and define $\alpha$ to denote a counterfactual treatment allocation strategy where the propensity of interventional units in an interference set to receive treatment $A_i=1$ is set to $\alpha$.  In the bipartite setting, we refer to the definition of $\alpha$ as ``$\mathcal{M}$-centric'' in that it refers to the allocation to all units in the interference set for a particular $m_j$, for example, all power plants ``upwind'' from a specific zip code.  The set of possible treatment allocations adhering to $\alpha$ is denoted with $ \mathcal{A}(\setsizej)$, where $\setsizej$ denotes the number of interventional units in the interference set for $m_j$.
    inherits: ["Interference mapping"]
    depends_on: []
    readings:
      - choice: "what 'allocations adhering to alpha' restricts"
        reading: "pi(s | A_i = a; alpha) is any conditional law on the other units of T_j"
        evidence: "line 194 says pi is specified by the researcher, for example independent Bernoulli or covariate-dependent"
  - label: "Equation (2)"
    kind: "definition"
    source: "own"
    statement: |
      In the bipartite setting, individual average potential outcomes that average over all treatment allocations fixing $A_i=a$ for a $p_i \in \intsetj$ and having treatment propensity of the interference set fixed to $\alpha$ are defined as:
      \begin{equation}
      \bar{Y}_j(A_i=a, \alpha) = \sum_{s \in \mathcal{A}(\setsizej -1)} Y_j(A_i=a, \bA_{\noti}=s)\pi(s|A_i=a; \alpha), \label{ind_avg_po}
      \end{equation}
      where $s \in \mathcal{A}(\setsizej -1)$ \} denotes the set of possible $\ba_{\noti}$ that, along with $a_i = a$, lie in $\mathcal{A}(\setsizej)$.  Here, $\pi(s|A_i=a;\alpha)$ denotes the probability of each such allocation, conditional on $A_i$ being fixed at $a$, which is specified by the researcher to, for example, represent independent Bernoulli allocation of treatments to units or realistic interventions dependent on covariates \citep{tchetgen_causal_2012, papadogeorgou_causal_2017}. Average potential outcomes of the form (\ref{ind_avg_po}) will be used to construct causal estimands of interest.
    inherits: ["§3.2 Structured SUTVA"]
    depends_on: ["Allocation strategy"]
    readings: []
  - label: "Equation (3)"
    kind: "definition"
    source: "own"
    statement: |
      Using (\ref{ind_avg_po}), we define a bipartite version of an individual-level ``direct effect,'' where ``direct'' is used to refer to the effect of treating (vs. not) a specific $p_i \in \intsetj$, while holding the treatment allocation strategy fixed at $\alpha$:
      \begin{equation}
      DE_{(i,j)}(\alpha) = \bar{Y}_j(A_i=1; \alpha) - \bar{Y}_j(A_i=0; \alpha) \label{ind_de}
      \end{equation}
    inherits: []
    depends_on: ["Equation (2)"]
    readings: []
  - label: "Equation (4)"
    kind: "definition"
    source: "own"
    statement: |
      Similarly, we define a bipartite version of an individual-level ``indirect effect,'' where ``indirect'' is used to refer to the effect of holding the treatment status of a specific $p_i$ fixed, while changing the allocation to other $\pnoti$:
      \begin{equation}
      IE_{(i,j)}^a(\alpha, \alpha') = \bar{Y}_j(A_i=a; \alpha) - \bar{Y}_j(A_i=a; \alpha') \label{ind_ie}
      \end{equation}
    inherits: []
    depends_on: ["Equation (2)"]
    readings: []
  - label: "Equation (5)"
    kind: "definition"
    source: "own"
    statement: |
      \begin{equation}
      \bar{Y}_j(a, \alpha) = \frac{1}{\setsizej} \sum_{i \in \intsetj} \bar{Y}_j(A_i=a, \alpha), \label{ind_avg_j}
      \end{equation}
      which are defined to represent the average potential outcome under $A_i=a$ and allocation program $\alpha$ across all interventional units in the interference set for $m_j$.
    inherits: []
    depends_on: ["Equation (2)"]
    readings: []
  - label: "Equation (6)"
    kind: "result"
    source: "own"
    statement: |
      Define the $\mathcal{M}$-indexed average direct effect as:
      \begin{equation}
      DE_j(\alpha) = \bar{Y}_j(1, \alpha) - \bar{Y}_j(0, \alpha) = \frac{1}{\setsizej} \sum_{i \in \intsetj}DE_{(i,j)}(\alpha) \label{de_j}
      \end{equation}
    inherits: []
    depends_on: ["Equation (3)", "Equation (5)"]
    readings: []
  - label: "Equation (7)"
    kind: "result"
    source: "own"
    statement: |
      Similarly, the $\mathcal{M}$-indexed indirect effect is defined as:
      \begin{equation}
      IE_j^a(\alpha, \alpha') = \bar{Y}_j(a, \alpha) - \bar{Y}_j(a, \alpha') = \frac{1}{\setsizej} \sum_{i \in \intsetj} IE^a_{(i,j)}(\alpha, \alpha') \label{ie_j}
      \end{equation}
    inherits: []
    depends_on: ["Equation (4)", "Equation (5)"]
    readings: []
  - label: "§4.2 Outcome-indexed effects"
    kind: "definition"
    source: "own"
    statement: |
      The population-average $\mathcal{M}$-indexed direct effect could be defined as $\bar{DE}_\mathcal{M} = \frac{1}{M}\sum DE_j(\alpha)$
      The population-average $\mathcal{M}$-indexed indirect effect could be defined as $\bar{IE}_\mathcal{M} = \frac{1}{M}\sum IE_j(\alpha)$
    inherits: []
    depends_on: ["Equation (6)", "Equation (7)"]
    readings:
      - choice: "the arguments of the indirect average"
        reading: "the average of IE_j^a(alpha, alpha') over j, keeping a and alpha'"
        evidence: "eq. (7) defines IE_j^a(alpha, alpha'); line 235 drops a and alpha'"
  - label: "§4.3 Intervention-indexed effects"
    kind: "definition"
    source: "own"
    statement: |
      The indexing of individual-level potential outcomes in (\ref{ind_avg_po}) (and their corresponding individual-level estimands in (\ref{ind_de}) and (\ref{ind_ie})) by both the outcome unit $j$ and interventional unit $i$ invites averaging potential outcomes over $p_i \in \intsetj$, as in the $\mathcal{M}$-indexed quantities in Section \ref{sec:Meffects}, or averaging potential outcomes over $m_j \in \intseti$, which might be referred to as ``$\mathcal{P}$-indexed'' quantities.  $\mathcal{P}$-indexed effects analogous to (\ref{ind_avg_j}), (\ref{de_j}), and (\ref{ie_j}) could be defined for a particular $p_i$ based on averaging potential outcomes over $m_j \in \intseti$ representing, for example, the average impact of a treatment decision at a particular power plant, averaged across all downwind zip codes.  A main complication with such quantities under the present framework relates to $\alpha$ which, recall, is inherently $\mathcal{M}$-centric in that it refers to the allocation of treatments to interventional units in the interference set for $m_j$, $p_i \in \intsetj$.  Thus, while calculating $\mathcal{M}$-centric average potential outcomes involves fixing $\alpha$ to a single interference set ($\intsetj$),  calculating a $\mathcal{P}$-indexed average potential outcome would correspond to averaging over potential outcomes under multiple different treatment allocations pertaining to the interference sets of each $m_j \in \intseti$, i.e., to fixing the treatment allocation of interventions to all $p_i \in \intsetj$ for all $m_j \in \intseti$.  For example, one could define a $\mathcal{P}$-indexed direct effect analogous to (\ref{de_j}) to characterize how installing an SnCR system at power plant $p_i$ affects hospitalization outcomes, on average across all downwind zip codes, with each downwind zip code having propensity of SnCR installation among its respective upwind plants fixed to $\alpha$.  Such $\mathcal{P}$-indexed effects, while potentially of interest and an important topic for future work, are not pursued here in favor of exploration of a subset of $\mathcal{M}$-indexed effects for which estimators can be derived from existing work.
    inherits: ["Interference mapping", "Allocation strategy"]
    depends_on: ["Equation (5)", "Equation (6)", "Equation (7)"]
    readings: []
  - label: "Key-associated unit"
    kind: "definition"
    source: "own"
    statement: |
      The fundamental feature that individual-level causal effects can be naturally defined for every $(p_i,m_j)$ pair in the bipartite setting may be simplified in settings where each outcome unit can be associated with a single $p_i \in \intsetj$ at which intervening is of particular interest.  Denote such an interventional unit with $\pstar$, defined for every $m_j \in \mathcal{P}$. We will refer to $\pstar$ as the ``key associated'' interventional unit for outcome unit $m_j$.  In practice, criteria for determining the relevant $\pstar$ for every $m_j \in \mathcal{M}$ will undoubtedly vary, but examples in the power plant setting include the closest or largest power plant located upwind from a given location. When indexing other quantities defined for $\pstar$, we will simplify notation and use the subscript $i^*$.  For example, $A_{i^*}$ will be used to denote the treatment assignment of $\pstar$.
    inherits: ["Interference mapping"]
    depends_on: []
    readings:
      - choice: "the set over which p* is defined"
        reading: "one p*_{i(j)} in T_j for every m_j in M"
        evidence: "line 241 prints 'for every m_j in P' and two sentences later 'for every m_j in M'"
  - label: "Equation (8)"
    kind: "definition"
    source: "own"
    statement: |
      Population-average analogs of these effects can be defined as:
      \begin{eqnarray}
      \bar{DE}^*(\alpha) = \frac{1}{M} \sum_{j=1}^M DE_{(i^*, j)}(\alpha) \label{de*} \\
    inherits: []
    depends_on: ["Key-associated unit", "Equation (3)"]
    readings: []
  - label: "Equation (9)"
    kind: "definition"
    source: "own"
    statement: |
      Population-average analogs of these effects can be defined as:
      \begin{eqnarray}
      \bar{IE}^{*a}(\alpha, \alpha') = \frac{1}{M} \sum_{j=1}^M IE^a_{(i^*, j)}(\alpha, \alpha') \label{ie*}.
      \end{eqnarray}
    inherits: []
    depends_on: ["Key-associated unit", "Equation (4)"]
    readings: []
  - label: "Equation (10)"
    kind: "definition"
    source: "own"
    statement: |
      Specifically, based on (\ref{ind_avg_po}) we define cluster-level average potential outcomes of the form:
      \begin{equation}
      \bar{Y}^k(A_{i^*} = a, \alpha) = \frac{1}{\mclustsize} \sum_{j \in M^k} \bar{Y}_j(A_{i^*}=a, \alpha) \label{cluster_avg_po}
      \end{equation}
      to denote the cluster-level average potential outcome when $\pstar$ receives treatment $a$ and all other $p_i$ in the cluster receive allocation program $\alpha$, averaged over all outcome units in the cluster. Population average potential outcomes can be subsequently defined with $\bar{Y}(A_{i^*}=a, \alpha) = \sum_{k} \bar{Y}^k(A_{i^*}=a, \alpha) / K$.
    inherits: ["Cluster partial interference"]
    depends_on: ["Key-associated unit", "Equation (2)"]
    readings: []
  - label: "§5.1 Cluster average gloss"
    kind: "definition"
    source: "own"
    statement: |
      to denote the cluster-level average potential outcome when $\pstar$ receives treatment $a$ and all other $p_i$ in the cluster receive allocation program $\alpha$, averaged over all outcome units in the cluster.
    inherits: []
    depends_on: ["Equation (10)"]
    readings:
      - choice: "whether 'p* receives a and all other p_i receive alpha' is one cluster policy"
        reading: "a per-unit average, with p*_{i(j)} depending on j"
        evidence: "eq. (10) averages key-associated quantities unit by unit"
  - label: "Equation (11)"
    kind: "result"
    source: "own"
    statement: |
      Formulation of cluster-average potential outcomes leads to the following expressions for cluster-level average direct and indirect effects:
      \begin{eqnarray}
      DE^{k*}(\alpha) = \bar{Y}^k(A_{i^*} = 1, \alpha) - \bar{Y}^k(A_{i^*} = 0, \alpha) = \frac{1}{\mclustsize}\sum_{j \in M^k} DE_{(i^*,j)}(\alpha) \label{de_k*} \\
    inherits: ["Cluster partial interference"]
    depends_on: ["Equation (3)", "Equation (10)"]
    readings: []
  - label: "Equation (12)"
    kind: "result"
    source: "own"
    statement: |
      Formulation of cluster-average potential outcomes leads to the following expressions for cluster-level average direct and indirect effects:
      \begin{eqnarray}
      IE^{k*a}(\alpha, \alpha') = \bar{Y}^k(A_{i^*} = a, \alpha) - \bar{Y}^k(A_{i^*} = a, \alpha') = \frac{1}{\mclustsize}\sum_{j \in M^k} IE^a_{(i^*,j)}(\alpha) \label{ie_k*}
      \end{eqnarray}
    inherits: ["Cluster partial interference"]
    depends_on: ["Equation (4)", "Equation (10)"]
    readings:
      - choice: "the right side omits alpha'"
        reading: "IE^a_{(i*,j)}(alpha, alpha')"
        evidence: "the left side and eq. (4) carry alpha'"
  - label: "Equation (13)"
    kind: "result"
    source: "own"
    statement: |
      Population-level effects defined in (\ref{de*}) and (\ref{ie*}) can be constructed from (\ref{de_k*}) and (\ref{ie_k*}) as
      \begin{align}
      DE^*(\alpha) = & \frac{1}{K} \sum_kDE^{k*}(\alpha), \text{ and } \label{de^*} \\
      \end{align}
    inherits: ["Cluster partial interference"]
    depends_on: ["Equation (8)", "Equation (11)"]
    readings: []
  - label: "Equation (14)"
    kind: "result"
    source: "own"
    statement: |
      Population-level effects defined in (\ref{de*}) and (\ref{ie*}) can be constructed from (\ref{de_k*}) and (\ref{ie_k*}) as
      \begin{align}
      IE^{a*}(\alpha, \alpha') = & \frac{1}{K} \sum_k IE^{ka*}(\alpha). \label{ie^*}
      \end{align}
    inherits: ["Cluster partial interference"]
    depends_on: ["Equation (9)", "Equation (12)"]
    readings:
      - choice: "IE^{a*}, IE^{ka*} and IE^{k*a} are written differently and alpha' is dropped on the right"
        reading: "IE^{k*a}(alpha, alpha') averaged over k"
        evidence: "eq. (12) defines IE^{k*a}(alpha, alpha')"
  - label: "Equation (15)"
    kind: "definition"
    source: "own"
    statement: |
      The estimator for the cluster-level average potential outcome has the familiar form:
      \begin{equation}
      \widehat Y^k(A_{i^*}=a; \alpha) = \frac1{|M^k|} \sum_{j \in M^k}\frac{\numerator}{\denominator}  I(A_{i^*} = a) Y_j,
      \label{eq:group_estimator}
      \end{equation}
      The term $\denominator$ in the denominator of (\ref{eq:group_estimator}) represents the cluster-level propensity score for the probability that the $p_i \in P^k$ receive the observed treatment vector $\bA^k$, conditional on the interventional-unit and outcome unit covariates in the cluster, $\bW^k$ and $\bX^k$.   The term $\numerator$ in the numerator of (\ref{eq:group_estimator}) represents the user-specified probability distribution of different cluster-level treatment allocations adhering to the program $\alpha$ (specified in accordance with (\ref{ind_avg_po})).
    inherits: ["Cluster partial interference"]
    depends_on: ["Key-associated unit", "Allocation strategy"]
    readings: []
  - label: "Equation (16)"
    kind: "definition"
    source: "own"
    statement: |
      with corresponding estimator for the population-average potential outcome:
      \begin{equation}
      \widehat Y(A_{i^*} = a;\alpha) = \frac1K \sum_{k = 1}^K \widehat Y^k(A_{i^*}=a; \alpha)
      \label{eq:pop_estimator}
      \end{equation}
    inherits: []
    depends_on: ["Equation (15)"]
    readings: []
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}
      \textit{Positivity.} For $k \in \{1, 2, \dots, K\}$, the probability of observing cluster treatment vector $\bA^k = \ba^k$ given cluster covariates $\bW^k, \bX^k$ is denoted by $f_{\bA| \bW, \bX, k}(\bA^k = \ba^k | \bW^k, \bX^k)$ and is positive for all $\ba^k \in \mathcal{A}(\pclustsize)$. %$f_{\bA| \bL, i}$ is the cluster-propensity score.
      	\label{ass:group_positivity}
      \end{assumption}
    inherits: ["Cluster partial interference"]
    depends_on: []
    readings: []
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}
      \textit{Ignorabililty} For $k \in \{1, 2, \dots, K \}$, the observed cluster treatment $\bA^k$ is conditionally independent of the set of cluster potential outcomes $\bY^k(\cdot)$ given the cluster covariates $\bW^k, \bX^k$, denoted as $\bA^k \amalg \bY^k(\cdot) | \bW^k, \bX^k$.
      \label{ass:ignorability}
      \end{assumption}
    inherits: ["Cluster partial interference"]
    depends_on: []
    readings: []
  - label: "§5.2 Unbiasedness"
    kind: "result"
    source: "cited: tchetgen_causal_2012, liu_inverse_2016, papadogeorgou_causal_2017 (no theorem number given)"
    statement: |
      Under the following assumptions and following work in \cite{tchetgen_causal_2012, liu_inverse_2016, papadogeorgou_causal_2017}: $\widehat Y^k(A_{i^*}=a; \alpha)$ in (\ref{eq:group_estimator}) is unbiased for $\bar{Y}^k(A_{i^*} = a, \alpha)$ in (\ref{cluster_avg_po}) when the cluster propensity score is known; unbiasedness of $\widehat Y(A_{i^*}=a;\alpha)$ in (\ref{eq:pop_estimator}) for $\bar{Y}(A_{i^*}=a, \alpha)$ follows trivially.
    inherits: ["Cluster partial interference", "Assumption 1", "Assumption 2"]
    depends_on: ["Equation (10)", "Equation (15)", "Equation (16)"]
    readings:
      - choice: "what is random in 'unbiased'"
        reading: "the cluster treatment vectors, with law the known cluster propensity given covariates"
        evidence: "line 308 conditions on a known cluster propensity score; line 306 defines it as a probability given W^k, X^k"
  - label: "§5.2 Asymptotics, known propensity"
    kind: "result"
    source: "cited: papadogeorgou_causal_2017 (no theorem number given)"
    statement: |
      A corresponding estimator for the population-level average potential outcome follows immediately, with asymptotically normal distribution as the number of clusters $K$ increases to infinity.
      Under superpopulation (of clusters) versions of Assumption \ref{ass:group_positivity} and Assumption \ref{ass:ignorability} as stated in \cite{papadogeorgou_causal_2017}, $\widehat Y(A_{i^*}=a, \alpha)$ is consistent and asymptotically normal for the superpopulation counterpart to the above estimands for a known or correctly specified and estimated parametric propensity score model ($\denominator$)
    inherits: ["Cluster partial interference", "Assumption 1", "Assumption 2"]
    depends_on: ["Equation (16)"]
    readings:
      - choice: "the superpopulation and its regularity conditions"
        reading: "the cited paper's: iid clusters, ignorability, propensity above some rho > 0 with probability 1, and bounded outcomes; the draft itself prints none of these"
        evidence: "line 321 defers to arXiv:1711.01280, whose 'Super-population positivity' has the floor and whose known-propensity theorem assumes a bounded outcome"
  - label: "§5.2 Asymptotics, estimated propensity"
    kind: "result"
    source: "cited: papadogeorgou_causal_2017 (no theorem number given)"
    statement: |
      Under superpopulation (of clusters) versions of Assumption \ref{ass:group_positivity} and Assumption \ref{ass:ignorability} as stated in \cite{papadogeorgou_causal_2017}, $\widehat Y(A_{i^*}=a, \alpha)$ is consistent and asymptotically normal for the superpopulation counterpart to the above estimands for a known or correctly specified and estimated parametric propensity score model ($\denominator$)
    inherits: ["Cluster partial interference", "Assumption 1", "Assumption 2"]
    depends_on: ["Equation (16)", "§5.2 Asymptotics, known propensity"]
    readings:
      - choice: "which parametric model and estimator"
        reading: "any correctly specified parametric cluster propensity model, estimated consistently"
        evidence: "line 321 says only 'correctly specified and estimated parametric propensity score model'"
  - label: "§6 Bernoulli allocation"
    kind: "definition"
    source: "own"
    statement: |
      The numerator specifying counterfactual treatment allocation probabilities was specified as independent Bernoulli assignments to treatment
      \( \displaystyle \numerator =
      \prod_{p_{k\neq i} \in \intsetj} \alpha^{A_k}(1 - \alpha)^{1 - A_k} \)
      as in \cite{tchetgen_causal_2012}.
    inherits: []
    depends_on: ["Allocation strategy", "Equation (15)"]
    readings:
      - choice: "the indices in the product"
        reading: "a product over the units p_k of T_j other than p_{i*}"
        evidence: "line 345 calls it the counterfactual allocation of eq. (15), which is over A_{(-i*)}; k and i are reused"
  - label: "§6 Data analysis"
    kind: "result"
    source: "own"
    statement: |
      Here we conduct an analysis of SnCR on  hospitalizations with a more complete regard for the bipartite structure of the problem.  Specifically, we estimate direct and indirect effects (\ref{de^*}) and (\ref{ie^*}) of SnCR installation on zip code hospitalizations for CVD among Medicare beneficiaries.
      Key-indexed direct and indirect effects were estimated using the IPW estimator defined in Section \ref{sec:ipwestimator} for values of $\alpha$ ranging from the 20$^{th}$ to the 80$^{th}$ percentile of the observed proportion of treated power plants across the clusters.
      The direct effect is estimated to be negative for all values of $\alpha$ (achieving statistical significance at the 0.05 level for all $\alpha \geq 0.1 $)
      These results represent expected changes in hospitalizations when the closest power plant does not have SnCR and the propensity of upwind power plants to install SnCR shifts from $\alpha_1$ to $\alpha_2$.
      For example, a change in the propensity of upwind units to install SnCR from 10\% to 45.8\% would lead to 56.4 (95\% CI: $25.8 - 87.1$) fewer hospitalizations on average per zip code when the closest plant remains without SnCR.
    inherits: []
    depends_on: ["Equation (13)", "Equation (14)", "Equation (15)", "§6 Bernoulli allocation"]
    readings:
      - choice: "the sign of the indirect effect"
        reading: "eq. (4): the mean at the first allocation minus the mean at the second"
        evidence: "eq. (4) and eq. (12); the text of section 6 and its figure use the opposite order (finding 6)"
symbols:
  - name: "\\pstar"
    meaning: "p_{i(j)}^*, the key-associated unit of m_j; it depends on j (preamble macro, line 241)"
  - name: "\\numerator, \\denominator"
    meaning: "\\pi( \\bA^k_{(-i^*)}| A_{i^*}=a, \\alpha) and f_{\\bA | \\bW, \\bX, k}(\\bA^k | \\bW^k, \\bX^k) (preamble macros)"
  - name: "\\intsetj, \\setsizej"
    meaning: "T_j, the interference set of m_j, and |T_j|"
  - name: "(-i)"
    meaning: "the units of T_j other than p_i, not all units other than p_i (line 157)"
  - name: "k"
    meaning: "the cluster index, reused for a plant in the product of line 347"
```

## Setting as formalized

Interventional units `N` (`𝒫`) and outcome units `M` (`ℳ`) are finite types. The interference
mapping is a Boolean matrix `T : M → N → Bool` with `iset T j = T_j` and `dset T i = T^⊤_i`. The
general results take any `S : M → Finset N`, as in JRN-639. Structured SUTVA is
`PSIM.BSUTVA`, and outcomes are functions on local assignments `PSIM.Loc S j = ↥(S j) → Bool`
(`structuredSUTVA_iff` proves the "or equivalently" form).

For `p_i ∈ T_j`:

- `Oth S j i` is the type of the other units of `T_j`.
- `ins i a s` is the local assignment `(A_i = a, A_{(-i)} = s)`.
- An allocation strategy `π : Alloc S` gives weights `π j i a s = π(s | A_i = a; α)`, which may
  depend on `j`, `i` and `a`.
- `IsProb π` says each conditional law sums to one.

The phrase "allocations adhering to `α`" in eq. (2) can mean a restricted support (fixed
proportions, as in Hudgens and Halloran) or Bernoulli allocation. The general `π` covers both;
§6's Bernoulli numerator is `bernAlloc α`.

The design-based results take an assignment law `D : FiniteDesign (N → Bool)`, which is the law
given the covariates. Under ignorability it does not depend on the potential outcomes, and
`PSIM.pi1 D S j` is the propensity of `A_{T_j}`. Under partial interference `T_j = P^k`, so this is
the cluster propensity `f(A^k | W^k, X^k)` of eq. (15).

The observational results take a joint law `P` on `Ω × Z` of cluster types (covariates and
potential-outcome tables) and treatment vectors, with covariate map `c`. Ignorability is
conditional independence of the treatment vector and the type given the covariates,
`P(ω, z) P_C(c ω) = P_Ω(ω) P_{CZ}(c ω, z)`. The propensity is `P_{CZ}/P_C`.

## Coverage map

| Paper | Statement | Class | Lean |
|---|---|---|---|
| §3.2 Structured SUTVA (i)–(ii) | outcomes depend on `A_{T_j=1}` only; "or equivalently" | already covered (JRN-639 B-SUTVA) + iff | `StructuredSUTVA` (= `PSIM.BSUTVA`), `structuredSUTVA_iff` |
| §4 prose | individual effects "for every `(p_i, m_j)` pair" | new (zero off `T_j`) | `indCE_update_not_mem` |
| §3.2 / Fig. 1(a) | clusters with SUTVA: one unit per row, block structure | new | `Ta_eq_blockMap` |
| §3.2 / Fig. 1(b), §5 | partial interference: `T_j = T_{j'}` in a cluster, `T_j^⊤ T_{j'} = 0` otherwise | new | `blockMap`, `blockMap_same_diff`, `blockMap_eqOrDisjoint`, `partial_iff`, `Tb_eq_blockMap` |
| §3.2 / Fig. 1(c) | general mapping, not partial; `T₁ = (1,1,0)`, `T^⊤₂ = (1,1,1,1)` | new | `not_eqOrDisjoint_Tc`, `Tc_ne_blockMap` |
| §3.2, `T = diag` | reduces to no interference (two potential outcomes) | new | `Yi_single`, `DEij_single`, `IEij_single` |
| Eq. (1) | primitive individual effect | definition | `indCE` |
| Eq. (2) | individual average potential outcome | definition | `Yi` (`sum_ins` reindexes) |
| Eqs. (3)–(4) | `DE_{(i,j)}`, `IE^a_{(i,j)}` | definition | `DEij`, `IEij` |
| Eq. (5) | `ℳ`-indexed APO | definition | `YM` |
| Eqs. (6)–(7) | `DE_j = ∣T_j∣⁻¹ ∑ DE_{(i,j)}`, same for `IE` | new (linearity) | `DEj_eq`, `IEj_eq` |
| §4.2 | `D̄E_ℳ`, `ĪE_ℳ` | definition | `DEbarM`, `IEbarM` |
| §4.3 | `𝒫`-indexed effects (prose only in the live text) | new relation | `DEi`, `sum_card_DEj_eq`, `DEbarM_eq_DEbarP` |
| Eqs. (8)–(9) | key-associated population effects | definition | `DEstar`, `IEstar` |
| Eq. (10) | cluster APO | definition | `Ybark`, `Ybarpop` |
| Eqs. (11)–(12) | cluster effects as averages of `DE_{(i*,j)}` | new (linearity); (12) drops `α'` | `DEk_eq`, `IEk_eq` |
| Eqs. (13)–(14) | cluster-averaged estimands; text says they construct (8)–(9) | different estimand; "can be constructed" holds for equal cluster sizes and fails in general | `DEstarK`, `IEstarK`, `DEstar_eq_weighted`, `IEstar_eq_weighted`, `DEstar_eq_DEstarK`, `IEstar_eq_IEstarK`, `Clustered.DEstar_ne_DEstarK`, `Clustered.IEstar_ne_IEstarK` |
| Eqs. (15)–(16) | cluster and population IPTW estimators | specialization of JRN-639 `wt` | `hatYk`, `hatYpop`, `gKey`, `sum_gAt_Y` |
| §5.2 claim | (15) unbiased for (10), (16) for its population analogue, known propensity | direct specialization of `PSIM.E_wt` | `E_hatYk`, `E_hatYpop`, `E_hatDEstarK`, `E_hatIEstarK` |
| Assumption 1 | positivity of the cluster propensity | definition (design and observational) | `FullPos`, `pos_of_fullPos`, `Positivity`, `PosG` |
| Assumption 2 | ignorability `A^k ⊥ Y^k(·) ∣ W^k, X^k` | definition (conditional independence) | `Ignorable`, `jointOf_ignorable` |
| §5.2 claim, observational | IPW identifies the super-population mean | new | `obs_ipw`, `obs_hatYk`, `jointOf`, `prop_jointOf`, `jointOf_positivity` |
| §5.2 claim (l. 294, l. 321), known propensity, super-population, general covariates | `Ŷ` and the contrasts consistent and asymptotically normal under the cited assumptions (floor `ρ`, bounded outcomes) | new | `GeneralSuper.integral_gIPW`, `consistent`, `asymp_normal`, `contrast_consistent`, `contrast_asymp_normal`, `KnownPropensity`, `genLaw` |
| The same claim, finitely many cluster types | `Ŷ` consistent and asymptotically normal as `K → ∞` | new (strong law, Mathlib CLT) | `ae_tendsto_clusterIPW`, `clusterIPW_asymp_normal`, `E_clusterIPW`, `fin_consistent`, `fin_clt`, `sampleMean_ae_tendsto`, `sampleMean_clt` |
| §5.2 claim, contrasts (13)–(14) | the effect estimators are consistent and asymptotically normal | new | `ae_tendsto_clusterIPW_DE`, `clusterIPW_DE_asymp_normal`, `ae_tendsto_clusterIPW_IE`, `clusterIPW_IE_asymp_normal` |
| §5.2 claim, known propensity, fixed population | asymptotic normality as `K → ∞` | new, with a finite-`K` Kolmogorov bound (Rinott, diagonal dependency graph) | `indep_kolmogorov`, `indep_kolmogorov_floor`, `design_kolmogorov`, `ipwAvg_kolmogorov_le`, `ipwAvgDE_kolmogorov_le`, `design_clt`, `Var_clusterAvg`, `E_ipwAvg` |
| Assumption 1, super-population form | finite variance | holds for finitely many types, or with the cited floor `ρ` and bounded outcomes; can fail for a propensity that is only positive (finding 2, a remark) | `memLp_of_fintype`, `memLp_ipw_of_overlap`, `ipw_clt_of_overlap`, `Counterexample.not_memLp_ipw` |
| §5.2 claim (l. 321), estimated propensity score | `Ŷ` with `e_θ̂` plugged in is consistent and asymptotically normal, sandwich variance | in part: general stacked Z-estimator (consistency and residual assumed); saturated logistic model (covariate-dependent propensity) and intercept-only logistic model (constant propensity), one unit per cluster and finitely many cluster types, every hypothesis discharged; variance no larger than with the known propensity score, proved for these instances | `sec_5_2_estimated_consistent`, `sec_5_2_estimated_asymp_normal`, `sec_5_2_estimated_spec`, `sec_5_2_estimated_variance`, `sec_5_2_estimated_variance_le`, `sec_5_2_estimated_regularity`, `sec_5_2_sandwich`, `sec_5_2_estimated_influence`, `sec_5_2_estimated_intercept_*` |
| Assumption 1 with a floor `ρ`, discrete σ-algebra | eq. (15) in `L²`, consistent and asymptotically normal around `E Ŷ^k` for any `e ≥ ρ`, no identification | new | `sec_5_2_cluster_overlap_consistent`, `sec_5_2_cluster_overlap_clt`, `abs_clusterIPW_le` |
| §4.3 "estimators can be derived" only for key-associated effects | `ℳ`-indexed and (8) also estimable | new (via JRN-639 `E_hatTau`) | `E_hatY_DEstar`, `E_hatY_IEstar`, `E_hatY_DEbarM` |
| §6 numerator | `∏ α^{A_k}(1 − α)^{1 − A_k}` | definition; the weights sum to one | `bernAlloc`, `bernAlloc_isProb` |
| §5.1 prose gloss | `Ȳ^k` read as one allocation program | remark: eq. (10) is per-unit; the gloss would need an implementable program, which need not exist | `implementable_marg`, `not_implementable_key`, `not_implementable_bern` |
| §3.1 | projections to one level, exposure mappings | not formalizable (prose, modelling choices) | — |
| §2, §6 | power-plant application, cluster construction, results | not formalizable (empirical); two minor slips (findings 6 and 7) | — |

Existing material checked and not reused beyond JRN-639: `AronowSamii` and `Core/Exposure`
(exposure mappings on one level of unit), `Core/Model/DirectIndirect.lean` (`pairEffect`,
design-averaged direct and indirect effects on one level of unit), `Bipartite/` (the Harshaw et
al. linear exposure-response model), Causalean's `TwoStageInterference` (unipartite two-stage
designs). None states the allocation-strategy estimands of eq. (2) or the cluster IPTW estimator.

## Witnesses

`Witness.lean`:

- **`Clustered`.** Three plants and three zip codes in two clusters, `P¹ = {p₀, p₁}`,
  `M¹ = {m₀, m₁}`, `P² = {p₂}`, `M² = {m₂}` (Figure 1(b) with one zip code fewer). Each zip code of
  the first cluster is affected by two plants, and the key plant of `m_j` is `p_j`, so the keys
  differ within a cluster. The assignment is Bernoulli(1/2) and the allocation is §6's
  Bernoulli(1/2). The setup holds (`structure_`), eqs. (15)–(16) are unbiased (`unbiased`,
  `unbiased_DE`), the counterexamples to (13) and (14) hold (`DEstar_ne_DEstarK`,
  `IEstar_ne_IEstarK`), and the key-associated
  laws are not implementable (`not_implementable`).
- **`General`.** Figure 1(c): overlapping sets that are not partial interference, under
  Bernoulli(1/2). The 2025 estimator is unbiased for (8) and for `D̄E_ℳ` (`unbiased_DEstar`,
  `unbiased_DEbarM`).
- **`Obs`.** One cluster of two plants and two zip codes, each zip code affected by both plants.
  There are two equally likely cluster types, the covariate is the type, and the propensity
  depends on the covariate (Bernoulli 1/3 or 2/3). Ignorability, positivity and
  `prop = kernel` hold (`assumptions`), and eq. (15) identifies `E[Ȳ^k]` (`identified`).

`WitnessAsym.lean`, for the asymptotics. Clusters have one or two plants and as many zip codes,
`T_j = P^k`, the key plant of zip code `j` is plant `j`, and the allocation is §6's
Bernoulli(1/2):

- **`Asym.Super`.** The size class is a fair coin, the cluster type is a fair coin and is the
  covariate, and the treatment vector is Bernoulli(1/3) or Bernoulli(2/3) by covariate.
  Ignorability, positivity and `prop = kernel` hold in both classes (`assumptions`); an iid
  sequence with this law exists (the infinite product measure, `iid`); eq. (16) is consistent and
  asymptotically normal for any potential outcomes (`consistent`, `asymp_normal`); and with
  `Y ≡ 1` the limiting variance is positive (`var_pos`).
- **`Asym.Design`.** Two fixed clusters, of sizes 1 and 2, with Bernoulli(1/2) and Bernoulli(1/3)
  designs. A propensity floor `ρ > 0` exists (`prop_floor`), `Var Ŷ > 0` with `Y ≡ 1`
  (`var_pos`), and the Kolmogorov bound holds (`kolmogorov`).

`WitnessGeneral.lean`, for the general-covariate theorem (`GeneralSuper.Wit`). The sizes are those of
`Asym`, the covariate `x` is uniform on `[0, 1]`, so no covariate value has positive mass
(`R_singleton`), and each plant is treated with probability `(1 + x)/3`. The propensity is at least
`1/9` (`floor`), an iid sequence exists (`iid`), and eq. (16) and the direct-effect estimator are
covered for any measurable outcomes bounded by one (`consistent`, `asymp_normal`,
`DE_asymp_normal`). That the limiting variance is positive is shown only for `Asym.Super`.

`WitnessEstimated.lean`, for the estimated propensity. One plant per cluster and one or two zip
codes (the `Asym` sizes), both keyed to the plant; the size class and the cluster type are fair
coins, and the type is the covariate and sets the outcomes.

- **`Estimated.SatWit`.** The propensity depends on the covariate, Bernoulli(1/3) or
  Bernoulli(2/3) as in `Asym.Super`. Ignorability holds (`hI`), both treatments are possible at
  every covariate value (`hprop`), the coordinates of the infinite product are an iid sample
  (`S`), and eq. (16) with the estimated saturated propensity is consistent and asymptotically
  normal for the estimand with variance at most the known-propensity one (`consistent`,
  `asymp_normal`).
- **`Estimated.Wit`.** The plant is treated with probability `1/3` whatever the covariate, so the
  intercept-only model is correctly specified at `logit(1/3)` (`pbar_eq`, `spec`). Assumptions 1–2
  hold (`assumptions`), and eq. (16) with the estimated propensity is consistent and
  asymptotically normal (`consistent`, `asymp_normal`) with a variance strictly below the
  known-propensity one: `Ḡ = −1` (`Gj_eq`) and the gap is `9/2` (`var_lt`).

The Python mirror adds:

- unbiasedness under random non-product designs, dependent within and across clusters;
- the necessity side of positivity: zero propensity where `g ≠ 0` biases the estimator;
- a confounded kernel that breaks observational identification;
- the eq. (2) Bernoulli bridge: `Ȳ_j(A_i = a, α)` equals the Bernoulli(`α`) expectation over all
  plants with `A_i := a`;
- random checks of the block-map characterization and the cluster-weighting identity;
- the counterexample to eq. (14), 1/6 against 1/8, and the size-weighted repair (exact);
- the sign relation behind finding 6 and the orientation in finding 8 (exact);
- block mappings: equal sets within a cluster, disjoint sets across, for every clustering of three
  plants and three outcome units;
- the identity behind `GeneralSuper.integral_gIPW` with the propensity `(1 + x)/3` (exact, at
  random rational `x`);
- `D̄E_ℳ ≠ D̄E_𝒫` on Figure 1(c), with equality on a biregular mapping;
- for the asymptotics: the closed form `Var Ŷ^k = ∑_z (∑_j g_j Y_j)²/(|M^k|² f(z)) − (Ȳ^k)²`, and
  `Var Ŷ = K⁻² ∑_k Var Ŷ^k` under independent cluster designs (exact);
- the Kolmogorov bound against the exact distribution of the standardized eq. (16) at
  `K = 2, 4, 6`. The bound holds but exceeds 1 there (about 110 to 380, against exact distances
  0.05 to 0.21): it is `O(1/√K)` with large constants, so it is informative only for large `K`;
- super-population identification with two cluster sizes (exact) and a seeded Monte Carlo check
  of the CLT (`K = 400`, 400 replications, coverage of the 95% interval within 0.92–0.98);
- the counterexample's partial sums: mass and IPW mean `1 − 2^{-N}`, second moment `N`;
- the Kolmogorov bound at large `K`, on `K` identical one-unit clusters with Bernoulli(1/3)
  assignment. The Rinott bound exceeds 1, and so says nothing, until `K` is about `10⁷`; at
  `K = 10⁷` and `10⁸` it is 0.33 and 0.11, against exact distances of `1.5 · 10⁻⁴` and
  `4.7 · 10⁻⁵` (binomial CDF on a ±12 sd window by the pmf ratio recursion; Hoeffding bounds the
  mass outside). At every tested `K` the exact distance is at least half the largest atom and
  below `1/√K`, which holds whatever the lattice phase. The bound's `1/√K` scaling is a property
  of its formula. The `K = 2, 4, 6` check above is a sanity check only;
- the DE weights of `ipwAvgDE_kolmogorov_le` have disjoint supports, `|g₁ − g₀| ≤ 1`, which
  gives the constant `2B/ρ`;
- the estimated-propensity sandwich (exact, random finite laws): for the intercept-only model
  the Jacobian entry `−(1 − p̄)`, `v M vᵀ = E[(g − τ + Ḡ s/(1 − p̄))²] = Var g − Ḡ²/(p̄(1 − p̄))`,
  and on the witness law `τ₀ = 3/2` with a strict variance reduction; for the saturated model,
  with three cells, `A_c = −q_c(1 − p_c)` and `v M vᵀ = E[IF_τ²] = Var g − ∑_c Ḡ_c²/(q_c p_c(1 −
  p_c))`; a seeded Monte Carlo (`K = 400`, 1500 replications) puts `K Var τ̂` within 12% of the
  sandwich and below the known-propensity variance;
- the estimating function: the Lean `s = A/σ(β) − 1` and the likelihood score `A − σ(β)` have the
  same root and give the same influence function of `τ̂`, although their Jacobians differ
  (`−(1 − p̄)` and `−p̄(1 − p̄)`).

## Findings

1. **Eqs. (13) and (14) are different, cluster-averaged estimands (moderate, interpretive; Lean).**
   - *Text.* Eq. (8) is `\bar{DE}^*(\alpha) = \frac{1}{M}\sum_{j=1}^M DE_{(i^*,j)}(\alpha)`. §5.1
     defines the population average potential outcome as `\bar{Y}(A_{i^*}=a, \alpha) = \sum_k
     \bar{Y}^k(A_{i^*}=a, \alpha) / K`, and §5.2 states (16)'s unbiasedness for that cluster
     average, so (16) targeting (13) is by design. The text also says "Population-level effects
     defined in (8) and (9) can be constructed from (11) and (12) as"
     `DE^*(\alpha) = \frac{1}{K}\sum_k DE^{k*}(\alpha)` (13), and likewise for (14). §6 reads the
     estimate as "fewer hospitalizations on average per zip code".
   - *Lean.*
     - In general `D̄E^* = ∑_k (|M^k|/M) DE^{k*}` (`DEstar_eq_weighted`, `IEstar_eq_weighted`).
     - The two agree when every cluster has the same number of outcome units
       (`DEstar_eq_DEstarK`, `IEstar_eq_IEstarK`).
     - Counterexample (`Clustered.DEstar_ne_DEstarK`): cluster sizes 2 and 1 with
       `DE_{(i*,j)} = (1, 1, 0)` give `D̄E^* = 2/3` but `K⁻¹ ∑_k DE^{k*} = 1/2`. The Python
       mirror checks that the estimator (16) has mean 1/2.
     - Counterexample for the indirect effect (`Clustered.IEstar_ne_IEstarK`): the same clusters,
       with outcomes equal to the non-key plant's treatment in the first cluster and 0 in the
       second, `α = 1/2` and `α' = 1/4`. Eq. (9) is `1/6` and eq. (14) is `1/8`.
   - *Consequence.* The "can be constructed" sentence and §6's per-zip-code reading hold for
     equal cluster sizes, or when the cluster effects are uncorrelated with cluster size (by hand:
     the difference is `∑_k (|M^k|/M − 1/K) DE^{k*}`), and fail otherwise. §6 has
     23,458 zip codes in 50 clusters; whether the two estimands differ there is not checked.
   - *Repair.* An unbiased estimator of the per-zip-code (8) exists: the unit-average estimator
     of the 2025 follow-up, `PSIM.hatY` with the key-associated weights (`E_hatY_DEstar`,
     `E_hatY_IEstar`). Alternatively weight cluster `k` by `|M^k|/M`.
2. **Assumption 1 as printed is weaker than what the asymptotics use (remark; Lean).**
   - *Text.* Assumption 1: the cluster propensity "is positive for all `a^k`". l. 321: under
     "superpopulation (of clusters) versions of Assumption 1 and Assumption 2 as stated in" the
     cited paper, eq. (16) "is consistent and asymptotically normal". The cited paper
     (arXiv:1711.01280) states: "Super-population positivity. There exists `ρ > 0` such that"
     the propensity is `> ρ` "with probability 1", and its known-propensity theorem also assumes a
     bounded outcome.
   - *Lean.*
     - Under the floor, ignorability, and bounded outcomes the claim holds for general covariates
       (`GeneralSuper.consistent`, `GeneralSuper.asymp_normal`).
     - With finitely many cluster types every statistic is in `L²` (`memLp_of_fintype`), so
       positivity is needed only for identification (`E_clusterIPW`), not for the variance.
     - Counterexample to dropping the floor (`Counterexample`): one unit per cluster, a covariate
       `n ∈ ℕ` with `Pr(X = n) = 2^{-(n+1)}`, propensity `Pr(A = 1 | X = n) = 2^{-(n+1)} > 0`
       (`ν_singleton`) and `Y ≡ 1`. The IPW statistic is integrable with mean `1 = E Y(1)`
       (`integral_ipw`), so consistency still holds, but its second moment is `∑_n 1 = ∞`
       (`lintegral_ipw_sq`, `not_memLp_ipw`).
   - *Consequence.* Assumption 1 alone does not give a finite variance when the covariate space is
     infinite. The assumption that the claim invokes does, with bounded outcomes. This is not an
     error in the paper, so the severity is `remark` (it was `minor` before the 2026-12-24 review,
     which read the cited source).
   - *Not formalized.* What the `√K` sums do when the variance is infinite. They need not lack a
     normal limit altogether: here the tail is `Pr(|IPW| > t) ≍ t⁻²` and the truncated second
     moment grows like `log t`, so the statistic is in the normal domain of attraction with
     `√(K log K)` normalization. What fails is the `√K` rate with a finite variance. The Lean
     statement is the infinite second moment.
3. **Remark on the §5.1 prose gloss (remark; Lean).**
   - *Text.* §5.1 describes `Ȳ^k(A_{i*} = a, α)` as "the cluster-level average potential outcome
     when `p*` receives treatment `a` and all other `p_i` in the cluster receive allocation
     program `α`".
   - *Reading.* Eq. (10) is formally a per-unit average with key unit `p*_{i(j)}` depending on `j`,
     and the paper never claims a single allocation program; only the gloss suggests one.
   - *Lean.* `not_implementable_key` covers a unit `k` that is key for `m_j`, lies in `T_{j'}`, is
     not key for `m_{j'}`, and has `m_{j'}`'s allocation giving `A_k = a` probability other than
     one. Then no law on the plants' assignments has all these local laws as marginals
     (`PSIM.Implementable`). Under §6's Bernoulli allocation with `0 < α < 1` this is
     `not_implementable_bern`, witnessed by `Clustered.not_implementable`.
   - *Consequence.* A caution for readers of the gloss: `Ȳ^k` is an average of unit-level
     counterfactuals, not the outcome of a single cluster policy.
4. **Notation (nit; by inspection).**
   - (a) Eq. (12)'s right side is `IE^a_{(i^*,j)}(\alpha)` and eq. (14)'s is `IE^{ka*}(\alpha)`;
     both drop `α'`. `IEk_eq` states (12) with `α'`.
   - (b) The superscript order varies: `IE^{k*a}`, `IE^{ka*}`, `IE^{a*}` and `\bar{IE}^{*a}`.
   - (c) `\bar{IE}_\mathcal{M} = \frac1M\sum IE_j(\alpha)` drops `a` and `α'` (`IEbarM` keeps
     them).
   - (d) §4.4 says `p*` is "defined for every `m_j ∈ 𝒫`"; this should be `ℳ`.
   - (e) §6's numerator `∏_{p_{k≠i} ∈ T_j} α^{A_k}(1 − α)^{1 − A_k}` reuses `k`, the cluster
     index, for a plant, and writes `i` for `i*`.
   - (f) §4 says individual effects are defined "for every `(p_i, m_j)` pair". Eq. (2) needs
     `p_i ∈ T_j`, and off `T_j` structured SUTVA makes the effect zero
     (`indCE_update_not_mem`).
5. **Understated scope (positive).**
   - The §5.2 unbiasedness needs positivity only where `1(A_{i*} = a) π(·) ≠ 0`, not for every
     cluster vector (Assumption 1) (`E_hatYk` takes `PSIM.Pos`).
   - It needs no independence between clusters.
   - It holds for any interference sets, with the propensity of `A_{T_j}` in place of the cluster
     propensity.
   - The paper estimates only key-associated effects, "a subset of `ℳ`-indexed effects for which
     estimators can be derived from existing work". The `ℳ`-indexed `D̄E_ℳ` of §4.2 is estimated
     without bias by the same construction with weights `|T_j|⁻¹ ∑_{i ∈ T_j} g_{(i,j)}`
     (`E_hatY_DEbarM`).
6. **§6 uses the opposite sign to eq. (4) for the indirect effect (minor).**
   - *Text.* Eq. (4) is `IE^a_{(i,j)}(α, α') = Ȳ_j(A_i = a; α) − Ȳ_j(A_i = a; α')`, although the
     text calls it changing the allocation; eqs. (7), (9), (12), and (14) keep this order. §6 plots
     `IE^{0*}(α₁, α₂)` for `α₁ ∈ {0.1, 0.4}`, described as the change when the propensity "shifts
     from `α₁` to `α₂`", and says that moving from 10% to 45.8% "would lead to 56.4 (95% CI:
     25.8 − 87.1) fewer hospitalizations".
   - *Figure.* In the `IE(0.1, α)` panel of `results3.pdf` the band at the largest `α`, 0.458, is
     `[−87.06, −25.84]`, which is the printed interval with the sign changed, so the plotted value
     is about `−56.4`.
   - *What is true.* With the text's reading (fewer), eq. (4) gives `IE(0.1, 0.458) = +56.4`. A
     reader who applies eq. (4) to the plotted `−56.4` would conclude 56.4 more. The cited paper
     defines the indirect effect in the plotted order, second allocation minus first.
   - *Basis.* The LaTeX text and the vector paths of the figure; the sign relation is in the mirror
     test (exact). The estimates themselves can't be recomputed from the source. The conclusion
     that more upwind treatment lowers hospitalizations is unaffected if the text is right.
7. **§6's significance claim contradicts the figure (minor).**
   - *Text.* The direct effect is "negative for all values of `α` (achieving statistical
     significance at the 0.05 level for all `α ≥ 0.1`)".
   - *Figure.* In the `DE(α)` panel the upper edge of the band is above zero below about
     `α = 0.1`, below zero from there to about 0.42 (it is `−0.3` at 0.418 and positive at the next
     grid point), and `+2.75` at the largest `α`, 0.458, where the band is `[−30.88, 2.75]`. The
     three panels share one format, and the `IE(0.1, α)` panel's band equals the printed 95%
     interval, so the bands are read as 95% intervals.
   - *What is true.* The plotted intervals exclude zero for `α` from about 0.1 to 0.42 only.
   - *Basis.* The vector paths of `results3.pdf`, with the `α` axis calibrated on its tick labels;
     not a recomputation of the estimates.
8. **The sentence after eq. (1) has the arms reversed (nit; by inspection).** "Setting `a = 0`,
   `a' = 1`" in eq. (1), which is `Y_j(a) − Y_j(a')`, gives not treating minus treating, but the
   text calls it the effect "of treating (vs. not treating)". It needs `a = 1`, `a' = 0`, as in eq.
   (3).

Checked and correct: the "or equivalently" form of structured SUTVA; eqs. (6), (7) and (11); the
Figure 1 matrices and the downwind and upwind sets quoted in the text; the partial-interference
description (rows equal within a cluster and orthogonal across clusters). The converse also holds
(`partial_iff`): nonempty, pairwise equal-or-disjoint interference sets always come from a
clustering. Also checked: the reduction to no interference when each outcome unit has one
interventional unit, and §6's numerator summing to one.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Eqs. (2)–(14) | Allocation weights are arbitrary real numbers | The identities are linear | weaker than the paper (probabilities) |
| §3.2 No interference | Allocation weights sum to one | `Ȳ_j` is then `Y_j(a)` | implied: `π` is a probability |
| Equations (13) and (14), equal sizes | Every cluster has the same positive number of outcome units | Makes the two averages agree | omitted by the paper (finding 1) |
| §5.2 Unbiasedness | Positive propensity where the weight is nonzero | Cancels the propensity | implied by Assumption 1 |
| §5.2 known propensity, general | iid clusters, ignorability given the covariates, known propensity | Strong law, CLT, identification | the cited paper's super-population setting (l. 321) |
| §5.2 known propensity, general | Propensity at least `ρ > 0` | Bounded statistic, so finite variance | the cited super-population positivity. Lean asks it at every covariate value; the source asks it with probability 1 |
| §5.2 known propensity, general | Outcomes bounded by `B` | Finite variance | in the cited theorem ("bounded outcome"), not mentioned at l. 321; Lean asks it at every type |
| §5.2 known propensity, general | Outcomes and propensity measurable in the type; countably many size classes | Integrals are defined | regularity |
| §5.2 known propensity, general | Allocation weights at most one in absolute value | Bounded statistic | implied: probabilities |
| §5.2 known propensity, general | (consequence) `2^{|P^k|} ≤ 1/ρ` | A floor on all `2^{|P^k|}` vectors bounds the cluster size | also a consequence of the cited assumption |
| §5.2 known propensity, finite types | Finitely many size classes and cluster types | Every statistic has a finite variance without a floor | special case, tagged beside the general theorem |
| §5.2 fixed population | Independent assignment across clusters, propensity `≥ ρ`, bounded outcomes, `Var Ŷ ≥ c/K` | Rinott's bound and a nondegenerate limit | not in the paper, which states no fixed-population theorem |
| §5.2 estimated propensity, general layer | `θ̂` consistent; estimating equation solved up to `o_p(K^{-1/2})`; smooth score | Linearization | consistency is also assumed by the cited theorem; the rest is regularity |
| §5.2 estimated propensity, saturated | One plant per cluster; finitely many cluster types; every size class and covariate value of positive mass, with both treatments possible | Explicit root, correct specification | stronger than the claim (`partialProof`) |
| §5.2 estimated propensity, intercept only | As above, with a constant true propensity | Correct specification | stronger than the claim (`partialProof`) |
| §5.1 gloss | A shared plant that is key for one outcome unit and not for another, with a nondegenerate marginal | Two incompatible marginals | the situation the remark is about |

## Relation to JRN-639 (Papadogeorgou, Song, Imbens & Mealli 2025)

The 2025 paper is the design-based follow-up in the same bipartite setting, and this
formalization builds on it rather than redefining it:

- Structured SUTVA is `PSIM.BSUTVA`; `T_j` is the 2025 intervention set `𝒩_m`; local assignments,
  restrictions and implied designs are `PSIM.Loc`, `PSIM.res` and `PSIM.pi1`.
- The key-associated allocation of outcome unit `j` is a 2025 stochastic intervention
  `h_j(v) = 1(v_{i*} = a) π(v_{(-i*)} | a; α)` (`gKey`). Eq. (15)'s term is `PSIM.wt`, and its
  unbiasedness is `PSIM.E_wt` plus the reindexing `sum_gAt_Y`.
- Eq. (8) is the 2025 target `PSIM.barY` with these weights, and the 2025 estimator `PSIM.hatY`
  (unit average) is unbiased for it by `PSIM.E_hatTau` (`E_hatY_DEstar`). Eq. (16) is a
  cluster-reweighted version of the same estimator.
- The 2025 Definition 6 (`PSIM.Implementable`) is what makes finding 3 precise.
- New here:
  - the observational layer (Assumptions 1–2 on a finite joint law);
  - the cluster averages and their weighting finding;
  - the interference-mapping characterization;
  - allocation strategies that condition on one unit's treatment (eq. (2));
  - the `ℳ`/`𝒫` double counting.
- The 2025 variance and consistency results (Theorems 1–4) apply to the unit-average estimator.
  The 2018 paper makes no variance claims.

## Not formalized

- **Estimated propensity beyond the two instances.** The general layer (`component_asymLinear`,
  `component_tendsto_normal`) takes consistency of `θ̂` and the `o_p(K^{-1/2})` residual as
  hypotheses. The cited theorem also assumes consistent estimates of the parameter. General
  consistency theorems for Z- and M-estimators exist upstream (see "Upstream search"); their
  identification and uniform-convergence hypotheses have not been verified here for an unsaturated
  model, so this is work not done rather than a missing tool. Only the saturated and the
  intercept-only logistic models, with one interventional unit per cluster, discharge them.
  Parametric models that are not saturated (for example logistic in continuous covariates),
  several plants per cluster (a product of per-plant propensities), and §6's cluster random
  effect are not formalized; neither is variance reduction for the general layer.
- **The limit law when the variance is infinite** (finding 2): the `√(K log K)` normal limit is
  not formalized.
- **§3.1** (projections to one level of unit, exposure-mapping redefinitions): prose about
  modelling choices.
- **§2 and §6**: the power-plant application, the 30 km cluster construction, the propensity
  model and the results.
- **Text after `\end{document}`**: dead draft material (formal `𝒫`-indexed equations, grant text,
  interference functions `g_j(A, T)`).

## Modules

- `Setting.lean`: interference sets, structured SUTVA, `ins`/`drop`/`sum_ins`, allocation
  strategies, eqs. (1)–(9), the one-unit reduction.
- `Mapping.lean`: block mappings and `partial_iff`, Figure 1, `𝒫`-indexed effects and double
  counting.
- `Estimator.lean`: key-associated weights, eqs. (10)–(16), §5.2 unbiasedness, finding 1, the
  2025 estimator for (8), (9) and `D̄E_ℳ`.
- `Bernoulli.lean`: §6's allocation, product sums, finding 3.
- `Observational.lean`: Assumptions 1–2 on a finite joint law, `obs_ipw`, `obs_hatYk`, `jointOf`.
- `Superpopulation.lean`: sample means of iid cluster observations (strong law, CLT), finite
  observation types, overlap in general spaces, the mixture over cluster sizes, the §5.2
  consistency and asymptotic normality of eq. (16) and the contrasts, and the counterexample of
  finding 2.
- `SuperpopulationGeneral.lean`: the known-propensity claim for general covariates: the law of a
  cluster under ignorability (`KnownPropensity`, `genLaw`), identification, consistency, and
  asymptotic normality for eq. (16) and the contrasts.
- `EstimatedPropensity.lean`: linear functionals of smooth stacked Z-estimators (asymptotic
  linearity, normality, the sandwich form, the stacked influence function), the intercept-only
  logistic instance with every hypothesis discharged, variance reduction, and the bridge to eq.
  (16) and the super-population estimand.
- `EstimatedSaturated.lean`: the saturated logistic instance (one parameter per size class and
  covariate value), with every hypothesis discharged, its correct specification, variance
  reduction, and the bridge to eq. (16).
- `DesignCLT.lean`: independent cluster designs, the finite-`K` Kolmogorov bound, the variance
  floor, the IPTW forms and the uniform CLT.
- `Witness.lean`: the `Clustered`, `General` and `Obs` witnesses and the counterexamples to eqs.
  (13) and (14).
- `WitnessAsym.lean`: the `Asym.Super` and `Asym.Design` witnesses.
- `WitnessGeneral.lean`: the `GeneralSuper.Wit` witness.
- `WitnessEstimated.lean`: the `Estimated.SatWit` and `Estimated.Wit` witnesses.
- `Paper.lean`: aliases by paper numbering.

## Upstream search

Run by the 2026-12-24 re-derivation reviewer; the declarations named here were opened and read when
the fixes were applied. Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-24-zp-rederiv-*.txt`
(`zest`, `roots`, `stable`, `ipw`).

| Ingredient | Verdict | Evidence |
|---|---|---|
| Strong law and CLT for iid real variables | present | Mathlib `Probability/StrongLaw.lean`, `Probability/CentralLimitTheorem.lean`; used through `sampleMean_ae_tendsto` and `sampleMean_clt` |
| Kolmogorov bound for independent summands | present | `ExperimentLib.Probability.rinottErr` with Causalean `Experimentation/DesignBased/IndepSummandsCLT.lean`, used |
| Asymptotic linearity of smooth Z-estimators | present | Causalean `Stat/MEstimation/SmoothZEstimator.lean` and `SmoothZEstimatorSampleFn.lean`, used |
| Consistency of Z- and M-estimators | present, not used | PaperLib `ProbabilityTheory.tendsto_measureReal_dist_ge_of_isApproxZEstimator` (`Statistics/Asymptotic/MEstimator.lean`: an identifiable zero and a uniform envelope that tends to 0 in probability); Causalean `mEstimator_consistent_of_glivenkoCantelli` and `mEstimator_consistent_of_bracketing` (`Stat/EmpiricalProcess/MEstimatorConsistency.lean`), combined with linearity in `zEstimator_asymLinear_of_extremum` (`Stat/MEstimation/ExtremumConsistency.lean`). The two proved models have explicit roots, so they do not need these |
| Existence of roots of an estimating equation | partial | the Poincaré–Miranda zero theorem, PaperLib `Topology/FixedPoint/AcuteAngleZero.lean`; no packaged existence of a consistent root was found (`roots` log) |
| `√(K log K)` normal limit with infinite variance | partial | PaperLib `Probability/CentralLimitTheorem/LindebergFeller.lean`, the array CLT, which would need a truncation argument (`stable` log) |
| Cluster inverse-propensity estimator under interference | absent | no match for `inverse probability weight` or `Tchetgen` (`ipw` log); the matches for `Hudgens` outside this repository include Causalean's two-stage designs, which randomize completely within groups and are not a covariate-based cluster propensity estimator |

## Statement grades

```yaml
- alias: "structured_sutva"
  label: "§3.2 Structured SUTVA"
  grade: "matched"
  back_translation: |
    Definition. S assigns to each outcome unit j a finite set T_j of interventional units; Yf_j is a real function of the full allocation z in {0,1}^N. "Structured SUTVA holds" means: for every j and all z, z', if z and z' agree on T_j then Yf_j(z) = Yf_j(z').
- alias: "structured_sutva_iff"
  label: "§3.2 Structured SUTVA"
  grade: "matched"
  back_translation: |
    For any finite sets N, M, sets T_j and full-allocation outcomes Yf: structured SUTVA holds iff there are functions Y_j on {0,1}^{T_j} with Yf_j(z) = Y_j(z restricted to T_j) for all j, z.
- alias: "structured_sutva_off_set"
  label: "§3.2 Structured SUTVA"
  grade: "side result"
  back_translation: |
    Assume structured SUTVA. For every j, every interventional unit i not in T_j, every allocation z and bits b, b': Yf_j(z with z_i := b) - Yf_j(z with z_i := b') = 0.
- alias: "partial_interference_def"
  label: "§3.2 Partial interference"
  grade: "matched"
  back_translation: |
    Definition. Given cluster labels cP(i) of the plants and cM(j) of the outcome units, the mapping t_ji = 1 iff cP(i) = cM(j).
- alias: "partial_interference"
  label: "§3.2 Partial interference"
  grade: "matched"
  back_translation: |
    For any maps cP: N -> kappa and cM: M -> kappa, define t_ji = 1 iff cP(i) = cM(j) and T_j = {i : t_ji = 1}. Then T_j = T_j' whenever cM(j) = cM(j'), and T_j and T_j' are disjoint whenever cM(j) and cM(j') differ.
- alias: "partial_interference_iff"
  label: "§3.2 Partial interference"
  grade: "side result"
  back_translation: |
    Let T: M x N -> {0,1} have every T_j nonempty. Then (T_j pairwise equal or disjoint) iff there are cluster maps cP: N -> 2^N and cM: M -> 2^N (labels are subsets of N) with t_ji = 1 iff cP(i) = cM(j).
- alias: "fig_1a"
  label: "Figure 1"
  grade: "matched"
  back_translation: |
    For the 4x3 matrix with rows (100), (100), (010), (001): every T_j has exactly one element, and the matrix is the block mapping with plant clusters (0,1,2) and outcome clusters (0,0,1,2).
- alias: "fig_1b"
  label: "Figure 1"
  grade: "matched"
  back_translation: |
    The 4x3 matrix with rows (110), (110), (001), (001) equals the block mapping with plant clusters (0,0,1) and outcome clusters (0,0,1,1).
- alias: "fig_1c"
  label: "Figure 1"
  grade: "matched"
  back_translation: |
    For the 4x3 matrix with rows (110), (110), (010), (011): its interference sets are not pairwise equal or disjoint; T_1 = {p1, p2}; and the set of outcome units whose interference set contains p2 is all four.
- alias: "fig_1c_not_block"
  label: "Figure 1"
  grade: "matched"
  back_translation: |
    For the matrix of fig_1c there are no maps cP: {3 plants} -> 2^{3 plants}, cM: {4 outcomes} -> 2^{3 plants} with the matrix equal to the block mapping of (cP, cM).
- alias: "single_unit"
  label: "§3.2 No interference (T = diag)"
  grade: "matched"
  back_translation: |
    Let pi be an allocation whose weights sum to one for every (j, i, a). If i is the only element of T_j, then for a in {0,1}: Ybar_j(A_i = a) := sum_s Y_j(a, s) pi_j,i,a(s) equals Y_j(the constant-a assignment on T_j).
- alias: "single_unit_DE"
  label: "§3.2 No interference (T = diag)"
  grade: "matched"
  back_translation: |
    Under the same hypotheses, DE_(i,j) := Ybar_j(A_i=1) - Ybar_j(A_i=0) = Y_j(1) - Y_j(0).
- alias: "single_unit_IE"
  label: "§3.2 No interference (T = diag)"
  grade: "matched"
  back_translation: |
    For two allocations pi, pi' with weights summing to one and T_j = {i}: Ybar_j(a; pi) - Ybar_j(a; pi') = 0 for each a.
- alias: "eq_1"
  label: "Equation (1)"
  grade: "matched"
  back_translation: |
    Definition. indCE_j(z, z') = Yf_j(z) - Yf_j(z') for two full allocations z, z'.
- alias: "eq_2"
  label: "Equation (2)"
  grade: "matched"
  back_translation: |
    Definition. For i in T_j and a in {0,1}: Ybar_j(A_i = a) = sum over assignments s of T_j minus {i} of Y_j(A_i = a, s) pi_{j,i,a}(s). Y_j is a function on {0,1}^{T_j}; pi_{j,i,a} is an arbitrary real function (it may differ across j, i, a).
- alias: "eq_3"
  label: "Equation (3)"
  grade: "matched"
  back_translation: |
    Definition. DE_(i,j) = Ybar_j(A_i = 1) - Ybar_j(A_i = 0), for i in T_j.
- alias: "eq_4"
  label: "Equation (4)"
  grade: "matched"
  back_translation: |
    Definition. IE^a_(i,j)(pi, pi') = Ybar_j(A_i = a; pi) - Ybar_j(A_i = a; pi'), for i in T_j.
- alias: "eq_5"
  label: "Equation (5)"
  grade: "matched"
  back_translation: |
    Definition. Ybar_j(a) = (sum over i in T_j of Ybar_j(A_i = a)) / |T_j|.
- alias: "eq_6"
  label: "Equation (6)"
  grade: "matched"
  back_translation: |
    For every j: DE_j := Ybar_j(1) - Ybar_j(0) equals (sum over i in T_j of DE_(i,j)) / |T_j|.
- alias: "eq_7"
  label: "Equation (7)"
  grade: "matched"
  back_translation: |
    For every j, a, pi, pi': IE^a_j := Ybar_j(a; pi) - Ybar_j(a; pi') equals (sum over i in T_j of IE^a_(i,j)) / |T_j|.
- alias: "eq_8"
  label: "Equation (8)"
  grade: "matched"
  back_translation: |
    Definition. Given a chosen unit i*(j) in T_j for each outcome unit j: DE* = (sum_j DE_(i*(j),j)) / |M|.
- alias: "eq_9"
  label: "Equation (9)"
  grade: "matched"
  back_translation: |
    Definition. IE*^a(pi, pi') = (sum_j IE^a_(i*(j),j)) / |M|.
- alias: "sec_4_3_DEi"
  label: "§4.3 Intervention-indexed effects"
  grade: "matched"
  back_translation: |
    Definition. With DE_(i,j) = 0 when i is not in T_j and D_i = {j : i in T_j}: DE_i = (sum over j in D_i of DE_(i,j)) / |D_i|, each j keeping its own allocation weights.
- alias: "sec_4_3_double_count"
  label: "§4.3 Intervention-indexed effects"
  grade: "side result"
  back_translation: |
    Set DE_(i,j) = 0 when i is not in T_j, D_i = {j : i in T_j}, DE_i = (sum_{j in D_i} DE_(i,j)) / |D_i|, DE_j = Ybar_j(1) - Ybar_j(0). Then sum_j |T_j| DE_j = sum_i |D_i| DE_i, for any outcomes and allocation.
- alias: "sec_4_3_biregular"
  label: "§4.3 Intervention-indexed effects"
  grade: "side result"
  back_translation: |
    If |T_j| = d for all j and |D_i| = d' for all i with d, d' nonzero, then (sum_j DE_j)/|M| = (sum_i DE_i)/|N|.
- alias: "eq_10"
  label: "Equation (10)"
  grade: "matched"
  back_translation: |
    Definition. For a map cM from outcome units to cluster labels, M^k = {j : cM(j) = k}: Ybar^k(a) = (sum_{j in M^k} Ybar_j(A_{i*(j)} = a)) / |M^k|.
- alias: "eq_11"
  label: "Equation (11)"
  grade: "matched"
  back_translation: |
    For every k: Ybar^k(1) - Ybar^k(0) = (sum_{j in M^k} DE_(i*(j),j)) / |M^k|.
- alias: "eq_12"
  label: "Equation (12)"
  grade: "matched"
  back_translation: |
    For every k, a, pi, pi': Ybar^k(a; pi) - Ybar^k(a; pi') = (sum_{j in M^k} IE^a_(i*(j),j)(pi, pi')) / |M^k|.
- alias: "eq_13"
  label: "Equation (13)"
  grade: "side result"
  back_translation: |
    Definition. DE*_K = (sum_k (Ybar^k(1) - Ybar^k(0))) / K, K the number of cluster labels.
- alias: "eq_14"
  label: "Equation (14)"
  grade: "side result"
  back_translation: |
    Definition. IE*_K^a = (sum_k (Ybar^k(a; pi) - Ybar^k(a; pi'))) / K.
- alias: "eq_13_weighted"
  label: "Equation (13)"
  grade: "repair"
  back_translation: |
    For every clustering cM of outcome units: DE* (the per-unit average over M) = sum_k (|M^k|/|M|) (Ybar^k(1) - Ybar^k(0)).
- alias: "eq_14_weighted"
  label: "Equation (14)"
  grade: "repair"
  back_translation: |
    IE*^a(pi, pi') = sum_k (|M^k|/|M|) (Ybar^k(a; pi) - Ybar^k(a; pi')).
- alias: "eq_13_equal_sizes"
  label: "Equation (13)"
  grade: "repair"
  back_translation: |
    If every cluster has exactly c > 0 outcome units, then DE* = DE*_K.
- alias: "eq_14_equal_sizes"
  label: "Equation (14)"
  grade: "repair"
  back_translation: |
    If every cluster has exactly c > 0 outcome units, then IE*^a = IE*_K^a.
- alias: "eq_13_counterexample"
  label: "Equation (13)"
  grade: "counterexample"
  back_translation: |
    Instance: 3 plants, 3 outcome units, clusters {0,0,1} on both sides, T_0 = T_1 = {p0,p1}, T_2 = {p2}, i*(j) = p_j, allocation product Bernoulli(1/2), Y_j(v) = c_j 1(v_{i*(j)} = 1) with c = (1,1,0). Then DE* = 2/3 and DE*_K = 1/2.
- alias: "eq_14_counterexample"
  label: "Equation (14)"
  grade: "counterexample"
  back_translation: |
    Instance: 3 plants, 3 outcome units, clusters {0,0,1} on both sides, T_0 = T_1 = {p0,p1}, T_2 = {p2}, i*(j) = p_j; Y_0 = 1(p1 treated), Y_1 = 1(p0 treated), Y_2 = 0; pi product Bernoulli(1/2), pi' product Bernoulli(1/4). For each a in {0,1}: IE*^a(pi, pi') (the per-unit average) = 1/6 and IE*_K^a(pi, pi') (the cluster average) = 1/8.
- alias: "eq_15"
  label: "Equation (15)"
  grade: "matched"
  back_translation: |
    Definition. Given a design D (any finite law on full allocations z), at realised z:
    Y_hat^k(a) = (1/|M^k|) sum_{j in M^k} 1(v_j,i* = a) pi_{j,i*,a}(v_j without i*) Y_j(v_j) / Pr_D(z restricted to T_j = v_j), where v_j = z restricted to T_j.
- alias: "eq_16"
  label: "Equation (16)"
  grade: "matched"
  back_translation: |
    Definition. Y_hat(a)(z) = (sum_k Y_hat^k(a)(z)) / K over all cluster labels k.
- alias: "assumption_1"
  label: "Assumption 1"
  grade: "matched"
  back_translation: |
    Definition. Design-form positivity: for every outcome unit j and every v in {0,1}^{T_j}, Pr_D(z restricted to T_j = v) is nonzero.
- alias: "assumption_1_obs"
  label: "Assumption 1"
  grade: "matched"
  back_translation: |
    Definition. For a finite joint law P of (type w, treatment z) and covariate map c: for all w, z with P(w) != 0, f(z | c(w)) != 0, where f(z|x) = P(c(W)=x, Z=z) / P(c(W)=x).
- alias: "assumption_2"
  label: "Assumption 2"
  grade: "matched"
  back_translation: |
    Definition. For all w, z: P(w,z) * P(c(W) = c(w)) = P(W = w) * P(c(W) = c(w), Z = z), i.e. Z is conditionally independent of the type W given c(W).
- alias: "sec_5_2_unbiased"
  label: "§5.2 Unbiasedness"
  grade: "matched"
  back_translation: |
    Fixed outcomes; D any design. Suppose for all j, v: if the key weight g_j(v) = 1(v_{i*}=a) pi(v_{-i*}|a) is nonzero then Pr_D(T_j = v) != 0. Then for every cluster k: E_D[Y_hat^k(a)] = Ybar^k(a).
- alias: "sec_5_2_unbiased_pop"
  label: "§5.2 Unbiasedness"
  grade: "matched"
  back_translation: |
    Under the same positivity: E_D[Y_hat(a)] = (sum_k Ybar^k(a)) / K.
- alias: "sec_5_2_DE"
  label: "§5.2 Unbiasedness"
  grade: "side result"
  back_translation: |
    Under positivity of the key weights for a = 1 and a = 0: E_D[Y_hat(1) - Y_hat(0)] = DE*_K.
- alias: "sec_5_2_IE"
  label: "§5.2 Unbiasedness"
  grade: "side result"
  back_translation: |
    Under positivity of the key weights for pi and pi' at a: E_D[Y_hat(a; pi) - Y_hat(a; pi')] = IE*_K^a(pi, pi').
- alias: "sec_5_2_identification"
  label: "§5.2 Unbiasedness"
  grade: "side result"
  back_translation: |
    One cluster, with every T_j equal to all interventional units N. (W, Z) has finite joint law P, c the covariate map; assume ignorability and positivity (all z on the support of W). Potential outcomes Y_j^W depend on the type. Then
    E_P[ (1/|M|) sum_j g_j(Z) Y_j^W(Z) / f(Z | c(W)) ] = E_P[ (1/|M|) sum_j Ybar_j^W(A_{i*} = a) ].
- alias: "sec_5_2_ipw"
  label: "§5.2 Unbiasedness"
  grade: "side result"
  back_translation: |
    (W, Z) finite with law P; G any real function of (w, z). Assume ignorability and f(z|c(w)) != 0 whenever P(w) != 0 and G(w,z) != 0. Then E[G(W,Z)/f(Z|c(W))] = E[sum_z G(W,z)].
- alias: "eq_8_estimator"
  label: "Equation (8)"
  grade: "side result"
  back_translation: |
    Under positivity of the key weights for a = 1 and a = 0: with Y_hat_u(a)(z) = (1/|M|) sum_j g^a_j(v_j) Y_j(v_j) / Pr_D(T_j = v_j), E_D[Y_hat_u(1) - Y_hat_u(0)] = DE* (per-unit average, eq. (8)).
- alias: "eq_9_estimator"
  label: "Equation (9)"
  grade: "side result"
  back_translation: |
    Under positivity of the key weights for pi and pi' at a: E_D[Y_hat_u(a; pi) - Y_hat_u(a; pi')] = IE*^a(pi, pi') (per-unit average).
- alias: "sec_4_2_DEbarM"
  label: "§4.2 Outcome-indexed effects"
  grade: "matched"
  back_translation: |
    Definition. (sum over j of DE_j) / |M|, with DE_j = Ybar_j(1) - Ybar_j(0).
- alias: "sec_4_2_IEbarM"
  label: "§4.2 Outcome-indexed effects"
  grade: "matched"
  back_translation: |
    Definition. For a in {0,1} and two allocations pi, pi': (sum over j of (Ybar_j(a; pi) - Ybar_j(a; pi'))) / |M|.
- alias: "sec_4_2_estimator"
  label: "§4.2 Outcome-indexed effects"
  grade: "side result"
  back_translation: |
    Assume Pr_D(T_j = v) != 0 for all j and v. With weights gbar^a_j(v) = (1/|T_j|) sum_{i in T_j} 1(v_i = a) pi_{j,i,a}(v_{-i}) and the per-unit weighting estimator: E_D[Y_hat(gbar^1) - Y_hat(gbar^0)] = (1/|M|) sum_j DE_j.
- alias: "sec_5_2_general_consistent"
  label: "§5.2 Asymptotics, known propensity"
  grade: "extra hypothesis"
  back_translation: |
    Setting GS: countably many size classes s; in class s the types w lie in any measurable space, with finite sets N_s of plants and M_s of outcome units and every T_j = N_s. A cluster observation is (s, w, z), z in {0,1}^{N_s}. R_s is a measure on the types of class s, c_s any covariate map, e_s(x, z) a real function. The law Q of an observation satisfies Q(class s, w in B, z) = integral over B of e_s(c_s(w), z) dR_s(w) for all s, z and measurable B, that is, given the type, z has probability e_s(c_s(w), z), which depends on the type only through the covariates. For all s, x, z: e_s(x, z) >= rho > 0 and sum_z e_s(x, z) = 1; allocation weights are at most 1 in absolute value; |Y| ≤ B; w tends to Y^w_j(v) and w tends to e_s(c_s(w), z) are measurable. h_a(s, w, z) = (1/|M_s|) sum_j g^a_j(z) Y^w_j(z) / e_s(c_s(w), z) with g^a the key weights; m_a = E[(1/|M_s|) sum_j Ybar^w_j(A_{i*} = a)].
    For independent, identically distributed X_0, X_1, ... with law Q: almost surely (1/K) sum_{first K} h_a(X_k) tends to m_a.
- alias: "sec_5_2_general_asymp_normal"
  label: "§5.2 Asymptotics, known propensity"
  grade: "extra hypothesis"
  back_translation: |
    Setting GS: countably many size classes s; in class s the types w lie in any measurable space, with finite sets N_s of plants and M_s of outcome units and every T_j = N_s. A cluster observation is (s, w, z), z in {0,1}^{N_s}. R_s is a measure on the types of class s, c_s any covariate map, e_s(x, z) a real function. The law Q of an observation satisfies Q(class s, w in B, z) = integral over B of e_s(c_s(w), z) dR_s(w) for all s, z and measurable B, that is, given the type, z has probability e_s(c_s(w), z), which depends on the type only through the covariates. For all s, x, z: e_s(x, z) >= rho > 0 and sum_z e_s(x, z) = 1; allocation weights are at most 1 in absolute value; |Y| ≤ B; w tends to Y^w_j(v) and w tends to e_s(c_s(w), z) are measurable. h_a(s, w, z) = (1/|M_s|) sum_j g^a_j(z) Y^w_j(z) / e_s(c_s(w), z) with g^a the key weights; m_a = E[(1/|M_s|) sum_j Ybar^w_j(A_{i*} = a)].
    For iid X_k with law Q and Z ~ N(0, Var h_a(X_0)): sqrt(K) ((1/K) sum_{first K} h_a(X_k) - m_a) tends to Z in distribution.
- alias: "sec_5_2_general_contrast_consistent"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Setting GS: countably many size classes s; in class s the types w lie in any measurable space, with finite sets N_s of plants and M_s of outcome units and every T_j = N_s. A cluster observation is (s, w, z), z in {0,1}^{N_s}. R_s is a measure on the types of class s, c_s any covariate map, e_s(x, z) a real function. The law Q of an observation satisfies Q(class s, w in B, z) = integral over B of e_s(c_s(w), z) dR_s(w) for all s, z and measurable B, that is, given the type, z has probability e_s(c_s(w), z), which depends on the type only through the covariates. For all s, x, z: e_s(x, z) >= rho > 0 and sum_z e_s(x, z) = 1; allocation weights are at most 1 in absolute value; |Y| ≤ B; w tends to Y^w_j(v) and w tends to e_s(c_s(w), z) are measurable. h_a(s, w, z) = (1/|M_s|) sum_j g^a_j(z) Y^w_j(z) / e_s(c_s(w), z) with g^a the key weights; m_a = E[(1/|M_s|) sum_j Ybar^w_j(A_{i*} = a)].
    For iid X_k with law Q, two arms a, a' and two allocations pi, pi': the difference of the two sample means converges almost surely to m_a(pi) - m_a'(pi').
- alias: "sec_5_2_general_contrast_asymp_normal"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Setting GS: countably many size classes s; in class s the types w lie in any measurable space, with finite sets N_s of plants and M_s of outcome units and every T_j = N_s. A cluster observation is (s, w, z), z in {0,1}^{N_s}. R_s is a measure on the types of class s, c_s any covariate map, e_s(x, z) a real function. The law Q of an observation satisfies Q(class s, w in B, z) = integral over B of e_s(c_s(w), z) dR_s(w) for all s, z and measurable B, that is, given the type, z has probability e_s(c_s(w), z), which depends on the type only through the covariates. For all s, x, z: e_s(x, z) >= rho > 0 and sum_z e_s(x, z) = 1; allocation weights are at most 1 in absolute value; |Y| ≤ B; w tends to Y^w_j(v) and w tends to e_s(c_s(w), z) are measurable. h_a(s, w, z) = (1/|M_s|) sum_j g^a_j(z) Y^w_j(z) / e_s(c_s(w), z) with g^a the key weights; m_a = E[(1/|M_s|) sum_j Ybar^w_j(A_{i*} = a)].
    For iid X_k with law Q, two arms a, a', two allocations pi, pi' and Z ~ N(0, Var(h_a(pi) - h_a'(pi'))): sqrt(K) times (the difference of the two sample means minus (m_a(pi) - m_a'(pi'))) tends to Z in distribution.
- alias: "sec_5_2_general_identification"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Setting GS: countably many size classes s; in class s the types w lie in any measurable space, with finite sets N_s of plants and M_s of outcome units and every T_j = N_s. A cluster observation is (s, w, z), z in {0,1}^{N_s}. R_s is a measure on the types of class s, c_s any covariate map, e_s(x, z) a real function. The law Q of an observation satisfies Q(class s, w in B, z) = integral over B of e_s(c_s(w), z) dR_s(w) for all s, z and measurable B, that is, given the type, z has probability e_s(c_s(w), z), which depends on the type only through the covariates. For all s, x, z: e_s(x, z) >= rho > 0 and sum_z e_s(x, z) = 1; allocation weights are at most 1 in absolute value; |Y| ≤ B; w tends to Y^w_j(v) and w tends to e_s(c_s(w), z) are measurable. h_a(s, w, z) = (1/|M_s|) sum_j g^a_j(z) Y^w_j(z) / e_s(c_s(w), z) with g^a the key weights; m_a = E[(1/|M_s|) sum_j Ybar^w_j(A_{i*} = a)].
    E_Q[h_a] = m_a.
- alias: "sec_5_2_superpop_mean"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Setting SP: finitely many size classes s; in class s a finite set of types w, plants N_s, outcome units M_s, every T_j = N_s. A cluster observation is (s, w, z). Law Q: s ~ weights W, then (w,z) ~ P_s. f_s is the true propensity of P_s given covariate c_s(w). h_a(s,w,z) = (1/|M_s|) sum_j g^a_j(z) Y^w_j(z) / f_s(z|c_s(w)) (g^a the key weights); m_a = E_Q[(1/|M_s|) sum_j Ybar^w_j(A_{i*}=a)]. 'A1-A2' means ignorability and positivity in every class with W(s) != 0.
    Under A1-A2: E_Q[h_a] = m_a.
- alias: "sec_5_2_consistent"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Setting SP: finitely many size classes s; in class s a finite set of types w, plants N_s, outcome units M_s, every T_j = N_s. A cluster observation is (s, w, z). Law Q: s ~ weights W, then (w,z) ~ P_s. f_s is the true propensity of P_s given covariate c_s(w). h_a(s,w,z) = (1/|M_s|) sum_j g^a_j(z) Y^w_j(z) / f_s(z|c_s(w)) (g^a the key weights); m_a = E_Q[(1/|M_s|) sum_j Ybar^w_j(A_{i*}=a)]. 'A1-A2' means ignorability and positivity in every class with W(s) != 0.
    Under A1-A2, for iid observations X_0, X_1, ... with law Q: almost surely (1/K) sum_{first K} h_a(X_k) tends to m_a.
- alias: "sec_5_2_asymp_normal"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Setting SP: finitely many size classes s; in class s a finite set of types w, plants N_s, outcome units M_s, every T_j = N_s. A cluster observation is (s, w, z). Law Q: s ~ weights W, then (w,z) ~ P_s. f_s is the true propensity of P_s given covariate c_s(w). h_a(s,w,z) = (1/|M_s|) sum_j g^a_j(z) Y^w_j(z) / f_s(z|c_s(w)) (g^a the key weights); m_a = E_Q[(1/|M_s|) sum_j Ybar^w_j(A_{i*}=a)]. 'A1-A2' means ignorability and positivity in every class with W(s) != 0.
    Same hypotheses, and Z ~ N(0, Var_Q h_a): sqrt(K) ((1/K) sum_{first K} h_a(X_k) - m_a) tends to Z in distribution.
- alias: "sec_5_2_DE_consistent"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Setting SP: finitely many size classes s; in class s a finite set of types w, plants N_s, outcome units M_s, every T_j = N_s. A cluster observation is (s, w, z). Law Q: s ~ weights W, then (w,z) ~ P_s. f_s is the true propensity of P_s given covariate c_s(w). h_a(s,w,z) = (1/|M_s|) sum_j g^a_j(z) Y^w_j(z) / f_s(z|c_s(w)) (g^a the key weights); m_a = E_Q[(1/|M_s|) sum_j Ybar^w_j(A_{i*}=a)]. 'A1-A2' means ignorability and positivity in every class with W(s) != 0.
    Under A1-A2, iid: the difference of the sample means of h_1 and h_0 converges almost surely to m_1 - m_0.
- alias: "sec_5_2_DE_asymp_normal"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Setting SP: finitely many size classes s; in class s a finite set of types w, plants N_s, outcome units M_s, every T_j = N_s. A cluster observation is (s, w, z). Law Q: s ~ weights W, then (w,z) ~ P_s. f_s is the true propensity of P_s given covariate c_s(w). h_a(s,w,z) = (1/|M_s|) sum_j g^a_j(z) Y^w_j(z) / f_s(z|c_s(w)) (g^a the key weights); m_a = E_Q[(1/|M_s|) sum_j Ybar^w_j(A_{i*}=a)]. 'A1-A2' means ignorability and positivity in every class with W(s) != 0.
    Under A1-A2, iid, Z ~ N(0, Var_Q(h_1 - h_0)): sqrt(K)((mean h_1 - mean h_0) - (m_1 - m_0)) tends to Z in distribution.
- alias: "sec_5_2_IE_consistent"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Setting SP: finitely many size classes s; in class s a finite set of types w, plants N_s, outcome units M_s, every T_j = N_s. A cluster observation is (s, w, z). Law Q: s ~ weights W, then (w,z) ~ P_s. f_s is the true propensity of P_s given covariate c_s(w). h_a(s,w,z) = (1/|M_s|) sum_j g^a_j(z) Y^w_j(z) / f_s(z|c_s(w)) (g^a the key weights); m_a = E_Q[(1/|M_s|) sum_j Ybar^w_j(A_{i*}=a)]. 'A1-A2' means ignorability and positivity in every class with W(s) != 0.
    For a second allocation pi' (h'_a, m'_a): mean of h_a minus mean of h'_a tends to m_a - m'_a almost surely.
- alias: "sec_5_2_IE_asymp_normal"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Setting SP: finitely many size classes s; in class s a finite set of types w, plants N_s, outcome units M_s, every T_j = N_s. A cluster observation is (s, w, z). Law Q: s ~ weights W, then (w,z) ~ P_s. f_s is the true propensity of P_s given covariate c_s(w). h_a(s,w,z) = (1/|M_s|) sum_j g^a_j(z) Y^w_j(z) / f_s(z|c_s(w)) (g^a the key weights); m_a = E_Q[(1/|M_s|) sum_j Ybar^w_j(A_{i*}=a)]. 'A1-A2' means ignorability and positivity in every class with W(s) != 0.
    Z ~ N(0, Var_Q(h_a - h'_a)): sqrt(K)((mean h_a - mean h'_a) - (m_a - m'_a)) tends to Z in distribution.
- alias: "sec_5_2_slln"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Generic: X_0, X_1, ... independent and identically distributed in any measurable space O, h: O -> R measurable with h(X_0) integrable. Then (1/K) sum_{first K} h(X_k) tends to E h(X_0) almost surely.
- alias: "sec_5_2_clt"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Generic: under a probability measure, X_k iid, h measurable with h(X_0) in L^2, Z ~ N(0, Var h(X_0)): sqrt(K)(mean_{first K} h(X_k) - E h(X_0)) tends to Z in distribution.
- alias: "sec_5_2_finite_variance"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Generic: if mu is a finite measure, X an a.e.-measurable observation with values in a finite set, h any function and p any exponent in [0, infinity], then h(X) is in L^p(mu).
- alias: "sec_5_2_overlap_variance"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Generic: mu finite; G, e measurable on O with |G| ≤ A and e >= rho > 0 everywhere; X a.e.-measurable. Then G(X)/e(X) is in L^2(mu).
- alias: "sec_5_2_overlap_clt"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Generic: X_k iid under a probability measure, G, e as above, Z ~ N(0, Var(G(X_0)/e(X_0))): sqrt(K)(mean of G(X_k)/e(X_k) - E[G(X_0)/e(X_0)]) tends to Z in distribution.
- alias: "sec_5_2_cluster_overlap_consistent"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Observations (s,w,z) with arbitrary (possibly infinite) sets of size classes and types, T_j = N_s, endowed with the discrete (all-subsets) sigma-algebra. Assume |pi| ≤ 1, |Y| ≤ B (B >= 0), and e_s(x,z) >= rho > 0 for all s, x, z, where e is ANY function. h(s,w,z) = (1/|M_s|) sum_j g^a_j(z) Y^w_j(z) / e_s(c_s(w), z). For iid X_k under a probability measure: mean_{first K} h(X_k) tends to E h(X_0) almost surely.
- alias: "sec_5_2_cluster_overlap_clt"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Same setting; Z ~ N(0, Var h(X_0)): sqrt(K)(mean_{first K} h(X_k) - E h(X_0)) tends to Z in distribution.
- alias: "sec_5_2_counterexample_law"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Law nu on N x {0,1}: nu{(n,1)} = q_n^2, nu{(n,0)} = q_n (1 - q_n), q_n = 2^-(n+1). ipw(n,A) = 2^(n+1) if A = 1, else 0.
    For every n: nu{(n,1)} = q_n q_n, nu{(n,0)} = q_n (1 - q_n), and for every m, q_m > 0 and 1 - q_m > 0.
- alias: "sec_5_2_counterexample_mean"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Law nu on N x {0,1}: nu{(n,1)} = q_n^2, nu{(n,0)} = q_n (1 - q_n), q_n = 2^-(n+1). ipw(n,A) = 2^(n+1) if A = 1, else 0.
    ipw is nu-integrable and its integral is 1.
- alias: "sec_5_2_counterexample"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Law nu on N x {0,1}: nu{(n,1)} = q_n^2, nu{(n,0)} = q_n (1 - q_n), q_n = 2^-(n+1). ipw(n,A) = 2^(n+1) if A = 1, else 0.
    ipw is not in L^2(nu).
- alias: "sec_5_2_design_kolmogorov_generic"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Independent cluster designs: K clusters, cluster k draws its assignment from its own finite law D_k, independently (product law). e_k is any function of cluster k's assignment, Y_hat = (1/K) sum e_k. Assume |e_k(a) - E e_k| ≤ B for all k, a and Var Y_hat > 0. Then for all s: |Pr((Y_hat - E Y_hat)/sqrt(Var Y_hat) ≤ s) - Phi(s)| ≤ r(B/(K sqrt(Var Y_hat))), where r(b) = b/sqrt(2 pi) + 16 sqrt(K) b^2 + 10 K b^3.
- alias: "sec_5_2_design_kolmogorov_ipw"
  label: "§5.2 Asymptotics, known propensity"
  grade: "extra hypothesis"
  back_translation: |
    Independent cluster designs: K clusters, cluster k draws its assignment from its own finite law D_k, independently (product law). Cluster k has its own N_k, M_k, sets T_j. e_k = (1/|M_k|) sum_j g_kj(v_j) Y_kj(v_j) / Pr_{D_k}(T_j = v_j). Assume G, B >= 0, rho > 0, |g| ≤ G, |Y| ≤ B, Pr_{D_k}(T_j = v) >= rho for all k, j, v, c > 0 and c ≤ K Var Y_hat. Target t = (1/K) sum_k (1/|M_k|) sum_j sum_v g_kj(v) Y_kj(v). Then for all s: |Pr((Y_hat - t)/sqrt(Var Y_hat) ≤ s) - Phi(s)| ≤ r(2(GB/rho)/sqrt(cK)).
- alias: "sec_5_2_design_kolmogorov"
  label: "§5.2 Asymptotics, known propensity"
  grade: "extra hypothesis"
  back_translation: |
    Independent cluster designs: K clusters, cluster k draws its assignment from its own finite law D_k, independently (product law). With key weights from allocations bounded by 1 in absolute value, |Y| ≤ B, Pr_{D_k}(T_j = v) >= rho > 0 everywhere, c > 0, c ≤ K Var Y_hat: for all s, |Pr((Y_hat - t)/sqrt(Var Y_hat) ≤ s) - Phi(s)| ≤ r(2B/rho / sqrt(cK)), t = (1/K) sum_k Ybar^k(a).
    Here Y_hat = (1/K) sum_k Y_hat^k(a), with Y_hat^k(a) = (1/|M_k|) sum_j g_kj(v_j) Y_kj(v_j) / Pr_{D_k}(T_j = v_j).
- alias: "sec_5_2_design_DE_kolmogorov"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Independent cluster designs: K clusters, cluster k draws its assignment from its own finite law D_k, independently (product law). Same hypotheses with the variance floor on the estimator D with weights g^1 - g^0: for all s, |Pr((D - t)/sqrt(Var D) ≤ s) - Phi(s)| ≤ r(2B/rho / sqrt(cK)), t = (1/K) sum_k (1/|M_k|) sum_j DE_(i*(j),j).
    Here D is the mean over clusters of the per-cluster average of (g^1 - g^0)(v_j) Y(v_j) / Pr_{D_k}(T_j = v_j).
- alias: "sec_5_2_design_clt"
  label: "§5.2 Asymptotics, known propensity"
  grade: "extra hypothesis"
  back_translation: |
    Fix B >= 0, rho > 0, c > 0. For every epsilon > 0 there is K0 such that for every finite family of clusters with K >= K0 (sizes, designs D_k, sets T_j, allocations with |pi| ≤ 1, keys, outcomes |Y| ≤ B, every Pr_{D_k}(T_j = v) >= rho, c ≤ K Var Y_hat(a), independent across clusters) and every s: |Pr((Y_hat(a) - (1/K) sum_k Ybar^k(a))/sqrt(Var Y_hat(a)) ≤ s) - Phi(s)| ≤ epsilon.
    Y_hat(a) is the mean over clusters of the key-weighted inverse-probability cluster estimates, and Ybar^k(a) the cluster average of the key-associated average potential outcomes.
- alias: "sec_5_2_design_variance"
  label: "§5.2 Asymptotics, known propensity"
  grade: "side result"
  back_translation: |
    Independent cluster designs D_k and any functions e_k: Var((1/K) sum_k e_k) = (sum_k Var_{D_k} e_k) / K^2.
- alias: "sec_6_allocation"
  label: "§6 Bernoulli allocation"
  grade: "matched"
  back_translation: |
    Definition. bern_alpha: pi_{j,i,a}(s) = product over k in T_j minus {i} of (alpha if s_k = 1 else 1 - alpha), for any real alpha, independent of a.
- alias: "sec_6_allocation_prob"
  label: "§6 Bernoulli allocation"
  grade: "side result"
  back_translation: |
    For every real alpha and every j, i, a: the sum over s of bern_alpha(s) equals 1.
- alias: "sec_5_1_average"
  label: "§5.1 Cluster average gloss"
  grade: "matched"
  back_translation: |
    Definition. With M^k = {j : cM(j) = k}: (sum over j in M^k of Ybar_j(A_{i*(j)} = a)) / |M^k|, a per-unit average whose key unit i*(j) depends on j.
- alias: "sec_5_1_not_implementable"
  label: "§5.1 Cluster average gloss"
  grade: "side result"
  back_translation: |
    pi has weights summing to one. Suppose plant k lies in T_j and T_j', k = i*(j), k != i*(j'), and the marginal under pi_{j',i*(j'),a} of the event s_k = a is not 1. Then there is no finite law G on full allocations such that for every outcome unit m and v in {0,1}^{T_m}: Pr_G(T_m = v) = 1(v_{i*(m)} = a) pi_{m,i*(m),a}(v_{-i*(m)}).
- alias: "sec_5_1_not_implementable_bern"
  label: "§5.1 Cluster average gloss"
  grade: "side result"
  back_translation: |
    With pi = bern_alpha, 0 < alpha < 1, and plant k in T_j and T_j' with k = i*(j), k != i*(j'): no joint law G on full allocations implies all the key-associated laws.
- alias: "sec_5_2_estimated_asymLinear"
  label: "§5.2 Asymptotics, estimated propensity"
  grade: "side result"
  back_translation: |
    Stacked Z-estimation in a finite-dimensional real inner-product space E: score psi_theta(x), target theta0, law P, and a regularity package (E psi_theta0 = 0, square integrable; psi differentiable in theta everywhere with derivative locally Lipschitz near theta0 with integrable envelope; J = E d psi at theta0 with a right inverse V^-1). Influence IF(x) = -V^-1 psi_theta0(x). Given an iid sample, estimators theta_n with theta_n tends to theta0 in probability and n^-1/2 sum_{first n} psi_{theta_n}(X_i) = o_p(1), and a continuous linear l: l(theta_n) is asymptotically linear with influence l(IF): E l(IF) = 0, E l(IF)^2 finite, sqrt(n)(l(theta_n) - l(theta0)) - n^-1/2 sum l(IF(X_i)) = o_p(1).
- alias: "sec_5_2_estimated_asymp_normal_general"
  label: "§5.2 Asymptotics, estimated propensity"
  grade: "side result"
  back_translation: |
    Stacked Z-estimation in a finite-dimensional real inner-product space E: score psi_theta(x), target theta0, law P, and a regularity package (E psi_theta0 = 0, square integrable; psi differentiable in theta everywhere with derivative locally Lipschitz near theta0 with integrable envelope; J = E d psi at theta0 with a right inverse V^-1). Influence IF(x) = -V^-1 psi_theta0(x). Under the same hypotheses plus a.e.-measurability of theta_n: sqrt(n)(l(theta_n) - l(theta0)) tends to N(0, E_P[l(IF)^2]) in distribution.
- alias: "sec_5_2_sandwich"
  label: "§5.2 Asymptotics, estimated propensity"
  grade: "side result"
  back_translation: |
    Stacked Z-estimation in a finite-dimensional real inner-product space E: score psi_theta(x), target theta0, law P, and a regularity package (E psi_theta0 = 0, square integrable; psi differentiable in theta everywhere with derivative locally Lipschitz near theta0 with integrable envelope; J = E d psi at theta0 with a right inverse V^-1). Influence IF(x) = -V^-1 psi_theta0(x). E[l(IF(x))^2] = E[((l o V^-1) psi_theta0(x))^2].
- alias: "sec_5_2_estimated_influence"
  label: "§5.2 Asymptotics, estimated propensity"
  grade: "side result"
  back_translation: |
    Stacked Z-estimation in a finite-dimensional real inner-product space E: score psi_theta(x), target theta0, law P, and a regularity package (E psi_theta0 = 0, square integrable; psi differentiable in theta everywhere with derivative locally Lipschitz near theta0 with integrable envelope; J = E d psi at theta0 with a right inverse V^-1). Influence IF(x) = -V^-1 psi_theta0(x). If continuous linear l, G satisfy l o J = G - l, then for every x: l(IF(x)) = l(psi_theta0(x)) + G(IF(x)).
- alias: "sec_5_2_estimated_consistent"
  label: "§5.2 Asymptotics, estimated propensity"
  grade: "weaker"
  back_translation: |
    Setting SAT: size classes s (finite), types w (finite), one plant per cluster (N_s has one element), covariates c_s(w) in a finite set C_s, law Q as a mixture W then P_s. Treatment A = the plant's bit. h_a^e = key-weighted statistic (1/|M_s|) sum_j g^a_j(z) Y^w_j(z) / e. Model: one logistic parameter per cell (s,x). Estimator: beta_hat_cell = logit(cell treated fraction) and tau_hat = sample mean of h_a evaluated at the fitted propensity; set to 0 (all coordinates) if any cell's sample fraction is not strictly in (0,1) (including empty cells). Assume ignorability in every s, W(s) > 0 for every s, and for every s and every x in C_s: 0 < Pr_{P_s}(c=x, A=1) < Pr_{P_s}(c=x). For iid clusters with law Q: tau_hat tends to m_a = E_Q[cluster average potential outcome] in probability.
- alias: "sec_5_2_estimated_asymp_normal"
  label: "§5.2 Asymptotics, estimated propensity"
  grade: "weaker"
  back_translation: |
    Setting SAT: size classes s (finite), types w (finite), one plant per cluster (N_s has one element), covariates c_s(w) in a finite set C_s, law Q as a mixture W then P_s. Treatment A = the plant's bit. h_a^e = key-weighted statistic (1/|M_s|) sum_j g^a_j(z) Y^w_j(z) / e. Model: one logistic parameter per cell (s,x). Estimator: beta_hat_cell = logit(cell treated fraction) and tau_hat = sample mean of h_a evaluated at the fitted propensity; set to 0 (all coordinates) if any cell's sample fraction is not strictly in (0,1) (including empty cells). Assume ignorability in every s, W(s) > 0 for every s, and for every s and every x in C_s: 0 < Pr_{P_s}(c=x, A=1) < Pr_{P_s}(c=x). sqrt(n)(tau_hat - m_a) tends to N(0, E_Q[(g0 - tau0 + Gbar_cell/(q_cell (1 - p_cell)) (A/p_cell - 1))^2]) in distribution, where q_cell = Pr(cell), p_cell = Pr(A=1|cell), g0 = h_a at the true-limit propensity, tau0 = E g0, Gbar_cell = E[1(cell) d/dbeta g_beta at beta = logit p_cell].
- alias: "sec_5_2_estimated_spec"
  label: "§5.2 Asymptotics, estimated propensity"
  grade: "side result"
  back_translation: |
    Setting SAT: size classes s (finite), types w (finite), one plant per cluster (N_s has one element), covariates c_s(w) in a finite set C_s, law Q as a mixture W then P_s. Treatment A = the plant's bit. h_a^e = key-weighted statistic (1/|M_s|) sum_j g^a_j(z) Y^w_j(z) / e. Model: one logistic parameter per cell (s,x). Estimator: beta_hat_cell = logit(cell treated fraction) and tau_hat = sample mean of h_a evaluated at the fitted propensity; set to 0 (all coordinates) if any cell's sample fraction is not strictly in (0,1) (including empty cells). Assume W(s) > 0 for all s and both treatments possible at every (s,x) (no ignorability). Then for every observation (s,w,z): the true propensity f_s(z | c_s(w)) equals the saturated logistic model at parameters beta0_cell = logit Pr_Q(A=1|cell).
- alias: "sec_5_2_estimated_variance"
  label: "§5.2 Asymptotics, estimated propensity"
  grade: "side result"
  back_translation: |
    Generic: finite observation type with law P, binary A, any real numerator num, any cell map into a finite set, with 0 < Pr(cell, A=1) < Pr(cell) for every cell. Let p_c, q_c, beta0_c = logit p_c, g0 = num (A/p_cell + (1-A)/(1-p_cell)), tau0 = E g0, Gbar_c = E[1(cell=c) d/dbeta g at beta0_c]. Then E[(g0 - tau0 + Gbar_cell/(q_cell(1-p_cell)) (A/p_cell - 1))^2] = Var(g0) - sum_c Gbar_c^2/(q_c p_c (1-p_c)).
- alias: "sec_5_2_estimated_variance_le"
  label: "§5.2 Asymptotics, estimated propensity"
  grade: "side result"
  back_translation: |
    Setting SAT: size classes s (finite), types w (finite), one plant per cluster (N_s has one element), covariates c_s(w) in a finite set C_s, law Q as a mixture W then P_s. Treatment A = the plant's bit. h_a^e = key-weighted statistic (1/|M_s|) sum_j g^a_j(z) Y^w_j(z) / e. Model: one logistic parameter per cell (s,x). Estimator: beta_hat_cell = logit(cell treated fraction) and tau_hat = sample mean of h_a evaluated at the fitted propensity; set to 0 (all coordinates) if any cell's sample fraction is not strictly in (0,1) (including empty cells). Assume W(s) > 0 and both treatments possible at every (s,x). Then the limit variance E[IF^2] of sec_5_2_estimated_asymp_normal is ≤ Var_Q(g0), g0 the statistic with the propensity logit-limit plugged in.
- alias: "sec_5_2_estimated_regularity"
  label: "§5.2 Asymptotics, estimated propensity"
  grade: "side result"
  back_translation: |
    A definition (data), not a theorem: for a finite observation type with law P, binary A, numerator num and cell map with 0 < Pr(c, A=1) < Pr(c) for every cell, it constructs the regularity package for the stacked score (s_{beta_cell} e_cell, g_{beta_cell} - tau) at theta0 = (beta0, tau0), including the explicit inverse Jacobian.
- alias: "sec_5_2_estimated_intercept_consistent"
  label: "§5.2 Asymptotics, estimated propensity"
  grade: "weaker"
  back_translation: |
    Setting INT: one plant per cluster, finite size classes and types; intercept-only logistic model (a single probability sigma(beta) of treatment for all clusters); beta_hat = logit(sample treated fraction), tau_hat = sample mean of the key-weighted statistic with that fitted propensity, 0 if the fraction is 0 or 1. Assume 0 < pbar = Pr_Q(A=1) < 1, ignorability and positivity in every class with W(s) != 0, and, on every observation of positive Q-probability, the true propensity equals the model at beta0 = logit pbar. Then for iid clusters: tau_hat tends to m_a in probability.
- alias: "sec_5_2_estimated_intercept_asymp_normal"
  label: "§5.2 Asymptotics, estimated propensity"
  grade: "weaker"
  back_translation: |
    Setting INT: one plant per cluster, finite size classes and types; intercept-only logistic model (a single probability sigma(beta) of treatment for all clusters); beta_hat = logit(sample treated fraction), tau_hat = sample mean of the key-weighted statistic with that fitted propensity, 0 if the fraction is 0 or 1. Assume 0 < pbar = Pr_Q(A=1) < 1, ignorability and positivity in every class with W(s) != 0, and, on every observation of positive Q-probability, the true propensity equals the model at beta0 = logit pbar. Then sqrt(n)(tau_hat - m_a) tends to N(0, E_Q[(g_{beta0} - tau0 + Gbar/(1 - pbar) (A/pbar - 1))^2]) in distribution.
- alias: "sec_5_2_estimated_intercept_variance"
  label: "§5.2 Asymptotics, estimated propensity"
  grade: "side result"
  back_translation: |
    Generic: finite observation law, binary A with 0 < pbar < 1, any numerator num. E[(g_{beta0} - tau0 + Gbar/(1-pbar) (A/pbar - 1))^2] = Var(g_{beta0}) - Gbar^2/(pbar(1-pbar)).
- alias: "sec_5_2_estimated_intercept_regularity"
  label: "§5.2 Asymptotics, estimated propensity"
  grade: "side result"
  back_translation: |
    A definition (data), not a theorem: for 0 < pbar < 1 it constructs the regularity package for the score (A/sigma(beta) - 1, g_beta - tau) at (logit pbar, E g_{logit pbar}), with explicit inverse Jacobian.
```

## Proof sketches

```yaml
- label: "§3.2 Structured SUTVA"
  sketch: |
    Structured SUTVA is the predicate `PSIM.BSUTVA`: allocations that agree on `T_j` give `m_j` the same outcome. The "or equivalently" form (`structuredSUTVA_iff`) takes `Y_j(v)` to be the outcome at any extension of the local assignment `v`, using `bsutva_factor`; the converse rewrites both sides through the restriction. A unit outside `T_j` has no effect (`indCE_update_not_mem`) because changing it leaves the allocation unchanged on `T_j`.
- label: "§3.2 Partial interference"
  sketch: |
    For a block mapping, `i` lies in `T_j` exactly when its cluster is the cluster of `m_j`. Two outcome units in the same cluster therefore have the same interference set, and a unit shared by two interference sets forces their clusters to be equal, so sets in different clusters are disjoint (`blockMap_same_diff`). The converse (`partial_iff`), for nonempty sets, labels each outcome unit by its set and each interventional unit by the set containing it, which disjointness makes well defined. The paper states no converse.
- label: "Figure 1"
  sketch: |
    The three 4 by 3 matrices are checked entry by entry: panels (a) and (b) equal block mappings for explicit clusterings. In panel (c) the sets of `m_1` and `m_3` overlap without being equal, so they are not equal-or-disjoint. By `partial_iff` it is then not a block mapping for any clustering.
- label: "§3.2 No interference (T = diag)"
  sketch: |
    When `p_i` is the only unit in `T_j`, every completion of `A_i = a` is the constant assignment `a`. The average in eq. (2) is then `Y_j(a)` times the total allocation weight, which is one. The direct effect is `Y_j(1) - Y_j(0)` and every indirect effect cancels.
- label: "Equation (1)"
  sketch: |
    A definition: the difference of `Y_j` at two allocations, first minus second (`indCE`). The text's example puts `a = 0` first while calling it the effect of treating, which reverses the sign.
- label: "Equation (2)"
  sketch: |
    A definition: the sum over assignments of the other units of `T_j` of the outcome times a researcher-chosen weight (`Yi`). The library lemma `sum_ins` rewrites it as a sum over local assignments with `A_i = a`.
- label: "Equation (3)"
  sketch: |
    A definition: the difference of the eq. (2) averages at `a = 1` and `a = 0` (`DEij`).
- label: "Equation (4)"
  sketch: |
    A definition: the difference of the eq. (2) averages under two allocation strategies, first minus second (`IEij`).
- label: "Equation (5)"
  sketch: |
    A definition: the mean over `p_i` in `T_j` of the eq. (2) averages (`YM`).
- label: "Equation (6)"
  sketch: |
    Both sides are finite sums over `T_j` divided by its size, so the difference of the two means is the mean of the differences (`DEj_eq`).
- label: "Equation (7)"
  sketch: |
    The same linearity as eq. (6), applied to two allocation strategies at a fixed `a` (`IEj_eq`).
- label: "Equation (8)"
  sketch: |
    A definition: the mean over outcome units of the direct effect of the key unit (`DEstar`). Beside it, `E_hatY_DEstar` shows that the unit-average estimator of the 2025 follow-up with key-associated weights is unbiased for it, from `PSIM.E_hatTau` and `sum_gAt_Y`.
- label: "Equation (9)"
  sketch: |
    A definition: the mean over outcome units of the key unit's indirect effect (`IEstar`). It is estimated without bias in the same way as eq. (8) (`E_hatY_IEstar`).
- label: "§4.2 Outcome-indexed effects"
  sketch: |
    Two definitions: the means over outcome units of the eq. (6) and eq. (7) effects (`DEbarM`, `IEbarM`). Beside them, averaging the weights of eq. (2) over `p_i` in `T_j` gives weights whose mean against `Y_j` is the eq. (5) average (`barY_gAvg`), so the 2025 estimator with these weights is unbiased for the population direct effect by `PSIM.E_hatTau`, under positivity of every assignment of every `T_j`. The paper gives no estimator for this quantity.
- label: "§4.3 Intervention-indexed effects"
  sketch: |
    The definition is the mean of the pairwise direct effects over the downwind set of a plant (`DEi`). Two facts beside it are not in the paper. `|T_j| DE_j` is the sum of the pairwise effects over `T_j`, and swapping the order of summation over the edges gives the sum over downwind sets (`sum_card_DEj_eq`). When all interference sets have size `d` and all downwind sets size `d'`, counting edges gives `M d = P d'`, so the two population averages agree (`DEbarM_eq_DEbarP`).
- label: "Equation (10)"
  sketch: |
    A definition: the mean over the outcome units of a cluster of the key-associated eq. (2) averages (`Ybark`).
- label: "Equation (11)"
  sketch: |
    The difference of two cluster means is the cluster mean of the differences (`DEk_eq`).
- label: "Equation (12)"
  sketch: |
    The same linearity for two allocation strategies (`IEk_eq`). The printed right side drops the second strategy, which the Lean statement keeps.
- label: "Equation (13)"
  sketch: |
    Grouping the unit average by cluster gives eq. (8) as the sum over clusters of `(|M^k|/M)` times the cluster effect (`DEstar_eq_weighted`), which equals the unweighted mean of eq. (13) when all clusters have the same positive size (`DEstar_eq_DEstarK`). On clusters of sizes 2 and 1 with unit effects (1, 1, 0) the two are 2/3 and 1/2 (`DEstar_ne_DEstarK`), so eq. (13) does not construct eq. (8) as printed.
- label: "Equation (14)"
  sketch: |
    The indirect effect has the same size-weighted identity (`IEstar_eq_weighted`) and the same equal-size case (`IEstar_eq_IEstarK`). On clusters of sizes 2 and 1, let the outcomes of the first cluster equal the treatment of the non-key plant and let the third outcome be 0. The unit effects between Bernoulli(1/2) and Bernoulli(1/4) are then 1/4, 1/4, and 0, so eq. (9) is 1/6 and eq. (14) is 1/8 (`IEstar_ne_IEstarK`). The repair is to weight cluster `k` by `|M^k|/M`.
- label: "Equation (15)"
  sketch: |
    A definition: the cluster mean of the inverse propensity weighted outcomes, written as the term `PSIM.wt` of the 2025 follow-up with key-associated weights (`hatYk`).
- label: "Equation (16)"
  sketch: |
    A definition: the mean of the cluster estimates over clusters (`hatYpop`).
- label: "Assumption 1"
  sketch: |
    A definition in two forms: every assignment of every interference set has positive probability under the assignment law (`FullPos`), and every treatment vector has positive propensity at every cluster type of positive mass (`Positivity`).
- label: "Assumption 2"
  sketch: |
    A definition: on a finite joint law of cluster type and treatment vector, the two are independent given the covariates, written without division (`Ignorable`).
- label: "§5.2 Unbiasedness"
  sketch: |
    Each weighted term has design mean equal to the sum of weight times outcome (`PSIM.E_wt`), which `sum_gAt_Y` identifies with the eq. (2) average; linearity gives eqs. (15) and (16) and the contrasts. Positivity is needed only where the weights are nonzero, and clusters may be dependent. Under ignorability, `obs_ipw` cancels the propensity cell by cell on a finite joint law, and `obs_hatYk` applies it to one cluster. The paper gives no proof and cites earlier work.
- label: "§5.2 Asymptotics, known propensity"
  sketch: |
    Given the cluster type, the treatment vector has the known propensity, so averaging eq. (15) over it cancels the propensity and leaves eq. (10) (`sum_mul_gIPW`); integrating over the type identifies the mean (`integral_gIPW`). The floor `ρ` and bounded outcomes make eq. (15) bounded by `B/ρ`, so the strong law and Mathlib's central limit theorem for iid summands apply (`consistent`, `asymp_normal`). On finitely many cluster types no floor is needed. Fixed population: independent cluster designs and Rinott's theorem with a diagonal dependency graph give a finite-`K` Kolmogorov bound under a variance floor (`indep_kolmogorov`, `design_clt`). Without a propensity floor, a law with covariate probability and propensity both `2^-(n+1)` gives an IPW statistic with mean one and infinite second moment (`not_memLp_ipw`).
- label: "§6 Bernoulli allocation"
  sketch: |
    The allocation is the product of Bernoulli weights over the other units of `T_j` (`bernAlloc`). The sum of a product over all assignments factors into a product of two-term sums, each equal to one (`bernAlloc_isProb`).
- label: "§5.1 Cluster average gloss"
  sketch: |
    The average the gloss describes is eq. (10), a per-unit average (`Ybark`). Beside it: if one joint design had all the key-associated laws as marginals, two outcome units sharing a plant would give it the same marginal law. A plant that is key for one is treated at `a` with probability one there, and with probability below one for the other, a contradiction (`not_implementable_key`, `not_implementable_bern`). This cautions against the prose gloss only.
- label: "§5.2 Asymptotics, estimated propensity"
  sketch: |
    In general, the estimator is a component of a stacked Z-estimator; Causalean's smooth Z-estimator linearization, given consistency and a negligible residual, yields the limit normal law with the sandwich variance (`component_tendsto_normal`). For the saturated logistic model, with one plant per cluster, the root is the logit of each cell's treated fraction, the strong law gives consistency, and the residual is eventually zero. Saturation makes the model correct (`sat_spec`), so the limit is centred at the estimand (`sat_identification`), with variance equal to the known-propensity variance minus a sum of squares (`sat_variance_reduction`). An intercept-only model is treated the same way for a constant propensity. The claim for a general correctly specified parametric model is not proved.
```

## Verification

Run on 2026-12-24 after the review fixes:

- `scripts/lake-locked.sh build ExperimentLib.Papers.ZiglerPapadogeorgou.Paper` succeeds. No full
  `lake build` was run.
- `scripts/axcheck.sh ZiglerPapadogeorgou`: 123 of 123 aliases use only the standard axioms, none is
  flagged vacuous, and no sequence label lacks a witness.
- `tests/test_exact_zigler_papadogeorgou.py`: 61 passed (56 before the review).
- The re-derivation review read the LaTeX source and the cited paper. A second reviewer, reading
  only the Lean, back-translated the 88 aliases that existed before the fixes. The entries for the
  aliases added or restated by the fixes (`partial_interference_def`, `partial_interference`,
  `sec_4_3_DEi`, `sec_4_2_DEbarM`, `sec_4_2_IEbarM`, `eq_14_counterexample`,
  `sec_5_2_general_*`, and `sec_5_1_average`) were written by the author of the fixes. A second
  reader then graded them from the Lean on 2026-12-24 and agreed with every grade.

## Licence

arXiv non-exclusive distribution licence (arXiv-1.0), verified on the arXiv abs page. The paper is not eligible for
formal-papers; it is listed under "Not eligible: third-party arXiv-1.0" in
`docs/notes/paperlib-contributions.md`.
