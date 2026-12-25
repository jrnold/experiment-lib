# Proof check: Su & Yan, "Scalable Network-Aware Experiment Design for Two-Sided Marketplaces" (arXiv:2606.08923)

LinkedIn's EgoCluster V3 and MultiEgoCluster. Linear: JRN-617. Lean:
`ExperimentLib/Papers/SuYan/` (namespace `SuYan`), sorry-free, standard axioms only.

Read from: LaTeX source (`~/data/experiment-lib/papers/2606.08923/src/kdd2016_paper_camera_acm_updated.tex`,
arXiv v1). This is how the outline backfill and the 2026-12-24 review read it. How the original
check read the paper is unrecorded. **Only the arXiv version has been read, not the published KDD
version, so every finding below is about arXiv v1.** (arXiv v2 differs only in layout, DOI, running
head, bibliography file, and rewording, by the reviewer's diff.) The v1 source prints the DOI
10.1145/3770855.3818478; the arXiv abstract page and the v2 source give 10.1145/3770855.3828560,
which the records use.

## Summary

The paper has one stated theorem (Appendix, per-iteration optimality of the alter assignment)
and two derivations presented as results: the residual-spillover bias correction (§6.3 to §6.4)
and the site-wide impact (SWI) reweighting (§6.5). The clustering algorithms (§4 to §5) are
heuristics, and only the argmax step that the theorem is about is formalized.

In arXiv v1:

- The appendix theorem is true, and its proof is correct (Lean, `olr_argmax_le`).
- The §6.3 expectation identity `E[μ̂_naive] = τ n̄ (α_T − α_C)` is false as printed (Lean). With
  three egos assigned independently with probability 0.5, as in the paper's Step 3, and both arms
  nonempty, 0/1 weights, the argmax rule with no ties, and zero baseline, `E[μ̂_naive] = 2τ/3` and
  the formula gives `10τ/27`. Paired and completely randomized examples fail as well.
- The failure is in the unweighted `α`. With the OLR shares that §6.4 tells the reader to compute,
  the identity and the corrected estimator hold in the large-sample limit under independent
  assignment without filtering (hand derivation from an exact Lean error formula). So the practical
  method survives in that case, and the severity is moderate.
- The §6.4 Interpretation paragraph contradicts the displayed estimator (Lean): its factor
  `1/(α̂_T − α̂_C)` omits `n̄`. The display estimates the per-alter `τ`; the paragraph's quantity
  estimates the ego-level effect `τ n̄`.
- The §6.5 reweighting identity is exact (Lean). SWI recovers the population ATE when every stratum
  estimate equals its population CATE. Its stratum contrasts are not corrected for spillover.
- §9.1's 0% expected difference is right (Lean), but `τ` is not unidentified under individual
  alter randomization: a simple statistic is unbiased for it under the paper's §6.2 model (Lean).

## Paper outline

Statements are copied by line range from the v1 LaTeX, macros as written.

```yaml
estimand: tau, the treatment effect per treated alter (§6.1); for §6.5, the site-wide (population)
  average effect on egos
settings:
  ego-randomization:
    random: the ego assignment (and, through the clustering rule and filtering, the alter assignment
      and analysed ego set)
    fixed: the bipartite graph w and baseline outcomes Y_i(0)
    law: independent assignment of each ego to T or C with probability 0.5 (Step 3 of §4.1)
    results:
    - §4.1 random ego assignment and argmax step
    - §6.3 expectation identity
    - §6.3 baseline balance after filtering
    - §6.3 attenuation claim
    - §6.4 corrected estimator
  population-reweighting:
    random: not specified by the paper
    fixed: stratum definitions and population counts N_s^pop
    law: not specified; CATEs are per-stratum conditional effects
    results:
    - §6.5 reweighting identity
    - §6.5 SWI generalizes
    - §6.5 trimming
    - §6.5 confidence interval
    - §6.5 bootstrap and ablation
  individual-randomization:
    random: alter (or unit) treatment
    fixed: the bipartite graph
    law: individual randomization, roughly 50/50; no probability law is written out
    results:
    - §9.1 alter randomization
    - §9.1 identification claim
    - §9.3 Horvitz-Thompson estimator
  deterministic:
    random: nothing
    fixed: surviving ego set, ego variants, and weights
    law: none
    results:
    - Appendix theorem
results:
- label: §3.1 experimental setting
  kind: definition
  source: own
  statement: |
    We work with a bipartite network $G = (E \cup A, W)$ where $E$ represents egos (one side of the marketplace, e.g., creators) and $A$ represents alters (the other side, e.g., viewers). Weighted edges $w_{ij}$ capture the strength of past interactions (e.g., number of feed impressions). Our goal is to assign egos to treatment ($T$) or control ($C$) groups such that: (1) spillover is minimized, (2) coverage is preserved, and (3) power is maximized.

    Once egos are assigned, alters inherit their ego's treatment assignment based on the clustering algorithm. During the experiment, egos remain in control while alters receive treatment/control variants. The treatment effect is measured on egos.
  inherits: []
  depends_on: []
  readings: []
- label: §3.2 alter assignment and loss rate
  kind: definition
  source: own
  statement: |
    EgoCluster V2 \cite{wesu2024improving} assigns alters to egos based on strongest connections. For each alter $j$, it computes aggregated interaction weights to treatment and control egos, then assigns the alter to the variant with higher aggregated weight:
    \begin{equation}
    \text{variant}(j) = \arg\max_{v \in \{T, C\}} \sum_{i \in v} w_{ij}.
    \end{equation}
    This approach generates 5$\times$ more clusters than V1 but leaves spillover high ($\approx$20--30\% loss rate at cluster creation). The loss rate is defined as the fraction of an ego's total alter weight that is assigned to the opposite variant:
    \begin{equation}
    \label{eq:loss_rate}
    \text{LR}_i := \frac{\sum_{j: \text{variant}(j) \neq \text{variant}(i)} w_{ij}}{\sum_{j} w_{ij}}.
    \end{equation}
    The overall loss rate (OLR) aggregates individual ego loss rates weighted by their total connection weights.
  inherits:
  - §3.1 experimental setting
  depends_on: []
  readings:
  - choice: tie-breaking in the argmax
    reading: the paper does not say; the Lean sends ties to treatment
    evidence: eq. (1) and the appendix proof write argmax with no tie rule
  - choice: what the overall loss rate is
    reading: total loss weight over total weight, sum_i loss_weights_i / sum_i total_weights_i
    evidence: line 213 (weighted aggregate of LR_i) and the OLR_T0 display in §4.5
- label: §4.1 random ego assignment and argmax step
  kind: definition
  source: own
  statement: |
    \paragraph{Step 3: Random Ego Assignment.} Randomly assign remaining egos to treatment or control variants with probability 0.5 each. Critically, this assignment is performed \textbf{once} at the beginning and persisted using checkpointing to prevent data loss during iterative processing.

    \paragraph{Step 4: Initial Clustering (Iteration 0).} Apply the EgoCluster V2 clustering algorithm:
    \begin{itemize}
        \item For each alter $j$, compute aggregated weights to treatment egos ($W_T(j)$) and control egos ($W_C(j)$)
        \item Assign $j$ to variant $\arg\max(W_T(j), W_C(j))$
        \item Within the assigned variant, assign $j$ to the ego with the highest individual weight
    \end{itemize}
    This per-alter argmax rule is optimal given a fixed set of active egos
    (Theorem~\ref{thm:alter_optimality}), which is the property V3 exploits:
    each iteration re-applies it to a shrinking, higher-quality ego set, so
    the per-iteration clustering remains optimal conditional on the surviving egos.
  inherits:
  - §3.1 experimental setting
  - §3.2 alter assignment and loss rate
  depends_on: []
  readings:
  - choice: the law of the random assignment
    reading: each remaining ego is assigned independently, T with probability 0.5, once, before filtering
    evidence: Step 3; 'Bernoulli randomization' appears only for the individual-level comparison
      in the conclusion, so independence is the natural reading and is not spelled out
- label: §4.5 overall loss rate
  kind: definition
  source: own
  statement: |
    \paragraph{1. Loss Rate at T0 (Cluster Creation Time).} The overall loss rate computed immediately after clustering, using the same graph used for clustering. This measures how well the algorithm minimizes spillover given the input network structure.

    \begin{equation}
    \text{OLR}_{T0} = \frac{\sum_{i \in E} \text{loss\_weights}_i}{\sum_{i \in E} \text{total\_weights}_i}.
    \end{equation}
  inherits:
  - §3.2 alter assignment and loss rate
  depends_on: []
  readings: []
- label: §6.1 notation
  kind: definition
  source: own
  statement: |
    For each ego $i$, let:
    \begin{itemize}
        \item $Y_i$: Observed outcome for ego $i$
        \item $n_i^T$: Number of treatment-assigned alters connected to ego $i$
        \item $n_i^C$: Number of control-assigned alters connected to ego $i$
        \item $n_i = n_i^T + n_i^C$: Total alters connected to ego $i$
        \item $\tau$: True treatment effect per alter
    \end{itemize}
  inherits:
  - §3.1 experimental setting
  depends_on: []
  readings:
  - choice: counts or weights
    reading: n_i^T and n_i are alter counts (0/1 weights)
    evidence: §6.1 says 'number of alters', while OLR in §3.2 and §4.5 is weighted by w_ij; the paper
      does not reconcile the two
- label: §6.2 outcome model
  kind: assumption
  source: own
  statement: |
    Under the potential outcomes framework with one-hop interference, ego $i$'s outcome depends on the number of treated vs. control alters it receives:
    \begin{equation}
    Y_i = Y_i(0) + \tau \cdot n_i^T.
    \end{equation}
    where $Y_i(0)$ is the baseline outcome with no treated alters, and $\tau$ captures the marginal effect of each treated alter.

    For a treatment-assigned ego ($i \in T$), ideally all alters would be treated ($n_i^T = n_i$), yielding $Y_i = Y_i(0) + \tau \cdot n_i$. However, due to spillover, some alters may be assigned to control, so $n_i^T < n_i$.
  inherits:
  - §6.1 notation
  depends_on: []
  readings: []
- label: §10.1 assumptions
  kind: assumption
  source: own
  statement: |
    \paragraph{One-Hop Interference.} We assume spillover effects propagate only one hop (from treated alters to egos). In highly interconnected networks, multi-hop effects may exist but are not modeled.

    \paragraph{Additive Spillover.} The bias correction assumes spillover effects are additive in the number of treated alters. Saturation effects (where additional treated alters have diminishing impact) would require modified corrections.

    \paragraph{Network Stability.} We assume the network structure remains stable during the experiment. Our 85\% stability rate validates this for 14-day experiments, but longer experiments may require dynamic reclustering.

    \paragraph{Feature-Based Stratification.} SWI estimation assumes that stratification features capture the relevant heterogeneity between experimental and population samples.
  inherits: []
  depends_on: []
  readings: []
- label: §6.3 naive estimator and alpha
  kind: definition
  source: own
  statement: |
    The naive ATE estimator compares mean outcomes between treatment and control egos:
    \begin{equation}
    \hat{\mu}_Y^{\text{naive}} = \frac{1}{|T|} \sum_{i \in T} Y_i - \frac{1}{|C|} \sum_{i \in C} Y_i.
    \end{equation}

    Let $\alpha_T = \mathbb{E}[n_i^T / n_i | i \in T]$ be the average fraction of treatment alters for treatment egos (ideally 1, but less due to spillover), and $\alpha_C = \mathbb{E}[n_i^T / n_i | i \in C]$ be the same for control egos (ideally 0, but positive due to spillover).
  inherits:
  - §6.1 notation
  - §6.2 outcome model
  depends_on:
  - §4.1 random ego assignment and argmax step
  readings:
  - choice: what the expectation in alpha_T averages over
    reading: the paper does not say (over egos in an arm, over the randomization, or both)
    evidence: line 422 writes E[n_i^T/n_i | i in T] and calls it an average fraction
  - choice: what n-bar is
    reading: the mean number of alters per experimental ego, pooled over both arms
    evidence: line 427, 'the average number of alters per ego'
- label: §6.3 expectation identity
  kind: result
  source: own
  statement: |
    Then, the expected naive ATE is:
    \begin{equation}
    \mathbb{E}[\hat{\mu}_Y^{\text{naive}}] = \tau \cdot \bar{n} \cdot (\alpha_T - \alpha_C).
    \end{equation}
    where $\bar{n}$ is the average number of alters per ego. Note that $(\alpha_T - \alpha_C) < 1$ due to spillover, so the naive estimator is attenuated.
  inherits:
  - §3.1 experimental setting
  - §6.1 notation
  - §6.2 outcome model
  - §10.1 assumptions
  depends_on:
  - §4.1 random ego assignment and argmax step
  - §6.3 naive estimator and alpha
  readings:
  - choice: equality or approximation
    reading: exact equality of expectations
    evidence: the display has '=' and no approximation, limit, or large-sample qualifier
  - choice: degree homogeneity or independence of n_i and n_i^T/n_i
    reading: not assumed
    evidence: no such condition appears in the setup, §6, §10.1, or the appendices. The introduction
      (line 155) calls the correction 'a theoretical framework to correct ATE estimates for residual
      interference based on graph structure assumptions', but no graph assumption is ever stated
  - choice: baseline balance of the analysed (filtered) egos
    reading: needed for the display and not stated
    evidence: §6.2 puts no condition on Y_i(0); §4.2 filters egos within variant-by-feature strata
      after assignment
- label: §6.3 baseline balance after filtering
  kind: result
  source: own
  statement: |
    \paragraph{Step 3: Random Ego Assignment.} Randomly assign remaining egos to treatment or control variants with probability 0.5 each. Critically, this assignment is performed \textbf{once} at the beginning and persisted using checkpointing to prevent data loss during iterative processing.

    EgoCluster V3 implements stratified filtering based on ego features that capture platform tenure, engagement level, and activity patterns. Within each stratum defined by the cross-product of variant and feature buckets, we independently identify the top $s\%$ of egos by loss (where $s$ is the step size, typically 10\%). This ensures balanced filtering across ego subpopulations.
  inherits:
  - §3.1 experimental setting
  - §6.1 notation
  - §6.2 outcome model
  - §10.1 assumptions
  depends_on:
  - §4.1 random ego assignment and argmax step
  - §6.3 expectation identity
  readings:
  - choice: whether the paper claims this
    reading: no such claim or assumption is printed; this label names a hypothesis the §6.3 identity
      needs. The quoted text is the nearest the paper comes (random assignment, then stratified filtering)
    evidence: search of the whole source for words on balance and assumptions finds only 'balanced filtering
      across ego subpopulations' and 'imbalanced experiments' (§4.2) and §10.1
- label: §6.3 attenuation claim
  kind: result
  source: own
  statement: |
    where $\bar{n}$ is the average number of alters per ego. Note that $(\alpha_T - \alpha_C) < 1$ due to spillover, so the naive estimator is attenuated.
  inherits:
  - §3.1 experimental setting
  - §6.1 notation
  - §6.2 outcome model
  - §10.1 assumptions
  depends_on:
  - §6.3 naive estimator and alpha
  - §6.3 expectation identity
  readings:
  - choice: which alpha, and strictness
    reading: alpha_T - alpha_C < 1 whenever there is residual spillover
    evidence: '''due to spillover''; the Lean proves it for the unweighted alpha in each realization'
  - choice: what the naive estimator is attenuated relative to
    reading: the value the same arms would give with no spillover, baseline difference plus tau
      times the treatment arm's mean degree
    evidence: §6.2 describes the ideal as n_i^T = n_i for treated egos; §6.3 calls alpha_C = 0 ideal
- label: §6.4 corrected estimator
  kind: result
  source: own
  statement: |
    The corrected ATE estimator accounts for the incomplete treatment separation:
    \begin{equation}
    \hat{\tau}^{\text{corrected}} = \frac{\hat{\mu}_Y^{\text{naive}}}{\bar{n} \cdot (\hat{\alpha}_T - \hat{\alpha}_C)}.
    \end{equation}
    where $\hat{\alpha}_T$ and $\hat{\alpha}_C$ are estimated from the clustering assignment:
    \begin{align}
    \hat{\alpha}_T &= 1 - \text{OLR}_T, \\
    \hat{\alpha}_C &= \text{OLR}_C.
    \end{align}

    Here, $\text{OLR}_T$ is the overall loss rate for treatment egos (fraction of their alter weight in control), and $\text{OLR}_C$ is the loss rate for control egos (fraction in treatment).

    \paragraph{Interpretation.} The correction inflates the observed effect by the factor $1/(\hat{\alpha}_T - \hat{\alpha}_C)$. When spillover is low, $\hat{\alpha}_T \approx 1$ and $\hat{\alpha}_C \approx 0$, so the correction factor approaches 1. With high spillover (e.g., $\hat{\alpha}_T = 0.8$, $\hat{\alpha}_C = 0.2$), the correction factor is $1/0.6 \approx 1.67$.
  inherits:
  - §3.1 experimental setting
  - §6.1 notation
  - §6.2 outcome model
  - §10.1 assumptions
  depends_on:
  - §3.2 alter assignment and loss rate
  - §6.3 naive estimator and alpha
  - §6.3 expectation identity
  readings:
  - choice: the estimand
    reading: the per-alter effect tau
    evidence: §6.1 defines tau as the effect per treated alter; the text calls the result 'the corrected
      ATE estimator'
  - choice: the correction factor in the Interpretation paragraph
    reading: as printed, 1/(alpha_T - alpha_C). This contradicts the display, which also divides
      by n-bar, and is recorded as an error, not as a reading
    evidence: line 443 against line 433; with n-bar omitted the quantity is an ego-level full-treatment
      effect, not tau
  - choice: finite-sample properties of the ratio
    reading: none claimed; the paper asserts neither unbiasedness nor consistency
    evidence: §6.4 prints no property of the estimator beyond 'accounts for the incomplete treatment
      separation'
- label: §6.5 reweighting identity
  kind: result
  source: own
  statement: |
    \paragraph{Step 2: Compute CATEs.} For each stratum $s$ defined by the cross-product of bucket values, compute the conditional ATE:
    \begin{equation}
    \hat{\tau}_s = \bar{Y}_s^T - \bar{Y}_s^C.
    \end{equation}
    where $\bar{Y}_s^T$ and $\bar{Y}_s^C$ are the mean outcomes for treatment and control egos in stratum $s$.

    \paragraph{Step 3: Compute Population Weights.} For each stratum $s$, compute the population weight:
    \begin{equation}
    w_s = \frac{N_s^{\text{pop}}}{\sum_{s'} N_{s'}^{\text{pop}}}.
    \end{equation}
    where $N_s^{\text{pop}}$ is the count of egos in stratum $s$ in the full population (including filtered egos).

    \paragraph{Step 4: Compute Weighted SWI.} The site-wide impact is the weighted average of CATEs:
    \begin{equation}
    \hat{\tau}^{\text{SWI}} = \sum_s w_s \cdot \hat{\tau}_s.
    \end{equation}

    This approach ensures that the estimated effect reflects the composition of the full population, not just the experimental sample. Strata with many filtered egos (high $w_s$ but few observations) receive appropriate upweighting.
  inherits: []
  depends_on: []
  readings:
  - choice: whether an identity is stated
    reading: no population identity is printed; the identity formalized (population ATE = sum_s w_s
      tau_s) is the standard one behind the Step 4 estimator
    evidence: lines 461-472 define weights and the estimator only
- label: §6.5 SWI generalizes
  kind: result
  source: own
  statement: |
    Besides the unaccounted spillover effects, another challenge for reporting the site-wide impact is underrepresentativity introduced by the clustering procedure.

    Because filtering removes certain types of egos (particularly those with high network connectivity), the remaining ego sample may not be representative of the full creator population. To estimate the site-wide impact, we need to reweight the experimental sample to match the population.

    We employ Conditional Average Treatment Effects (CATEs) with Coarsened Exact Matching (CEM) weighting:

    This approach ensures that the estimated effect reflects the composition of the full population, not just the experimental sample. Strata with many filtered egos (high $w_s$ but few observations) receive appropriate upweighting.

    \paragraph{Feature-Based Stratification.} SWI estimation assumes that stratification features capture the relevant heterogeneity between experimental and population samples.
  inherits:
  - §10.1 assumptions
  depends_on:
  - §6.5 reweighting identity
  - §6.4 corrected estimator
  readings:
  - choice: what 'reflects the composition of the full population' claims
    reading: the SWI estimator targets the population ATE when strata capture the heterogeneity,
      so each stratum estimate stands for its population CATE
    evidence: line 472 with the Feature-Based Stratification assumption of §10.1
  - choice: whether stratum contrasts are spillover-corrected
    reading: they are the raw difference in means of eq. (hat tau_s)
    evidence: Step 2 prints bar Y_s^T - bar Y_s^C and §6.5 never refers to the §6.4 estimator in
      its steps
- label: §6.5 trimming
  kind: result
  source: own
  statement: |
    \paragraph{Trimming (Optional).} For strata with very few observations (insufficient for reliable CATE estimation), we can trim by excluding them from the weighted average and adjusting weights accordingly.
  inherits: []
  depends_on:
  - §6.5 reweighting identity
  readings:
  - choice: the estimand after trimming
    reading: not stated
    evidence: the paragraph says only to exclude strata and adjust weights
- label: Appendix theorem
  kind: result
  source: own
  statement: |
    \begin{theorem}[Per-Iteration Optimality of Alter Assignment]
    \label{thm:alter_optimality}
    For any fixed set of active egos $E$ partitioned into treatment and control,
    the alter-assignment rule used by EgoCluster V3
    within each iteration on the surviving ego set minimizes the overall loss
    rate. Consequently, each V3 iteration produces an assignment that is optimal
    conditional on the egos remaining after filtering.
    \end{theorem}

    \begin{proof}
    Fix any iteration's surviving ego set $E$ partitioned into $T$ and $C$.
    Consider any alter $j$ connected to egos in both variants, and let
    $W_T(j) = \sum_{i \in T} w_{ij}$ and $W_C(j) = \sum_{i \in C} w_{ij}$.

    The alter-assignment rule assigns $j$ to variant\\
    $v^*(j) = \arg\max(W_T(j), W_C(j))$. The loss contribution from $j$ is the
    weight to egos in the opposite variant:
    \begin{equation}
    \text{Loss}(j) = \begin{cases}
    W_C(j) & \text{if } v^*(j) = T, \\
    W_T(j) & \text{if } v^*(j) = C.
    \end{cases}
    \end{equation}

    By construction, $v^*(j)$ minimizes $\text{Loss}(j)$ for each alter
    independently. Because the overall loss is the sum $\sum_j \text{Loss}(j)$ of
    per-alter losses, and each term is minimized by an independent choice, the
    alter-assignment rule attains the minimum overall loss rate for the given
    ego set $E$. Since EgoCluster V3 applies this rule on the surviving ego set
    in every iteration, each iteration's clustering is optimal conditional on
    the egos that remain after filtering.
    \end{proof}
  inherits:
  - §3.1 experimental setting
  depends_on:
  - §3.2 alter assignment and loss rate
  - §4.1 random ego assignment and argmax step
  readings:
  - choice: the class optimized over
    reading: all maps from alters to {T, C}, for a fixed surviving ego set and fixed ego variants
    evidence: the proof minimizes each alter's loss independently
  - choice: the number of the theorem
    reading: the appendix theorem (Theorem thm:alter_optimality, printed in the appendix section
      on proofs)
    evidence: it is the only theorem in the source
- label: §9.1 alter randomization
  kind: result
  source: own
  statement: |
    Randomizing alters individually maximizes sample size but creates severe spillover. Each ego receives a roughly 50/50 mix of treatment and control alters, eliminating any treatment/control separation at the ego level. For example, in the creator-viewer marketplace, each creator would receive mixed feedback from both treatment and control viewers; similarly, in the job marketplace, each job poster would receive applications from both treatment and control job seekers. Consequently, we would expect to observe 0\% treatment effect on ego metrics in such an experiment, regardless of the true causal impact.
  inherits:
  - §6.2 outcome model
  depends_on: []
  readings:
  - choice: what '0% treatment effect' means
    reading: the expected naive ego contrast is 0 when the alter assignment does not depend on the
      ego labels
    evidence: alters are randomized individually, so ego arms carry no information about alter variants
- label: §9.1 identification claim
  kind: result
  source: own
  statement: |
    This is not merely a power issue---it is a fundamental identification problem. Without separating egos into treatment-pure and control-pure groups, there is no contrast to estimate.
  inherits:
  - §6.2 outcome model
  depends_on:
  - §9.1 alter randomization
  readings:
  - choice: what is not identified
    reading: the per-alter effect tau of §6.1 and §6.2, the paper's estimand
    evidence: '''fundamental identification problem'', set against ''merely a power issue''. If ''contrast''
      means only the difference between ego arms, the last sentence is true and repeats the first claim'
- label: §4–5 clustering algorithms
  kind: result
  source: own
  statement: |
    \paragraph{Step 4: Initial Clustering (Iteration 0).} Apply the EgoCluster V2 clustering algorithm:
    \begin{itemize}
        \item For each alter $j$, compute aggregated weights to treatment egos ($W_T(j)$) and control egos ($W_C(j)$)
        \item Assign $j$ to variant $\arg\max(W_T(j), W_C(j))$
        \item Within the assigned variant, assign $j$ to the ego with the highest individual weight
    \end{itemize}
    This per-alter argmax rule is optimal given a fixed set of active egos
    (Theorem~\ref{thm:alter_optimality}), which is the property V3 exploits:
    each iteration re-applies it to a shrinking, higher-quality ego set, so
    the per-iteration clustering remains optimal conditional on the surviving egos.

    After forming multi-egos, we apply EgoCluster V3 with multi-egos as the randomization units:

    \begin{enumerate}
        \item Randomly assign each multi-ego to treatment or control.
        \item For alter assignment, aggregate weights to multi-egos: $W_M(j) = \sum_{i \in M} w_{ij}$ for multi-ego $M$.
        \item Assign alters to the multi-ego (hence variant) with highest aggregated weight.
        \item Proceed with iterative refinement as in V3, but removing multi-egos rather than individual egos.
    \end{enumerate}
  inherits:
  - §3.1 experimental setting
  depends_on:
  - §4.1 random ego assignment and argmax step
  readings: []
- label: §5.4 MultiEgoCluster justification
  kind: result
  source: own
  statement: |
    Grouping similar egos reduces spillover by ensuring that shared alters do not cross variant boundaries. If egos $i$ and $j$ share many alters and are in the same multi-ego, all their shared alters will be assigned to the same variant, eliminating this source of spillover.

    The trade-off is reduced granularity: with fewer randomization units (multi-egos vs. individual egos), variance per unit may increase. However, the substantial spillover reduction typically outweighs this effect.
  inherits:
  - §3.1 experimental setting
  depends_on: []
  readings:
  - choice: what 'eliminating this source of spillover' covers
    reading: only the split that comes from egos i and j having different variants
    evidence: the sentence is conditional on i and j being in one multi-ego; a shared alter can still
      take the other variant if other multi-egos outweigh them
- label: §6.5 confidence interval
  kind: result
  source: own
  statement: |
    The standard confidence interval of $\hat{\tau}^{\text{SWI}}$ can be estimated from the standard error of $\hat{\tau}_s$ for each stratum when $|T_s|$ and $|T_c|$ are sufficient. For long-tail stratification features, we may end up with strata that have few units, where we can estimate by bootstrapping with replacement. In practice, we derive heuristic lower and upper bounds by varying the affected creator population and whether downstream effects are included, which are used for cross-reference without having to rely on strong theoretical assumptions.
  inherits: []
  depends_on:
  - §6.5 reweighting identity
  readings: []
- label: §6.5 bootstrap and ablation
  kind: result
  source: own
  statement: |
    \paragraph{Discussion on uncertainty quantification.} Since the CEM is based on stratification features that capture heterogeneity, we can ablate one feature at a time and recompute the weights. Large movements indicate the dropped feature carries more heterogeneity and needs to be kept or refined.

    The standard confidence interval of $\hat{\tau}^{\text{SWI}}$ can be estimated from the standard error of $\hat{\tau}_s$ for each stratum when $|T_s|$ and $|T_c|$ are sufficient. For long-tail stratification features, we may end up with strata that have few units, where we can estimate by bootstrapping with replacement. In practice, we derive heuristic lower and upper bounds by varying the affected creator population and whether downstream effects are included, which are used for cross-reference without having to rely on strong theoretical assumptions.
  inherits: []
  depends_on:
  - §6.5 reweighting identity
  readings: []
- label: §9.3 Horvitz-Thompson estimator
  kind: result
  source: own
  statement: |
    An alternative is individual randomization with inverse probability weighting:
    \begin{equation}
    \hat{\tau}^{HT} = \frac{1}{n} \sum_i \frac{Y_i \cdot Z_i}{\pi_i} - \frac{1}{n} \sum_i \frac{Y_i \cdot (1-Z_i)}{1-\pi_i}.
    \end{equation}
    where $\pi_i$ is the probability that unit $i$ is exposed to treatment (accounting for network exposure).

    While theoretically unbiased under partial interference, HT estimators suffer from:
  inherits: []
  depends_on: []
  readings:
  - choice: what Z_i is
    reading: not defined anywhere in the source; if Z_i is the indicator of the exposure whose probability
      is pi_i, the display is the usual HT estimator
    evidence: Z_i occurs only in this display
- label: §4.4 complexity and §4.5 MDE
  kind: result
  source: own
  statement: |
    Let $|E|$ be the number of egos, $|A|$ be the number of alters, and $|W|$ be the number of edges.

    \begin{itemize}
        \item \textbf{Initial clustering}: $O(|W|)$ for aggregating weights, $O(|A| \log |A|)$ for identifying maximum per alter
        \item \textbf{Loss computation}: $O(|W|)$ for joining cluster assignments with full graph
        \item \textbf{Per-iteration filtering}: $O(|E| \log |E|)$ for ranking and filtering
        \item \textbf{Total}: $O(K \cdot (|W| + |E| \log |E|))$ for $K$ iterations
    \end{itemize}

    For production networks with $\sim$1.6M egos and $\sim$100M edges, the full pipeline executes in approximately 2 hours on a Spark cluster.

    \paragraph{5. Minimum Detectable Effect (MDE).} The smallest effect size detectable at 80\% power and 5\% significance level. MDE is inversely proportional to $\sqrt{n}$ and benefits from both increased sample size and reduced variance (from lower spillover).
  inherits: []
  depends_on: []
  readings: []
symbols:
- name: alpha_T, alpha_C
  meaning: '§6.3: expected unweighted treated fraction by arm; §6.4: the hats are the weight-aggregated
    1 - OLR_T and OLR_C, a different average'
- name: n_i
  meaning: alter count in §6.1; OLR elsewhere uses interaction weights w_ij
- name: w_s
  meaning: §6.5 population weight of stratum s, unrelated to the edge weight w_ij
- name: s
  meaning: filtering step size in §4.2; stratum index in §6.5
- name: tau
  meaning: effect per treated alter (§6.1); tau_s in §6.5 is an ego-level difference in means
```

## Setting (`Setting.lean`)

- Egos `E` (measured side) and alters `A` (treated side), with weights `w : E → A → ℝ`.
- An ego assignment `z`, an alter assignment `a` (from any clustering rule), and the surviving
  ego set `S`.
- The §6.2 model, `Yᵢ = Yᵢ(0) + τ nᵢᵀ`, is `outcome`. The exposure is the weighted
  `nT w a i = Σⱼ wᵢⱼ aⱼ`; 0/1 weights give the paper's alter counts.
- `olr`, `olrT` and `olrC` are the §4.5 overall loss rate (total loss weight over total weight),
  restricted to an arm.
- `alphaT` and `alphaC` are the paper's §6.3 `α`: the unweighted mean of `nᵢᵀ/nᵢ` over an arm.
- `nbar` is the pooled `n̄`, and `paperCorrected` is the §6.4 estimator.
- `contrast` is the exact exposure contrast `mean_T nᵀ − mean_C nᵀ`, and
  `correctedArm = naive / contrast`.
- A mean over an empty arm is 0 (`amean`). The expectation theorems do not need nonempty arms.

The paper's notation has a weights-versus-counts mismatch. The model counts alters (`nᵢᵀ`), but
OLR is computed from interaction weights (impressions), so `1 − OLR_T` estimates the treated
fraction of *weight*. The correction is coherent if the outcome is linear in treated weight, or if
all weights are 0/1. The theorems hold for any weights. The main counterexamples and witnesses use
0/1 weights, so they also apply to the count model.

## Claim 1 (§6.3): `E[μ̂_naive] = τ n̄ (α_T − α_C)`

**Verdict: false as printed in arXiv v1 (corrected, moderate). Evidence: Lean.**

The exact identity, for any single assignment, is `naive_decomp`:

    μ̂_naive = (Ȳ_T(0) − Ȳ_C(0)) + τ (mean_T nᵀ − mean_C nᵀ),

and `contrast_eq_olr` gives `mean_T nᵀ − mean_C nᵀ = n̄_T (1 − OLR_T) − n̄_C OLR_C`, with
arm-specific mean degrees. `one_sub_olrT` and `olrC_eq` show that `1 − OLR_T` and `OLR_C` are
weight-aggregated treated fractions (`Σ_T nᵀ / Σ_T n`), not the paper's unweighted `α`.

**What the paper assumes.** Contribution 3 in the introduction promises "a theoretical framework to
correct ATE estimates for residual interference based on graph structure assumptions". No graph
assumption is ever made explicit: §10.1 lists one-hop interference, additive spillover, network
stability, and feature-based stratification, and nothing states degree homogeneity, independence of
`nᵢ` and `nᵢᵀ/nᵢ`, or baseline balance. "False" here means false without an assumption that the paper
alludes to but does not give. Equal degrees for all egos, for example, together with a symmetric
design, would rescue the identity.

**Finite counterexamples, in expectation.** All use 0/1 weights, the argmax rule with no ties, zero
baseline, and no filtering.

| Graph and design | `E[μ̂_naive]/τ` | `n̄ E[α_T − α_C]` | `n̄ E[(1 − OLR_T) − OLR_C]` | Evidence |
|---|---|---|---|---|
| Ex7's graph (3 egos), independent 1/2, both arms nonempty | 2/3 | 10/27 | 10/27 | Lean, `independent_expectation_counterexample01` (Ex9) |
| Ex8's graph (4 egos), independent 1/2, both arms nonempty | 17/28 | 25/56 | 15/28 | exact enumeration |
| Ex7's graph, independent 1/2, empty-arm mean set to 0 | 17/24 | 35/72 | 25/36 | exact enumeration |
| Ex8's graph, independent 1/2, empty-arm mean set to 0 | 39/64 | 15/32 | 5/8 | exact enumeration |
| Ex7's graph, paired design on two complementary assignments | 1/2 | 0 | 0 | Lean, `expectation_identity_counterexample01` (Ex7) |
| Ex8's graph, complete randomization of 2 of 4 | 3/4 | 5/8 | 5/6 | Lean, `cr_expectation_counterexample01` (Ex8) |

- The first four rows use the paper's own law, Step 3's "with probability 0.5 each", read as
  independent assignment. The paired and completely randomized designs of Ex7 and Ex8 are not the
  paper's design.
- The columns compute `α` within each realization and then average. If the treated fraction is
  instead pooled over (assignment, ego) pairs, the formula gives 65/81 (first row), 5/7 (second),
  5/9 (Ex7), and 5/8 (Ex8), each different from `E[μ̂_naive]/τ` (exact enumeration).
- `expectation_identity_counterexample` (Ex3) and `paperCorrected_expectation_counterexample`
  (Ex5) are two-ego versions that need weight 2 on the shared alter, because with two egos a shared
  0/1 alter always ties. They refute only the weighted reading of §6.2. Ex5 gives
  `E[μ̂_naive] = 2τ` against `3τ/2`.
- `alpha_identity_counterexample` (Ex2) is a single realization of the argmax rule with no ties:
  both arms have mean degree `n̄ = 2`, but degree and treated fraction are correlated within the
  treatment arm. Then `μ̂_naive = 3τ/2`, `τ n̄ (α_T − α_C) = τ`, and the OLR-based estimator returns
  `τ`. (This replaces an earlier instance whose alter assignment was not the argmax rule.)

**Large samples: the unweighted `α` fails and the OLR shares work.**

- With many disjoint copies of either graph under independent assignment, arm means converge to
  per-ego conditional means. The limit of `μ̂_naive/τ` is 7/6 (Ex7's graph) and 7/8 (Ex8's), against
  55/54 and 25/32 for `n̄ (α_T − α_C)` and 7/6 and 7/8 for `n̄ (1 − OLR_T − OLR_C)`. The limits are
  exact computations; the convergence is the law of large numbers. So a large-sample reading does
  not rescue the printed `α` either.
- Hand derivation, not in Lean. `paperCorrected_sub` (Lean) gives the exact error

      τ̂_corrected − τ = [baseline + τ {(n̄_T − n̄)(1 − OLR_T) − (n̄_C − n̄) OLR_C}] / [n̄ (1 − OLR_T − OLR_C)],

  and `abs_paperCorrected_sub_le` (Lean) bounds it by
  `(|baseline| + |τ| (|n̄_T − n̄| + |n̄_C − n̄|)) / |n̄ (1 − OLR_T − OLR_C)|`. Fix the graph and the
  baselines and assign egos independently with probability 1/2, without filtering. If
  `Σ nᵢ²` and `Σ Yᵢ(0)²` are `o(N²)` with bounded means, then `n̄_T − n̄`, `n̄_C − n̄`, and the baseline
  difference tend to 0 in probability, whatever the dependence that shared alters create among
  the `nᵢᵀ`. If also `n̄ (1 − OLR_T − OLR_C)` stays away from 0, the §6.4 estimator is consistent for
  `τ`. A seeded simulation in the mirror test agrees (20,000 copies of Ex7's graph, with a baseline
  that depends on degree), and with the unweighted `α` the same ratio settles near 63/55 = 1.145.
- The argument does not cover V3's filtered ego set, which depends on the assignment.

**Severity: major to moderate.** The displayed identity is a step toward the estimator, and the
estimator a reader would compute uses the OLR shares, for which the large-sample statement holds.

**Missing hypothesis: baseline balance after filtering (conditional, minor).**
`E[Ȳ_T(0) − Ȳ_C(0)] = 0` is assumed silently, and V3's analysis set depends on the assignment.

- `E_baseline_eq_zero_inv` (Lean): the condition holds if some bijection `σ` of the assignment
  space preserves the design, swaps the arms (`z (σ ω) = compl (z ω)`), and fixes the filter
  (`S (σ ω) = S ω`). Independent assignment with probability 1/2 and balanced complete
  randomization have such a `σ`. `E_baseline_eq_zero` is the case `σ = compl` on `E → Bool`.
- `filter_selection_bias` (Ex6, Lean) shows that the filter hypothesis cannot simply be dropped.
  With no interference (`w = 0`), a filter that drops one ego only when it is in control gives
  `E[μ̂_naive] = 1/4`. It shows neither that the hypothesis is necessary nor that the paper's filter
  violates it.
- Open: whether V3's filter satisfies `S (σ ω) = S ω`. `lossW_compl` proves that loss weights
  are unchanged when both ego and alter labels are swapped, but it needs
  `a (compl z) = compl (a z)`. The Lean's argmax rule breaks ties toward treatment (the paper states
  no tie rule), so that fails at ties. `lossW_compl` also says nothing about V3's iterated removal
  or the per-cell top-`s%` rule.

**The correct expectation statement** is `E_naive_symm_inv` (and `E_naive_symm`): under those
hypotheses and any alter rule, `E[μ̂_naive] = τ E[mean_T nᵀ − mean_C nᵀ]`, so
`E[μ̂_naive] / E[contrast] = τ` when the denominator is nonzero (`ratio_of_means_eq_tau_inv`). For
any design, `E_naive_decomp` gives `E[μ̂_naive] = E[baseline] + τ E[contrast]`.

**Attenuation: "`(α_T − α_C) < 1` due to spillover, so the naive estimator is attenuated" (as
stated, remark). Evidence: Lean.**

- `one_sub_alpha_gap`: `1 − (α_T − α_C)` is the sum of the two arms' mean ego loss rates, and
  `alpha_gap_lt_one_iff`: with nonnegative weights, positive degrees, and a nonempty treatment arm,
  `α_T − α_C < 1` if and only if some experimental ego has positive loss weight. This is the printed
  strict claim, for the unweighted `α`.
- The paper infers attenuation from the false identity. The conclusion is still true, by another
  route: `naive_lt_of_spillover` shows that for `τ > 0` any spillover puts `μ̂_naive` below
  `baseline + τ n̄_T`, its value for the same arms with no spillover.
- `gap_le_one` gives the weak bound `(1 − OLR_T) − OLR_C ≤ 1`, and `olrC_le_one_sub_olrT` shows
  that this gap is nonnegative under the argmax rule. Ex7 has gap 0 in a realization with a nonzero
  naive effect, so the correction can divide by zero.

## Claim 2 (§6.4): `τ̂_corrected = μ̂_naive / (n̄ (α̂_T − α̂_C))`

**Verdict: the Interpretation paragraph contradicts the display in arXiv v1 (corrected, moderate);
the displayed estimator is exact under unstated conditions, in per-alter units. Evidence: Lean.**

**Paper error: the Interpretation paragraph.** It says "The correction inflates the observed effect
by the factor `1/(α̂_T − α̂_C)`", that the factor "approaches 1" when spillover is low, and that it is
`1/0.6 ≈ 1.67` in the example. The display's factor is `1/(n̄ (α̂_T − α̂_C))`
(`paperCorrected_eq_factor`), which with no spillover is `1/n̄` (`paperCorrected_no_spillover`).

- `interpretation_counterexample` (W2: 0/1 weights, argmax rule with no ties, equal arm mean degrees,
  zero baseline difference): the gap is 1/2, `n̄ = 2`, and `μ̂_naive = τ`. The paragraph's factor gives
  `2τ`, and the displayed estimator gives `τ`.
- The two target different effects. `τ` is the effect *per treated alter* (§6.1). The ego-level
  effect of treating every alter is `τ nᵢ` (`fullEffect`), with mean `τ n̄` (`amean_fullEffect`), and
  `μ̂_naive / (α̂_T − α̂_C)` returns that mean under the conditions below
  (`fullEffect_estimator_exact`). A reader who follows the paragraph gets `τ n̄`; one who follows the
  display gets `τ`. The paper calls the result "the corrected ATE estimator" without saying which.
- SWI (§6.5) is ego-level, so `τ̂_corrected` cannot be plugged in as a stratum CATE (Claim 4).

**When the display is exact.** `paperCorrected_exact`: the estimator returns `τ` when all of the
following hold. They are sufficient, not necessary (for example, with `τ = 0`, zero baseline, and
unequal degrees it also returns 0).

- both arms have mean degree `n̄`;
- both arms have nonzero total weight;
- the contrast is nonzero;
- the baseline difference is zero.

`paperCorrected_eq_correctedArm`: under equal arm mean degrees, it equals the arm-specific
estimator `μ̂_naive / (n̄_T (1 − OLR_T) − n̄_C OLR_C)`. In general
`correctedArm = τ + baseline / contrast` (`correctedArm_eq`). In large samples under independent
assignment without filtering the degree and baseline conditions hold approximately (Claim 1, hand
derivation). In small samples they can fail: `paperCorrected_counterexample` (Ex1, argmax rule) has
one treated ego with 1 alter and one control ego with 3, `OLR_T = OLR_C = 0`, and at `τ = 1` the
estimator returns 1/2.

**Caveat: finite-sample bias (not a paper error).** The paper claims neither unbiasedness nor
consistency.

- `correctedArm_ratio_bias` (Ex4, Lean): no spillover, `E[baseline] = 0` by symmetry, yet the
  arm-specific ratio has mean `τ + 1/4`, because its denominator is random. The paper's estimator
  has mean exactly `τ` on the same instance (exact enumeration).
- Ex5's last component: the paper's estimator has mean `4τ/3`. This comes from unequal arm mean
  degrees; its denominator is the same in both realizations, so it is not a ratio bias.
- The ratio of means is exact (`ratio_of_means_eq_tau_inv`).

## Claim 3 (Appendix theorem): per-iteration optimality of the alter assignment

**Verdict: true; the proof is correct (as stated, none). Evidence: Lean.**

- `totalLoss_eq`: total loss weight is `Σⱼ (aⱼ ? W_C(j) : W_T(j))`.
- `totalLoss_argmax_le`: the argmax rule minimizes it over all alter-to-variant maps.
- `olr_argmax_le`: so it minimizes the overall loss rate, whose denominator `Σ_S nᵢ` does not
  depend on the alter assignment.

`SuDuan/LossRate.lean` already has the total-loss fact for Su and Duan (2024), with any tie-breaking
(`totalLoss_le_of_isMajority`). Papers do not import each other's folders, so it is proved here for
this paper's definitions; `docs/notes/upstream-map.md` (row D-ego) lists the pair for merging.

Caveats:

- The optimality is over alter-to-variant maps for a fixed surviving set and fixed ego
  assignment. It says nothing about the greedy ego-removal sequence.
- Minimizing OLR does not minimize the error of the §6.4 estimator, which also depends on the
  arms' mean degrees.
- Ties go to treatment in the Lean. This is harmless for optimality but breaks exact
  swap-equivariance.
- Assigning `j` to the highest-weight ego within its variant does not affect variant-level loss.

## Claim 4 (§6.5): SWI by CEM reweighting generalizes to the population

**Verdict: the identity is exact (as stated, none); generalization needs a hypothesis and the
contrasts are uncorrected (conditional, moderate). Evidence: Lean.**

- `sum_popWeight` and `popATE_eq_sum`: the weights sum to 1, and the population ATE is exactly
  `Σ_s w_s τ_s` (law of total expectation).
- `swi_sub_popATE`: `SWI − τ_pop = Σ_s w_s (τ̂_s − τ_s)`.
- `swi_eq_popATE`: SWI equals the population ATE under the hypothesis that every
  positive-weight stratum's estimate equals its population CATE. One interpretation of the paper's
  §10.1 assumption ("stratification features capture the relevant heterogeneity") is exactly this
  hypothesis, for the filtered sample. Under the paper's model the ego-level effect is `τ nᵢ`, and V3
  removes high-loss egos, which the paper says often have large networks. So the hypothesis is
  unlikely to hold unless network size is among the stratification features (the paper lists it as an
  option). That last remark is a judgment, not a result.

**SWI averages uncorrected contrasts.** Step 2 uses `τ̂_s = Ȳ_s^T − Ȳ_s^C`, an ego-level contrast with
no spillover correction. §6.5 opens "Besides the unaccounted spillover effects", so the paper may
intend SWI to address representativeness only, but it never says how to combine §6.4 with §6.5.

- `swi_naive_attenuation` (Lean): if the stratum estimates are `τ D_s` and the unit effects are the
  full-treatment effects `τ nᵢ`, then `SWI − τ_pop = τ Σ_s w_s (D_s − n̄_s^pop)`. `D` and `n` are
  arbitrary there. With `D_s` the exposure contrast of stratum `s`, spillover lowers `D_s` below the
  stratum's treated mean degree (`contrast_eq_sub_loss`).
- The fix is per-stratum `μ̂_s / (α̂_{T,s} − α̂_{C,s})` (`fullEffect_estimator_exact`, ego-level
  units). That matches `τ n̄_s^pop` only if the stratum's sample mean degree matches its population
  mean degree. Plugging in the per-alter `τ̂_corrected` would put SWI in the wrong units.

**Caveat: trimming (as stated, remark).** `trimmed_sub_popATE`: dropping strata outside `K` and
renormalizing targets the kept strata, which differs from the population ATE by
`Σ_{s∉K} w_s (τ_K − τ_s)`. `trimming_counterexample` gives 0 against `τ_pop = 1/2`. The paper
adjusts the weights but does not discuss the estimand.

## Claim 5 (§9.1): individual alter randomization

**The 0% expected difference is right (as stated, none). Evidence: Lean.** `E_naive_fixed_alters`: if
the alter assignment and the ego set do not depend on the ego assignment, and the design is arm-swap
invariant, then `E[μ̂_naive] = 0` for every `τ`. Alters randomized independently of the ego labels
follow by conditioning on the alter assignment, a step the Lean does not state.

**"A fundamental identification problem ... there is no contrast to estimate" is wrong under the
paper's own §6.2 model, in arXiv v1 (corrected, minor). Evidence: Lean.** With alters treated
independently with probability `p`, egos' treated counts vary at random and outcomes move with them:

- `E_exposureScore`: `E[Σᵢ (nᵢᵀ − p nᵢ) Yᵢ] = τ p (1 − p) Σᵢ Σⱼ wᵢⱼ²` for every baseline. With 0/1
  weights the double sum is `Σᵢ nᵢ` (`sum_sq_eq_sum_deg`).
- `exposureRegression_unbiased`: for `0 < p < 1` and some nonzero weight, dividing by that known
  constant gives an unbiased estimator of `τ`.

This says nothing about precision. If "contrast" means only the difference between ego arms, the
paper's last sentence is true, which is one reason the severity is minor.

## Other statements checked

These are read against the source and by hand, not formalized.

- **§5.4, MultiEgoCluster justification.** Informal. The claim is conditional: two egos in one
  multi-ego share a variant, which removes the spillover that comes from splitting them. A shared
  alter can still go to the other variant when it has more weight to other multi-egos. That limits
  the claim and does not refute it. §5.2 also calls label-propagation communities "connected
  components".
- **§9.3, HT.** The display uses `Zᵢ`, which the paper never defines. If `Zᵢ` indicates the exposure
  whose probability is `πᵢ`, it is the usual HT estimator, with `1 − πᵢ` the probability of the
  complement, not of a control exposure. No error is claimed. The AronowSamii folder covers
  exposure-based HT estimators.
- **Figure 2 caption (nit, exact arithmetic).** It says MultiEgoCluster raises alter coverage "by
  over 35 percentage points". Table 2 gives 45.1% to 62.4%, which is 17.3 points, or 38.4% relative.
- **Algorithm 1 (nit).** `s` is both the step size and the stratum loop variable, so
  `countToDrop ← s · |egos in stratum|` multiplies a stratum by its size as printed.
- **§7 (remark).** "56% lower variance" equates a 56% lower loss rate with 56% lower variance; the
  paper gives no derivation.
- **Conclusion (suspected only).** "from ∼28% to ∼9% while maintaining 90%+ alter coverage" does not
  match Table 1 (30.03% to 17.51%, 68% of alters). The paper may mean another graph or iteration.
- **§4.4 complexity and §4.5 MDE ∝ 1/√n.** Implementation and power heuristics, not checked.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| §6.3 expectation identity | A design-preserving bijection that swaps the arms | Makes the baseline difference mean zero | implied by independent assignment with probability 1/2, without filtering |
| §6.3 expectation identity, §6.3 baseline balance | The filter is unchanged by the arm swap | Same; `filter_selection_bias` shows it cannot simply be dropped | omitted by the paper (a finding); open for V3's filter |
| §6.3 expectation identity | `E[contrast] ≠ 0` (ratio of means only) | Division | regularity |
| §6.3 attenuation claim | Nonnegative weights, positive degrees, a nonempty treatment arm | `nᵢᵀ/nᵢ` and the arm means must be defined | regularity |
| §6.3 attenuation claim | `τ > 0` (`naive_lt_of_spillover` only) | Direction of the inequality | implied by "attenuated" |
| §6.4 corrected estimator | Both arms have mean degree `n̄` | Turns `n̄_T (1 − OLR_T) − n̄_C OLR_C` into `n̄ (α̂_T − α̂_C)` | omitted by the paper (a finding); approximate in large samples without filtering |
| §6.4 corrected estimator | Zero baseline difference | Removes the baseline term | omitted by the paper; holds in expectation, not per realization |
| §6.4 corrected estimator | Nonzero arm weights and nonzero contrast | Division | regularity |
| §6.5 SWI generalizes | Every positive-weight stratum estimate equals its population CATE | The generalization step itself | a reading of §10.1's Feature-Based Stratification, stronger than its text |
| §6.5 reweighting identity, §6.5 trimming | Nonempty population; nonzero total kept weight | Division | regularity |
| Appendix theorem | Nonnegative total weight | Dividing by `Σ nᵢ` preserves the inequality | implied (interaction counts) |
| §9.1 alter randomization | Ego set and alter assignment fixed, arm-swap-invariant design | The ego labels carry no information | implied; a filter that depends on the ego labels is excluded |
| §9.1 identification claim | Independent alter assignment, `0 < p < 1`, some nonzero weight | Pairwise moments; a nonzero known scale | implied by "randomizing alters individually" |
| All | Exposure and OLR use the same weights | Counts and weights are mixed in the paper | reading; 0/1 weights give the count model |

## What is formalized

| File | Contents |
|---|---|
| `Setting.lean` | definitions; `lossW_of_true`, `lossW_of_false`, `amean_affine`, `fullEffect` |
| `BiasCorrection.lean` | `naive_decomp`, `one_sub_olrT`, `olrC_eq`, `amean_nT_armT`, `amean_nT_armC`, `contrast_eq_olr`, `correctedArm_eq`, `correctedArm_exact`, `paperCorrected_eq_correctedArm`, `paperCorrected_exact`, `paperCorrected_eq_factor`, `paperCorrected_no_spillover`, `paperCorrected_sub`, `abs_paperCorrected_sub_le`, `amean_fullEffect`, `fullEffect_estimator_exact`; single-realization examples `paperCorrected_counterexample` (Ex1), `alpha_identity_counterexample` (Ex2) |
| `AlterOptimality.lean` | `totalLoss_eq`, `totalLoss_argmax_le`, `olr_argmax_le` (the paper's theorem), `olrC_le_one_sub_olrT`, `gap_le_one`, `one_sub_alpha_gap`, `alpha_gap_lt_one_iff`, `contrast_eq_sub_loss`, `naive_lt_of_spillover`, `Ex1.a_eq_argmax`, `Ex2.a_eq_argmax` |
| `Expectation.lean` | `E_naive_decomp`, `E_antisymm_inv`, `E_baseline_eq_zero_inv`, `E_naive_symm_inv`, `ratio_of_means_eq_tau_inv`, and their `compl` cases `E_antisymm_eq_zero`, `E_baseline_eq_zero`, `E_naive_symm`, `ratio_of_means_eq_tau`; `E_naive_fixed_alters`, `lossW_compl`, `uniformDesign_compl`; counterexamples `independent_expectation_counterexample01` (Ex9), `expectation_identity_counterexample01` (Ex7), `cr_expectation_counterexample01` (Ex8), weighted-only `expectation_identity_counterexample` (Ex3), `paperCorrected_expectation_counterexample` (Ex5); caveats `correctedArm_ratio_bias` (Ex4), `filter_selection_bias` (Ex6) |
| `AlterRandomization.lean` | `alterDesign`, `exposureScore`, `exposureRegression`, `E_exposureScore`, `sum_sq_eq_sum_deg`, `exposureRegression_unbiased` |
| `SWI.lean` | `sum_popWeight`, `popATE_eq_sum`, `swi_sub_popATE`, `swi_eq_popATE`, `trimmed_sub_popATE`, `trimming_counterexample`, `swi_naive_attenuation` |
| `Witness.lean` | `paperCorrected_exact_witness` (W2: 0/1 weights, four egos, `OLR_T = OLR_C = 1/4`, argmax rule `W2.a_eq_argmax`, baseline `1, 3, 0, 4` with zero arm difference), `interpretation_counterexample` (W2), `alpha_gap_witness` (W2), `olrC_le_one_sub_olrT_witness`, `olr_argmax_le_witness`, `ratio_of_means_witness` (Ex8), `exposureRegression_witness` (Ex8's graph, `p = 1/2`), `swi_eq_popATE_witness`, `trimmed_sub_popATE_witness` |

## What is not formalized, and why

- §4 to §5, the clustering algorithms: heuristics, apart from the argmax step.
- §5.4, the MultiEgoCluster justification, and §9.3, the HT display: see "Other statements checked".
- §6.5, the CI from per-stratum standard errors. It treats strata as independent, but they share
  alters. The bootstrap and the ablation heuristic are not mathematical claims.
- §4.4 complexity and §4.5 MDE: implementation and power heuristics.
- The consistency of the §6.4 estimator (Claim 1): a hand derivation from the Lean error bound.

Open:

- Formalize V3's iterated stratified filter with a tie-break, and decide whether `S (σ ω) = S ω`
  holds for it. That would settle the filter hypothesis of `E_naive_symm_inv` for the actual
  algorithm.
- The variance and CI validity of SWI under shared-alter dependence.

## Upstream search

Run by the re-derivation reviewer (log
`~/data/experiment-lib/logs/upstream-search/2026-12-24-su-yan-rederiv.txt`) and extended for the
§9.1 estimator (`2026-12-24-su-yan-fixes.txt` in the same folder; terms: unbiased estimat..exposure,
linear exposure, inverse covariance, pseudoinverse estimator, treated neighbours, network
regression).

| Ingredient | Verdict | Evidence |
|---|---|---|
| Finite design expectation | present | Causalean `Stat/FiniteDesign/DesignCore.lean` (`E`, `E_congr`, `E_add`, `E_sum`, `E_const_mul`), used |
| Uniform design | present | `ExperimentLib.Statistics.DesignBased.uniformDesign` and `E_uniformDesign`, used through `Core/Design/MixtureDesign.lean` |
| Bernoulli first and pair moments | present | Causalean `DesignBased/Designs/Bernoulli.lean` (`bernoulliDesign_E_treatInd`, `bernoulliDesign_E_treatInd_pair`), used |
| Argmax rule minimizes total misaligned weight | present | `Papers/SuDuan/LossRate.lean` (`totalLoss_le_of_isMajority`, any tie-break); not imported, because papers don't import each other (upstream-map row D-ego) |
| Antisymmetric statistic has mean zero under a design bijection | absent | terms `arm.?swap`, `complementary assignment`; Mathlib `Finset.sum_involution` is nearest and needs cancelling pairs |
| Difference in means | partial | Causalean `DesignBased/Estimators/DifferenceInMeans.lean`: complete randomization, no exposure model |
| Estimating a linear exposure effect under unit randomization | partial | `Core/Model/Bipartite.lean` and `Papers/Harshaw` (exposure reweighting): the graph needs unit row sums, which unnormalized counts do not have |
| Unnormalized bipartite weights | partial | the same `BGraph` with unit row sums; `Setting.lean` defines its own weights |
| Ego-cluster setting | partial | `Papers/SaintJacquesVarshneySimpsonXu/{Setting,Exposure}.lean`: another outcome model |
| Stratum reweighting | present | Mathlib `Finset.sum_fiberwise`, used; `DengXuKohaviWalker` and `SuDuan` post-stratification concern sampling under other designs |
| Coarsened exact matching | absent | term `coarsened exact` |
| Exposure-based HT estimator | present | `Papers/AronowSamii`; not used |

## Statement grades

The aliases that existed at the 2026-12-24 review were back-translated from the Lean alone by a
fresh-context reviewer, then graded against the Paper outline. The entries marked "(added after the
review)" were written and graded by the agent that wrote the Lean while applying the review.
A second reader then graded them from the Lean on 2026-12-24 and agreed with every grade. `sec_6_3_alpha_counterexample` is among them because
its instance changed.

```yaml
# Common notation (unfolded from Setting.lean, AlterOptimality.lean, SWI.lean, Causalean DesignCore).
#   E = egos (any type), A = alters (finite). w : E x A -> R weights, with NO sign or 0/1
#   restriction unless stated. z : E -> {T, C} ego assignment (Lean Bool, true = T).
#   a : A -> {T, C} alter assignment. S = a finite set of egos.
#   d_i = sum_j w_ij.  t_i(a) = sum_j w_ij 1[a_j = T].  l_i(z,a) = sum_j w_ij 1[a_j != z_i].
#   S_T, S_C = egos of S with z_i = T, C.  mean_X f = (sum_{X} f)/|X|, equal to 0 if X is empty.
#   OLR(X) = (sum_X l_i)/(sum_X d_i), equal to 0 if the denominator is 0.  OLR_T, OLR_C = OLR on S_T, S_C.
#   Y_i = y0_i + tau t_i(a)   (y0 : E -> R, tau in R).
#   naive(Y) = mean_{S_T} Y - mean_{S_C} Y.   B = mean_{S_T} y0 - mean_{S_C} y0.
#   D = mean_{S_T} t - mean_{S_C} t.          nbar = mean_S d.
#   alpha_T = mean_{S_T} (t_i/d_i), alpha_C likewise (t_i/d_i = 0 if d_i = 0).
#   G = (1 - OLR_T) - OLR_C.
#   paperCorrected(Y) = naive(Y)/(nbar G).    correctedArm(Y) = naive(Y)/D.   (x/0 = 0.)
#   argmax rule a*_j = T iff sum_{i in S_C} w_ij <= sum_{i in S_T} w_ij (ties go to T).
#   Design on a finite set Omega: p >= 0, sum p = 1; E[X] = sum_omega p(omega) X(omega).
#   uniform design: p = 1/|Omega|.
#   Population: P finite units, strata sigma finite, g : P -> sigma, delta : P -> R.
#   N_s = |g^-1(s)|, W_s = N_s/|P|, tau_s = (sum_{g=s} delta)/N_s, ATE = (sum_P delta)/|P| (x/0 = 0).
#   SWI(est) = sum_s W_s est_s.  SWI_K(est) = (sum_{s in K} W_s est_s)/(sum_{s in K} W_s).
- alias: sec_6_3_naive_decomp
  label: §6.3 expectation identity
  grade: side result
  back_translation: |
    For all finite sets S, ego assignments z, alter assignments a, baselines y0, tau and weights w,
    with Y_i = y0_i + tau t_i(a):  naive(Y) = B + tau D.
    No hypotheses.
- alias: sec_6_3_contrast_eq_olr
  label: §6.3 expectation identity
  grade: side result
  back_translation: |
    Fix S, w, z, a. Assume sum_{S_T} d_i != 0 and sum_{S_C} d_i != 0. Then
    D = (mean_{S_T} d)(1 - OLR_T) - (mean_{S_C} d) OLR_C.
- alias: sec_6_3_E_naive_decomp
  label: §6.3 expectation identity
  grade: repair
  back_translation: |
    For every finite design on any finite Omega, and arbitrary maps omega -> S(omega), z(omega),
    a(omega), with y0, tau, w fixed:
    E[naive(Y)] = E[B] + tau E[D], where Y is built from a(omega).
    No hypotheses.
- alias: sec_6_3_E_naive_symm
  label: §6.3 expectation identity
  grade: repair
  back_translation: |
    Finite design on Omega, sigma a bijection of Omega with p(sigma w) = p(w), z(sigma w) equal to
    z(w) with all arms flipped, and S(sigma w) = S(w). For every alter rule a(omega), y0, tau, w:
    E[naive(Y)] = tau E[D].
- alias: sec_6_3_ratio_of_means
  label: §6.3 expectation identity
  grade: repair
  back_translation: |
    Under the hypotheses of sec_6_3_E_naive_symm and E[D] != 0:  E[naive(Y)] / E[D] = tau.
- alias: sec_6_3_independent_counterexample
  label: §6.3 expectation identity
  grade: counterexample
  back_translation: |
    (Added after the review.) Three egos, three alters, w_ij = 1 if
    i = 1 or j = 2, else 0. Uniform design on six realizations, the treated sets {0}, {1}, {2},
    {0,1}, {0,2}, {1,2}: every assignment with both arms nonempty, each once. Alters 0, 1 take ego
    1's arm; alter 2 is T iff at least two egos are T. S = all, y0 = 0. For every tau:
    E[naive(Y)] = 2 tau/3 and tau nbar E[alpha_T - alpha_C] = tau nbar E[G] = 10 tau/27.
- alias: sec_6_3_counterexample
  label: §6.3 expectation identity
  grade: counterexample
  back_translation: |
    Three egos {0,1,2}, three alters, w_ij = 1 if i = 1 or j = 2, else 0. Two realizations
    b in {true,false}, uniform design. b = true: ego 0 is T, egos 1,2 are C, all alters C.
    b = false: ego 0 is C, egos 1,2 are T, all alters T. S = all egos, y0 = 0. For every tau:
    (i) alpha_T - alpha_C = 0 in both realizations; (ii) G = 0 in both realizations;
    (iii) E[naive(Y)] = tau/2.
- alias: sec_6_3_cr_counterexample
  label: §6.3 expectation identity
  grade: counterexample
  back_translation: |
    Four egos, three alters; egos 0,1,2 have weight 1 on alter 2 only, ego 3 has weight 1 on
    alters 0 and 1. Uniform design on the six ways to treat two of the four egos. Alters 0,1 get
    ego 3's arm and alter 2 gets the opposite arm. S = all, y0 = 0. For every tau:
    E[naive(Y)] = 3 tau/4;  tau nbar E[alpha_T - alpha_C] = 5 tau/8;  tau nbar E[G] = 5 tau/6.
- alias: sec_6_3_weighted_counterexample
  label: §6.3 expectation identity
  grade: side result
  back_translation: |
    Two egos, three alters; ego 0 has weight 1 on alter 0; ego 1 has weights 2, 1, 1 on alters
    0, 1, 2. Uniform design on two realizations: exactly one ego treated, and every alter takes
    ego 1's arm. y0 = 0. For every tau: alpha_T - alpha_C = 0 and G = 0 in both realizations, and
    E[naive(Y)] = 3 tau/2.
- alias: sec_6_3_alpha_counterexample
  label: §6.3 expectation identity
  grade: side result
  back_translation: |
    (Added after the review.) One fixed assignment. Four egos, six
    alters, 0/1 weights: ego 0 has alters 0-2, ego 1 has alter 3, ego 2 has 3 and 4, ego 3 has 3 and
    5. Egos 0, 1 are T, egos 2, 3 are C; alters 0-2 are T, the others C. y0 = 0. For every tau:
    nbar = 2, mean_{S_T} d = 2, mean_{S_C} d = 2, naive(Y) = 3 tau/2,
    tau nbar (alpha_T - alpha_C) = tau, and paperCorrected(Y) = tau.
- alias: sec_6_3_baseline_zero
  label: §6.3 baseline balance after filtering
  grade: extra hypothesis
  back_translation: |
    Finite design on Omega; bijection sigma preserving p, flipping every ego's arm, and with
    S(sigma w) = S(w). Then for every y0:  E[B] = 0.
- alias: sec_6_3_filter_selection_bias
  label: §6.3 baseline balance after filtering
  grade: side result
  back_translation: |
    Three egos, one alter, w = 0, uniform design on two realizations. b = true: ego 0 is T,
    egos 1,2 are C, S = {0,1}. b = false: ego 0 is C, egos 1,2 are T, S = all. y0 = (0,0,1).
    For every tau and every alter rule a(b):  E[naive(Y)] = 1/4.
- alias: sec_6_3_alpha_gap_lt_one
  label: §6.3 attenuation claim
  grade: regularity
  back_translation: |
    (Added after the review.) Assume w >= 0, S_T nonempty, and d_i > 0 for every
    i in S. Then for all z, a: alpha_T - alpha_C is strictly below 1 if and only if
    l_i(z,a) > 0 for some i in S.
- alias: sec_6_3_one_sub_alpha_gap
  label: §6.3 attenuation claim
  grade: side result
  back_translation: |
    (Added after the review.) If S_T is nonempty and d_i != 0 on S, then
    1 - (alpha_T - alpha_C) = mean_{S_T} (l_i/d_i) + mean_{S_C} (l_i/d_i).
- alias: sec_6_3_naive_attenuated
  label: §6.3 attenuation claim
  grade: regularity
  back_translation: |
    (Added after the review.) If w >= 0, tau > 0, and l_i(z,a) > 0 for some
    i in S, then naive(Y) < B + tau mean_{S_T} d. The right side is naive(Y) when no ego of S has any
    loss. Matches "the naive estimator is attenuated" under the reading in the outline.
- alias: sec_6_3_gap_le_one
  label: §6.3 attenuation claim
  grade: side result
  back_translation: |
    If w_ij >= 0 for all i, j, then for all S, z, a:  (1 - OLR_T) - OLR_C <= 1.
- alias: sec_6_3_gap_nonneg
  label: §6.3 attenuation claim
  grade: side result
  back_translation: |
    If w >= 0, sum_{S_T} d > 0 and sum_{S_C} d > 0, then with a = a* (the argmax rule computed from
    the same S and z):  OLR_C <= 1 - OLR_T.
- alias: sec_6_4_interpretation_counterexample
  label: §6.4 corrected estimator
  grade: counterexample
  back_translation: |
    (Added after the review.) Four egos, four alters, 0/1
    weights: ego 0 has alter 3; ego 1 has 1, 2, 3; ego 2 has 2; ego 3 has 0, 2, 3. Egos 0, 1 are T;
    alters 1, 3 are T. y0 = (1,3,0,4). For every tau: G = 1/2, nbar = 2, naive(Y) = tau,
    (1/G) naive(Y) = 2 tau, and paperCorrected(Y) = tau.
- alias: sec_6_4_factor
  label: §6.4 corrected estimator
  grade: repair
  back_translation: |
    (Added after the review.) For all S, w, z, a and every outcome vector Y:
    paperCorrected(Y) = (1/nbar) ((1/G) naive(Y)). No hypotheses (x/0 = 0).
- alias: sec_6_4_no_spillover
  label: §6.4 corrected estimator
  grade: side result
  back_translation: |
    (Added after the review.) If OLR_T = OLR_C = 0, then for every Y:
    paperCorrected(Y) = naive(Y)/nbar.
- alias: sec_6_4_exact
  label: §6.4 corrected estimator
  grade: extra hypothesis
  back_translation: |
    Fix S, z, a, y0, tau, w. Assume sum_{S_T} d != 0, sum_{S_C} d != 0,
    mean_{S_T} d = nbar, mean_{S_C} d = nbar, D != 0 and B = 0. Then paperCorrected(Y) = tau.
- alias: sec_6_4_error
  label: §6.4 corrected estimator
  grade: side result
  back_translation: |
    (Added after the review.) If sum_{S_T} d != 0, sum_{S_C} d != 0 and nbar G != 0, then
    paperCorrected(Y) - tau
    = [B + tau ((mean_{S_T} d - nbar)(1 - OLR_T) - (mean_{S_C} d - nbar) OLR_C)] / (nbar G).
- alias: sec_6_4_error_bound
  label: §6.4 corrected estimator
  grade: side result
  back_translation: |
    (Added after the review.) If w >= 0, sum_{S_T} d > 0, sum_{S_C} d > 0 and
    nbar G != 0, then |paperCorrected(Y) - tau|
    <= [|B| + |tau| (|mean_{S_T} d - nbar| + |mean_{S_C} d - nbar|)] / |nbar G|.
- alias: sec_6_4_eq_arm
  label: §6.4 corrected estimator
  grade: side result
  back_translation: |
    Assume sum_{S_T} d != 0, sum_{S_C} d != 0 and both arm mean degrees equal nbar. Then for every
    outcome vector Y:  paperCorrected(Y) = correctedArm(Y).
- alias: sec_6_4_arm_eq
  label: §6.4 corrected estimator
  grade: side result
  back_translation: |
    If D != 0, then with Y from the linear model:  correctedArm(Y) = tau + B/D.
- alias: sec_6_4_arm_exact
  label: §6.4 corrected estimator
  grade: side result
  back_translation: |
    If D != 0 and B = 0, then correctedArm(Y) = tau.
- alias: sec_6_4_full_effect_mean
  label: §6.4 corrected estimator
  grade: side result
  back_translation: |
    For all S, y0, tau, w: the average over i in S of [Y_i(all alters T) - Y_i(all alters C)]
    equals tau nbar.
- alias: sec_6_4_full_effect_estimator
  label: §6.4 corrected estimator
  grade: side result
  back_translation: |
    Under the six hypotheses of sec_6_4_exact: naive(Y) / G equals the average over S of
    [Y_i(all T) - Y_i(all C)].
- alias: sec_6_4_counterexample
  label: §6.4 corrected estimator
  grade: side result
  back_translation: |
    Two egos, four alters, ego 0 has alter 0 and ego 1 has alters 1-3 (0/1 weights). Ego 0 is T,
    ego 1 is C, each alter takes its owner's arm. y0 = 0, tau = 1. Then OLR_T = 0, OLR_C = 0,
    B = 0, paperCorrected(Y) = 1/2 and correctedArm(Y) = 1.
- alias: sec_6_4_expectation_counterexample
  label: §6.4 corrected estimator
  grade: side result
  back_translation: |
    Two egos, four alters; ego 0 has weight 1 on alters 0,1; ego 1 has weight 2 on alter 0 and 1 on
    alters 2,3. Uniform design on two realizations (one ego treated); alter 1 takes ego 0's arm,
    the others ego 1's. y0 = 0. For every tau: G = 1/2 in both realizations, nbar = 3,
    E[naive(Y)] = 2 tau, E[paperCorrected(Y)] = 4 tau/3.
- alias: sec_6_4_ratio_bias
  label: §6.4 corrected estimator
  grade: side result
  back_translation: |
    Two egos, three alters; ego 0 has alter 0, ego 1 has alters 1,2 (0/1). Uniform design on two
    realizations (one ego treated); each alter takes its owner's arm. y0 = (1,0). For every tau:
    E[B] = 0 and E[correctedArm(Y)] = tau + 1/4.
- alias: sec_6_5_weights_sum
  label: §6.5 reweighting identity
  grade: regularity
  back_translation: |
    For a nonempty finite population P and map g into finite strata:  sum_s W_s = 1.
- alias: sec_6_5_pop_ate
  label: §6.5 reweighting identity
  grade: matched
  back_translation: |
    For all g and delta:  ATE = sum_s W_s tau_s.
- alias: sec_6_5_swi_sub
  label: §6.5 reweighting identity
  grade: matched
  back_translation: |
    For all g, delta and any numbers est_s:  SWI(est) - ATE = sum_s W_s (est_s - tau_s).
- alias: sec_6_5_swi_eq
  label: §6.5 SWI generalizes
  grade: extra hypothesis
  back_translation: |
    If est_s = tau_s for every stratum with W_s != 0, then SWI(est) = ATE.
- alias: sec_6_5_swi_attenuation
  label: §6.5 SWI generalizes
  grade: side result
  back_translation: |
    For arbitrary functions n : P -> R, D : sigma -> R and a number tau: if est_s = tau D_s for all
    s and delta_i = tau n_i for all i, then
    SWI(est) - ATE = tau sum_s W_s (D_s - mean_{g=s} n).
- alias: sec_6_5_trimming
  label: §6.5 trimming
  grade: matched
  back_translation: |
    P nonempty, K a set of strata with sum_{s in K} W_s != 0. Let tK = SWI_K(tau) computed with the
    true population stratum effects. Then tK - ATE = sum_{s not in K} W_s (tK - tau_s).
- alias: sec_6_5_trimming_counterexample
  label: §6.5 trimming
  grade: side result
  back_translation: |
    Two units in two strata with effects 0 and 1, keeping stratum 0 only:
    SWI_K(tau) = 0 and ATE = 1/2.
- alias: appendix_total_loss
  label: Appendix theorem
  grade: side result
  back_translation: |
    For all w, S, z, a:  sum_{i in S} l_i(z,a) =
    sum_j [ if a_j = T then sum_{i in S_C} w_ij else sum_{i in S_T} w_ij ].
- alias: appendix_total_loss_argmax
  label: Appendix theorem
  grade: matched
  back_translation: |
    For all w (any sign), S, z and every map a : A -> {T,C}:
    total loss under a* <= total loss under a.
- alias: appendix_olr_argmax
  label: Appendix theorem
  grade: regularity
  back_translation: |
    If sum_{i in S} d_i >= 0, then for every alter assignment a:  OLR_S(a*) <= OLR_S(a).
- alias: sec_9_1_fixed_alters
  label: §9.1 alter randomization
  grade: regularity
  back_translation: |
    E finite; design on ego assignments z : E -> {T,C} with p(flipped z) = p(z). S and a fixed
    (not depending on z). For all y0, tau, w:  E[naive(Y)] = 0.
- alias: sec_9_1_unbiased
  label: §9.1 identification claim
  grade: repair
  back_translation: |
    (Added after the review.) Finite E and A, each alter treated independently with
    probability p, 0 < p < 1, and some w_ij != 0. For every y0 and tau, with Y from the linear model:
    E[ sum_i (t_i(a) - p d_i) Y_i / (p (1 - p) sum_i sum_j w_ij^2) ] = tau.
- alias: sec_9_1_score_mean
  label: §9.1 identification claim
  grade: side result
  back_translation: |
    (Added after the review.) The same design with 0 <= p <= 1, any w, y0, tau:
    E[ sum_i (t_i(a) - p d_i) Y_i ] = tau p (1 - p) sum_i sum_j w_ij^2.
```

## Proof sketches

```yaml
- label: "§6.3 expectation identity"
  sketch: |
    For any single assignment, linearity of the arm means gives naive = baseline + τ · contrast
    (`naive_decomp`, via `amean_affine`), and the contrast is n̄_T (1 − OLR_T) − n̄_C OLR_C with
    arm-specific mean degrees (`contrast_eq_olr`). Taking design expectations, a bijection of the
    assignment space that preserves the design, swaps the arms, and fixes the filter makes the
    baseline difference antisymmetric, so E[naive] = τ E[contrast] (`E_naive_symm_inv`), and the
    ratio of means is τ. The printed product τ n̄ (α_T − α_C) is refuted by evaluating every
    realization of small graphs with zero baseline: three egos assigned independently, given
    nonempty arms, have E[naive] = 2τ/3 against 10τ/27; the same graph under a paired design has
    τ/2 against 0, and four egos under complete randomization have 3τ/4 against 5τ/8. The printed
    step fails because an unweighted mean of treated fractions, multiplied by the pooled mean
    degree, ignores how degree covaries with the fraction and how the arms' mean degrees differ
    within a realization.
- label: "§6.3 baseline balance after filtering"
  sketch: |
    `E_antisymm_inv` reindexes the expectation by the design-preserving bijection σ, so a
    statistic that changes sign under σ equals minus its own mean, hence has mean zero. When σ
    swaps the arms and leaves the filtered set unchanged, the baseline difference is such a
    statistic (`baseline_compl`). The hypothesis cannot simply be dropped: with no interference, a
    filter that removes one ego only when it is in control gives E[naive] = 1/4.
- label: "§6.3 attenuation claim"
  sketch: |
    A treatment ego's treated fraction is one minus its loss rate, and a control ego's is its loss
    rate, so 1 − (α_T − α_C) is the sum of the two arms' mean loss rates (`one_sub_alpha_gap`).
    These terms are nonnegative, and the sum is positive if and only if some experimental ego has
    positive loss weight (`alpha_gap_lt_one_iff`). The paper deduces attenuation from the false
    §6.3 identity; the Lean instead writes the contrast as n̄_T minus the two arms' mean loss
    weights (`contrast_eq_sub_loss`), so any spillover lowers the naive contrast when τ is
    positive (`naive_lt_of_spillover`). For the weighted gap, both loss rates are nonnegative, so
    it is at most 1 (`gap_le_one`), and comparing arm weights alter by alter under the argmax rule
    shows it is nonnegative (`olrC_le_one_sub_olrT`).
- label: "§6.4 corrected estimator"
  sketch: |
    Rearranging the definition, the displayed estimator is 1/n̄ times the Interpretation
    paragraph's quantity naive/(α̂_T − α̂_C) (`paperCorrected_eq_factor`). On four egos with gap
    1/2 and n̄ = 2 the naive contrast is τ, so the paragraph's factor gives 2τ while the display
    gives τ (`interpretation_counterexample`). For exactness, `naive_decomp` and `contrast_eq_olr`
    write the naive contrast through the two loss rates; when both arms have the pooled mean
    degree and nonzero weight, the contrast is n̄ ((1 − OLR_T) − OLR_C), so with zero baseline
    difference the estimator returns τ (`paperCorrected_exact`) and the paragraph's quantity
    returns the mean full-treatment effect τ n̄ (`fullEffect_estimator_exact`). Without those
    conditions the same two identities give the exact error (`paperCorrected_sub`), which is
    bounded by the baseline difference and the arm-degree imbalances because both shares lie in
    [0, 1]. Two egos with one and three alters show the degree condition matters, and evaluating
    both assignments of a two-ego example gives the arm-specific ratio mean τ + 1/4.
- label: "§6.5 reweighting identity"
  sketch: |
    Each weight times its stratum's population effect equals the stratum's sum of unit effects
    divided by the population size, including for empty strata (`popWeight_mul_popCATE`). Summing
    over fibers with `Finset.sum_fiberwise` gives the population ATE, and the weights sum to one
    for a nonempty population. Subtracting from SWI gives the error decomposition Σ w_s (τ̂_s −
    τ_s).
- label: "§6.5 SWI generalizes"
  sketch: |
    By the error decomposition, SWI equals the population ATE when every stratum with positive
    weight has its estimate equal to its population effect; this hypothesis is assumed, not
    derived from the design or the filter. Substituting estimates τ D_s and unit effects τ n_i
    into the same decomposition gives an error of τ Σ w_s (D_s − n̄_s). D and n are arbitrary
    there, so the identity describes attenuation only when D_s is read as the stratum's exposure
    contrast.
- label: "§6.5 trimming"
  sketch: |
    Split the population decomposition and the unit sum of the weights into kept and dropped
    strata. The kept part equals the trimmed value times the kept weight, and the dropped weight
    is one minus the kept weight, which gives trimmed − ATE = Σ over dropped strata of w_s
    (trimmed − τ_s). Two units with effects 0 and 1, keeping the first, give 0 against 1/2.
- label: "Appendix theorem"
  sketch: |
    Swapping the order of summation, the total loss weight is a sum over alters of the control-arm
    weight if the alter is treated and the treatment-arm weight otherwise (`totalLoss_eq`). The
    argmax rule picks the smaller of the two for every alter, so it minimizes each term
    (`totalLoss_argmax_le`). The denominator of the overall loss rate does not depend on the alter
    assignment, so dividing preserves the inequality (`olr_argmax_le`). This is the paper's
    argument.
- label: "§9.1 alter randomization"
  sketch: |
    Hold the alter assignment and the experimental set fixed, so the outcomes do not depend on the
    ego labels. Swapping the arms negates the difference in means, and the design is invariant
    under the swap, so its expectation is zero (`E_antisymm_eq_zero`). Randomized alters
    independent of the ego labels follow by conditioning, a step the Lean does not state.
- label: "§9.1 identification claim"
  sketch: |
    Write nᵢᵀ − p nᵢ as Σⱼ wᵢⱼ (aⱼ − p). The outcome is a constant plus τ times this same sum, so
    ego i's score has mean τ times the sum's variance, and the constant drops out because the
    centered indicators have mean zero (`alterDesign_E_centered`). Independence kills the cross
    terms, from Causalean's `bernoulliDesign_E_treatInd_pair`, and leaves p (1 − p) Σⱼ wᵢⱼ²
    (`alterDesign_E_centered_mul`, `E_score_one`). Summing over egos and dividing by the known
    constant gives an unbiased estimator of τ. The printed argument fails because it looks only at
    the difference between ego arms, while under individual randomization the information about τ
    is in the egos' random treated counts.
```

## Verification

- Lean: `scripts/lake-locked.sh build ExperimentLib.Papers.SuYan.Paper` succeeds;
  `scripts/axcheck.sh SuYan` reports every alias on `propext`, `Classical.choice`, and `Quot.sound`
  only, no vacuous alias, and no missing witness. There is no `sorry`, `axiom` or `native_decide`.
- Mirror test: `tests/test_exact_su_yan.py`, exact `Fraction` enumeration of the examples above and
  the identities on random graphs, plus one seeded simulation of the large-sample claim.
- Review, 2026-12-24: an independent re-derivation from the LaTeX and a back-translation of the
  Lean (reports `su-yan-rederivation.md` and `su-yan-grades-report.md` in
  `~/data/experiment-lib/logs/jrn-714/batch-9/`; changes made in response in `su-yan-fixes.md`). The
  review did not build the Lean and did not read the published KDD version.

## Severities

The tags in `Paper.lean` must agree with this table. Levels are defined in the README. Assigned
2026-12-10, revised 2026-12-24. All findings are about arXiv v1.

| Result | Verdict | Severity | Why |
|---|---|---|---|
| §6.3 expectation identity | corrected | moderate | False as printed, also under the paper's independent assignment; the exact repair is proved. The §6.4 estimator uses OLR shares, for which the large-sample version holds without filtering (hand derivation), so the main method survives. Was major. |
| §6.3 baseline balance after filtering | conditional | minor | A silently assumed hypothesis that cannot simply be dropped (`filter_selection_bias`); the paper's filter may satisfy it. |
| §6.3 attenuation claim | asStated | remark | The strict inequality is proved for the paper's `α`; attenuation holds, but not by the paper's route through the false identity. |
| §6.4 corrected estimator | corrected | moderate | The Interpretation paragraph's factor omits `n̄` and contradicts the display; the display is exact only under unstated degree and baseline conditions. Was conditional. |
| §6.5 SWI generalizes | conditional | moderate | Holds when stratum estimates equal their CATEs; as written the contrasts are not corrected for spillover. |
| §6.5 trimming | asStated | remark | An estimand caveat the paper does not discuss. |
| §9.1 identification claim | corrected | minor | `τ` has an unbiased estimator under the paper's own model; the advice to cluster does not depend on the claim. New label, split from §9.1 alter randomization. |
| Appendix theorem, §6.5 reweighting identity, §9.1 alter randomization | asStated | none | Hold as printed. |
