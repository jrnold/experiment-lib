# Proof check: Li, Deng, Wang & Miao, dyadic data in randomized experiments (arXiv:2505.20780)

**Date:** 2026-12-03 (JRN-594, Lean milestone M29). On 2026-12-22 the findings on paper A moved to
`docs/notes/deng-li-proof-check.md`; section numbers here are unchanged.

Read from: LaTeX source. This backfill read the LaTeX on 2026-12-22 (v2 in
`~/data/experiment-lib/papers/2505.20780/src`, v1 in `v1/src`). Statements are from v2; the proofs,
and cluster randomization (S.1), were read from v1, because the v2 source has no supplement. How the
original check of 2026-12-03 read the papers is unrecorded.

**Sources.**

- arXiv:2402.12653, "Unbiased estimation for total treatment effect under interference using
  aggregated dyadic data" (v1, the only version). Below: **paper A**.
- arXiv:2505.20780, "Causal inference with dyadic data in randomized experiments" (v1 and v2).
  Below: **paper B**. Numbering follows v2 unless v1 is named.

**What was read.**

- Paper B, v2, in full: Sections 1 to 7. The v2 source bundle on arXiv has no supplement.
- Paper B, v1, Sections 2 to 7 and its appendix, which is v1's supplement: cluster randomization
  (S.1), all proofs (S.2), extra simulations (S.3).
- **Not read:** v2's revised supplement. v2 cites its Section C, and it is not in the arXiv source.
  Where this note says "the papers do not state X", it means these texts.

**Method.**

- Every claim in the table was derived by hand, checked by exact enumeration, and then proved in
  Lean.
- **Lean (M29).** Paper-independent: `ExperimentLib/Core/Dyadic/Dyadic.lean` (pair outcomes, estimators,
  expectations, the identity, partial enrollment), `DyadicWeights.lean` (which unit-level weights
  are unbiased, for any design), `DyadicVariance.lean` (exact variance and plug-in estimators).
  Paper-specific: `DengLiDyadic.lean` (paper A) and `LiMiaoDyadic.lean` (paper B). Vacuity
  witnesses: `Core/Dyadic/Witness.lean`. The namespace is `ClusterSel.Dyadic` (witnesses:
  `ClusterSel.Witness.Dyadic`). No `sorry`; `#print axioms` on every theorem and lemma of the six
  files gives only `propext`, `Classical.choice` and `Quot.sound`.
- **Numerical checks.** `tests/test_exact_dyadic.py` (132 tests, all in `fractions.Fraction`).
  Designs are probability tables over all assignments of 2 to 6 units.

**Setup.** `Y_ij(z_i, z_j)` is the interaction from `i` to `j`, for `i ≠ j`. Per unit,
`τ = (1/n) ∑_{i≠j} (Y_ij(1,1) − Y_ij(0,0))`. One pair has a sender effect
`β_ij = Y_ij(1,0) − Y_ij(0,0)`, a receiver effect `γ_ij = Y_ij(0,1) − Y_ij(0,0)` and an interaction
`ζ_ij`, and `B, G, I` are their sums over ordered pairs divided by `n`, so `τ = B + G + I`. Paper
A's linear model is this setup and nothing more (`exists_linPair`). Its `p` and `π` (enrollment and
treatment given enrollment) are `e` and `π` here.

## Summary

Status **True** means true as printed. "Theirs" means the papers state it, "ours" that I did not
find it in the texts listed above.

| Claim | Origin | Status | Lean |
|---|---|---|---|
| Theorem 1(i): received-only and sent-only contrasts are never unbiased for all outcomes | theirs | **True** for independent assignment, `n ≥ 2`. One exception among all designs: everyone or no one is treated | `not_exists_recvHT_sentHT_unbiased`, `recvHT_exists_weights_iff`, `recvHT_sentHT_unbiased_oneArm` |
| Theorem 1(ii): the contrast on received + sent is unbiased for all outcomes iff `p_i = a_i = b_i = 1/2` | theirs | **True** for independent assignment and `n ≥ 3`. **False** at `n = 2` and for dependent designs | `sumHT_unbiased_iff_half`; `sumHT_unbiased_iff_two`, `exists_sumHT_unbiased_two_ne_half`; `sumHT_unbiased_iff_fails_crUnits`, `sumHT_unbiased_iff_of_mixed` |
| Theorem 2(i): the pair HT estimator is unbiased | theirs | **True** for Bernoulli (any `p_i`) and complete randomization (at least two units per arm), and for any design with positive pair probabilities | `E_pairHTb_eq_tauP`, `E_pairHT_crUnits_eq_tauP`, `E_pairHT` |
| Section 7: the estimator with unit outcomes `Y_ii(z_i)` is unbiased | theirs (stated without proof) | **True** | `lm_mixHT` |
| eq. (6): variance of the pair HT estimator | theirs | **True** for any `p_i` (last product inside the sum over `k`) | `lm_variance`; decomposition `var_pairHTb_hoeffding` (ours) |
| Theorem 2(ii): `τ̂_HT − τ = O_p(r_n)` | theirs | **True** for `τ̂_HT` under Bernoulli assignment, with `Var ≤ 32K² r_n²`; Hájek and complete randomization not checked in Lean (the Hájek proof has a slip, finding 8.2) | `lm_var_le`, `lm_var_le_rateSq`, `Pr_pairHTb_dev_ge_le_rateSq` |
| Theorem 3: rate `(max_b d₂(b)/n)^{1/2}` when `p_i` is bounded away from 0 and 1 | theirs | **True** for `τ̂_HT` under Bernoulli assignment, `Var ≤ (32K²/c²) max_b d₂(b)/n` | `var_pairHTb_le_sqDeg`, `Pr_pairHTb_dev_ge_le_sqDeg` |
| Theorem 4: CLT for `τ̂_HT` under Assumption 4 | theirs | **True** for Bernoulli assignment | `pairHTb_clt`, `pairHTb_clt_of_cube_rate` |
| Theorem 5: bias of `σ̂²` | theirs: asymptotic in the text, asserted exactly in v1's proof | **True**, and exact at every `n` | `E_varHat_sub_var_eq`, `bias_varHat` |
| Theorem 5: `max_b (n/d₂(b)) (σ̂² − σ² − bias) = o_p(1)` | theirs | **False** at the printed scale; true at `n/max_b d₂(b)` given the paper's variance bound | `Pr_varHat_dev_ge_le`, `tendsto_Pr_varHat_dev_ge`; counterexample in Python |
| Theorem 6: `σ̂²(Δ)` is conservative | theirs: asymptotic in the text, in expectation in v1's proof | **True in expectation at every `n`**, with a weaker condition on `Δ` (ours) | `var_pairHTb_le_E_varHatAdj`, `varHatAdj_conservative`, `varHatAdj_zero_conservative` |
| Theorem 6: `Pr(σ̂²(Δ) ≥ σ²) → 1` | theirs | **False** (limit `0.386` on the complete graph); what the proof gives is `Pr(s_n(σ̂²(Δ) − σ²) ≤ −ε) → 0` | `Pr_varHatAdj_le_var_sub_le`, `tendsto_Pr_varHatAdj_le_var_sub`; counterexample in Python |
| v1 supplement, proof of Theorem 6: lower bound `n⁻² ∑ T_ij²` | theirs | **False**, half of it is right; conservativeness in expectation stands | `supplement_lower_bound_counterexample`, `varHatAdj_excess_ge` |
| Section 4: `σ̂²` is not guaranteed to be conservative | theirs | **True**, with a case where `E σ̂² = 0` | `varHat_anticonservative_witness`, `varHat_negative_witness` |
| Section 4: `E d̂_∞ ≥ max_z d_∞(z)` | theirs | **True**, and at least the sum of a unit's two degrees | `lm_dHat_ge` |
| Received + sent − `(2p − 1) Î` is the pair HT estimator on every assignment | ours | **True**, for any `p_i` with the coefficient `p_i + p_j − 1` | `sumHT_sub_interHT_common`, `sumHT_sub_interHT_eq_pairHT` |
| Partial enrollment does not bias the pair estimator: enrolled pairs alone, weighted by their pair enrollment probability, are unbiased for the population's `τ` | ours | **True** for any enrollment design that enrolls every pair with positive probability | `E_pairEnroll` |

## Paper outline

Backfilled on 2026-12-22 from the LaTeX, after the Lean was written. Statements are v2 unless the
comment above an entry names v1; line numbers are those of `dyadic.tex` in `src/` (v2) or `v1/src/`.

```yaml
estimand: "tau = (1/n) sum_i sum_{j != i} {Y_ij(1,1) - Y_ij(0,0)}, a finite-population contrast (Equation (2))"
settings:
  any-design:
    random: "the assignment vector Z"
    fixed: "pair potential outcomes Y_ij(z_i, z_j), design probabilities, and weights"
    law: "any design with 0 < pr(Z_i = 1) < 1 (Assumption 2)"
    results: ["Theorem 1(i)", "Theorem 1(ii)", "Section 2, inconsistency of the unit-level contrasts"]
  bernoulli:
    random: "Z"
    fixed: "pair potential outcomes Y_ij(z_i, z_j), design probabilities, and weights"
    law: "independent Z_i ~ Bernoulli(p_i); Theorems 3 to 6 also bound p_i away from 0 and 1"
    results: ["Theorem 2(i)", "Theorem 2(ii)", "Theorem 3", "Equation (6)", "Theorem 4", "Theorem 5", "Section 4, σ̂² not conservative", "Theorem 6", "Section 4, plug-in degree", "Section 7, unit outcomes", "Hájek estimator", "Relative-difference estimators", "Simulations and applications"]
  complete:
    random: "Z"
    fixed: "pair potential outcomes Y_ij(z_i, z_j), design probabilities, and weights"
    law: "uniform over assignments with exactly n_1 treated units"
    results: ["Theorem 2(i)", "Theorem 2(ii)", "Theorem 3", "Variance under complete randomization", "Hájek estimator", "Simulations and applications"]
  cluster:
    random: "one treatment per cluster"
    fixed: "pair potential outcomes Y_ij(z_i, z_j), design probabilities, and weights, and a partition into L clusters"
    law: "all units of cluster l share one Bernoulli(p_l) draw"
    results: ["Supplement S.1, cluster randomization"]
results:
  # v2 lines 148, 152-155
  - label: "Equation (1)"
    kind: "definition"
    source: "own"
    statement: |2
      {We reserve an auxiliary symbol $\dagger$ to denote the absence of an interaction. Thus, $Y_{ij}=\dagger$ when units $i$ and $j$ do not interact, whereas $Y_{ij}$ takes a real value whenever an interaction is observed. For non-negative outcomes, such as message counts, call durations, or binary click indicators, one may equivalently encode the absence of an interaction by taking $\dagger=0$. When zero is itself a substantively meaningful observed value, $\dagger$ is kept as a distinct symbol in the aggregations below. The theoretical results are identical under either encoding.} Based on this, we define the upstream and downstream neighbour sets of unit $i$ according to the direction of the dyadic outcomes: $\mathcal{U}_{i} = \{j: Y_{ji} \neq \dagger\}$ and $\mathcal{D}_i = \{j: Y_{ij} \neq \dagger\}$, respectively. The total neighbour set of unit $i$ is then given by $\mathcal{N}_{i}=\mathcal{U}_{i}\cup\mathcal{D}_{i}$.
      For additive dyadic data, we consider three unit-level aggregates:
      \begin{equation}\label{eq:outcomes}
      U_{i} = \sum_{j\in \mathcal{U}_{i}} Y_{ji}, \quad D_{i} = \sum_{j\in \mathcal{D}_{i}} Y_{ij},\quad Y_i = \sum_{j\in \mathcal{N}_{i}} (Y_{ij}+Y_{ji}) = U_{i} + D_{i}.
      \end{equation}
    inherits: []
    depends_on: []
    readings:
      - choice: "The value of an absent interaction."
        reading: "Ydagger = 0 in every sum; the degrees count partners with Y_ij or Y_ji different from dagger."
        evidence: "The paper says the theoretical results are identical under either encoding (the quoted paragraph)."

  # v2 line 213
  - label: "Notation: potential neighbour sets"
    kind: "definition"
    source: "own"
    statement: |2
      For each assignment vector $\bm z$, define the potential neighbour sets $\mathcal{U}_i(\bm z)=\{j:Y_{ji}(\bm z)\neq\dagger\}$, $\mathcal{D}_i(\bm z)=\{j:Y_{ij}(\bm z)\neq\dagger\}$, and $\mathcal{N}_i(\bm z)=\mathcal{U}_i(\bm z)\cup\mathcal{D}_i(\bm z)$. The corresponding unit-level potential outcomes $U_i(\bm z)$, $D_i(\bm z)$, and $Y_i(\bm z)$ are defined by applying \eqref{eq:outcomes} to these potential neighbour sets and potential dyadic outcomes. {We allow the neighbour sets to vary with treatment status, which differs from the majority of existing literature that assumes a fixed interference network before and after the experiments. Recent work also allows treatment-dependent interaction structures in unit-level outcome models, for example through mis-specified exposure mapping \citep{savje2024causal} or  instrumental variables based on neighbourhood treatment \citep{gao2024endogenous, gao2024dissertation, shankar2025experimentation}. Our setting differs in focusing on dyadic potential outcomes and randomization-based inference, with the assignment mechanism as the only source of stochastic variation.}
    inherits: []
    depends_on: ["Equation (1)"]
    readings: []

  # v2 lines 215-218
  - label: "Equation (2)"
    kind: "definition"
    source: "own"
    statement: |2
      Consider the two counterfactual regimes in which all units receive treatment or all units receive control. The global average treatment effect for unit-level outcomes is defined as
      \begin{equation}\label{eq:tte}
          {\tau} = \frac{1}{n}\sum_{i=1}^n \{U_{i}(\bm{1}) - U_{i}(\bm{0})\} = \frac{1}{n}\sum_{i=1}^n \{D_{i}(\bm{1}) - D_{i}(\bm{0})\},
      \end{equation}
    inherits: ["Assumption 1"]
    depends_on: ["Equation (1)", "Notation: potential neighbour sets"]
    readings:
      - choice: "Whether tau counts unit-specific outcomes Y_ii."
        reading: "Only i != j, except in Section 7."
        evidence: "Assumption 1 sets Y_ii = dagger in the main analysis."

  # v2 lines 230-232
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |2
      \begin{assumption}[Dyadic interference]\label{asmp:pairitf}
      $Y_{ij}(\bm{z}) = Y_{ij}(z_i, z_j)$ for $i\neq j$. In the main analysis, we set $Y_{ii}(\bm z)=\dagger$ for all $i$ and $\bm{z}$.
      \end{assumption}
    inherits: []
    depends_on: []
    readings: []

  # v2 lines 266-269
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |2
      Let $p_{i} = \pr(Z_{i}=1)$ and $q_i = \pr(Z_i=0)$, and define $P_1 = \min_{1\leq i\leq n}p_i$ and $P_0 = \min_{1\leq i\leq n} q_i$ as the minimum of treatment and control probabilities, respectively.
      \begin{assumption}[Positivity]\label{asmp:positivity}
      $P_1>0$ and $P_0 > 0$ for all $n$.
      \end{assumption}
    inherits: []
    depends_on: []
    readings: []

  # v2 lines 275-279
  - label: "Equation (3)"
    kind: "definition"
    source: "own"
    statement: |2
      To estimate $\tau$, one approach is to leverage the unit-level outcomes by  constructing a class of Horvitz-Thompson type  estimators,
      \begin{equation}\label{eq:unit_weight}
          \tilde{\tau}(\bm{Y}) = \frac{1}{n}\sum_{i=1}^{n} \left(\frac{Z_i}{a_i} - \frac{1-Z_i}{b_i}\right)Y_i,
      \end{equation}
      where $a_i, b_i$ denote some pre-specified weights for units. Alternatively, one could also use either upstream or downstream unit-level outcomes and construct estimators $\tilde{\tau}(\bm{U})$ and $\tilde{\tau}(\bm{D})$.
    inherits: []
    depends_on: ["Equation (1)"]
    readings: []

  # v2 lines 281-283; both halves of Theorem 1 are one theorem
  - label: "Theorem 1(i)"
    kind: "result"
    source: "own"
    statement: |2
      \begin{theorem}\label{thm:nodestimator}
          {Under Assumptions~\ref{asmp:pairitf}--\ref{asmp:positivity}, (i) For any pre-specified weights $a_i,b_i\in(0,1)$, the estimators $\tilde{\tau}(\bm U)$ and $\tilde{\tau}(\bm D)$ are not uniformly unbiased for $\tau$ over the class of potential outcomes satisfying Assumption~\ref{asmp:pairitf}; (ii) the estimator $\tilde\tau(\bm Y)$ is uniformly unbiased for $\tau$ over the same class if and only if $p_i=a_i=b_i=1/2$, for $i=1,\ldots,n.$ }
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Equation (2)", "Equation (3)"]
    readings:
      - choice: "What \"uniformly unbiased\" quantifies over."
        reading: "For a fixed design and fixed weights, E equals tau for every table of pair potential outcomes satisfying Assumption 1."
        evidence: "The statement says \"over the class of potential outcomes satisfying Assumption 1\"."
      - choice: "Which designs."
        reading: "Any design with positive marginals, as the hypotheses say; the failure without independent assignment is a finding (note, section 5), not a reading."
        evidence: "Only Assumptions 1 and 2 are assumed."

  # v2 lines 281-283, 287
  - label: "Theorem 1(ii)"
    kind: "result"
    source: "own"
    statement: |2
      \begin{theorem}\label{thm:nodestimator}
          {Under Assumptions~\ref{asmp:pairitf}--\ref{asmp:positivity}, (i) For any pre-specified weights $a_i,b_i\in(0,1)$, the estimators $\tilde{\tau}(\bm U)$ and $\tilde{\tau}(\bm D)$ are not uniformly unbiased for $\tau$ over the class of potential outcomes satisfying Assumption~\ref{asmp:pairitf}; (ii) the estimator $\tilde\tau(\bm Y)$ is uniformly unbiased for $\tau$ over the same class if and only if $p_i=a_i=b_i=1/2$, for $i=1,\ldots,n.$ }
      \end{theorem}
      The condition in Result~(ii) is therefore a knife-edge case: it requires balanced independent Bernoulli assignment together with matching unit weights.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Equation (2)", "Equation (3)"]
    readings:
      - choice: "Whether independent Bernoulli assignment is part of the condition."
        reading: "The printed \"if and only if\" is in p_i, a_i, b_i alone; the sentence after it (line 285) adds \"balanced independent Bernoulli design\"."
        evidence: "Lines 285 and 287; the gap between the two is a finding (note, section 5)."

  # v2 line 285. v1 states inconsistency inside Theorem 1(i) (v1 line 358)
  - label: "Section 2, inconsistency of the unit-level contrasts"
    kind: "result"
    source: "own"
    statement: |2
      {Theorem~\ref{thm:nodestimator} shows the weighted estimators based on upstream and downstream aggregated outcomes are not uniformly unbiased, and the total unit-level estimator is uniformly unbiased only under the balanced independent Bernoulli design with matching weights. Outside this special case, one can construct non-degenerate sequences of potential outcomes for which the unit-level estimator has non-vanishing bias. The failure is not caused by aggregation, but by the fact that aggregation mixes dyads with different endpoint treatment configurations, thereby changing the exposure structure relative to the global average treatment effect. Similarly, under Assumptions~\ref{asmp:pairitf}--\ref{asmp:positivity}, one can also construct sequences of potential outcomes for which $\tilde\tau(\bm U)$ and $\tilde\tau(\bm D)$ are inconsistent for $\tau$.}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Theorem 1(i)"]
    readings: []

  # v2 lines 295-296, 298-302
  - label: "Equation (4)"
    kind: "definition"
    source: "own"
    statement: |2
      Let $Z_{ij} = Z_{i}Z_{j}$ and $\overline{Z}_{ij} = (1-Z_i)(1-Z_j)$ be the indicators that units $(i,j)$ both receiving the treatment or the control, respectively.
      Suppose $p_{ij} = E(Z_{ij})$ and $q_{ij} = E(\overline{Z}_{ij})$ are known under the randomization design. {Throughout the theoretical statements below, the dyad-level inclusion probabilities $p_{ij}$ and $q_{ij}$ appearing in inverse-probability weights are assumed to be strictly positive; under complete randomization this requires at least two treated/control units. Under Assumption~\ref{asmp:pairitf}, an observed dyad contributes information about the all-treated potential outcome only when both endpoints are treated, and about the all-control potential outcome only when both endpoints are under control. }
      \begin{equation}
      \begin{aligned}\label{eq:tauhat}
      \hat{\tau}_{\rm HT}= \frac{1}{n}\sum_{i=1}^n \sum_{j\in \mathcal{D}_i}\left(\frac{Z_{ij}}{p_{ij}} - \frac{\overline{Z}_{ij}}{q_{ij}}\right)Y_{ij}.
      \end{aligned}
      \end{equation}
    inherits: ["Assumption 1"]
    depends_on: ["Equation (1)", "Notation: potential neighbour sets"]
    readings:
      - choice: "Positivity of the pair probabilities."
        reading: "p_ij > 0 and q_ij > 0; under complete randomization at least two units per arm."
        evidence: "Stated in the quoted paragraph; Assumption 2 alone does not imply it."

  # v2 lines 306-311 (Equation (5))
  - label: "Hájek estimator"
    kind: "result"
    source: "own"
    statement: |2
      In addition, a H\'{a}jek type estimator \citep{hajek1971comment} is proposed
      \begin{equation}\label{eq:tauha}
      \begin{aligned}
          \hat{\tau}_{\rm H\acute{A}} =&  \frac{1}{\hat{n}_1}\sum_{i=1}^n \sum_{j\in \mathcal{D}_i}  \frac{Z_{ij}Y_{ij}}{p_{ij}} -  \frac{1}{\hat{n}_0}\sum_{i=1}^n \sum_{j\in \mathcal{D}_i} \frac{\overline{Z}_{ij}Y_{ij}}{q_{ij}},
      \end{aligned}
      \end{equation}
    inherits: ["Assumption 1"]
    depends_on: ["Equation (4)"]
    readings:
      - choice: "The value when no unit is in an arm."
        reading: "Left open; the text does not define the estimator when a denominator is 0."
        evidence: "Finding 8.2 needs n P_1 to infinity."

  # v2 lines 323-324
  - label: "Bernoulli and complete randomization"
    kind: "definition"
    source: "own"
    statement: |2
      Under Bernoulli randomization, the assignment probability is ${\rm pr}(\bm{z})=\prod_{i=1}^n p_{i}^{z_i}q_{i}^{1-z_i}$, where each $Z_i$ independently follows ${\rm Bernoulli}(p_i)$ for prescribed probabilities $p_i$ for $1\leq i\leq n$. This design is common in online controlled experiments.
      Under complete randomization, the number of treated units is fixed at $n_1$, and all assignments with exactly $n_1$ treated units are equally likely:
    inherits: []
    depends_on: []
    readings: []

  # v2 lines 330-341
  - label: "Definition 1"
    kind: "definition"
    source: "own"
    statement: |2
      \begin{definition}\label{def:avg}
      For $\mathsf z\in\{0,1\}$, let $\bm{\mathsf z}=(\mathsf z,\ldots,\mathsf z)$ denote the assignment vector of length $n$ under which all units receive treatment status $\mathsf z$. Define
      \begin{itemize}
      \item the average counterfactual degree: $d_{1}(\mathsf{z}) = n^{-1}\sum_{i=1}^n |\mathcal{N}_{i}(\bm{\mathsf{z}})|$;
      \item {the mean squared counterfactual degree:} $
      d_{2}(\mathsf{z}) = n^{-1}\sum_{i=1}^n |\mathcal{N}_{i}(\bm{\mathsf{z}})|^2;
      $
      \item the maximum counterfactual degree: $
      d_{\infty}(\mathsf{z}) = \max_{1\leq i\leq n} |\mathcal{N}_{i}(\bm{\mathsf{z}})|.
      $
      \end{itemize}
      \end{definition}
    inherits: []
    depends_on: ["Notation: potential neighbour sets"]
    readings: []

  # v2 lines 346-348
  - label: "Assumption 3"
    kind: "assumption"
    source: "own"
    statement: |2
      \begin{assumption}\label{asmp:bound}
          The potential dyadic outcomes are uniformly bounded: for all $n\geq 2$, $\max_{1\leq i,j\leq n}\max_{\bm{z}\in\{0,1\}^n} |Y_{ij}(\bm{z})| \leq K$ for some constant $K>0$.
      \end{assumption}
    inherits: []
    depends_on: []
    readings: []

  # v2 lines 352-361; parts (i) and (ii) are one theorem
  - label: "Theorem 2(i)"
    kind: "result"
    source: "own"
    statement: |2
      \begin{theorem}\label{thm:rate}
      Under Assumptions \ref{asmp:pairitf}-\ref{asmp:bound},
      with Bernoulli randomization or complete randomization, (i). the estimator $\hat{\tau}_{\rm HT}$ is unbiased; (ii).
      $
          \hat{\tau}_{\rm HT}-\tau =  {O}_{p}\left(r_n\right)$ and $\hat{\tau}_{\rm H\acute{A}}-\tau= {O}_{p}\left(r_n\right)
      $
      where \[
          r_n = \max_{\mathsf{z}\in\{0,1\}}\left\{P_{\mathsf{z}}^{-1}d_{1}(\mathsf{z})^{1/2} , P_{\mathsf{z}}^{-1/2}d_{2}(\mathsf{z})^{1/2} \right\} n^{-1/2}.
          \]
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Equation (2)", "Equation (4)", "Bernoulli and complete randomization"]
    readings:
      - choice: "Pair positivity under complete randomization."
        reading: "n_1 >= 2 and n - n_1 >= 2."
        evidence: "v2 line 296."

  # v2 lines 352-361
  - label: "Theorem 2(ii)"
    kind: "result"
    source: "own"
    statement: |2
      \begin{theorem}\label{thm:rate}
      Under Assumptions \ref{asmp:pairitf}-\ref{asmp:bound},
      with Bernoulli randomization or complete randomization, (i). the estimator $\hat{\tau}_{\rm HT}$ is unbiased; (ii).
      $
          \hat{\tau}_{\rm HT}-\tau =  {O}_{p}\left(r_n\right)$ and $\hat{\tau}_{\rm H\acute{A}}-\tau= {O}_{p}\left(r_n\right)
      $
      where \[
          r_n = \max_{\mathsf{z}\in\{0,1\}}\left\{P_{\mathsf{z}}^{-1}d_{1}(\mathsf{z})^{1/2} , P_{\mathsf{z}}^{-1/2}d_{2}(\mathsf{z})^{1/2} \right\} n^{-1/2}.
          \]
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Equation (2)", "Equation (4)", "Definition 1", "Bernoulli and complete randomization", "Hájek estimator"]
    readings:
      - choice: "What O_p is along."
        reading: "A sequence of finite populations and designs indexed by n, with P_1 and P_0 allowed to tend to 0."
        evidence: "Line 364 says the factor P_z is kept so that the probabilities may decrease with n."

  # v2 lines 375-383
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |2
      In the remainder of the paper, we assume that the treatment and control probabilities are bounded away from zero, i.e., $\min(P_1,P_0)>c$ for some constant $c>0$. This condition   holds when treatment and control fractions are non-vanishing and simplifies the rate in Theorem~\ref{thm:rate}.
      \begin{theorem}\label{thm:p}
          For Bernoulli randomization or complete randomization with $\min(P_1,P_0)>c$ for some $ c>0$, under Assumptions \ref{asmp:pairitf} and \ref{asmp:bound},
          we have
          $
          \hat{\tau}_{\rm HT}-\tau = {O}_{p}\left(\max_{\mathsf{z}\in\{0,1\}} d_{2}(\mathsf{z})^{1/2} n^{-1/2} \right)
          $ and $\hat{\tau}_{\rm H\acute{A}}-\tau = {O}_{p}\left(\max_{\mathsf{z}\in\{0,1\}} d_{2}(\mathsf{z})^{1/2} n^{-1/2} \right).$
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 3"]
    depends_on: ["Equation (4)", "Definition 1", "Hájek estimator", "Theorem 2(ii)"]
    readings: []

  # v2 lines 399-402
  - label: "Assumption 4"
    kind: "assumption"
    source: "own"
    statement: |2
      \begin{assumption}\label{asmp:netrate}
      {Suppose the estimators have positive variance $\sigma_{\rm HT}^2=\operatorname{var}(\hat{\tau}_{\rm HT}) > 0$ and $\sigma_{\rm H\acute{A}}^2=\operatorname{var}(\hat{\tau}_{\rm H\acute{A}}) > 0$, and
      $\max_{\mathsf{z}\in\{0,1\}}d_{\infty}(\mathsf{z})n^{-2/3} \max\{\sigma_{\rm HT}^{-1},\sigma_{\rm H\acute{A}}^{-1}\} = o(1)$.}
      \end{assumption}
    inherits: []
    depends_on: ["Definition 1", "Equation (4)", "Hájek estimator"]
    readings:
      - choice: "Which variance the condition uses for the HT claim."
        reading: "d_inf n^(-2/3) / sigma_HT = o(1); the printed condition also asks it of sigma_HA."
        evidence: "The maximum over the two inverse standard deviations is printed."

  # v2 lines 405-414
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |2
      \begin{theorem}\label{thm:clt}
          For Bernoulli randomization with $\min(P_1,P_0)>c$ for some $c>0$, under Assumptions \ref{asmp:pairitf}-\ref{asmp:netrate}, we have
          $
         \sigma_{\rm HT}^{-1}(\hat\tau_{\rm HT} - \tau) \stackrel{d}{\rightarrow} N(0,1)
          $
          and
          $
          \sigma_{\rm H\acute{A}}^{-1}(\hat\tau_{\rm H\acute{A}} - \tau) \stackrel{d}{\rightarrow} N(0,1).
          $
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: ["Equation (4)", "Hájek estimator", "Bernoulli and complete randomization"]
    readings: []

  # v2 lines 430-437
  - label: "Equation (6)"
    kind: "result"
    source: "own"
    statement: |2
      Denote $S_{ij} = Y_{ij} +Y_{ji}$ and $S_{ij}(z_i,z_j) = Y_{ij}(z_i,z_j) +Y_{ji}(z_j,z_i)$. Under Bernoulli randomization, the variance of the estimator $\hat{\tau}_{\rm HT}$ can be written as
      \begin{equation}\label{eq:vartau}
      \begin{aligned}
      \sigma^2_{\rm HT} = &
      \frac{1}{n^2}\sum_{i=1}^n \sum_{j\neq i} \bigg\{\frac{1}{2}\left( \frac{S_{ij}(1,1)^2}{p_{ij}} + \frac{S_{ij}(0,0)^2}{q_{ij}} - (\tau_{ij} + \tau_{ji})^2 \right)\\
      + &\sum_{\substack{\substack{k\neq i\\k\neq j}}} \left(\frac{S_{ij}(1,1)S_{ik}(1,1)}{p_i} + \frac{S_{ij}(0,0)S_{ik}(0,0)}{q_i}\right) - (\tau_{ij}+\tau_{ji})(\tau_{ki} + \tau_{ik}) \bigg\}.
      \end{aligned}
      \end{equation}
    inherits: ["Assumption 1"]
    depends_on: ["Equation (4)", "Bernoulli and complete randomization"]
    readings:
      - choice: "Scope of the sum over k in the second line."
        reading: "The product (tau_ij + tau_ji)(tau_ki + tau_ik) is inside the sum over k."
        evidence: "It contains the free index k; the display closes the parenthesis before it (finding, severity nit)."

  # v2 lines 439-444
  - label: "Equation (7)"
    kind: "definition"
    source: "own"
    statement: |2
      We start with a plug-in variance estimator,
      \begin{equation}\label{eq:varest}
      \begin{aligned}
      \hat{\sigma}^2 =& \frac{1}{n^2}\sum_{i=1}^n \sum_{j\neq i} \bigg\{\frac{1}{2} \left( \frac{Z_{ij}}{p_{ij}^2} + \frac{\overline{Z}_{ij}}{q_{ij}^2} \right) S_{ij}^2 +  \sum_{\substack{k\neq i\\k\neq j}} \left( \frac{Z_{ijk}}{p_{ij}p_{ik}} + \frac{\overline{Z}_{ijk}}{q_{ij}q_{ik}} \right) S_{ij}S_{ik}\bigg\},
      \end{aligned}
      \end{equation}
    inherits: []
    depends_on: ["Equation (4)"]
    readings: []

  # v2 lines 448-450
  - label: "Assumption 5"
    kind: "assumption"
    source: "own"
    statement: |2
      \begin{assumption}\label{asmp:var}
          $\max_{\mathsf{z}\in\{0,1\}}\{d_{\infty}(\mathsf{z})d_{2}(\mathsf{z})^{-1/2} \}n^{-1/2} = o(1)$.
      \end{assumption}
    inherits: []
    depends_on: ["Definition 1"]
    readings: []

  # v2 lines 456-462
  - label: "Theorem 5"
    kind: "result"
    source: "own"
    statement: |2
      \begin{theorem}\label{thm:varbias}
      For Bernoulli randomization with $\min(P_1,P_0)>c$ for some $c>0$, under Assumptions \ref{asmp:pairitf}-\ref{asmp:bound} and \ref{asmp:var}, we have
      \[
      \max_{\mathsf{z}\in\{0,1\}}nd_{2}(\mathsf{z})^{-1} \{\hat{\sigma}^2 -\sigma^2_{\rm HT} - {\rm bias}(\hat{\sigma}^2) \} =o_p(1),
      \]
      where ${\rm bias}(\hat{\sigma}^2)= n^{-2}\sum_{i=1}^n \sum_{j\neq i} \{(\tau_{ij} + \tau_{ji})^2 / 2+ \sum_{\substack{k\neq i\\k\neq j}}  (\tau_{ij} + \tau_{ji})(\tau_{ik} + \tau_{ki})\}.$
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 5"]
    depends_on: ["Equation (6)", "Equation (7)", "Definition 1"]
    readings:
      - choice: "The maximum over z when the braces do not depend on z."
        reading: "The claim is n / min_z d_2(z) times the error = o_p(1)."
        evidence: "The expression in braces has no z, so the maximum acts on n / d_2(z) only; this scale is finding 8.4."

  # v2 lines 465-466
  - label: "Section 4, σ̂² not conservative"
    kind: "result"
    source: "own"
    statement: |2
      If all dyadic treatment effects are non-negative, then ${\rm bias}(\hat{\sigma}^2)\geq0$ and $\hat{\sigma}^2$ is asymptotically conservative.
      In general, however, dyadic effects may have mixed signs, so the bias need not be non-negative and $\hat{\sigma}^2$ is not guaranteed to be conservative.
    inherits: ["Assumption 1"]
    depends_on: ["Theorem 5"]
    readings: []

  # v2 lines 469-472
  - label: "Equation (8)"
    kind: "definition"
    source: "own"
    statement: |2
      \begin{equation}\label{eq:varest2}
      \begin{aligned}  \hat{\sigma}^2(\Delta) =& \frac{1}{n^2}\sum_{i=1}^n \sum_{j\neq i} \bigg\{ \frac{1}{2}\bigg(\frac{Z_{ij}}{p_{ij}^2} + \frac{\overline{Z}_{ij}}{q_{ij}^2}\bigg)S_{ij}^2 + \Delta\bigg(\frac{Z_{ij}}{p_{ij}} + \frac{\overline{Z}_{ij}}{q_{ij}}\bigg)S_{ij}^2 + \sum_{\substack{k\neq i\\k\neq j}} \bigg( \frac{q_iZ_{ijk}}{p_{ij}p_{ik}} + \frac{p_i\overline{Z}_{ijk}}{q_{ij}q_{ik}} \bigg) S_{ij}S_{ik} \bigg\}.
      \end{aligned}
      \end{equation}
    inherits: []
    depends_on: ["Equation (7)"]
    readings: []

  # v2 lines 483-486
  - label: "Theorem 6"
    kind: "result"
    source: "own"
    statement: |2
      \begin{theorem}\label{thm:varconserv}
      For Bernoulli randomization with $\min(P_1,P_0)>c$ for some $c>0$, under Assumptions~\ref{asmp:pairitf}--\ref{asmp:bound} and~\ref{asmp:var}, if $\Delta\geq \max_{\mathsf{z}\in\{0,1\}} d_{\infty}(\mathsf{z})$, then
      $ {\rm pr}\{\hat{\sigma}^2(\Delta) \geq \sigma^2_{\rm HT}\}\rightarrow 1$ as $n\rightarrow\infty$; that is, $\hat{\sigma}^2(\Delta)$ is asymptotically conservative.
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 5"]
    depends_on: ["Equation (6)", "Equation (8)", "Definition 1"]
    readings:
      - choice: "Whether Delta may grow with n."
        reading: "Delta = Delta_n, any value at least max_z d_inf(z); no upper bound is stated."
        evidence: "The condition involves d_inf, which depends on n."

  # v2 lines 491-493
  - label: "Section 4, plug-in degree"
    kind: "result"
    source: "own"
    statement: |2
      Alternatively, in the absence of a known graph-based upper bound, one can use a plug-in estimate of the maximum counterfactual degree:
      $\hat d_{\infty} = \max_{1\leq i\leq n}  \sum_{j\neq i} \mathbbm{1}(Y_{ij} \neq \dagger \text{ or }Y_{ji} \neq \dagger) (p^{-1}_{ij}Z_{ij}  + q_{ij}^{-1}\overline{Z}_{ij})$ where $\mathbbm{1}(\cdot)$ is the indicator function.
      {This estimator upweights observed treated and control dyads to account for unobserved counterfactual neighbours. By Jensen's inequality, its expectation provides an upper bound on the maximum counterfactual degree. Thus, $\hat d_\infty$ can serve as a practical, conservative choice of $\Delta$ in expectation. The choice of $\Delta$ controls an explicit trade-off: smaller $\Delta$ yields narrower intervals but weaker conservativeness guarantees, while larger $\Delta$ yields wider intervals. When the realized network is approximately degree-regular, $\Delta=d_1$ provides a convenient default; when degree heterogeneity is pronounced, $\Delta=\hat d_\infty$ is a more conservative choice.}
    inherits: ["Assumption 1"]
    depends_on: ["Definition 1"]
    readings:
      - choice: "What \"upper bound on the maximum counterfactual degree\" means."
        reading: "E of the plug-in maximum is at least max_z d_inf(z)."
        evidence: "The sentence names its expectation and Jensen's inequality."

  # v2 lines 507-508, 668: openings of Sections 5 and 6 only; no formal claim
  - label: "Simulations and applications"
    kind: "result"
    source: "own"
    statement: |2
      We conduct numerical simulations to evaluate the performance of the proposed estimators and compare them with competing estimators based on unit-level outcomes.
      We first generate a directed network $\mathcal{G}$ based on a Barab{\\'a}si–Albert scale-free model \citep{albert2002statistical} with average degree $d_1$.
      Large-scale technology companies routinely use A/B tests to evaluate product changes, including user-interface updates, recommendation algorithms, and communication-quality improvements. We illustrate the proposed methods using two A/B tests conducted on the WeChat experimentation platform.
    inherits: []
    depends_on: []
    readings: []

  # v2 lines 672-687
  - label: "Relative-difference estimators"
    kind: "result"
    source: "own"
    statement: |2
      We analyse several dyadic outcomes $Y_{m,ij}$ ($m=1,2,3$ for experiment 1 and $m=4,5$ for experiment 2). These metrics capture both user-interaction and system-performance outcomes during the experimental period. The corresponding platform-level metric is $\mathsf{Metric}_{m}=n^{-1}\sum_{i=1}^{n}\sum_{j\in\mathcal{D}_i}Y_{m,ij}$. The targeted estimand is the relative difference
      \[
      \mathsf{RD}_m =\frac{\sum_{i=1}^{n}\{\sum_{j\in\mathcal{D}_i(\bm{1})}Y_{m,ij}(\bm{1})-\sum_{j\in\mathcal{D}_i(\bm{0})}Y_{m,ij}(\bm{0})\}}{\sum_{i=1}^{n}\sum_{j\in\mathcal{D}_i(\bm{0})}Y_{m,ij}(\bm{0})},
      \]
      since proportional changes are the standard reporting scale for online experiments. Due to commercial confidentiality, we cannot disclose the exact metric definitions or the absolute sample sizes for the five outcomes. All data were collected with user authorization and were de-identified before analysis. A/A tests and sample-ratio-mismatch diagnostics were conducted to validate the randomization and data-collection pipeline.


      {
      We estimate the relative difference of the global average treatment effect, $\mathsf{RD}_m$. The dyadic and unit-level  relative-difference estimators are
      \[
      \widehat{\mathsf{RD}}_{m, {\rm H\acute{A}}}
      =\left(\hat{n}_0^{-1}\sum_{i=1}^n \sum_{j\in \mathcal{D}_{i}}q^{-1}_{ij} \overline{Z}_{ij}Y_{m,ij}\right)^{-1}
      \hat\tau_{m, {\rm H\acute{A}}},\quad \widetilde{\mathsf{RD}}_m
      =\left(n^{-1}\sum_{i=1}^nq^{-1}_{i} \overline{Z}_{i} Y_{m,i}\right)^{-1}
      \tilde\tau(\bm{Y}_m).
      \]
    inherits: ["Assumption 1"]
    depends_on: ["Hájek estimator", "Equation (3)"]
    readings: []

  # v2 lines 772-779
  - label: "Section 7, unit outcomes"
    kind: "result"
    source: "own"
    statement: |2
      The framework can be extended to settings in which dyadic and unit-specific outcomes are both of substantive interest. In the link-sharing example, $Y_{ij}$ may denote the number of videos shared by user $i$ and subsequently viewed by user $j$, while $Y_{ii}$ may capture videos viewed by user $i$ through channels that are not attributable to a specific sharing dyad, such as search or recommendation feeds. In this case, the upstream aggregate can be defined as
      $U_i=Y_{ii}+\sum_{j\in\mathcal U_i}Y_{ji}.$
      When $Y_{ii}$ depends only on the unit's own treatment assignment, i.e., $Y_{ii}(\bm z)=Y_{ii}(z_i)$, the Horvitz--Thompson estimator is modified by including an additional unit-level term
      $
      \hat{\tau}_{\operatorname{Mix-HT}} = \hat{\tau}_{\rm HT}
       + n^{-1}\sum_{i=1}^n\left\{p_i^{-1}Z_i-q_i^{-1}(1-Z_i)\right\}Y_{ii},
      $
      and its large-sample properties follow by combining the dyadic arguments with standard design-based arguments for unit-level outcomes.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Equation (4)"]
    readings:
      - choice: "What is claimed about the modified estimator."
        reading: "Its unbiasedness for tau including the Y_ii contrast. The text does not say \"unbiased\"; it says only that large-sample properties follow."
        evidence: "The unit term is a Horvitz-Thompson contrast, whose mean is immediate; the estimand tau then includes (1/n) sum_i {Y_ii(1) - Y_ii(0)}."

  # v1 lines 1264-1276, proof of Theorem 2; v2 has no supplement and states no variance under complete randomization
  - label: "Variance under complete randomization"
    kind: "result"
    source: "own"
    statement: |2
      Combining all above, the variance of $\hat{\mu}_{1}$ is
      \begin{eqnarray*}
        \operatorname{var}(\hat{\mu}_{1}) &\lesssim& \frac{1}{n^2}\sum_{i=1}^n  \left(P_1^{-2} -1\right) \bigg(\sum_{j\in\mathcal{D}_{i}(\bm{1})} Y_{ij}(1,1)^2  + \sum_{j\in\mathcal{U}_{i}(\bm{1})\cap \mathcal{D}_{i}(\bm{1})} Y_{ji}(1,1)Y_{ij}(1,1)\bigg)  \\
        &&+ \frac{1}{n^2}\sum_{i=1}^n \sum_{j\in\mathcal{D}_{i}(\bm{1})} \left(P_1^{-1} - 1\right) \bigg( \sum_{k\in\mathcal{D}_i(\bm{1})} Y_{ij}(1,1)Y_{ik}(1,1)+ \sum_{k\in\mathcal{U}_i(\bm{1})} Y_{ij}(1,1)Y_{ki}(1,1)\bigg) \\
        &&+ \frac{1}{n^2}\sum_{i=1}^n \sum_{j\in\mathcal{U}_{i}(\bm{1})}\left(P_1^{-1} - 1\right) \bigg( \sum_{k\in\mathcal{D}_i(\bm{1})} Y_{ji}(1,1)Y_{ik}(1,1)+ \sum_{k\in\mathcal{U}_i(\bm{1})} Y_{ji}(1,1)Y_{ki}(1,1)\bigg)\\
        &&+  \frac{1}{n^3}\sum_{i=1}^n \sum_{j\in\mathcal{D}_i(\bm{1})} \sum_{k\neq i, k\neq j}\sum_{l\in\mathcal{D}_{k}(\bm{1}), l\neq i, l\neq j} P_1^{-1} Y_{ij}(1,1)Y_{kl}(1,1)\\
        &\leq & \frac{2K^2}{n^2P_1}\bigg[\sum_{i=1}^n  P_1^{-1}|\mathcal{N}_{i}(\bm{1})| + \sum_{i=1}^n |\mathcal{N}_{i}(\bm{1})|^2 + \sum_{i=1}^n \sum_{j\in\mathcal{N}_{i}(\bm{1})} |\mathcal{N}_j(\bm{1})| + \left\{\binom{nd_1(1)}{2} - nd_2(1)\right\}n^{-1} \bigg] \\
        &= & \frac{2K^2}{n}\left(\frac{d_{1}(1)}{P_1^2} + \frac{2d_{2}(1)}{P_1} + \frac{d_{1}(1)^2}{2P_1} - \frac{d_{1}(1)^2}{2nP_1} - \frac{d_{2}(1)}{n^2P_1}\right)\\
        &= &  O \left(\left\{P_1^{-2}d_{1}(1) + P_1^{-1}d_{2}(1)\right\}n^{-1}\right).
      \end{eqnarray*}
      The last equation holds since $d_2(\mathsf{z})\geq d_1(\mathsf{z})^2$.
      Similarly, one can show that under complete randomization $
      \operatorname{var}(\hat{\mu}_{0}) = O \left(\left\{P_0^{-2}d_{1}(0) + P_0^{-1}d_{2}(0)\right\}n^{-1}\right).$
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Equation (4)", "Definition 1", "Bernoulli and complete randomization"]
    readings: []

  # v1 lines 820-821, 824-834, 843-851, 857-859, 863-865, 954-956 (v1 supplement)
  - label: "Supplement S.1, cluster randomization"
    kind: "result"
    source: "own"
    statement: |2
      A widely used approach is cluster randomization: suppose $n$ units are partitioned into $L$ disjoint clusters $\{\mathcal{C}_{\ell}\}_{\ell=1}^{L}$ with $\mathcal{C}_{k}\cap \mathcal{C}_{\ell} = \emptyset$ for $1\leq k\neq \ell\leq L$, where the partitioning is derived from the structure of the network structure induced by dyadic outcomes. Under this design, treatment is assigned at the cluster level, with all units within a cluster receiving the same intervention. Formally, for each unit $i\in\mathcal{C}_{\ell}$, the treatment indicator $Z_{i} \sim {\rm Bernoulli}(p_\ell)$, and $Z_i=Z_j$ when $i,j\in\mathcal{C}_{\ell}$. For the existence of clusters with any given network sequence, we refer to \cite{leung2023network}.

      \begin{definition}[Number of boundary dyads of cluster]\label{def:edgebound}
          $\partial_{\mathcal{C}}(\mathsf{z}) = \sum_{i\in\mathcal{C}}|\mathcal{N}_i(\bm{\mathsf{z}})\setminus\mathcal{C}|$.
      \end{definition}

      \begin{definition}[Number of neighbors within a cluster]\label{def:numcluster}
          $I_{\mathcal{C}}(\mathsf{z}) = \sum_{i\in\mathcal{C}} |\mathcal{N}_i(\bm{\mathsf{z}})\cap\mathcal{C}|$.
      \end{definition}

      \begin{definition}[Squared number of neighbors within a cluster]\label{def:sqrcluster}
          $S_{\mathcal{C}}(\mathsf{z}) = \sum_{i\in\mathcal{C}}|\mathcal{N}_i(\bm{\mathsf{z}})\cap\mathcal{C}|^2$.
      \end{definition}
      \begin{theorem}\label{thm:clusterrate}
      Under Assumptions \ref{asmp:pairitf} and \ref{asmp:positivity}, with cluster randomization design,
      \[
      \hat{\tau}_{\rm HT}-\tau = O_{p}\bigg(\max_{\mathsf{z}\in\{0,1\}}\bigg\{P_{\mathsf{z}}^{-1}\bigg(\sum_{\ell=1}^L \{I_{\mathcal{C}_{\ell}}(\mathsf{z}) + \partial_{\mathcal{C}_{\ell}}(\mathsf{z})\}\partial_{\mathcal{C}_{\ell}}(\mathsf{z})\bigg)^{1/2}, P_{\mathsf{z}}^{-1/2}\bigg(\sum_{\ell=1}^L I^2_{\mathcal{C}_{\ell}}(\mathsf{z})\bigg)^{1/2}\bigg\} n^{-1}\bigg),
      \]
      \[
      \hat{\tau}_{\rm H\acute{A}}-\tau = O_{p}\bigg(\max_{\mathsf{z}\in\{0,1\}}\bigg\{P_{\mathsf{z}}^{-1}\bigg(\sum_{\ell=1}^L \{I_{\mathcal{C}_{\ell}}(\mathsf{z}) + \partial_{\mathcal{C}_{\ell}}(\mathsf{z})\}\partial_{\mathcal{C}_{\ell}}(\mathsf{z})\bigg)^{1/2}, P_{\mathsf{z}}^{-1/2}\bigg(\sum_{\ell=1}^L I^2_{\mathcal{C}_{\ell}}(\mathsf{z})\bigg)^{1/2}\bigg\} n^{-1}\bigg).
      \]
      \end{theorem}
      \begin{assumption}[Negligible maximum conductance]\label{asmp:cond}
          $\max_{\mathsf{z}\in\{0,1\}} \max_{1\leq \ell\leq L} \partial_{\mathcal{C}_{\ell}}(\mathsf{z})I^{-1}_{\mathcal{C}_{\ell}}(\mathsf{z}) = o(P_1P_0)$.
      \end{assumption}
      \begin{assumption}\label{asmp:cluster}
          $\max_{\mathsf{z}\in\{0,1\}}\max_{1\leq \ell \leq L} I^2_{\mathcal{C}_\ell}(\mathsf{z})S^{-1}_{\mathcal{C}_\ell}(\mathsf{z}) = O(1)$.
      \end{assumption}
      \begin{theorem}\label{thm:cluster}
          For cluster randomization, under Assumptions \ref{asmp:pairitf}-\ref{asmp:positivity} and \ref{asmp:cond}-\ref{asmp:cluster}, we have $\hat\tau_{\rm HT}-\tau = O_p(r_n)$ and $\hat\tau_{\rm H\acute{A}}-\tau = O_p(r_n)$ with $r_n$ defined in Theorem \ref{thm:rate}.
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Equation (4)", "Hájek estimator", "Theorem 2(ii)"]
    readings: []
symbols:
  - name: "sigma^2_HT, V-hat"
    meaning: "v2 writes sigma^2_HT and sigma-hat^2; v1's proofs write var(tau-hat_HT) and V-hat for the same two objects."
  - name: "d_1, d_2, d_inf"
    meaning: "Mean, mean square (not a variance), and maximum of |N_i(z)| over units, where N_i counts in- and out-partners once."
  - name: "P_z"
    meaning: "P_1 = min_i p_i and P_0 = min_i (1 - p_i), minima over units, not treated fractions."
  - name: "tau_ij"
    meaning: "Y_ij(1,1) - Y_ij(0,0), one ordered pair."
  - name: "S_ij"
    meaning: "Y_ij + Y_ji; S_ij(a, b) is the same at assignment (a, b), and each unordered pair appears twice in the double sum, hence the factor 1/2."
  - name: "max_z n d_2(z)^{-1}"
    meaning: "In Theorem 5 this is n over the smaller of the two mean squared degrees."
```

## 1 to 3. Means of the contrasts, partial enrollment, and clusters

These sections concern paper A and are in `docs/notes/deng-li-proof-check.md`. This note uses two
facts from there. The sum of the received and sent contrasts has mean
`τ + (1/n) ∑_{i≠j} (p_i + p_j − 1) ζ_ij`. And under partial enrollment the pair estimator, weighted
by pair enrollment probabilities, stays unbiased for the population's `τ` (`E_pairEnroll`).

## 4. The identity between the two estimators (ours)

Each ordered pair enters `received + sent` with the sum of its endpoints' weights, and enters the HT
interaction estimate with `±1/P(cell)`. Subtract the interaction estimate with the coefficient
`p_i + p_j − 1` and collect the four cells:

| Cell | Weight left on `Y_ij` |
|---|---|
| both treated | `1/(p_i p_j)` |
| sender treated only | `0` |
| receiver treated only | `0` |
| both in control | `−1/((1 − p_i)(1 − p_j))` |

That is the pair HT estimator, on every assignment. At a common `p` it reads
`received + sent − (2p − 1) Î = (T→T/p² − C→C/(1 − p)²)/n`. Neither paper states it. Paper B
presents the pair estimator as an alternative to the unit-level one, and the identity says that the
difference between them is the estimated interaction bias.

## 5. Unit-level weights (paper B, Theorem 1)

The contrast on received + sent with weights `1/a_i` and `−1/b_i` has an expectation that is linear
in the pair outcomes. Matching the coefficient of each `Y_ij(s, t)`, for any design
(`sumHT_unbiased_iff`), it is unbiased for all outcomes iff for all `i ≠ j`

```
P(z_i = z_j = 1)(1/a_i + 1/a_j) = 1        P(z_i = 1, z_j = 0)(1/a_i − 1/b_j) = 0
P(z_i = z_j = 0)(1/b_i + 1/b_j) = 1        P(z_i = 0, z_j = 1)(1/a_j − 1/b_i) = 0.
```

- **Independent assignment, `n ≥ 3`.** The mixed cells force `a_i = b_j` for all `i ≠ j`. With a
  third unit this gives one constant `c`. Then `p_i p_j = (1 − p_i)(1 − p_j)`, so `p_i + p_j = 1`
  for all pairs, so `p_i = 1/2` and `c = 1/2`. This is the paper's iff.
- **Two units.** The solutions are `p₁ + p₂ = 1`, `a₁ = b₂`, `a₂ = b₁`, `1/a₁ + 1/a₂ = 1/(p₁p₂)`.
  For example `p = (0.3, 0.7)` with all weights `0.42`.
- **Dependent designs, `n ≥ 3`, every pair split with positive probability.** Unbiased iff
  `a_i = b_i = c`, `P(z_i = 1) = 1/2` and `P(z_i = z_j = 1) = c/2` for all pairs
  (`sumHT_unbiased_iff_of_mixed`). Under complete randomization of half the units,
  `P(z_i = z_j = 1) = (n − 2)/(4(n − 1))`. So:
  - with `a = b = 1/2` the mean is `τ (n − 2)/(n − 1)`, and the estimator is then the difference in
    means (`contrast_half_eq_dm`), so the paper's version and the one in
    `user-randomization-spillover.md` shrink by the same factor;
  - with `a = b = (n − 2)/(2(n − 1))` it is unbiased for all outcomes.

  The theorem is stated for any design with positive treatment probabilities, so both directions
  fail, and so does the sentence after it ("only under the balanced independent Bernoulli design
  with matching weights").
- **The gap in the printed proof.** v1's supplement lists restrictions that "suffice" and then says
  that their solution is unique. That does not show they are necessary. The same potential outcomes
  enter the received and the sent totals, so the coefficients of one pair have to be merged before
  they are compared, and after merging the two-unit solutions appear.
- **Part (i).** The received-only contrast is unbiased for all outcomes iff no pair is ever split,
  `a_i = p` and `b_i = 1 − p`: the design that treats everyone with probability `p` and no one
  otherwise. That design has positive treatment probabilities. v1's supplement considers it and
  discards it with `a_i = 1`, which should be `a_i = p_i`.

## 6. Variance (paper B, Section 4)

**Exact variance.** With `x_i = z_i − p_i`, `q_i = 1 − p_i`, `S_ij(b) = Y_ij(b,b) + Y_ji(b,b)` and
`T_ij = S_ij(1) − S_ij(0)`, the pair estimator's error is a sum of terms in `x_i` and in `x_i x_j`
(`pairHTb_sub_tauP`). These are orthogonal, so

```
n² Var(τ̂_HT) = ∑_i (∑_{j≠i} (q_i S_ij(1) + p_i S_ij(0)))² / (p_i q_i)
               + ½ ∑_{i≠j} (q_i q_j S_ij(1) − p_i p_j S_ij(0))² / (p_i q_i p_j q_j).
```

This form is ours. It equals the paper's equation (6) (`var_pairHTb`). In (6) the product
`(τ_ij + τ_ji)(τ_ki + τ_ik)` is printed outside the parentheses of the sum over `k`, and it has to
be inside.

**Plug-in estimator.** Taking expectations term by term,

```
E σ̂² − Var(τ̂_HT) = n⁻² ∑_i { ½ ∑_j T_ij² + ∑_{j≠k} T_ij T_ik } = n⁻² ∑_i { (∑_j T_ij)² − ½ ∑_j T_ij² }
```

at every `n` and for any `p_i`. The main text states this as a limit (Theorem 5). v1's supplement
does say, inside the proof, that `E(V̂) = var + bias` holds exactly ("it can be directly derived"),
so the exact statement is the paper's and the proof is ours. The supplement's displays of the
variance and of the bias in that proof drop the factor ½ on `T_ij²`, which the main text has.

**It can be far too small.** Four units on a ring, `p = 1/2`, `S(0) = 0` and
`S_{i,i+1}(1) = (−1)^i`. Every unit's effects cancel, the variance is `1/4`, and `E σ̂² = 0`. When
everyone is treated `σ̂² = −4`, so the interval `τ̂ ± z σ̂` is undefined. The paper says the
estimator is not guaranteed to be conservative, so this is a witness and not a correction.

**Adjusted estimator.** For every `Δ`

```
E σ̂²(Δ) − Var(τ̂_HT) = n⁻² ∑_i { ½ ∑_j T_ij² + Δ ∑_j (S_ij(1)² + S_ij(0)²)
                                  − ∑_{j≠k} (S_ij(1) S_ik(0) + S_ij(0) S_ik(1)) }.
```

Let `d_i(b)` be the number of partners with `S_ij(b) ≠ 0`. Cauchy–Schwarz on the two supports bounds
the last sum by `√(d_i(1) d_i(0)) ∑_j (S_ij(1)² + S_ij(0)²)`. So `Δ² ≥ d_i(1) d_i(0)` for every `i`
is enough (`varHatAdj_conservative`), and the excess is then at least `n⁻² ∑_{i≠j} T_ij²/2`.

- The paper's condition, `Δ` at least every counterfactual degree, implies this one
  (`var_pairHTb_le_E_varHatAdj`). v1's supplement derives the inequality for the expectation under that
  condition at every `n`, so the finite-sample statement is also in the paper's proof. The geometric
  mean of the two counts is ours.
- When control outcomes are zero, as for a new feature, `d_i(0) = 0` and `Δ = 0` is enough
  (`varHatAdj_zero_conservative`). `σ̂²(0)` is not `σ̂²`: in equation (8) the cross terms carry
  `q_i` and `p_i`. The paper's simulation section calls `σ̂²` the estimator "corresponding to
  `Δ = 0`". On the ring above `E σ̂² = 0` and `E σ̂²(0) = 1/2`.
- v1's supplement claims an excess of at least `n⁻² ∑_{i≠j} T_ij²`. On the ring with `S(1) = 1` on
  one pair of opposite edges and `S(0) = 1` on the other, `Δ = 1` is the maximum degree, the claimed
  bound is `1/2` and the excess is `1/4`. The ½ was lost in the bias display above. Theorem 6 is
  unaffected.
- The expectation is all that holds at fixed `n`. A single `σ̂²(Δ)` can be negative when `p` is
  small (checked in Python: the ring with alternating signs, `p = 0.1`, `Δ = 2`, everyone treated).

**The plug-in degree.** Each unit's inverse-probability-weighted degree is unbiased for
`|N_i(1)| + |N_i(0)|` (`E_degHat`), and the mean of a maximum is at least the maximum of the means.
So `E d̂_∞` is at least the largest *sum* of a unit's two degrees (`lm_dHat_ge`), up to twice what
Theorem 6 asks for. That fits the wide intervals the paper reports for `σ̂²(d̂_∞)`.

## 7. What this means for the project

- `user-randomization-spillover.md` says the identity between the corrected sum and the pair
  estimator was not in the parts of the papers it read. After reading all the available text, that
  still holds (v2's supplement excepted).
- That note says enrolling whole clusters shrinks the bias by "roughly the within-cluster share of
  contacts". At `π = 1/2` the bias is `−(1 − e)(I − I_in)`, so the shrinkage is exactly the
  within-cluster share of the *interaction*. Away from `π = 1/2` the pairs inside clusters keep a
  bias of `−(1 − 2π) I_in`. The share of the interaction is not observed. The share of contacts
  pooled over users, not averaged over users, is the proxy that is exact when all contacts have the
  same interaction.
- For an experiment on a fraction of users, the pair estimator on enrolled pairs is the simple fix:
  it is unbiased for every `e` and `π`, at the price of dividing by `e²` for pairs enrolled
  independently. Enrolling clusters divides by `e` instead for the pairs inside them.
- `clustersel.user_spillover` has no standard errors yet. `σ̂²(Δ)` with `Δ` the largest
  `√(d_i(1) d_i(0))` is the estimator with a finite-sample guarantee in expectation. The counts are
  not observed. A known contact graph gives an upper bound, and `d̂_∞` is at least the bound in
  expectation.

## 8. Asymptotics (paper B, Theorems 2(ii) to 6; JRN-670)

**Summary.** I checked the rates, the central limit theorem and the limits in the variance results
against v1's supplement and proved the parts that concern `τ̂_HT` under Bernoulli assignment.
Theorems 2(ii), 3 and 4 hold there, with explicit constants. Theorems 5 and 6 are wrong as printed
in their limits: Theorem 5 normalizes by the wrong degree, and Theorem 6's `Pr(σ̂²(Δ) ≥ σ²) → 1`
fails on the complete graph. The proofs support weaker statements, which I proved in "limit as a
hypothesis" form: Chebyshev at every `n`, then convergence whenever the scaled variance of the
variance estimator tends to zero.

**Lean.** `LiMiaoRate.lean` (Theorems 2(ii) and 3), `LiMiaoCLT.lean` (Theorem 4),
`LiMiaoVarianceLimits.lean` (Theorems 5 and 6), witnesses in `WitnessAsymptotic.lean` and
`WitnessMatching.lean`, all in
`ExperimentLib/Papers/LiMiao/`. **Python:** `tests/test_exact_li_miao_asymptotic.py`
(106 tests, `fractions.Fraction`).

| Result | Status | Lean |
|---|---|---|
| Theorem 2(ii), `τ̂_HT`, Bernoulli | True, `Var ≤ 32K² r_n²` | `lm_var_le_rateSq`, `Pr_pairHTb_dev_ge_le_rateSq` |
| Theorem 2(ii), Hájek; complete randomization | Not formalized; proof slip (8.2) | none |
| Theorem 3, `τ̂_HT`, Bernoulli | True, `Var ≤ (32K²/c²) max_b d₂(b)/n` | `var_pairHTb_le_sqDeg`, `Pr_pairHTb_dev_ge_le_sqDeg` |
| Theorem 4, `τ̂_HT`, Bernoulli | True | `pairHTb_clt`, `pairHTb_clt_of_cube_rate` |
| Theorem 5, limit | False at the printed scale (8.4) | `Pr_varHat_dev_ge_le`, `tendsto_Pr_varHat_dev_ge` |
| Theorem 6, limit | False as printed (8.5) | `Pr_varHatAdj_le_var_sub_le`, `tendsto_Pr_varHatAdj_le_var_sub` |
| Witnesses, Theorems 2(ii) to 4 | complete graph, outcome `1`, `p = 1/2` | `witness_allOnes_sqDeg`, `witness_pairHTb_clt` |
| Witnesses, limits of Theorems 5 and 6 at `n/max_b d₂(b)` | perfect matching, outcome `1`, `p = 1/2` | `witness_tendsto_Pr_varHat_dev_ge`, `witness_tendsto_Pr_varHatAdj` |

**8.1. Theorems 2(ii) and 3 (severity: none for `τ̂_HT`).** From the exact variance of Section 6 and
Cauchy–Schwarz on the support of `S_ij(b)`, `n Var(τ̂_HT) ≤ 8K² (d₂(1)/P₁ + d₂(0)/P₀ + d₁(1)/P₁²
+ d₁(0)/P₀²)`, where `d₁(b)` and `d₂(b)` are the means of `|N_i(b)|` and `|N_i(b)|²` and
`P₁ ≤ p_i`, `P₀ ≤ 1 − p_i`. This is the bound v1's proof derives for `μ̂₁`, applied to both arms.
Chebyshev then gives `O_p(r_n)`. When `p_i ∈ [c, 1 − c]`, `d₁ ≤ d₂` gives Theorem 3.

**8.2. The Hájek part of Theorem 2(ii) (severity: minor).** v1's proof writes `Var(n̂₁) = ∑ q_i`
for the estimated number of treated units. With weights `1/p_i` it is `∑ q_i/p_i`. The two agree in
order only when `P₁` is bounded below, and Theorem 2(ii) is stated for `P₁ → 0`. The Hájek
estimator is also undefined when `n̂₁ = 0`, so the result needs `n P₁ → ∞`. The library has no
Hájek estimator and no variance under complete randomization, so I did not formalize this part.

**8.3. Theorem 3's proof (severity: nit).** The proof writes the rate as
`max{d₁(b), d₂(b)^{1/2}}`; the first entry should be `d₁(b)^{1/2}`. The statement is right.

**8.4. Theorem 5 (severity: moderate).** The theorem says `max_b (n/d₂(b)) (σ̂² − σ² − bias)`
tends to zero in probability, which scales by the *smaller* degree. At that scale the claim fails.
Take a perfect matching, `p = 1/2`, `Y_ij(1,1) = 1` on every matched pair and `Y_ij(0,0) = 1` on
only `m` of them, with `m → ∞` and `m = o(√n)` (say `m = n^{1/4}`). Assumption 5 holds and
`d₂(0) = 2m/n`. There are no triads, so `σ̂² = 64 W/n²`, where `W` counts the pairs with both
units treated plus the control pairs with both in control:
`W = Bin(n/2 − m, 1/4) + Bin(m, 1/2)`, independent. By `bias_varHat` the error is
`σ̂² − E σ̂²`, so the scaled error is `32 (W − E W)/m`.

- **Checked.** The test verifies `σ̂² = 64 W/n²` by enumerating the design at small `n`, and
  computes `Pr(|scaled error| ≤ 8)` exactly from the two binomial laws at `n = 2⁸, 2¹², 2¹⁶`
  (`m = 4, 8, 16`): `0.239`, `0.101`, `0.046`. Each 16-fold increase in `n` cuts it by more than
  40%, and the probability at threshold `1` is smaller still. So the scaled error does not
  concentrate at `0` along these `n`.
- **Argued, not checked.** That the probability tends to `0` for all large `n`: `W − E W` has
  standard deviation of order `√n` and a local limit (Lindeberg) bound gives
  `Pr(|W − E W| ≤ c m) = O(m/√n) → 0`. The test covers three values of `n`, not the limit.
- **The corrected scale.** v1's proof bounds `Var(σ̂²)` by a multiple of
  `max_b d₂(b) d_∞(b)²/n³`, which gives `(n/max_b d₂(b))² Var(σ̂²) → 0` under Assumption 5.
  I did not formalize that bound. Python spot-checks the scaled variance at the corrected scale on
  the complete graph (`Var(σ̂²)` and `Var(σ̂²(Δ))` stay bounded, the scale is about `1/n`) and on
  the matching (exactly `C²/(8N)`).
- **Lean.** The Chebyshev form at every `n`, and the limit for any scale `s_n` with
  `s_n² Var(σ̂²) → 0` (`tendsto_Pr_varHat_dev_ge`). `witness_tendsto_Pr_varHat_dev_ge` shows that hypothesis
  is satisfiable at the corrected scale: on a perfect matching with every pair at outcome `1`,
  `σ̂²` is a multiple of a sum of independent indicators, and `N² Var(σ̂²) ≤ 64²/(2N)`. On the
  complete graph the hypothesis is checked only in Python.

**8.5. Theorem 6 (severity: moderate).** The theorem says `Pr(σ̂²(Δ) ≥ σ²) → 1` when
`Δ ≥ d_∞`. Take the complete graph on `n` units, `p = 1/2`, `Y_ij(1,1) = Y_ij(0,0) = 1` and
`Δ = n − 1`. Every assumption holds. `σ̂²(Δ)` depends only on the number treated `t`, and
`σ̂²(Δ) ≥ σ²` iff `|t − n/2| ≥ ½ √(n(3n − 4)/(4n − 5))`. With `t ~ Bin(n, 1/2)` the probability
tends to `2(1 − Φ(√3/2)) ≈ 0.386`, not 1. The expected excess is `8(n − 1)/n`, bounded, while `σ²`
grows like `16n`. v1's proof shows only that `n(σ̂²(Δ) − σ²)/max_b d₂(b)` is not below `−ε` in the
limit: conservative up to `o_p(d₂/n)`. Here `σ̂²(Δ)/σ² → 1`, so the intervals are still
asymptotically valid; the statement as printed is wrong. Lean has
`Pr(σ̂²(Δ) ≤ σ² − ε) ≤ Var(σ̂²(Δ))/ε²` at every `n` and the limit for any scale with
`s_n² Var(σ̂²(Δ)) → 0`. A Lean proof of the counterexample needs a lower bound on a binomial tail
that Chebyshev cannot give, so it is in Python only. The test checks the threshold identity
`σ̂²(Δ) − σ² = 8((16n − 20)u² − 3n² + 4n)/n²` with `u = t − n/2` for `n < 60`, and that the
exact probability is within `0.3/√n` of `0.38648` for `n` from 100 to 6000 (within `0.005` at
6000). `witness_tendsto_Pr_varHatAdj` shows the hypothesis of `tendsto_Pr_varHatAdj_le_var_sub` is satisfiable at
the corrected scale `n/max_b d₂(b)`, on the same matching with `Δ = 1 = d_∞`.

**8.6. Theorem 4 (severity: none).** v2 states the CLT for Bernoulli assignment; v1 also claimed
complete randomization through the Hájek estimator, and v2 dropped it. Assumption 4,
`d_∞ n^{−2/3}/σ → 0`, is exactly the cube condition `d_∞³/(n² σ³) → 0` that the dependency-graph
bound needs (`pairHTb_clt_of_cube_rate`). The dependency neighbourhood of a pair uses both in- and
out-partners, so `d_∞` must count both, which the paper's `N_i` does. I used PaperLib's
dependency-graph Stein bound (Rinott) where the paper uses Ross; both give the same rate. The
witness is the complete graph with outcome `1` and `p = 1/2`, where
`Var(τ̂_HT) = 16(n − 1)²/n` and the rate is `1/(64√n)`.

## Severities

The results index (`ExperimentLib/Papers/LiMiao/Paper.lean`, `docs/notes/results-index.md`) records a
verdict and a severity per result. This list is the source for the severities; the tags must agree
with it. Results not listed have severity `none`. Definitions of the levels are in the README
("Results index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Theorem 1(i) | conditional | minor | Stated for every design with positive treatment probabilities; true for independent assignment, with one degenerate exception (everyone or no one is treated). |
| Theorem 1(ii) | conditional | moderate | The "iff" fails with two units and for dependent designs (both directions), as does the sentence after it. The result for independent assignment with `n ≥ 3`, the paper's setting, stands. |
| Equation (6) | asStated | nit | The last product is printed outside the sum over `k`; it belongs inside. |
| Theorem 2(ii) | partialProof | minor | Proved for `τ̂_HT` under Bernoulli assignment. The Hájek part's proof uses `Var(n̂₁) = ∑ q_i` for `∑ q_i/p_i`, which matters when `P₁ → 0`, and needs `n P₁ → ∞` (finding 8.2). |
| Theorem 3 | partialProof | nit | Proved for `τ̂_HT` under Bernoulli assignment. The proof's `max{d₁, d₂^{1/2}}` should read `max{d₁^{1/2}, d₂^{1/2}}`. |
| Theorem 4 | partialProof | none | Proved for `τ̂_HT` under Bernoulli assignment, the setting of v2. |
| Theorem 5 | corrected | moderate | The limit is scaled by `max_b n/d₂(b)`; it fails at that scale (matching counterexample, finding 8.4) and holds at `n/max_b d₂(b)`. The exact bias holds at every `n`; the v1 supplement also drops the factor `1/2` on `T_ij²`. |
| Theorem 6 | corrected | moderate | `Pr(σ̂²(Δ) ≥ σ²) → 1` is false (limit `0.386` on the complete graph, finding 8.5); the proof gives conservativeness up to `o_p(d₂/n)`, and it holds in expectation at every `n` with a weaker condition on `Δ`. The v1 supplement's lower bound on the excess is off by a factor `2`. |

## Not formalized or not checked

- Asymptotics of paper B: the Hájek estimator's rates and CLT, Theorem 2(ii) under complete
  randomization, the degree bounds on `Var(σ̂²)` and `Var(σ̂²(Δ))` behind Theorems 5 and 6, the
  two counterexamples to Theorems 5 and 6 (Python only, they need anti-concentration), and the
  cluster-randomization results of the supplement.
- The Hájek estimator, the variance under complete randomization, and the relative-difference
  estimators of paper B's application.
- The claim in paper B's Section 2 that the unit-level contrasts are inconsistent (v1) or have
  non-vanishing bias (v2) along sequences of outcomes.
- Simulations and applications. v2's revised supplement.

## Files

- `ExperimentLib/Core/Dyadic/Dyadic.lean`, `DyadicWeights.lean`, `DyadicVariance.lean`,
  `Witness.lean`
- `ExperimentLib/Papers/LiMiao/LiMiaoDyadic.lean`
- `tests/test_exact_dyadic.py`
- Asymptotics (JRN-670): `ExperimentLib/Papers/LiMiao/LiMiaoRate.lean`, `LiMiaoCLT.lean`,
  `LiMiaoVarianceLimits.lean`, `WitnessAsymptotic.lean`, `WitnessMatching.lean`;
  `tests/test_exact_li_miao_asymptotic.py`
