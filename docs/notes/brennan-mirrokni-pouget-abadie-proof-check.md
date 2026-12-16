# Proof check: Brennan, Mirrokni, and Pouget-Abadie, "Cluster Randomized Designs for One-Sided Bipartite Experiments" (arXiv:2210.16415v1)

Source: arXiv v1 (28 October 2022, the only version), LaTeX source in
`~/data/experiment-lib/papers/2210.16415/src/` (`ms.tex` and `Sections/`, e-print `src.tar.gz`
beside it), with the compiled PDF `2210.16415v1.pdf` used only to confirm result and equation
numbers. Licence: arXiv non-exclusive distribution 1.0.

Read from: LaTeX source (arXiv 2210.16415v1, `ms.tex` and `Sections/*.tex`,
`Sections/Proofs/*.tex`, `Sections/Appendices/*.tex`)

Lean: `ExperimentLib/Papers/BrennanMirrokniPougetAbadie/` (namespace
`ExperimentLib.BrennanMirrokniPougetAbadie`), with the paper-independent results in
`ExperimentLib/Statistics/DesignBased/BalancedClusterDIM.lean`. Python mirror:
`tests/test_exact_brennan_mirrokni_pouget_abadie.py`.

Numbering. The theorem environments share one counter per section: Definition 3.1, Lemma 3.2 and
Lemma 3.3 in Section 3, Lemmas 4.1 and 4.2 in Section 4, and Lemmas F.1 to F.3 in Appendix F
(Proofs; appendices A to H are Normalization, IPS, Design counterexamples, Comparison to two-sided
designs, Considerations for balanced clustering, Proofs, SD tables, Algorithm). Equations are
numbered through the whole paper; (1) to (5) are the ones in scope. The PDF confirms all of these.

## Summary

Every numbered result is true under the paper's setting, and all of them are formalized and proved
in Lean on finite designs with exact arithmetic. The setting is a balanced `K`-cluster design (equal
cluster sizes, `K_T` of the `K` clusters treated uniformly at random), the normalized two-hop
exposure `e = CZ` of Equation (2), and the difference in means. The bias of the difference in means
under the linear model is `(2/N)(K/(K-1)) Σ_i γ_i Σ_{j ∉ C(i)} C_ij` exactly (Lemma 3.2), so it is
minimized in the worst case over a box of `γ` by minimizing the cut `H(C)` of the folded graph; the
same cut bounds the bias, tightly, for Lipschitz outcomes (Lemma 4.1), and loosely for the
`Δ`-neighbourhood model (Lemma 4.2); and minimizing `H(C)` maximizes `Tr Cov(Z, e)` (Lemma 3.3).

The findings are all in proofs, not statements:

1. **Lemma 3.3, proof (moderate, verified in Lean and the mirror test).** The printed
   cross-cluster moment `E[Z_i Z_j | j ∉ C(i)] = (K_T − K_C)² / (K(K−1))` is wrong: the joint
   probabilities `P(Z_i = 1, Z_j = −1)` are written `K_T(K_C − 1)/(K(K−1))` instead of
   `K_T K_C/(K(K−1))`. The correct value is `((K_T − K_C)² − K)/(K(K−1))`, so the cross-cluster
   covariance is `−(1 − μ²)/(K − 1)` with `μ = (K_T − K_C)/K`. With `K = 2`, `K_T = 1`, units in
   different clusters always have opposite assignments, so `E[Z_i Z_j] = −1`, not the printed `0`.
   The lemma survives because the coefficient of the cut stays negative either way; the exact
   identity is `Tr Cov(Z, e) = (1 − μ²)(N − (K/(K−1)) H(C))`.
2. **Lemma 3.2, proof (nit).** The worst case over `γ ∈ [Γ_0, Γ_1]^N` is said to occur "at
   `γ_i = max(|Γ_0|, |Γ_1|)`", which need not lie in the interval (take `Γ_0 = −3`, `Γ_1 = 1`).
   It occurs at the constant vector `Γ_0` or `Γ_1`, whichever has the larger magnitude; the
   maximum value the proof states is right.
3. **Lemma 4.2, proof (nit).** The second sum enters with a minus sign where it should be a plus
   (both conditional gaps are nonnegative and add), the `1/N` is dropped in the Markov step and
   restored in the last line, and the event `{|Z − e| ≥ Δ}` is written with strict inequalities.
   The bound is right.
4. **Lemma F.2, proof (nit).** The conditional probabilities are written `P(Z_i = −1 | Z_j = 1)`
   where the argument uses `P(Z_j = −1 | Z_i = 1)`; both equal `K_C/(K−1)`, so nothing changes.
5. **Remark.** Lemma 3.2's bias formula holds for every linear exposure `e = CZ`, normalized or
   not (Lean `bias_dim_linearExposure`), which is the Appendix A claim that the results carry over
   to unnormalized doses and exposures; the normalization is used only to identify `τ` with the
   all-or-nothing contrast and to bound `e_i ∈ [−1, 1]` in Lemmas 4.1 and 4.2. The bias does not
   depend on `K_T`.
6. **Remark (degenerate cases).** The arg-min equalities of Lemmas 3.2 and 4.1 need the class to
   be nontrivial: `max(|Γ_0|, |Γ_1|) > 0` and `L > 0`. When the class contains only zero
   interference every clustering has zero worst-case bias while `H(C)` still distinguishes them.
   Lemma 4.2 needs `Δ > 0`. These are added as hypotheses and graded `remark`.

## Paper outline

Written before any Lean. Statements are verbatim from the LaTeX source.

```yaml
estimand: |
  The average total treatment effect \tau = \frac{1}{N} \sum_{i\in [N]} Y_i(\mathbf{Z}=\mathbf{1})
  - Y_i(\mathbf{Z}=-\mathbf{1}), estimated by the difference in means \widehat\tau_{DIM}; the
  results concern its bias \tau - \E_{\mathbf{Z}\sim\mathcal{D}(\mathcal{C})}[\widehat\tau_{DIM}]
  (written \E[\widehat\tau_{DIM}] - \tau^* in Section 4 and Appendix F, with
  \tau^* = \frac{1}{N}\sum_i (g_i(1,1) - g_i(-1,-1))) and the clustering objective H(C).
settings:
  balanced-cluster-design:
    random: "the assignment Z in {-1,1}^N only, through the set of treated clusters"
    fixed: "the bipartite weights w_{is} >= 0, the clustering C into K equal clusters, the potential outcomes (coefficients alpha_i, beta_i, gamma_i, or the functions g_i)"
    law: "D(C): K_T in (0, K) of the K clusters chosen uniformly at random are treated (Z_i = 1 for their units), the rest are control (Z_i = -1)"
    results: ["Definition 3.1", "Lemma 3.2", "Lemma 3.3", "Lemma 4.1", "Lemma 4.2", "Equation (5)", "Lemma F.1", "Lemma F.2", "Appendix A"]
  deterministic:
    random: "nothing"
    fixed: "the weights w_{is} and an assignment vector Z"
    law: "none; identities between functions of Z"
    results: ["Equation (1)", "Equation (2)", "Equation (3)", "Equation (4)", "Lemma F.3"]
results:
  - label: "Equation (1)"
    kind: definition
    source: own
    statement: |
      We principally consider the linear model
      \begin{align}
          Y_i(\mathbf{Z}) &= \alpha_i + \beta_i Z_i + \gamma_i e_i,\label{eqn:linearPotentialOutcomes}
      \end{align}
      [...] we treat the coefficients $\alpha_i$, $\beta_i$ and $\gamma_i$ as fixed but unknown
      so that the only randomness in the observation model is due to the choice of treatment
      assignment $\mathbf{Z}$.
    inherits: []
    depends_on: ["Equation (2)"]
    readings: []
  - label: "Equation (2)"
    kind: definition
    source: own
    statement: |
      the \textit{dose} $d_s\in[-1,1]$ of each interference unit $s\in[M]$ represents the weighted
      average of the treatment assignment $Z_i$ of each experimental unit in the neighborhood of
      $s$, while the \textit{exposure} $e_i\in[-1,1]$ of each experimental unit $i\in[N]$
      represents the weighted average of doses among the interference units in the neighborhood
      of $i$:
      \begin{align}
          d_s = \frac{1}{\sum_{i\in[N]} w_{is}} \sum_{i\in[N]}w_{is} Z_i,
          &\qquad \qquad
          e_i = \frac{1}{\sum_{s\in[M]} w_{is}} \sum_{s\in[M]}w_{is} d_s.\label{eqn:exposureMappingDfn}
      \end{align}
    inherits: []
    depends_on: []
    readings:
      - choice: "units with no edges (zero normalizer)"
        reading: "every experimental unit has \\sum_s w_{is} > 0; an interference unit with \\sum_i w_{is} = 0 gets dose 0 (it has no edges, so it enters no exposure)"
        evidence: "e_i is a weighted average and the paper asserts e_i in [-1,1]; Lemma F.2's proof uses \\sum_s \\frac{w_{is}}{\\sum_s w_{is}} \\sum_j \\frac{w_{js}}{\\sum_j w_{js}} = 1, which needs a positive degree for i"
  - label: "Definition 3.1"
    kind: definition
    source: own
    statement: |
      Let $\mathcal{C}=\{C_\ell\}_{\ell=1}^K$ be a partition of the $N$ experimental units into $K$
      equally sized clusters. A balanced $K$-cluster randomized design $\mathcal{D}(\mathcal{C})$
      is a distribution over vectors $\mathbf{Z}\in\{-1,1\}^N$ generated by assigning $Z_i = 1$
      for all experimental units $i$ belonging to a set of $K_T\in(0,K)$ clusters chosen uniformly
      at random among all $K$ clusters.
    inherits: []
    depends_on: []
    readings:
      - choice: "the units not in the chosen clusters"
        reading: "Z_i = -1 for every unit outside the K_T chosen clusters"
        evidence: "Z takes values in {-1,1}^N; the proofs use K_C = K - K_T control clusters"
  - label: "Lemma 3.2"
    kind: result
    source: own
    statement: |
      Suppose the difference in means estimator $\widehat\tau_{DIM}$ is computed on a balanced
      $K$-cluster design $\mathcal{D}(\mathcal{C})$. Let the potential outcomes follow the linear
      model \eqref{eqn:linearPotentialOutcomes}. Then the bias is given by:
      \begin{align*}
          \tau - \E_{\mathbf{Z}\sim \mathcal{D}(\mathcal{C})}[\widehat\tau_{DIM}] &=
          \frac{2}{N} \cdot  \frac{K}{K-1} \sum_{i\in[N]} \sum_{j\not\in\mathcal{C}(i)} \gamma_i \sum_{s\in[M]} \frac{w_{is}}{\sum_s w_{is}} \frac{w_{js}}{\sum_k w_{ks}}.
      \end{align*}
      Suppose further that all interference terms are bounded in magnitude by a constant, so that
      $\gamma_i=O(1)$. Then the minimax bias is bounded:
      \begin{align*}
          \arg\min_\mathcal{C} \max_{\mathbf{\gamma}:~\gamma_i=O(1)} \left|\tau - \E_{\mathbf{Z}\sim \mathcal{D}(\mathcal{C})}[\widehat\tau_{DIM}] \right|
          &= \arg\min_{\mathcal{C}} \sum_{i\in[N]} \sum_{j\not\in\mathcal{C}(i)} \sum_{s\in[M]} \frac{w_{is}}{\sum_s w_{is}} \frac{w_{js}}{\sum_k w_{ks}} \\
          &=: \arg\min_{\mathcal{C}}\mathcal{H}(\mathcal{C}).
      \end{align*}
    inherits: ["Definition 3.1", "Equation (1)", "Equation (2)"]
    depends_on: ["Lemma F.1", "Lemma F.2"]
    readings:
      - choice: "what \\gamma_i = O(1) quantifies over"
        reading: "\\gamma ranges over the box [\\Gamma_0, \\Gamma_1]^N with \\Gamma_0 \\le \\Gamma_1 and max(|\\Gamma_0|, |\\Gamma_1|) \\gt 0; \\alpha and \\beta are fixed"
        evidence: "the proof: 'we will prove this claim when the \\gamma_i are bounded on a shared interval [\\Gamma_0, \\Gamma_1] for all i'"
      - choice: "the range of the arg min"
        reading: "clusterings of the N units into K clusters of equal size, with K and K_T fixed"
        evidence: "the paper fixes the number of balanced clusters ('a clustering that minimizes the bias ... given a fixed number of balanced clusters')"
  - label: "Equation (3)"
    kind: result
    source: own
    statement: |
      The influence of $Z_j$ on $e_i$ under the linear interference model
      \eqref{eqn:linearPotentialOutcomes} is
      \begin{align}
          e_i(\mathbf{Z}_{j^+}) - e_i(\mathbf{Z}_{j^-})
          &= 2 \sum_{s\in[M]} \frac{w_{is}}{\sum_s w_{is}} \frac{w_{js}}{\sum_k w_{ks}}.\label{eq:graphicalInterpretation}
      \end{align}
      where $\mathbf{Z}_{j^+}$ (resp. $\mathbf{Z}_{j^-}$) is the vector $\mathbf{Z}$ with entry
      $Z_j$ set to 1 (resp. $-1$).
    inherits: ["Equation (2)"]
    depends_on: ["Lemma F.3"]
    readings: []
  - label: "Lemma 3.3"
    kind: result
    source: own
    statement: |
      Let $\mathcal{D}(\mathcal{C})$ be a balanced $K$-cluster randomized design. Then we have:
      $\arg\max_{\mathcal{C}} \text{Tr}\left( \text{Cov}_{\mathbf{Z} \sim \mathcal{D}(\mathcal{C})}(\mathbf{Z}, \mathbf{e}) \right)
          = \arg\min_{\mathcal{C}} \mathcal{H}(\mathcal{C}).$
    inherits: ["Definition 3.1", "Equation (2)"]
    depends_on: ["Lemma F.3"]
    readings:
      - choice: "Tr Cov(Z, e)"
        reading: "\\sum_i Cov(Z_i, e_i), the trace of the cross-covariance matrix"
        evidence: "the proof expands Tr E[(Z - EZ)(e - Ee)^T]"
  - label: "Lemma 4.1"
    kind: result
    source: own
    statement: |
      Let observations $Y_i$ be observed from a $K$-cluster design, with potential outcomes given
      by $Y_i(Z, e) \in \text{Lip}_L(e)$. Then the bias of the difference-in-means estimator
      $\widehat\tau_{DIM}$ is bounded above by
      \begin{align*}
          \left\vert\E[\widehat\tau_{DIM}] - \tau^* \right\vert
          &\leq
          \frac{2}{N} \frac{K}{K-1} L \cdot \mathcal{H}(\mathcal{C}).
      \end{align*}
      Furthermore, this bound is tight over the class of Lipshitz functions, so that balanced
      clustering according to the objective $\mathcal{H}(\mathcal{C})$ is tight in a minimax sense
      among all balanced clusterings:
      \begin{align*}
          \arg\min_\mathcal{C} \max_{f\in \text{Lip}_L(e)} \left\vert\E[\widehat\tau_{DIM}] - \tau^* \right\vert
          &= \arg\min_\mathcal{C} \mathcal{H}(\mathcal{C}).
      \end{align*}
    inherits: ["Definition 3.1", "Equation (2)"]
    depends_on: ["Lemma F.1", "Lemma F.2"]
    readings:
      - choice: "'K-cluster design'"
        reading: "the balanced K-cluster design of Definition 3.1"
        evidence: "the minimax claim is 'among all balanced clusterings' and the proof uses Lemma F.2, stated for D(C)"
      - choice: "Lip_L(e)"
        reading: "for each Z in {-1,1}, |Y_i(Z, e) - Y_i(Z, e')| <= L |e - e'| for all e, e' in [-1,1]"
        evidence: "exposures lie in [-1,1] (Equation (2)); the proof uses only this"
      - choice: "\\tau^*"
        reading: "\\frac{1}{N}\\sum_i (Y_i(1,1) - Y_i(-1,-1)), which equals \\tau since e_i(\\pm\\mathbf{1}) = \\pm 1"
        evidence: "Lemma F.1's proof defines \\tau^* this way"
  - label: "Equation (4)"
    kind: assumption
    source: own
    statement: |
      \begin{align}
          \vert Y_i(Z, e) - Y_i(Z, Z) \vert &\begin{cases}
          = 0 \qquad \text{if}~ \vert Z - e\vert < \Delta\\
          \leq B \qquad \text{otherwise}
          \end{cases} \qquad \forall Z\in\{-1, 1\},~ \forall e\in[-1,1]\label{eqn:exposureMappingInterference}
      \end{align}
    inherits: []
    depends_on: []
    readings:
      - choice: "sign of \\Delta"
        reading: "\\Delta > 0"
        evidence: "\\Delta is the radius of a neighbourhood and Lemma 4.2 divides by it"
  - label: "Lemma 4.2"
    kind: result
    source: own
    statement: |
      Let observations $Y_i$ be observed from a $K$-cluster design, with potential outcomes
      satisfying Equation \eqref{eqn:exposureMappingInterference}. Then the bias of the
      difference-in-means estimate $\widehat\tau_{DIM}$ is bounded above by
      \begin{align*}
      \vert \E[\widehat\tau_{DIM}] - \tau^* \vert
          &\leq \frac{2B}{N\Delta} \frac{K}{K-1} \mathcal{H}(\mathcal{C}).
      \end{align*}
    inherits: ["Definition 3.1", "Equation (2)"]
    depends_on: ["Equation (4)", "Lemma F.1", "Lemma F.2"]
    readings:
      - choice: "'K-cluster design'"
        reading: "the balanced K-cluster design of Definition 3.1"
        evidence: "the proof uses Lemmas F.1 and F.2, stated for D(C)"
  - label: "Equation (5)"
    kind: result
    source: own
    statement: |
      We first observe that the $\text{Tr}(\text{Var}(\mathbf{d}))$ objective can be written in a
      form similar to that of $\mathcal{H}(\mathcal{C})$, but with a different normalization on
      $w_{is}$:
      \begin{align}
          \arg\max_{\mathcal{C}} \text{Tr}\left( \text{Var}_{\mathbf{Z} \sim \mathcal{D}(\mathcal{C})}(\mathbf{d}) \right)
          &= \arg\min_{\mathcal{C}} \sum_{i\in[N]} \sum_{j\not\in\mathcal{C}(i)} \sum_{s\in[M]} \frac{w_{is}}{\sum_k w_{ks}} \frac{w_{js}}{\sum_k w_{ks}}. \label{eqn:TrVarD}
      \end{align}
    inherits: ["Definition 3.1", "Equation (2)"]
    depends_on: []
    readings:
      - choice: "Tr Var(d)"
        reading: "\\sum_s Var(d_s)"
        evidence: "the trace of the covariance matrix of the dose vector"
  - label: "Appendix A"
    kind: result
    source: own
    statement: |
      Under the linear potential outcomes model, the generalized objective satisfies the same
      properties as the original objective function: in particular, it is bias-minimizing in a
      minimax sense over all $\gamma_i\in[\Gamma_0, \Gamma_1]$, it minimizes
      $\text{Tr}(\text{Cov}(\mathbf{Z}, \mathbf{e}))$ for the given definition of $e$, and it has
      a graphical interpretation as minimizing the cut edges among an induced graph on
      experimental units.
    inherits: ["Definition 3.1", "Equation (1)"]
    depends_on: ["Lemma 3.2", "Lemma 3.3"]
    readings:
      - choice: "the generalized objective"
        reading: "for an exposure e = CZ with any nonnegative matrix C (normalized or unnormalized dose and exposure), H_C(\\mathcal{C}) = \\sum_i \\gamma_i \\sum_{j \\notin \\mathcal{C}(i)} C_{ij} with the bias formula of Lemma 3.2, and \\sum_i\\sum_{j\\notin\\mathcal{C}(i)} C_{ij} for the trace claim"
        evidence: "the display of \\mathcal{H}_{e,d} is \\sum_i\\sum_{j\\notin\\mathcal{C}(i)}\\gamma_i C_{ij} for the corresponding C; its 'it minimizes Tr Cov' is read as 'maximizes', as in Lemma 3.3"
  - label: "Lemma F.1"
    kind: result
    source: own
    statement: |
      Let the unit-level responses $Y_i$ be functions of the unit's treatment $Z_i$ and the
      unit-level exposure $e_i$, so that $Y_i = g_i(Z_i, e_i)$. Then the bias of the
      difference-in-means estimate of the average treatment effect can be written as
      \begin{align*}
          \E[\hat\tau] - \tau^*
          &= \frac{1}{N}\sum_{i\in[N]} \E[g_i(Z_i, e_i) - g_i(Z_i, Z_i) \vert Z_i = 1] - \frac{1}{N}\sum_{i\in[N]} \E[g_i(Z_i, e_i) - g_i(Z_i, Z_i) \vert Z_i = -1]
      \end{align*}
    inherits: ["Definition 3.1", "Equation (2)"]
    depends_on: []
    readings:
      - choice: "the design"
        reading: "the balanced K-cluster design with 0 < K_T < K, so that P(Z_i = 1) = N_T/N"
        evidence: "the proof uses P(Z_i = 1) = N_T/N with N_T fixed"
  - label: "Lemma F.2"
    kind: result
    source: own
    statement: |
      Let $e_i$ be the exposure of unit $i$ to treatment, as defined in Eqn
      \eqref{eqn:exposureMappingDfn}. Let $\gamma_i\in\R$ be arbitrary. If the treatment
      assignment vector $\mathbf{Z}\sim\mathcal{D}(\mathcal{C})$ is drawn according to a balanced
      cluster randomized design (definition \ref{def:balancedDesign}), then the
      $\gamma_i$-weighted average conditional gap between $e_i$ and the unit's exposure $Z_i$ can
      be written in terms of the underlying graph weights $w_{is}$ between units assigned to
      different clusters:
      \begin{align*}
          \frac{1}{N} \sum_{i\in [N]} \gamma_i \left(\E\left[Z_i - e_i \vert Z_i = 1\right] +  \E\left[e_i - Z_i \vert Z_i = -1\right]\right)
          &= \frac{2}{N} \frac{K}{K-1} \sum_{i\in[N]} \sum_{j\not\in\mathcal{C}(i)} \gamma_i  \sum_{s} \frac{w_{is}}{\sum_s w_{is}} \frac{w_{js}}{\sum_k w_{ks}}.
      \end{align*}
    inherits: ["Definition 3.1"]
    depends_on: ["Equation (2)", "Lemma F.3"]
    readings: []
  - label: "Lemma F.3"
    kind: result
    source: own
    statement: |
      Let $\mathbf{e}$ be defined as in Equation \eqref{eqn:exposureMappingDfn}. Then
      $\mathbf{e} = C \mathbf{Z}$, where
      \begin{align*}
          C_{ij} &= \sum_s \frac{w_{is}}{\sum_s w_{is}} \frac{w_{js}}{\sum_k w_{ks}}
      \end{align*}
    inherits: []
    depends_on: ["Equation (2)"]
    readings: []
symbols:
  - name: "\\mathcal{C}(i)"
    meaning: "the cluster containing unit i; j \\notin \\mathcal{C}(i) means j is in another cluster"
  - name: "K_T, K_C"
    meaning: "the numbers of treated and control clusters, K_C = K - K_T"
  - name: "\\tau^*"
    meaning: "the all-or-nothing contrast \\frac{1}{N}\\sum_i (g_i(1,1) - g_i(-1,-1)); equal to \\tau under Equation (2)"
```

## Findings

### 1. Lemma 3.3: the cross-cluster moment in the proof is wrong (moderate)

The proof computes, for units in different clusters,
`E[Z_i Z_j | j ∉ C(i)] = 1·(K_T/K)(K_T−1)/(K−1) − (K_T/K)(K_C−1)/(K−1) − (K_C/K)(K_T−1)/(K−1) +
(K_C/K)(K_C−1)/(K−1) = (K_T − K_C)²/(K(K−1))`. The two middle joint probabilities are wrong:
`P(Z_i = 1, Z_j = −1) = (K_T/K)(K_C/(K−1))`. Derived independently: for distinct clusters
`P(both treated) = K_T(K_T−1)/(K(K−1))`, `P(both control) = K_C(K_C−1)/(K(K−1))`, and each mixed
case `K_T K_C/(K(K−1))`, so `E[Z_i Z_j] = ((K_T−K_C)² − K)/(K(K−1))` and
`Cov(Z_i, Z_j) = −(1 − μ²)/(K − 1)` with `μ = (K_T − K_C)/K`. Witness: `K = 2`, `K_T = 1`, where
`Z_j = −Z_i` across clusters and `E[Z_i Z_j] = −1` (printed: `0`).

The conclusion survives. With row sums of `C` equal to one,
`Tr Cov(Z, e) = Σ_{ij} C_ij Cov(Z_i, Z_j) = (1 − μ²)(N − (K/(K−1)) H(C))`, and `1 − μ² > 0` when
`0 < K_T < K`, so maximizing the trace is minimizing `H`. The proof's coefficient of the cut,
`(K_T−K_C)²/(K(K−1)) − 1`, should be `−K/(K−1)` times `1 − μ²`; it is also negative, which is why
the printed argument still reaches the right conclusion. Severity moderate: a proof step is
wrong and a reader using the printed covariance would compute wrong numbers; the lemma holds.
Verified in Lean (`trace_cov_eq`, `sum_mul_cov_pm`, `cross_moment_pm`, `lemma_3_3_proof_step_counterexample`) and
in the mirror test.

### 2. Lemma 3.2: where the worst case is attained (nit)

The proof says the maximum of `|Σ_i γ_i h_i|` with `h_i ≥ 0` over `γ ∈ [Γ_0, Γ_1]^N` occurs "at
`γ_i = max(|Γ_0|, |Γ_1|)`". That value need not be in `[Γ_0, Γ_1]`; the maximum is attained at
the constant vector `Γ_0` or `Γ_1`, and its value `max(|Γ_0|, |Γ_1|) Σ_i h_i` is as printed.
Lean: `lemma_3_2_isGreatest`.

### 3. Lemma 4.2: sign and factor slips in the proof (nit)

In the proof the second sum is subtracted where it should be added, the `1/N` disappears in the
Markov step and reappears in the last line, and the event on which the outcome may differ is
written `e_i < 1 − Δ` where Equation (4) gives `|Z − e| ≥ Δ` (weak inequality). The bound
`(2B/(NΔ))(K/(K−1)) H(C)` is right; Lean proves it with the weak inequality.

### 4. Lemma F.2: conditioning written backwards (nit)

The proof writes `P(Z_i = −1 | Z_j = 1, j ∉ C(i)) = K_C/(K−1)` where the sum uses
`P(Z_j = −1 | Z_i = 1)`; by exchangeability both are `K_C/(K−1)`.

### 5. The bias formula needs no normalization (remark)

For any matrix `C` and exposure `e = CZ`, the difference in means' bias under Equation (1) is
`τ − E[τ̂] = (2/N)(K/(K−1)) Σ_i γ_i Σ_{j ∉ C(i)} C_ij` with `τ = (1/N)Σ_i (Y_i(1) − Y_i(−1))`
(Lean `bias_dim_linearExposure` and `bias_linearExposure`). This is the Appendix A claim. The bias does not depend on `K_T`.

### 6. Degenerate classes (remark)

The arg-min statements of Lemmas 3.2 and 4.1 fail when the class of outcome models contains only
zero interference (`Γ_0 = Γ_1 = 0`, or `L = 0`): every clustering then has worst-case bias zero.
Lean adds `0 < max |Γ_0| |Γ_1|` and `0 < L`. Lemma 4.2 needs `Δ > 0`.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| all | every cluster has the same size `m > 0`, and `0 < K_T < K` | Definition 3.1 | stated |
| all with `e` | `w_is ≥ 0` and `Σ_s w_is > 0` for every experimental unit | `e_i` is a weighted average | implied by the setting (Equation (2)) |
| Lemma 3.2 (arg min) | `Γ_0 ≤ Γ_1`, `0 < max(|Γ_0|, |Γ_1|)` | nonempty, nontrivial class | reading of `γ_i = O(1)`; degenerate case excluded |
| Lemma 4.1 (arg min) | `0 < L` | nontrivial class | degenerate case excluded |
| Lemma 4.2 | `0 < Δ` | the bound divides by `Δ` | implied (a neighbourhood radius) |
| Lemma 4.2 | `0 ≤ B` | `B` bounds an absolute value; used to compare `B` with `(B/Δ)|Z − e|` | implied (a bound on an absolute value) |
| Lemmas 3.2, 4.1 (worst case) | `Γ_0 ≤ Γ_1`; `0 ≤ L` | the class is nonempty and the attaining model is in it | implied |

## What is formalized

See `Paper.lean` for the aliases. Every label in the outline is tagged. Verdicts: all
`asStated`; Lemma 3.3 has severity `moderate` (finding 1), Lemmas 3.2, 4.2 and F.2 `nit`
(findings 2 to 4), Appendix A `remark` (finding 5), Lemma 4.1 `remark` (finding 6).

The Lean is in two places. `ExperimentLib/Statistics/DesignBased/BalancedClusterDIM.lean` holds
the general results: algebra of `condE`; the `±1` assignment `pm`; under the balanced design the
conditional gap and covariance of two units' assignments (`condE_pm_gap`, `cov_pm`), the
quadratic-form identity `sum_mul_cov_pm`, the unit-level bias decomposition
`E_dim_sub_eq_condE`, and the exact bias of the difference in means for any linear exposure
`e = CZ` (`bias_dim_linearExposure`, from `bias_dim_balanced`). The paper folder holds the
setting (`Setting.lean`: dose, exposure, `cmat`, `hObj`, Lemma F.3 `expo_eq_cmat`, Equation (3)
`expo_update_sub`) and the results (`Bias.lean`).

- Definition 3.1: `balancedDesign` and `Balanced m` (clusters of size `m`).
- Lemma F.1: `lemma_F_1`. Lemma F.2: `lemma_F_2` (nonnegative weights, positive degrees).
- Lemma 3.2: `lemma_3_2_bias` (exact bias), `lemma_3_2_isGreatest` (the worst case over the box
  is `max(|Γ_0|, |Γ_1|)(2/N)(K/(K−1))H(C)`, as `IsGreatest`), `lemma_3_2_argmin` (the minimizers
  of the worst case, `sSup` of that set, over balanced clusterings are the minimizers of `H`).
- Lemma 3.3: `lemma_3_3_trace` (the identity), `lemma_3_3_argmax` (arg max of the trace is arg
  min of `H`), `cross_moment_pm` and `lemma_3_3_proof_step_counterexample` (finding 1).
- Lemma 4.1: `lemma_4_1_bound`, `lemma_4_1_isGreatest` (attained by `g_i(Z, e) = L e`),
  `lemma_4_1_argmin`. Equation (4): `Eq4`. Lemma 4.2: `lemma_4_2_bound`.
- Equation (5): `eq_5_trace` (the identity) and `eq_5_argmax`.
- Appendix A: `bias_linearExposure`, `isGreatest_linBiasSetC`, `argmin_linBiasSetC`,
  `trace_cov_eq`, `argmax_trace_cov`, for any matrix `C` (nonnegative for the minimax).

Arg min and arg max are stated as equalities of sets, `argminOn (Balanced m) f`, of the
minimizers of two objectives over the balanced clusterings. Lemmas 4.1 and 4.2 are proved from a
common bound, `abs_biasG_le`: if `|g_i(1, e) − g_i(1, 1)| ≤ L(1 − e)` and
`|g_i(−1, e) − g_i(−1, −1)| ≤ L(e + 1)` on `[−1, 1]`, the bias is at most
`(2/N)(K/(K−1)) L H(C)`. Lemma 4.2 follows with `L = B/Δ` from the pointwise bound
`|g_i(Z, e) − g_i(Z, Z)| ≤ (B/Δ)|Z − e|`, which replaces the paper's Markov step.

## What is not formalized, and why

Nothing in the outline is left out. The figures' counterexamples in Appendix C (direct bipartite
partitioning and dose-variance maximization) are described only by pictures and are not numbered
results; they are out of scope.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-15-brennan-mirrokni-pouget-abadie.txt`
and `...-2.txt`.

- Balanced cluster design (complete randomization of clusters): **present**,
  `balancedDesign` (`ExperimentLib/Results/LinearInterference.lean`), which is Causalean's `crdOn`;
  first- and second-order inclusion probabilities `E_unitTreatInd_balanced`, `E_pair_balanced`.
- Difference in means under the balanced design with equal clusters, and its equality with the
  Horvitz–Thompson estimator at `p = K_T/K`: **present**, `dim`, `E_dim_balanced`,
  `condE_dim_balanced` (`ExperimentLib/Results/DiffInMeans.lean`).
- Exact bias under a general linear interference matrix: **present**, `bias_dim_balanced` with
  `linB` and `cutMass` (`Results/DiffInMeans.lean`, `Results/LinearInterference.lean`). Lemma 3.2
  is derived from it.
- Conditional expectation on an event of a finite design: **present**, `condE`
  (`ExperimentLib/Statistics/DesignBased/Conditional.lean`).
- Unit-level bias decomposition for an arbitrary outcome function (Lemma F.1), the conditional
  mean of another unit's `±1` assignment given one unit's arm, and the covariance of a quadratic
  form in cluster `±1` assignments: **absent** in the form needed (searched
  `difference.in.means`, `cluster.?randomi[sz]ed`, `balanced (cluster|partition)`,
  `second.?order inclusion`, `Var_crdOn_linear|Cov_crdOn`); `Var_crdOn_linear` is the variance of
  a linear statistic in the indicators, a special case. Added in
  `Statistics/DesignBased/BalancedClusterDIM.lean`.
- The one-sided bipartite dose and exposure, the folded graph: **absent** (searched
  `one.?sided bipartite`, `folded graph|dose`, `Pouget.?Abadie`, `Brennan`, `Harshaw`,
  `Rolnick`). `Core/Model/Bipartite.lean`'s `BGraph` is the two-sided exposure (outcomes measured
  on the other side), not the two-hop exposure; defined in the paper folder.
- Markov's inequality on a finite design: not needed; Lemma 4.2 uses a pointwise bound instead.

<!--
Statement grades and Proof sketches: to be added by the step-9 reviewers (AGENTS.md, step 9).
-->

## Verification

Run on 2026-12-15 in the worktree `experiment-lib.arxiv-2210-16415`:

- `scripts/lake-locked.sh build ExperimentLib.Papers.BrennanMirrokniPougetAbadie.Paper`: builds,
  with no warnings in the new files.
- `scripts/axcheck.sh BrennanMirrokniPougetAbadie`: 26 of 26 aliases use only `propext`,
  `Classical.choice`, and `Quot.sound`.
- `scripts/check-outline-coverage.py --require` and `scripts/check-note-outline.py`: pass.
- `tests/test_exact_brennan_mirrokni_pouget_abadie.py`: 5 tests pass. It enumerates the balanced
  design on random small bipartite graphs (`K` from 2 to 4) in exact `Fraction` arithmetic and
  checks the bias formula, the trace of `Cov(Z, e)`, the cross-cluster moment and the printed
  one's failure at `K = 2`, `K_T = 1`, the trace of `Var(d)`, the attainment of the Lipschitz
  bound by `g = L e`, and the `Δ`-neighbourhood bound.

Verified by hand and in Lean: findings 1, 2, 5 and 6. Findings 3 and 4 are slips in the printed
proofs, checked by reading; the Lean proofs take different routes and do not reproduce them.

## Upstream results used

`balancedDesign`, `E_unitTreatInd_balanced`, `E_pair_balanced`, `bias_dim_balanced`,
`E_dim_balanced`, `condE_dim_balanced`, `card_eq_of_card`, `condE`, `condE_eq_of_on`, Causalean's
`FiniteDesign` API (`E`, `Cov_eq`, `Cov_sum_right`, `Cov_const_mul_right`, `Var_linear_comb`),
and Mathlib's `Finset.abs_sum_le_sum_abs` and `abs_le_max_abs_abs`.
