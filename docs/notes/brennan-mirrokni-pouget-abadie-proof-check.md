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
   restored in the last line, and the event `{|Z − e| ≥ Δ}` is written with strict inequalities,
   which makes the intermediate bound false at the boundary `|Z − e| = Δ`. The final bound is
   right.
4. **Lemma F.2, proof (nit).** The conditional probabilities are written `P(Z_i = −1 | Z_j = 1)`
   where the argument uses `P(Z_j = −1 | Z_i = 1)`; both equal `K_C/(K−1)`, so nothing changes.
5. **Appendix A (nit).** The text says the generalized objective "minimizes" `Tr Cov(Z, e)`
   where Lemma 3.3 shows it maximizes it, and the flip differences of the unnormalized dose and
   exposure have `w_is` and `w_js` swapped. Its third property, the graphical interpretation for a
   general `C`, is not formalized. Also, Lemma 3.2's bias formula holds for every linear exposure `e = CZ`, normalized or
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
written `e_i < 1 − Δ` where Equation (4) gives `|Z − e| ≥ Δ` (weak inequality). The strict
inequality is more than cosmetic: the printed intermediate bound
`|bias| ≤ (1/N)Σ_i B·P(e_i < 1 − Δ | Z_i = 1) + …` is false at the boundary `|Z − e| = Δ`, which
Equation (4) puts in the bounded branch. Witness: `K = 2`, `K_T = 1`, one experimental unit per
cluster, one interference unit with `w_1 = w_2 = 1`, so `e_i = 0` always; take `Δ = 1`,
`g_i(1, e) = B·1[e ≠ 1]`, `g_i(−1, e) = 0`. Equation (4) holds and `|bias| = B`, but the printed
event `{e_i < 0}` is empty, so the intermediate bound reads `B ≤ 0`. The final bound
`(2B/(NΔ))(K/(K−1)) H(C) = 2B` still holds, and the repair (the weak inequality) is immediate, so
the severity stays nit. The proof also writes "`m` times the probability" with no `m` defined.
Lean proves the bound with the weak inequality.

### 4. Lemma F.2: conditioning written backwards (nit)

The proof writes `P(Z_i = −1 | Z_j = 1, j ∉ C(i)) = K_C/(K−1)` where the sum uses
`P(Z_j = −1 | Z_i = 1)`; by exchangeability both are `K_C/(K−1)`.

### 5. Appendix A: two printed slips; the bias formula needs no normalization (nit)

Two slips, verified by hand. First, the paragraph says the generalized objective "minimizes
`Tr(Cov(Z, e))`", while Lemma 3.3 and the main text say the objective maximizes it, and the exact
identity (`trace_cov_eq`) shows maximizing. Second, it says the unnormalized dose gives
`d̃_s(Z_j+) − d̃_s(Z_j−) = 2 w_is` and the unnormalized exposure gives
`ẽ_i(d_s+) − ẽ_i(d_s−) = 2 w_js`; flipping `Z_j` changes `d̃_s = Σ_i w_is Z_i` by `2 w_js`, and
flipping `d_s` changes `ẽ_i` by `2 w_is`, so the indices are swapped. The meaning is plain from
context, so the verdict stays asStated with severity nit. The printed `H_{e,d}` also carries the
unknown `γ_i`; the minimax-optimal objective is the `γ`-free cut `Σ_i Σ_{j ∉ C(i)} C_ij`, which
is what Lean proves.

Appendix A's third property, that `C_ij` is the influence `½(e_i(Z_j+) − e_i(Z_j−))` and the
objective is the cut of that induced graph, is not formalized for a general `C`. It is
definitional for `e = CZ`; Lean states the flip identity only for the paper's normalized
exposure (`expo_update_sub`, Equation (3)).

The positive content:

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
| Appendix A (minimax) | `C ≥ 0`, `Γ_0 ≤ Γ_1`, `0 < max(|Γ_0|, |Γ_1|)` | `h_i ≥ 0`; nonempty, nontrivial class | implied by nonnegative weights; degenerate case excluded |
| Definition 3.1 (`def_3_1_design`) | none: `balancedDesign` allows any `K_T ≤ K` | the alias is more general than Definition 3.1's `0 < K_T < K`; the results add `0 < K_T < K` | more general |

## What is formalized

See `Paper.lean` for the aliases. Every label in the outline is tagged. Verdicts: all
`asStated`; Lemma 3.3 has severity `moderate` (finding 1), Lemmas 3.2, 4.2 and F.2 `nit`
(findings 2 to 4), Appendix A `nit` (finding 5), Lemma 4.1 `remark` (finding 6).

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
  `trace_cov_eq`, `argmax_trace_cov`, for any matrix `C` (nonnegative for the minimax). The third
  property, the graphical interpretation, is not formalized (finding 5).

Arg min and arg max are stated as equalities of sets, `argminOn (Balanced m) f`, of the
minimizers of two objectives over the balanced clusterings. Lemmas 4.1 and 4.2 are proved from a
common bound, `abs_biasG_le`: if `|g_i(1, e) − g_i(1, 1)| ≤ L(1 − e)` and
`|g_i(−1, e) − g_i(−1, −1)| ≤ L(e + 1)` on `[−1, 1]`, the bias is at most
`(2/N)(K/(K−1)) L H(C)`. Lemma 4.2 follows with `L = B/Δ` from the pointwise bound
`|g_i(Z, e) − g_i(Z, Z)| ≤ (B/Δ)|Z − e|`, which replaces the paper's Markov step.

## What is not formalized, and why

Every label in the outline is tagged. One claim inside a label is not formalized: Appendix A's
third property, the graphical interpretation of the generalized objective for a general `C`
(finding 5); it is definitional for `e = CZ`. The figures' counterexamples in Appendix C (direct bipartite
partitioning and dose-variance maximization) are described only by pictures and are not numbered
results; they are out of scope.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-15-brennan-mirrokni-pouget-abadie.txt`
and `...-2.txt`; the step-9 reviewer's rerun with its own terms is
`~/data/experiment-lib/logs/upstream-search/2026-12-15-bmp-review.txt`.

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
- Inclusion probabilities and covariances under complete randomization in PaperLib: **partial**,
  `PaperLib/Probability/CentralLimitTheorem/FinitePopulationMoments.lean`
  (`creSubsetMeasure_apply_mem_true`, `creSubsetMeasure_apply_mem_pair_true`, `fpCov`). It has
  the first- and second-order inclusion probabilities and the covariance of a linear statistic,
  in a measure formulation, but not the covariance quadratic form `Σ Q_ij Cov(Z_i, Z_j)` of
  cluster `±1` assignments or the conditional means given one unit's arm.
- The one-sided bipartite dose and exposure, the folded graph: **partial** (related, not a
  duplicate). `ExperimentLib/Papers/Harshaw/` (Harshaw et al., the Exposure-Design objective) and
  `Core/Model/Bipartite.lean` (`BGraph`, the two-sided linear exposure `e_i = Σ_j w_ij z_j`)
  cover a different model, with treatments on one side and outcomes on the other, and a different
  objective. The one-sided two-hop fold `C = BA` and the balanced-cluster bias are not there
  (searched `one.?sided bipartite`, `folded graph|dose`, `Pouget.?Abadie`, `Brennan`, `Rolnick`);
  defined in the paper folder.
- Minimax over a box of outcome models: **absent**. The `minimax` hits (Sion's and von Neumann's
  theorems, nonparametric lower bounds in PaperLib `Optimization/Minimax/`) do not concern a
  worst-case bias over a box; `worst.case bias` has no hits. The minimax statements here are
  direct `IsGreatest` and `sSup` computations.
- Markov's inequality on a finite design: not needed; Lemma 4.2 uses a pointwise bound instead.

## Statement grades

Written by the step-9 back-translation reviewer, who read only the Lean first. Notation: Z_i = ±1
is `pm` of a Boolean arm, C_ij = cmat w i j = Σ_s (w_is/Σ_t w_it)(w_js/Σ_k w_ks), H(C) = hObj,
K = number of clusters, K_T = number treated, m = cluster size, N = number of units. Division
follows the Lean convention x/0 = 0 throughout.

```yaml
- alias: eq_1
  label: "Equation (1)"
  grade: regularity
  back_translation: |
    For weights w, coefficient vectors α, β, γ and a Boolean assignment d, Y_i(d) = α_i + β_i Z_i +
    γ_i e_i with Z_j = +1 if d_j is true and -1 otherwise, and e_i the exposure of Equation (2)
    (the weighted average of doses). This is the paper's model. The only addition is the 0/0 = 0
    convention for isolated units inside e_i, which the paper's expressions presuppose away.
- alias: eq_2_dose
  label: "Equation (2)"
  grade: regularity
  back_translation: |
    d_s = (Σ_i w_is Z_i) / (Σ_i w_is) for a real-valued Z, with 0 when the column sum is 0. This
    is the paper's dose; the isolated-unit convention is the only addition.
- alias: eq_2_expo
  label: "Equation (2)"
  grade: regularity
  back_translation: |
    e_i = (Σ_s w_is d_s) / (Σ_s w_is), with d_s the dose above and 0 when the row sum is 0. This
    is the paper's exposure; the isolated-unit convention is the only addition.
- alias: def_3_1_design
  label: "Definition 3.1"
  grade: matched
  back_translation: |
    A distribution on cluster assignments z : K -> Bool, uniform over those treating exactly K_T
    clusters (Causalean's complete randomization on the clusters), for any K_T ≤ K. Unit i gets
    z(clus i). This is the paper's balanced design; the Lean object is defined for K_T outside
    [1, K-1] as well, and the theorems that need the paper's range assume 1 ≤ K_T ≤ K-1.
- alias: def_3_1_balanced
  label: "Definition 3.1"
  grade: matched
  back_translation: |
    The set of maps clus from units to a K-element label type whose every fibre has exactly m
    elements, so every cluster has size m and N = K m. This is the paper's partition into K equally
    sized clusters, with labelled clusters (relabelling does not change the partition or any
    quantity below).
- alias: lemma_F_3
  label: "Lemma F.3"
  grade: regularity
  back_translation: |
    For any weights w and any real assignment Z, e_i = Σ_j C_ij Z_j, with C_ij as above. No
    sign or positivity hypothesis is used. This is the paper's e = CZ; for isolated units the
    convention makes both sides 0, where the paper's formula is undefined.
- alias: eq_3
  label: "Equation (3)"
  grade: regularity
  back_translation: |
    For any weights, any real Z and units i, j: e_i(Z with Z_j set to 1) - e_i(Z with Z_j set to
    -1) = 2 C_ij. This is the paper's identity (3), with the isolated-unit convention added.
- alias: lemma_F_1'
  label: "Lemma F.1"
  grade: regularity
  back_translation: |
    Under the balanced design with 1 ≤ K_T ≤ K-1 and a clustering with all clusters of size m, for
    any response functions g_i with Y_i = g_i(Z_i, e_i): E[τ̂_DIM] - τ* equals (1/N) Σ_i
    E[g_i(Z_i, e_i) - g_i(Z_i, Z_i) | Z_i = 1] - (1/N) Σ_i E[same | Z_i = -1], where τ* = (1/N)
    Σ_i (g_i(1,1) - g_i(-1,-1)). This is the paper's decomposition. The balanced design and
    1 ≤ K_T ≤ K-1 are the paper's Definition 3.1 setting, which the printed lemma inherits.
- alias: lemma_F_2'
  label: "Lemma F.2"
  grade: regularity
  back_translation: |
    Under the balanced design with 1 ≤ K_T ≤ K-1, nonnegative weights with every row sum positive,
    and any γ ∈ R^N: (1/N) Σ_i γ_i (E[Z_i - e_i | Z_i = 1] + E[e_i - Z_i | Z_i = -1]) =
    (2/N)(K/(K-1)) Σ_i Σ_{j not in C(i)} γ_i C_ij. This is the paper's lemma. The positive row sums
    are what the paper's "useful fact" Σ_s (w_is/Σ w_is) Σ_j (w_js/Σ w_js) = 1 presupposes.
- alias: lemma_3_2_bias'
  label: "Lemma 3.2"
  grade: regularity
  back_translation: |
    Under the balanced design with 1 ≤ K_T ≤ K-1, equal cluster sizes m ≥ 1, and the linear model
    with arbitrary weights and coefficients: τ - E[τ̂_DIM] = (2/N)(K/(K-1)) Σ_i Σ_{j not in C(i)}
    γ_i C_ij, with τ the all-treated minus all-control average. This is the paper's bias formula;
    m ≥ 1 only excludes the empty population.
- alias: lemma_3_2_isGreatest'
  label: "Lemma 3.2"
  grade: matched
  back_translation: |
    Under the balanced design (1 ≤ K_T ≤ K-1, m ≥ 1) with nonnegative weights and Γ_0 ≤ Γ_1, over
    fixed α, β, the set of |τ - E[τ̂_DIM]| as γ ranges over the box [Γ_0, Γ_1]^N has a greatest
    element, max(|Γ_0|, |Γ_1|) (2/N)(K/(K-1)) H(C). The paper's "γ_i = O(1)" is read as a box with
    explicit constants, and "minimax bias is bounded" as this exact worst case; the Lean statement
    is the sharp version of that reading.
- alias: lemma_3_2_argmin'
  label: "Lemma 3.2"
  grade: regularity
  back_translation: |
    Under the balanced design (1 ≤ K_T ≤ K-1) with nonnegative weights, m ≥ 1, Γ_0 ≤ Γ_1 and
    max(|Γ_0|, |Γ_1|) positive: among clusterings with every cluster of size m, the minimizers of the
    worst-case (sup over the γ box) absolute bias are exactly the minimizers of H(C). The paper
    states this with γ_i = O(1) and no nondegeneracy; for the zero box every clustering ties, so
    the side condition is presupposed.
- alias: lemma_3_3_trace'
  label: "Lemma 3.3"
  grade: side result
  back_translation: |
    Under the balanced design with 1 ≤ K_T ≤ K-1, nonnegative weights and positive row sums:
    Σ_i Cov(Z_i, e_i) = (1 - ((K_T - K_C)/K)^2)(N - (K/(K-1)) H(C)), for any clustering (balance of
    cluster sizes is not used). The paper states only the argmax equivalence; this is the exact
    value its proof computes (with the corrected cross-cluster moment). It is a step, not a
    version of the printed claim.
- alias: lemma_3_3_argmax'
  label: "Lemma 3.3"
  grade: regularity
  back_translation: |
    Under the balanced design (1 ≤ K_T ≤ K-1), nonnegative weights, positive row sums: among
    clusterings with all clusters of size m, the maximizers of Σ_i Cov(Z_i, e_i) are exactly the
    minimizers of H(C). This is the paper's Lemma 3.3; the positive row sums are presupposed by
    the folded-graph weights C_ij.
- alias: lemma_3_3_cross_moment
  label: "Lemma 3.3"
  grade: side result
  back_translation: |
    Under the balanced design with 1 ≤ K_T ≤ K-1 and two units in different clusters:
    E[Z_i Z_j] = ((K_T - K_C)^2 - K) / (K(K-1)), with K_C = K - K_T. This is the corrected value of a
    moment the printed proof computes; it is a proof step, not a version of the lemma.
- alias: lemma_3_3_proof_counterexample
  label: "Lemma 3.3"
  grade: side result
  back_translation: |
    With K = 2 clusters, K_T = 1 and each unit its own cluster, E[Z_0 Z_1] = -1, while the
    expression (K_T - K_C)^2/(K(K-1)) evaluates to 0. So the printed cross-cluster moment is wrong
    in this instance. It is a check on a proof step, not a version of the lemma, which still holds
    (lemma_3_3_argmax').
- alias: lemma_4_1_bound'
  label: "Lemma 4.1"
  grade: regularity
  back_translation: |
    Under the balanced design with 1 ≤ K_T ≤ K-1, equal cluster sizes, nonnegative weights with
    positive row sums, and g in Lip_L (for each unit and arm Z = ±1, e -> g_i(Z, e) is L-Lipschitz
    on [-1, 1]): |E[τ̂_DIM] - τ*| ≤ (2/N)(K/(K-1)) L H(C). This is the paper's bound; positive row
    sums are presupposed by H(C).
- alias: lemma_4_1_isGreatest'
  label: "Lemma 4.1"
  grade: regularity
  back_translation: |
    Under the same setting with L ≥ 0, the set of absolute biases |E[τ̂_DIM] - τ*| over g in Lip_L
    has a greatest element, (2/N)(K/(K-1)) L H(C). This is the paper's tightness claim ("the bound
    is tight over the class"), with L ≥ 0 implicit in a Lipschitz constant.
- alias: lemma_4_1_argmin'
  label: "Lemma 4.1"
  grade: regularity
  back_translation: |
    Under the balanced design with nonnegative weights, positive row sums, m ≥ 1 and L positive: among
    clusterings with all clusters of size m, the minimizers of the worst-case (over Lip_L)
    absolute bias are exactly the minimizers of H(C). The paper says "regardless of L" and omits
    L = 0, where every clustering ties; L positive is the presupposed nondegenerate case.
- alias: eq_4
  label: "Equation (4)"
  grade: matched
  back_translation: |
    A predicate on response functions g with radius Δ and bound B: for every unit, Z in {1, -1} and
    e in [-1, 1], g_i(Z, e) = g_i(Z, Z) whenever |Z - e| below Δ, and |g_i(Z, e) - g_i(Z, Z)| ≤ B
    whenever |Z - e| at least Δ. This is the paper's displayed condition, the second case read as the
    complement of the first.
- alias: lemma_4_2
  label: "Lemma 4.2"
  grade: regularity
  back_translation: |
    Under the balanced design (1 ≤ K_T ≤ K-1, equal cluster sizes), nonnegative weights with
    positive row sums, Δ positive, B nonnegative and g satisfying Equation (4): |E[τ̂_DIM] - τ*| ≤ (2B/(NΔ))
    (K/(K-1)) H(C). This is the paper's bound; Δ positive makes the quotient defined and B nonnegative is
    implicit in a bound on an absolute value.
- alias: eq_5_trace'
  label: "Equation (5)"
  grade: side result
  back_translation: |
    Under the balanced design with 1 ≤ K_T ≤ K-1, for any weights and clustering: Σ_s Var(d_s) =
    (1 - ((K_T - K_C)/K)^2) (Σ_s (Σ_i w_is/Σ_k w_ks)^2 - (K/(K-1)) Σ_i Σ_{j not in C(i)} Σ_s
    (w_is/Σ_k w_ks)(w_js/Σ_k w_ks)). This is the exact affine form behind the paper's Equation
    (5); the paper states only the argmax equivalence, so this is a step.
- alias: eq_5_argmax'
  label: "Equation (5)"
  grade: matched
  back_translation: |
    Under the balanced design with 1 ≤ K_T ≤ K-1 and any weights: among clusterings with all
    clusters of size m, the maximizers of Σ_s Var(d_s) are exactly the minimizers of Σ_i
    Σ_{j not in C(i)} Σ_s (w_is/Σ_k w_ks)(w_js/Σ_k w_ks). This is the paper's Equation (5).
- alias: appendixA_bias
  label: "Appendix A"
  grade: matched
  back_translation: |
    Under the balanced design (1 ≤ K_T ≤ K-1, m ≥ 1), for any matrix C (no sign or row-sum
    condition) and the model Y_i = α_i + β_i Z_i + γ_i Σ_j C_ij Z_j: τ - E[τ̂_DIM] =
    (2/N)(K/(K-1)) Σ_i Σ_{j not in C(i)} γ_i C_ij. The paper's unnormalized dose and exposure are
    the instances with the corresponding C; this covers all of them and more.
- alias: appendixA_argmin
  label: "Appendix A"
  grade: regularity
  back_translation: |
    Under the balanced design (1 ≤ K_T ≤ K-1), for a nonnegative matrix C, m ≥ 1, Γ_0 ≤ Γ_1 and
    max(|Γ_0|, |Γ_1|) positive: among clusterings with all clusters of size m, the minimizers of the
    worst-case absolute bias over the γ box are the minimizers of Σ_i Σ_{j not in C(i)} C_ij. This
    is the paper's "same properties, minimax over γ in [Γ_0, Γ_1]" with the nondegenerate-box
    condition presupposed; nonnegativity of C is what the paper's weights give.
- alias: appendixA_trace
  label: "Appendix A"
  grade: matched
  back_translation: |
    Under the balanced design with 1 ≤ K_T ≤ K-1, for any matrix C: among clusterings with all
    clusters of size m, the maximizers of Σ_i Cov(Z_i, (CZ)_i) are the minimizers of
    Σ_i Σ_{j not in C(i)} C_ij. This is the paper's "minimizes Tr(Cov(Z, e)) for the given
    definition of e", for every C rather than the three normalizations.
```


## Proof sketches

Written by the step-9 re-derivation reviewer, from the Lean proofs. Every label in the outline is
formalized, so every label has a sketch.

```yaml
- label: "Equation (1)"
  sketch: |
    `linOutcome w α β γ` is the definition `Y_i(Z) = α_i + β_i Z_i + γ_i e_i`, with `Z` read as `±1`
    through `pm` and `e_i = expo w Z i`. The only proof content is the bridge `linOutcome_eq`:
    by `expo_eq_cmat` (Lemma F.3) the exposure is `Σ_j C_ij Z_j`, so the model equals the general
    `linExpOutcome α β γ (cmat w)` on which the shared bias theorems are stated.
- label: "Equation (2)"
  sketch: |
    `dose` and `expo` are the two weighted averages, with Lean's `x / 0 = 0` giving dose 0 to an
    interference unit without edges (the paper leaves this case out). The proved content is
    `expo_mem_Icc`: for nonnegative weights and a unit of positive degree, `cmat_nonneg` and
    `sum_cmat_eq_one` (row `i` of `C` is a probability vector) give `-1 ≤ Σ_j C_ij Z_j ≤ 1` for
    `Z ∈ {±1}^N`, which is the paper's claim `e_i ∈ [-1, 1]`; `gate_genOutcome` uses the same row
    sum to get `e_i(±1) = ±1`, so `τ = τ*`.
- label: "Definition 3.1"
  sketch: |
    `balancedDesign` is Causalean's `crdOn` on the cluster set `κ` (complete randomization of
    exactly `K_T` of `K = |κ|` clusters, pushed to `κ → Bool`), and `Balanced m` says every cluster
    has `m` units. Nothing is proved here. The design's first and second inclusion probabilities
    `E_unitTreatInd_balanced` (`K_T/K`) and `E_pair_balanced` (same cluster: `K_T/K`; different
    clusters: `K_T(K_T-1)/(K(K-1))`) come from Causalean's `completeRandomization_incl` and
    `completeRandomization_incl_pair`, and every later result uses only those two facts.
- label: "Lemma F.3"
  sketch: |
    Unfold `expo` and `dose`, distribute the sums and swap the order of summation
    (`Finset.sum_comm`) so the coefficient of `Z_j` is `Σ_s (w_is / Σ_t w_it)(w_js / Σ_k w_ks)`,
    which is `cmat w i j`. The two zero-denominator cases (`Σ_t w_it = 0` or `Σ_k w_ks = 0`) are
    split off and both sides are 0. This is the paper's `e = BAZ`, written entrywise.
- label: "Equation (3)"
  sketch: |
    By `expo_eq_cmat` both exposures are `Σ_k C_ik Z_k`. The two assignments differ only in
    coordinate `j` (`Function.update`), so the sum collapses (`Finset.sum_eq_single`) to
    `C_ij (1 - (-1)) = 2 C_ij`. This is the paper's route after Lemma F.3 (`e = CZ`).
- label: "Lemma F.1"
  sketch: |
    `E_dim_sub_eq_condE` (`Statistics/DesignBased/BalancedClusterDIM.lean`) rewrites
    `E[τ̂_DIM]` through `E_dim_balanced` (the difference in means equals the Horvitz-Thompson
    estimator at `p = K_T/K` when clusters have equal size, so `N_T`, `N_C` are constants), splits
    `E[1{Z_i=1} Y_i]` as `P(Z_i=1) E[Y_i | Z_i=1]` with `P(Z_i=1) = K_T/K` (`Pr_treated`), and
    moves the reference values `g_i(1,1)` and `g_i(-1,-1)` inside the conditional expectations.
    `lemma_F_1` takes those reference values from `tauStar` and replaces `g_i(1,1)` by
    `g_i(Z_i,Z_i)` on the events `Z_i = ±1` (`condE_congr_on`). Same decomposition as the paper's
    proof; the paper's `N_T/N` cancellation is the `Pr_treated` step.
- label: "Lemma F.2"
  sketch: |
    `condE_gap_rowStochastic`: given `Z_i = 1` we have `Z_i - e_i = Σ_j C_ij (1 - Z_j)` because
    row `i` of `C` sums to one (`sum_cmat_eq_one`), and given `Z_i = -1`, `e_i - Z_i =
    Σ_j C_ij (Z_j + 1)`. Adding the two conditional means leaves `Σ_j C_ij (2 - gap_j)` where
    `gap_j = E[Z_j | Z_i=1] - E[Z_j | Z_i=-1]`, and `condE_pm_gap` computes `gap_j = 2` in the
    cluster of `i` and `-2/(K-1)` elsewhere from the first and second inclusion probabilities.
    The cluster terms cancel and each other-cluster term is `2K/(K-1) C_ij`. The paper computes
    `P(Z_j=-1 | Z_i=1) = K_C/(K-1)` and `P(Z_j=1 | Z_i=-1) = K_T/(K-1)` separately; the Lean route
    needs only their sum through the difference of conditional means, so the paper's swapped
    conditioning (`Z_i` for `Z_j`) never arises.
- label: "Lemma 3.2"
  sketch: |
    Bias: `lemma_3_2_bias` is `bias_linearExposure` at `C = cmat w` (`linOutcome_eq`). That is
    `bias_dim_linearExposure`: write `α_i + β_i Z_i + γ_i Σ_j C_ij Z_j` as the existing
    `linB` model with baseline `α_i - β_i - γ_i Σ_j C_ij` and interference matrix
    `2γ_i C_ij + 2β_i 1[j=i]`, apply `bias_dim_balanced` (bias `-(K/(K-1)) cutMass/N`), and note the
    diagonal `β` terms are in-cluster and drop out of the cut, leaving `2 Σ_i γ_i Σ_{j∉C(i)} C_ij`.
    This route does not use Lemmas F.1 and F.2, which the paper does; it gives the same formula
    with no positivity hypothesis on the weights. Worst case: `lemma_3_2_isGreatest` bounds
    `|Σ_i γ_i h_i|` by `max(|Γ_0|,|Γ_1|) Σ_i h_i` for `h_i ≥ 0` (`abs_le_max_abs_abs`) and attains
    it at the constant vector `Γ_0` or `Γ_1`, not at `γ_i = max(|Γ_0|,|Γ_1|)` as the paper says,
    since that value may lie outside the box. Arg min: the worst case is a positive constant times
    `H(C)` when `max(|Γ_0|,|Γ_1|) > 0`, so `argminOn_affine` gives equal minimizers.
- label: "Lemma 3.3"
  sketch: |
    `cov_pm` writes `Z_i = 2·1{treated} - 1` and uses the two inclusion probabilities to get
    `Cov(Z_i, Z_j) = 4p(1-p)` in a cluster and `-4p(1-p)/(K-1)` across clusters, `p = K_T/K`, with
    `4p(1-p) = 1 - ((K_T-K_C)/K)^2`. `sum_mul_cov_pm` turns `Σ_ij Q_ij Cov(Z_i,Z_j)` into
    `4p(1-p)(Σ Q - (K/(K-1)) cut Q)`. `lemma_3_3_trace` expands `Tr Cov(Z, e) = Σ_ij C_ij
    Cov(Z_i,Z_j)` (`Cov_sum_right`, `Cov_const_mul_right`), uses `Σ_ij C_ij = N` (row sums one) and
    gets `(1-μ²)(N - (K/(K-1)) H(C))`; `1 - μ² > 0` (`coef_pos`) and `argminOn_affine` give the
    arg max. Correction of the printed proof: `cross_moment_pm` recovers the cross-cluster moment
    `E[Z_i Z_j] = ((K_T-K_C)² - K)/(K(K-1))`, since the two mixed joint probabilities are
    `K_T K_C/(K(K-1))`, not `K_T(K_C-1)/(K(K-1))`. The counterexample is `K = 2`, `K_T = 1`: the
    two clusters always get opposite signs, so `E[Z_i Z_j] = -1`, but the printed formula gives 0.
    The printed cut coefficient `(K_T-K_C)²/(K(K-1)) - 1` is negative, so the printed argument
    still reaches the right arg max; the true coefficient is `-K(1-μ²)/(K-1)`.
- label: "Lemma 4.1"
  sketch: |
    `abs_biasG_le`: by `lemma_F_1` the bias is `(1/N) Σ_i (E[gap_i | Z_i=1] - E[gap_i | Z_i=-1])`
    with `gap_i = g_i(Z_i, e_i) - g_i(Z_i, Z_i)`. The Lipschitz hypothesis and `e_i ∈ [-1,1]`
    (`expo_mem_Icc`) give `|gap_i| ≤ L(1 - e_i)` on `Z_i = 1` and `≤ L(e_i + 1)` on `Z_i = -1`;
    `abs_condE_le` and `condE_mono` carry these through the conditional expectations, and Lemma F.2
    with `γ_i = L` sums them to `(2/N)(K/(K-1)) L H(C)`. Tightness: for `g_i(Z, e) = L e`, which is
    in `Lip_L`, `lemma_4_1_isGreatest` evaluates the bias exactly by `lemma_F_1` and `lemma_F_2`
    as `-(2/N)(K/(K-1)) L H(C)`, so the bound is attained (`IsGreatest`). Arg min: for `L > 0` the
    sup over the class is a positive constant times `H(C)`, and `argminOn_affine` finishes. The
    class is trivial when `L = 0`, which is why `L > 0` is a hypothesis.
- label: "Equation (4)"
  sketch: |
    `Eq4 Δ B g` states the assumption: for each unit, arm `Z = ±1` and `e ∈ [-1,1]`, `g_i(Z,e) =
    g_i(Z,Z)` when `|Z - e| < Δ` and `|g_i(Z,e) - g_i(Z,Z)| ≤ B` when `|Z - e| ≥ Δ`. There is no
    proof; the case split is closed (`≥ Δ`), which the paper's "otherwise" also means.
- label: "Lemma 4.2"
  sketch: |
    `lemma_4_2_bound` first proves the pointwise bound `|g_i(Z,e) - g_i(Z,Z)| ≤ (B/Δ)|Z - e|` on
    `[-1,1]`: if `|Z - e| < Δ` the left side is 0, and otherwise it is at most `B ≤ (B/Δ)|Z - e|`
    (`B ≥ 0`, `|Z - e| ≥ Δ`). That is the Lipschitz-type hypothesis of `abs_biasG_le` with
    `L = B/Δ` (using `|1 - e| = 1 - e` and `|-1 - e| = e + 1`), which gives
    `(2B/(NΔ))(K/(K-1)) H(C)`. This replaces the paper's Markov step
    `P(1 - e_i ≥ Δ | Z_i = 1) ≤ E[1 - e_i | Z_i=1]/Δ`; the printed indicator `1{e_i < 1 - Δ}` omits
    the boundary `|Z - e| = Δ`, where Equation (4) still allows a gap `B`.
- label: "Equation (5)"
  sketch: |
    `eq_5_trace`: `dose_s = Σ_i (w_is/Σ_k w_ks) Z_i` (`hdose`), so `Var(d_s) = Σ_ij Q^s_ij
    Cov(Z_i,Z_j)` (`Var_linear_comb`) with `Q^s_ij = (w_is/D_s)(w_js/D_s)`. Summing over `s` and
    applying `sum_mul_cov_pm` to `Q = Σ_s Q^s` gives `Tr Var(d) = (1-μ²)(Σ_s (Σ_i w_is/D_s)² -
    (K/(K-1)) Σ_i Σ_{j∉C(i)} Σ_s Q^s_ij)`. The first term does not depend on the clustering, so
    `eq_5_argmax` follows from `coef_pos` and `argminOn_affine`. No hypothesis on the weights is
    needed. The paper states Equation (5) without proof; this is the derivation it omits.
- label: "Appendix A"
  sketch: |
    The bias formula and the first two properties are proved for an arbitrary exposure matrix
    `C` (normalized or not),
    which covers every normalization of dose and exposure at once, since `e = CZ` with some
    nonnegative `C` in each case. Bias: `bias_linearExposure` is `bias_dim_linearExposure` (see
    Lemma 3.2) and does not depend on `K_T`. Minimax: `isGreatest_linBiasSetC` bounds
    `|Σ_i γ_i h_i|` with `h_i = Σ_{j∉C(i)} C_ij ≥ 0` (needs `C ≥ 0`) and attains the bound at a
    constant `γ`; `argmin_linBiasSetC` then uses `argminOn_affine`. Trace: `trace_cov_eq` expands
    `Σ_i Cov(Z_i, (CZ)_i)` with `sum_mul_cov_pm` (no row-sum condition: `Σ_ij C_ij` is constant in
    the clustering), and `argmax_trace_cov` gives arg max of the trace equals arg min of the cut.
    The paper's third property (the graphical interpretation through the analogue of
    Equation (3)) is not proved in Lean.
```

## Verification

Run on 2026-12-15 in the worktree `experiment-lib.arxiv-2210-16415`:

- `scripts/lake-locked.sh build ExperimentLib.Papers.BrennanMirrokniPougetAbadie.Paper`: builds,
  with no warnings in the new files.
- `scripts/axcheck.sh BrennanMirrokniPougetAbadie`: 26 of 26 aliases use only `propext`,
  `Classical.choice`, and `Quot.sound`.
- `scripts/check-outline-coverage.py`, `check-note-outline.py`, `check-grades.py`, and
  `check-sketches.py`, each with `--require`: pass (after the step-9 review).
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
