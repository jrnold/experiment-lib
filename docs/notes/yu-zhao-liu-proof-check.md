# Proof check: Yu, Zhao, and Liu, "Unbiased Treatment Effect Estimation under Network Interference via Neighborhood-Excluded Cross-Fitting" (arXiv:2609.23284v1)

Source: arXiv 2609.23284v1 (posted 2026-09-20), stat.ME. LaTeX source at
`~/data/experiment-lib/papers/2609.23284/src/main.tex` (macros in `notation.tex` and
`cmd_cf.tex`), PDF at `~/data/experiment-lib/papers/2609.23284/2609.23284v1.pdf`. Licence
CC BY 4.0. Linear issue JRN-734.

Read from: LaTeX source

Main text only. The Supplementary Material, which holds every proof (Sections S1 to S5), Lemma
S1 (training-set size), Lemma S2 (the formulas for the variance-estimator biases), Theorems S1
to S6, and Assumptions S1 to S6, is not available: it is not on arXiv, a web search found no
copy, and the authors were not asked. `SM.aux` in the source directory gives only its label
numbering. So no proof printed by the paper was checked. Every Lean proof below is our own
route from the main-text statements, and every finding is about a main-text statement.

Result labels are the printed ones: assumptions, theorems, definitions, corollaries, remarks,
and examples each have their own counter, so the main text has Assumptions 1 to 8, Theorems 1
to 7, Definitions 1 and 2, Corollary 1, and Algorithm 1. Unnumbered claims in the text that are
formalized get a label naming their section.

## Summary

Every exact claim of the main text checks out except one, in a degenerate case: the Section 3.2
rule for choosing the number of folds, `K = max{2, ⌈(C+1)(1+nρ_n)⌉}`, keeps the expected
excluded fraction below `C/(C+1)` only when `C ≥ 1`, which Assumption 3(iv) forces for every
graph with an edge, so the printed claim fails only for edgeless graphs with `C < 1` (finding
F1, remark; Lean counterexample and repair). The central
result, Theorem 1 (the cross-fitted estimator is unbiased for the direct, indirect, and global
effects under the conditional-independence Assumption 2), is proved in Lean for any finite
design, any split law independent of `Z`, and any fitting rule that reads only the training
units' outcomes and the assignments of their neighborhoods. Algorithm 1 (neighborhood-excluded
cross-fitting) is proved to satisfy Assumption 2 under Bernoulli randomization, cluster-level
splitting on interference clusters is proved to need no exclusion, and standard cross-fitting is
shown biased by a two-unit example. Theorem 4 (closed-form variance-optimal regression
coefficients and no harm) and the Section 4.2 CI-length-optimal coefficients are proved exactly
as printed, under Bernoulli randomization and at least one unit (the indirect-effect minimizer of
`Q_n` holds for any assignment law). The retention probability for
the indirect effect, which the paper gives as "of order" `(1 − 1/K)^{ñ_i+1}`, is exact.

The Supplementary Material, which holds every proof, is not available, so the paper's own
proofs were not checked; all Lean proofs are our own. The asymptotic results (Theorems 2, 3, 5,
6, 7 and Corollary 1) and the assumptions only they use (Assumptions 3 to 8) are not formalized.
Theorems 2, 5 and 6 and Corollary 1 were not attempted (their statements are in the main text,
but there is no printed proof to follow); Theorem 3 and Theorem 7 depend on definitions that are
only in the supplement (Lemma S2, Assumption S1).

## Paper outline

```yaml
estimand: "tau_* for * in {dir, ind, gate}: the direct effect n^{-1} sum_i {E(Y_i | Z_i = 1) - E(Y_i | Z_i = 0)}, the indirect effect n^{-1} sum_i sum_j A_ij {E(Y_i | Z_j = 1) - E(Y_i | Z_j = 0)}, and the GATE n^{-1} sum_i {Y_i(1_n) - Y_i(0_n)}, with expectations over the assignment mechanism"
settings:
  finite-design:
    random: "the treatment assignment Z in {0,1}^n and an independent random K-fold sample split {I_k}; the training sets T_{*,k} and the fitted functions f_{*,[k]} are functions of the split and of the training data"
    fixed: "the directed network A (A_ii = 0), the potential outcomes Y_i(z), the covariates X_i, and K"
    law: "any assignment mechanism for Z (Section 2), independent of the split; Bernoulli(r) for Algorithm 1's unbiasedness claim and Sections 3 and 4"
    results: ["Assumption 1", "Assumption 2", "Theorem 1", "Section 2.2 (standard cross-fitting under interference)", "Section 2.3 (minimal exclusion sets)", "Algorithm 1", "Definition 1", "Definition 2", "Section 3.2 (cluster-level splitting under partial interference)", "Section 3.2 (choice of K)", "Theorem 4", "Section 4.1 (retention probabilities)", "Section 4.2 (CI-length-optimal coefficients)", "Assumption 7"]
  asymptotic:
    random: "as in finite-design, for each population of a sequence indexed by n"
    fixed: "r in (0, 1) fixed; the network, covariates, potential outcomes, d, and K may change with n"
    law: "Bernoulli(r) assignment (Sections 3 and 4) or Bernoulli cluster randomization (Section 5); limits as n tends to infinity"
    results: ["Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6", "Assumption 8", "Theorem 2", "Theorem 3", "Corollary 1", "Theorem 5", "Theorem 6", "Theorem 7"]
results:
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |
      For any $i \in \{1,\ldots,n\}$ and $\bm z, \bm z' \in \{0,1\}^n$, $Y_i(\bm z)=Y_i(\bm z')$ if
      $\bm z_{\mathcal M_i}=\bm z'_{\mathcal M_i}$.
    inherits: []
    depends_on: []
    readings:
      - choice: "what M_i is"
        reading: "M_i = {i} union N_{i,in}, with N_{i,in} = {j : A_ij = 1} and A_ii = 0"
        evidence: "defined in Section 2.1 just before the assumption"
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |
      For $*\in\{\dir,\ind,\gate\}$,
      (i) $\bm Z_{\mathcal O_{*,\mathcal I_k}}\Perp \bm Z_{\mathcal M_{\mathcal T_{*,k}}}\mid\{\mathcal I_l\}_{l=1}^K$
      for every $k\in\{1,\ldots,K\}$.
      (ii) The probabilities in the denominators of $\{\omega_{*,i}\}_{i=1}^n$ in \eqref{eq:weights}
      are strictly positive.
    inherits: []
    depends_on: ["Assumption 1"]
    readings:
      - choice: "standing assumption on the split"
        reading: "the split {I_k} is generated independently of Z"
        evidence: "Section 2.2 states it when the split is introduced"
      - choice: "how the split enters the conditional independence"
        reading: "the joint law of (split, Z) is the product of a split law and the assignment law, and for every split value of positive probability, Z restricted to O_{*,I_k} and Z restricted to M_{T_{*,k}} are independent under the assignment law"
        evidence: "Section 2.2 says the partition is generated independently of the treatment assignments; given the split, the conditional law of Z is then the assignment law"
      - choice: "how independence of two subvectors of a finite random vector is stated"
        reading: "E[F(Z) G(Z)] = E[F(Z)] E[G(Z)] for every real F reading only the first block and every real G reading only the second"
        evidence: "for finitely many values this is equivalent to independence of the two subvectors"
      - choice: "what the training set and fitted function may depend on"
        reading: "T_{*,k} is a function of the split; f_{*,[k]} is a function of the split, of the outcomes of the units in T_{*,k}, and of the assignments of the units in M_{T_{*,k}} (covariates are fixed)"
        evidence: "Section 2.2: fit f using outcomes of units in T and the treatment assignments of units in M_T; covariates of any units may be used"
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      Under \Cref{assumption.conditionalindependence,assumption.neighborhoodinterference},
      $\E(\hat \tau_{*}^{\adj})=\tau_{*}$ for $* \in \{\dir,\ind,\gate\}$.
    inherits: []
    depends_on: ["Assumption 1", "Assumption 2"]
    readings:
      - choice: "standing assumption on the split"
        reading: "the split is independent of Z"
        evidence: "Section 2.2 states it when the split is introduced"
      - choice: "the estimator"
        reading: "tau_hat^adj = n^{-1} sum_k sum_{i in I_k} omega_{*,i} {Y_i - f_{*,[k]}(X_i)}, with the weights of eq. (2) and their denominators computed under the assignment law"
        evidence: "the display after Section 2.2's definition of the training sets"
      - choice: "the expectation"
        reading: "over the joint law of the split and Z"
        evidence: "both are random in Section 2.2 and the statement conditions on neither"
  - label: "Section 2.2 (standard cross-fitting under interference)"
    kind: "result"
    source: "own"
    statement: |
      Under neighborhood interference, however, treatment assignments determining the weights
      $\{\omega_{*,i}\}_{i\in\mathcal I_k}$ may also affect outcomes in $\mathcal I_k^c$, so
      out-of-sample prediction alone no longer guarantees unbiasedness.
    inherits: []
    depends_on: ["Theorem 1"]
    readings:
      - choice: "the training sets of standard cross-fitting"
        reading: "T_{*,k} = I_k^c"
        evidence: "Section 2.2 defines standard cross-fitting this way"
      - choice: "what 'no longer guarantees unbiasedness' asserts"
        reading: "there is a network, outcomes satisfying Assumption 1, a split independent of Z, and a fitting rule using only training outcomes and their assignments, under Bernoulli randomization, for which standard cross-fitting (T_k = I_k^c) is biased"
        evidence: "the sentence contrasts with the no-interference case, where unbiasedness holds for arbitrary prediction methods"
  - label: "Section 2.3 (minimal exclusion sets)"
    kind: "result"
    source: "own"
    statement: |
      Because $\mathcal M_{\mathcal T_{*,k}}\cap\mathcal O_{*,\mathcal I_k}=\cup_{j\in\mathcal T_{*,k}, \ i\in\mathcal I_k}(\mathcal M_j\cap\mathcal O_{*,i})$,
      \eqref{eq:nonoverlap} holds if and only if $\mathcal T_{*,k}$ is disjoint from the minimal
      exclusion set $\mathcal E^{\min}_{*,k}=\{j:\mathcal M_j\cap\mathcal O_{*,i}\neq\varnothing\text{ for some }i\in\mathcal I_k\}$;
      any superset is also sufficient. The minimal exclusion set is the evaluation units together
      with their first-order out-neighbors for the direct effect, and the evaluation units
      together with their second-order neighbors for GATE. For the indirect effect, the minimal
      exclusion set is the evaluation units and all their second-order neighbors except pure
      out-neighbors.
    inherits: []
    depends_on: []
    readings:
      - choice: "'pure out-neighbor' of i"
        reading: "an out-neighbor j of i (A_ji = 1) that is neither an in-neighbor of i nor shares an in-neighbor with i"
        evidence: "the second-order neighbors are the in-neighbors, the out-neighbors, and the units sharing an in-neighbor; 'pure' removes the out-neighbors that are second-order neighbors only through the edge i -> j"
      - choice: "whether 'the evaluation units' belong to the minimal set"
        reading: "the characterization is checked for units j outside the evaluation unit i itself, since T_{*,k} is a subset of I_k^c; for the indirect effect, i itself is in the set exactly when N_{i,in} is nonempty"
        evidence: "training sets never contain evaluation units, so the evaluation units' membership changes nothing"
  - label: "Algorithm 1"
    kind: "result"
    source: "own"
    statement: |
      [Algorithm 1 with exclusion sets
      $\mathcal E_{\dir,k}=\cup_{i\in\mathcal I_k}(\{i\}\cup\mathcal N_{i,\text{out}})$,
      $\mathcal E_{\ind,k}=\mathcal E_{\gate,k}=\cup_{i\in\mathcal I_k}(\{i\}\cup\tilde{\mathcal N}_{i})$,
      training sets $\mathcal T_{*,k}=\{1,\ldots,n\}\setminus\mathcal E_{*,k}$.]
      \Cref{alg:necf} summarizes the resulting procedure, which enforces the non-overlap condition
      in \eqref{eq:nonoverlap}. Under Bernoulli randomization with $r\in(0,1)$, disjoint
      subvectors of $\bm Z$ are independent and the positivity condition in
      \assm~\ref{assumption.conditionalindependence}(ii) holds automatically. Hence, non-overlap
      is sufficient for \assm~\ref{assumption.conditionalindependence}. By
      \thm~\ref{theorem.conditionalunbiasedness}, the resulting estimator is therefore unbiased for
      any sample split generated independently of $\bm Z$.
    inherits: []
    depends_on: ["Assumption 1", "Assumption 2", "Theorem 1", "Section 2.3 (minimal exclusion sets)"]
    readings:
      - choice: "the design of Example 1"
        reading: "Z_i iid Bernoulli(r)"
        evidence: "Example 1 in Section 2.1"
      - choice: "whether Bernoulli means a common r"
        reading: "Z_i iid Bernoulli(r) with one r in (0, 1), as in Example 1"
        evidence: "the sentence says 'with r in (0,1)', Example 1's notation"
  - label: "Definition 1"
    kind: "definition"
    source: "own"
    statement: |
      For a prespecified integer $K \ge 2$, independently assign each unit to one of $K$ folds with
      probability $1/K$, yielding a random partition $\mathcal I_1,\ldots,\mathcal I_K$ of
      $\{1,\ldots,n\}$.
    inherits: []
    depends_on: []
    readings:
      - choice: "how a random partition is represented"
        reading: "a fold label in {1, ..., K} for every unit, I_k the units labelled k; folds may be empty"
        evidence: "independent uniform labels can leave a fold empty, and the definition does not exclude it"
  - label: "Definition 2"
    kind: "definition"
    source: "own"
    statement: |
      Given a partition of the units that is fixed before sample splitting, and an integer
      $K\ge2$, assign each cluster independently and uniformly at random to one of the $K$ folds.
      All units within the same cluster are assigned to the same fold.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 3.2 (cluster-level splitting under partial interference)"
    kind: "result"
    source: "own"
    statement: |
      If the partition coincides with the interference clusters, the training and evaluation sets
      do not interfere, so no neighborhood exclusion is required.
    inherits: []
    depends_on: ["Definition 2", "Section 2.3 (minimal exclusion sets)", "Theorem 1"]
    readings:
      - choice: "partial interference"
        reading: "every in-neighbor of a unit is in its cluster"
        evidence: "Section 3.2 defines interference clusters this way"
      - choice: "'no neighborhood exclusion is required'"
        reading: "with T_{*,k} = I_k^c, the non-overlap condition holds for every estimand and every cluster-level split, hence Assumption 2 holds under Bernoulli randomization and the estimator is unbiased"
        evidence: "the claim is about the training and evaluation sets not interfering, the content of non-overlap"
  - label: "Section 3.2 (choice of K)"
    kind: "result"
    source: "own"
    statement: |
      Under \Cref{assumption.network}(iv), each unit's first-order degree is bounded by
      $Cn\rho_n$. ... For example, taking $K=\max\{2,\lceil(C+1)(1+n\rho_n)\rceil\}$ ensures that
      the expected fraction of units excluded from each training set is at most $C/(C+1)$.
    inherits: ["Definition 1", "Assumption 3", "Algorithm 1"]
    depends_on: ["Definition 1", "Algorithm 1"]
    readings:
      - choice: "which constant C"
        reading: "the C of Assumption 3(iv), so n_i at most C n rho_n for every i, with C > 0"
        evidence: "the sentence before cites Assumption 3(iv); the notation paragraph says C is a generic constant"
      - choice: "what n rho_n is"
        reading: "the average in-degree m/n, with m the number of directed edges and rho_n = m/n^2; so the maximum in-degree is at least n rho_n, and (iv) forces C at least 1 whenever there is an edge"
        evidence: "Section 3.1 defines m and rho_n just before Assumption 3"
  - label: "Assumption 3"
    kind: "assumption"
    source: "own"
    statement: |
      There exists a constant $C>0$, independent of $n$, such that the following conditions hold as
      $n\to\infty$: (i) $\rho_n\to0$; (ii) $\tilde\rho_n\to0$;
      (iii) $\max_i\sum_{j:n_j>0}A_{ji}/n_j\le C$; (iv) $\max_i|\mathcal N_{i,\text{in}}|\le Cn\rho_n$
      and $\max_i|\mathcal N_{i,\text{out}}|\le Cn\rho_n$; and (v)
      $\max_i\sum_{j=1}^n\tilde A_{ij}\le Cn\tilde\rho_n$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 4"
    kind: "assumption"
    source: "own"
    statement: |
      As $n\to\infty$, for $*\in\{\dir,\ind\}$, there exist functions
      $\varepsilon_{*,[k]}:(0,1)\to\mathbb{R}_+$ $(k\in 1,\ldots,K)$ such that, for every
      $\delta\in(0,1)$, (i)
      $\pr[n^{-1}\sum_{i\in\mathcal I_k}\{\hat f_{*,[k]}(\bm X_i)-f_*^{\ora}(\bm X_i)\}^2\le\varepsilon_{*,[k]}^2(\delta)]\ge1-\delta$
      for every $k$; and (ii) $K\log K\sum_{k=1}^K\varepsilon_{*,[k]}^2\{\delta/(2K)\}\to0$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 5"
    kind: "assumption"
    source: "own"
    statement: |
      There exists a constant $C>0$, independent of $n$, such that for every
      $\bm z\in\{0,1\}^n$: (i) $\max_{1\le i\le n}|Y_i(\bm z)|\le C$; and (ii)
      $n_i|Y_i(\bm z)-Y_i(\bm z^{(j)})|\le C$ for every $i$ with $n_i>0$ and every $j\neq i$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 6"
    kind: "assumption"
    source: "own"
    statement: |
      There exists a constant $C>0$ such that for each $*\in\{\dir,\ind\}$ and all $i$,
      $\max\{|\alpha_{*,i,\varnothing}|, |\alpha_{*,i,\{i\}}|, \max (n_i^k/k!)|\alpha_{*,i,\mathcal S}|,
      \max (n_i^k/k!)|\alpha_{*,i,\{i\}\cup\mathcal S}|\}\le C$. In addition, (dir)
      $\liminf_{n} n\var(\hat \tau_{\dir}^{\ora})>0$; (ind) (i)
      $\liminf_{n} \var(\hat\tau_{\ind}^\ora)/(n\rho_n^2)>0$, (ii) there exists $C_+>0$ such that
      $n\rho_n\geq C_+$, and (iii) $n\rho_n=O(1)$ or $n\rho_n\to \infty$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      Suppose treatment is assigned according to the Bernoulli randomization. (i) Under
      Assumptions 1, 2, 3(i), 3(iii), 4, and 6(dir),
      $(\hat{\tau}_{\dir}^{\adj}-\tau_{\dir})/\sqrt{\var(\hat{\tau}_{\dir}^{\ora})}\xrightarrow{d}\mathcal N(0,1)$.
      (ii) Under Assumptions 1--4 and 6(ind),
      $(\hat{\tau}_{\ind}^{\adj}-\tau_{\ind})/\sqrt{\var(\hat{\tau}_{\ind}^{\ora})}\xrightarrow{d}\mathcal N(0,1)$.
    inherits: []
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 6"]
    readings: []
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |
      Under Assumptions 1--5 and 6($*$) for $*\in\{\dir,\ind\}$, (i) if $n\rho_n=O(1)$,
      $\hat V^{\adj}_{\mathrm{AS},*}-\var(\hat\tau_*^{\ora})=\Delta_{\mathrm{AS},*}+o_\pr\{\var(\hat\tau_*^{\ora})\}$,
      where $\Delta_{\mathrm{AS},*}=\E(\hat V^{\ora}_{\mathrm{AS},*})-\var(\hat\tau_*^{\ora})\ge0$;
      (ii) if $n\rho_n\to\infty$,
      $\hat V^{\adj}_{\den,\dir}-\var(\hat\tau_{\dir}^{\ora})=\Delta_{\den,\dir}+o_\pr\{\var(\hat\tau_{\dir}^{\ora})\}$,
      where $\Delta_{\den,\dir}=\E(\hat V^{\ora}_{\den,\dir})-\var(\hat\tau_{\dir}^{\ora})$; and
      (iii) if $n\rho_n\to\infty$,
      $\hat V^{\adj}_{\den,\ind}-\var(\hat\tau_{\ind}^\ora)=o_\pr\{\var(\hat\tau_{\ind}^\ora)\}$.
      Explicit formulas for $\Delta_{\mathrm{AS},*}$ and $\Delta_{\den,\dir}$ are given in
      Lemma S2 of the Supplementary Material.
    inherits: []
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6"]
    readings: []
  - label: "Corollary 1"
    kind: "result"
    source: "own"
    statement: |
      For $\alpha\in(0,1)$, $\dagger\in\{\mathrm{AS},\den\}$, and $*\in\{\dir,\ind\}$, let
      $\mathrm{CI}_{\dagger,*}=[\hat\tau_*^{\adj}\pm z_{1-\alpha/2}(\hat V_{\dagger,*}^{\adj})_+^{1/2}]$.
      Under Assumptions 1--5 and 6($*$), (i) if $n\rho_n=O(1)$, then
      $\liminf_{n\to\infty}\pr(\tau_*\in\mathrm{CI}_{\mathrm{AS},*})\ge1-\alpha$; (ii) if
      $n\rho_n\to\infty$ and $\liminf_{n\to\infty}\Delta_{\den,\dir}/\var(\hat\tau_{\dir}^{\ora})\ge0$,
      then $\liminf_{n\to\infty}\pr(\tau_{\dir}\in\mathrm{CI}_{\den,\dir})\ge1-\alpha$; and (iii) if
      $n\rho_n\to\infty$, then $\pr(\tau_{\ind}\in\mathrm{CI}_{\den,\ind})\to1-\alpha$.
    inherits: []
    depends_on: ["Theorem 2", "Theorem 3"]
    readings: []
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |
      Under Assumptions 1, if $\bm X^{\top}\bm X$ is nonsingular, then
      $\bb_\dir^{\ora\textup{-V}}=\left(\dfrac{\bm X^{\top}\bm X}{r_1 r_0}\right)^{-1}
      \sum_{i=1}^n\left\{\bm X_i \E(\omega_{\dir,i}^2 Y_i)+\sum_{j=1}^n A_{ij}\bm X_j \E(\omega_{\dir,i}\omega_{\dir,j} Y_i)\right\}$.
      Under Assumptions 1, if $\bm X^{\top}\bm A\bm A^{\top}\bm X$ is nonsingular, then
      $\bb_\ind^{\ora\textup{-V}}=\left(\dfrac{\bm X^{\top}\bm A\bm A^{\top}\bm X}{r_1 r_0}\right)^{-1}
      \sum_{i=1}^n\left\{\bm X_i \E(\omega_{\ind,i}^2 Y_i)+\sum_{j=1}^n \tilde A_{ij}\bm X_j \E(\omega_{\ind,i}\omega_{\ind,j} Y_i)\right\}$.
      For $*\in\{\dir,\ind\}$,
      $\var\{\hat\tau_*^{\mathrm{LR}}(\bb_*^{\ora\textup{-V}})\}\le\var(\hat\tau_*)$.
    inherits: []
    depends_on: ["Assumption 1"]
    readings:
      - choice: "the design in Section 4"
        reading: "Bernoulli randomization with r_1 = r in (0, 1), r_0 = 1 - r"
        evidence: "the opening of Section 4"
      - choice: "definition used"
        reading: "bb_*^{ora-V} = argmin_bb var{tau_hat_*^LR(bb)}, with tau_hat_*^LR(bb) = n^{-1} sum_i omega_{*,i}(Y_i - X_i^T bb)"
        evidence: "Section 4 defines it before the result"
      - choice: "what the displayed formula asserts"
        reading: "the variance of tau_hat_*^LR(bb) has a unique minimizer over bb in R^d, and it equals the display"
        evidence: "Section 4.1: 'Solving this quadratic minimization problem yields the unique oracle coefficients given in Theorem 4'"
      - choice: "the design"
        reading: "Z_i iid Bernoulli(r) with r in (0, 1)"
        evidence: "Section 4 'specializes it to linear adjustment in Bernoulli randomization', and r_1, r_0 are Bernoulli's probabilities"
  - label: "Section 4.1 (retention probabilities)"
    kind: "result"
    source: "own"
    statement: |
      Under unit-level splitting in \Cref{def:unit_splitting}, a unit is retained for
      direct-effect estimation only if neither the unit nor any of its in-neighbors is assigned to
      the evaluation fold, giving probability $(1-K^{-1})^{n_i+1}$. For indirect-effect
      estimation, the corresponding probability is of order $(1-K^{-1})^{\tilde n_i+1}$ under
      second-order neighborhood exclusion, where $\tilde n_i=\sum_{j=1}^n\tilde A_{ij}$ denotes the
      second-order degree of unit $i$.
    inherits: ["Algorithm 1"]
    depends_on: ["Definition 1", "Algorithm 1"]
    readings: []
  - label: "Assumption 7"
    kind: "assumption"
    source: "own"
    statement: |
      There exists a constant $\epsilon\in(0,1)$ such that $\pr(i\in\mathcal T_{*,k})\ge\epsilon$
      for every fold $k$ and every unit $i$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 8"
    kind: "assumption"
    source: "own"
    statement: |
      The entries of $\bm X$ are uniformly bounded, $\lambda_{\max}(\bm X^\top\bm X)=O(n)$, and:
      (dir) $\bm X^\top \bm X$ is nonsingular and
      $\max_i \|(\bm X^\top\bm X)^{-1}\bm X_i\|_2=O(\sqrt d/n)$; (ind)
      $\bm X^\top \bm A \bm A^\top \bm X$ is nonsingular and
      $\max_i\|(\bm X^\top\bm A\bm A^\top\bm X)^{-1}\bm X_i\|_2=O\{\sqrt d/(n^3\rho_n^2)\}$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Theorem 5"
    kind: "result"
    source: "own"
    statement: |
      Consider the linear functions $\hat f_{*,[k]}(\bm X_i)=\bm X_i^{\top}\hat\bb_{*,[k]}^{\textup V}$
      under the unit-level independent splitting in Definition 1. For the direct effect, under
      Assumptions 1--3, 5, 6(dir), 7, and 8(dir), Assumption 4 holds if
      $d (1+n\rho_n)^2 K^2(\log K)^2/n\to0$. For the indirect effect, under Assumptions 1--3, 5,
      6(ind), 7, and 8(ind), Assumption 4 holds if $d (1+n\tilde\rho_n)^2 K^2(\log K)^2/n\to0$.
    inherits: []
    depends_on: ["Assumption 4", "Assumption 7", "Assumption 8"]
    readings: []
  - label: "Section 4.2 (CI-length-optimal coefficients)"
    kind: "result"
    source: "own"
    statement: |
      For the direct effect, define
      $\bb_\dir^{\ora\textup{-CI}}= \argmin_{\bm \beta} \E\{\hat V^{\mathrm{LR}}_{\den,\dir}(\bm\beta)\}$,
      with a unique minimizer
      $\bb_\dir^{\ora\textup{-CI}} = (\bm X^{\top}\bm X)^{-1}\sum_{i=1}^n \E[\{(r_0/r_1)Z_i+(r_1/r_0)(1-Z_i)\}\bm X_iY_i]$.
      ... If $\bm X^\top\bm A\bm A^\top\bm X$ is nonsingular, the unique minimizer of $Q_n(\bb)$ is
      $\bb_\ind^{\ora\textup{-CI}}=(\bm X^\top\bm A\bm A^\top\bm X)^{-1}\sum_{i=1}^n\sum_{j=1}^n n_{ij}\bm X_j\E(Y_i)$,
      where $n_{ij}=\sum_{k=1}^nA_{ik}A_{jk}$.
    inherits: []
    depends_on: []
    readings:
      - choice: "the design in Section 4"
        reading: "Bernoulli randomization with r_1 = r, r_0 = 1 - r"
        evidence: "the opening of Section 4"
      - choice: "definition used"
        reading: "V_hat_{dense,dir}^LR(bb) = n^{-2} sum_i (Y_i - X_i^T bb)^2 (Z_i / r_1^2 + (1 - Z_i)/r_0^2)"
        evidence: "Section 4 defines it before the result"
      - choice: "definition used"
        reading: "Q_n(bb) = n^{-2}(r_1 r_0)^{-1} E{Y~(bb)}^T A A^T E{Y~(bb)}, Y~_i(bb) = Y_i - X_i^T bb"
        evidence: "Section 4 defines it before the result"
      - choice: "the hypothesis for the direct-effect minimizer"
        reading: "X^T X nonsingular"
        evidence: "the display inverts X^T X"
  - label: "Theorem 6"
    kind: "result"
    source: "own"
    statement: |
      Consider the linear functions $\hat f_{*,[k]}(\bm X_i)=\bm X_i^{\top}\hat\bb_{*,[k]}^{\textup{CI}}$
      under the unit-level independent splitting in Definition 1. For $*\in\{\dir,\ind\}$, under
      Assumptions 1--3, 5, 6($*$), 7, and 8($*$), Assumption 4 holds if $dK^2(\log K)^2/n\to0$.
    inherits: []
    depends_on: ["Assumption 4", "Assumption 7", "Assumption 8"]
    readings: []
  - label: "Theorem 7"
    kind: "result"
    source: "own"
    statement: |
      Suppose that $K$ is fixed and that Assumptions 1, 2, and S1 in the Supplementary Material,
      together with the $*=\gate$ version of Assumption 4, hold. Then,
      $\var(\hat\tau_{\gate}^{\ora})=O(M^{-1})$ and
      $(\hat\tau_{\gate}^{\adj}-\tau_{\gate})/\sqrt{\var(\hat\tau_{\gate}^{\ora})}\xrightarrow d\mathcal N(0,1)$.
      For $\alpha\in(0,1)$, define $\mathrm{CI}_{\gate}=[\hat\tau_{\gate}^{\adj}\pm z_{1-\alpha/2}(\hat V_{\gate}^{\adj})_+^{1/2}]$.
      If $\liminf_{n\to\infty}\mathcal R_n^{\ora}\ge0$, then
      $\liminf_{n\to\infty}\pr(\tau_{\gate}\in\mathrm{CI}_{\gate})\ge1-\alpha$, and if
      $\mathcal R_n^{\ora}\to0$, then $\pr(\tau_{\gate}\in\mathrm{CI}_{\gate})\to1-\alpha$.
      Under partial interference within the clusters, the nonnegativity condition holds
      automatically.
    inherits: []
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 4"]
    readings: []
symbols:
  - name: "A_ij"
    meaning: "1 when j's treatment may affect i (an edge from j to i), A_ii = 0; N_{i,in} = {j : A_ij = 1}, N_{i,out} = {j : A_ji = 1}, n_i = |N_{i,in}|"
  - name: "tilde A_ij, tilde N_i"
    meaning: "for i != j, 1(M_i and M_j intersect); tilde A_ii = 0; tilde N_i = {j : tilde A_ij = 1}, the second-order neighborhood, which excludes i"
  - name: "O_{*,i}"
    meaning: "the units whose assignments determine omega_{*,i}: {i} for dir, N_{i,in} for ind, M_i for gate; O_{*,I_k} is their union over i in I_k"
  - name: "r_1, r_0"
    meaning: "r and 1 - r, the Bernoulli treatment and control probabilities (Section 3.4)"
```

## Findings

### F1. Section 3.2, choice of `K`: the bound `C/(C+1)` fails for edgeless graphs with `C < 1` (remark)

The text says that under Assumption 3(iv) (`max_i n_i ≤ C nρ_n`), taking
`K = max{2, ⌈(C+1)(1+nρ_n)⌉}` "ensures that the expected fraction of units excluded from each
training set is at most `C/(C+1)`". Under unit-level splitting the expected excluded fraction
for the direct effect is `n⁻¹ ∑_j {1 − (1 − 1/K)^{n_j+1}}` (`E_excluded_fraction_dir`).
Bernoulli's inequality bounds each term by `(n_j + 1)/K ≤ (C nρ_n + 1)/((C+1)(1+nρ_n))`, and
this is at most `C/(C+1)` exactly when `C ≥ 1`.

Assumption 3(iv) forces `C ≥ 1` whenever the graph has an edge: `ρ_n = m/n²`, so `nρ_n = m/n`
is the average in-degree, and the maximum in-degree is at least the average
(`one_le_of_inDeg_le_avg`). So for every graph with an edge the printed claim holds with no
condition on `C` (`excluded_fraction_le_of_edge`). It fails only for the edgeless graph, where
`nρ_n = 0` and (iv) holds for every `C > 0`: with `C = 1/2` the rule gives `K = 2` and the
fraction is `1/2 > 1/3 = C/(C+1)`, for every number of units
(`excluded_fraction_counterexample`, and `test_choice_of_K_counterexample_and_repair`, which
also checks that `C < 1` is incompatible with a graph that has an edge). The general repair,
`excluded_fraction_le`, assumes `C ≥ 1`, any `d ≥ 0` with `n_j ≤ C d`, and `(C+1)(1+d) ≤ K`.

Severity `remark`. The failure is confined to a degenerate case no reader of a network paper has
in mind (no interference at all), and the notation paragraph makes `C` a generic constant, so
`max(C, 1)` is allowed anyway. The verdict stays `corrected` because the printed sentence is
literally false for edgeless graphs with `C < 1`, and README requires a severity other than
`none` for `corrected`; `remark` is the lowest it allows. Verified in Lean and by hand.

### F2. Section 2.3: an evaluation unit is in its own indirect-effect minimal exclusion set only if it has an in-neighbor (remark)

The text says the minimal exclusion set "is the evaluation units and all their second-order
neighbors except pure out-neighbors". For the indirect effect, `O_{ind,i} = N_{i,in}`, so unit
`i` itself lies in `E^min` (meaning `M_i ∩ O_{ind,i} ≠ ∅`) exactly when `N_{i,in}` is nonempty
(`not_disjoint_ind_self_iff`). An evaluation unit with no in-neighbors has a zero weight and is
not in its own minimal set. This changes nothing, because training sets are subsets of `I_k^c`
and never contain evaluation units; Algorithm 1 removes them anyway. The characterization for
`j ≠ i` is exact (`not_disjoint_ind_iff`). Verified in Lean. Severity remark.

### F3. Section 4.1: the indirect-effect retention probability is exact (remark)

The text says the probability that a unit is retained for indirect-effect training is "of
order" `(1 − 1/K)^{ñ_i+1}`. With Algorithm 1's exclusion set
`∪_{i ∈ I_k}({i} ∪ Ñ_i)` and second-order neighborhoods symmetric in `i` and `j`
(`mem_secondNbhd_comm`), unit `j` is retained exactly when neither `j` nor any of its `ñ_j`
second-order neighbors falls in the evaluation fold, so the probability equals
`(1 − 1/K)^{ñ_j+1}` (`retention_ind`). The direct-effect probability `(1 − 1/K)^{n_j+1}` is
also exact (`retention_dir`). Both are checked by enumeration in the mirror test
(`test_retention`). Severity remark.

### F4. Section 2.2: standard cross-fitting is biased under interference (confirmed)

The paper says out-of-sample prediction "no longer guarantees unbiasedness". Two units, unit 0
affecting unit 1 (`N_{1,in} = {0}`), `Y_0 ≡ 0`, `Y_1 = Z_0`, Bernoulli(1/2), a fixed split with
each unit its own fold, standard training sets `I_k^c`, and the fit "sum of training outcomes":
the direct-effect estimator has expectation `τ_dir − 1/2`. Verified in Lean
(`Counterexample.standard_crossfit_biased`, which also checks Assumption 1 and that the fit uses
only training data) and in the mirror test (`test_lean_counterexample_bias`, and
`test_standard_crossfit_biased` on a five-unit network, where all three estimands are biased).
No error; this confirms the claim.

### F5. Theorems 1 and 4: proved as printed; what the proofs use (remark)

Theorem 1 needs only Assumption 1, Assumption 2, and that `f̂_{*,[k]}` is a function of the
training units' outcomes and the assignments in `M_{T_{*,k}}` (the paper's "fit using only
training data"; our `UsesTrainingData`). The proof: `E(ω_{*,i}) = 0`, the HT part is unbiased
(`ht_unbiased`), and `E{ω_{*,i} f̂(X_i)} = E(ω_{*,i}) E{f̂(X_i)} = 0` by Assumption 2(i), since
`ω_{*,i}` reads `O_{*,i}` and `f̂` reads `M_{T_{*,k}}` through outcomes satisfying Assumption 1.
Theorem 4's display follows because, under Bernoulli randomization and Assumption 1,
`E(ω_{*,i} ω_{*,j} Y_i) = 0` whenever `M_i` and `O_{*,j}` are disjoint
(`E_omega_omega_y_eq_zero`), which kills every `j` outside `{i}` and the `A` (respectively `Ã`)
pattern; and `E(ω_{*,i} ω_{*,j}) = (r₁r₀)⁻¹ 1{i = j}` for `dir` and `(r₁r₀)⁻¹ (AAᵀ)_{ij}` for
`ind` (`gamma_dir`, `gamma_ind`). Theorem 4 states only Assumption 1, but `r₁, r₀` and the
second-moment formulas presuppose the Bernoulli design that opens Section 4; we read it so. No
error.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 1 | `UsesTrainingData`: `f̂_{*,[k]}` depends on `z` only through the training outcomes and `Z_{M_{T_{*,k}}}` | the paper's "fitted using only data from `T_{*,k}`"; makes `f̂` a function of the block Assumption 2(i) speaks about | the paper's reading, made explicit |
| Theorem 1 | `UsesTrainingData` lets `f̂_{*,[k]}` depend on the whole split `s`, not only on `T_{*,k}` | the paper allows covariates of any unit, and Assumption 2 is conditional on the split | slightly more permissive than the text (a generalization); harmless because the split is independent of `Z` |
| Theorem 1 | the split law `Q` is independent of `Z` (`jointE Q D` is the product expectation) | Section 2.2's "sample split independent of `Z`" | stated elsewhere (Section 2.2) |
| Theorem 1 | Assumption 2(i) only for splits of positive probability | conditioning on a null split is undefined | not a restriction |
| Theorem 1 | finite design: `Z` takes finitely many values (a `FiniteDesign`) | the setting of the paper, `Z ∈ {0,1}ⁿ` | not a restriction |
| Theorem 1 | `T_{*,k} ⊆ I_k^c` not required | not used by the proof | a generalization |
| Definitions 1 and 2 and every result about them | `NeZero K` in place of `K ≥ 2` | only `K ≠ 0` is needed for uniform labels | a generalization |
| Algorithm 1, Section 3.2 (cluster), Section 4.1, Theorem 4, Section 4.2 (direct effect) | Bernoulli randomization with a common `r ∈ (0, 1)` | the paper's Example 1 and Section 4 | stated elsewhere (Algorithm 1 text, Section 4 opening); Theorem 4 is printed "Under Assumptions 1" with no design named |
| Section 4.2 (indirect effect) | any assignment law `D`; `r ∈ (0, 1)` enters only as the constant in `Q_n` | `Q_n` depends on `D` only through `E(Yᵢ)` | a generalization of the paper's Bernoulli setting |
| Theorem 4, Section 4.2 | `U` nonempty | `n⁻²` must be positive for the quadratic to have a unique minimizer | regularity the paper presupposes |
| Section 4.2, direct effect | `XᵀX` nonsingular | the display inverts it | implied by the display (reading in the outline) |
| Section 3.2 (choice of K), `excluded_fraction_le` | `C ≥ 1` | the claim is false for `C < 1` on edgeless graphs (F1) | stronger than the paper's; recorded as `corrected` |
| Section 3.2 (choice of K), `excluded_fraction_le` | `K ≥ (C+1)(1+d)` as a real inequality, with any `d ≥ 0` and `n_j ≤ C d` | replaces the ceiling and `max{2, ·}`, which only enlarge `K` | weaker than the paper's (a generalization) |
| Section 3.2 (choice of K), `excluded_fraction_le_of_edge` | the graph has an edge; `d` is the average in-degree | excludes the degenerate case of F1; `C ≥ 1` then follows | the paper's setting minus the edgeless graph |
| Section 4.1 | unit-level splitting (Definition 1), evaluation fold `k` fixed | the probability is for one fold | the paper's setting |

## What is formalized

All files are in `ExperimentLib/Papers/YuZhaoLiu/`; `Paper.lean` tags them.

- `Setting.lean`: networks as `InNbhd` (in-neighborhoods), `M_i`, out- and second-order
  neighborhoods, the weights `ω_{*,i}` of eq. (2) for `dir`, `ind` and `gate`, the estimands
  `τ_*`, the HT estimator, positivity, Assumption 2 (`Assumption2`, with `IndepBlocks` as
  factorization for block-reading functions), `UsesTrainingData`, the cross-fitted estimator
  `adjEst`, and the two splitting laws (`unitSplit`, Definition 1; `clusterSplit`,
  Definition 2).
- `Unbiased.lean`: Theorem 1 (`adjEst_unbiased`), with `ht_unbiased` and `E_omega_eq_zero`.
- `Exclusion.lean`: Section 2.3 (minimal exclusion sets, `nonoverlap_iff` and the three
  characterizations) and Algorithm 1 (non-overlap, Bernoulli independence and positivity,
  Assumption 2, unbiasedness).
- `Splitting.lean`: cluster splitting under partial interference, retention probabilities
  (Section 4.1), the expected excluded fraction and the choice of `K` (F1), including the lemma
  that Assumption 3(iv) forces `C ≥ 1` for a graph with an edge.
- `Counterexample.lean`: standard cross-fitting is biased (F4).
- `LinearAdjust.lean`: Theorem 4 for `dir` and `ind`: the displayed coefficient minimizes
  `Var{τ̂*^LR(β)}` over `β ∈ ℝᵈ`, uniquely, and `Var{τ̂*^LR(β*)} ≤ Var(τ̂*)`
  (`theorem_4_dir`, `theorem_4_ind`).
- `CILength.lean`: Section 4.2, the CI-length-optimal coefficients for `dir` (minimizer of
  `E V̂_dense,dir^LR`) and `ind` (minimizer of `Q_n`), with uniqueness.

## What is not formalized, and why

- **Theorems 2, 5 and 6 and Corollary 1** (asymptotic normality, stability of the
  linear-adjustment coefficients, Wald coverage): not attempted. Their statements are in the main
  text, but the paper's proofs are in the unavailable Supplementary Material, so there is no
  printed proof to follow, and the routes need ingredients that upstream has only in part (table
  below). Corollary 1(ii) also uses `Δ_dense,dir`, defined only in the supplement.
- **Theorem 3** (variance estimators): its bias terms `Δ_AS,*` and `Δ_dense,dir` are defined only
  in the supplement (Lemma S2), so the statement cannot be written down faithfully.
- **Theorem 7** (GATE under cluster randomization): it assumes Assumption S1, stated only in the
  supplement, and uses the cluster-expanded graph defined there (Section S1).
- **Assumptions 3 to 8**: used only by the asymptotic results. Assumption 3(iv) enters the
  Section 3.2 choice of `K` as the hypothesis `n_j ≤ C d`; the nonsingularity parts of Assumption
  8 are Theorem 4's hypotheses; Assumption 7's ingredient, the retention probability, is Section
  4.1.
- **The Section 5 construction**: that treating clusters as units and excluding second-order
  cluster neighborhoods satisfies Assumption 2 under Bernoulli cluster randomization (the finite
  unbiasedness behind Theorem 7). The cluster-expanded graph it uses is defined only in the
  supplement.
- **The `ind` and `gate` versions of the choice of `K`** ("the same argument applies to
  second-order neighborhood exclusion ... with `nρ_n` replaced by `nρ̃_n`"): only the direct
  effect is in Lean. The proof would be the same, from `retention_ind`.
- **The Section 4.2 claims beyond the two minimizers**: `E V̂_dense,ind^LR = Q_n + O(ρ_n)`,
  `Var τ̂_ind^LR = Q_n + O(ρ_n)` (both cited to Lu et al. 2026), the lower bound
  `Q_n(β*) ≳ nρ_n²` under a signal condition, and the fold-wise estimators of the coefficients.
  The part `Q_n(β) ≥ Q_n(β*)` is `ci_optimal_ind`.
- **The Section 4.1 claims about `β̂^V_{*,[k]}`**: that it reads only training outcomes and
  `Z_{M_T}` (so Theorem 1 applies to the estimators of Theorems 5 and 6), and that it is unbiased
  for `β^{ora-V}`. The re-derivation reviewer checked both by hand; not formalized.

Ingredients for the asymptotic results, from the searches logged in
`~/data/experiment-lib/logs/upstream-search/2026-12-16-yu-zhao-liu.txt` (third run, terms
`Slutsky`, `McDiarmid|bounded.?differences?`, `dependency.?graph`, `growing.?degree`,
`Wald.?interval|confidence.?interval`, `variance.?estimat\w*`, `conservative`) and the
reviewer's log `2026-12-16-yu-zhao-liu-review.txt`:

| Result | Ingredient | Verdict | Evidence |
|---|---|---|---|
| Theorem 2 | CLT for sums over a dependency graph whose degree grows with `n` | present | `design_cdf_clt_of_depGraph_growing` (`Statistics/DesignBased/GrowingDegreeCLT.lean`), `bernDepGraph` (`Statistics/DesignBased/BernoulliDepGraph.lean`) |
| Theorem 2 | variance of a sum over a dependency graph | present | `Var_sum_le_sum_card_mul_Var` (`Statistics/DesignBased/DependencyVariance.lean`) |
| Theorem 2 | the cross-fitted remainder `n⁻¹ ∑ ω_i (f̂ − f*)` is negligible under Assumption 4 | absent | terms `cross.?fit`, `sample.?split`; nothing treats fitted functions on network folds |
| Theorem 3 | consistency of design-based variance estimators | partial | Causalean `ExposureMappingInterference/Variance/Conservative.lean` (Aronow and Samii 2017) and `Papers/AronowSamii`: exposure-mapping estimators; the `Δ` terms here are supplement-only |
| Corollary 1 | Slutsky step from a CLT and a consistent variance estimator to coverage | present | Causalean `Experimentation/DesignBased/Slutsky.lean` (CDF-level, design-based) |
| Theorems 5 and 6 | concentration of the fold-wise coefficients uniformly over folds | partial | PaperLib `Probability/Concentration/BoundedDifferences.lean` (McDiarmid on product spaces); nothing for the fold-wise regression coefficients |
| Theorem 6 | `E V̂_dense,ind^LR = Q_n + O(ρ_n)` | absent | the statement is cited to Lu et al. (2026), summarized only in the supplement |
| Theorem 7 | cluster randomization design | present | Causalean `DesignBased/Designs/ClusterRandomization.lean`; Assumption S1 is supplement-only |

## Upstream search

Searches with `scripts/find-upstream.py -s yu-zhao-liu`, logged to
`~/data/experiment-lib/logs/upstream-search/2026-12-16-yu-zhao-liu.txt` (three runs: terms
`disjoint`, `depends only`, `independent`, `prodDesign`; then `cross.?fit\w*`, `Horvitz`,
`neighbou?rhood.?interference`, `exclusion`, `regression.?adjust\w*`,
`optimal.?(coefficient|adjustment)`, `Bernoulli.?inequality`, a regex for "completing the square",
`Lin.?2013|lin2013`, `Lu.?Zhao|Chernozhukov`, `sample.?split\w*`; then the asymptotic terms
listed under "What is not formalized"). The re-derivation reviewer's searches are in
`2026-12-16-yu-zhao-liu-review.txt` in the same directory.

| Ingredient | Verdict | Evidence |
|---|---|---|
| finite designs, expectation, variance | present | Causalean `FiniteDesign` (`vendor/Causalean`, `DesignBased`) |
| product designs and independence of coordinates | present | Causalean `prodDesign`, `FiniteDesign.E_prod_prod`; ExperimentLib `E_mul_of_disjoint` (`Statistics/DesignBased/Locality.lean`) |
| Bernoulli design and its marginals | present | `bernoulliDesign`, `bernUniform`, `bernUniform_E_eval` (`Statistics/DesignBased/Designs.lean`) |
| Bernoulli product moments, `E(ψ_i ψ_j)` | partial | Causalean `DesignBased/Designs/BernoulliMoments.lean` (`bernoulliDesign_E_prod`) and ExperimentLib `Statistics/DesignBased/CenteredCoins.lean` give products of centered coins; `E_dirTerm_mul_dirTerm` is a two-line own proof for the scaled weights |
| neighborhood interference | present | `InNbhd`, `NIA` (`Core/Model/NeighborhoodInterference.lean`) |
| Horvitz–Thompson unbiasedness under interference | partial | Causalean `Experimentation/UnknownInterference/Unbiased.lean` (`htEst_unbiased`): Bernoulli designs, direct effect only; it lacks `τ_ind`, `τ_gate`, a general design, and the cross-fitted residual. Causalean `DesignBased/HT/Unbiased.lean` (`E_htEffect`) is for exposure-indexed estimands `ȳ(d_k) − ȳ(d_l)`, not the conditional-mean contrasts here. So `ht_unbiased` is own |
| variance of a sum as a double covariance sum | partial | `Var_sum_eq_sum_Cov` (`Statistics/DesignBased/DependencyVariance.lean`); `var_lrEst` also expands the linear term in `β`, so it is own |
| cross-fitting unbiasedness with dependent folds | partial | PaperLib `Statistics/Asymptotic/CrossFitSample.lean` and `Semiparametric/InfluenceFunction/NeymanOrthogonality.lean`, Causalean `Stat/EmpiricalProcess/CrossFitRate.lean`: i.i.d. samples, out-of-fold sigma-algebras, rates; none treats a design-based estimator whose folds interact through a network |
| regression adjustment, optimal coefficients | partial | PaperLib `Statistics/Causal/RegressionAdjustment.lean` (population limits for complete randomization), ExperimentLib `Statistics/Regression/ControlVariate.lean` (one scalar coefficient) |
| unique minimizer of a quadratic in a vector | partial | PaperLib `Matrix.unique_isMinOn_weightedLeastSquaresObj_of_isUnit` (`LinearAlgebra/Matrix/WeightedLeastSquares.lean`): the unique minimizer of a weighted sum of squared residuals `∑ᵢ wᵢ (A i − (G B) i)²` over a matrix `G` when the weighted Gram matrix is invertible. Our quadratics have that form only after a reduction: write the linear term as `b = Xᵀv`, divide `v` by the weights (and for `ind` substitute `AᵀX`), and translate `IsMinOn` over row matrices and the pseudo-inverse formula back to `M⁻¹ b`. We kept the own `quad_min` (about 40 lines, completing the square) because that reduction, done four times, costs more than the direct proof and would add a PaperLib import to the paper's files for one lemma |
| Bernoulli's inequality | present | Mathlib `one_add_mul_le_pow` (used in `excluded_fraction_le`) |
| asymptotic ingredients | see the table under "What is not formalized" | |

## Statement grades

```yaml
- alias: assumption_1
  label: "Assumption 1"
  grade: matched
  back_translation: |
    For a network given by in-neighborhoods N_i (no unit in its own, A_ij = 1 iff j in N_i) and
    outcomes y_i : {0,1}^U -> R: for every unit i and all assignments z, z', if z_i = z'_i and
    z_j = z'_j for every j in N_i, then y_i(z) = y_i(z'). With M_i = {i} union N_i this is the
    paper's: Y_i(z) = Y_i(z') whenever z_{M_i} = z'_{M_i}.
- alias: assumption_2
  label: "Assumption 2"
  grade: matched
  back_translation: |
    Given a finite assignment law D on {0,1}^U, a split law Q on U -> Fin K independent of Z, and
    training sets T(s,k) that may depend on the split: (i) for every split s of positive Q-mass and
    every fold k, E_D[F G] = E_D[F] E_D[G] for all real F reading only Z_{O_{*,I_k(s)}} and all real G
    reading only Z_{M_{T(s,k)}}, where I_k(s) = {i : s_i = k}, O_{dir,i} = {i}, O_{ind,i} = N_i,
    O_{gate,i} = M_i, O_{*,I_k} is the union over i in I_k, and M_T is the union of the M_j over j
    in T; (ii) positivity of the denominators of the weights: for dir, P(Z_i = 1) and P(Z_i = 0) > 0
    for every i; for ind, the same for every in-neighbor j of every i; for gate, P(Z_{M_i} = 1) and
    P(Z_{M_i} = 0) > 0 for every i. This is the paper's conditional independence given the split (the
    conditional law of Z given s is D) and its positivity. T is not required to lie in the
    complement of I_k, which only weakens the hypothesis.
- alias: theorem_1
  label: "Theorem 1"
  grade: matched
  back_translation: |
    For any finite assignment law D, split law Q on U -> Fin K, training sets T(s,k), fitted
    functions f(s,k,z)(.) and covariates x, if y satisfies neighborhood interference, Assumption 2
    holds for the estimand * in {dir, ind, gate}, and f uses only training data (f(s,k,z) depends
    on z only through the outcomes y_i(z), i in T(s,k), and z on M_{T(s,k)}), then
    E_{s~Q} E_{z~D}[ n^-1 sum_k sum_{i in I_k(s)} omega_{*,i}(z) (y_i(z) - f(s,k,z)(x_i)) ] = tau_*,
    where tau_dir = n^-1 sum_i {E(Y_i | Z_i=1) - E(Y_i | Z_i=0)}, tau_ind = n^-1 sum_i sum_j A_ij
    {E(Y_i | Z_j=1) - E(Y_i | Z_j=0)}, tau_gate = n^-1 sum_i {y_i(1) - y_i(0)}, and omega are the
    Horvitz-Thompson weights of eq. (2). This is the paper's Theorem 1 with the standing
    assumption that the split is independent of Z and the paper's reading of "fit using only the
    training data".
- alias: theorem_1_ht
  label: "Theorem 1"
  grade: side result
  back_translation: |
    Under neighborhood interference and positivity for *, n^-1 sum_i E_D[omega_{*,i} y_i] = tau_*.
    The Horvitz-Thompson estimator is unbiased (the sum form of the paper's sentence after eq. (2),
    which asserts the per-unit identity); a step of Theorem 1, not the theorem.
- alias: theorem_1_weights
  label: "Theorem 1"
  grade: side result
  back_translation: |
    Under positivity for *, E_D[omega_{*,i}] = 0 for every unit i. The paper's "because
    E(omega_{*,i}) = 0" (Section 2.2); a step of Theorem 1.
- alias: standard_crossfit_biased
  label: "Section 2.2 (standard cross-fitting under interference)"
  grade: matched
  back_translation: |
    There is an instance with two units, N_1 = {0}, N_0 = {}, y_0 = 0, y_1(z) = z_0, Bernoulli(1/2)
    assignment, the fixed split I_0 = {0}, I_1 = {1}, standard training sets T_k = I_k^c, and the
    fit f_k = sum of the training outcomes (a function of training outcomes only), such that the
    outcomes satisfy neighborhood interference, f uses only training data, and the cross-fitted
    direct-effect estimator has expectation tau_dir - 1/2 (tau_dir = 0 here). This exhibits the
    paper's qualitative claim that out-of-sample prediction alone does not guarantee unbiasedness
    under neighborhood interference; the instance is the note's own, the paper gives none.
- alias: sec_2_3_iff
  label: "Section 2.3 (minimal exclusion sets)"
  grade: matched
  back_translation: |
    For any estimand *, split s, fold k and set T of units: M_T ∩ O_{*,I_k} = {} iff no j in T has
    M_j ∩ O_{*,i} != {} for some i in I_k, i.e. iff T is disjoint from the minimal exclusion set
    E^min_{*,k} = {j : M_j ∩ O_{*,i} != {} for some i in I_k}. The paper's equivalence (eq.
    nonoverlap).
- alias: sec_2_3_superset
  label: "Section 2.3 (minimal exclusion sets)"
  grade: matched
  back_translation: |
    If E contains E^min_{*,k} and T is disjoint from E, then M_T ∩ O_{*,I_k} = {}. The paper's "any
    superset is also sufficient".
- alias: sec_2_3_dir
  label: "Section 2.3 (minimal exclusion sets)"
  grade: matched
  back_translation: |
    For units i, j: M_j ∩ {i} != {} iff j = i or j is an out-neighbor of i (i in N_j). With E^min
    a union over i in I_k, the direct-effect minimal exclusion set is the evaluation units together
    with their first-order out-neighbors, as printed.
- alias: sec_2_3_gate
  label: "Section 2.3 (minimal exclusion sets)"
  grade: matched
  back_translation: |
    For units i, j: M_j ∩ M_i != {} iff j = i or j is a second-order neighbor of i (j != i and
    M_i ∩ M_j != {}). So the GATE minimal exclusion set is the evaluation units together with their
    second-order neighbors, as printed.
- alias: sec_2_3_ind
  label: "Section 2.3 (minimal exclusion sets)"
  grade: matched
  back_translation: |
    For units i != j: M_j ∩ N_i != {} iff j is a second-order neighbor of i and not a pure
    out-neighbor of i, where "j is a pure out-neighbor of i" means i in N_j, j not in N_i, and N_i ∩
    N_j = {}. So, for units other than the evaluation unit itself, the indirect-effect minimal
    exclusion set is the second-order neighbors except pure out-neighbors, as printed under the
    outline's reading of "pure out-neighbor" (the paper does not define the term).
- alias: sec_2_3_ind_self
  label: "Section 2.3 (minimal exclusion sets)"
  grade: side result
  back_translation: |
    For a unit i: M_i ∩ N_i != {} iff N_i is nonempty. An evaluation unit lies in its own
    indirect-effect minimal exclusion set only if it has an in-neighbor. A refinement beside the
    printed "the evaluation units and ...", harmless since training sets exclude evaluation units
    (finding F2).
- alias: algorithm_1_nonoverlap
  label: "Algorithm 1"
  grade: matched
  back_translation: |
    With E_{dir,k} = union over i in I_k of ({i} ∪ out-neighbors of i), E_{ind,k} = E_{gate,k} =
    union over i in I_k of ({i} ∪ second-order neighbors of i), and T_{*,k} = U \ E_{*,k}: for every
    estimand, split and fold, M_{T_{*,k}} ∩ O_{*,I_k} = {}. The paper's "Algorithm 1 enforces the
    non-overlap condition".
- alias: algorithm_1_indep
  label: "Algorithm 1"
  grade: matched
  back_translation: |
    Under Bernoulli(r) randomization (Z_i iid, r in (0, 1)), for disjoint sets S, T of units,
    E[F G] = E[F] E[G] for all F reading only Z_S and G reading only Z_T, i.e. Z_S and Z_T are
    independent. The paper's "disjoint subvectors of Z are independent".
- alias: algorithm_1_positivity
  label: "Algorithm 1"
  grade: matched
  back_translation: |
    Under Bernoulli(r) with r in (0, 1), positivity (Assumption 2(ii)) holds for each of dir, ind,
    gate: P(Z_i = 1), P(Z_i = 0) > 0, and P(Z_{M_i} = 1), P(Z_{M_i} = 0) > 0. The paper's "positivity
    holds automatically".
- alias: algorithm_1_assumption_2
  label: "Algorithm 1"
  grade: matched
  back_translation: |
    Under Bernoulli(r), r in (0, 1), for any split law Q and training sets T(s,k) such that, for
    every s of positive Q-mass and every k, M_{T(s,k)} ∩ O_{*,I_k(s)} = {}, Assumption 2 holds.
    The paper's "non-overlap is sufficient for Assumption 2".
- alias: algorithm_1_unbiased
  label: "Algorithm 1"
  grade: matched
  back_translation: |
    Under neighborhood interference and Bernoulli(r), r in (0, 1), for every split law Q independent
    of Z and every fitting rule that uses only the training data of Algorithm 1 (T = U \ E_{*,k}),
    the cross-fitted estimator has expectation tau_*, for each * in {dir, ind, gate}. The paper's
    "unbiased for any sample split generated independently of Z".
- alias: definition_1
  label: "Definition 1"
  grade: matched
  back_translation: |
    The law on U -> Fin K under which the fold labels of the units are independent and uniform on
    Fin K (each fold with probability 1/K). The paper's unit-level independent random splitting; the
    Lean definition needs only K != 0 where the paper has K >= 2, and folds may be empty in both.
- alias: definition_2
  label: "Definition 2"
  grade: matched
  back_translation: |
    Given a map c : U -> C (the partition of units into clusters, fixed before splitting) and
    K != 0: draw sigma : C -> Fin K with independent uniform coordinates, and give every unit i the
    label sigma(c i). So each cluster independently gets a uniform fold and all its units share it.
    The paper's cluster-level independent random splitting.
- alias: sec_3_2_cluster_nonoverlap
  label: "Section 3.2 (cluster-level splitting under partial interference)"
  grade: matched
  back_translation: |
    If every in-neighbor of every unit lies in the unit's cluster (partial interference) and the
    split is constant on clusters (s_i = sigma(c i)), then for standard cross-fitting T_k = U \ I_k
    and every estimand *, M_{T_k} ∩ O_{*,I_k} = {} for every fold k: no neighborhood exclusion is
    needed.
- alias: sec_3_2_cluster_assumption_2
  label: "Section 3.2 (cluster-level splitting under partial interference)"
  grade: matched
  back_translation: |
    Under partial interference with respect to the clusters c, Bernoulli(r) with r in (0, 1), the
    split law "cluster-level independent random splitting on c" and standard training sets
    T(s,k) = U \ I_k(s): Assumption 2 holds for every estimand. (Every split of positive mass is
    constant on clusters, so the previous result applies.)
- alias: sec_3_2_cluster_unbiased
  label: "Section 3.2 (cluster-level splitting under partial interference)"
  grade: matched
  back_translation: |
    Under neighborhood interference, partial interference with respect to c, Bernoulli(r) and
    cluster-level splitting on c, standard cross-fitting with any fit using only the training data
    has expectation tau_*, for each estimand. The paper's "no neighborhood exclusion is required".
- alias: sec_3_2_choice_of_K_counterexample
  label: "Section 3.2 (choice of K)"
  grade: counterexample
  back_translation: |
    For every number of units n + 1, the edgeless graph has average in-degree n rho_n = 0, so the
    in-degree bound n_j <= C n rho_n holds with C = 1/2; the rule K = max{2, ceil((C+1)(1+n rho_n))}
    equals 2, and under unit-level splitting the expected fraction of units excluded from the
    direct-effect training set for fold 0 is 1/2, which exceeds C/(C+1) = 1/3. So the printed claim
    "K = max{2, ceil((C+1)(1+n rho_n))} ensures an expected excluded fraction at most C/(C+1)" fails
    for edgeless graphs with C < 1. (Also the arithmetic facts 1/2 / (1/2 + 1) < 1/2 and
    2 = max 2 ceil(3/2).)
- alias: sec_3_2_choice_of_K
  label: "Section 3.2 (choice of K)"
  grade: repair
  back_translation: |
    Under unit-level splitting, if C >= 1, d >= 0, every in-degree satisfies |N_j| <= C d, and
    (C+1)(1+d) <= K (as reals, K a positive integer), then for every fold k the expected fraction of
    units excluded from the direct-effect training set, E[|E_{dir,k}|/n], is at most C/(C+1). With
    d = n rho_n this is the printed claim with the extra hypothesis C >= 1; the paper's K =
    max{2, ceil((C+1)(1+n rho_n))} satisfies the inequality on K. Direct effect only (the printed
    sentence is about first-order degrees).
- alias: sec_3_2_choice_of_K_C_ge_one
  label: "Section 3.2 (choice of K)"
  grade: side result
  back_translation: |
    If some unit has an in-neighbor and every in-degree |N_j| is at most C times the average
    in-degree n^-1 sum_i |N_i| (= n rho_n), then C >= 1. So Assumption 3(iv) forces C >= 1 for any
    graph with an edge, which confines the failure of the printed claim to edgeless graphs.
- alias: sec_3_2_choice_of_K_of_edge
  label: "Section 3.2 (choice of K)"
  grade: repair
  back_translation: |
    Under unit-level splitting, if the graph has an edge, every in-degree is at most C n rho_n with
    n rho_n the average in-degree, and (C+1)(1+n rho_n) <= K, then for every fold k the expected
    fraction of units excluded from the direct-effect training set is at most C/(C+1). This is the
    printed claim for every graph with an edge, with no condition on C. Direct effect only.
- alias: theorem_4_dir
  label: "Theorem 4"
  grade: regularity
  back_translation: |
    For Bernoulli(r), r in (0, 1), at least one unit, outcomes with neighborhood interference, a
    covariate matrix X with X^T X nonsingular, let b = sum_i { X_i E(omega_{dir,i}^2 y_i) + sum_j A_ij
    X_j E(omega_{dir,i} omega_{dir,j} y_i) } and beta* = (X^T X/(r(1-r)))^-1 b. Then beta* minimizes
    beta -> Var_D{ n^-1 sum_i omega_{dir,i}(y_i - X_i^T beta) } over all beta in R^d, uniquely
    (equality of variances forces beta = beta*), and Var at beta* is at most Var(tau_hat_dir) (the
    value at beta = 0). The paper's Theorem 4 (direct part) read under the Bernoulli design that
    opens Section 4; the only addition is n >= 1.
- alias: theorem_4_ind
  label: "Theorem 4"
  grade: regularity
  back_translation: |
    Same setting, with X^T A A^T X nonsingular, b = sum_i { X_i E(omega_{ind,i}^2 y_i) + sum_j
    Atilde_ij X_j E(omega_{ind,i} omega_{ind,j} y_i) } (Atilde the second-order adjacency, zero
    diagonal) and beta* = (X^T A A^T X/(r(1-r)))^-1 b: beta* is the unique minimizer over beta of
    Var{ n^-1 sum_i omega_{ind,i}(y_i - X_i^T beta) }, and its variance is at most Var(tau_hat_ind).
    The paper's Theorem 4 (indirect part); the only addition is n >= 1.
- alias: sec_4_1_retention_dir
  label: "Section 4.1 (retention probabilities)"
  grade: matched
  back_translation: |
    Under unit-level splitting (independent uniform fold labels), for every fold k and unit j,
    P(j in T_{dir,k}) = (1 - 1/K)^{|N_j| + 1}, where T_{dir,k} = U \ E_{dir,k} is Algorithm 1's
    direct-effect training set; equivalently j is retained iff no unit of M_j is in fold k. As
    printed.
- alias: sec_4_1_retention_ind
  label: "Section 4.1 (retention probabilities)"
  grade: matched
  back_translation: |
    Under unit-level splitting, for every fold k and unit j, P(j in T_{ind,k}) = (1 - 1/K)^(ntilde_j
    + 1) exactly, where ntilde_j = |second-order neighborhood of j| and T_{ind,k} = U \ E_{ind,k}.
    The paper says "of order" this; equality is stronger, so the claim is proved (finding F3).
- alias: sec_4_2_dir
  label: "Section 4.2 (CI-length-optimal coefficients)"
  grade: regularity
  back_translation: |
    For Bernoulli(r), r in (0, 1), at least one unit and X^T X nonsingular, the function beta ->
    E[ n^-2 sum_i (y_i - X_i^T beta)^2 (Z_i/r^2 + (1-Z_i)/(1-r)^2) ] has the unique minimizer
    (X^T X)^-1 sum_i E[ {((1-r)/r) Z_i + (r/(1-r))(1-Z_i)} y_i ] X_i, i.e. with r_1 = r, r_0 = 1-r,
    the printed (r_0/r_1) Z_i + (r_1/r_0)(1-Z_i) weight. The paper's direct-effect CI-length-optimal
    coefficient; the only addition is n >= 1.
- alias: sec_4_2_ind
  label: "Section 4.2 (CI-length-optimal coefficients)"
  grade: regularity
  back_translation: |
    For any assignment law D (the paper takes Bernoulli(r)), any r in (0, 1), at least one unit and
    X^T A A^T X nonsingular, the function Q_n(beta) = n^-2 (r(1-r))^-1 m(beta)^T A A^T m(beta), with
    m(beta)_i = E_D(y_i) - X_i^T beta, has the unique minimizer (X^T A A^T X)^-1 sum_i sum_j n_ij X_j
    E_D(y_i), n_ij = sum_k A_ik A_jk. The paper's indirect-effect coefficient, proved for more
    general D; the only addition is n >= 1.
```

## Proof sketches

```yaml
- label: "Assumption 1"
  sketch: |
    Assumption 1 is the Core definition `ExperimentLib.NIA g y`: if `z i = z' i` and `z j = z' j` for
    every in-neighbor `j ∈ g.N i`, then `y i z = y i z'`. The statement is the paper's neighborhood
    interference with `M_i = {i} ∪ N_{i,in}` unfolded. Nothing is proved here; it is used by
    `ht_unbiased` (gate case), `fhat_dependsOn` and `E_omega_omega_y_eq_zero`.
- label: "Assumption 2"
  sketch: |
    Assumption 2 is the definition `Assumption2 g D Q T est`: for every split `s` with `Q.p s ≠ 0`
    and every fold `k`, `IndepBlocks D (foldSet g est s k) (nbhdUnion g (T s k))` (`E[F G] = E[F] E[G]`
    for `F` reading only `Z_{O_{*,I_k}}` and `G` only `Z_{M_{T_{*,k}}}`), together with `Positivity`
    (the weight denominators are positive; for `ind` only the in-neighbors' probabilities). Since the
    split is independent of `Z`, conditioning on it leaves the law `D`. The witness `necf_assumption2`
    shows it is satisfiable: Algorithm 1 under Bernoulli randomization satisfies it for every split law.
- label: "Theorem 1"
  sketch: |
    For a fixed split `s`, `E_adjEst` expands `τ̂^adj` as `n⁻¹ ∑ᵢ ω_{*,i} Yᵢ` minus
    `n⁻¹ ∑ᵢ ω_{*,i} f̂_{[s i]}(Xᵢ)` (`sum_fold` regroups folds into units) and applies `ht_unbiased` to the
    first part. `ht_unbiased` rewrites `E(ψⱼ Y) = E(Y|Zⱼ=1) − E(Y|Zⱼ=0)` (`E_dirTerm_mul`), which gives
    `τ_dir` and `τ_ind` definitionally, and for the GATE uses Assumption 1 to replace `Yᵢ` by `Yᵢ(1)` on
    `{Z_M = 1}` and by `Yᵢ(0)` on `{Z_M = 0}`. For the second part, `omega_dependsOn` shows `ω_{*,i}`
    reads only `O_{*,i} ⊆ O_{*,I_k}` (as `i ∈ I_k`), and `fhat_dependsOn` shows, via Assumption 1 and
    `UsesTrainingData`, that `f̂_{[k]}` reads only `Z_{M_{T_{*,k}}}`; so Assumption 2(i) factors
    `E(ω f̂) = E(ω) E(f̂) = 0` by `E_omega_eq_zero`. Averaging over splits of positive probability
    (`FiniteDesign_E_eq_of_ne_zero`) gives `E τ̂^adj = τ_*`. The route is our own; the paper's proof is
    in the unavailable supplement.
- label: "Section 2.2 (standard cross-fitting under interference)"
  sketch: |
    An explicit instance in `Counterexample.standard_crossfit_biased`: two units, unit 0 is the only
    in-neighbor of unit 1, `Y₀ ≡ 0`, `Y₁ = Z₀`, Bernoulli(1/2), the split puts each unit in its own fold,
    training sets are the standard `I_kᶜ`, and `f̂_k` is the sum of the training outcomes (so it uses only
    training data; `nia_yEx` and `uses_fhatEx` check Assumption 1 and this). `τ_dir = 0`. By `E_adjEst` the
    bias is `−n⁻¹ ∑ᵢ E(ω_{dir,i} f̂_{[s i]})`; unit 0's term is `E(ω₀ Z₀) = 1` (`ω₀ = 2(2Z₀−1)`) and unit 1's
    is zero, so `E τ̂^adj = τ_dir − 1/2`. This confirms the paper's informal claim that out-of-sample
    prediction alone does not guarantee unbiasedness under interference.
- label: "Section 2.3 (minimal exclusion sets)"
  sketch: |
    `nonoverlap_iff` unfolds `nbhdUnion g T = ⋃_{j∈T} M_j` and `foldSet = ⋃_{i∈I_k} O_{*,i}` with
    `disjoint_biUnion_left/right` to get `Disjoint (M_T) (O_{*,I_k}) ↔ ∀ j ∈ T, j ∉ minExcl`, and
    `nonoverlap_of_superset` is the monotone corollary. The three characterizations are finite
    case analyses on `M_j ∩ O_{*,i} ≠ ∅`: for `dir` (`O = {i}`) it holds iff `j = i` or `i ∈ N_j`, i.e. `j` is
    `i` or an out-neighbor (`not_disjoint_dir_iff`); for `gate` iff `j = i` or `M_i ∩ M_j ≠ ∅`
    (`not_disjoint_gate_iff`); for `ind` and `j ≠ i`, iff `j ∈ Ñ_i` and `j` is not a pure out-neighbor
    (`i ∈ N_j`, `j ∉ N_i`, `N_i ∩ N_j = ∅`; `not_disjoint_ind_iff`). Our remark (`not_disjoint_ind_self_iff`):
    `i` itself lies in its own `ind` set iff `N_i` is nonempty, because `M_i ∩ N_i = N_i`; harmless since
    training sets avoid `I_k`.
- label: "Algorithm 1"
  sketch: |
    `exclSet` is the union of `{i} ∪ N_{i,out}` (dir) or `{i} ∪ Ñ_i` (ind, gate) over `i ∈ I_k`, and
    `necfTrain` is its complement. `minExcl_subset_exclSet` shows `E^min ⊆ E_{*,k}` from the Section 2.3
    characterizations (for `ind` it enlarges `N_i` to `M_i = {i} ∪ N_i` and uses the gate case), so
    `necf_nonoverlap` follows from `nonoverlap_of_superset` with `sdiff_disjoint`. Under Bernoulli
    randomization `indepBlocks_bern` gets independence of disjoint blocks from Locality's
    `E_mul_of_disjoint` (product design), and `positivity_bern` follows because the all-treated and
    all-control assignments have positive mass `rⁿ`, `(1−r)ⁿ` (`Pr_pos_of_mem`). Hence
    `assumption2_of_nonoverlap` and `necf_assumption2`, and `necf_unbiased` is `adjEst_unbiased`
    applied to it, for every split law and every fitting rule using only the training data.
- label: "Definition 1"
  sketch: |
    A definition: `unitSplit U K = prodDesign (fun _ => uniformDesign (Fin K))`, the law of independent
    uniform fold labels `s : U → Fin K`, with `I_k = {i : s i = k}` (`fold`). It allows empty folds
    (the paper does not exclude them) and uses `NeZero K` rather than `K ≥ 2`. Its probabilities are
    computed in `unitSplit_Pr_avoid` via `FiniteDesign.E_prod_prod`.
- label: "Definition 2"
  sketch: |
    A definition: `clusterSplit c K` maps the product of independent uniform labels, one per cluster, to
    the unit-level labels `i ↦ σ (c i)`, so all units of a cluster share a fold. `clusterSplit_support`
    shows every split of positive probability is constant on clusters, which is what
    `cluster_assumption2` uses. It takes `NeZero K` rather than `K ≥ 2`.
- label: "Section 3.2 (cluster-level splitting under partial interference)"
  sketch: |
    Partial interference is `hPI : c j = c i` for every in-neighbor `j` of `i`, hence `M_i` and
    `O_{*,i} ⊆ M_i` (`wSet_subset`) lie in the cluster of `i`. For a cluster-constant split,
    `cluster_nonoverlap` shows `M_T ∩ O_{*,I_k} = ∅` for the standard training set `T = I_kᶜ`: a unit in
    `M_T` lies in the cluster of a training unit, a unit of `O_{*,I_k}` in the cluster of an evaluation
    unit, and these clusters have different folds. `clusterSplit_support` reduces any split of
    positive probability to a cluster-constant one, `assumption2_of_nonoverlap` gives Assumption 2, and
    `cluster_unbiased` is `adjEst_unbiased`. So no neighborhood exclusion is needed.
- label: "Section 3.2 (choice of K)"
  sketch: |
    Corrected, and the printed claim fails only for an edgeless graph. By `E_excluded_fraction_dir`
    (via `retention_dir` and linearity) the expected excluded fraction is
    `n⁻¹ ∑ⱼ {1 − (1−1/K)^{n_j+1}}`. `excluded_fraction_le` bounds each term by `(n_j+1)/K` with Bernoulli's
    inequality (`one_add_mul_le_pow`), then by `(C d+1)/((C+1)(1+d)) ≤ C/(C+1)`, where the last step is
    `C d + 1 ≤ C + C d`, i.e. `C ≥ 1`. That inequality is exactly where the printed argument fails when
    `C < 1`: `excluded_fraction_counterexample` takes any number of units and no edges (`nρ_n = 0`, so
    (iv) holds with `C = 1/2`), `K = max{2, ⌈1.5⌉} = 2`, and the fraction is `1/2 > 1/3`. The repair needs
    `C ≥ 1`, which Assumption 3(iv) forces whenever the graph has an edge: `one_le_of_inDeg_le_avg` sums
    the degree bound over units, so `∑ⱼ |N_j| ≤ C ∑ⱼ |N_j|` with a positive sum. Combining the two gives
    `excluded_fraction_le_of_edge`, the printed claim for every graph with an edge.
- label: "Theorem 4"
  sketch: |
    Write `ω` for the weights, mean zero (`E_omega_eq_zero`). `var_lrEst` expands
    `Var{n⁻¹ ∑ωᵢ(Yᵢ − Xᵢᵀβ)}` as `Var(τ̂) − 2n⁻² bᵀβ + n⁻² βᵀ(XᵀΓX)β`, with `Γᵢⱼ = E(ωᵢωⱼ)` and
    `b = ∑ᵢ∑ⱼ E(ωᵢωⱼYᵢ) Xⱼ`. Under Bernoulli(`r`), `gamma_dir` gives `Γ = I/(r₁r₀)` and `gamma_ind` gives
    `Γ = AAᵀ/(r₁r₀)` (from `E(ψⱼψₗ) = (r₁r₀)⁻¹ 1{j=ℓ}`). `E_omega_omega_y_eq_zero` shows
    `E(ωᵢωⱼYᵢ) = 0` when `M_i ∩ O_{*,j} = ∅` (independence of disjoint blocks and `E ωⱼ = 0`), so
    `sum_smul_reduce` collapses `b` to the `j = i` term plus the `A_ij` (dir) or `Ã_ij` (ind) pattern, which
    is the printed vector (`bDir`, `bInd`). The variance is then a quadratic with positive definite
    matrix (`gram_pos`, a Gram matrix with nonsingular `XᵀX` or `(AᵀX)ᵀ(AᵀX)`), and `quad_min` (completing
    the square, `quad_complete`) gives the unique minimizer `M⁻¹b` and `Var(β*) ≤ Var(0) = Var(τ̂_*)`
    (`var_lrEst_zero`). Same statement as the paper; the proofs in the supplement were not available.
- label: "Section 4.1 (retention probabilities)"
  sketch: |
    Unit `j` is in `necfTrain .dir s k` iff no unit of `insert j (N_j)` has label `k`
    (`mem_necfTrain_dir_iff`, using `j ∈ N_{i,out} ↔ i ∈ N_j`), and in `necfTrain .ind s k` iff no unit of
    `insert j (Ñ_j)` has label `k` (`mem_necfTrain_ind_iff`, using the symmetry of `Ñ`,
    `mem_secondNbhd_comm`). `unitSplit_Pr_avoid` shows a set `S` avoids fold `k` with probability
    `(1−1/K)^{|S|}`, by writing the indicator as a product over units and applying
    `FiniteDesign.E_prod_prod` to the independent uniform labels. So `retention_dir` gives
    `(1−1/K)^{n_j+1}` and `retention_ind` gives exactly `(1−1/K)^{ñ_j+1}` (the paper says "of order").
- label: "Section 4.2 (CI-length-optimal coefficients)"
  sketch: |
    Both are minimizations of a quadratic in `β`. Direct: with `wᵢ = Zᵢ/r₁² + (1−Zᵢ)/r₀²` one has
    `E wᵢ = 1/(r₁r₀)`, and expanding `(Yᵢ − Xᵢᵀβ)² wᵢ` gives
    `E V̂(β) = const − 2n⁻² b'ᵀβ + n⁻² βᵀ((r₁r₀)⁻¹ XᵀX) β` with `b' = ∑ E(wᵢYᵢ) Xᵢ`; `quad_min` (with
    `gram_pos`) gives the unique minimizer `((r₁r₀)⁻¹XᵀX)⁻¹ b'`, which `inv_smul_real` and
    `r₁r₀ wᵢ = (r₀/r₁)Zᵢ + (r₁/r₀)(1−Zᵢ)` turn into the printed `(XᵀX)⁻¹ ∑ E[...] Xᵢ Yᵢ`
    (`ci_optimal_dir`). Indirect: `Q_n(β) = n⁻²(r₁r₀)⁻¹ (μ − Xβ)ᵀAAᵀ(μ − Xβ)` with `μᵢ = E Yᵢ` expands to a
    quadratic with matrix `XᵀAAᵀX = (AᵀX)ᵀ(AᵀX)` and linear vector `XᵀAAᵀμ`, which equals the printed
    `∑ᵢ∑ⱼ nᵢⱼ Xⱼ E(Yᵢ)` (`hb` in `ci_optimal_ind`); `quad_min` finishes. The `ind` result holds for any
    assignment law. The paper's further claims about `Q_n` as the leading term of `E V̂_ind` are not
    formalized.
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.YuZhaoLiu.Paper`: builds, no warnings in the
  paper's files.
- `scripts/axcheck.sh YuZhaoLiu`: `ok YuZhaoLiu: 33/33 aliases`; every alias uses only
  `propext`, `Classical.choice`, `Quot.sound`.
- Mirror test `tests/test_exact_yu_zhao_liu.py` (exact `Fraction` enumeration over all `Z` and
  splits): 14 passed. It checks Theorem 1 and Algorithm 1 on a five-unit directed network with
  random outcomes and a nonlinear fit, for all three estimands; the bias of standard
  cross-fitting there and in the Lean example; cluster splitting; Theorem 4 (zero gradient,
  strict minimum, no harm against `β = 0`); the Section 4.2 direct-effect minimizer; retention
  probabilities for `K = 2, 3`; and F1.
- Verified by hand: Theorem 4's reduction of the full double sum to the `A` and `Ã` patterns;
  the Section 4.2 displays. The re-derivation reviewer independently re-derived F1 to F4,
  Theorems 1 and 4, Algorithm 1, and Section 4.2.
- Suspected only: nothing.

## Upstream results used

- Causalean (`vendor/Causalean`): `FiniteDesign` and its `E`, `Var`, `Pr`, `E_congr`,
  `Var_congr`, `E_sum`, `E_const_mul`, `prodDesign`, `FiniteDesign.E_prod_prod`, `map`,
  `DependsOnBlock`.
- ExperimentLib: `E_mul_of_disjoint` (`Statistics/DesignBased/Locality.lean`); `bernUniform`,
  `bernUniform_E_eval`, `uniformDesign`, `E_uniformDesign`, `pointDesign`, `E_pointDesign`
  (`Statistics/DesignBased/Designs.lean`); `InNbhd`, `NIA`
  (`Core/Model/NeighborhoodInterference.lean`).
- Mathlib: `Matrix.nonsing_inv_mul`, `Matrix.mul_nonsing_inv`, `Matrix.det_smul`,
  `Matrix.eq_zero_of_mulVec_eq_zero`, `Matrix.dotProduct_self_eq_zero`, `Matrix.mulVec_mulVec`,
  `Matrix.dotProduct_mulVec`, `Matrix.vecMul_transpose`, `one_add_mul_le_pow`.

Nothing was added to shared or subject folders.
