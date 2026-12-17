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

PLACEHOLDER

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
    inherits: ["the split {I_k} is generated independently of Z (Section 2.2)"]
    depends_on: ["Assumption 1"]
    readings:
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
    inherits: ["the split is independent of Z (Section 2.2)"]
    depends_on: ["Assumption 1", "Assumption 2"]
    readings:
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
    inherits: ["Standard cross-fitting takes T_{*,k} = I_k^c."]
    depends_on: ["Theorem 1"]
    readings:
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
    inherits: ["Example 1 (Bernoulli randomization)"]
    depends_on: ["Assumption 1", "Assumption 2", "Theorem 1", "Section 2.3 (minimal exclusion sets)"]
    readings:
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
    inherits: ["partial interference: every in-neighbor of a unit is in its cluster"]
    depends_on: ["Definition 2", "Section 2.3 (minimal exclusion sets)", "Theorem 1"]
    readings:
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
    inherits: ["Definition 1", "Assumption 3(iv)", "the direct-effect exclusion set of Algorithm 1"]
    depends_on: ["Definition 1", "Algorithm 1"]
    readings:
      - choice: "which constant C"
        reading: "the C of Assumption 3(iv), so n_i <= C n rho_n for every i, with C > 0"
        evidence: "the sentence before cites Assumption 3(iv); the notation paragraph says C is a generic constant"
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
    inherits: ["Bernoulli randomization with r_1 = r in (0, 1), r_0 = 1 - r (Section 4 opening)", "bb_*^{ora-V} = argmin_bb var{tau_hat_*^LR(bb)}, with tau_hat_*^LR(bb) = n^{-1} sum_i omega_{*,i}(Y_i - X_i^T bb)"]
    depends_on: ["Assumption 1"]
    readings:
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
    inherits: ["the exclusion sets of Algorithm 1"]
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
    inherits: ["Bernoulli randomization with r_1 = r, r_0 = 1 - r", "V_hat_{dense,dir}^LR(bb) = n^{-2} sum_i (Y_i - X_i^T bb)^2 (Z_i / r_1^2 + (1 - Z_i)/r_0^2)", "Q_n(bb) = n^{-2}(r_1 r_0)^{-1} E{Y~(bb)}^T A A^T E{Y~(bb)}, Y~_i(bb) = Y_i - X_i^T bb"]
    depends_on: []
    readings:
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

PLACEHOLDER

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|

## What is formalized

PLACEHOLDER

## What is not formalized, and why

PLACEHOLDER

## Upstream search

PLACEHOLDER

## Statement grades

```yaml
```

## Proof sketches

```yaml
```

## Verification

PLACEHOLDER

## Upstream results used

PLACEHOLDER
