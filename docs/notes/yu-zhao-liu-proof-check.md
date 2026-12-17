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

Every exact claim of the main text checks out except one: the Section 3.2 rule for choosing the
number of folds, `K = max{2, ⌈(C+1)(1+nρ_n)⌉}`, keeps the expected excluded fraction below
`C/(C+1)` only when `C ≥ 1` (finding F1, minor; Lean counterexample and repair). The central
result, Theorem 1 (the cross-fitted estimator is unbiased for the direct, indirect, and global
effects under the conditional-independence Assumption 2), is proved in Lean for any finite
design, any split law independent of `Z`, and any fitting rule that reads only the training
units' outcomes and the assignments of their neighborhoods. Algorithm 1 (neighborhood-excluded
cross-fitting) is proved to satisfy Assumption 2 under Bernoulli randomization, cluster-level
splitting on interference clusters is proved to need no exclusion, and standard cross-fitting is
shown biased by a two-unit example. Theorem 4 (closed-form variance-optimal regression
coefficients and no harm) and the Section 4.2 CI-length-optimal coefficients are proved exactly
as printed, under Bernoulli randomization and at least one unit. The retention probability for
the indirect effect, which the paper gives as "of order" `(1 − 1/K)^{ñ_i+1}`, is exact.

The Supplementary Material, which holds every proof, is not available, so the paper's own
proofs were not checked; all Lean proofs are our own. The asymptotic results (Theorems 2, 3, 5,
6, 7 and Corollary 1) and the assumptions only they use (Assumptions 3 to 8) are not formalized:
their proofs and several of their ingredients (Lemma S2, Assumption S1, the supplementary CLT
statements) are in the unavailable supplement.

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

### F1. Section 3.2, choice of `K`: the bound `C/(C+1)` needs `C ≥ 1` (minor)

The text says that under Assumption 3(iv) (`n_i ≤ C nρ_n`), taking
`K = max{2, ⌈(C+1)(1+nρ_n)⌉}` "ensures that the expected fraction of units excluded from each
training set is at most `C/(C+1)`". Under unit-level splitting the expected excluded fraction
for the direct effect is `n⁻¹ ∑_j {1 − (1 − 1/K)^{n_j+1}}` (`E_excluded_fraction_dir`). With one
unit, no edges, `C = 1/2` and `nρ_n = 0`, the rule gives `K = 2` and the fraction is
`1/2 > 1/3 = C/(C+1)`. Verified in Lean (`excluded_fraction_counterexample`) and in the mirror
test (`test_choice_of_K_counterexample_and_repair`). The failure is not tied to the degenerate
example: Bernoulli's inequality gives the bound `(C nρ_n + 1)/K`, and
`(C d + 1)/((C+1)(1+d)) ≤ C/(C+1)` holds for every `d ≥ 0` exactly when `C ≥ 1`. For large `nρ_n`
and `C < 1` the true fraction tends to `1 − e^{−C/(C+1)}`, below the bound, so the claim fails
only for small `nρ_n`. Repair, proved in Lean (`excluded_fraction_le`): for `C ≥ 1`,
`d ≥ 0`, `n_j ≤ C d` for all `j`, and `(C+1)(1+d) ≤ K`, the expected fraction is at most
`C/(C+1)`. Since `C` in Assumption 3(iv) is a generic constant that can always be enlarged to
`max(C, 1)`, the slip is local; severity minor.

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
| Theorem 1 | the split law `Q` is independent of `Z` (`jointE Q D` is the product expectation) | Section 2.2's "sample split independent of `Z`" | stated elsewhere (Section 2.2) |
| Theorem 1 | Assumption 2(i) only for splits of positive probability | conditioning on a null split is undefined | not a restriction |
| Theorem 1 | finite design: `Z` takes finitely many values (a `FiniteDesign`) | the setting of the paper, `Z ∈ {0,1}ⁿ` | not a restriction |
| Algorithm 1, Section 3.2 (cluster), Section 4.1, Theorem 4, Section 4.2 | Bernoulli randomization with a common `r ∈ (0, 1)` | the paper's Example 1 and Section 4 | stated elsewhere (Algorithm 1 text, Section 4 opening) |
| Theorem 4, Section 4.2 | `U` nonempty | `n⁻²` must be positive for the quadratic to have a unique minimizer | regularity the paper presupposes |
| Section 4.2, direct effect | `XᵀX` nonsingular | the display inverts it | implied by the display (reading in the outline) |
| Section 3.2 (choice of K), repair | `C ≥ 1` | the claim is false for `C < 1` (F1) | stronger than the paper's; recorded as `corrected` |
| Section 3.2 (choice of K), repair | `K ≥ (C+1)(1+nρ_n)` as a real inequality, with `d = nρ_n ≥ 0` | replaces the ceiling and `max{2, ·}`, which only enlarge `K` | weaker than the paper's (a generalization) |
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
  (Section 4.1), the expected excluded fraction and the choice of `K` (F1).
- `Counterexample.lean`: standard cross-fitting is biased (F4).
- `LinearAdjust.lean`: Theorem 4 for `dir` and `ind`: the displayed coefficient minimizes
  `Var{τ̂*^LR(β)}` over `β ∈ ℝᵈ`, uniquely, and `Var{τ̂*^LR(β*)} ≤ Var(τ̂*)`
  (`theorem_4_dir`, `theorem_4_ind`).
- `CILength.lean`: Section 4.2, the CI-length-optimal coefficients for `dir` (minimizer of
  `E V̂_dense,dir^LR`) and `ind` (minimizer of `Q_n`), with uniqueness.

## What is not formalized, and why

- **Theorems 2, 3, 5, 6, 7 and Corollary 1** (asymptotic normality, variance estimators, Wald
  coverage, stability of the linear-adjustment coefficients, GATE under cluster
  randomization). Their proofs are in the unavailable Supplementary Material. Theorem 3's bias
  terms `Δ_AS,*` and `Δ_dense,dir` are defined there (Lemma S2), Theorem 7 assumes Assumption
  S1, which is stated only there, and Theorem 2 extends a dependency-graph CLT of Lu et al.
  (2026) whose statement is summarized only there. Without these we cannot state the results
  faithfully, so we tagged them `paper_not_formalized`. Upstream has a dependency-graph Stein
  bound (see Upstream search) that could carry Theorem 2 once the supplement is available.
- **Assumptions 3 to 8**: used only by the unformalized asymptotic results. Assumption 3(iv)
  enters the Section 3.2 choice of `K` as the hypothesis `n_j ≤ C d`; the nonsingularity parts
  of Assumption 8 are Theorem 4's hypotheses; Assumption 7's ingredient, the retention
  probability, is Section 4.1.

## Upstream search

Searches with `scripts/find-upstream.py -s yu-zhao-liu`, logged to
`~/data/experiment-lib/logs/upstream-search/2026-12-16-yu-zhao-liu.txt` (two runs: terms
`disjoint`, `depends only`, `independent`, `prodDesign`; then `cross.?fit\w*`, `Horvitz`,
`neighbou?rhood.?interference`, `exclusion`, `regression.?adjust\w*`,
`optimal.?(coefficient|adjustment)`, `Bernoulli.?inequality`, a regex for "completing the square",
`Lin.?2013|lin2013`, `Lu.?Zhao|Chernozhukov`, `sample.?split\w*`).

| Ingredient | Verdict | Evidence |
|---|---|---|
| finite designs, expectation, variance | present | Causalean `FiniteDesign` (`vendor/Causalean`, `DesignBased`) |
| product designs and independence of coordinates | present | Causalean `prodDesign`, `FiniteDesign.E_prod_prod`; ExperimentLib `E_mul_of_disjoint` (`Statistics/DesignBased/Locality.lean`) |
| Bernoulli design and its marginals | present | `bernoulliDesign`, `bernUniform`, `bernUniform_E_eval` (`Statistics/DesignBased/Designs.lean`) |
| neighborhood interference | present | `InNbhd`, `NIA` (`Core/Model/NeighborhoodInterference.lean`) |
| Horvitz–Thompson unbiasedness under interference | partial | PaperLib `Statistics/SurveySampling/HorvitzThompson.lean` is for survey sampling; Causalean's design-based HT results are for exposure-mapping estimands, while the paper's `τ_dir` and `τ_ind` are averages of conditional-mean contrasts `E(Yᵢ \| Zⱼ = 1) − E(Yᵢ \| Zⱼ = 0)`. We did not check whether Causalean's version specializes; `ht_unbiased` is a short own proof |
| cross-fitting unbiasedness with dependent folds | partial | PaperLib `Statistics/Asymptotic/CrossFitSample.lean` and `Semiparametric/InfluenceFunction/NeymanOrthogonality.lean`, Causalean `Stat/EmpiricalProcess/CrossFitRate.lean`: i.i.d. samples, out-of-fold sigma-algebras, rates; none treats a design-based estimator whose folds interact through a network |
| regression adjustment, optimal coefficients | partial | PaperLib `Statistics/Causal/RegressionAdjustment.lean` (population limits for complete randomization), ExperimentLib `Statistics/Regression/ControlVariate.lean` (one scalar coefficient); neither gives a vector coefficient minimizing a general quadratic, so `quad_min` (completing the square with a positive-definite matrix) is own |
| completing the square for a matrix quadratic | partial | PaperLib `Optimization/FirstOrder/QuadraticAggregation.lean` is scalar step-weight algebra; the search terms found no vector minimizer of `c − 2bᵀβ + βᵀMβ` in Mathlib or PaperLib, so `quad_min` is own |
| Bernoulli's inequality | present | Mathlib `one_add_mul_le_pow` (used in `excluded_fraction_le`) |
| dependency-graph CLT (for Theorem 2) | present, unused | ExperimentLib `Probability/CentralLimitTheorem/DependencyGraph.lean` and `DependencyGraphW1.lean`, and `Statistics/DesignBased/BernoulliDepGraph.lean`; not used because Theorem 2 is not formalized |

## Statement grades

```yaml
# Filled in by the step 9 back-translation reviewer.
```

## Proof sketches

```yaml
# Filled in by the step 9 re-derivation reviewer.
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.YuZhaoLiu.Paper`: builds, no warnings in the
  paper's files.
- `scripts/axcheck.sh YuZhaoLiu`: `ok YuZhaoLiu: 31/31 aliases`; every alias uses only
  `propext`, `Classical.choice`, `Quot.sound`.
- Mirror test `tests/test_exact_yu_zhao_liu.py` (exact `Fraction` enumeration over all `Z` and
  splits): 14 passed. It checks Theorem 1 and Algorithm 1 on a five-unit directed network with
  random outcomes and a nonlinear fit, for all three estimands; the bias of standard
  cross-fitting there and in the Lean example; cluster splitting; Theorem 4 (zero gradient,
  strict minimum, no harm against `β = 0`); the Section 4.2 direct-effect minimizer; retention
  probabilities for `K = 2, 3`; and F1.
- Verified by hand: Theorem 4's reduction of the full double sum to the `A` and `Ã` patterns;
  the Section 4.2 displays; the asymptotic tail of F1.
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
