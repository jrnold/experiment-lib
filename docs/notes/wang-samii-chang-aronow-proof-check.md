# Proof check: Wang, Samii, Chang & Aronow, "Design-Based Inference for Spatial Experiments under Unknown Interference" (arXiv:2010.13599)

Lean: `ExperimentLib/Papers/WangSamiiChangAronow/` (namespace `ExperimentLib`; the
index is `ExperimentLib.WangSamiiChangAronow.Paper`). It has no `sorry`, and every
alias uses only `propext`, `Classical.choice`, and `Quot.sound`. Python mirror:
`tests/test_exact_wang_samii_chang_aronow.py` (exact `Fraction` enumeration of Bernoulli designs on
two to four nodes with random interference patterns, and the exact limits of the Proposition 8
counterexample).

Read from: LaTeX source. The backfill that added the paper outline read the LaTeX on 2026-12-21;
the original check also records LaTeX source (the "Source:" line below).

Source: arXiv v5 (the AOAS revision), LaTeX source, arXiv non-exclusive distribution licence 1.0,
so the paper is ineligible for formal-papers. A copy and `SOURCE.md` are in
`~/data/experiment-lib/papers/2010.13599/`. Propositions share one counter across the
main text and appendices (1–4 in Section 5, 5 and 6 in Appendix A.4, 7 in Appendix A.5, 8 in
Appendix A.6, 9 and 10 in Appendix C); conditions C1–C12 (with C4a) have their own counter. The
appendix lemmas are A.1–A.6 and C.1–C.10. Equation numbers follow the compiled paper: the AME is
eq. (8), HT eq. (12) and Hájek eq. (15). This paper is the cross-sectional predecessor of Wang &
Jetsupphasuk (arXiv:2106.15074), and it builds on Causalean's unknown-interference API.

## Summary

The design-based core is right. HT is unbiased for the AME under any interference (Proposition 1).
Its variance bound and `O(1/N)` rate hold as stated (Lemma A.2). Proposition 2, the HT CLT, is
proved under C1, C2, C4a, and the paper's lower bound on `N·Var` for all large `N`, through the
growing-degree dependency-graph CLT, with a witness that discharges every hypothesis.

What is wrong, most severe first:

1. **Proposition 8 is false as printed (moderate; by hand, exact Python test, and simulation, not
   Lean).** With an estimated logistic propensity that varies across nodes in a non-saturated model,
   the linearization of the IPW estimator uses the wrong coefficient. The variance formula, the CLT,
   and the coverage claims fail with it. In the witness, with outcomes `μᵢ(1) = x ± 1/100`, a nominal
   95% HAC interval covers about 25% of the time.
2. **Proposition 6's population bound `V̄_HA` is false as printed (minor; Lean).** It uses `μᵢ(1)`
   where `μᵢ(0)` belongs in the control term and squares an expectation. On two nodes the variance is
   `9/2` and the printed bound `2`.
3. **Section 6.4's observational HT estimator is biased as printed (minor; Lean).** It divides the
   control term by `p(C_i)` instead of `1 − p(C_i)`. With one node its expectation is `−2` against an
   AME of `0`.
4. **Lemma A.3 prints `1/(Np)` for `1/(N(1 − p))` in the control term (minor; by hand)**, so the
   claimed `o_p(N^{-1/2})` equivalence fails for `p ≠ 1/2`.
5. **Lemma A.5, as quoted, needs a lower bound on the variance of the sum (minor; by hand).** The
   paper applies it where that bound holds.
6. Nits: the proof of Lemma A.2, condition C10 at radius zero, and one display after Proposition 7.

The HT and Hájek results do not rest on Proposition 8. Neither error 2 nor error 3 reaches the
estimators the paper computes: the sample estimator `V̂_SAH` and the IPW estimator of Appendix A.6 have
the right terms.

Not formalized: consistency of the variance estimator `V̂_SAH` (the second half of Proposition 6),
the Hájek CLT (Proposition 3), coverage (Proposition 4), the consistency of the HAC estimators
(Propositions 5 and 10), the observational IPW results (Proposition 8), and the weak-dependence
appendix (Proposition 9 and Lemmas C.1 to C.10). Two results are proved in part: Eq. (8) for a finite
outcome space, and Proposition 7 without the paper's formula for the constant `K`.

**Correction, 2026-12-21.** An earlier version of this note claimed that Lemma A.2's covariance sum
includes `j = i` and double counts the variance terms. That claim was wrong and is retracted: the
paper's macro for the sum excludes `j = i` (finding 6). The same review found the error in
Proposition 8, which the note had called notation slips. "Changes of 2026-12-21" lists every verdict
that changed.

## Paper outline

Transcribed from the v5 LaTeX source in a later backfill (2026-12-21), after the Lean was written.
Full-line TeX comments, blank lines, and leading whitespace are dropped; custom macros are left as
written and explained under `symbols`. The source file `proofs/normality.tex` also contains a
"Theorem A.1" (Chen, Goldstein & Shao, Theorem 9.6), but inside an `\iffalse` block. It is not in the
compiled paper, so its outline entry and its tag were removed on 2026-12-21.

```yaml
estimand: "AME(d; eta) = (1/N) sum_i tau_i(d; eta), Eq. (8)"
settings:
  bernoulli:
    random: "the assignment vector Z"
    fixed: "potential outcomes and node locations"
    law: "independent Bernoulli(p) (C1)"
    results: ["Eq. (2)", "Eq. (8)", "Eq. (9)", "Eq. (10)", "C1", "C2", "C3", "C4", "Eq. (11)", "C4a", "Eq. (12)", "Proposition 1", "Proposition 2", "Eq. (15)", "Proposition 3", "Eq. (18)", "C5", "Eq. (19)", "Proposition 4", "Section 5 HAC-PD", "Lemma A.1", "Lemma A.2", "Lemma A.3", "Lemma A.4", "Proposition 5", "Proposition 6", "Prop. 7 estimator class", "Proposition 7"]
  observational:
    random: "the assignment vector Z"
    fixed: "potential outcomes and confounders"
    law: "independent, node-specific probabilities p(O_i) (C6); logistic under C7"
    results: ["C6", "Section 6.4 HT estimator", "C7", "Lemma A.6", "IPW estimator", "C8", "Proposition 8"]
  weak-interference:
    random: "the assignment vector Z"
    fixed: "potential outcomes and node locations"
    law: "independent Bernoulli(p), with near-epoch dependence in place of local interference"
    results: ["Definition 1", "C9", "C10", "C11", "C12", "Remark C.1", "Proposition 9", "Proposition 10", "Lemma C.1", "Lemma C.2", "Lemma C.3", "Lemma C.4", "Lemma C.5", "Lemma C.6", "Lemma C.7", "Lemma C.8", "Lemma C.9", "Lemma C.10"]
  generic-clt:
    random: "the variables U_i or X_i of the quoted limit theorems"
    fixed: "the dependency neighborhoods or graph"
    law: "any law meeting the stated moment and dependency conditions"
    results: ["Lemma A.5"]
results:
  - label: "Eq. (2)"
    kind: "definition"
    source: "own"
    statement: |
      We map the full set of potential outcomes $\Y(\z)$ for all points in the outcome space $\mathcal{X}$ back to the intervention nodes  by defining the ``circle average'' function. For $i\in\mathcal{S}$, we define
      \begin{equation}\label{def:circleaverage}
      \mu_i(\Y(\z);\Omega_d) = \frac{\int_{x:d_i(x) \in \Omega_d} Y_x(\z)\text{d}\zeta}{\int_{x:d_i(x) \in \Omega_d} \text{d}\zeta}.
      \end{equation}
      In the expression above, $d_i(x)$ measures the distance between point $x$ and intervention node $i$. When $i$ is a point located at $x(i)$, $d_i(x) = \gamma\left(x(i), x\right)$, where $\gamma(\cdot,\cdot)$ is a well-defined metric (e.g., Euclidean, geodesic, or a least-cost distance) that satisfies triangular inequality. If $i$ is a collection of points, then $d_i(x) = \min_{x' \in i} ||x' - x||$, the minimal distance between $x$ and points belonging to $i$. $\Omega_d$ is a set of distance values and $\zeta$ is a suitable measure on $\mathcal{X}$. Therefore, $\mu_i(\Y(\z);\Omega_d) $ is the average outcome across points whose distance to $i$ falls in $\Omega_d$.
      If the points in $\mathcal{X}$ are dense and spaced evenly, then $\Omega_d$ could be a singleton, $\Omega_d=\{d\}$. The circle average amounts to taking the average across points along the edge of a circle of radius $d$ around $i$. If the points are spaced such that there are few or no points precisely at the edge of the circle, $\Omega_d$ could be a \textit{donut} where $\Omega_d= [d - \kappa , d]$ (with $\kappa$ a user-chosen constant dictating the donut's thickness), or a \textit{disk} where $\Omega_d=[0,d]$. By considering a collection of sets across different d values, $\{\Omega_d\}_{d \in \mathcal{D}}$, we will be able to examine how the circle average's value varies over the geography.
      When it does not cause confusion, we write $\mu_i(\Y(\z);\Omega_d)$ simply as $\mu_i(\Y(\z);d)$. Similarly, the realized circle average for intervention node $i$ at $d$ is
      \begin{equation}\label{def:obs_circleaverage}
      \mu_i(\Y;d) = \sum_{\z \in \{0,1\}^N} \mu_i(\Y(\z);d)I(\Z=\z).
      \end{equation}
    inherits: []
    depends_on: []
    readings: []
  - label: "Eq. (8)"
    kind: "definition"
    source: "own"
    statement: |
      \begin{equation}\label{notation:individual_ame_x}
      \tau_{ix}(\eta) = Y_{ix}(1;\eta) - Y_{ix}(0; \eta).
      \end{equation}
      This defines the response at point $x$ of switching node $i$ from no treatment to active treatment, averaging over possible treatment assignments to nodes other than $i$. At the level of circle averages, we can define
      \begin{equation}\label{notation:individual_ame_i}
      \tau_{i}(d; \eta) = \mu_{i}(1; d, \eta) - \mu_{i}(0; d, \eta),
      \end{equation}
      which is the average of individual responses for points along the circle at distance $d$ around node $i$.  Using Figure \ref{fig:po-raster} to illustrate, one would construct $\tau_{1}(d; \eta)$ by working with the $d$-radius circle averages around intervention node $1$, taking the difference between the mean of the circle averages under assignments Z2, Z6, Z7, Z8, Z12, Z13, Z14, and Z16 minus the mean of circle averages under assignments Z1, Z3, Z4, Z5, Z9, Z10, Z11, and Z15.
      Finally, define the {\it average marginalized effect} (AME) for distance $d$ by taking the mean over the intervention nodes:
      \begin{equation}\label{def:AME}
      \textnormal{AME}(d;\eta)= \frac{1}{N} \sum_{i=1}^N \tau_{i}(d; \eta)
      \end{equation}
    inherits: ["C1"]
    depends_on: ["Eq. (2)"]
    readings:
      - choice: "The label Eq. (8) is the display that defines the AME; it asserts nothing to prove."
        reading: "The entry also carries the sentence after Eq. (7), that the node-level effect is the average of the point-level individual responses, which is the identity the Lean tag formalizes."
        evidence: "Paper.lean tags an identity between circle averages and point-level effects with this label."
  - label: "Eq. (9)"
    kind: "definition"
    source: "own"
    statement: |
      Our next assumption follows \citet{savje2021average} by using a dependency graph to characterize interference-induced dependencies among the circle averages defined at a specific distance value $d$.  Let $I_{ij}(d)$ be an indicator for whether assignment at intervention node $j$ interferes with the $d$-radius circle average at node $i$:
      \begin{equation}
      I_{ij}(d) = \left\{
      \begin{array}{ll}
      1 & \text{ if } \mu_i(\mathbf{Y}(\mathbf{z});d) \ne \mu_i(\mathbf{Y}(\mathbf{z}');d) \text{ for some } \mathbf{z}, \mathbf{z}' \in \{0,1\}^N \text{ such that } \mathbf{z}_{-j} = \mathbf{z}_{-j}'\\
      1 & \text{ if } i = j,\\
      0 & \text{ otherwise}.
      \end{array}
      \right.
      \end{equation}
    inherits: []
    depends_on: ["Eq. (2)"]
    readings: []
  - label: "Eq. (10)"
    kind: "definition"
    source: "own"
    statement: |
      Then, let $s_{ij}(d)$ be an indicator for whether $d$-radius circle averages at $i$ and $j$ are subject to interference from treatment at some common intervention node $\ell$ (which could be $i$, $j$, or some other third intervention node):
      \begin{equation}
      s_{ij}(d) = \left \{
      \begin{array}{ll}
      1 & \text{ if } I_{i\ell }(d)I_{j\ell }(d) = 1 \text{ for some } \ell \in \node_N,\\
      0 & \text{ otherwise }.
      \end{array}
      \right.
      \end{equation}
    inherits: []
    depends_on: ["Eq. (9)"]
    readings: []
  - label: "C1"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assn}{(Bernoulli design)}\label{assn:bern-des}
      $(Z_1,...,Z_N)$ is a vector of independent $\text{Bernoulli}(p)$ draws.
      \end{assn}
    inherits: []
    depends_on: []
    readings: []
  - label: "C2"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assn}{(Bounded potential outcomes)}\label{assn:bounded-y} $|Y_x(\z)| < b$ for some finite constant $b$ and all $x \in \mathcal{X}$ and $\z \in \{0,1\}^N$.
      \end{assn}
    inherits: []
    depends_on: []
    readings: []
  - label: "C3"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assn}{(Local interference.)}\label{assn:local-inf} Let $h:[0,\infty)\to [0,\infty)$ be a function independent of sample sizes. For each $d$ and all large sample sizes $N$, and all pairs of intervention nodes $i$ and $j$ in $\node_N$, there exists a constant $h(d)$ such that if $d_{ij} > h(d)$, then  $s_{ij}(d)=0$.
      \end{assn}
    inherits: []
    depends_on: ["Eq. (10)"]
    readings: []
  - label: "C4"
    kind: "assumption"
    source: "own"
    statement: |
      A final assumption defines an increasing-domain asymptotic growth process in which the number of independent pairs of intervention nodes increases. Define $\node_{N}(i; d) \equiv \{j \in \node_N: d_{ij} \leq d\}$, the set of intervention nodes whose distance to node $i$ is less than $d$. We have the following asymptotic restriction on the spacing of the intervention nodes:
      \begin{assn}{(Intervention node spacing)}\label{assn:spacing} Let $b:[0,\infty)\to [0,\infty)$ be a function independent of sample sizes. For each $d$ and all large sample sizes $N$, the sequence of intervention nodes satisfies $\sup_{i\in \node_N}|\node_{N}(i; d)| \leq b(d)$.
      \end{assn}
    inherits: []
    depends_on: []
    readings: []
  - label: "Eq. (11)"
    kind: "definition"
    source: "own"
    statement: |
      We note that C\ref{assn:local-inf} and C\ref{assn:spacing} should not be confused with each other. C\ref{assn:local-inf} is an assumption on the extent of spillover effects. C\ref{assn:spacing} is an assumption on the spacings of the intervention nodes which prevents nodes from concentrating densely in a particular region. To see how the two assumptions fit together, we complete our specification of the extent of interference. Let us define the  neighborhood $\mathcal{B}(i;d)$ that includes all the nodes whose circle averages at $d$ may interfere with that of node $i$:
      \begin{equation}
      \mathcal{B}_N(i;d) = \{j \in \node_N: d_{ij}  \le h(d)\}.
      \end{equation}
      From C\ref{assn:local-inf}, we know that $s_{ij}(d) = 0$ for $j \not \in \mathcal{B}_N(i;d)$. From C\ref{assn:spacing}, we know that $|\mathcal{B}_N(i;d)|\leq b(h(d))$.
      Define $c _i(d)=|\mathcal{B}_N(i;d)| $ and $c_{N}(d)= \max_{i \in \node_N} c_i(d)$.
    inherits: ["C3", "C4"]
    depends_on: ["Eq. (10)"]
    readings:
      - choice: "Which nodes are in B(i;d)."
        reading: "B(i;d) is every node with d_ij <= h(d), so it includes i itself."
        evidence: "The display defines it by distance, and d_ii = 0."
  - label: "C4a"
    kind: "assumption"
    source: "own"
    statement: |
      Conditions C\ref{assn:local-inf} and C\ref{assn:spacing} imply the following condition:
      \begin{description}
      \item[C   4a.] (Limited local interference with respect to $d$) For each $d$, \label{assn:d-bound} $c_N(d)=O(1) $.
    inherits: ["C3", "C4"]
    depends_on: ["Eq. (11)"]
    readings: []
  - label: "Eq. (12)"
    kind: "definition"
    source: "own"
    statement: |
      Consider the following Horvitz-Thompson (HT) estimator:
      \begin{align}
      \widehat{\tau}_{\HT}(d) = \frac{1}{Np}\sum_{i=1}^N Z_i \mu_i(\Y; d) - \frac{1}{N(1-p)}\sum_{i=1}^N (1-Z_i) \mu_i(\Y; d).\label{eq:ht}
      \end{align}
    inherits: []
    depends_on: ["Eq. (2)"]
    readings: []
  - label: "Proposition 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}[Unbiasedness]\label{prop:identification}
      Under C\ref{assn:bern-des},
      \begin{equation}
      \E_{\Z}\left[	\widehat{\tau}_{\HT}(d)  \right]=\textnormal{AME}(d;\eta),
      \end{equation}
      where the expectation is taken over the random assignment variables.
      \end{prop}
    inherits: ["C1"]
    depends_on: ["Eq. (8)", "Eq. (12)"]
    readings: []
  - label: "Proposition 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}[Asymptotic Distribution for the Horvitz-Thompson estimator]\label{prop:ht-asymptotics}
      Under C\ref{assn:bern-des}-C\ref{assn:spacing} and if $N\times\Var(\widehat{\tau}_{\HT}(d))$ is uniformly bounded below for all large $N$, then, as $N \rightarrow \infty$ ,
      \begin{equation}
      \frac{\widehat{\tau}_{\HT}(d) - \textnormal{AME}(d;\eta)}{\sqrt{\Var(\widehat{\tau}_{\HT}(d))}} \overset{d}{\rightarrow}  N(0,1),\footnote{ $\Var(\widehat{\tau}_{\HT}(d))$ is characterized in Lemma \ref{lemma:ht-var}.}
      \end{equation}
    inherits: ["C1", "C2", "C3", "C4"]
    depends_on: ["Eq. (8)", "Eq. (12)", "Lemma A.2", "Lemma A.5", "C4a"]
    readings: []
  - label: "Eq. (15)"
    kind: "definition"
    source: "own"
    statement: |
      The Hajek estimator is a refinement to the Horvitz-Thompson estimator and, in this setting, is equivalent to a difference-in-means estimator: instead of using $pN$ and $(1-p)N$ as the denominator, the Hajek estimator replaces them with $N_1=\sum_{i=1}^n Z_i$ and $N_0=N-N_1$, respectively:
      \begin{align}
      \widehat{\tau}_{\HA}(d) = \frac{1}{N_1}\sum_{i=1}^{N}Z_i \mu_i(\Y; d) - \frac{1}{N_0}\sum_{i=1}^{N}(1-Z_i) \mu_i(\Y; d) \label{eq:hajek}
      \end{align}
    inherits: []
    depends_on: []
    readings: []
  - label: "Proposition 3"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}[Asymptotic Distribution for the Hajek estimator]\label{prop:hajek-asymptotics}
      Let $\AVar(\widehat{\tau}_{\HA}(d))$ denote the asymptotic variance of the Hajek estimator.\footnote{The precise definition and characterization of the asymptotic variance of the Hajek estimator is stated in Lemma \ref{lemma:ha-var-homo}.}
      Under C\ref{assn:bern-des}-C\ref{assn:spacing} and if $N\times \AVar(\widehat{\tau}_{\HA}(d))$ is uniformly bounded below for all large $N$, then, as $N \rightarrow \infty$
      \begin{equation}
      \frac{\widehat{\tau}_{\HA}(d) - \textnormal{AME}(d;\eta)}{\sqrt{\AVar(\widehat{\tau}_{\HA}(d))}} \overset{d}{\rightarrow}  N(0,1).
      \end{equation}
      \end{prop}
    inherits: ["C1", "C2", "C3", "C4"]
    depends_on: ["Eq. (15)", "Lemma A.3", "Lemma A.4", "Lemma A.5"]
    readings: []
  - label: "Eq. (18)"
    kind: "definition"
    source: "own"
    statement: |
      Our approach to variance estimation borrows from the spatial econometrics literature and works with the spatial heteroskedasticity and autocorrelation consistent (spatial HAC) variance estimator of \citet{conley99_spatial}. This estimator takes the form,
      \begin{align}\label{HAC_formula}
      \widehat{\Sigma}_{\HAC}(d)= (\X' \X)^{-1}\left(\sum_{i=1}^N \sum_{j=1}^N\X_i' \X_j \hat{e}_i \hat{e}_j K\left(\frac{d_{ij}}{\tilde{d}} \right)\right)(\X' \X)^{-1},
      \end{align} where
      $\X  = \begin{pmatrix}
      1  & 1 &  \hdots, 1 \\
      Z_1 & Z_2 & \hdots Z_N\\
      \end{pmatrix}'\in \mathbb{R}^{N\times 2}$ and $\X_i $ denotes the $i$th row of the matrix. The $\hat{e}_i$'s are the residuals from the regression, where $\hat{e}_i=\mu_i(\Y;d)-\widehat{\mu}_0(d)-\widehat{\tau}_{\HA}(d)Z_i$.  $K(\cdot)$ is a kernel function. $\tilde{d}$ is a cutoff value and our setup suggests setting it at $\tilde{d}=h(d)$.
      The (2,2)-entry of the estimator $\widehat{\Sigma}_{\HAC}(d)$ is our estimator for the variance of $\widehat{\tau}_{\HA}(d)$ and we denote it as $\widehat{\textnormal{V}}_{\HAC}(d)$. In practice, $h(d)$ is unknown and we can examine the robustness of the results by varying $\tilde d$.
    inherits: []
    depends_on: ["Eq. (15)"]
    readings: []
  - label: "C5"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assn}{(Homophily in treatment effects)}\label{assn:homo} $\frac{1}{N}\sum_{i=1}^N (\tau_i(d;\eta) - 	\textnormal{AME}(d;\eta)) \sum_{j \in \{i\}\cup \mathcal{B}(i;d)}(\tau_j(d;\eta) -	\textnormal{AME}(d;\eta)) \geq 0$ for each value $d\geq 0$.\footnote{Remember that $\tau_{i}(d;\eta) = \E_{\Z_{-i}}[\mu_i(\Y(1, \mathbf{Z}_{-i}); d)] - \E_{\Z_{-i}}[\mu_i(\Y(0, \mathbf{Z}_{-i}); d)]$.}
      \end{assn}
    inherits: []
    depends_on: ["Eq. (8)", "Eq. (11)"]
    readings: []
  - label: "Eq. (19)"
    kind: "definition"
    source: "own"
    statement: |
      When researchers have concern over C\ref{assn:homo}, one can use an alternative variance-bound estimator proposed in \citet{savje2021average}:
      \begin{equation}\label{varianceSAH}
      \widehat{\textnormal{V}}_{\SAH}(d)=\frac{1}{N^2}\sum_{i=1}^N\frac{Z_i c_i(d)\widehat{e}_i^2}{p^2} +     \frac{1}{N^2}\sum_{i=1}^N \frac{(1-Z_i) c_i(d)\widehat{e}_i^2}{(1-p)^2}.
      \end{equation}
    inherits: []
    depends_on: ["Eq. (11)"]
    readings: []
  - label: "Proposition 4"
    kind: "result"
    source: "own"
    statement: |
      We summarize all the inferential results in the following proposition. For some $\alpha<1$, let $z_{\frac{\alpha}{2}}$ and $z_{1-\frac{\alpha}{2}}$ be the $\frac{\alpha}{2}$th and $\left(1-\frac{\alpha}{2}\right)$th quantiles of the standard normal distribution, respectively.
      \begin{prop}\label{prop:inference}
      Let $K(\cdot)$ in (\ref{HAC_formula}) be the uniform kernel.\footnote{$K(x)=I\left(x\in [0,1]\right)$.} Under C\ref{assn:bern-des}-C\ref{assn:spacing} and if $N\times \AVar(\widehat{\tau}_{\HA}(d))$ is uniformly bounded below for all large $N$, we have, for each $\alpha <1$,
      \begin{enumerate}[label=(\roman*)]
      \item $\lim_{N\to\infty}\mathbf{Prob}\left(z_{\frac{\alpha}{2}}\leq \frac{\widehat{\tau}_{\HA}(d)-\textnormal{AME}(d;\eta) }{\sqrt{	\widehat{\textnormal{V}}_{\SAH}(d)}} \leq z_{1-\frac{\alpha}{2}}\right)\geq 1-\alpha$;
      \item additionally under C\ref{assn:homo}, $\lim_{N\to\infty}\mathbf{Prob}\left(z_{\frac{\alpha}{2}}\leq \frac{\widehat{\tau}_{\HA}(d)-\textnormal{AME}(d;\eta) }{\sqrt{	\widehat{\textnormal{V}}_{\HAC}(d)}}\leq z_{1-\frac{\alpha}{2}}\right)\geq 1-\alpha$.
      \end{enumerate}
      \end{prop}
    inherits: ["C1", "C2", "C3", "C4"]
    depends_on: ["C5", "Eq. (15)", "Eq. (18)", "Eq. (19)", "Proposition 3", "Proposition 5", "Proposition 6"]
    readings:
      - choice: "The range of alpha."
        reading: "0 < alpha < 1, as in the statement."
        evidence: "The proof says alpha < 1/2, but its inequalities only use that the lower quantile is negative and the upper one positive, which holds for every alpha in (0,1)."
  - label: "Section 5 HAC-PD"
    kind: "result"
    source: "own"
    statement: |
      Note that the HAC variance estimator can be expressed as
      \begin{equation}
      \widehat{\Sigma}_{\HAC}(d)= (\X' \X)^{-1}\left(  \X' \left(\left(\widehat{e}\widehat{e}'\right) \circ \mathcal{K} \right) \X \right)  (\X' \X)^{-1},
      \end{equation}
      where  $\widehat{e}=\left(\widehat{e}_1, ...., \widehat{e}_n  \right)$, $\mathcal{K}$ is a $n$-by-$n$ symmetric matrix with $\mathcal{K}_{ij}=K(\frac{d_{ij}}{\tilde{d}})$, and $\circ$ denotes the pointwise (Hadamard) matrix product. Denote the eigenvalue decomposition of the matrix $\mathcal{K}$ as $\mathcal{K}=\sum_{i=1}^n \lambda_i v_iv_i'$, where $\{\lambda_i\}_{i=1}^n$ are the eigenvalues and $\{v_i\}_{i=1}^n$ are the eigenvectors. We define $\mathcal{K}^{PD}=\sum_{i=1}^n \max\{\lambda_i,0\} v_iv_i' $, and the corresponding positive semidefinite variance estimator
      \begin{equation}\label{formula:HAC_PD}
      \widehat{\Sigma}_{\HAC}^{\PD}(d)= (\X' \X)^{-1}\left(  \X' \left(\left(\widehat{e}\widehat{e}'\right) \circ\mathcal{K}^{\PD} \right) \X \right)  (\X' \X)^{-1},
      \end{equation}
      We note that $\left(\widehat{e}\widehat{e}'\right) \circ \mathcal{K}^{\PD} $ is a positive semidefinite matrix, and hence so is the estimator $	\widehat{\Sigma}_{\HAC}^{\PD}(d)$.\footnote{This follows from Theorem 7.5.3 in \cite{horn2012matrix}, and the fact that both $\widehat{e}\widehat{e}'$ and  $\mathcal{K}^{\PD}$ are positive semidefinite.} In addition, $	\widehat{\Sigma}_{\HAC}^{\PD}(d)\geq \widehat{\Sigma}_{\HAC}(d)$.\footnote{This follows because $\left(\widehat{e}\widehat{e}'\right)\circ \mathcal{K}^{\PD} - \left(\widehat{e}\widehat{e}'\right)\circ \mathcal{K}=\left(\widehat{e}\widehat{e}'\right)\circ\left( \mathcal{K}^{\PD} - \mathcal{K}\right) $, and  $\mathcal{K}^{\PD} - \mathcal{K}$ is a positive semidefinite matrix. } We shall refer to this positive semidefinite variance estimator as \textit{the HAC-PD estimator}. We investigate its performance in the simulation section. In general, the HAC-PD estimator returns nonnegative variance estimates with little loss in efficiency.
    inherits: []
    depends_on: ["Eq. (18)"]
    readings:
      - choice: "What the inequality between the two estimators means; the text is not a numbered result."
        reading: "The HAC-PD estimator minus the HAC estimator is positive semidefinite, so each diagonal entry is at least as large."
        evidence: "The footnote argues through positive semidefiniteness of the difference of the kernel matrices."
  - label: "C6"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assn}{(Probablistic Assignment)}\label{assn:assignment_obsstudy}
      For all sample sizes $N$,
      \begin{enumerate}[label=(\roman*)]
      \item The  random assignment variables $\{Z_i\}_{i=1}^N$ are jointly independent.
      \item There exists a treatment probability model  $p( \cdot): \mathcal{O} \to [0,1]$ such that
      for each $i\in\node_N$,
      \begin{equation}
      \mathbf{Prob}(Z_i=1)= p(\C)
      \end{equation}
      \item For an $\epsilon\in (0,\frac{1}{2})$ and for all $i\in\node_N$,  $\mathbf{Prob}(Z_i=1)\in (\epsilon,1-\epsilon)$ .
      \end{enumerate}
      \end{assn}
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 6.4 HT estimator"
    kind: "result"
    source: "own"
    statement: |
      Under C\ref{assn:assignment_obsstudy}, one can show that the Horvitz-Thompson estimator with known propensity scores, defined as\footnote{We include the proof in Appendix \ref{Section:HTobsproof}.}
      $$
      \widehat{\tau}_{\HT}^{\obs}(d) = \frac{1}{N}\sum_{i=1}^N \frac{Z_i}{p(\C) } \mu_i(\Y; d) - \frac{1}{N}\sum_{i=1}^N \frac{1-Z_i}{p(\C)} \mu_i(\Y; d).
      $$
      is unbiased for $\textnormal{AME}(d;\eta)$.\footnote{Note that the AME is defined by marginalizing over the independently but not identically distributed assignment variables generated by the assignment mechanism. }
    inherits: ["C6"]
    depends_on: ["Eq. (8)"]
    readings: []
  - label: "Lemma A.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma:1}
      For any function $f: \{0,1\}^N\to \mathbb{R}$ and assuming  $C\ref{assn:bern-des}$, we have:
      \begin{description}
      \item[C\ref{assn:bern-des}.1] $\E\left[Z_i^k f(\mathbf{Z}) \right] = p\E\left[f(1, \mathbf{Z}_{-i}) \right]$ for any positive integer $k$.
      \item[C\ref{assn:bern-des}.2] $\E\left[Z_i^k Z_j^l f(\mathbf{Z}) \right] = p^2\E\left[f(1, 1, \mathbf{Z}_{-(i,j)}) \right]$ for any postive integers $k$ and $l$.
      \end{description}
      \end{lemma}
    inherits: ["C1"]
    depends_on: []
    readings:
      - choice: "Whether the second identity allows i = j."
        reading: "i and j are distinct."
        evidence: "The right side fixes two coordinates and removes the pair (i,j), and the proofs use it with j != i."
  - label: "Lemma A.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma:ht-var}
      Under conditions C\ref{assn:bern-des}-C\ref{assn:local-inf}, the variance of estimator $\widehat{\tau}_{\HT}(d)$ is bounded as follows:
      \begin{align*}
      & \Var\left(\widehat{\tau}_{\HT}(d) \right)
      \leq  \frac{1}{N^2p} \sum_{i=1}^N \E\left[\muit^2\right] + \frac{1}{N^2(1-p)} \sum_{i=1}^N \E\left[ \muic^2 \right] \\
      & + \frac{1}{N^2}\sumij\sum_{a=0}^1\sum_{b=0}^1 (-1)^{a+b}\Big\{ \E\left[\muiab\mujab  \right] - \E\left[\muia\right] \E\left[\mujb\right]\Big\},
      \end{align*}
      and, in addition under C\ref{assn:spacing}, we have that
      \begin{align*}
      \Var\left(\widehat{\tau}_{\HT}(d) \right) = O\left(\frac{1}{N}\right).
      \end{align*}
      \end{lemma}
    inherits: ["C1", "C2", "C3", "C4"]
    depends_on: ["Eq. (11)", "Eq. (12)", "Lemma A.1"]
    readings:
      - choice: "The index set of the covariance sum."
        reading: "Ordered pairs with j in B(i;d) and j != i."
        evidence: "The preamble defines the macro used in the display with the condition j != i, and the compiled PDF prints it."
  - label: "Lemma A.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma:ha-var}
      Consider the estimator $\widehat{\tau}_{\HA}(d)$ defined in (\ref{eq:hajek}). It has the following asymptotic linear expansion:
      \begin{align*}\label{eq:ha-taylor}
      & \widehat{\tau}^{\Taylor}_{\HA}(d) =\textnormal{AME}(d;\eta) + \frac{1}{Np}\sum_{i=1}^N Z_i( \mu_i(\Y(\Z); d) - \bar{\mu}^1(d))  -  \frac{1}{Np}\sum_{i=1}^N (1-Z_i)(\mu_i(\Y(\Z);d)-\bar{\mu}^0(d)).
      \end{align*}
      Such an expansion satisfies $\sqrt{N}( \widehat{\tau}^{\Taylor}_{\HA}(d)-\widehat{\tau}_{\HA}(d))=o_p(1)$.
      \end{lemma}
    inherits: ["C1"]
    depends_on: ["Eq. (15)"]
    readings: []
  - label: "Lemma A.4"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma:ha-var-homo}
      The variance of the linearized Hajek estimator can be expressed as
      \begin{align}
      & \Var(d) \left(\widehat{\tau}_{\HA}^{\Taylor}(d)\right)\\
      =&\frac{1}{N^2p}\sum_{i=1}^N \E\left[\left(\muit- \bar {\mu}^1(d)\right)^2\right] + \frac{1}{N^2(1-p)}\sum_{i=1}^N \E\left[\left(\muic- \bar {\mu}^0(d)\right)^2\right]  \label{LemmaA4:hajekvar1}\\
      -&  \frac{1}{N^2}\sum_{i=1}^N\E^2\left[ \muit - \muic - (\bar{\mu}^1(d) - \bar{\mu}^0(d) )\right]\label{LemmaA4:hajekvar3}\\
      + & \frac{1}{N^2} \sumij\sum_{a=0}^1 \sum_{b=0}^1(-1)^{a+b} \E[\left(\muiab - \bar{\mu}^a(d)\right) \left(\mujab - \bar{\mu}^b(d)\right)] \\
      - & \frac{1}{N^2} \sumij\sum_{a=0}^1 \sum_{b=0}^1 (-1)^{a+b} \E[\muia - \bar{\mu}^a(d)] E[\mujb - \bar{\mu}^b(d)], \label{LemmaA4:hajekvar2}
      \end{align}
      Under conditions C\ref{assn:bern-des}-C\ref{assn:homo}, we have the following variance bound for $\Var \left(\widehat{\tau}_{\HA}^{\Taylor}(d)\right)$:
      \begin{align}
      \tilde{\textnormal{V}}_{\HA}= & \frac{1}{N^2p}\sum_{i=1}^N \E\left[\left(\muit- \bar {\mu}^1(d)\right)^2\right] + \frac{1}{N^2(1-p)}\sum_{i=1}^N \E\left[\left(\muic; d)- \bar {\mu}^0(d)\right)^2\right] \label{LemmaA4:hajekvarb1}\\
      + & \frac{1}{N^2} \sumij\sum_{a,b=0}^1 (-1)^{a+b} \E[\left(\muiab- \bar{\mu}^a(d)\right) \left(\mujab; d) - \bar{\mu}^b(d)\right)].\label{LemmaA4:hajekvarb2}
      \end{align}
      \end{lemma}
    inherits: ["C1", "C2", "C3", "C4", "C5"]
    depends_on: ["Lemma A.3", "Eq. (11)"]
    readings: []
  - label: "Lemma A.5"
    kind: "result"
    source: "cited: ogburn2017causal, Lemmas 1 and 2"
    statement: |
      \begin{lemma}(Ogburn et al. (2020), Lemma 1 and 2)\label{lemma:ogburn-2020-1}
      Consider a set of $N$ units. Let $U_1, \dots, U_N$ be bounded mean-zero random variables with finite fourth
      moments and dependency neighborhoods $\mathcal{B}(i; d)$. If $c_i(d) \leq \tilde{c}$ for all $i$ and $\tilde{c}^2/N \rightarrow 0$, then
      $$
      \frac{\sum_{i=1}^N U_i}{ \sqrt{\Var(\sum_{i=1}^N U_i)}} \rightarrow N(0, 1).
      $$
    inherits: []
    depends_on: []
    readings: []
  - label: "Proposition 5"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}\label{prop:HACvarconsistency}
      If $N\times \tilde{\textnormal{V}}_{\HA}(d)$ is uniformly bounded below for large $N$, then we have
      \begin{equation*}
      \frac{\widehat{\V}_{\HAC}(\widehat{\tau}_{\HA}(d))  - \tilde{\textnormal{V}}_{\HA}(d) }{ \tilde{\textnormal{V}}_{\HA}(d) }\overset{p}{\to}0
      \end{equation*}
      \end{prop}
    inherits: ["C1", "C2", "C3", "C4"]
    depends_on: ["Lemma A.4", "Eq. (18)"]
    readings: []
  - label: "Proposition 6"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}\label{prop:AFH}
      Under C\ref{assn:bern-des}-C\ref{assn:d-bound}, we have,\footnote{The quantity $c_i(d)$ is defined in Section \ref{Section:inference}.}
      \begin{align*}
      & \Var(\hat{\tau}^{\Taylor}_{\HA}(d))  \leq \bar{\textnormal{V}}_{\HA}(d) \\
      & =\frac{1}{N^2}\sum_{i=1}^N c_i(d) \frac{\E[\left(\muit-\bar{\mu}^1(d)\right)^2]}{p} +  \frac{1}{N^2}\sum_{i=1}^N c_i(d) \frac{\E[\left(\muit-\bar{\mu}^0(d)\right)^2]^2}{1-p}.
      \end{align*}
      Define an estimator $\widehat{{\V}}_{\SAH}(d)$:
      \begin{equation}\label{AFHbound}
      \widehat{\V}_{\SAH}(d)=\frac{1}{N^2}\sum_{i=1}^N Z_i c_i(d) \frac{(\mu_i(\Z,d)-\hat{\mu}^1(d))^2}{p^2} +     \frac{1}{N^2}\sum_{i=1}^N (1-Z_i) c_i(d) \frac{(\mu_i(\Z,d)-\hat{\mu}^0(d))^2}{(1-p)^2}.
      \end{equation}
      Provided that $N\times \bar{\textnormal{V}}_{\HA}(d)$ is uniformly bounded below for large $N$, 	$	\widehat{\V}_{\SAH}(d)$ is consistent for $\bar{\V}_{\HA}(d)$:
      \begin{equation*}
      \frac{	\widehat{\V}_{\SAH}(d)-\bar{\textnormal{V}}_{\HA}(d)}{\bar{\textnormal{V}}_{\HA}(d)}\overset{p}{\to} 0.
      \end{equation*}
      \end{prop}
    inherits: ["C1", "C2", "C3", "C4", "C4a"]
    depends_on: ["Lemma A.3", "Eq. (11)", "Eq. (19)"]
    readings: []
  - label: "Prop. 7 estimator class"
    kind: "definition"
    source: "own"
    statement: |
      Consider the following class of estimators, which adjust the treated and control outcomes with a treatment-arm-specific intercepts.
      \begin{equation}
      \widehat{\tau}(\mu_1,\mu_0;d)= \mu_1-\mu_0 +\left( \frac{1}{Np}\sum_{i=1}^n \Z_i(\mu_i(\Y;d)-\mu_1)- \frac{1}{N(1-p)}\sum_{i=1}^n (1-\Z_i)(\mu_i(\Y;d)-\mu_0)\right)
      \end{equation}
      Both the HT estimator and the linearized version of the Hajek estimator have this form: $\widehat{\mu}(d)=	\widehat{\tau}(0,0)$ and $\widehat{\mu}_{\HA}(d)=	\widehat{\tau}(\mutd,\mucd)$. It is in this class of the estimators we discuss the efficiency property of the Hajek estimator. We define the interactive effect quantity mentioned above
      \begin{equation*}
      \Delta(1)=  \frac{1}{N}\sumij\left(\E[\muitt]-\E[\muict]-\left(\E[\muit]-\E[\muic]\right)\right).\footnote{One can also define a similar interactive effect quantity
      \begin{equation*}
      \Delta(0)=  \frac{1}{N}\sumij\left(\E[\muicc]-\E[\muitc]-\left(\E[\muic]-\E[\muit]\right)\right).
      \end{equation*}
      These two quantities are related by the identity $p	\Delta(1)=(1-p)\Delta(0)$. This follows by a calculation
      \begin{align*}
      & N\times\left(p\Delta(1)-(1-p)\Delta(0)\right)=  \sumij \left(p\E[\muitt]+(1-p)\E[\muitc]\right) \\
      & - \sumij  \left(p\E[\muict]+(1-p)\E[\muicc]\right)- \left(\sumij\E[\muit] - \sumij\E[\muic]\right)\\
      & =0 .
      \end{align*}}
      \end{equation*}
    inherits: []
    depends_on: ["Eq. (11)"]
    readings: []
  - label: "Proposition 7"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}
      Under C\ref{assn:bern-des}-C\ref{assn:spacing}, we have, for any scalars $\mu_1$ and $\mu_0$,
      \begin{align}
      &\V\left(	\widehat{\tau}(\mu_1,\mu_0;d) \right)=
      \frac{1}{N^2p}\sum_{i=1}^N \E\left[ \left(\muit- \mu_1\right)^2\right] + \frac{1}{N^2(1-p)}\sum_{i=1}^N \E\left[\left(\muic- \mu_0\right)^2\right]  \\
      -&  \frac{1}{N^2}\sum_{i=1}^N\left(\E\left[\muit - \muic - (\mu_1 - \mu_0 )\right]\right)^2\\
      + & \frac{1}{N^2} \sumij \sum_{a=0}^1 \sum_{b=0}^1  (-1)^{a+b}\E[\left(\muiab - \mu_a\right) \left(\mujab - \mu_b\right)] \\
      - & \frac{1}{N^2}\sumij \sum_{a=0}^1 \sum_{b=0}^1  (-1)^{a+b} \E[\muia -\mu_a] E[\mujb - \mu_b].
      \end{align}
      In particular, we have the following algebraic identity:
      \begin{equation}\label{formula:variance}
      \V\left(	\widehat{\tau}(\mu_1,\mu_0;d) \right)=  \frac{(1-p)p}{N} \left( \frac{\mu_1}{p}+\frac{\mu_0}{1-p}-\left(  \frac{\bar{\mu}_1(d)}{p} + \frac{\bar{\mu}_0(d)}{1-p} +\frac{p\Delta(1)}{p(1-p)} \right)\right)^2+C,
      \end{equation}
      where $C$ is a constant independent of $\mu_1$ and $\mu_0$.
      \end{prop}
    inherits: ["C1", "C2", "C3", "C4"]
    depends_on: ["Prop. 7 estimator class"]
    readings: []
  - label: "C7"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assn}\label{assn:MLE}
      The following properties hold for all sample size $N$ and for all $i\in\node_N$:
      \begin{enumerate}[label=(\roman*)]
      \item (Fixed Dimensionality)The confounder $\C=(o_{1i},...,o_{ki})'$ is of dimension $k$.
      \item (Bounded Confounders) Confouders are uniformly bounded: there exists a constant $U$ such that $\max_{i\in\node_N}||\C||_{\infty}\leq U$.\footnote{$||\cdot||_{\infty}$ is defined as $||\C||_{\infty}=\max_{s=1,...,k}|o_{si}|$.}
      \item (Logistic Model) The assignment probabilites follow a logistic model: for all $i\in\node_N$ there exists a $\theta_0\in\mathbb{R}^k$ such that
      \begin{equation*}
      P(Z_i=1)=p(\C|\theta) = \frac{\exp(\C'\theta_0)}{1+ \exp(\C'\theta_0)}
      \end{equation*}
      \item Compact Parameter Space: $\theta_0\in\Theta_0$ where $\Theta_0\subset \mathbb{R}^k$ is a compact set.
      \item (Nonsingularity) The smallest eigenvalue of $\frac{1}{N}\sum_{i=1}^N \C \C'$ is uniformly bounded below.
      \item The MLE estimator is used to estimate the coefficient vector $\theta$:
      \begin{equation*}
      \widehat{\theta}_{\textnormal{MLE}} = \arg\max_{\theta\in\Theta_0} \sum_{i=1}^N \left(Z_i \C'\theta - \log(1+\exp(\C'\theta))\right).
      \end{equation*}
      \end{enumerate}
      \end{assn}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma A.6"
    kind: "result"
    source: "cited: newey1994large and chang2023design (no theorem number given)"
    statement: |
      \begin{lemma}\label{lemma:logistic}
      Under C\ref{assn:assignment_obsstudy} and  C\ref{assn:MLE}, $\widehat{\theta}_{MLE}-\theta_0 = o_p(1)$ and
      \begin{equation*}
      \widehat{\theta}_{\textnormal{MLE}}-\theta_0 = \left(  \frac{1}{N}\sum_{i=1}^N p(\C|\theta_0)(1-p(\C|\theta_0))\C\C'  \right)^{-1} \frac{1}{N} \sum_{i=1}^N \left( \left(Z_i-p(\C|\theta_0)\right)\C\right)+ o_p(N^{-\frac{1}{2}}).\footnote{We note that the randomness is reasoned over random assignments $Z_i$'s, holding potential outcomes and confoundners as fixed.}
      \end{equation*}
      In particular, 	$\widehat{\theta}_{\textnormal{MLE}}-\theta_0=O_p(N^{-\frac{1}{2}})$.
      \end{lemma}
    inherits: ["C6", "C7"]
    depends_on: []
    readings: []
  - label: "IPW estimator"
    kind: "definition"
    source: "own"
    statement: |
      We defined the following IPW estimator:
      \begin{equation*}
      \widehat{\tau}_{\IPW}(d) = \frac{1}{N}\sum_{i=1}^N \frac{Z_i}{p(\C|\widehat{\theta}_{\textnormal{MLE}}) } \mu_i(\Y; d) - \frac{1}{N}\sum_{i=1}^N \frac{1-Z_i}{1-p(\C|\widehat{\theta}_{\textnormal{MLE}})} \mu_i(\Y; d).
      \end{equation*}
      For brevity, we denote $p\left(\C|\theta_0\right)=p_0(\C)$. We define the following coefficients:
      \begin{equation*}
      \beta_{1,N} = \left(\frac{1}{N}\sum_{i=1}^N p_0(\C)\left(1-p_0(\C)\right)\C\C'\right)^{-1} \left(\frac{1}{N}\sum_{i=1}^N \E[\mu_i(1;d)p_0(\C)\left(1-p_0(\C)\right)\C] \right),
      \end{equation*}
      and,
      \begin{equation*}
      \beta_{0,N} = \left(\frac{1}{N}\sum_{i=1}^N p_0(\C)\left(1-p_0(\C)\right)\C\C'\right)^{-1} \left(\frac{1}{N}\sum_{i=1}^N \E[\mu_i(0;d)p_0(\C)\left(1-p_0(\C)\right)\C] \right).\footnote{Interested readers can check $\beta_{1_N}=\bar{\mu}_1(d)$ and $\beta_{0_N}=\bar{\mu}_0(d)$ when $\C$ only contains an intercept.}
      \end{equation*}
    inherits: ["C6", "C7"]
    depends_on: []
    readings: []
  - label: "C8"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assn}\label{assn:obs_homophily}
      For all sample size $N$,
      \begin{equation*}
      \frac{1}{N}\sum_{i=1}^N \left(\tau_{i}(d;\eta)- \left(\C'\beta_{1,N}-\C'\beta_{0,N}\right)\right) \sum_{j\in  \mathcal{B}(i;d)} \left(\tau_{j}(d;\eta) -\left(\C'\beta_{1,N}-\C'\beta_{0,N}\right)\right)\geq 0.
      \end{equation*}
      \end{assn}
    inherits: []
    depends_on: ["IPW estimator", "Eq. (11)"]
    readings: []
  - label: "Proposition 8"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}
      Define:
      \begin{align*}
      & \widehat{\tau}^{\Taylor}_{\IPW}(d)=\frac{1}{N}\sum_{i=1}^N \C'\beta_{1,N}- \frac{1}{N}\sum_{i=1}^N \C'\beta_{0,N}\\
      & + \frac{1}{N}\sum_{i=1}^n \frac{Z_i\left( \mu_i(\Y;d)-\C'\beta_{1,N} \right)}{p(\C|\theta_0)}-  \frac{1}{N}\sum_{i=1}^n \frac{\left(1-Z_i\right)\left( \mu_i(\Y;d)-\C'\beta_{0,N} \right)}{1-p(\C|\theta_0)}.
      \end{align*}
      Under C\ref{assn:bounded-y}, C\ref{assn:local-inf}, C\ref{assn:spacing}, C\ref{assn:assignment_obsstudy}, and C\ref{assn:MLE},
      \begin{equation}\label{eqn:obs_equivalence}
      \widehat{\tau}^{\Taylor}_{\IPW}(d)-\widehat{\tau}_{\IPW}(d)=o_p(N^{-\frac{1}{2}}).
      \end{equation}
      Define
      \begin{align}
      & \V\left(\widehat{\tau}^{\Taylor}_{\IPW}(d)\right) =
      \frac{1}{N^2}\sum_{i=1}^N\frac{\E\left[ \left(\muit- \C'\beta_{1,N}\right)^2\right]}{p_0(\C)} + \frac{1}{N^2}\sum_{i=1}^N \frac{\E\left[\left(\muic- \C'\beta_{0,N}\right)^2\right]}{1-p_0(\C)}  \\
      -&  \frac{1}{N^2}\sum_{i=1}^N\left(\E\left[\muit - \muic - (\C'\beta_{1,N} - \C'\beta_{0,N} )\right]\right)^2\\
      + & \frac{1}{N^2} \sumij \sum_{a=0}^1 \sum_{b=0}^1 \E[\left(\muiab - \C'\beta_{a,N}\right) \left(\mujab -  \C'\beta_{b,N}\right)] \\
      - & \frac{1}{N^2}\sumij \sum_{a=0}^1 \sum_{b=0}^1  (-1)^{a+b} \E[\muia - \C'\beta_{a,N}] E[\mujb -  \C'\beta_{b,N}].
      \end{align}
      In addition under C\ref{assn:obs_homophily},
      \begin{align*}
      & \V\left(\widehat{\tau}^{\Taylor}_{\IPW}(d)\right) \leq 	\frac{1}{N^2}\sum_{i=1}^N\frac{\E\left[ \left(\muit- \C'\beta_{1,N}\right)^2\right]}{p_0(\C)} + \frac{1}{N^2}\sum_{i=1}^N \frac{\E\left[\left(\muic- \C'\beta_{0,N}\right)^2\right]}{1-p_0(\C)}  \\
      + & \frac{1}{N^2} \sumij \sum_{a=0}^1 \sum_{b=0}^1 \E[\left(\muiab - \C'\beta_{a,N}\right) \left(\mujab -  \C'\beta_{b,N}\right)] \\
      \end{align*}
      Provided that $N\times \V\left(\widehat{\tau}^{\Taylor}_{\IPW}(d)\right)$ is uniformly bounded below for all large $N$, $\widehat{\tau}_{\IPW}(d)$ follows the asymptotic distribution:
      \begin{equation*}
      \frac{\widehat{\tau}_{\IPW}(d)-\textnormal{AME}(d;\eta)}{\sqrt{ \V\left(\widehat{\tau}^{\Taylor}_{\IPW}(d)\right)}}\overset{d}{\to} N(0,1).
      \end{equation*}
      Further more, for each $\alpha < \frac{1}{2}$,
      \begin{enumerate}[label=(\roman*)]
      \item $\lim_{N\to\infty}\mathbf{Prob}(z_{\frac{\alpha}{2}}\leq \left|\frac{\widehat{\tau}_{\HA}(d)-\textnormal{AME}(d;\eta) }{\sqrt{\widehat{\V}^{\obs}_{\SAH}(d)}}\right| \leq z_{1-\frac{\alpha}{2}})\geq 1-\alpha$;
      \item additionally under C\ref{assn:obs_homophily}, $\lim_{N\to\infty}\mathbf{Prob}(z_{\frac{\alpha}{2}}\leq \left|\frac{\widehat{\tau}_{\HA}(d)-\textnormal{AME}(d;\eta) }{\sqrt{\widehat{\V}^{\obs}_{\HAC}(d)}}\right| \leq z_{1-\frac{\alpha}{2}})\geq 1-\alpha$.
      \end{enumerate}
      \end{prop}
    inherits: ["C2", "C3", "C4", "C6", "C7"]
    depends_on: ["C8", "IPW estimator", "Lemma A.6"]
    readings: []
  - label: "Definition 1"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}[$L_2$-NED]
      Let $H_N=\{H_{i,N}, i\in\node_N, N\geq 1\}$ be a random field with $||H_{i,N}||_2
      <\infty$. Let $V_N=\{V_{i,N},i\in\node_N, N\geq 1\}$ be a random field, where $|\node_N|=N$, and let $g_N=\{g_{i,N},i\in\node_N,N\geq 1\}$ be a set of positive constants. Then the random field $H_N$ is said to be $L_2(g_N)$-near-epoch dependent on the random field $V_N$ if, for all $i$,
      \begin{equation}
      ||H_{i,N}-\E[H_{i,N}|\mathcal{F}_{i}(s)]||_2\leq g_{i,N}\psi(s),
      \end{equation}
      for a non-increasing sequence $\psi(s)\geq 0$ with $\lim_{s\to\infty}\psi(s)=0$. $H_N$ is said to be $L_2-$NED on $V_N$ of size $-\lambda$ if $\psi(s)=O(s^{-\mu})$ for some $\mu>\lambda>0$. Further more, if $\sup_{N}\sup_{i\in\node_N}{g_{i,N}}<\infty$, then $H_N$ is said to be uniformly $L_2$-NED on $V_N$.
      \end{definition}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma C.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma:mixingale}
      Let $V_N$ be a set of independent random variables, and $H_N$ be a set of zero-mean $L_2(g_N)$-NED random variables on $V_N$, then $||\E[H_{i,N}|\mathcal{F}_i^c(s)]||_2\leq g_{i,N}\psi(s)$.
      \end{lemma}
    inherits: []
    depends_on: ["Definition 1"]
    readings: []
  - label: "C9"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assn}\label{assn:NED}
      For any $d$-circle average outcomes and for all sample sizes, $\{\mu_i(\Y,d), i\in\mathcal{S}_N\}$ is uniform $L_2$-NED of size -4 on the random field $\{Z_{i}, i\in\mathcal{S}_N\}$.\footnote{Lower-level conditions for establishing the NED property can be found in \cite{jenish2012spatial}. We omit the detail for brevity.}
      \end{assn}
    inherits: []
    depends_on: ["Definition 1"]
    readings: []
  - label: "Lemma C.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma:transformation}
      Under C\ref{assn:bern-des} and C\ref{assn:NED}, for each pair $\mu_1,\mu_0\in\mathbb{R}$, $\{\widehat{\tau}_{i,N}(\mu_1,\mu_0;d), i\in\mathcal{S}_N\}$ is uniform $L_2(g_N^{\tau})$-NED with size $-4$ on the random field $\{Z_{i}, i\in\mathcal{S}_N\}$. We have $g_{i,N}^{\tau}\leq\frac{C}{Np(1-p)}$, where $C$ is independent of $N$, $\mu_1$ and $\mu_0$.
      \end{lemma}
    inherits: ["C1", "C9"]
    depends_on: ["Definition 1", "Prop. 7 estimator class"]
    readings: []
  - label: "Lemma C.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma:covariance_inequality_raw}
      Let $d_{ij}=\gamma(i,j)$ denote the distance between intervention node i and intervention node j.
      Under C\ref{assn:bern-des}, C\ref{assn:bounded-y} and C\ref{assn:NED}, for any $\mu_1$ and $\mu_0$ such that $|\mu_1|<B$ and $|\mu_0|<B$ for some positive constant $B$,
      \begin{equation}
      |\textnormal{Cov}\left(\widehat{\tau}_{i,N}(\mu_1,\mu_0;d),\widehat{\tau}_{j,N}(\mu_1,\mu_0;d)\right)|\leq
      \frac{C(B,p)}{N^2}\psi_d(\frac{d_{ij}}{3})
      \end{equation}
      where $C(B,p)$ denotes a generic constant dependent on $B$ and $p$, and independent of $N$.
      \end{lemma}
    inherits: ["C1", "C2", "C9"]
    depends_on: ["Lemma C.2"]
    readings: []
  - label: "C10"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assn}\label{assn:node_spacing}
      For each radius $s\geq 0$ and all large sample sizes $N$, there exists a $C_b>0$ such that $\sup_{i\in\node_N}|\mathcal{B}_N(i;s)|\leq b(s)$, with $b(s)=C_bs^2$.
      \end{assn}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma C.4"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma:covariance_inequality}
      Under C\ref{assn:bern-des}, C\ref{assn:bounded-y}, C\ref{assn:NED}, and C\ref{assn:node_spacing}, $\E[\hat{\tau}_{\HT}(d)]=\textnormal{AME}(d;\eta)$, and $\Var\left(\hat{\tau}_{\HT}(d)\right)=O(\frac{1}{N})$. Consider the estimator $\widehat{\tau}_{\HA}(d)$ defined in (\ref{eq:hajek}) and its asymptotic linear expansion $ \widehat{\tau}^{\Taylor}_{\HA}(d)$ defined in Lemma \ref{lemma:ha-var},  we have $\sqrt{N}( \widehat{\tau}^{\Taylor}_{\HA}(d)-\widehat{\tau}_{\HA}(d))=o_p(1)$.
      \end{lemma}
    inherits: ["C1", "C2", "C9", "C10"]
    depends_on: ["Eq. (12)", "Eq. (15)", "Lemma A.3"]
    readings: []
  - label: "Lemma C.5"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma:tail}
      Under C\ref{assn:NED} and C\ref{assn:node_spacing}, for any $\{b_N\}_{N=1}^{\infty}$ such that $b_N\to\infty$, we have
      \begin{equation}
      \lim_{N\to\infty}\sup_{i\in\node_N} \sum_{ \{j:d_{ij}>b_N\}}\psi_d(\frac{d_{ij}}{3}) = 0.
      \end{equation}
      \end{lemma}
    inherits: ["C9", "C10"]
    depends_on: []
    readings: []
  - label: "Proposition 9"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}\label{prop:clt_weak_dependence}
      Under C\ref{assn:bern-des}, C\ref{assn:bounded-y}, C\ref{assn:NED}, and C\ref{assn:node_spacing} and if $N\times \AVar(\widehat{\tau}_{\HA}(d))$ is uniformly bounded below for all large $N$, we have,
      \begin{equation}
      \frac{\widehat{\tau}_{\HA}(d)-\textnormal{AME}(d;\eta)}{\sqrt{\AVar(\widehat{\tau}_{\HA}(d))}} \overset{d}{\to} N(0,1).
      \end{equation}
      \end{prop}
    inherits: ["C1", "C2", "C9", "C10"]
    depends_on: ["Lemma C.4"]
    readings: []
  - label: "Lemma C.6"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
      Under C\ref{assn:bern-des}, the variance of the linearized Hajek estimator can be expressed as
      \begin{align}
      & \Var \left(\widehat{\tau}_{\HA}^{\Taylor}(d)\right)\\
      =&\frac{1}{N^2p}\sum_{i=1}^N \E\left[\left(\muit- \bar {\mu}^1(d)\right)^2\right] + \frac{1}{N^2(1-p)}\sum_{i=1}^N \E\left[\left(\muic- \bar {\mu}^0(d)\right)^2\right]  \\
      + & \frac{1}{N^2} \sum_{i=1}^N\sum_{j\not =i}\sum_{a=0}^1 \sum_{b=0}^1(-1)^{a+b} \E[\left(\muiab - \bar{\mu}^a(d)\right) \left(\mujab - \bar{\mu}^b(d)\right)]
      \end{align}
    inherits: ["C1"]
    depends_on: ["Lemma A.3"]
    readings: []
  - label: "Lemma C.7"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma:covariance_ned}
      Under C\ref{assn:bern-des}, C\ref{assn:bounded-y}, C\ref{assn:NED}, for any pair of $i$ and $j$ and for any $\mu_1$ and $\mu_0$ such that $|\mu_1|<B$ and $|\mu_0|<B$ for some positive constant $B$,  we have
      \begin{align}
      ||\widehat{\tau}_{j,N}(\mu_1,\mu_0;d)-\E[\widehat{\tau}_{j,N}(\mu_1,\mu_0;d)|\mathcal{F}_i(s)]||_2\lesssim\begin{cases}
      \frac{1}{N} & \textnormal{ if } s\leq d_{ij}\\
      \frac{1}{N}\psi_d(s-d_{ij}) & \textnormal{ if } s> d_{ij}
      \end{cases},
      \end{align}
      where by using the symbol $\lesssim$ we suppress a constant dependent of B but independent of $N$.  Further,
      \begin{align}
      &||\widehat{\tau}_{i,N}(\mu_1,\mu_0;d)\widehat{\tau}_{j,N}(\mu_1,\mu_0;d)-\E[\widehat{\tau}_{i,N}(\mu_1,\mu_0;d)\widehat{\tau}_{j,N}(\mu_1,\mu_0;d)|\mathcal{F}_i(s)]||_2\\
      \lesssim & \begin{cases}
      \frac{1}{N^2} & \textnormal{ if } s\leq d_{ij}\\
      \frac{1}{N^2}\psi_d(s-d_{ij}) & \textnormal{ if } s> d_{ij},
      \end{cases}.
      \end{align}
      where by using the symbol $\lesssim$ we suppress a constant dependent of B but independent of $N$.
      \end{lemma}
    inherits: ["C1", "C2", "C9"]
    depends_on: ["Lemma C.2"]
    readings: []
  - label: "C11"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assn}\label{assn:kernel}
      The kernel function $K:\mathbb{R}_+\to \mathbb{R}$ has the following properties:
      \begin{enumerate}
      \item $K(0)=1$.
      \item It is supported on $[0,1]$.\footnote{This means that $K(x)=0$ for all $x>1$.}
      \item It is uniformly bounded:  there exists a $K_{max}<\infty$ such that $\sup_{x\in \mathbb{R}_+}|K(x)|<K_{max}$.
      \item It is locally Lipschitz at 0: there exists a $\epsilon\in(0,1)$ and a positive constant $C>0$ such that
      \begin{equation}
      |K(x)-1|\leq C|x|,
      \end{equation}
      for any $x\in [0,\epsilon)$.
      \end{enumerate}
      \end{assn}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma C.8"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma:epsilon}
      Under C\ref{assn:bern-des}, C\ref{assn:bounded-y}, C\ref{assn:NED} and C\ref{assn:node_spacing}. For any pair $i$ and $j$ and for any $\mu_1$ and $\mu_0$ such that $|\mu_1|<B$ and $|\mu_0|<B$ for some positive constant $B$,
      \begin{equation}
      \left|\Cov\left(\widehat{\epsilon}_{i,N}(\mu_1,\mu_0;d),\widehat{\epsilon}_{j,N}(\mu_1,\mu_0;d) \right)\right|\lesssim \frac{1}{N^2}\psi_d\left(\frac{d_{ij}}{3}\right)
      \end{equation}
      where by using the symbol $\lesssim$ we suppress a constant dependent of B but independent of $N$. Moreover,
      \begin{align}
      ||\widehat{\epsilon}_{j,N}(\mu_1,\mu_0;d)-\E[\widehat{\epsilon}_{j,N}(\mu_1,\mu_0;d)|\mathcal{F}_i(s)]||_2\lesssim\begin{cases}
      \frac{1}{N} & \textnormal{ if } s\leq d_{ij}\\
      \frac{1}{N}\psi_d(s-d_{ij}) & \textnormal{ if } s> d_{ij}
      \end{cases},
      \end{align}
      where by using the symbol $\lesssim$ we suppress a constant dependent of B but independent of $N$. Moreover,
      \begin{align}
      &||\widehat{\epsilon}_{i,N}(\mu_1,\mu_0;d)\widehat{\epsilon}_{j,N}(\mu_1,\mu_0;d)-\E[\widehat{\epsilon}_{i,N}(\mu_1,\mu_0;d)\widehat{\epsilon}_{j,N}(\mu_1,\mu_0;d)|\mathcal{F}_i(s)]||_2\\
      \lesssim & \begin{cases}
      \frac{1}{N^2} & \textnormal{ if } s\leq d_{ij}\\
      \frac{1}{N^2}\psi_d(s-d_{ij}) & \textnormal{ if } s> d_{ij},
      \end{cases}.
      \end{align}
      where by using the symbol $\lesssim$ we suppress a constant dependent of B but independent of $N$.
      \end{lemma}
    inherits: ["C1", "C2", "C9", "C10"]
    depends_on: ["Lemma C.3", "Lemma C.7"]
    readings: []
  - label: "Lemma C.9"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma:covcov_inequality}
      Under C\ref{assn:bern-des}, C\ref{assn:bounded-y},  C\ref{assn:NED}, C\ref{assn:node_spacing}, and C\ref{assn:kernel}, for all $i\in\node_N$ and for any $\mu_1$ and $\mu_0$ such that $|\mu_1|<B$ and $|\mu_0|<B$ for some positive constant $B$, we have, uniformly for all $i$ and all sample sizes $N$,
      \begin{enumerate}[label=(\roman*)]
      \item $|\widehat{v}_{i,N}(\mu_1,\mu_0;d,b_N)|\lesssim\frac{b_N^2}{N^2}$ and $\left|v_{i,N}(\mu_1,\mu_0;d,b_N)\right|\lesssim\frac{b_N^2}{N^2}$,
      \item 	If $s> b_N$,
      \begin{equation}
      ||\widehat{v}_{i,N}(\mu_1,\mu_0;d,b_N)-\E[\widehat{v}_{i,N}(\mu_1,\mu_0;d,b_N)|\mathcal{F}_i(s)]||_2\lesssim \frac{1}{N^2}\sum_{j\in \mathcal{B}(i;b_N)}\psi_d(s-d_{ij}),
      \end{equation}
      \item If $s>3b_N$,
      \begin{equation}
      |\textnormal{Cov}\left(\widehat{v}_{i,N}(d,b_N),\widehat{v}_{j,N}(d,b_N)\right)|\lesssim\frac{b_N^2}{N^4}\times\max\{\sum_{\{k: d_{ik} \leq b_N\}}\psi_d(\frac{d_{ij}}{3}-d_{ik}),\sum_{\{l: d_{jl} \leq b_N\}}\psi_d(\frac{d_{ij}}{3}-d_{jl})\},
      \end{equation}
      \end{enumerate}
      where by using the symbol $\lesssim$ we suppress a constant dependent of B but independent of $N$.
      \end{lemma}
    inherits: ["C1", "C2", "C9", "C10", "C11"]
    depends_on: ["Lemma C.8"]
    readings: []
  - label: "C12"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assn}\label{assn:extended_homophily}
      Given a kernel function $K$ and a sequence of bandwidth $\{b_N\}_{N=1}^{\infty}$,
      \begin{equation}
      \lim\inf_{N}\left(\frac{1}{N}\sum_{i=1}^N\sum_{j=1}^N K(\frac{d_{ij}}{b_N})\left(\tau_i(d)-\textnormal{AME}(d;\eta)\right)\left(\tau_j(d)-\textnormal{AME}(d;\eta)\right)\right)\geq 0.\footnote{Note if $b_N$ is fixed and $K$ is the uniform kernel, this reduces to C\ref{assn:homo}.}
      \end{equation}
      \end{assn}
    inherits: []
    depends_on: ["Eq. (8)"]
    readings: []
  - label: "Remark C.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{remark}
      The following lemma shows that some limitation on the correlation of effect heterogeneity when nodes are far apart implies C\ref{assn:extended_homophily}. The lemma is given with a high-level condition. It can be checked when one imposes specific low-level conditions on the majorizing function  (i.e., $\phi_d$ function below.) and on the spacing of intervention nodes.
    inherits: []
    depends_on: ["C12", "Lemma C.10"]
    readings: []
  - label: "Lemma C.10"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
      Under C\ref{assn:bounded-y}, C\ref{assn:node_spacing} and C\ref{assn:kernel}, and
      suppose for all large $N$ and any pair $i$ and $j$ we have
      \begin{equation}
      |\tau_i(d)-\textnormal{AME}(d;\eta)|\times  |\tau_j(d)-\textnormal{AME}(d;\eta)|\leq \phi_d(d_{ij}),
      \end{equation}
      and $\lim_N\sup_{i\in \node_N} \sum_{j\in \mathcal{B}(i,b_N)}\phi_d(d_{ij})\to 0 $ for any $b_N\to\infty$.
      \newline
      We have
      $$\lim\inf_{N}\left(\frac{1}{N}\sum_{i=1}^N\sum_{j=1}^N K(\frac{d_{ij}}{b_N})\left(\tau_i(d)-\textnormal{AME}(d;\eta)\right)\left(\tau_j(d)-\textnormal{AME}(d;\eta)\right)\right)=0.
      $$
    inherits: ["C2", "C10", "C11"]
    depends_on: ["C12"]
    readings: []
  - label: "Proposition 10"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}Let $b_N=o(N^{\frac{1}{6}})$ and $b_N\to\infty$.
      For $\alpha<1$ and under C\ref{assn:bern-des}, C\ref{assn:bounded-y},  C\ref{assn:NED}, C\ref{assn:node_spacing}, C\ref{assn:kernel} and C\ref{assn:extended_homophily},
      \begin{enumerate}[label=(\roman*)]
      \item $N\times\left( \widehat{\V}_{\HAC}(d;b_N)-\widehat{\V}_1(d,b_N)\right)=o_p(1)$.
      \item $N\times\left(\widehat{\V}_1(d;b_N)-\widehat{\V}_2(d,b_N)\right)=o_p(1)$.
      \item $N\times \left(\widehat{\V}_2(d;b_N)- \E[\widehat{\V}_2(d;b_N)] \right)=o_p(1)$.
      \item $\lim\inf_{N}\left(N\times \left(\E[\widehat{\V}_2(d;b_N)]-\AVar\left(\widehat{\tau}_{\HA}(d)\right)\right)\right) \geq 0 $.
      \item $\lim_{N\to\infty}\mathbf{Prob}\left(z_{\frac{\alpha}{2}}\leq \frac{\widehat{\tau}_{\HA}(d)-\textnormal{AME}(d;\eta) }{\sqrt{	\widehat{\textnormal{V}}_{\HAC}(d,b_N)}} \leq z_{1-\frac{\alpha}{2}}\right)\geq 1-\alpha$
      \end{enumerate}
      \end{prop}
    inherits: ["C1", "C2", "C9", "C10", "C11", "C12"]
    depends_on: ["Lemma C.9", "Proposition 9"]
    readings: []
symbols:
  - name: "\\sumij"
    meaning: "macro for \\sum_{i;j\\in\\mathcal{B}(i;d),j\\not =i}: ordered pairs, excluding j = i"
  - name: "\\muit, \\muic"
    meaning: "macros for \\mu_i(\\mathbf{1};d) and \\mu_i(\\mathbf{0};d): circle average with node i treated or control, random in the other assignments"
  - name: "\\muitt, \\muiab"
    meaning: "macros for \\mu_i(\\mathbf{1_i},\\mathbf{1_j};d) and \\mu_i(\\mathbf{a_i},\\mathbf{b_j};d): nodes i and j fixed"
  - name: "\\muia"
    meaning: "macro for \\mu_i(\\mathbf{a};d)"
  - name: "\\HT, \\HA, \\HAC, \\SAH, \\PD, \\IPW, \\Taylor, \\obs"
    meaning: "text labels for the estimators (Horvitz-Thompson, Hajek, and so on) and the linearization"
  - name: "\\C"
    meaning: "the confounder vector of node i"
  - name: "\\node, \\node_N"
    meaning: "the set of intervention nodes"
  - name: "\\V, \\Var, \\AVar"
    meaning: "variance of an estimator over the assignment; AVar is the variance of the linearized Hajek estimator"
```

## Setting as formalized

- **Design.** C1 is `bd p`, Causalean's Bernoulli design with a common `p ∈ (0, 1)` over a finite
  set of intervention nodes. C6 (observational) is the Bernoulli design with node-specific
  propensities.
- **Circle averages.** The analysis never uses the geometry: every result reads only
  `μᵢ(z) = μᵢ(Y(z); d)`, the circle average at distance `d` around node `i`. So the outcome is an
  arbitrary schedule `y : U → (U → Bool) → ℝ`, and `I_ij(d)` and `s_ij(d)` are Causalean's
  `Interferes` and `InterfDep`. The AME is `EATE (bd p) y` and HT is `htEst`. Eq. (8), the
  identity between the AME of circle averages and the circle average of point-level effects, is
  `ame_circleAvg` for a finite set of points.
- **Neighborhoods.** The paper's `B(i; d)` is the set of nodes with `d_ij ≤ h(d)`. In Lean it is any
  family of sets `B(i)` that contains every `j` with `s_ij(d) = 1` (which is C3), and is symmetric
  where the proof needs it.
- **Asymptotics.** Proposition 2 takes a sequence of node sets with `N = n + 1`, outcomes bounded
  by `Y` (C2), at most `c` partners `j` with `s_ij = 1` per node (C4a, which the paper derives from C3
  and C4), and `sd(√N τ̂_HT) ≥ σ_min > 0` for all large `N`, as in the paper.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (8) | AME of circle averages = circle average of point-level effects | Partial: finite outcome space | `ame_circleAvg` |
| Prop 1 | HT is unbiased for the AME | As stated | `E_htEst_eq_EATE` |
| Prop 2 | `(τ̂_HT − AME)/sd ⇒ N(0, 1)` | As stated, under C4a, which C3 and C4 imply | `tendsto_cdf_std_htEst`, `tendsto_cdf_std_htEst_of_forall`; witness `witness_tendsto_cdf_std_htEst` |
| Prop 3 | Hájek CLT | Not formalized | none |
| Prop 4 | coverage | Not formalized | none |
| Section 5, HAC-PD | `K⁺` gives a nonnegative estimate that dominates plain HAC | As stated | `hacPD_nonneg`, `hacPD_ge` |
| Section 6.4 | observational HT estimator | Corrected (finding 3) | `obsHT_counterexample`, `obsHT_corrected` |
| Lemma A.1 | `E[Z_i f] = pE[f(1, Z_{-i})]`, `E[Z_iZ_j f] = p²E[…]` | As stated, for `i ≠ j` as the notation presupposes (finding 9) | `E_ite_mul_eq_update_true`, `E_ite_mul_eq_update_false`, `E_ite_mul_ite_mul_eq_update`, `E_ite_mul_ite_self_mul_eq` |
| Lemma A.2 | HT variance bound and `O(1/N)` | As stated; slips in the proof (finding 6) | `var_htEst_le_moments`, `var_htEst_le_div`, `Cov_shift_zero`; steps `var_htEst_le`, `Cov_htSummand_eq_sum_arm` |
| Lemma A.3 | Hájek linearization | Not formalized; wrong control denominator (finding 4) | none |
| Lemma A.4 | variance of the linearized Hájek estimator; `Ṽ_HA` under C5 | Not formalized; exact identity checked on examples in Python (finding 10) | none |
| Lemma A.5 | dependency-neighborhood CLT (cited) | Not formalized; needs a variance bound (finding 5) | none |
| Prop 5 | HAC consistency | Not formalized | none |
| Prop 6 | SAH bound `V̄_HA`; consistency of `V̂_SAH` | Corrected bound (finding 2); consistency not formalized | `var_htEst_shiftY_le`, `printedVbar_counterexample`, `var_sum_le_nbhd`; witness `witness_var_htEst_two_node` |
| Prop 7 | variance of `τ̂(m₁, m₀)` as a quadratic centred at `K` | Partial: `K` as a covariance; the paper's formula for `K` checked on examples in Python (finding 8) | `tauHat_eq`, `var_tauHat_eq` |
| Prop 8 | observational IPW with estimated propensities | Not formalized; false as printed (finding 1) | none |
| Props 9 and 10, Lemmas C.1 to C.10, Remark C.1, Definition 1, Lemma A.6 | weak dependence; logistic MLE (cited) | Not formalized | none |
| C1 to C12, C4a | conditions | Encoded (C1 to C3, C4a, C6) or asymptotic; C10 fails at radius zero (finding 7) | none |

## Findings

1. **Proposition 8's linearization is wrong (moderate).** Write `pᵢ = p(Cᵢ|θ₀)`,
   `H = (1/N)∑ pᵢ(1 − pᵢ)CᵢCᵢ'`, and `g = (1/N)∑ (1 − pᵢ) E[μᵢ(1)] Cᵢ`. The gradient of the treated
   term in `θ` has expectation `−g`, and the MLE's influence function is
   `H⁻¹(1/N)∑ (Zᵢ − pᵢ)Cᵢ` (the paper's Lemma A.6). So estimating `θ` changes the treated term by
   `−(1/N)∑ (Zᵢ − pᵢ) Cᵢ'H⁻¹g`. The proof has this expansion, and then replaces it by
   `−(1/N)∑ ((Zᵢ − pᵢ)/pᵢ) Cᵢ'β₁` with `β₁ = H⁻¹(1/N)∑ pᵢ(1 − pᵢ) E[μᵢ(1)] Cᵢ`. The factor `1/pᵢ` has
   been moved from inside one sum to inside the other. The two agree when `pᵢ` is constant or the
   model is saturated in `C`, but not in general.

   *Witness.* A scalar covariate `C = x ∈ {1, 2}`, half the nodes each, and `θ₀ = log 2`, so
   `p = 2/3` and `4/5`. No interference, with nodes far enough apart that `B(i; d) = {i}`;
   `μᵢ(0) = 0`; and `μᵢ(1) = x + δ` or `x − δ`, half each within each value of `x`. Then C2, C3, C4,
   C6, C7, and C8 hold (C8 is a mean of squares), and `N·V` is bounded below for each `δ > 0`. Here
   `β₁ = 1`, so the paper's residual is `±δ` and its variance vanishes with `δ`; `H⁻¹g = 255/194`, and
   the true variance does not vanish.

   | `δ` | `N·V(τ̂^L)` as printed, `3δ²/8` | limit of `N·V̂_HAC`, `11δ²/8` | true limit of `N·Var(τ̂_IPW)`, `1/194 + 3δ²/8` |
   |---|---|---|---|
   | 1/10 | 3/800 | 11/800 | 691/77600 |
   | 1/100 | 3/80000 | 11/80000 | 40291/7760000 |

   `√N` times the error of the printed linearization has limiting variance `1/194`, so eq.
   (`eqn:obs_equivalence`) fails. The standardized estimator has limiting standard deviation `1.54` at
   `δ = 1/10` and `11.8` at `δ = 1/100`, not `1`. The HAC interval overcovers at `δ = 1/10`, but at
   `δ = 1/100` the limit of its nominal 95% coverage is `0.250`, and it tends to `0` with `δ`. A
   simulation with the logistic MLE (`N = 100000`, 20000 draws) gave coverage `0.250` at `δ = 1/100`;
   the reviewer's separate one (`N = 40000`, 4000 draws) gave `0.259`. `V̂_SAH` is built on the same
   residuals and is also `O(δ²)`.

   *Checked:* the limits by hand and exactly in `test_prop8_counterexample`. The step from these
   limits to the failure of the CLT and of coverage is by hand. Nothing here is in Lean. The coverage
   claims write `τ̂_HA`; the witness reads `τ̂_IPW`, which is what the proposition is about.

   *Severity.* Moderate: an appendix extension is false, and the HT and Hájek results do not use it.
   A reader who computed these standard errors would get wrong ones. The repair is to use
   `(Zᵢ − pᵢ)Cᵢ'H⁻¹g`, or the usual stacked sandwich variance.

   *Notation slips in the same proposition:* `τ̂_HA` for `τ̂_IPW` in the coverage claims, a missing
   `(−1)^{a+b}` in the first covariance line of the variance and in the bound, and an absolute value
   set against the lower quantile, which is harmless.

2. **Proposition 6's population bound is wrong as printed (minor).** The paper's bound is
   `V̄_HA = (1/N²)∑ᵢ cᵢ (E[(μᵢ(1) − μ̄¹)²]/p + E[(μᵢ(1) − μ̄⁰)²]²/(1 − p))`. The control term should use
   `μᵢ(0)`, and its expectation should not be squared. Counterexample: two non-interfering nodes with
   `B(i) = {i}`, `p = 1/2`, `μ₁(1) = 1`, `μ₂(1) = −1`, `μ₁(0) = 2`, `μ₂(0) = −2`, so `μ̄¹ = μ̄⁰ = 0`. The
   Hájek linearization has variance `9/2`; the printed `V̄_HA` is `2`; the corrected bound is `5`
   (`printedVbar_counterexample`; Python agrees). In this example the failure comes from `μᵢ(1)`
   alone: with `μᵢ(0)` and the square kept the value is `17`. The square is wrong by itself too: with
   `μ(1) = 0`, `μ(0) = ±1/2`, and `p = 1/2`, the variance is `1/8` and the squared form gives `1/16`
   (Python, not Lean).

   Lean proves the corrected bound for any shifts `m₁, m₀`, any symmetric neighborhoods containing the
   dependent pairs, and every `N` (`var_htEst_shiftY_le`), through `Var[∑Xᵢ] ≤ ∑ᵢ |B(i)| Var[Xᵢ]`
   (`var_sum_le_nbhd`). The proof in Appendix A.4 ends with the right bound (an intermediate display
   squares second moments where first moments belong), and the sample estimator `V̂_SAH` has the
   right form. **The proposition's second claim, that `V̂_SAH` is consistent for the bound, is not
   formalized.** Minor rather than nit, because the printed inequality is false.

3. **The observational HT estimator is biased as printed (minor).** Section 6.4 writes the control
   term as `(1 − Zᵢ)μᵢ/p(Cᵢ)`. With one node, `p(C) = 1/4`, and `μ = 1`, its expectation is
   `1 − 3 = −2` while the AME is `0` (`obsHT_counterexample`). With `1 − p(Cᵢ)` it is unbiased for any
   interference (`obsHT_corrected`; Python checks it on three nodes with interference). The proof in
   the HT appendix repeats the slip in its last line. The IPW estimator of Appendix A.6 has
   `1 − p(Cᵢ|θ̂)`, which shows what was meant. Consistency of a variance estimator for the
   observational case is not formalized.

4. **Lemma A.3's expansion has the wrong control denominator (minor; by hand).** The linearized
   estimator divides the control sum by `Np`; the gradient in the proof gives `N(1 − p)`, which
   Lemma A.4 and Proposition 7 use. The difference is a constant times
   `(1/N)∑ (1 − Zᵢ)(μᵢ − μ̄⁰)`, which has mean zero and is of order `N^{-1/2}` in general. So for
   `p ≠ 1/2` the printed claim `√N(τ̂^L − τ̂_HA) = o_p(1)` fails.

5. **Lemma A.5 as quoted has no variance lower bound (minor; by hand).** Take `U₁ = ±1` with equal
   probability and `Uᵢ = 0` for `i > 1`. The variables are bounded, independent, and centred, and the
   standardized sum is `U₁` for every `N`. The paper applies the lemma with `N·Var` bounded below, so
   its results are unaffected. The cited source (Ogburn et al.) was not checked, so this is about the
   quotation.

6. **Lemma A.2 is right; its proof has two slips (nit).** One display prints `1/(Np)` for `1/(N²p)` on
   the treated term, and two displays say `O(1)` where the rate needs `O(1/N)`. Lean proves the
   printed bound with the covariances expanded into potential-outcome moments
   (`var_htEst_le_moments`), and the rate as `Var ≤ c Y²(1/p + 1/(1 − p))/N` (`var_htEst_le_div`). The
   slack in the bound is at least `(1/N²)∑τᵢ²`, and Python finds it to be exactly that.

   *Correction, 2026-12-21.* This finding used to say that the covariance sum includes `j = i` and
   double counts the variance terms. **That was false and is retracted.** The sum is typeset with a
   macro defined as `\sum_{i;j\in\mathcal{B}(i;d),j\not =i}`, so the paper excludes `j = i`. The
   earlier note also placed the `1/(Np)` slip on the control term.

7. **C10 cannot hold at radius zero (nit).** It bounds `|B_N(i; s)|` by `C_b s²` for every `s ≥ 0`, but
   `B_N(i; 0)` contains `i`. Read `C_b(1 + s²)`. Only Propositions 9 and 10 and the lemmas of
   Appendix C use it.

8. **Proposition 7 is right; a display in the discussion after its proof has a slip (nit).** Lean
   proves `τ̂(m₁, m₀) = τ̂_HT − (m₁/p + m₀/(1 − p))(N₁ − Np)/N` (`tauHat_eq`) and
   `Var[τ̂(m₁, m₀)] = (p(1 − p)/N)(u − K)² + C` with `u = m₁/p + m₀/(1 − p)` and
   `K = Cov(τ̂_HT, N₁)/(p(1 − p))` (`var_tauHat_eq`), under C1 alone. By hand, and on examples in Python,
   `K` equals the paper's `μ̄¹/p + μ̄⁰/(1 − p) + Δ(1)/(1 − p)`, and `pΔ(1) = (1 − p)Δ(0)`. The discussion
   after the proof writes `V(τ̂(μ̄₁, μ̄₁))` where `V(τ̂(μ̄₁, μ̄₀))` is meant. The earlier note placed that
   slip in the proposition and reported a duplicated argument; the compiled paper has none.

9. **Lemma A.1's second identity is for `i ≠ j` (remark).** The paper's `Z_{-(i,j)}` presupposes two
   distinct nodes. For `i = j` the factor is `p`, not `p²` (`E_ite_mul_ite_self_mul_eq`). This is a
   reading, not an error, and the earlier verdict "corrected" was too strong.

10. **Lemma A.4's bound is exact at every `N` (remark).** The variance of the linearized Hájek
    estimator equals `Ṽ_HA − (1/N²)∑ᵢ (τᵢ − AME)∑_{j ∈ B(i)}(τ_j − AME)`, where `τᵢ` is node `i`'s
    expected effect and `B(i)` contains `i` (by hand; Python, three random designs). C5 makes the
    subtracted term nonnegative, so `Var ≤ Ṽ_HA` holds exactly, not just in the limit. Lean does not
    state this. The lemma's display also writes `Var(d)(·)` for `Var(·)`.

## Severities

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Proposition 8 | Not formalized | Moderate | finding 1: false as printed; a secondary, appendix claim |
| Proposition 6 | Corrected | Minor | finding 2: the printed bound is false; the proof and the estimator are right |
| Section 6.4 HT estimator | Corrected | Minor | finding 3: biased as printed; easy to repair |
| Lemma A.3 | Not formalized | Minor | finding 4 |
| Lemma A.5 | Not formalized | Minor | finding 5: a missing hypothesis in a quoted lemma |
| Lemma A.2 | As stated | Nit | finding 6: slips in the proof |
| C10 | Not formalized | Nit | finding 7 |
| Proposition 7 | Partial | Nit | finding 8 |
| Lemma A.1 | As stated | Remark | finding 9 |
| Lemma A.4 | Not formalized | Remark | finding 10 |

## Changes of 2026-12-21

Made after an independent re-derivation and an independent back-translation, each error rechecked
against the LaTeX source.

| Label | Before | Now | Reason |
|---|---|---|---|
| Eq. (8) | asStated / none | partialProof / none | Lean has finitely many outcome points; the paper integrates |
| Section 6.4 HT estimator | corrected / nit | corrected / minor | the printed estimator is biased |
| Lemma A.1 | corrected / nit | asStated / remark | `Z_{-(i,j)}` presupposes `i ≠ j` |
| Proposition 6 | corrected / nit | corrected / minor | the printed inequality is false |
| Lemma A.3 | notFormalized / nit | notFormalized / minor | the printed equivalence is false for `p ≠ 1/2` |
| Lemma A.5 | notFormalized / none | notFormalized / minor | false as quoted without a variance bound |
| Proposition 4 | notFormalized / nit | notFormalized / none | the claim that it needs `α < 1/2` was wrong: it holds for every `α` in `(0, 1)` |
| Proposition 8 | notFormalized / nit | notFormalized / moderate | the linearization is wrong |
| C10 | notFormalized / none | notFormalized / nit | fails at radius zero |
| Theorem A.1 | notFormalized / none | removed | it is commented out of the compiled paper |

Two verdicts stayed and their Lean changed. Lemma A.2 (asStated / nit) now has the printed
moment form and the `O(1/N)` rate, which were missing. Proposition 2 (asStated / none) now assumes
the variance lower bound for all large `N`, as the paper does, instead of at every `N`.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Eq. (8) | finitely many outcome points, with arbitrary real weights | circle averages are finite sums in Lean | not in the paper, which integrates; hence partialProof |
| Propositions 1, 2, 6, 7, Lemmas A.1 and A.2 | `0 < p < 1` | the estimators divide by `p` and `1 − p` | regularity the paper's expressions presuppose |
| Section 6.4 (corrected) | `0 < q i < 1` for each node | the same | implied by C6 (iii), which is stronger |
| Proposition 2 | `N = n + 1` along the sequence | indexes the sequence by the number of nodes | implied by the setting (`N → ∞`) |
| Proposition 2, Lemma A.2 (rate) | at most `c` nodes `j` with `s_ij = 1` for each `i`, at every `N` | bounds the dependency degree | C4a, which the paper derives from C3 and C4; the finitely many early `N` cost only a larger `c` |
| Lemma A.1 (C1.2) | `i ≠ j` | the factor is `p` at `i = j` | regularity the paper's `Z_{-(i,j)}` presupposes |
| Lemma A.2 (bound), Proposition 6 | `B(i)` contains every `j` with `s_ij = 1` | drops the uncorrelated pairs | C3 |
| Proposition 6 | `B(i)` is symmetric | each variance is counted `cᵢ` times | implied by the paper's definition through the distance `d_ij` |
| Proposition 7 | at least one node | divides by `N` | implied by the setting |

## Not formalized

- Consistency of `V̂_SAH` (Proposition 6), Propositions 5 and 10: consistency of variance estimators,
  asymptotic; not attempted.
- Proposition 3 and Lemma A.3: a delta-method step around Proposition 2's CLT. The tools exist
  upstream (see "Upstream search"); not attempted.
- Proposition 4: follows from Propositions 3, 5, and 6; not attempted.
- Proposition 8 and Lemma A.6: need the asymptotics of the logistic MLE under independent,
  non-identical assignments; Proposition 8 is also false as printed.
- Proposition 9 and Appendix C: need a CLT for spatial near-epoch-dependent arrays; the search found
  none.
- Lemma A.4: Lemma A.2's computation applied to shifted outcomes; checked in Python only.
- Lemma A.5: cited; Proposition 2 is proved through Rinott's bound instead.

## Upstream search

By the re-derivation reviewer, 2026-12-21; the declarations named were confirmed to exist. Logs are
in `~/data/experiment-lib/logs/upstream-search/`, as
`2026-12-21-wang-samii-chang-aronow-{slutsky,mle,ned,ned2,hac,stein}.txt`.

- **Dependency-graph CLT (Proposition 2):** present. `design_cdf_clt_of_depGraph_growing`
  (`ExperimentLib/Statistics/DesignBased/GrowingDegreeCLT.lean`), used here; Rinott's bound is also in
  PaperLib (`Probability/SteinMethod/DependencyGraph/Rinott.lean`). Log: `stein`.
- **Stochastic order, Slutsky, delta method (Proposition 3, Lemma A.3):** present. `IsBigOp` and
  `IsLittleOp` (`vendor/Causalean/Stat/Limit/Convergence.lean`),
  `finiteDesign_cdf_converging_together`
  (`vendor/Causalean/Experimentation/DesignBased/Slutsky.lean`), and PaperLib's
  `Statistics/Asymptotic/DeltaMethod.lean` (file found, not read). The earlier note said the library
  lacks these; that was wrong. Log: `slutsky`.
- **Logistic MLE asymptotics (Proposition 8, Lemma A.6):** partial. `zEstimator_tendsto_normal`
  (`vendor/Causalean/Stat/MEstimation/ZEstimatorCLT.lean`) and, for a logistic propensity plugged into
  an IPW estimator, `logit_asymp_normal`
  (`ExperimentLib/Papers/ZiglerPapadogeorgou/EstimatedPropensity.lean`). Both assume i.i.d. sampling;
  here the assignments are independent but not identically distributed. Log: `mle`.
- **CLT for spatial near-epoch-dependent arrays (Proposition 9):** absent. Terms `near.?epoch`,
  `mixingale`, `[Jj]enish`, `m.?dependen`, `mixing (CLT|central limit)`,
  `alpha.?mixing.*(CLT|central)`, and `random field`. The nearest are time-series mixing CLTs, such as
  PaperLib's `Statistics/TimeSeries/TriangularMixingCLT.lean`. Logs: `ned`, `ned2`.
- **HAC consistency (Propositions 5 and 10):** partial. `E_hacEst`, `hac_conservative`, and
  `hacEst_posPart_conservative`
  (`ExperimentLib/Papers/WangJetsupphasuk/WangJetsupphasukHAC.lean`) give the expectation and
  conservativeness, not consistency. Log: `hac`.

## Statement grades

Written by the independent back-translation reviewer (2026-12-21), who read only the Lean first. The
corrections changed three entries. The agent that applied them wrote these from the new Lean
statements: `prop_2` (the variance bound now holds for all large `N`), `lemma_A2` (now the printed
moment form), and `lemma_A2_rate` (new). A second reviewer then read the three from the Lean and
agreed with the grades
(`~/data/experiment-lib/logs/jrn-714/batch-1/new-statement-grades.md`). `eq_8_ame` was regraded from "extra hypothesis" to "weaker",
since a general claim is proved only for a finite model.

```yaml
- alias: "eq_8_ame"
  label: "Eq. (8)"
  grade: "weaker"
  back_translation: |
    Let D be any distribution on assignments {0,1}^U, X a FINITE set of outcome points, w_i(x)
    any real weights, Y_x(z) any point outcomes, and mu_i(z) = sum_x w_i(x) Y_x(z). Then
    EATE(D, mu) = (1/N) sum_i sum_x w_i(x) (E_D[Y_x(z^{i<-1})] - E_D[Y_x(z^{i<-0})]).
    The paper takes a two-dimensional outcome space with a measure; finiteness of X is added.
- alias: "prop_1"
  label: "Proposition 1"
  grade: "matched"
  back_translation: |
    For p in (0,1), independent Bernoulli(p) assignment, and every outcome schedule y
    (in particular any circle averages), E[HT] = EATE under that design.
- alias: "prop_2"
  label: "Proposition 2"
  grade: "matched"
  back_translation: |
    Let N = n + 1 for every n >= 0, p in (0,1) fixed, |y_{n,i}(z)| bounded by Y uniformly in n, i and
    z, and at most c nodes j (j = i included) sharing an interfering node with each i. Suppose there is
    a constant s > 0 with sd(sqrt(N) HT_n) >= s for all sufficiently large n. Then the CDF of
    (HT_n - EATE_n)/sd(HT_n) converges to Phi(x) at every real x. The bounded count is C4a, which the
    paper derives from C3 and C4, so the hypotheses are implied by the paper's.
- alias: "hac_pd_nonneg"
  label: "Section 5 HAC-PD"
  grade: "matched"
  back_translation: |
    For every finite index set, real symmetric K = Q Lambda Q' and vector v:
    v' K^PD v >= 0, where K^PD = Q max(Lambda,0) Q'. The regression matrix, residuals and
    sandwich estimator do not appear; the paper's claim follows by substituting
    v_i = (X b)_i e_i.
- alias: "hac_pd_ge"
  label: "Section 5 HAC-PD"
  grade: "matched"
  back_translation: |
    For every real symmetric K and vector v: v' K v <= v' K^PD v.
- alias: "obs_ht_counterexample"
  label: "Section 6.4 HT estimator"
  grade: "counterexample"
  back_translation: |
    With one node treated with probability 1/4 and circle average identically 1, the estimator
    (1/N) sum z_i mu_i/q_i - (1/N) sum (1 - z_i) mu_i/q_i (q_i in both denominators, as printed)
    has expectation -2, while EATE = 0.
- alias: "obs_ht_corrected"
  label: "Section 6.4 HT estimator"
  grade: "repair"
  back_translation: |
    For independent z_i ~ Bernoulli(q_i) with q_i in (0,1) and every outcome schedule y, the HT
    estimator with control denominator 1 - q_i has expectation EATE under that design.
- alias: "lemma_A1_one"
  label: "Lemma A.1"
  grade: "matched"
  back_translation: |
    Under Bernoulli(p), for every node i and f: E[1{z_i=1} f(z)] = p E[f(z^{i<-1})].
    (The paper's Z_i^k equals the indicator for every positive integer k.)
- alias: "lemma_A1_one_ctrl"
  label: "Lemma A.1"
  grade: "side result"
  back_translation: |
    Under Bernoulli(p): E[1{z_i=0} f(z)] = (1-p) E[f(z^{i<-0})].
- alias: "lemma_A1_two"
  label: "Lemma A.1"
  grade: "regularity"
  back_translation: |
    Under Bernoulli(p), for distinct nodes i != j and every f:
    E[1{z_i=1} 1{z_j=1} f(z)] = p^2 E[f(z^{j<-1, i<-1})].
    Distinctness is presupposed by the paper's Z_{-(i,j)}.
- alias: "lemma_A1_two_self"
  label: "Lemma A.1"
  grade: "side result"
  back_translation: |
    Under Bernoulli(p): E[1{z_i=1} 1{z_i=1} f(z)] = p E[f(z^{i<-1})].
- alias: "lemma_A2"
  label: "Lemma A.2"
  grade: "matched"
  back_translation: |
    Under Bernoulli(p), p in (0,1), for every outcome schedule y and any sets B(i) that contain every j
    sharing an interfering node with i:
    Var(HT) <= (1/(N^2 p)) sum_i E[y_i(z^{i<-1})^2] + (1/(N^2 (1-p))) sum_i E[y_i(z^{i<-0})^2]
    + (1/N^2) sum_i sum_{j in B(i), j != i} sum_{a,b in {0,1}} s(a) s(b)
      (E[y_i(z^{j<-b, i<-a}) y_j(z^{j<-b, i<-a})] - E[y_i(z^{i<-a})] E[y_j(z^{j<-b})]),
    with s(1) = 1 and s(0) = -1, so s(a) s(b) = (-1)^{a+b}. No boundedness is assumed.
- alias: "lemma_A2_rate"
  label: "Lemma A.2"
  grade: "matched"
  back_translation: |
    Under Bernoulli(p), p in (0,1), if |y_i(z)| <= Y for all i and z, and for each i at most c nodes j
    (j = i included) share an interfering node with i, then
    Var(HT) <= c Y^2 (1/p + 1/(1-p)) / N.
    The bound holds at every N with a constant free of N, which gives the paper's O(1/N); C3 and C4
    imply the bounded count.
- alias: "lemma_A2_cov_zero"
  label: "Lemma A.2"
  grade: "side result"
  back_translation: |
    Under Bernoulli(p), if i and j share no interfering node, the HT summands of y shifted by any
    arm constants (m1, m0) have zero covariance.
- alias: "prop_6_corrected"
  label: "Proposition 6"
  grade: "repair"
  back_translation: |
    Under Bernoulli(p), for symmetric neighborhoods B(i) containing every j with i ~ j, and any
    constants m1, m0, the HT estimator of the shifted outcomes satisfies
    Var <= (1/N^2) sum_i |B(i)| (E[(y_i(z^{i<-1}) - m1)^2]/p + E[(y_i(z^{i<-0}) - m0)^2]/(1-p)).
    Only the variance bound; consistency of the SAH estimator is not stated.
- alias: "prop_6_counterexample"
  label: "Proposition 6"
  grade: "counterexample"
  back_translation: |
    Two non-interfering nodes, p = 1/2, mu_1 = (1 treated, 2 control), mu_2 = (-1, -2), c_i = 1,
    arm means 0: the linearized Hajek variance is 9/2, the printed bound (treated outcome in the
    control term, expectation squared) is 2, and the corrected bound is 5.
- alias: "prop_6_nbhd"
  label: "Proposition 6"
  grade: "side result"
  back_translation: |
    For any finite design, variables X_i and symmetric neighborhoods B(i) with Cov(X_i, X_j) = 0
    for j outside B(i): Var(sum X_i) <= sum_i |B(i)| Var(X_i).
- alias: "prop_7_estimator"
  label: "Proposition 7"
  grade: "side result"
  back_translation: |
    For N >= 1, p in (0,1) and every assignment:
    tau(m1,m0) = HT - ((m1/p + m0/(1-p))/N) (N_1 - N p), N_1 the number treated.
- alias: "prop_7_var"
  label: "Proposition 7"
  grade: "weaker"
  back_translation: |
    Under Bernoulli(p), N >= 1:
    Var(tau(m1,m0)) = (p(1-p)/N) (m1/p + m0/(1-p) - K)^2 + C,
    K = Cov(HT, N_1)/(p(1-p)), C = Var(HT) - Cov(HT, N_1)^2/(N p(1-p)).
    The paper's moment expansion of the variance is not stated, and K is not identified with
    mubar_1/p + mubar_0/(1-p) + Delta(1)/(1-p).
```

## Proof sketches

Written by the independent re-derivation reviewer (2026-12-21). The Lemma A.2 and Proposition 2
sketches were updated for the Lean statements changed on the same day.

```yaml
- label: "Eq. (8)"
  sketch: |
    A circle average is modelled as a finite weighted sum `∑ₓ wᵢ(x) Yₓ(z)` of point outcomes
    (`circleAvg`), and the AME is Causalean's `EATE` of those averages. `ame_circleAvg` unfolds
    `EATE`, rewrites the difference of the two weighted sums as one double sum over nodes and
    points, and moves the design expectation inside both sums by linearity (`E_sum`,
    `E_const_mul`, `E_sub`). The paper's integral over outcome points is replaced by a finite sum.
- label: "Proposition 1"
  sketch: |
    `E_htEst_eq_EATE` applies Causalean's `htEst_unbiased` to the Bernoulli(`p`) design with the
    constant propensity `p`; `0 < p < 1` gives the nonzero denominators. No restriction on
    interference is used.
- label: "Proposition 2"
  sketch: |
    Summand `i` of the HT estimator depends only on the coins of the nodes that interfere with node
    `i`, so `bernDepGraph` gives a dependency graph whose edges join nodes sharing an interfering
    node, and C4a bounds its degree by `c`. Outcomes bounded by `Y` and `sd(√N τ̂) ≥ σ_min` bound
    each centred, standardized summand by `2Y(1/p + 1/(1 − p))/(σ_min √N)`. Both rate conditions of
    the growing-degree dependency-graph CLT (`design_cdf_clt_of_depGraph_growing`, a corollary of
    Rinott's bound) then vanish, and Proposition 1 identifies the centring with the AME. The paper
    cites the Stein-method lemma of Ogburn et al. and assumes C3 and C4, which imply C4a. The variance lower bound is assumed only for all large `N`: the CLT is proved
    for sequences where it holds at every index (`tendsto_cdf_std_htEst_of_forall`), applied to the
    sequence with the early indices dropped, and transferred back because a shift does not change a limit.
- label: "Section 5 HAC-PD"
  sketch: |
    `K^PD` is built from the spectral decomposition of the symmetric kernel matrix with negative
    eigenvalues replaced by zero (`posPart`). `hacPD_nonneg` and `hacPD_ge` follow because `K^PD`
    and `K^PD − K` are positive semidefinite (`posPart_posSemidef`, `posPart_sub_posSemidef`), for
    every vector `v`. Taking `v` to be the residuals times any row weights gives the paper's claims
    about the estimator, so the Schur product theorem the paper cites is not needed.
- label: "Section 6.4 HT estimator"
  sketch: |
    The printed estimator divides both arms by `p(Cᵢ)`. With one node, `p = 1/4`, and outcome
    constantly `1`, it takes the value `4` or `−4`, so its expectation is `−2` while the AME is `0`
    (`obsHT_counterexample`). The paper's proof has the same denominator in its last line, where
    `E[(1 − Zᵢ)μᵢ]/p(Cᵢ)` does not equal the control mean. Dividing the control arm by
    `1 − p(Cᵢ)` gives Causalean's `htEst`, unbiased by `htEst_unbiased` (`obsHT_corrected`).
- label: "Lemma A.1"
  sketch: |
    The first identity is the factorization of a product design over one coordinate
    (`E_ind_mul_prod`): `E[1{Zᵢ = a} f(Z)]` is the probability of `a` times the expectation of `f`
    with coordinate `i` set to `a`. For two distinct nodes, apply it at `i` and then at `j`
    (`E_ite_mul_ite_mul_eq_update`). With `i = j` the product of indicators is a single indicator,
    so the value is `p`, not `p²`, times the expectation; the paper's notation `Z_{-(i,j)}`
    presupposes `i ≠ j`.
- label: "Lemma A.2"
  sketch: |
    `Var[τ̂_HT]` is `1/N²` times the double sum of covariances of the HT summands. Each diagonal
    term is at most the second moment, which Lemma A.1 evaluates as
    `E[μᵢ(1)²]/p + E[μᵢ(0)²]/(1 − p)` (`E_sq_htSummand`). Off-diagonal terms with no shared
    interfering node vanish because the two summands read disjoint sets of coins (`Cov_shift_zero`),
    leaving the pairs with `j ∈ B(i)`, `j ≠ i`. Writing each summand as a signed sum over the two arms and
    applying the one-coordinate identity at `i` and then at `j` turns each covariance into the paper's
    sum over `(a, b)` (`Cov_htSummand_eq_sum_arm`). The `O(1/N)` rate is a separate step: the corrected
    Proposition 6 bound (`var_htEst_shiftY_le`) with zero shifts has `N` terms, each at most
    `c Y²(1/p + 1/(1 − p))`, and dividing by `N²` leaves `1/N`. The paper instead bounds the terms of the
    display one by one, and prints `O(1)` where `O(1/N)` is meant.
- label: "Proposition 6"
  sketch: |
    The printed bound uses the treated outcome in the control term and squares that expectation.
    Two non-interfering nodes with `p = 1/2`, treated outcomes `±1`, and control outcomes `±2` give
    variance `9/2` against a printed bound of `2` (`printedVbar_counterexample`). The repair writes
    the linearized Hájek estimator as HT on outcomes shifted by arm constants, applies
    `Var[∑ Xᵢ] ≤ ∑ |B(i)| Var[Xᵢ]` for a symmetric neighbourhood system outside which
    covariances vanish (`var_sum_le_nbhd`), and bounds each variance by its second moment
    (`var_htEst_shiftY_le`). Consistency of the sample estimator `V̂_SAH`, the second half of the
    proposition, is not formalized.
- label: "Proposition 7"
  sketch: |
    Pointwise algebra gives `τ̂(m₁, m₀) = τ̂_HT − (m₁/p + m₀/(1 − p))(N₁ − Np)/N` (`tauHat_eq`).
    The variance of a difference then expands, with `Var[N₁] = Np(1 − p)` from `var_sum_coord`, and
    completing the square in `u = m₁/p + m₀/(1 − p)` gives `(p(1 − p)/N)(u − K)² + C` with
    `K = Cov[τ̂_HT, N₁]/(p(1 − p))` (`var_tauHat_eq`). The paper's expression of `K` through the
    arm means and `Δ(1)` is not derived in Lean.
```

## Modules

- `Estimand.lean`: Eq. (8), Proposition 1, Lemma A.1, and the observational HT estimator.
- `Variance.lean`: Lemma A.2, Proposition 6 (corrected bound and counterexample), Proposition 7,
  and the HAC-PD claims.
- `CLT.lean`: Proposition 2.
- `Witness.lean`, `Paper.lean`.

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.WangSamiiChangAronow.Paper` succeeds, and
  `scripts/axcheck.sh WangSamiiChangAronow` passes (2026-12-21).
- `uv run --with pytest pytest tests/test_exact_wang_samii_chang_aronow.py`: 29 passed.
- Reviews, 2026-12-21: an independent re-derivation from the LaTeX and an independent
  back-translation from the Lean. The corrections were then applied by a third agent, which rechecked
  each error against the source. A second reviewer graded the tagged statements added or
  changed in that step and agreed.
- Not checked: the cited sources against their originals, the proofs of Appendix C (read only in
  part), and the paper's formula for the empirical degrees of freedom.
