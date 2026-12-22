# Proof check: Harshaw, Sävje, Eisenstat, Mirrokni & Pouget-Abadie, "Design and analysis of bipartite experiments under a linear exposure-response model" (arXiv:2103.06392)

Lean: `ExperimentLib/Papers/Harshaw/` (namespaces `ExperimentLib.Harshaw` and, for the
B-series files moved from the bipex repository, `Bipartite`). JRN-696 moved the B-series from
`Papers/Bipartite/` into this folder, and its paper-independent model (`BGraph`, ERL, the
pairwise variance estimator, cluster-design exposure moments) to `Core/Model/Bipartite.lean`,
`Core/Model/BipartiteERL.lean`, `Core/Model/BipartiteVarianceEst.lean` and
`Core/Exposure/BipartiteCluster.lean`; qualified names did not change. Sorry-free; `#print axioms` on the 70 aliases shows only
`propext`, `Classical.choice` and `Quot.sound`. Built by the `ExperimentLib.Papers.Harshaw.+`
glob in `lakefile.toml`; `ExperimentLib.lean` does not import it. `Paper.lean` indexes the
numbered results, Assumption 4 and the remarks with Lean content by the paper's numbering
(`Paper.thm_4_3`, `Paper.lemma_B_4`, ...). Python mirror: `tests/test_exact_harshaw.py` (exact `Fraction` enumeration of
independent cluster designs on random small graphs).

Source: arXiv v3 (submitted 2021-12-01), LaTeX source, licence CC BY 4.0. Section and result
numbers below are v3's. Theorem environments are numbered within sections (`macros.tex`:
`\newtheorem{thm}{Theorem}[section]`, with `prop` and `lemma` sharing the counter); Appendix C
restates Prop 7.1 with the separate `manualprop` environment, so its own two propositions are
Prop C.1 (Exposure-Spread) and Prop C.2 (the CS reformulation). There is no Prop C.3. The B-series files call Thm 5.3 "Thm 5.2" in places; this note uses v3's
numbers throughout.

Read from: LaTeX source (`~/data/experiment-lib/papers/2103.06392/main.tex` and the files it inputs,
not `old-tex/` or `tex/proofs.tex`). This backfill read the LaTeX on 2026-12-22. The "Source:" line
above records that the original check also used the LaTeX source; which files it read is
unrecorded. The version, v3, rests on `VERSION.txt` in that folder.

## Summary

The estimator theory is sound in its main lines. ERL is unbiased (Thm 4.1, and Thm 6.1 for
arbitrary responses), its MSE bound (Thm 4.2) holds as printed and sharpens by a factor
`d_out`, and the CLT (Thm 4.3) holds under the printed growth condition. Here it gets an explicit
finite-sample Kolmogorov bound from Rinott's dependency-graph theorem, uniform in the threshold,
and the paper's own Wasserstein argument through Lemma A.4 is proved beside it. The design results (Prop 7.1, Prop C.1) hold, and
elementary guarantees for an abstraction of Algorithm 1 (move test, monotonicity, no infinite
chain of improving moves) are proved.

The variance-estimation section has several errors, most of them found in the B-series and
re-indexed here. Thm 5.1 is false for general designs and true for independent cluster designs;
the printed diagonal coefficient `b_ii` has the wrong sign; Prop 5.2 holds with its
printed `O(|𝓔|/n)` rate once a slip in the definition of `𝓔` is read as intended, but the argument
for it is wrong, since the off-diagonal fallback is not conservative term by term; the Thm 5.3 rate is false as printed;
and the growth conditions of Cor 5.4 and Lemma B.5 have `d_div` and `d_out` transposed. Each is
repaired in Lean. New in this pass: Lemma B.2's bound holds but its counting argument does not
count the right pairs, and, for exposures in `[0, 1]`, Lemma B.3's coefficients satisfy
`|a| + |b| + |c| ≤ 1/(2Δ)`.

## Paper outline

Statements are copied by line range from the LaTeX, with the paper's macros unexpanded
(`\doseht` is ERL, `\outdeg` is $d_o$, `\divdeg` is $d_d$, `\maxcorr` is $k$, `\depdeg` is $D$).

```yaml
estimand: "ATTE, tau = (1/n) sum_i [Y_i(z = 1) - Y_i(z = 0)]"
settings:
  any-design:
    random: "the treatment vector z in {0,1}^m"
    fixed: "graph, weights, potential outcome functions"
    law: "an arbitrary known design (some entries add conditions such as positive exposure variance or Assumption 4)"
    results: ["Proposition 3.1", "Theorem 4.1", "Proposition B.1", "Appendix B.1", "Theorem 5.1", "Theorem 6.1", "§6 Bernoulli-design remark", "§5.1 zero-covariance rule", "§7.1 all-or-nothing exposure variance", "§7.1 A/A-test MSE", "Lemma A.2", "Lemma B.3"]
  cluster-finite:
    random: "one treatment per cluster"
    fixed: "one graph, clustering, potential outcomes"
    law: "independent cluster design, Pr(z = 1) = p"
    results: ["Proposition 7.1", "Algorithm 1", "§7.2 single cluster at φ = 0", "§7.2 penalty term", "Proposition C.1", "Proposition C.2", "Lemma A.1", "Lemma A.3", "Lemma A.4", "Lemma B.2", "Lemma B.4"]
  cluster-sequence:
    random: "one treatment per cluster, in each experiment of the sequence"
    fixed: "a sequence of bipartite experiments (the index is suppressed)"
    law: "independent cluster designs, p bounded away from 0 and 1, cluster size at most k"
    results: ["Theorem 4.2", "Example after Theorem 4.2", "Theorem 4.3", "Remark after Theorem 4.3", "Proposition 5.2", "Theorem 5.3", "Theorem 5.3 rate counterexample", "Corollary 5.4", "Lemma B.5"]
  computation:
    random: "the permutation and wedge samples of Algorithm 1, and the simulated assignments"
    fixed: "the bipartite graph"
    law: "as described in Sections 7.3 and 8"
    results: ["§7 and Appendix C running times and NP-hardness", "§8 simulations"]
results:
  - label: "Linear exposure-response model"
    kind: "definition"
    source: "own"
    statement: |
      In the linear exposure-response model, we suppose that there is a weighted bipartite graph between diversion units and outcomes units, where the edges have non-negative weights $\wij \geq 0$, which we arrange into an $n$-by-$m$ incidence matrix $\weightM$.
      An edge $\wij$ represents the influence of diversion unit $j$ on the outcome units $i$.
      We say that outcome unit $i$ and diversion unit $j$ are \emph{incident} if the weight $w_{i,j}$ is positive.
      The degree of a diversion unit is the number of outcome units it is incident to, and the largest degree among all diversion units is denoted $\divdeg$.
      The degree of an outcome unit is defined similarly and the largest degree among all outcome units is denoted $\outdeg$.
      For simplicity, we assume that each outcome unit has degree at least 1 and the weights incident to an outcome unit are normalized to sum to one, i.e. the rows of the incidence matrix $\weightM$ sum to one.
      We also assume that this weighted bipartite graph is known to the experimenter.
      In many market experiments, the experimenter may construct an approximation of this graph from historical data.
      The \emph{linear exposure assumption} is that the treatment assignments influences the potential outcomes only through a linear combination, which is more structured than arbitrary influence.
      More formally, for each outcome unit $i \in \outunits$, the \emph{exposure} of outcome unit $i$ is
      \[
      \dosei(\zv) = \sum_{j \in \divunits} \wij \zj \enspace,
      \]
      and for all pairs of assignment vectors $\zv$ and $\zv'$ with $\dosei(\zv) = \dosei(\zv')$, we have that $\poi(\zv) = \poi(\zv')$.
      This implies that the neighborhood mapping is such that $\neigh(i) = \{j : \wij > 0\}$.
      The \emph{linear response assumption} is that for each outcome unit, the potential outcome is a linear function of its exposure.
      That is, for each outcome unit $i \in \outunits$, there exists parameters $\incepti$ and $\slopei$ such that
      \[
      \poi(\zv) = \incepti + \slopei \dosei(\zv) \enspace.
      \]
    inherits: []
    depends_on: []
    readings: []
  - label: "Causal estimand"
    kind: "definition"
    source: "own"
    statement: |
      For an individual outcome unit, this contrast is captured by the individual treatment effect, $\itei = \poi(\zv = \onevec) - \poi(\zv = \zerovec)$ for $i \in \outunits$.
      In this paper, we are interested in the Average Total Treatment Effect (ATTE), which is the average contrast between the scenario that all diversion units receive treatment and all diversion units receive control. More precisely, ATTE is defined as
      \[
      \ate
      = \frac{1}{n} \sum_{i=1}^n \itei
      = \frac{1}{n} \sum_{i=1}^n \bracket[\Big]{\poi(\zv = \onevec) - \poi(\zv = \zerovec)}
      \]
    inherits: []
    depends_on: ["Linear exposure-response model"]
    readings: []
  - label: "Cluster design"
    kind: "definition"
    source: "own"
    statement: |
      Some of the analysis in this paper assumes that the treatment is assigned according to a \emph{independent cluster design}, where the diversion units are grouped into clusters and treatment is assigned to an entire cluster.
      More formally, we say that a partition $\cluste{1}, \cluste{2}, \dots, \cluste{\ell}$ of the diversion units is a \emph{clustering}, which we denote as $\clustering = \setb{\cluste{1}, \cluste{2}, \dots, \cluste{\ell}}$.
      That is, all clusters are disjoint and the union of all clusters is set of diversion units $\divunits$.
      Given a clustering $\clustering$, a treatment assignment from the corresponding \emph{independent cluster design} is drawn in the following way: independently for each cluster, we assign all diversion within a cluster to have either treatment $\zi = 1$ with probability $p$ and treatment $\zi = 0$ with probability $1-p$.
      For notational simplicity, we consider the treatment probability $p$ to be fixed for all clusters, but our results extend to the setting where each cluster has its own treatment probability.
      Note that the class of independent cluster designs is completely specified by $\clustering$ and $p$.
    inherits: []
    depends_on: []
    readings: []
  - label: "ERL estimator"
    kind: "definition"
    source: "own"
    statement: |
      We introduce the Exposure Reweighted Linear (\doseht) estimator, which is an unbiased estimator of the ATTE under the linear exposure-response assumption, defined as
      \begin{equation} \label{eq:ht-exposure-def}
      \dhtest
      = \frac{1}{n} \sum_{i=1}^n \poi \paren[\bigg]{ \frac{ \dosei - \Exp{\dosei}}{\Var{\dosei}} }
      \enspace.
      \end{equation}
      The \doseht estimator requires knowledge of the mean and variance of each of the marginal exposure distributions under the treatment design.
      For several commonly used designs such as Bernoulli and independent cluster designs, these exposure characteristics may be computed directly; however, for arbitrary designs, the expectation and variance of the exposures may need to be estimated to high precision using samples drawn from the treatment design.
      We assume here that these exposure characteristics are known exactly.
    inherits: []
    depends_on: ["Linear exposure-response model"]
    readings: []
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[Bounded Potential Outcomes]\label{assumption:bounded-potential-outcomes}
      The potential outcomes are bounded in absolute value $\abs{ \poi(\zv) } \leq \maxpo$, where $\maxpo$ is a constant.
      \end{assumption}
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[Design Conditions] \label{assumption:design}
      The treatments assignments are distributed according to an independent cluster design, where the probability of treatment $p$ is bounded away from $0$ and $1$ by a constant in the asymptotic sequence.
      Additionally, the sizes of clusters are bounded by $\maxcorr$, a constant in the asymptotic sequence.
      \end{assumption}
    inherits: []
    depends_on: ["Cluster design"]
    readings: []
  - label: "Assumption 3"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}\label{assumption:mse-rate}
      The normalized variance of the \doseht estimator $n \cdot \Var{\dhtest}$ is bounded away from zero asymptotically.
      \end{assumption}
    inherits: []
    depends_on: ["ERL estimator"]
    readings: []
  - label: "Variance estimator"
    kind: "definition"
    source: "own"
    statement: |
      Our approach to constructing a variance estimator will be to construct simple weighting estimators for each of the $\Cov{\dhtesti, \dhtestj}$ terms.
      These weighting estimators will be expressed as $\covestij = \poi \poj R_{i,j}(\dosei, \dosej)$, where $\poj \poj$ is the product of observed outcomes and $R_{i,j}(\dosei, \dosej)$ is a weighting function which takes the observed exposures as inputs, such that
      our variance estimator will be the simple average of these weighted products of outcomes:
      \[
      \erlvarest
      \triangleq \frac{1}{n^2} \sum_{i=1}^n \sum_{j=1}^n \covestij
      \triangleq \frac{1}{n^2} \sum_{i=1}^n \sum_{j=1}^n \poi \poj R_{i,j}(\dosei, \dosej) \enspace.
      \]
      The first type is when the covariance between unit-level estimators $\Cov{\dhtesti, \dhtestj}$ is known to be zero.
      In particular, the linear response assumption implies that $\Cov{\dhtesti, \dhtestj} = 0$ when $\Cov{\dosei, \dosej} = 0$.
      Therefore, we set the weighting function $R_{i,j}(\dosei, \dosej)$ to be exactly zero whenever $\Cov{\dosei, \dosej} = 0$, which means that $\covestij = 0$.
      The second type is the non-zero, off-diagonal terms: $\Cov{\dhtesti, \dhtestj} \neq 0$ and $i \neq j$.
      For these pairs, we define the overall weighting function $R_{i,j}(\dosei, \dosej)$ to be
      \[
      R_{i,j}(\dosei, \dosej)
      = Q_{i,j}(\dosei, \dosej) - S_{i,j}(\dosei, \dosej)
         \enspace,
      \]
      where the two weighting functions $Q_{i,j}(\dosei, \dosej)$ and $S_{i,j}(\dosei, \dosej)$ are defined as
      \begin{align}
          Q_{i,j}(\dosei, \dosej) &= \frac{\dosei - \Exp{\dosei}}{\Var{\dosei}} \cdot \frac{\dosej - \Exp{\dosej}}{\Var{\dosej}} ,\\
          S_{i,j}(\dosei, \dosej) &= a_{i,j} \paren{\dosei \dosej - \Exp{\dosei \dosej}}
          + b_{i,j} \paren{\dosei - \Exp{\dosei}}
          + c_{i,j} \paren{\dosej - \Exp{\dosej}} \enspace,
      \end{align}
      and the coefficients $a_{i,j}$, $b_{i,j}$, $c_{i,j}$ are obtained as solutions to the system of linear equations:
      \[
      \covmatij \begin{bmatrix}
      a_{i,j} \\
      b_{i,j} \\
      c_{i,j}
      \end{bmatrix}
      =
      \begin{bmatrix}
      \Var{\dosei \dosej} & \Cov{\dosei, \dosei \dosej} & \Cov{\dosej, \dosei \dosej} \\
      \Cov{\dosei \dosej, \dosei} & \Var{\dosei} & \Cov{\dosej, \dosei} \\
      \Cov{\dosei \dosej, \dosej} & \Cov{\dosei, \dosej} & \Var{\dosej}
      \end{bmatrix}
      \begin{bmatrix}
      a_{i,j} \\
      b_{i,j} \\
      c_{i,j}
      \end{bmatrix}
      =
      \begin{bmatrix}
      1 \\
      0 \\
      0
      \end{bmatrix}
      \enspace.
      \]
      In principle, we could use the same functions $Q_{i,j}(\dosei, \dosej)$ and $S_{i,j}(\dosei, \dosej)$ as for the off-diagonal terms, but the system of equations is underdetermined, so the coefficients $a_{i,j}$, $b_{i,j}$, and $c_{i,j}$ are not uniquely determined.
      To address this, we set $c_{i,i} = 0$ when $i = j$, and obtain the coefficients $a_{i,i}$ and $b_{i,i}$ as solutions to the system of linear equations:
      \[
      \covmatii \begin{bmatrix}
      a_{i,i} \\
      b_{i,i}
      \end{bmatrix}
      =
      \begin{bmatrix}
      \Var{\dosei^2} & \Cov{\dosei^2, \dosei} \\
      \Cov{\dosei^2, \dosei} & \Var{\dosei} \\
      \end{bmatrix}
      \begin{bmatrix}
      a_{i,i} \\
      b_{i,i}
      \end{bmatrix}
      =
      \begin{bmatrix}
      1 \\
      0
      \end{bmatrix}
      \enspace.
      \]
    inherits: []
    depends_on: ["Linear exposure-response model", "ERL estimator"]
    readings:
      - choice: "which pairs get weight zero"
        reading: "R_{i,j} = 0 when Cov(x_i, x_j) = 0, including inside the estimators of Theorem 5.1, Theorem 5.3 and Proposition 5.2"
        evidence: "Section 5.1 states the rule as part of the definition of R_{i,j}, and Appendix B's proof of Proposition B.1 uses it"
  - label: "Assumption 4"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[Non-degenerate Exposures]\label{assumption:non-degenerate-exposures}
      For each pair of outcome units $i, j \in [n]$, the joint distribution of their exposures $\dosei, \dosej$ satisfies the non-degeneracy condition $\det(\covmatij) > 0$.
      \end{assumption}
      In the case of a single exposure (i.e. $i = j$), the condition states that $\dosei$ and $\dosei^2$ are non-perfectly correlated random variables, which occurs exactly when $\dosei$ is supported on at least three distinct values.
      Typically, it may be possible to ensure this condition holds through careful selection of the experimental design; however, such a condition cannot be satisfied when an outcome unit is incident to only a single diversion unit, as only two exposures are ever observed in that case.
    inherits: []
    depends_on: ["Variance estimator"]
    readings:
      - choice: "which pairs the minimum and the condition range over"
        reading: "all ordered pairs, with the 2-by-2 matrix of (x_i, x_i^2) when i = j and the 3-by-3 matrix of (x_i, x_j, x_i x_j) otherwise"
        evidence: "lines after Assumption 4 and the definition of Delta treat single and distinct exposures separately"
  - label: "Delta"
    kind: "definition"
    source: "own"
    statement: |
      To this end, we define $\Delta = \min_{i,j \in [n]} \det(\covmatij)$ to be the smallest non-degeneracy measure amongst all distinct pairs ($i \neq j$) of exposures and single exposures ($i=j$).
    inherits: []
    depends_on: ["Assumption 4"]
    readings: []
  - label: "Proposition 3.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}\label{prop:ate-under-linear-exposure-response}
      Under the linear exposure-response assumption, the ATTE is
      $ \ate = \frac{1}{n} \sum_{i=1}^n \slopei $.
      \end{prop}
    inherits: ["Linear exposure-response model"]
    depends_on: ["Causal estimand"]
    readings: []
  - label: "Theorem 4.1"
    kind: "result"
    source: "own"
    statement: |
      Suppose the design is such that each exposure has positive variance, $\Var{\dosei} > 0$.
      Under the linear response assumption, the \doseht estimator is unbiased for the ATTE: $\Exp{\dhtest} = \ate$.
    inherits: ["Linear exposure-response model"]
    depends_on: ["ERL estimator", "Proposition 3.1"]
    readings: []
  - label: "Theorem 4.2"
    kind: "result"
    source: "own"
    statement: |
      Under Assumptions~\ref{assumption:bounded-potential-outcomes} and \ref{assumption:design}, the mean squared error of the \doseht estimator is bounded as
      $ \Exp{ \paren{\dhtest - \ate}^2 } = \bigO[\big]{\divdeg \outdeg^3 / n} $.
      Thus, the estimator is consistent if $\divdeg \outdeg^3 = \littleO{n}$.
    inherits: ["Linear exposure-response model"]
    depends_on: ["Assumption 1", "Assumption 2", "ERL estimator", "Lemma A.1", "Lemma A.3"]
    readings:
      - choice: "what the alias of the finite bound matches"
        reading: "E (tau-hat - tau)^2 <= (k d_d d_o / n) [M (2 + d_o/(p(1-p)))]^2"
        evidence: "the finite-sample bound displayed at the end of the proof in Appendix A.2; the theorem prints only its O() form"
  - label: "Example after Theorem 4.2"
    kind: "result"
    source: "own"
    statement: |
      We now discuss a setting where this condition $\divdeg \outdeg^3 = \littleO{n}$ holds.
      Suppose that each diversion unit has fixed degree $\divdeg$, which is a constant with respect to $m$ and $n$.
      The average degree of an outcome unit is then $\bar{\outdeg} = \divdeg m/n$.
      Assuming that the maximum outcome degree $\outdeg$ is within a constant factor of the average, this yields that the term $ \outdeg = \bigO{m/n}$.
      Using that the diversion degrees are constant, we get that $\divdeg \outdeg^3 = \littleO{n}$ if $m = \littleO{n^{4/3}}$.
      Thus, in graphs with constant diversion degrees where the edges are roughly evenly distributed between outcome units, the premise of Theorem~\ref{thm:consistency} holds when $m$ grows at a rate slower than $n^{4/3}$.
    inherits: ["Linear exposure-response model"]
    depends_on: ["Theorem 4.2"]
    readings:
      - choice: "what the constancy assumptions bound"
        reading: "d_d bounded in n and d_o <= C d_d m/n"
        evidence: "the text says d_d is constant and d_o is within a constant factor of the average"
  - label: "Theorem 4.3"
    kind: "result"
    source: "own"
    statement: |
      Under Assumptions~\ref{assumption:bounded-potential-outcomes}, \ref{assumption:design}, and \ref{assumption:mse-rate}, and supposing that $\divdeg^4 \outdeg^{10} = \littleO{n}$, the \doseht estimator is asymptotically normal:
      \[
      \frac{\dhtest - \ate}{\sqrt{\Var{\dhtest}}} \xrightarrow[]{d} \mathcal{N}(0, 1) \enspace.
      \]
    inherits: ["Linear exposure-response model"]
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 3", "ERL estimator", "Lemma A.1", "Lemma A.3", "Lemma A.4"]
    readings: []
  - label: "Remark after Theorem 4.3"
    kind: "result"
    source: "own"
    statement: |
      If we ensure positivity of the exposures through some other means, then the growth conditions can be weakened.
      For example, assuming that $\Var{\dosei} \geq c > 0$, the growth conditions are relaxed to $\divdeg^4 \outdeg^{4} = \littleO{n}$.
    inherits: ["Linear exposure-response model", "Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Theorem 4.3"]
    readings:
      - choice: "what c is"
        reading: "a constant in the asymptotic sequence, uniform over units"
        evidence: "c is introduced for the whole sequence, and the relaxed condition needs it uniform"
  - label: "Proposition B.1"
    kind: "result"
    source: "own"
    statement: |
      Under the linear response assumption, $\covestij = \poi(\zv) \poj(\zv) R_{i,j}(\dosei, \dosej)$ is an unbiased estimator for the individual covariance term $\Cov{\dhtesti, \dhtestj}$ if the coefficients $a_{i,j}, b_{i,j}, c_{i,j}$ in the weighting function $S_{i,j}(\dosei,\dosej)$ satisfy the system of linear equations:
      \[
      \covmatij \begin{bmatrix}
      a_{i,j} \\
      b_{i,j} \\
      c_{i,j}
      \end{bmatrix}
      =
      \begin{bmatrix}
      \Var{\dosei \dosej} & \Cov{\dosei, \dosei \dosej} & \Cov{\dosej, \dosei \dosej} \\
      \Cov{\dosei \dosej, \dosei} & \Var{\dosei} & \Cov{\dosej, \dosei} \\
      \Cov{\dosei \dosej, \dosej} & \Cov{\dosei, \dosej} & \Var{\dosej}
      \end{bmatrix}
      \begin{bmatrix}
      a_{i,j} \\
      b_{i,j} \\
      c_{i,j}
      \end{bmatrix}
      =
      \begin{bmatrix}
      1 \\
      0 \\
      0
      \end{bmatrix}
      \enspace.
      \]
    inherits: ["Linear exposure-response model"]
    depends_on: ["Variance estimator"]
    readings:
      - choice: "which pairs, and where the coefficients need to exist"
        reading: "any pair whose coefficients solve the system (for i = j with c_{i,i} = 0), or with Cov(x_i, x_j) = 0"
        evidence: "the statement is conditional on the system, and the proof treats the zero-covariance case first"
  - label: "Appendix B.1"
    kind: "result"
    source: "own"
    statement: |
      \paragraph{Distinct Outcome Units $(i \neq j)$} Note that the matrix in the linear system above is the 3-by-3 covariance matrix of the exposures $\dosei$, $\dosej$ and their product $\dosei \dosej$. Recall that we have defined this matrix to be $\covmatij$. A unique solution exists if and only if $\det(\covmatij) > 0$, which is the say that the generalized variance of $\dosei$, $\dosej$, and $\dosei \dosej$ is nonzero.
      In this case, the solution coefficients may be explicitly derived via Cramer's rule for solving linear systems as
      \begin{align*}
      a_{i,j} & = \frac{\Var{\dosei} \Var{\dosej} - \Cov{\dosei,\dosej}^2}{\det(\covmatij)}, \\
      b_{i,j} & = \frac{\Cov{\dosei,\dosej} \Cov{ \dosei \dosej, \dosej} - \Var{\dosej} \Cov{\dosei \dosej, \dosei}}{\det(\covmatij)},\\
      c_{i,j} & = \frac{\Cov{\dosei,\dosej} \Cov{ \dosei \dosej, \dosei} - \Var{\dosei} \Cov{\dosei \dosej, \dosej}}{\det(\covmatij)}
      \enspace.
      \end{align*}
      In this case, the solution to the coefficients may be obtained as
      \[
      a_{i,i} = \frac{\Var{\dosei}}{\det(\covmatii)}, \quad
      b_{i,i} = \frac{\Cov{\dosei, \dosei^2}}{\det(\covmatii)}, \quad
      c_{i,i} = 0
      \quad
      \text{where} \quad
      \det(\covmatii) = \Var{\dosei} \Var{\dosei^2} - \Cov{\dosei, \dosei^2}^2
      \enspace.
    inherits: ["Linear exposure-response model"]
    depends_on: ["Variance estimator", "Assumption 4"]
    readings: []
  - label: "Theorem 5.1"
    kind: "result"
    source: "own"
    statement: |
      Under Assumption~\ref{assumption:non-degenerate-exposures} and the linear response assumption, the variance estimator of the \doseht point estimator is unbiased, i.e.
      $
      \Exp{\erlvarest}
      = \Var{\dhtest}
      $.
    inherits: []
    depends_on: ["Assumption 4", "Variance estimator", "Proposition B.1"]
    readings:
      - choice: "whether a design class is inherited"
        reading: "none: the statement names only Assumption 4 and linear response"
        evidence: "the theorem text lists its assumptions, and Section 5 does not restrict the design before it"
  - label: "Proposition 5.2"
    kind: "result"
    source: "own"
    statement: |
      Let $\mathcal{E} = \setb{ (i,j) \in \outunits \times \outunits : \det(\covmatii) = 0}$ be the pairs of outcome units for which Assumption~\ref{assumption:non-degenerate-exposures} is not satisfied.
      Consider the alternative variance estimator $\erlvarest'$ defined by the new weighting function:
      \[
      R'_{i,j}(\dosei, \dosej)
      = \left\{
           \begin{array}{ll}
           R_{i,j}(\dosei, \dosej) &\text{if } (i,j) \notin \mathcal{E} \\
          Q_{i,j}(\dosei, \dosei) &\text{if } (i,j) \in \mathcal{E} \text{ and } i = j\\
           \frac{1}{2} \paren{R'_{i,i}(\dosei, \dosei) + R'_{j,j}(\dosei, \dosej)} &\text{if } (i,j) \in \mathcal{E} \text{ and } i \neq j\\
           \end{array}
        \right.
        \enspace.
      \]
      Then, under Assumptions~\ref{assumption:bounded-potential-outcomes} and \ref{assumption:design}, then normalized alternative variance estimator is conservative in expectation with bounded bias: $0 \leq \Exp{n \cdot \erlvarest'} - n \cdot \Var{\dhtest} = \bigO{\abs{\mathcal{E}} / n}$.
      Thus, the normalized alternative variance estimator is asymptotically unbiased if $\abs{\mathcal{E}} = \littleO{n}$.
    inherits: ["Linear exposure-response model"]
    depends_on: ["Assumption 1", "Assumption 2", "Variance estimator"]
    readings:
      - choice: "the set E"
        reading: "pairs with det(Sigma_{i,j}) = 0, not det(Sigma_{i,i}) = 0 as printed"
        evidence: "the same sentence calls them the pairs for which Assumption 4 is not satisfied, and the case i != j of R' needs them"
      - choice: "R'_{j,j}(x_i, x_j)"
        reading: "R'_{j,j}(x_j, x_j)"
        evidence: "the text before the proposition writes R_{j,j}(x_j, x_j)"
  - label: "Theorem 5.3"
    kind: "result"
    source: "own"
    statement: |
      \[
      \Exp[\Big]{\paren[\big]{n \cdot \Var{\dhtest} - n \cdot \erlvarest}^2}
      = \bigO[\Big]{ \frac{1}{n} \cdot \paren[\Big]{\divdeg^3 \outdeg^7 + \frac{1}{\Delta^2}}}
      \enspace.
      \]
      Thus, the normalized variance estimator is consistent if $\divdeg^3 \outdeg^7 = \littleO{n}$ and $\Delta = \omega \paren{n^{-1/2}}$.
    inherits: ["Linear exposure-response model"]
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 4", "Delta", "Variance estimator", "Lemma B.2", "Lemma B.3", "Lemma B.4"]
    readings: []
  - label: "Theorem 5.3 rate counterexample"
    kind: "result"
    source: "own"
    statement: |
      \[
      \Exp[\Big]{\paren[\big]{n \cdot \Var{\dhtest} - n \cdot \erlvarest}^2}
      = \bigO[\Big]{ \frac{1}{n} \cdot \paren[\Big]{\divdeg^3 \outdeg^7 + \frac{1}{\Delta^2}}}
      \enspace.
    inherits: ["Linear exposure-response model", "Assumption 1", "Assumption 2", "Assumption 4"]
    depends_on: ["Theorem 5.3", "Delta"]
    readings:
      - choice: "what this label covers"
        reading: "the failure of the printed rate; the paper has no statement of its own under this name"
        evidence: "it is the label of a paper_not_formalized command in Paper.lean"
  - label: "Corollary 5.4"
    kind: "result"
    source: "own"
    statement: |
      Under Assumptions~\ref{assumption:bounded-potential-outcomes}-\ref{assumption:non-degenerate-exposures} and further supposing that $\outdeg^4 \divdeg^{10} = \littleO{n}$ and $\Delta = \omega \paren{n^{-1/2}}$, a Wald-type confidence interval using the proposed variance estimator is asymptotically valid:
      \[
      \lim_{n \rightarrow \infty}
      \Pr \paren[\Big]{ \ate \in \bracket[\Big]{ \dhtest \pm \Phi^{-1}(1 - \alpha/2) \sqrt{\erlvarest}}  } = 1 - \alpha \enspace.
      \]
    inherits: ["Linear exposure-response model"]
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Delta", "Theorem 4.3", "Theorem 5.3", "Lemma B.5"]
    readings: []
  - label: "Theorem 6.1"
    kind: "result"
    source: "own"
    statement: |
      Let the potential outcome functions be arbitrary functions of the exposures: $\poi(\zv) = \poi(\dosei)$.
      Then, the expectation of the \doseht estimator is
      \[
      \Exp{\dhtest}
      = \frac{1}{n} \sum_{i=1}^n \tilde{\beta}_i %\paren[\Big]{ \frac{\Cov{ \dosei, \poi(\dosei) }}{\Var{\dosei}} }
      \enspace,
      \]
      where $\tilde{\beta}_i$ is the coefficient of the exposure $\dosei$ in an OLS regression of $\poi$ on $\dosei$: $\tilde{\beta}_i = \frac{\Cov{ \dosei, \poi }}{\Var{\dosei}} $.
    inherits: []
    depends_on: ["ERL estimator"]
    readings:
      - choice: "positivity of exposure variances"
        reading: "Var(x_i) > 0 for every i"
        evidence: "the display divides by Var(x_i)"
  - label: "§6 Bernoulli-design remark"
    kind: "result"
    source: "own"
    statement: |
      The first scenario is when the design very closely approximates the Bernoulli design so that exposures have mean $1/2$ and concentrate around $0$ and $1$.
      When the design is exactly Bernoulli, one can verify that the regression-based estimand is exactly equal to the ATTE, which matches the  intuition from the no-interference setting.
    inherits: []
    depends_on: ["Theorem 6.1", "Causal estimand"]
    readings:
      - choice: "what 'exactly Bernoulli' refers to"
        reading: "independent Bernoulli assignment of the diversion units (the reading behind the Lean tag)"
        evidence: "elsewhere the paper uses Bernoulli for unit-level randomization; the preceding sentence, on exposures concentrating at 0 and 1, supports the other reading, Bernoulli exposures, so the text does not settle it"
  - label: "§5.1 zero-covariance rule"
    kind: "result"
    source: "own"
    statement: |
      The first type is when the covariance between unit-level estimators $\Cov{\dhtesti, \dhtestj}$ is known to be zero.
      In particular, the linear response assumption implies that $\Cov{\dhtesti, \dhtestj} = 0$ when $\Cov{\dosei, \dosej} = 0$.
      Therefore, we set the weighting function $R_{i,j}(\dosei, \dosej)$ to be exactly zero whenever $\Cov{\dosei, \dosej} = 0$, which means that $\covestij = 0$.
    inherits: ["Linear exposure-response model"]
    depends_on: ["ERL estimator"]
    readings:
      - choice: "design class"
        reading: "any design"
        evidence: "Section 5.1 states it from linear response alone"
  - label: "Proposition 7.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}\label{prop:corr_cluster_instance}
      For each pair of diversion units $i,j \in \divunits$, define the value $\omega_{i,j} \in \Reals$ as
      \begin{equation} \label{eq:corr-clustering-weights}
      \omega_{i,j}
      = \paren{1 + \phi} \sum_{k=1}^m w_{k,i} w_{k,j}
      - \phi \paren[\Big]{\sum_{k=1}^m w_{k,i}} \paren[\Big]{\sum_{k=1}^m w_{k,j}} \enspace,
      \end{equation}
      where $w_{k,i}$ is the weight of the edge between the $k$th outcome unit and the $i$th diversion unit.
      \ref{eq:cluster_objective} is equivalent to the following clustering problem:
      \begin{equation}\label{eq:corr_clustering_obj}\tag{\corrclust}
      \max_{\text{clusterings } \clustering }
      \quad \sum_{\cluste{r} \in \clustering} \sum_{i, j \in \cluste{r}} \omega_{i,j}
      \enspace.
      \end{equation}
      \end{prop}
    inherits: ["Linear exposure-response model"]
    depends_on: ["Cluster design", "Exposure-Design objective"]
    readings:
      - choice: "upper limit of the sums over k"
        reading: "the n outcome units, not m as printed"
        evidence: "the text defines w_{k,i} with k an outcome unit, and the last display of the proof in Appendix C sums to n"
  - label: "Exposure-Design objective"
    kind: "definition"
    source: "own"
    statement: |
      We propose choosing a cluster design which maximizes the following objective function:
      \begin{equation}\label{eq:cluster_objective}\tag{\exposuredesign}
      \max_{\text{clustering } \clustering}
       \quad \sum_{i=1}^n \bracket[\bigg]{\Var{\dosei} - \phi \sum_{i \neq j} \Cov{ \dosei, \dosej}}
      \end{equation}
      The variance and covariance of the exposures above are with respect to the random treatment assignments of the corresponding independent cluster design.
      The first term in the objective is the sum of the exposure variances, so maximizing this term will encourage large exposure variances.
      The second term penalizes positive correlation between exposures, and maximizing it encourages small correlation.
      The correlation penalizing parameter $\phi \geq 0$ controls the relative emphasis between large exposure variances and small exposure correlations.
    inherits: []
    depends_on: ["Cluster design"]
    readings: []
  - label: "Algorithm 1"
    kind: "result"
    source: "own"
    statement: |
      We now describe a local search heuristic for optimizing \exposuredesign.
      The local search is initialized with the singleton clustering and iteratively seeks to improve the clustering.
      In each iteration, the algorithm loops through random pairs of diversion units $i,j \in \divunits$ and moves diversion unit $j$ to the cluster currently containing diversion unit $i$ if that change improves the objective value, subject to a user-defined constraint on the clusters.
      The local search algorithm is presented more formally below as Algorithm~\ref{alg:local-search}.
      \begin{algorithm}[H]
          \caption{Local Search($\weightM, \phi, \maxcorr, T$, cluster constraints)} \label{alg:local-search}
          Initialize singleton clustering $\clustering = \setb{ \setb{1}, \setb{2}, \dots \setb{m} }$ \\
          \For{iterations $t = 1 \dots T$}{
              Choose a uniformly random permutation $\pi$ on the diversion units. \\
              \For{diversion units $i \in \pi$}{
                  Randomly select a diversion unit $j$ with probability proportional to $\paren{\weightM^\tran \weightM}_{i,j}$ \\ %$= \sum_{k=1}^n w_{k,i} w_{k,j}$. \\ % \quad (wedge sampling) \\
                  Let $\cluste{}$ and $\cluste{}'$ be the clusters containing diversion units $i$ and $j$, respectively. \\
                  \If{moving $j$ from cluster $\cluste{}'$ to $\cluste{}$ increases objective value \& satisfies user-defined constraints}{
                      Move diversion unit $j$ from cluster $\cluste{}'$ to $\cluste{}$. \\
                  }
              }
          }
          \Return{clustering $\clustering$}
      \end{algorithm}
    inherits: []
    depends_on: ["Exposure-Design objective"]
    readings:
      - choice: "what is claimed"
        reading: "no theorem; the Lean proves properties of an abstraction (monotone accepted moves, no infinite improving chain)"
        evidence: "the paper calls it a heuristic and states no guarantee"
  - label: "§7.1 all-or-nothing exposure variance"
    kind: "result"
    source: "own"
    statement: |
      Consider a naive design that places equal probability on two treatment vectors: either all diversion units receive treatment ($\zv = \onevec$) or all diversion units receive control ($\zv = \zerovec$).
      Under this design, all of the exposure variances are 1, which is the largest possible variance.
    inherits: ["Linear exposure-response model"]
    depends_on: []
    readings:
      - choice: "treatment coding"
        reading: "z in {0,1}"
        evidence: "Section 3.1 fixes binary treatments in {0,1}"
  - label: "§7.1 A/A-test MSE"
    kind: "result"
    source: "own"
    statement: |
      As an illustration to motivate this heuristic, consider the scenario where all of the individual treatment effects are zero, i.e. the response functions are of the form $\poi(\dosei) = \incepti$.
      Studies of these sort are sometimes called uniformity trails or A/A tests.
      In this scenario, one may derive the MSE of the \doseht estimator as
      \[
      \Exp{\paren{ \dhtest - \ate}^2 } =
      \frac{1}{n^2} \bracket[\Bigg]{
          \sum_{i=1}^m \incepti^2 \frac{1}{\Var{\dosei}}
          + 2 \sum_{i < j} \incepti \inceptj \frac{\Cov{\dosei, \dosej} }{\Var{\dosei} \Var{\dosej}}
      } \enspace.
      \]
    inherits: ["Linear exposure-response model"]
    depends_on: ["ERL estimator"]
    readings:
      - choice: "upper limit of the sums"
        reading: "n outcome units, not m as printed"
        evidence: "alpha_i is indexed by outcome units"
  - label: "§7.2 single cluster at φ = 0"
    kind: "result"
    source: "own"
    statement: |
      When $\phi = 0$, then the emphasis is placed entirely on increasing individual exposure variance; this is typically undesirable, as the optimal solution is often a single cluster containing all diversion units, which results in a design where either all diversion units receive treatment or all diversion units receive control.
    inherits: ["Linear exposure-response model"]
    depends_on: ["Exposure-Design objective"]
    readings: []
  - label: "§7.2 penalty term"
    kind: "result"
    source: "own"
    statement: |
      Finally, we remark that it is impossible to induce a negative correlation between exposures in the class of independent cluster designs, so the second term of the objective attains its maximum when the exposures are uncorrelated.
    inherits: ["Linear exposure-response model"]
    depends_on: ["Exposure-Design objective", "Cluster design"]
    readings: []
  - label: "Dependency neighborhoods"
    kind: "definition"
    source: "own"
    statement: |
      Let $\erre{1}, \erre{2}, \dots \erre{n}$ be random variables indexed by the integers $[n]$ and collect these random variables into the set $\mathcal{A} = \setb{a_i : i \in [n]}$.
      For each variable $a_i$, we define the \emph{dependency neighborhood} as
      \[
      \depNi \subset \mathcal{A} \text{ such that } a_i \text{ is jointly independent of the variables }  \mathcal{A} \setminus \depNi
      \enspace.
      \]
      In other words, a random variable $a_i$ is jointly independent of all variables not contained in its dependency neighborhood, but is dependent on variables contained in its dependency neighborhood.
      We take the convention that $i \in \depNi$ and so that each dependency neighborhood as cardinality at least 1.
      A measure of dependence between the random variables is the \emph{maximum dependency degree}, which is $\depdeg = \max_{i \in [n]} \abs{\depNi}$.
      For the remainder of the proof, we focus our discussion of dependency neighborhoods and degrees to the collection of errors of the individual treatment effects,
      \[
      \erre{1} = \itee{1} - \dhteste{1},
      \quad \erre{2} = \itee{2} - \dhteste{2},
      \quad \dots
      \quad \erre{n} = \itee{n} - \dhteste{n} \enspace.
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma A.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lem:dependence-degree-bound}
      The dependency degree of the individual treatment effect errors is bounded by $\depdeg \leq \maxcorr \divdeg \outdeg$ .
      \end{lemma}
    inherits: ["Assumption 2"]
    depends_on: ["Dependency neighborhoods", "Linear exposure-response model"]
    readings: []
  - label: "Lemma A.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lem:dose-variance-lower-bound}
      If each pair of treatment assignments is non-negatively correlated, then each exposure variance is lower bounded as $\Var{\dosei} \geq \frac{p (1-p)}{\outdeg}$.
      \end{lemma}
    inherits: ["Linear exposure-response model"]
    depends_on: []
    readings:
      - choice: "marginal assignment probability"
        reading: "Pr(z_j = 1) = p for every j"
        evidence: "the last step of the proof uses it"
  - label: "Lemma A.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lem:ite-error-moments}
      The $s$th moment of the error of the individual treatment effect estimates is bounded by
      \[
      \Exp{ \abs{\itei - \dhtesti}^s }
      \leq \bracket[\Bigg]{\maxpo \paren[\Big]{2 + \frac{\outdeg}{p(1-p)}}}^s \enspace.
      \]
      \end{lemma}
    inherits: ["Assumption 1", "Assumption 2", "Linear exposure-response model"]
    depends_on: ["Lemma A.2"]
    readings: []
  - label: "Lemma A.4"
    kind: "result"
    source: "cited: ross2011, Theorem 3.6 (printed as Lemma 3.6)"
    statement: |
      \begin{lemma}[Lemma 3.6 of \citet{ross2011fundamentals}] \label{lem:steins-method}
      Let $\erre{1}, \erre{2}, \dots \erre{n}$ be random variables such that $\Exp{\erri^4} < \infty$, $\Exp{\erri} = 0$, $\sigma^2 = \Var{\frac{1}{n} \sum_{i=1}^n \erri}$, and define $X = \paren{\frac{1}{n} \sum_{i=1}^n \erri} / \sigma$.
      Then for a standard normal $Z \sim \mathcal{N}(0,1)$, we have
      \[
      d_W(X,Z) \leq
      \frac{D^2}{\sigma^3 n^3} \sum_{i=1}^n \Exp{\abs{\erri}^3}
      + \sqrt{\frac{28}{\pi}} \cdot \frac{\depdeg^{3/2}}{n^2 \sigma^2} \sqrt{ \sum_{i=1}^n \Exp{\erri^4} }
      \enspace,
      \]
      where $\depdeg$ is the maximum dependency degree of the random variables and $d_W(\cdot, \cdot)$ is the Wasserstein distance.
      \end{lemma}
    inherits: []
    depends_on: ["Dependency neighborhoods"]
    readings: []
  - label: "Lemma B.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma:covest-dep-degree-bound}
      The dependency degree of individual covariance estimator errors
      is at most $\depdegvar \leq 4 (\maxcorr \divdeg \outdeg)^2$.
      \end{lemma}
    inherits: ["Linear exposure-response model", "Assumption 2"]
    depends_on: ["Dependency neighborhoods", "Variance estimator", "Lemma A.1"]
    readings: []
  - label: "Lemma B.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma:bounded-var-coeff}
      For each pair of outcome units $i,j \in [n]$, the absolute values of the coefficients in the weighting function $S_{i,j}(\dosei, \dosej)$ are bounded in magnitude as $\max \setb{ \abs{a_{i,j}}, \abs{b_{i,j}}, \abs{c_{i,j}}} \leq 2 / \Delta$.
      \end{lemma}
    inherits: ["Linear exposure-response model", "Assumption 4"]
    depends_on: ["Variance estimator", "Delta"]
    readings: []
  - label: "Lemma B.4"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma:mse-bound-on-covest}
      The variance of an individual covariance estimator is bounded by
      \[
      \Var{\covestij} \leq C \maxpo^4 \paren[\Bigg]{ \paren[\Big]{\frac{\outdeg}{p(1-p)}}^4 + \frac{1}{\Delta^2} }
      \]
      for some absolute constant $C$.
      \end{lemma}
    inherits: ["Linear exposure-response model", "Assumption 1", "Assumption 2", "Assumption 4"]
    depends_on: ["Lemma A.2", "Lemma B.3", "Delta", "Variance estimator"]
    readings: []
  - label: "Lemma B.5"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma:ratio-var-estimator}
      Under Assumptions~\ref{assumption:bounded-potential-outcomes}, \ref{assumption:design}, \ref{assumption:mse-rate}, and \ref{assumption:non-degenerate-exposures} and further supposing that $\outdeg^3 \divdeg^7 = \littleO{n}$ and $\Delta = \omega \paren{n^{-1/2}}$, the ratio of the variance estimator and the true estimator converges to 1 in probability: $\frac{\Var{\dhtest}}{\erlvarest} \xrightarrow[]{p} 1$.
      \end{lemma}
    inherits: ["Linear exposure-response model"]
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Delta", "Theorem 5.3"]
    readings: []
  - label: "Proposition C.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{equation}\label{eq:exposure_spread_obj}\tag{\textsc{Exposure-Spread}\xspace}
      \max_{\text{clusterings } \clustering}
      \Exp[\Bigg]{\sum_{i=1}^n \paren[\Bigg]{\dosei - \paren[\Big]{ \frac{1}{n} \sum_{j=1}^n \dosej} }^2}
      \enspace,
      \end{equation}
      where the expectation is with respect to the treatment vector $\zv \in \setb{\pm 1}^m$ drawn according to the independent cluster design given by $\clustering$.
      The quantity in the expectation is a measure of the spread of the exposures.
      \begin{prop}\label{prop:more-general-clustering-obj}
      Up to additive and multiplicative constants, \ref{eq:exposure_spread_obj} is equivalent to \exposuredesign when the trade-off parameter is set to $\phi = 1/(n-1)$.
      \end{prop}
    inherits: ["Linear exposure-response model"]
    depends_on: ["Cluster design", "Exposure-Design objective"]
    readings:
      - choice: "coding of z"
        reading: "z in {+1,-1}^m, as the display of Exposure-Spread says"
        evidence: "the definition of the objective states it"
  - label: "Proposition C.2"
    kind: "result"
    source: "own"
    statement: |
      Let $G = (V,E)$ be a graph where each edge $e = (i,j) \in E$ has two \emph{non-negative} weights: $w_{in}(i,j)$ and $w_{out}(i,j)$.
      Given a clustering $\clustering$, an edge $e = (i,j)$ is said to be \emph{in-cluster} if $i$ and $j$ are in the same cluster and \emph{out-cluster} otherwise.
      The objective function for a given clustering is given by
      \begin{equation}\tag{\corrclustCS}
          \sum_{\substack{\text{in-cluster} \\ \text{edges } e}} w_{in}(e)
          + \sum_{\substack{\text{out-cluster} \\ \text{edges } e}} w_{out}(e)
      \begin{prop}
      Our formulation \corrclust may be viewed as an instance of \corrclustCS with a large additive constant.
      More precisely, let $w_{in}(i,j) = \max\{0, \omega_{i,j} \}$ and $w_{out}(i,j) = \min \{0, \omega_{i,j} \}$.
      For a clustering $\clustering$, we have that the objectives are related by
      \[
      \sum_{\cluste{r} \in \clustering} \sum_{i, j \in \cluste{r}} \omega_{i,j}
      - \sum_{i=1}^n \sum_{j=1}^n \min \{0, \omega_{i,j} \}
      = \sum_{\substack{\text{in-cluster} \\ \text{edges } e}} w_{in}(e)
          + \sum_{\substack{\text{out-cluster} \\ \text{edges } e}} w_{out}(e)
      \]
      \end{prop}
    inherits: []
    depends_on: ["Proposition 7.1"]
    readings: []
  - label: "§7 and Appendix C running times and NP-hardness"
    kind: "result"
    source: "own"
    statement: |
      Given that weighted maximization correlation clustering is NP-Hard \citep{CGV05clustering}, it is reasonable to presume that our formulation \corrclust is also computationally hard.
      However, these computational complexity considerations are beyond the scope of this paper.
      Performance improvements are obtained by computing the correlation clustering weights $\omega_{i,j}$ only when they are needed to evaluate changes in the objective.
      In particular, the first term of \eqref{eq:corr-clustering-weights} is an inner product whose computation scales with the sparsity of the bipartite graph and the second term is the product of sums which may be pre-computed.
    inherits: []
    depends_on: ["Algorithm 1"]
    readings:
      - choice: "where these claims are"
        reading: "both are in Section 7; Appendix C states neither"
        evidence: "a search of app-design.tex finds no running-time or NP-hardness claim"
  - label: "§8 simulations"
    kind: "result"
    source: "own"
    statement: |
      The variance estimator is unbiased in Simulations~1 and 2, which aligns with Theorem~\ref{thm:variance-estimate}; however, because the empirical variance estimate is used, the blue line is close to (but not exactly) the true variance.
    inherits: []
    depends_on: ["Theorem 5.1"]
    readings:
      - choice: "what stands for the section"
        reading: "one representative sentence; Section 8 has no numbered result"
        evidence: "the section is empirical"
symbols:
  - name: "tau"
    meaning: "the ATTE; tau_i is unit i's all-or-nothing effect"
  - name: "k"
    meaning: "maximum cluster size (\\maxcorr), a constant; also used as an outcome-unit index in Proposition 7.1 and Lemma B.2"
  - name: "d_d, d_o"
    meaning: "maximum degrees of diversion and of outcome units"
  - name: "D"
    meaning: "maximum dependency degree of the errors; D_V that of the covariance-estimator errors"
  - name: "a_i"
    meaning: "the error tau_i - tau-hat_i in Appendix A; a_{i,j} is a coefficient of the variance estimator"
  - name: "Sigma_{i,j}"
    meaning: "covariance matrix of (x_i, x_j, x_i x_j) for i != j, and of (x_i, x_i^2) for i = j"
  - name: "z_C"
    meaning: "cluster assignment coded +1/-1 in the dependency arguments, while z_j is 0/1 elsewhere"
```

## Setting as formalized

`Core/Model/Bipartite.lean` and `Core/Exposure/BipartiteCluster.lean`.

- **Graph.** `BGraph O D`: weights `wᵢⱼ ≥ 0` from outcome units `O` to diversion units `D` with
  row sums 1; exposures `xᵢ(z) = ∑ⱼ wᵢⱼ zⱼ`. Linear responses `linY x α β`, `yᵢ = αᵢ + βᵢ xᵢ`.
- **Design.** `cdesign p`: independent Bernoulli(`p`) treatments of the clusters `clus : D → C`;
  `G.xc clus` is the exposure under it. It is definitionally the product design that PaperLib's
  dependency-graph machinery uses.
- **Estimator.** `tauI P X Y i = yᵢ (xᵢ − E xᵢ)/Var xᵢ`, `erl` its mean over `O`.
- **Dependency.** `G.dep clus i`: the outcome units sharing a cluster with `i`; `G.supp clus i`:
  the clusters `i` touches. Degrees `outdeg`, `divdeg`; cluster size bound `κ`.
- **Asymptotics.** `BipSeq`: a sequence of graphs, clusterings, `p`, `α`, `β`, with `P`, `X`,
  `Y`, `est`, `tau`, `V`, `vhat`. Convergence in probability is Causalean's `TendstoInProb`.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Prop 3.1 | ATTE = mean slope under linearity | Holds | `Bipartite.atte_linear` |
| Thm 4.1 | ERL unbiased | Holds | `Bipartite.erl_unbiased`, `E_erl_linear` |
| Lemma A.1 | dependency degree `≤ κ d_div d_out` | Holds | `Bipartite.card_dep_le` |
| Lemma A.2 | `Var xᵢ ≥ p(1−p)/d_out` if assignments are non-negatively correlated | Holds, any design | `Var_x_ge_of_cov_nonneg`, `Var_x_ge_paper`; cluster form `Bipartite.Var_xc_ge` |
| Lemma A.3 | `|τ̂ᵢ − βᵢ| ≤ M(2 + d_out/(p(1−p)))`, moment bound | Holds | `moment_le`, `Bipartite.abs_tauI_sub_le` |
| Thm 4.2 | MSE `≤ κ d_div d_out (M(2+d_out/pq))²/n` | Holds as printed; sharpens to `κ d_div d_out M² d_out/(pq n)` | `mse_le_paper`, `Bipartite.mse_le` |
| Thm 4.2 (asymptotic) | consistent if `d_div d_out³ = o(n)` | Holds; `d_div d_out² = o(n)` suffices | `erl_consistent_paper`, `erl_consistent` |
| Thm 4.3 | CLT under `d_div⁴ d_out¹⁰ = o(n)` | Holds, with an explicit uniform rate | `erl_clt_rate`; finite `erl_kolmogorov`, `erl_kolmogorov_floor`; limit `Bipartite.erl_clt` (a corollary of `erl_clt_rate`, `CLTLimit.lean`) |
| Thm 4.3 (proof) | Wasserstein bound and limit | Holds | `erl_wasserstein`, `erl_wasserstein_tendsto`; variance floor `erl_wasserstein_var_floor` |
| Remark after 4.3 | `d_div⁴ d_out⁴ = o(n)` suffices if `Var xᵢ ≥ v > 0` | Holds | `erl_clt_var_floor` |
| Lemma A.4 | Ross's Wasserstein bound | Holds under pairwise dependency neighbourhoods (finding 10) | `Bipartite.ross_wasserstein_le`; alternative: Rinott's Kolmogorov bound (alias `Paper.lemma_A_4_replacement`) |
| Assumption 4 | `det Σᵢᵢ > 0` | Characterized | `detD_eq_zero_iff`: `= 0` iff `xᵢ` takes at most two values; `detDiag_eq_zero_of_single` (aliases `Paper.assumption_4_diag`, `Paper.assumption_4_single`) |
| App B.1 | closed-form coefficients | `b_ii` sign is wrong | `Bipartite.paper_diag_solves_iff`, `solves_C` |
| Prop B.1 | `ĉᵢⱼ` unbiased for `Cov(τ̂ᵢ, τ̂ⱼ)` | Holds | `Bipartite.E_covHat` |
| Thm 5.1 | `V̂` unbiased | False for general designs; holds for cluster designs | `Bipartite.Thm51.varHatZ_biased_of_uncorrelated`, `Bipartite.varHatZ_unbiased_cluster` |
| Prop 5.2 | fallback estimator conservative, excess `O(|𝓔|/n)` | Holds under cluster designs with `𝓔` read as `det Σᵢⱼ = 0`, excess `≤ 4M²|𝓔|/n`; the term-by-term argument is false (finding 9) | `Bipartite.fallback_excess_le_cluster`, `fallback_asymp_unbiased`, `fallback_conservative_cluster`, `paper_fallback_anticonservative`; repaired fallback `varHat'_excess_le_cluster`, `excess_tight` |
| Lemma B.2 | `D_V ≤ 4(κ d_div d_out)²` | Counting step holds; printed argument miscounts | `card_touchPairs_le` (counting only) |
| Lemma B.3 | `|a|, |b|, |c| ≤ 2/Δ` | Holds for exposures in `[0, 1]`, with `|a| + |b| + |c| ≤ 1/(2Δ)` | `abs_coef_le_paper`, `abs_coef_le`, `Bipartite.coef_sum_le` |
| Lemma B.4 | `Var ĉᵢⱼ ≤ C M⁴((d_out/pq)⁴ + 1/Δ²)` | Holds with `C = 2` | `Var_covHat_le_paper`, `Var_covHat_le` |
| Thm 5.3 | `E(nV − nV̂)² = O((d_div³ d_out⁷ + Δ⁻²)/n)` | Printed rate false; consistent under `d_div³ d_out³/(Δ² n) → 0` | `Bipartite.varHat_mse_le`, `varHat_consistent`; counterexample family in `harshaw-thm53-rate.md` (Python) |
| Lemma B.5 | `Var τ̂/V̂ → 1` under `d_out³ d_div⁷ = o(n)` | Exponents transposed relative to Thm 5.3; formalized conditionally: given consistency of `n V̂` and `n Var τ̂ ≥ c`, `V̂/Var τ̂ → 1` (both tails) | `Bipartite.vhat_ratio` (hypothesis `hcons`, supplied by `varHat_consistent`) |
| Cor 5.4 | Wald interval covers at `1 − α` under `d_out⁴ d_div¹⁰ = o(n)` | Exponents transposed relative to Thm 4.3; holds under the corrected conditions | `Bipartite.ci_valid` |
| Thm 6.1 | `E τ̂` under arbitrary responses | Holds | `Bipartite.E_erl` |
| §5.1 rule | `Cov(xᵢ, xⱼ) = 0` implies `Cov(τ̂ᵢ, τ̂ⱼ) = 0` | False for general designs | `Bipartite.ZeroCov.zero_cov_rule_fails` |
| §6 remark | Bernoulli-design statement | False | `Bipartite.Sec6.erl_bern_ne_atte` |
| §7.1 remark | all-or-nothing exposure variance | Is `1/4`, not `1` | `Bipartite.Var_x_allOrNothing` |
| Prop 7.1 | Exposure-Design ≡ Corr-Clust | Holds, with the factor `p(1−p)`; same maximizers for `0 < p < 1` | `Bipartite.exposureDesign_eq_corrClust`, `exposureDesign_le_iff`, `exposureDesign_isMax_iff` |
| §7.2 | at `φ = 0` the optimum is often one cluster | One cluster is always optimal at `φ = 0` | `phi_zero_single_cluster` |
| §7.2 | penalty term under cluster designs | `≤ 0`, zero iff exposures uncorrelated | `edObj_le_sum_var`, `edObj_eq_sum_var_iff` |
| Algorithm 1 | local search | For the abstraction `AcceptedMove`: move test, monotone, no infinite chain of improving moves | `corrClust_update_sub`, `localSearch_mono`, `localSearch_wellFounded` |
| Prop C.1 | Exposure-Spread ∝ Exposure-Design at `φ = 1/(n−1)` | Holds (`±1` assignments: factor `4(n−1)/n`) | `E_spreadPM_cluster`, `exposureSpread_le_iff`; `{0,1}` form `Bipartite.E_spread_cluster` |
| Prop C.2 | Corr-Clust as CS problem | Printed signs wrong; corrected identity holds | `Bipartite.corrClust_cs`, `corrClust_cs_paper_false` |

Witnesses:

- `Witness.lean` instantiates `erl_consistent`, `erl_clt_rate`, `erl_clt_var_floor`,
  `erl_kolmogorov_floor` and `Var_covHat_le_paper` (diagonal) on `Bipartite.NonVacuity.W` (`n`
  outcome units, each with two private diversion units of weight `1/2`, `p = 1/2`, `y = 1 + x`;
  `κ = d_div = 1`, `d_out = 2`, `M = 2`, `Var xᵢ = 1/8`, `n Var τ̂ = 19`, `det Σᵢᵢ = 1/512`). Its
  summands are independent. `Bipartite.NonVacuity` already witnesses `erl_clt`,
  `varHat_consistent` and `ci_valid`.
- `WitnessSmall.lean` covers dependent cases. On the graph `G2` (two outcome units both linked to
  two diversion units, `x₀ = (z₀ + z₁)/2`, `x₁ = (2z₀ + z₁)/3`, `p = 1/2`, so `d_div = 2` and
  `Cov(x₀, x₁) = 1/8`, `det Σ₀₁ = 1/36864`): off-diagonal Lemma B.4 (`Var_covHat_offdiag_le`) and
  Lemma B.3 (`abs_coef_offdiag_le`), Lemma B.2, Lemma A.2, Thm 4.2's finite bound
  (`witness_mse_paper`), an accepted move of Algorithm 1 and its monotonicity
  (`witness_accepted_move`, `corrClust_le_update`) and Prop 7.1's order equivalence
  (`edObj_le_merged`). On the cycle sequence `Cyc` (`n + 1` units, `wᵢᵢ = wᵢ,ᵢ₊₁ = 1/2`,
  clusters `{2k, 2k+1}`, so clusters of size two and `d_div = 2`, `cyc_cluster_two`,
  `cyc_divdeg_two`): `erl_consistent` (`witness_cycle_consistent`).

## Findings

1. **Thm 4.3 gets a finite-sample, uniform rate.** For every independent cluster design with
   `0 < p < 1`, every `s`,
   `|Pr[(τ̂ − τ)/√Var τ̂ ≤ s] − Φ(s)| ≤ rinottErr(m, n, K/(n√Var τ̂))`, where
   `rinottErr(k, N, B) = (2π)^{-1/2} k B + 16 √N k^{3/2} B² + 10 N k² B³`, `m = κ d_div d_out` and
   `K = M(2 + d_out/(p(1−p)))` (`erl_kolmogorov`). Under Assumption 3 (`n Var τ̂ ≥ c`) this is
   `O((mK + m^{3/2}K² + m²K³)/√n)`, which tends to zero when `m²K²/n → 0` and `m⁴K⁶/n → 0`
   (`tendsto_rinottErr`); `d_div⁴ d_out¹⁰ = o(n)` implies both. The constants are large: on the
   witness `W` the bound is about `4820/√n`, below 1 only for `n > 2.3 × 10⁷` (arithmetic on
   the bound, `test_witness_rate_size`; `test_witness_kolmogorov_exact` checks the bound against
   the exact Kolmogorov distance for small `n`). The paper states only the limit, via a
   Wasserstein bound (finding 10); Kolmogorov and Wasserstein distances are not ordered, so this is a rate in a
   different metric, uniform in `s`, not a strengthening of the paper's bound.

2. **Thm 4.2 sharpens by `d_out`.** The paper squares the pointwise bound of Lemma A.3. Using
   `E(τ̂ᵢ − βᵢ)² ≤ M² d_out/(p(1−p))` for the covariance terms gives MSE
   `≤ κ M²/q · d_div d_out²/n`, so `d_div d_out² = o(n)` suffices for consistency
   (`erl_consistent`); the printed `d_div d_out³ = o(n)` is a special case
   (`erl_consistent_paper`, via `growth_two_le_three`).

3. **Lemma B.2's counting argument miscounts; the bound survives.** The proof counts the outcome
   units incident to the clusters of `i` and `j` (at most `2κ d_div d_out = 2m`) and bounds the
   dependent pairs by `C(2m, 2)`. But a pair `(k, l)` is dependent on `(i, j)` when only one of
   `k`, `l` shares a cluster with `i` or `j`; the other coordinate ranges over a dependency
   neighbourhood that need not meet those clusters, so the pairs are not pairs from a `2m`-set.
   Counting `k` in the `2m`-set and `l ∈ 𝒩ₖ` (and symmetrically) gives `2m·m + 2m·m = 4m²`, the
   printed bound (`card_touchPairs_le`). The proof also writes `S(i) ∪ S(i)` for `S(i) ∪ S(j)`.

4. **Lemma B.3 under the `{0,1}` convention.** The Lean exposures are `xᵢ = ∑ⱼ wᵢⱼ zⱼ` with
   `zⱼ ∈ {0, 1}`, so `xᵢ ∈ [0, 1]`; every covariance entry is then at most `1/4` in absolute value,
   and the Cramer numerators give `|a| + |b| + |c| ≤ 1/(2Δ)` (`Bipartite.coef_sum_le`,
   `abs_coef_le`), which implies the printed `2/Δ` per coefficient (`abs_coef_le_paper`). The
   paper's proof mixes conventions (it cites exposures "supported on `[−1, 1]`" and variances of
   variables "on `[0, 1]`"), and `Δ` scales with the convention (`±1` exposures are `2x − 1`, which
   multiplies `det Σᵢᵢ` by `2⁶` and the off-diagonal `det Σᵢⱼ` by `2⁸`), so the constant `1/(2Δ)` is not directly
   comparable to the paper's `2/Δ`. Lemma B.4 then holds with `C = 2` (`Var_covHat_le_paper`).

5. **Exponent transpositions.** Thm 4.3 needs `d_div⁴ d_out¹⁰ = o(n)`, but Cor 5.4 restates it as
   `d_out⁴ d_div¹⁰`. Thm 5.3 has `d_div³ d_out⁷`, but Lemma B.5 restates it as `d_out³ d_div⁷`.
   The Lean versions use the corrected conditions. Lemma B.5 (`app-var-and-intervals.tex`, l. 379) states
   `Var τ̂/V̂ → 1` in probability, but its Chebyshev step bounds `|V̂ − Var τ̂|/Var τ̂`, which is
   the `V̂/Var τ̂` form; `Bipartite.vhat_ratio` states that form, as two tail bounds.

6. **Assumption 4 on the diagonal, proved as an iff.** The paper remarks (§5.1) that the
   diagonal condition holds when `xᵢ` takes at least three values and fails for a unit with a
   single incident diversion unit. The Lean proves the characterization: for a full-support
   design, `det Σᵢᵢ = Var xᵢ Var xᵢ² − Cov(xᵢ, xᵢ²)² = 0` exactly when `xᵢ` takes at most two
   values (`detD_eq_zero_iff`), with the single-diversion-unit case as a corollary
   (`detDiag_eq_zero_of_single`). Under a cluster design with `0 < p < 1` the same holds for any
   unit that touches a single cluster.

7. **Prop 7.1 and the `φ = 0` remark.** Prop 7.1 is an identity up to the positive factor
   `p(1−p)`, so the problems have the same maximizers for `0 < p < 1`. In Lean a clustering is a
   map `D → C` into a fixed label type, so `exposureDesign_isMax_iff` ranges over all partitions
   of the diversion units only when `card C ≥ card D`. At `φ = 0` every weight
   `ω_{jj'} = ∑ᵢ wᵢⱼ wᵢⱼ'` is non-negative, so a single cluster is always optimal, not just often.

8. **Prop C.1 is stated for `z ∈ {±1}ᵐ`.** With `±1` assignments, `x^± = 2x − 1` and the expected
   spread is `4(n−1)/n` times the Exposure-Design objective at `φ = 1/(n−1)`
   (`E_spreadPM_cluster`); the B-series proves the `{0,1}` form.

9. **Prop 5.2 holds with the printed rate; an earlier version of this note said otherwise.** Under
   Assumptions 1 and 2 the printed estimator satisfies
   `0 ≤ E[n V̂'] − n Var τ̂ ≤ 4M² |𝓔|/n` (`Bipartite.fallback_excess_le_cluster`), so it is
   asymptotically unbiased when `|𝓔| = o(n)` (`fallback_asymp_unbiased`). Under a cluster design a
   degenerate off-diagonal pair has identical exposures, and each pair in `𝓔` then contributes
   `βᵢ βⱼ` (if `det Σᵢᵢ = 0`) or nothing to the excess, with `|βᵢ| ≤ 2M`. The factor `d_out` this note used to call missing
   belongs to a different estimator, the repair `½(ĉ'ᵢᵢ + ĉ'ⱼⱼ)`: its excess is at most
   `(2M² d_out/(p(1−p))) |𝓔|/n` (`varHat'_excess_le_cluster`) and can be `2M²/Var xᵢ` for one pair
   (`excess_tight`). In return the repair is conservative under any design
   (`varHat'_conservative`), while the printed estimator is not (`fallback_needs_cluster`, complete
   randomization). What is wrong in the paper is the term-by-term argument before the proposition
   (`paper_fallback_anticonservative`); no separate proof is given. The Lean estimator includes
   §5.1's rule `Rᵢⱼ = 0` for uncorrelated exposures, which is valid under cluster designs
   (`Cov_tauI_zero`).

   Two slips in the statement matter to a reader who implements it. The paper defines
   `𝓔 = {(i, j) : det Σᵢᵢ = 0}`, where `det Σᵢⱼ = 0` is meant ("pairs for which Assumption 4 is not
   satisfied"). Read literally, the claim is false: for two independent binary exposures, one
   cluster each, `p = 1/2`, `y₀ = 1` and `y₁ = −1`, all four pairs are in the literal `𝓔`, so
   `E[V̂'] = 0 < 2 = Var τ̂` (checked by hand, not in Lean). It also prints `R'ⱼⱼ(xᵢ, xⱼ)` for
   `R'ⱼⱼ(xⱼ, xⱼ)`.

10. **Thm 4.3 by the paper's own route.** Lemma A.4 is proved with the paper's constant `√28` and
    normalization (`Bipartite.ross_wasserstein_le`), and the errors `τ̂ᵢ − βᵢ` satisfy its
    hypotheses with the neighbourhoods "shares a cluster with `i`" (`erl_errors_lemma_A_4`). This
    gives the display in the proof of Thm 4.3 (`erl_wasserstein`) and its limit under
    `d_div⁴ d_out¹⁰ = o(n)` (`erl_wasserstein_tendsto`). The Lean lemma asks for more than Ross's
    definition: each pair `(eᵢ, eⱼ)`, not only each `eᵢ`, must be independent of the errors outside
    the neighbourhoods, and the neighbourhoods must be symmetric. Any family with a dependency graph has this, but it is an extra hypothesis,
    so the lemma is tagged `conditional`.

11. **Positivity hypotheses.** Thm 6.1 (`E_erl`) assumes `Var xᵢ > 0` for every unit, without which
    the estimator divides by zero, and the consistency theorems assume that each experiment
    eventually has at least one outcome unit, as do the asymptotic forms of Prop 5.2; `varHat_mse_le`
    is stated for the experiments that have one. In Lean division by zero is zero, so earlier versions
    were provable without these hypotheses, but said nothing the paper means.

Findings already recorded with the B-series (`docs/superpowers/plans/2026-09-29-harshaw-lean-formalization.md`):
the `b_ii` sign error, Thm 5.1 false for general designs, the zero-covariance rule
(`zero_cov_rule_fails`), Prop 5.2's anti-conservative fallback, the Thm
5.3 rate (`harshaw-thm53-rate.md`), the factor `p(1−p)` in Prop 7.1, Prop C.2's signs, the §6
Bernoulli remark and the §7.1 all-or-nothing variance.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Thm 5.3 (and the Python rate counterexample) | corrected | major | Both the printed rate and the consistency conclusion fail under the paper's assumptions: on the family in `harshaw-thm53-rate.md`, `d_div³ d_out⁷ = o(n)` and `Δ√n → ∞` while the MSE of `n V̂` tends to infinity. The corrected condition `d_div³ d_out³/(Δ² n) → 0` is proved. |
| Thm 5.1 | corrected | major | The main unbiasedness claim for the variance estimator is false for general designs (`Thm51.varHatZ_biased_of_uncorrelated`); it holds for independent cluster designs. |
| App B.1 (`b_ii`) | corrected | moderate | The printed diagonal coefficient feeds the diagonal terms of `V̂`, so a reader who implements the estimator from App B.1 gets a biased variance estimate. Not `major`: the error is one sign in a closed form, and the main theorems (Thm 5.1 under cluster designs, Thm 5.3) hold for coefficients that solve the normal equations (`diag_solves`). |
| Prop 5.2 | asStated | moderate | The conclusion and the printed `O(|𝓔|/n)` rate hold under the paper's Assumptions 1 and 2 (`fallback_excess_le_cluster`). The argument before the proposition claims conservativeness term by term, which is false (`paper_fallback_anticonservative`: one fair coin, a single-cluster design). `fallback_needs_cluster` needs complete randomization, outside the paper's design class. A wrong step with the conclusion intact is `moderate`. `𝓔` is read as `det Σᵢⱼ = 0` (finding 9). |
| Lemma B.2 | partialProof | moderate | The bound holds, but the printed counting argument miscounts the dependent pairs (finding 3): a wrong proof step. |
| §5.1 zero-covariance rule | falseCounterexample | moderate | A secondary claim, false for general designs (`Bipartite.ZeroCov.zero_cov_rule_fails`). |
| Cor 5.4 | corrected | minor | The growth condition transposes `d_div` and `d_out` relative to Thm 4.3 (finding 5). |
| Lemma B.5 | conditional | minor | The same transposition relative to Thm 5.3, and the printed ratio is the reciprocal of what the proof bounds (finding 5). |
| Lemma A.4 | conditional | remark | The Lean asks for symmetric, pairwise dependency neighbourhoods (finding 10). Whether the lemma holds under Ross's weaker definition was not checked. |
| Prop C.2 | corrected | minor | Sign errors in a reformulation; the corrected identity holds. |
| §6 Bernoulli-design remark | falseCounterexample | minor | A remark, false as stated. |
| §7.1 all-or-nothing variance | corrected | minor | The variance is `1/4`, not `1`. The paragraph writes the two assignments as `𝟏` and `𝟎`; the value `1` belongs to the `±1` convention of the appendix proofs. |
| §7.1 A/A-test MSE | asStated | nit | The first sum is printed to `m`; it runs over the `n` outcome units. |
| Prop 7.1 | asStated | nit | The identity holds up to the positive factor `p(1−p)`, which does not change the maximizers. |
| Thm 4.2, Thm 4.3, Lemma B.3, Prop C.1, Assumption 4, §7.2 at `φ = 0` | asStated | remark | Not errors: the sharpening by `d_out` (finding 2), the finite-sample Kolmogorov rate (finding 1), the `{0,1}` convention (finding 4), the `±1` form (finding 8), the iff characterization (finding 6), and "always" for "often" (finding 7). |

## Not formalized

- **Lemma B.2 beyond counting.** `card_touchPairs_le` bounds the number of pairs `(k, l)` that
  touch `𝒩ᵢ ∪ 𝒩ⱼ`; the link from this count to the dependency structure of the errors
  `ĉₖₗ − Cov(τ̂ₖ, τ̂ₗ)` (independence of non-touching pairs) is not formalized. Thm 5.3's Lean
  proof (`Bipartite.mse_varHatZ_le`) bounds the variance directly through vanishing covariances
  instead.
- **Lemma B.5 unconditionally.** `Bipartite.vhat_ratio` takes consistency of `n V̂` as a
  hypothesis; combined with `varHat_consistent` it gives the lemma under the corrected growth
  condition. The reciprocal form `Var τ̂/V̂ → 1` (the printed direction) is not stated separately.
- **Prop 7.1's maximizer statement over all partitions** when the label type has fewer elements
  than `D` (see finding 7).
- **Algorithm 1 as written.** `AcceptedMove` abstracts it: any unit may move to any cluster, and
  wedge sampling and the permutation loop are dropped. Its guarantees hold for every run of the
  algorithm, since each run is a chain of accepted moves.
- **The Thm 5.3 rate counterexample family.** It needs closed forms for Walsh sums over growing
  graphs; it is checked in Python (`harshaw-thm53-rate.md`). The corrected consistency theorem is
  in Lean.
- **Running times and the NP-hardness remark** for Corr-Clust (§7, App C), and the quality of
  Algorithm 1's local optimum beyond monotonicity: the paper claims no approximation ratio.
- **Simulations** (§8).

## Upstream search

- **Ross's local-dependence Wasserstein bound (Lemma A.4): present.** PaperLib's
  `ProbabilityTheory.IsPairDependencyNeighborhood.wassersteinEDist_one_sum_div_gaussianReal_le_ross`
  (`PaperLib/Probability/SteinMethod/DependencyGraph.lean`). That module does not build on this
  repository's Lean ("Numeric projections are disallowed"), so
  `ExperimentLib/Probability/CentralLimitTheorem/PairDependencyW1.lean` holds an attributed copy,
  to be removed once upstream builds.

## Modules

- `ExposureVariance.lean`: Lemma A.2 for general designs; `detD_eq_zero_iff`.
- `Consistency.lean`: Lemma A.3, Thm 4.2 (printed and sharpened), `growth_of_sparse`.
- `Kolmogorov.lean`: `rinottErr`, `erl_kolmogorov_of_bound`, `erl_kolmogorov`,
  `erl_kolmogorov_floor`, `tendsto_rinottErr`, `erl_kolmogorov_tendsto`, `erl_clt_rate`,
  `erl_clt_var_floor`.
- `Ross.lean`: Lemma A.4. `Wasserstein.lean`: the Wasserstein form of Thm 4.3.
- `VarianceLemmas.lean`: Lemmas B.2–B.4.
- `Conservative.lean`, `FallbackAggregate.lean`, `FallbackAsymptotic.lean`: Prop 5.2, repaired and
  printed fallbacks, finite-sample and asymptotic.
- `Design.lean`: Prop 7.1 argmax form, `φ = 0`, penalty sign, Algorithm 1, Prop C.1 with `±1`.
- `Witness.lean`: witnesses on `Bipartite.NonVacuity.W`.
- `WitnessWasserstein.lean`: witnesses for Lemma A.4 and the Wasserstein limit, on the same `W`.
- `WitnessFallback.lean`: witnesses for Prop 5.2's asymptotic forms.
- `WitnessSmall.lean`: witnesses on the dependent graph `G2` and the cycle sequence `Cyc`.
- `Paper.lean`: aliases by paper numbering.

## Verification

- `lake build` (full) succeeds; logs in `~/data/experiment-lib/harshaw-review-edits/`.
- `scripts/axcheck.sh Harshaw`: all 70 aliases use only `propext`, `Classical.choice` and
  `Quot.sound`; none is flagged vacuous, and every sequence label has a witness.
- `uv run --with pytest pytest tests/test_exact_harshaw.py`: 21 passed.
