# Proof check: Harshaw, Sävje, Eisenstat, Mirrokni & Pouget-Abadie, "Design and analysis of bipartite experiments under a linear exposure-response model" (arXiv:2103.06392)

Lean: `ExperimentLib/Papers/Harshaw/` (namespaces `ExperimentLib.Harshaw` and, for the
B-series files moved from the bipex repository, `Bipartite`). JRN-696 moved the B-series from
`Papers/Bipartite/` into this folder, and its paper-independent model (`BGraph`, ERL, the
pairwise variance estimator, cluster-design exposure moments) to `Core/Model/Bipartite.lean`,
`Core/Model/BipartiteERL.lean`, `Core/Model/BipartiteVarianceEst.lean` and
`Core/Exposure/BipartiteCluster.lean`; qualified names did not change. Sorry-free; `#print axioms` on the 80 aliases
(66 `paper_result`, 14 `paper_witness`) shows only `propext`, `Classical.choice` and `Quot.sound`. Built by the `ExperimentLib.Papers.Harshaw.+`
glob in `lakefile.toml`; `ExperimentLib.lean` does not import it. `Paper.lean` indexes the
numbered results, Assumption 4 and the remarks with Lean content by the paper's numbering
(`Paper.thm_4_3`, `Paper.lemma_B_4`, ...). Python mirror: `tests/test_exact_harshaw.py` (exact `Fraction` enumeration of
independent cluster designs on random small graphs).

Source: arXiv v3 (submitted 2021-12-01), LaTeX source, licence CC BY 4.0. Section and result
numbers below are v3's. Theorem environments are numbered within sections (`macros.tex`:
`\newtheorem{thm}{Theorem}[section]`, with `prop` and `lemma` sharing the counter); Appendix C
restates Prop 7.1 with the separate `manualprop` environment, so its own two propositions are
Prop C.1 (Exposure-Spread) and Prop C.2 (the CS reformulation). There is no Prop C.3.

Read from: LaTeX source (`~/data/experiment-lib/papers/2103.06392/main.tex` and the files it inputs,
not `old-tex/` or `tex/proofs.tex`). This backfill read the LaTeX on 2026-12-22. The "Source:" line
above records that the original check also used the LaTeX source; which files it read is
unrecorded. The review of 2026-12-22 re-derived the results from the same LaTeX files. The version, v3, rests on `VERSION.txt` in that folder.

## Summary

The estimator theory is sound in its main lines. ERL is unbiased (Thm 4.1, and Thm 6.1 for
arbitrary responses), its MSE bound (Thm 4.2) holds as printed and sharpens by a factor
`d_out`, and the CLT (Thm 4.3) holds under the printed growth condition. Here it gets an explicit
finite-sample Kolmogorov bound from Rinott's dependency-graph theorem, uniform in the threshold,
and the paper's own Wasserstein argument through Lemma A.4 is proved beside it. The design results (Prop 7.1, Prop C.1) hold, and
elementary guarantees for an abstraction of Algorithm 1 (move test, monotonicity, no infinite
chain of improving moves) are proved.

The variance-estimation section has several errors. Thm 5.1 is false for general designs and true
for independent cluster designs, and so is the pairwise Prop B.1 behind it, because §5.1 sets the
weight to zero for uncorrelated exposures (finding 12). The printed diagonal coefficient `b_ii` has
the wrong sign and never solves the paper's own system (finding 13). Prop 5.2 holds with its printed
`O(|𝓔|/n)` rate once a slip in the definition of `𝓔` is read as intended, but the argument for it is
wrong, since the off-diagonal fallback is not conservative term by term. The Thm 5.3 rate and its
consistency claim are false as printed; this rests on exact computation and a hand limit, not Lean.
Lemma B.2's bound holds, but its counting argument does not count the right pairs.

Cor 5.4 is proved under the printed condition on `Δ`, with Thm 4.3's growth condition in place of
the printed one, whose degrees are exchanged (finding 14). This needs a sharper variance bound than
the paper's: an off-diagonal term contributes `1/√Δ`, not `1/Δ²`. The same bound repairs Thm 5.3 and
Lemma B.5 under the printed condition on `Δ` once `(d_div d_out)⁴ = O(n)` is added. Whether Cor 5.4
and Lemma B.5 hold with the exponents exactly as printed is open.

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
      Under Assumptions~\ref{assumption:bounded-potential-outcomes}, \ref{assumption:design}, and \ref{assumption:non-degenerate-exposures}, the mean squared error of the normalized variance estimator is bounded as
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
      Under Assumptions~\ref{assumption:bounded-potential-outcomes}, \ref{assumption:design}, and \ref{assumption:non-degenerate-exposures}, the mean squared error of the normalized variance estimator is bounded as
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
    readings:
      - choice: "the growth condition"
        reading: "d_d^4 d_o^10 = o(n), the condition of Theorem 4.3, for the printed d_o^4 d_d^10 = o(n)"
        evidence: "the proof takes the limit law from Theorem 4.3, whose condition the printed one does not imply"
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
    readings:
      - choice: "the growth condition"
        reading: "d_d^3 d_o^7 = o(n), the condition of Theorem 5.3, for the printed d_o^3 d_d^7 = o(n)"
        evidence: "the lemma is derived from Theorem 5.3, whose condition the printed one does not imply"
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
| Lemma A.1 | dependency degree `≤ κ d_div d_out` | Holds | `erl_errors_dep_degree` (independence and count); count alone `Bipartite.card_dep_le` |
| Lemma A.2 | `Var xᵢ ≥ p(1−p)/d_out` if assignments are non-negatively correlated | Holds, any design | `Var_x_ge_of_cov_nonneg`, `Var_x_ge_paper`; cluster form `Bipartite.Var_xc_ge` |
| Lemma A.3 | `|τ̂ᵢ − βᵢ| ≤ M(2 + d_out/(p(1−p)))`, moment bound | Holds | `moment_le`, `Bipartite.abs_tauI_sub_le` |
| Thm 4.2 | MSE `≤ κ d_div d_out (M(2+d_out/pq))²/n` | Holds as printed; sharpens to `κ d_div d_out M² d_out/(pq n)` | `mse_le_paper`, `Bipartite.mse_le` |
| Thm 4.2 (asymptotic) | consistent if `d_div d_out³ = o(n)` | Holds; `d_div d_out² = o(n)` suffices | `erl_consistent_paper`, `erl_consistent` |
| Thm 4.3 | CLT under `d_div⁴ d_out¹⁰ = o(n)` | Holds, with an explicit uniform rate | `erl_clt_rate`; finite `erl_kolmogorov`, `erl_kolmogorov_floor`; limit `Bipartite.erl_clt` (a corollary of `erl_clt_rate`, `CLTLimit.lean`) |
| Thm 4.3 (proof) | Wasserstein bound and limit | Holds | `erl_wasserstein`, `erl_wasserstein_tendsto`; variance floor `erl_wasserstein_var_floor` |
| Remark after 4.3 | `d_div⁴ d_out⁴ = o(n)` suffices if `Var xᵢ ≥ v > 0` | Holds | `erl_clt_var_floor` |
| Lemma A.4 | Ross's Wasserstein bound | Holds under pairwise dependency neighbourhoods (finding 10) | `Bipartite.ross_wasserstein_le`; alternative: Rinott's Kolmogorov bound (alias `Paper.lemma_A_4_replacement`) |
| Assumption 4 | `det Σᵢᵢ > 0` | Characterized | `detD_eq_zero_iff`: `= 0` iff `xᵢ` takes at most two values; `detDiag_eq_zero_of_single` (aliases `Paper.assumption_4_diag`, `Paper.assumption_4_single`) |
| App B.1 | closed-form coefficients | `b_ii` sign is wrong: the printed pair never solves the system (finding 13); off-diagonal forms hold | `Bipartite.solves_C`, `Bipartite.paper_diag_not_solves`, `Bipartite.paper_diag_solves_iff` |
| Prop B.1 | `ĉᵢⱼ` unbiased for `Cov(τ̂ᵢ, τ̂ⱼ)` | False for general designs with the zero rule; holds without it, and with it under cluster designs (finding 12) | `Bipartite.covHatZ_biased`, `Bipartite.E_covHat`, `Bipartite.E_covHatZ_cluster` |
| Thm 5.1 | `V̂` unbiased | False for general designs; holds for cluster designs, and for any design without the zero rule | `Bipartite.Thm51.varHatZ_biased_of_uncorrelated`, `Bipartite.varHatZ_unbiased_cluster`, `Bipartite.varHat_unbiased` (alias `Paper.thm_5_1_all_pairs`) |
| Prop 5.2 | fallback estimator conservative, excess `O(|𝓔|/n)` | Holds under cluster designs with `𝓔` read as `det Σᵢⱼ = 0`, excess `≤ 4M²|𝓔|/n`; the term-by-term argument is false (finding 9) | `Bipartite.fallback_excess_le_cluster`, `fallback_asymp_unbiased`, `fallback_conservative_cluster`, `paper_fallback_anticonservative`; repaired fallback `varHat'_excess_le_cluster`, `excess_tight` |
| Lemma B.2 | `D_V ≤ 4(κ d_div d_out)²` | Holds; the printed argument miscounts (finding 3) | `covHat_errors_dep_degree` (independence and count); count alone `card_touchPairs_le` |
| Lemma B.3 | `|a|, |b|, |c| ≤ 2/Δ` | Holds for exposures in `[0, 1]`, with `|a| + |b| + |c| ≤ 1/(2Δ)` | `abs_coef_le_paper`, `abs_coef_le`, `Bipartite.coef_sum_le` |
| Lemma B.4 | `Var ĉᵢⱼ ≤ C M⁴((d_out/pq)⁴ + 1/Δ²)` | Holds with `C = 2` | `Var_covHat_le_paper`, `Var_covHat_le` |
| Thm 5.3 | `E(nV − nV̂)² = O((d_div³ d_out⁷ + Δ⁻²)/n)` | Printed rate and consistency claim false; three repairs (finding 14) | `Bipartite.varHat_mse_le`, `varHat_consistent`, `mse_vhat_le_sharp`, `varHat_consistent_sharp`, `varHat_consistent_omega`; counterexample family in `harshaw-thm53-rate.md` (exact computation, `tests/test_exact_harshaw.py`) |
| Lemma B.5 | `Var τ̂/V̂ → 1` under `d_out³ d_div⁷ = o(n)`, `Δ = ω(n^{-1/2})` | Holds with Thm 5.3's exponents and the added condition `(d_div d_out)⁴ = O(n)` (finding 14) | `Bipartite.var_div_vhat_tendsto`; from consistency alone, `var_div_vhat_of_consistent`, `vhat_ratio` |
| Cor 5.4 | Wald interval covers at `1 − α` under `d_out⁴ d_div¹⁰ = o(n)`, `Δ = ω(n^{-1/2})` | Holds with Thm 4.3's exponents and the printed `Δ` condition (finding 14) | `Bipartite.ci_valid` |
| Thm 6.1 | `E τ̂` under arbitrary responses | Holds | `Bipartite.E_erl` |
| §5.1 rule | `Cov(xᵢ, xⱼ) = 0` implies `Cov(τ̂ᵢ, τ̂ⱼ) = 0` | False for general designs | `Bipartite.ZeroCov.zero_cov_rule_fails` |
| §6 remark | Bernoulli-design statement | False for independent Bernoulli assignment of diversion units; true for exposures in `{0, 1}` | `Bipartite.Sec6.erl_bern_ne_atte`; `Bipartite.E_tauI_binary` |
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
  summands are independent. `Bipartite.NonVacuity` witnesses `erl_clt`, `varHat_consistent`,
  `varHat_consistent_omega` (and through it `varHat_consistent_sharp`), `var_div_vhat_tendsto` and
  `ci_valid`.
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

Each finding ends with what it rests on: Lean, exact computation (the mirror test), or hand
derivation. No finding rests on simulation.

1. **Thm 4.3 gets a finite-sample, uniform rate.** For every independent cluster design with
   `0 < p < 1`, every `s`,
   `|Pr[(τ̂ − τ)/√Var τ̂ ≤ s] − Φ(s)| ≤ rinottErr(m, n, K/(n√Var τ̂))`, where
   `rinottErr(k, N, B) = (2π)^{-1/2} k B + 16 √N k^{3/2} B² + 10 N k² B³`, `m = κ d_div d_out` and
   `K = M(2 + d_out/(p(1−p)))` (`erl_kolmogorov`). Under Assumption 3 (`n Var τ̂ ≥ c`) this is
   `O((mK + m^{3/2}K² + m²K³)/√n)`, which tends to zero when `m²K²/n → 0` and `m⁴K⁶/n → 0`
   (`tendsto_rinottErr`); `d_div⁴ d_out¹⁰ = o(n)` implies both. The constants are large: on the
   witness `W` the bound is about `4820/√n`, below 1 only for `n > 2.3 × 10⁷` (arithmetic on
   the bound, `test_witness_rate_size`; `test_witness_kolmogorov_exact` checks the bound against
   the exact Kolmogorov distance for small `n`). The theorem states only the limit; its
   proof displays a finite-sample Wasserstein bound (finding 10). Kolmogorov and Wasserstein distances
   are not ordered, so this is a rate in a different metric, uniform in `s`, not a strengthening of
   the paper's bound. Basis: Lean; the size of the constants is arithmetic in the test.

2. **Thm 4.2 sharpens by `d_out`.** The paper squares the pointwise bound of Lemma A.3. Using
   `E(τ̂ᵢ − βᵢ)² ≤ M² d_out/(p(1−p))` for the covariance terms gives MSE
   `≤ κ M²/q · d_div d_out²/n`, so `d_div d_out² = o(n)` suffices for consistency
   (`erl_consistent`); the printed `d_div d_out³ = o(n)` is a special case
   (`erl_consistent_paper`, via `growth_two_le_three`). Basis: Lean.

3. **Lemma B.2's counting argument miscounts; the bound survives.** The proof counts the outcome
   units incident to the clusters of `i` and `j` (at most `2κ d_div d_out = 2m`) and bounds the
   dependent pairs by `C(2m, 2)`. But a pair `(k, l)` is dependent on `(i, j)` when only one of
   `k`, `l` shares a cluster with `i` or `j`; the other coordinate ranges over a dependency
   neighbourhood that need not meet those clusters, so the pairs are not pairs from a `2m`-set.
   Counting `k` in the `2m`-set and `l ∈ 𝒩ₖ` (and symmetrically) gives `2m·m + 2m·m = 4m²`, the
   printed bound (`card_touchPairs_le`). The link from the count to the
   dependency structure of the errors is `covHat_errors_dep_degree`: the errors of pairs that share
   no cluster are constant, by the zero rule. The proof also writes `S(i) ∪ S(i)` for
   `S(i) ∪ S(j)`. Basis: the bound is Lean; that the printed count misses pairs is a reading of the
   proof by hand.

4. **Lemma B.3 under the `{0,1}` convention.** The Lean exposures are `xᵢ = ∑ⱼ wᵢⱼ zⱼ` with
   `zⱼ ∈ {0, 1}`, so `xᵢ ∈ [0, 1]`; every covariance entry is then at most `1/4` in absolute value,
   and the Cramer numerators give `|a| + |b| + |c| ≤ 1/(2Δ)` (`Bipartite.coef_sum_le`,
   `abs_coef_le`), which implies the printed `2/Δ` per coefficient (`abs_coef_le_paper`). The
   paper's proof mixes conventions (it cites exposures "supported on `[−1, 1]`" and variances of
   variables "on `[0, 1]`"), and `Δ` scales with the convention (`±1` exposures are `2x − 1`, which
   multiplies `det Σᵢᵢ` by `2⁶` and the off-diagonal `det Σᵢⱼ` by `2⁸`), so the constant `1/(2Δ)` is not directly
   comparable to the paper's `2/Δ`. Lemma B.4 then holds with `C = 2` (`Var_covHat_le_paper`).
   Basis: Lean, with exact checks in the test; the conversion factors are by hand.

5. **Exponent transpositions.** Thm 4.3 needs `d_div⁴ d_out¹⁰ = o(n)`, but Cor 5.4 restates it as
   `d_out⁴ d_div¹⁰`. Thm 5.3 has `d_div³ d_out⁷`, but Lemma B.5 restates it as `d_out³ d_div⁷`.
   Neither printed condition implies the one its proof cites. The Lean uses the cited theorems'
   conditions. For Cor 5.4 exchanging the exponents is enough; for Lemma B.5 it is not (finding 14).
   Lemma B.5 (`app-var-and-intervals.tex`, l. 379) states `Var τ̂/V̂ → 1` in probability, but its
   Chebyshev step bounds `|V̂ − Var τ̂|/Var τ̂`, which is the `V̂/Var τ̂` form; the two are equivalent,
   and `Bipartite.var_div_vhat_of_consistent` proves the printed one. Basis: reading of the LaTeX;
   the repaired statements are Lean. No failure of the statements with the exponents as printed is
   known, and no proof of them.

6. **Assumption 4 on the diagonal, proved as an iff.** The paper remarks (§5.1) that the
   diagonal condition holds when `xᵢ` takes at least three values and fails for a unit with a
   single incident diversion unit. The Lean proves the characterization: for a full-support
   design, `det Σᵢᵢ = Var xᵢ Var xᵢ² − Cov(xᵢ, xᵢ²)² = 0` exactly when `xᵢ` takes at most two
   values (`detD_eq_zero_iff`), with the single-diversion-unit case as a corollary
   (`detDiag_eq_zero_of_single`). Under a cluster design with `0 < p < 1` the same holds for any
   unit that touches a single cluster. Basis: Lean; the last sentence is by hand.

7. **Prop 7.1 and the `φ = 0` remark.** Prop 7.1 is an identity up to the positive factor
   `p(1−p)`, so the problems have the same maximizers for `0 < p < 1`. In Lean a clustering is a
   map `D → C` into a fixed label type, so `exposureDesign_isMax_iff` ranges over all partitions
   of the diversion units only when `card C ≥ card D`. At `φ = 0` every weight
   `ω_{jj'} = ∑ᵢ wᵢⱼ wᵢⱼ'` is non-negative, so a single cluster is always optimal, not just often.
   Two slips in the text: the sums over `k` in the definition of `ω` run over the `n` outcome units
   and are printed to `m` (`design.tex` and `app-design.tex`), and the proof in Appendix C says that
   `Cov(z)` has within-cluster entries `1/2`, where they are `p(1−p)`. Basis: Lean; the slips are
   read from the LaTeX.

8. **Prop C.1 is stated for `z ∈ {±1}ᵐ`.** With `±1` assignments, `x^± = 2x − 1` and the expected
   spread is `4(n−1)/n` times the Exposure-Design objective at `φ = 1/(n−1)`
   (`E_spreadPM_cluster`); the B-series proves the `{0,1}` form. Basis: Lean.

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
   `E[V̂'] = 0 < 2 = Var τ̂` (exact computation, `test_prop_5_2_literal_index_set_and_one_coin`; not
   in Lean). It also prints `R'ⱼⱼ(xᵢ, xⱼ)` for `R'ⱼⱼ(xⱼ, xⱼ)`.

   A second sentence before the proposition is false too: "An unbiased estimator for the above term
   may be obtained by modifying the weighting function" to `½(Rᵢᵢ + Rⱼⱼ)`, where the term is the
   average of the two variances. The multiplier stays `yᵢ yⱼ`, so with one fair coin and
   `y = (z, −z)` the mean is `−2` against an average variance of `1`, and against a covariance of
   `−1`. Basis: Lean for the bounds and for `−2 < −1`; exact computation for the average `1` and the
   literal `𝓔`.

10. **Thm 4.3 by the paper's own route.** Lemma A.4 is proved with the paper's constant `√28` and
    normalization (`Bipartite.ross_wasserstein_le`), and the errors `τ̂ᵢ − βᵢ` satisfy its
    hypotheses with the neighbourhoods "shares a cluster with `i`" (`erl_errors_lemma_A_4`). This
    gives the display in the proof of Thm 4.3 (`erl_wasserstein`) and its limit under
    `d_div⁴ d_out¹⁰ = o(n)` (`erl_wasserstein_tendsto`). The Lean lemma asks for more than Ross's
    definition: each pair `(eᵢ, eⱼ)`, not only each `eᵢ`, must be independent of the errors outside
    the neighbourhoods, and the neighbourhoods must be symmetric. Any family with a dependency graph has this, but it is an extra hypothesis,
    so the lemma is tagged `conditional`. Basis: Lean.

11. **Positivity hypotheses.** Thm 6.1 (`E_erl`) assumes `Var xᵢ > 0` for every unit, without which
    the estimator divides by zero, and the consistency theorems assume that each experiment
    eventually has at least one outcome unit, as do the asymptotic forms of Prop 5.2; `varHat_mse_le`
    is stated for the experiments that have one. In Lean division by zero is zero, so earlier versions
    were provable without these hypotheses, but said nothing the paper means. Basis: Lean.

12. **Prop B.1 is false for general designs.** §5.1 defines `Rᵢⱼ` to be zero when
    `Cov(xᵢ, xⱼ) = 0`, and the first paragraph of the proposition's proof uses that rule through the
    claim that uncorrelated exposures have uncorrelated `τ̂ᵢ`, `τ̂ⱼ`. The Thm 5.1 counterexample
    refutes it pair by pair: under complete randomization of 2 of 4 diversion units,
    `det Σ₀₁ = 1/73728 > 0`, so the system has a solution, `Cov(x₀, x₁) = 0`, so `E ĉ₀₁ = 0`, and
    `Cov(τ̂₀, τ̂₁) = −1/2` (`covHatZ_biased`). Two repairs hold: drop the rule and use the solved
    coefficients on every pair, for any design (`E_covHat`), or keep it under an independent cluster
    design (`E_covHatZ_cluster`). An earlier version of this note called the proposition true; its
    Lean theorem has no zero rule. Basis: Lean, repeated in exact arithmetic.

13. **App B.1's diagonal pair never solves the system.** The printed `b_ii = +Cov(xᵢ, xᵢ²)/det Σᵢᵢ`
    leaves `2 Var xᵢ Cov(xᵢ, xᵢ²)/det Σᵢᵢ` in the second equation, and `Cov(x, x²) ≥ E x · Var x > 0`
    for a nonconstant exposure in `[0, 1]`, so this is nonzero in every instance of Assumption 4
    (`paper_diag_not_solves`). With the minus sign the closed forms solve it (`solves_C`). Basis:
    Lean.

14. **Thm 5.3's `Δ` term, and what Cor 5.4 and Lemma B.5 need.**
    - *The printed rate is false.* The paper's last display multiplies `1/Δ²` by `(d_div d_out)³`, and
      the theorem drops the factor. On the family in `harshaw-thm53-rate.md`, `d_div³ d_out⁷ = o(n)`
      and `Δ√n → ∞`, but the MSE of `n V̂` diverges. Basis: exact computation at
      `k = 16, 81, 10⁴, 10⁶` (`test_thm_5_3_printed_rate_fails`) and hand limits from the closed form.
      It is not in Lean.
    - *The paper's proof, completed*, gives consistency when `d_div³ d_out³/(Δ² n) → 0`
      (`varHat_consistent`, Lean).
    - *A sharper bound.* The normal equations give `E Sᵢⱼ² = aᵢⱼ`, and `aᵢⱼ ≤ (det Σᵢⱼ)^{-1/2}` for
      `i ≠ j`, `aᵢᵢ ≤ 1/(4 det Σᵢᵢ)`. Hence, with `m = κ d_div d_out` and `K = d_out/(p(1−p))`,
      `E(n V̂ − n Var τ̂)² ≤ 8M⁴ (m³(K⁴ + 1/√Δ) + m²/(4Δ))/n` (`mse_vhat_le_sharp`, Lean). Along the
      family the condition `d_div³ d_out³/(√Δ n) → 0` fails, as it must.
    - *With the printed `Δ = ω(n^{-1/2})`*, consistency holds if also `(d_div d_out)⁴ = O(n)`
      (`varHat_consistent_omega`, Lean).
    - *Cor 5.4* assumes `d_div⁴ d_out¹⁰ = o(n)` after the exponents are exchanged, which gives
      `(d_div d_out)⁴ = O(n)`. So the corollary holds with the printed `Δ` condition (`ci_valid`,
      Lean), although the theorem its proof cites is false. An earlier version of this note and its
      Lean assumed `d_div³ d_out³/(Δ² n) → 0` without saying that the paper does not.
    - *Lemma B.5* assumes only `d_div³ d_out⁷ = o(n)` after the exchange, which does not give
      `(d_div d_out)⁴ = O(n)`. The Lean adds that condition, hence `conditional`. Without it the
      exchanged statement fails on family B: `n Var τ̂` stays in `[4, 4.5]` (exact computation at four
      values of `k`, `test_lemma_B_5_family_b`) while the MSE of `n V̂` diverges, and the block averages
      are asymptotically normal, so the ratio does not converge to one. That last step is a hand
      argument by hypercontractivity.

Findings first recorded with the B-series (`docs/superpowers/plans/2026-09-29-harshaw-lean-formalization.md`):
the `b_ii` sign error, Thm 5.1 false for general designs, the zero-covariance rule
(`zero_cov_rule_fails`), Prop 5.2's anti-conservative fallback, the Thm
5.3 rate (`harshaw-thm53-rate.md`), the factor `p(1−p)` in Prop 7.1, Prop C.2's signs, the §6
Bernoulli remark and the §7.1 all-or-nothing variance. Each of these is in Lean except the Thm 5.3
rate.

Typos that change nothing: `s E[·]` in the proof of Thm 6.1, `Φ^{-1}(α/2)` for `−Φ^{-1}(1 − α/2)` in
the proof of Cor 5.4, and the sums in Prop C.2, printed to `n`, which run over the `m` diversion
units.

## Assumption ledger

Hypotheses of the Lean theorems that the paper does not state, or states differently.

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Cor 5.4 (`ci_valid`) | `d_div⁴ d_out¹⁰ = o(n)` for the printed `d_out⁴ d_div¹⁰ = o(n)` | Thm 4.3 needs it | A slip in a hypothesis, read as Thm 4.3's condition (finding 14) |
| Lemma B.5 (`var_div_vhat_tendsto`) | `d_div³ d_out⁷ = o(n)` for the printed `d_out³ d_div⁷ = o(n)` | Thm 5.3 needs it | A slip in a hypothesis, read as Thm 5.3's condition |
| Lemma B.5 | `(d_div d_out)⁴ = O(n)` | Controls the `Δ` terms of the variance bound | Omitted by the paper; hence `conditional` (finding 14) |
| Thm 5.3 (`varHat_consistent`) | `d_div³ d_out³/(Δ² n) → 0` | The factor dropped from the paper's last display | Omitted by the paper; the theorem is false without some such condition |
| Thm 5.3 (`varHat_consistent_sharp`) | `d_div³ d_out³/(√Δ n) → 0`, `d_div² d_out²/(Δ n) → 0` | The two `Δ` terms of the sharper bound | Same |
| Thm 5.3 (`varHat_consistent_omega`) | `(d_div d_out)⁴ = O(n)` beside the printed conditions | Same | Same |
| Thm 5.1 (`varHatZ_unbiased_cluster`), Prop B.1 (`E_covHatZ_cluster`) | Independent cluster design, `0 < p < 1` | The zero rule | Omitted by the paper; false without it (finding 12) |
| Prop 5.2 | `𝓔` as the pairs with `det Σᵢⱼ = 0` | The printed `det Σᵢᵢ` makes the claim false | A slip in a definition (finding 9) |
| Lemma A.4 | Symmetric, pairwise dependency neighbourhoods | The variance step of Stein's method | Stronger than Ross's definition; hence `conditional` (finding 10) |
| Thm 5.3, Cor 5.4, Lemma B.5 | `Δₙ > 0` bounds only the determinants of pairs with `Cov(xᵢ, xⱼ) ≠ 0` and of single units | The zero rule removes the others | Weaker than the paper's minimum over all pairs |
| Thm 6.1, Thm 5.1, §7.1 A/A-test MSE | `Var xᵢ > 0` for every unit | Division | Presupposed by the expressions |
| Thm 4.2, Thm 5.3, Prop 5.2, asymptotic forms | At least one outcome unit eventually | Division by `n` | Implied by the setting |
| Cluster-design results | `0 < p < 1`; in sequences, `p(1−p) ≥ q > 0` | Positive exposure variance | Assumption 2 (constant treatment probability) |
| Cor 5.4 | `z ≥ 0` with `Φ(z) = 1 − α/2` | Defines the quantile | Implied by `α ≤ 1` |
| Prop C.1 | `n ≥ 2` | `φ = 1/(n−1)` | Presupposed by the expression |
| Prop 7.1 maximizers | `0 < p < 1`; clusterings as maps into a fixed label set | The factor `p(1−p)` is positive | Implied by the setting; label set as in finding 7 |
| Assumption 4 (`detD_eq_zero_iff`) | Full support | "Takes at most two values" on every assignment | No loss: restrict the design to its support |

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Thm 5.3 (and the rate counterexample) | corrected | major | Both the printed rate and the consistency conclusion fail under the paper's assumptions: on the family in `harshaw-thm53-rate.md`, `d_div³ d_out⁷ = o(n)` and `Δ√n → ∞` while the MSE of `n V̂` tends to infinity (exact computation and hand limits, not Lean). Three repaired conditions are proved (finding 14). |
| Thm 5.1 | corrected | major | The main unbiasedness claim for the variance estimator is false for general designs (`Thm51.varHatZ_biased_of_uncorrelated`); it holds for independent cluster designs. |
| App B.1 (`b_ii`) | corrected | moderate | The printed diagonal coefficient feeds the diagonal terms of `V̂` and never solves the system (`paper_diag_not_solves`), so a reader who implements the estimator from App B.1 gets the wrong diagonal weights. Not `major`: the error is one sign in a closed form, and the main theorems hold for coefficients that solve the normal equations (`solves_C`). |
| Prop B.1 | corrected | moderate | False for general designs with §5.1's zero rule (`covHatZ_biased`); true without the rule, and with it under cluster designs. Not `major`: it is the lemma behind Thm 5.1, which carries that severity, and the paper's own design class is not affected. |
| Prop 5.2 | asStated | moderate | The conclusion and the printed `O(|𝓔|/n)` rate hold under the paper's Assumptions 1 and 2 (`fallback_excess_le_cluster`). The argument before the proposition claims conservativeness term by term, which is false (`paper_fallback_anticonservative`: one fair coin, a single-cluster design). `fallback_needs_cluster` needs complete randomization, outside the paper's design class. A wrong step with the conclusion intact is `moderate`. `𝓔` is read as `det Σᵢⱼ = 0` (finding 9). |
| Lemma B.2 | asStated | moderate | The bound holds (`covHat_errors_dep_degree`), but the printed counting argument miscounts the dependent pairs (finding 3): a wrong proof step. |
| §5.1 zero-covariance rule | falseCounterexample | moderate | A secondary claim, false for general designs (`Bipartite.ZeroCov.zero_cov_rule_fails`). |
| Cor 5.4 | asStated | minor | The growth condition exchanges `d_div` and `d_out` relative to Thm 4.3, which the proof invokes: a slip in a hypothesis, read as intended (guide, section 1). With it the corollary holds under the printed `Δ` condition. The proof also cites Thm 5.3, which is false as printed; the Lean goes through the sharper bound of finding 14. Tagged `corrected` until the review; no failure of the printed statement is known. |
| Lemma B.5 | conditional | minor | The same exchange relative to Thm 5.3, and the Lean adds `(d_div d_out)⁴ = O(n)` (finding 14). The proof bounds the reciprocal of the printed ratio (finding 5). |
| Lemma A.4 | conditional | remark | The Lean asks for symmetric, pairwise dependency neighbourhoods (finding 10). Whether the lemma holds under Ross's weaker definition was not checked. |
| Prop C.2 | corrected | minor | Sign errors in a reformulation; the corrected identity holds. |
| §6 Bernoulli-design remark | falseCounterexample | minor | A remark, false for independent Bernoulli assignment of the diversion units, the paper's usual sense of a Bernoulli design. If "exactly Bernoulli" means exposures in `{0, 1}`, as the sentence before it may suggest, the remark is true (`E_tauI_binary`). |
| §7.1 all-or-nothing variance | corrected | minor | The variance is `1/4`, not `1`. The paragraph writes the two assignments as `𝟏` and `𝟎`; the value `1` belongs to the `±1` convention of the appendix proofs. |
| §7.1 A/A-test MSE | asStated | nit | The first sum is printed to `m`; it runs over the `n` outcome units. |
| Prop 7.1 | asStated | nit | The identity holds up to the positive factor `p(1−p)`, which does not change the maximizers. Sums over outcome units are printed to `m` (finding 7). |
| Thm 4.2, Thm 4.3, Lemma B.3, Prop C.1, Assumption 4, §7.2 at `φ = 0` | asStated | remark | Not errors: the sharpening by `d_out` (finding 2), the finite-sample Kolmogorov rate (finding 1), the `{0,1}` convention (finding 4), the `±1` form (finding 8), the iff characterization (finding 6), and "always" for "often" (finding 7). |

## Not formalized

- **Cor 5.4 and Lemma B.5 with the exponents exactly as printed.** Neither proved nor refuted. The
  Thm 5.3 families do not decide them: they have bounded `d_out`, and `d_div` too large for `d_div¹⁰`
  or `d_div⁷` to be `o(n)`.
- **That Lemma B.5 fails without `(d_div d_out)⁴ = O(n)`.** A hand argument on top of computed
  coefficients (finding 14).
- **Prop 7.1's maximizer statement over all partitions** when the label type has fewer elements
  than `D` (see finding 7).
- **Algorithm 1 as written.** `AcceptedMove` abstracts it: any unit may move to any cluster, and
  wedge sampling and the permutation loop are dropped. Its guarantees hold for every run of the
  algorithm, since each run is a chain of accepted moves. The paper states no such guarantee.
- **The Thm 5.3 rate counterexample family.** It needs closed forms for Walsh sums over growing
  graphs; it is computed exactly in `tests/test_exact_harshaw.py` (`harshaw-thm53-rate.md`). The
  repaired consistency theorems are in Lean.
- **Running times and the NP-hardness remark** for Corr-Clust (§7; Appendix C states neither,
  although the label names it), and the quality of
  Algorithm 1's local optimum beyond monotonicity: the paper claims no approximation ratio.
- **Simulations** (§8).

## Upstream search

Searches: `~/data/experiment-lib/logs/upstream-search/2026-12-22-harshaw-review.txt` and
`2026-12-23-harshaw-fixes.txt`, both against the v4.37.0 packages.

- **Ross's local-dependence Wasserstein bound with fourth moments (Lemma A.4): partial.** Two near
  statements. `TauCeti.Probability.wassersteinEDist_map_sum_le_of_dependencyNeighbourhoods`
  (`TauCeti/Probability/Distributions/Gaussian/Stein/LocalDependence.lean`) assumes only Ross's
  marginal neighbourhood condition, but leaves `Var(∑ᵢ Xᵢ ∑_{j ∈ Nᵢ} Xⱼ)` in the bound.
  `ProbabilityTheory.wassersteinEDist_one_localDependence_variance_le`
  (`PaperLib/Probability/SteinMethod/LocalDependence.lean`) is a Chen, Goldstein and Shao form. Neither
  has the `√(∑ E Xᵢ⁴)` term. `ExperimentLib/Probability/CentralLimitTheorem/PairDependencyW1.lean`
  does (with `√26`); it is an attributed copy of a PaperLib module,
  `Probability/SteinMethod/DependencyGraph.lean`, that the v4.37.0 release no longer has.
- **Rinott's Kolmogorov bound for dependency graphs (Thm 4.3): present.** Causalean's
  `Causalean.Mathlib.Probability.SteinMethod.DepGraph.abs_map_depSum_Iic_sub_le`.
- **Variance of a locally dependent sum (Thm 5.3): present in this repository.**
  `ExperimentLib.Statistics.DesignBased.Var_sum_le_sum_card_mul_Var`.
- **The lower bound on a second-order chaos of `p`-biased coins behind `aᵢⱼ ≤ (det Σᵢⱼ)^{-1/2}`
  (`chaos_floor`): partial.** `PaperLib/Combinatorics/BooleanFunction/HypercontractiveBasis.lean` and
  `TauCeti/Analysis/Fourier/BooleanCube/Walsh.lean` have the orthonormal bases from which it would
  follow by Parseval; no statement of the bound was found. The Lean proves it by induction on the
  coins, in Causalean's finite-design language, in less space than a translation would take.

## Modules

- `ExposureVariance.lean`: Lemma A.2 for general designs; `detD_eq_zero_iff`.
- `Consistency.lean`: Lemma A.3, Thm 4.2 (printed and sharpened), `growth_of_sparse`.
- `Kolmogorov.lean`: `rinottErr`, `erl_kolmogorov_of_bound`, `erl_kolmogorov`,
  `erl_kolmogorov_floor`, `tendsto_rinottErr`, `erl_kolmogorov_tendsto`, `erl_clt_rate`,
  `erl_clt_var_floor`.
- `Ross.lean`: Lemma A.4. `Wasserstein.lean`: the Wasserstein form of Thm 4.3.
- `VarianceLemmas.lean`: Lemma B.2's count, Lemmas B.3 and B.4.
- `DependencyDegree.lean`: Lemmas A.1 and B.2 as statements about dependency neighbourhoods.
- `VarConsistency.lean`: Thm 5.3 by the paper's route. `VarSharp.lean`: the sharper bound and its two
  consistency theorems.
- `CIValidity.lean`: Lemma B.5 and Cor 5.4. `NonVacuity.lean`: the witness `W`.
- `Thm51Counterexample.lean`: Thm 5.1. `PropB1.lean`: Prop B.1 with the zero rule.
- `ClosedForms.lean`: App B.1's printed diagonal pair.
- `Conservative.lean`, `FallbackAggregate.lean`, `FallbackAsymptotic.lean`: Prop 5.2, repaired and
  printed fallbacks, finite-sample and asymptotic.
- `Design.lean`: Prop 7.1 argmax form, `φ = 0`, penalty sign, Algorithm 1, Prop C.1 with `±1`.
- `Witness.lean`: witnesses on `Bipartite.NonVacuity.W`.
- `WitnessWasserstein.lean`: witnesses for Lemma A.4 and the Wasserstein limit, on the same `W`.
- `WitnessFallback.lean`: witnesses for Prop 5.2's asymptotic forms.
- `WitnessSmall.lean`: witnesses on the dependent graph `G2` and the cycle sequence `Cyc`.
- `Paper.lean`: aliases by paper numbering.

## Statement grades

The grades of the aliases that existed on 2026-12-22 come from an independent reader of the Lean. The
entries for `prop_B_1_cluster`, `prop_B_1_printed_false`, `app_B_1_solves`, `app_B_1_printed_false`,
`thm_5_3_sharp_rate`, `thm_5_3_sharp`, `thm_5_3_printed_delta`, `lemma_A_1_dependency` and
`lemma_B_2_dependency`, and the new statements of `cor_5_4` and `lemma_B_5`, were written on
2026-12-23 with the Lean itself. A separate reader then read the Lean of the new and changed statements, compared it
with the outline's quotations (2026-12-23), and agreed with every grade. In the entries, `T`
is `τ̂`, `t_i` is `τ̂ᵢ`, `detD_i` is `det Σᵢᵢ`, `detS_ij` is `det Σᵢⱼ`, and Solves means the normal
equations of Prop B.1.

```yaml
- alias: prop_3_1
  label: "Proposition 3.1"
  grade: matched
  back_translation: |
    For any graph G and real a_i, b_i, with y_i(z) = a_i + b_i x_i(z):
    (1/n) sum_i [y_i(1,...,1) - y_i(0,...,0)] = (1/n) sum_i b_i.
- alias: thm_4_1
  label: "Theorem 4.1"
  grade: matched
  back_translation: |
    For any graph, any real a, b, and any design P on {0,1}^D (not necessarily clustered) with Var x_i > 0 for all i,
    E[T] = ATTE, where y_i = a_i + b_i x_i.
- alias: thm_4_2
  label: "Theorem 4.2"
  grade: matched
  back_translation: |
    Cluster design with p in (0,1), linear outcomes with |y_i(z)| ≤ M for all i and z, clusters of size ≤ kappa,
    d_div(j) ≤ dD, d_out(i) ≤ dO, n > 0. Then
    E[(T - tau)^2] ≤ kappa dD dO [M (2 + dO/(p(1-p)))]^2 / n.
- alias: thm_4_2_sharp
  label: "Theorem 4.2"
  grade: matched
  back_translation: |
    Cluster design with p in (0,1), linear outcomes with |y| ≤ M, cluster sizes ≤ kappa, degrees ≤ dD, dO, n > 0. Then E[(T - tau)^2] ≤ (kappa dD dO) (M^2 dO/(p(1-p))) / n.
- alias: thm_4_2_asymptotic
  label: "Theorem 4.2"
  grade: matched
  back_translation: |
    Sequence of experiments with p_m(1-p_m) ≥ q > 0, |y| ≤ M, cluster sizes ≤ kappa (q, M, kappa constant in m),
    d_div ≤ dD_m, d_out ≤ dO_m, n_m > 0 for all large m, and dD_m dO_m^3 / n_m -> 0.
    Then E[(T_m - tau_m)^2] -> 0, and for every eps > 0, Pr(|T_m - tau_m| ≥ eps) -> 0.
- alias: thm_4_2_asymptotic_sharp
  label: "Theorem 4.2"
  grade: matched
  back_translation: |
    Sequence of experiments with p_m(1-p_m) ≥ q > 0, |y| ≤ M, cluster sizes ≤ kappa, d_div ≤ dD_m, d_out ≤ dO_m,
    n_m > 0 for all large m, and dD_m dO_m^2 / n_m -> 0.
    Then E[(T_m - tau_m)^2] -> 0, and for every eps > 0, Pr(|T_m - tau_m| ≥ eps) -> 0.
- alias: example_4_2_sparse
  label: "Example after Theorem 4.2"
  grade: matched
  back_translation: |
    Real analysis only. Let a ≥ 0, b real, and real sequences m_k, N_k > 0, dD_k ≥ 0, dO_k ≥ 0 with dD_k ≤ a
    and dO_k ≤ b m_k / N_k. If m_k^3 / N_k^4 -> 0 then dD_k dO_k^3 / N_k -> 0.
- alias: thm_4_3_finite
  label: "Theorem 4.3"
  grade: matched
  back_translation: |
    Cluster design, p in (0,1), linear outcomes, |y| ≤ M, cluster sizes ≤ kappa, d_div ≤ dD, d_out ≤ dO,
    V = Var T > 0. For every real s:
    |Pr((T - tau)/sqrt V ≤ s) - Phi(s)| ≤ R(k, n, B), where k = kappa dD dO, B = M(2 + dO/(p(1-p)))/(n sqrt V),
    R(k,N,B) = (2 pi)^{-1/2} k B + 16 sqrt N k^{3/2} B^2 + 10 N k^2 B^3.
- alias: thm_4_3
  label: "Theorem 4.3"
  grade: matched
  back_translation: |
    Sequence with p_m(1-p_m) ≥ q > 0, M ≥ 0 and |y| ≤ M, cluster sizes ≤ kappa, d_div ≤ dD_m, d_out ≤ dO_m,
    n_m V_m ≥ c > 0 for all large m, and dD_m^4 dO_m^10 / n_m -> 0.
    Let r_m = R(kappa dD_m dO_m, n_m, M(2 + dO_m/q)/sqrt(c n_m)) with R as in thm_4_3_finite.
    Then r_m -> 0, and for all large m, simultaneously for all s,
    |Pr((T_m - tau_m)/sqrt V_m ≤ s) - Phi(s)| ≤ r_m.
- alias: thm_4_3_limit
  label: "Theorem 4.3"
  grade: matched
  back_translation: |
    Same hypotheses as thm_4_3. For each real s, Pr((T_m - tau_m)/sqrt V_m ≤ s) -> Phi(s).
- alias: thm_4_3_wasserstein
  label: "Theorem 4.3"
  grade: side result
  back_translation: |
    Cluster design, p in (0,1), linear outcomes, |y| ≤ M, cluster sizes ≤ kappa, degrees ≤ dD, dO, V = Var T > 0.
    With Dk = kappa dD dO, K = M(2 + dO/(p(1-p))), sigma = sqrt V:
    W_1(law of (T - tau)/sigma, N(0,1)) ≤ Dk^2 K^3/(sigma^3 n^2) + sqrt(28/pi) Dk^{3/2} K^2/(sigma^2 n^{3/2}).
    W_1 is the infimum over couplings of E|X - Z| (extended nonnegative real).
- alias: thm_4_3_wasserstein_limit
  label: "Theorem 4.3"
  grade: matched
  back_translation: |
    Same hypotheses as thm_4_3 (including n_m V_m ≥ c eventually and dD^4 dO^10 = o(n)).
    Then W_1(law of (T_m - tau_m)/sqrt V_m, N(0,1)) -> 0.
- alias: remark_4_3
  label: "Remark after Theorem 4.3"
  grade: matched
  back_translation: |
    Hypotheses of thm_4_3 except the growth condition, plus: there is v > 0 with Var x_{m,i} ≥ v for all m, i;
    growth condition dD_m^4 dO_m^4 / n_m -> 0.
    Then with r_m = R(kappa dD_m dO_m, n_m, M(2 + 1/v)/sqrt(c n_m)): r_m -> 0 and, for all large m and all s,
    |Pr((T_m - tau_m)/sqrt V_m ≤ s) - Phi(s)| ≤ r_m.
- alias: prop_B_1
  label: "Proposition B.1"
  grade: repair
  back_translation: |
    Any finite design, any exposures x (need not come from a graph), linear outcomes y_k = a_k + b_k x_k,
    a fixed pair (i,j) (i = j allowed), reals (a,b,c) satisfying Solves(i,j,a,b,c), Var x_i != 0, Var x_j != 0.
    Then E[c_ij] = Cov(t_i, t_j).
- alias: prop_B_1_cluster
  label: "Proposition B.1"
  grade: repair
  back_translation: |
    Cluster design with p in (0,1), linear outcomes, a pair (i,j) and reals (a,b,c) with Solves(i,j,a,b,c).
    Let c0_ij = 0 if Cov(x_i,x_j) = 0, and c0_ij = c_ij otherwise. Then E[c0_ij] = Cov(t_i, t_j).
- alias: prop_B_1_printed_false
  label: "Proposition B.1"
  grade: counterexample
  back_translation: |
    A concrete instance: the design, graph and outcomes of thm_5_1_counterexample. detS_12 > 0; Var x_i > 0 for both i;
    the closed-form coefficients satisfy Solves(1,2); E[c0_12] = 0 (c0 as in prop_B_1_cluster); and
    Cov(t_1,t_2) = -1/2.
- alias: thm_5_1_cluster
  label: "Theorem 5.1"
  grade: repair
  back_translation: |
    Cluster design with p in (0,1), linear outcomes, coefficient arrays a, b, c solving the normal equations on every
    pair (i,j), diagonal included, with Cov(x_i,x_j) != 0, and Var x_i != 0 for all i.
    Let Vhat = (1/n^2) sum_{i,j} [0 if Cov(x_i,x_j) = 0, else c_ij].
    Then E[Vhat] = Var T.
- alias: thm_5_1_counterexample
  label: "Theorem 5.1"
  grade: counterexample
  back_translation: |
    A concrete instance. D = 4 units; design uniform on the 6 assignments treating exactly 2 of them.
    O = 2 units with weights (0,0,1/4,3/4) and (0,1/2,1/4,1/4); y_i = x_i. Then:
    detD_i > 0 for both i; detS_ij > 0 for i != j; Cov(x_1,x_2) = 0; and for the zero-rule estimator Vhat
    (as in thm_5_1_cluster) with closed-form coefficients, E[Vhat] - Var T = 1/4.
- alias: thm_5_1_all_pairs
  label: "Theorem 5.1"
  grade: repair
  back_translation: |
    Any finite design, any exposures with Var x_i != 0, linear outcomes, and coefficients satisfying Solves on EVERY
    pair (i,j). Let Vhat = (1/n^2) sum_{i,j} c_ij (no zeroing of uncorrelated pairs). Then E[Vhat] = Var T.
- alias: app_B_1_solves
  label: "Appendix B.1"
  grade: repair
  back_translation: |
    Any finite design, any real exposures, any pair (i,j) with detD_i != 0 if i = j and detS_ij != 0 if i != j.
    Then Solves(i,j,a,b,c) holds for: i != j, the three Cramer quotients as printed; i = j,
    a = Var x_i/detD_i, b = -Cov(x_i,x_i^2)/detD_i, c = 0.
- alias: app_B_1_printed_false
  label: "Appendix B.1"
  grade: counterexample
  back_translation: |
    Any finite design, a unit i whose exposure lies in [0,1], with Var x_i > 0 and detD_i != 0. Then
    Solves(i,i,a,b,0) fails for a = Var x_i/detD_i and b = +Cov(x_i,x_i^2)/detD_i.
- alias: app_B_1_diag
  label: "Appendix B.1"
  grade: side result
  back_translation: |
    Real algebra only. For reals V2, C, V with V V2 - C^2 != 0:
    (V/(V V2 - C^2)) C + (C/(V V2 - C^2)) V = 0  if and only if  V C = 0.
- alias: prop_5_2
  label: "Proposition 5.2"
  grade: matched
  back_translation: |
    Cluster design with p in (0,1), linear outcomes with |y| ≤ M, n > 0, and a, b, c solving the normal equations
    on every i != j with detS_ij != 0. Define the weight R_i = Q_ii - S_ii (closed-form diagonal coefficients) if
    detD_i != 0, else Q_ii. Define the term u_ij as:
      i = j: y_i^2 R_i;
      i != j and detS_ij = 0: y_i y_j (R_i + R_j)/2;
      else, if Cov(x_i,x_j) = 0: 0;
      else: c_ij.
    Vhat = (1/n^2) sum u_ij. Let E* = {(i,i) : detD_i = 0} union {(i,j), i != j : detS_ij = 0}.
    Then 0 ≤ n (E[Vhat] - Var T) ≤ 4 M^2 |E*| / n.
- alias: prop_5_2_asymptotic
  label: "Proposition 5.2"
  grade: matched
  back_translation: |
    Sequence with p(1-p) ≥ q > 0, |y| ≤ M, coefficients solving the normal equations on every non-degenerate
    off-diagonal pair, n_m > 0 eventually, and |E*_m| / n_m -> 0. With Vhat and E* as in prop_5_2:
    n_m (E[Vhat_m] - Var T_m) -> 0.
- alias: prop_5_2_repaired
  label: "Proposition 5.2"
  grade: side result
  back_translation: |
    Cluster design, p in (0,1), linear outcomes, |y| ≤ M, d_out ≤ dO, n > 0. Take any decidable relation 'good'
    on pairs and coefficients solving the normal equations on every good pair. Define
      g_i = c_ii if good(i,i), else y_i^2 Q_ii;
      term_ij = g_i if i = j; c_ij if i != j and good(i,j); (g_i + g_j)/2 otherwise.
    Vhat' = (1/n^2) sum term_ij. Then
    0 ≤ n (E[Vhat'] - Var T) ≤ (2 M^2 dO/(p(1-p))) |{pairs not good}| / n.
- alias: prop_5_2_repaired_asymptotic
  label: "Proposition 5.2"
  grade: side result
  back_translation: |
    Sequence with p(1-p) ≥ q > 0, |y| ≤ M, d_out ≤ dO_m, relations good_m with solutions on good pairs,
    n_m > 0 eventually, and dO_m |bad_m| / n_m -> 0. Then n_m (E[Vhat'_m] - Var T_m) -> 0.
- alias: prop_5_2_tight
  label: "Proposition 5.2"
  grade: side result
  back_translation: |
    Any finite design, units i != j with identical exposures x_j = x_i, Var x_i != 0, intercepts a_i = M,
    a_j = -M, all slopes 0, and a relation 'good' with good(i,i), good(j,j), not good(i,j).
    Define e_ij = (Var t_i + Var t_j)/2 - Cov(t_i,t_j) + (d_i + d_j)/2, where d_k = 0 if good(k,k) and b_k^2
    otherwise. Then e_ij = 2 M^2 / Var x_i.
- alias: prop_5_2_fallback_false
  label: "Proposition 5.2"
  grade: side result
  back_translation: |
    One fair coin z; x_1 = x_2 = z; y_1 = z, y_2 = -z. Then
    E[y_1 y_2 (Q_11 + Q_22)/2] = -2 and Cov(t_1, t_2) = -1.
- alias: prop_5_2_conservative
  label: "Proposition 5.2"
  grade: side result
  back_translation: |
    Cluster design, p in (0,1), linear outcomes (no boundedness), a, b, c solving the normal equations on every
    i != j with detS_ij != 0. With Vhat as in prop_5_2:
    E[Vhat] - Var T = (1/n^2) sum_{i,j} 1[detD_i = 0 and x_j = x_i (as functions)] b_i b_j,
    and Var T ≤ E[Vhat].
- alias: prop_5_2_printed_needs_cluster
  label: "Proposition 5.2"
  grade: side result
  back_translation: |
    A concrete instance. D = 3; design treats exactly one diversion unit, uniformly. x_1 = z_3, x_2 = z_2;
    y_1 = -1 - x_1, y_2 = x_2. For Vhat as in prop_5_2 (all coefficients set to 0):
    E[Vhat] = 51/16 and Var T = 39/8.
- alias: thm_5_3
  label: "Theorem 5.3"
  grade: repair
  back_translation: |
    Sequence with p(1-p) ≥ q > 0, |y| ≤ M, cluster sizes ≤ kappa, degrees ≤ dD_m, dO_m, and numbers
    Delta_m > 0 with, for every m: detD_i ≥ Delta_m for all i, and detS_ij ≥ Delta_m for all i != j with
    Cov(x_i,x_j) != 0. n_m > 0 eventually, dD^3 dO^7 / n -> 0, and dD^3 dO^3 / (Delta^2 n) -> 0.
    Let Vhat_m be the zero-rule estimator (thm_5_1_cluster) with closed-form coefficients. Then
    E[(n_m Vhat_m - n_m Var T_m)^2] -> 0 and, for every eps > 0,
    Pr(|n_m Vhat_m - n_m Var T_m| ≥ eps) -> 0.
- alias: thm_5_3_sharp_rate
  label: "Theorem 5.3"
  grade: repair
  back_translation: |
    Cluster design with p in (0,1), linear outcomes |y| ≤ M, cluster sizes ≤ kappa, degrees ≤ dD, dO, n > 0, and
    Delta > 0 with detD_i ≥ Delta for all i and detS_ij ≥ Delta for all i != j with Cov(x_i,x_j) != 0.
    With k = kappa dD dO, K = dO/(p(1-p)) and Vhat as in thm_5_3:
    E[(n Vhat - n Var T)^2] ≤ 8 M^4 [k^3 (K^4 + Delta^{-1/2}) + k^2/(4 Delta)] / n.
- alias: thm_5_3_sharp
  label: "Theorem 5.3"
  grade: repair
  back_translation: |
    Sequence with p(1-p) ≥ q > 0, |y| ≤ M, cluster sizes ≤ kappa, degrees ≤ dD_m, dO_m, and Delta_m > 0 with the
    determinant floors of thm_5_3 at every m. n_m > 0 eventually, and dD^3 dO^7/n -> 0,
    dD^3 dO^3/(Delta^{1/2} n) -> 0, dD^2 dO^2/(Delta n) -> 0. Then the two conclusions of thm_5_3 hold.
- alias: thm_5_3_printed_delta
  label: "Theorem 5.3"
  grade: repair
  back_translation: |
    Sequence with p(1-p) ≥ q > 0, |y| ≤ M, cluster sizes ≤ kappa, degrees ≤ dD_m, dO_m, and Delta_m > 0 with the
    determinant floors of thm_5_3 at every m. dD^3 dO^7/n -> 0, Delta n^{1/2} -> infinity, and dD^4 dO^4/n ≤ B for all
    large m, for some constant B. Then the two conclusions of thm_5_3 hold.
- alias: cor_5_4
  label: "Corollary 5.4"
  grade: matched
  back_translation: |
    Sequence with p(1-p) ≥ q > 0, M ≥ 0 and |y| ≤ M, cluster sizes ≤ kappa, degrees ≤ dD_m, dO_m,
    n_m Var T_m ≥ c > 0 eventually, dD^4 dO^10/n -> 0, Delta_m > 0 with the determinant floors of thm_5_3 at
    every m, and Delta_m n_m^{1/2} -> infinity. Let z ≥ 0 with Phi(z) = 1 - alpha/2. Then
    Pr(|tau_m - T_m| ≤ z sqrt(Vhat_m)) -> 1 - alpha. Matched under the outline's reading of the growth
    condition; the printed one has the exponents of dD and dO exchanged.
- alias: thm_6_1
  label: "Theorem 6.1"
  grade: regularity
  back_translation: |
    Any finite design, any families X_i, Y_i of real statistics (Y_i need not be a function of X_i) with
    Var X_i > 0. Then E[(1/n) sum_i Y_i (X_i - E X_i)/Var X_i] = (1/n) sum_i Cov(X_i,Y_i)/Var X_i.
- alias: prop_7_1
  label: "Proposition 7.1"
  grade: matched
  back_translation: |
    Define Obj_phi(clus) = sum_i Var x_i - phi sum_i sum_{k != i} Cov(x_i,x_k), moments under the cluster design.
    Define w*_{jj'} = (1+phi) sum_i w_ij w_ij' - phi (sum_i w_ij)(sum_i w_ij') and
    CC(clus) = sum_c sum_{j,j' in cluster c} w*_{jj'} (ordered pairs, j = j' included).
    For any p in [0,1], real phi, and clus: D -> C:  Obj_phi(clus) = p(1-p) CC(clus).
- alias: prop_7_1_argmax
  label: "Proposition 7.1"
  grade: matched
  back_translation: |
    For p in (0,1), real phi, and a fixed finite label set C: a map clus: D -> C maximizes Obj_phi over all maps
    D -> C if and only if it maximizes CC over all maps D -> C.
- alias: alg_1_mono
  label: "Algorithm 1"
  grade: weaker
  back_translation: |
    Call clus -> clus' an accepted move if clus' is clus with one unit j relabelled to some c, clus' satisfies an
    arbitrary predicate 'allowed', and CC_w(clus) < CC_w(clus') (w any weights). Then along any finite chain of
    accepted moves (including the empty one) from clus to clus', CC_w(clus) ≤ CC_w(clus').
- alias: alg_1_no_cycling
  label: "Algorithm 1"
  grade: weaker
  back_translation: |
    For any weights and predicate 'allowed', the accepted-move relation (as in alg_1_mono) has no infinite chain
    (its converse is well-founded).
- alias: sec_7_2_phi_zero
  label: "§7.2 single cluster at φ = 0"
  grade: matched
  back_translation: |
    For p in [0,1], any clus: D -> C and any label c0: Obj_0(clus) ≤ Obj_0(constant map c0).
- alias: sec_7_2_penalty
  label: "§7.2 penalty term"
  grade: matched
  back_translation: |
    Cluster design with p in [0,1], phi ≥ 0: Obj_phi(clus) ≤ sum_i Var x_i.
- alias: sec_7_2_penalty_eq
  label: "§7.2 penalty term"
  grade: matched
  back_translation: |
    Cluster design with p in [0,1], phi > 0: Obj_phi(clus) = sum_i Var x_i if and only if Cov(x_i,x_k) = 0 for all
    i != k.
- alias: prop_C_1
  label: "Proposition C.1"
  grade: regularity
  back_translation: |
    Let x±_i = sum_j w_ij (2 z_j - 1) and Spread = sum_i (x±_i - mean_k x±_k)^2. Cluster design with p in [0,1],
    n ≥ 2. Then E[Spread] = 4 ((n-1)/n) Obj_{1/(n-1)}(clus), where Obj uses the {0,1} exposures x_i.
- alias: prop_C_1_argmax
  label: "Proposition C.1"
  grade: regularity
  back_translation: |
    With n ≥ 2, p in [0,1], and two clusterings clus, clus' into the same label set:
    E Spread(clus) ≤ E Spread(clus') iff Obj_{1/(n-1)}(clus) ≤ Obj_{1/(n-1)}(clus').
- alias: prop_C_2
  label: "Proposition C.2"
  grade: repair
  back_translation: |
    Any real weights w_{jj'} (no symmetry) and clus: D -> C:
    sum_{same cluster} w - sum_{all j,j'} min(0,w) =
    sum_{j,j'} [max(0,w) if same cluster, else -min(0,w)].
- alias: prop_C_2_printed_false
  label: "Proposition C.2"
  grade: counterexample
  back_translation: |
    For D = {1,2}, clus = identity, w = 0 on the diagonal and -1 off it, the identity of prop_C_2 with
    +min(0,w) (in place of -min(0,w)) for pairs in different clusters is false (left side 2, right side -2).
- alias: lemma_A_1_dependency
  label: "Lemma A.1"
  grade: matched
  back_translation: |
    Cluster design, linear outcomes, cluster sizes ≤ kappa, d_div ≤ dD, d_out ≤ dO. Let N_i be the units sharing a
    cluster with i, and e_i = t_i - b_i. Then i is in N_i, j in N_i iff i in N_j, each e_i is independent of
    (e_k)_{k not in N_i}, each pair (e_i,e_j) is independent of (e_k)_{k not in N_i union N_j}, and
    |N_i| ≤ kappa dD dO for every i.
- alias: lemma_A_1
  label: "Lemma A.1"
  grade: side result
  back_translation: |
    Deterministic. If every cluster has at most kappa diversion units, d_div ≤ dD and d_out ≤ dO, then for every
    i, |N_i| ≤ kappa dD dO (N_i = units sharing a cluster with i, including i).
- alias: lemma_A_2
  label: "Lemma A.2"
  grade: matched
  back_translation: |
    Any design on {0,1}^D, p in [0,1], with Var(z_j) = p(1-p) for every j and Cov(z_j,z_l) ≥ 0 for j != l.
    Then p(1-p)/d_out(i) ≤ Var x_i.
- alias: lemma_A_3
  label: "Lemma A.3"
  grade: matched
  back_translation: |
    Cluster design, p in (0,1), linear outcomes with |y| ≤ M, d_out ≤ dO. For every unit i and natural number s:
    E|b_i - t_i|^s ≤ (M(2 + dO/(p(1-p))))^s, where b_i is the unit slope.
- alias: lemma_B_2_dependency
  label: "Lemma B.2"
  grade: matched
  back_translation: |
    Cluster design with p in (0,1), linear outcomes, any coefficient arrays, cluster sizes ≤ kappa, d_div ≤ dD,
    d_out ≤ dO. For ordered pairs q = (i,j) let e_q = Cov(t_i,t_j) - c0_ij (c0 as in prop_B_1_cluster). Then there are
    sets N_q of pairs, containing q and symmetric, with e_q independent of (e_r)_{r not in N_q} (and the same for each
    two errors), and |N_q| ≤ 4 (kappa dD dO)^2 for every q.
- alias: lemma_B_2
  label: "Lemma B.2"
  grade: side result
  back_translation: |
    Deterministic count. If |N_i| ≤ m for all i, then for fixed i, j the number of ordered pairs (k,l) with
    l in N_k and (k or l in N_i union N_j) is at most 4 m^2.
- alias: lemma_B_3
  label: "Lemma B.3"
  grade: matched
  back_translation: |
    Any finite design and any exposures in [0,1]. For a pair (i,j) and Delta > 0 with Delta ≤ detD_i (if i = j)
    or Delta ≤ detS_ij (if i != j), the closed-form coefficients satisfy |a|, |b|, |c| ≤ 2/Delta.
- alias: lemma_B_4
  label: "Lemma B.4"
  grade: matched
  back_translation: |
    Cluster design, p in (0,1), linear outcomes |y| ≤ M, d_out ≤ dO, pair (i,j) and Delta > 0 with the determinant
    floor of lemma_B_3. With closed-form coefficients:
    Var(c_ij) ≤ 2 M^4 ((dO/(p(1-p)))^4 + 1/Delta^2).
- alias: lemma_B_5
  label: "Lemma B.5"
  grade: extra hypothesis
  back_translation: |
    Sequence with p(1-p) ≥ q > 0, |y| ≤ M, cluster sizes ≤ kappa, degrees ≤ dD_m, dO_m, and Delta_m > 0 with the
    determinant floors of thm_5_3 at every m. n_m Var T_m ≥ c > 0 eventually, dD^3 dO^7/n -> 0,
    Delta_m n_m^{1/2} -> infinity, and dD^4 dO^4/n ≤ B for all large m, for some constant B (this last condition is
    not in the paper). Then for every eps > 0, Pr(|Var T_m / Vhat_m - 1| ≥ eps) -> 0.
- alias: lemma_A_4
  label: "Lemma A.4"
  grade: extra hypothesis
  back_translation: |
    Probability space, finite index set of size n, real e_i, sets N_i such that: e_i measurable; i in N_i;
    j in N_i iff i in N_j; e_i independent of (e_k)_{k not in N_i}; and for all i, j the pair (e_i,e_j) is
    independent of (e_k)_{k not in N_i union N_j}. Also e_i in L^4, E e_i = 0, |N_i| ≤ Dk, sigma > 0 and
    Var((1/n) sum e_i) = sigma^2. Then
    W_1(law of ((1/n) sum e_i)/sigma, N(0,1)) ≤
      Dk^2/(sigma^3 n^3) sum_i E|e_i|^3 + sqrt(28/pi) Dk^{3/2}/(n^2 sigma^2) sqrt(sum_i E e_i^4).
- alias: lemma_A_4_replacement
  label: "Lemma A.4"
  grade: side result
  back_translation: |
    Probability space, finite family X_i of N variables with a dependency graph: a reflexive symmetric relation
    such that any two finite index sets with no related pair give independent tuples; each X_i measurable. If every
    closed neighbourhood has at most k elements, |X_i| ≤ B everywhere, E X_i = 0, and E(sum X_i)^2 = 1, then for
    every s: |Pr(sum X_i ≤ s) - Phi(s)| ≤ (2 pi)^{-1/2} k B + 16 sqrt N k^{3/2} B^2 + 10 N k^2 B^3.
- alias: assumption_4_diag
  label: "Assumption 4"
  grade: matched
  back_translation: |
    Finite design giving every assignment positive probability, any real statistic x. Then
    Var x Var(x^2) - Cov(x,x^2)^2 = 0 iff there are reals a, b with x(z) in {a,b} for every z.
- alias: assumption_4_single
  label: "Assumption 4"
  grade: matched
  back_translation: |
    If unit i has w_ij = 0 for all j != j0, then under every design on {0,1}^D, detD_i = 0.
- alias: sec_5_zero_cov_rule_false
  label: "§5.1 zero-covariance rule"
  grade: counterexample
  back_translation: |
    A concrete instance. D = 3 with z_1, z_2 independent fair coins and z_3 = 1[z_1 = z_2]. x_1 = (z_1+z_2)/2,
    x_2 = z_3, y_i = x_i. Then Cov(x_1,x_2) = 0 and Cov(t_1,t_2) != 0.
- alias: sec_6_bernoulli_false
  label: "§6 Bernoulli-design remark"
  grade: counterexample
  back_translation: |
    D = 2 with independent fair coins, one outcome unit with weights (1/3, 2/3), response y = x^3. Then
    E[T] = 44/45 while the ATTE of y is 1.
- alias: sec_6_binary
  label: "§6 Bernoulli-design remark"
  grade: side result
  back_translation: |
    Any finite design, a unit whose exposure X_i takes only values 0 and 1 with Var X_i != 0, and outcome
    mu_i(X_i) for an arbitrary real function mu_i. Then E[t_i] = mu_i(1) - mu_i(0).
- alias: sec_6_all_or_nothing
  label: "§7.1 all-or-nothing exposure variance"
  grade: repair
  back_translation: |
    Under the design that treats all of D or none, each with probability 1/2, Var x_i = 1/4 for every graph and i.
- alias: sec_6_variance_max
  label: "§7.1 all-or-nothing exposure variance"
  grade: repair
  back_translation: |
    Under any design on {0,1}^D, for any graph and unit i, Var x_i ≤ 1/4.
- alias: sec_7_1_aa_mse
  label: "§7.1 A/A-test MSE"
  grade: regularity
  back_translation: |
    Any finite design, exposures with Var x_i != 0, outcomes y_i = a_i constant (zero slopes). Then
    E[T^2] = (1/n)^2 sum_{i,j} a_i a_j Cov(x_i,x_j)/(Var x_i Var x_j).
```

## Proof sketches

```yaml
- label: "Proposition 3.1"
  sketch: |
    Each row of the weight matrix sums to one, so the exposure is 1 when every diversion unit is treated and 0 when none is (`x_allTrue`, `x_allFalse`). Each unit's total effect is therefore its slope, and averaging gives the claim (`atte_linear`).
- label: "Theorem 4.1"
  sketch: |
    For one unit, the expectation of the term is `Cov(x_i, y_i) / Var x_i` (`E_tauI`), and linearity of the response gives `Cov(x_i, y_i) = b_i Var x_i`, so the term is unbiased for the slope (`E_tauI_linear`). Average over units and apply `atte_linear`.
- label: "Theorem 4.2"
  sketch: |
    Unbiasedness makes the mean squared error equal to `Var τ̂`, a double sum of covariances of the unit terms. Covariances vanish for units that share no cluster, and each unit has at most `κ d_div d_out` partners (`card_dep_le`). Each variance is at most `M² / Var x_i ≤ M² d_out / (p(1−p))` (`Var_xc_ge`) and each covariance is at most the average of two variances, which gives the sharpened bound `mse_le`; the printed bound `mse_le_paper` is weaker algebraically. The limits follow by squeezing and Chebyshev, so the Lean route gains a factor `d_out` over the paper, which squares the pointwise bound of Lemma A.3.
- label: "Example after Theorem 4.2"
  sketch: |
    Pure real analysis: bound `d_div` by its constant `a` and `d_out` by `b m / n`, so `d_div d_out³ / n` is at most `a b³ m³ / n⁴`. The last quantity tends to zero because `m = o(n^{4/3})`, encoded as `m³ / n⁴ → 0`, and squeezing finishes (`growth_of_sparse`).
- label: "Theorem 4.3"
  sketch: |
    The summands `(τ̂_i − b_i)/(n σ)` each read only the clusters that unit `i` touches, so they have a dependency graph of degree at most `κ d_div d_out`, are bounded by Lemma A.3, have mean zero, and have a sum with variance one. Causalean's Rinott bound (`abs_map_depSum_Iic_sub_le`) then gives the finite-sample Kolmogorov inequality `erl_kolmogorov`, and the growth condition makes the error vanish (`erl_clt_rate`, `erl_clt`). A second route follows the paper: the errors satisfy the hypotheses of Lemma A.4 (`erl_errors_lemma_A_4`), which gives the Wasserstein display and its limit (`erl_wasserstein`, `erl_wasserstein_tendsto`).
- label: "Remark after Theorem 4.3"
  sketch: |
    A floor `Var x_i ≥ v` replaces the bound `|τ̂_i − b_i| ≤ M(2 + d_out/(p(1−p)))` by the constant `M(2 + 1/v)`. The same Rinott argument as for Theorem 4.3 applies (`erl_kolmogorov_tendsto`), and both error terms are now controlled by `d_div⁴ d_out⁴ / n → 0`.
- label: "Proposition B.1"
  sketch: |
    Split `ĉ_ij` as `τ̂_i τ̂_j − y_i y_j S_ij`. The normal equations say that `S_ij` is orthogonal to `1`, `x_i`, and `x_j` and has unit covariance with `x_i x_j`, so `E[y_i y_j S_ij] = b_i b_j` (`E_Y_Y_S`). Subtracting from `E[τ̂_i τ̂_j]` leaves the covariance (`E_covHat`), for any design, when no zero rule is applied. The paper's `R_ij` includes the rule `R_ij = 0` for uncorrelated exposures, and the first paragraph of its proof takes `Cov(τ̂_i, τ̂_j) = 0` there. That holds under independent cluster designs (`E_covHatZ_cluster`) but not in general: under complete randomization of two of four diversion units the estimate is identically zero and the covariance is `−1/2` (`covHatZ_biased`).
- label: "Theorem 5.1"
  sketch: |
    When the normal equations are solved on every pair, sum Proposition B.1 over the pairs (`varHat_unbiased`). With the zero rule, the bias is minus the sum of `Cov(τ̂_i, τ̂_j)` over uncorrelated pairs (`E_varHatZ_sub`). Under an independent cluster design uncorrelated exposures share no cluster, so those covariances vanish (`Cov_tauI_zero`) and the estimator is unbiased. For general designs, two units under complete randomization of two of four diversion units have uncorrelated exposures, nonzero determinants, and `Cov(τ̂_1, τ̂_2) = −1/2`, so the estimator is biased by `1/4`.
- label: "Appendix B.1"
  sketch: |
    The corrected closed forms solve the system by Cramer's rule (`solves_C`). The printed diagonal pair `a = V/det`, `b = +C/det` leaves `2VC/det` in the second equation, where `V` is the variance of the exposure and `C` its covariance with its square (`paper_diag_solves_iff`). For an exposure in `[0,1]`, `C = E[(x − E x)² x] + E x · V`, which is positive, so the printed pair never solves the system (`paper_diag_not_solves`).
- label: "Proposition 5.2"
  sketch: |
    Under a cluster design with `0 < p < 1`, a vanishing 3-by-3 determinant gives a linear relation among `x_i x_j`, `x_i`, and `x_j` on every assignment, and evaluating it at single clusters and pairs of clusters forces the two exposures to be equal (`eq_of_detSigma_eq_zero`). The bias of the printed estimator is then `n⁻²` times the sum of `b_i b_j` over pairs with equal two-valued exposures, a sum of squares of group totals, hence nonnegative (`fallback_conservative_cluster`), and at most `4M²` per degenerate pair (`fallback_excess_le_cluster`). The term-by-term argument in the text fails (`paper_fallback_anticonservative`), and the printed estimator can be anti-conservative under complete randomization (`fallback_needs_cluster`). The repair that averages the two diagonal estimators is conservative term by term, with an excess bound carrying an extra factor `d_out` (`varHat'_excess_le_cluster`).
- label: "Theorem 5.3"
  sketch: |
    Under a cluster design the estimator is unbiased, so its mean squared error is the variance of a sum over dependent pairs. The first repair follows the paper: `|a| + |b| + |c| ≤ 1/(2Δ)` (`coef_sum_le`) bounds every `ĉ_ij`, and pair counting multiplies both terms by `(κ d_div d_out)³`, a factor the printed rate drops from `1/Δ²` (`varHat_consistent`). The sharper repairs use second moments: the normal equations give `E S_ij² = a_ij` (`E_S_sq`), and an induction on the coins shows that the residual variance of `x_i x_j` is at least `Var x_i Var x_j − Cov(x_i, x_j)²` (`chaos_floor`), so `a_ij ≤ (det Σ_ij)^{-1/2}` off the diagonal and `a_ii ≤ 1/(4 det Σ_ii)` on it. This gives `mse_vhat_le_sharp`, and with `(d_div d_out)⁴ = O(n)` consistency under the printed `Δ√n → ∞` (`varHat_consistent_omega`). The failure of the printed rate is shown outside Lean, on the hub family of `harshaw-thm53-rate.md`.
- label: "Corollary 5.4"
  sketch: |
    Theorem 4.3 gives the limit law of the studentized estimator. Its growth condition `d_div⁴ d_out¹⁰ = o(n)`, which the corollary prints with the degrees exchanged, implies both `d_div³ d_out⁷ = o(n)` and `(d_div d_out)⁴ = O(n)`, so `varHat_consistent_omega` applies with the printed condition on `Δ`; with the variance floor it gives `V̂ / Var τ̂ → 1` in probability (`vhat_ratio`). The lower coverage bound is Causalean's feasible Wald theorem, and the upper bound intersects a symmetric band with the event `V̂ ≤ (1+η) Var τ̂` (`ci_eventually_lt`). The paper's proof cites Theorem 5.3, which is false as printed.
- label: "Theorem 6.1"
  sketch: |
    For any outcome, `E[y_i (x_i − E x_i)/Var x_i]` is `Cov(x_i, y_i)/Var x_i` (`E_tauI`). Linearity of expectation over the units gives the formula (`E_erl`).
- label: "Proposition 7.1"
  sketch: |
    Under a cluster design the covariance of two exposures is `p(1−p)` times the sum over clusters of the product of the units' cluster weights (`Cov_xc`). Both objectives then equal `p(1−p) Σ_C [(1+φ) Σ_i s_iC² − φ (Σ_i s_iC)²]` (`exposureDesign_eq_corrClust`). The factor is positive for `0 < p < 1`, so the maximizers agree (`exposureDesign_isMax_iff`).
- label: "Algorithm 1"
  sketch: |
    The algorithm is abstracted as a relation of accepted moves, each relabelling one diversion unit and strictly increasing the Corr-Clust objective (`corrClust_update_sub` gives the change). Monotonicity is induction along a chain of moves (`localSearch_mono`), and there is no infinite chain because a strict order on the finitely many clusterings is well founded (`localSearch_wellFounded`). The paper states neither property.
- label: "§7.2 single cluster at φ = 0"
  sketch: |
    At `φ = 0` every pair weight is a sum of products of nonnegative graph weights (`omega_zero_nonneg`). Keeping all pairs in one cluster therefore maximizes Corr-Clust, and Proposition 7.1 transfers this to Exposure-Design.
- label: "§7.2 penalty term"
  sketch: |
    Under independent cluster designs every covariance between exposures is nonnegative (`Cov_xc_nonneg`), so the penalty is at most zero (`edObj_le_sum_var`). For `φ > 0` it is zero exactly when every term of the nonnegative double sum is zero (`edObj_eq_sum_var_iff`).
- label: "Proposition C.1"
  sketch: |
    With `±1` assignments the exposure is `2x − 1`, so the spread is four times the `{0,1}` spread. All exposure means equal `p` under a cluster design, so the expected `{0,1}` spread is exactly `(n−1)/n` times the Exposure-Design objective at `φ = 1/(n−1)` (`E_spread_cluster`), and the `±1` spread has factor `4(n−1)/n` (`E_spreadPM_cluster`). The positive factor preserves the ordering of clusterings (`exposureSpread_le_iff`).
- label: "Proposition C.2"
  sketch: |
    The corrected identity holds term by term: inside a cluster `ω − min(0, ω) = max(0, ω)`, and across clusters both sides are `−min(0, ω)` (`corrClust_cs`). The printed version has `+min(0, ω)` across clusters; two units with weight `−1` between them make the two sides `2` and `−2` (`corrClust_cs_paper_false`).
- label: "Lemma A.1"
  sketch: |
    A unit sharing a cluster with `i` is reached from a diversion neighbour of `i`, then a member of its cluster, then an outcome neighbour of that member. Counting the union gives at most `d_out · κ · d_div` units (`card_dep_le`). The error of unit `i` reads only the coins of the clusters it touches, and disjoint sets of independent coins are independent, so these units form its dependency neighbourhood (`isPairDependencyNeighborhood_dep`, `erl_errors_dep_degree`).
- label: "Lemma A.2"
  sketch: |
    Expand `Var x_i` as a double sum of `w_ij w_il Cov(z_j, z_l)` and drop the nonnegative off-diagonal terms (`Var_x_ge_of_cov_nonneg`). The remaining `p(1−p) Σ_j w_ij²` is at least `p(1−p)/d_out(i)` because the weights sum to one over `d_out(i)` entries (`one_div_outdeg_le_sum_sq`).
- label: "Lemma A.3"
  sketch: |
    The bound holds pointwise: `|τ̂_i| ≤ M / Var x_i ≤ M d_out/(p(1−p))` and `|b_i| ≤ 2M` (`abs_tauI_sub_le`, `abs_beta_le`). Taking the `s`-th power and the expectation gives the moment bound (`moment_le`).
- label: "Lemma A.4"
  sketch: |
    Under the pairwise neighbourhood condition, the Lean rescales the average to a sum and applies the copy of Ross's theorem in `PairDependencyW1` (`wassersteinEDist_one_sum_div_gaussianReal_le_ross`), whose constant `√26` is then weakened to the paper's `√28` (`ross_wasserstein_le`). The alternative alias is Causalean's Rinott bound (`abs_map_depSum_Iic_sub_le`), a Kolmogorov bound for bounded summands on a dependency graph.
- label: "Lemma B.2"
  sketch: |
    A pair `(k, l)` with `l` in the neighbourhood of `k` that touches the neighbourhoods of `i` or `j` has `k` or `l` among at most `2m` units, and its partner among at most `m`. The two cases give `2m² + 2m² = 4m²` (`card_touchPairs_le`), which replaces the printed count of pairs from a set of size `2m`. The error of a pair that shares a cluster reads only the coins of the two units' clusters, and the error of any other pair is constant by the zero rule, so the counted pairs form a dependency neighbourhood (`covHat_errors_dep_degree`).
- label: "Lemma B.3"
  sketch: |
    For exposures in `[0,1]` every variance and covariance has absolute value at most `1/4`. Bounding the Cramer numerators with this gives `|a| + |b| + |c| ≤ 1/(2 det)` (`coef_sum_le`), which implies the printed `2/Δ` for each coefficient (`abs_coef_le_paper`).
- label: "Lemma B.4"
  sketch: |
    Bound `ĉ_ij` pointwise by `M²((d_out/(p(1−p)))² + 1/(2Δ))` using `coef_sum_le` and the variance floor of Lemma A.2 (`abs_covHat_le`). The variance is at most the square of this bound, and `(u+v)² ≤ 2(u² + v²)` gives the constant `C = 2` (`Var_covHat_le_paper`).
- label: "Lemma B.5"
  sketch: |
    Theorem 5.3's consistency under the printed condition on `Δ` and `(d_div d_out)⁴ = O(n)` is `varHat_consistent_omega`. With `n Var τ̂ ≥ c`, on the event `|n V̂ − n Var τ̂| < η c` the ratio `Var τ̂ / V̂` is within `ε` of one once `η ≤ min(1/2, ε/4)`, so the probability of a larger deviation tends to zero (`var_div_vhat_of_consistent`, `var_div_vhat_tendsto`).
- label: "Assumption 4"
  sketch: |
    A zero determinant with `Var x > 0` means the residual of `x²` on `x` has zero variance, so under full support `x² − λx` is constant and `x` takes at most two values; the converse is direct (`detD_eq_zero_iff`). A unit with one diversion neighbour has a `{0,1}` exposure, so its diagonal determinant is zero (`detDiag_eq_zero_of_single`).
- label: "§5.1 zero-covariance rule"
  sketch: |
    Take two fair coins, a third diversion unit that records whether they agree, `x_1 = (z_1+z_2)/2`, `x_2 = z_3`, and `y_i = x_i`. The exposures are uncorrelated but dependent, and exact enumeration gives `Cov(τ̂_1, τ̂_2) ≠ 0` (`zero_cov_rule_fails`).
- label: "§6 Bernoulli-design remark"
  sketch: |
    With two independent fair coins, weights `1/3` and `2/3`, and response `x³`, exact enumeration through Theorem 6.1 gives `E[τ̂] = 44/45` while the ATTE is `1` (`erl_bern_ne_atte`). The equality the remark has in mind does hold for an exposure taking only the values 0 and 1 (`E_tauI_binary`). This reads the remark as independent Bernoulli assignment of the diversion units.
- label: "§7.1 all-or-nothing exposure variance"
  sketch: |
    Under the all-or-nothing design each exposure is a fair coin in `{0,1}`, so its variance is `1/4`, not `1` (`Var_x_allOrNothing`). Any variable in `[0,1]` has variance at most `1/4`, so this is the largest possible (`Var_x_le_quarter`).
- label: "§7.1 A/A-test MSE"
  sketch: |
    With zero slopes every unit term has mean zero, so the estimator has mean zero and its mean squared error is its variance. Expanding the variance as a double sum of covariances and substituting `y_i = a_i` gives the formula, with both sums over the outcome units (`mse_aa`).
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.Harshaw.Paper` succeeds (2026-12-23). A full
  `lake build` was not run in this pass.
- `scripts/axcheck.sh Harshaw`: all 80 aliases use only `propext`, `Classical.choice` and
  `Quot.sound`; none is flagged vacuous, and every sequence label has a witness.
- `uv run --with pytest pytest tests/test_exact_harshaw.py`: 29 passed. New on 2026-12-23: Prop B.1
  and Thm 5.1 with the zero rule, App B.1's printed pair, `E Sᵢⱼ² = aᵢⱼ` and the determinant bounds,
  `mse_vhat_le_sharp` on small designs, the literal `𝓔` and one-coin checks for Prop 5.2, and
  families A and B for Thm 5.3 and Lemma B.5.
- Review of 2026-12-22: one reader re-derived the results from the LaTeX, a second back-translated
  the Lean. Their fixes are in. A separate reader checked the statements added in
  response, and their grades, against the outline.
