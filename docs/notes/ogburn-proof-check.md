# Proof check: Ogburn, Sofrygin, Díaz & van der Laan, "Causal inference for social network data" (arXiv:1705.08527)

Lean: `ExperimentLib/Papers/Ogburn/` (namespace `ExperimentLib.Ogburn`; the index is
`ExperimentLib.Ogburn.Paper`). It has no `sorry`. `scripts/axcheck.sh Ogburn` passes on all 96
`Paper.lean` aliases (83 results and 13 witnesses). The `ExperimentLib.Papers.Ogburn.+` glob in
`lakefile.toml` builds it. Python mirror: `tests/test_exact_ogburn.py` (exact `Fraction`
enumeration of the finite counterexamples, random checks of the identities, one simulation of the
Theorem 1 example, and a floating-point illustration of the Lemma 3 gap).

Source: arXiv v6 (submitted 2022-06-01; JASA 119(545), 597–611, 2024), LaTeX source, arXiv
non-exclusive distribution licence 1.0, so the paper is ineligible for formal-papers. A copy and
`SOURCE.md` are in `~/data/experiment-lib/papers/1705.08527/`. The paper numbers one
theorem (Theorem 1, in bold inline text), four appendix lemmas (Lemma 1 `lem:Steins`, Lemma 2
`lem:lowerbound`, Lemma 3 `lem:marginalCLT`, Lemma 4 `lem:sumCLT`), assumptions (A1)–(A7) and
equations (1)–(8). (A1*) appears only inside a `comment` environment and is not part of the paper.
The index labels unnumbered displays by section: §3.3 (TMLE steps), §3.4 (rate of convergence),
§3.5, §4.1–§4.4, and the appendix variance estimator and regularity conditions.

Read from: LaTeX source. This backfill read the arXiv v6 LaTeX
(`~/data/experiment-lib/papers/1705.08527/src/JASA_revision_2022-arXiv.tex`) on 2026-12-23 and
checked the version and the numbering of equations (1) to (8) and Lemmas 1 to 4 against the arXiv
v6 PDF. The source paragraph above records that the original check also read the LaTeX source.

## Summary

Theorem 1, the paper's main asymptotic result, is false as stated under the latent-dependence
assumptions (A2) and (A3). The identification results hold up, with one repair. There is one major
finding, five moderate ones, three minor ones, a nit, and remarks.

**Theorem 1 (major).** On a rook's graph with leaves, `K²/n → 0` and every assumption the theorem
lists holds, but the estimator tends to `1/4 + U/2`, with `U` a fair coin, while `ψₙ → 1/2`. No
scaling `Cₙ ≥ n/K²` gives a normal limit. Lean proves this for the first-order estimator with the
true nuisance functions (`rook_counterexample`). That fitting the TMLE's fluctuation changes the
estimator only by `O_p(n^{-1/2})` is by hand. What remains of the theorem:

- under (A2) and (A3) it is refuted, already for a static intervention;
- under (A4) and (A5) with a static intervention, nothing here refutes it, though its proof has the
  gaps of findings 2 and 6;
- under (A4) and (A5) with a dynamic or stochastic intervention, which §4.1 says it covers, it is
  undecided: the proof's neighbourhoods are too small there, and I have neither a proof nor a
  counterexample.

**Moderate findings.** Lemma 1, the Stein CLT behind Theorem 1, needs a variance floor
(`not_tendsto_cdf_telescope`; repaired in `tendsto_cdf_depSum_of_var_floor`). The dependency radius
under (A3) is four, not two, so the appendix's sum over pairs within two ties misses part of the
variance (`latent_pairs_counterexample`; repaired in `var_sum_eq_ball_four`). The plug-in variance of
§3.5 with `ψ̂` for `ψₙ` is inconsistent even with independent errors and known nuisances
(`plugIn_counterexample`). The rate `√(n/K²)` that §3.4 gives for equal degrees is false
(`clique_rate_counterexample`). Lemmas 3 and 4 go from a conditional CLT to a marginal one with the
wrong normalization.

**Minor findings.** (A2b) and (A3b) are pairwise conditions, which do not give dependency
neighbourhoods, and print `∃!` where `∄` is meant (the nit). TMLE step 1 prints `V*ᵢ` for `Vᵢ`.
Eqs. (2), (3) and the §4.1 display use one regression `m` although `f_Y` may depend on `Kᵢ`.

The paper's `Kᵢ` counts the unit (`A_ii = 1`), and so does `K` in this note.

## Paper outline

Reconstructed from the LaTeX on 2026-12-23, after the Lean was written, so it is not the frozen
pre-Lean outline the guide asks for. Statements are cut from the source by line range with TeX
comments and `comment` environments removed; `[...]` marks omitted text. The `§` and appendix
labels are this note's.

```yaml
estimand: |
  E[\bar{Y}^{*}_{n}], the expected average counterfactual outcome under an intervention on X,
  identified by the observed-data functional \psi_n (conditional on n and the adjacency matrix)
settings:
  network-sem:
    random: 'the errors (eps_C, eps_X, eps_Y) and, for a stochastic or random-network intervention, its randomization'
    fixed: 'n, the adjacency matrix A, the functions f_C, f_X, f_Y, the summaries s_C, s_X, and the intervention'
    law: 'the joint law of the errors under (A1) with (A2) and (A3), or (A4) and (A5)'
    results: ['§2: network', 'Eq. 1', '(A1)', '(A2a)', '(A2b)', '(A3a)', '(A3b)', '(A4)', '(A5)', '(A6)', '(A7)', '§3.2: notation', 'Eq. 2', 'Eq. 3', 'Eq. 4', 'Eq. 5', '§3.3, TMLE step 1', '§3.3, TMLE steps 3–5', 'Eq. 6', '§4.1', '§4.2', '§4.3']
  network-asymptotics:
    random: 'one draw O = (C, X, Y) of size n for each network in a sequence'
    fixed: 'the sequence of adjacency matrices A_n, the same structural equations for every n'
    law: 'n to infinity with K_max,n^2 / n to 0'
    results: ['§3.4: asymptotic regime', 'Theorem 1', '§3.4: rate of convergence', '§3.5: plug-in variance', 'Lemma 2', 'Lemma 3', 'Lemma 4', 'Appendix: decomposition', 'Appendix: variance estimation', 'Appendix: regularity conditions', '§4.4']
  dependency-graph:
    random: 'bounded mean-zero variables U_1, ..., U_n'
    fixed: 'the network and its neighbourhoods D_i'
    law: 'any law with finite fourth moments and dependency neighbourhoods D_i; conditional on C or (X, C) where used for Z prime'
    results: ['Lemma 1', 'Lemma 1, dependency-neighbourhood size', 'Eq. 7', 'Eq. 8']
  bootstrap:
    random: 'bootstrap draws (C^b, X^b, Y^b) given the observed data'
    fixed: 'the observed data, the network, and the fitted g, m, and h'
    law: 'covariates resampled with replacement, treatments from the fitted g, outcomes from the fitted m'
    results: ['§3.5']
results:
  - label: '§2: network'
    kind: definition
    source: 'own'
    statement: |
      In an
      undirected network, the \textit{degree} of a node is the number of
      ties it has. The \textit{alters} of node $i$ are the nodes with which $i$ shares ties. Let $A_{ij}\equiv I\left\{ \mbox{subjects }i\mbox{ and }j\mbox{ share a tie}\right\} $ and $A_{ii}=1$.
      The matrix $\mathbf{A}$ with entries $A_{ij}$ is the \emph{adjacency matrix}
      for the network.
      [...]
      Let $K_{i}=\sum_{j=1}^{n}A_{ij}$ be the degree of node $i$.
    inherits: []
    depends_on: []
    readings:
      - choice: 'whether K_i counts the unit itself'
        reading: 'K_i = sum_j A_ij with A_ii = 1, so K_i is the number of ties plus one'
        evidence: 'both displays are explicit (A_ii = 1 in Section 2, K_i as the row sum in Section 3.1, repeated in the glossary); the prose calls K_i the degree and defines the degree as the number of ties, which disagrees by one'
  - label: '§3.4: asymptotic regime'
    kind: assumption
    source: 'own'
    statement: |
      We take for granted a sequence of networks with increasing
      $n$, represented by adjacency matrices $\mathbf{A}_n$, such that key features of the network topology, e.g. degree distribution or clustering, are preserved. The two crucial features of this sequence are (1) that same structural equation model holds for each network in the sequence
      and (2) that the maximum degree grows slower than rate $\sqrt{n}$.
    inherits: ['§2: network']
    depends_on: []
    readings: []
  - label: 'Eq. 1'
    kind: definition
    source: 'own'
    statement: |
      Let $K_{i}=\sum_{j=1}^{n}A_{ij}$ be the degree of node $i$. The degree of $i$ and the degrees of
      $i$'s alters may be included in the covariate vector $C_{i}$. Define $\mathbf{Y}=(Y_{1},...,Y_{n})$ and $\mathbf{C}$ and $\mathbf{X}$
      analogously. We assume that the data are generated by sequentially evaluating the
      following set of equations:
      \begin{align}
      C_{i} & =f_{C}\left[\varepsilon_{C_{i}}\right] & i=1,\ldots,n\nonumber \\
      X_{i} & =f_{X}\left[\left\{ C_{j}:A_{ij}=1\right\} ,\varepsilon_{X_{i}}\right] & i=1,\ldots,n\nonumber \\
      Y_{i} & =f_{Y}\left[\left\{ X_{j}:A_{ij}=1\right\} ,\left\{ C_{j}:A_{ij}=1\right\} ,\varepsilon_{Y_{i}}\right] & i=1,\ldots,n,\label{eq:original SEM}
      \end{align}
    inherits: ['§2: network']
    depends_on: []
    readings: []
  - label: '(A1)'
    kind: assumption
    source: 'own'
    statement: |
      &\mbox{The vectors } (\varepsilon_{X_{1}},...,\varepsilon_{X_{n}}),(\varepsilon_{Y_{1}},...,\varepsilon_{Y_{n}}), \mbox{ and } (\varepsilon_{C_{1}},...,\varepsilon_{C_{n}}) \mbox{ are independent},\tag{A1}\label{eq:independent errors}
    inherits: ['Eq. 1']
    depends_on: []
    readings: []
  - label: '(A2a)'
    kind: assumption
    source: 'own'
    statement: |
      & \varepsilon_{X_{1}},...,\varepsilon_{X_{n}} \mbox{ are identically distributed and } \varepsilon_{Y_{1}},...,\varepsilon_{Y_{n}} \mbox{ are identically distributed,}\tag{A2a}\label{eq:(X,Y) i.i.d.}
    inherits: ['Eq. 1']
    depends_on: []
    readings: []
  - label: '(A2b)'
    kind: assumption
    source: 'own'
    statement: |
      & \varepsilon_{X_{i}}\perp\varepsilon_{X_{j}}\mbox{ and }\varepsilon_{Y_{i}}\perp\varepsilon_{Y_{j}} \mbox{ for }i,j\mbox{ s.t.} {A_{ij}=0} \mbox{ and } \exists!k \mbox{ with }A_{ik}=A_{kj}=1\tag{A2b}\label{eq:(X,Y)ind}
    inherits: ['Eq. 1', '§2: network']
    depends_on: []
    readings:
      - choice: 'the quantifier in "A_ij = 0 and exists! k with A_ik = A_kj = 1"'
        reading: 'no k exists: independence for i, j with A_ij = 0 and no mutual contact (j outside the friends-of-friends neighbourhood)'
        evidence: 'the text after (A3b) says the assumptions permit latent dependence up to two ties, and the CLT section states independence for nodes with no tie and no mutual contact; Section 3.3 repeats the printed exists!'
      - choice: 'pairwise or joint independence'
        reading: 'joint: the variables of one set are independent of those of another when no tie or mutual contact links them'
        evidence: 'the proof of Theorem 1 needs each summand independent of the whole collection outside its neighbourhood, and Section 3.5 states {C_I} independent of {C_J} for sets; the display is pairwise'
  - label: '(A3a)'
    kind: assumption
    source: 'own'
    statement: |
      & \varepsilon_{C_{1}},..., \varepsilon_{C_{n}}\mbox{ are identically distributed, and}\tag{A3a}\label{eq:C identically distributed}
    inherits: ['Eq. 1']
    depends_on: []
    readings: []
  - label: '(A3b)'
    kind: assumption
    source: 'own'
    statement: |
      & \varepsilon_{C_{i}}\perp\varepsilon_{C_{j}}\ensuremath{\mbox{ for }i,j\mbox{ s.t. \ensuremath{A_{ij}=0} and \ensuremath{\ensuremath{\exists!k}} with }A_{ik}=A_{kj}=1.}\tag{A3b}\label{eq:independent C errors}
    inherits: ['Eq. 1', '§2: network']
    depends_on: []
    readings:
      - choice: 'the quantifier in "A_ij = 0 and exists! k with A_ik = A_kj = 1"'
        reading: 'no k exists: independence for i, j with A_ij = 0 and no mutual contact (j outside the friends-of-friends neighbourhood)'
        evidence: 'the text after (A3b) says the assumptions permit latent dependence up to two ties, and the CLT section states independence for nodes with no tie and no mutual contact; Section 3.3 repeats the printed exists!'
      - choice: 'pairwise or joint independence'
        reading: 'joint: the variables of one set are independent of those of another when no tie or mutual contact links them'
        evidence: 'the proof of Theorem 1 needs each summand independent of the whole collection outside its neighbourhood, and Section 3.5 states {C_I} independent of {C_J} for sets; the display is pairwise'
  - label: '(A4)'
    kind: assumption
    source: 'own'
    statement: |
      & \varepsilon_{X_{1}},...,\varepsilon_{X_{n}}\mid\mathbf{C}\mbox{ are i.i.d.\ and \ensuremath{\varepsilon_{Y_{1}},...,\varepsilon_{Y_{n}}\mid\mathbf{C},\mathbf{X}} are i.i.d.},\mbox{ and}\tag{A4}\label{eq:i.i.d. x and y}
    inherits: ['Eq. 1']
    depends_on: []
    readings: []
  - label: '(A5)'
    kind: assumption
    source: 'own'
    statement: |
      & \varepsilon_{C_{i}},i=1,...,n\mbox{, are i.i.d.}\tag{A5}\label{eq:i.i.d. c}
    inherits: ['Eq. 1']
    depends_on: []
    readings: []
  - label: '(A6)'
    kind: assumption
    source: 'own'
    statement: |
      considering summary functions $s_{C}$ and $s_{X}$ and random variables
      $W_{i}=s_{C,i}\left(\left\{ C_{j}:A_{ij}=1\right\} \right)$ and $V_{i}=s_{X,i}\left(\left\{ X_{j}:A_{ij}=1\right\} \right)$
      such that the model may be written as
      \begin{align*}
      C_{i} & =f_{C}\left[\varepsilon_{C_{i}}\right] & i=1,\ldots,n\\
      X_{i} & =f_{X}\left[W_{i},\varepsilon_{X_{i}}\right] & i=1,\ldots,n\\
      Y_{i} & =f_{Y}\left[V_{i},W_i,\varepsilon_{Y_{i}}\right] & i=1,\ldots,n. \tag{A6} \label{summary functions}
      \end{align*}
      [...]
      In order to enforce that  $s_{C,i}$ and $s_{X,i}$ have the same length for all $i$, we set the length of each $s_{C,i}$ and $s_{X,i}$ to its maximum over $i$, and fill in any empty entries with the value $undefined$.
    inherits: ['Eq. 1', '§2: network']
    depends_on: []
    readings: []
  - label: '§3.2: notation'
    kind: definition
    source: 'own'
    statement: |
      Let  $p_{Y}(\mathbf{y}|\mathbf{v,w})=P\left(\mathbf{Y=y}|\mathbf{V=v,W=w}\right)$ and
       $p_{Y,i}(y|v,w)$ $=$
      $P\left(Y_{i}=y|V_{i}=v,W_i=w\right)$.  Let $p_{C}(\mathbf{c})=P\left(\mathbf{C}=\mathbf{c}\right)$.  We will use $g$ to denote the propensity score distributions: $g(\mathbf{x}|\mathbf{w})=P\left(\mathbf{X}=\mathbf{x}\mid\mathbf{W}=\mathbf{w}\right)$ and
      $g_{i}(x|w)=P\left(X_{i}=x|W_{i}=w\right)$, and $h$ for the corresponding distributions of $\mathbf{W}$ and $\mathbf{V}$:
      $h_{i}(v|w)=P\left(V_{i}=v|W_i=w\right)$ and $h_{i}(v,w)=P\left(V_{i}=v,W_i=w\right)$. Let $h^*$ denote this distribution under the intervention of interest: $h_{i}^*(v|w)=P\left(V_{i}^{*}=v|W_i=w\right)$ and $h_{i}^*(v,w)=P\left(V_{i}^{*}=v,W_i=w\right)$. This will be degenerate for static and deterministic interventions but not for stochastic interventions.
      Note that $h_{i}^*$ are determined by $g$, $p_{C}$, and the user-specified intervention and is therefore an observed data quantity. Finally,
      $m(v,w)=\sum_{y}y\,p_{Y}(y|v,w)$ is the conditional expectation of $Y$
      given $V=v,W=w$.
    inherits: ['(A6)']
    depends_on: []
    readings:
      - choice: 'one regression m for every unit, although f_Y may depend on K_i'
        reading: 'P(Y_i = y | V_i = v, W_i = w) does not depend on i'
        evidence: 'm is written without a unit index and used for every i in (2) and (3); neither (A2a) nor (A6) gives this when f_Y varies with the unit, so the note treats it as a finding'
  - label: '(A7)'
    kind: assumption
    source: 'own'
    statement: |
      In addition to the assumption of no unmeasured confounding, identification of $E\left[\bar{Y}^{*}_{n}\right]$
      relies on the positivity assumption that, for all $i$,
      \begin{align}
      P(V_i=v|s_{C,i}(\mathbf{C})=s_{C,i}(\mathbf{c}))>0 & \mbox{\,\,\ for all $\mathbf{c}$ in the support of $\mathbf{C}$ and for all \ensuremath{v} in the range of \ensuremath{V^*}.}\tag{A7}\label{eq:positivity}
      \end{align}
    inherits: ['(A6)']
    depends_on: ['§3.2: notation']
    readings: []
  - label: 'Eq. 2'
    kind: result
    source: 'own'
    statement: |
      Now the causal parameter $E\left[\bar{Y}^{*}_{n}\right]$ for a static intervention
      is nonparametrically identified as follows:
      \begin{align}
      E\left[\bar{Y}^{*}_{n}\right]	&=\frac{1}{n}\sum_{i=1}^{n}E[Y_{i}^*] \notag \\
      	&=\frac{1}{n}\sum_{i=1}^{n}\sum_{\mathbf{c}}E[Y_{i}^*|\mathbf{C=c}]p_{C}(\mathbf{c}) \notag \\
      	&=\frac{1}{n}\sum_{i=1}^{n}\sum_{\mathbf{c}}E[Y_{i}|V_i=s_{X,i}(\mathbf{x}^{*}),W_i=s_{C,i}(\mathbf{c})]p_{C}(\mathbf{c}) \notag \\
      	&=\frac{1}{n}\sum_{i=1}^{n}\sum_{\mathbf{c}}m\{s_{X,i}(\mathbf{x}^{*}),s_{C,i}(\mathbf{c})\}p_{C}(\mathbf{c}) \label{eq:identification form 2}
      \end{align}
      [...]
      where the third equality follows from the assumption of conditional unconfoundedness. Assumption (A7) ensures that the conditioning event has positive probability and therefore that the conditional expectation is well-defined.
    inherits: ['(A1)', '(A6)', '(A7)']
    depends_on: ['§3.2: notation', 'Eq. 1']
    readings: []
  - label: 'Eq. 3'
    kind: result
    source: 'own'
    statement: |
      This identification result is equivalent to
      \begin{equation}
      E\left[\bar{Y}^{*}_{n}\right]=\frac{1}{n}\sum_{i=1}^{n}E\left[m(v_{i}^{*}, W_i)\right]=\frac{1}{n}\sum_{i=1}^{n}\sum_{w}m(v_i^*,w)h_i^{*}(v_i^*,w).\label{eq:identification form 1}
      \end{equation}
    inherits: ['(A1)', '(A6)', '(A7)']
    depends_on: ['Eq. 2', '§3.2: notation']
    readings: []
  - label: 'Eq. 4'
    kind: result
    source: 'own'
    statement: |
      Under assumption (A6) the probability
      distribution of the observed data may be factorized as
      \begin{equation}
      P\left(\mathbf{O}=\mathbf{o}\right)=p_{C}\left(\mathbf{c}\right)g(\mathbf{x}|\mathbf{w})p_{Y}(\mathbf{y}|\mathbf{v,w}),\label{eq:factorization}
      \end{equation}
    inherits: ['(A6)']
    depends_on: ['§3.2: notation']
    readings: []
  - label: 'Eq. 5'
    kind: result
    source: 'cited: vanderlaan2012, Section 6 (influence function and double robustness; the cited source was not checked in this backfill)'
    statement: |
      Under assumptions (A4)-(A7) an influence function for $\psi_n$, evaluated at a fixed value $\mathbf{o}$ of $\mathbf{O}$, was derived by \citet{vanderlaan2012} and its sample average is given by
      \begin{equation}
      D_n(\mathbf{o})=  \dfrac{1}{n}\sum_{i=1}^{n}\left(E\left[m\left(V_{i}^{*},W_i\right)\mid\mathbf{C}=\mathbf{c}\right]-\psi_n+\frac{\bar{h}^*(v_{i},w_i)}{\bar{h}(v_{i},w_i)}\left\{ y_{i}-m\left(v_{i},w_i\right)\right\} \right)\label{eq:EIF-1}
      \end{equation}
      where $\bar{h}(v_{i},w_i)=\frac{1}{n}\sum_{j=1}^{n}h_{j}(v_{i},w_i)$, $\bar{h}^*(v_{i},w_i)=\frac{1}{n}\sum_{j=1}^{n}h_j^*(v_{i},w_i)$, and
      $v_{i}=s_{X,i}(\mathbf{x})$. For a deterministic intervention, $V_{i}^{*}=s_{X,i}(\mathbf{x}^{*})$ is not random; we discuss the case of random $V_i^*$ in Section \ref{sec:Extensions}.
      [...]
      $D_n(\mathbf{o})$ has expected value equal to $0$ at the true
      $\psi_n$; this fact can be used to generate unbiased estimating equations
      for $\psi_n$. \citet{vanderlaan2012} showed that estimators with this influence
      function are doubly robust: the right hand side of Equation (\ref{eq:EIF-1})
      has expected value equal to $0$ if $m(\cdot)$ is replaced with an
      arbitrary functional of $V$ or if $h(\cdot)$ is replaced with an
      arbitrary functional of $W$, as long as one of the two remains correctly
      specified.
      This implies that
      an estimating equation based on Equation (\ref{eq:EIF-1}) will be unbiased
      for $\psi_n$ if either model $\mathcal{M}_{m}$ for $m(\cdot)$ or
      model $\mathcal{M}_{h}$ for $h(\cdot)$ is correctly specified, i.e.\
      contains the truth, even if one is not.
    inherits: ['(A4)', '(A6)', '(A7)']
    depends_on: ['§3.2: notation']
    readings: []
  - label: '§3.3, TMLE step 1'
    kind: definition
    source: 'own'
    statement: |
      \item Define the auxiliary weights $H_{i}$ as the ratio of estimated densities
      of $V^{*},W$ and $V,W$ evaluated at the observed value $W_{i}$. Compute
      the auxiliary weights as
      \[
      H_{i}=\frac{\hat{\bar{h}}^*(V^*_{i},W_i)}{\hat{\bar{h}}(V_{i},W_i)}.
      \]
    inherits: []
    depends_on: ['Eq. 5']
    readings:
      - choice: 'the argument of the numerator of H_i'
        reading: 'printed as V*_i; eq. (5) evaluates both densities at V_i'
        evidence: 'eq. (5) is the influence function the TMLE is built to solve'
  - label: '§3.3, TMLE steps 3–5'
    kind: result
    source: 'own'
    statement: |
      \item Construct a TMLE model update $\hat{m}_{\hat{\epsilon}}$ of $\hat{m}$
      by running a weighted intercept-only logistic regression model with
      weights $H_{i}$ defined in step (1), $Y_{i}$ as the outcome and
      including $\hat{Y}_{i}$ as an offset. That is, define $\hat{\epsilon}$
      as the estimate of the intercept parameter $\epsilon$ from the following
      \emph{weighted} logistic regression model
      \[
      \mbox{logit}\hat{m}_{\epsilon}(v,w)=\mbox{logit}\hat{m}(v,w)+\epsilon,
      \]
      where $\mbox{logit}(x)=\log\left(\frac{x}{1-x}\right)$.
      \item Compute updated predicted potential outcomes $\tilde{Y_{i}}^{*}$
      as the fitted values of the regression from step (c), evaluated at $v^{*}$
      rather than $v$ (that is, at $\hat{Y}_{i}^{*}$ instead of $\hat{Y}_{i}$):
      \[
      \tilde{Y_{i}}^{*}=\mbox{expit}\{\mbox{logit}\hat{Y}_{i}^{*}+\hat{\epsilon}\},
      \]
      where $\mbox{expit}(x)=\frac{1}{1+e^{-x}}$, i.e.\, the inverse of
      the $\mbox{logit}$ function.
      \item Compute the TMLE $\hat{\psi_n}$ as
      \[
      \hat{\psi_n}=\frac{1}{n}\sum_{i=1}^{n}\tilde{Y_{i}}^{*}.
      \]
      [...]
      The TMLE is doubly robust: it will be consistent for $\psi_n$
      if either the working model $\hat{h}$ for $h$ (in this case comprised of models for $\bar{h}$ and $\bar{h}_{x^*}$) or the working model
      $\hat{m}$ for $m$ is correctly specified. This resulting estimator
      remains CAN for $\psi_n$ under assumptions (A2) and (A3) or
      (A4) and (A5), and the same procedure can be used to estimate the
      parameter conditional on $\mathbf{C}$.
    inherits: ['(A6)', '(A7)']
    depends_on: ['§3.3, TMLE step 1', 'Eq. 5']
    readings: []
  - label: 'Theorem 1'
    kind: result
    source: 'own'
    statement: |
      \textbf{Theorem 1:\label{Theorem 1} }\textit{Suppose that $K_{max,n}^{2}/n\rightarrow0$
      as $n\rightarrow\infty$, where $K_{max,n}=max_{i}\{K_{i}\}$
      for network size $n$. Under assumptions (A2), (A3), (A6), (A7), and regularity conditions
      (see Appendix),
      \begin{align*}
       & \sqrt{C_{n}}\left(\hat{\psi_n}-\psi_n\right)\overset{d}{\longrightarrow}N(0,\sigma^{2}),
      \end{align*}
      for some finite $\sigma^{2}$ and for some $C_n$ such that $n/K_{max,n}^{2}\leq C_{n}\leq n$.}
    inherits: ['(A2a)', '(A2b)', '(A3a)', '(A3b)', '(A6)', '(A7)', 'Appendix: regularity conditions', '§3.4: asymptotic regime']
    depends_on: ['Eq. 5', 'Lemma 1', 'Lemma 2', 'Lemma 3', 'Lemma 4']
    readings:
      - choice: 'whether (A1) is assumed'
        reading: '(A1) is a standing assumption'
        evidence: 'the theorem lists (A2), (A3), (A6) and (A7) only, but psi_n is the causal estimand only under no unmeasured confounding and the decomposition in the proof uses the model of Section 3.1'
  - label: '§3.4: rate of convergence'
    kind: result
    source: 'own'
    statement: |
      for some finite $\sigma^{2}$ and for some $C_n$ such that $n/K_{max,n}^{2}\leq C_{n}\leq n$.}
      [...]
      When all nodes have the same number of ties, i.e.\ $K_{i}=K_{max,n}$
      for all $i$, then the rate of convergence will be given by $\sqrt{C_{n}}=\sqrt{n/K_{max,n}^{2}}$.
      When $K_{max,n}$ is bounded above as \textit{$n\rightarrow\infty$}, as in \citet{vanderlaan2012},
       the rate of convergence will be $\sqrt{n}$. When $K_{max,n}\rightarrow\infty$
      but some nodes have fewer than $K_{max,n}$ ties, the exact rate of
      convergence is between $\sqrt{n/K_{max,n}^{2}}$ and $\sqrt{n}$
      but is difficult or impossible to determine analytically, as it may
      depend intricately on the structure of the network. The inferential
      procedures that we describe below do not require knowledge of the
      rate of convergence.
    inherits: []
    depends_on: ['Theorem 1']
    readings: []
  - label: 'Lemma 1'
    kind: result
    source: 'own'
    statement: |
      \begin{lemma}[Applying Stein's Method to the dependent sum]
      \label{lem:Steins}\label{stein's lemma}
      Consider a network of nodes given by adjacency matrix $A$. Let $U_{1},...,U_{n}$
      be bounded mean-zero random variables with finite fourth moments and
      with dependency neighborhoods $D_{i}=i\cup\{j:A_{ij}=1\}\cup\{k:A_{jk}=1\mbox{ for }j:A_{ij}=1\}$,
      and let $K_{i}$ be the degree of node $i$. Note that the size of each dependency neighborhood is bounded above by $K_{max,n}^2$. If $K_{i}=K_{max,n}$
      for all $i$ and $K_{max,n}^{2}/n\rightarrow0$, then $\frac{\sum U_{i}}{\sqrt{var(\sum U_{i})}}\overset{D}{\rightarrow}N(0,1)$.
      \end{lemma}
    inherits: []
    depends_on: ['Lemma 1, dependency-neighbourhood size']
    readings:
      - choice: 'what "dependency neighborhoods" assumes'
        reading: 'each U_i is independent of the whole collection {U_j : j outside D_i}'
        evidence: 'the paragraphs before the lemma state that the collection with R(i,j) = 0 is independent of the variable for unit i'
  - label: 'Lemma 1, dependency-neighbourhood size'
    kind: result
    source: 'own'
    statement: |
      Note that the size of each dependency neighborhood is bounded above by $K_{max,n}^2$.
    inherits: ['§2: network']
    depends_on: []
    readings:
      - choice: 'which degree K_max is'
        reading: 'K_i = sum_j A_ij including A_ii = 1, under which the printed bound holds (1 + d + d(d-1) <= (d+1)^2 for d ties)'
        evidence: 'Section 2 sets A_ii = 1 and Section 3.1 defines K_i as the row sum; reading K_i as the number of ties makes the bound false on the 5-cycle'
  - label: 'Lemma 2'
    kind: result
    source: 'own'
    statement: |
      \begin{lemma}[Bound goes to zero when $K_{i}\leq K_{max,n}$ for
      all $i$]
      \label{lem:lowerbound}
      Convergence to zero of the righthand
      side of Equation (\ref{eq:stein}) is preserved under the removal
      of ties and holds as long as $K_{i}\leq K_{max,n}$ for all $i$
      and $\frac{K_{max}^{2}(n)}{n}$ converges to zero as $n$ goes to
      infinity. \end{lemma}
    inherits: []
    depends_on: ['Lemma 1']
    readings: []
  - label: 'Lemma 3'
    kind: result
    source: 'own'
    statement: |
      \begin{lemma}[Conditional CLT implies marginal CLT]\label{lem:marginalCLT}$Z_{nX}'$
      converges to Normal distribution after marginalizing over \textbf{$\mathbf{C}$
      }(but conditioning on the network as captured by the adjacency matrix
      \textbf{$\mathbf{A}$}) and $Z_{nY}'$ converges to Normal distribution
      after marginalizing over $(\mathbf{X},\mathbf{C})$. That is, $Z_{nX}$
      and $Z_{nY}$ both converge to Normal distributions.\end{lemma}
    inherits: []
    depends_on: ['Lemma 1', 'Appendix: decomposition']
    readings: []
  - label: 'Lemma 4'
    kind: result
    source: 'own'
    statement: |
      For convenience, in order to show that the sum of the three dependent
      processes also converges to Normal, define
      \[
      C_{n}^{*}:=\sigma_{nY}^{2}+\sigma_{nX}^{2}+\sigma_{nC}^{2}.
      \]
      Note that $C_{n}^{*}$ is related to $C_{n}$ as follows: $C_{n}=O(n^{2}/C_{n}^{*})$.
      [...]
      \begin{lemma}[CLT for the sum of the three orthogonal processes]\label{lem:sumCLT}If
      all three processes have the same marginal rate of convergence, then
      \[
      \dfrac{1}{\sqrt{C_{n}^{*}}}\left(f_{\mathbf{Y}}(\mathbf{Y},\mathbf{\mathbf{X}},\mathbf{C})+f_{\mathbf{\mathbf{X}}}(\mathbf{\mathbf{X},}\mathbf{C})+f_{\mathbf{C}}(\mathbf{C})\right)\rightarrow N(0,1).
      \]
      \end{lemma}
    inherits: []
    depends_on: ['Lemma 1', 'Lemma 3', 'Appendix: decomposition']
    readings: []
  - label: 'Eq. 7'
    kind: result
    source: 'cited: ross2011fundamentals (no theorem number given; not checked in this backfill)'
    statement: |
      \begin{align}
      d(W,Z) & \leq\sum_{i=1}^{n}\sum_{j,k\in D_{i}}E\left|U'{}_{i}U'_{j}U'_{k}\right|+\sqrt{\frac{2}{\pi}}\sqrt{Var\left(\sum_{i=1}^{n}\sum_{j\in D_{i}}U'_{i}U'_{j}\right)},\label{eq:stein}
      \end{align}
       as shown in \citet{ross2011fundamentals}.
    inherits: []
    depends_on: ['Lemma 1']
    readings: []
  - label: 'Eq. 8'
    kind: result
    source: 'own'
    statement: |
      We will now show that,
      for any network structure,
      \begin{eqnarray}
       &  & \sum_{i=1}^{n}\sum_{j,k\in D_{i}}E\left|U'{}_{i}U'{}_{j}U'_{k}\right|+\sqrt{\frac{2}{\pi}}\sqrt{Var\left(\sum_{i=1}^{n}\sum_{j\in D_{i}}U'_{i}U'_{j}\right)}\nonumber \\
       & = & O\left(\frac{\sum_{i,j,k}R(i,j)R(i,k)}{\left[\sum_{i,j}R(i,j)\right]^{3/2}}\right).\label{eq:to show}
      \end{eqnarray}
      The righthand side of the above equation is equal to $\sqrt{\frac{\left(K_{max,n}\right)^{2}}{n}}$
      under the assumption of $K_{max,n}$ ties for each node $i=\{1,\ldots,n\}$.
      By assumption, we also have that $\frac{K_{max,n}}{\sqrt{n}}$ converges
      to zero as $n$ goes to infinity, and therefore if we can show equation
      \eqref{eq:to show} we have proved that $\frac{\sum U_{i}}{\sqrt{var(\sum U_{i})}}\overset{D}{\rightarrow}N(0,1)$.
    inherits: []
    depends_on: ['Eq. 7', 'Lemma 1']
    readings: []
  - label: '§3.5: plug-in variance'
    kind: result
    source: 'own'
    statement: |
      We prove in the Appendix that the plug-in estimator using the empirical average of the square of the
      influence function, substituting $\hat{\psi_n}$ for $\psi_n$ and the
      fitted values from the working models $\hat{h}$ and $\hat{m}$ for
      $h$ and $m$, is consistent under correct specification of models for both $m$ and $h$.
    inherits: ['(A1)', '(A4)', '(A5)', '(A6)', '(A7)', '§3.4: asymptotic regime']
    depends_on: ['Eq. 5', 'Appendix: variance estimation']
    readings:
      - choice: 'which products the average of the square keeps'
        reading: 'products of the unit terms for pairs that share a tie or a mutual contact, each unit term being the summand of (5) at psi hat'
        evidence: 'the appendix writes the estimator as a double sum of f hat_i f hat_j and says it is acceptable to sum only over those pairs; over all pairs the sum is zero, because psi hat solves D_n = 0'
  - label: '§3.5'
    kind: result
    source: 'own'
    statement: |
      In principle, an estimate of the variance of the $\hat{\psi_n}$ can always be obtained by the plug-in estimator of the variance of the influence function, which depends on the observed data only through $m(\cdot)$, $g(\cdot)$, and $p_C(\mathbf{c})$ (see Appendix). When dependence is due to direct transmission, that is under assumptions (A1), (A4), and (A5), $C$ is i.i.d.\ and  $p_C(\mathbf{c})$ can be estimated with the empirical distribution of $C$. We prove in the Appendix that the plug-in estimator using the empirical average of the square of the
      influence function, substituting $\hat{\psi_n}$ for $\psi_n$ and the
      fitted values from the working models $\hat{h}$ and $\hat{m}$ for
      $h$ and $m$, is consistent under correct specification of models for both $m$ and $h$.
      Although the estimator $\hat{\psi_n}$ is doubly robust this variance estimator is not and may be anticonservative if one,
      but not both, of the models for $m$ and $h$ is correctly
      specified.
      [...]
      An alternative approach to estimate the variance of $\hat{\psi}_n$
      under assumptions (A1), (A4), and (A5) is to employ the following
      version of a parametric bootstrap, which might offer improvements
      in finite-sample performance over the previously described approach.
      For each
      of $B$ bootstrap iterations, indexed by $b=1,\ldots,B$, first $n$
      covariates $\mathbf{C}^{b}=(C_{1}^{b},\ldots,C_{n}^{b})$ are sampled
      with replacement, then a
      model fit $\hat{g}$ is applied to sampling of $n$ exposures $\mathbf{X}^{b}=(X_{1}^{b},\ldots,X_{n}^{b})$,
      followed by a sample of $n$ outcomes $\mathbf{Y}^{b}=(Y_{1}^{b},\ldots,Y_{n}^{b})$
      based on the existing outcome model fit $\hat{m}$. The corresponding bootstrap summaries $W_{i}^{b}$
      and $V_{i}^{b}$, for $i=1,\ldots,n$, are constructed by applying
      the summary functions $s_{C}$ and $s_{X}$ to $\mathbf{C}^{b}$ and
      $\mathbf{X}^{b}$, respectively. This bootstrap sample
      is then used to obtain the predicted values from the existing auxiliary
      covariate fit $(\hat{\bar{h}}_{x^{*}}/\hat{\bar{h}})(V_{i}^{b},W_i^b)$,
      for $i=1,\ldots,n$, followed by a bootstrap-based fitting of $\epsilon$,
      and finally, evaluation of bootstrap TMLE. Note that the TMLE model
      update is the only model fitting step needed at each iteration of
      the bootstrap, which significantly lowers the computational burden
      of this procedure. The variance estimate is then obtained by taking
      the empirical variance of bootstrap TMLE samples $\hat{\psi_n}^{b}$. Because the parametric bootstrap relies on known or assumed independences, and because only the TMLE model (i.e.\ not the full likelihood) is fit at each iteration, this procedure consistently estimates the variance of the first order terms in the expansion of $\hat{\psi_n}-\psi_n$, and we prove in the Appendix that the higher order terms are asymptotically neglible.
      However, due to dependence across observations, one
      must be judicious with applications of the bootstrap. For example,
      the parametric bootstrap procedure described above requires conditional
      independence of $X_{i}$ given $W_{i}$ and $Y_{i}$ given $(V_{i},W_i)$,
      along with the consistent modeling of the corresponding factors of
      the likelihood. It may seem natural to sample $V_{i}$ directly from
      its corresponding auxiliary model fit, but this is likely to result
      in an anti-conservative variance estimates, since the conditional
      independence structure assumed for $\mathbf{V}$ is unlikely to hold by virtue of its construction
      as a summary measure of the network.
      [...]
      When latent variable dependence is present, that is under assumptions
      (A1) through (A3), the empirical distribution may not consistently estimate functionals of $p_C(\mathbf{c})$ at rate $\sqrt{C_n}$. This is a problem for both methods of variance estimation; we describe three possible strategies for overcoming this challenge but acknowledge future research is needed to devise better solutions.  The first option is to use a version of block bootstrap to estimate the required functionals of $p_C(\mathbf{c})$. Bootstrap methods for network data are an area of active research and beyond the scope of this paper
      but we note that, under our dependence assumptions, $\{\mathbf{C}_I\} \perp \{\mathbf{C}_J\}$ for sets of indices $I$ and $J$ such that no node in $I$ is connected to any node in $J$ by a path of fewer than 3 ties. This is an m-dependence structure and well-established methods for block-bootstrap for m-dependent data are immediately applicable \citep{lahiri2003resampling}. However, unlike standard m-dependence settings where the underlying topology is Euclidean, it could be computationally challenging to identify independent blocks in network data.
    inherits: ['(A1)', '(A4)', '(A5)']
    depends_on: ['Eq. 5']
    readings: []
  - label: 'Appendix: decomposition'
    kind: definition
    source: 'own'
    statement: |
      As a start, decompose $\sum_{i=1}^{n}\left\{ f_{i}(\mathbf{O})-E[f_{i}(\mathbf{O})]\right\} $
      into a sum of three orthogonal components:
      \begin{eqnarray*}
      f_{\mathbf{Y},i}(\mathbf{Y},\mathbf{X},\mathbf{C}) & = & f_{i}(\mathbf{O})-E\left[f_{i}(\mathbf{O})\mid\mathbf{X},\mathbf{C}\right],\\
      f_{\mathbf{X},i}(\mathbf{X},\mathbf{C}) & = & E[f_{i}(\mathbf{O})\mid\mathbf{X},\mathbf{C}]-E[f_{i}(\mathbf{O})\mid\mathbf{C}],\mbox{ and}\\
      f_{\mathbf{C},i}(\mathbf{C}) & = & E[f_{i}(\mathbf{O})\mid\mathbf{C}]-E[f_{i}(\mathbf{O})].
      \end{eqnarray*}
    inherits: []
    depends_on: ['Eq. 5']
    readings: []
  - label: 'Appendix: variance estimation'
    kind: result
    source: 'own'
    statement: |
      In principle, the estimate of the variance of the $\hat{\psi}$ can always be obtained by the plug-in estimator of
      \[
      \frac{1}{n^{2}}\sum_{i,j}E(f_{i}(\mathbf{O})f_{j}(\mathbf{O})).
      \]
      Alternatively, recalling the orthogonal decomposition used in the proof of Theorem 1, a variance estimate can be obtained
      from the sum, scaled by $1/n^{2}$, of the three plug-in estimators of
      \begin{eqnarray*}
      \sigma_{nY}^{2} & = & \sum_{i,j}E(f_{\mathbf{Y},i}(\mathbf{O})f_{\mathbf{Y},j}(\mathbf{O}))\\
      \sigma_{nX}^{2} & = & \sum_{i,j}E(f_{\mathbf{X},i}(\mathbf{O})f_{\mathbf{X},j}(\mathbf{O}))\\
      \sigma_{nC}^{2} & = & \sum_{i,j}E(f_{\mathbf{C},i}(\mathbf{O})f_{\mathbf{C},j}(\mathbf{O})).
      \end{eqnarray*}

      Note that contribution to these variances of any pair $i,j$ not in each others dependency neighborhoods will be $0$. Therefore, it is acceptable to sum only over pairs $i,j$ sharing a tie or a mutual contact in the underlying network.

      When dependence is due to direct transmission, that is under assumptions (A1), (A4), and (A5), $C$ is iid and $\sigma_{nC}^{2}$ can be estimated with the empirical distribution of $C$ and, under correct specification of both $m(\cdot)$ and $g(\cdot)$, the plug-in estimator is consistent:
      \[
      \frac{C_n}{n^{2}}\sum_{i,j}(\hat f_{i}(\mathbf{O}) \hat f_{j}(\mathbf{O})) \xrightarrow{p} \sigma^2.
      \]
      This is similar to results for other doubly-robust estimators, where standard analytic variance estimators are generally consistent only under correct specification of both nuisance functionals. That the plug-in variance estimator $\frac{1}{n^{2}}\sum_{i,j}E(\hat f_{i}(\mathbf{O}) \hat f_{j}(\mathbf{O}))$  is unbiased for $\frac{1}{n^{2}}\sum_{i,j}E(f_{i}(\mathbf{O})f_{j}(\mathbf{O}))$ follows immediately from the assumption of correct specification. In the proof of Lemma 1 we demonstrated that  $var(\sum_{i,j}f_{\mathbf{V},i}(\mathbf{O})f_{\mathbf{V},j}(\mathbf{O}))=O(K_{max,n}/\sqrt{n})$ for $\mathbf{V}=\mathbf{C},\mathbf{X},$ or $\mathbf{Y}$; therefore each of these variances converges in probability to $0$ once scaled by $\frac{C_n}{n^{2}}$ and the proof of consistency is complete.

      Note that we do not need
      to know the true rate of convergence $\sqrt{C_{n}}$ to obtain a valid
      estimate of the C.I. for $\psi$ in finite samples; this rate is captured by the number
      of non-zero terms in the variance sums. That is, in finite samples we rely on the approximation of the distribution of $\hat \psi$ as $N(\psi,  \frac{1}{n^{2}}\sum_{i,j}E(\hat f_{i}(\mathbf{O}) \hat f_{j}(\mathbf{O})))$, which does not rely on explicit knowledge of $C_n$.

      However, when latent variable dependence is present, that is under assumptions (A1) through (A3), no nonparametric estimator is available for $\sigma_{nC}^{2}$, and therefore the plug-in variance estimator would require a model for $p_C(\mathbf{c})$ in addition to $m(\cdot)$ and $g(\cdot)$. If such a model can be correctly specified then the results above hold and the plug-in estimator is consistent. Consistent variance esitmation is also available for the conditional estimand, for which $\frac{1}{n^{2}}\sum_{i,j}E(f_{i}(\mathbf{O})f_{j}(\mathbf{O}))$ depends only on $m(\cdot)$ and $g(\cdot)$.
    inherits: []
    depends_on: ['Appendix: decomposition', 'Lemma 1']
    readings: []
  - label: 'Appendix: regularity conditions'
    kind: assumption
    source: 'own'
    statement: |
      Define \textbf{$\mathcal{M}_{m}$ }and \textbf{$\mathcal{M}_{\tilde{h}}$
      }as the classes of possible functions that can be used for estimating
      the two nuisance parameters $m$ and $\tilde{h}\equiv\bar{h}_{x^{*}}/\bar{h}$,
      respectively. Note that a model for $g$ plus the empirical distribution
      of covariates $\mathbf{C}$ determines $\tilde{h}$. Equivalent assumptions
      could be stated in terms of $g$ instead of $\tilde{h}$, but we focus
      on $\tilde{h}$ because that is the functional of $g$ and $\mathbf{C}$
      that we model in our estimating procedure. Assume that the TMLE update
      $\hat{m}_{\hat{\epsilon}}\in{\cal M}_{m}$ with probability 1 and
      assume that $\hat{\bar{h}}_{x^{*}}/\hat{\bar{h}}\in{\cal M}_{\tilde{h}}$
      with probability 1. Finally, define the following dissimilarity measure
      on the cartesian product of $\mathcal{F}\equiv{\cal M}_{m}\times{\cal M}_{\tilde{h}}$:
      \[
      d\left(\left(h,m\right),\left(\tilde{h},\tilde{m}\right)\right)=\max\left(\sup_{v\in{\cal V}}\mid h-\tilde{h}\mid(v),\sup_{v\in{\cal V}}\mid m-\tilde{m}\mid(v)\right).
      \]

      The following are the regularity conditions required for Theorem 1,
      i.e. for asymptotic normality of the TMLE $\hat{\psi}^{*}$.
      \begin{description}
      \item [{Uniform consistency:}] Assume that
      \[
      d\left(\left(\hat{\bar{h}}_{x^{*}}/\hat{\bar{h}},\hat{m}_{\hat{\epsilon}}\right),\left(\bar{h}_{x^{*}}/\bar{h},m\right)\right)\rightarrow0
      \]
      in probability as $n\rightarrow\infty$. Note that this assumption
      is only needed for proving the asymptotic equicontinuity of our process;
      it is not needed for proofs of relevant convergence rates for the
      second order terms.
      \item [{Bounded entropy integral:}] Assume that there exists some $\eta>0$,
      so that $\int_{0}^{\eta}\sqrt{\log\left(N(\epsilon,{\cal F},d)\right)}d\epsilon<\infty$,
      where $N(\epsilon,{\cal F},d)$ is the number of balls of size $\epsilon$
      w.r.t. metric $d$ needed to cover ${\cal F}$.
      \item [{Universal bound:}] Assume $\sup_{f\in{\cal F},\mathbf{O}}\mid f\mid(\mathbf{O})<\infty$,
      where the supremum of $\mathbf{O}$ is over a set that contains $\mathbf{O}$
      with probability one. This assumption will typically be a consequence
      of the choosing a specific function class ${\cal F}$ that satisfies
      the above entropy condition.
      \item [{Positivity:}] Assume
      \[
      \sup_{v\in{\cal V},w\in{\cal W}}\frac{\bar{h}_{x^{*}}(v,w)}{\bar{h}(v,w)}<\infty.
      \]

      \item [{Consistency and rates for estimators of nuisance parameters:}] Assume
      that $\norm{\hat{m}-m}\norm{\hat{\bar{h}}-\bar{h}}=o_{P}\left(\left(C_{n}\right)^{-1/2}\right)$.
      Note that this rate is achievable if, for example, estimation of $\bar{h}$
      relies on some pre-specified parametric model, or if both $\bar{h}$
      and $m$ are estimated at rate $C_{n}^{-1/4}$.
      \item [{Rate of the second order term:}] Assume that
      \[
      R_{n1}\equiv-\int_{v,w}\left\{ \left(\frac{\hat{\bar{h}}_{x^{*}}}{\hat{\bar{h}}}-\frac{\bar{h}_{x^{*}}}{\bar{h}}\right)(\hat{m}_{\hat{\epsilon}}-m)(v,w)\bar{h}(v,w)d\mu(v,w)\right\} =o_{P}\left(1/\sqrt{C_{n}}\right).
      \]
      Note that this condition is provided here purely for the sake of completeness,
      since it will satisfied based on the previously assumed rates of convergence
      for $\norm{\hat{m}-m}\norm{\hat{\bar{h}}-\bar{h}}$. This follows
      from the fact that the parametric TMLE update step $\hat{m}_{\hat{\epsilon}}$
      of $\hat{m}$ will have a negligible effect on the rate of convergence
      of the initial estimator $\hat{m}$, that is, $\hat{m}_{\hat{\epsilon}}$
      will converge at ``nearly'' the same rate as $\hat{m}$.
      \item [{Limited connectivity and limited dependence of $\mathbf{Y}$,$\mathbf{X}$ and $\mathbf{C}$:}] Let
      $K_{max,n}=max_{i}\{K_{i}\}$ for a fixed network with $n$ nodes.
      Assume that $K_{max,n}^{2}/n$ converges to $0$ in probability as
      $n\rightarrow\infty$.
      \end{description}
    inherits: []
    depends_on: []
    readings: []
  - label: 'Eq. 6'
    kind: definition
    source: 'own'
    statement: |
      Alternatively, we can imagine intervening on the functional form
      of $s_{X}$. In particular, we can define two different summary functions:
      $s_{C,X}^{*}(\cdot)$, a user-specified functional describing the
      hypothetical dependence of $X$ on $\mathbf{C}$, and $s_{X}^{*}(\cdot,\cdot)$,
      a user-specified functional describing the hypothetical dependence
      of $Y$ on $\mathbf{X}$. They are denoted by an asterisk because
      they index hypothetical interventions rather than realized data-generating
      mechanisms. Let $W_{X,i}^{*}=s_{C,X,i}^{*}(\mathbf{C})$ and $V_{i}^{*}=s_{X,i}^{*}(\mathbf{X}^{*})$.
      Then the intervention SEM for this stochastic intervention is given
      by
      \begin{align}
      C_{i} & =f_{C}\left[\varepsilon_{C_{i}}\right] & i=1,\ldots,n\nonumber \\
      X_{i}^{*} & =f_{X}\left[W_{X,i}^{*},\varepsilon_{X_{i}}\right] & i=1,\ldots,n\nonumber \\
      Y_{i}^{*} & =f_{Y}\left[W_{i},V_{i}^{*},\varepsilon_{Y_{i}}\right] & i=1,\ldots,n.\label{eq: intervene on sX, sY-1}
      \end{align}
    inherits: ['(A6)']
    depends_on: []
    readings: []
  - label: '§4.1'
    kind: result
    source: 'own'
    statement: |
      A dynamic intervention assigns exposures as a user-specified, deterministic
      function of covariates. We operationalize this as the replacement
      of $h(v|w)$ with a new, user-specified, function $h^{*}$ that depends
      on $w$ but is nonrandom. A stochastic intervention assigns exposures
      as a user-specified, random function. We operationalize this as the
      replacement of $h(v|w)$ with a new, user-specified, random distribution
      $h^{*}$ that may depend on $w$. In contrast, a static intervention
      replaces $h$ with a constant function.
      [...]
      Potential outcomes under dynamic and stochastic interventions are
      identified under the same no unmeasured confounding and positivity assumptions
      as deterministic interventions. The conditional support of $V^{*}$
      must be included in the conditional support of $V$ in order for the
      intervention to be supported by the data and the positivity assumption
      to hold. For dynamic interventions, identification follows (2) and
      (3); the only difference is that $x_{i}^{*}$ is determined by $w_i$
      rather than being specified directly. Under a stochastic intervention,
      $X_{i}^{*}$ and $V_{i}^{*}$ are random and potential outcomes are
      identified as follows:
      \begin{align*}
      E\left[\bar{Y}_{n}^{*}\right] & =\frac{1}{n}\sum_{i=1}^{n}E[Y_{i}^{*}]\\
       & =\frac{1}{n}\sum_{i=1}^{n}\sum_{\mathbf{c}}E[Y|V_{i}^{*},W_{i}=s_{C,i}(\mathbf{c})]p_{C}(\mathbf{c})\\
       & =\frac{1}{n}\sum_{i=1}^{n}\sum_{w,v}E[Y_{i}|V_{i}=v,W_{i}=w]h_{i}^{*}(v,w)\\
       & =\frac{1}{n}\sum_{i=1}^{n}\sum_{w,v}m(v,w)h_{i}^{*}(v,w).
      \end{align*}
      This generalizes from Equation (3) which reflects the fact that, for a static intervention, $h_i^*(v,w)$ only puts mass on the single value $v=v_i^*$.
      [...]
      Theorem
      1 is agnostic about whether or not $h^{*}$ is degenerate; therefore
      the same asymptotic results hold for the estimation of potential outcomes
      under static, dynamic, and stochastic interventions.
    inherits: ['(A1)', '(A6)', '(A7)']
    depends_on: ['Eq. 3', 'Eq. 6', 'Theorem 1']
    readings: []
  - label: '§4.2'
    kind: result
    source: 'own'
    statement: |
      Define $Y_{i}^{0}$ to be the outcome variable measured at a time
      previous to the primary outcome measurement $Y_{j}$. Peer effects
      are the class of causal effects of $Y_{j}^{0}$ on $Y_{i}$ for $A_{ij}=1$:
      the effects of alters' outcomes on the subsequent outcome of
      an ego. If we let $X_j=Y_{i}^{0}$, we can use the framework above to define, identify, and estimate static, dynamic, and stochastic peer effects. For example,

      In order to maintain the identifying assumptions A2b and A3b, the
      time elapsed between $Y^{0}$ and $Y$ must permit transmission only
      between nodes and their immediate alters. Otherwise, if the outcome
      could have spread contagiously more broadly, there will be more dependence
      present than our methods can account for, and also possible confounding
      of the effect of $Y_{i}^{0}$ on $Y_{j}$ for $A_{ij}=1$ due to mutual
      connections.
    inherits: []
    depends_on: ['(A2b)', '(A3b)', '§4.1']
    readings: []
  - label: '§4.3'
    kind: result
    source: 'own'
    statement: |
      As a special case of interventions on $s_{X}(\cdot)$ or on $s_{C,X}(\cdot)$
      we consider interventions determined by changes to the network itself,
      i.e. interventions that add, remove, or relocate ties in the network. Consider an intervention that modifies $s_{X}$ by replacing the observed
      adjacency matrix $\mathbf{A}$ with a user-specified adjacency matrix
      $\mathbf{A}^{*}$. This intervention replaces $s_{X,i}(\mathbf{X})$
      with $s_{X,i}^{\mathbf{A^{*}}}(\mathbf{X})\equiv s_{X,i}\left(\left\{ X_{j}:A_{ij}^{*}=1\right\} \right)$.
      The intervention SEM differs from the data-generating SEM only in
      that $Y_{i}$ depends on the counterfactual treatments for the individuals
      with whom $i$ shares ties in the intervention adjacency matrix $\mathbf{A}^{*}$.
      Similarly, an intervention on $s_{C,X}(\cdot)$ would result in a dynamic intervention where $X_{i}^{*}$
      depending on the covariate values for the individuals with whom $i$
      shares ties in the intervention adjacency matrix $\mathbf{A}^{*}$.
      [...]
      Interventions on summary features of the adjacency matrix can
      be operationalized as stochastic interventions. Instead of replacing $\mathbf{A}$
      with a user-specified $\mathbf{A}^{*}$, an intervention on features of the network
      structure might replace $\mathbf{A}$ with a random draw from a class $\mathcal{A}^{*}$
      of $n\times n$ adjacency matrices that share the intervention features,
      stochastically according to some probability distribution $p_{\mathbf{A}^{*}}$
      over $\mathcal{A}^{*}$.
      [...]
      As with the stochastic interventions discussed in the previous section,
      positivity is a crucial assumption for identifying interventions on
      $\mathbf{A}$: the support of $V^{*}$ must be the same as the support
      of $V$. If replacing $\mathbf{A}$ with $\mathbf{A}^{*}$
      assigns to unit $i$ a value of $V$ that not observed in the real
      data for a unit in the same $W$ stratum as $i$, then the
      effect of the intervention that replaces $\mathbf{A}$ with $\mathbf{A}^{*}$
      is not identified for unit $i$.
    inherits: ['(A6)', '(A7)']
    depends_on: ['§4.1']
    readings: []
  - label: '§4.4'
    kind: result
    source: 'own'
    statement: |
      The conditions of Theorem 1 will be
      violated for any asymptotic regime in which the degree of one
      or more nodes grows at a rate equal to or faster than $\sqrt n$.
      [...]
      We can recover valid inference using our methods if we condition on
      the hubs, treating them as features of the background network environment
      rather than as observations. This results in different causal effects
      or statistical estimands, as all of our inference is conditional on
      the identity and characteristics of the hubs.
    inherits: []
    depends_on: ['Theorem 1']
    readings: []
symbols:
  - name: 'K_i'
    meaning: 'row sum of A including A_ii = 1 as displayed (Section 3.1); called the degree in the prose'
  - name: 'exists! k'
    meaning: 'printed in (A2b), (A3b), and Section 3.3 where the meaning is that no such k exists'
  - name: 'C_n'
    meaning: 'the squared rate of convergence in Theorem 1, between n/K_max^2 and n; also written sqrt(C_n) for the rate'
  - name: 'C_n^*'
    meaning: 'appendix only: sigma_nY^2 + sigma_nX^2 + sigma_nC^2, a variance, with C_n = O(n^2 / C_n^*)'
  - name: 'Z_nX'
    meaning: 'the sum standardized by the marginal standard deviation; Z prime by the conditional one; the proof of Lemma 4 redefines it as f_X / sqrt(C_n^*)'
  - name: 'h bar'
    meaning: 'the average over units of h_j(v, w); h bar star is its intervention analogue, written h bar with subscript x^* in the appendix'
  - name: 'W_i, V_i'
    meaning: 'the covariate and treatment summaries; W_{X,i}^* and V_i^* are their intervention versions'
  - name: 'D_i'
    meaning: 'dependency neighbourhood of unit i (Lemma 1); not the influence function D_n'
```

## Setting as formalized

- **Finite laws.** Every exact result is on a `FiniteDesign` (a finite probability space).
  `NetworkModel` is eq. (1) on a graph: each equation carries a proof that it reads only units with
  `A_ij = 1`. `NetSEM` is the summary form (A6), with summaries that read only the closed
  neighbourhood and equations common to all units except that they may depend on `Kᵢ`
  (`closedDeg`). `NetSEM.toNetworkModel` takes the second to the first.
- **Interventions.** An `Intervention` is any function of the pre-outcome randomness
  `(ε_C, ε_X, ζ)`, with `ζ` the intervention's own randomness. Eq. (6) is `summaryIntervention`:
  `X*ⱼ = f_X(s*_C,X,j(C), ε_X,j)` and `V*ᵢ = s*_X,i(X*)`.
- **Assumptions.** `ErrorsIndep` is (A1), `IdentDistErr` (A2a) and (A3a), `UniqueContactIndep` the
  printed (A2b) and (A3b), `FarIndep` their repair, `IIDGiven` each half of (A4), `IIDErrors` (A5), and
  `Positivity` (A7). Identification uses only the block form `BlockIndep`, which
  `blockIndep_of_errorsIndep` derives from (A1).
- **Regressions.** `mReg` is unit `i`'s regression `mᵢ(v, w) = E[Yᵢ | Vᵢ = v, Wᵢ = w]`; `mPool`
  is the pooled regression `q̄/h̄` that a single `m` fitted on `(Vᵢ, Wᵢ, Yᵢ)` estimates.
- **Dependence.** A node design is a product of per-node laws (`prodDesign`). Summands that depend
  on node inputs within `r` hops form a Causalean `DepGraph` with neighbourhoods `B_{2r}(i)`
  (`ballDepGraph`). `Graph.ball` uses closed neighbourhoods, matching `A_ii = 1`.
- **Asymptotics.** Lemma 1 is stated for triangular arrays of finite dependency graphs with the
  CDF of the standardized sum converging pointwise to `Φ`, as in
  `ExperimentLib.Deps.stein_cdf_clt_of_depGraph_growing`. The Theorem 1 example is a sequence of
  finite laws indexed by the side of the board.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. 1 | Network SEM | asStated | `NetworkModel`, `NetSEM.toNetworkModel` |
| (A6) | Summary functions | asStated | `NetSEM` |
| (A1) | Independent error vectors | asStated | `ErrorsIndep`, `blockIndep_of_errorsIndep`, `gFormula_ne_of_shared_latent` |
| (A2a) | Identically distributed `ε_X`, `ε_Y` | asStated | `IdentDistErr`, `NetSEM.homogeneous_of_identical` |
| (A2b) | Independence beyond two ties | corrected (minor) | `UniqueContactIndep`, `uniqueContactIndep_allows_dependence`, `FarIndep`, `FarPairIndep`, `FarIndep.farPairIndep`, `mem_ball_two_iff`, `farPairIndep_counterexample`, `pairwise_not_clt` |
| (A3a) | Identically distributed `ε_C` | asStated | `IdentDistErr` |
| (A3b) | As (A2b), for `ε_C` | corrected (moderate) | `FarIndep`, `uniqueContactIndep_allows_dependence`, `cov_eq_zero_of_farIndep`, `latent_radius_counterexample`, `latent_indep_of_far`, `pairwise_not_clt` |
| (A4) | Conditionally i.i.d. `ε_X`, `ε_Y` | asStated | `IIDGiven`, `ballDepGraph` |
| (A5) | i.i.d. `ε_C` | asStated | `IIDErrors`, `ballDepGraph`, `nbhd_ballDepGraph` |
| (A7) | Positivity | asStated | `Positivity`, `Positivity.support` |
| Eq. 2 | `E[Ȳ*] = (1/n)∑ᵢ∑_c m(s_X,i(x*), s_C,i(c)) p(c)` | corrected (minor) | `NetSEM.ogburn_identification_static`, `NetSEM.ogburn_identification_static_pooled`, `degree_pooled_counterexample` |
| Eq. 3 | `E[Ȳ*] = (1/n)∑ᵢ∑_w m(v*ᵢ, w) h*ᵢ(v*ᵢ, w)` | corrected (minor) | `gFormula`, `gFormula_unit`, `NetSEM.ogburn_identification`, `gFormula_pooled`, `mReg_eq_mPool`, `degree_pooled_counterexample`, `pooled_counterexample`, `pooled_counterexample_unit` |
| Eq. 4 | Likelihood factorization | notFormalized |  |
| Eq. 5 | Influence function, double robustness | partialProof | `E_eif`, `eif_doubleRobust_h`, `eif_doubleRobust_m`, `psiPool_eq_causal` |
| §3.3, TMLE step 1 | Weights | corrected (minor) | `printedClever`, `printedClever_counterexample`, `cleverPool` |
| §3.3, TMLE steps 3–5 | Logistic fluctuation | partialProof (remark) | `tmle_exists_unique`, `tmle_isMax`, `tmle_solves_eif`, `tmle_one_step` |
| Theorem 1 | Asymptotic normality of the TMLE | falseCounterexample (major) | `rook_counterexample`, `rook_no_limit`, `rook_far`, `rook_conditions` |
| §3.4: rate of convergence | `√(n/K²)` for equal degrees | falseCounterexample (moderate) | `clique_rate_counterexample`, `var_sum_le_ball`, `var_sum_eq_ball`, `var_sum_telescopeU` |
| Lemma 1 | Stein CLT with dependency neighbourhoods | corrected (moderate) | `not_tendsto_cdf_telescope`, `telescope_clt_counterexample`, `tendsto_cdf_depSum_of_var_floor` |
| Lemma 1, dependency-neighbourhood size | `|Dᵢ| ≤ K²` | asStated | `card_ball_le` |
| Lemma 2 | Removing ties | corrected (moderate) | `tendsto_cdf_depSum_of_var_floor`, `not_tendsto_cdf_telescope` |
| Lemma 3 | Conditional CLT to marginal CLT | notFormalized (moderate) |  |
| Lemma 4 | CLT for a sum of three processes | notFormalized (moderate) |  |
| Eq. 7 | Stein bound (cited from Ross) | notFormalized |  |
| Eq. 8 | Ratio to show | notFormalized (moderate) |  |
| §3.5: plug-in variance | Consistency with `ψ̂` for `ψₙ` | falseCounterexample (moderate) | `plugIn_counterexample` |
| §3.5 | Bootstrap variance | notFormalized |  |
| Appendix: variance estimation | Pairs within two ties | corrected (moderate) | `latent_pairs_counterexample`, `var_sum_eq_ball_four`, `var_sum_eq_ball`, `latent_farIndep`, `radius_counterexample`, `latent_radius_counterexample` |
| Appendix: regularity conditions | Nuisance rates | notFormalized |  |
| Eq. 6 | Intervention on the summaries | asStated | `NetSEM.summaryIntervention`, `NetSEM.Xstar` |
| §4.1 | Dynamic and stochastic interventions | corrected (minor) | `NetSEM.ogburn_identification`, `NetSEM.ogburn_identification_pooled`, `degree_pooled_counterexample`, `NetSEM.dynamicIntervention`, `NetSEM.stochasticIntervention` |
| §4.2 | Peer effects | notFormalized |  |
| §4.3 | Interventions on ties | asStated | `NetSEM.tieIntervention`, `NetSEM.covTieIntervention`, `NetSEM.randomTieIntervention` |
| §4.4 | Targeting hubs | notFormalized |  |

Witnesses. The Theorem 1 example also serves as the witness for (A1), the joint forms of (A2b) and
(A3b), (A7), and eq. (2) with a common `m` (`rook_identification`).
`Witness.witness_identification` and `Witness.witness_identification_pooled` (eq. 3) have latent
dependence inside each block. `Witness.witness_tmle` covers §3.3. For
`tendsto_cdf_depSum_of_var_floor` there are `Witness.tendsto_cdf_depSum_signs` (i.i.d. signs) and
`Witness.tendsto_cdf_depSum_cycle` (overlapping neighbourhoods on a cycle).
`WitnessApplied.a2b_pairwise_model` and `WitnessApplied.latent_indep_of_far_model` apply the (A2b)
and (A3b) examples.

## Findings

1. **Theorem 1 is false under (A2) and (A3) (major).** *Basis: Lean, except where marked.* Take a
   `D × D` board as the core, two squares tied when they share a row or a column, and `D` leaves
   tied to each square. Then `n = D² + D³` and `K ≤ 3D`, so `K²/n ≤ 9/(D + 1) → 0`.

   - *Errors.* Every core unit has the same fair bit `U` as `ε_C`, each leaf its own fair bit;
     `ε_X` and `ε_Y` are i.i.d. Any two core units share a tie or two mutual contacts, so (A3b)
     holds in the joint form and as printed; (A1), (A2) and (A3a) hold (`rook_conditions`).
   - *Model.* `Wᵢ = 1` if some alter has `Cⱼ = 1`, `Vᵢ = Xᵢ`, and `P(Y = 1 | V, W) = 1/4 + W/2`.
     Everyone is treated under the intervention; (A7) holds and `h̄*/h̄ = 2·1{v = 1}` is bounded.
   - *Conclusion.* A leaf's only alter is a core unit, so `Wᵢ = U` for the share `D/(D + 1)` of the
     units, and `(1/n) ∑ m(1, Wᵢ)` is within `1/(2(D + 1))` of `1/4 + U/2` (`rookAvg_near`), as `ψₙ` is of
     `1/2` (`rookPsi_near`). The estimator with the true `m` and `h̄*/h̄` satisfies
     `P(|ψ̂ − ψₙ| < 1/8) ≤ 192/n` for `D ≥ 15` (`rook_far`). So `√Cₙ(ψ̂ − ψₙ)` has no normal limit
     for any `Cₙ ≥ n/K²` (`rook_no_limit`); it is not tight, so by hand it has no limit law at all.

   *What Lean covers.* The solution of `Dₙ = 0` with `m` and `h̄*/h̄` known, which is the
   estimating-equation estimator of §3.3 with one-point nuisance classes. §3.4 says the theorem
   holds for "the TMLE and estimating equation approaches". *By hand:* the TMLE with the same
   nuisances updates `m` by an intercept shift `ε̂`. Given `C` and `X` its score at zero is a sum of
   `n` independent, bounded, mean-zero terms, and its slope is of order `n`, so `ε̂ = O_p(n^{-1/2})` and
   the TMLE has the same limit. The class of shifts of `m` with `|ε| ≤ 1` is one-dimensional, so the
   entropy, bound, positivity and rate conditions of the appendix hold. *By simulation:* one draw at
   `n = 8400` for each value of `U` in the mirror test, and the lead's `lead_checks.py`.

   *Where the proof fails.* It takes the components `f_C,i` and `f_C,j` to be independent when `i` and `j`
   share no tie or mutual contact. `Wᵢ` reads `C` one tie away and `C` is dependent up to two ties,
   so the radius is four (finding 3), and a radius-four ball can hold all `n` units while
   `K²/n → 0`. A repair needs at least the joint form of (A3b), a variance floor, and a bound on
   radius-four neighbourhoods. With the library's Rinott bound that is `K¹⁶/n → 0`; I have not
   proved a repaired theorem.

   The example also contradicts §2.2's remark that `E[Ȳ*|C] → E[Ȳ*]` as `n → ∞`: given `C` the mean
   tends to `1/4 + U/2` (`rookAvg_near`).

   (A2) and (A3) are weaker than (A4) and (A5), and the example violates (A5), so the paper's results
   for direct transmission are not touched by it.

2. **Lemma 1 needs a variance floor (moderate).** *Basis: Lean.* The lemma assumes bounded,
   mean-zero summands with friends-of-friends dependency neighbourhoods, a regular graph and
   `K²/n → 0`, and concludes `∑ Uᵢ/√Var(∑ Uᵢ) → N(0, 1)`. On the cycle with `n + 3` units (`K = 3`),
   take i.i.d. signs `ξ_k` and `U_k = ξ_k − ξ_{k+1} + 1{k = 0}ξ_0`. Each `U_k` is bounded by `3`, has
   mean zero and depends on two adjacent signs, so `D_k = B₂(k)` is a valid dependency neighbourhood.
   The sum telescopes to `ξ_0`, so its variance is `1` and `P(∑U/√Var ≤ −1/2) = 1/2` for every `n`, while
   `Φ(−1/2) < 1/2` (`telescope_clt_counterexample`, `not_tendsto_cdf_telescope`). The proof says that
   `var(∑Uᵢ)` "stabilizes to a constant when scaled by" the number of dependent pairs, and divides by
   it. Bounded moments give only the upper bound, and covariances can cancel. The repair adds
   `E(∑ U)² ≥ c·n`; the growth condition becomes `mₙ⁴/n → 0` for neighbourhood size `mₙ`
   (`tendsto_cdf_depSum_of_var_floor`). By hand: under the stronger floor `Var ≥ c·n·mₙ` the library's
   Wasserstein bound `w1_stdNormal_of_dependencyGraph_fourthMoment` is of order `√(mₙ/n)`, which gives
   the paper's `K²/n → 0`. Lemma 2 inherits the gap, and its proof ignores that removing ties changes
   the variance used to standardize. The corrected lemma uses only `maxᵢ|Dᵢ| ≤ mₙ`, so irregular graphs
   are covered.

3. **The dependency radius under (A3b) is four, and the appendix variance misses pairs
   (moderate).** *Basis: Lean.* (A3b) lets `C_j` and `C_k` share a trait when `j` and `k` are two ties
   apart, and `Wᵢ` reads covariates one tie away. On the path `0 – 1 – 2 – 3 – 4` with `C₃ = C₁`
   (which satisfies the joint form, `latent_farIndep`) and `Wᵢ = ∑_{l ∈ N[i]} C_l`, `Cov(W₀, W₄) = 1/4`
   though `4 ∉ B₂(0)` (`latent_radius_counterexample`). With `m(v, w) = w` and a static intervention,
   `Wᵢ − E Wᵢ` is the component `f_C,i`. The appendix calls it "acceptable to sum only over pairs `i, j`
   sharing a tie or a mutual contact": here `Var(∑ Wᵢ) = 53/4` and those pairs give `47/4`
   (`latent_pairs_counterexample`). The repair is to sum over pairs within four ties, which is exact
   under the joint form of (A3b) (`var_sum_eq_ball_four`). With independent node errors radius two is
   right (`var_sum_eq_ball`), which covers (A5) with a static intervention. In the example of finding 1
   the omitted pairs dominate: by hand, pairs of leaves within two ties number `D⁴`, dependent pairs of
   leaves `D⁶`.

   §4.1 says that "the same asymptotic results hold" under dynamic and stochastic interventions. There
   the radius is four even with i.i.d. covariates. With `X*_k ~ Bernoulli(W_k/3)`,
   `V*ᵢ = ∑_{k ∈ N[i]} X*_k` and `m(v, w) = v`, `f_C,i = ∑_{k ∈ N[i]} W_k/3` depends on covariates two ties
   out, and `Cov(f_C,0, f_C,4) = 1/36` (`radius_counterexample`; the formula for `f_C,i` is by hand). So
   the proof does not cover these interventions. Whether the theorem fails for them is undecided.

4. **The plug-in variance with `ψ̂` for `ψₙ` is inconsistent (moderate).** *Basis: Lean; the two
   ratios by exact computation.* §3.5 estimates the variance by the empirical average of the squared
   influence function, "substituting `ψ̂ₙ` for `ψₙ`", and says it is consistent when both models are
   correct. The unit terms `m(V*ᵢ, Wᵢ) − ψₙ + …` have means `μᵢ − ψₙ` that differ across units, for
   instance by degree, and the products over dependent pairs add `∑ (μᵢ − ψₙ)(μⱼ − ψₙ)`, which has the
   order of the variance and either sign. With `2N` isolated units and `N` tied pairs, `Wᵢ = 1{Kᵢ = 2}`,
   everyone treated and `Yᵢ = 3Wᵢ/4 + ε_i/4`, `n Var(ψ̂) = 1/64`, and the plug-in value is at least `1/12`
   for every data set and every fitted `m`, the true one included (`plugIn_counterexample`). For
   Bernoulli outcomes the ratio of the expected estimate, at the true `ψₙ`, to the variance is `3/2` on
   isolated units and pairs with means `1/4` and `3/4`. It is `−253/152` on a cycle with a leaf on every
   third unit, with means `1/20` and `19/20` (`test_plug_in_ratios`). The appendix's decomposed form,
   which centres each unit at its own mean, is not affected. The appendix's first display, `E(fᵢfⱼ)`
   with uncentred `fᵢ`, is. The severity is moderate because that decomposed form is a repair the
   paper itself gives.

5. **Equal degrees do not give the rate `√(n/K²)` (moderate).** *Basis: Lean.* §3.4 says that when
   `Kᵢ = K` for all `i`, "the rate of convergence will be given by `√Cₙ = √(n/K²)`". On `K²` disjoint
   cliques of `K` units with i.i.d. outcomes, the mean has variance `1/(4n)`. So `√n` is the rate, and at
   `√(n/K²)` the variance tends to zero although `K → ∞` and `K²/n = 1/K → 0`
   (`clique_rate_counterexample`). The mean is the TMLE when everyone is treated in the data and under
   the intervention and there are no covariates (by hand). The rate depends on how much dependence the
   ties carry, not on degrees alone. The lower bound `Cₙ ≥ n/K²` follows from `var_sum_le_ball` for
   independent node errors and components that read one tie away; under (A3) finding 1 refutes it.

6. **Lemmas 3 and 4 conflate normalizations (moderate).** *Basis: hand derivation, with a
   floating-point check.* Lemma 3 writes `P(Z_nX ≤ x) = ∫ P(Z'_nX ≤ x | C) dP(C)` where `Z'_nX` is
   standardized by the conditional standard deviation `σ_nX(C)` and `Z_nX` by the marginal one. Then
   `P(Z_nX ≤ x | C) = Φ(x σ_nX/σ_nX(C)) + o(1)`, and the integral is a scale mixture of normals unless
   `σ_nX(C)/σ_nX → 1` in probability. With `σ(C) ∈ {1, 3}` equally likely the mixture CDF at `1/2`
   differs from `Φ(1/2)` by more than `0.01` (`test_lemma3_scale_mixture`). The repair is that condition
   as a hypothesis. Lemma 4 repeats the step and prints `Φ(x₂)` where `Φ(x₁)` is meant. Eq. (8) depends
   on both. The components are also undefined in one case: `f_X,i` is identically zero when `m` is
   correct, so `Z_nX` is `0/0` and should be dropped.

7. **(A2b) and (A3b): pairwise independence (minor) and `∃!` (nit).** *Basis: Lean.* As printed,
   independence is required only for pairs with no tie and exactly one mutual contact. On a graph with
   no ties this is vacuous, so every unit may share one coin and the sample mean has variance `1/4` for
   every `n` (`uniqueContactIndep_allows_dependence`). The surrounding text makes clear that `∄` is meant,
   that is `j ∉ B₂(i)` (`mem_ball_two_iff`). Even so the assumption is pairwise, and the proof needs whole
   sets to be independent. On `2ᵏ − 1` units with no ties, the products `ε_S = ∏_{i ∈ S} ξᵢ` over nonempty
   subsets of `k` fair signs are pairwise independent, identically distributed, bounded and mean zero
   (`farPairIndep_counterexample`), and their standardized sum has no normal limit
   (`pairwise_not_clt`). §3.5 writes `{C_I} ⊥ {C_J}` for sets, so the joint form is the intended one; the
   repair is `FarIndep`. The (A3b) label carries moderate in the index because finding 3 is attached to
   it.

8. **TMLE step 1: `V*ᵢ` for `Vᵢ` (minor).** *Basis: Lean.* Step 1 defines the weight as
   `h̄*(V*ᵢ, Wᵢ)/h̄(Vᵢ, Wᵢ)`; eq. (5) and the bootstrap paragraph of §3.5 evaluate both densities at the
   observed summary, so this is typo-level. The literal reading loses double robustness: with one
   unit, `V` a fair coin, `V* ≡ 1`, `Y = V` and the misspecified working regression `m' ≡ 1`, the
   estimating function has mean `0` with eq. (5)'s weight and `−1` with the literal one
   (`printedClever_counterexample`).

9. **The common regression `m` needs homogeneity (minor).** *Basis: Lean.* The text after eq. (1)
   calls `f_C`, `f_X` and `f_Y` "unknown and unspecified functions that may depend on `Kᵢ`", and says the
   degree "may be included" in `Cᵢ`; it need not be. Eqs. (2), (3) and the §4.1 display use one
   `m(v, w)` for every unit. Take two tied units, treated by fair coins, with effect `3`, and one unit
   without ties, always treated, with effect `1`, and no covariates. Then (A1) and (A7) hold,
   `E[Ȳ*] = 7/3` for treat-everyone, and the formula with a common `m` gives `2`
   (`degree_pooled_counterexample`). Each unit's own regression is right
   (`ogburn_identification_static`, `ogburn_identification`), and the common one is right when the
   units' outcome means agree (`ogburn_identification_static_pooled`,
   `ogburn_identification_pooled`), which (A2a) gives when `f_Y` does not depend on `Kᵢ`
   (`homogeneous_of_identical`). The fix is to put `Kᵢ` into `W`, or to assume homogeneity.

10. **The TMLE (remarks).** *Basis: Lean for the root, exact computation for the draw.* Step 3's
    fluctuation has a unique finite root when `∑ Hᵢ Yᵢ > 0` and `∑ Hᵢ(1 − Yᵢ) > 0` with nonnegative
    weights (`tmle_exists_unique`). With binary `Y` this fails only when all outcomes with positive
    weight are equal, a finite-sample caveat. For random `V*`, §4.1 says the randomness does not affect
    the estimation algorithm. Step 2 evaluates `m̂` at `V*ᵢ`, and a single draw per unit adds variance
    that `Dₙ`, which averages over `V*`, does not have: with `m(v) = v` and `V* ~ Bernoulli(q)` it adds
    `q(1 − q)` to `n Var` (`test_tmle_step2_single_draw`). The expectation over `h*` is needed.

11. **The bound `Cₙ ≤ n` (remark).** *Basis: Lean for the variance, hand for the reading.* The
    telescoping summands have `Var(∑ U) = 1` for every `n` (`var_sum_telescopeU`), so for general
    summands with bounded degrees the limit at `Cₙ = n` can be `N(0, 0)`. "Some finite `σ²`" allows that.

12. **Slips that change nothing (nits, read off the LaTeX).** §2 prints the remainder of an
    asymptotically linear estimator as `o_P(√Cₙ)` where `o_P(1/√Cₙ)` is meant. The proof of Lemma 1
    divides the second Stein term by `var(∑ Uᵢ)²` where `var(∑ Uᵢ)` is meant. The §4.1 display omits the
    sum over the law of `V*ᵢ` in two lines. §4.1 asks that the support of `V*` be included in that of
    `V`, §4.3 that they be the same.

An earlier version of this note reported Lemma 1's `|Dᵢ| ≤ K²` as off by one. That was an error in the
note: the paper's `Kᵢ` counts the unit, and the bound holds as printed (`card_ball_le`). On the 5-cycle,
`|B₂(i)| = 5 ≤ 9`.

## Severities

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Theorem 1 | falseCounterexample | major | Inconsistent estimator under (A2), (A3) and `K²/n → 0` (finding 1). |
| Lemma 1, Lemma 2 | corrected | moderate | False without a variance floor; repaired with a stronger growth condition (finding 2). |
| Appendix: variance estimation | corrected | moderate | Misses dependent pairs three and four ties apart under (A3b); radius four repairs it (finding 3). |
| (A3b) | corrected | moderate | The joint form is needed (finding 7), and radius two does not follow from it (finding 3). |
| §3.5: plug-in variance | falseCounterexample | moderate | Unit means differ from `ψₙ`; the appendix's decomposed form is right (finding 4). |
| §3.4: rate of convergence | falseCounterexample | moderate | Equal degrees do not give `√(n/K²)` (finding 5). |
| Lemma 3, Lemma 4, Eq. 8 | notFormalized | moderate | Normalization gap (finding 6). |
| (A2b) | corrected | minor | Pairwise conditions do not give the CLT; the `∃!` is a typo (finding 7). |
| §3.3, TMLE step 1 | corrected | minor | `V*ᵢ` for `Vᵢ` (finding 8). |
| Eq. 2, Eq. 3, §4.1 | corrected | minor | Common `m` needs homogeneity (finding 9). |
| §3.3, TMLE steps 3–5 | partialProof | remark | Root and estimating equation proved; consistency and normality are not (finding 10). |

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| All exact results | Finite probability space and finite types for the errors, `V` and `W` | The laws are `FiniteDesign`s | Regularity; the paper writes sums over discrete values, but its supports may be infinite |
| Eq. 2, Eq. 3, §4.1 (common `m`) | Outcome means `E f_Y(v, w, ε_Y,i)` equal across units | The pooled regression mixes the units | Omitted by the paper (finding 9); (A2a) gives it when `f_Y` does not depend on `Kᵢ` |
| Eq. 2, Eq. 3, §4.1 (common `m`) | Positivity in the pooled sample | `m` is defined on cells some unit visits | Weaker than (A7) (`Positivity.support`, `hBar_ne_zero`) |
| Eq. 5, double robustness in `h̄` | `h̄*(v, w) > 0` implies `h̄(v, w) > 0` | The weight is a ratio | Implied by (A7) |
| §3.3, TMLE steps 3–5 | Nonnegative weights, nondegenerate weighted outcomes | Existence of a finite root | Regularity (finding 10) |
| Lemma 1, Lemma 2 (corrected) | `E(∑ Uᵢ)² ≥ c·n`, `c > 0` | The standardization | Omitted by the paper (finding 2) |
| Lemma 1, Lemma 2 (corrected) | One bound `M` for all `n`, and `mₙ⁴/n → 0` | The Rinott bound | The uniform bound is a reading of "bounded"; the rate is stronger than the paper's `K²/n → 0` |
| Appendix: variance estimation (corrected) | (A3b) in the joint form | Functions of whole neighbourhoods | Stated in §3.5 for sets (finding 7) |
| Theorem 1 (counterexample) | (A1) as well as the listed assumptions | `ψₙ` is then the causal estimand | Standing assumption of §3.1; it makes the counterexample stronger |

## Not formalized

- **Theorem 1 with fitted nuisances, and Lemmas 3 and 4.** The counterexample uses the true nuisance
  functions; the `O_p(n^{-1/2})` effect of the fluctuation is by hand. No repaired Theorem 1 is
  proved. It would need the corrected Lemma 1, empirical-process bounds for the second-order terms,
  and convergence of `σ_nX(C)/σ_nX`.
- **Eq. 5 as an influence function.** Mean zero and double robustness are proved. The derivation is
  cited from van der Laan (2012), which I did not check; the paper does not claim efficiency.
- **Eq. 4, Eq. 7, §4.2, §4.4, regularity conditions.** Eq. 4 holds by construction of the finite
  model. Eq. 7 is Ross's bound, cited; the library's Rinott bound replaces it. The regularity
  conditions serve the asymptotics. §4.2 and §4.4 are discussion.
- **§3.5 apart from the plug-in variance.** The bootstrap and the options under latent dependence.
- The simulations and the Framingham analysis were not checked.

## Upstream search

Logs are in `~/data/experiment-lib/logs/upstream-search/`: `2026-12-23-ogburn-rereview.txt`,
`-condclt.txt`, `-empproc.txt`, and `2026-12-23-ogburn-fixes.txt`.

- **Stein bound for dependency graphs: present.** `stein_cdf_clt_of_depGraph_growing`
  (`ExperimentLib/Core/Probability/GrowingDegreeCLT.lean`) is used for Lemma 1.
  `w1_stdNormal_of_dependencyGraph_fourthMoment`
  (`ExperimentLib/Probability/CentralLimitTheorem/DependencyGraphW1.lean`) is sharper and would give the
  paper's rate under a stronger variance floor. PaperLib has
  `wassersteinEDist_one_localDependence_l1_le` (`Probability/SteinMethod/LocalDependence.lean`).
- **Conditional CLT to marginal CLT (Lemma 3): partial.** PaperLib's stable convergence
  (`TendstoStably`, `tendstoStably_iff_forall_cond` in
  `Probability/CentralLimitTheorem/StableConvergence.lean`) and `MartingaleTailCLT.lean` treat
  conditional limits, but not for dependency graphs, and neither supplies the concentration of the
  conditional variance that the lemma lacks.
- **Empirical-process bounds for dependent data (second-order terms): partial.** PaperLib
  `Probability/EmpiricalProcess/Chaining.lean` and `Bracketing.lean`, and Causalean's
  `Stat/EmpiricalProcess/Equicontinuity`, are not stated for dependency-graph data.
- **Finite designs, block independence, Chebyshev: present.** Causalean's `E_prod_block_mul`,
  `Var_prod_linear_comb` and `FiniteDesign.chebyshev` are used throughout. It has no product of two
  different finite laws, so `prodLaw` is defined here.

## Modules

| File | Contents |
|---|---|
| `Moments.lean` | `hJoint`, `qJoint`, `mReg`, cell-sum lemmas, `coin`, `pointMass` |
| `Identification.lean` | `BlockIndep`, `gFormula_unit`, `gFormula`, pooled regression, `gFormula_pooled` |
| `Errors.lean` | (A1) to (A5) as predicates, `FarIndep`, `var_sum_eq_ball_four` |
| `NetSEM.lean` | Eq. 1, (A6), (A7), interventions, eq. (6), `ogburn_identification` and its static and pooled forms |
| `IdCounterexamples.lean` | `degree_pooled_counterexample`, `pooled_counterexample`, `gFormula_ne_of_shared_latent` |
| `DoubleRobust.lean` | Eq. 5, double robustness, `printedClever_counterexample` |
| `TMLE.lean` | TMLE steps 3–5 |
| `Dependence.lean` | variance of sums, `ballDepGraph`, `var_sum_le_ball`, radius-four covariances |
| `Lemma1.lean` | cycle, telescoping counterexample, `not_tendsto_cdf_telescope`, `tendsto_cdf_depSum_of_var_floor` |
| `Assumptions.lean` | (A2b) and (A3b) printed and pairwise, subset-product counterexample |
| `RookCounterexample.lean` | Theorem 1: the rook's graph with leaves |
| `VarianceCounterexamples.lean` | §3.4 rate, §3.5 plug-in variance, appendix pairs |
| `Witness.lean`, `WitnessApplied.lean` | non-vacuity witnesses |
| `Paper.lean` | the index, by the paper's numbering |

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.Ogburn.Paper` succeeds, with 30
  linter warnings in the folder.
- `scripts/axcheck.sh Ogburn`: 96 aliases, none failed, none vacuous, no missing witness.
- `tests/test_exact_ogburn.py`: 185 passed.
- The statement grades of new and changed aliases were written with the fixes and have not had a
  second independent reading.

## Statement grades

The grades of statements that are new or changed since the first back-translation were written by the
agent that wrote the Lean; a separate reader (2026-12-23) checked them and agreed with each.

```yaml
- alias: eq_1
  label: Eq. 1
  grade: matched
  back_translation: |
    Data: a graph G on units, types of errors and of values C, X. Functions f_C(k, e); f_X,i(c,
    e) for a whole vector c, with a proof that it depends on c only through units in N[i] (the
    unit and its alters); f_Y,i(x, c, e), real, with the same locality in x and c. f_C sees the
    unit only through k, meant to be K_i = |N[i]|.
    Definition; f_X and f_Y may vary with i.
- alias: eq_1_from_a6
  label: Eq. 1
  grade: side result
  back_translation: |
    Construction. From a model as in a6, the model of eq_1 with f_X,i(c,e) = f_X(K_i, s_C,i(c),
    e) and f_Y,i(x,c,e) = f_Y(K_i, s_X,i(x), s_C,i(c), e).
- alias: a6
  label: (A6)
  grade: matched
  back_translation: |
    Data: a graph G; types for errors, C, X, V, W common to all units. Functions f_C(k,e),
    f_X(k,w,e), f_Y(k,v,w,e) common to all units, with k meant to be K_i = |N[i]|; summaries
    s_C,i(c) in W and s_X,i(x) in V, each with a proof that it depends only on coordinates in
    N[i]. Definition.
- alias: a1
  label: (A1)
  grade: regularity
  back_translation: |
    Definition, on a finite probability space: E[f(eps_C) g(eps_X) h(eps_Y)] = E f(eps_C) E
    g(eps_X) E h(eps_Y) for all real functions f, g, h of the three whole vectors.
- alias: a1_block
  label: (A1)
  grade: side result
  back_translation: |
    If a law of ((eps_C, eps_X, ()), eps_Y) on finite spaces satisfies a1, then it is the
    product of the marginal law of (eps_C, eps_X, ()) and that of eps_Y.
- alias: a1_needed
  label: (A1)
  grade: side result
  back_translation: |
    One concrete example. eps_X, eps_Y in {0,1} with P = 1/2 on (0,0) and (1,1). One unit, no
    covariates, X = V = eps_X, Y = eps_Y (no treatment effect), intervention V* = 1.
    Then E[Y*] = 1/2, and sum_{v,w} P(V*=v,W=w) m(v,w) = 1, where m(v,w) = E[Y
    1{V=v,W=w}]/P(V=v,W=w).
- alias: a2a
  label: (A2a)
  grade: regularity
  back_translation: |
    Definition, for unit errors e_i on a finite probability space: E g(e_i) = E g(e_j) for all
    i, j and all real g. (A2a) is this for eps_X and for eps_Y.
- alias: a2a_homogeneous
  label: (A2a)
  grade: side result
  back_translation: |
    Finite unit set, finite E_Y, P_Y any law of eps_Y. If f_Y at K_i equals f_Y at K_j for all
    i, j and eps_Y is identically distributed, then E f_Y(K_i; v,w,eps_Y,i) = E f_Y(K_j;
    v,w,eps_Y,j) for all i, j, v, w.
- alias: a2bPrinted
  label: (A2b)
  grade: regularity
  back_translation: |
    Definition. For a graph G (symmetric, irreflexive neighbour sets N(i); closed neighbourhood
    N[i] = N(i) + {i}), a finite law and unit errors e_i: for all i, j with j not in N[i] such
    that there is
    EXACTLY ONE k with k in N[i] and j in N[k], E[g(e_i)h(e_j)] = E[g(e_i)] E[h(e_j)] for all
    real g, h.
- alias: a2b_printed_false
  label: (A2b)
  grade: counterexample
  back_translation: |
    For every n ≥ 0: take n+2 units with no ties, one fair coin b, and e_i = b for every i. Then
    (i) the unique-contact condition of a2bPrinted holds; (ii) the condition 'e_i independent of e_j
    whenever j not in B_2(i)' fails; (iii) Var((1/(n+2)) sum_i 1{b}) = 1/4.
- alias: a2bJoint
  label: (A2b)
  grade: repair
  back_translation: |
    Definition. For a graph G, a finite law and unit errors e_i: for all finite sets I, J of
    units with no j in J in B_2(i) for any i in I, the vectors (e_i)_{i in I} and (e_j)_{j in J}
    are independent (product of expectations for all real functions).
- alias: a2bPairwise
  label: (A2b)
  grade: weaker
  back_translation: |
    Definition. For all i, j with j outside B_2(i) (the set within two hops of i, which includes i):
    e_i and e_j are independent (product of expectations for all real g, h). Pairwise only.
- alias: a2b_joint_pairwise
  label: (A2b)
  grade: side result
  back_translation: |
    a2bJoint implies a2bPairwise, for any graph, finite law and errors.
- alias: a2b_ball_two
  label: (A2b)
  grade: side result
  back_translation: |
    For any graph and units i, j: j in B_2(i) iff there is k with k in N[i] and j in N[k].
    (B_0(i) = {i}, B_{r+1}(i) = union of N[u] over u in B_r(i).)
- alias: a2b_pairwise_false
  label: (A2b)
  grade: side result
  back_translation: |
    For every natural k: units are the nonempty subsets S of {1..k} (2^k - 1 units), with no ties;
    xi_1..xi_k are i.i.d. fair signs; eps_S = prod_{i in S} xi_i. Then (i) eps_S and eps_T are
    independent
    whenever T is outside B_2(S) (i.e. T != S); (ii) E[g(eps_S)] = (g(1)+g(-1))/2 for all S, g;
    (iii) |eps_S| ≤ 1; (iv) E[sum_S eps_S] = 0; (v) E[(sum_S eps_S)^2] = 2^k - 1.
- alias: a2b_pairwise_not_clt
  label: (A2b)
  grade: side result
  back_translation: |
    In the subset-product family above (k signs, 2^k - 1 units), it is false that for every real s,
    P( T_k / sqrt(E[T_k^2]) ≤ s ) → Phi(s) as k → infinity, where T_k = sum_S eps_S and Phi
    is the
    standard normal CDF.
- alias: a3a
  label: (A3a)
  grade: regularity
  back_translation: |
    Definition, for unit errors e_i on a finite probability space: E g(e_i) = E g(e_j) for all
    i, j and all real g. (A3a) is this for eps_C.
- alias: a3bJoint
  label: (A3b)
  grade: repair
  back_translation: |
    Definition. For a graph G, a finite law and unit errors e_i: for all finite sets I, J of
    units with no j in J in B_2(i) for any i in I, the vectors (e_i)_{i in I} and (e_j)_{j in J}
    are independent (product of expectations for all real functions).
- alias: a3b_printed_false
  label: (A3b)
  grade: counterexample
  back_translation: |
    For every n ≥ 0: take n+2 units with no ties, one fair coin b, and e_i = b for every i. Then
    (i) the unique-contact condition of a2bPrinted holds; (ii) the condition 'e_i independent of e_j
    whenever j not in B_2(i)' fails; (iii) Var((1/(n+2)) sum_i 1{b}) = 1/4.
- alias: a3b_radius_four
  label: (A3b)
  grade: side result
  back_translation: |
    Graph G, finite law, errors e satisfying a3bJoint; U_i(e) depends only on e_k for k in N[i].
    If j is not in B_4(i), then Cov(U_i(e), U_j(e)) = 0.
- alias: a3b_radius
  label: (A3b)
  grade: side result
  back_translation: |
    In the same path/latent example, with W_i = sum_{l in N[i]} C_l: unit 4 is not in B_2(0), and
    Cov(W_0, W_4) = 1/4.
- alias: a3b_joint_example
  label: (A3b)
  grade: side result
  back_translation: |
    One concrete example. Units on the path 0-1-2-3-4; eps_0..eps_4 i.i.d. fair bits;
    C_j = eps_{t(j)} with t = (0,1,2,1,4), so C_3 = C_1. For any two sets of units I, J such that no
    j in J is within two hops of any i in I, the vectors (C_i)_{i in I} and (C_j)_{j in J} are
    independent.
- alias: a3b_pairwise_not_clt
  label: (A3b)
  grade: side result
  back_translation: |
    In the subset-product family above (k signs, 2^k - 1 units), it is false that for every real s,
    P( T_k / sqrt(E[T_k^2]) ≤ s ) → Phi(s) as k → infinity, where T_k = sum_S eps_S and Phi
    is the
    standard normal CDF.
- alias: a4
  label: (A4)
  grade: regularity
  back_translation: |
    Definition, on a finite probability space with unit errors e_i and a conditioning variable
    Z: for each value z with P(Z=z) != 0, E[g(e_i) | Z=z] does not depend on i for any real g,
    and E[prod_i g_i(e_i) | Z=z] = prod_i E[g_i(e_i) | Z=z]. (A4) is this for (eps_X, Z = C) and
    (eps_Y, Z = (C,X)).
- alias: a4_dep_graph
  label: (A4)
  grade: side result
  back_translation: |
    Construction (a definition with proof obligations). Graph G on a finite unit set;
    independent (not
    necessarily identically distributed) node variables omega_i on finite spaces, one per unit;
    radius r;
    real U_i(omega) depending only on omega_k for k in B_r(i). Then the relation i ~ j iff j in
    B_{2r}(i) is a
    dependency graph for (U_i): reflexive, symmetric, and for any finite sets A, B with no a ~ b
    across
    them, (U_a)_{a in A} and (U_b)_{b in B} are independent.
- alias: a5
  label: (A5)
  grade: regularity
  back_translation: |
    Definition, on a finite probability space: the unit errors e_i are identically distributed
    and E[prod_i g_i(e_i)] = prod_i E g_i(e_i) for all real g_i.
- alias: a5_dep_graph
  label: (A5)
  grade: side result
  back_translation: |
    Construction (a definition with proof obligations). Graph G on a finite unit set;
    independent (not
    necessarily identically distributed) node variables omega_i on finite spaces, one per unit;
    radius r;
    real U_i(omega) depending only on omega_k for k in B_r(i). Then the relation i ~ j iff j in
    B_{2r}(i) is a
    dependency graph for (U_i): reflexive, symmetric, and for any finite sets A, B with no a ~ b
    across
    them, (U_a)_{a in A} and (U_b)_{b in B} are independent.
- alias: a5_nbhd
  label: (A5)
  grade: side result
  back_translation: |
    In the construction above, the dependency neighbourhood {j : i ~ j} of unit i equals B_{2r}(i).
- alias: a7
  label: (A7)
  grade: regularity
  back_translation: |
    Definition, on a finite probability space: for all i, v, w, if P(W_i=w) != 0 and P(V*_i=v)
    != 0 then P(V_i=v, W_i=w) != 0. The range of V* is read unit by unit, as its support.
- alias: a7_support
  label: (A7)
  grade: side result
  back_translation: |
    If a7 holds, then for all i, v, w: P(V*_i=v, W_i=w) != 0 implies P(V_i=v, W_i=w) != 0.
- alias: eq_2
  label: Eq. 2
  grade: repair
  back_translation: |
    Finite unit set, finite error spaces, finite randomization space, finite V and W, a network
    model as in a6. P is a law of (a, eps_Y), a = (eps_C, eps_X, zeta), with P = P_A x P_Y. An
    intervention is any function V*_i = phi_i(a). h_i(v,w) = P(V_i=v, W_i=w), h*_i(v,w) =
    P(V*_i=v, W_i=w), Y*_i = f_Y(V*_i, W_i, eps_Y,i) with f_Y at degree K_i.
    m_i(v,w) = E[Y_i 1{V_i=v,W_i=w}]/h_i(v,w). Fixed x*, V*_i = s_X,i(x*). If P(W_i=w) != 0
    implies h_i(s_X,i(x*),w) != 0 for all i, w, then E[(1/n) sum_i Y*_i] = (1/n) sum_i
    E[m_i(s_X,i(x*), W_i)].
- alias: eq_2_pooled
  label: Eq. 2
  grade: repair
  back_translation: |
    Finite unit set, finite error spaces, finite randomization space, finite V and W, a network
    model as in a6. P is a law of (a, eps_Y), a = (eps_C, eps_X, zeta), with P = P_A x P_Y. An
    intervention is any function V*_i = phi_i(a). h_i(v,w) = P(V_i=v, W_i=w), h*_i(v,w) =
    P(V*_i=v, W_i=w), Y*_i = f_Y(V*_i, W_i, eps_Y,i) with f_Y at degree K_i.
    m = qbar/hbar, the regression in the pooled sample. If mu_i(v,w) = E[f_Y at K_i
    (v,w,eps_Y,i)] is the same for every i, and P(W_i=w) != 0 implies hbar(s_X,i(x*),w) != 0,
    then E[(1/n) sum_i Y*_i] = (1/n) sum_i E[m(s_X,i(x*), W_i)].
- alias: eq_2_false
  label: Eq. 2
  grade: counterexample
  back_translation: |
    Three units, 0 and 1 tied, 2 without ties (K = 2, 2, 1). No covariates; V_i = X_i. Units
    with K = 2: X a fair coin, Y = 3X. Unit with K = 1: X = 1 always, Y = X. All errors
    independent. Under treat-everyone: the law is a product of the pre-outcome and outcome
    blocks; positivity (a7) holds; E[(1/3) sum Y*_i] = 7/3; and sum_{v,w} hbar*(v,w) m(v,w) with
    the pooled regression m equals 2.
- alias: eq_3
  label: Eq. 3
  grade: repair
  back_translation: |
    Finite laws with P = P_A x P_Y on Omega_A x Omega_Y; finite unit set, finite V, W. Arbitrary
    V_i, V*_i, W_i functions of a, outcome functions F_i(v,w,b); Y_i = F_i(V_i,W_i,b), Y*_i =
    F_i(V*_i,W_i,b);
    h_i, h*_i, m_i as above.
    If h*_i(v,w) != 0 implies h_i(v,w) != 0 for all i, v, w, then
    E[(1/n) sum_i Y*_i] = (1/n) sum_i sum_{v,w} h*_i(v,w) m_i(v,w).
- alias: eq_3_unit
  label: Eq. 3
  grade: side result
  back_translation: |
    Finite laws with P = P_A x P_Y on Omega_A x Omega_Y; finite unit set, finite V, W. Arbitrary
    V_i, V*_i, W_i functions of a, outcome functions F_i(v,w,b); Y_i = F_i(V_i,W_i,b), Y*_i =
    F_i(V*_i,W_i,b);
    h_i, h*_i, m_i as above.
    For one unit i with h*_i != 0 => h_i != 0 on all cells: E[Y*_i] = sum_{v,w} h*_i(v,w) m_i(v,w).
- alias: eq_3_sem
  label: Eq. 3
  grade: repair
  back_translation: |
    Finite unit set, finite error spaces, finite randomization space, finite V and W, a network
    model as in a6. P is a law of (a, eps_Y), a = (eps_C, eps_X, zeta), with P = P_A x P_Y. An
    intervention is any function V*_i = phi_i(a). h_i(v,w) = P(V_i=v, W_i=w), h*_i(v,w) =
    P(V*_i=v, W_i=w), Y*_i = f_Y(V*_i, W_i, eps_Y,i) with f_Y at degree K_i.
    m_i(v,w) = E[Y_i 1{V_i=v,W_i=w}]/h_i(v,w). If h*_i(v,w) != 0 implies h_i(v,w) != 0, then
    E[(1/n) sum_i Y*_i] = (1/n) sum_i sum_{v,w} h*_i(v,w) m_i(v,w).
- alias: eq_3_pooled
  label: Eq. 3
  grade: repair
  back_translation: |
    Finite laws with P = P_A x P_Y on Omega_A x Omega_Y; finite unit set, finite V, W. Arbitrary
    V_i, V*_i, W_i functions of a, outcome functions F_i(v,w,b); Y_i = F_i(V_i,W_i,b), Y*_i =
    F_i(V*_i,W_i,b);
    h_i, h*_i, m_i as above.
    Let mu_i(v,w) = E_{P_Y}[F_i(v,w,b)], hbar = (1/n) sum_i h_i, qbar = (1/n) sum_i E[Y_i
    1{V_i=v,W_i=w}],
    m = qbar/hbar (0 if hbar = 0). If mu_i = mu_j for all i, j, v, w, and h*_i(v,w) != 0 implies
    hbar(v,w) != 0, then E[(1/n) sum_i Y*_i] = sum_{v,w} hbar*(v,w) m(v,w), hbar* = (1/n) sum_i
    h*_i.
- alias: eq_3_mreg
  label: Eq. 3
  grade: side result
  back_translation: |
    Finite laws with P = P_A x P_Y on Omega_A x Omega_Y; finite unit set, finite V, W. Arbitrary
    V_i, V*_i, W_i functions of a, outcome functions F_i(v,w,b); Y_i = F_i(V_i,W_i,b), Y*_i =
    F_i(V*_i,W_i,b);
    h_i, h*_i, m_i as above.
    If mu_i(v,w) = mu_j(v,w) for all i, j, v, w, then for every i, v, w with h_i(v,w) != 0:
    m_i(v,w) = m(v,w) (pooled regression).
- alias: eq_3_false
  label: Eq. 3
  grade: counterexample
  back_translation: |
    Three units, 0 and 1 tied, 2 without ties (K = 2, 2, 1). No covariates; V_i = X_i. Units
    with K = 2: X a fair coin, Y = 3X. Unit with K = 1: X = 1 always, Y = X. All errors
    independent. Under treat-everyone: the law is a product of the pre-outcome and outcome
    blocks; positivity (a7) holds; E[(1/3) sum Y*_i] = 7/3; and sum_{v,w} hbar*(v,w) m(v,w) with
    the pooled regression m equals 2.
- alias: eq_3_false_two_units
  label: Eq. 3
  grade: side result
  back_translation: |
    One concrete example. Two units; one fair coin a; no covariates; unit 0 has V = 1 always,
    unit 1 has
    V = a; intervention V* = 1 for both; Y_0 = V_0, Y_1 = 3 V_1 (no outcome noise).
    Then E[(Y*_0+Y*_1)/2] = 2 while sum_{v,w} hbar*(v,w) m(v,w) with the pooled regression m
    equals 5/3.
- alias: eq_3_unit_ok
  label: Eq. 3
  grade: side result
  back_translation: |
    One concrete example. Two units; one fair coin a; no covariates; unit 0 has V = 1 always,
    unit 1 has
    V = a; intervention V* = 1 for both; Y_0 = V_0, Y_1 = 3 V_1 (no outcome noise).
    Then (1/2) sum_i sum_{v,w} h*_i(v,w) m_i(v,w) = 2 (unit-specific regressions).
- alias: eq_5
  label: Eq. 5
  grade: side result
  back_translation: |
    Any finite law, finite nonempty unit set, arbitrary real Y_i and V_i, V*_i, W_i (no
    structural model).
    For any functions m'(v,w), H(v,w) and number psi, let
    D = (1/n) sum_i [ m'(V*_i,W_i) - psi + H(V_i,W_i) (Y_i - m'(V_i,W_i)) ].
    Then E[D] = sum_{v,w} hbar*(v,w) m'(v,w) - psi + sum_{v,w} H(v,w) ( qbar(v,w) - hbar(v,w)
    m'(v,w) ).
- alias: eq_5_dr_h
  label: Eq. 5
  grade: weaker
  back_translation: |
    Same setting. If hbar*(v,w) != 0 implies hbar(v,w) != 0, then for every m':
    E[D(m', H = hbar*/hbar, psi_pool)] = 0, where psi_pool = sum_{v,w} hbar*(v,w) m(v,w), m =
    qbar/hbar,
    and hbar, hbar* are the true probabilities.
- alias: eq_5_dr_m
  label: Eq. 5
  grade: weaker
  back_translation: |
    Same setting. For every weight function H: E[D(m, H, psi_pool)] = 0 with m = qbar/hbar the true
    pooled regression.
- alias: eq_5_causal
  label: Eq. 5
  grade: side result
  back_translation: |
    Finite laws with P = P_A x P_Y on Omega_A x Omega_Y; finite unit set, finite V, W. Arbitrary
    V_i, V*_i, W_i functions of a, outcome functions F_i(v,w,b); Y_i = F_i(V_i,W_i,b), Y*_i =
    F_i(V*_i,W_i,b);
    h_i, h*_i, m_i as above.
    With homogeneity (mu_i = mu_j) and pooled positivity (h*_i != 0 => hbar != 0):
    psi_pool = E[(1/n) sum_i Y*_i].
- alias: tmleStep1Printed
  label: §3.3, TMLE step 1
  grade: regularity
  back_translation: |
    Definition. H_i(omega) = hbar*(V*_i, W_i) / hbar(V_i, W_i) (numerator at the intervened summary,
    denominator at the observed one); 0 if the denominator is 0.
- alias: tmle_step_1_false
  label: §3.3, TMLE step 1
  grade: counterexample
  back_translation: |
    One concrete example. One unit, V a fair coin, V* = 1, no covariates, Y = 1{V=1}, working
    regression
    m' = 1. Then psi_pool = 1; E[D] with H = hbar*(V,W)/hbar(V,W) equals 0; and E[D] with the weight
    H_i = hbar*(V*_i,W_i)/hbar(V_i,W_i) equals -1.
- alias: tmle_step_1
  label: §3.3, TMLE step 1
  grade: repair
  back_translation: |
    Definition. H(v,w) = hbar*(v,w) / hbar(v,w), with 0 when hbar(v,w) = 0.
- alias: tmle_steps_unique
  label: §3.3, TMLE steps 3–5
  grade: side result
  back_translation: |
    Finite index set; real weights H_i, outcomes Y_i (arbitrary reals), offsets l_i; sigma the
    logistic
    function; score S(e) = sum_i H_i (Y_i - sigma(l_i + e)).
    If H_i ≥ 0, sum H_i Y_i > 0 and sum H_i (1 - Y_i) > 0, then S(e) = 0 has exactly one real root.
- alias: tmle_steps_max
  label: §3.3, TMLE steps 3–5
  grade: side result
  back_translation: |
    Finite index set; real weights H_i, outcomes Y_i (arbitrary reals), offsets l_i; sigma the
    logistic
    function; score S(e) = sum_i H_i (Y_i - sigma(l_i + e)).
    L(e) = sum_i H_i [Y_i (l_i+e) - log(1 + exp(l_i+e))]. If H_i ≥ 0, some H_i > 0, and S(e0) =
    0, then
    L(e) < L(e0) for every e != e0.
- alias: tmle_steps_eif
  label: §3.3, TMLE steps 3–5
  grade: weaker
  back_translation: |
    Finite index set; real weights H_i, outcomes Y_i (arbitrary reals), offsets l_i; sigma the
    logistic
    function; score S(e) = sum_i H_i (Y_i - sigma(l_i + e)).
    For any second offset vector l*_i and any root e of S, with psi = (1/n) sum_i sigma(l*_i + e):
    (1/n) sum_i [ sigma(l*_i + e) - psi + H_i (Y_i - sigma(l_i + e)) ] = 0.
- alias: tmle_steps_one_step
  label: §3.3, TMLE steps 3–5
  grade: side result
  back_translation: |
    Finite index set; real weights H_i, outcomes Y_i (arbitrary reals), offsets l_i; sigma the
    logistic
    function; score S(e) = sum_i H_i (Y_i - sigma(l_i + e)).
    If H_i ≥ 0, some H_i > 0 and S(e) = 0, then for every d: the score computed with offsets
    l_i + e,
    evaluated at d, is zero iff d = 0.
- alias: theorem_1_false
  label: Theorem 1
  grade: counterexample
  back_translation: |
    For D ≥ 1: units are the D^2 squares of a D x D board and D leaves per square; two squares
    are tied when they share a row or column, a square is tied to its leaves. n = D^2 + D^3. K =
    max K_i, with K_i counting the unit. eps_C,i is one fair bit U for all squares and an own
    fair bit for each leaf; eps_X i.i.d. fair bits; eps_Y i.i.d. pairs of fair bits (a,b); the
    three blocks are independent. C = eps_C, X = V = eps_X, W_i = 1 if some alter (not i) has
    C_j = 1, Y_i = 1{a or b} if W_i = 1 and 1{a and b} if W_i = 0. Intervention: treat everyone.
    psihat = (1/n) sum_i [m(V*_i,W_i) + (hbar*/hbar)(V_i,W_i)(Y_i - m(V_i,W_i))] with the true
    pooled m, hbar*, hbar, and psi_n = E[(1/n) sum_i Y*_i].
    For D = d+1: (i) for every d, a1, a2a for eps_C, eps_X and eps_Y, the printed a2b and the
    joint a2b for all three, and a7 hold; (ii) K^2/n → 0; (iii) P(|psihat - psi_n| < 1/8) → 0;
    (iv) for every C_d ≥ n/K^2 and every v ≥ 0, it is false that P(sqrt(C_d)(psihat - psi_n)
    ≤ s) → the N(0,v) distribution function at s for every s != 0.
    The fitted fluctuation of the TMLE is not in the statement.
- alias: theorem_1_no_limit
  label: Theorem 1
  grade: counterexample
  back_translation: |
    In the same example, for every C_d ≥ n/K^2 and every probability measure mu on the line, it
    is false that P(sqrt(C_d)(psihat - psi_n) ≤ s) → mu((-inf, s]) for every s != 0.
- alias: theorem_1_far
  label: Theorem 1
  grade: side result
  back_translation: |
    In the same example, for D ≥ 15: P(|psihat - psi_n| < 1/8) ≤ 192/n.
- alias: theorem_1_conditions
  label: Theorem 1
  grade: side result
  back_translation: |
    In the same example, for every D: a1; identical distribution, printed and joint (A2b)/(A3b)
    for each of eps_C, eps_X, eps_Y; and a7 for treat-everyone.
- alias: rate_equal_degree_false
  label: '§3.4: rate of convergence'
  grade: counterexample
  back_translation: |
    For k ≥ 0, K = k+1: K^2 disjoint cliques of K units (n = K^3), Ybar the mean of n i.i.d.
    fair bits. (i) every K_i = K; (ii) K^2/n → 0; (iii) (n/K^2) Var(Ybar) → 0; (iv) n
    Var(Ybar) = 1/4 for every k.
- alias: rate_lower
  label: '§3.4: rate of convergence'
  grade: side result
  back_translation: |
    Finite graph with all degrees ≤ Delta; independent node variables; U_i depending only on
    B_r(i) with
    |U_i| ≤ B everywhere. Then Var(sum_i U_i) ≤ B^2 n (Delta+1)^{2r}.
- alias: rate_var
  label: '§3.4: rate of convergence'
  grade: side result
  back_translation: |
    Finite graph, independent node variables, U_i depending only on B_r(i). Then
    Var(sum_i U_i) = sum_i sum_{j in B_{2r}(i)} Cov(U_i, U_j).
- alias: rate_upper
  label: '§3.4: rate of convergence'
  grade: side result
  back_translation: |
    For every n ≥ 0: on n+3 i.i.d. fair signs xi_k indexed cyclically, with
    U_k = xi_k - xi_{k+1} + 1{k=0} xi_0, Var(sum_k U_k) = 1.
- alias: lemma_1_false
  label: Lemma 1
  grade: counterexample
  back_translation: |
    For the family above on the cycle with n+3 units: it is false that for every real s,
    P( sum U_k / sqrt(E[(sum U_k)^2]) ≤ s ) → Phi(s) as n → infinity.
    The bound, mean zero, and dependency graph with neighbourhoods B_2(k) are proved separately
    (abs_telescopeU_le, E_telescopeU, telescopeDep).
- alias: lemma_1_false_finite
  label: Lemma 1
  grade: side result
  back_translation: |
    For every n: sum_k U_k = xi_0 pointwise; Var(sum_k U_k) = 1; and
    P( sum U_k / sqrt(Var) ≤ -1/2 ) = 1/2.
- alias: lemma_1
  label: Lemma 1
  grade: repair
  back_translation: |
    For each n: a probability space, a finite index set I_n, real variables U_{n,i}, and a
    dependency graph
    (reflexive, symmetric, measurable variables, set-level independence across non-adjacent
    sets) whose closed
    neighbourhoods have at most m_n members. Suppose |U_{n,i}| ≤ M for one M ≥ 0, E[U_{n,i}] =
    0, |I_n| > 0,
    there is c > 0 with c |I_n| ≤ E[(sum_i U_{n,i})^2] for all n, and m_n^4 / |I_n| → 0. Then
    for every real s,
    P( sum_i U_{n,i} / sqrt(E[(sum U)^2]) ≤ s ) → Phi(s).
- alias: lemma_1_nbhd
  label: Lemma 1, dependency-neighbourhood size
  grade: matched
  back_translation: |
    In a finite graph with all degrees ≤ Delta, |B_r(i)| ≤ (Delta+1)^r for every r and i.
- alias: lemma_2
  label: Lemma 2
  grade: repair
  back_translation: |
    For each n: a probability space, a finite index set I_n, real variables U_{n,i}, and a
    dependency graph
    (reflexive, symmetric, measurable variables, set-level independence across non-adjacent
    sets) whose closed
    neighbourhoods have at most m_n members. Suppose |U_{n,i}| ≤ M for one M ≥ 0, E[U_{n,i}] =
    0, |I_n| > 0,
    there is c > 0 with c |I_n| ≤ E[(sum_i U_{n,i})^2] for all n, and m_n^4 / |I_n| → 0. Then
    for every real s,
    P( sum_i U_{n,i} / sqrt(E[(sum U)^2]) ≤ s ) → Phi(s).
- alias: lemma_2_false
  label: Lemma 2
  grade: counterexample
  back_translation: |
    For the family above on the cycle with n+3 units: it is false that for every real s,
    P( sum U_k / sqrt(E[(sum U_k)^2]) ≤ s ) → Phi(s) as n → infinity.
    The bound, mean zero, and dependency graph are proved in separate lemmas; the cycle is
    regular, a case of K_i ≤ K_max.
- alias: plug_in_false
  label: '§3.5: plug-in variance'
  grade: counterexample
  back_translation: |
    For N ≥ 1: 2N units without ties and N tied pairs, n = 4N; everyone treated in the data and
    under the intervention; W_i = 1{K_i = 2}; Y_i = (3/4) W_i + eps_i/4 with eps i.i.d. fair
    bits. For any function m': psihat solves D_n = 0 with weight 1 (so psihat = Ybar), fhat_i =
    m'(V*_i,W_i) - psihat + Y_i - m'(V_i,W_i), Vhat = (1/n^2) sum_i sum_{j in B_2(i)} fhat_i
    fhat_j. Then n Var(psihat) = 1/64, and n Vhat ≥ 1/12 at every value of the data.
- alias: app_var_false
  label: 'Appendix: variance estimation'
  grade: counterexample
  back_translation: |
    Path 0-1-2-3-4; C_j = eps_{t(j)} with t = (0,1,2,1,4), eps i.i.d. fair bits; W_i = sum_{l in
    N[i]} C_l. Var(sum_i W_i) = 53/4 and sum_i sum_{j in B_2(i)} Cov(W_i, W_j) = 47/4.
- alias: app_var_four
  label: 'Appendix: variance estimation'
  grade: repair
  back_translation: |
    Graph on a finite unit set, finite law, errors e satisfying a3bJoint; U_i(e) depends only on
    e_k for k in N[i]. Then Var(sum_i U_i) = sum_i sum_{j in B_4(i)} Cov(U_i, U_j).
- alias: app_var
  label: 'Appendix: variance estimation'
  grade: weaker
  back_translation: |
    Finite graph, independent node variables, U_i depending only on B_r(i). Then
    Var(sum_i U_i) = sum_i sum_{j in B_{2r}(i)} Cov(U_i, U_j).
- alias: app_var_law
  label: 'Appendix: variance estimation'
  grade: side result
  back_translation: |
    The covariates C_j of the path example satisfy a3bJoint on the path.
- alias: app_var_radius
  label: 'Appendix: variance estimation'
  grade: side result
  back_translation: |
    Path 0-1-2-3-4, C_0..C_4 i.i.d. fair bits, f_i(C) = sum_{k in N[i]} sum_{l in N[k]} C_l / 3.
    Then unit 4 is not in B_2(0) and Cov(f_0, f_4) = 1/36.
- alias: app_var_latent
  label: 'Appendix: variance estimation'
  grade: side result
  back_translation: |
    In the same path/latent example, with W_i = sum_{l in N[i]} C_l: unit 4 is not in B_2(0), and
    Cov(W_0, W_4) = 1/4.
- alias: eq6
  label: Eq. 6
  grade: matched
  back_translation: |
    Definition. Given s*_C,X,j(c) in W and s*_X,i(x) in V (arbitrary functions of the whole
    vectors): X*_j = f_X(K_j, s*_C,X,j(C), eps_X,j), V*_i = s*_X,i(X*). The outcome is Y*_i =
    f_Y(K_i, V*_i, W_i, eps_Y,i), defined elsewhere.
- alias: eq6Treatments
  label: Eq. 6
  grade: side result
  back_translation: |
    Definition of X*_j = f_X(K_j, s*_C,X,j(C), eps_X,j).
- alias: sec_4_1
  label: §4.1
  grade: repair
  back_translation: |
    Finite unit set, finite error spaces, finite randomization space, finite V and W, a network
    model as in a6. P is a law of (a, eps_Y), a = (eps_C, eps_X, zeta), with P = P_A x P_Y. An
    intervention is any function V*_i = phi_i(a). h_i(v,w) = P(V_i=v, W_i=w), h*_i(v,w) =
    P(V*_i=v, W_i=w), Y*_i = f_Y(V*_i, W_i, eps_Y,i) with f_Y at degree K_i.
    m_i(v,w) = E[Y_i 1{V_i=v,W_i=w}]/h_i(v,w). If h*_i(v,w) != 0 implies h_i(v,w) != 0, then
    E[(1/n) sum_i Y*_i] = (1/n) sum_i sum_{v,w} h*_i(v,w) m_i(v,w).
- alias: sec_4_1_pooled
  label: §4.1
  grade: repair
  back_translation: |
    Finite unit set, finite error spaces, finite randomization space, finite V and W, a network
    model as in a6. P is a law of (a, eps_Y), a = (eps_C, eps_X, zeta), with P = P_A x P_Y. An
    intervention is any function V*_i = phi_i(a). h_i(v,w) = P(V_i=v, W_i=w), h*_i(v,w) =
    P(V*_i=v, W_i=w), Y*_i = f_Y(V*_i, W_i, eps_Y,i) with f_Y at degree K_i.
    m = qbar/hbar, the regression in the pooled sample. If mu_i(v,w) = E[f_Y at K_i
    (v,w,eps_Y,i)] is the same for every i, and h*_i(v,w) != 0 implies hbar(v,w) != 0, then
    E[(1/n) sum_i Y*_i] = (1/n) sum_i sum_{v,w} h*_i(v,w) m(v,w).
- alias: sec_4_1_false
  label: §4.1
  grade: counterexample
  back_translation: |
    Three units, 0 and 1 tied, 2 without ties (K = 2, 2, 1). No covariates; V_i = X_i. Units
    with K = 2: X a fair coin, Y = 3X. Unit with K = 1: X = 1 always, Y = X. All errors
    independent. Under treat-everyone: the law is a product of the pre-outcome and outcome
    blocks; positivity (a7) holds; E[(1/3) sum Y*_i] = 7/3; and sum_{v,w} hbar*(v,w) m(v,w) with
    the pooled regression m equals 2.
- alias: sec41Dynamic
  label: §4.1
  grade: side result
  back_translation: |
    Definition. Given d : C^iota → X^iota, the intervention V*_i = s_X,i(d(C)).
- alias: sec41Stochastic
  label: §4.1
  grade: side result
  back_translation: |
    Definition. Given r : C^iota x Z → X^iota, the intervention V*_i = s_X,i(r(C, zeta)).
- alias: sec43
  label: §4.3
  grade: matched
  back_translation: |
    Definition. Given g_i : (iota → X or 'absent') → V and a Boolean matrix A*, the intervention
    V*_i = g_i( j → X_j if A*_{ij}, else absent ), using the natural treatments X.
- alias: sec43Covariate
  label: §4.3
  grade: matched
  back_translation: |
    Definition. Given g_j : (iota → C or 'absent') → W and a Boolean matrix A*, eq6 with
    s*_C,X,j(c) = g_j(l → c_l if A*_{jl}, else absent) and s*_X = s_X.
- alias: sec43Random
  label: §4.3
  grade: matched
  back_translation: |
    Definition. Same with A* = A*(zeta) drawn through the randomization zeta.
```

## Proof sketches

```yaml
- label: "Eq. 1"
  sketch: |
    A definition, `NetworkModel`: covariate, treatment and outcome equations on a graph, the last
    two with proofs that they read only the unit and its alters. `NetSEM.toNetworkModel` checks
    that the summary form (A6) is a case, because its summaries have the same locality.
- label: "(A6)"
  sketch: |
    A definition, `NetSEM`: two summary maps per unit, each reading only the closed neighbourhood,
    with values in types common to all units, and equations common to all units apart from the
    degree. Finiteness of the two types is assumed by the theorems that use them.
- label: "(A1)"
  sketch: |
    `ErrorsIndep` factors expectations of products of functions of the three error vectors. Taking
    indicators of points shows that the joint law is the product of the law of the first two
    vectors and that of the outcome errors (`blockIndep_of_errorsIndep`).
    `gFormula_ne_of_shared_latent` shows the need for it: with one unit and the outcome error
    equal to the treatment error, the g-formula gives 1 while the counterfactual mean is 1/2.
- label: "(A2a)"
  sketch: |
    A definition, `IdentDistErr`: all units' errors have the same expectations of every function.
    Applied to the outcome equation at a fixed cell, it makes the outcome mean the same for units
    whose equation is the same (`homogeneous_of_identical`).
- label: "(A2b)"
  sketch: |
    The printed condition (exactly one mutual contact) holds vacuously on a graph with no ties, so
    one coin shared by all units satisfies it and the sample mean keeps variance 1/4.
    `mem_ball_two_iff` identifies the corrected quantifier with the two-tie ball. Pairwise
    independence is still too weak: the products of fair signs over nonempty subsets are pairwise
    independent, their sum is the product of (1 + sign) minus 1, and the standardized sum puts no
    mass below -1/2 once there are three signs, so it is not asymptotically normal
    (`pairwise_not_clt`). The repair `FarIndep` asks for independence of whole blocks of errors;
    it implies the pairwise form by taking single units.
- label: "(A3a)"
  sketch: |
    The same definition, `IdentDistErr`, for the covariate errors.
- label: "(A3b)"
  sketch: |
    The repair is `FarIndep` for the covariate errors. Two statistics that read closed
    neighbourhoods more than four ties apart read far blocks, so they are uncorrelated
    (`cov_eq_zero_of_farIndep`). Four ties is sharp: on the path of five units set the fourth
    covariate equal to the second and keep the rest i.i.d. fair bits. The neighbourhood sums at
    the two ends then have covariance 1/4 (`latent_radius_counterexample`). The printed quantifier
    and the pairwise form fail by the same examples as (A2b).
- label: "(A4)"
  sketch: |
    A definition, `IIDGiven`, through conditional means given each value of the conditioning
    variable that has positive probability. Separately, `ballDepGraph` shows that with independent
    node inputs, summands that read inputs within r ties have a dependency graph joining units
    within 2r ties, because far sets read disjoint blocks of inputs.
- label: "(A5)"
  sketch: |
    A definition, `IIDErrors`: identical marginals and factorization of products over units.
    `ballDepGraph` and `nbhd_ballDepGraph` give the dependency graph that independent covariate
    errors imply.
- label: "(A7)"
  sketch: |
    A definition, `Positivity`, unit by unit. By monotonicity a cell with positive probability
    under the intervention has a positive W-stratum and a positive value of V*, so the observed
    cell is positive too (`Positivity.support`), which is what the identification theorems use.
- label: "Eq. 2"
  sketch: |
    `ogburn_identification_static` applies the general identification theorem with every
    intervened summary constant. Cells with another value of v have zero intervention probability,
    so the double sum collapses to the mean of m_i at the fixed summary and the unit's W. The
    pooled version does the same with the common regression, given equal outcome means. The
    counterexample has two tied units with effect 3, treated by coins, and one unit without ties,
    always treated, with effect 1: the pooled regression at v = 1 is 2, while the counterfactual
    mean is 7/3.
- label: "Eq. 3"
  sketch: |
    Under (A1) the counterfactual mean is the sum over cells of the intervention's cell
    probability times the outcome-error mean (`E_Ycf`), and the observed moment is the observed
    cell probability times the same mean (`qJoint_Yobs`); positivity allows division
    (`gFormula_unit`), and averaging gives `gFormula`. With equal error means across units,
    `gFormula_pooled` replaces each regression by the pooled one and needs only pooled positivity.
    The three-unit example of eq. (2) shows the pooled formula failing without that.
- label: "Eq. 5"
  sketch: |
    `E_eif` computes the mean of the estimating function for any working regression, weight and
    centre as sums over cells of the unit-averaged probabilities and moments. Double robustness in
    h follows because the weight h*/h cancels the observed probabilities on the support, and in m
    because the pooled residual moment vanishes cell by cell. `psiPool_eq_causal` adds homogeneity
    to identify the centre with the causal mean. That the function is an influence function is not
    formalized.
- label: "§3.3, TMLE step 1"
  sketch: |
    The corrected weight `cleverPool` is the ratio of averaged densities at the observed summary.
    `printedClever_counterexample` takes one unit, a fair-coin treatment summary, intervention
    fixed at 1, outcome equal to the summary and working regression 1: the estimating function has
    mean 0 with the corrected weight and -1 with the printed numerator at the intervened summary.
- label: "§3.3, TMLE steps 3–5"
  sketch: |
    The score of the weighted intercept shift is continuous and strictly decreasing, with limits
    given by the weighted numbers of successes and failures, so the intermediate value theorem
    gives one root when both are positive (`tmle_exists_unique`). Monotonicity of the derivative
    shows the root maximizes the weighted log-likelihood. At the root the estimating equation is
    zero by cancellation (`tmle_solves_eif`), and a second fitting step returns a zero update
    (`tmle_one_step`). Double robustness and asymptotic normality of the estimator are not proved.
- label: "Theorem 1"
  sketch: |
    On a D by D board whose squares are tied along rows and columns, with D leaves on each square,
    give all squares one shared covariate bit and every leaf its own. Squares are within two ties
    of each other, so the joint form of (A3b) holds (`farIndep_of_idx`), and squares that are not
    tied have two mutual contacts, so the printed form holds too. Leaves see only their square, so
    all but a share 1/(D+1) of the units have W equal to the shared bit, and the average of m
    follows that bit instead of its mean (`rookAvg_near`). The remaining noise is a sum of
    independent terms, small by Chebyshev's inequality (`rookNoise_small`). So the estimator stays
    1/8 away from the estimand with probability tending to one, and an exploding scaling pushes
    all mass out of every bounded interval, which no limit law allows. The printed proof takes
    covariate components to be independent beyond two ties; here they are dependent at four.
- label: "§3.4: rate of convergence"
  sketch: |
    On K^2 cliques of K units every degree is K and K^2/n = 1/K. The mean of i.i.d. outcomes
    ignores the ties, so its variance is 1/(4n) (`Var_coinMean`), and the scaling n/K^2 sends it
    to zero. A case where the lower bound on the rate does hold is `var_sum_le_ball`: with
    independent node inputs only pairs within 2r ties have covariance, and `card_ball_le` bounds
    their number.
- label: "Lemma 1"
  sketch: |
    On a cycle, the differences of adjacent signs plus one extra sign at unit 0 telescope to a
    single sign, so the standardized sum is never normal (`not_tendsto_cdf_telescope`); the
    proof's step that the variance grows with the number of dependent pairs is the gap. The repair
    adds a variance floor c n, divides the summands by the standard deviation and applies
    `stein_cdf_clt_of_depGraph_growing`, whose two rate terms vanish when the fourth power of the
    neighbourhood size over n does.
- label: "Lemma 1, dependency-neighbourhood size"
  sketch: |
    `card_ball_le` is an induction on the radius: each step takes a union of closed
    neighbourhoods, each with at most (number of alters + 1) members. With the paper's degree K,
    which counts the unit itself, the two-tie ball has at most K squared members, as printed.
- label: "Lemma 2"
  sketch: |
    The corrected Lemma 1 bounds only the largest neighbourhood, so irregular graphs are covered
    directly and no tie-removal argument is needed. The paper's argument compares Stein sums while
    ignoring that removing a tie changes the variance used to standardize; the telescoping cycle
    refutes the stated conclusion.
- label: "§3.5: plug-in variance"
  sketch: |
    With everyone treated the weight is one and the fitted regression cancels, so the estimator is
    the sample mean and each estimated unit term is Y_i minus that mean. Isolated units have
    outcomes at most 1/4 and paired units at least 3/4, while the overall mean lies between. The
    square for an isolated unit and the squared sum for a pair are therefore bounded below, and
    minimizing over the overall mean gives n times the estimate at least 1/12. The variance itself
    is that of a mean of independent bits scaled by 1/4. The printed argument treats the unit
    terms as centred, but only their average has mean zero.
- label: "Appendix: variance estimation"
  sketch: |
    `var_sum_eq_ball_four`: under the joint form of (A3b), neighbourhood statistics more than four
    ties apart are uncorrelated, so the double sum of covariances reduces to pairs within four
    ties. `latent_pairs_counterexample` writes the five neighbourhood sums on the path as linear
    combinations of independent bits and adds up the covariances: 53/4 in all, 47/4 from pairs
    within two ties. With independent node errors radius two is exact (`var_sum_eq_ball`).
- label: "Eq. 6"
  sketch: |
    A definition, `NetSEM.summaryIntervention`: the treatments are recomputed from the model's own
    treatment equation and errors at a user-specified covariate summary (`NetSEM.Xstar`), then
    summarized by a user-specified function.
- label: "§4.1"
  sketch: |
    Dynamic and stochastic interventions are instances of `NetSEM.Intervention`, so identification
    is `ogburn_identification`, and with a common regression `ogburn_identification_pooled`. The
    three-unit static example shows that the common regression needs equal outcome means.
- label: "§4.3"
  sketch: |
    Definitions: `tieIntervention` and `randomTieIntervention` recompute the treatment summary
    under a new adjacency matrix, fixed or drawn through the intervention's randomness;
    `covTieIntervention` recomputes the covariate summary that the treatments respond to, as a
    case of eq. (6).
```
