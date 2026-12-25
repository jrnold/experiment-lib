# Proof check: Weinstein & Nevo, "Causal inference with misspecified network interference structure" (arXiv:2302.11322)

Lean: `ExperimentLib/Papers/WeinsteinNevo/` (namespace `ExperimentLib`), sorry-free,
standard axioms only. Built by the `ExperimentLib.Papers.WeinsteinNevo.+` glob in
`lakefile.toml`; `ExperimentLib.lean` does not import it. Python mirror:
`tests/test_exact_weinstein_nevo.py` (exact `Fraction` enumeration, and one floating-point coverage
computation; 523 passed, 18 skipped).

Source: the arXiv version of December 2025 (`CI_MNIT.tex`). The published version is Biometrics
82(1), ujag023 (doi:10.1093/biomtc/ujag023). It appeared with four invited discussions
(doi:10.1093/biomtc/ujag024, ujag025, ujag026, ujag027) and a rejoinder
(doi:10.1093/biomtc/ujag028). None of these was consulted. The published version or the
rejoinder may already address some of the findings below.

Read from: LaTeX source (`~/data/experiment-lib/papers/2302.11322/old/CI_MNIT.tex`). This backfill read
it on 2026-12-24. The original check names `CI_MNIT.tex` as its source; the date of that reading
and whether page images were also used are unrecorded.

## Summary

The paper's finite-sample core is sound. Theorem 1 (the bias bound for a misspecified network)
holds and is sharp, and it does not need positivity of either network. Corollary 1, the exact
bias of Web Appendix A, the variance of the NMR estimator, Proposition C.1 (the conservative
variance estimator) and Propositions A.1 and A.2 (uniqueness of the correct network) all hold.

The NMR estimator's unbiasedness (Theorem 2) needs one more hypothesis than the paper states.
The proof divides by the joint probability `p_i^{(𝒜)}(c)` that every network gives unit `i`
exposure `c`, but the theorem assumes only that each network separately satisfies positivity. A
three-unit example in Lean shows the gap is real, and joint positivity is both the natural repair
and necessary for unbiasedness at every outcome table. The gap closes by itself in one important
case: for the paper's threshold mapping (7) and a design that gives every assignment positive
probability, as in its simulations, positivity of each network implies joint positivity (Lean). The
theorem is stated for general mappings and known designs, where it is false. The same gap carries
over to Theorem 2(M) of Web Appendix E and to the asymptotic results.

The asymptotic theorems of Web Appendix D (consistency, CLT, confidence intervals) are false as
stated, with short counterexamples that satisfy every stated hypothesis in networks of the
paper's form (symmetric, no self-loops, exposure depending on neighbours' treatments). Theorem 3
has one real error (Assumption 5 is a signed sum, where the proof needs absolute values) and one
omitted standing condition (uniform overlap, which the proof's constant `κ₂` assumes). Theorem 4's
proof has a gap (it needs a variance lower bound and a genuine dependency graph). Theorems 3 and 4
hold under standard added conditions, proved in Lean (sufficient conditions, not shown to be
necessary).

Theorem 5 fails twice. It inherits Theorem 4's degenerate example (Lean, with the paper's own
variance estimator). It also fails independently of that: the proof says that positivity bounds
each term of `Var̂`, but the terms contain `1/p_ij`, which positivity does not bound. With matched
pairs, uniform overlap, a dependency graph of degree 1, and a variance floor, `Var̂` settles at
`7/9` of the variance and the nominal 95% interval covers about 0.916 in the limit (exact
computation in Python, limit by hand). This is finding 9 of the Aronow and Samii note, for the same
estimator. Lean proves only the last step of the proof, coverage given a `Var̂` that does not
undershoot; `ExperimentLib/Papers/AronowSamii/WaldInterval.lean` proves the concentration step for
the same estimator under a bound on `1/p_ij`.

Web Appendix B's Hájek bound is false as printed; the Hartley–Ross form of the bound holds.

## Paper outline

Statements are copied by line range from `old/CI_MNIT.tex` (v3), with comments dropped and leading
space trimmed; the paper's macros are left unexpanded (`\bA` is the bold adjacency matrix, `\bZ`
the assignment vector). Labels follow `Paper.lean`. The LaTeX prints `Assumption A.3` as
Assumption 3 and `Proposition C.1` as Proposition A.3; `Assumption 4` here is the paper's number.

```yaml
estimand: "tau(c_l, c_k) = mu(c_l) - mu(c_k), with mu(c) = n^{-1} sum_i Ytilde_i(c)"
settings:
  finite-population:
    random: "the treatment assignment vector Z only"
    fixed: "the n units, potential outcomes Y_i(z), exposure-level outcomes, networks and the exposure mapping"
    law: "a known design Pr(Z = z) on a finite treatment space"
    results: ["Theorem 1", "Web Appendix A effect bound", "Web Appendix A exact bias", "Corollary 1", "Theorem 2", "Web Appendix B Hájek bound", "Web Appendix C variance", "Proposition C.1", "Proposition A.1", "Proposition A.2", "Web Appendix E.1", "Theorem 2(M)"]
  growing-populations:
    random: "the treatment assignment vector Z_n for each n"
    fixed: "for each n, the outcomes and the M networks A_m(n), with M fixed and at least one network correct"
    law: "a sequence of finite populations with n tending to infinity"
    results: ["Theorem 3", "Theorem 4", "Theorem 5", "Concentration of the variance estimator", "Theorem 4 pairwise dependence", "Remark after Assumption 6", "Web Appendix E.1 consistency"]
  simulations-and-data:
    random: "treatments (and in simulations, networks and outcomes drawn once or per replication)"
    fixed: "the data analysis networks and outcomes"
    law: "Bernoulli(0.5) in the simulations; school and student randomization in the field experiment"
    results: ["§6, §7 and Web Appendix F"]
results:
  - label: "Setup"
    kind: "assumption"
    source: "own"
    statement: |
      Consider a population of $n$ units, indexed by $i=1,\dots,n$. Let $\bZ$ be the treatment assignment vector of the entire population and let $\mathcal{Z}$ denote the treatments' space which is assumed to be finite. Each unit has a function $Y_i: \mathcal{Z} \to \mathbb{R}$ denoting the \textit{potential outcomes}, that is,  $Y_i(\bz)$ is the outcome of $i$ when, possibly contrary to the fact, the population treatment is set to $\bz \in \mathcal{Z}$.
      In our framework,  $Y_i(\bz)$ are fixed, hence randomness arises solely from the assignment of $\bZ$.
      We represent the network by its symmetric $n \times n$ adjacency matrix $\bA$, with $A_{ij} = 1$ only if an edge exists between units $i$ and $j$, and by convention $A_{ii} = 0$.
      Let $\mathcal{N}_i(\bA)=\{j: A_{ij}=1\}$ be the set of \textit{neighbors} of unit $i$. Let $\mathscr{A} \subseteq \{0,1\}^{n\times n}$ denote the space of all undirected and unweighted networks of size $n$.
      We further assume that the treatments affect the outcomes only through values of an exposure mapping $f: \mathcal{Z} \times \mathscr{A} \to \mathcal{C} = \{c_1,\ldots, c_L\}$ which maps from the treatments and networks space into $L=\lvert \mathcal{C} \rvert$ different discrete exposure levels.
      We take the common neighborhood network interference assumption \citep{Forastiere2020, ogburn2022}, which states that interference occurs only between neighbors. Specifically, we assume that for any unit $i$ the values of $f$ depend only on the treatments assigned to its neighbors. Let $\bA_i$ be the $i$-th row of $\bA$.
      We denote the exposures by $f(\bz,\bA_i)$.
      Turning to the treatments' assignment, we assume that the experimental design $\Pr(\bZ = \bz)$ is known. Let $\mathbb{I}\{\cdot\}$ denote the indicator function. Define the probability that unit $i$ has exposure $c_\ell \in \mathcal{C}$ under $\bA \in \mathscr{A}$ by
      $p_i^{(\bA)}(c_\ell) = \mathbb{E}_{\bZ}[\mathbb{I}\{f(\bZ,\bA_i) = c_\ell \}]$.
      We assume there exists at least one network that satisfies Definition~\ref{defi:correct_spec_interference}.
    inherits: []
    depends_on: []
    readings:
      - choice: "Whether exposure may depend on the unit's own treatment"
        reading: "f(z, A_i) may depend on z_i as well as on neighbours' treatments"
        evidence: "Line 223 says f depends only on the treatments of the neighbors, but the mappings used (eq. (7), line 558, and the data analysis, line 633) multiply by z_i, and the proof of the threshold proposition takes z_i = 1 (line 821)"
  - label: "Estimands"
    kind: "definition"
    source: "own"
    statement: |
      To define causal effects under the above-described framework, we first define the mean potential outcomes $\mu(c_\ell) = \frac{1}{n}\sum_{i=1}^{n}\widetilde{Y}_i(c_\ell),\; c_\ell \in\mathcal{C}$.
      Causal effects are defined as the difference in the mean potential outcomes,
      $
      \tau(c_\ell, c_k) = \mu(c_\ell) - \mu(c_k).
      $
    inherits: ["Setup"]
    depends_on: []
    readings: []
  - label: "HT estimator (eq. 1)"
    kind: "definition"
    source: "own"
    statement: |
      \begin{equation}
      \label{eq:HT_estimator}
      \hat{\mu}_{\bA^{sp}}(c_\ell) = \frac{1}{n}\sum_{i=1}^{n}\frac{\mathbb{I}\{f(\bZ,\bA^{sp}_i)=c_\ell\}}{p_i^{(\bA^{sp})}(c_\ell)} Y_i.
      \end{equation}
    inherits: ["Setup"]
    depends_on: []
    readings: []
  - label: "Joint exposure probability (eq. 4)"
    kind: "definition"
    source: "own"
    statement: |
      \begin{equation}
      \label{eq:joint_exposure_prob}
      \begin{split}
      p_i^{(\bA, \bA')}(c_\ell, c_k)
      &=
      \mathbb{E}_{\bZ}\Big[\mathbb{I}\Big\{\big(f(\bZ,\bA_i)=c_\ell \big) \cap \big(f(\bZ,\bA'_i)=c_k\big)\Big\}\Big].
      \end{split}
      \end{equation}
    inherits: ["Setup"]
    depends_on: []
    readings: []
  - label: "Definition 1"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}[Positivity]
      \label{defi:positivity} We say that $\bA \in \mathscr{A}$ satisfies positivity if
      $p_i^{(\bA)}(c_\ell)>0$
      for all units $i=1,...,n$ and exposure values $c_\ell \in \mathcal{C}$.
      \end{definition}
    inherits: ["Setup"]
    depends_on: []
    readings: []
  - label: "Definition 2"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}[Correctly specified interference structure]
      \label{defi:correct_spec_interference}
      For an exposure mapping $f$, we say that the interference structure is correctly specified by $\bA \in \mathscr{A}$, if $\bA$ satisfies Definition~\ref{defi:positivity}, and for all $\bz \in \mathcal{Z}$,
      \begin{equation*}
      \text{if}\; f(\bz,\bA_i) = c_\ell,\; \text{then}\; Y_i(\bz) = \widetilde{Y}_i(c_\ell), \quad i = 1,\ldots,n.
      \end{equation*}
      \end{definition}
    inherits: ["Setup"]
    depends_on: ["Definition 1"]
    readings:
      - choice: "Which assignments the implication ranges over"
        reading: "All z in the treatment space Z, not only those with positive design probability"
        evidence: "The statement says for all z in Z (line 251)"
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[Consistency]
      \label{ass:consistency}
      The observed outcomes are generated from one of the potential outcomes by
      $
      Y_i = \sum_{j = 1}^{L}\mathbb{I}\{f(\bZ, \bA^{\ast}_i) = c_j\} \widetilde{Y}_i(c_j),\; i=1,\dots,n, \bA^\ast \in \mathscr{A}^\ast.
      $
    inherits: ["Setup"]
    depends_on: ["Definition 2"]
    readings: []
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[Bounded potential outcomes]
      \label{ass:bounded.po}
      There exists a constant $\kappa > 0$ such that $\big\lvert \widetilde{Y}_i(c_\ell) \big \rvert \leq \kappa$ for all $i=1,\ldots,n$ and $c_\ell \in \mathcal{C}$.
      \end{assumption}
    inherits: ["Setup"]
    depends_on: []
    readings: []
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
      \label{thm:ht_bias}
      Let $\bA^\ast$ be an arbitrarily chosen network from $\mathscr{A}^\ast$,
      and let $\bA^{sp} \in \mathscr{A}$ be a network  satisfying  Definition~\ref{defi:positivity}. Under Assumptions~\ref{ass:consistency}-\ref{ass:bounded.po}, for any $c_\ell \in \mathcal{C}$,
      \begin{equation*}\Big \lvert \mathbb{E}_{\bZ}\left[\hat{\mu}_{\bA^{sp}}(c_\ell)\right] - \mu(c_\ell) \Big \rvert
      \leq
      \frac{2\kappa}{n}
      \sum_{i=1}^{n}
      \Big[1 - p_i(c_\ell;\bA^\ast \mid c_\ell; \bA^{sp})\Big],
      \end{equation*}
      where $p_i(c_\ell; \bA^\ast \mid c_\ell; \bA^{sp}) = \frac{p_i^{(\bA^\ast, \bA^{sp})}(c_\ell, c_\ell)}{ p_i^{(\bA^{sp})}(c_\ell)}$ is the conditional probability that unit $i$ is exposed to $c_\ell$ under $\bA^\ast$ given it is exposed to $c_\ell$ under $\bA^{sp}$. Furthermore, this bound is sharp.
      \end{theorem}
    inherits: ["Setup", "Assumption 1", "Assumption 2"]
    depends_on: ["Definition 1", "HT estimator (eq. 1)", "Joint exposure probability (eq. 4)", "Estimands"]
    readings:
      - choice: "What sharp means"
        reading: "Some potential outcomes bounded by kappa attain the bound: Y_i(c_l) = -kappa and Y_i(c) = kappa otherwise, for the given design, A^sp and A*"
        evidence: "The proof constructs this data-generating process (lines 940-972)"
  - label: "Web Appendix A effect bound"
    kind: "result"
    source: "own"
    statement: |
      Consequently, by Theorem 1,
      \begin{equation*}
      \Big \lvert \mathbb{E}_{\bZ}\left[\hat{\tau}_{\bA^{sp}}(c_\ell,c_k)\right] - \tau(c_\ell, c_k) \Big \rvert \leq
      \frac{2\kappa}{n}
      \sum_{i=1}^{n}
      \{1 - p_i(c_\ell;\bA^\ast \mid c_\ell; \bA^{sp})\} +
      \{1 - p_i(c_k;\bA^\ast \mid c_k; \bA^{sp})\}
      \end{equation*}
    inherits: ["Setup", "Assumption 1", "Assumption 2"]
    depends_on: ["Theorem 1"]
    readings:
      - choice: "The second brace is printed outside the sum"
        reading: "(2 kappa / n) times the sum over i of both bracketed terms"
        evidence: "It follows from the triangle inequality and Theorem 1 applied to c_l and c_k (lines 981-990)"
  - label: "Web Appendix A exact bias"
    kind: "result"
    source: "own"
    statement: |
      In this subsection we derive the exact bias of $\hat{\tau}_{\bA^{sp}}(c_\ell,c_k)$. To that end, we can relax Assumption 2 of bounded potential outcomes. From the proof of Theorem 1 shown in the previous subsection
      \begin{equation*}
      \mathbb{E}_{\bZ}\left[\hat{\mu}_{\bA^{sp}}(c_k)\right]
      =
      \frac{1}{n}
      \sum_{i=1}^{n}
      \sum_{j=1}^{L}
      p_i(c_j;\bA^\ast \mid c_k; \bA^{sp})
      \widetilde{Y}_i(c_j),
      \end{equation*}
      \tau(c_\ell,c_k) +
      \frac{1}{n}\sum_{i=1}^{n}\sum_{j=1}^{L}\left[q_i(c_j; \bA^{\ast} \mid c_\ell; \bA^{sp}) - q_i(c_j; \bA^{\ast} \mid c_k; \bA^{sp})\right] \widetilde{Y}_i(c_j)
      \\ &=
      \tau(c_\ell,c_k) + B(c_\ell, c_k; \bA^{sp}),
      \end{split}
      \end{equation*}
      with
      $$B(c_\ell, c_k; \bA^{sp}) = \frac{1}{n}\sum_{i=1}^{n}\sum_{j=1}^{L}\Big[q_i(c_j; \bA^{\ast} \mid c_\ell; \bA^{sp}) - q_i(c_j; \bA^{\ast} \mid c_k; \bA^{sp})\Big] \widetilde{Y}_i(c_j),$$
      and where $q_i$ are defined by
      \begin{equation*}
      q_i(c_j; \bA^{\ast} \mid c_k; \bA^{sp}) =
      \begin{cases}
      p_i(c_j;\bA^\ast \mid c_k; \bA^{sp}) ,& j\neq k \\
      p_i(c_j;\bA^\ast \mid c_k; \bA^{sp})-1,& j= k
      \end{cases}
      \end{equation*}
      That is, that bias of $\hat{\tau}_{\bA^{sp}}$ is a weighted sum of all $L$ potential outcomes $\widetilde{Y}$ with weights that relates to the conditional probabilities $p_i(c_j;\bA^\ast \mid c_k; \bA^{sp})$.
      Moreover, as shown in Section 3, the sum $\sum_{j=1}^{L}\mathbb{I}\{f(\bZ,\bA^\ast_i)=c_j\}
      \widetilde{Y}_i(c_j)$ is equal for all $\bA^\ast \in \mathscr{A}^\ast$. Thus, the term
      $\mathbb{I}\{f(\bZ,\bA^{sp}_i)=c_k\}\sum_{j=1}^{L}\mathbb{I}\{f(\bZ,\bA^\ast_i)=c_j\}
      \widetilde{Y}_i(c_j)$ is also equal for all $\bA^\ast \in \mathscr{A}^\ast$, and by taking expectation w.r.t. $\bZ$ we obtain that $B(c_\ell, c_k; \bA^{sp})$ is equal for all $\bA^{\ast}\in\mathscr{A}^\ast$.
    inherits: ["Setup", "Assumption 1"]
    depends_on: ["Theorem 1", "HT estimator (eq. 1)"]
    readings:
      - choice: "Whether bounded outcomes are needed"
        reading: "Assumption 2 is not needed"
        evidence: "The subsection says it can be relaxed (line 1000)"
  - label: "Corollary 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{corollary}
      \label{corollary:unbiased_HT}
      Under the conditions stated in Theorem~\ref{thm:ht_bias}, if $\bA^{sp} \in \mathscr{A}^{\ast}$,
      $\mathbb{E}_{\bZ}\left[\hat{\mu}_{\bA^{sp}}(c_\ell)\right] =
      \mu(c_\ell)$ for all $c_\ell \in \mathcal{C}$.
      \end{corollary}
    inherits: ["Setup", "Assumption 1", "Assumption 2"]
    depends_on: ["Theorem 1", "Definition 2"]
    readings:
      - choice: "The conditions of Theorem 1 that are inherited"
        reading: "A^sp satisfies positivity and lies in the correct class"
        evidence: "The statement says under the conditions of Theorem 1 (line 430)"
  - label: "NMR estimator (eq. 5)"
    kind: "definition"
    source: "own"
    statement: |
      Assume that researchers observe a collection  $\mathcal{A} =\big\{\bA^1,\ldots\,\bA^M\big\}$ of $M$ networks.
      Define
      $
      I_i^{(\mathcal{A})}(\bZ,c_{\ell}) =\prod_{\bA \in \mathcal{A}}\mathbb{I}\{f(\bZ,\bA_i)=c_{\ell}\},
      $
      to be the indicator that equals one only if the exposure value equals $c_\ell$ under each of the networks in $\mathcal{A}$.
      Extending \eqref{eq:joint_exposure_prob}, we define the joint probability that unit $i$ has exposure value $c_\ell$ under \emph{all} $\bA \in \mathcal{A}$ by
      $
      p_i^{(\mathcal{A})}(c_\ell) =
      \mathbb{E}_{\bZ}\left[
      I_i^{(\mathcal{A})}(\bZ,c_\ell)
      \right]
      $.
      Our proposed modified HT estimator of $\mu(c_\ell)$ that simultaneously utilizes the $M$ different networks is
      \begin{equation}
      \label{eq:NMR_HT}
      \hat{\mu}_{\mathcal{A}}(c_\ell) =
      \frac{1}{n}\sum_{i=1}^{n}
      \frac{I_i^{(\mathcal{A})}(\bZ,c_{\ell})}{p_i^{(\mathcal{A})}(c_\ell)}Y_i.
      \end{equation}
      That is, $\hat{\mu}_{\mathcal{A}}(c_\ell)$ selects only units that has exposure value $c_\ell$ under \textit{all the networks in} $\mathcal{A}$ and weights them with the inverse of the joint probability $p_i^{(\mathcal{A})}(c_\ell)$.
      The estimator of $\tau(c_k, c_\ell)$ is the plug-in estimator
      $\hat{\tau}_{\mathcal{A}}(c_\ell,c_k) =
      \hat{\mu}_{\mathcal{A}}(c_\ell) - \hat{\mu}_{\mathcal{A}}(c_k)$.
    inherits: ["Setup"]
    depends_on: ["Joint exposure probability (eq. 4)"]
    readings: []
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
      \label{thm:unbiased_of_multiple_robust_HT}
      Let $\mathcal{A}$ be a collection of $M$ networks such that each of the networks satisfies Definition~\ref{defi:positivity}. Under Assumption~\ref{ass:consistency}, if $\mathcal{A} \cap \mathscr{A}^\ast \ne \emptyset$, then
      $
      \mathbb{E}_{\bZ}\Big[\hat{\mu}_{\mathcal{A}}(c_\ell)\Big] = \mu(c_\ell)
      $
      for all $c_\ell \in \mathcal{C}$.
      \end{theorem}
    inherits: ["Setup", "Assumption 1"]
    depends_on: ["Definition 1", "Definition 2", "NMR estimator (eq. 5)", "Estimands"]
    readings: []
  - label: "NMR Hajek estimator (eq. 6)"
    kind: "definition"
    source: "own"
    statement: |
      Similarly to $\hat{\mu}_{\mathcal{A}}$, we also propose the NMR Hajek estimator
      \begin{equation}
      \label{eq:NMR_hajek_esti}
      \hat{\mu}^{H}_{\mathcal{A}}(c_\ell) =
      \frac{1}{\widetilde{n}(\mathcal{A},c_\ell)}\sum_{i=1}^{n}
      \frac{I_i^{(\mathcal{A})}(\bZ,c_{\ell}) }{p_i^{(\mathcal{A})}(c_\ell)}Y_i,
      \end{equation}
      where $\widetilde{n}(\mathcal{A},c_\ell) \defeq \sum_{i=1}^{n}
      \frac{I_i^{(\mathcal{A})}(\bZ,c_{\ell}) }{p_i^{(\mathcal{A})}(c_\ell)}$.
    inherits: ["Setup"]
    depends_on: ["NMR estimator (eq. 5)"]
    readings: []
  - label: "Web Appendix B Hájek bound"
    kind: "result"
    source: "own"
    statement: |
      The Hajek estimator \eqref{eq:hajek_estimator} is biased even if $\bA^{sp}\in\mathscr{A}^\ast$, but the bias can be bounded (Web Appendix~B).
      let $\mathcal{A}=\{\bA^1,\dots,\bA^M\}$ be the collection of $M$ networks. Assume that $\bA^j \in \mathscr{A}^\ast$ for some $j$. The Hajek estimator is given by
      \begin{equation*}
      \hat{\mu}^{H}_{\mathcal{A}}(c_\ell) =
      \frac{\sum_{i=1}^{n}
      I_i^{(\mathcal{A})}(\bZ,c_\ell)
      \frac{1}{p_i^{(\mathcal{A})}(c_\ell)}Y_i}
      {\sum_{i=1}^{n}
      I_i^{(\mathcal{A})}(\bZ,c_\ell)
      \frac{1}{p_i^{(\mathcal{A})}(c_\ell)}} =
      \frac{V_1}{V_2}
      \end{equation*}
      with $V_1$ being the numerator and $V_2$ the denominator.
      Thus, $\frac{\mathbb{E}_{\bZ}[V_1]}{\mathbb{E}_{\bZ}[V_2]} = \mu(c_\ell)$, i.e., the Hajek estimator is the ratio of two unbiased estimators. However, such a ratio is not unbiased in itself. The bias bound of the Hajek ratio estimator is proportional to the variance of $V_1$ and $V_2$ \citep{HARTLEY1954, Saerndal2003}
      \begin{equation}
      \label{eq:hajek_bounds}
      \bigg\vert \hat{\mu}^{H}_{\mathcal{A}}(c_\ell) - \mu(c_\ell) \bigg\vert \leq
      \sqrt{Var_{\bZ}(V_1)Var_{\bZ}(V_2)}.
      \end{equation}
      Under some limitation on the asymptotic network structure, it can be shown that the bias bound \eqref{eq:hajek_bounds} converges to zero \citep{ugander2013,aronow_estimating_2017,Saevje2023,Li2021}.
    inherits: ["Setup", "Assumption 1"]
    depends_on: ["NMR Hajek estimator (eq. 6)", "Theorem 2"]
    readings:
      - choice: "Whether the display bounds the random error or the bias"
        reading: "Both readings are checked: the display bounds |muhat^H - mu| as printed, and the surrounding text calls it a bias bound"
        evidence: "Line 1169 calls it the bias bound while display (line 1172) has no expectation"
  - label: "Web Appendix C variance"
    kind: "result"
    source: "own"
    statement: |
      As in the proof of Theorem 2,
      let $\mathcal{A}=\{\bA^1,\dots,\bA^M\}$ be the collection of $M$ networks.
      Assume throughout that $\bA^j \in \mathscr{A}^\ast$ for some $j$, i.e., $\mathcal{A}$ contains a correctly specified network.
      Define $p_{ij}^{(\mathcal{A})}(c_\ell,c_k) = \mathbb{E}_{\bZ}\left[
      I_i^{(\mathcal{A})}(\bZ,c_\ell)I_j^{(\mathcal{A})}(\bZ,c_k)
      \right]$
      as the joint probability that units $i,j$ have exposure values $c_\ell, c_k$, respectively, under all the networks in $\mathcal{A}$, and for brevity denote $p_{ij}^{(\mathcal{A})}(c_\ell, c_\ell) = p_{ij}^{(\mathcal{A})}(c_\ell)$.
      The variance of the HT NMR estimator $\hat{\tau}_{\mathcal{A}}$ $(7)$ is given by \citep{Saerndal2003}
      \begin{equation}
      \label{eq:ht_ce_var}
      \begin{split}
      Var_{\bZ}\Big[\hat{\tau}_{\mathcal{A}}(c_k, c_\ell)\Big]
      =
      Var_{\bZ}\Big[\hat{\mu}_{\mathcal{A}}(c_k)\Big] +
      Var_{\bZ}\Big[\hat{\mu}_{\mathcal{A}}(c_\ell)\Big] -
      2Cov_{\bZ}\bigg[\hat{\mu}_{\mathcal{A}}(c_k),\;
      \hat{\mu}_{\mathcal{A}}(c_\ell)\bigg],
      \end{split}
      \end{equation}
      with
      \begin{equation}
      \label{eq:var_NMR_HT}
      \begin{split}
      Var_{\bZ}\Big[\hat{\mu}_{\mathcal{A}}(c_\ell)\Big]
      &=
      n^{-2}\sum_{i=1}^{n} p_i^{(\mathcal{A})}(c_\ell)
      \left(1-p_i^{(\mathcal{A})}(c_\ell)\right)
      \left( \frac{\widetilde{Y}_i(c_\ell)}{p_i^{(\mathcal{A})}(c_\ell)}\right)^2
      \\ &+
      n^{-2}\sum_{i=1}^{n}\sum_{j \in
      \{j \;\vert\; j\neq i, \;  p_{ij}^{(\mathcal{A})}(c_\ell)>0\}}
      \left(p_{ij}^{(\mathcal{A})}(c_\ell) - p_i^{(\mathcal{A})}(c_\ell)p_j^{(\mathcal{A})}(c_\ell) \right)
      \frac{\widetilde{Y}_i(c_\ell)\widetilde{Y}_j(c_\ell)}{p_i^{(\mathcal{A})}(c_\ell)p_j^{(\mathcal{A})}(c_\ell)}
      \\ &-
      n^{-2}\sum_{i=1}^{n}\sum_{j \in
      \{j \;\vert\; j\neq i, \; p_{ij}^{(\mathcal{A})}(c_\ell)=0\}}
      \widetilde{Y}_i(c_\ell)\widetilde{Y}_j(c_\ell),
      \end{split}
      \end{equation}
      and,
      \begin{equation}
      \label{eq:cov_NMR_ht}
      \begin{split}
      Cov_{\bZ}\bigg[\hat{\mu}_{\mathcal{A}}(c_k),\;
      \hat{\mu}_{\mathcal{A}}(c_\ell)\bigg]
      &=
      n^{-2}\sum_{i=1}^{n}
      \sum_{j \in
      \{j \;\vert\; j\neq i, \; p_{ij}^{(\mathcal{A})}(c_k,c_\ell)>0\}}
      \left(p_{ij}^{(\mathcal{A})}(c_k, c_\ell) - p_i^{(\mathcal{A})}(c_k)p_j^{(\mathcal{A})}(c_\ell) \right)
      \frac{\widetilde{Y}_i(c_k)\widetilde{Y}_j(c_\ell)}{p_i^{(\mathcal{A})}(c_k)p_j^{(\mathcal{A})}(c_\ell)}
      \\ &-
      n^{-2}\sum_{i=1}^{n}
      \sum_{j \in
      \{j \;\vert\;  p_{ij}^{(\mathcal{A})}(c_k,c_\ell)=0\}}
      \widetilde{Y}_i(c_k)\widetilde{Y}_j(c_\ell).
      \end{split}
      \end{equation}
    inherits: ["Setup", "Assumption 1"]
    depends_on: ["NMR estimator (eq. 5)", "Definition 2"]
    readings:
      - choice: "Positivity of the joint probability"
        reading: "p_i^(A)(c) is positive for every unit, so the displayed ratios are defined"
        evidence: "The formulas divide by p_i^(A) (lines 1208, 1213); no assumption in the appendix states it"
  - label: "Variance estimator (Web Appendix C)"
    kind: "definition"
    source: "own"
    statement: |
      We can thus use the Horvitz-Thompson variance and covariance estimators
      \begin{equation*}
      \begin{split}
      \reallywidehat{Var}\Big[\hat{\mu}_{\mathcal{A}}(c_\ell)\Big]
      &=
      n^{-2}\sum_{i=1}^{n}
      I_i^{(\mathcal{A})}(\bZ,c_\ell)
      \left(1-p_i^{(\mathcal{A})}(c_\ell)\right)
      \left( \frac{Y_i}{p_i^{(\mathcal{A})}(c_\ell)}\right)^2
      \\ &+
      n^{-2}\sum_{i=1}^{n}\sum_{j \in \{j \;\vert\; j\neq i, \; p_{ij}^{(\mathcal{A})}(c_k,c_\ell)>0\}}
      \Bigg(
      I_i^{(\mathcal{A})}(\bZ,c_\ell) I_j^{(\mathcal{A})}(\bZ,c_\ell)
      \cdot
      \frac{p_{ij}^{(\mathcal{A})}(c_\ell) - p_i^{(\mathcal{A})}(c_\ell)p_j^{(\mathcal{A})}(c_\ell)}{p_{ij}^{(\mathcal{A})}(c_\ell)}
      \cdot
      \\ &\qquad \qquad
      \qquad \qquad \qquad \qquad \qquad \qquad \qquad
      \frac{Y_i}{p_i^{(\mathcal{A})}(c_\ell)}
      \cdot
      \frac{Y_j}{p_j^{(\mathcal{A})}(c_\ell)} \Bigg)
      \\ &+
      n^{-2}\sum_{i=1}^{n}\sum_{j \in
      \{j \;\vert\; j\neq i, \; p_{ij}^{(\mathcal{A})}(c_\ell)=0\}}
      \left(
      \frac{I_i^{(\mathcal{A})}(\bZ,c_\ell)\cdot Y_i^2}{2\cdot p_i^{(\mathcal{A})}(c_\ell)} +
      \frac{I_j^{(\mathcal{A})}(\bZ,c_\ell)\cdot Y_j^2}{2\cdot p_j^{(\mathcal{A})}(c_\ell)}
      \right)
      \end{split}
      \end{equation*}
      \begin{equation*}
      \begin{split}
      \reallywidehat{Cov}\Big[\hat{\mu}_{\mathcal{A}}(c_k),\;
      \hat{\mu}_{\mathcal{A}}(c_\ell)\Big]
      &=
      n^{-2}\sum_{i }
      \sum_{j \in
      \{j \;\vert\; j\neq i, \; p_{ij}^{(\mathcal{A})}(c_k,c_\ell)>0\}}
      \Biggl(
      I_i^{(\mathcal{A})}(\bZ,c_k) I_j^{(\mathcal{A})}(\bZ,c_\ell)
      \cdot
      \frac{p_{ij}^{(\mathcal{A})}(c_k, c_\ell) - p_i^{(\mathcal{A})}(c_k)p_j^{(\mathcal{A})}(c_\ell)}{p_{ij}^{(\mathcal{A})}(c_k,c_\ell)}
      \\ &\qquad \qquad \qquad \qquad \qquad \qquad \qquad
      \cdot
      \frac{Y_i}{p_i^{(\mathcal{A})}(c_k)}
      \cdot
      \frac{Y_j}{p_j^{(\mathcal{A})}(c_\ell)}
      \Biggr)
      \\ &-
      n^{-2}
      \sum_{i }
      \sum_{j \in
      \{j \;\vert\; p_{ij}^{(\mathcal{A})}(c_k,c_\ell)=0\}}
      \left(
      \frac{I_i^{(\mathcal{A})}(\bZ,c_k)\cdot Y_i^2}{2\cdot p_i^{(\mathcal{A})}(c_k)} +\
      \frac{I_j^{(\mathcal{A})}(\bZ,c_\ell)\cdot Y_j^2}{2\cdot p_j^{(\mathcal{A})}(c_\ell)}
      \right),
      \end{split}
      \end{equation*}
      to obtain a plug-in estimator of \eqref{eq:ht_ce_var}
      \begin{equation}
      \label{eq:ht_ce_var_esti}
      \begin{split}
      \reallywidehat{Var}\Big[\hat{\tau}_{\mathcal{A}}(c_k, c_\ell)\Big]
      =
      \reallywidehat{Var}\Big[\hat{\mu}_{\mathcal{A}}(c_k)\Big] +
      \reallywidehat{Var}\Big[\hat{\mu}_{\mathcal{A}}(c_\ell)\Big] -
      2\cdot \reallywidehat{Cov}\Big[\hat{\mu}_{\mathcal{A}}(c_k),\;
      \hat{\mu}_{\mathcal{A}}(c_\ell)\Big].
      \end{split}
      \end{equation}
    inherits: ["Setup"]
    depends_on: ["Web Appendix C variance"]
    readings:
      - choice: "The index set of the second term of the variance estimator, printed with p_ij(c_k, c_l)"
        reading: "The set of j != i with p_ij(c_l) > 0"
        evidence: "The summand divides by p_ij(c_l) and involves only exposure c_l (lines 1288-1296), and the third term uses the complement p_ij(c_l) = 0 (line 1299)"
  - label: "Proposition C.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}
      \label{prop:conserv_ce_estimator}
      If $\bA^j \in \mathscr{A}^\ast$ for some $j$, then
      \begin{equation*}   \mathbb{E}_{\bZ}\left[\reallywidehat{Var}(\hat{\tau}_{\mathcal{A}}(c_k, c_\ell))\right]
      \geq
      Var_{\bZ}\Big[\hat{\tau}_{\mathcal{A}}(c_k, c_\ell)\Big]
      , \; k,\ell = 1,\dots,L.
      \end{equation*}
      \end{proposition}
    inherits: ["Setup", "Assumption 1"]
    depends_on: ["Variance estimator (Web Appendix C)", "Web Appendix C variance"]
    readings: []
  - label: "Assumption A.3"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}
      \label{ass:exposure_function_differences}
      For all $\bA,\bA' \in \mathscr{A}$ that satisfy  Definition~1 (positivity), if $\bA \neq \bA'$, there exists $\bz \in \mathcal{Z}$ such that  for some $i$,
      $f(\bz,\bA_i)\neq f(\bz,\bA'_i)$.
      \end{assumption}
    inherits: ["Setup"]
    depends_on: ["Definition 1"]
    readings:
      - choice: "Whether the distinguishing assignment must have positive probability"
        reading: "No: some z in Z and some unit i"
        evidence: "The condition Pr(Z = z) > 0 is commented out of the source (line 747), so it is not part of the paper"
  - label: "Assumption 4"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}
      \label{ass:alt_to_strong_null}
      $\widetilde{Y}_i(c_\ell)\neq \widetilde{Y}_i(c_k)$ , for all $c_\ell \neq c_k \in \mathcal{C},\; i=1,\dots,n$.
      \end{assumption}
    inherits: ["Setup"]
    depends_on: []
    readings: []
  - label: "Proposition A.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}
      \label{prop:network_unique}
      Assume there exists a network $\bA^\ast \in \mathscr{A}$ that satisfies Definition~2 (correctly specified interference structure). Then,
      under Assumptions~\ref{ass:exposure_function_differences}-\ref{ass:alt_to_strong_null}, $\bA^\ast$ is unique.
      \end{proposition}
    inherits: ["Setup", "Assumption A.3", "Assumption 4"]
    depends_on: ["Definition 2"]
    readings: []
  - label: "Proposition A.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{equation}
      f(\bz,\bA_i) =
      \begin{cases}
      c_{11},& z_i\cdot \mathbb{I}\{g(\bz,\bA_i)>\nu_i\}=1 \\
      c_{01},& (1-z_i)\cdot \mathbb{I}\{g(\bz,\bA_i)>\nu_i\}=1 \\
      c_{10},& z_i\cdot (1-\mathbb{I}\{g(\bz,\bA_i)>\nu_i\})=1 \\
      c_{00},& (1-z_i)\cdot (1-\mathbb{I}\{g(\bz,\bA_i)>\nu_i\})=1,
      \end{cases}
      \label{eq:4_level_exposure_func}
      \end{equation}
      where  $\nu_i \in [0,1)$ is a known, possibly unit-specific, threshold. The exposure mapping \eqref{eq:4_level_exposure_func} implies the exposure is a result of two components: whether unit $i$ is treated, and whether the proportion of its treated neighbors surpassed the threshold $\nu_i$.  If it is further assumed that $\nu_i =0 \;\forall i,$ \eqref{eq:4_level_exposure_func} reduces to a commonly used exposure mapping \citep{aronow_estimating_2017}.
      \begin{proposition}
      Assumption \ref{ass:exposure_function_differences} holds for the exposure mapping $(10)$.
      \end{proposition}
    inherits: ["Setup"]
    depends_on: ["Assumption A.3", "Definition 1"]
    readings:
      - choice: "The range of the threshold"
        reading: "nu_i in [0, 1)"
        evidence: "Line 568 states it; the proof splits into nu_i = 0 and 0 < nu_i < 1 (lines 821-824)"
  - label: "Web Appendix D setup"
    kind: "assumption"
    source: "own"
    statement: |
      We establish asymptotic properties of the NMR estimators in a growing sequence of populations. We assume throughout that $\mathcal{A}=\{\bA_1,\ldots,\bA_M\}$ is a collection of fixed size $M$ containing at least one correctly specified network, that is, $\mathcal{A} \cap \mathscr{A}^\ast \neq \emptyset$. Specifically, each $\bA_m \in \mathcal{A}$ is a function of $n$, i.e., $\bA_m = \bA_m(n)$.
      Define $p_{ij}^{(\mathcal{A})}(c_\ell,c_k) = \mathbb{E}_{\bZ}\left[
      I_i^{(\mathcal{A})}(\bZ,c_\ell)I_j^{(\mathcal{A})}(\bZ,c_k)
      \right]$
      as the joint probability that units $i$ and $j$ have exposures $c_\ell$ and $c_k$, respectively, under all the networks in $\mathcal{A}$. The exposures covariance for two units is
      $$ Cov\big(I_i^{(\mathcal{A})}(\bZ,c_\ell), I_j^{(\mathcal{A})}(\bZ,c_k)
      \big)
      = p_{ij}^{(\mathcal{A})}(c_\ell,c_k) -  p_i^{(\mathcal{A})}(c_\ell) p_j^{(\mathcal{A})}(c_k)
      $$
      Note that all the above terms may change with $n$. We assume that the sum of all pairwise covariance terms satisfies the following assumption.
    inherits: ["Setup"]
    depends_on: ["NMR estimator (eq. 5)"]
    readings: []
  - label: "Assumption 5"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[Pairwise dependence]
      \label{ass:exposure_dependence}
      $
      \sum_{i=1}^{n}\sum_{j\neq i}
      \big(p_{ij}^{(\mathcal{A})}(c_\ell,c_k) -  p_i^{(\mathcal{A})}(c_\ell) p_j^{(\mathcal{A})}(c_k)\big) = o(n^2)
      $
      for all $c_\ell,c_k \in \mathcal{C}$.
      \end{assumption}
    inherits: ["Web Appendix D setup"]
    depends_on: []
    readings:
      - choice: "Signed or absolute covariances"
        reading: "The signed sum, as printed"
        evidence: "The display has no absolute values (line 1385), and the main text describes the sum of exposure covariances (line 530)"
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[Consistency]
      \label{thm:consistency}
      Assume that each network in $\mathcal{A}$ satisfies Definition 1 (positivity). Under Assumptions 1,2,5, if $\mathcal{A}\cap \mathscr{A}^\ast \neq \emptyset$ then for all $c_\ell,c_k \in \mathcal{C}$, $\hat{\tau}_{\mathcal{A}}(c_\ell,c_k) - \tau(c_\ell, c_k) \xrightarrow{p} 0
      $ as $n \rightarrow \infty$, where $p$ denotes convergence in probability.
      \end{theorem}
    inherits: ["Web Appendix D setup", "Assumption 1", "Assumption 2", "Assumption 5"]
    depends_on: ["Definition 1", "Definition 2", "NMR estimator (eq. 5)", "Estimands"]
    readings:
      - choice: "Whether the bound kappa is uniform over the sequence"
        reading: "One kappa for all n"
        evidence: "The proof's bound is n^{-1} times a constant plus o(1) (line 1437)"
  - label: "Assumption 6"
    kind: "assumption"
    source: "own"
    statement: |
      The dependency graph $G_n = (V_n,E_n)$ is an undirected graph with vertices $\vert V_n \rvert = n$ and edge set $E_n$ that describes the dependencies between exposures indicators $I_i^{(\mathcal{A})}(\bZ,c_{\ell})$. Formally, $(i,j) \in E_n$ if there exists $c_\ell,c_k \in \mathcal{C}$ such that  $I_i^{(\mathcal{A})}(\bZ,c_{\ell})$ and $I_j^{(\mathcal{A})}(\bZ,c_k)$ are dependent for $i \neq j$. Define the degrees in $G_n$ by $D_{n,i} = \lvert j: (i,j) \in E_n \rvert$ and denote the maximal degree by $D_{n,max} = \max_i D_{n,i}$. The degrees $D_{n,i}$
      represent the number of units that have dependent exposures with $i$ in $\mathcal{A}$. The maximal degree $D_{n,max}$ correspond to the unit with the highest number of dependent exposures. We assume that this degree is bounded for each $G_n$.
      \begin{assumption}[Bounded degree]
      \label{ass:bound_deg}
      There exists a finite constant $\kappa_3$ such that $D_{n,max} \leq \kappa_3$ for all $n>1$.
    inherits: ["Web Appendix D setup"]
    depends_on: []
    readings: []
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[CLT]
      \label{thm:clt}
      Assume that each network in $\mathcal{A}$ satisfies Definition 1 (positivity). Under Assumptions 1,2,5,6, if $\mathcal{A}\cap \mathscr{A}^\ast \neq \emptyset$ then for all $c_\ell,c_k \in \mathcal{C}$,
      $$\frac{\hat{\tau}_{\mathcal{A}}(c_\ell,c_k) - \tau(c_\ell,c_k)}{\sqrt{ Var_{\bZ}\Big[\hat{\tau}_{\mathcal{A}}(c_\ell,c_k)\Big]}} \xrightarrow{d}
      N(0,1),\; \text{as} \; n \rightarrow \infty,$$
      where $d$ denotes convergence in distribution.
      \end{theorem}
    inherits: ["Web Appendix D setup", "Assumption 1", "Assumption 2", "Assumption 5", "Assumption 6"]
    depends_on: ["Definition 1", "Definition 2", "Theorem 2", "Web Appendix C variance"]
    readings: []
  - label: "Theorem 5"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[Confidence intervals]
      \label{thm:valid_ci}
      Define confidence interval with $1-\alpha$ confidence level by
      $$
      \reallywidehat{CI}_\alpha = \Big[\hat{\tau}_{\mathcal{A}}(c_\ell,c_k) \pm z_{1-\alpha/2} \sqrt{\reallywidehat{Var}\big(\hat{\tau}_{\mathcal{A}}(c_\ell,c_k)\big)}\Big].
      $$
      Under the conditions stated in Theorem \ref{thm:clt}, $\Pr\big(\tau(c_\ell,c_k) \in \reallywidehat{CI}_\alpha \big) \rightarrow c \geq 1-\alpha$ as $n \rightarrow \infty$.
      \end{theorem}
    inherits: ["Web Appendix D setup", "Assumption 1", "Assumption 2", "Assumption 5", "Assumption 6"]
    depends_on: ["Theorem 4", "Proposition C.1", "Variance estimator (Web Appendix C)"]
    readings:
      - choice: "What the limit claim asserts"
        reading: "The limit of the coverage probability exists and is at least 1 - alpha"
        evidence: "The statement says the probability tends to c >= 1 - alpha (line 1482)"
  - label: "Web Appendix E.1"
    kind: "result"
    source: "own"
    statement: |
      Let $C^{\mathcal{A}}_i =\sum_{j=1}^{L}c_jI_i^{(\mathcal{A})}(\bZ,c_j) $ be the observed exposure for unit $i$ when all networks in $\mathcal{A}$ have the same exposure value. That is, $C^{\mathcal{A}}_i=c_\ell$ if and only if $f(\bZ,\bA_i)=c_\ell$ for all $\bA \in \mathcal{A}$. Recall that given a correct exposure mapping $f$, we defined a correctly specified interference network (Definition~2) as the network that will enable us to connect the potential outcomes $Y_i(\bZ)$ to the modified potential outcomes $\widetilde{Y}_i(c_\ell)$ expressed in terms of exposure values. If both the network and the mapping are misspecified, we cannot connect $Y(\cdot)$ to $\widetilde{Y}(\cdot)$.
      Let $\overline{Y}_i(c_\ell)=\mathbb{E}_{\bZ}\left[ Y_i(\bZ) \mid C_i^{\mathcal{A}}=c_\ell\right]$ be the expected potential outcome of unit $i$ when exposures under all the networks in $\mathcal{A}$ are $c_\ell$. Define the expected exposure effect for exposures $c_\ell,c_k \in \mathcal{C}$ as
      \begin{equation}
      \label{eq.apdx:eee}
      \overline{\tau}(c_\ell,c_k)=\frac{1}{n}\sum_{i=1}^{n}\left(\overline{Y}_i(c_\ell)-\overline{Y}_i(c_k) \right).
      \end{equation}
      \begin{align*}
      \mathbb{E}_{\bZ}\left[\frac{I_i^{(\mathcal{A})}(\bZ,c_\ell)Y_i}{ p_i^{(\mathcal{A})}(c_\ell)} \right]
      &= \frac{\mathbb{E}_{\bZ}\left[I_i^{(\mathcal{A})}(\bZ,c_\ell)Y_i\right]}{ p_i^{(\mathcal{A})}(c_\ell)}
      \\ &=
      \frac{p_i^{(\mathcal{A})}(c_\ell) \mathbb{E}_{\bZ}\left[Y_i \mid C_i^{\mathcal{A}} = c_\ell \right]}{ p_i^{(\mathcal{A})}(c_\ell)}
      \\ &=
      \mathbb{E}_{\bZ}\left[Y_i(\bZ) \mid C_i^{\mathcal{A}} = c_\ell \right]
      \\ &=
      \overline{Y}_i(c_\ell),
      \end{align*}
      where the second equality results from the law of total expectation, and the third equality from consistency in its general form $Y_i = Y_i(\bZ)$ (without exposure mappings).
      Thus, the HT NMR estimator $\hat{\tau}_{\mathcal{A}}(c_\ell, c_k)$ is unbiased estimator of \eqref{eq.apdx:eee}.
    inherits: ["Setup"]
    depends_on: ["NMR estimator (eq. 5)"]
    readings:
      - choice: "Where the expected exposure outcome is defined"
        reading: "For units with p_i^(A)(c_l) > 0"
        evidence: "It is a conditional expectation given C_i = c_l and the derivation divides by p_i^(A)(c_l) (lines 1531, 1542)"
  - label: "Web Appendix E.1 consistency"
    kind: "result"
    source: "own"
    statement: |
      Under bounded potential outcomes (Assumption~2 in the main text), positivity of all networks in $\mathcal{A}$, Assumption~\ref{ass:exposure_dependence} (which is equivalent to Condition~3 of \citet{Saevje2023} for the case of joint probabilities of exposures under multiple networks), and additional limitations on the amount of specification error dependence, the results of \citet{Saevje2023} can be adapted to show that the NMR estimator is consistent estimator of the expected exposure effect \eqref{eq.apdx:eee}.
    inherits: ["Setup", "Assumption 2", "Web Appendix D setup", "Assumption 5"]
    depends_on: ["NMR estimator (eq. 5)", "Web Appendix E.1", "Definition 1"]
    readings: []
  - label: "Definition 1(M)"
    kind: "definition"
    source: "own"
    statement: |
      \paragraph{Definition~1(M) (Positivity; modified).} We say that $f \in \mathscr{F}$ satisfies positivity if $p_i^{(f)}(c_\ell) > 0$ for all $i=1,\ldots,n$ and $c_\ell \in \mathcal{C}$.
    inherits: ["Setup"]
    depends_on: []
    readings: []
  - label: "Definition 2(M)"
    kind: "definition"
    source: "own"
    statement: |
      \paragraph{Definition~2(M) (Correctly specified interference structure; modified)} For an interference network $\bA^\ast$, we say that $f \in \mathscr{F}$ correctly specifies the exposure mapping, if $f$ satisfies Definition 1 (positivity; modified), and for all $\bz \in \mathcal{Z}$
      \begin{equation*}
      \text{if} \; f(\bz,\bA^\ast_i)=c_\ell,\; \text{then}\; Y_i(\bz) = \widetilde{Y}_i(c_\ell), \; i=1,\ldots,n.
      \end{equation*}
    inherits: ["Setup"]
    depends_on: ["Definition 1(M)"]
    readings: []
  - label: "Assumption 1(M)"
    kind: "assumption"
    source: "own"
    statement: |
      \paragraph{Assumption~1(M) (Consistency; modified).} The observed outcomes are generated from one of the potential outcomes by
      $$Y_i = \sum_{j=1}^{L} \mathbb{I}\{f^\ast(\bZ,\bA^\ast_i)=c_j\}\widetilde{Y}_i(c_j), \; i=1,\ldots,n, \; f^\ast \in \mathscr{F}^\ast.$$
    inherits: ["Setup"]
    depends_on: ["Definition 2(M)"]
    readings: []
  - label: "Theorem 2(M)"
    kind: "result"
    source: "own"
    statement: |
      Now, assume researchers have $\widetilde{M}$ possible mappings $\mathcal{F} =\{f^1,\ldots,f^{\widetilde{M}}\}$ but are not sure which one, if any, is a correctly specified exposure mapping. Define $I_i^{(\mathcal{F})}(\bZ,c_\ell) = \prod_{f \in \mathcal{F}} \mathbb{I}\{f(\bZ,\bA^\ast_i)=c_\ell \}$ to be the indicator that equals one only if the exposure value equals $c_\ell$ under each of the mappings in $\mathcal{F}$.
      Denote the joint probability that unit $i$ has exposure value $c_\ell$ under \emph{all} mappings $f \in \mathcal{F}$ by $p_i^{(\mathcal{F})}(c_\ell)=\mathbb{E}_{\bZ}\left[I_i^{(\mathcal{F})}(\bZ,c_\ell)\right]$.
      Define the \emph{exposure misspecification robust} (EMR) estimator as
      \begin{equation}
      \label{eq.apdx:emr}
      \hat{\mu}_{\mathcal{F}}(c_\ell) =
      \frac{1}{n}
      \sum_{i=1}^{n}\frac{I_i^{(\mathcal{F})}(\bZ,c_\ell)}{p_i^{(\mathcal{F})}(c_\ell)} Y_i.
      \end{equation}
      The following theorem asserts the EMR estimator is unbiased if $\mathcal{F}$ include a correctly specified mapping.
      \paragraph{Theorem~2(M) (modified).} Let $\mathcal{F}$ be a collection of $\widetilde{M}$ exposure mapping such that each of mappings satisfies Definition~1(M) . Under Assumption~1(M), if $\mathcal{F} \cap \mathscr{F}^\ast \neq \emptyset$, then for $c_\ell \in \mathcal{C}$
      \begin{equation*}
      \mathbb{E}_{\bZ}\left[ \hat{\mu}_{\mathcal{F}}(c_\ell)\right] = \mu(c_\ell).
      \end{equation*}
    inherits: ["Setup", "Assumption 1(M)"]
    depends_on: ["Definition 1(M)", "Definition 2(M)"]
    readings: []
  - label: "Concentration of the variance estimator"
    kind: "result"
    source: "own"
    statement: |
      for some random variables $\phi_{ij}(\bZ)$ that depends on the indicator of exposures and other constants such as the potential outcomes and probabilities of exposures which we can bound. By positivity and bounded potential outcomes, each $\phi_{ij}$ is bounded with probability one. We have
      \begin{equation*}
      Var_{\bZ}\Big[\reallywidehat{Var}(\hat{\tau}_{\mathcal{A}}(c_k, c_\ell)) \Big] =
      n^{-4} \sum_i\sum_j\sum_{i'}\sum_{j'} Cov \big(\phi_{ij}(\bZ), \phi_{i',j'}(\bZ) \big).
      \end{equation*}
      But $Cov \big(\phi_{ij}(\bZ), \phi_{i',j'}(\bZ) \big)$ is non-zero only if $(i,j)=(i',j')$ or $i,i'$ or $j,j'$ are connected in the dependency graph $G_n$. Since the covariance can be bounded for each $i,j,i',j'$ we obtain that the entire quadruple sum is $O(n^2D_{n,max}^2)$. Thus, $Var_{\bZ}\Big[\reallywidehat{Var}(\hat{\tau}_{\mathcal{A}}(c_k, c_\ell)) \Big] = O(n^{-2} D_{n,max}^2)$ which by Assumption \ref{ass:bound_deg} will converges to zero as $n \rightarrow \infty$.
      Consequently,
      \begin{equation*}
      \frac{Var_{\bZ}\Big[\hat{\tau}_{\mathcal{A}}(c_k, c_\ell)\Big]}{\reallywidehat{Var}(\hat{\tau}_{\mathcal{A}}(c_k, c_\ell))} \rightarrow
      c \in [0,1], \; \text{as} \; n \rightarrow \infty.
      \end{equation*}
    inherits: ["Web Appendix D setup", "Assumption 6"]
    depends_on: ["Theorem 5", "Variance estimator (Web Appendix C)"]
    readings: []
  - label: "Theorem 4 pairwise dependence"
    kind: "result"
    source: "own"
    statement: |
      The dependency graph $G_n = (V_n,E_n)$ is an undirected graph with vertices $\vert V_n \rvert = n$ and edge set $E_n$ that describes the dependencies between exposures indicators $I_i^{(\mathcal{A})}(\bZ,c_{\ell})$. Formally, $(i,j) \in E_n$ if there exists $c_\ell,c_k \in \mathcal{C}$ such that  $I_i^{(\mathcal{A})}(\bZ,c_{\ell})$ and $I_j^{(\mathcal{A})}(\bZ,c_k)$ are dependent for $i \neq j$. Define the degrees in $G_n$ by $D_{n,i} = \lvert j: (i,j) \in E_n \rvert$ and denote the maximal degree by $D_{n,max} = \max_i D_{n,i}$. The degrees $D_{n,i}$
      By Theorem 2, $\mathbb{E}_{\bZ}\Big[\hat{\tau}_{\mathcal{A}}(c_\ell,c_k)\Big] = \tau(c_\ell,c_k)$ for all $n$. From a similar derivation to the one provided in the proof of Theorem \ref{thm:consistency}, we obtain that $Var_{\bZ}\Big[\hat{\tau}_{\mathcal{A}}(c_\ell,c_k)\Big] = O(n)$. By Assumption 2 (bounded potential outcomes) and Definition 1 (positivity) all items in the estimator $\hat{\tau}_{\mathcal{A}}(c_\ell,c_k)$ are bounded. By Assumption \ref{ass:bound_deg}, $D^2_{n,max} \leq \kappa_3^2 < \infty$. Since $\lvert V_n \rvert = n$ in the dependency graph $G_n$ we obtain that $\frac{\lvert V_n \rvert}{Var_{\bZ}\Big[\hat{\tau}_{\mathcal{A}}(c_\ell,c_k)\Big]^{3/2}} \rightarrow 0$ as $n \rightarrow \infty$. The CLT thus follows from \citet[Corollary 2]{baldi1989normal}.
    inherits: ["Web Appendix D setup"]
    depends_on: ["Theorem 4", "Assumption 6"]
    readings:
      - choice: "Which graph is meant"
        reading: "An edge joins i and j exactly when some pair of their exposure indicators is dependent"
        evidence: "The formal definition is pairwise (line 1450)"
  - label: "Remark after Assumption 6"
    kind: "result"
    source: "own"
    statement: |
      Assumption~\ref{ass:bound_deg} can also be relaxed for $\kappa_3$ that grows at some sub-linear rate.
    inherits: ["Web Appendix D setup"]
    depends_on: ["Assumption 6"]
    readings: []
  - label: "§5.1"
    kind: "result"
    source: "own"
    statement: |
      The NMR estimators can accommodate covariates $\bX_i$. The Hajek NMR estimator is equivalent to a weighted least squares (WLS) regression, where the outcomes are regressed on exposure indicators $I_i^{(\mathcal{A})}(\bZ,c_\ell)$ with weights $w_i = 1/p_i^{(\mathcal{A})}(c_\ell)$ \citep{Saerndal2003, aronow_estimating_2017}. This equivalence facilitates the straightforward inclusion of covariates in the WLS specification.
      Moreover, a model-assisted approach using the difference estimator \citep{Saerndal2003, aronow_estimating_2017}, can be employed. This approach combines design-based estimation with model predictions, resembling the structure of doubly robust estimators in causal inference. See \citet{gao2023} for further analysis of model-based alternatives to design-based estimators and their associated variance estimation procedures.
    inherits: ["Setup"]
    depends_on: ["NMR Hajek estimator (eq. 6)"]
    readings: []
  - label: "§6, §7 and Web Appendix F"
    kind: "result"
    source: "own"
    statement: |
      We performed a simulation study consisting of two parts. Section~\ref{subsec:network_bias_simulations} illustrates the bias resulting from using a misspecified network.  Section~\ref{subsec:NMR_bias_var_sim} shows the bias-variance tradeoff of the NMR estimators in practice.
      We analyzed a field experiment that tested how anti-conflict norms spread in middle school social networks. Key information is provided below; full details are given in \citet{Paluck2016}. Following previous analyses \citep{aronow_estimating_2017}, we analyzed a subset of $n=2983$ eligible students from $56$ schools. Half of the schools were randomly assigned to the intervention arm, and within each selected school, half of the eligible students were given a year-long anti-conflict educational intervention. The social networks were derived from questionnaires. Students were asked to list ten students they spent time (ST) with and two best friends (BF). The questionnaires were given twice: pre- and post-intervention. This resulted in four potential network specifications: ST and BF networks measured before and after the intervention.
      Throughout all the simulations and data analyses performed, the exposure probabilities $p_i$ (in each form) were estimated with $R=10^4$ re-sampling from the relevant $\Pr(\bZ = \bz)$. Formally, let $\bz_1,\dots,\bz_R$ denote the sampled treatments from $\Pr(\bZ = \bz)$. Define the indicator matrix $I(c_\ell) \in \mathbb{R}^{n\times R},\; \ell =1,\dots,L$ by
      $I_{ij}(c_\ell) = \mathbb{I} \{f(\bz_j,\bA_i)=c_\ell\},\; i=1,\dots,n, j=1,\dots,R$. The estimation of the exposures probabilities is performed via additive smoothing
    inherits: ["Setup"]
    depends_on: []
    readings: []
symbols:
  - name: "p_i^(A)(c)"
    meaning: "probability under the design that unit i has exposure c under network A, or under all networks in the collection when A is calligraphic (lines 227, 463)"
  - name: "p_ij^(A)(c)"
    meaning: "shorthand for p_ij^(A)(c, c), two units with the same exposure (line 1187)"
  - name: "p_i(c; A* | c; A^sp)"
    meaning: "conditional probability p_i^(A*, A^sp)(c, c) / p_i^(A^sp)(c) (line 421)"
  - name: "kappa, kappa_2, kappa_3"
    meaning: "bound on outcomes, bound on 1/p_i^(A) in the proof of Theorem 3, and bound on the dependency-graph degree"
  - name: "(M)"
    meaning: "number of networks M, but Theorem 2(M) means the modified theorem for exposure mappings"
```

## Setting as formalized

`WeinsteinNevo.lean`.

- **Networks as trait maps.** As in Causalean's exposure-mapping framework, a network is a trait
  map `θ : ι → Θ` (unit `i`'s trait is its row `Aᵢ`) under a common exposure mapping
  `f : Ω → Θ → C`, so `expo f θ i ω = f(ω, Aᵢ)`. Taking `Θ := Ω → C` and `f ω t := t ω` turns any
  family of exposure maps into networks, so sharing `f` loses nothing.
- **Designs.** `FiniteDesign Ω` is any finite assignment distribution. Division by zero is `0`,
  so every estimator is defined for every design.
- **Definitions.** `NetPositive` (Definition 1); `CorrectlySpecifies` (Definition 2: positivity
  together with Causalean's `ProperlySpecified`, `Yᵢ(z) = Ỹᵢ(f(z, Aᵢ))`); `consistency`
  (Assumption 1).
- **Estimators.** `htMeanObs` (eq. (1)); `nmrInd`, `nmrProp`, `nmrTotal`, `nmrMean`,
  `nmrEffect` (eq. (5)); `nmrHajek` (the NMR Hájek estimator); `emrMean` (Web Appendix E).
- **Assumption 5.** `WeinsteinNevo.PairwiseDependence`, the printed signed condition along the
  sequence.
- **Admissible networks.** `DistinguishesNetworks` (Assumption A.3) quantifies over a given set of
  networks; `WeinsteinNevo.undirectedNets` is the paper's set (symmetric, no self-loops).
- **Asymptotics.** A sequence of populations is a family indexed by `n : ℕ` of designs, unit
  types, networks and outcomes. Convergence in probability is Causalean's `TendstoInProb`; the CLT
  is stated as convergence of the CDF at every point.

- **Conforming networks.** The paper's network is a symmetric adjacency matrix with `Aᵢᵢ = 0`,
  and §3.1 says its exposure mapping depends on the neighbours' treatments only. (The paper's own
  mappings, eq. (7) and the data analysis, also use `z_i`; the conforming networks below satisfy the
  stricter sentence.) Encoding exposure as a unit's
  own treatment (trait = the unit) amounts to a self-loop, so the sharing argument above runs in
  one direction only: our framework contains the paper's, not conversely. Some counterexamples
  are first built with own-treatment exposure, and `Conforming.lean` re-embeds each of them in a
  conforming network: a perfect matching `Aᵢⱼ = 1{j = σ(i)}` and exposure "some neighbour
  treated" (`nbrAny`), with treatments chosen so that every exposure is unchanged. Congruence
  lemmas (`nmrInd_congr`, `nmrEffect_congr`, `Yobs_congr`, ...) transfer every conclusion. The
  `*_conforming` theorems are the counterexamples cited below. The witnesses for the repaired
  theorems still use own-treatment exposure; they show that our (more general) theorems are not
  vacuous.

The December 2026 review found two definitions unfaithful to the paper, both fixed:
`DistinguishesNetworks` ranged over every trait map rather than the admissible networks, and the
alias for Assumption 5 pointed at the covariance of one pair of units. Two statements in the Lean
files were more general than the paper's (Theorem 1 without positivity, Theorem 2 with joint positivity in place
of per-network positivity), so versions with exactly the paper's hypotheses were added:
`abs_E_htMeanObs_sub_muTrue_le_of_correct` and `E_nmrMean_eq_muTrue_of_correct`.

## Claims

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Def. 1, Def. 2, Ass. 1 | positivity, correct specification, consistency | Definitions | `NetPositive`, `CorrectlySpecifies`, `consistency`, `correct_obs_eq` |
| Thm 1 (`thm:ht_bias`) | `\|E μ̂_{A^sp}(c) − μ(c)\| ≤ (2κ/n) Σᵢ (1 − pᵢ(c; A* \| c; A^sp))`, sharp | Holds; positivity not needed; sharp for every design and pair of networks (finding 2) | `abs_E_htMeanObs_sub_muTrue_le`, `abs_E_htMeanObs_sub_muTrue_le_of_correct`, `E_htMeanObs_sharpOutcome_sub_muTrue`, `exists_htMeanObs_bias_eq_bound`, `abs_E_htMeanObs_sub_muTrue_lt` |
| Web App. A, effect bound | the same bound for `τ̂_{A^sp}` | Holds; the display leaves the second brace outside the sum, a typesetting slip | `abs_E_htEffectObs_sub_tauTrue_le` |
| Web App. A, exact bias | `E μ̂_{A^sp}` and `B(c_l, c_k)` as weighted sums of potential outcomes | Holds; the same for every correct `A*` | `E_htMeanObs_misspec`, `E_htEffectObs_misspec`, `biasWeight`, `misspec_bias_indep` |
| Cor. 1 | `A^sp` correct gives `E μ̂ = μ` | Holds | `E_htMeanObs_eq_muTrue`, `condProp_self` |
| Thm 2 (`thm:unbiased_of_multiple_robust_HT`) | per-network positivity and one correct network give `E μ̂_𝒜(c) = μ(c)` | **False as stated**; holds with joint positivity, which is necessary, and as printed for the mapping (7) under a full-support design (finding 1) | counterexamples `nmr_joint_pos_counterexample`, `nmr_joint_pos_counterexample_strict`, `nmr_joint_pos_counterexample_blind`; repairs `E_nmrMean_eq_muTrue`, `E_nmrEffect_eq_tauTrue`, `E_nmrMean_eq_muTrue_of_correct`, `E_nmrEffect_eq_tauTrue_of_correct`; necessity `nmr_unbiased_iff`; `E_nmrMean` (no positivity); mapping (7): `nmrProp_thresholdExpo_pos`, `E_nmrMean_thresholdExpo_eq_muTrue` |
| Web App. B, eq. (`hajek_bounds`) | printed as `\|μ̂ᴴ_𝒜 − μ\| ≤ √(Var V₁ · Var V₂)`; the text calls it a bias bound | **False** under either reading (the random `\|μ̂ᴴ − μ\|` or the bias `\|E μ̂ᴴ − μ\|`); the Hartley–Ross bound holds (finding 3) | `wn_hajek_bound_counterexample_conforming`, `wn_hajek_bound_counterexample`, `nmr_hajek_bias_le`, `nmrHajek_eq_hajekMean` |
| Web App. C, eqs. (`var_NMR_HT`), (`cov_NMR_ht`) | variance and covariance of the NMR estimator | Holds | `Var_nmrTotal`, `Cov_nmrTotal`, `Var_nmrTotal_paper`, `Cov_nmrTotal_paper` (via `nmrTotal_eq_htTotal`) |
| Web App. C, `Var̂` | the Young-inequality variance estimator | Typo in the second term (finding 4) | Causalean's `htEffectVarEstA` for the intersected mapping `nmrExpo` |
| Prop. C.1 (`prop:conserv_ce_estimator`) | `E Var̂ ≥ Var τ̂_𝒜` | Holds, `c_k = c_l` included. Lean assumes joint positivity, which the formulas divide by and the proposition does not state | `var_nmrEffect_le_E_varEst`, `htEffectVarEstA_self_nonneg` |
| Ass. A.3, Ass. 4, Prop. A.1 (`prop:network_unique`) | at most one correct network | Holds | `Distinguishable`, `DistinguishesNetworks`, `eq_of_properlySpecified_of_injective`, `eq_of_correctlySpecifies` |
| Prop. A.2 | the threshold mapping (eq. (7), cited there as (10)) satisfies A.3 | Holds; proof simplified (finding 8) | `exists_threshold_split`, `thresholdExpo`, `distinguishable_nbrTraits`, `distinguishesNetworks_thresholdExpo`, `wn_threshold_unique` |
| Ass. 5 (`ass:exposure_dependence`) | `Σᵢ Σ_{j≠i} Cov(Iᵢ, Iⱼ) = o(n²)` | A condition, formalized as printed: a signed sum, too weak for Thm 3 (finding 5) | `PairwiseDependence`, `nmrCov` |
| Thm 3 (`thm:consistency`) | `τ̂_𝒜 − τ →ᵖ 0` | **False as stated**: a real error (signed Assumption 5) and an omitted standing condition (uniform overlap). Holds under uniform joint positivity and `Σ\|Cov\| = o(n²)`, a sufficient condition (finding 5) | counterexamples `nmr_signed_cov_counterexample_conforming`, `nmr_positivity_counterexample_conforming` (own-treatment versions without the suffix); repairs `tendstoInProb_nmrMean`, `tendstoInProb_nmrEffect`; finite bounds `Var_nmrTotal_le`, `nmrMean_tail_le` |
| Ass. 6 (`ass:bound_deg`), Thm 4 (`thm:clt`) | `(τ̂_𝒜 − τ)/√Var →ᵈ N(0, 1)` | **False as stated**, a proof gap: no variance lower bound, and pairwise dependence is not a dependency graph. Holds with a dependency graph and a variance floor, a sufficient condition (finding 6) | counterexample `nmr_clt_counterexample_conforming` (Lean) and the pairwise-dependence example (Python only); repair `tendsto_cdf_std_nmrEffect` |
| Thm 5 (`thm:valid_ci`) | coverage `→ c ≥ 1 − α` | **False as stated**, twice: Theorem 4's degenerate example (Lean) and unbounded `1/p_ij` (Python, exact law; limit by hand) (finding 7). No repair is proved here; Lean has the last step of the proof, with "`Var̂` does not undershoot" as a hypothesis | counterexamples `nmr_ci_counterexample_conforming`, `nmr_ci_liminf_counterexample_conforming`, `nmr_ci_liminf_counterexample_varEst`; `nmrVarEst_eq_zero_of_yr`; proof step `le_liminf_nmr_ci_coverage`, witness `witness_le_liminf_nmr_ci_coverage` (oracle variance) |
| Web App. E.1 | `E τ̂_𝒜 = τ̄` (expected exposure effects) | Holds. The paper's `Ȳᵢ(c)` is a conditional mean and needs `p_i^{(𝒜)}(c) > 0`; the Lean identity needs no assumption, with `Ȳᵢ(c) = 0` where that probability is 0 | `eeeOutcome`, `E_nmrMean_eee`, `E_nmrEffect_eee`, `eeeOutcome_of_spec` |
| Web App. E.1, consistency | Sävje's results adapt under bounded outcomes, positivity, Assumption 5, and limited dependence of specification errors | Not formalized. The listed conditions are not enough (finding 5) | none |
| Thm 2(M) (Web App. E.2) | EMR estimator unbiased under Def. 1(M) | The main text (line 677) calls the appendix argument a sketch; Web Appendix E.2 states the theorem with a proof. **False as stated**, same gap as Thm 2; holds with joint positivity | `E_emrMean_eq_muTrue`, `emr_positivity_counterexample`, `emrMean_eq_nmrMean` |

Witnesses (`Witness.lean`) show that every repaired theorem applies to a non-trivial instance:
`witness_nmr_unbiased`, `witness_tendstoInProb_nmrEffect`, `witness_tendsto_cdf_std_nmrEffect`, `witness_le_liminf_nmr_ci_coverage`.
`witness_le_liminf_nmr_ci_coverage` takes the oracle variance as `Var̂`, which never undershoots, so it shows
only that the hypotheses of `le_liminf_nmr_ci_coverage` are consistent. A witness with the paper's
estimator would need the concentration result (see "Not formalized").

## Findings

Each finding says what it rests on: Lean, exact computation (the Python mirror test), or hand
derivation.

1. **Theorem 2 needs joint positivity.** Theorem 2 assumes that each network in `𝒜` satisfies
   positivity (Definition 1), but the proof divides by `p_i^{(𝒜)}(c)`, the probability that
   *every* network gives unit `i` exposure `c`. Per-network positivity does not make this
   positive.
   - **Counterexample** (Lean, `nmr_joint_pos_counterexample_strict`). Three units `i, j, k` with
     treatments `(Z_i, Z_j, Z_k) = (B₁, B₂, 1 − B₂)` for two fair coins `B₁, B₂`, exposure "at
     least one neighbour treated", `A1 = {i–j, j–k}` and `A2 = {i–k, j–k}`. Each network satisfies
     Definition 1, `A1` correctly specifies the outcomes `Ỹᵤ(c) = 1{c}`, and `A2` does not. Unit
     `i`'s exposures under the two networks never agree, so `p_i^{(𝒜)}(c) = 0` for both exposures
     and unit `i` is never selected. Then `E τ̂_𝒜 = 2/3`, while `τ = 1`. The simpler
     `nmr_joint_pos_counterexample` uses `Ỹ ≡ 1`, under which both networks are correct.
   - The failure does not depend on the convention for `0/0`: unit `i`'s term is identically
     zero, so the estimator ignores `Ỹᵢ` whatever value the convention gives
     (Lean, `nmr_joint_pos_counterexample_blind`).
   - **Repair, keeping every hypothesis of the paper** (Lean). Add `p_i^{(𝒜)}(c) > 0` for every `i`
     (`E_nmrMean_eq_muTrue_of_correct`, `E_nmrEffect_eq_tauTrue_of_correct`). The condition is also necessary:
     `μ̂_𝒜(c)` is unbiased for every outcome table exactly when it holds (`nmr_unbiased_iff`).
     Under full-support designs it holds exactly when some assignment gives exposure `c` under
     every network (`nmrProp_pos_iff_of_full_support`).
   - Without it, `E μ̂_𝒜(c)` is `1/n` times the sum of `Ỹᵢ(c)` over the units with positive joint
     probability (`E_nmrMean`).
   - **Where the printed theorem is safe** (Lean, `nmrProp_thresholdExpo_pos`,
     `E_nmrMean_thresholdExpo_eq_muTrue`). For the paper's threshold mapping (7) and a design that
     gives every assignment positive probability, such as the Bernoulli(0.5) design of its
     simulations, positivity of each network gives joint positivity. Positivity forces a nonempty
     neighbourhood and `0 ≤ νᵢ < 1`, so treating unit `i` as wanted and every other unit alike
     gives the same exposure under all networks. The failure therefore needs another mapping or a
     design without full support. The second suffices with the mapping (7) itself (exact
     computation, `test_theorem2_counterexample_threshold_mapping`): four units, `ν = 0`,
     `Z_i, Z_j, Z_l` fair coins and `Z_k = 1 − Z_j`, networks `{i–j, k–l}` and `{i–k, j–l}`. Both
     satisfy positivity with every `pᵢ = 1/4`, units `i` and `l` are never selected, and
     `E τ̂_𝒜(c₁₁, c₁₀) = 1/2` while `τ = 1`. The design of the paper's field experiment (half the
     schools, half the eligible students in each) also lacks full support; whether joint positivity
     holds there was not checked.
   - **Severity.** Major, because the theorem is stated for an arbitrary exposure mapping and a
     known design, and it is the main property claimed for the estimator.
   - The same gap affects Theorem 2(M) (Lean, `emr_positivity_counterexample`; its two mappings are
     indexed by the unit, and by hand a triangle `A*` realizes them with each mapping using only
     neighbours' treatments) and Theorems 3 to 5,
     whose proofs cite Theorem 2.
2. **Theorem 1 needs no positivity** (Lean). The bound holds when `A^sp` or `A*` fails positivity
   (`abs_E_htMeanObs_sub_muTrue_le`, under the `0/0 = 0` convention for the conditional probabilities). The
   paper's proof is correct; `abs_E_htMeanObs_sub_muTrue_le_of_correct` states the theorem with the paper's
   hypotheses.
   - Sharpness holds for every design, mapping and pair of networks once `A^sp` satisfies
     positivity (`exists_htMeanObs_bias_eq_bound`).
   - Without positivity of `A^sp` the bound need not be sharp (`abs_E_htMeanObs_sub_muTrue_lt`). This is
     consistent with the paper, which assumes positivity.
3. **The Hájek bound of Web Appendix B is false.** The display is
   `|μ̂ᴴ_𝒜(c) − μ(c)| ≤ √(Var V₁ · Var V₂)`, with `V₁ = Σᵢ Iᵢ Yᵢ/pᵢ` and `V₂ = Σᵢ Iᵢ/pᵢ`. As
   printed it bounds the random error `|μ̂ᴴ − μ|`; the surrounding text calls it a bias bound,
   `|E μ̂ᴴ − μ|`. It is false under both readings.
   - **Counterexample** (Lean, `wn_hajek_bound_counterexample_conforming`). Two matched units, exactly
     one treated, exposure "some neighbour treated", so unit 0 is exposed with probability `1/4`,
     and `Ỹᵢ(1) = P(unit i exposed)`, `Ỹᵢ(0) = 0`. Then `V₁` is constant, so the bound is `0`, yet
     the bias is `1/8` and `|μ̂ᴴ − μ| = 1/4` at every assignment. (`wn_hajek_bound_counterexample`
     is the same example with own-treatment exposure.)
   - The sentence after the display, that the bias bound converges to zero under limits on the
     network, also fails for the bound as printed (exact computation, `test_hajek_bound_diverges`,
     for `n ≤ 7`; the general case is one line by hand): `V₁` and `V₂` are unnormalized sums, so for
     `n` independent units with `p = 1/2` and `Ỹᵢ(1) = 1` the bound equals `n`.
   - **Repair** (Lean, `nmr_hajek_bias_le`). Under joint positivity the Hartley–Ross identity gives
     `|E μ̂ᴴ − μ| ≤ √(Var(V₂/n) · Var(μ̂ᴴ))`. The paper's display has `Var V₁` where `Var μ̂ᴴ` belongs, and drops
     the factor `1/n`.
4. **Typo in `Var̂`** (read from the LaTeX; the corrected estimator is in Lean). In the second term of the variance estimator the indicator filter is
   written `p_ij(c_k, c_ℓ)`; the estimator is conservative with `p_ij(c_ℓ)` (the same-exposure
   joint probability). Lean uses the latter, through Causalean's `propPairSame`. The proposition also
   omits joint positivity, which its formulas divide by; that is recorded in the ledger, not graded
   as an error.
5. **Theorem 3 (consistency) is false as stated.** The two counterexamples are of different
   kinds: (a) is an error in the argument, (b) is a standing condition the proof uses but the
   theorem omits.
   - **(a) Assumption 5 is a signed sum; this is a real error.** The proof bounds `Σ Cov · w` by
     a constant times `Σ Cov`, which needs absolute values. Counterexample
     (Lean, `nmr_signed_cov_counterexample_conforming`): `2(n + 1)` units in two groups, each unit
     matched to a partner in the other group, one fair coin treating every unit of one group,
     exposure "some neighbour treated" (so a unit is exposed exactly when its own group is the
     one not treated), outcomes `Ỹᵢ(1) = ±1` by group and `Ỹᵢ(0) = 0`. Positivity holds with
     probability `1/2`, the single network is correct, and the signed covariance sum is
     `∓(n + 1)/2 = o(n²)` for every pair of exposures. Yet `|τ̂_𝒜 − τ| = 1` at every assignment.
     The absolute covariance sum is of order `n²`. `pairwiseDependence_signedExample` states that the
     example satisfies Assumption 5 as printed.
   - **(b) Uniform overlap is an omitted standing condition.** The proof's constant `κ₂` with
     `1/p ≤ κ₂` presumes that exposure probabilities are bounded away from zero uniformly in `n`,
     a standard overlap condition the theorem does not state. Definition 1 gives positivity at
     each `n` only. This is an omitted assumption, not an error in the method. Counterexample
     (Lean, `nmr_positivity_counterexample_conforming`): `2(n + 1)` units in matched pairs,
     exactly one unit treated, uniformly, exposure "some neighbour treated", the same outcomes. Positivity
     holds, `Σᵢ Σ_{j≠i} |Cov| ≤ 1` (so Assumption 5 holds even with absolute values), and still
     `|τ̂_𝒜 − τ| = 1` at every assignment, since `pᵢ(1) = 1/(2(n + 1)) → 0`.
   - Smaller slip (by hand): `κ/κ₂` should be `κκ₂`, since `κ₂` bounds `1/p`. It does not matter for
     an `O(·)` bound. (An earlier version of this note also objected to `p(1 − p) ≤ 1/2`. That is
     withdrawn: `1/2` is a valid bound, if not the best one.)
   - **The same flaw in Web Appendix E.1** (by hand, from Lean results). The appendix says that
     results of Sävje (2023) can be adapted to give consistency for the expected exposure effect
     under bounded outcomes, positivity, Assumption 5, and limits on the dependence of
     specification errors. In example (a) the network is correct, so there are no specification
     errors, and the expected exposure effect is `τ` (`eeeOutcome_of_spec`), yet the error is 1 at
     every assignment. The conditions as listed are not enough. Whether Assumption 5 is equivalent
     to Sävje's Condition 3, as the paper says, was not checked against that paper.
   - **Repair, sufficient conditions** (Lean, `tendstoInProb_nmrMean`, `tendstoInProb_nmrEffect`):
     a correct network in
     `𝒜`, joint probabilities `p_i^{(𝒜)}(c) ≥ δ > 0` for all `n` and `i`, `|Ỹ| ≤ κ`, `n → ∞`, and
     `Σᵢ Σ_{j≠i} |Cov(Iᵢ(c), Iⱼ(c))| = o(n²)`. The finite-sample bound behind it is
     `Var(n μ̂_𝒜(c)) ≤ n κ²/δ + (κ/δ)² Σᵢ Σ_{j≠i} |Cov_ij|` (`Var_nmrTotal_le`), with the
     Chebyshev rate `nmrMean_tail_le`.
6. **Theorem 4 (CLT) is false as stated; the proof has a gap.**
   - **(G1) No variance lower bound.** The proof states `Var[τ̂] = O(n)` (read as
     `Var(n τ̂) = O(n)`), an upper bound, and concludes `n / Var^{3/2} → 0`, which does not follow: it needs a *lower* bound. A variance
     floor is a standard condition in dependency-graph CLTs, and the paper omits it.
     Counterexample (Lean, `nmr_clt_counterexample_conforming`): `2n + 2` units in
     matched pairs, independent fair-coin treatments, exposure "some neighbour treated" (the
     partner's treatment), one correct network, `Ỹ_0(1) = 1` and every other potential outcome
     `0`. Every stated hypothesis holds: the network is symmetric without self-loops, positivity
     is `1/2`, outcomes are bounded, and different units' exposures are independent (degree `0`
     in the paper's graph: `nmrCov_pairExample` gives zero covariance of the indicators for every
     pair of exposures, hence also Assumption 5; the Lean statement also exhibits a dependency graph
     of degree `1`).
     But `(2n + 2)² Var τ̂ = 1`, and the standardized estimator equals `±1` with probability
     `1/2` each for every `n`, so it does not converge to `N(0, 1)`.
   - **(G2) Pairwise dependence is not a dependency graph.** The paper joins `i` and `j` when
     `Iᵢ` and `Iⱼ` are dependent. Baldi and Rinott's CLT needs a graph in which non-adjacent
     *sets* of variables are independent. Counterexample (exact enumeration in Python,
     `test_clt_counterexample_pairwise`): `k` fair coins; units are the nonempty subsets `S` of
     `[k]`, with exposure the parity of the coins in `S`. The exposures are pairwise independent,
     so the paper's graph has no edges, and `Var(N τ̂) = N` with `N = 2ᵏ − 1`. Yet
     `P(T ≤ 0) = 2^{−k} → 0`, not `1/2`.
   - **Repair, sufficient conditions** (Lean, `tendsto_cdf_std_nmrEffect`): uniform joint positivity, bounded outcomes, a
     dependency graph for the unit contributions `nmrSummand` (Causalean's `DepGraph`: disjoint
     non-adjacent blocks are independent) with bounded degree, and a variance floor
     `n Var τ̂_𝒜 ≥ c₀ > 0` eventually. The proof applies Causalean's
     `dependency_studentized_cdf` (Rinott's bound).
7. **Theorem 5 (confidence intervals) is false as stated, in two independent ways.**
   - **(a) The degenerate example** (Lean, `nmr_ci_counterexample_conforming`,
     `nmr_ci_liminf_counterexample_varEst`): the example of finding 6 (G1). When unit 0's partner is
     untreated, every observed outcome is `0`, so `τ̂ = 0` and `Var̂ = 0`
     (`nmrVarEst_eq_zero_of_yr`: every term of the paper's estimator carries an observed outcome).
     The interval is then `{0}`, which misses `τ = 1/(2n + 2)`. Coverage is at most `1/2` for every
     `z` and every `n`, so the liminf is below `1 − α` for every `α < 1/2`. In Python the coverage is
     exactly `1/2` for `z ≥ 1/2` and `0` for `z < 1/2`.
   - **(b) Joint probabilities near zero** (exact computation in Python,
     `test_theorem5_counterexample_pairs` and `test_theorem5_counterexample_pairs_coverage`; the
     limit by hand; not in Lean). The proof says "by positivity and bounded potential outcomes, each
     `φ_ij` is bounded with probability one". The `φ_ij` contain `(p_ij − pᵢpⱼ)/p_ij`, and
     positivity bounds `1/pᵢ` at most, never `1/p_ij`. Take `m` independent matched pairs, exposure
     "partner treated", and within a pair both units exposed with probability `ε`, neither with
     probability `ε`, and exactly one, either way, with probability `1/2 − ε`, where `ε = m⁻³`.
     Outcomes are `Ỹ₁ = 1` and `Ỹ₂ = −1/2` at both exposures, so `τ = 0`. Every `pᵢ = 1/2`, every
     `p_ij > 0`, the dependency graph has degree 1, covariance sums are `O(n)`, and
     `n Var τ̂ → 9/2`, so the repaired Theorem 4 applies. `Var̂` is exactly unbiased, but a pair
     contributes `7 − 4ε/(1 − 2ε)` to `n² Var̂` on the two common cells and `1 + 1/ε` on the two
     rare ones, against a variance of `9 − 16ε`. With probability tending to 1 no rare cell occurs,
     so `Var̂/Var τ̂ → 7/9` in probability and the nominal 95% interval covers
     `P(|N| ≤ 1.96 √(7/9)) = 0.916` in the limit; the multinomial law gives 0.935, 0.923, and 0.917
     at `m = 50, 200, 800`.
   - **Severity.** Major. (b) is the same flaw, for the same estimator, as finding 9 of
     `docs/notes/aronow-samii-proof-check.md`, graded major there because the conclusion of a
     confidence-interval theorem fails. Nothing distinguishes this case: the theorem's conclusion is
     coverage of the interval that a practitioner computes, and it fails under uniform overlap, a
     dependency graph, and a variance floor.
   - **What would repair it.** A bound on `1/p_ij` over the pairs with `p_ij > 0`, on top of the
     repaired Theorem 4's conditions, with the dependency graph taken on the exposure indicators.
     `ExperimentLib/Papers/AronowSamii/WaldInterval.lean` proves the concentration step
     (`Var_sum_vhatPair_le`) and the coverage (`htEffect_wald_coverage`) for the same estimator under
     such a bound. It is not applied here: its bound on `1/pᵢ` would also cover the value "networks
     disagree" of the intersected mapping, which may have small probability, it assumes that
     `n Var τ̂` converges, and papers do not import each other. So the verdict stays
     `falseCounterexample`.
   - **What Lean proves** (`le_liminf_nmr_ci_coverage`, a side result). The last step of the paper's
     proof: under the hypotheses of the repaired CLT (with the variance floor at every `n`), if
     `P(Var̂ < (1 − η) Var τ̂_𝒜) → 0` for every `η > 0`, then the Wald interval has liminf coverage at
     least `1 − α`. It is not a repair, since example (b) violates that hypothesis and nothing else.
   - **Scale of the proof's bound** (by hand). The proof bounds `Var(Var̂)` by `O(n⁻² D²)` and
     concludes that `Var̂` concentrates. But `Var τ̂` is itself of order `1/n`, so concentration
     relative to it needs `Var(Var̂) = o(n⁻²)`. With bounded `φ_ij` and a dependency graph, the
     quadruple sum gives `O(D³/n³)`, which suffices, but the proof does not give it.
   - The conclusion "coverage `→ c ≥ 1 − α`" assumes the limit exists. The proof supports only
     `liminf ≥ 1 − α`.
8. **Proposition A.2's proof is correct but longer than needed** (Lean). The case analysis is replaced
   by one minimal-count argument (`exists_threshold_split`). Positivity of both networks implies
   `0 ≤ νᵢ < 1`, and positivity is used only on the side with the larger neighbourhood.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Thm 2 | corrected | major | The main unbiasedness claim of the NMR estimator is false under the stated per-network positivity (`nmr_joint_pos_counterexample_strict`: `E τ̂ = 2/3`, `τ = 1`). Joint positivity repairs it and is necessary. The theorem is stated for general mappings and designs; for the mapping (7) under full support it holds as printed. The gap carries over to Theorem 2(M) and to the asymptotic results. |
| Thm 3 | corrected | major | The consistency theorem is false as stated, from a real error (Assumption 5 is a signed sum where the proof needs absolute values) and an omitted standing condition (uniform overlap). A reader would conclude consistency in settings where `\|τ̂ − τ\| = 1` at every assignment. |
| Thm 4 | corrected | moderate | False as stated through a degenerate example (no variance floor) and a pairwise-versus-dependency-graph gap in the proof; both are standard conditions in dependency-graph CLTs, so the repair is routine. |
| Thm 5 | falseCounterexample | major | The coverage conclusion fails, and not only through Theorem 4's degenerate example: with uniform overlap, a degree-1 dependency graph, and a variance floor, `p_ij → 0` drives the nominal 95% interval to about 0.916 (finding 7b). Graded as Aronow and Samii's Proposition 6.2, the same flaw. No repair is proved here. Changed from moderate on 2026-12-24. |
| Web App. B Hájek bound | corrected | moderate | The printed bound is false under both readings (`wn_hajek_bound_counterexample_conforming`: the bound is `0`, the bias `1/8`); the Hartley–Ross bound holds. A secondary, appendix claim. |
| Thm 2(M) | corrected | moderate | The same joint-positivity gap as Theorem 2, in a secondary, appendix result (Web Appendix E.2). |
| Assumption 5 | asStated | moderate | A condition, not a claim, and formalized as printed, so the verdict changed from corrected on 2026-12-24. The signed covariance sum is too weak for Theorem 3 (finding 5a); `tendstoInProb_nmrMean` uses `Σ\|Cov\|` instead. |
| Thm 4 pairwise dependence (G2) | not formalized | none | Pairwise dependence is not a dependency graph; the same flaw as the Theorem 4 finding (counted there), checked by exact enumeration in Python only. |
| Prop. C.1 | asStated | nit | A typo in the indicator filter of the second term of `Var̂` (`p_ij(c_k, c_ℓ)` for `p_ij(c_ℓ)`); the conservative claim holds with the corrected estimator. |
| Thm 1 | asStated | remark | Holds without positivity and is sharp; Lean states it more generally and also with the paper's hypotheses. |
| Prop. A.2 | asStated | remark | The proof is correct; a minimal-count argument replaces the case analysis. |

## Assumption ledger

Hypotheses of the Lean statements that the paper does not state.

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Thm 2, Thm 2(M) (repairs) | joint positivity `p_i^{(𝒜)}(c) > 0` | The proof divides by it; necessary (`nmr_unbiased_iff`) | Omitted by the paper; finding 1 |
| Thm 2 (`thm_2_threshold`) | mapping (7) and a design with full support | Give joint positivity from per-network positivity | A special case that the paper's simulations satisfy |
| Web App. C variance and covariance, Prop. C.1 | joint positivity; for the covariance, `c_k ≠ c_l` | The displayed formulas divide by `p_i^{(𝒜)}`; the covariance display is for two exposures | Regularity: presupposed by the expressions |
| Prop. C.1 | the second filter of `Var̂` read as `p_ij(c_ℓ) > 0` | The printed `p_ij(c_k, c_ℓ)` is a typo | Reading (finding 4) |
| Web App. B (repair) | joint positivity, a nonempty population | `E V₂ = n` | Presupposed: the paper uses `E V₂ = n` |
| Prop. A.2 | none beyond the paper's; symmetry and `νᵢ ∈ [0, 1)` are not used | | Weaker than the paper's |
| Thm 3 (repair) | `p_i^{(𝒜)}(c) ≥ δ > 0` for all `n`, `i`; `Σ\|Cov\| = o(n²)` | Bound the variance (`Var_nmrTotal_le`) | Omitted by the paper; finding 5. Witness `witness_tendstoInProb_nmrEffect` |
| Thm 4 (repair) | uniform joint positivity; a dependency graph for the unit contributions; `n Var τ̂ ≥ c₀ > 0` | The dependency-graph CLT | Omitted by the paper; finding 6. Witness `witness_tendsto_cdf_std_nmrEffect` |
| Thm 5 (proof step) | the hypotheses of the Thm 4 repair, and `P(Var̂ < (1 − η) Var τ̂) → 0` | Coverage from the CLT | Claimed by the paper's proof but false for its `Var̂` in general; finding 7. Oracle-variance witness only |

## Not formalized

- **Concentration of `Var̂` (Theorem 5).** False as printed (finding 7b). Under a bound on `1/p_ij`
  it is proved for the same estimator in `ExperimentLib/Papers/AronowSamii/WaldInterval.lean`, and
  not carried over (finding 7 says what differs).
- **The second counterexample to Theorem 5 (finding 7b) in Lean.** The finite-`m` law is computed
  exactly in Python and the limit is by hand. A Lean proof needs the limit in probability of `Var̂`
  and the CLT for the pairs; (a) already shows in Lean that Theorem 5 is false as stated.
- **The consistency sentence of Web Appendix E.1.** It cites results to be adapted and states no
  theorem; the conditions it lists are not enough (finding 5).
- **The pairwise-dependence counterexample (G2) in Lean.** It is checked by exact enumeration in
  Python for small `k`. A Lean proof needs the parity design's pairwise independence and the exact
  tail probability `2^{−k}`; G1 already shows Theorem 4 is false as stated.
- **The growing-degree relaxation** after Assumption 6 ("`κ₃` may grow at a sub-linear rate").
  It is a remark without a precise rate.
- **Covariate adjustment** (§5.1) makes no formal claim.
- **Simulations and data analysis** (§6, §7, Web Appendix F).

## Upstream search

`scripts/find-upstream.py`, logs
`~/data/experiment-lib/logs/upstream-search/2026-12-24-weinstein-nevo-fixes.txt` and
`2026-12-24-wn-rederiv-varhat.txt`.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Horvitz–Thompson variance and covariance for an exposure mapping | present | Causalean `Var_htTotal`, `Cov_htTotal`, used through `nmrTotal_eq_htTotal` |
| Young-corrected conservative variance estimator | present | Causalean `ExposureMappingInterference/Variance/Conservative.lean` (`htEffectVarEstA`, `E_htEffectVarEstA_ge`), for two distinct exposures. The case of equal exposures is proved here (`htEffectVarEstA_self_nonneg`) |
| Hartley–Ross bias bound | present | `abs_hajekMean_bias_le` (`ExperimentLib/Core/Exposure/ExposureHajek.lean`) |
| Dependency-graph CLT | present | Causalean `DesignBased/DependencyCLT.lean` (`dependency_studentized_cdf`), used for Theorem 4 |
| Conservative Wald coverage from a CLT | present | Causalean `DesignBased/WaldCoverage.lean` (`conservative_wald_liminf_of_feasible_studentized_cdf`), with the undershoot as a hypothesis |
| Variance of a double sum over a dependency graph | present | Causalean `DesignBased/EdgeVarianceBound.lean` (`var_edge_sum_le`) |
| Concentration of this `Var̂` | partial | `Var_sum_vhatPair_le`, `Pr_undershoot_le`, `htEffect_wald_coverage` (`ExperimentLib/Papers/AronowSamii/WaldInterval.lean`): the same estimator, under a bound on `1/p_ij`, a bound on `1/pᵢ` at every exposure, and a limit for `n Var τ̂` |
| Failure of the CLT for pairwise independent units (G2) | not searched | A counterexample of this note's own, checked in Python |

## Modules

| File | Lines | Content |
|---|---|---|
| `WeinsteinNevo.lean` | 797 | Definitions 1–2, Assumption 1; Theorem 1 with exact bias and sharpness; Corollary 1; the NMR estimator; Theorem 2, its counterexamples and repairs; `nmr_unbiased_iff` |
| `Variance.lean` | 478 | NMR as HT for the intersected mapping (`nmrExpo`); variance and covariance; Proposition C.1; `nmrVarEst_eq_zero_of_yr`; NMR Hájek, `nmr_hajek_bias_le`, `wn_hajek_bound_counterexample` |
| `Uniqueness.lean` | 366 | Assumption A.3, Propositions A.1 and A.2, `wn_threshold_unique`; joint positivity for the mapping (7) under full support |
| `ExposureRobust.lean` | 183 | Web Appendix E: expected exposure effects, the EMR estimator, Theorem 2(M) and its counterexample |
| `WeinsteinNevoAsymptotic.lean` | 760 | `nmrCov`, `PairwiseDependence`, `Var_nmrTotal_le`, `nmrMean_tail_le`; repaired Theorem 3; both Theorem 3 counterexamples; `nmrSummand` and repaired Theorem 4 |
| `CLTCounterexample.lean` | 331 | the G1 example; Theorem 4 and Theorem 5 counterexamples; `wnOwnDep` (dependency graph for own-treatment exposure) |
| `Confidence.lean` | 103 | the coverage step of Theorem 5 via `conservative_wald_liminf_of_feasible_studentized_cdf` |
| `Conforming.lean` | 506 | `matchAdj`, `nbrAny`, the congruence lemmas, `DepGraph.ofEq`; the counterexamples to Theorems 3, 4, 5 and the Hájek bound in paper-conforming networks |
| `StatedHypotheses.lean` | 80 | Assumptions 5 and 6 in the conforming counterexamples; Theorem 5's counterexample with the paper's `Var̂` |
| `Witness.lean` | 289 | non-vacuity: two networks (one misspecified) with joint positivity for Theorems 1–2; the constant-effect sequence (`δ = 1/2`, `κ = 1`, zero covariances, degree 1, `n Var τ̂ = 1`) for Theorems 3–5 |

## Review

Independent re-derivation (2026-12-24, report
`~/data/experiment-lib/logs/jrn-714/batch-9/weinstein-nevo-rederivation.md`): every "false" verdict
reproduced from the LaTeX; finding 7(b), the Theorem 2 caveat, the diverging Hájek bound, and the
Web Appendix E.1 remark are its additions, each checked again before it was applied. Back-translation
(2026-12-24, fresh context, `weinstein-nevo-backtranslation.md` and `weinstein-nevo-grades-report.md`
in the same folder): two drifts (Assumptions A.3 and 5) and one assumed crux (Theorem 5), all
resolved. The grades of the aliases added or changed after that review (`assA3`,
`prop_A_1_of_ass_3`, `prop_A_2_ass_3`, `ass5`, `prop_C_1`, `thm_2_threshold_joint_pos`,
`thm_2_threshold`, `thm_3_counterexample_ass_5`, `thm_4_counterexample_cov`, `thm_5_repaired`,
`thm_5_varEst_zero`, `thm_5_counterexample_varEst`) were written by the agent that made the changes.
A second reader then graded them from the Lean on 2026-12-24 and agreed with every grade.

## Verification

Run on 2026-12-24, after the review was applied:

- `scripts/lake-locked.sh build ExperimentLib.Papers.WeinsteinNevo.Paper`: succeeds. No full build
  was run.
- `scripts/axcheck.sh WeinsteinNevo`: 76 of 76 aliases use only `propext`, `Classical.choice`, and
  `Quot.sound`; none is flagged vacuous and no witness is missing.
- `pytest tests/test_exact_weinstein_nevo.py`: 523 passed, 18 skipped (the skips are instances where
  joint positivity fails, carried over from the older mirror). The checks cover Theorem 1 and its
  sharpness, the exact bias, Theorem 2 and every counterexample above, Propositions A.1, A.2, and
  C.1, the Hájek bound and its Hartley–Ross repair, Web Appendix E, the variance bound behind
  repaired Theorem 3, the Theorem 3, 4, and 5 counterexamples (including G2 and 7(b)), their matching
  (conforming) versions, and the witnesses.
- `check-note-outline.py`, `check-outline-coverage.py`, `check-grades.py`, and `check-sketches.py`
  pass with `--require`.

## Statement grades

Back-translations use `pi_i^theta(c)` for the exposure probability under network `theta`, `p_i(c)` and
`p_ij(c,c')` for the joint probabilities under all networks, `Yt` for the exposure-level outcomes, and
"Correct" for Definition 2. Division by zero is 0.

```yaml
- alias: "def_1"
  label: "Definition 1"
  grade: "matched"
  back_translation: |
    Definition. A network theta satisfies positivity under the design and exposure map f when
    pi_i^theta(c) > 0 for every unit i and every c in C.
- alias: "def_2"
  label: "Definition 2"
  grade: "matched"
  back_translation: |
    Definition. theta correctly specifies the outcomes Y_i(w) through the table Yt when theta
    satisfies positivity and Y_i(w) = Yt_i(f(w, theta_i)) for every unit i and every assignment w.
- alias: "ass_1"
  label: "Assumption 1"
  grade: "matched"
  back_translation: |
    C finite. If Specifies(theta) (positivity not needed), then for every unit i and assignment w,
    Y_i(w) = sum over c in C of 1{f(w, theta_i) = c} Yt_i(c).
- alias: "ass_1_obs_eq"
  label: "Assumption 1"
  grade: "side result"
  back_translation: |
    If theta1 and theta2 both specify the same Y through the same Yt, then for every i and w,
    Yt_i(f(w, theta1_i)) = Yt_i(f(w, theta2_i)).
- alias: "thm_1"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    Let theta* specify Y, let |Yt_i(c)| ≤ kappa for all i, c. For any network theta (specified
    network) and any exposure c, with muhat_theta(c) = (1/n) sum_i 1{C_i^theta = c} Y_i / pi_i^theta(c),
      |E muhat_theta(c) - mu(c)| ≤ (2 kappa / n) sum_i (1 - q_i),
    where q_i = Pr(C_i^{theta*} = c and C_i^theta = c) / pi_i^theta(c), taken as 0 when
    pi_i^theta(c) = 0. No positivity is assumed for theta* or theta; C may be any set.
- alias: "thm_1_paper"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    Same conclusion as thm_1, assuming Correct(theta*), Positive(theta), and |Yt| ≤ kappa.
- alias: "thm_1_sharp"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    For any networks theta*, theta, exposure c, and any real kappa, if pi_i^theta(c) ≠ 0 for all
    i: take Yt_i(c) = -kappa and Yt_i(c') = kappa for c' ≠ c, and observed outcomes generated
    through theta*. Then (signed, no absolute value)
      E muhat_theta(c) - mu(c) = (2 kappa / n) sum_i (1 - q_i), q_i as in thm_1.
- alias: "thm_1_sharp_exists"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    For any design, f, theta*, theta, c, kappa ≥ 0 with pi_i^theta(c) ≠ 0 for all i, there is a
    table Yt with |Yt| ≤ kappa, specified by theta* (with Y generated from it), such that
    |E muhat_theta(c) - mu(c)| = (2 kappa / n) sum_i (1 - q_i).
- alias: "thm_1_not_sharp"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    Let theta* specify Y, |Yt| ≤ kappa with kappa > 0, and let some unit i0 have
    pi_{i0}^theta(c) = 0. Then |E muhat_theta(c) - mu(c)| < (2 kappa / n) sum_i (1 - q_i), strictly.
- alias: "webapp_A_effect_bound"
  label: "Web Appendix A effect bound"
  grade: "matched"
  back_translation: |
    Let theta* specify Y, |Yt| ≤ kappa. For any theta and exposures c_l, c_k, with
    tauhat_theta = muhat_theta(c_l) - muhat_theta(c_k) (HT, single network theta),
      |E tauhat_theta - tau(c_l,c_k)| ≤ (2 kappa / n) sum_i [(1 - q_i(c_l)) + (1 - q_i(c_k))].
    No positivity; c_l, c_k need not differ.
- alias: "webapp_A_exact_bias_mean"
  label: "Web Appendix A exact bias"
  grade: "matched"
  back_translation: |
    C finite. If theta* specifies Y, then for any theta and c,
      E muhat_theta(c) = (1/n) sum_i sum_{c'} r_i(c' | c) Yt_i(c'),
    r_i(c'|c) = Pr(C_i^{theta*} = c', C_i^theta = c) / pi_i^theta(c) (0 if pi_i^theta(c) = 0).
    No positivity or boundedness.
- alias: "webapp_A_exact_bias_effect"
  label: "Web Appendix A exact bias"
  grade: "matched"
  back_translation: |
    C finite, theta* specifies Y. For any theta, c_l, c_k:
      E tauhat_theta = tau(c_l,c_k) + (1/n) sum_i sum_{c'} [qq_i(c'|c_l) - qq_i(c'|c_k)] Yt_i(c'),
    where qq_i(c'|c) = r_i(c'|c) - 1{c' = c}.
- alias: "webappABiasWeight"
  label: "Web Appendix A exact bias"
  grade: "matched"
  back_translation: |
    Definition. The weight of unit i is r_i(c'|c) - 1{c' = c}, with
    r_i(c'|c) = Pr(C_i^{theta*} = c', C_i^theta = c) / Pr(C_i^theta = c).
- alias: "webapp_A_bias_indep"
  label: "Web Appendix A exact bias"
  grade: "matched"
  back_translation: |
    C finite. If theta1 and theta2 both specify Y, then for any theta and c,
    (1/n) sum_i sum_{c'} r_i^{theta1}(c'|c) Yt_i(c') equals the same expression with theta2
    (that is, the exact expectation of muhat_theta(c) does not depend on which specifying network
    is used in the formula).
- alias: "cor_1"
  label: "Corollary 1"
  grade: "matched"
  back_translation: |
    If theta specifies Y and pi_i^theta(c) ≠ 0 for every i, then E muhat_theta(c) = mu(c).
    Positivity is needed only at c; no boundedness.
- alias: "cor_1_cond_self"
  label: "Corollary 1"
  grade: "side result"
  back_translation: |
    If pi_i^theta(c) ≠ 0 then Pr(C_i^theta = c, C_i^theta = c) / pi_i^theta(c) = 1.
- alias: "thm_2_counterexample"
  label: "Theorem 2"
  grade: "counterexample"
  back_translation: |
    Three units 0,1,2. Omega = {0,1}^2 uniform, treatments (w1, w2, not w2). Exposure: 1 if some
    neighbour is treated. A1 is the path 0-1-2; A2 has edges 0-2 and 1-2. Yt identically 1,
    observed through A1. Then: A1 and A2 are both positive; A1 is Correct; p_0(c) = 0 for c in
    {0,1}; and for both c, E muhat_{A1,A2}(c) = 2/3 while mu(c) = 1.
- alias: "thm_2_counterexample_strict"
  label: "Theorem 2"
  grade: "counterexample"
  back_translation: |
    Same design, exposure and networks. Yt_u(c) = 1{c = 1}, observed through A1. Then A1 and A2
    are positive; A1 is Correct; A2 does not specify the outcomes; I_0(c)(w) = 0 for all c, w;
    E tauhat_{A1,A2}(1,0) = 2/3; and tau(1,0) = 1.
- alias: "thm_2_counterexample_blind"
  label: "Theorem 2"
  grade: "side result"
  back_translation: |
    In the same design and networks: for any two tables Yt, Yt' agreeing on units 1 and 2, any
    real r, any c and w, the quantity (1/3) sum_u I_u(c)(w) w_u Y_u(w), with w_u = 1/p_u(c) for
    u = 1,2 and w_0 = r, is the same whether the outcomes come from Yt or Yt' (through A1).
- alias: "thm_2"
  label: "Theorem 2"
  grade: "repair"
  back_translation: |
    If some network theta^m of the collection specifies Y and p_i(c) ≠ 0 (joint probability under
    ALL networks) for every i, then E muhat_A(c) = mu(c). No per-network positivity, no
    boundedness.
- alias: "thm_2_effect"
  label: "Theorem 2"
  grade: "repair"
  back_translation: |
    If some theta^m specifies Y and p_i(c_l) ≠ 0, p_i(c_k) ≠ 0 for all i, then
    E tauhat_A(c_l,c_k) = tau(c_l,c_k).
- alias: "thm_2_repaired"
  label: "Theorem 2"
  grade: "repair"
  back_translation: |
    Every theta^m in the collection is positive; one, theta^{m0}, is Correct; and p_i(c) > 0 for
    every i. Then E muhat_A(c) = mu(c).
- alias: "thm_2_effect_repaired"
  label: "Theorem 2"
  grade: "repair"
  back_translation: |
    Every theta^m positive; one Correct; p_i(c_l) > 0 and p_i(c_k) > 0 for every i. Then
    E tauhat_A(c_l,c_k) = tau(c_l,c_k).
- alias: "thm_2_iff"
  label: "Theorem 2"
  grade: "side result"
  back_translation: |
    Fix a collection, an index m, and an exposure c. "For every table Yt, with outcomes generated
    through theta^m, E muhat_A(c) = mu(c)" holds if and only if p_i(c) ≠ 0 for every unit i.
- alias: "thm_2_expectation"
  label: "Theorem 2"
  grade: "side result"
  back_translation: |
    If some theta^m specifies Y, then
      E muhat_A(c) = (1/n) sum over units with p_i(c) ≠ 0 of Yt_i(c).
    The divisor is n, the total number of units.
- alias: "thm_2_threshold_joint_pos"
  label: "Theorem 2"
  grade: "side result"
  back_translation: |
    Units I finite, treatments z in {0,1}^I, a design with D(z) > 0 for every z, thresholds nu_i, exposure
    (z_i, 1{share of treated neighbours > nu_i}), and a finite collection of networks, none with a self-loop.
    If each network gives every unit each of the four exposures with positive probability, then for every unit i
    and exposure c the probability that all networks give unit i exposure c is positive.
- alias: "thm_2_threshold"
  label: "Theorem 2"
  grade: "repair"
  back_translation: |
    In the setting of thm_2_threshold_joint_pos, if one network of the collection is Correct for Y, then
    E muhat_A(c) = mu(c) for each of the four exposures c. The hypotheses are the paper's, for one mapping and
    for designs with full support; joint positivity is not assumed.
- alias: "webapp_B_hajek_counterexample_conforming"
  label: "Web Appendix B Hájek bound"
  grade: "counterexample"
  back_translation: |
    Two units matched to each other (symmetric adjacency, no self-loops). Omega = {0,1} with
    probabilities 1/4, 3/4; at w the treated unit is the partner of w. Exposure: some neighbour
    treated, so unit i is exposed iff w = i. Yt_i(1) = 1/4 for i=0, 3/4 for i=1; Yt_i(0) = 0.
    With V1 = sum_i I_i(1) Y_i / p_i(1), V2 = sum_i I_i(1)/p_i(1), muH = V1/V2: the network is
    Correct; V1(w) = 1 for all w; sqrt(Var V1 * Var V2) = 0; E muH - mu(1) = 1/8; and
    |muH(w) - mu(1)| = 1/4 for every w.
- alias: "webapp_B_hajek_counterexample"
  label: "Web Appendix B Hájek bound"
  grade: "side result"
  back_translation: |
    Same design; exposure is the unit's own treatment (unit w treated; each unit's trait is
    itself), same Yt. The network is Correct; V1 = 1 at every w; sqrt(Var V1 * Var V2) = 0;
    E muH - mu(1) = 1/8; |muH(w) - mu(1)| = 1/4 for every w.
    The exposure is the unit's own treatment, which needs a self-loop in the paper's model.
- alias: "webapp_B_hajek_bias_le"
  label: "Web Appendix B Hájek bound"
  grade: "repair"
  back_translation: |
    I nonempty, some theta^m specifies Y, p_i(c) > 0 for all i. With muH(c) = T(c)/W(c),
    W(c) = sum_i I_i(c)/p_i(c):
      |E muH(c) - mu(c)| ≤ sqrt( Var(W(c)/n) * Var(muH(c)) ).
    This bounds the bias, not the realised deviation.
- alias: "webapp_B_hajek_eq"
  label: "Web Appendix B Hájek bound"
  grade: "side result"
  back_translation: |
    If some theta^m specifies Y, then for any reference index m0, muH_A(c) (as functions of w)
    equals the Hájek estimator of the single "intersected" exposure map (exposure c' if all
    networks give c', otherwise 'none') at exposure c, with outcomes Yt_i(c') at c' and 0 at none.
- alias: "webapp_C_var"
  label: "Web Appendix C variance"
  grade: "matched"
  back_translation: |
    If some theta^m specifies Y, then
      Var T(c) = sum_i p_i (1 - p_i) (Yt_i(c)/p_i)^2
               + sum_{i ≠ j} (p_ij - p_i p_j) (Yt_i(c)/p_i)(Yt_j(c)/p_j),
    with p_i = p_i(c), p_ij = p_ij(c,c). This is the variance of the total (n^2 times that of the
    mean). No positivity assumed.
- alias: "webapp_C_cov"
  label: "Web Appendix C variance"
  grade: "regularity"
  back_translation: |
    Some theta^m specifies Y, c_k ≠ c_l, p_i(c_k) ≠ 0 and p_i(c_l) ≠ 0 for all i. Then
      Cov(T(c_k), T(c_l)) = sum_{i ≠ j} (p_ij(c_k,c_l) - p_i(c_k) p_j(c_l))
                              (Yt_i(c_k)/p_i(c_k)) (Yt_j(c_l)/p_j(c_l))
                            - sum_i Yt_i(c_k) Yt_i(c_l).
- alias: "webapp_C_var_paper"
  label: "Web Appendix C variance"
  grade: "regularity"
  back_translation: |
    Some theta^m specifies Y and p_i(c) ≠ 0 for all i. Then
      Var T(c) = sum_i p_i(1-p_i)(Yt_i/p_i)^2
        + sum_i sum_{j ≠ i, p_ij > 0} (p_ij - p_i p_j) Yt_i Yt_j/(p_i p_j)
        - sum_i sum_{j ≠ i, p_ij = 0} Yt_i Yt_j,
    all at exposure c.
- alias: "webapp_C_cov_paper"
  label: "Web Appendix C variance"
  grade: "regularity"
  back_translation: |
    Some theta^m specifies Y, c_k ≠ c_l, joint positivity at both. Then
      Cov(T(c_k), T(c_l)) = sum_i sum_{j ≠ i, p_ij > 0} (p_ij - p_i(c_k)p_j(c_l))
                              Yt_i(c_k) Yt_j(c_l) / (p_i(c_k) p_j(c_l))
                            - sum_i sum_{all j with p_ij = 0} Yt_i(c_k) Yt_j(c_l),
    p_ij = p_ij(c_k,c_l). The second sum includes j = i.
- alias: "prop_C_1"
  label: "Proposition C.1"
  grade: "regularity"
  back_translation: |
    Some theta^m specifies Y, p_i(c_l) ≠ 0 and p_i(c_k) ≠ 0 for all i. Then
    Var tauhat_A(c_l,c_k) ≤ E[Vhat], where, writing pi_i(c) = p_i(c), J_i(c) = I_i(c)(w),
    O_i = the intersected-exposure outcome (Yt_i(c) when all networks give c, else 0),
      V(c)  = sum_i J_i(c)(1 - pi_i(c))(O_i/pi_i(c))^2
              + sum_{i ≠ j} J_i(c)J_j(c) [(p_ij(c,c) - pi_i pi_j)/p_ij(c,c)] (O_i/pi_i)(O_j/pi_j),
      A2(c) = sum_{i ≠ j} 1{p_ij(c,c)=0} [J_i O_i^2/(2 pi_i) + J_j O_j^2/(2 pi_j)],
      Co    = sum_{i ≠ j} J_i(c_l)J_j(c_k) [(p_ij(c_l,c_k) - pi_i(c_l)pi_j(c_k))/p_ij(c_l,c_k)]
                (O_i/pi_i(c_l))(O_j/pi_j(c_k))
              - sum_{all i,j} 1{p_ij(c_l,c_k)=0} [J_i(c_l)O_i^2/(2 pi_i(c_l)) + J_j(c_k)O_j^2/(2 pi_j(c_k))],
      Vhat  = [V(c_l) + A2(c_l) + V(c_k) + A2(c_k) - 2 Co] / n^2.
    The case c_l = c_k is allowed. Joint positivity is presupposed by the formulas, which divide by p_i(c).
- alias: "assA3Distinguishable"
  label: "Assumption A.3"
  grade: "matched"
  back_translation: |
    Definition. theta and theta' are distinguishable under f when there exist an assignment w and a
    unit i with f(w, theta_i) ≠ f(w, theta'_i).
- alias: "assA3"
  label: "Assumption A.3"
  grade: "matched"
  back_translation: |
    Definition. Fix a design D and a set N of admissible networks (trait maps). f distinguishes the networks
    of N when any two distinct members of N that both satisfy positivity are distinguishable (some assignment
    and unit with different exposures). No positive probability is required of the assignment. With N the set
    of undirected networks this is the paper's assumption.
- alias: "prop_A_1"
  label: "Proposition A.1"
  grade: "matched"
  back_translation: |
    Suppose that if theta ≠ theta' then they are distinguishable; each c → Yt_i(c) is injective;
    and theta, theta' both specify Y. Then theta = theta'. No positivity.
- alias: "prop_A_1_of_ass_3"
  label: "Proposition A.1"
  grade: "matched"
  back_translation: |
    Suppose f distinguishes the networks of an admissible set N under D (assA3), theta and theta' are in N,
    each Yt_i is injective, and theta and theta' are both Correct. Then theta = theta'.
- alias: "prop_A_2_split"
  label: "Proposition A.2"
  grade: "side result"
  back_translation: |
    For distinct finite sets S ≠ S' and nu ≥ 0, with share(T,S) = |T ∩ S|/|S| (0 if S empty): if
    some T has share(T,S) > nu and some T has share(T,S') > nu, then there is T contained in
    S ∪ S' for which exactly one of share(T,S) > nu, share(T,S') > nu holds.
- alias: "propA2Expo"
  label: "Proposition A.2"
  grade: "matched"
  back_translation: |
    Definition. For thresholds nu_i, binary treatments z, and a unit's trait (j, N): the exposure
    is the pair (z_j, 1{ |{k in N : z_k = 1}|/|N| > nu_j }).
- alias: "prop_A_2"
  label: "Proposition A.2"
  grade: "matched"
  back_translation: |
    Units I finite; any design on {0,1}^I; any real thresholds nu; neighbour sets N, N' with i not
    in N_i or N'_i (no symmetry required). Under the threshold exposure, if both networks give
    every unit each of the four exposures with positive probability and N ≠ N', then some
    assignment z and unit i have different exposures under N and N'.
- alias: "prop_A_2_ass_3"
  label: "Proposition A.2"
  grade: "matched"
  back_translation: |
    For any design on {0,1}^I and any real thresholds nu, the threshold exposure mapping distinguishes the
    undirected networks (assA3 with N the symmetric neighbour-set families without self-loops): two distinct
    ones that both satisfy positivity give some unit different exposures at some assignment.
- alias: "prop_A_2_unique"
  label: "Proposition A.2"
  grade: "side result"
  back_translation: |
    Same setting. If each Yt_i is injective on the four exposures and two self-loop-free networks
    N, N' are both Correct for Y, then N = N'.
- alias: "ass5"
  label: "Assumption 5"
  grade: "matched"
  back_translation: |
    Definition. Along a sequence of designs, populations, exposure maps into a common C, and collections of
    networks: for every pair of exposures c, c', (sum_i sum_{j ≠ i} [p_ij(c,c') - p_i(c) p_j(c')]) / |I_n|^2
    tends to 0. The sum is signed, with no absolute values.
- alias: "thm_3_counterexample_signed"
  label: "Theorem 3"
  grade: "side result"
  back_translation: |
    For every n, 2(n+1) units in two groups g of size n+1, one fair coin w. Exposure of a unit in
    group g is 1{w = g}. Yt_i(1) = +1 or -1 by group, Yt_i(0) = 0. Then: p_i(c) = 1/2; the single
    network is Correct; |Yt| ≤ 1; for every c, c', (sum_{i ≠ j} Cov_ij(c,c'))/(2n+2)^2 → 0
    (signed sum, no absolute values); |tauhat(1,0) - tau(1,0)| = 1 at every n and w; hence
    tauhat - tau does not converge to 0 in probability.
- alias: "thm_3_counterexample_signed_conforming"
  label: "Theorem 3"
  grade: "counterexample"
  back_translation: |
    Same population, unit (g,k) matched to (not g,k): symmetric adjacency, no self-loops. Coin w
    treats all of group (not w); exposure is "some neighbour treated". All the conclusions of
    thm_3_counterexample_signed hold (p = 1/2, Correct, bounded, signed covariance sum o(n^2),
    error exactly 1, no convergence in probability).
- alias: "thm_3_counterexample_ass_5"
  label: "Theorem 3"
  grade: "side result"
  back_translation: |
    The example of thm_3_counterexample_signed_conforming satisfies ass5: for every pair of exposures the signed
    off-diagonal covariance sum over the squared population size tends to 0.
- alias: "thm_3_counterexample_positivity"
  label: "Theorem 3"
  grade: "side result"
  back_translation: |
    For every n, 2(n+1) units, exactly one treated, chosen uniformly; exposure = own treatment.
    Same Yt. Then: the network is positive and Correct; |Yt| ≤ 1; for every c, c',
    sum_{i ≠ j} |Cov_ij(c,c')| ≤ 1; |tauhat(1,0) - tau(1,0)| = 1 at every assignment; no
    convergence in probability.
- alias: "thm_3_counterexample_positivity_conforming"
  label: "Theorem 3"
  grade: "counterexample"
  back_translation: |
    Same with a perfect matching (symmetric, no self-loops), the one treated unit being the partner
    of the drawn unit, exposure "some neighbour treated". Same conclusions: positive, Correct,
    bounded, absolute covariance sum ≤ 1, error exactly 1, no convergence in probability.
- alias: "thm_3_var_le"
  label: "Theorem 3"
  grade: "side result"
  back_translation: |
    Some theta^m specifies Y; delta > 0 with p_i(c) ≥ delta for all i; |Yt_i(c)| ≤ kappa for all
    i. Then Var T(c) ≤ n kappa^2/delta + (kappa/delta)^2 sum_{i ≠ j} |Cov_ij(c,c)|.
- alias: "thm_3_tail_le"
  label: "Theorem 3"
  grade: "side result"
  back_translation: |
    Same hypotheses, n > 0, eps > 0:
    Pr(|muhat_A(c) - mu(c)| ≥ eps) ≤
      (kappa^2/(delta n) + (kappa/delta)^2 sum_{i ≠ j} |Cov_ij(c,c)| / n^2) / eps^2.
- alias: "thm_3_repaired"
  label: "Theorem 3"
  grade: "repair"
  back_translation: |
    A sequence of designs, populations, exposure maps into a common C, and collections, with a
    specifying network at each index. Suppose a fixed delta > 0 bounds p_i(c) below for all n, i;
    |Yt_i(c)| ≤ kappa uniformly; population size → infinity; and
    (sum_{i ≠ j} |Cov_ij(c,c)|)/|I_n|^2 → 0. Then for every eps > 0,
    Pr(|muhat_A(c) - mu_n(c)| ≥ eps) → 0.
- alias: "thm_3_effect_repaired"
  label: "Theorem 3"
  grade: "repair"
  back_translation: |
    Same, with uniform joint positivity at c_l and c_k, |Yt| ≤ kappa at all exposures, and the
    absolute covariance condition at (c_l,c_l) and at (c_k,c_k). Then
    tauhat_A(c_l,c_k) - tau_n(c_l,c_k) → 0 in probability.
- alias: "thm_4_counterexample_degenerate"
  label: "Theorem 4"
  grade: "side result"
  back_translation: |
    For every n, n+1 units with independent fair-coin treatments, exposure = own treatment,
    Yt_0(1) = 1 and all other values 0. Then: p_i(c) = 1/2; the network specifies Y; |Yt| ≤ 1;
    the centred unit contributions have a dependency graph (only self-edges) with neighbourhoods of
    size ≤ 1; (n+1)^2 Var tauhat(1,0) = 1; and it is false that for every s,
    Pr((tauhat - tau)/sqrt(Var tauhat) ≤ s) → Phi(s).
- alias: "thm_4_counterexample_degenerate_conforming"
  label: "Theorem 4"
  grade: "counterexample"
  back_translation: |
    2n+2 units in matched pairs (symmetric, no self-loops), independent fair treatments, exposure
    "some neighbour treated", Yt_0(1) = 1 and others 0. Then: every treatment has marginal 1/2;
    p_i(c) = 1/2; the network specifies Y; |Yt| ≤ 1; dependency graph with neighbourhoods ≤ 1;
    (2n+2)^2 Var tauhat = 1; and the standardized tauhat does not have CDF converging pointwise to
    Phi along this sequence.
    The dependency graph is for the centred contributions X_i, which are identically zero for units other than unit 0. Zero covariance of the exposure indicators, hence Assumption 5 and an edgeless paper graph, is the separate alias thm_4_counterexample_cov.
- alias: "thm_4_counterexample_cov"
  label: "Theorem 4"
  grade: "side result"
  back_translation: |
    In the example of thm_4_counterexample_degenerate_conforming, for i ≠ j and any exposures c, c',
    p_ij(c,c') - p_i(c) p_j(c') = 0. For two indicators this is independence, so the paper's graph has no edges.
- alias: "thm_4_repaired"
  label: "Theorem 4"
  grade: "repair"
  back_translation: |
    A sequence with a specifying network at each n; uniform delta > 0 with p_i(c_l), p_i(c_k) ≥
    delta; |Yt| ≤ kappa; the variables
      X_i = I_i(c_l)Y_i/p_i(c_l) - I_i(c_k)Y_i/p_i(c_k) - (Yt_i(c_l) - Yt_i(c_k))
    admit a dependency graph (non-adjacent index sets give independent vectors) with closed
    neighbourhoods of size ≤ Dmax; there is c0 > 0 with |I_n| Var tauhat_A ≥ c0 eventually; and
    |I_n| → infinity. Then for every s,
    Pr((tauhat_A - tau_n)/sqrt(Var tauhat_A) ≤ s) → Phi(s).
- alias: "thm_5_counterexample_conforming"
  label: "Theorem 5"
  grade: "counterexample"
  back_translation: |
    The matched-pairs example above, any n. Let vhat be any real function of the assignment that
    equals 0 whenever all observed outcomes are 0. For every real z,
    Pr(|tau - tauhat(1,0)| ≤ z sqrt(vhat)) ≤ 1/2.
    The paper's variance estimator satisfies the hypothesis (thm_5_varEst_zero).
- alias: "thm_5_counterexample_conforming_liminf"
  label: "Theorem 5"
  grade: "counterexample"
  back_translation: |
    Same example; vhat_n vanishing when all observed outcomes vanish, any z, any alpha < 1/2:
    it is false that 1 - alpha ≤ liminf_n Pr(|tau - tauhat| ≤ z sqrt(vhat_n)).
    The instance with the paper's variance estimator is thm_5_counterexample_varEst.
- alias: "thm_5_varEst_zero"
  label: "Theorem 5"
  grade: "side result"
  back_translation: |
    If some theta^m specifies Y and Y_i(w) = 0 for every unit i at an assignment w, then the variance estimator
    Vhat of prop_C_1 is 0 at w, for any two exposures. No positivity.
- alias: "thm_5_counterexample_varEst"
  label: "Theorem 5"
  grade: "counterexample"
  back_translation: |
    In the matched-pairs example of thm_5_counterexample_conforming, with Vhat the estimator of prop_C_1 for
    exposures 1 and 0: for every real z and every alpha < 1/2 it is false that
    1 - alpha ≤ liminf_n Pr(|tau - tauhat(1,0)| ≤ z sqrt(Vhat)).
- alias: "thm_5_repaired"
  label: "Theorem 5"
  grade: "side result"
  back_translation: |
    Under the hypotheses of thm_4_repaired, but with |I_n| Var tauhat_A ≥ c0 > 0 at EVERY n: let
    vhat_n be any function of the assignment such that for every eta > 0,
    Pr(vhat_n < (1 - eta) Var tauhat_A) → 0. Then for alpha, z with z ≥ 0 and Phi(z) = 1 - alpha/2,
    liminf_n Pr(|tau_n - tauhat_A| ≤ z sqrt(vhat_n)) ≥ 1 - alpha.
    The hypothesis on vhat is the concentration step that the paper argues in Web Appendix D and that can
    fail for its estimator. The statement is the last step of the paper's proof, not a version of the theorem.
- alias: "webappE1Outcome"
  label: "Web Appendix E.1"
  grade: "matched"
  back_translation: |
    Definition. Ybar_i(c) = E[I_i(c) Y_i] / p_i(c), for arbitrary observed outcomes Y.
- alias: "webapp_E1_mean"
  label: "Web Appendix E.1"
  grade: "matched"
  back_translation: |
    For any collection, any outcome functions, and any c (no specification or positivity):
    E muhat_A(c) = (1/n) sum_i Ybar_i(c).
- alias: "webapp_E1_effect"
  label: "Web Appendix E.1"
  grade: "matched"
  back_translation: |
    E tauhat_A(c_l,c_k) = (1/n) sum_i Ybar_i(c_l) - (1/n) sum_i Ybar_i(c_k), with no assumptions.
- alias: "webapp_E1_of_spec"
  label: "Web Appendix E.1"
  grade: "side result"
  back_translation: |
    If some theta^m specifies Y and p_i(c) ≠ 0, then Ybar_i(c) = Yt_i(c).
- alias: "thm_2M_counterexample"
  label: "Theorem 2(M)"
  grade: "counterexample"
  back_translation: |
    Design and two exposure maps: f^m(w, i) = exposure of unit i under network A_{m+1} of the
    Theorem 2 example; one trait map (identity). Outcomes Yt_u(c) = 1{c}, generated through f^1.
    Then both maps are positive; f^1 is Correct; unit 0's probability that both maps give c is 0
    for c = 0,1; E of the EMR estimator at c = 1 is 2/3; and mu(1) = 1.
    The two maps are indexed by the unit, not by an adjacency row; the statement names no network A*.
- alias: "thm_2M"
  label: "Theorem 2(M)"
  grade: "repair"
  back_translation: |
    Mappings f^m on one network theta. With I_i(c) = product_m 1{f^m(w,theta_i) = c},
    p_i = E I_i, muhat_F(c) = (1/n) sum_i I_i Y_i / p_i. If every f^m is positive on theta, some
    f^{m0} is Correct for Y, and p_i(c) > 0 for all i, then E muhat_F(c) = mu(c).
- alias: "thm_2M_emr_eq_nmr"
  label: "Theorem 2(M)"
  grade: "side result"
  back_translation: |
    The EMR estimator for mappings (f^m) on theta equals, as a function of w, the NMR estimator for
    the stacked map g(w,(m,t)) = f^m(w,t) and the networks i → (m, theta_i).
```

## Proof sketches

```yaml
- label: "Definition 1"
  sketch: |
    `NetPositive` states that every unit has every value of the exposure type with positive design
    probability. It is a definition; nothing is proved.
- label: "Definition 2"
  sketch: |
    `CorrectlySpecifies` is positivity together with Causalean's `ProperlySpecified`, which says
    that the outcome at every assignment is the exposure-level outcome at the unit's exposure. It is
    a definition; nothing is proved.
- label: "Assumption 1"
  sketch: |
    `consistency` rewrites the exposure-level outcome at the realized exposure as a sum of
    indicators over exposure values (`Yobs_eq_sum`), starting from the specification property.
    `correct_obs_eq` chains the two specification identities, so any two correct networks give the
    same observed outcomes.
- label: "Theorem 1"
  sketch: |
    The bias is split into one term per unit (`E_htMeanObs_sub_muTrue`, from Causalean's
    `E_htTotalObs`). With positive probability of the exposure, a unit's term is a weighted average
    of observed minus target outcome over the selecting assignments (`unit_term_eq`); the gap is
    zero where the true network agrees and at most 2κ elsewhere, and the weight of disagreement is
    one minus the conditional probability (`sum_weight_disagree`). A unit that is never selected
    contributes at most κ, so positivity is not needed, unlike in the paper, which expands over all
    exposure values. Outcomes equal to −κ at the target exposure and κ elsewhere attain the bound
    (`E_htMeanObs_sharpOutcome_sub_muTrue`), and the bound is strict if some unit is never selected.
- label: "Web Appendix A effect bound"
  sketch: |
    Write the effect estimator as a difference of the two mean estimators, apply the triangle
    inequality, and use Theorem 1 at each exposure.
- label: "Web Appendix A exact bias"
  sketch: |
    Consistency writes each observed outcome as a sum over true exposures. Taking expectations of
    the product of the two indicators gives the joint probability, hence the conditional-probability
    weights (`E_htMeanObs_misspec`). Subtracting two exposures and the causal effect gives the bias
    weights. Independence of the choice of correct network follows because both expressions equal
    the same expectation.
- label: "Corollary 1"
  sketch: |
    Start from the unit-by-unit bias decomposition. With positivity, each unit's term is a weighted
    average of observed minus target outcome over the selecting assignments, and specification by
    the network used makes every such difference zero.
- label: "Theorem 2"
  sketch: |
    A selected unit has the target exposure under the correct network, so its observed outcome is
    the target outcome; the expectation is then the average over units with nonzero joint
    probability (`E_nmrMean`), and equals the estimand under joint positivity. For necessity, take
    the outcome table that is 1 for a unit with zero joint probability and 0 otherwise. The
    counterexamples use three units, two fair coins with the third treatment the negation of the
    second, and two networks under which unit 0 never has the same exposure: the estimator has mean
    2/3 while the target is 1. The paper's proof divides by the joint probability, which
    per-network positivity does not make positive. For the mapping (7) and a design with full support it
    does (`nmrProp_thresholdExpo_pos`): treat unit i as wanted and all other units alike, so that every
    neighbourhood is fully treated or fully untreated and every network gives the same exposure.
- label: "Web Appendix B Hájek bound"
  sketch: |
    In a two-unit design with exactly one unit treated and outcomes equal to each unit's exposure
    probability, the Horvitz-Thompson numerator is constant, so the printed bound is zero, yet the
    Hájek estimator has bias 1/8. The matched-pair version transfers this by equality of exposures.
    For the repair, the estimator is the Hájek mean of the intersected exposure mapping
    (`nmrHajek_eq_hajekMean`), and the Hartley-Ross bound is `abs_hajekMean_bias_le`.
- label: "Web Appendix C variance"
  sketch: |
    Collect each unit's rows in all networks into one trait and map it to the common exposure, or to
    a null value if the networks disagree (`nmrExpo`). The NMR total is then the Horvitz-Thompson
    total for this mapping, so Causalean's `Var_htTotal` and `Cov_htTotal` apply. The printed forms
    follow by splitting the off-diagonal pairs according to whether the joint probability is zero.
- label: "Proposition C.1"
  sketch: |
    Identify the NMR effect estimator with the Horvitz-Thompson effect for the intersected mapping
    (`nmrEffect_eq_htEffect`), then apply Causalean's conservativeness theorem for the Young-inequality
    variance estimator (`E_htEffectVarEstA_ge`), which needs two distinct exposures. For equal exposures the
    variance is 0 and the estimator is nonnegative at every assignment (`htEffectVarEstA_self_nonneg`): its
    products over distinct units cancel, and squares and Young corrections remain. Joint positivity at both
    exposures is assumed.
- label: "Assumption A.3"
  sketch: |
    `Distinguishable` asks for one assignment and one unit with different exposures under the two networks,
    and `DistinguishesNetworks` asks this of every pair of distinct positive networks in a given admissible
    set. These are definitions; nothing is proved.
- label: "Proposition A.1"
  sketch: |
    Suppose two correct networks differ. Assumption A.3 gives an assignment and a unit with two
    different exposures, both specification identities give the same observed outcome, and
    injectivity of the unit's outcomes (Assumption 4) makes the exposures equal, a contradiction.
- label: "Proposition A.2"
  sketch: |
    A counting lemma (`exists_threshold_split`) shows that for two distinct neighbour sets some
    treated set exceeds the threshold in one and not the other: treat the difference of the larger
    set, then add the fewest common neighbours needed to cross the threshold, and compare. This
    replaces the paper's case analysis. Positivity gives a threshold in [0, 1) and nonempty
    neighbourhoods. Treating the unit itself leaves both shares unchanged, since there are no
    self-loops, so the two exposures differ. `distinguishesNetworks_thresholdExpo` states
    this as Assumption A.3 on the undirected networks, and uniqueness follows from Proposition A.1.
- label: "Assumption 5"
  sketch: |
    `PairwiseDependence` says that the signed sum of the off-diagonal covariances `nmrCov` is of smaller order
    than the squared population size, for every pair of exposures. It is a definition. It holds in the
    counterexamples to Theorems 3 and 4 (`pairwiseDependence_signedExample`,
    `pairwiseDependence_pairExample`), so it is too weak for Theorem 3.
- label: "Theorem 3"
  sketch: |
    Under a uniform lower bound on the joint probabilities, the variance of the total is at most a
    multiple of the population size plus a multiple of the absolute covariance sum
    (`Var_nmrTotal_le`), so Chebyshev gives consistency when that sum is small relative to the
    squared population size. The paper bounds a signed weighted sum by the signed covariance sum,
    which fails. With two anti-correlated groups the signed sum is small but the error is 1 at every
    assignment. A second example, one treated unit drawn uniformly, has bounded absolute sum but
    exposure probabilities that tend to zero, and again error 1. Both are re-embedded in matching
    networks.
- label: "Theorem 4"
  sketch: |
    The repair writes the scaled error as a sum of bounded mean-zero unit terms whose second moment
    is the squared population size times the variance, then applies Causalean's
    `dependency_studentized_cdf` under a genuine dependency graph of bounded degree and a variance
    floor. The counterexample has independent units and one nonzero outcome, so the standardized
    estimator is +1 or −1 with probability one half at every size. The paper's proof has only an
    upper bound on the variance where a lower bound is needed. Pairwise dependence failing to give a
    dependency graph is checked in Python only.
- label: "Theorem 5"
  sketch: |
    In the Theorem 4 counterexample every observed outcome is zero with probability one half. Each term of the
    paper's variance estimator carries an observed outcome, so the estimator vanishes there
    (`nmrVarEst_eq_zero_of_yr`), the interval is {0}, and it misses the effect; coverage is at most one half
    (`nmr_ci_counterexample_conforming`). The printed proof also fails without degeneracy, at the step
    "by positivity each term of the variance estimator is bounded": the terms contain inverse pair
    probabilities. That second counterexample is computed in Python, not in Lean. The alias `thm_5_repaired`
    is the last step of the printed proof only: it feeds the repaired CLT and an assumed non-undershoot
    property into Causalean's `conservative_wald_liminf_of_feasible_studentized_cdf`. No repair is proved.
- label: "Web Appendix E.1"
  sketch: |
    By linearity, the expectation of each unit's inverse-probability term is its expected outcome
    given the joint exposure, which gives both the mean and effect identities without any
    specification. With a correct network and positive joint probability, the selected outcome is
    the exposure-level outcome, so the expected outcome reduces to it.
- label: "Theorem 2(M)"
  sketch: |
    Stacking the mappings turns the family into one mapping over a collection of networks, so the
    estimator is definitionally the NMR estimator (`emrMean_eq_nmrMean`) and Theorem 2 with joint
    positivity applies. Without it, the design of the Theorem 2 counterexample, read as two
    mappings, gives mean 2/3 against a target of 1.
```
