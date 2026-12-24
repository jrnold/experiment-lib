# Proof check: Bojinov, Simchi-Levi & Zhao, "Design and Analysis of Switchback Experiments" (arXiv:2009.00148)

Lean: `ExperimentLib/Papers/BojinovSimchiLeviZhao/` (namespace
`ExperimentLib.BojinovSimchiLeviZhao`): `Setting.lean`, `Variance.lean`, `Minimax.lean`,
`Optimal.lean`, `Optimality.lean`, `RandomizationTest.lean`, `CLT.lean`, `Counterexamples.lean`,
`Paper.lean`. Built by the
`ExperimentLib.Papers.BojinovSimchiLeviZhao.+` glob in `lakefile.toml`. Python mirror:
`tests/test_exact_bojinov_simchi_levi_zhao.py` (exact `Fraction` enumeration over all coin
vectors, and over all designs for horizons up to 12). Linear: JRN-680.

Source: arXiv v4 (latest on 2026-12-12), LaTeX source in
`~/data/experiment-lib/papers/2009.00148/src/main.tex`, PDF and text alongside.
Licence CC BY 4.0, so `formalPapers := .eligible`. Zotero `VC7CTVC2`; published in Management
Science (2023). The main text numbers Assumptions 1–4, Definition 1, Proposition 1, Lemmas 1–2,
Theorems 1–3 and Corollaries 1–2; the e-companion numbers Lemmas EC.1–EC.10 and Proposition EC.1.

Read from: LaTeX source

The outline backfill read `src/main.tex` on 2026-12-24. The original check recorded the LaTeX
source, with the PDF and its text alongside (the Source paragraph above).

## Summary

**The paper's main results are right, but its randomization test is not valid as printed.** The HT
estimator is unbiased under `m`-carryover (Proposition 1). Every minimax-optimal design flips fair
coins (Theorem 1). For `T = nm` with `n ≥ 4`, the design `𝕋* = {1, 2m + 1, …, (n − 2)m + 1}` is
minimax optimal (Theorem 2). Its variance is eq. (10) (Lemma 2), and `σ̂²_U` is an unbiased
estimator of an upper bound on that variance (Corollary 1). The estimator is asymptotically normal
when outcomes are bounded (Theorem 3 with Assumption 3 added, and Corollary 2). All of these are
proved in Lean with no `sorry`. Uniqueness of the Theorem 2 optimum is not formalized; the paper
doesn't use the word, and Python confirms it for six small `(m, n)`.

Findings, most serious first:

1. **Algorithm 1 rejects a true sharp null too often (moderate, finding 6).** It counts draws with
   `|τ̂^{[i]}| > |τ̂|`, so ties count for nothing. At `m = 1` and `n = 4` a 5% test rejects a true
   null with probability `1/2`. Counting `≥` repairs it. Lean proves both.
2. **Theorem 2's equivalence with program (7), Lemma EC.7, and Lemma EC.10 fail for short horizons
   (moderate, finding 2).** Lean refutes all three at `T = 6`, `m = 2`. The closed form for
   `T = nm`, `n ≥ 4` is unaffected.
3. **Lemma 1's "only two dominating strategies" is false for `m = 0` (minor, finding 1).** Lean.
4. **`τ_p = τ_m` is false for `p > m` (minor, finding 3).** Lean.
5. **Theorem 3 omits Assumption 3 and is false without it (minor, finding 4).** Lean.
6. **`V^U1 ≤ V^U2`, in the proof of Corollary 1, is false as printed (minor, finding 7).** Lean.
7. **Proposition EC.1's words name the wrong conditional target (minor, finding 5).** Python.
8. Nits in Lemmas EC.3, EC.5, and EC.6, and in the proofs of Lemmas EC.2, EC.4, and EC.8,
   Lemma 2, Theorem 3, and Corollary 2 (finding 8).

**Theorem 2 has a new, much shorter proof.** The paper reduces the minimax problem to a subset
selection program (7) and solves it through Lemmas EC.7–EC.10, about ten pages. Lean proves
instead that every regular design has worst-case risk at least `16 m (T − 2m) B²/(T − m)²`, for
every `T` (`phi_ge`). The argument is half a page:
1. Write the worst case with fair coins as `B² phi/(T − m)²` with
   `phi = ∑_{t,t' ≥ m} g(|f^m(t) ∩ f^m(t')|)`, `g(0) = 0`, `g(j) = 2^{j+1}` (Lemma EC.6).
2. `g(j) ≥ 4j`, so `phi ≥ 4 ∑_u c_u²`, where `c_u` counts the periods whose window reads coin `u`.
3. A randomization point `u` with `m ≤ u ≤ T − m` is read by the `a_u` periods with
   `f(t − m) = u` and by the `m` periods `[u, u + m)`, so `c_u² ≥ (a_u + m)² ≥ 4m a_u`. The last
   point `u*` before period `m` is read by every period with `f(t − m) < m`; call their number
   `F`, so `c_{u*}² ≥ F² ≥ 4mF − 4m²`.
4. Every period `t ≥ m` counts once in `F` or in some `a_u`, so `phi ≥ 16m(T − m) − 16m²`.

`𝕋*` attains the bound (`phi_fStar`). For `m = 0` the bound `phi ≥ 4T` is attained by `[T]`.

## Paper outline

```yaml
estimand: "tau_p(Y) = (T-p)^{-1} sum_{t=p+1}^T [Y_t(1_{p+1}) - Y_t(0_{p+1})], with p = m for the design results"
settings:
  design:
    random: "the assignment path W_{1:T}, one coin at each randomization point"
    fixed: "the potential outcomes, T, m, p, and the design (T, Q)"
    law: "independent W_{t_k} ~ Bernoulli(q_k), held until the next randomization point (eta_{T,Q})"
    results: ["Proposition 1", "Lemma EC.3", "Lemma EC.4", "Lemma 1", "Lemma EC.5", "Theorem 1", "Lemma EC.6", "Lemma EC.7", "Lemma EC.8", "Lemma EC.9", "Lemma EC.10", "Theorem 2", "Algorithm 1", "Lemma 2", "Corollary 1", "Section 3.4, tau_p = tau_m", "Proposition EC.1"]
  replica:
    random: "the assignment path in each replica of the experiment"
    fixed: "a sequence of potential outcomes indexed by n, with m (or p) fixed"
    law: "optimal design T* with fair coins, T = nm (or np), n to infinity"
    results: ["Theorem 3", "Corollary 2"]
  triangular-array:
    random: "a zero-mean phi-dependent triangular array"
    fixed: "phi, delta, gamma, and the bounding sequences"
    law: "arbitrary"
    results: ["Lemma EC.1"]
  deterministic:
    random: "nothing"
    fixed: "q_1, ..., q_n in (0,1)"
    law: "no probability; a real inequality"
    results: ["Lemma EC.2"]
results:
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |2-
      \begin{assumption}
      [Non-anticipating Potential Outcomes]
      \label{asp:nonanticipating}
      For any $t \in [T]$, $\bm{w}_{1:t} \in \{0,1\}^t$, and for any $\bm{w}'_{t+1:T}, \bm{w}''_{t+1:T} \in \{0,1\}^{T-t}$, $$Y_{t}(\bm{w}_{1:t},\bm{w}'_{t+1:T}) = Y_{t}(\bm{w}_{1:t},\bm{w}''_{t+1:T}).$$
      \end{assumption}
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |2-
      \begin{assumption}
      [$m$-Carryover Effects]
      \label{asp:nomcarryover}
      There exists a fixed and given $m$, such that for any $t \in \{m+1,m+2,...,T\}, \bm{w}_{t-m:T} \in \{0,1\}^{T-t+m+1}$, and for any $\bm{w}'_{1:t-m-1}, \bm{w}''_{1:t-m-1} \in \{0,1\}^{t-m-1}$, $$Y_{t}(\bm{w}'_{1:t-m-1}, \bm{w}_{t-m:T}) = Y_{t}(\bm{w}''_{1:t-m-1}, \bm{w}_{t-m:T}).$$
      \end{assumption}
    inherits: ["Assumption 1"]
    depends_on: []
    readings: []
  - label: "Assumption 3"
    kind: "assumption"
    source: "own"
    statement: |2-
      \begin{assumption}
      [Bounded Potential Outcomes]
      \label{asp:BoundedPO}
      The potential outcomes are bounded by some constant, i.e., $\exists \ B>0, s.t. \ \forall \ t \in [T], \ \forall \ \bm{w} \in \{0,1\}^T$, $\left| Y_t(\bm{w}) \right| \leq B,$
      or, equivalently, $\bY \in \cY = [-B, B]^{T}$.
      \end{assumption}
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 4"
    kind: "assumption"
    source: "own"
    statement: |2-
      \begin{assumption}
      [Non-negligible Variance]
      \label{asp:NonNegligibleVariance}
      Assume that the randomization distribution has a non-negligible variance, i.e.,
      \begin{align}
      \var(\widehat{\tau}_m) \geq \Omega(n^{-1}). \label{eqn:NonNegligibleVariance}
      \end{align}
      In particular, one sufficient condition for \eqref{eqn:NonNegligibleVariance} is to assume that all the potential outcomes are positive, i.e., there exists some constant $b>0$, such that $\forall t \in [T], \forall \bm{w}_{1:T} \in \{0,1\}^T$, $Y_t(\bm{w}_{1:T}) \geq b$.
      \end{assumption}
    inherits: []
    depends_on: ["Lemma 2"]
    readings: []
  - label: "Estimand (lag-p effect)"
    kind: "definition"
    source: "own"
    statement: |2-
      Define the average lag-$p$ causal effect of consecutive treatments on the outcome, for any $p \in \{0, 1, ..., T-1\}$,
      \begin{align}
      \label{eqn:estimand}
      \tau_p(\bY) = \frac{1}{T-p} \sum_{t=p+1}^{T} [Y_t(\bm{1}_{p+1}) - Y_t(\bm{0}_{p+1})].
      \end{align}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: []
    readings: []
  - label: "Definition 1"
    kind: "definition"
    source: "own"
    statement: |2-
      The design of switchback experiment induces a probabilistic distribution over assignment paths $\bm{w}_{1:T} \in \{0,1\}^T$.
      Formally, a design of switchback experiment is any $\eta: \{0,1\}^T \to [0,1]$ such that
      \begin{align*}
      \sum_{\bm{w}_{1:T} \in \{0,1\}^T} \eta(\bm{w}_{1:T}) = 1, & & \eta(\bm{w}_{1:T}) \geq 0, \ \forall \ \bm{w}_{1:T} \in \{0,1\}^T.
      \end{align*}
      Explicitly, $\eta(\cdot)$ is the underlying discrete distribution of the random assignment path $\bm{W}_{1:T}$.

      In this paper, we narrow our scope to the family of regular switchback experiments.
      This family of experiments are parameterized by $\bT$ and $\bQ$, defined as
      $$\bT = \{ t_0 = 1 < t_1 < t_2 < ... < t_K \} \subseteq [T],$$
      where $K < T$ is a positive integer, and $\bT$ contains a total of $K+1$ integers, which is a subset of all the time indices; and
      $$\bQ = (q_0, q_1, ..., q_K) \in (0,1)^{K+1} := \cQ,$$
      where $\bQ$ is a vector of $K+1$ real numbers between $(0,1)$.
      For the ease of notations also denote $t_{K+1} = T+1$, though our time horizon is only $T$ periods.

      \begin{definition}[Regular Switchback Experiments]
      \label{defn:RegularSE}
      For any $\bT = \{ t_0 = 1 < t_1 < ... < t_K \} \subseteq [T]$, and any $\bQ = (q_0, q_1, ..., q_K) \in (0,1)^{K+1}$, a regular switchback experiment $(\bT, \bQ)$ administers a probabilistic treatment at any time $t$, given by:
      \begin{equation}
      \label{eqn:CoinFlip}
      \Pr(W_t = 1) =
      \begin{aligned}
      & q_k, & & \text{ \ if \ } t_k \leq t \leq t_{k+1} - 1
      \end{aligned}
      \end{equation}
      \end{definition}
    inherits: []
    depends_on: []
    readings: []
  - label: "Horvitz-Thompson estimator"
    kind: "definition"
    source: "own"
    statement: |2-
      Now that $\eta_{\bT, \bQ}(\cdot)$ is determined, following any realization of the assignment path $\bm{w}_{1:T}$, we use the Horvitz-Thompson estimator to estimate the causal effect:
      \begin{align}
      \label{eqn:estimator}
      \widehat{\tau}_p (\eta_{\bT, \bQ}, \bm{w}_{1:T}, \bY) & = \frac{1}{T-p} \sum_{t=p+1}^T \left\{ Y_t^{\obs} \frac{\bI{\{\bm{w}_{t-p:t} = \bm{1}_{p+1}\}}}{\Pr(\bm{W}_{t-p:t} = \bm{1}_{p+1})} - Y_t^{\obs} \frac{\bI{\{\bm{w}_{t-p:t} = \bm{0}_{p+1}\}}}{{\Pr(\bm{W}_{t-p:t} = \bm{0}_{p+1})}} \right\}.
      \end{align}
    inherits: []
    depends_on: ["Definition 1", "Estimand (lag-p effect)"]
    readings: []
  - label: "Risk and minimax problem"
    kind: "definition"
    source: "own"
    statement: |2-
      When the random design is $\eta_{\bT, \bQ}(\cdot)$, for any realization of the assignment path $\bm{w}_{1:T}$ and any set of potential outcomes $\bY$, we define the loss function
      \begin{align*}
      L(\eta_{\bT, \bQ}, \bm{w}_{1:T}, \bY) = \left( \widehat{\tau}_p(\eta_{\bT, \bQ}, \bm{w}_{1:T}, \bY) - \tau_p(\bY) \right)^2
      \end{align*}
      and the risk function
      \begin{align}
      \label{eqn:RiskFunction}
      r(\eta_{\bT, \bQ}, \bY) = \sum_{\bm{w}_{1:T} \in \{0,1\}^T} \eta_{\bT, \bQ}(\bm{w}_{1:T}) \cdot \left( \widehat{\tau}_p(\eta_{\bT, \bQ}, \bm{w}_{1:T}, \bY) - \tau_p(\bY) \right)^2
      \end{align}

      Throughout this section we assume $m$ is known and we set $p=m$.

      \begin{align}
      \label{eqn:TheProblem}
      \min_{\bT \in [T], \bQ \in \cQ} \max_{\bY \in \cY} \ r(\eta_{\bT, \bQ}, \bY) = \min_{\bT \in [T], \bQ \in \cQ} \max_{\bY \in \cY} \ \sum_{\bm{w}_{1:T} \in \{0,1\}^T} \eta_{\bT, \bQ}(\bm{w}_{1:T}) \cdot \left( \widehat{\tau}_p(\bm{w}_{1:T}, \bY) - \tau_p(\bY) \right)^2.
      \end{align}
    inherits: []
    depends_on: ["Horvitz-Thompson estimator"]
    readings: []
  - label: "Notation f, O, and I_t"
    kind: "definition"
    source: "own"
    statement: |2-
      We first focus on the dependence on $\bT$, the randomization points.
      Define $f_\bT: [T] \to \bT$ to be the ``determining randomization point of period $t$'', i.e.,
      $$f_\bT(t) = \max \left\{ j \left| j \in \bT, j \leq t \right. \right\}$$
      such that the coin flip in period $f_\bT(t)$ uniquely determines the distribution of $W_t$, i.e., $W_t = W_{f_\bT(t)}$.
      When $\bT$ is clear from the context we also omit the subscript and use $f(t)$ for $f_\bT(t)$.

      Similarly, we define $f^m_\bT(t): [T] \to \{0,1\}^\bT$, which maps a time period to a subset of $\bT$, to be the ``determining randomization points of periods $\{t-m, t-m+1, ..., t\}$'', i.e.
      $$f^m_\bT(t) = \left\{ j \left| \exists i \in \{t-m, ..., t\}, s.t. \ j = f_\bT(i) \right. \right\}$$
      such that $f^m_\bT(t) \subseteq \bT \subseteq [T]$.
      And $f^m_\bT(t)$ contains all the time periods whose coin flips uniquely determine the distributions of $W_{t-m}, W_{t-m+1}, ..., W_t$.
      Denote $\left| f^m_\bT(t) \right| = J$, the cardinality of set $f^m_\bT(t)$.
      We keep in mind that $J$ depends on $m, t$ and $\bT$, yet they are all omitted for brevity.
      Since the treatment assignments $\bm{W}_{t-m:t}$ are determined by at least one randomization point $f(t-m)$, we know that $f^m_\bT(t) \ne \emptyset$ is non-empty, i.e.,
      \begin{align}
      \label{eqn:nonemptyJ}
      \left| f^m_\bT(t) \right| = J \geq 1.
      \end{align}
      Let the elements be $f^m_\bT(t) = \{u_1, u_2, ..., u_J\}$, and let $u_1 < u_2 < ... < u_J$.

      Finally, define ``overlapping randomization points of periods $\{t-m, t-m+1, ..., t\}$ and $\{t'-m, t'-m+1, ..., t'\}$'' to be
      $$O_\bT(t, t') = f^m_\bT(t) \cap f^m_\bT(t')$$
      Denote $\left| O_\bT(t, t') \right| = J^\so$.
      We keep in mind that $J^\so$ depends on $m, t, t'$ and $\bT$, yet they are all omitted for brevity.


      Now we introduce an important short-hand notation. Recall that for any randomization point $t_k$, the associated $q_k$ is the probability that $W_{t_k}$ receives treatment, i.e., $q_k= \Pr(W_{t_k} = 1)$. And recall that $\bq_k = 1 - q_k$. Now define for any $t \in \{m+1:T\}$,
      \begin{multline}
      \label{eqn:defn:bI}
      \bI_t(\bT, \bQ, \bY) = Y_t(\bm{1}_{m+1}) \left[ \bI\{\bm{W}_{t-m:t} = \bm{1}_{m+1}\} \prod_{j=1}^J {\frac{1}{q_{u_j}}} - 1 \right] \\
      - Y_t(\bm{0}_{m+1}) \left[ \bI\{\bm{W}_{t-m:t} = \bm{0}_{m+1}\} \prod_{j=1}^J {\frac{1}{\bq_{u_j}}} - 1 \right]
      \end{multline}
      where we use $\prod_{j=1}^J (1 / q_{u_j})$ and $\prod_{j=1}^J (1 / \bq_{u_j})$ to calculate the inverse propensity scores.
      When $\bT, \bQ$ and $\bY$ are clear from the context we omit them and use $\bI_t$ for $\bI_t(\bT, \bQ, \bY)$.
    inherits: []
    depends_on: ["Definition 1"]
    readings: []
  - label: "Proposition 1"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{proposition}
      [Unbiasedness of the Horvitz-Thompson Estimator]
      \label{thm:HTUnbiased}
      In a regular switchback experiment, under Assumptions~\ref{asp:nonanticipating} and~\ref{asp:nomcarryover}, the Horvitz-Thompson estimator is unbiased for the average lag-$p$ causal effect of consecutive treatments on outcome, i.e., $$\bE[\widehat{\tau}_p(\eta_{\bT, \bQ}, \bm{W}_{1:T}, \bY)] = \tau_p(\bY).$$
      \end{proposition}
    inherits: ["Definition 1"]
    depends_on: ["Assumption 1", "Assumption 2", "Horvitz-Thompson estimator", "Estimand (lag-p effect)"]
    readings:
      - choice: "The statement says lag-p; the range of p relative to m is not stated in it"
        reading: "p >= m (the Lean proves every p >= m)"
        evidence: "Section 2.2 says 'In this section we focus on the p=m case', the proof writes Y_t(1_{m+1}), and Section 4.3 says the estimator is biased when p<m"
  - label: "Lemma EC.3"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{lemma}
      \label{lem:square-terms}
      Under Assumptions~\ref{asp:nonanticipating}--\ref{asp:nomcarryover}, for any $t \in [T]$, let $\left| f^m_\bT(t) \right| = J$.
      \begin{align}
      \bE[\bI_t^2] = & \left(\prod_{j=1}^J \frac{1}{q_{u_j}} - 1\right) Y_t(\bm{1}_{m+1})^2 + 2 Y_t(\bm{1}_{m+1}) Y_t (\bm{0}_{m+1}) + \left(\prod_{j=1}^J \frac{1}{\bq_{u_j}} - 1\right) Y_t(\bm{0}_{m+1})^2. \label{eqn:square-terms}
      \end{align}
      \end{lemma}
    inherits: ["Definition 1"]
    depends_on: ["Assumption 1", "Assumption 2", "Notation f, O, and I_t"]
    readings:
      - choice: "The statement says any t in [T], but I_t is defined for t in {m+1:T}"
        reading: "t in {m+1:T}"
        evidence: "eqn:defn:bI defines I_t only there"
  - label: "Lemma EC.4"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{lemma}
      \label{lem:cross-products}
      Under Assumptions~\ref{asp:nonanticipating}--\ref{asp:nomcarryover}, for any $t < t' \in [T]$, when $\left| O_\bT(t, t') \right| = J^\so = 0$,
      \begin{align}
      \bE[\bI_t \bI_{t'}] = & 0. \label{eqn:crossIndependent}
      \end{align}
      When $\left| O_\bT(t, t') \right| = J^\so \geq 1$,
      \begin{align}
      \bE[\bI_t \bI_{t'}] = & (\prod_{j=1}^{J^\so} \frac{1}{q_{u^\so_j}} - 1) Y_t(\bm{1}_{m+1}) Y_{t'}(\bm{1}_{m+1}) + Y_t(\bm{1}_{m+1}) Y_{t'}(\bm{0}_{m+1}) \nonumber \\
      & + Y_t(\bm{0}_{m+1}) Y_{t'}(\bm{1}_{m+1}) + (\prod_{j=1}^{J^\so} \frac{1}{\bq_{u^\so_j}} - 1) Y_t(\bm{0}_{m+1}) Y_{t'}(\bm{0}_{m+1}). \label{eqn:cross-products}
      \end{align}
      \end{lemma}
    inherits: ["Definition 1"]
    depends_on: ["Assumption 1", "Assumption 2", "Notation f, O, and I_t"]
    readings:
      - choice: "The range of t<t' and the meaning of u^o_j"
        reading: "t, t' in {m+1:T} and u^o_j the elements of O(t,t')"
        evidence: "eqn:defn:bI and the proof"
  - label: "Lemma 1"
    kind: "result"
    source: "own"
    statement: |2-
      To solve the minimax problem \eqref{eqn:TheProblem}, we start by focusing on the inner maximization part.
      We characterize the worst-case potential outcomes by identifying two dominating strategies for the adversarial selection of potential outcomes.
      Denote
      $\bY^{+} = \left\{Y_t(\bm{1}_{m+1}) = Y_t(\bm{0}_{m+1}) = B \right\}_{t \in \{m+1:T\}}$
      and
      $\bY^{-} = \left\{Y_t(\bm{1}_{m+1}) = Y_t(\bm{0}_{m+1}) = -B \right\}_{t \in \{m+1:T\}}$

      \begin{lemma}
      \label{lem:AdversaryStrategy}
      Under Assumptions~\ref{asp:nonanticipating}--\ref{asp:BoundedPO}, $\bY^{+}$ and $\bY^{-}$ are the only two dominating strategies for the adversarial selection of potential outcomes.
      That is, for any $\bT \subseteq [T]$ and for any $\bY \in \cY$,
      \begin{align*}
      r(\eta_{\bT, \bQ}, \bY^+) \geq r(\eta_{\bT, \bQ}, \bY); & & r(\eta_{\bT, \bQ}, \bY^-) \geq r(\eta_{\bT, \bQ}, \bY).
      \end{align*}
      Moreover, for any $\bY \in \cY$ such that $\bY \ne \bY^{+}, \bY \ne \bY^{-}$, the above two inequalities are strict.
      \end{lemma}
    inherits: ["Definition 1"]
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 3", "Risk and minimax problem"]
    readings:
      - choice: "Whether Y differing from Y+ and Y- only in coordinates the risk never reads counts"
        reading: "the risk is a function of Y_t(1_{m+1}), Y_t(0_{m+1}) for t>m, and of the other window values through the observed path; the printed strictness is for any Y in the support"
        evidence: "the proof argues strictness only from Y_t(1_{m+1}) and Y_t(0_{m+1}) being interior"
  - label: "Lemma EC.2"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{lemma}
      \label{lem:ElegantLemma}
      For any $n \in \bN$ and $q_1, ..., q_n \in (0,1)$, define $$f(q_1, ...,q_n) = \frac{1}{\prod_{i=1}^n q_i} + \frac{1}{\prod_{i=1}^n (1-q_i)}.$$ Then $$f(q_1, ...,q_n) \geq 2^{n+1},$$ where equality holds if and only if $q_1=q_2=...=q_n=1/2$.
      \end{lemma}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma EC.5"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{lemma}
      \label{lem:HandyExpressionGeneralCoin}
      When $\bY = \bY^{+}$ or $\bY = \bY^{-}$, under Assumptions~\ref{asp:nonanticipating}--\ref{asp:BoundedPO}, for any $t \in [T]$,
      \begin{align*}
      \bE[\bI_t^2] = & \left( \frac{1}{\prod_{j=1}^J q_{u_j}} + \frac{1}{\prod_{j=1}^J \bq_{u_j}} \right) B^2.
      \end{align*}
      For any $t < t' \in [T]$, when $\left| O_\bT(t, t') \right| = J^\so = 0$,
      \begin{align*}
      \bE[\bI_t \bI_{t'}] = & 0
      \end{align*}
      When $\left| O_\bT(t, t') \right| = J^\so \geq 1$,
      \begin{align*}
      \bE[\bI_t \bI_{t'}] = & \left( \frac{1}{\prod_{j=1}^{J^\so} q_{u^\so_j}} + \frac{1}{\prod_{j=1}^{J^\so} \bq_{u^\so_j}} \right) B^2
      \end{align*}
      \end{lemma}
    inherits: ["Definition 1"]
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 3", "Lemma EC.3", "Lemma EC.4", "Lemma 1"]
    readings:
      - choice: "The statement says any t in [T]"
        reading: "t in {m+1:T}"
        evidence: "I_t is defined only there"
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{theorem}[Optimality of Fair Coin Flipping]
      \label{thm:FairCoinOptimal}
      Under Assumptions~\ref{asp:nonanticipating}--\ref{asp:BoundedPO}, any optimal design of experiment $(\bT, \bQ)$ must satisfy $q_0=q_1=...=q_K=1/2$.
      \end{theorem}
    inherits: ["Definition 1"]
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 3", "Risk and minimax problem", "Lemma 1", "Lemma EC.2", "Lemma EC.5"]
    readings: []
  - label: "Lemma EC.6"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{lemma}
      \label{lem:HandyExpression}
      Under Assumptions~\ref{asp:nonanticipating}--\ref{asp:BoundedPO}, when $\bY = \bY^{+}$ or $\bY = \bY^{-}$, and when $q_0=q_1=...=q_K=1/2$, for any $t \in [T]$,
      \begin{align*}
      \bE[\bI_t^2] = & 2^{J+1} B^2.
      \end{align*}
      For any $t < t' \in [T]$, when $\left| O_\bT(t, t') \right| = J^\so = 0$,
      \begin{align*}
      \bE[\bI_t \bI_{t'}] = & 0
      \end{align*}
      When $\left| O_\bT(t, t') \right| = J^\so \geq 1$,
      \begin{align*}
      \bE[\bI_t \bI_{t'}] = & 2^{J^\so+1} B^2
      \end{align*}
      \end{lemma}
    inherits: ["Definition 1"]
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 3", "Lemma EC.5", "Theorem 1"]
    readings:
      - choice: "The statement says any t in [T]"
        reading: "t in {m+1:T}"
        evidence: "I_t is defined only there"
  - label: "Lemma EC.7"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{lemma}
      \label{lem:StartEndStructure}
      When $\bY = \bY^{+}$ or $\bY = \bY^{-}$, under Assumptions~\ref{asp:nonanticipating}--\ref{asp:BoundedPO}, any optimal design of experiment $\bT$ must satisfy
      \begin{align*}
      t_1 \geq m+2, & & \text{and} & & t_K \leq T-m.
      \end{align*}
      \end{lemma}
    inherits: ["Definition 1"]
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 3", "Risk and minimax problem"]
    readings:
      - choice: "What 'optimal design' ranges over"
        reading: "regular designs with K a positive integer, at fair or any coins"
        evidence: "the text before Definition 1 requires K to be a positive integer"
  - label: "Lemma EC.8"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{lemma}
      \label{lem:MiddleStructure}
      When $\bY = \bY^{+}$ or $\bY = \bY^{-}$, under Assumptions~\ref{asp:nonanticipating}--\ref{asp:BoundedPO}, any optimal design of experiment $\bT$ must satisfy
      \begin{align*}
      t_{k+1} - t_{k-1} \geq m, \ \forall k \in [K].
      \end{align*}
      \end{lemma}
    inherits: ["Definition 1"]
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 3", "Lemma EC.7"]
    readings: []
  - label: "Lemma EC.9"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{lemma}
      [Risk Function]
      \label{lem:RiskFunctionExplicit}
      When $\bY = \bY^{+}$ or $\bY = \bY^{-}$, under Assumptions~\ref{asp:nonanticipating}--\ref{asp:BoundedPO}, as long as the following three conditions are satisfied,
      \begin{align*}
      t_1 \geq m+2; & & t_K \leq T-m; & & t_{k+1} - t_{k-1} \geq m, \ \forall k \in [K],
      \end{align*}
      the risk function for any switchback experiment is given by
      \begin{multline}
      r(\eta_{\bT, \bQ}, \bY) = \frac{1}{(T-m)^2} \left\{ 4 \sum_{k=1}^{K+1} (t_{k} - t_{k-1})^2 + 8 m (t_K - t_1) + 4 m^2 K - 4 m^2 \right.\\
      \left. + 4 \sum_{k=2}^{K} [(m-t_k+t_{k-1})^+]^2\right\} B^2 \label{eqn:StructuredSE:RiskExplicit}
      \end{multline}
      \end{lemma}
    inherits: ["Definition 1"]
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 3", "Lemma EC.6"]
    readings:
      - choice: "The display has no explicit coin probabilities"
        reading: "fair coins"
        evidence: "the proof uses Lemma EC.6"
  - label: "Lemma EC.10"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{lemma}
      \label{lem:StructureSubsetSelection}
      Under Assumptions~\ref{asp:nonanticipating}--\ref{asp:BoundedPO}, the optimal design of regular switchback experiment must satisfy the following two conditions,
      \begin{align*}
      \left| (t_1-t_0) - (t_{K+1}-t_K) \right| \leq 1, & & \left| (t_{j+1}-t_j) - (t_{j'+1}-t_{j'}) \right| \leq 1, \forall 1 \leq j, j' \leq K-1.
      \end{align*}
      \end{lemma}
    inherits: ["Definition 1"]
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 3", "Theorem 2"]
    readings:
      - choice: "What 'optimal design' ranges over"
        reading: "regular designs with K a positive integer and fair coins"
        evidence: "the proof compares values of program (7)"
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{theorem}
      [Optimal Design]
      \label{thm:OptimalDesign}
      Under Assumptions~\ref{asp:nonanticipating}--\ref{asp:BoundedPO}, the optimal solution to the design of regular switchback experiment as we have introduced in \eqref{eqn:TheProblem} is equivalent to the optimal solution to the following subset selection problem.
      \begin{align}
      \min_{\bT \subset [T]} \left\{ 4 \sum_{k=0}^{K} (t_{k+1} - t_{k})^2 + 8 m (t_K - t_1) + 4 m^2 K - 4 m^2 + 4 \sum_{k=1}^{K-1} [(m-t_{k+1}+t_{k})^+]^2\right\} \label{eqn:SubsetSelection}
      \end{align}
      In particular, when $m=0$ then $\bT^* = \{1, 2, 3, ..., T\}$; when $m>0$, and if there exists $n \geq 4 \in \bN$, s.t. $T = n m$, then $\bT^* = \{1, 2m+1, 3m+1, ..., (n-2)m+1\}$.
      \end{theorem}
    inherits: ["Definition 1"]
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 3", "Theorem 1", "Lemma 1", "Risk and minimax problem"]
    readings:
      - choice: "Whether 'then T* = ...' asserts uniqueness"
        reading: "T* is an optimal design (uniqueness is a separate, stronger reading)"
        evidence: "the statement says 'the optimal design' but the proof exhibits a solution of program (7)"
      - choice: "The m in the case m>0 with T = nm"
        reading: "p = m"
        evidence: "Section 3 opens with 'we assume m is known and we set p=m'"
  - label: "Algorithm 1"
    kind: "result"
    source: "own"
    statement: |2-
      We propose an exact non-parametric test for the sharp null of no effect at every time point \citep{fisher1937design,rubin1980randomization, bojinov2019time}:
      \begin{equation}
      H_{0}:Y_{t}(\bm{w}_{t-m:t}) - Y_{t}(\bm{w}'_{t-m:t}) = 0 \quad \text{for all } \bm{w}_{t-m:t},\bm{w}_{t-m:t}^{\prime },\quad
      t \in \{m+1:T\}.  \label{Fisher null}
      \end{equation}

      \begin{algorithm}[t]
      \begin{algorithmic}[1]
      \caption{Algorithm for performing a sharp-null hypothesis test}
      \label{alg:FisherExact}
      \REQUIRE Fix $I$, total number of samples drawn.
      \FOR{i in $1:I$}
      \STATE Sample a new assignment path $\bm{w}_{1:T}^{[i]}$ according to the assignment mechanism.
      \STATE Hold $Y^\obs_{p+1:T}$ unchanged. Compute $\widehat \tau^{[i]} $ according to (\ref{eqn:estimator}),
      \begin{align*}
          \widehat{\tau}^{[i]} & = \frac{1}{T-m} \sum_{t=m+1}^T \left\{ Y_t^{\obs} \frac{\bI{\{\bm{w}^{[i]}_{t-m:t} = \bm{1}_{m+1}\}}}{\Pr(\bm{W}_{t-m:t} = \bm{1}_{m+1})} - Y_t^{\obs} \frac{\bI{\{\bm{w}^{[i]}_{t-m:t} = \bm{0}_{m+1}\}}}{{\Pr(\bm{W}_{t-m:t} = \bm{0}_{m+1})}} \right\}.
      \end{align*}
      \ENDFOR
      \STATE Compute $\widehat{p}_{\mathsf{F}} = I^{-1} \sum_{i=1}^I \bI\left\{\left|\widehat{\tau}^{[i]}\right| > \left| \widehat{\tau}\right|\right\}$
      \RETURN $\widehat{p}_{\mathsf{F}}$, the estimated $p$-value. For large $I$, this is exact.
      \end{algorithmic}
      \end{algorithm}
    inherits: ["Definition 1"]
    depends_on: ["Assumption 1", "Assumption 2", "Horvitz-Thompson estimator"]
    readings:
      - choice: "What 'For large I, this is exact' claims"
        reading: "as I grows the returned p-value tends to a p-value whose test has level at most alpha at every alpha"
        evidence: "Section 4.1 calls it 'an exact non-parametric test' and inverts it at a 'prespecified nominal level'"
      - choice: "The lag"
        reading: "p = m"
        evidence: "Section 4 says 'we assume perfect knowledge of m, i.e., p=m'"
  - label: "Lemma 2"
    kind: "result"
    source: "own"
    statement: |2-
      Assume $n = T/m \geq 4$ is an integer, then under the optimal design as shown in Theorems~\ref{thm:FairCoinOptimal} and~\ref{thm:OptimalDesign}, the assignment path is determined by the realizations at $W_1, W_{2m+1}, ..., W_{(n-2)m+1}$.
      To make the dependence on randomization clear, we introduce the following notations.
      For any $k \in \{0,1,...,n-2\}$, let $\bar{Y}_k(\bm{1}_{m+1}) = \sum_{t=(k+1)m+1}^{(k+2)m} Y_t(\bm{1}_{m+1})$ and $\bar{Y}_k(\bm{0}_{m+1}) = \sum_{t=(k+1)m+1}^{(k+2)m} Y_t(\bm{0}_{m+1})$.
      Moreover, for any $k \in \{0,1,...,n-2\}$, let $\bar{Y}_k^\obs = \sum_{t=(k+1)m+1}^{(k+2)m} Y_t^\obs$ be the sum of the observed outcomes.

      \begin{lemma}
      [Variance of the Horvitz-Thompson Estimator Under the Optimal Design]
      \label{lem:HTvariance}
      Under Assumptions~\ref{asp:nonanticipating}--\ref{asp:BoundedPO} and under the optimal design as shown in Theorems~\ref{thm:FairCoinOptimal} and~\ref{thm:OptimalDesign}, if $n = T/m \geq 4$ is an integer, then the variance of the Horvitz-Thompson estimator, $\var(\widehat{\tau}_m)$, is
      \begin{align}
      \var(\widehat{\tau}_m) = \frac{1}{(T-m)^2} & \left\{ \bar{Y}_0(\bm{1}_{m+1})^2 + \bar{Y}_0(\bm{0}_{m+1})^2 + 2 \bar{Y}_0(\bm{1}_{m+1}) \bar{Y}_0(\bm{0}_{m+1}) \vphantom{\sum_{k=0}^{n-3} 2 \left[ \bar{Y}_k(\bm{1}_{m+1}) \right] } \right. \nonumber \\
      & + \sum_{k=1}^{n-3} \left[ 3 \bar{Y}_k(\bm{1}_{m+1})^2 + 3 \bar{Y}_k(\bm{0}_{m+1})^2 + 2 \bar{Y}_k(\bm{1}_{m+1}) \bar{Y}_k(\bm{0}_{m+1}) \right] \nonumber \\
      & + \bar{Y}_{n-2}(\bm{1}_{m+1})^2 + \bar{Y}_{n-2}(\bm{0}_{m+1})^2 + 2 \bar{Y}_{n-2}(\bm{1}_{m+1}) \bar{Y}_{n-2}(\bm{0}_{m+1}) \nonumber \\
      & + \left.\sum_{k=0}^{n-3} 2 \left[ \bar{Y}_k(\bm{1}_{m+1}) + \bar{Y}_k(\bm{0}_{m+1}) \right] \cdot \left[ \bar{Y}_{k+1}(\bm{1}_{m+1}) + \bar{Y}_{k+1}(\bm{0}_{m+1})\right] \right\} \label{eqn:HTVariance}
      \end{align}
      \end{lemma}
    inherits: ["Definition 1"]
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 3", "Theorem 1", "Theorem 2"]
    readings: []
  - label: "Variance bounds U1 and U2"
    kind: "definition"
    source: "own"
    statement: |2-
      We first provide the details of the two variance upper bounds here.
      \begin{multline*}
      \var^\mathsf{U1}(\widehat{\tau}_m) = \frac{1}{(T-m)^2} \left\{ 3 \left[ \bar{Y}_0(\bm{1}_{m+1})^2 + \bar{Y}_0(\bm{0}_{m+1})^2 \right] + \sum_{k=1}^{n-3} 6 \left[ \bar{Y}_k(\bm{1}_{m+1})^2 + \bar{Y}_k(\bm{0}_{m+1})^2 \right] \right.\\
      + \left. 4 \left[ \bar{Y}_{n-2}(\bm{1}_{m+1})^2 + \bar{Y}_{n-2}(\bm{0}_{m+1})^2 \right] + \sum_{k=0}^{n-3} 2 \left[ \bar{Y}_k(\bm{1}_{m+1}) \cdot \bar{Y}_{k+1}(\bm{1}_{m+1}) + \bar{Y}_k(\bm{0}_{m+1}) \cdot  \bar{Y}_{k+1}(\bm{0}_{m+1}) \right] \right\},
      \end{multline*}
      and
      \begin{multline*}
      \var^\mathsf{U2}(\widehat{\tau}_m) = \frac{1}{(T-m)^2} \left\{ 4 \left[ \bar{Y}_0(\bm{1}_{m+1})^2 + \bar{Y}_0(\bm{0}_{m+1})^2 \right] + \sum_{k=1}^{n-3} 8 \left[ \bar{Y}_k(\bm{1}_{m+1})^2 + \bar{Y}_k(\bm{0}_{m+1})^2 \right] \right. \\
      + \left. 4 \left[ \bar{Y}_{n-2}(\bm{1}_{m+1})^2 + \bar{Y}_{n-2}(\bm{0}_{m+1})^2 \right] \vphantom{\sum_{k=1}^{n-3}} \right\}.
      \end{multline*}
    inherits: []
    depends_on: ["Lemma 2"]
    readings: []
  - label: "Corollary 1"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{corollary}
      \label{coro:VarianceUpperBound}
      Under the conditions in Lemma~\ref{lem:HTvariance}, there exists an upper bound for the variance of the Horvitz-Thompson estimator, $\var(\widehat{\tau}_m) \leq \var^\mathsf{U}(\widehat{\tau}_m)$, which can be estimated by $\widehat{\sigma}^2_\mathsf{U}$, defined as:
      \begin{align*}
      \widehat{\sigma}^2_\mathsf{U} = \frac{1}{(T-m)^2} \left\{ 8 (\bar{Y}_0^\obs)^2 + \sum_{k=1}^{n-3} 32 (\bar{Y}_k^\obs)^2 \bI\{W_{km+1} = W_{(k+1)m+1}\} + 8 (\bar{Y}_{n-2}^\obs)^2 \right\}.
      \end{align*}
      Moreover, $\widehat{\sigma}^2_\mathsf{U}$ is unbiased, i.e., $\bE[\widehat{\sigma}^2_\mathsf{U}] = \var^\mathsf{U}(\widehat{\tau}_m)$.
      \end{corollary}
    inherits: ["Definition 1"]
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 3", "Lemma 2", "Variance bounds U1 and U2"]
    readings:
      - choice: "Which upper bound Var^U is"
        reading: "Var^{U2}"
        evidence: "E of the displayed estimator equals V^{U2} (coefficients 4, 8, 4)"
  - label: "Definition EC.1"
    kind: "definition"
    source: "cited: Hoeffding and Robbins (1948), as quoted by the paper"
    statement: |2-
      \begin{definition}
      [$\phi$-Dependent Random Variables, \citet{hoeffding1948central}]
      \label{defn:MDependentRandomVariables}
      For any sequence $\{X_1, X_2, ...\}$, if there exists $\phi$ such that for any $s-r > \phi$, the two sets $$(X_1, X_2, ..., X_r), \quad (X_s, X_{s+1}, ..., X_n)$$
      are independent, then the sequence is said to be $\phi$-dependent.
      \end{definition}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma EC.1"
    kind: "result"
    source: "cited: romano2000more Theorem 2.1 (not checked against the source in this backfill)"
    statement: |2-
      \begin{lemma}
      [\citet{romano2000more}, Theorem 2.1]
      \label{lem:RomanoWolfCLT}
      Let $\left\{X_{n,i}\right\}$ be a triangular array of zero-mean random variables.
      Let $\phi \in \bN$ be a fixed constant.
      For each $n=1,2,...$, let $d=d_n$, and suppose that $X_{n,1}, X_{n,2}, ..., X_{n,d}$ is an $\phi$-dependent sequence of random variables. Define
      \begin{align*}
      B^2_{n,k,a} = \var\left( \sum_{i=a}^{a+k-1} X_{n,i} \right), & & B^2_n = B^2_{n,d,1} = \var\left( \sum_{i=1}^{d} X_{n,i} \right)
      \end{align*}
      For some $\delta>0$ and $-1 \leq \gamma \leq 1$, if the following conditions hold:
      \begin{enumerate}
      \item $\bE\left| X_{n,i} \right|^{2+\delta} \leq \Delta_n$, for all $i$;
      \item $B^2_{n,k,a}/k^{1+\gamma} \leq K_n$, for all $a$ and $k \geq \phi$;
      \item $B^2_n / (d \phi^\gamma) \geq L_n$;
      \item $K_n / L_n = O(1)$;
      \item $\Delta / L_n^{(2+\delta)/2} = O(1)$,
      \end{enumerate}
      then
      \begin{align*}
      \frac{\sum_{i=1}^d X_{n,i}}{B_n} \xrightarrow{D} \mathcal{N}(0,1).
      \end{align*}
      \end{lemma}
    inherits: []
    depends_on: ["Definition EC.1"]
    readings: []
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{theorem}
      [Asymptotic Normality]
      \label{thm:AsymptoticNormality}
      Let $m$ be fixed. For any $n \geq 4 \in\bN$, define an $n$-replica experiment such that there are $T = n m$ time periods.
      We take the optimal design as in Theorem~\ref{thm:OptimalDesign} whose randomization points are at $\bT^* = \{1, 2m+1, 3m+1, ..., (n-2)m+1\}$.
      Under Assumptions~\ref{asp:nonanticipating}--\ref{asp:nomcarryover}, and under Assumption~\ref{asp:NonNegligibleVariance}, the limiting distribution of the Horvitz-Thompson estimator in the $n$-replica experiment has an asymptotic normal distribution.
      That is, let $\var(\widehat{\tau}_m)$ be defined in Lemma~\ref{lem:HTvariance}.
      As $n \to +\infty$,
      \begin{align*}
      \frac{\widehat{\tau}_m - \tau_m}{\sqrt{\var(\widehat{\tau}_m)}} \xrightarrow[]{D} \mathcal{N}(0,1).
      \end{align*}
      \end{theorem}
    inherits: ["Definition 1"]
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 4", "Theorem 2", "Lemma 2", "Lemma EC.1"]
    readings:
      - choice: "Whether bounded outcomes (Assumption 3) are assumed"
        reading: "not assumed by the statement"
        evidence: "it lists Assumptions 1-2 and 4; the proof uses the bound B"
  - label: "Corollary 2"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{corollary}
      [Asymptotic Normality when $m$ is Misspecified]
      \label{coro:MisspecifiedmCLT}
      For any $n \geq 4 \in\bN$, define an $n$-replica experiment such that there are $T = n p$ time periods.
      Take the optimal design as in Theorem~\ref{thm:OptimalDesign} whose randomization points are at $\bT^* = \{1, 2p+1, 3p+1, ..., (n-2)p+1\}$.
      We have the following two observations.
      \begin{enumerate}[label=\roman*]
      \item When $p>m$, under Assumptions~\ref{asp:nonanticipating}--\ref{asp:nomcarryover}, the variance of the Horvitz-Thompson estimator, $\var(\widehat{\tau}_p)$, is explicitly given by \eqref{eqn:HTVariance}.
      \item Furthermore, no matter if $p>m$ or $p<m$, under Assumptions~\ref{asp:nonanticipating}--\ref{asp:BoundedPO} and assume $\var(\widehat{\tau}_p) \geq \Omega(n^{-1})$, the limiting distribution of the Horvitz-Thompson estimator in the $n$-replica experiment has an asymptotic normal distribution.
      That is, as $n \to +\infty$,
      \begin{align*}
      \frac{\widehat{\tau}_p - \bE[\widehat{\tau}_p]}{\sqrt{\var(\widehat{\tau}_p)}} \xrightarrow[]{D} \mathcal{N}(0,1).
      \end{align*}
      \end{enumerate}
      \end{corollary}
    inherits: ["Definition 1"]
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 3", "Theorem 2", "Lemma 2", "Theorem 3"]
    readings: []
  - label: "Section 3.4, tau_p = tau_m"
    kind: "result"
    source: "own"
    statement: |2-
      When $p>m$, due to Assumption~\ref{asp:nomcarryover}, $Y_t(\bm{1}_{p+1}) = Y_t(\bm{1}_{m+1}), \forall t \in \{p+1:T\}$, and the lag-$p$ causal effect is essentially the lag-$m$ causal effect. So all the estimation and inference results still hold.
    inherits: ["Definition 1"]
    depends_on: ["Assumption 2", "Estimand (lag-p effect)", "Horvitz-Thompson estimator"]
    readings:
      - choice: "'essentially the lag-m causal effect'"
        reading: "tau_p = tau_m and hat tau_p = hat tau_m"
        evidence: "the proof of Corollary 2 uses these equalities"
      - choice: "Where the passage is"
        reading: "Section 4.3 of v4, 'Inference under Misspecified m'; the label keeps Paper.lean's 'Section 3.4'"
        evidence: "v4.txt numbers that subsection 4.3"
  - label: "Proposition EC.1"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{proposition}
      [Conditional Unbiasedness of the Estimator when $m$ is Misspecified]
      \label{prop:HTConditionallyUnbiased}
      Under Assumptions~\ref{asp:nonanticipating} and~\ref{asp:nomcarryover}, for $p<m$, at each time $t \geq m+1$, the Horvitz-Thompson estimator is either unbiased for the lag-$m$ causal effect when $f(t-p) \leq t-m$, or conditionally unbiased for the $m$-misspecified lag-$p$ causal effect when $f(t-p)
      > t-m$.
      When $p+1 \leq t \leq m$, the Horvitz-Thompson estimator is either unbiased for the lag-$t$ causal effect when $f(t-p) = 1$, or conditionally unbiased for the $m$-misspecified lag-$t$ causal effect when $f(t-p) > 1$.
      \end{proposition}

      Under Assumptions~\ref{asp:nonanticipating} and~\ref{asp:nomcarryover}, for $p<m$, at each time $t \geq m+1$, the Horvitz-Thompson estimator is either unbiased for the lag-$m$ causal effect when $f(t-p) \leq t-m$, i.e.,
      \begin{align*}
      \bE_{\bm{W}_{1:T} \sim \eta_{\bT, \bQ}}\left[ Y_t^{\obs} \frac{\bI{\{\bm{W}_{t-p:t} = \bm{1}_{p+1}\}}}{\Pr(\bm{W}_{t-p:t} = \bm{1}_{p+1})} - Y_t^{\obs} \frac{\bI{\{\bm{W}_{t-p:t} = \bm{0}_{p+1}\}}}{{\Pr(\bm{W}_{t-p:t} = \bm{0}_{p+1})}}  \right] = Y_t(\bm{1}_{m+1}) - Y_t(\bm{0}_{m+1}),
      \end{align*}
      or conditionally unbiased for the $m$-misspecified lag-$p$ causal effect when $f(t-p) > t-m$, i.e.,
      \begin{multline*}
      \bE_{\bm{W}_{1:T} \sim \eta_{\bT, \bQ}}\left[ \left\{Y_t^{\obs} \frac{\bI{\{\bm{W}_{t-p:t} = \bm{1}_{p+1}\}}}{\Pr(\bm{W}_{t-p:t} = \bm{1}_{p+1})} - Y_t^{\obs} \frac{\bI{\{\bm{W}_{t-p:t} = \bm{0}_{p+1}\}}}{{\Pr(\bm{W}_{t-p:t} = \bm{0}_{p+1})}}  \right\} - \right. \\
      \left. \left\{ Y_t(\bm{w}_{t-m:f(t-p)-1}^{\obs},\bm{1}_{t-f(t-p)+1}) - Y_t(\bm{w}_{t-m:f(t-p)-1}^{\obs},\bm{0}_{t-f(t-p)+1}) \right\} \left| \bm{W}_{t-m:f(t-p)-1} = \bm{w}^{\obs}_{t-m:f(t-p)-1} \vphantom{\frac{\bI{\{\bm{W}_{t-p:t} = \bm{1}_{p+1}\}}}{\Pr(\bm{W}_{t-p:t} = \bm{1}_{p+1})}} \right. \right] = 0. %The \vphantom{\frac{\bI{\{\bm{W}_{t-p:t} = \bm{1}_{p+1}\}}}{\Pr(\bm{W}_{t-p:t} = \bm{1}_{p+1})}} here is to make the \right] look like its correct size
      \end{multline*}
      When $p+1 \leq t \leq m$, the Horvitz-Thompson estimator is either unbiased for the lag-$t$ causal effect when $f(t-p) = 1$, i.e.,
      \begin{align*}
      \bE_{\bm{W}_{1:T} \sim \eta_{\bT, \bQ}}\left[ Y_t^{\obs} \frac{\bI{\{\bm{W}_{t-p:t} = \bm{1}_{p+1}\}}}{\Pr(\bm{W}_{t-p:t} = \bm{1}_{p+1})} - Y_t^{\obs} \frac{\bI{\{\bm{W}_{t-p:t} = \bm{0}_{p+1}\}}}{{\Pr(\bm{W}_{t-p:t} = \bm{0}_{p+1})}}  \right] = Y_t(\bm{1}_{t}) - Y_t(\bm{0}_{t}),
      \end{align*}
      or conditionally unbiased for the $m$-misspecified lag-$t$ causal effect when $f(t-p) > 1$, i.e.,
      \begin{multline*}
      \bE_{\bm{W}_{1:T} \sim \eta_{\bT, \bQ}}\left[ \left\{Y_t^{\obs} \frac{\bI{\{\bm{W}_{t-p:t} = \bm{1}_{p+1}\}}}{\Pr(\bm{W}_{t-p:t} = \bm{1}_{p+1})} - Y_t^{\obs} \frac{\bI{\{\bm{W}_{t-p:t} = \bm{0}_{p+1}\}}}{{\Pr(\bm{W}_{t-p:t} = \bm{0}_{p+1})}}  \right\} - \right. \\
      \left. \left\{ Y_t(\bm{w}_{1:f(t-p)-1}^{\obs},\bm{1}_{t-f(t-p)+1}) - Y_t(\bm{w}_{1:f(t-p)-1}^{\obs},\bm{0}_{t-f(t-p)+1}) \right\} \left| \bm{W}_{1:f(t-p)-1} = \bm{w}^{\obs}_{1:f(t-p)-1} \vphantom{\frac{\bI{\{\bm{W}_{t-p:t} = \bm{1}_{p+1}\}}}{\Pr(\bm{W}_{t-p:t} = \bm{1}_{p+1})}} \right. \right] = 0. %The \vphantom{\frac{\bI{\{\bm{W}_{t-p:t} = \bm{1}_{p+1}\}}}{\Pr(\bm{W}_{t-p:t} = \bm{1}_{p+1})}} here is to make the \right] look like its correct size
      \end{multline*}

      To remove the conditional expectation, we can further take an outer loop of expectation averaged over the past assignment paths.
      So the estimator is estimating a weighted average of lag-$p$ effects.
      When $t \geq m+1$,
      \begin{align*}
      \sum_{\bm{w}_{t-m:f(t-p)-1}} \Pr(\bm{W}_{t-m:f(t-p)-1} = \bm{w}_{t-m:f(t-p)-1}) (Y_t(\bm{w}_{t-m:f(t-p)-1},\bm{1}_{t-f(t-p)+1}) - Y_t(\bm{w}_{t-m:f(t-p)-1},\bm{0}_{t-f(t-p)+1})), \end{align*}
      and when $p+1 \leq t \leq m$,
      \begin{align*}
      \sum_{\bm{w}_{1:f(t-p)-1}} \Pr(\bm{W}_{1:f(t-p)-1} = \bm{w}_{1:f(t-p)-1}) (Y_t(\bm{w}_{1:f(t-p)-1},\bm{1}_{t-f(t-p)+1}) - Y_t(\bm{w}_{1:f(t-p)-1},\bm{0}_{t-f(t-p)+1})). %\label{eqn:OuterLoopExpectation}
      \end{align*}
    inherits: ["Definition 1"]
    depends_on: ["Assumption 1", "Assumption 2", "Horvitz-Thompson estimator"]
    readings:
      - choice: "The conditioning set"
        reading: "W_{t-m:f(t-p)-1} for t>=m+1, W_{1:f(t-p)-1} for p+1<=t<=m"
        evidence: "the displayed equations; the statement's words call the target the m-misspecified effect of eqn:estimandgeneral, which conditions up to t-p-1"
symbols:
  - name: "p, m"
    meaning: "p is the lag the experimenter uses, m the true carryover order; Sections 3, 4.1, and 4.2 set p = m"
  - name: "K"
    meaning: "the number of randomization points after t_0; K+1 coins. In the appendix proof of Lemma 2, K = n-3 under the optimal design and blocks are indexed 0..K+1"
  - name: "t_{K+1}"
    meaning: "T+1, a convention and not a randomization point"
  - name: "Ybar_k"
    meaning: "a block SUM of m periods, not an average"
  - name: "bq"
    meaning: "1 - q"
  - name: "Var^U"
    meaning: "unsubscripted in Corollary 1; the appendix defines U1 and U2"
```

## Setting as formalized

Periods are 0-indexed, so the paper's period `t` is Lean's `t − 1`.
* A regular switchback design (Definition 1) is a map `f : Fin T → Fin T` with `f t ≤ t`,
  monotone and idempotent. `f t` is the randomization point that determines period `t`, and the
  randomization points are the range of `f`. Definition 1 requires `t₀ = 1` (here `f 0 = 0`,
  forced by `f t ≤ t`) and `K ≥ 1`. The Lean class also allows `K = 0`, the single coin, which
  matters for finding 2 (`Switchback.Proper` is `K ≥ 1`).
* Coins are independent with `Pr(W_u = 1) = q_u ∈ (0, 1)` at every period (`Coins`, a
  `bernoulliDesign`). Only the coins at randomization points are used.
* Potential outcomes `Y t w` take the whole assignment path. Assumptions 1–2 (non-anticipation
  and `m`-carryover) are `Carry m Y`: `Y t w` depends only on `w` over `[t − m, t]`. Assumption 3
  is `|Y| ≤ B`.
* The estimand `τ_p` and the HT estimator `τ̂_p` average over the periods `t ≥ p` (the paper's
  `{p + 1, …, T}`). `f^p(t)`, the randomization points that determine `[t − p, t]`, is `pts p t`.
* The risk is `E[(τ̂_p − τ_p)²]` (`Switchback.risk`). Since `τ̂_p` is unbiased this is the
  variance (`risk_eq_var`).

## Results

| Result | Lean | Verdict |
|---|---|---|
| Proposition 1 | `Switchback.E_tauHat` (every `p ≥ m`) | as stated (remark) |
| Lemma EC.3 | `E_htTerm_sq` | as stated (nit) |
| Lemma EC.4 | `E_htTerm_mul`, `Switchback.risk_eq` | as stated (nit) |
| Lemma 1 | `Switchback.risk_le_risk_yConst`, `Switchback.riskMinus_eq`; `Counterexamples.yAlt_attains_worst_risk` | corrected (minor) |
| Lemma EC.5 | `Switchback.E_term_const`, `Switchback.risk_plus_eq` | as stated (nit) |
| Lemma EC.2 | `elegant`, `elegant_eq_iff` | as stated (nit) |
| Theorem 1 | `fair_of_isOptimalAmong`; `Switchback.risk_yConst_half_le`, `Switchback.risk_yConst_eq_half_iff` | as stated (nit) |
| Lemma EC.6 | `Switchback.E_term_const_half`, `Switchback.risk_half_plus` | as stated (nit) |
| Theorem 2 | `Opt.fStar_isOptimalAmong`, `ident_isOptimalAmong`, `Opt.fStar_minimax_risk`, `Switchback.phi_ge`, `Opt.phi_fStar`; `Counterexamples.program7_not_equivalent` | corrected (moderate) |
| Lemma EC.7 | `Counterexamples.startEnd_false` | false, counterexample (moderate) |
| Lemma EC.10 | `Counterexamples.balanced_false` | false, counterexample (moderate) |
| Algorithm 1 | `Switchback.pWeak_valid`; `Counterexamples.algorithm1_counterexample`, `Switchback.algorithm1_zero_prob_pos`, `Switchback.algorithm1_zero` | corrected (moderate) |
| Lemma 2 | `Opt.risk_fStar_half_eq` | as stated (nit) |
| Corollary 1 | `Opt.risk_fStar_half_le_VU2`, `Opt.E_sigma2_eq_VU2`; `Counterexamples.VU2_lt_VU1` | as stated (minor, in the proof) |
| Theorem 3 | `thm_3_clt`; `thm_3_unbounded_counterexample` | corrected (minor) |
| Corollary 2 | `Opt.risk_fStar_half_eq_of_carry_le` (part i), `cor_2_ii_clt` (part ii) | as stated (minor, in the proof) |
| Section 3.4, `τ_p = τ_m` (Section 4.3 of v4) | `Counterexamples.tau_p_ne_tau_m` | false, counterexample (minor) |
| Lemma EC.1 | none (cited) | not formalized |
| Lemmas EC.8, EC.9 | none (Python) | not formalized |
| Proposition EC.1 | none (Python) | not formalized (minor) |

## Findings

### 1. Lemma 1's "only two dominating strategies" is false for `m = 0` (minor)

Lemma 1 says the risk over `|Y| ≤ B` is maximized at `Y⁺ ≡ B` and `Y⁻ ≡ −B`, and only there. The
first part is right (`Switchback.risk_le_risk_yConst`, any `p ≥ m`). The uniqueness fails for
`m = 0`: with `T = 2`, `𝕋 = {1, 2}`, and fair coins, the outcomes `Y = (1, −1)` (constant in the
assignment) have risk `2`, the same as `Y⁺` (Lean, `yAlt_attains_worst_risk`). With no carryover and
a coin in every period, each period's term depends only on `(Y_t(1) + Y_t(0))²`, so the sign can
flip period by period.

For `m ≥ 1` uniqueness holds on the persistent outcomes `Y_t(1_{m+1})`, `Y_t(0_{m+1})` (by hand):
consecutive windows share a coin, which forces one common sign. The paper's proof shows strictness
only for interior values, not for mixed signs `±B` (nit). The lemma is also silent on coordinates
of `Y` that the risk never reads (outcomes off the persistent paths), so uniqueness is false in that
sense for every `m` (nit, by hand). Nothing downstream uses uniqueness.

### 2. Theorem 2's reduction, Lemma EC.7, and Lemma EC.10 fail for short horizons (moderate)

Theorem 2 says the design problem is equivalent to program (7). The proof argues through
Lemma EC.7 (any optimal design has `t₁ ≥ m + 2` and `t_K ≤ T − m`) and Lemma EC.10 (the first and last
gaps differ by at most one, and so do any two middle gaps). At `T = 6`, `m = 2`:

- `{1, 2}` is optimal among the designs with `K ≥ 1`, with `phi = 68`, and so is `{1, 6}`.
- `{1, 4}`, with `phi = 72`, is the only design with `K ≥ 1` that meets Lemma EC.7, and program (7)
  selects it.
- The designs that meet Lemma EC.10, among them `{1, 4}` and `{1, 2, 6}`, all have `phi ≥ 72`.

Lean proves that optimal designs exist and that none of them satisfies Lemma EC.7
(`startEnd_false`) or Lemma EC.10 (`balanced_false`), and that no minimizer of program (7) is
optimal (`program7_not_equivalent`). Python enumerates all 31 designs with `K ≥ 1`. The single coin
`{1}` (`K = 0`, excluded by Definition 1) has `phi = 64`, which meets the lower bound
`16 m (T − 2m)`.

How short is short (hand computation and Python): `{1, 2}` has `phi = 4(T − m)² + 4`, and for even
`T` in this range program (7) selects `{1, T/2 + 1}`, with `2T²`. So the reduction fails for `T` up
to roughly `(2 + √2)m`, for example at `m = 6`, `T = 20`, `788` against `800`. The loss can be
large: at `m = 5`, `T = 8` the selected design has `phi = 72` against an optimum of `40`. No
failure was found at `T ≥ 4m`: the test enumerates every design for `m ≤ 3` and `4m ≤ T ≤ 12`, and a
search outside the test covered designs with `K ≤ 3` for `m = 5`, `T ≤ 22` and `m = 6`, `T ≤ 26`.
That the reduction is right for all `T ≥ 4m` is not proved.

The severity is moderate because the reduction is a claim of Theorem 2 itself, and it is what a
reader would solve when `T/m` is not an integer. The main conclusion, the closed form for `T = nm`,
`n ≥ 4`, holds and is proved in Lean by another route. Lemma EC.8 held in every case checked
(`m ≤ 4`, `T ≤ 11`, Python).

### 3. `τ_p = τ_m` is false for `p > m` (minor)

Section 4.3 of v4 says that when `p > m`, "the lag-p causal effect is essentially the lag-m causal
effect", and the proof of Corollary 2 uses `τ_p = τ_m` and `τ̂_p = τ̂_m`. (The label in Lean and in
the outline keeps an earlier "Section 3.4".) The potential outcomes agree, but the estimands average
over different periods (`{p + 1, …, T}` against `{m + 1, …, T}`). With `m = 0`, `p = 1`, `T = 2`, and
`Y_t(w) = t·1{w_t = 1}`, `τ_0 = 3/2` and `τ_1 = 2`, and `E τ̂_1 = τ_1 ≠ τ_0` (Lean,
`tau_p_ne_tau_m`). What is true is that `τ̂_p` is unbiased for `τ_p` (`E_tauHat` for every `p ≥ m`)
and that Lemma 2's formula gives `Var(τ̂_p)` (`risk_fStar_half_eq_of_carry_le`), which is
Corollary 2(i).

The procedure for identifying `m` (Section 4.4) takes `τ_{p₁} − τ_{p₂} = 0` under `m ≤ p₁`. By the
same example the difference is not zero. For bounded outcomes it is `O(1/n)` against a standard
error of order `n^{−1/2}`, so it is harmless for long horizons (by hand).

### 4. Theorem 3 omits Assumption 3 and is false without it (minor)

Theorem 3 lists Assumptions 1, 2, and 4, but not 3, the bound on the outcomes, which its proof uses.
Lean shows that the omission matters (`thm_3_unbounded_counterexample`): with `m = 1` and outcomes
`n − 1` in the second period and `0` elsewhere, `Var(τ̂) = 4` for every `n`, so Assumption 4 holds, and
`(τ̂ − τ)/√Var(τ̂)` is `±1` with probability `1/2` each. These outcomes change with `n`. Along one fixed
sequence, `Y_t = t!` fails too: the last block's share of the variance tends to 1 and the standardized
estimator tends to a random sign (by hand; Python checks that the share increases through `n = 9`
for `m = 1, 2`). With Assumption 3 the theorem holds (Lean, `thm_3_clt`).

The proof's bound `|X_{n,i}| ≤ B/(n − 1)` should be `4B/(n − 1)` (nit; Python checks that `4B/(n − 1)`
is attained). The rate is unaffected. Corollary 2(ii) does not share the omission: it assumes
Assumptions 1 to 3.

### 5. Proposition EC.1's words name the wrong conditional target (minor)

For `p < m`, Proposition EC.1 gives the conditional mean of the period-`t` term. Its displays
condition on `W_{t−m : f(t−p)−1}` and are right. The statement's words call the target the
`m`-misspecified lag-`p` effect `τ^{(m)}_p`, which conditions on the assignments up to `t − p − 1`.
The two differ when `f(t − p) < t − p`. With paper periods 1 to 5, `𝕋 = {1, 3}`, `m = 3`, `p = 1`,
the conditional mean of the `t = 5` term given `W₂ = 1`, `W₃ = 0` is `0`, while the lag-`p` target is
`7` (Python). Two nits: the statement writes "lag-t" for lag-`(t − 1)`, and the proof does not treat
the case `p + 1 ≤ t ≤ m`.

### 6. Algorithm 1 is not a valid test (moderate)

Algorithm 1 draws `I` new assignment paths, recomputes `τ̂^{[i]}` with the observed outcomes held
fixed, and returns `p̂_F = I⁻¹ ∑ᵢ 1{|τ̂^{[i]}| > |τ̂|}`: "For large `I`, this is exact." The inequality is
strict, so draws that tie with the realized statistic count for nothing, although the realized path
is itself one of the equally likely draws. The statistic takes few values when there are few coins,
and ties are the rule because swapping the arms flips the sign of `τ̂` under the null.

- Lean, `algorithm1_counterexample`: on the optimal design for `m = 1`, `T = 4`, with `Y ≡ 1`, the
  sharp null holds and a 5% test rejects with probability at least `1/2` for every `I` and all
  draws, and with probability exactly `1/2` as `I → ∞`.
- Lean, `algorithm1_zero_prob_pos`: under every design and every true sharp null, `p̂_F = 0` with
  positive probability, for every `I`. So the test exceeds every small enough level.
- Lean, `algorithm1_zero`: when all outcomes are zero the test always rejects.
- Python, with unequal outcomes and `m = 1`: a 5% test rejects a true null with probability `1/2`,
  `1/8`, and `1/16` at `n = 4`, `6`, and `8`.

Repair: count `|τ̂^{[i]}| ≥ |τ̂|`. The limiting p-value is then valid, `Pr(p ≤ α) ≤ α`, for every design,
lag, and `α ≥ 0` (Lean, `pWeak_valid`). With finitely many draws the usual p-value is
`(1 + #{i : |τ̂^{[i]}| ≥ |τ̂|})/(1 + I)`; its validity is a standard fact not proved here. The severity is
moderate because a reader would copy the algorithm, but the distortion shrinks quickly as the number
of coins grows, and the paper's own simulations use long horizons.

### 7. `V^U1 ≤ V^U2` is false as printed (minor)

The proof of Corollary 1 bounds `Var(τ̂_m) ≤ V^U1 ≤ V^U2`. The printed `V^U1` has coefficient 4 on the
last block, where the derivation gives 3, and with 4 the second inequality fails: at `m = 1`,
`n = 4`, and `Y ≡ 1`, `(T − m)² V^U1 = 34` and `(T − m)² V^U2 = 32` (Lean, `VU2_lt_VU1`). With
coefficient 3 the chain held in 800 random cases (Python). `Var(τ̂_m) ≤ V^U2`, which is what the
corollary needs, is right and proved in Lean without `V^U1`.

### 8. Nits

* Proposition 1 says "lag-`p`" without saying that `p ≥ m`. Its proof writes
  `Y_t^obs = Y_t(1_{p+1})` on the event `W_{t−p:t} = 1`, which needs it (remark).
* Lemmas EC.3, EC.5, and EC.6 say `t ∈ [T]` where they mean `t ≥ m + 1`. Lemma EC.4's case (3)
  writes the probability as `1 − 2/2^{J°}`, true only for fair coins.
* Lemma EC.2 writes `I ⊆ [T]` for `I ⊆ [n]`. The proofs of Lemma 1 and Theorem 1 write the cross
  sum as `∑_{t<t'}` without the factor 2; the conclusions are unaffected.
* Lemma EC.8's proof writes `4(m − 1)B²` for `4mB²`.
* Lemma 2's proof uses `Ȳ_0` where it means `Ȳ_k`; its eight-case enumeration is right.
* Corollary 2(ii)'s proof normalizes by `Var(τ̂_m)` instead of `Var(τ̂_p)` and centres at `τ_p`
  instead of `E τ̂_p`.

Assumption 4's sufficient condition (positive outcomes) is right. Example 8, Table 1, and Example
EC.2 match the Python enumeration.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| all | outcomes are functions of the whole path, with `Carry m Y` | encodes non-anticipation and `m`-carryover | stated (Assumptions 1 and 2) |
| Proposition 1 | `m ≤ p` | biased for `p < m` | implied: Section 2.2 takes `p = m`, and Section 4.3 says the estimator is biased for `p < m` |
| Lemma 1, Theorem 2 (`thm_2_risk`) | `|Y t w| ≤ B` for every path | the outcome set of the minimax problem | stated (Assumption 3) |
| Theorems 1 and 2, Lemmas EC.7 and EC.10 | `B > 0` | at `B = 0` every design has risk 0 | stated in Assumption 3 |
| Theorem 1 | `m < T` | the estimator divides by `T − m` | presupposed by the estimator |
| Theorem 2 closed forms | the class of competing designs contains `𝕋*` (or `[T]`) | optimality among a class needs membership | proved for the paper's class `K ≥ 1` when `n ≥ 4` (`Opt.fStar_proper`); stated for any class, so also with the single coin included |
| Theorem 2, `m = 0` | `T ≥ 1` | no periods otherwise | presupposed |
| Lemma EC.7, Lemma EC.10, program (7) | competing designs have `K ≥ 1` | with `K = 0` allowed the optimum at `T = 6`, `m = 2` is the single coin | stated: `K` is "a positive integer" |
| Theorem 3 | `|Y| ≤ B`, one `B` for all `n` | false without it (finding 4) | **not stated**; the correction |
| Theorem 3, Corollary 2(ii) | `Var ≥ c/n` for all large `n`, `c > 0` | the variance floor | stated (Assumption 4; in the corollary's text) |
| Theorem 3, Corollary 2(ii) | `m ≥ 1`, or `p ≥ 1` | `T = nm` (or `np`) must be positive | presupposed by `T = nm` |
| Algorithm 1, repair | `α ≥ 0` | the event is empty for `α < 0` | harmless |

No cited result enters as a hypothesis.

## Upstream search

Searched with `scripts/find-upstream.py`; logs in `~/data/experiment-lib/logs/upstream-search/`:
`2026-12-24-bsz-rederivation.txt`, `2026-12-24-bsz-fixes.txt`, and `2026-12-24-bsz-fixes-clt.txt`.

| Ingredient | Verdict | Evidence |
|---|---|---|
| A CLT for Theorem 3 and Corollary 2(ii) | present, used | `dependency_studentized_cdf` (`vendor/Causalean/Experimentation/DesignBased/DependencyCLT.lean`): bounded centred summands on finite designs with a dependency graph of bounded degree and variance of at least a constant times their number |
| Independence of functions of disjoint blocks of coins | present, used | `indepFun_prodDesign_of_depends_on_disjoint_blocks` (Causalean) |
| The Romano and Wolf (2000) CLT itself (Lemma EC.1) | absent | terms `Romano`, `Hoeffding.?Robbins`, `m.?dependen(t\|ce)`, `triangular array`. PaperLib's `RomanoWolf.lean` is the multiple-testing procedure. Judged by title only: `MDependentCLT.lean` and `MultivariateMDependent.lean` are stationary CLTs and `Concentration/MDependent.lean` has tail bounds |
| Validity of a randomization p-value (`pWeak_valid`) | present in this repo, not used | `ExperimentLib.WangBakhitovCoey.pval_valid`, in another paper's folder, which this folder may not import. PaperLib's `PermutationTest.lean` and `PairedSignWilcoxon.lean` cover tests invariant under a group, not a general design |
| Minimax switchback designs (`phi_ge`) | absent | terms `switchback`, `minimax design\|optimal design`: only this folder, other papers in this repo, and D-optimal design for linear models |

## How each claim was verified

* Lean, sorry-free: Proposition 1, Lemmas EC.2 to EC.6, Lemma 1 (domination), Theorem 1,
  Theorem 2's closed forms and the lower bound for all `T`, Lemma 2, Corollary 1 (both parts),
  Corollary 2 (both parts), Theorem 3 with Assumption 3, the repaired Algorithm 1, and the
  counterexamples in findings 1, 2, 3, 4, 6, and 7.
* Python only: finding 5, the constant in finding 4, the rejection rates at `n = 6` and `8` in
  finding 6, the range of failures in finding 2, Lemmas EC.8 and EC.9 on small cases, the uniqueness
  of `𝕋*` for small `(m, n)`, and the examples. Lemma 2, Corollary 1, and Lemmas EC.5 and EC.6 are
  also enumerated as cross-checks.
* By hand only: uniqueness in Lemma 1 for `m ≥ 1`, the limit along `Y_t = t!`, and the remark on
  Section 4.4.

## Not formalized or not checked

* Lemma EC.1, the cited Romano and Wolf (2000) CLT. It was not compared with its source. Theorem 3 and
  Corollary 2(ii) use a dependency-graph CLT instead.
* Lemmas EC.8 and EC.9: steps of the paper's proof of Theorem 2, made unnecessary by `phi_ge`.
* Uniqueness of `𝕋*` in Theorem 2: Lean proves optimality, not that `𝕋*` is the only optimum.
  Python confirms uniqueness for `(m, n)` in `(1, 4)`, `(1, 7)`, `(2, 4)`, `(2, 5)`, `(2, 6)`, and
  `(3, 4)`.
* Whether the reduction to program (7) holds for every `T ≥ 4m` (finding 2).
* Proposition EC.1, validity of the repaired Algorithm 1 with finitely many draws, Section 4.4
  (identifying `m`), and Sections 5 and 6 (simulations and application).

## Verification

Run on 2026-12-24, after the review fixes:

- `scripts/lake-locked.sh build ExperimentLib.Papers.BojinovSimchiLeviZhao.Paper` succeeds. The full
  library was not rebuilt.
- `scripts/axcheck.sh BojinovSimchiLeviZhao`: 39 aliases (`paper_result` and `paper_witness`) pass
  (standard axioms only, no vacuous alias, no missing witness).
- `tests/test_exact_bojinov_simchi_levi_zhao.py`: 63 tests pass in about a second.
- `check-note-outline.py`, `check-outline-coverage.py`, `check-grades.py`, and `check-sketches.py`
  pass with `--require`.
- The statements added or changed in the fixes were graded by their author. A separate reader
  (2026-12-24) then checked those grades and changed one (`thm_2_m0`).

## Statement grades

The reviewer's grades, updated for the statements added or changed on 2026-12-24, whose entries were
written by the agent that wrote the statements.

```yaml
- alias: prop_1
  label: "Proposition 1"
  grade: matched
  back_translation: |
    For every horizon T, regular switchback design, coins in (0,1), naturals m <= p, and
    potential outcomes with m-carryover (Y_t depends on the path only over [t-m, t]): E[tau_hat_p] = tau_p,
    where both average over t >= p with divisor T-p.
- alias: lemma_EC_3
  label: "Lemma EC.3"
  grade: matched
  back_translation: |
    For every coins q, nonempty coin set A, and reals y1, y0, the centred term
    J_A = y1 (1{A all 1}/prod_A q - 1) - y0 (1{A all 0}/prod_A (1-q) - 1) has
    E[J_A^2] = (1/prod_A q - 1) y1^2 + 2 y1 y0 + (1/prod_A (1-q) - 1) y0^2.
    The paper's I_t is J_A at A = f^m(t) and y_a = Y_t(a_{m+1}).
- alias: lemma_EC_4
  label: "Lemma EC.4"
  grade: matched
  back_translation: |
    For every coins q, coin sets A and B, and reals y1, y0, y1', y0', with O = A intersect B:
    E[J_A(y1,y0) J_B(y1',y0')] = (1/prod_O q - 1) y1 y1' + (1/prod_O (1-q) - 1) y0 y0'
    + 1{O nonempty} (y1 y0' + y0 y1'). In particular it is 0 when O is empty.
- alias: lemma_EC_4_risk
  label: "Lemma EC.4"
  grade: side result
  back_translation: |
    For every design, coins, m <= p, and outcomes with m-carryover, the risk E(tau_hat_p - tau_p)^2 equals
    (T-p)^-2 times the sum over t, t' >= p of the Lemma EC.4 covariance at O = f^p(t) intersect f^p(t').
- alias: lemma_1
  label: "Lemma 1"
  grade: repair
  back_translation: |
    For every design, coins, m <= p, outcomes with m-carryover and |Y_t(w)| <= B:
    r(S,Q,p,Y) <= r(S,Q,p,Y == B). Domination only; no uniqueness is claimed.
- alias: lemma_1_minus
  label: "Lemma 1"
  grade: repair
  back_translation: |
    For every design, coins, p, and real B: the risk at the constant outcomes -B equals the risk at the
    constant outcomes B.
- alias: lemma_1_counterexample
  label: "Lemma 1"
  grade: counterexample
  back_translation: |
    With T = 2, m = p = 0, a coin in each period, fair coins, and Y = (1, -1) constant in the assignment:
    |Y| <= 1, Y is neither the constant 1 nor the constant -1, and its risk equals the risk at the constant 1.
- alias: lemma_EC_5
  label: "Lemma EC.5"
  grade: matched
  back_translation: |
    For every design, coins, m, periods t and t', and constant outcomes c = B or c = -B, with
    O = f^m(t) intersect f^m(t') and I_t the centred term of the paper:
    E[I_t^2] = (1/prod_{f^m(t)} q + 1/prod_{f^m(t)} (1-q)) B^2; E[I_t I_t'] = 0 if O is empty; and
    E[I_t I_t'] = (1/prod_O q + 1/prod_O (1-q)) B^2 otherwise.
- alias: lemma_EC_5_risk
  label: "Lemma EC.5"
  grade: side result
  back_translation: |
    For every design, coins, p, and real B, at the constant outcomes B the whole risk is
    (T-p)^-2 sum_{t,t' >= p} B^2 1{O nonempty} (1/prod_O q + 1/prod_O (1-q)), O = f^p(t) intersect f^p(t').
- alias: lemma_EC_2
  label: "Lemma EC.2"
  grade: matched
  back_translation: |
    For every finite index set of size n and q_i in (0,1):
    2^(n+1) <= 1/prod q_i + 1/prod (1-q_i).
- alias: lemma_EC_2_eq
  label: "Lemma EC.2"
  grade: matched
  back_translation: |
    Under the same hypotheses, equality 1/prod q_i + 1/prod (1-q_i) = 2^(n+1) holds if and only if
    every q_i = 1/2.
- alias: thm_1
  label: "Theorem 1"
  grade: regularity
  back_translation: |
    Let T be greater than m, B positive, and C any class of regular designs. If (S, Q) is optimal in C, then q_u = 1/2 at
    every randomization point u of S. Here (S, Q) is optimal in a class C if S is in C and its worst-case risk, sup of the risk over
    outcomes with m-carryover and |Y| <= B, is at most that of every design in C with any coins.
- alias: thm_1_le
  label: "Theorem 1"
  grade: side result
  back_translation: |
    For every design, coins Q, p, and real B: at the constant outcomes B, the risk with fair coins is at most
    the risk with Q, for the same design.
- alias: thm_1_eq
  label: "Theorem 1"
  grade: side result
  back_translation: |
    For every design, coins Q, p < T, and B != 0: the risk at the constant outcomes B under Q equals the
    risk under fair coins if and only if q_u = 1/2 at every randomization point u.
- alias: lemma_EC_6
  label: "Lemma EC.6"
  grade: matched
  back_translation: |
    With fair coins, for every design, m, periods t and t', and constant outcomes B or -B:
    E[I_t^2] = 2^(J+1) B^2 with J = |f^m(t)|; E[I_t I_t'] = 0 if J0 = |f^m(t) intersect f^m(t')| = 0;
    and E[I_t I_t'] = 2^(J0+1) B^2 if J0 >= 1.
- alias: lemma_EC_6_risk
  label: "Lemma EC.6"
  grade: side result
  back_translation: |
    For every design, m, and real B, with fair coins at the constant outcomes B:
    r = (T-m)^-2 B^2 sum_{t,t' >= m} g(|f^m(t) intersect f^m(t')|), g(0) = 0 and g(j) = 2^(j+1) otherwise.
- alias: thm_2
  label: "Theorem 2"
  grade: repair
  back_translation: |
    For n >= 4, m >= 1, T = nm, B > 0, and any class C of regular designs that contains
    T* = {0, 2m, 3m, ..., (n-2)m}: T* with fair coins is optimal in C. Here (S, Q) is optimal in a class C if S is in C and its worst-case risk, sup of the risk over
    outcomes with m-carryover and |Y| <= B, is at most that of every design in C with any coins.
    Optimality only, not
    uniqueness; the equivalence with program (7) is dropped.
- alias: thm_2_risk
  label: "Theorem 2"
  grade: repair
  back_translation: |
    For n >= 4, m >= 1, T = nm, every regular design S, coins Q, real B, and outcomes with m-carryover and
    |Y| <= B: r(T*,fair,m,Y) <= r(T*,fair,m,Y == B) <= r(S,Q,m,Y == B), where T* has randomization points
    {0, 2m, 3m, ..., (n-2)m}. So T* with fair coins is minimax; uniqueness is not claimed.
- alias: thm_2_lower
  label: "Theorem 2"
  grade: side result
  back_translation: |
    For every T, regular design S, and m: 16 m (T - 2m) <= phi(S,m), where phi is the double sum of
    lemma_EC_6 without B^2 and (T-m)^-2.
- alias: thm_2_attained
  label: "Theorem 2"
  grade: side result
  back_translation: |
    For n >= 4, m >= 1, T = nm: phi(T*,m) = 16 m (T - 2m).
- alias: thm_2_m0
  label: "Theorem 2"
  grade: regularity
  back_translation: |
    For T >= 1, B > 0, m = 0, and any class C of regular designs that contains [T]: a fair coin in every
    period is optimal in C. Here (S, Q) is optimal in a class C if S is in C and its worst-case risk, sup of the risk over
    outcomes with m-carryover and |Y| <= B, is at most that of every design in C with any coins.
- alias: thm_2_counterexample
  label: "Theorem 2"
  grade: counterexample
  back_translation: |
    T = 6, m = 2, any B > 0, designs with K >= 1. {1,4} (paper periods) minimizes the objective of
    program (7), computed from the points t_1 < ... < t_K as printed; and no design that minimizes that
    objective is optimal, with any coins.
- alias: lemma_EC_7
  label: "Lemma EC.7"
  grade: counterexample
  back_translation: |
    T = 6, m = 2, any B > 0, designs with K >= 1. An optimal (S, Q) exists, and no optimal (S, Q) has
    all its points after the first in [m+2, T-m] (paper periods).
- alias: lemma_EC_10
  label: "Lemma EC.10"
  grade: counterexample
  back_translation: |
    T = 6, m = 2, any B > 0, designs with K >= 1. An optimal (S, Q) exists, and no optimal (S, Q)
    satisfies both |(t_1 - t_0) - (t_{K+1} - t_K)| <= 1 and |a - b| <= 1 for all gaps a, b between
    consecutive points of t_1 < ... < t_K.
- alias: algorithm_1
  label: "Algorithm 1"
  grade: repair
  back_translation: |
    For every design, coins, lag p, and outcomes that do not depend on the assignment in periods t >= p:
    let P(z) be the probability that an independent draw z' has |tau_hat(z')| >= |tau_hat(z)|, where
    tau_hat(z') is recomputed with the outcomes observed at z. Then Pr(P <= alpha) <= alpha for every
    alpha >= 0. This is the I -> infinity p-value with >= in place of >.
- alias: algorithm_1_counterexample
  label: "Algorithm 1"
  grade: counterexample
  back_translation: |
    m = 1, T = 4, the optimal design {1,3} with fair coins, Y == 1. The sharp null holds. For every number
    I and all draws, the printed p-value (1/I) #{i : |tau_i| > |tau_hat|} is at most 1/20 with
    probability at least 1/2; and Pr(|tau(z')| > |tau_hat|) is at most 1/20 with probability exactly 1/2.
- alias: algorithm_1_every_design
  label: "Algorithm 1"
  grade: side result
  back_translation: |
    For every design, coins in (0,1), lag, and outcomes satisfying the sharp null: with positive
    probability over the realized path, the printed p-value is 0 for every I and all draws.
- alias: algorithm_1_zero
  label: "Algorithm 1"
  grade: side result
  back_translation: |
    For every design, coins, and lag, with Y == 0: the sharp null holds, and the printed p-value is 0 at
    every realized path, for every I and all draws.
- alias: lemma_2
  label: "Lemma 2"
  grade: matched
  back_translation: |
    For n >= 4, m >= 1, T = nm, outcomes with m-carryover, under T* with fair coins: the risk of tau_hat_m
    (its variance) is (T-m)^-2 (sum_{k=0}^{n-2} d_k + 2 sum_{k=0}^{n-3} S_k S_{k+1}), with block sums Y1_k, Y0_k
    over [(k+1)m, (k+2)m), S_k = Y1_k + Y0_k, d_k = S_k^2 for k in {0, n-2} and 3 Y1_k^2 + 3 Y0_k^2 + 2 Y1_k Y0_k
    otherwise.
- alias: cor_1_bound
  label: "Corollary 1"
  grade: matched
  back_translation: |
    Under the hypotheses of lemma_2: the risk is at most V = (T-m)^-2 sum_{k=0}^{n-2} w_k (Y1_k^2 + Y0_k^2),
    w_k = 4 at the two end blocks and 8 otherwise.
- alias: cor_1_unbiased
  label: "Corollary 1"
  grade: matched
  back_translation: |
    Under the same hypotheses, with O_k the observed block sum: the expectation of
    (T-m)^-2 (8 O_0^2 + sum_{k=1}^{n-3} 32 O_k^2 1{W_{km} = W_{(k+1)m}} + 8 O_{n-2}^2) equals V.
- alias: cor_1_VU1_counterexample
  label: "Corollary 1"
  grade: side result
  back_translation: |
    m = 1, n = 4, Y == 1: the printed V^U1 (coefficients 3, 6, 4, and adjacent products) is 34/9 and
    V^U2 is 32/9. V^U1 appears only in the proof of the corollary.
- alias: thm_3
  label: "Theorem 3"
  grade: repair
  back_translation: |
    Fix m >= 1, B, and a positive c. For every n >= 4 let T = nm, and let Y_n have m-carryover and |Y_n| at most B.
    Under T* with fair coins, if Var(tau_hat_m) >= c/n for all large n, then for every real s,
    Pr((tau_hat_m - tau_m)/sqrt(Var(tau_hat_m)) at most s) tends to Phi(s). The bound B is the added Assumption 3.
- alias: thm_3_counterexample
  label: "Theorem 3"
  grade: counterexample
  back_translation: |
    m = 1, T = n >= 4, outcomes n - 1 in the second period and 0 elsewhere, whatever the assignment. They
    have 1-carryover, Var(tau_hat_1) >= 4/n under T* with fair coins, and
    Pr((tau_hat_1 - tau_1)/sqrt(Var) <= 1) does not converge to Phi(1).
- alias: cor_2_i
  label: "Corollary 2"
  grade: matched
  back_translation: |
    For n >= 4, block length p >= 1, T = np, m <= p, and outcomes with m-carryover, under T* built with p
    and fair coins: the risk of tau_hat_p, which is its variance, is given by the lemma_2 formula with p
    in place of m.
- alias: cor_2_ii
  label: "Corollary 2"
  grade: matched
  back_translation: |
    Fix any m, any p >= 1, B, and a positive c. For every n >= 4 let T = np, and let Y_n have m-carryover and
    |Y_n| at most B. Under T* built with p and fair coins, if Var(tau_hat_p) >= c/n for all large n, then for
    every real s, Pr((tau_hat_p - E tau_hat_p)/sqrt(Var(tau_hat_p)) at most s) tends to Phi(s).
- alias: sec_3_4_tau
  label: "Section 3.4, tau_p = tau_m"
  grade: counterexample
  back_translation: |
    For T = 2 and Y_t(w) = (t+1) 1{w_t = 1} (0-carryover): tau_0 = 3/2, tau_1 = 2, and with a fair coin in each
    period E[tau_hat_1] != tau_0.
```

## Proof sketches

```yaml
- label: "Proposition 1"
  sketch: |
    For `p ≥ m`, on the event that the window `[t − p, t]` is all `a` the observed outcome equals
    the persistent outcome (`obs_mul_allInd`), so each HT term is the centred term `htTerm` plus
    the period effect (`hatTerm_eq`). The window probability is the product of the coin
    probabilities over the determining points (`E_allInd`), so each centred term has mean zero
    (`E_htTerm`), and linearity gives `E_tauHat`.
- label: "Lemma EC.3"
  sketch: |
    This is the case `A = B` of the covariance identity `E_htTerm_mul` for two arbitrary coin
    sets. With a nonempty set the cross-arm indicator is present, giving `2 y₁ y₀`
    (`E_htTerm_sq`).
- label: "Lemma EC.4"
  sketch: |
    Expand the product of two centred terms into four products of normalized indicators. Same
    arm: `E[1{A} 1{B}] = P(A ∪ B)` and `P(A ∪ B) P(A ∩ B) = P(A) P(B)` give `1/P(A ∩ B) − 1`
    (`E_norm_same`). Opposite arms: the two events are disjoint when `A ∩ B` is nonempty and
    independent otherwise, giving `−1` or `0` (`E_norm_opp`). This replaces the paper's
    conditioning on the shared coins. Summing over pairs of periods gives the exact risk
    (`E_sum_htTerm_sq`, `risk_eq`).
- label: "Lemma 1"
  sketch: |
    Write the risk as a double sum of covariance terms (`risk_eq`). Every coefficient
    `1/P − 1` is nonnegative and every product of two outcomes is at most `B²`, so each term is
    largest at `Y ≡ B` (`covC_le_const`), and `Y ≡ −B` gives the same terms (`riskMinus_eq`).
    The printed uniqueness fails at `m = 0`: with two periods, a coin each and `Y = (1, −1)`, the
    cross terms vanish and the risk equals that of `Y ≡ 1` (`yAlt_attains_worst_risk`, through
    `risk_ident`). The repair keeps the maximization and drops "only".
- label: "Lemma EC.5"
  sketch: |
    Specialize the covariance identity `E_htTerm_mul` to constant outcomes `B` or `−B`. Each term then
    collapses to `B² (1/P_O(1) + 1/P_O(0))` for a nonempty overlap `O` and to zero otherwise
    (`covC_const`, `E_term_const`). Summing over pairs of periods gives the risk (`risk_plus_eq`).
- label: "Lemma EC.2"
  sketch: |
    Let `a = ∏ q` and `b = ∏ (1 − q)`. Since `q (1 − q) ≤ 1/4`, `a b ≤ 4^{-n}`, and combining
    this with `(a + b)² ≥ 4ab` gives `1/a + 1/b ≥ 2^{n+1}`. If some `q ≠ 1/2` the product bound
    is strict, which gives the equality case (`elegant_eq_iff`). The paper instead expands
    `∏ (q + (1 − q))` and pairs the terms.
- label: "Theorem 1"
  sketch: |
    By Lemma 1 the worst-case risk of a design is its risk at `Y ≡ B` (`worstRisk_eq`). Compare the terms
    of that risk one by one: `elegant` says each overlap term is smallest at fair coins
    (`risk_yConst_half_le`). A randomization point `u` with `q ≠ 1/2` enters the diagonal term of period
    `max(u, m)`, where `elegant_eq_iff` makes the inequality strict (`risk_yConst_eq_half_iff`). So
    replacing the coins of an optimal design by fair ones cannot lower its worst case, which forces
    `q = 1/2` (`fair_of_isOptimalAmong`).
- label: "Lemma EC.6"
  sketch: |
    Put `q = 1/2` in Lemma EC.5: an overlap of size `j ≥ 1` contributes `2^{j+1} B²` and an empty one
    nothing (`E_term_const_half`). Summed over pairs, the risk is `B² phi / (T − m)²`
    (`risk_half_plus`).
- label: "Theorem 2"
  sketch: |
    Every design has `phi ≥ 16 m (T − 2m)` (`phi_ge`): the weight `2^{j+1}` is at least `4j`, so
    `phi ≥ 4 ∑_u c_u²`, where `c_u` counts the periods whose window reads coin `u`; then `c_u² ≥ 4m` times
    the number of periods assigned to `u`, with a separate bound for the last point before period `m`.
    Evaluating Lemma 2 at `Y ≡ 1` shows that `𝕋*` attains the bound (`phi_fStar`). Optimal designs are the
    fair-coin designs with the smallest `phi` (`isOptimalAmong_iff`), so `𝕋*` is optimal
    (`fStar_isOptimalAmong`). At `m = 0` the bound `phi ≥ 4T` is attained by a coin every period
    (`ident_isOptimalAmong`). This avoids the paper's reduction to program (7), which fails at `T = 6`,
    `m = 2`: a check of all designs shows that every minimizer of the program has `phi ≥ 72`, while
    `{1, 2}` has `68` (`program7_not_equivalent`).
- label: "Lemma EC.7"
  sketch: |
    Take `T = 6`, `m = 2`. Every design on six periods is given by five bits (`exists_swBits`), so finite
    checks settle it. The smallest `phi` with `K ≥ 1` is 68, attained by `{1, 2}`, which is therefore
    optimal (`sw01_isOptimal`). Every design that meets the lemma's conditions has `phi ≥ 72`, so no optimal
    design does (`startEnd_false`).
- label: "Lemma EC.10"
  sketch: |
    The same finite check at `T = 6`, `m = 2`: `{1, 2}`, with gaps 1 and 5, is optimal with `phi = 68`, and
    every design with `K ≥ 1` whose gaps satisfy the two conditions has `phi ≥ 72` (`balanced_false`).
- label: "Algorithm 1"
  sketch: |
    Under the sharp null the recomputed statistic of a draw is the statistic that draw would have given
    (`tauFix_eq`). If the realized `|τ̂|` is the largest possible, no draw exceeds it, so the printed p-value
    is 0 (`pHat_eq_zero_of_max`), and this has positive probability (`max_prob_pos`). For `m = 1`, `T = 4`,
    and `Y ≡ 1`, `|τ̂|` is `8/3` when the two coins agree and `0` otherwise, so the test rejects with
    probability `1/2` (`algorithm1_counterexample`). For the repair, among realizations with `p ≤ α` take the
    one with the smallest `|τ̂|`: all the others are counted in its p-value, so their total probability is at
    most `α` (`pWeak_valid`).
- label: "Lemma 2"
  sketch: |
    Under `𝕋*` every period of block `k` reads the same one or two coins (`pts_fStar`), so the
    block's centred terms add to one centred term in the block sums (`tauHat_blocks`). The
    variance is then a double sum over blocks (`E_sum_htTerm_sq`). Blocks two or more apart
    share no coin, so the sum is tridiagonal (`sum_tridiag`); `Pk_card` and `Pk_adj` give the
    diagonal and adjacent terms.
- label: "Corollary 1"
  sketch: |
    Bound each diagonal term of Lemma 2 by 2 (end blocks) or 4 (middle) times
    `Ȳ_k(1)² + Ȳ_k(0)²`, and `2 S_k S_{k+1}` by twice the sum of the two blocks' squares, which
    gives `V^U2` (`risk_fStar_half_le_VU2`). For unbiasedness, when a block's two coins agree the
    observed block sum is the persistent one (`obsB_sq_mul`), an event of probability `1/2` for
    an end block's single coin and `1/4` for each arm in a middle block; the weights 8 and 32
    give `V^U2` (`E_sigma2_eq_VU2`).
    The paper goes through an intermediate `V^U1`, whose printed last coefficient makes the second step
    false (`VU2_lt_VU1`).
- label: "Theorem 3"
  sketch: |
    This is Corollary 2(ii) with `p = m`, where `τ̂_m` is unbiased. Without bounded outcomes, put all the
    outcome in the second period, growing with `n`: the estimator then depends on one coin, and its
    standardized version is `±1` for every `n` (`thm_3_unbounded_counterexample`).
- label: "Corollary 2"
  sketch: |
    (i) Outcomes with carryover `m ≤ p` also have carryover `p` (`Carry.mono`), so Lemma 2 applies with block
    length `p` (`risk_fStar_half_eq_of_carry_le`). (ii) The centred term of period `t` reads only the coins
    that determine the assignment over `[t − max(m, p), t]` (`hatTerm_congr`). Under `𝕋*` every period is
    within `2p` of its randomization point (`fStar_lookback`), so terms far enough apart share no coin and
    are independent (`depGraph`), and each term has a bounded number of neighbors (`card_nbhd_le`). The
    terms are bounded, and the variance floor makes the variance of their sum grow in proportion to their
    number, so Causalean's dependency-graph central limit theorem applies (`clt_of_lookback`). The paper
    uses blocks and the Romano and Wolf theorem instead.
- label: "Section 3.4, tau_p = tau_m"
  sketch: |
    Take `T = 2`, `m = 0`, `p = 1` and `Y_t(w) = t · 1{w_t = 1}`. The estimands average over
    different periods, so `τ_0 = 3/2` and `τ_1 = 2`, and Proposition 1 gives `E τ̂_1 = τ_1 ≠ τ_0`
    (`tau_p_ne_tau_m`).
```
