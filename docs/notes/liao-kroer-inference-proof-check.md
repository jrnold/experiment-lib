# Proof check: Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets and Paced Auctions" (arXiv:2406.15522v3)

Source: arXiv 2406.15522v3 (6 March 2025). LaTeX source at
`~/data/experiment-lib/papers/2406.15522/src/` (`main.tex` inputs `abs.tex`, `intro.tex`,
`theory.tex`, `fisher_market_results.tex`, `fppe_results.tex`, and the three `_app.tex` files;
`old_fppe_results.tex` is not included). Compiled locally to
`~/data/experiment-lib/papers/2406.15522/build/`, and the printed numbers below come from its
`.aux` file. Licence: CC BY 4.0.

Read from: LaTeX source

This is the long version of Liao and Kroer (ICML 2023, arXiv 2301.02276), which the library
already covers in `Papers/LiaoKroer` (note: `liao-kroer-proof-check.md`). The FPPE half of this
paper repeats that one; the linear Fisher market (LFM) half, the Hessian-free inference, and the
differentiability results are new here. Findings 1, 2, 3, and 7 recur from the conference version.

Status: all stages of the plan below are done. Every numbered result that the plan covers is
formalized, including the central limit theorems, the variance estimators, and the A/B test; the
minimax theorems and a few side results are not (see "What is not formalized"). Findings 1 to 9
and 11 have Lean counterexamples (for finding 4, Theorem 2 only); every other finding is checked
by hand, in Python, or both, as each says. Two independent reviews (a re-derivation and a
back-translation of every statement) were done and their corrections applied. The main text
numbers definitions, assumptions, lemmas, theorems, and corollaries separately; the e-companion restarts each with
the prefix EC. The remarks EC.1 to EC.5 are numbered here in order of appearance.

## Summary

The core theory holds. By independent rederivation, the consistency results (Theorems 1 and 8),
the central limit theorems (Theorems 4, 5, and 10), the consistency of the variance estimators
(Theorems 12 and 13), and the variance formulas are right. A simulated two-buyer FPPE agrees
with the variances in Theorem 10. The errors that matter are in what a practitioner would
compute: the A/B estimator, its interval, and the confidence region for the multipliers.

1. **Major (Section 4.4 and Theorem 14).** Each arm's revenue is computed with supply `π/t₁` or
   `(1 − π)/t₀`, so the estimator converges to `π REV*(1) − (1 − π) REV*(0)`. With no treatment
   effect and `π = 1/4` it reports minus half the revenue. Dividing each arm by its share
   repairs it, and the printed variance is right for the repaired estimator.
2. **Major (Equation (29)).** The A/B interval has half-width `z(σ²(1)/π + σ²(0)/(1 − π))`: the
   square root and the factor `1/√t` are missing, so its width does not shrink. Around the
   repaired estimator its coverage tends to 1. Around the printed center `REV^γ(1) − REV^γ(0)`,
   which is biased (finding 1), it tends to 1 or to 0, depending on the market.
3. **Moderate (Equation (26)).** The region for `β*` uses the chi-square quantile as a radius
   where its square root is needed. With one buyer, a nominal 95% region covers 99.99%.
4. **Minor (Theorems 2 and 3, Corollaries 1 and 2).** The normalization `Σ bᵢ = 1`, `E[vᵢ] = 1`
   is imposed only in the e-companion. Theorem 2 as printed fails without it, by a Lean
   counterexample. Theorem 3 fails too, but that is shown by hand only.
5. **Minor (Corollaries 1 and 2).** They need `t ≥ 2 v̄² log(2n/α)` as well as Equation (9). A
   one-buyer market with `t = 1` is a counterexample for every value of the hidden constant. It
   uses a tolerance, `ε = 1000`, so large that Equation (9) holds with almost no items. For
   `ε ≤ 1` and a large enough constant, Equation (9) implies the missing condition, so
   the corollaries then need only the normalization of finding 4 (by hand).
6. **Minor (Theorem 9).** The proof uses `Σ bᵢ = 1`, which Section 4 never states, and the
   revenue bound then fails with a constant that is uniform over markets. For one fixed market
   the printed `O_p` rate holds. A sharper, logarithm-free bound has a three-line proof.
7. **Minor (Theorem 15).** Part (iii) counts ties between losing bidders, so it is strictly
   stronger than (i) and (ii). Part (i) does not imply (ii) when a positive mass of items is worth
   nothing to every buyer, which the setup allows.
8. **Minor (Theorem 16(i)).** A finite `E[1/bidgap]` at one point does not make the objective
   `C²` there. The formal Theorem EC.1 assumes more, concludes less, and is right.
9. **Minor (Lemma EC.1).** The first bullet is off by a factor of 2; its proof uses a smaller
   radius and is fine.
10. **Minor (Section 3.2.1).** For an unbounded direction `g` the perturbed supply is negative.
11. **Minor (Example EC.2).** The printed function is not the expectation it is said to be, and
    the Hessian belongs to the other region.
12. **Minor (after Theorem EC.3).** The Gaussian and exponential formulas for `hᵢ` drop a `1 +`
    and have the wrong power.
13. **Minor (Lemma EC.6).** The proof ignores ties at the estimated multipliers, which are
    typical. The lemma is true.
14. **Remark (Theorem 7).** Coverage need not be `1 − α` when the limit price is constant.
15. **Nit (Lemmas EC.15 and EC.22).** The envelope and boundedness conditions are misquoted.
16. **Nit.** Misprints with no consequence.

Not settled: finding 17 lists two points that are only suspected.

In Lean, the probabilities in Theorems 2 and 3 and Corollaries 1 and 2 are outer probabilities: the
events quantify over all sampled equilibria and are not shown to be measurable. Each bound holds
because the event contains a measurable one with the stated probability.

## Paper outline

Statements are verbatim from the LaTeX source, with comments and `\label` commands removed and
lines rewrapped, except the standing setup, which is a summary and says so. `\cref` keys are the source's: `as:smo` is Assumption 1, `as:scs` is
Assumption 2, `eq:t_condition` is Equation (9), and `thm:clt` is Theorem 10.

```yaml
estimand: "the limit-market quantities beta*, u*, NSW*, and REV* of LFM(b, v, s, Theta) and FPPE(b, v, s, Theta), and the revenue effect tau_REV = REV*(1) - REV*(0)"
settings:
  limit-market:
    random: "nothing; these are statements about the population market and the convex function H"
    fixed: "the item space (Theta, s), values, and budgets"
    law: "none"
    results:
      - "Section 2 (standing setup)"
      - "Definition 1"
      - "Definition 3"
      - "Lemma 1"
      - "Assumption 1"
      - "Assumption 2"
      - "Equation (17)"
      - "Theorem 15"
      - "Theorem 16"
      - "Theorem EC.1"
      - "Example EC.1"
      - "Example EC.2"
      - "Theorem EC.2"
      - "Definition EC.1"
      - "Theorem EC.3"
      - "Remark EC.1"
      - "Remark EC.2"
      - "Lemma EC.1"
      - "Lemma EC.2"
      - "Section A.3 (closed-form Hessian)"
      - "Section B.1 (scale invariance of LFM)"
      - "Section E.1 (scale invariance of FPPE)"
      - "Normalization (E-Companion B)"
  finite-market:
    random: "nothing once the items are given"
    fixed: "t observed items, each with supply sigma, values, and budgets"
    law: "the empirical supply sigma times the sum of point masses"
    results:
      - "Definition 2"
      - "Definition 4"
  sampled-lfm:
    random: "the items theta^1, ..., theta^t"
    fixed: "b, v, s"
    law: "i.i.d. draws from s, sigma = 1/t; limits as t grows with n fixed; Theorems 2 and 3 and Corollaries 1 and 2 are finite-sample"
    results:
      - "Theorem 1"
      - "Theorem 2"
      - "Theorem 3"
      - "Corollary 1"
      - "Corollary 2"
      - "Theorem 4"
      - "Theorem 5"
      - "Section 3.3 (negative bias of NSW)"
      - "Theorem 7"
      - "Theorem EC.4"
      - "Lemma EC.4"
      - "Lemma EC.5"
      - "Lemma EC.6"
      - "Claim EC.1"
      - "Claim EC.2"
  sampled-fppe:
    random: "the items theta^1, ..., theta^t"
    fixed: "b, v, s"
    law: "i.i.d. draws from s, sigma = 1/t; limits as t grows with n fixed"
    results:
      - "Theorem 8"
      - "Theorem 9"
      - "Theorem 10"
      - "Corollary 3"
      - "Equations (22) to (25) (plug-in estimators)"
      - "Theorem 12"
      - "Equation (26)"
      - "Section 4.3.1 (Hessian-free estimators)"
      - "Theorem 13"
      - "Corollary EC.1"
      - "Lemma EC.23"
  perturbed-supply:
    random: "the items theta^1, ..., theta^t"
    fixed: "b, v, s, the direction g, and the size alpha of order 1/sqrt(t)"
    law: "i.i.d. draws from the perturbed supply s_{alpha,g}"
    results:
      - "Section 3.2.1 (perturbed supply)"
      - "Theorem 6"
      - "Section 4.2.2 (minimax bound for beta)"
      - "Theorem 11"
  ab-experiment:
    random: "the items and the treatment of each item"
    fixed: "b, v(0), v(1), s, and pi in (0, 1)"
    law: "i.i.d. items from s, treatments i.i.d. Bernoulli(pi) independent of the items; two separate markets of t_1 and t_0 items"
    results:
      - "Section 4.4 (budget-split design)"
      - "Theorem 14"
      - "Equation (29)"
      - "Lemma EC.24"
      - "Lemma EC.25"
  general-tools:
    random: "as each cited statement says"
    fixed: "the function class or convex functions"
    law: "i.i.d. observations from P where there is a sample"
    results:
      - "Lemma EC.3"
      - "Remark EC.3"
      - "Definition EC.2"
      - "Definition EC.3"
      - "Lemma EC.7"
      - "Lemma EC.8"
      - "Lemma EC.9"
      - "Lemma EC.10"
      - "Lemma EC.11"
      - "Lemma EC.12"
      - "Remark EC.4"
      - "Remark EC.5"
      - "Lemma EC.13"
      - "Lemma EC.14"
      - "Definition EC.4"
      - "Lemma EC.15"
      - "Lemma EC.16"
      - "Lemma EC.17"
      - "Lemma EC.18"
      - "Lemma EC.19"
      - "Lemma EC.20"
      - "Lemma EC.21"
      - "Lemma EC.22"
results:
  - label: "Section 2 (standing setup)"
    kind: "definition"
    source: "own"
    statement: |
      Let $f(\theta, \beta) = \max_{i} \betai \vithe$, $\Psi(\beta) = -\sumi b_i \log \betai$,
      $H(\beta) = \E_s[f(\theta,\beta)] + \Psi(\beta)$ and $H_t(\beta) = \frac1t \sumtau
      f(\thetau,\beta) + \Psi(\beta)$.
      (Summary of Sections 1.4 and 2, not a quotation: $\Theta$ is the item space with supply $s$,
      $\int s = 1$; $n$ buyers have budgets $b_i > 0$ and values $v_i \in L^1_+$ with $\vbar =
      \max_i \sup_\theta \vithe$ finite;
      $\betast$ minimizes $H$ over $\Rnpp$ in LFM and over $(0,1]^n$ in FPPE, and $\betagam$ does
      the same for $H_t$.)
    inherits: []
    depends_on: []
    readings:
      - choice: "values of buyers who want nothing"
        reading: "E[v_i] is positive for every i in LFM"
        evidence: "otherwise H has no minimizer over R^n_{++}"
  - label: "Definition 1"
    kind: "definition"
    source: "cited: Gao and Kroer (2022)"
    statement: |
      \begin{definition}[Limit LFM]
      The limit equilibrium, denoted $\LFM (b,v,s, \Theta)$, is an allocation-price tuple
      $(x,p(\cd))$ such that the following holds.
      \begin{enumerate}
          \item (Supply feasibility and market clearance) $\sum_i x_i \leq 1$ and $\int p (1 -
          \sum_i x_i) s \diff \t= 0$.
          \item (Buyer optimality) $x_i \in D_i (p)$ all $i$.
      \end{enumerate}
      \end{definition}
    inherits: []
    depends_on: []
    readings:
      - choice: "the demand set D_i(p)"
        reading: "argmax of int v_i x_i s over x_i >= 0 with int p x_i s at most b_i; the supply cap is not in the demand set"
        evidence: "Section 2.1 defines D_i this way just before the definition"
      - choice: "the item space"
        reading: "a probability space (Theta, s) with measurable, a.s. bounded values; the finite-item case is the instance where s is discrete"
        evidence: "Section 2 takes a measurable Theta with supply s of unit mass and v_i in L^1; the i.i.d. sampling results need the probability space"
  - label: "Definition 2"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}[Finite LFM]
          The finite observed LFM, denoted $\oLFM(b,v,\sigma, \gamma)$, is any
          allocation-price tuple $({x}, p) \in \R^{t\times n}_+ \times \Rnp $ such that the
          following hold:
          \begin{enumerate}
            \item (Supply feasibility and market clearance) $\sumi\xtaui \leq 1 $ and
            $\sum_\tau \ptau (1- \sumi \xitau)  = 0$.
            \item (Buyer optimality) $x_i \in D_i (p) = \argmax_{x_i} \{ \sum_\tau \xitau
            \vitau : \sigma \sum_\tau \xitau \ptau \leq b_i , \xitau \geq 0\}$, the demand
            set given the prices.
          \end{enumerate}
      \end{definition}
    inherits: []
    depends_on: ["Definition 1"]
    readings:
      - choice: "the price space, printed as R^n_{++}"
        reading: "R^t_+, one price per observed item"
        evidence: "p^tau is indexed by tau, and an item worth 0 to everyone has price 0"
  - label: "Definition 3"
    kind: "definition"
    source: "cited: Gao and Kroer (2022)"
    statement: |
      \begin{definition}[Limit FPPE, \citet{gao2022infinite}]
          A limit FPPE, denoted $\FPPE(b,v,s, \Theta)$, is the unique tuple $(\beta, p(\cd))
          \in [0,1]^n \times L^1_+ (\Theta)$ such that there exist $x_i : \Theta \to [0,1]$,
          $i\in[n]$ satisfying
          \begin{enumerate}[series = tobecont,itemjoin = \quad]
            \item (First-price)
            Prices are determined by first-price auctions:
            for all items $\theta \in \Theta$, $p(\theta) = \max_i \betai v_i(\theta)$.
            Only the highest bidders win:
            for all $i$ and~$\theta$, $x_i(\theta) > 0$ implies $\betai \vithe =\max_k
            \beta_k v_k (\theta)$
            \item (Feasibility, market clearing)
            Let $\pay_i = \int x_i(\theta) p(\theta) s(\theta)\diff \theta $ be the
            expenditure of buyer $i$.
            Buyers satisfy budgets:
            for all~$i$, $\pay_i  \leq b_i$.
            There is no overselling:
            for all $\theta$, $\sumiton x_i (\theta) \leq 1$.
            All items are fully allocated:
            for all~$\theta$, $p(\theta) > 0$ implies $ \sumiton x_i(\theta) = 1$.
            \item (No unnecessary pacing) For all $i$, $\pay_i < b_i$ implies $\betai = 1$.
          \end{enumerate}
      \end{definition}
    inherits: []
    depends_on: []
    readings:
      - choice: "for all theta"
        reading: "s-almost every theta"
        evidence: "p is an element of L^1"
      - choice: "uniqueness and existence"
        reading: "cited facts, not part of the definition"
        evidence: "the sentence after the definition cites Gao and Kroer (2022)"
  - label: "Definition 4"
    kind: "definition"
    source: "cited: Conitzer et al. (2022)"
    statement: |
      \begin{definition}[Finite FPPE, \citet{conitzer2022pacing}]
          The finite observed FPPE, $\oFPPE(b,v, \sigma , \gamma)$, is the unique tuple
          $(\beta,p) \in [0,1]^n \times \R^t_+ $
          such that there exists $x_i^\tau \in [0,1]$ satisfying:
      \begin{enumerate}
          \item
          (First-price) For all $\tau$, $\ptau = \max_i \betai \vitau$. For all $i$ and
          $\tau$, $\xitau > 0$ implies $\betai \vitau =\max_k \beta_k v_k^\tau$.
          \item
          (Supply and budget feasible)  For all $i$, $ \sigma \sum_\tau \xitau \ptau  \leq
          b_i$. For all $\tau$, $\sumi\xitau \leq 1$.
          \item
          (Market clearing)  For all $\tau$, $\ptau > 0$ implies $ \sumi\xitau = 1 $.
          \item
          (No unnecessary pacing) For all $i$, $ \sigma \sum_\tau \xitau \ptau  < b_i$ implies
          $\betai = 1$.
      \end{enumerate}
      \end{definition}
    inherits: []
    depends_on: ["Definition 3"]
    readings:
      - choice: "the supply sigma"
        reading: "sigma = 1/t for the sampled market, and sigma folded into the values gives the repository's IsFPPE"
        evidence: "isObservedFPPE_iff in Economics/Market/Observed.lean"
  - label: "Equation (17)"
    kind: "result"
    source: "cited: Conitzer et al. (2022)"
    statement: |
      In FPPE, the pacing multipliers relate budgets and utilities via \citep{conitzer2022pacing}
      \begin{align}
          \mubarsti + \deltasti = b_i/ \betasti \;.
      \end{align}
    inherits: ["Definition 3"]
    depends_on: []
    readings: []
  - label: "Lemma 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
          Suppose $H$ is twice continuously differentiable at the equilibrium pacing
          multiplier vector $\betast$.
          Then $\nabla H (\betast) = - \deltast$, and $\nabla\sq H(\betast) \betast =
          [b_1/\betast_1, \dots, b_n / \betast_n]\tp$.
      \end{lemma}
    inherits: ["Definition 3"]
    depends_on: ["Equation (17)"]
    readings:
      - choice: "twice continuously differentiable at beta*"
        reading: "C^2 in a neighborhood of beta*"
        evidence: "Assumption 1 is stated that way, and the proof differentiates Euler's identity"
      - choice: "delta*"
        reading: "b_i minus spend; unique because H is differentiable at beta*"
        evidence: "Section 2.2"
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[\textsf{\scriptsize{SMO}}]
      Let $\betast$ denote the equilibrium inverse bang-per-buck in LFM, or the equilibrium pacing
      multiplier in FPPE.
      Assume the map $\beta \mapsto \fbar(\b)= \E_s[\max_i \betai \vithe ]$ is twice continuously
      differentiable in a neighborhood of $\betast$. We let $\cH\defeq \nabla\sq H (\betast)$.
      \end{assumption}
    inherits: []
    depends_on: ["Section 2 (standing setup)"]
    readings:
      - choice: "E_s"
        reading: "expectation under the limit supply s, with E_s[max_i beta_i v_i] = int max_i beta_i v_i s"
        evidence: "Section 1.4"
  - label: "Theorem 15"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[First-order differentiability]
          The following are equivalent.
          (i) The dual objective $H$ is differentiable at a point $\beta$.
          (ii) The function $\t \mapsto \bidgap(\beta,\theta)$ is strictly positive $s$-almost
          surely:
          \begin{align}
            \P( \{ \t: \bidgap(\beta,\theta) > 0 \} ) = 1
            \;.
           \end{align}
          (iii)
          The set of items that incur ties under pacing profile $\b$ is $s$-measure zero:
          $\P (\theta \in \Theta: \betai \vithe = \betak v_k(\theta)\text{ for some $i\neq
          k$}) = 0 $.
          When one and thus all of the above conditions hold for some $\b$,
          the gradient $\nabla_\b f(\t, \b)$ is well-defined for $s$-almost every $\t$, and
          $\nabla \fbar (\beta) = \E[\nabla f(\t, \b)]$.
          Proof and further technical remarks given in
          \cref{proof:sec:analytical_properties_of_dual_obj}.
      \end{theorem}
    inherits: []
    depends_on: ["Section 2 (standing setup)"]
    readings:
      - choice: "bidgap for n = 1"
        reading: "the second maximum is 0, so the gap is beta_1 v_1"
        evidence: "the text leaves it undefined"
      - choice: "ties in (iii)"
        reading: "as printed, any pair i != k with equal bids"
        evidence: "the display quantifies over all pairs; this reading makes (iii) strictly stronger than (i) and (ii), finding 7"
  - label: "Theorem 16"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[Second-order differentiability, informal]
          If any of the following conditions hold, then $\fbar$ and thus $H$ are $C^2$ at a
          point $\beta$. (i) A stronger form of \cref{eq:as:notie} holds:
          $\E[\bidgap(\beta,\t)\inv] < \infty$. (ii) The angular component of the random
          vector $v=(v_1,\dots,v_n):\Theta \to \Rnp$ is smoothly distributed.
          (iii) $\Theta = [0,1]$, $s$ is the Lebesgue measure, the valuations $v_i(\cdot)$'s
          are linear functions, integrating to~1, with distinct intercepts, and $\b$ is the
          equilibrium inverse bang-per-buck in LFM.
          See Appendix~\ref{sec:analytical_formal} for formal statements.
      \end{theorem}
    inherits: ["Assumption 1"]
    depends_on: ["Theorem EC.1", "Theorem EC.2", "Theorem EC.3"]
    readings:
      - choice: "C^2 at a point"
        reading: "C^2 in a neighborhood of the point"
        evidence: "that is how Assumption 1 uses it"
      - choice: "the informal hypotheses"
        reading: "part (i) as printed: finite E[1/bidgap] at the point and nothing else"
        evidence: "the formal Theorem EC.1 adds differentiability in a neighborhood and concludes less, finding 8"
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[Strong Consistency]
          The NSW, \new{approximate equilibrium} pacing multipliers, and utility vectors in
          the finite LFM are strongly consistent estimators of their counterparts in the limit
          LFM.
      \end{theorem}
    inherits: ["Normalization (E-Companion B)"]
    depends_on: ["Theorem EC.4"]
    readings:
      - choice: "the informal statement"
        reading: "Theorem EC.4"
        evidence: "the paper refers to it for the precise form"
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
          For any failure probability $0< \eta < 1$, let $t \geq 2 {\vbarsq {\log(4n/\eta)}}$.
          Then with probability greater than $1-\eta$, we have $
            |\LNSW^\gam - \LNSW^* |
            \leq O(1) {\vbar \big(\sqrt{n\log ((n+\vbar)t)} +  \sqrt{\log(1/\eta)} \big)}{
            t^{-1/2}},
            $
          where $O(1)$ hides only constants.
          Proof in Appendix~\ref{sec:proof:thm:lnsw_concentration}.
      \end{theorem}
    inherits: ["Normalization (E-Companion B)"]
    depends_on: ["Lemma EC.4", "Lemma EC.5"]
    readings:
      - choice: "O(1)"
        reading: "one absolute constant, uniform over markets, n, t, and eta"
        evidence: "'hides only constants'"
      - choice: "normalization"
        reading: "printed without it; sum_i b_i = 1 and E[v_i] = 1 are used throughout the proof"
        evidence: "E-Companion B, after the scale-invariance discussion; without them the statement is false, finding 4"
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[Convergence of Approximate Market Equilibrium]
          Let $\eps > 0$ be a tolerance parameter and $\alpha \in (0,1)$ be a failure
          probability. Then for any $0\leq \delta \leq \eps/2$, to ensure
            $ \P \big(
            C_\LFM\cap \cBgam(\delta)
            \subset
            C_\LFM\cap \cBst(\epsilon)
            \big) \geq 1 -2 \alpha$
          it suffices to set
          \begin{align}
            t \geq O(1)\vbarsq \min\bigg\{  \frac{1}{
            \ubar{b}\epsilon} , \frac{1}{\epsilon\sq} \bigg\}\bigg(n
            \log\Big(\tfrac{16(2n+\vbar)}{\eps - \delta}\Big) + \log\tfrac{1}{\alpha}\bigg)
            \;,
          \end{align}
          where
          the set
          $C_\LFM$, defined in
          \cref{eq:def_C_LFM}, is the natural region in which $\betast$ must lie, and $O(1)$
          hides absolute constants.
          Proof in Appendix~\ref{sec:proof:thm:high_prob_containment}.
      \end{theorem}
    inherits: ["Normalization (E-Companion B)"]
    depends_on: ["Lemma EC.4", "Lemma EC.5", "Claim EC.1", "Claim EC.2"]
    readings:
      - choice: "C_LFM"
        reading: "the box of Equation (4): beta_i between b_i/(2 nu_i) and 2 (sum_k b_k)/min_k nu_k, which is [b_i/2, 2] after the normalization"
        evidence: "Equation (4) and E-Companion B"
      - choice: "B^gamma(delta), B*(eps)"
        reading: "the delta-optimal set of H_t and the eps-optimal set of H over R^n_{++}"
        evidence: "defined just before the theorem"
  - label: "Corollary 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{corollary}
          Let $t$ satisfy \cref{eq:t_condition}. Then with probability $\geq 1 - 2 \alpha$ it
          holds $H(\betagam) \leq H(\betast) + \epsilon$.
      \end{corollary}
    inherits: ["Normalization (E-Companion B)"]
    depends_on: ["Theorem 3"]
    readings:
      - choice: "the parameter delta in Equation (9)"
        reading: "delta = 0"
        evidence: "beta^gamma is the exact minimizer"
  - label: "Corollary 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{corollary}
          Let $t$ satisfy \cref{eq:t_condition}. Then with probability at least $1 - 2 \alpha$
          we have
          $\| \betagam - \betast \|_2 \leq \sqrt{\frac{8\epsilon }{ \ubar{b}}}$ and $\| \ugam
          - \ust \|_2 \leq \frac{4}{\ubar{b}}\sqrt{8\epsilon / \ubar{b}}$.
      \end{corollary}
    inherits: ["Normalization (E-Companion B)"]
    depends_on: ["Theorem 3", "Lemma EC.5", "Corollary 1"]
    readings:
      - choice: "u^gamma"
        reading: "u_i = b_i/beta_i"
        evidence: "Section 2.1, inverse bang-per-buck"
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[Asymptotic Normality of Nash Social Welfare]
          It holds that
          \begin{align}
            \sqrt{t}(\NSW^\gam - \NSW^*) \tod \cN
            (0, \sigma\sq_{\NSW})
            \;,
          \end{align}
          where $ \sigma\sq_{\NSW}
          = \var(\pst)
          =\int(p^*)\sq s \dt  -(\int p^* s \dt )\sq $.
          Proof in Appendix~\ref{sec:proof:thm:normality}.
      \end{theorem}
    inherits: []
    depends_on: ["Lemma EC.11", "Lemma EC.4"]
    readings:
      - choice: "NSW"
        reading: "sum_i b_i log u_i, the logarithm of Nash social welfare"
        evidence: "Section 2.1; the text writes both NSW and LNSW"
  - label: "Theorem 5"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[Asymptotic Normality of Pacing Multipliers and Utilities]
          Let \cref{as:smo} hold with non-singular Hessian matrix $\cH=\nabla \sq H(\betast)$.
      Then
      \begin{align}
          \sqrt{t} (\beta^\gam - \beta^*) \tod \allowbreak\cN \big(0,
            \Sigma_\beta
            \big), \quad
      \sqrt{t}(u^\gam - u^*) \tod \allowbreak\cN\big
            (0,
            \Sigma_u
            \big) ,
      \end{align}
          where
            $\Sigma_\beta = \cH\inv\allowbreak
            \cov(\must)
            \cH\inv $
          and
            $\Sigma_u =
            \Diag(-b_i/(\betasti)\sq )\allowbreak
            \cH\inv\allowbreak
            \cov(\must) \allowbreak
            \cH\inv\allowbreak
            \Diag(-b_i/(\betasti)\sq ) .$
          Proof in Appendix~\ref{sec:proof:thm:normality}.
      \end{theorem}
    inherits: ["Assumption 1"]
    depends_on: ["Lemma EC.12", "Theorem 15"]
    readings:
      - choice: "non-singular Hessian"
        reading: "automatic: H = Hess(fbar) + diag(b_i/beta_i^2), and fbar is convex"
        evidence: "by hand"
  - label: "Section 3.2.1 (perturbed supply)"
    kind: "definition"
    source: "cited: Duchi and Ruan (2021), specialized"
    statement: |
      \subsubsection{Perturbed Supply}
      First we introduce notation to parametrize neighborhoods of the supply $s$.
      Let $g\in G_d = \{g:\Theta \to \R^d: \E[g]=0, \E[\|g\|\sq]<\infty\}$ be a direction along
      which we wish to perturb the supply $s$.
      Given a vector $\alpha \in \R^d $ signifying the magnitude of perturbation,
      we want to scale the original supply of item $\theta$ by  $\exp(\alpha\tp g(\theta))$ and
      then obtain a perturbed supply distribution by appropriate normalization.
      To do this we define the perturbed supply by
      \footnote{
          In \citet{duchi2021asymptotic} they allow more general classes of perturbations, we
          specialize their results for our purposes.
      }
      \begin{align}
          s_{\alpha,g} (\theta) \defeq C \inv [{1 + \alpha\tp g(\theta)}] s(\theta)
      \end{align}
      with a normalizing constant $C = 1 + \int \alpha\tp g(\theta) s(\theta)\diff\theta$.
      As $\alpha\to 0$, the perturbed supply $s_{\alpha,g}$ effectively approximates
      $
          s_{\alpha,g} (\theta) \propto \exp(\alpha\tp g(\theta)) s(\theta)
      .$
      We let $\betast_{\alpha,g}$, $\ust_{\alpha,g}$ and $\NSWst_{\alpha,g}$ be the limit inverse
      bang-per-buck, price and revenue in $\LFM(b,v,s_{\alpha,g}, \Theta)$.
      Clearly $\betast = \betast_{0,g}$ for any $g$ and similarly for $\ust_{0,g}$ and $\NSW_{0,
      g}$.
    inherits: []
    depends_on: []
    readings:
      - choice: "directions g"
        reading: "every mean-zero square-integrable g, as printed"
        evidence: "for unbounded g the density is negative somewhere for every alpha in a punctured neighborhood of 0, finding 10"
  - label: "Theorem 6"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
          Let \cref{as:smo} hold.
          Then
          \begin{align*}
            & \inf_{\hat \beta_t} \LAR_\b (\{ \hat \beta_t \})
            \geq
            \E[L(\cN(0, \Sigma_\b))] \;,
            \\
            & \inf_{\hat u_t} \LAR_u ( \{ \hat u_t \})
            \geq
            \E[L(\cN(0, \Sigma_u))]
            \;,
            \\
            & \inf_{\widehat \NSW_t} \LAR_\NSW ( \{ \widehat \NSW_t \} )
            \geq
            \E[L(\cN(0, \sigma^2_\NSW))]
            \;,
          \end{align*}
          where $\sigma\sq_\NSW$ is defined in \cref{thm:normality}, and $\Sigma_\b, \Sigma_u$
          in \cref{thm:clt_beta_u}.
          Proof in \cref{sec:proof:thm:nsw_aym_risk}
      \end{theorem}
    inherits: ["Assumption 1"]
    depends_on: ["Section 3.2.1 (perturbed supply)", "Theorem 5", "Theorem 4"]
    readings:
      - choice: "the loss L"
        reading: "symmetric, quasi-convex, and nonnegative"
        evidence: "Section 3.2.2 says symmetric and quasi-convex; nonnegativity is my reading, as in PaperLib's IsBowlShaped, and Duchi and Ruan (2021) was not checked"
      - choice: "order of the quantifiers in LAR"
        reading: "sup over (d, g), then limit in c, then liminf in t, then sup over the ball of radius c/sqrt(t)"
        evidence: "the displayed definition of LAR"
  - label: "Section 3.3 (negative bias of NSW)"
    kind: "result"
    source: "own"
    statement: |
      First, regarding inference, it is interesting to note that
      the observed NSW ($\LNSW^\gam$) is a negatively-biased estimate of the limit NSW
      ($\LNSW^*$), i.e., $ \E[\LNSW^\gam] - \LNSW^* \leq 0$.\footnote{Note
      $ \E[\LNSW^\gam] - \LNSW^* = \E[\min_\beta H_t(\beta)] - H(\betast) \leq \min_\beta
      \E[H_t(\beta)]  - H(\betast)  = 0.$}
      Moreover, it can be shown that, when the items are i.i.d.\ $\E[\min H_t] \leq \E[\min
      H_{t+1}]$  by a simple argument from Proposition~16 from~\citet{shapiro2003monte}.
      Monotonicity tells us that increasing the market size produces, on average, less biased
      estimates of the limit NSW.
    inherits: []
    depends_on: ["Section 2 (standing setup)"]
    readings:
      - choice: "monotonicity in t"
        reading: "E[min H_t] at most E[min H_{t+1}]"
        evidence: "the display; it uses exchangeability of i.i.d. items"
  - label: "Theorem 7"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
          It holds that $\hat \sigma ^2_{\NSW} \toprob \sigma_{\NSW}\sq$.
          Given $0< \alpha < 1$, it holds that
         $
          \lim_{t\to\infty} \P\big( \NSW^* \in [ \NSW^\gam \pm z_{\alpha/2}  \hat
          \sigma_{\NSW}/\sqrt t \,] \big)
            =
            1-\alpha
      $.  Proof in Appendix~\ref{sec:proof_var_est}.
      \end{theorem}
    inherits: []
    depends_on: ["Theorem 4", "Lemma EC.4"]
    readings:
      - choice: "z_{alpha/2}"
        reading: "the 1 - alpha/2 standard normal quantile"
        evidence: "the definition above the theorem gives the alpha/2 quantile, which is negative; Equation (26) fixes it"
      - choice: "sigma_NSW = 0"
        reading: "not excluded as printed; then the coverage limit need not be 1 - alpha"
        evidence: "p* may be a.s. constant, finding 14"
  - label: "Theorem 8"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
          We have $\betagam \toas \betast$,
          and $\REVgam \toas \REVst$. Proof in
          Appendix~\ref{sec:proof:thm:fppe_as_convergence}.
      \end{theorem}
    inherits: []
    depends_on: ["Definition 3", "Definition 4"]
    readings: []
  - label: "Theorem 9"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
          It holds that
          $ \| \betagam - \betast\|_2
          = \tilde O_p(\frac{\sqrt{n} (\vbar + 2\nubar n + 1)}{\ubar{b} \sqrt t})
          $
          and
          $ | \REV^\gam - \REV^* | =
            \tilde{O}_p
            (\frac{\vbar \sqrt{n} (\vbar + 2\nubar n + 1 ) }{ \ubar{b}
            }\frac{1}{\sqrt{t}}).$
          Proof in Appendix~\ref{sec:proof:thm:rev_convergence}.
      \end{theorem}
    inherits: []
    depends_on: ["Lemma EC.4"]
    readings:
      - choice: "O-tilde_p"
        reading: "up to logarithmic factors in t and n, with a constant uniform over markets"
        evidence: "the display keeps every market parameter"
      - choice: "normalization"
        reading: "none is stated in Section 4; the proof uses sum_i b_i = 1"
        evidence: "proof of Theorem 9, finding 6"
      - choice: "nubar"
        reading: "max_i E[v_i]"
        evidence: "Section 1.4"
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[\textsf{\scriptsize{SCS}}]
           Strict complementary slackness holds:
           $\betasti = 1$ implies  $\delta^*_i  > 0$.
      \end{assumption}
    inherits: ["Definition 3"]
    depends_on: []
    readings: []
  - label: "Theorem 10"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
          If
          \cref{as:smo,as:scs} hold, then
          \begin{align}
            &\sqrt{t}(\betagam - \betast) =  \frac1\roott \sumtau D_\beta (\thetau) + o_p(1)
            \; ,
            \\
            &\sqrt{t} (\REV^\gam - \REV^*) = \frac1\roott \sumtau D_\REV(\thetau) + o_p(1)
            \;.
          \end{align}
          Consequently, $ \sqrt{t}(\betagam - \betast )$ and $\sqrt {t} (\REV^\gamma - \REV^*)
          $
          are asymptotically normal with means zero and variances $\Sigma_\beta\defeq
          \E[D_\beta D_\beta\tp ] =  (\cH_B)\pinv \var(\must) (\cH_B)\pinv$ and $\sigma^2_\REV
          \defeq \E[D_\REV (\theta)^2]$.
          Proof in Appendix~\ref{sec:proof:thm:clt}.
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Lemma EC.12", "Lemma EC.14", "Lemma EC.20", "Lemma EC.21", "Lemma EC.22", "Theorem 15"]
    readings:
      - choice: "D_beta, D_REV"
        reading: "D_beta = -(H_B)^+ (mu* - mubar*) and D_REV = p* - REV* + mubar*' D_beta"
        evidence: "Equation (20)"
  - label: "Corollary 3"
    kind: "result"
    source: "own"
    statement: |
      \begin{corollary}
          Let
          \cref{as:smo,as:scs} hold.
          Let $\hat I_= = \{i: \betagami \geq 1- \epsilon_t\}$ and $\hat I_< = [n] \setminus
          \hat I_=$ for some sequence $\epsilon_t$ such that $0\leq \epsilon_t = o(1)$ and
          $\sqrt t \epsilon_t \to  c \in (0,\infty ]$. Then
          $ \P(\hat I_= = I_= \text{ and } \hat I_< = I_<) \to 1$.
      \end{corollary}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Lemma EC.23", "Theorem 10"]
    readings: []
  - label: "Section 4.2.2 (minimax bound for beta)"
    kind: "result"
    source: "cited: Duchi and Ruan (2021), Theorem 1"
    statement: |
      As an immediate application of Theorem 1 from \citet{duchi2021asymptotic}, it holds that
      \begin{align*}
          \inf_{ \{\hat \beta_t\}_t }  \LAR_\beta (\{\hat \beta_t\}_t )  \geq \E[L(\cN( 0,
          (\cH_B)\pinv \var(\must) (\cH_B)\pinv))] \; .
      \end{align*}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Section 3.2.1 (perturbed supply)", "Theorem 10"]
    readings:
      - choice: "the hypotheses"
        reading: "Assumptions 1 and 2, as in Theorem 11"
        evidence: "the pseudo-inverse form needs strict complementarity"
  - label: "Theorem 11"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[Asymptotic local minimaxity for revenue]
         If \cref{as:smo,as:scs} hold, then
            $\inf_{ \{\hat r_t\}} \LAR_\REV ( \{\hat r_t \}) \geq \E[L(\cN(0,
            \sigma\sq_\REV))] \;.
      $
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Section 3.2.1 (perturbed supply)", "Theorem 10"]
    readings:
      - choice: "the loss L"
        reading: "symmetric, quasi-convex, nonnegative on R"
        evidence: "Section 4.2.2"
  - label: "Equations (22) to (25) (plug-in estimators)"
    kind: "definition"
    source: "own"
    statement: |
      To perform inference on $\betast$, we construct estimators for the influence functions
      \cref{eq:def_inf_func}. In turn, this requires estimators for
      the projected Hessian $\cH_B$ (\cref{def:cHB}) and the variance of the utility map $\must$
      (\cref{eq:def:must}).
      First, given a sequence of smoothing parameters $\varepsilon_{\cP,t} = o(1)$ and
      $\varepsilon_{\cP,t} \sqrt t \to c \in (0,\infty]$, we estimate the projection matrix $\cP$
      by
      $
          \hat \cP \defeq \Diag(\indi(\betagami < 1 - \varepsilon_{\cP,t} )) \;.
      $
      For another sequence $\varepsilon_{\cH,t} = o(1)$ with $\varepsilon_{\cH,t} \sqrt t \to
      \infty$, we introduce a numerical difference estimator $\hat \cH$ for the Hessian matrix
      $\cH$, whose $(i,j)$-th entry is
      \begin{align}
          \hat{\cH}_{i j}\defeq[H_t(\betagam_{++})-H_t(\betagam_{+-})
           -H_t(\betagam_{-+})
          +H_t(\betagam_{--})] / (4 \varepsilon_{\cH,t}^2 )
      \end{align}
      with
      $\betagam_{\pm \pm} \defeq  \betagam \pm e_i \varepsilon_{\cH,t} \pm e_j
      \varepsilon_{\cH,t}$,
      and $H_t$ is defined in \cref{eq:def_pop_eg}. Finally, $\hat \cH_B = \hat \cP \hat \cH \hat
      \cP$ is the estimator of $\cH_B$.
      Next, recall $\xgam = (\xitau)_{i,\tau}$ and $(\vitau)_{i,\tau}$ are the allocation and
      values in the finite FPPE.
      Mimicking $\must$ in \cref{eq:def:must}, $\mubarst$ in \cref{eq:def:mubarst} and
      $\cov(\must)$, define the finite sample analogues
      \begin{align}
         \mu^\tau = [x_1^{\tau} v_1^\tau, \dots, x_n^{\tau} v_n^\tau]\tp
         , \quad
         \bar \mu= \frac1t \sumtau \mutau
         , \quad
         \hat \Omega = \frac1t \sumtau (\mutau - \mubar) (\mutau - \mubar)\tp
         \;.
      \end{align}
      With all the new notations, we define the estimators of influence functions in
      \cref{eq:def_inf_func}
      \begin{align*}
          \hat D_\beta^\tau  \defeq - (\hat \cH_B)\pinv (\mutau- \mubar) \;,
          \quad
          \hat D _\REV ^\tau \defeq \ptau - \REV^\gamma + (\mubar) \tp\hat D_\beta^\tau \;.
      \end{align*}
      Given that the asymptotic variances of $\betagam$ and $\REVgam$ are
      $\E[D_\beta D_\beta \tp]$ and $\E[D_\REV\sq]$, respectively, plug-in estimators for the
      (co)variance are naturally
      \begin{align}
          \hat \Sigma_\beta \defeq \frac{1}{t} \sumtau \hat D_\beta^\tau  (\hat D_\beta^\tau
          )\tp = (\hat \cH_B)\pinv  \hat \Omega (\hat \cH_B)\pinv
          \; , \;\;
          \hat \sigma \sq_\REV \defeq \frac{1}{t} \sumtau (\hat D_\REV ^\tau)\sq \; .
      \end{align}
    inherits: []
    depends_on: ["Definition 4"]
    readings:
      - choice: "the allocation behind mu^tau"
        reading: "any equilibrium allocation of the finite FPPE"
        evidence: "ties at beta^gamma are typical, so the allocation need not be unique"
  - label: "Theorem 12"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
          Let the conditions of \cref{thm:clt}
          and the required rate conditions on $\varepsilon_{\cP,t}, \varepsilon_{\cH,t}$ hold.
          Then $\hat \Sigma_\beta \toprob \Sigma_\beta$ and $\hat \sigma_\REV \sq \toprob
          \sigma_\REV \sq$.
          Proof in Appendix~\ref{sec:proof:thm:variance_estimation}.
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Equations (22) to (25) (plug-in estimators)", "Theorem 10", "Corollary 3", "Lemma EC.6", "Lemma EC.13"]
    readings: []
  - label: "Equation (26)"
    kind: "result"
    source: "own"
    statement: |
      For any $\alpha \in (0,1)$, the $(1-\alpha)$-confidence regions for $\betast$ and $\REVst$
      are
      \begin{align}
          \CR_\beta\defeq \betagam + (\chi_{n, \alpha} / \sqrt{t})\hat \Sigma_\beta^{1/2} \B
          \; ,\;\;
          \CI_\REV \defeq[\;\REVgam\pm z_{\alpha/2}  \hat \sigma_{\REV}/\sqrt t \;] \; .
      \end{align}
      where $\chi_{n,\alpha}$ is the $(1-\alpha)$-th quantile of a chi-square distribution with
      degree $n$, $\B$ is the unit ball in $\Rn$, and $z_{\alpha/2}$ is the
      $(1-\frac{\alpha}{2})$-th quantile of a standard normal distribution.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Theorem 12", "Theorem 10"]
    readings:
      - choice: "chi_{n,alpha}"
        reading: "the 1 - alpha quantile of the chi-square law with n degrees of freedom, as printed"
        evidence: "the sentence after the display; the radius should be its square root, finding 3"
      - choice: "the claim"
        reading: "asymptotic coverage 1 - alpha"
        evidence: "'(1 - alpha)-confidence regions'"
  - label: "Section 4.3.1 (Hessian-free estimators)"
    kind: "definition"
    source: "own"
    statement: |
      Define the gap between the highest and the second-highest bids under pacing multiplier
      $\beta$ by
      \begin{align}
          \bidgap(\beta,\theta) \defeq \max \{\betai \vithe  \} - \operatorname{secondmax}\{
          \betai \vithe \} \;,\end{align}
      here $\operatorname{secondmax}$ is the second-highest entry; e.g.,
      $\operatornamewithlimits{secondmax}([1,1,2]) = 1$.
      The condition will require integrability of the inverse of the bid gap, i.e.,
      $\E[\bidgap(\beta,\theta)\inv] < \infty$.
      We introduce a new price function as follows.
      If $I_= \neq \emptyset$,
      we define
      \begin{align*}
          \tilde p^*(\t) =  p^*(\t) \indi\{ \max_{i \in I_=} \betasti \vithe = \max_{i \in
          [n]} \betasti \vithe \}.
      \end{align*}
      If $I_= = \emptyset$, then we define $\tilde p ^*(\t) = 0$.
      The new price function $\tilde p \st$ preserves the price of an item $\t$ if it is won by a
      buyer in $I_=$, and $\tilde p \st$ sets the price to $0$ otherwise.
      For the simplified revenue variance estimator we need an estimator of $I_=$, which naturally
      is $\hat I_= = \{i: \betagami \geq  1 - \varepsilon_{\cP, t} \}$.
      Recall revenue $\REVgam = \frac1t \sumtau \ptau$ and price $\pgam = [p^1, \dots, p ^ t ] \tp
      $.
      Define $\tilde p ^\tau = \ptau \indi \{ \max_{i \in \hat I_=} \betagami \vitau = \max_{i \in
      [n]} \betagami \vitau \} $, $\bar {\tilde p} = \frac1t \sumtau \tilde p ^\tau$.
      Define the simplified variance estimators (neither of which requires Hessian estimation):
      \begin{align}
        \hat \sigma\sq_{\REV, \textup{sim}}= \frac1t \sumtau (\tilde p^\tau - \bar {\tilde
        p})\sq\;,\;
        \hat \Sigma _{\beta, \textup{sim}} = \hat \cP \Diag((\betagami)\sq b_i \inv) \hat \Omega
        \Diag((\betagami) \sq b_i \inv) \hat \cP
        \;.
      \end{align}
    inherits: []
    depends_on: ["Equations (22) to (25) (plug-in estimators)"]
    readings: []
  - label: "Theorem 13"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[Hessian-Free Inference]
          Let the conditions of \cref{thm:clt}
          and the required rate condition on $\varepsilon_{\cP,t}$ hold.
          If additionally $\E[\bidgap (\betast, \t)\inv] < \infty$, then
          $\sigma\sq_\REV = \var (\tilde p \st)$ and
          $\Sigma_\beta = \cP \Diag((\betasti)\sq b_i \inv) \cov(\must) \Diag((\betasti)\sq
          b_i\inv) \cP$.
          Moreover, the Hessian-free variance estimators are consistent, $\hat \Sigma _{\beta,
          \textup{sim}} \toprob \Sigma_\beta$ and $\hat \sigma\sq_{\REV, \textup{sim}} \toprob
          \sigma\sq_\REV$.
          Proof in \cref{sec:proof:simplified_var_est}.
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Theorem EC.1", "Theorem 10", "Section 4.3.1 (Hessian-free estimators)", "Lemma EC.6"]
    readings: []
  - label: "Section 4.4 (budget-split design)"
    kind: "definition"
    source: "own"
    statement: |
      We will refer to the experiment design as \emph{budget splitting with item randomization}.
      The design works in two steps, and closely mirrors how A/B testing is conducted at large
      tech companies.
      \textbf{Step 1. Budget splitting.}
          We create two markets, and every buyer is replicated in each market.
          For each buyer $i$ we allocate $\pi b_i$ of their budget to the market with
          treatment $w=1$, and the remaining budget, $(1-\pi)b_i$, to the market with
          treatment $w=0$.
          Each buyer's budget is managed separately in each market.
      \textbf{Step 2. Item randomization.}
      Let $(\theta^1,\theta^2,\dots)$ be i.i.d.\ draws from the supply distribution $s$.
      For each sampled item, it is applied treatment $1$ with probability $\pi$ and treatment $0$
      with probability $1-\pi$.
      The total A/B testing horizon is $t$. When the end of the horizon is reached, two observed
      FPPEs are formed. Each item has a supply of $\pi/t_1$ in the 1-treated market and
      $(1-\pi)/t_0$ in the 0-treated market. The $1/t_1$ is the scaling required for our CLTs and
      the $\pi$ factor ensures the budget-supply ratio agrees with the limit market;
      due to FPPE scale-invariance, we could equivalently rescale budgets.
      Let $t_0$ be the number of $0$-treated items, and $t_1$ be the number of $1$-treated items.
      Conditional on the total number of items $t=t_1 + t_0$, the random variable $t_1$ is a
      binomial random variable with mean $\pi t$. Let $\gamma(0) = (\theta^{1,1},\dots,
      \theta^{1,t_1})$ be the set of $0$-treated items, and similarly $\gamma(1) =
      (\theta^{0,1},\dots, \theta^{0,t_0})$.
      The total item set $\gamma = \gamma(0) \cup \gamma(1)$.
      The observables in the described A/B testing experiment are
      $$ \hspace{-.1cm}
      \oFPPE \big(\pi b, v(1), \tfrac{\pi}{t_1}, \gamma(1)  \big),\;
          \oFPPE \big( (1-\pi ) b,  v(0), \tfrac{1-\pi}{t_0}, \gamma(0)\big ), $$
      both defined in \cref{def:finite_fppe}.
      Let $\REVgam(w)$ denote the observed revenue in the $w$-treated market.
      The estimator of the treatment effect on revenue is
      $$
           \hat \tau_{\REV} \defeq \REVgam(1) - \REVgam(0).$$
    inherits: []
    depends_on: ["Definition 4"]
    readings:
      - choice: "REV^gamma(w)"
        reading: "sigma times the sum of prices with that arm's own supply sigma, pi/t_1 or (1 - pi)/t_0"
        evidence: "the definition of REV^gamma after Definition 4 and the supplies printed in the design; the other reading, (1/t_w) times the sum, makes Theorem 14 true, finding 1"
      - choice: "t_1 = 0 or t_0 = 0"
        reading: "excluded; probability tends to 0"
        evidence: "an arm needs an item"
  - label: "Theorem 14"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[Revenue treatment effects asymptotic normality]
          Suppose \cref{as:smo} and \cref{as:scs} hold in the limit markets $\FPPE(b,v(1),s)$
          and $\FPPE(b,v(0),s)$. Then
       $\sqrt{t} (\hat \tau_\REV - \tau_\REV) \tod\cN\allowbreak \big(0, \frac{
       \sigma\sq_\REV(1)}{\pi} \allowbreak + \allowbreak\frac{ \sigma\sq_\REV(0)}{(1-\pi)} \big)
       .$
      Proof in Appendix~\ref{sec:proof:thm:clt_ab_testing}.
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Section 4.4 (budget-split design)", "Theorem 10", "Lemma EC.24", "Lemma EC.25"]
    readings:
      - choice: "SMO and SCS"
        reading: "in both limit markets"
        evidence: "the statement says so"
  - label: "Equation (29)"
    kind: "result"
    source: "own"
    statement: |
      Compute the revenue variance as \cref{eq:plugin variance} for each market, obtaining $ \hat
      \sigma\sq_\REV(1)$ and $ \hat \sigma\sq_\REV(0)$, and form the confidence interval
      \begin{align}
          \hat \tau_\REV \pm z_{\alpha/2} \bigg( \frac{ \hat \sigma\sq_\REV(1)}{\pi}
          \allowbreak + \allowbreak\frac{ \hat \sigma\sq_\REV(0)}{(1-\pi)}  \bigg).
      \end{align}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Theorem 14", "Theorem 12"]
    readings:
      - choice: "the claim"
        reading: "a confidence interval with asymptotic coverage 1 - alpha"
        evidence: "'form the confidence interval'"
  - label: "Theorem EC.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
          Suppose $H$ is differentiable in a neighborhood of $\betast$
          and
          \begin{align}
            \E \bigg[\frac{1}{\bidgap(\betast,\theta)^{}}\bigg] = \int_\Theta
            \frac{1}{\bidgap(\betast,\theta)^{}} s(\theta) \diff \t < \infty
            \;,
            \tag{\small\textsc{INT}}
          \end{align}
          then $H$ is twice differentiable at $\betast$. Furthermore, it holds $\nabla\sq
          \fbar (\betast) = 0 $ and $\nabla \sq H(\betast) =   \Diag(b_i/(\betasti)\sq)$.
          Proof in \cref{proof:sec:analytical_properties_of_dual_obj}.
      \end{theorem}
    inherits: []
    depends_on: ["Theorem 15", "Lemma EC.1"]
    readings:
      - choice: "beta*"
        reading: "any point of R^n_{++}"
        evidence: "the proof uses nothing about equilibrium"
  - label: "Example EC.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{example}[Discrete Values]
          Suppose the values are supported on a discrete set, i.e., $[v_1,\dots, v_n]\in
          \{V_1,\dots, V_K  \} \subset \Rn$ a.s.\
          Suppose there is no tie for each item at $\betast$. Then \cref{eq:as:win_margin} and
          thus \cref{eq:as:UI} hold.
      \end{example}
    inherits: []
    depends_on: ["Theorem EC.1"]
    readings: []
  - label: "Example EC.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{example}[Continuous Values]
          Here we give a numeric example of market with two buyers where \cref{eq:as:UI}
          holds.
          Suppose the values are uniformly distributed over the sets $\{v \geq 0: v_2 \leq 1,
          v_2 \geq 2v_1 \}$ and $ \{v \geq 0: v_1 \leq 1, v_2 \leq  \frac12 v_1 \}$.
          See \cref{fig:cont_value} for an illustration.
          By calculus, we can show the map $\fbar(\beta) = \E[\max\{v_1\beta_1, v_2 \beta_2
          \}]$ is
          \begin{align*}
            \fbar (\beta)
            =
            \begin{cases}
            \big(\frac{5}{12} - \frac13 \frac{\beta_1}{\beta_2}\big) \beta_1 +
            \frac{2\beta_2}{3 \beta_1} \beta_2
            &\text{if $ \beta_2 \geq 2\beta_1$}
            \\
            \frac13 (\beta_1 + \beta_2)
            &\text{if $\tfrac12  \beta_1 < \beta_2 < 2\beta_1$}
            \\
            \big(\frac{5}{12} - \frac13 \frac{ \beta_2}{\beta_1}\big) \beta_2 +
            \frac{2\beta_1 }{3 \beta_2}\beta_1
            &\text{if $\beta_2 \leq \frac12 \beta_1$}
            \end{cases}
            \;.
          \end{align*}
          Next, we derive the Hessian of $\fbar$.
          On $\{\tfrac12  \beta_1 < \beta_2 < 2\beta_1 \}$ we have $\nabla \sq \fbar = 0$.
          In the region $\{ \beta_2 > 2\beta_1\}$, the Hessian is
          \begin{align*}
            \nabla\sq \fbar(\beta)= \begin{bmatrix}
            \frac{2\,{\beta_{2}}^2}{3\,{\beta_{1}}^3} &
            -\frac{2\,\beta_{2}}{3\,{\beta_{1}}^2}\\ -\frac{2\,\beta_{2}}{3\,{\beta_{1}}^2}
            & \frac{2}{3\,\beta_{1}} \end{bmatrix}
            \;.
          \end{align*}
          The Hessian on the region $\{ \beta_2 < \frac12 \beta_1 \}$ has a completely
          symmetric expression by switching $\beta_1$ and $\beta_2$.
          The Hessian can also be derived using formulas in \cref{sec:closedformhessian}.
          From here we can see the function $\fbar$ is $C^2$ except on the lines
          $\beta_2=2\beta_1$ and $\beta_2 = \beta_1/2$.
          Consider $\b$ on $B = \{ \beta > 0: \frac12 \beta_1 < \beta_2 < 2 \beta_1 \}$.
          \cref{eq:as:UI} holds.
          And that $\nabla\sq \fbar (\b) = 0 $ on $B$, which agrees with
          \cref{thm:int_implies_hessian}.
          Consider $\beta$ in the interior of region $\{\beta > 0: \beta_2 > 2 \beta_1\}$. The
          function $\fbar$ is twice continuously differentiable but \cref{eq:as:UI} does not
          hold.
          Consider $\beta$ on the ray $\{\b > 0: \beta_2 = 2 \beta_1\}$. For these $\b$'s the
          set $\{\t: \bidgap(\b,\t) = 0 \}$ is measure zero and yet $\nabla \sq \fbar (\b)$ is
          not twice differentiable at these $\b$'s.
          This implies \cref{eq:as:notie} does not necessarily imply twice differentiability.
      \end{example}
    inherits: []
    depends_on: ["Theorem EC.1"]
    readings:
      - choice: "the uniform law"
        reading: "density 2 on the union of the two triangles"
        evidence: "their total area is 1/2"
  - label: "Theorem EC.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
          \new{In a market with linear values}, the dual objective $H$ is $C^2$ at $\betast$.
          Proof in \cref{proof:sec:analytical_properties_of_dual_obj}.
      \end{theorem}
    inherits: []
    depends_on: ["Lemma EC.2"]
    readings:
      - choice: "a market with linear values"
        reading: "Theta = [0,1], s = 1, v_i(theta) = c_i theta + d_i with int v_i = 1, distinct intercepts, and beta* the LFM equilibrium"
        evidence: "the paragraph above the theorem"
  - label: "Definition EC.1"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}[Angular regularity]
          Let $f: \Rnp \to \Rp$ be the probability density function (w.r.t.\ the Lebesgue
          measure) of a positive-valued random vector with finite first moment.
          We say the density $f$ is {angularly regular} if for all $ h_i(v_{-i} )\defeq
          \int_0^\infty f \big(\sigma_i(v)\big) v_i^n \diff v_i\,$, $ i \in [n]$, it holds
          (i) $h_i$ is continuous on $\R^{n-1}_{++}$, and
          (ii) all lower dimensional density functions of $h_i$ are continuous (treating $h_i$
          as a scaled probability density function).
      \end{definition}
    inherits: []
    depends_on: []
    readings: []
  - label: "Theorem EC.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
          Assume the random vector $[v_1,\dots, v_n]: \Theta \to \Rnp$ has a distribution
          absolutely continuous w.r.t.\ the Lebesgue measure on $\Rn$ with density function
          $f_v$.
          If $f_v$ is angularly regular, then $H$ is twice continuously differentiable on
          $\Rnpp$.
          Proof in \cref{proof:sec:analytical_properties_of_dual_obj}.
      \end{theorem}
    inherits: []
    depends_on: ["Definition EC.1", "Lemma EC.3"]
    readings: []
  - label: "Remark EC.1"
    kind: "result"
    source: "cited: Shapiro (1989), Proposition 2.1"
    statement: |
      \begin{remark}
          Suppose \cref{eq:as:notie} holds in a neighborhood $N$ of $\betast$,
          i.e., $\frac{1}{\bidgap(\beta,\theta)}$ is finite a.s.\ for each $\beta \in N$, then
          by \cref{thm:first_differentiability} we know $H$ is differentiable on $N$.
          In fact, a stronger statement holds: $H$ is \textbf{continuously} differentiable on
          $N$.
          See Proposition 2.1 from \citet{shapiro1989asymptotic}.
      \end{remark}
    inherits: []
    depends_on: ["Theorem 15"]
    readings: []
  - label: "Remark EC.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{remark}[Comment on \cref{thm:first_differentiability}]
          We briefly discuss why differentiability is related to the gap in buyers' bids.
      Recall $\fbar(\beta)= \E[\max_i \beta_i v_i(\theta)]$.
      Let $\delta \in \Rnp$ be a direction with positive entries, and let $I(\beta, \theta) =
      \argmax_i{\beta_i v_i(\theta)}$ be the set of winners of item $\theta$ which could be
      multivalued. Consider the directional derivative of $\fbar$ at $\beta$ along the direction
      $\delta$:
      \begin{align*}
          & \lim_{t \downarrow 0}
           \E\bigg[\frac{\max_i (\beta_i + t \delta_i) v_i(\theta) - \max_i \beta_i
           v_i(\theta)}{t}\bigg]
          \\
          & =
          \E \bigg[\lim_{t \downarrow 0} \frac{\max_i (\beta_i + t \delta_i) v_i(\theta) -
          \max_i \beta_i v_i(\theta)}{t}\bigg]
          \\
          & =
          \E\Big[\max_{i \in I(\beta,\theta)} v_i (\theta) \delta_i\Big]
          \;,
      \end{align*}
      where the exchange of limit and expectation is justified by the dominated convergence
      theorem.
      Similarly, the left limit is
      \begin{align*}
          \lim_{t \uparrow 0} \E\bigg[\frac{\max_i (\beta_i + t \delta_i) v_i(\theta) - \max_i
          \beta_i v_i(\theta)}{t}\bigg] = \E\Big[\min_{i \in I(\beta,\theta)} v_i(\theta)
          \delta_i\Big]
          \;.
      \end{align*}
      If there is a tie at $\beta$ with positive probability, i.e., the set $I(\beta,\theta)$ is
      multivalued for a non-zero measure set of items, then the left and right directional
      derivatives along the direction $\delta$ do not agree. Since differentiability at a point
      $\beta$ implies existence of directional derivatives, we conclude differentiability implies
      \cref{eq:as:notie}.
      \end{remark}
    inherits: []
    depends_on: ["Theorem 15"]
    readings: []
  - label: "Lemma EC.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}[$\bidgap(\beta,\theta)$ as   Lipschitz parameter of $G$]
            Let $\b, \b' \in N$.
            \begin{itemize}
            \item If $\|\b - \b'\|_\infty \leq \bidgap(\beta,\theta)/\vbar$ then
            $G(\beta',\theta) = G(\beta,\theta)$.
            \item It holds ${ \| G(\beta ',\theta) - G(\beta, \theta) \|_2}{} \leq 6
            \vbar\sq \cdot \frac{1}{ \bidgap(\beta,\theta)} \|\b' - \b\|_2 $.
            \end{itemize}
      \end{lemma}
    inherits: []
    depends_on: []
    readings:
      - choice: "G at a tie"
        reading: "any selection of the subdifferential of f(theta, .)"
        evidence: "the first bullet with equality in the condition can reach a tie"
      - choice: "N"
        reading: "a neighborhood in R^n_{++} on which H is differentiable"
        evidence: "proof of Theorem EC.1"
  - label: "Lemma EC.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
          There is a neighborhood $N$ of $\betast$, so that
          $\Theta_i(\beta) = [a_{i-1}^*(\beta), a_{i}^*(\beta) ]$ for $\beta \in N$.
      \end{lemma}
    inherits: []
    depends_on: []
    readings:
      - choice: "a*_i(beta)"
        reading: "the breakpoints of the upper envelope of the lines beta_i v_i"
        evidence: "proof of Theorem EC.2"
  - label: "Lemma EC.3"
    kind: "result"
    source: "cited: Wang (1985), Lemma 2.5, adapted"
    statement: |
      \begin{lemma} [Adapted from Lemma 2.5 from~\citet{wang1985distribution}]
          Let $u = [u_1, \dots, u_n]\in \Rnpp$, and $$I(u) = \int_{0}^{u_1} \diff t_1 \dots
          \int_{0}^{u_n}  h (t_1, t_2,\dots, t_n)  \diff t_n \; ,$$ where $h$ is a continuous
          density function of a probabilistic distribution function on $\Rnp$ and such that
          all lower dimensional density functions are also continuous. Then the integral
          $I(u)$ is continuously differentiable.
      \end{lemma}
    inherits: []
    depends_on: []
    readings: []
  - label: "Remark EC.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{remark}
          The difference between the above lemma and the original statement is that  the
          original theorem works with density $h$ and integral function $I(u)$ both defined on
          $\Rn$, while the adapted version works with density $h$ and integral $I(u)$ defined
          only on $\Rnpp$.
      \end{remark}
    inherits: []
    depends_on: ["Lemma EC.3"]
    readings: []
  - label: "Section A.3 (closed-form Hessian)"
    kind: "result"
    source: "own"
    statement: |
      We will show that the Hessian $\mathcal K$ can be characterized as
      \begin{align}
          & \cK_{k,h} = - \frac{\betah}{\betak\sq} \int_{\Pi_h} \vh\sq f_v(v_1, \dots,
          v_{k-1}, \frac{\betah\vh}{\betak}, v_{k+1}, \dots, v_n) \diff v_{-k}
          \quad \text{ for } h \neq k \;,
          \\
          & \cK_{k,k} = \sum_{h\neq k} \frac{\betah\sq}{\betak^3} \int_{\Pi_h} \vh\sq f_v
          (v_1, \dots, v_{k-1}, \frac{\betah\vh}{\betak}, v_{k+1}, \dots, v_n) \diff v_{-k}
          \;.
      \end{align}
    inherits: []
    depends_on: ["Theorem EC.3"]
    readings:
      - choice: "Pi_h"
        reading: "the set of v_{-k} for which h is the highest bidder among the others"
        evidence: "Section A.3"
  - label: "Section B.1 (scale invariance of LFM)"
    kind: "result"
    source: "own"
    statement: |
      LFM enjoys certain scale-invariance properties.
      First, buyers cannot change the equilibrium by scaling their value functions.
      Suppose $\alpha_1,\dots, \alpha_n$
      are positive scalars, and that
      $(x,p)$ are the equilibrium allocations and prices in $\LFM(b,v,s,\Theta)$.
      Then $(x,p)$ will also be the equilibrium quantities in $\LFM(b,(\alpha_1 v_1,
      \dots ,\alpha_n v_n), s, \Theta)$.
      This is easily seen by the fact that valuation scaling does not change the demand function.
      Second, if all buyers' budgets are scaled by the same factor, or the supply is scaled by the
      same factor, the equilibrium does not change. That is, if $\alpha_1,\alpha_2$ are two
      positive scalars, and $(x,p) = \LFM(b,v,s,\Theta)$, then $(x, (\alpha_1  / \alpha_2) p) =
      \LFM(\alpha _1 b, v, \alpha_ 2 s, \Theta)$.
      These scale-invariances hold for finite LFM as well \footnote{
          That is,
          $(\xgam,\pgam) \in \oLFM (b,v,\sigma, \gam)$ implies
      $  (\xgam,\pgam)\in \oLFM ( b, (\alpha_i v_i), \sigma, \gam)$,
      and
      $(x, (\alpha_1/\alpha_2) p) \in \oLFM(\alpha_1 b, v, \alpha_2 \sigma, \gam)$
      }.
    inherits: []
    depends_on: ["Definition 1", "Definition 2"]
    readings: []
  - label: "Normalization (E-Companion B)"
    kind: "assumption"
    source: "own"
    statement: |
      Based on the invariance, we impose the normalization that
      $\sumiton b_i = 1$ and that all buyers' expected values are 1, i.e.,
      $\int v_i (\t) s(\t)\diff \t = 1$.
      Then in the limit LMF, the budge-supply ratio is
      $\sumiton b_i / \int s \diff \t = 1$.
      With the normalization, we have $C_\LFM = \prod_{i=1}^{n} [b_i/2, 2]$.
      In order for the budget-to-supply ratio to match in the sampled finite LFM and the limit
      LFM, we
      use supplies of $1/t$ for each item in the finite LFM.
      Thus we study finite LFM of the form $\oLFM(b,v, 1/t, \gamma)$.
    inherits: []
    depends_on: ["Section B.1 (scale invariance of LFM)"]
    readings:
      - choice: "scope"
        reading: "every result of Section 3 and its proofs; Section 4 does not state it"
        evidence: "E-Companion B"
  - label: "Theorem EC.4"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[Consistency]
          It holds that
          \begin{enumthmresult}
            \item NSW and individual utilities in the finite LFM are strongly consistent
            estimators of their limit LFM counterparts, i.e., $\sumiton b_i \log (u^\gam_i)
            \toas  \sumiton b_i \log (u^*_i)$ and $u^\gam_i \toas u^*_i.$
            \item The pacing multiplier in the finite LFM is a strongly consistent estimator
            of its limit LFM counterpart, i.e., $\beta^\gam_i \toas \beta^*_i$.
            \item Convergence of approximate market equilibrium:
            $\limsup _{t} \cB^\gam(\epsilon) \subset \cB^*(\epsilon) \text { for all }
            \epsilon \geq 0$
            and
            $\limsup _{t} \cB^\gam(\epsilon_t) \subset \cB^*(0) = \{\betast\} \text { for
            all } \epsilon_t \downarrow 0$. Recall the approximate solutions set, $\cBgam$
            and $\cBst$, are defined in  \cref{eq:def:cBstar}.
          \end{enumthmresult}
          Proof in \cref{sec:proof:thm:consistency}.
      \end{theorem}
    inherits: ["Normalization (E-Companion B)"]
    depends_on: ["Lemma EC.8", "Lemma EC.9", "Lemma EC.10", "Lemma EC.4"]
    readings:
      - choice: "limsup of sets"
        reading: "outer limit: every cluster point of a sequence of points of the sets"
        evidence: "Rockafellar and Wets (2009), Chapter 4"
  - label: "Lemma EC.4"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
          Define the event $A_t = \{ \betagam \in C   \}$
          .
          (i) If $t \geq 2\vbarsq {\log(2n/\eta)}$, then $\P(A_t) \geq \P(\frac12 \leq \frac1t
          \sumtau \vithetau \leq 2,\forall i ) \geq 1- \eta$.
          (ii) It holds $\P( A_t \text{ eventually}) = 1$.
          Proof in \cref{sec:tech_lemmas}.
      \end{lemma}
    inherits: ["Normalization (E-Companion B)"]
    depends_on: []
    readings:
      - choice: "C"
        reading: "C_LFM of Equation (4)"
        evidence: "E-Companion C"
  - label: "Lemma EC.5"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}[Smoothness and Curvature]
          It holds that
      both $H$ and $H_t$ are $L$-Lipschitz and $\lambda$-strongly convex w.r.t\ the
      $\ell_\infty$-norm on $C$ with $L = 2n+\vbar$ and $\lambda = \ubar{b}/4$. Moreover, $H_t$
      and $H$ are $(\vbar + 2\sqrt{n})$-Lipschitz w.r.t.\ $\ell_2$-norm.
      \end{lemma}
    inherits: ["Normalization (E-Companion B)"]
    depends_on: []
    readings:
      - choice: "strongly convex with respect to the sup norm"
        reading: "subgradient inequality with (lambda/2) times the squared sup norm"
        evidence: "proof"
  - label: "Lemma EC.6"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}[Estimation of $\cov(\must)$]
          Let $\betast$ be a deterministic point in $\Rnpp$ and
          $\betagam = \betast + o_p(1)$.
          Recall $f$ defined in \cref{eq:def:F} and $H$ in \cref{eq:def_pop_eg}.
          Suppose $H$ be differentiable on a neighborhood of $\betast$.
          Let $ \mu^\tau \in \partial_\b f(\thetau, \betagam)$ be any selection.
          Then
          \begin{align}
            & \frac1t \sumtau \mutau  - \E[\nabla f(\t, \betast)] = o_p(1),
            \\
            & \frac1t \sumtau \mutau (\mutau )\tp  -\E[ \nabla f(\t, \betast) \nabla f(\t,
            \betast) \tp ] = o_p(1)
          \end{align}
      \end{lemma}
    inherits: []
    depends_on: ["Theorem 15"]
    readings: []
  - label: "Definition EC.2"
    kind: "definition"
    source: "cited: Shapiro et al. (2021), Definition 7.29"
    statement: |
      \begin{definition}[Definition 7.29 in~\citet{shapiro2021lectures}]
          A sequence $f_k:\Rn \to \bar \R$, $k=1,\dots$, of extended real valued functions
          epi-converge to a function $f:\Rn \to \bar \R$, if for any point $x\in \Rn$ the
          following conditions hold
          (1) For any sequence $x_k \to x$, it holds $\liminf _{k \rightarrow \infty}
          f_{k}\left(x_{k}\right) \geq f(x)$,
          (2) There exists a sequence $x_k \to x$ such that $\limsup _{k \rightarrow \infty}
          f_{k}\left(x_{k}\right) \leq f(x)$.
      \end{definition}
    inherits: []
    depends_on: []
    readings: []
  - label: "Definition EC.3"
    kind: "definition"
    source: "cited: Rockafellar and Wets (2009), Definition 3.25"
    statement: |
      \begin{definition}
          A function $f:\Rn \to \bar \R$ is level-coercive if $\liminf_{\|x\|\to \infty} f(x)
          / \|x\| > 0$. It is equivalent to $\lim _{\|x\| \rightarrow+\infty} f(x)=+\infty$.
          This is Definition 3.25, \citet{rockafellar2009variational}, see also Definition
          11.11 and Proposition 14.16 from \citet{bauschke2011convex}
      \end{definition}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma EC.7"
    kind: "result"
    source: "cited: Rockafellar and Wets (2009), Corollary 11.13"
    statement: |
      \begin{lemma}[Corollary 11.13, \citet{rockafellar2009variational}]
          For any proper, lsc function $f$ on $\Rn$, level coercivity implies level
          boundedness. When $f$ is convex the two
      properties are equivalent.
      \end{lemma}
    inherits: []
    depends_on: ["Definition EC.3"]
    readings: []
  - label: "Lemma EC.8"
    kind: "result"
    source: "cited: Rockafellar and Wets (2009), Theorem 7.17"
    statement: |
      \begin{lemma}[Theorem 7.17,~\cite{rockafellar2009variational}]
          Let $h_n: \R^d \to \bar \R$, $h:\R^d\to \bar \R$ be closed convex and proper. Then
          $h_n \toepi h$ is equivalent to either of the following conditions.
          (1) There exists a dense set $A \subset \R^d$ such that $h_n(v) \to h(v)$ for all
          $v\in A$.
          (2) For all compact $C \subset \dom h$ not containing a boundary point of $\dom h$,
          it holds
          $$\lim_{n\to \infty} \sup_{v\in C} |h_n(v) - h(v)| = 0
          \;.
          $$
      \end{lemma}
    inherits: []
    depends_on: ["Definition EC.2"]
    readings: []
  - label: "Lemma EC.9"
    kind: "result"
    source: "cited: Rockafellar and Wets (2009), Proposition 7.33"
    statement: |
      \begin{lemma}[Proposition 7.33,~\citet{rockafellar2009variational}]
          Let $h_n: \R^d \to \bar \R$, $h:\R^d\to \bar \R$ be closed and proper. If $h_n$ has
          bounded sublevel sets and $h_n \toepi h$, then $\inf_v h_n(v) \to \inf_v h(v)$.
      \end{lemma}
    inherits: []
    depends_on: ["Definition EC.2"]
    readings:
      - choice: "bounded sublevel sets"
        reading: "eventually, uniformly in n (level-boundedness)"
        evidence: "needed for the conclusion; not compared with the book"
  - label: "Lemma EC.10"
    kind: "result"
    source: "cited: Rockafellar and Wets (2009), Theorem 7.31"
    statement: |
      \begin{lemma}[Theorem 7.31,~\citet{rockafellar2009variational}]
          Let $h_n: \R^d \to \bar \R$, $h:\R^d\to \bar \R$ satisfy $h_n \toepi$ and $-\infty <
          \inf h < \infty$. Let $S_{n}(\varepsilon)=\left\{\theta \mid h_{n}(\theta) \leq \inf
          h_{n}+\varepsilon\right\}$ and $S(\varepsilon)=\left\{\theta \mid h(\theta) \leq
          \inf h+\varepsilon\right\}$. Then $\limsup_n S_n(\varepsilon) \subset
          S(\varepsilon)$ for all $\varepsilon \geq 0$, and $\limsup_n S_n(\varepsilon_n)
          \subset S(0)$ whenever $\varepsilon_n \downarrow 0$.
      \end{lemma}
    inherits: []
    depends_on: ["Definition EC.2"]
    readings: []
  - label: "Lemma EC.11"
    kind: "result"
    source: "cited: Shapiro et al. (2021), Theorem 5.7"
    statement: |
      \begin{lemma}[Theorem 5.7,~\citet{shapiro2021lectures}, Asymptotics of SAA Optimal Value]
          Consider the problem $$\min_{x\in X}  f(x) = \E[F(x,\xi)]$$ where $X$ is a nonempty
          closed subset of $\R^n$, $\xi$ is a random vector with probability distribution
          $P$ on a set $\Xi$ and $F:X\times \Xi \to \R$. Assume the expectation is
          well-defined, i.e., $f(x)<\infty$ for all $x\in X$. Define the sample average
          approxiamtion (SAA) problem $$\min_{x\in X}  f_N(x) = \frac1N \sum_{i=1}^N
          F(x,\xi_i)$$ where $\xi_i$ are i.i.d.\ copies of the random vector $\xi$. Let $v_N$
          (resp., $v^*$) be the optimal value of the SAA problem (resp., the original
          problem). Assume the following.
      \begin{enumconditions}
          \item The set $X$ is compact.
          \item For some point $x\in X$ the expectation $\E[F(x,\xi)\sq]$ is finite.
          \item There is a measurable function $C:\Xi \to \R_+$ such that $\E[C(\xi)\sq] <
          \infty$
          and $\left|F(x, \xi)-F\left(x^{\prime}, \xi\right)\right| \leq C(\xi)|| x-x^{\prime}
          \|$ for all $x, x' \in X$ and almost every $\xi \in \Xi$.
          \item The function $f$ has a unique minimizer $x^*$ on $X$.
      \end{enumconditions}
      Then $${v}_{N}=  {f}_{N}(x^*)+o_{p}(N^{-1 / 2})
      \;,
      \quad \sqrt{N} ( v_N - v^*) \tod \cN\big(0, \var
      \big({F(x^*, \xi)}\big) \big)
      \;.
      $$
      \end{lemma}
    inherits: []
    depends_on: []
    readings: []
  - label: "Claim EC.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{claim}
      It holds    $
          \cB^\gam_X(\delta')  \subset \cB^*_X(\epsilon')
          \implies \cBgamS (\delta) \overset{}{\subset} \cBstS(\epsilon)
          $ (Inclusion (2)).
      \end{claim}
    inherits: ["Normalization (E-Companion B)"]
    depends_on: ["Lemma EC.5"]
    readings:
      - choice: "X, delta', eps'"
        reading: "a finite sup-norm net of C, and the enlarged tolerances in the proof of Theorem 3"
        evidence: "proof of Theorem 3"
  - label: "Claim EC.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{claim}
          Inclusion (2) implies Inclusion (1):
      $  \cBgamS (\delta) \overset{}{\subset} \cBstS(\epsilon)
      \implies \cBgamC(\delta) \overset{}{\subset} \cBgamS (\delta)\,.$
      \end{claim}
    inherits: ["Normalization (E-Companion B)"]
    depends_on: []
    readings:
      - choice: "S"
        reading: "C intersected with the set where H is at most H* + 2 eps"
        evidence: "proof of Theorem 3"
  - label: "Section E.1 (scale invariance of FPPE)"
    kind: "result"
    source: "own"
    statement: |
      FPPE has some of the same scale-invariance properties as LFM.
      In particular, scaling the budget and supply at the same time does not change the market
      equilibrium. That is, given a positive scalar $\alpha$, if $(\beta,p)$ are the equilibrium
      pacing multiplier and prices in the market $\FPPE(b,v,s,\Theta)$, then
        $(\beta,   p)$ are
        the equilibrium quantities in the market $ \FPPE(\alpha b,  v, \alpha s, \Theta)$.
      The same scale-invariance holds for the finite FPPE, i.e.,
      if $(\beta, p) = \oFPPE(b,v,\sigma, \gamma)$, then $(\b, p) = \oFPPE(\alpha b, v, \alpha
      \sigma, \gamma)$.
      Given the invariance,
      we can see that in order for the budget-supply ratio to match the limit market
      $\FPPE(b,v,s,\Theta)$, the finite market should be configured as either $\oFPPE(tb,v, 1,
      \gamma)$
      or $\oFPPE(b,v,1/t, \gamma)$. We will study the latter, and simply refer to it as the finite
      FPPE.
    inherits: []
    depends_on: ["Definition 3", "Definition 4"]
    readings: []
  - label: "Lemma EC.12"
    kind: "result"
    source: "cited: Shapiro (1989), Theorems 3.1 and 3.2"
    statement: |
      \begin{lemma}[Theorems 3.1 and 3.2 from \citet{shapiro1989asymptotic}]
          Assume there exists a neighborhood $N$ of $\beta_0$ such that the following holds.
          \begin{enumconditions}
            \item Conditions on the objective function $f$ and the distribution $P$.
            \begin{itemize}
            \item
            (Assumption~A1 in the original paper) For almost every $\theta$,
            $f(\theta,\beta)$ is a continuous function of $\beta$, and for all $\beta\in B$,
            $f(\theta,\beta)$ is a measurable function of $\theta$.
            \item
            (Assumption~A2) The family $\{f(\theta, \beta)\}, \beta \in B$, is uniformly
            integrable.
            \item
            (Assumption~A4) For all $\theta$, there exist a positive constant $K(\theta)$
            such that
            $
            |f(\theta, w)-f(\theta, \beta)| \leq K(\theta)\|w-\beta\|
            $
            for all $\beta, w \in {N}$.
            \item
            (Assumption~A5) For each fixed $\beta \in {N}, f(\theta, \cdot)$ is continuously
            differentiable at $\beta$ for almost every $\theta$.
            \item
            (Assumption~A6) The family $\{\nabla f(\theta, \beta)\}_{\beta \in {N}}$, is
            uniformly integrable.
            \item
            (Assumption~D) The expectation $\E[\left\|\nabla f\left(\theta,
            \beta_0\right)\right\|^2]$ is finite.
            \item
            (Assumption~B4) The function $\phi$ is twice continuously differentiable in a
            neighborhood of $\beta_0$.
            \end{itemize}
            \item Conditions on the optimal solution.
            \begin{itemize}
            \item
            (Assumption~B3) A constraint qualification, the Mangasarian-Fromovitz condition:
            The gradient vectors $\nabla g_i\left(\beta_0\right), i \in K$, are linearly
            independent,
            and there exists a vector $w$ such that
            $
            w \tp \nabla g_i\left(\beta_0\right)=0,  i \in K$ and $w \tp \nabla
            g_i\left(\beta_0\right)<0,  i \in J .
            $
            \item
            (Assumption~B5) Second-order sufficient conditions:
            Let $C$ be the cone of critical directions
            \begin{align}
            C=\left\{w: w \tp \nabla g_i\left(\beta_0\right)=0, i \in K ; w \tp \nabla
            g_i\left(\beta_0\right) \leq 0, i \in J ; w \tp \nabla \phi\left(\beta_0\right)
            \leq 0\right\} .
            \end{align}
            The assumption requires that for all nonzero $w \in C$,
            $
            \max _{\lambda \in \Lambda_0} w \tp \nabla^2 l\left(\beta_0, \lambda\right) w>0,
            $
            \end{itemize}
            \item Stochastic equicontinuity, a modified version of Assumption~C1 in the
            original paper.
            For any sequence $\delta_t = o(1)$, the variable
            \begin{align}
            \sup _{\beta:\| \beta -\beta_0\| \leq\delta_t} \frac{\left\|(\nabla \psi_t -
            \nabla\phi)(\beta)
            -(\nabla \psi_t - \nabla\phi)(\beta_0)
            \right\|}{t^{-1 / 2}+\left\|\beta-\beta_0\right\|} = o_p(1)
            \end{align}
            as $t \rightarrow \infty$. Here the supremum is taken over $\beta$ such that
            $\nabla \psi_t(\beta)$ exists.
          \end{enumconditions}
          Then it holds that $ \hat\beta \toprob \beta_0$.
          Let
          \begin{align}
            \zeta_t=\nabla \psi_t\left(\beta_0\right)-\nabla \phi\left(\beta_0\right),
          \end{align}
          and
          \begin{align}
            q(w)=\max_{  \lambda \in \Lambda_0} \{w \tp  \nabla^2 l\left(\beta_0,
            \lambda\right)w \}.
          \end{align}
          Then
          $$\vartheta_t\defeq \inf _B \psi_t =\psi_t\left(\beta_0\right)+\min _{w \in C}\{w
          \tp \zeta_t +\frac{1}{2} q(w)\}+o_p (t^{-1} ).$$
          Furthermore, suppose for all $\zeta$ the function $w \mapsto w \tp \zeta+\frac{1}{2}
          q(w)$ has a unique minimizer $\bar{\omega}(\zeta)$ over $C$. Then $$\|\hat {\beta}
          -\beta_0-\bar{\omega}(\zeta_t)\|=o_p(t^{-1 / 2}) .$$
      \end{lemma}
    inherits: []
    depends_on: []
    readings:
      - choice: "the Mangasarian-Fromovitz condition as printed"
        reading: "equality gradients linearly independent, w orthogonal to them, and w with negative product with the inequality gradients"
        evidence: "the printed display uses the index sets inconsistently"
  - label: "Remark EC.4"
    kind: "result"
    source: "own"
    statement: |
      \begin{remark}[The stochastic equicontinuity condition]
          By inspecting the proof, the original Assumption~C1,
          $\sup _{\beta \in B \cap {N}} {\left\|\nabla \psi_t(\beta)-\nabla \phi(\beta)-\nabla
          \psi_t\left(\beta_0\right)+\nabla \phi\left(\beta_0\right)\right\|}/[{t^{-1 /
          2}+\left\|\beta-\beta_0\right\|}] = o_p(1)$, which requires uniform convergence over
          a fixed neighborhood $N$,
          can be relaxed to the uniform convergence in a shrinking neighborhood of $\beta_0$.
          The shrinking neighborhood condition is in fact
          standard, see, e.g., \citet{pakes1989simulation,newey1994large}.
      \end{remark}
    inherits: []
    depends_on: ["Lemma EC.12"]
    readings: []
  - label: "Remark EC.5"
    kind: "result"
    source: "own"
    statement: |
      \begin{remark}
          The limit distribution of the minimizer is characterized by three objects: the limit
          distribution of $\zeta_t$ defined in \cref{eq:def_zeta}, the critical cone $C$
          defined in \cref{eq:def_C} and the piecewise quadratic function $q$ defined in
          \cref{eq:def_q}.
      \end{remark}
    inherits: []
    depends_on: ["Lemma EC.12"]
    readings: []
  - label: "Lemma EC.13"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}[Hessian estimation via numerical difference]
          This lemma is adapted from Theorem 7.4 from \citet{newey1994large}
          Recall $\phi(\beta) = Pf(\cdot, \beta)$, $\psi_t(\beta) = P_t f(\cdot, \beta)$ and
          $\zeta_t=\nabla \psi_t(\beta_0) - \nabla \phi(\beta_0)$. We are interested in the
          Hessian matrix $H = \nabla\sq\phi(\beta_0)$.
          Let $\beta_0$ be any point and let $\hat \beta$ be an estimate of $\beta_0$.
          Assume
          \begin{enumconditions}
          \item $\hat \beta - \beta_0 = O_p(t^{-1/2})$;
          \item $\phi$ is twice differentiable at $\beta_0$ with non-singular Hessian matrix
          $H$;
          \item $\sqrt{t} \zeta_t \tod N(0, \Omega)$ for some matrix $\Omega$;
          \item for any positive sequence $\delta_t = o(1)$,
          the stochastic equicontinuity condition \cref{lm:se_of_subgradient} holds.
          \end{enumconditions}
          Suppose $\varepsilon_t \to 0$ and $\varepsilon_t \sqrt{t} \to \infty$. Then $\hat H
          \toprob H$, where $\hat H$ is the numerical difference estimator whose $(i,j)$-th
          entry is
      \begin{align*}
          \hat{H}_{i j}=& {[\psi_t(\hat{\beta}+e_i \varepsilon_t+e_j
          \varepsilon_t)-\psi_t(\hat{\beta}-e_i \varepsilon_t+
          {e}_j \varepsilon_t)-\psi_t(\hat{\beta}+e_i \varepsilon_t-e_j \varepsilon_t).} \\
          &+\psi_t(\hat{\beta}-e_i \varepsilon_t-e_j \varepsilon_t)] / 4 \varepsilon_t^2.
      \end{align*}
      \end{lemma}
    inherits: []
    depends_on: ["Lemma EC.12"]
    readings:
      - choice: "own or cited"
        reading: "own: adapted from Newey and McFadden (1994), Theorem 7.4, with a proof in the e-companion"
        evidence: "the first sentence of the lemma"
  - label: "Lemma EC.14"
    kind: "result"
    source: "cited: Gine and Nickl (2021), Theorem 3.7.31"
    statement: |
      \begin{lemma}[Donskerness $\Leftrightarrow$ stochastic equicontinuity]
       Let $d_P^2(f, g)=P(f-g)^2-(P(f-g))^2$ and consider the pseudo-metric space
       $\left(\mathcal{F}, d_P\right)$.
       Assume $\cF$ satisfies the condition $\sup_{f\in\cF}|f(x) - Pf | <\infty $ for all $x\in
       \Theta$.
       Then the following are equivalent
       \begin{itemize}
          \item $\cF$ is $P$-Donsker.
          \item $\left(\mathcal{F}, d_P\right)$ is totally bounded, and stochastic
          equicontinuity under the L2 function norm holds, i.e., for any $\delta_t = o(1)$,
          $$
          \sup_{(f,g) \in [\delta_t]_{L^2}}|\sqrt{t}\left(P_t-P\right)(f-g)| = o_p(1)
          $$
          as $t\to \infty$,
          where $[\delta_t]_{L^2} = \{ (f,g):f, g \in \mathcal{F}, d_P(f, g) \leq \delta_t\}$.
       \end{itemize}
      See Theorem~3.7.31 from \citet{gine2021mathematical}.
      \end{lemma}
    inherits: []
    depends_on: []
    readings: []
  - label: "Definition EC.4"
    kind: "definition"
    source: "cited: Gine and Nickl (2021), Definitions 3.6.1 and 3.6.8"
    statement: |
      \begin{definition}[VC-subgraph function classes]
      A collection of sets $\mathcal{C}$ is a Vapnik-\v Cervonenkis class $(\mathcal{C}$ is $V C)$
      if there exists $k<\infty$ such that $\mathcal{C}$ does not shatter any subsets of $\Theta$
      of cardinality $k$.
      A class of functions $\mathcal{F}$ is $V C$-subgraph if the class of sets
      $\mathcal{C}=\left\{G_f: f \in \mathcal{F}\right\}$ is $V C$.
      See Definition~3.6.1 and 3.6.8 from \citet{gine2021mathematical}
      \end{definition}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma EC.15"
    kind: "result"
    source: "cited: Gine and Nickl (2021), Theorem 3.7.37"
    statement: |
      \begin{lemma} [VC subgraph + envelop square integrability $\implies$ Donskerness]
          If $\cF$ is VC-subgraph, and there exists a measurable $F$ such that $f\leq F$ for
          all $f\in \cF$ with
          $P F\sq < \infty$, then $\cF$ is $P$-Donsker.
          See Theorem 3.7.37 from \citet{gine2021mathematical}
      \end{lemma}
    inherits: []
    depends_on: ["Definition EC.4", "Lemma EC.14"]
    readings:
      - choice: "the envelope"
        reading: "as printed, f at most F; the envelope must bound the absolute value"
        evidence: "finding 15"
  - label: "Lemma EC.16"
    kind: "result"
    source: "cited: van der Vaart and Wellner (1996), Lemma 2.6.17"
    statement: |
      \begin{lemma}[Preservation of VC class of sets, Lemma 2.6.17 from \citet{vaart1996weak}]
          If $\cC$ and $\cD$ are VC classes of sets. Then $\cC \cap \cD = \{ C \cap D: C\in
          \cC, D \in \cD \}$ and $\cC ^c = \{C^c : C \in \cC \}$ are VC.
      \end{lemma}
    inherits: []
    depends_on: ["Definition EC.4"]
    readings: []
  - label: "Lemma EC.17"
    kind: "result"
    source: "cited: van der Vaart and Wellner (1996), Lemma 2.6.18"
    statement: |
      \begin{lemma}[Preservation of VC-subgraph function classes]
          Let $\mathcal{F}$ and $\mathcal{G}$ be $V C$-subgraph classes of functions on a set
          $\Theta$ and $g: \Theta \mapsto \mathbb{R}$ be a fixed function. Then
          $\mathcal{F} \vee \mathcal{G}= \{f \vee g: f \in \mathcal{F}, g \in \mathcal{G}\}$,
          $\mathcal{F}+g=\{f+g: f \in \mathcal{F}\}$,
          $\mathcal{F} \circ \phi = \{f \circ \phi : f\in \mathcal{F}\}$ is VC-subgraph for
          fixed $\phi: \cX \to \Theta$,
          and $\mathcal{F} \cdot g=\{f g: f \in \mathcal{F}\}$ are VC-subgraph.
          See Lemma~2.6.18 from \citet{vaart1996weak}
      \end{lemma}
    inherits: []
    depends_on: ["Definition EC.4"]
    readings: []
  - label: "Lemma EC.18"
    kind: "result"
    source: "cited: van der Vaart and Wellner (1996), Problem 9 of Section 2.6"
    statement: |
      \begin{lemma}[Problem 9 Section 2.6 from \citet{vaart1996weak}]
          If a collection of sets $\mathcal{C}$ is a VC-class, then the collection of
          indicators of sets in $\mathcal{C}$ is a VC-subgraph class of the same index.
      \end{lemma}
    inherits: []
    depends_on: ["Definition EC.4"]
    readings: []
  - label: "Lemma EC.19"
    kind: "result"
    source: "cited: Kosorok (2008), Corollary 9.32"
    statement: |
      \begin{lemma}[Corollary 9.32 from \citet{kosorok2008introduction}]
          Let $\cF$ and $\cG$ be Donsker,
          then $\cF \cdot \cG$ is Donsker if both $\cF$ and $\cG$ are uniformly bounded.
      \end{lemma}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma EC.20"
    kind: "result"
    source: "cited: Pakes and Pollard (1989), Lemma 2.17"
    statement: |
      \begin{lemma}[From $L^2$-norm to parameter norm]
          Suppose the function class $\cF = \{ f(\cdot, \beta), \beta\in B\}$, $B \subset
          \Rn$, is $P$-Donsker, with an envelope $F$ such that $P F\sq < \infty$. Suppose
          $\int\left[f(\cdot, \beta)-f\left(\cdot, \beta_0\right)\right]^2 d P \rightarrow 0 $
          as $ \beta \rightarrow \beta_0$. Then for any positive sequence $\delta_t = o(1)$,
          it holds
          \begin{align}
            \sup _{\beta: \|\beta-\beta_0 \|<\delta_t}|
            \sqrt{t}\left(P_t-P\right)(
            f(\cdot, \beta)- f\left(\cdot, \beta_0 \right))|=o_p(1).
          \end{align}
          See Lemma 2.17 from \citet{pakes1989simulation}; see also Lemma 1 from
          \citet{chen2003estimation}
      \end{lemma}
    inherits: []
    depends_on: ["Lemma EC.14"]
    readings: []
  - label: "Lemma EC.21"
    kind: "result"
    source: "cited: Andrews (1994)"
    statement: |
      \begin{lemma}[\citet{andrews1994asymptotics}]
          If for any $\delta_t = o(1)$ \cref{eq:se_in_parameter} holds,
          then for any random elements $\beta_t$ such that $\| \beta_t - \beta_0\|_2 =o_p(1)$,
          it holds
          $
            \sqrt{t}(P_t - P) ( f(\cdot,\beta_t) - f(\cdot, \beta_0)) = o_p(1).
          $
      \end{lemma}
    inherits: []
    depends_on: ["Lemma EC.20"]
    readings: []
  - label: "Lemma EC.22"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
          Given any $n$ fixed functions $v_i: \Theta \to \R$, $i\in [n]$,
          the following function classes
          \begin{align*}
          \cF_1 &= \{ \theta \mapsto  \max_i \{\beta_1v_1(\theta), \dots, \beta_n
          v_n(\theta)\}  :\beta \in B \}
          \\
          \cF_2 &= \{ \theta \mapsto  [D_{f,1}, \dots, D_{f,n}](\theta, \beta): \beta \in B \}
          \\
          \cF_3 &= \{ \t \mapsto \max_i (\betai \vithe) \indi \{ \max_{i \in A} \betai\vithe =
          \max_{i \in [n]} \betai\vithe \} : \b \in B \}
          \end{align*}
          are VC-subgraph and Donsker.
          Here $D_{f,i} (\theta, \beta) = v_i(\theta)\prod_{k=1}^n \indi( \betai \vithe \geq
          \beta_k v_k(\theta) )$ and $B=[0,1]^n$, and $A$ is a nonempty subset of $[n]$.
      \end{lemma}
    inherits: []
    depends_on: ["Lemma EC.15", "Lemma EC.16", "Lemma EC.17", "Lemma EC.18", "Lemma EC.19"]
    readings:
      - choice: "any fixed functions v_i"
        reading: "nonnegative, measurable, and bounded by vbar"
        evidence: "the standing setup; without a square-integrable envelope the Donsker claim fails"
      - choice: "F_2, a vector class"
        reading: "each coordinate class"
        evidence: "VC-subgraph is defined for real functions"
  - label: "Corollary EC.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{corollary}
           Under the same conditions as \cref{thm:clt},
            $\sqrt{t} (\ugam - \ust) $, $\sqrt t(\deltagam - \deltast)$ and
            $\sqrt{t}(\NSW^\gam - \NSW^*) $
            are asymptotically normal with
      (co)variances
      $\Sigma_u \defeq\allowbreak \Diag{({b_i}/({\betasti})\sq)} \allowbreak \Sigma_\beta
      \allowbreak    \Diag({b_i}/({\betasti})\sq)$,
      $\Sigma_\delta \defeq \allowbreak  (I_n - \cH(\cH_B)\pinv) \allowbreak \Omega \allowbreak
      (I_n - \cH(\cH_B)\pinv) \tp$, and
      $\sigma^2_\NSW \defeq\Vec(b_i/\betasti)\tp \allowbreak \Sigma_\beta \allowbreak\Vec(b_i /
      \betasti)$, respectively.
      \end{corollary}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Theorem 10", "Equation (17)"]
    readings:
      - choice: "Omega"
        reading: "cov(mu*)"
        evidence: "proof"
  - label: "Lemma EC.23"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
          Let \cref{as:smo} and \cref{as:scs} hold. Then $\P(\betagami = 1)\to 1$ for all $i
          \in I_=$, and $\P(\deltagami = 0) \to 1$ for all $ i\in I_<$.
      \end{lemma}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Lemma EC.12", "Lemma EC.6"]
    readings: []
  - label: "Lemma EC.24"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
           Recall $t_1 \sim \text{Bin}(\pi, t)$. If \cref{as:scs} and \cref{as:smo} hold for
           the limit market $\FPPE(b,v(1),s)$, then
           \begin{itemize}
            \item $ \sqrt{t} (\betagam(1) - \beta^{\lin, t_1}) = o_p(1)$ as $t \to \infty$.
            \item $ \sqrt{t} (\beta^{\lin, t_1} - \beta^{\lin, \lfloor \pi t \rfloor}) =
            o_p(1) $ as $t \to \infty$.
           \end{itemize}
           Here $\lfloor a \rfloor $ is the greatest integer less than or equal to $a \in
           \R$.
           A similar result holds for the market limit $\FPPE(b,v(0),s)$ and the influence
           function $D_\beta(0, \cdot)$ is defined similarly.
      \end{lemma}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Lemma EC.25", "Theorem 10"]
    readings:
      - choice: "beta^{lin,k}"
        reading: "beta* plus the average of D_beta over the first k items of the arm"
        evidence: "proof of Theorem 14"
      - choice: "Bin(pi, t)"
        reading: "t trials with success probability pi"
        evidence: "Section 4.4"
  - label: "Lemma EC.25"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
          If $X_t = o_p(1)$ and $T \sim \text{Bin}(\pi, t)$ and $T$ and the sequence are
          independent, then $X_T = o_p(1)$.
      \end{lemma}
    inherits: []
    depends_on: []
    readings: []
symbols:
  - name: "H"
    meaning: "used for both the dual objective H(beta) and, in calligraphic type, its Hessian at beta*; Lemma EC.13 also uses H for the Hessian"
  - name: "H_B"
    meaning: "P H P with P = diag(1{beta*_i below 1}), Equation (18)"
  - name: "NSW, LNSW"
    meaning: "both denote sum_i b_i log u_i"
  - name: "mu*(theta)"
    meaning: "the vector of x*_i(theta) v_i(theta), Equation (15); mubar* is its mean, Equation (16)"
  - name: "cov(mu*), var(mu*), Omega"
    meaning: "the covariance matrix of the vector mu*(theta) under s"
  - name: "REV^gamma"
    meaning: "sigma times the sum of the observed prices; equal to the average price only when sigma = 1/t"
  - name: "chi_{n,alpha}"
    meaning: "printed as a chi-square quantile and used as a radius"
  - name: "C, C_LFM"
    meaning: "the box of Equation (4); C is also the critical cone in Lemma EC.12 and the perturbation constant in Section 3.2.1"
  - name: "gamma(w)"
    meaning: "the items of arm w; the text swaps the two labels once"
  - name: "alpha"
    meaning: "a failure probability in Theorem 3, a level in Theorem 7, a perturbation in Section 3.2.1, and a scaling factor in Section E.1"
```

## Findings

### 1. Section 4.4 and Theorem 14: the A/B revenue estimator is not rescaled (major)

Section 2.2 defines observed revenue as `REV^γ = σ Σ_τ p^τ`. The treated arm is
`oFPPE(π b, v(1), π/t₁, γ(1))`, so its supply per item is `σ = π/t₁`. By the scale invariance of
Section E.1 it has the multipliers and prices of `oFPPE(b, v(1), 1/t₁, γ(1))` and `π` times its
revenue. Hence `τ̂_REV` converges to `π REV*(1) − (1 − π) REV*(0)`, not to
`τ_REV = REV*(1) − REV*(0)`.

Witness: one buyer, value 1 on every item in both arms, budget 2. Then `β* = 1`, the function
`f̄(β) = β` is smooth, and the leftover is 1, so SMO and SCS hold. For all `t₁, t₀ ≥ 1` the
estimator is exactly `2π − 1`, while the effect and the limiting variance are 0. At `π = 1/2` the
estimator converges to half the effect, so an even split does not save it.

In the proof, the arm is replaced by `oFPPE(b, v(1), 1/t₁, γ(1))` with the comment that the
multipliers do not change. That is right for `β` and wrong for revenue. The repair is
`REV^γ(1)/π − REV^γ(0)/(1 − π)`, equivalently the difference of average prices. The printed
limiting variance is right for the repaired estimator.

Reading: if `REV^γ(w)` meant the average price in arm `w`, the theorem would be true. The paper
defines `REV^γ` with `σ` in front, and prints the supplies as `π/t₁` and `(1 − π)/t₀` in the same
paragraph, so I read it as printed. The experiments may well have used average prices.

Checked: exactly in `checks.py` part A. In `checks2.py`, a two-buyer market with uniform values,
`π = 1/4`, `t = 1000`, and no effect gave a mean of −0.2799 (predicted −0.28) for the printed
estimator and 0.0002 for the repaired one, whose scaled variance was 0.432 (formula 0.420). The
almost sure limits of both estimators are proved for the randomized design
(`IsBudgetSplitSample.ae_tendsto_estimators`). The conference version's Lean counterexample, `printedEstimator_ne_effect` in
`Economics/Market/BudgetSplit.lean`, applies to the same design.

In Lean, for Theorem 14 itself: `IsBudgetSplitOutcome.not_boundedInProbability_printed` shows that
`√t (τ̂_REV − τ_REV)` is not bounded in probability whenever
`π REV*(1) − (1 − π) REV*(0) ≠ τ_REV`, so it has no limit law. `effect_counterexample` is an
instance at `π = 1/2`: one buyer with budget 2, values 1/2 or 3/2 under treatment and 1/2 without.
`IsBudgetSplitOutcome.tendstoInDistribution_effect` is the repaired theorem, with the printed
variance.

### 2. Equation (29): the A/B confidence interval (major)

Theorem 14 needs the half-width `z_{α/2} √((σ̂²(1)/π + σ̂²(0)/(1 − π))/t)`. The printed one has
neither the square root nor `1/√t`. For a positive variance the width converges to a positive
constant and coverage tends to 1, so the interval cannot detect a small effect at any sample
size. Most widths reported in Table 5 shrink with `t`, and the text says that they do, so the code
probably did not use the printed formula. `checks.py` part C.

Two centers have to be kept apart. Around the repaired estimator `REV^γ(1)/π − REV^γ(0)/(1 − π)`,
which is not the paper's center, the printed half-width gives coverage tending to 1. The paper's
center `REV^γ(1) − REV^γ(0)` converges to `π REV*(1) − (1 − π) REV*(0)`. Coverage then tends to 1 if
the distance from this limit to `τ_REV` is below the limit half-width `z(σ²(1)/π + σ²(0)/(1 − π))`,
and to 0 if it is above. The case of equality is not covered. Both cases occur in the market of
`effect_counterexample`, proved in Lean (`effect_interval_counterexample`): the distance is 1/4 and
the limit half-width is `z/2`, so coverage tends to 1 for `z > 1/2` and to 0 for `z < 1/2`. There a
limit of 0 needs a nominal level below 38.3%. It also happens at the 95% level (by hand): with treated
value `1 ± d` in place of `1 ± 1/2` the half-width is `2 z d²`, which is 0.16 for `d = 1/5`.

In Lean: `IsBudgetSplitOutcome.tendsto_coverage_printed_plugin` (the printed half-width around the
repaired estimator), `IsBudgetSplitOutcome.tendsto_coverage_printed_center_plugin` (the interval
exactly as printed), `effect_interval_counterexample` (its instance above), and
`IsBudgetSplitOutcome.tendsto_coverage_effect_plugin` (the corrected interval
has limiting coverage `1 − α`). All use the plug-in variances of the two arms, whose consistency at
the random arm sizes is proved (`IsBudgetSplitOutcome.tendstoInMeasure_armVarHat`), not assumed.

### 3. Equation (26): the confidence region for the multipliers (moderate)

`CR_β = β^γ + (χ_{n,α}/√t) Σ̂_β^{1/2} B`, with `χ_{n,α}` "the (1 − α)-th quantile of a chi-square
distribution with degree n". The squared norm of a standard normal vector is chi-square, so the
radius should be the square root of the quantile. Witness: one paced buyer with random values.
The region covers when `|Z|` is at most the quantile:

| α | Quantile used as radius | Coverage as printed | Coverage with the square root |
|---|---|---|---|
| 0.05 | 3.841 | 0.9999 | 0.95 |
| 0.10 | 2.706 | 0.993 | 0.90 |
| 0.50 | 0.455 | 0.351 | 0.50 |

The degrees of freedom should also be the number of paced buyers with a nondegenerate limit, the
rank of `Σ_β`; using `n` is conservative. When every buyer is paced, `σ_REV = 0` and observed
revenue is the total budget with probability tending to 1, so its interval then covers (remark).
`checks.py` part B.

In Lean: when every buyer is paced, the printed region has limiting coverage `P(χ²_n ≤ q²)`, which
equals `1 − α` only if the quantile `q` is 1 (`IsLimitFPPE.tendsto_coverage_region_quantile`).
`region_counterexample` is an instance with one paced buyer and `q = 4`. The corrected region has
radius `√q`, with `q` the quantile for `k` degrees of freedom and `k` the number of paced buyers
(`IsLimitFPPE.tendsto_coverage_region_sqrt`). It needs at least one paced buyer and `Σ_β`
nonsingular on the paced buyers, which the paper does not state. The interval for revenue is right
when `σ²_REV > 0`: `IsLimitFPPE.tendsto_coverage_revenue_plugin` proves it with the paper's plug-in
variance, and `revenue_interval_witness` applies it to an unpaced buyer.

### 4. Theorems 2 and 3, Corollaries 1 and 2: the normalization is missing (minor)

The proofs use `Σ bᵢ = 1` and `E[vᵢ] = 1`. E-Companion B imposes both "based on the invariance",
but the main text states these theorems for a general market, and their bounds are not invariant.
Scaling all values by `c` leaves `|NSW^γ − NSW*|` unchanged and multiplies `v̄` by `c`, so the
bound in Theorem 2 tends to 0 as `c → 0` and the sample-size condition becomes vacuous. Witness:
`n = 1`, `b = 1`, `v ∈ {c, 2c}` with probability 1/2 each, and `t = 1`: the error is
`log(3/2)` or `log(4/3)` for every `c`. The severity is minor because the condition is stated
elsewhere in the paper.

With the normalization, both theorems hold with explicit constants, proved in Lean. Theorem 2: for
`t ≥ 2 v̄² log(4n/η)`, with probability at least `1 − η`,
`|NSW^γ − NSW*| ≤ 2/√t + v̄ √(2 (log(4/η) + n log(1 + 2√t (2n + v̄))) / t)`, which is at most the
printed bound with `O(1) = 8`. Theorem 3 holds with `O(1) = 512`, and with probability `1 − α`
rather than `1 − 2α`. The counterexample for Theorem 2 is `nashWelfare_normalization_counterexample`,
with values `c` and `2c`. Theorem 3 has no Lean counterexample: that it fails without the
normalization is a scaling argument by hand. The probabilities in the Lean statements are outer
probabilities, since the events are not shown to be measurable.

### 5. Corollaries 1 and 2: a second sample-size condition is needed (minor)

Theorem 3 is about `C ∩ B^γ(δ)`, which may be empty. The corollaries are about `β^γ` itself, so
they need `β^γ ∈ C`, which Lemma EC.4 gives with probability `1 − α` once `t ≥ 2 v̄² log(2n/α)`.
The proof uses this event, and a comment in the source shows that the condition was dropped from
the statement. Equation (9) does not imply it when `ε` is large, since the bracket can be
negative.

The counterexample needs a very large tolerance, for which the bracket is negative and Equation (9)
asks for nothing. For `ε ≤ 1` and a large enough constant, Equation (9) implies the missing
condition, so the corollaries then need only the normalization of finding 4 (by hand).

Counterexample, for every positive value of the hidden constant: `n = 1`, `b = 1`,
`v ∈ {10⁻⁴, 2 − 10⁻⁴}` with probability 1/2 each, `t = 1`, `δ = 0`, `α = 1/10`, and `ε = 1000`.
The normalization holds. The bracket in Equation (9) is
`log(16(2 + v̄)/1000) + log 10 ≈ −0.45`, so the condition holds. With probability 1/2,
`β^γ = 10⁴`. Then `H(β^γ) ≈ 9990.8`, above `H* + ε = 1001`, and `|β^γ − β*| = 9999`, above
`√(8ε/b) ≈ 89.4`. The corollaries claim failure probability at most 0.2. Adding the condition
repairs both. Theorem 3 is not affected. In Lean: `multiplier_concentration_counterexample` and
`multiplier_concentration`, the latter for an outer probability; also `checks.py` part D.

### 6. Theorem 9: an unstated normalization, and a sharper bound (minor)

The proof uses `Σ bᵢ = 1` to locate the multipliers; Section 4 has no such assumption. The bound
on revenue then fails as a statement uniform over markets. With `n = 1`, `v ∈ {0, 1}` with equal
probability, and budget `B ≥ 1`, `β^γ = β* = 1`. The revenue error has standard deviation
`1/(2√t)`, while the printed bound is of order `1/(B√t)`. Only a constant uniform over markets
fails: for one fixed market the printed `O_p` statements hold, since the constant can absorb `B`.

A better bound is available (remark). On `(0, 1]ⁿ` the subgradients of `H_t` are strongly
monotone with constant `b̲ = minᵢ bᵢ`, because `(bᵢ/x − bᵢ/y)(y − x) ≥ bᵢ (x − y)²` for
`x, y ∈ (0, 1]`. Comparing the optimality conditions of `β^γ` and `β*` gives, for every sample,
`b̲ ‖β^γ − β*‖₂ ≤ ‖(1/t) Σ_τ μ*(θ^τ) − E μ*‖₂`, where `μ*` is any measurable selection with mean
`μ̄*`. Hence `E‖β^γ − β*‖₂² ≤ v̄²/(b̲² t)`: no logarithm, no dimension, no normalization, and no
smoothness. Also `|REV^γ − REV*| ≤ v̄ ‖β^γ − β*‖_∞ + |(1/t) Σ_τ p*(θ^τ) − REV*|`, so
`E (REV^γ − REV*)² ≤ 2 v̄² (v̄²/b̲² + 1)/t`. With `Σ bᵢ = 1`, `b̲ ≤ 1`, and these bounds imply the
printed rates by Chebyshev's inequality. In Lean: `revenueRate_counterexample`, for every odd `t`
and every constant, and `IsLimitFPPE.lintegral_sum_sq_sub_le` and
`IsLimitFPPE.lintegral_revenue_sub_sq_le`. `checks.py` part J found no violation in 375 exact
one-buyer cases.

### 7. Theorem 15: the tie set (minor)

Part (iii) says that the items with `βᵢ vᵢ = β_k v_k` for some `i ≠ k` have measure zero. That
includes ties below the top bid. Witness: `β = (1, 1, 1)` and `v = (2, 1, 1)` on every item. The
gap is 1 and `f̄(β) = 2β₁` near `β`, so (i) and (ii) hold, and (iii) fails. The repair is "for some
`i ≠ k` with `βᵢ vᵢ = max_j β_j v_j`". Two further cases need care. Items worth 0 to everybody
have gap 0, but `f` is 0 there and differentiable, so (i) does not imply (ii) if they have
positive mass; exclude them or require a positive top bid. The setup allows them: it asks for a
positive mean value of every buyer, not for a positive value of every item. For `n = 1` the second
maximum is undefined. `checks.py` part F.

In Lean both markets have `[0, 1]` with Lebesgue measure as the supply, so no item has positive mass.
`tieBelowTop_counterexample` has the values `(2, 1, 1)` on every item. In
`worthlessItem_counterexample` the items above 1/2 are worth `(2, 1)` and the others `(0, 0)`: both
buyers have a positive mean value, `H` is differentiable at `(1, 1)`, and the gap is 0 on half of the
items.

### 8. Theorem 16(i): not C² (minor)

As printed, `E[1/bidgap(β, θ)]` finite at a point implies that `f̄` is `C²` there. Counterexample:
`v₂ = 1`, and `v₁ = 1 + 1/k` with probability `2^{−k}` for `k ≥ 1`, at `β = (1, 1)`. Then
`E[1/bidgap] = Σ k 2^{−k} = 2`. Along `b ↦ f̄(1, b)` the derivative jumps by `2^{−k}` at
`b = 1 + 1/k`, so `f̄` is not differentiable in any neighborhood of the point. Theorem EC.1
assumes that `H` is differentiable in a neighborhood and concludes only that it is twice
differentiable at the point, which is right. SMO needs `C²` in a neighborhood, so Theorem EC.1
does not by itself deliver SMO, contrary to how Theorem 16 is used. A bid gap bounded below near
`β*` does. `checks.py` part G.

`H` and the law of the gap depend only on the joint law of the values, so the atoms do not matter.
In Lean, `gapInverse_counterexample` uses items `(k, u)` with `u` uniform on `[0, 1]` and values that
depend on `k` only, a supply without atoms.

The verdict is `falseCounterexample`, not `corrected`. No alias under the label Theorem 16 states a
repair, and Theorem EC.1 is not one: it adds differentiability near the point and concludes only that
`H` is twice differentiable at the point, not that it is `C²`.

### 9. Lemma EC.1, first bullet (minor)

The condition `‖β − β'‖_∞ ≤ bidgap(β, θ)/v̄` does not keep the winner. Witness: `v = (1, 1)`,
`β = (2, 1)`, `β' = (1, 2)`: the distance and the gap are both 1, and the winner changes. Two bids
can each move by the distance times `v̄`, so `‖β − β'‖_∞ < bidgap/(2 v̄)` is the right condition.
The proof uses `bidgap/(3 v̄)`, so the second bullet and Theorem EC.1 stand. `checks.py` part H.

The lemma takes `β` and `β'` in a neighborhood `N` on which `H` is differentiable, and that does not
help. In Lean (`winnerChange_counterexample`), items are uniform on the unit square and the two
coordinates are the values, so `v̄ = 1` and `H` is differentiable at every positive `β`. For the same
`β` and `β'`, on the items with `v₁ > 0.9` and `0.6 < v₂ < 0.8`, a set of positive measure, the gap
is at least the distance 1 and the winner changes.

### 10. Section 3.2.1: the perturbed supply can be negative (minor)

`s_{α,g} ∝ (1 + αᵀg) s` is defined for every mean-zero square-integrable `g`. If `αᵀg` is
unbounded below, it is negative on a set of positive measure for arbitrarily small `α`, so the
expectations in the local asymptotic risk are undefined. Duchi and Ruan (2021) are cited for a
more general class; I recall that they use a bounded function of `αᵀg`, but I did not check their
paper. Repair: restrict to bounded `g`. That loses nothing, because the influence functions here
are bounded. It affects Theorems 6 and 11 and the bound for `β` in Section 4.2.2. By hand.

### 11. Example EC.2: the function and its Hessian (minor)

With density 2 on the two triangles, for `β₂ ≥ 2β₁` the expectation is
`(5/12) β₂ + β₁²/(3β₂)`. At `β = (1, 4)` it is 7/4 and the printed branch gives 11. The printed
branch also disagrees with the middle one at the boundary `β₂ = 2β₁` (35/12 against 1). The
printed Hessian, headed `β₂ > 2β₁`, belongs to the region `β₁ > 2β₂`; the right one there is
`(2/(3β₂)) (1, −β₁/β₂)ᵀ(1, −β₁/β₂)`. What the example concludes about smoothness is still true.
`checks2.py`, exact rational arithmetic.

In Lean: the corrected function in all three regions (`uniformExample_of_two_mul_le`,
`uniformExample_between`, `uniformExample_of_le_half`), the counterexample, and the Hessian for
`β₂ > 2β₁`. Not formalized, and checked by hand only:

- `E[1/bidgap]` is finite for `β₁/2 < β₂ < 2β₁`, where the gap is at least a positive multiple of the
  larger value.
- `E[1/bidgap]` is infinite for `β₂ > 2β₁`, where the gap vanishes linearly along the line
  `β₁v₁ = β₂v₂` inside the triangle `v₁ ≥ 2v₂`.
- On the ray `β₂ = 2β₁` the gap is positive almost surely and `f̄` is not twice differentiable: the
  slope of `∂f̄/∂β₁` jumps from `2/(3β₂)` to 0. The other ray is symmetric.

### 12. The i.i.d. examples after Theorem EC.3 (minor)

Integrating gives `hᵢ ∝ (1 + Σ_{k≠i} v_k²)^{−(n+1)/2}` for truncated Gaussians, printed as
`(Σ v_k²)^{−n/2}`, and `hᵢ = n! (1 + Σ_{k≠i} v_k)^{−(n+1)}` for exponentials, printed as
`(Σ v_k)^{−n}`. The uniform formula is right. The correct functions are smoother, so the
examples' point survives. Both distributions are unbounded, against the paper's standing
`v̄ < ∞` (nit). `checks2.py`, by quadrature.

### 13. Lemma EC.6: ties at the estimate (minor)

The proof says that the selection `μ^τ` equals the gradient at `β^γ` when `β^γ` is near `β*`,
because `H` is differentiable there. Differentiability controls ties at a fixed point, and `β^γ`
depends on the sample. In a finite equilibrium an item is typically split between tied buyers.
The lemma is true: with `Δ = ‖β^γ − β*‖_∞`, any selection satisfies
`‖μ^τ − ∇f(θ^τ, β*)‖ ≤ 2 v̄ · 1{bidgap(β*, θ^τ) ≤ 2 v̄ Δ}`, and the average of the indicator tends
to `P(bidgap = 0) = 0`. This needs differentiability only at `β*` and no empirical-process
theory. In Lean: `average_subgradient`.

### 14. Theorem 7: a constant limit price (remark)

If `p*` is almost surely constant, `σ_NSW = 0` and coverage need not tend to `1 − α`. With one
buyer and a constant value the interval is a point and covers with probability 1. The theorem
needs `σ_NSW > 0`. Its text also calls `z_α` the `α`-th quantile, which makes `z_{α/2}` negative;
Equation (26) has the right convention (nit). The same proviso applies to `σ_REV` in
Equation (26), where `σ_REV = 0` is the ordinary case in which every buyer is paced. In Lean:
`IsLimitLFM.tendsto_coverage_nsw` and `IsLimitFPPE.tendsto_coverage_revenue_plugin`, with a positive
variance as a hypothesis.

Theorem 7 is tagged `conditional` with severity `remark`: it is proved under a hypothesis that the
paper does not state, and it fails only in the degenerate case of zero variance.

### 15. Lemmas EC.15 and EC.22: envelopes (nit)

Lemma EC.15 asks for `f ≤ F`; the envelope must bound `|f|`. Lemma EC.22 allows "any fixed
functions" `vᵢ`, but the Donsker claim needs the standing boundedness. The paper applies both
where the right conditions hold.

### 16. Misprints (nit)

- Section 4.4 swaps the labels of `γ(0)` and `γ(1)`, and of the treated and untreated markets.
- Definition 2 puts the price vector in `ℝⁿ₊₊`; it is one nonnegative price per item.
- Lemma EC.24 writes `Bin(π, t)`; its proof prints `1/√⌊πt⌋` where `1/⌊πt⌋` is needed, and cites
  Kolmogorov's inequality for averages where it applies to partial sums. The claim follows from
  the conditional variance `σ² |1/t₁ − 1/k|`.
- Equation EC.45 has the wrong sign: `δ^γ − δ* = −(I − 𝓗 𝓗_B⁺)(μ̄^γ − μ̄*)` to first order. The
  variance in Corollary EC.1 is unaffected.
- The proof of Theorem EC.1 prints `6v̄` for `6v̄²`.
- The proof of Theorem 12 prints the cross terms `III` and `ÎII` of `σ²_REV` and `σ̂²_REV` with a plus
  sign. Since `D_β = −(P𝓗P)⁺(μ* − μ̄*)`, they enter with a minus sign. Both terms carry the same slip,
  so their convergence, and the theorem, are unaffected.
- The constraint qualification in Lemma EC.12 uses the index sets inconsistently.
- Lemma EC.13 assumes a nonsingular Hessian and a limit law for the scaled gradient. The proof
  needs neither.
- Corollary 3 asks for `ε_t √t → c > 0`. Any `ε_t ≥ 0` with `ε_t → 0` works, because an unpaced
  buyer's multiplier is exactly 1 with probability tending to 1.
- The consistency half of Theorem 13 holds without the gap condition, for the closed forms. The
  condition is needed only to identify them with `σ²_REV` and `Σ_β`.
- Theorem 5 assumes a nonsingular Hessian, which is automatic since `𝓗 = ∇²f̄ + Diag(bᵢ/βᵢ²)`.
- The proofs also print a limit of 1 for 0, `sup` for `inf`, `∇F` for `∇f`, a gradient with the
  wrong sign, and several spelling slips.
- NSW and LNSW are used for the same logarithmic quantity.
- "The allocation is unique" fails on items that every buyer values at 0.

### 17. Suspected only

- Section A.1 says that if either condition on the linear-value market fails, the objective is
  not twice differentiable. That looks too strong; I have no counterexample.
- Section 4.2.2 says that `β^γ` attains the bound. For an unbounded loss this needs uniform
  integrability, which is not mentioned.

## Assumption ledger

Hypotheses that the planned Lean would carry and the printed statements do not.

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Section 3 results | `E[vᵢ] > 0` for every buyer | otherwise `H` has no minimizer over `ℝⁿ₊₊` | implied by the setting |
| Theorems 2 and 3, Corollaries 1 and 2 | `Σ bᵢ = 1`, `E[vᵢ] = 1` | finding 4 | stated elsewhere in the paper (E-Companion B) |
| Corollaries 1 and 2 | `t ≥ 2 v̄² log(2n/α)` | finding 5 | omitted by the paper |
| Theorem 9 | none, if the sharper bound is used; `Σ bᵢ = 1` for the printed rate | finding 6 | omitted by the paper |
| Section 3.3 | `NSW^γ` has a finite mean, and almost every sample has an equilibrium | with an atom at `vᵢ = 0` a sample can hold nothing that buyer `i` values, and `NSW^γ = −∞` | omitted by the paper |
| Theorems 2 and 3, Corollaries 1 and 2 | none on measurability of `β^γ`: the probabilities are outer probabilities, and each event contains a measurable one | the paper does not discuss it | proved |
| Theorem 9 | none on measurability of `β^γ`: one integrable variable bounds the squared error of every sampled equilibrium | the `∫⁻` forms are expectations only for a measurable `β^γ`, and lower integrals otherwise | proved (`IsLimitFPPE.exists_integrable_sum_sq_sub_le`, `IsLimitFPPE.exists_integrable_revenue_sub_sq_le`) |
| Theorem 7, Equation (26) | positive limiting variance | finding 14: with zero variance the coverage need not be `1 − α` | omitted by the paper; Theorem 7 is tagged `conditional` for it |
| Theorem 15 | ties at a positive top bid; at least two buyers | finding 7 | omitted by the paper |
| Theorem 16(i) | `H` differentiable in a neighborhood | finding 8 | stated in Theorem EC.1 |
| Theorems 1 and EC.4 | none: the normalization of E-Companion B is not assumed, only `bᵢ > 0`; `E[vᵢ] > 0` follows from the limit equilibrium | the sampled multipliers stay in a compact set that depends on the market | proved (`exists_isCompact_ae_eventually_mem`) |
| All sampled results | measurable `vᵢ`, `0 ≤ vᵢ ≤ v̄` | integrals, Chebyshev, and Hoeffding | implied by the setting |
| Theorem 14 | `t₁, t₀ ≥ 1` | an arm must hold an item | regularity the expressions presuppose; the Lean asks for an equilibrium only when the arm has items |
| Equation (29), coverage | positive limiting variance | a zero-variance interval is a point | omitted by the paper |
| Equation (26), multipliers | some buyer is paced, and `Σ_β` is nonsingular on the paced buyers | otherwise the limit law is degenerate and the degrees of freedom change | omitted by the paper |
| Theorems 4, 5, and 7 | the sampled multipliers and utilities are a.e. measurable | convergence in distribution is defined for random vectors | regularity; in FPPE it is proved for the multipliers and revenue (`PacingMeasurable.lean`) |
| Corollary EC.1, leftovers | the sampled leftover budgets are a.e. measurable | buyers tied at multiplier 1 can share an item in several ways, so a selection need not be measurable | regularity |
| Lemma EC.13 | each `ψ_t` is Lipschitz near `β₀` | the hypotheses control gradients only where they exist; by hand, a criterion with small jumps meets them and its second differences can diverge | stated in Lemma EC.12, whose setting this lemma continues |
| Theorem 12 in an arm | none on measurability of the allocation | the proof bounds the least favorable equilibrium allocation | proved |
| FPPE and LFM results | none for existence | `exists_isLimitLFM` and `exists_isLimitFPPE` cover the limit and the sample | proved |

## What is formalized

The deterministic, finite-sample, consistency, and limit results (120 aliases, 50 labels). General theorems
are in `ExperimentLib/Economics/Market/`, and the paper's forms and counterexamples in
`ExperimentLib/Papers/LiaoKroerInference/`.

| File | Contents |
|---|---|
| `Market/BidGap.lean` | Lemma EC.1 corrected and its Lipschitz bullet; the selection bound of finding 13 |
| `Market/LimitMarket.lean` | limit FPPE and LFM by first-order conditions, Equation (17), duality margins, uniqueness, the sample market as the counting-measure case |
| `Market/LimitEquilibrium.lean` | Definition 1 by demands equals the first-order conditions; the pacing equilibrium equals the equilibrium with quasilinear buyers; existence of both |
| `Market/ObservedFisher.lean` | Definition 2 and its scaling; the finite market as a market on a measure space |
| `Market/DualSmoothness.lean` | Lemma 1, Theorem 15 corrected, Theorem EC.1 |
| `Market/DualCurvature.lean` | Lemma EC.5; quadratic growth of `H` |
| `Market/Sensitivity.lean` | the deterministic bound of finding 6 |
| `Market/MarketScaling.lean` | Sections B.1 and E.1 for the limit market |
| `Optimization/ApproximateMinimizers.lean` | Claims EC.1 and EC.2 for two functions |
| `Market/Sample.lean` | independent samples, the sampled market, Hoeffding's inequality, mean squared errors, the event of Lemma EC.4(i) |
| `Market/SampleRate.lean` | Theorem 9: mean squared errors of `β^γ` and `REV^γ` |
| `Market/SampleLimit.lean` | the strong law at all multipliers at once, limits of approximate minimizers, Theorem 8 |
| `Market/SubgradientAverages.lean` | Lemma EC.6: averages of subgradients at estimated multipliers |
| `Market/RandomizedBudgetSplit.lean` | the design of Section 4.4 with randomized items; limits of the two estimators |
| `Market/LocalExpansion.lean`, `Market/DualExpansion.lean` | the sampled dual objective is locally quadratic; its minimizers are asymptotically linear |
| `Market/PacingMeasurable.lean` | the sampled multipliers are measurable |
| `Market/PacingExpansion.lean` | Theorem 10 for the multipliers, Lemma EC.23 |
| `Market/RevenueExpansion.lean`, `Market/FisherExpansion.lean` | expansions of revenue, utilities, leftovers, and Nash social welfare |
| `Market/MarketCLT.lean`, `Market/MarketCovariance.lean` | Theorems 4, 5, 7, and 10, Corollary EC.1, the covariance formulas |
| `Market/VarianceEstimation.lean`, `Market/PluginVariance.lean`, `Market/PriceVariance.lean` | Equations (22) to (25), Theorem 12, Corollary 3, the interval for revenue |
| `Market/MultiplierRegion.lean` | Equation (26): the region for the multipliers, printed and corrected, and the interval for revenue with the plug-in variance |
| `Market/HessianFree.lean` | Section 4.3.1 and Theorem 13 |
| `Market/BudgetSplitCLT.lean`, `Market/BudgetSplitVariance.lean` | Theorem 14, Equation (29), Lemma EC.24, variances in each arm |
| `Statistics/Asymptotics/{InProbability,AsymptoticallyLinear,Coverage,TaylorExpansion}.lean` | convergence in probability by comparison, asymptotic linearity, coverage of intervals |
| `Statistics/Asymptotics/ConfidenceEllipsoid.lean` | coverage of ellipsoids with a singular covariance |
| `Statistics/Asymptotics/NumericalHessian.lean` | Lemma EC.13 |
| `Statistics/Asymptotics/{RandomIndex,RandomArms}.lean` | Lemma EC.25; limit laws at independent random sample sizes |
| `ForMathlib/Analysis/Calculus/LipschitzFDeriv.lean` | an increment bound from an almost everywhere bound on the derivative |
| `ForMathlib/LinearAlgebra/Matrix/ProjectedInverse.lean` | the pseudo-inverse of `P 𝓗 P` |
| `LiaoKroerInference/AsymptoticExamples.lean` | counterexamples of findings 1, 2, and 3; witnesses for the limit theorems |
| `LiaoKroerInference/LemmaExamples.lean` | witnesses for Lemmas EC.13, EC.23, and EC.25 and Corollary EC.1 |
| `LiaoKroerInference/Consistency.lean` | Lemma EC.4(ii), Theorem EC.4, Lemma EC.6, witnesses |
| `LiaoKroerInference/Concentration.lean` | Lemma EC.4(i), Theorems 2 and 3, Corollaries 1 and 2 corrected |
| `LiaoKroerInference/NashWelfareBias.lean` | Section 3.3 |
| `LiaoKroerInference/SampleExamples.lean` | counterexamples of findings 4, 5, and 6; witnesses |
| `LiaoKroerInference/Basic.lean` | SMO, SCS, the normalization, the box `C`, and the paper's forms of the results above |
| `LiaoKroerInference/SmoothnessCounterexample.lean` | findings 7, 8, and 9; Example EC.1 |
| `LiaoKroerInference/UniformExample.lean` | finding 11: Example EC.2 corrected |
| `LiaoKroerInference/OneBuyer.lean` | the one-buyer market, for witnesses |

What the Lean shows beyond the plan: equilibria exist for every bounded valuation, so no result
assumes existence; and Theorem 15 needs a second repair, since an item worth 0 to everybody has gap
0 without breaking differentiability (`worthlessItem_counterexample`).

Statements about a sampled market hold for every equilibrium of it, so they do not depend on a
choice of `x^γ`, and they include its existence with the stated probability.

The consistency proofs use no epi-convergence. By the strong law at a dense set of multipliers and
Lipschitz continuity, one null set serves all multipliers, and compactness of `C` does the rest.
Theorem EC.4(iii) is over the whole positive orthant, as printed. The design of Section 4.4 is
modeled with the paper's relabeled items `θ^{1,k}` and `θ^{0,k}`: two independent i.i.d. sequences,
independent of the coin flips that determine `t₁`.

The limit theorems use convexity in place of empirical-process theory. Unpaced buyers have
multiplier exactly 1 with probability tending to 1, which removes the constraints, and the sampled
dual is locally quadratic in the remaining coordinates. An arm of the A/B test is a
sampled market whose size is random and independent of its items; its expansions hold at every fixed
size, and conditioning on the independent size moves them to the random one. Partial sums at the
random and at a fixed size are compared by Chebyshev's inequality at each size, so no maximal
inequality is needed.

## What is not formalized, and why

Out of reach or not worth it, in decreasing order of interest:

- **Theorems 6 and 11, and the minimax bound in Section 4.2.2.** PaperLib has the minimax theorem
  for a full-rank target in a locally asymptotically normal experiment. Missing are the
  local asymptotic normality of the perturbed supply, the derivative of `β*_{α,g}` in `α` under
  constraints, the supremum over finite-dimensional submodels, and singular limits. Hard but
  not blocked; they count as not yet formalized.
- **Theorem EC.3 and the closed-form Hessian of Section A.3.** They need differentiation of an
  integral over a moving cone (Lemma EC.3, Wang 1985). Not used elsewhere in the paper.
- **Theorem EC.2.** An explicit calculation with breakpoints; possible, low value.
- **Lemmas EC.7 to EC.12 and EC.14 to EC.21, with Definitions EC.2 to EC.4.** Quoted results and
  definitions (scope: cited or definition). The planned proofs use convexity instead, so they
  need none of these.
- **Lemma EC.22.** Own, but only a step to the Donsker property, which the planned proofs avoid.
- **Example EC.2, the claims on `E[1/bidgap]` and on the two rays.** Checked by hand (finding 11); the
  function and its Hessian are formalized. The label counts as formalized.
- **Remarks EC.1 to EC.5.** Commentary (scope: no claim), except Remark EC.1, a cited fact.

## Upstream search

Logs are in `~/data/experiment-lib/logs/upstream-search/`, named
`2026-12-27-2406-15522-<part>.txt` with parts `epi`, `mest`, `emp`, `lam`, `clt`, `mkt`,
`calc`, and `dual`. "Present" and "partial" mean that I read the declaration's statement, unless the table
says the file was only located. Paths are in the pinned PaperLib (v4.37.0) unless noted.

The conference version's note cites two PaperLib modules that the pinned release no longer has:
`Optimization/GameTheory/PacingEquilibrium/Basic.lean` and
`Statistics/Asymptotic/ConvexArgmin.lean`. They were in the revision pinned before commit
`6cc9c02` (`8542796`), which is still in the local package's git objects. Its LICENSE is
Apache-2.0. Copies are in `~/data/experiment-lib/reviews/liao-kroer-inference/paperlib-old/`. That
note and `docs/notes/upstream-map.md` are stale on this point.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Limit FPPE over a measure space | absent from the pin | `mkt`: `pacing equilibri(um\|a)` hits only this repo; `rg IsLimitFPPE` finds nothing in PaperLib. The old revision has `GameTheory.IsLimitFPPE`, with conditions for every item instead of almost every item |
| Limit linear Fisher market | absent | `mkt`: `Fisher market`, `Eisenberg`; every hit has finitely many goods |
| Finite linear Fisher market, primal program | present | this repo's `Economics/Market/Fisher.lean` (`IsWalrasian.isEGOptimal`, `IsEGOptimal.isWalrasian`, `exists_isEGOptimal`); cslib-frontier `GameTheory/Market/EisenbergGale.lean` (`LinearFisherMarket`) |
| Its dual program and strong duality | partial | `dual`: `dual (program\|objective)`, `strong duality`, `bang.?per.?buck`. cslib-frontier `eisenbergGaleDualPrice` gives the dual prices of a primal optimum; no file states `min H` over the multipliers |
| Finite FPPE and its dual program | present | this repo's `Economics/Market/{FPPE,EisenbergGale,Smoothness}.lean` |
| Observed FPPE with supply `σ`, scaling | present | `Economics/Market/Observed.lean` (`IsObservedFPPE`, `isObservedFPPE_iff`), moved there from `Papers/LiaoKroer` in Stage 0 |
| Convexity lemma (pointwise to uniform on compacts) | present | `Statistics/Estimation/QuantileRegression/ConvexArgminLimit.lean`: `convex_tendstoInMeasure_uniform_on_closedBall` |
| CLT for a convex M-estimator | partial | same file, `convex_argmin_tendstoInMeasure_exact`: gives `δ̂ − A⁻¹W → 0` in probability. It is unconstrained, indexes by `Fin p`, and needs convexity on the whole space, so `−log` must be replaced below the box by a convex extension |
| Constrained M-estimation (Shapiro 1989) | absent | `mest`: `Shapiro`, `M.?estimat(or\|ion\|ors)`; `calc`: `Mangasarian`, `projected Hessian`. The hits are Shapiro's lemma in cohomology, deterministic programming, and unconstrained estimators |
| Uniform law of large numbers for convex integrands | present | `Probability/EmpiricalProcess/ConvexUniformLaw.lean`: `isGlivenkoCantelliAlong_of_convex_dominated` |
| Epi-convergence and argmin consistency | partial | TauCeti `Topology/Semicontinuity/EpiConvergence.lean` (`EpiTendsto`, `epiTendsto_iff`); `Optimization/VariationalStability/StochasticEpiConvergence.lean` (`tendsto_measureReal_infDist_argminOn_gt_zero`), in probability and on a compact set. The almost sure version was not found |
| CLT for the optimal value (Shapiro et al., Theorem 5.7) | partial | `Probability/MonteCarlo/SampleAverageConvergence.lean`: `tendsto_saaOptimalValue_ae_infinitePi`, a finite decision set and no limit law |
| Multivariate CLT | present | TauCeti `Probability/CentralLimitTheorem/Multivariate.lean`: `tendstoInDistribution_sum_of_lindeberg` (singular covariance allowed); Causalean `Stat/CLT/MultivariateCLT.lean`; this repo's `ForMathlib/Probability/CramerWold.lean` |
| Delta method and Slutsky perturbation | present | `Statistics/Asymptotic/DeltaMethod.lean`: `tendstoInDistribution_smul_fderiv_multivariateGaussian`; this repo's `HasAsymptoticLaw.of_tendstoInMeasure_sub` |
| CLT with a random sample size | partial | `Probability/CentralLimitTheorem/AnscombeRenyi.lean`, for sums of one sequence. The estimators here are asymptotically linear, not sums, and two arms are needed jointly; `RandomArms.lean` proves that form |
| Joint limit of two independent arms | present | this repo's `Statistics/Asymptotics/IndependentSum.lean`: `HasAsymptoticLaw.add_of_indepFun` |
| Hoeffding inequality and strong law | present | Mathlib `measure_sum_ge_le_of_iIndepFun`, `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`, and `strong_law_ae` |
| Local asymptotic minimax bound | partial | `Statistics/Asymptotic/HajekConvolution/LocalMinimax.lean`: `localAsymptoticMinimax_bowlShaped`, for `HasLAN` with positive definite information and target `θ` itself. It lacks a functional of `θ`, the supremum over submodels, and singular limits |
| Convolution theorem for a differentiable functional of `θ` | partial | `Statistics/Asymptotic/HajekConvolution/Convolution.lean`: `existsUnique_hajek_convolution` and `existsUnique_hajek_convolution_of_hasFDerivAt` cover a functional `ψ(θ)`, under `HasLAN` with positive definite information. They are for locally regular estimators, not a minimax bound over all estimators, so they do not give Theorems 6 or 11 |
| Local asymptotic normality | partial | `Statistics/Asymptotic/LocalAsymptoticNormality.lean`: `HasLAN`, `HasLAN.of_tendstoInDistribution`. A definition and its consequences; it does not show that the perturbed supplies `s_{α,g}` satisfy it |
| Differentiability in quadratic mean | partial | `Statistics/Semiparametric/TangentSpace/Basic.lean`: `HasDQMScoreAt`, `zeroMeanL2`, for one-dimensional submodels. No PaperLib file mentions both `HasDQMScoreAt` and `HasLAN`, so the step from one to the other is missing |
| Tangent spaces, efficient scores, least favorable submodels | partial | TauCeti `Statistics/Semiparametric/ScoreSpace.lean` (`tangentSpace`, `efficientScore`) and `Statistics/Semiparametric/LeastFavorable.lean` (`efficientInformation_le_norm_sq_add`). Hilbert-space geometry of scores, with no limit theorem or risk bound |
| Consistency of extremum estimators (Newey and McFadden) | partial | `Statistics/Asymptotic/StochasticEquicontinuity.lean`: `tendstoInMeasure_argmin_of_isCompact`, in probability on a compact set. Theorems 1, 8, and EC.4 are almost sure |
| Asymptotic linearity | present, not used | Causalean `Stat/CLT/AsymptoticLinearity.lean` (`IsAsymLinear`) and `Stat/CLT/AsymptoticLinearityVec.lean` (`IsAsymLinearVec`), with the vector central limit theorem in `Stat/CLT/MultivariateCLT.lean` and `Stat/CLT/GaussianLimit.lean`; see the paragraph after the table |
| Donsker classes and VC-subgraph preservation | partial, located only | `emp`: many files under `Probability/EmpiricalProcess/` (`MultivariateDonsker.lean` is for distribution functions on a cube; `LinearSubgraphVC.lean` for linear classes). None was matched to `F₁` to `F₃` of Lemma EC.22, because the plan does not need them |
| Numerical-difference Hessian consistency | absent | `calc`: `finite.?difference`; `mest`: `Newey`. The hits are deterministic approximations and smooth M-estimators |
| Chi-squared law and quadratic forms of a Gaussian vector | present | TauCeti `Probability/Distributions/ChiSquared/{Basic,Support}.lean` and `Probability/Distributions/Gaussian/QuadraticForm/Law.lean` (`map_quadForm_pseudoInverse_multivariateGaussian`); log `2026-12-27-liao-kroer-inference-stage4c.txt` |
| Lipschitz bound from an almost everywhere bound on the derivative | partial | `Analysis/Calculus/StrongRademacher.lean`: `lipschitzWith_of_ae_norm_fderiv_le`, for functions Lipschitz on the whole space; a version on a ball was needed. Log `2026-12-27-2026-12-27-liao-kroer-inference-stage4d.txt` |
| Pseudo-inverse of a projected matrix | partial | this repo's `ForMathlib/LinearAlgebra/Matrix/MoorePenroseReal.lean`: `IsMoorePenrose.moorePenrose_eq` and the diagonal case; the block case is a short verification |

The rows on the convolution theorem, local asymptotic normality, quadratic mean differentiability,
score spaces, extremum estimators, and asymptotic linearity were added after the review, whose log is
`2026-12-27-liao-kroer-inference-review.txt`.

Why this library has its own `IsAsymptoticallyLinear`. For a mean-zero, square-integrable influence
function, an i.i.d. sample, and the index sets `{0, …, n − 1}`, Causalean's predicates say the same
thing. They were not used for three reasons:

- They take the terms to be `ψ(Zᵢ)` for a bundled `IIDSample`, and store the mean and the second
  moment of `ψ` as fields. `IsAsymptoticallyLinear` takes any random terms `X τ ω`. Its algebra
  (delta method, coordinates, a change on events of vanishing probability) then needs no moment or
  sampling hypothesis, and these enter only at the central limit theorem.
- Causalean states the remainder with its own `IsLittleOp`. The proofs here combine expansions
  through Mathlib's `TendstoInMeasure`, for which the sums, continuous maps, and perturbations
  needed are at hand.
- Causalean's asymptotic-linearity files have no delta method and no transfer to a random sample size, which the utilities,
  Nash social welfare, and the arms of the A/B test need.

The central limit theorem is not a reason. `IsAsymLinearVec.tendsto_normal_vec_clt`
(`Stat/CLT/MultivariateCLT.lean`) and `IIDSample.clt_normalizedSum_vec`
(`Stat/CLT/GaussianLimit.lean`) prove it for vectors, and allow a singular covariance. The versions
here are the same result with the limit written as Mathlib's `multivariateGaussian 0 S`.

## Lean plan

All stages are done. File names changed: `Limit.lean` became `LimitMarket.lean`, and
`FisherDual.lean` became part of it and of `MarketScaling.lean`. Step 7 (the algebra of Theorem 13)
moved to Stage 4. Step 13 became `LocalExpansion.lean` and `DualExpansion.lean`, for the market's
dual objective instead of general convex integrands. Verdicts came out as in the table below. The
witness for Theorem 10 is a one-buyer market, not the two-buyer one. The revenue and effect witnesses
use a two-point item space, which has atoms; that is enough to show that the hypotheses can hold.

Where things go: general market theory in `ExperimentLib/Economics/Market/`, estimator limit
theory in `ExperimentLib/Statistics/Asymptotics/`, and the paper's setting, aliases, and
counterexamples in `ExperimentLib/Papers/LiaoKroerInference/`. No result needs a cited theorem as a
hypothesis.

**Stage 0. Shared moves.** Move `IsObservedFPPE`, its scaling lemmas, and the budget-split
identity and counterexample from `Papers/LiaoKroer` to `Economics/Market/Observed.lean`, leaving
aliases. No paper statement changes.

**Stage 1. Deterministic results.** In order:

1. `Economics/Market/BidGap.lean`: Lemma EC.1 corrected (radius `gap/(2v̄)`), its Lipschitz
   bullet, and the selection bound of finding 13.
2. `Economics/Market/Limit.lean`: limit FPPE and limit LFM over a probability space, with
   almost-everywhere conditions; the dual objective `H`; margin inequality, uniqueness, and
   Equation (17). The old PaperLib module is a starting point, with attribution. The finite
   sample market is the instance with the empirical measure, so one proof serves both.
3. `Economics/Market/FisherDual.lean`: `NSW = min H + Σ (bᵢ log bᵢ − bᵢ)` and the scale
   invariances of Sections B.1 and E.1.
4. Lemma 1, by Euler's identity for the degree-one function `f̄`.
5. Lemma EC.5, Claims EC.1 and EC.2, and the deterministic bound of finding 6.
6. Theorem 15 corrected and Theorem EC.1, by dominated convergence.
7. The algebra of Theorem 13: under the gap condition `𝓗 = Diag(bᵢ/βᵢ²)` and `D_REV = p̃* − E p̃*`.
8. Counterexamples for findings 1, 5, 7, 8, 9, and 11.

**Stage 2. Finite-sample probability.**

9. Lemma EC.4(i), by Hoeffding.
10. Theorem 9, as `E‖β^γ − β*‖² ≤ v̄²/(b̲² t)` and the matching revenue bound.
11. Theorem 2 with the explicit constant of finding 4, then Theorem 3 and the corrected
    Corollaries 1 and 2. This is the longest step of the stage, because of the net.
12. The negative bias of NSW and its monotonicity.

**Stage 3. Almost sure convergence.** Lemma EC.4(ii), Theorem 8 from the bound in step 5 and the
strong law, Theorem EC.4 and hence Theorem 1 from the convex uniform law, and Lemma EC.6 from
the selection bound.

**Stage 4. Limit theorems.**

13. `Statistics/Asymptotics/ConvexMEstimator.lean`: for i.i.d. convex integrands with a `C²` mean,
    the rescaled objective is locally quadratic. The pointwise step is Chebyshev plus dominated
    convergence, and the upstream convexity lemma does the rest. Paired with a convex
    extension, this replaces Lemmas EC.12 and EC.14 to EC.22.
14. Theorem 4 by a sandwich: `H_t(β^γ)` lies between `H_t(β*) − ‖gradient error‖²/(2λ)` and
    `H_t(β*)`. It needs no smoothness. Then Theorem 7 with `σ_NSW > 0`.
15. Theorem 5 from step 13 and the delta method.
16. Lemma EC.23 first: the leftover of an unpaced buyer converges to a positive number, so its
    multiplier is exactly 1 with probability tending to 1. Fixing those coordinates leaves an
    unconstrained problem in the paced ones, so Theorem 10 follows from step 13 with no theorem
    on constrained M-estimators. Then Corollaries 3 and EC.1.
17. Lemma EC.13 from the convexity lemma at scale `ε_t`, then Theorems 12 and 13.
18. Equation (26) corrected, and Theorem 14 and Equation (29) corrected, by conditioning on `t₁`.

Stages 0 to 2 stand alone and hold most of the corrections. Step 13 is the main risk. Each
sequence statement needs a witness; the one-buyer market with values in {1/2, 3/2} serves the LFM
results, and the two-buyer uniform market in "Verification" serves Theorem 10.

| Label | Expected verdict | Severity | Stage |
|---|---|---|---|
| Definitions 1 to 4, Assumptions 1 and 2 | asStated (nit for Definition 2) | none or nit | 1 |
| Lemma 1, Equation (17) | asStated | none | 1 |
| Theorem 15 | corrected, with a counterexample | minor | 1 |
| Theorem 16 | falseCounterexample, for part (i) | minor | 1 |
| Theorem EC.1, Example EC.1 | asStated | none | 1 |
| Lemma EC.1, Example EC.2 | corrected | minor | 1 |
| Sections B.1 and E.1 (scale invariance) | asStated | none | 1 |
| Lemma EC.5, Claims EC.1 and EC.2 | asStated | none | 1 |
| Theorem 2 | corrected, explicit constant | minor | 2 |
| Theorem 3 | corrected (normalization), explicit constant | minor | 2 |
| Corollaries 1 and 2 | corrected, with a counterexample | minor | 2 |
| Section 3.3 (negative bias) | asStated | none | 2 |
| Theorem 9 | corrected, sharper | minor | 2 |
| Theorems 1, 8, and EC.4, Lemma EC.4 | asStated | none | 1 to 3 |
| Lemma EC.6 | asStated, new proof | minor | 3 |
| Theorems 4 and 5 | asStated | none or nit | 4 |
| Theorem 7 | conditional (`σ_NSW > 0`) | remark | 4 |
| Theorems 10, 12, and 13, Corollaries 3 and EC.1, Lemmas EC.13, EC.23, and EC.25 | asStated | none | 4 |
| Lemma EC.24 | asStated, new proof | nit | 4 |
| Equation (26) | corrected | moderate | 4 |
| Section 4.4 and Theorem 14 | corrected, with a counterexample | major | 1 and 4 |
| Equation (29) | corrected | major | 4 |
| Theorems 6 and 11, Sections 3.2.1 and 4.2.2 | not formalized | minor | none |
| Theorems EC.2 and EC.3, Section A.3, Lemma EC.22 | not formalized | none | none |
| Cited lemmas and definitions | not formalized, scope cited or definition | none or nit | none |

## Statement grades

<!--
Written by the step-9 back-translation reviewer, who reads only the Lean (docs/proof-check-guide.md,
section 2). One entry per paper_result alias. scripts/check-grades.py checks this block.
-->

```yaml
- alias: dual_objective
  label: Section 2 (standing setup)
  grade: matched
  back_translation: |
    Shared notation for all entries: n ≥ 1 buyers, items in a measure space (Theta, mu), values v_i, budgets b_i, f_beta(theta) = max_i beta_i v_i(theta), fbar(beta) = int f_beta dmu, H(beta) = fbar(beta) - sum_i b_i log beta_i; 'bounded values' means each v_i measurable with 0 ≤ v_i ≤ V everywhere; H_t and 'the sampled market' are the same objects for the supply (1/t) times counting measure on the first t items. The alias: H(beta) as above, for any measure and any b, beta.
- alias: def_1
  label: Definition 1
  grade: matched
  back_translation: |
    (x, p) is an equilibrium iff p is mu-integrable and a.e. nonnegative; x_i are a.e. strongly measurable, nonnegative, with sum_i x_i ≤ 1 a.e.; each x_i is a nonnegative essentially bounded bundle with int p x_i ≤ B_i that maximizes int v_i z over all such affordable bundles z (no supply cap); and int p (1 - sum_i x_i) = 0.
- alias: def_1_iff
  label: Definition 1
  grade: side result
  back_translation: |
    On a finite measure space with bounded values, int v_i greater than 0 and b_i greater than 0: (x, p) is an equilibrium by demands iff for some beta greater than 0, x allocates a.e. at most one unit only to maximizers of beta_i v_i, all of every item with positive top bid, each buyer spends exactly b_i at prices f_beta, and p = f_beta a.e.
- alias: def_1_exists
  label: Definition 1
  grade: side result
  back_translation: |
    On a finite measure space with bounded values, positive means and positive budgets, a Fisher equilibrium in first-order-condition form (beta, x) exists.
- alias: def_2
  label: Definition 2
  grade: matched
  back_translation: |
    For finitely many items j with supply sigma each: p_j ≥ 0, x_ij ≥ 0, sum_i x_ij ≤ 1, sum_j p_j (1 - sum_i x_ij) = 0, sigma sum_j x_ij p_j ≤ b_i, and x_i maximizes sum_j z_j v_ij over z ≥ 0 with sigma sum_j z_j p_j ≤ b_i. One price per item (the reading recorded for the printed R^n_{++}).
- alias: def_2_iff
  label: Definition 2
  grade: side result
  back_translation: |
    For sigma greater than 0, b greater than 0, bounded values with every buyer valuing some item: (x, p) is a finite Fisher equilibrium iff for some beta, (beta, x) is a first-order-condition equilibrium of the supply sigma times counting measure and p_j = max_i beta_i v_ij.
- alias: def_3
  label: Definition 3
  grade: matched
  back_translation: |
    (beta, x) is a pacing equilibrium iff x_i are measurable, a.e. x_i ≥ 0, x_i greater than 0 only if i attains f_beta, sum_i x_i ≤ 1 with equality where f_beta greater than 0; 0 ≤ beta_i ≤ 1; spend int x_i f_beta ≤ b_i; and spend less than b_i forces beta_i = 1. The price is f_beta.
- alias: def_3_exists
  label: Definition 3
  grade: side result
  back_translation: |
    On a finite measure space with bounded values and b greater than 0, a pacing equilibrium exists.
- alias: def_3_unique
  label: Definition 3
  grade: side result
  back_translation: |
    With bounded values and b greater than 0, two pacing equilibria of the same market have the same multipliers.
- alias: def_4
  label: Definition 4
  grade: matched
  back_translation: |
    Finite pacing equilibrium: beta in [0,1]^n, x_ij in [0,1], p_j = max_i beta_i v_ij, x_ij greater than 0 only for a highest bidder, sigma sum_j x_ij p_j ≤ b_i, sum_i x_ij ≤ 1, spend less than b_i forces beta_i = 1, and p_j greater than 0 forces sum_i x_ij = 1.
- alias: def_4_iff
  label: Definition 4
  grade: side result
  back_translation: |
    For sigma greater than 0, (beta, p, x) is a finite pacing equilibrium iff (beta, x) is a pacing equilibrium of sigma times counting measure and p_j = max_i beta_i v_ij.
- alias: assumption_1
  label: Assumption 1
  grade: matched
  back_translation: |
    fbar is twice continuously differentiable at beta (hence in a neighborhood).
- alias: assumption_2
  label: Assumption 2
  grade: matched
  back_translation: |
    For every i with beta_i = 1, the leftover b_i - int x_i f_beta is positive.
- alias: normalization
  label: Normalization (E-Companion B)
  grade: matched
  back_translation: |
    b_i greater than 0, sum_i b_i = 1, and int v_i dmu = 1 for all i.
- alias: normalization_box
  label: Normalization (E-Companion B)
  grade: side result
  back_translation: |
    Probability supply, bounded values, sum_i b_i = 1, int v_i in [1/2, 2], (beta, x) a Fisher equilibrium: then b_i/2 ≤ beta_i ≤ 2 for all i.
- alias: eq_17
  label: Equation (17)
  grade: matched
  back_translation: |
    For b greater than 0 and a pacing equilibrium (beta, x): int x_i v_i + (b_i - int x_i f_beta) = b_i / beta_i.
- alias: lemma_1
  label: Lemma 1
  grade: matched
  back_translation: |
    Finite supply measure, bounded values, b greater than 0, (beta, x) a pacing equilibrium, H twice continuously differentiable at beta: the gradient of H at beta is -delta (delta_i the leftover budget), grad H is differentiable at beta, and the Hessian applied to beta is (b_i/beta_i)_i.
- alias: thm_15_counterexample
  label: Theorem 15
  grade: counterexample
  back_translation: |
    Items [0,1] with Lebesgue supply (no atoms), three buyers with constant values (2,1,1), any b, beta = (1,1,1): H is differentiable at beta, the bid gap is positive for every item, and on every item two distinct buyers (the second and third) bid the same. So (i) and (ii) hold and (iii) as printed fails.
- alias: thm_15_counterexample_worthless
  label: Theorem 15
  grade: counterexample
  back_translation: |
    Items [0,1] with Lebesgue supply; items above 1/2 are worth (2,1) to two buyers, the others 0 to both, so both mean values are positive. For any b: H is differentiable at beta = (1,1) and the bid gap is 0 on a set of measure 1/2. So (i) holds and (ii) fails.
- alias: thm_15
  label: Theorem 15
  grade: repair
  back_translation: |
    Finite supply, bounded values, beta greater than 0, and a.e. some buyer has positive value: equivalent are (i) H differentiable at beta; (ii) bid gap (top bid minus second bid, second bid 0 if n = 1) positive a.e.; (iii) a.e. no two distinct buyers both attain the top bid. Under (ii), a.e. f_beta is differentiable in beta with gradient (v_i 1{i strictly highest})_i and the gradient of fbar at beta is its integral. Any b.
- alias: thm_16_counterexample
  label: Theorem 16
  grade: counterexample
  back_translation: |
    Items (k,u) in N x [0,1] with supply (mass 2^-(k+1) on k) times Lebesgue, which has no atoms; buyer values 1 + 1/(k+1) and 1; any b, beta = (1,1): int 1/bidgap is finite, H is not differentiable on any neighborhood of beta, and H is not C^1 at beta. Refutes condition (i) under the reading 'C^2 near beta'. The item space is not literally a subset of R^D, but is measure-isomorphic to [0,1] with a step-function value (not stated in Lean). Parts (ii) and (iii) are untouched.
- alias: thm_EC_1
  label: Theorem EC.1
  grade: matched
  back_translation: |
    Finite supply, bounded values, beta greater than 0, H differentiable at all points near beta, and the lower integral of 1/bidgap(beta,.) finite (bidgap 0 counts as infinity): grad fbar is differentiable at beta with derivative 0, and grad H is differentiable at beta with derivative diag(b_i / beta_i^2). Any b, beta need not be an equilibrium.
- alias: example_EC_1
  label: Example EC.1
  grade: matched
  back_translation: |
    Finite supply, values a.e. in a finite set S of vectors, bid gap at beta positive a.e.: there is eps greater than 0 with bidgap ≥ eps a.e., and int 1/bidgap is finite.
- alias: example_EC_2_counterexample
  label: Example EC.2
  grade: counterexample
  back_translation: |
    Values are the coordinates of a point with density 2 on the two triangles {0≤v1, 2v1≤v2≤1} and {0≤v2, 2v2≤v1≤1}. At beta = (1,4), fbar = 7/4, while the printed first branch equals 11.
- alias: example_EC_2
  label: Example EC.2
  grade: repair
  back_translation: |
    Same supply: for a ≥ 0, b greater than 0, 2a ≤ b, fbar(a,b) = (5/12) b + a^2/(3b).
- alias: example_EC_2_third
  label: Example EC.2
  grade: repair
  back_translation: |
    Same supply: for a greater than 0, b ≥ 0, 2b ≤ a, fbar(a,b) = (5/12) a + b^2/(3a), the corrected third region. Agrees with (a+b)/3 at a = 2b.
- alias: example_EC_2_middle
  label: Example EC.2
  grade: matched
  back_translation: |
    Same supply: for a, b ≥ 0 with a ≤ 2b and b ≤ 2a, fbar(a,b) = (a+b)/3, the printed middle branch (on the closed region).
- alias: example_EC_2_hessian
  label: Example EC.2
  grade: repair
  back_translation: |
    Same supply: for a greater than 0 and 2a less than b, near (a,b) the partial derivatives of fbar are 2a/(3b) and 5/12 - a^2/(3b^2); their partial derivatives at (a,b) are 2/(3b), -2a/(3b^2) and 2a^2/(3b^3). The example's further claims (where the gap integral is finite, non-differentiability on the ray b = 2a) are not stated.
- alias: lemma_EC_1_counterexample
  label: Lemma EC.1
  grade: counterexample
  back_translation: |
    Items uniform on the unit square, values of two buyers are the coordinates (vbar = 1). H is differentiable at every positive beta for every b, so beta = (2,1) and beta' = (1,2) lie in a neighborhood on which H is differentiable. There is a set of items of positive measure on which ||beta' - beta||_inf ≤ bidgap(beta,theta)/vbar, and the unique subgradients of f(theta,.) at beta and beta' differ. Refutes the first bullet; the second bullet is untouched.
- alias: lemma_EC_1_constant
  label: Lemma EC.1
  grade: repair
  back_translation: |
    Values w in [0,V]^n: if 2 V ||beta' - beta||_inf less than bidgap(beta,w), every subgradient of b → max_i b_i w_i at beta' equals the vector (w_i 1{i strictly highest at beta})_i.
- alias: lemma_EC_1_lipschitz
  label: Lemma EC.1
  grade: matched
  back_translation: |
    Values w in [0,V]^n and bidgap(beta,w) greater than 0: for any subgradients g at beta and g' at beta', ||g' - g||_2 ≤ 6 V^2 (1/bidgap(beta,w)) ||beta' - beta||_2.
- alias: sec_B_1_value
  label: Section B.1 (scale invariance of LFM)
  grade: matched
  back_translation: |
    If (beta, x) is a Fisher equilibrium (first-order form) and alpha_i greater than 0, then (beta/alpha, x) is one for values alpha_i v_i, and the prices are unchanged.
- alias: sec_B_1_budget_supply
  label: Section B.1 (scale invariance of LFM)
  grade: matched
  back_translation: |
    If (beta, x) is a Fisher equilibrium and a1, a2 greater than 0, then ((a1/a2) beta, x) is one for budgets a1 b and supply a2 mu, with prices (a1/a2) times the old ones.
- alias: sec_B_1_value_observed
  label: Section B.1 (scale invariance of LFM)
  grade: matched
  back_translation: |
    A finite Fisher equilibrium (x, p) stays one when each v_i is multiplied by alpha_i greater than 0.
- alias: sec_B_1_budget_supply_observed
  label: Section B.1 (scale invariance of LFM)
  grade: matched
  back_translation: |
    A finite Fisher equilibrium (x, p) for (b, v, sigma) gives (x, (a1/a2) p) for (a1 b, v, a2 sigma), a1, a2 greater than 0.
- alias: sec_E_1
  label: Section E.1 (scale invariance of FPPE)
  grade: matched
  back_translation: |
    For alpha greater than 0: (beta, x) is a pacing equilibrium of (alpha mu, v, alpha b) iff it is one of (mu, v, b).
- alias: sec_E_1_observed
  label: Section E.1 (scale invariance of FPPE)
  grade: matched
  back_translation: |
    A finite pacing equilibrium (beta, p, x) for (b, v, sigma) is one for (alpha b, v, alpha sigma), alpha greater than 0.
- alias: lemma_EC_5_lipschitz
  label: Lemma EC.5
  grade: matched
  back_translation: |
    Probability supply (including empirical), bounded values, b greater than 0, beta, beta' in the box prod [b_i/2, 2]: |H(beta') - H(beta)| ≤ (2n + V) ||beta' - beta||_inf. No normalization.
- alias: lemma_EC_5_lipschitz_l2
  label: Lemma EC.5
  grade: matched
  back_translation: |
    Same hypotheses: |H(beta') - H(beta)| ≤ (V + 2 sqrt n) ||beta' - beta||_2.
- alias: lemma_EC_5_strongly_convex
  label: Lemma EC.5
  grade: matched
  back_translation: |
    Finite supply, bounded values, 0 less than c ≤ b_i: H is strongly convex on the box with modulus c/4 in the sup norm.
- alias: claim_EC_1
  label: Claim EC.1
  grade: matched
  back_translation: |
    Probability supplies mu, mu' with bounded values, H and H' their dual objectives, b greater than 0, beta the Fisher multipliers of mu, L = 2n + V, X subset S subset box, every point of S within nu (sup norm) of X, beta in X. If the (delta + L nu)-minimizers of H' on X are (eps - L nu)-minimizers of H on X, then the delta-minimizers of H' on S are eps-minimizers of H on S.
- alias: claim_EC_2
  label: Claim EC.2
  grade: matched
  back_translation: |
    Same H, H', b greater than 0, beta any point of the box, S = {y in box : H(y) ≤ H(beta) + a}, delta ≥ 0, 0 ≤ eps less than a. If the delta-minimizers of H' on S are eps-minimizers of H on S, then the delta-minimizers of H' on the box are delta-minimizers of H' on S.
- alias: sec_4_4_counterexample
  label: Section 4.4 (budget-split design)
  grade: counterexample
  back_translation: |
    One buyer, all values 1, 0 less than pi less than 1, pi ≠ 1/2, any positive t1, t0, m: the arm with budget pi/2 and supply pi/t1 has revenue (supply times sum of prices, in every equilibrium) pi/2, the arm with (1-pi)/2 and (1-pi)/t0 has (1-pi)/2, the global market with budget 1/2 and supply 1/m has 1/2; so the difference of arm revenues is not the zero effect.
- alias: sec_4_4_counterexample_half
  label: Section 4.4 (budget-split design)
  grade: counterexample
  back_translation: |
    One buyer with budget 1/2, pi = 1/2, treated values 1, control values 1/4: arm revenues are 1/4 and 1/8, global revenues 1/2 and 1/4; the arm difference 1/8 is half the effect 1/4.
- alias: sec_4_4
  label: Section 4.4 (budget-split design)
  grade: side result
  back_translation: |
    Idealized arms: each arm holds the fraction pi (or 1-pi) of every item of a fixed finite list (values scaled by the share, budgets by the share). Then arm multipliers equal those of the unsplit markets and REV1/pi - REV0/(1-pi) equals the difference of the unsplit revenues. No randomization of items.
- alias: sec_4_4_limits
  label: Section 4.4 (budget-split design)
  grade: repair
  back_translation: |
    Budget split sample: for each arm w an i.i.d. item stream with law s (the two streams independent), i.i.d. Bernoulli(pi) assignments independent of the items, arm w using the first N_w(t) items of its stream, N_w(t) the number assigned to w among the first t. Bounded values, b greater than 0, limit pacing equilibria in both markets. Almost surely, for any multipliers and prices that are eventually pacing equilibria with budgets share_w b and supply share_w/N_w(t): with R_w(t) = (share_w/N_w) sum of prices, R_1 - R_0 → pi REV1 - (1-pi) REV0 and R_1/pi - R_0/(1-pi) → REV1 - REV0.
- alias: thm_2_counterexample
  label: Theorem 2
  grade: counterexample
  back_translation: |
    For every K ≥ 0 there is c greater than 0 with: one buyer, budget 1, values c or 2c with probability 1/2, V = 2c, t = 1 satisfies t ≥ 2V^2 log(4/(1/2)), and for every equilibrium of the population and of every one-item sample, |NSW_sample - NSW*| exceeds K V (sqrt(log((1+V))) + sqrt(log 2)). So the printed bound fails surely without normalization. Two-atom supply.
- alias: thm_2
  label: Theorem 2
  grade: repair
  back_translation: |
    i.i.d. items from a probability supply, normalized market (sum b = 1, E v_i = 1), bounded values, Fisher multipliers exist, t ≥ 1, 0 less than eta less than 1, t ≥ 2V^2 log(4n/eta): with (outer) probability at least 1 - eta, the sampled market has an equilibrium and every one has |NSW_t - NSW*| ≤ 8 V (sqrt(n log((n+V) t)) + sqrt(log(1/eta))) / sqrt t, NSW = sum b_i log u_i.
- alias: thm_2_explicit
  label: Theorem 2
  grade: repair
  back_translation: |
    Same hypotheses with any eta greater than 0: with probability at least 1 - eta, existence and for every sample equilibrium |NSW_t - NSW*| ≤ 2/sqrt t + V sqrt(2 (log(4/eta) + n log(1 + 2 sqrt t (2n + V))) / t).
- alias: thm_3
  label: Theorem 3
  grade: repair
  back_translation: |
    Normalized market, bounded values, i.i.d. sample of size t ≥ 1, 0 less than c ≤ b_i, eps greater than 0, 0 ≤ delta ≤ eps/2, 0 less than alpha ≤ 1, t ≥ 512 V^2 min(1/(c eps), 1/eps^2) (n log(16(2n+V)/(eps-delta)) + log(1/alpha)): with (outer) probability ≥ 1 - alpha, every point of the box that is a delta-minimizer of H_t over the positive orthant is an eps-minimizer of H over the positive orthant (and in the box).
- alias: cor_1_counterexample
  label: Corollary 1
  grade: counterexample
  back_translation: |
    One buyer, budget 1, values 2 - 10^-4 or 10^-4 with probability 1/2 (normalized, V = 2, beta* = 1). For every K ≥ 0, with eps = 1000, delta = 0, alpha = 1/10, b = 1 the printed sample-size condition with constant K holds at t = 1 (its bracket log(64/1000) + log 10 is negative), yet the probability that the one-item sample has an equilibrium with H(beta_t) ≤ H(beta*) + 1000 is at most 1/2, and that of |beta_t - beta*| ≤ sqrt(8000) is at most 1/2 (claimed ≥ 4/5). The failure uses a tolerance so large that the printed condition is vacuous.
- alias: cor_1
  label: Corollary 1
  grade: repair
  back_translation: |
    Normalized market, bounded values, i.i.d. sample of size t ≥ 1, 0 less than c ≤ b_i, eps greater than 0, 0 less than alpha ≤ 1, t ≥ the Theorem 3 bound with delta = 0 and constant 512, and t ≥ 2V^2 log(2n/alpha): with (outer) probability ≥ 1 - 2 alpha, the sample has an equilibrium and every one has H(beta_t) ≤ H(beta*) + eps, |beta_t - beta*|_2 ≤ sqrt(8 eps/c), |u_t - u*|_2 ≤ (4/c) sqrt(8 eps/c).
- alias: cor_2_counterexample
  label: Corollary 2
  grade: counterexample
  back_translation: |
    One buyer, budget 1, values 2 - 10^-4 or 10^-4 with probability 1/2 (normalized, V = 2, beta* = 1). For every K ≥ 0, with eps = 1000, delta = 0, alpha = 1/10, b = 1 the printed sample-size condition with constant K holds at t = 1 (its bracket log(64/1000) + log 10 is negative), yet the probability that the one-item sample has an equilibrium with H(beta_t) ≤ H(beta*) + 1000 is at most 1/2, and that of |beta_t - beta*| ≤ sqrt(8000) is at most 1/2 (claimed ≥ 4/5). The failure uses a tolerance so large that the printed condition is vacuous.
- alias: cor_2
  label: Corollary 2
  grade: repair
  back_translation: |
    Normalized market, bounded values, i.i.d. sample of size t ≥ 1, 0 less than c ≤ b_i, eps greater than 0, 0 less than alpha ≤ 1, t ≥ the Theorem 3 bound with delta = 0 and constant 512, and t ≥ 2V^2 log(2n/alpha): with (outer) probability ≥ 1 - 2 alpha, the sample has an equilibrium and every one has H(beta_t) ≤ H(beta*) + eps, |beta_t - beta*|_2 ≤ sqrt(8 eps/c), |u_t - u*|_2 ≤ (4/c) sqrt(8 eps/c).
- alias: sec_3_3_bias
  label: Section 3.3 (negative bias of NSW)
  grade: regularity
  back_translation: |
    Probability supply, bounded values, b greater than 0, Fisher equilibrium in the limit. Let F be an integrable function of t ≥ 1 i.i.d. items that a.s. equals sum b_i log u_i of an equilibrium of the sample (so a.s. one exists). Then E F ≤ NSW*.
- alias: sec_3_3_monotone
  label: Section 3.3 (negative bias of NSW)
  grade: regularity
  back_translation: |
    With F and F' such integrable sample NSW functions for t and t+1 items: E F ≤ E F'.
- alias: thm_9_counterexample
  label: Theorem 9
  grade: counterexample
  back_translation: |
    For odd t and every C there is B ≥ 1: one buyer with value 0 or 1 (probability 1/2) and budget B has beta = 1 in the limit and in every sample, and for every sample |REV_t - REV*| greater than C * 1 * sqrt 1 * (1 + 2 (1/2) 1 + 1) / (B sqrt t). This refutes a constant uniform over markets (B depends on C); it does not contradict an O_p statement for one fixed market.
- alias: thm_9_beta_dominated
  label: Theorem 9
  grade: repair
  back_translation: |
    i.i.d. sample of size t ≥ 1, bounded values, 0 less than c ≤ b_i, limit pacing equilibrium beta: there is an integrable G ≥ 0 with E G ≤ V^2/(c^2 t) such that a.s. every sample pacing equilibrium beta_t has |beta_t - beta|_2^2 ≤ G.
- alias: thm_9_revenue_dominated
  label: Theorem 9
  grade: repair
  back_translation: |
    Same hypotheses: an integrable G ≥ 0 with E G ≤ 2V^2 (V^2/c^2 + 1)/t bounds (REV_t - REV*)^2 for every sample equilibrium, a.s.
- alias: thm_9_beta
  label: Theorem 9
  grade: repair
  back_translation: |
    Same hypotheses, beta_t(omega) any a.s. sample equilibrium multipliers: the lower integral of |beta_t - beta|_2^2 is at most V^2/(c^2 t).
- alias: thm_9_revenue
  label: Theorem 9
  grade: repair
  back_translation: |
    Same: the lower integral of (REV_t - REV*)^2 is at most 2V^2 (V^2/c^2 + 1)/t.
- alias: lemma_EC_4_i
  label: Lemma EC.4
  grade: matched
  back_translation: |
    Normalized market, bounded values, t ≥ 1 i.i.d. items, eta greater than 0, t ≥ 2V^2 log(2n/eta): P(all sample mean values in [1/2,2]) ≥ 1 - eta, and on that event the sample has a Fisher equilibrium and all its multipliers lie in the box.
- alias: lemma_EC_4_ii
  label: Lemma EC.4
  grade: matched
  back_translation: |
    Normalized market, i.i.d. sequence: a.s. for all large t the first-t-items market has an equilibrium and all its multipliers lie in the box.
- alias: thm_1
  label: Theorem 1
  grade: matched
  back_translation: |
    Probability supply, i.i.d. items, bounded values, any positive budgets, (beta, x) a limit Fisher equilibrium (so every mean value is positive); no normalization of budgets or values. A.s.: equilibria of the first-t markets exist for all large t, and along every sequence that is eventually an equilibrium, beta_t → beta, u_t,i → u_i, sum b_i log u_t,i → sum b_i log u_i.
- alias: thm_1_approximate
  label: Theorem 1
  grade: matched
  back_translation: |
    Probability supply, i.i.d. items, bounded values, any positive budgets, (beta, x) a limit Fisher equilibrium (so every mean value is positive); no normalization of budgets or values. A.s.: for all T_k → infinity, e_k → eps, and y_k eventually an e_k-minimizer of H_{T_k} over the positive orthant with y_k → z: z is an eps-minimizer of H over the positive orthant, and z = beta if eps = 0.
- alias: thm_EC_4
  label: Theorem EC.4
  grade: matched
  back_translation: |
    Same statement as thm_1 (no normalization): a.s. existence of sample equilibria for large t and convergence of multipliers, utilities and log Nash welfare.
- alias: thm_EC_4_iii
  label: Theorem EC.4
  grade: matched
  back_translation: |
    Same statement as thm_1_approximate (no normalization): cluster points of e_k-optimal sample solutions (e_k → eps) are eps-optimal for H, and equal beta when eps = 0.
- alias: thm_8
  label: Theorem 8
  grade: matched
  back_translation: |
    Bounded values, b greater than 0, i.i.d. items, limit pacing equilibrium beta. A.s.: along any T → infinity and any multipliers that are eventually pacing equilibria of the first-T market, beta' → beta and average price → int f_beta.
- alias: lemma_EC_6
  label: Lemma EC.6
  grade: matched
  back_translation: |
    i.i.d. items, bounded values, beta greater than 0, H differentiable at beta, beta_t → beta in probability, g_t^tau any a.s. subgradient of max_i b_i v_i(theta^tau) at beta_t. Then (1/t) sum_tau g_i → E[grad_i f(beta)] and (1/t) sum g_i g_k → E[grad_i grad_k] in probability, grad_i = v_i 1{i strictly highest}.
- alias: thm_4
  label: Theorem 4
  grade: regularity
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, limit Fisher equilibrium, (beta_t, x_t) an equilibrium of the t-sample with probability → 1, NSW_t a.e. measurable for t ≥ 1: sqrt t (NSW_t - NSW*) → N(0, Var_s f_beta) in distribution. No smoothness.
- alias: thm_5_beta
  label: Theorem 5
  grade: regularity
  back_translation: |
    Same sampling, fbar C^2 at beta, beta_t a.e. measurable: sqrt t (beta_t - beta) → N(0, E[D D']) with D = -Hess H(beta)^-1 (grad f - E grad f).
- alias: thm_5_utility
  label: Theorem 5
  grade: regularity
  back_translation: |
    Same, sample utilities a.e. measurable: sqrt t (u_t - u) → N(0, diag(b/beta^2) E[DD'] diag(b/beta^2)).
- alias: thm_5_covariance
  label: Theorem 5
  grade: matched
  back_translation: |
    Finite supply, bounded values, beta greater than 0, fbar C^2 at beta: E[DD'] = Hess H^-1 Cov(grad f_beta) Hess H^-1.
- alias: thm_7_variance
  label: Theorem 7
  grade: side result
  back_translation: |
    i.i.d. items, bounded values, any multiplier estimates beta_t → beta in probability: the sample variance of the t prices max_i beta_t,i v_i(theta^tau) (divisor t) → Var_s f_beta in probability. A proof step: consistency of beta_t is a hypothesis, and thm_7_variance_equilibrium proves the claim for equilibrium prices in full.
- alias: thm_7_variance_equilibrium
  label: Theorem 7
  grade: matched
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, (beta, x) the limit Fisher equilibrium, and (beta_t, x_t) equilibria of the sampled markets: the sample variance (divisor t) of the t equilibrium prices max_i beta_t,i v_i(theta^tau) → Var_s max_i beta_i v_i in probability.
- alias: thm_7
  label: Theorem 7
  grade: extra hypothesis
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, limit Fisher equilibrium (beta, x), equilibria of the sampled markets, NSW_t a.e. measurable for t ≥ 1, alpha less than 1, Phi(z) = 1 - alpha/2, and Var_s max_i beta_i v_i greater than 0: P(NSW* in NSW_t +- z sigma_t/sqrt t) → 1 - alpha, sigma_t^2 the sample variance of equilibrium prices. The added hypothesis the paper's setting does not entail is the positive variance; measurability is a side condition.
- alias: thm_10_beta_expansion
  label: Theorem 10
  grade: matched
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, limit pacing equilibrium beta, fbar C^2 at beta, every buyer with beta_i = 1 has positive leftover, and for each t ≥ 1 a.s. (beta_t, x_t) is a pacing equilibrium of the first-t market. sqrt t (beta_t - beta) - t^-1/2 sum_{tau less than t} D(theta^tau) → 0 in probability, D(theta) = -K (grad f_beta(theta) - E grad f_beta), K = (P Hess P + I - P)^-1 - (I - P), P = diag 1{beta_i less than 1}.
- alias: thm_10_revenue_expansion
  label: Theorem 10
  grade: matched
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, limit pacing equilibrium beta, fbar C^2 at beta, every buyer with beta_i = 1 has positive leftover, and for each t ≥ 1 a.s. (beta_t, x_t) is a pacing equilibrium of the first-t market. sqrt t (REV_t - REV*) - t^-1/2 sum D_REV(theta^tau) → 0 in probability, D_REV = f_beta - E f_beta + (E grad f_beta)' D; REV_t is the average sample price. D(theta) = -K (grad f_beta(theta) - E grad f_beta), K = (P Hess P + I - P)^-1 - (I - P), P = diag 1{beta_i less than 1}.
- alias: thm_10_beta
  label: Theorem 10
  grade: matched
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, limit pacing equilibrium beta, fbar C^2 at beta, every buyer with beta_i = 1 has positive leftover, and for each t ≥ 1 a.s. (beta_t, x_t) is a pacing equilibrium of the first-t market. sqrt t (beta_t - beta) → N(0, E[DD']). D(theta) = -K (grad f_beta(theta) - E grad f_beta), K = (P Hess P + I - P)^-1 - (I - P), P = diag 1{beta_i less than 1}.
- alias: thm_10_revenue
  label: Theorem 10
  grade: matched
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, limit pacing equilibrium beta, fbar C^2 at beta, every buyer with beta_i = 1 has positive leftover, and for each t ≥ 1 a.s. (beta_t, x_t) is a pacing equilibrium of the first-t market. sqrt t (REV_t - REV*) → N(0, E[D_REV^2]). D(theta) = -K (grad f_beta(theta) - E grad f_beta), K = (P Hess P + I - P)^-1 - (I - P), P = diag 1{beta_i less than 1}.
- alias: thm_10_covariance
  label: Theorem 10
  grade: matched
  back_translation: |
    Finite supply, bounded values, beta greater than 0, fbar C^2 at beta, any set J of buyers: E[D_J D_J'] = K Cov(grad f_beta) K with K = (P_J Hess H P_J + I - P_J)^-1 - (I - P_J), which is (P Hess P)^+ when the J block of the Hessian is invertible (b greater than 0).
- alias: cor_3
  label: Corollary 3
  grade: matched
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, limit pacing equilibrium beta, fbar C^2 at beta, every buyer with beta_i = 1 has positive leftover, and for each t ≥ 1 a.s. (beta_t, x_t) is a pacing equilibrium of the first-t market. For any eps_t → 0 with eps_t ≥ 0 eventually: P({i : beta_t,i less than 1 - eps_t} ≠ {i : beta_i less than 1}) → 0. No sqrt t eps_t condition.
- alias: cor_EC_1_utility
  label: Corollary EC.1
  grade: matched
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, limit pacing equilibrium beta, fbar C^2 at beta, every buyer with beta_i = 1 has positive leftover, and for each t ≥ 1 a.s. (beta_t, x_t) is a pacing equilibrium of the first-t market. sqrt t (b/beta_t - b/beta) → N(0, diag(b/beta^2) E[DD'] diag(b/beta^2)). D(theta) = -K (grad f_beta(theta) - E grad f_beta), K = (P Hess P + I - P)^-1 - (I - P), P = diag 1{beta_i less than 1}.
- alias: cor_EC_1_leftover
  label: Corollary EC.1
  grade: regularity
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, limit pacing equilibrium beta, fbar C^2 at beta, every buyer with beta_i = 1 has positive leftover, and for each t ≥ 1 a.s. (beta_t, x_t) is a pacing equilibrium of the first-t market. If the sample leftover vectors are a.e. measurable: sqrt t (delta_t - delta) → N(0, A Cov(grad f_beta) A'), A = I - Hess K. D(theta) = -K (grad f_beta(theta) - E grad f_beta), K = (P Hess P + I - P)^-1 - (I - P), P = diag 1{beta_i less than 1}.
- alias: cor_EC_1_nsw
  label: Corollary EC.1
  grade: matched
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, limit pacing equilibrium beta, fbar C^2 at beta, every buyer with beta_i = 1 has positive leftover, and for each t ≥ 1 a.s. (beta_t, x_t) is a pacing equilibrium of the first-t market. sqrt t (sum b log(b/beta_t) - sum b log(b/beta)) → N(0, c' E[DD'] c), c_i = b_i/beta_i. D(theta) = -K (grad f_beta(theta) - E grad f_beta), K = (P Hess P + I - P)^-1 - (I - P), P = diag 1{beta_i less than 1}.
- alias: lemma_EC_23_unpaced
  label: Lemma EC.23
  grade: matched
  back_translation: |
    Sampling and pacing hypotheses as in Theorem 10 with C^2 but the positive-leftover condition only for buyer i: if beta_i = 1 and delta_i greater than 0 then P(beta_t,i ≠ 1) → 0.
- alias: lemma_EC_23_leftover
  label: Lemma EC.23
  grade: matched
  back_translation: |
    Same sampling, no smoothness: if beta_i less than 1 then P(sample leftover of i ≠ 0) → 0.
- alias: eq_22_25_paced
  label: Equations (22) to (25) (plug-in estimators)
  grade: matched
  back_translation: |
    The estimated paced set {i : beta_i less than 1 - eps}.
- alias: eq_22_25_hessian
  label: Equations (22) to (25) (plug-in estimators)
  grade: matched
  back_translation: |
    H^_ik = [H_t(y+eps e_i+eps e_k) - H_t(y+eps e_i-eps e_k) - H_t(y-eps e_i+eps e_k) + H_t(y-eps e_i-eps e_k)]/(4 eps^2).
- alias: eq_22_25_pinv
  label: Equations (22) to (25) (plug-in estimators)
  grade: matched
  back_translation: |
    The Moore-Penrose inverse of P^ H^ P^, P^ = diag 1{y_i less than 1 - eps2}, H^ with step eps1.
- alias: eq_22_25_beta
  label: Equations (22) to (25) (plug-in estimators)
  grade: matched
  back_translation: |
    (1/t) sum_tau D^_tau D^_tau', D^_tau = -K (mu_tau - mubar), mu_tau,i = x_i,tau v_i(theta^tau), for any matrix K (to be taken as the pseudo-inverse) and allocation x.
- alias: eq_22_25_beta_sandwich
  label: Equations (22) to (25) (plug-in estimators)
  grade: matched
  back_translation: |
    With K the pseudo-inverse above, the estimator equals K Omega^ K, Omega^ the sample covariance (divisor t) of mu_tau.
- alias: eq_22_25_revenue
  label: Equations (22) to (25) (plug-in estimators)
  grade: matched
  back_translation: |
    (1/t) sum (p_tau - average price + mubar' D^_tau)^2, p_tau = max_i beta_i v_i(theta^tau).
- alias: lemma_EC_13
  label: Lemma EC.13
  grade: regularity
  back_translation: |
    Finite probability, random criteria psi_t, phi differentiable near beta0 with gradient differentiable at beta0, sqrt t (betahat - beta0) = O_p(1), each psi_t(omega) Lipschitz on a fixed ball around beta0 (added side condition), and for every delta_t → 0 positive and eta greater than 0 the probability that some beta within delta_t of beta0, where psi_t is differentiable, has ||grad(psi_t - phi)(beta) - grad(psi_t - phi)(beta0)|| greater than eta (t^-1/2 + ||beta - beta0||) tends to 0; eps_t → 0, eventually greater than 0, sqrt t eps_t → infinity. Then the central second differences of psi_t at betahat → Hess phi(beta0) entrywise in probability. No limit law or nonsingularity assumed.
- alias: lemma_EC_13_market
  label: Lemma EC.13
  grade: side result
  back_translation: |
    Pacing sampling, b greater than 0, fbar C^2, eps_t → 0 positive with sqrt t eps_t → infinity: the numerical Hessian of H_t at beta_t → Hess H(beta) in probability.
- alias: thm_12_beta
  label: Theorem 12
  grade: matched
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, limit pacing equilibrium beta, fbar C^2 at beta, every buyer with beta_i = 1 has positive leftover, and for each t ≥ 1 a.s. (beta_t, x_t) is a pacing equilibrium of the first-t market. With eps1 → 0 positive, sqrt t eps1 → infinity, eps2 → 0 nonnegative: the plug-in covariance (sample allocations x_t) → E[DD'] entrywise in probability. D(theta) = -K (grad f_beta(theta) - E grad f_beta), K = (P Hess P + I - P)^-1 - (I - P), P = diag 1{beta_i less than 1}.
- alias: thm_12_revenue
  label: Theorem 12
  grade: matched
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, limit pacing equilibrium beta, fbar C^2 at beta, every buyer with beta_i = 1 has positive leftover, and for each t ≥ 1 a.s. (beta_t, x_t) is a pacing equilibrium of the first-t market. Same rates: the plug-in revenue variance → E[D_REV^2] in probability.
- alias: eq_26_counterexample
  label: Equation (26)
  grade: counterexample
  back_translation: |
    One buyer, budget 1/2, values 3/2 or 1/2 (probability 1/2), paced with beta = 1/2: there are 0 less than alpha less than 1, q with P(chi^2_1 ≤ q) = 1 - alpha and c ≠ 1 - alpha, and sample equilibria, such that P(1/2 in beta_t + (q/sqrt t) Sigma^^(1/2) B) → c while with radius sqrt q/sqrt t it → 1 - alpha. Two-atom supply.
- alias: eq_26_printed
  label: Equation (26)
  grade: counterexample
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, limit pacing equilibrium beta, fbar C^2 at beta, every buyer with beta_i = 1 has positive leftover, and for each t ≥ 1 a.s. (beta_t, x_t) is a pacing equilibrium of the first-t market. If moreover every buyer is paced, E[DD'] is nonsingular, the plug-in rates hold, alpha less than 1 and P(chi^2_n ≤ q) = 1 - alpha: P(beta in beta_t + (q/sqrt t) Sigma^^(1/2) B) → P(chi^2_n ≤ q^2), which differs from 1 - alpha when q ≠ 1.
- alias: eq_26_beta
  label: Equation (26)
  grade: repair
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, limit pacing equilibrium beta, fbar C^2 at beta, every buyer with beta_i = 1 has positive leftover, and for each t ≥ 1 a.s. (beta_t, x_t) is a pacing equilibrium of the first-t market. If E[DD'] + I - P is invertible, some buyer is paced, the plug-in rates hold, alpha less than 1 and P(chi^2_k ≤ q) = 1 - alpha with k the number paced: P(beta in beta_t + (sqrt q/sqrt t) Sigma^^(1/2) B) → 1 - alpha, B the unit ball.
- alias: eq_26_revenue
  label: Equation (26)
  grade: repair
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, limit pacing equilibrium beta, fbar C^2 at beta, every buyer with beta_i = 1 has positive leftover, and for each t ≥ 1 a.s. (beta_t, x_t) is a pacing equilibrium of the first-t market. If E[D_REV^2] greater than 0, vhat_t is any consistent estimator of it (hypothesis), alpha less than 1, Phi(z) = 1 - alpha/2: P(REV* in REV_t +- z sqrt(vhat_t/t)) → 1 - alpha. The plug-in estimator is not substituted here.
- alias: eq_26_revenue_plugin
  label: Equation (26)
  grade: repair
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, limit pacing equilibrium beta, fbar C^2 at beta, every buyer with beta_i = 1 has positive leftover, and for each t ≥ 1 a.s. (beta_t, x_t) is a pacing equilibrium of the first-t market. If E[D_REV^2] greater than 0, eps1 → 0 positive, sqrt t eps1 → infinity, eps2 → 0 nonnegative, alpha less than 1, Phi(z) = 1 - alpha/2: P(REV* in REV_t +- z sigma^_REV/sqrt t) → 1 - alpha, sigma^2_REV the plug-in estimator of Equation (25) from the sample multipliers and allocations. The added condition is the nondegeneracy E[D_REV^2] greater than 0.
- alias: sec_4_3_1_price
  label: Section 4.3.1 (Hessian-free estimators)
  grade: matched
  back_translation: |
    For a set J (paced): the top bid if some buyer outside J attains it, else 0.
- alias: sec_4_3_1_revenue
  label: Section 4.3.1 (Hessian-free estimators)
  grade: matched
  back_translation: |
    Sample variance (divisor t) of those truncated prices over the t items.
- alias: sec_4_3_1_beta
  label: Section 4.3.1 (Hessian-free estimators)
  grade: matched
  back_translation: |
    P_J diag(beta^2/b) Omega^ diag(beta^2/b) P_J.
- alias: thm_13_beta
  label: Theorem 13
  grade: matched
  back_translation: |
    Finite supply, bounded values, b greater than 0, beta greater than 0, fbar C^2 at beta, int 1/bidgap finite, any J: E[D_J D_J'] = P_J diag(beta^2/b) Cov(grad f_beta) diag(beta^2/b) P_J.
- alias: thm_13_revenue
  label: Theorem 13
  grade: matched
  back_translation: |
    Limit pacing equilibrium, probability supply, b greater than 0, C^2, int 1/bidgap finite: E[D_REV^2] = Var(truncated price at beta with J the paced set).
- alias: thm_13_revenue_consistent
  label: Theorem 13
  grade: matched
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, limit pacing equilibrium beta, fbar C^2 at beta, every buyer with beta_i = 1 has positive leftover, and for each t ≥ 1 a.s. (beta_t, x_t) is a pacing equilibrium of the first-t market. With eps_t → 0 nonnegative: the truncated-price sample variance with estimated paced set → Var(truncated price) in probability (no gap condition, no sqrt t eps condition).
- alias: thm_13_beta_consistent
  label: Theorem 13
  grade: matched
  back_translation: |
    i.i.d. items, bounded values, b greater than 0, limit pacing equilibrium beta, fbar C^2 at beta, every buyer with beta_i = 1 has positive leftover, and for each t ≥ 1 a.s. (beta_t, x_t) is a pacing equilibrium of the first-t market. With eps_t → 0 nonnegative: the Hessian-free covariance with estimated set → P diag(beta^2/b) Cov(grad f) diag(beta^2/b) P in probability.
- alias: thm_14_counterexample
  label: Theorem 14
  grade: counterexample
  back_translation: |
    One buyer with budget 2, control value 1/2, treated value 1/2 or 3/2 (probability 1/2 each), pi = 1/2 (SMO and SCS hold): for every such sample outcome, sqrt t (R_1 - R_0 - (REV1 - REV0)) with R_w = (share_w/N_w) sum of prices is not bounded in probability and converges to no N(0, sigma^2).
- alias: thm_14_printed
  label: Theorem 14
  grade: counterexample
  back_translation: |
    Budget-split sample as in Section 4.4 (two independent i.i.d. streams, arm sizes N_w(t) from Bernoulli(pi) assignments), bounded values, b greater than 0, limit pacing equilibria, C^2 and positive leftover for unpaced buyers in both markets, and for every w, t a.s. when N_w greater than 0 the arm quantities form a finite pacing equilibrium with budgets share_w b and supply share_w/N_w. If pi REV1 - (1-pi) REV0 ≠ REV1 - REV0, then sqrt t (R_1 - R_0 - tau) is not bounded in probability.
- alias: thm_14
  label: Theorem 14
  grade: repair
  back_translation: |
    Budget-split sample as in Section 4.4 (two independent i.i.d. streams, arm sizes N_w(t) from Bernoulli(pi) assignments), bounded values, b greater than 0, limit pacing equilibria, C^2 and positive leftover for unpaced buyers in both markets, and for every w, t a.s. when N_w greater than 0 the arm quantities form a finite pacing equilibrium with budgets share_w b and supply share_w/N_w. sqrt t (R_1/pi - R_0/(1-pi) - tau) → N(0, sigma^2(1)/pi + sigma^2(0)/(1-pi)), sigma^2(w) = E[D_REV(w)^2].
- alias: eq_29_printed
  label: Equation (29)
  grade: side result
  back_translation: |
    Budget-split sample as in Section 4.4 (two independent i.i.d. streams, arm sizes N_w(t) from Bernoulli(pi) assignments), bounded values, b greater than 0, limit pacing equilibria, C^2 and positive leftover for unpaced buyers in both markets, and for every w, t a.s. when N_w greater than 0 the arm quantities form a finite pacing equilibrium with budgets share_w b and supply share_w/N_w. With plug-in variances, z greater than 0 and sigma^2(1)/pi + sigma^2(0)/(1-pi) greater than 0: the interval centred at the CORRECTED estimator R_1/pi - R_0/(1-pi) with half width z (v1/pi + v0/(1-pi)) (no square root, no 1/sqrt t) covers tau with probability → 1. The printed interval, centred at R_1 - R_0, is not the object of this statement.
- alias: eq_29_printed_center
  label: Equation (29)
  grade: counterexample
  back_translation: |
    Budget-split sample as in Section 4.4 (two independent i.i.d. streams, arm sizes N_w(t) from Bernoulli(pi) assignments), bounded values, b greater than 0, limit pacing equilibria, C^2 and positive leftover for unpaced buyers in both markets, and for every w, t a.s. when N_w greater than 0 the arm quantities form a finite pacing equilibrium with budgets share_w b and supply share_w/N_w. With the plug-in variances, any real z: let tau = REV1 - REV0, bias = |pi REV1 - (1-pi) REV0 - tau|, h = z (sigma^2(1)/pi + sigma^2(0)/(1-pi)). The interval exactly as printed, R_1 - R_0 +- z (v1/pi + v0/(1-pi)), covers tau with probability → 1 if bias less than h and → 0 if bias greater than h, so not 1 - alpha. The case bias = h is not covered. The statement is general; eq_29_counterexample applies it to a market.
- alias: eq_29_counterexample
  label: Equation (29)
  grade: counterexample
  back_translation: |
    One buyer with budget 2, control value 1/2 on every item, treated value 1/2 or 3/2 (probability 1/2 each), pi = 1/2, plug-in variances with steps (n+1)^{-1/4}, any equilibria of the arms (they exist): the interval exactly as printed, R_1 - R_0 +- z (v1/pi + v0/(1-pi)), covers the effect 1/2 with probability → 1 if z greater than 1/2 and → 0 if z less than 1/2, so not 1 - alpha except possibly at z = 1/2, which is not covered. The item space is a coin flip (two atoms), whereas the paper's supply is atomless; an atomless step-function version has the same value law (not stated in Lean).
- alias: eq_29
  label: Equation (29)
  grade: repair
  back_translation: |
    Budget-split sample as in Section 4.4 (two independent i.i.d. streams, arm sizes N_w(t) from Bernoulli(pi) assignments), bounded values, b greater than 0, limit pacing equilibria, C^2 and positive leftover for unpaced buyers in both markets, and for every w, t a.s. when N_w greater than 0 the arm quantities form a finite pacing equilibrium with budgets share_w b and supply share_w/N_w. Plug-in rates, positive limiting variance, alpha less than 1, Phi(z) = 1 - alpha/2: the interval R_1/pi - R_0/(1-pi) +- z sqrt((v1/pi + v0/(1-pi))/t) covers tau with probability → 1 - alpha.
- alias: eq_29_variance
  label: Equation (29)
  grade: side result
  back_translation: |
    Budget-split sample as in Section 4.4 (two independent i.i.d. streams, arm sizes N_w(t) from Bernoulli(pi) assignments), bounded values, b greater than 0, limit pacing equilibria, C^2 and positive leftover for unpaced buyers in both markets, and for every w, t a.s. when N_w greater than 0 the arm quantities form a finite pacing equilibrium with budgets share_w b and supply share_w/N_w. With smoothing parameters indexed by the arm size: the plug-in revenue variance computed in arm w → sigma^2(w) in probability.
- alias: lemma_EC_24_arm
  label: Lemma EC.24
  grade: matched
  back_translation: |
    Budget-split sample as in Section 4.4 (two independent i.i.d. streams, Bernoulli(pi) assignments). For one arm w: values bounded, b greater than 0, (beta_w, x_w) the limit pacing equilibrium, fbar_w C^2 at beta_w, positive leftover for every unpaced buyer, and for every t a.s. when N_w(t) greater than 0 the arm quantities form a finite pacing equilibrium with budgets share_w b and supply share_w/N_w. Then sqrt t (beta_t(w) - beta_w - N_w^-1 sum_{tau less than N_w} D_w(theta_w^tau)) → 0 in probability. Nothing is assumed about the other arm's values or equilibria.
- alias: lemma_EC_24_floor
  label: Lemma EC.24
  grade: matched
  back_translation: |
    Budget-split sample, bounded values, any b and beta: sqrt t times the difference between the linear approximation at N_w(t) items and at floor(share_w t) items → 0 in probability.
- alias: lemma_EC_25
  label: Lemma EC.25
  grade: matched
  back_translation: |
    Probability space, X_n → a constant a in probability (metric-space valued), 0 less than p ≤ 1, T_t ~ Bin(t, p) independent of the whole sequence X: X_{T_t} → a in probability.
```

## Proof sketches

Written by the re-derivation review; updated where the Lean statements changed afterwards.

```yaml
- label: "Section 2 (standing setup)"
  sketch: |
    The dual objective is `dualObjective`: the mean highest bid `meanTopBid`, the integral of
    max_i β_i v_i, minus Σ_i b_i log β_i. The sample version is the same definition for the
    empirical measure `sampleSupply`, so no separate object is needed.
- label: "Definition 1"
  sketch: |
    The paper's demand definition is `Continuum.IsEquilibrium`; the later results use the
    first-order form `IsLimitLFM`. `isEquilibrium_iff_isLimitLFM` proves the two agree for
    bounded values with positive means, and `exists_isLimitLFM` gives existence.
- label: "Definition 2"
  sketch: |
    `IsObservedLFM` states the finite market with one nonnegative price per item.
    `isObservedLFM_iff_isLimitLFM` shows that it is the limit definition for σ times the
    counting measure, where integrals are σ times sums, so results for measure spaces apply to
    samples.
- label: "Definition 3"
  sketch: |
    `IsLimitFPPE` states the pacing equilibrium almost everywhere: items go to highest bidders,
    priced items are used up, budgets are respected, and a buyer with multiplier below one
    spends the whole budget. `exists_isLimitFPPE` gives existence through the quasilinear
    market, and `IsLimitFPPE.beta_unique` gives uniqueness of the multipliers from the excess
    Σ_i b_i (r_i - 1 - log r_i) of the dual objective.
- label: "Definition 4"
  sketch: |
    `IsObservedFPPE` is the finite pacing equilibrium, and `isObservedFPPE_iff_isLimitFPPE`
    identifies it with `IsLimitFPPE` for σ times the counting measure.
- label: "Assumption 1"
  sketch: |
    A definition: `SMO` asks that the mean highest bid be twice continuously differentiable at
    β.
- label: "Assumption 2"
  sketch: |
    A definition: `SCS` asks that every buyer with β_i = 1 have positive leftover budget.
- label: "Normalization (E-Companion B)"
  sketch: |
    `IsNormalized` asks for positive budgets summing to one and mean values equal to one.
    `IsLimitLFM.mem_lfmBox` then shows that b_i/2 ≤ β_i ≤ 2, using only mean values in [1/2, 2]
    and the identity that each buyer's utility is b_i/β_i.
- label: "Equation (17)"
  sketch: |
    Complementary slackness gives the identity: a buyer with β_i < 1 spends b_i, so has no
    leftover, and a buyer with β_i = 1 has spending equal to utility. In both cases utility plus
    leftover is b_i/β_i.
- label: "Lemma 1"
  sketch: |
    If H is C² at β*, so is the mean highest bid, so H is differentiable there and the
    equilibrium allocation, which is a subgradient of the mean highest bid, is its gradient.
    Equation (17) then gives ∇H = -δ* (`IsLimitFPPE.hasFDerivAt_dualObjective`). The mean
    highest bid is homogeneous of degree one, so differentiating Euler's identity gives ∇²f̄(β)
    β = 0 and hence ∇²H(β*) β* = (b_i/β*_i) (`hessian_dualObjective_apply_self`).
- label: "Theorem 15"
  sketch: |
    Differentiability of f̄ rules out ties for the highest bid on almost every item with a
    positive top bid (`ae_not_tie_of_differentiableAt`), no ties means a positive bid gap on items
    somebody wants, and a positive gap or a worthless item gives a dominated derivative equal to
    E[∇f] (`hasFDerivAt_meanTopBid`). The printed conditions fail on two examples with items
    uniform on [0, 1]. Values (2, 1, 1) tie below the top while H is differentiable, so (iii) must
    count only ties at the maximum. If half of the items are worth 0 to both buyers, the gap is 0
    there while H is differentiable, so (i) implies (ii) only after such items are excluded. With
    those two changes the three conditions are equivalent.
- label: "Theorem 16"
  sketch: |
    Spread the supply without atoms over blocks k = 0, 1, ... of probability 2^-(k+1), with two
    buyers whose values on block k are (1 + 1/(k+1), 1). At β = (1, 1) the gap on block k is
    1/(k+1), so E[1/bidgap] is finite, yet block k is tied at β = (1, 1 + 1/(k+1)), so H is not
    differentiable at points arbitrarily close to (1, 1) and is not C² in any neighborhood. The
    printed condition (i) therefore fails. Theorem EC.1 is not a repair of it: it adds
    differentiability near β and concludes only twice differentiability at β. Parts (ii) and (iii)
    are not formalized.
- label: "Theorem EC.1"
  sketch: |
    A finite E[1/bidgap] makes the gap positive almost everywhere, where `topBidGrad` is locally
    constant in β and moves by at most 4V²/bidgap times the distance. Dominated differentiation
    (`hasFDerivAt_integral_of_dominated_loc_of_lip'`) then shows that E[topBidGrad] has
    derivative zero at β. Differentiability of f̄ nearby identifies that mean with ∇f̄, so
    ∇²f̄(β) = 0 and ∇²H(β) = Diag(b_i/β_i²).
- label: "Example EC.1"
  sketch: |
    With finitely many value vectors, the set of positive gaps is finite and so has a positive
    minimum ε. Hence bidgap ≥ ε almost everywhere and E[1/bidgap] ≤ 1/ε times the total mass.
- label: "Example EC.2"
  sketch: |
    The mean highest bid is computed by splitting the integral over the uniform values by the
    winner. At β = (1, 4) it is 7/4, while the printed branch gives 11. For β2 ≥ 2β1 it equals
    (5/12) β2 + β1²/(3β2), for β1 ≥ 2β2 the same with the buyers exchanged, and between them it is
    (β1 + β2)/3 as printed. Differentiating the corrected formula for β2 > 2β1 gives the second
    derivatives, which the paper prints with the buyers exchanged. The example's claims on where
    E[1/bidgap] is finite, and on the two rays, are not formalized.
- label: "Lemma EC.1"
  sketch: |
    Take items uniform on the unit square, each buyer's value being one coordinate, so H is
    differentiable at every positive β. Between β = (2, 1) and β' = (1, 2) the winner changes on a
    set of items of positive measure on which ‖β' - β‖_∞ ≤ bidgap/v̄, so the first bullet
    fails as printed. Within distance less than bidgap/(2v̄) the winner at β stays the only winner
    (`bid_lt_of_dist_lt`), so every subgradient there equals `topBidGrad` at β. The second bullet
    follows from the sharper bound of 4v̄²/bidgap on the ℓ1 distance between subgradients, split
    according to whether the step is below that radius.
- label: "Section B.1 (scale invariance of LFM)"
  sketch: |
    Scaling buyer i's values by α_i and dividing β_i by α_i leaves every bid, and so prices,
    allocation, and spending, unchanged. Scaling budgets and supply is checked condition by
    condition, for the measure-space and the finite market.
- label: "Section E.1 (scale invariance of FPPE)"
  sketch: |
    Multiplying budgets and supply by α multiplies every budget condition by α and leaves bids
    unchanged. The converse applies the same map with 1/α.
- label: "Lemma EC.5"
  sketch: |
    The mean highest bid is V-Lipschitz in the sup norm and Σ b_i log β_i is Lipschitz on the
    box because b_i/β_i ≤ 2, which gives the constant 2n + V, and V + 2√n in the Euclidean norm.
    Strong convexity combines convexity of the mean highest bid with the bound (y - x)²/(2M²) ≤
    y/x - 1 - log(y/x) for x, y ≤ M = 2, applied around the convex combination.
- label: "Claim EC.1"
  sketch: |
    Both objectives are (2n + V)-Lipschitz on C (`abs_dualObjective_sub_le`), and β minimizes H
    on C. A δ-minimizer of H' on S is moved to a point of the net within ν, where it loses at
    most (2n + V)ν, the inclusion on the net applies, and moving back loses the same amount
    again (`approxMin_subset_of_net`).
- label: "Claim EC.2"
  sketch: |
    The set S is compact, so H' has a minimizer on it, which by the assumed inclusion lies
    strictly inside the sublevel set because ε < a. Convexity of H' on C then shows that a
    δ-minimizer of H' on C cannot lie outside S (`approxMin_subset_of_sublevel`).
- label: "Section 4.4 (budget-split design)"
  sketch: |
    With one buyer who values every item alike, each arm with share s has revenue s times the
    unsplit revenue, so the printed difference of arm revenues equals π REV(1) - (1 - π) REV(0):
    it is (2π - 1)/2 with no effect and half the effect at π = 1/2. Dividing each arm by its
    share recovers REV(1) - REV(0). With randomized items, `IsObservedFPPE.arm` rewrites an arm
    as a sampled market of random size, and strong consistency (`IsLimitFPPE.ae_tendsto`) along
    the arm size gives the almost sure limits of both estimators.
- label: "Theorem 2"
  sketch: |
    Without normalization the printed bound fails: one buyer with values c or 2c has a bound of
    order c while log Nash welfare misses by a constant. For a normalized market, with
    probability 1 - η/2 every average value lies in [1/2, 2], so the sample multipliers lie in
    the box, and with probability 1 - η/2 Hoeffding's inequality holds at every point of a net
    of the box with spacing 1/(√t (2n + V)). The Lipschitz bound carries this to the minimum of
    the sample dual objective, which equals log Nash welfare up to a constant, and elementary
    estimates give the printed form with constant 8.
- label: "Theorem 3"
  sketch: |
    If ε ≥ 2(2n + V) every point of the box is an ε-minimizer. Otherwise take a net of the
    sublevel set {H ≤ H* + 2ε} with spacing (ε - δ)/(4(2n + V)); strong convexity puts its
    points within distance √min(16ε/b̲, 4) of β*, so Hoeffding's inequality for the differences
    H_t(y) - H_t(β*) gives a union bound with the exponent min(1/(b̲ε), 1/ε²). Claims EC.1 and
    EC.2 extend the inclusion from the net to the sublevel set and then to the box. The
    probability is 1 - α with constant 512.
- label: "Corollary 1"
  sketch: |
    With one buyer whose value has mean one but is near zero with probability 1/2, Equation (9)
    holds at t = 1 while the sample multiplier is 10^4 half the time, so the printed claim
    fails. Theorem 3 only controls points of the box, so the repair also asks for t ≥ 2V²
    log(2n/α), which puts the sample multipliers in the box with probability 1 - α. Applying
    Theorem 3 with δ = 0 then gives H(β^γ) ≤ H(β*) + ε with probability 1 - 2α.
- label: "Corollary 2"
  sketch: |
    The counterexample of Corollary 1 also breaks the multiplier bound. On the event of the
    corrected Corollary 1, strong convexity on the box gives ||β^γ - β*|| ≤ √(8ε/b̲), and u_i =
    b_i/β_i in both markets turns this into the utility bound with the factor 4/b̲.
- label: "Section 3.3 (negative bias of NSW)"
  sketch: |
    By weak duality the observed log Nash welfare is at most H_t(β) plus Σ (b_i log b_i - b_i)
    for every positive β. Taking β = β* and integrating gives a mean of at most the population
    value. For monotonicity, the dual objective of t + 1 items at its minimizer is the average
    of the t + 1 leave-one-out objectives, each at least the leave-one-out welfare minus the
    constant.
- label: "Theorem 9"
  sketch: |
    The printed revenue rate is not uniform over markets: with one unpaced buyer, coin values,
    and odd t the error is at least 1/(2t), while the bound shrinks in the budget. The repair
    uses that the equilibrium allocation is a subgradient: strong monotonicity gives b̲ ||β^γ -
    β*|| ≤ ||sample mean of x*v - E x*v|| for every sampled equilibrium, so E||β^γ - β*||² ≤
    V²/(b̲² t) by the variance of an average. Revenue adds V times that error to the error of
    the sample mean of the price, giving 2V²(V²/b̲² + 1)/t. No smoothness, net, or normalization
    is used.
- label: "Lemma EC.4"
  sketch: |
    Hoeffding's inequality and a union bound put every average value in [1/2, 2] with
    probability 1 - η once t ≥ 2V² log(2n/η), and on that event an equilibrium exists and all
    its multipliers lie in the box. The almost sure statement uses the strong law in place of
    Hoeffding.
- label: "Theorem 1"
  sketch: |
    Almost surely the sample is typical (`IsIIDSample.ae_isTypicalSequence`: the mean highest bid
    converges at all convergent multiplier sequences). By the strong law every sample mean value
    is eventually within a factor 2 of its limit, and the equilibrium multipliers of any market
    satisfy b_i / E[v_i] ≤ β_i ≤ (Σ b)/E[v_i], so the sampled multipliers eventually lie in a
    fixed compact set of positive vectors (`exists_isCompact_ae_eventually_mem`). No normalization
    is used. Approximate minimizers of the sample dual objective in a compact set then converge to
    the unique minimizer (`tendsto_of_dualObjective_le`), and u_i = b_i/β_i gives utilities and
    log Nash welfare. For approximate equilibria, limits of approximate minimizers are approximate
    minimizers (`mem_approxMin_of_tendsto`).
- label: "Theorem EC.4"
  sketch: |
    Parts (i) and (ii) are `ae_tendsto_fisher`: eventual membership in a compact set of positive
    vectors, for any positive budgets, then convergence of approximate minimizers, and u_i =
    b_i/β_i. Part (iii) is `ae_outerLimit_approxMin`: along any sample sizes T_k and tolerances
    e_k → ε, a limit of e_k-minimizers is an ε-minimizer of H, and equals β* when ε = 0.
- label: "Theorem 8"
  sketch: |
    The route avoids epi-convergence. The subgradient bound of Theorem 9 gives b̲ ||β^γ - β*|| ≤
    ||sample mean of x*v - E x*v|| for every sampled equilibrium, and the strong law sends the
    right side to zero. Revenue converges because the mean highest bid of a typical sample
    converges at convergent multipliers.
- label: "Lemma EC.6"
  sketch: |
    H differentiable at β* means almost no item is tied there. A subgradient at β^γ, however
    ties at β^γ are split, equals the gradient at β* on every item whose gap at β* exceeds 2V
    ||β^γ - β*||, and the share of other items vanishes in probability
    (`tendstoInMeasure_nearTies`). First and second moments then follow from the law of large
    numbers. The printed proof instead assumes no ties at β^γ, which is typically false.
- label: "Theorem 4"
  sketch: |
    log Nash welfare is the minimum of the sample dual objective up to a constant. Its error
    differs from the sampling error of the price at β* by at most the product of the sampling
    error of a subgradient, which vanishes, and √t (β^γ - β*), which is bounded in probability
    (`IsLimitLFM.boundedInProbability`, obtained by rescaling values into a pacing market). The
    central limit theorem gives variance Var(p*), without smoothness.
- label: "Theorem 5"
  sketch: |
    With H C² at β*, the sample dual objective is locally quadratic and its minimizers are
    asymptotically linear with influence -𝓗^-1(μ* - E μ*)
    (`isAsymptoticallyLinear_of_minimizer`); the root-t rate comes from the rescaled pacing
    market. The multivariate central limit theorem gives the multipliers, the delta method
    applied to u_i = b_i/β_i gives the utilities, and `multiplierVar_univ` rewrites the
    covariance as 𝓗^-1 Ω 𝓗^-1. Measurability of the sampled multipliers is assumed.
- label: "Theorem 7"
  sketch: |
    The sample variance of prices at any consistent multipliers is consistent for Var(p*), because
    prices move by at most V ||β - β*||. Theorem 5 makes the equilibrium multipliers consistent,
    so the plug-in variance of the sampled equilibrium is consistent. Theorem 4, Slutsky's lemma,
    and a positive Var(p*) (`tendsto_coverage`) give limiting coverage 1 - α. With a constant
    limit price the studentized argument does not apply, so positivity is a hypothesis, which the
    paper does not state.
- label: "Theorem 10"
  sketch: |
    Unpaced buyers with leftover budget have β^γ_i = 1 with probability tending to one, because
    their sample utility converges to less than b_i. On that event the paced coordinates solve
    an unconstrained local problem with root-t rate from Theorem 9, so the quadratic expansion
    of the sample dual objective and convexity give the influence function -(𝓗_B)^+(μ* - E μ*).
    Revenue is the sample mean price at β^γ, which adds the gradient of f̄ times that expansion,
    and the central limit theorem gives both laws. The paper instead uses constrained
    M-estimation theory and stochastic equicontinuity.
- label: "Corollary 3"
  sketch: |
    A paced buyer's sample multiplier converges to β_i < 1, so it falls below 1 - ε_t eventually
    with high probability. An unpaced buyer has β^γ_i = 1 exactly with probability tending to
    one, so it is not below 1 - ε_t for any ε_t ≥ 0. A union bound over buyers finishes, for any
    ε_t ≥ 0 with ε_t → 0.
- label: "Corollary EC.1"
  sketch: |
    Utilities b_i/β_i follow from Theorem 10 by the delta method, and log Nash welfare from the
    same expansion. Leftovers are minus the gradient of the dual objective, so their expansion
    needs one for the sample subgradient at β^γ, which follows by convexity from the quadratic
    expansion (`tendstoInMeasure_subgradient`) and has influence -(I - 𝓗 (𝓗_B)^+)(μ* - E μ*).
    The leftover law assumes measurability, since tied items can be shared in several ways.
- label: "Lemma EC.23"
  sketch: |
    For an unpaced buyer with positive leftover, β^γ_i < 1 would force the sample utility
    b_i/β^γ_i to be at least b_i, while the utility converges to b_i minus the leftover. For a
    paced buyer, β^γ_i → β_i < 1, so β^γ_i < 1 and complementary slackness gives zero leftover.
- label: "Equations (22) to (25) (plug-in estimators)"
  sketch: |
    Definitions: `pacedHat` thresholds the multipliers, `hessianHat` takes second differences of
    the sample dual objective, `pinvHat` is the Moore-Penrose inverse of the projected estimate,
    and `multiplierVarHat` and `revenueVarHat` average squares of the estimated influence
    functions. `multiplierVarHat_pinvHat` rewrites the multiplier estimator as the sandwich with
    the covariance of the values won.
- label: "Lemma EC.13"
  sketch: |
    Write the second difference through the gradients of ψ_t near β_0. Stochastic equicontinuity
    replaces their increments by those of ∇φ up to η(1/√t + distance), and differentiability of
    ∇φ makes those linear with the Hessian; the step satisfies √t ε_t → ∞, so both errors are
    small after division by ε_t². The market version does not use this lemma's condition: it
    applies `tendstoInMeasure_secondDifference` to the local quadratic expansion of the sample
    dual objective at random bounded directions.
- label: "Theorem 12"
  sketch: |
    The numerical Hessian is consistent and the paced set is identified with probability tending
    to one, so the projected Hessian is eventually in the set where the projected inverse is
    continuous (`continuousAt_projInv`), which gives consistency of (P̂ 𝓗̂ P̂)^+. Both variances
    are quadratic forms in the covariance matrix of the values won, whose sample version is
    consistent by Lemma EC.6, so the continuous mapping theorem finishes. This replaces the
    paper's uniform laws over function classes.
- label: "Equation (26)"
  sketch: |
    For an estimator with a normal limit and a consistent covariance estimate supported on the
    paced coordinates, t (β^γ - β)' (Σ̂ + I - P)^-1 (β^γ - β) tends to chi-squared with k degrees
    of freedom, k the number of paced buyers (`map_quadForm_multivariateGaussian` from TauCeti),
    so the region with radius r/√t has coverage P(χ²_k ≤ r²). With every buyer paced, the printed
    radius q (the χ²_n quantile) gives P(χ²_n ≤ q²), which differs from 1 - α unless q = 1, as a
    one-buyer market shows. The repair takes r = √q with q the χ²_k quantile, and needs k ≥ 1 and Σ nonsingular on the paced buyers; the revenue
    interval is the studentized interval with σ²_REV > 0, proved for any consistent variance
    estimator and then for the paper's plug-in by Theorem 12.
- label: "Section 4.3.1 (Hessian-free estimators)"
  sketch: |
    Definitions: `unpacedPrice` is the price of an item when an unpaced buyer is a highest
    bidder and zero otherwise, `simpleRevenueVarHat` is its sample variance, and
    `simpleMultiplierVarHat` is the sandwich with Diag(β_i²/b_i) in place of the estimated
    inverse Hessian.
- label: "Theorem 13"
  sketch: |
    With E[1/bidgap] finite, Theorem EC.1 gives 𝓗 = Diag(b_i/β_i²), so (𝓗_B)^+ is diagonal on
    the paced buyers and the multiplier covariance has the closed form. The revenue influence
    function then equals the centered unpaced price almost everywhere, because a paced buyer's
    payments are exactly the budget. Consistency of the simplified estimators follows from
    identification of the paced set and the vanishing share of near ties, and does not use the
    gap condition.
- label: "Theorem 14"
  sketch: |
    The printed estimator converges to π REV*(1) - (1 - π) REV*(0), so whenever that differs
    from τ_REV, √t times the error is not bounded in probability; a one-buyer market at π = 1/2
    realizes this. For the rescaled estimator each arm is a sampled market of binomial size, its
    revenue is asymptotically linear in its own items (Theorem 10), and the random size is
    replaced by a deterministic one (`tendstoInDistribution_arms`). The two independent item
    streams give the variance σ²(1)/π + σ²(0)/(1 - π).
- label: "Equation (29)"
  sketch: |
    The printed half-width z(σ̂²(1)/π + σ̂²(0)/(1 - π)) does not shrink in t, so when the variance
    is positive the coverage tends to one around the rescaled estimator. Around the printed center
    REV^γ(1) - REV^γ(0), which converges to a biased limit, coverage tends to one or to zero
    according to whether that bias is below or above the limit half-width; in a one-buyer market
    the bias is 1/4 and the half-width z/2, so both occur. The repaired half-width
    takes the square root and divides by √t, and coverage 1 - α follows from Theorem 14 and
    consistency of the arm variances. Arm allocations need not be measurable, so the proof bounds
    the least favorable equilibrium selection on the space of item sequences and transfers it to
    the random arm size (`IsBudgetSplitSample.tendsto_prob_arm`).
- label: "Lemma EC.24"
  sketch: |
    The first part concerns one arm w, with SMO, SCS, and equilibria assumed for that arm only.
    Theorem 10 makes a measurable choice of its equilibria asymptotically linear in the number of
    items, and `tendstoInMeasure_linear_randomIndex` evaluates the expansion at the arm size,
    which is independent of the items. Moving from that size to ⌊πt⌋ uses Chebyshev's inequality
    for the difference of two partial sums (`tendstoInMeasure_mean_randomIndex`).
- label: "Lemma EC.25"
  sketch: |
    Condition on the index, which is independent of the sequence: the probability of a deviation
    at T_t is at most P(T_t < N) plus the largest probability of a deviation at any index n ≥ N.
    A binomial index exceeds every N with probability tending to one.
```

## Verification

- `pdflatex` run twice locally, without shell escape, to get the printed numbering.
- `~/data/experiment-lib/reviews/liao-kroer-inference/checks.py`: exact rational checks of
  findings 1, 5, 7, 8, 9, and part of 6, and normal quantiles for findings 2 and 3.
- `checks2.py` in the same directory: finding 11 exactly, finding 12 by quadrature, the second
  bullet of Lemma EC.1 on 100,000 random cases (largest ratio 1.75 against the stated 6), and a
  simulation of Theorems 10 and 14. That market has two buyers with independent uniform values,
  `b₁ = 0.12`, and an unpaced second buyer, so `β₁* = 0.6` and `REV* = 0.56`. With `t = 1000` and
  6,000 samples, `t Var(β₁^γ)` was 0.244 (formula 0.248) and `t Var(REV^γ)` was 0.0802 (formula
  0.0788). The variance of the price alone is 0.0557, so the correction for estimated
  multipliers is visible.
- Rederived by hand, without a machine check: Lemma 1, the duality identity for NSW,
  Theorems 1, 3, 4, 5, 7, 8, 10, 12, 13, EC.1, EC.2, and EC.4, Corollaries 3 and EC.1, Lemmas EC.4 to
  EC.6, EC.13, and EC.25, Claims EC.1 and EC.2, the closed-form Hessian, both scale invariances, and
  the negative bias of NSW.
- Cited results were not compared with their sources.
- Section 6 (experiments) was read for the formulas it uses, not checked.
- `tests/test_exact_liao_kroer_inference.py`: exact arithmetic for the formalized counterexamples,
  and small checks of the variances and intervals in findings 1 to 3.
- Two independent reviews on 2026-12-27. The re-derivation agreed with findings 1 to 13 and removed
  one unfounded suspicion about Theorems 6 and 11. The back-translation graded every tagged
  statement; its changes are in the Lean (Lemma EC.24 for one arm, composed plug-in statements,
  counterexamples with atomless supplies, and the printed Equation (29) interval).

## Upstream results used

- Mathlib: `hasFDerivAt_integral_of_dominated_loc_of_lip'` (Theorem EC.1), `StrongConvexOn`
  (Lemma EC.5), `intermediate_value_Icc` (Claim EC.2), and Fubini for Example EC.2.
- This library, from Gao and Kroer (2021): `Continuum.IsEquilibrium.isKKT`,
  `Continuum.IsKKT.isEquilibrium`, `Continuum.IsQLEquilibrium.exists_isQLKKT`,
  `Continuum.exists_isEquilibrium`, and `Continuum.exists_isQLPrimalOptimal`.
- PaperLib: `hoeffding_empiricalMean_ge_le` and `hoeffding_empiricalMean_abs_ge_le`
  (`Probability/Concentration/Hoeffding.lean`), for Theorems 2 and 3 and Lemma EC.4(i).
- TauCeti: `exists_finset_isCover_of_subset_closedBall`
  (`Analysis/Normed/Module/CoveringNumber.lean`), the net of the box `C`.
- Mathlib: `strong_law_ae_real`, `Measure.infinitePi` for the existence of infinite samples.
- TauCeti: the algebra of convergence in probability
  (`MeasureTheory/Function/ConvergenceInMeasure/InProbability.lean`).
- PaperLib: `convex_tendstoInMeasure_uniform_on_closedBall`
  (`Statistics/Estimation/QuantileRegression/ConvexArgminLimit.lean`), the convexity lemma behind the
  local expansions; `Probability/CentralLimitTheorem/PolyaSlutsky.lean` for `RandomArms.lean`.
- TauCeti: second-order Taylor expansions (`Analysis/Calculus/SecondOrderExpansion.lean`), the
  chi-squared and quadratic-form laws above, and `cdf_quantile_gaussianReal`.
- PaperLib has no sample average approximation theorem for a continuous decision set: partial,
  `measureReal_abs_saaOptimalValue_sub_gt_le` in `Probability/MonteCarlo/SampleAverage.lean` is for
  a finite set. Search log `2026-12-27-liao-kroer-inference-stage1.txt` (terms: sample average
  approximation, SAA, epsilon-optimal, approximate minimizers, sample complexity, Kleywegt,
  argminOn, covering number, epsilon-net).
