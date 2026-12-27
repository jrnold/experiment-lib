# Proof check: Liao & Kroer, "Statistical Inference and A/B Testing for First-Price Pacing Equilibria" (arXiv:2301.02276)

Lean: `ExperimentLib/Papers/LiaoKroer/` (namespace `ExperimentLib.LiaoKroer`):
`Counterexample.lean` (Lemma 5), `Witness.lean`, `Paper.lean` (the index), and `Deprecated.lean`
(old names). The finite FPPE market is in `ExperimentLib/Economics/Market/FPPE.lean`, and its
equilibrium identities, Fact 1, the Eisenberg-Gale results, scaling, and derivatives are in
`ExperimentLib/Economics/Market/EisenbergGale.lean` (namespace `ExperimentLib.Economics`). Two more
files there were moved from this folder for the long version of the paper (arXiv:2406.15522):
`Observed.lean` (Definition 3 with the supply separate, Lemma 5) and `BudgetSplit.lean` (the budget
split in a proportional market, and the one-buyer counterexamples). The aliases use only `propext`,
`Classical.choice`, and `Quot.sound`. The Python mirror is `tests/test_exact_liao_kroer.py`, added on 2026-12-21.

Provenance: moved on 2026-12-13 from the budget-splitting project's `prior-work/`
(`PriorWork/LiaoKroer.lean`, `PriorWork/Witness/LiaoKroer.lean`, `PriorWork/FPPE.lean`, written
2026-12-11). `FPPE.lean` there was copied from that project's `BudgetSplit/LogBound.lean`
(definitions and three basic lemmas only); it is the standard FPPE of Conitzer et al. (2022),
not a result of that project. Statements are unchanged.

Source: arXiv v3 (29 Jun 2023, the latest on 2026-12-13); LaTeX in
`~/data/experiment-lib/papers/2301.02276/src/`. ICML 2023 (PMLR 202). Licence: arXiv
non-exclusive distribution license 1.0 (`formalPapers := .ineligible`). Definitions, facts,
assumptions, lemmas, theorems, corollaries and remarks have separate counters numbered through
the appendix (Lemmas 1 to 20).

Read from: LaTeX source. This backfill read the LaTeX on 2026-12-21 (the files in `src/` match the
`2301.02276v3.eprint` download). The original check records where the LaTeX is but not how it read
the paper, so that is unrecorded.

## Summary

The A/B estimator of Section 4 is wrong as printed, and Theorems 4 and 5 fail with it. Each arm holds
a share of the budgets and the supply, so its revenue is that share of the market's revenue, and
`REV(1) - REV(0)` estimates `pi REV*(1) - (1 - pi) REV*(0)`. Dividing each arm by its share repairs
it. The confidence interval printed for the A/B test, the confidence region for `beta` in Theorem 3,
Lemma 1, the second display of Lemma 5, and a covariance used by Corollary 1 also have errors.

What is proved in Lean is non-asymptotic and for finitely many items. Definitions 2 and 3 match the
paper. Equations (1), (2), and (6), Fact 1, Assumption 2, and Lemma 2 are statements about the limit
market, and are proved (or defined) only for a finite one. The consistency, CLT, minimax, and variance
results (Theorems 1 to 5, Corollary 1) are not formalized.

Findings, most severe first. Details are in "Findings".

1. **Section 4, Theorem 4, and Theorem 5: the estimator is not rescaled (major; Lean for the
   estimator, by hand for the theorems).**
2. **The A/B confidence interval lacks a square root and `1/sqrt(t)` (major; by hand and in Python).**
   Recorded with Theorem 4.
3. **Theorem 3: the region for `beta` uses a chi-square quantile as a radius (moderate; by hand and
   in Python).**
4. **Lemma 5, second display: the price should be `alpha p` (minor; Lean).**
5. **Lemma 1: the printed tie set includes ties below the top bid (minor; by hand and in Python).**
6. **Corollary 1: `Omega` is called diagonal in the proof of Theorem 1 (minor; by hand and in
   Python).**
7. **Misprints (nit),** including `x` for `v` in Definition 3.
8. **Fact 1 holds without `y <= 1` (remark; Lean, finite market).**

An earlier version of this note said "No errors were found". That was wrong. It also listed the
uniqueness of `beta`, prices, revenue, and utilities as a finding; the paper states it in Section 2,
so it is only a result proved here for the finite market.

## Paper outline

Backfilled on 2026-12-21, after the Lean was written. Statements are copied from the LaTeX of
arXiv v3; where an entry needs definitions from the surrounding text, they precede the statement.
A line break is added inside some formulas so the outline checker does not read `<` and `>` as a
template placeholder.

```yaml
estimand: "limit FPPE quantities beta*, u*, REV* and NSW* of FPPE(b, v, s), and the revenue treatment effect tau_REV = REV*(1) - REV*(0)"
settings:
  limit:
    random: "nothing; the limit market is deterministic"
    fixed: "budgets b, values v, supply s on the item space Theta"
    law: "s is a probability density on Theta; E is integration against s"
    results: ["Definition 1", "Equation (1)", "Equation (2)", "Fact 1", "Assumption 1", "Lemma 1", "Equation (6)", "Assumption 2", "Lemma 2", "Lemma 3", "Lemma 4", "Lemma 5", "Lemma 6"]
  observed:
    random: "the item sequence gamma; the equilibrium identities hold for every realization"
    fixed: "b, v, the supply per item sigma, the number of items t"
    law: "items i.i.d. from s"
    results: ["Definition 2", "Definition 3", "Lemma 5", "Lemma 7", "Theorem 1", "Corollary 1", "Theorem 3"]
  local:
    random: "t items"
    fixed: "b, v, the direction g; the perturbation alpha ranges over balls of radius c/sqrt(t)"
    law: "i.i.d. from the perturbed supply s_{alpha,g}"
    results: ["Theorem 2"]
  ab:
    random: "items and each item's treatment, hence t_1 and t_0"
    fixed: "b, potential value functions v(0) and v(1), pi, the total t"
    law: "items i.i.d. from s, each treated with probability pi; t_1 is Binomial(t, pi)"
    results: ["Section 4 (budget-split design)", "Theorem 4", "Theorem 5"]
results:
  - label: "Definition 1"
    kind: "definition"
    source: "own"
    statement: |
      Following~\citet{gao2021infinite,conitzer2022pacing}, we consider a single-slot auction market with $n$ buyers and a possibly continuous set of items $\Theta$ with {an} integrating measure $\diff \theta$.
      For example, one could take $\Theta = [0,1]$ and $\diff \theta  = $ the Lebesgue measure on $[0,1]$.
      Defining first price pacing equilibrium requires the following elements.
      \begin{itemize}
          \item The \emph{budget} $b_i$ of buyer $i$. Let $b = (b_1,\dots, b_n)$.

          \item The \emph{valuation} for buyer $i$ is a function $v_i \in L^1_+$, i.e., buyer $i$ has valuation $v_i(\theta)$ (value per unit supply) of item $\theta\in \Theta$. Let $v: \Theta \to \Rn$, $v(\theta) = [v_1(\theta),\dots, v_n(\theta)]$. We assume $\vbar = \max _i \sup_\theta  v_i(\theta)< \infty $.

          \item
          The \emph{supplies} of items are given by a function  $ s \in L^\infty_+$, i.e., item $\theta\in \Theta$ has $s(\theta)$ unit of supply.
          Without loss of generality, we assume a unit total supply $\int_\Theta s \diff \theta = 1$.
          Given $g:\Theta \to \R$, we let $\E[g] = \int g(\theta)s(\theta)\diff \theta$ and $\var[g] = \E[g\sq] - (\E[g])\sq$.
      \end{itemize}
      For buyer $i$, an \emph{allocation} of items $x_i \in L^\infty_+$ gives a utility of
      $\langle v_i, sx_i \rangle $. Let $x = (x_1,\dots,x_n)$.
      The \emph{prices} of items are modeled as $p\in L^1_+$; the price of item $\theta\in \Theta$ is $p(\theta)$.

      Central to the notion of an FPPE is the \emph{pacing multiplier}, which is a scalar $\beta_i \in [0,1]$ such that buyer $i$ bids their ``paced'' value $\beta_i \cdot v_i(\theta)$ on a given item $\theta$.

      \begin{defn}[Limit FPPE]
          \label{def:limit_fppe}
          Given $(b,v,s)$,
          a limit FPPE (denoted $\FPPE(b,v,s)$) is a tuple $(\beta, p, x_1, \dots, x_n) \in [0,1]^n \times L^1_+ \times  (L^\infty_+)^n$ such that
          \begin{enumdef}[series = tobecont,itemjoin = \quad]
              \item (First-price) For all item $\theta \in \Theta$, $p(\theta) = \max_i \betai v_i(\theta)$. Moreover, $x_i(\theta) > 0$ implies $\betai \vithe =\max_k \beta_k v_k (\theta)$ for all $i$ and $\theta$.
              \label{it:def:first_price}
              \item (Supply and budget feasible)  For all $i$, $\int x_i(\theta) p(\theta) s(\theta)\diff \theta \leq b_i$. For all $\theta$, $\sumiton x_i (\theta) \leq 1$.
              \label{it:def:supply_and_budget}
              \item (Market clearing) For all $i$, $\int x_i(\theta) p(\theta) s(\theta) \diff \theta < b_i$ implies $\betai = 1$. For all $\theta$, $p(\theta)
      > 0$ implies $ \sumiton x_i(\theta) = 1$.
              \label{it:def:rev_max}
          \end{enumdef}
      \end{defn}
    inherits: []
    depends_on: []
    readings:
      - choice: "beta_i = 0 is allowed by [0,1]^n but log beta_i appears in the EG programs"
        reading: "equilibrium multipliers are positive"
        evidence: "the dual programs are posed on B = (0,1]^n"
  - label: "Equation (1)"
    kind: "definition"
    source: "own"
    statement: |
      From now on we use $(. )^*$ to denote limit FPPE quantities.
      Given an FPPE $(\betast, \pst, \xst)$, we define by
      \begin{align}
          &\deltasti \defeq b_i - \lg \pst , s\xsti \rg \; , \quad \mubarsti \defeq \lg v_i, s\xsti \rg \;,
          \notag
          \\
          &\usti \defeq \mubarsti + \deltasti = u_i(\xsti)\;.
          \label{eq:def:must}
      \end{align}
    inherits: []
    depends_on: ["Definition 1"]
    readings: []
  - label: "Equation (2)"
    kind: "result"
    source: "cited: gao2021infinite"
    statement: |
      The following equations about limit FPPE \citep{gao2021infinite} are important.
      \begin{align} \label{eq:compl_slackness}
          \usti = b_i / \betasti \; ,\quad  (\betasti-1)\deltasti = 0 \; .
      \end{align}
    inherits: []
    depends_on: ["Definition 1", "Equation (1)"]
    readings: []
  - label: "Fact 1"
    kind: "result"
    source: "cited: conitzer2022pacing, Theorem 2"
    statement: |
      \begin{fact}[Buyer's satisfaction, Theorem 2 from \citet{conitzer2022pacing}]
          Let $(\beta, p , x) \in \FPPE(b,v,s)$.
          For all $i$, it holds $x_i \in \argmax_{x} \{ u_i(x) : 0 \leq x \leq 1, \lg p,  sx \rg \leq b_i\}$
          where the utility of a buyer is
          \begin{align*}
              u_i(x_i)\defeq \lg v_i, sx_i \rg + (b_i - \lg p, sx_i \rg ) \;,
          \end{align*}
          where the first term is utility from the allocated items, the second term is the \emph{leftover budget}.
      \end{fact}
    inherits: []
    depends_on: ["Definition 1"]
    readings: []
  - label: "Definition 2"
    kind: "definition"
    source: "own"
    statement: |
      Let $\gamma = (\theta^1,\dots, \theta^t)$ be a sequence of observed items drawn from the distribution $s$ in an i.i.d.\ manner. Assume each item has the same supply of $\sigma \in \Rp$ units. Most of the time we take $\sigma = \frac1t$ to ensure total supply agrees with the limit market.

      \begin{defn}[Observed FPPE, informal]
          \label{def:observed_fppe}
          Given $(b,v,\sigma, \gamma)$, the
          observed FPPE  $\oFPPE(b,v, \sigma , \gamma)$ contains tuples
          $(\beta,p, x_1,\dots, x_n) \in [0,1]^n \times \R^t_+ \times ([0, 1]^{t})^{n}$
          such that
          the conditions in \cref{def:limit_fppe} hold with the following modifications:
          $
           \text{limit item space } \Theta \rightarrow \text{observed item set } \gamma$ and $\text{limit supply distribution $s(\cdot)$} \rightarrow \text{weighted observed item distribution } \sigma \sumtau \delta_{\thetau}(\cdot)$
          where $\delta_\theta(\cdot)$ is a point mass on $\theta$.
      \end{defn}

      Here $\xitau \in [0,1]$ is the fractional allocation of item $\thetau$ to buyer $i$.
      The mechanism of forming the observed FPPE is exactly the same as the limit FPPE in \cref{def:limit_fppe}, except now the price $p$, the supply $s$ and the allocation $x_i$ reduce to vectors in $\R^t$ as opposed to functions.

      To emphasize dependence on the item sequence $\gamma$, we use $(.)^\gamma$ to denote equilibrium quantities in $\oFPPE(b,v,t\inv, \gamma)$.
      We let $(\betagam,\pgam,\xgam)$ be an observed FPPE with $\xgam = (\xgam_1,\dots,\xgam_n)$.
      The leftover budget $\delta^\gam_i \defeq b_i- \sigma \lg \pgam, \xgami\rg$, item utility $\mubargami \defeq \sigma \lg v_i, \xgami \rg$ and total utility $\ugami \defeq \delta^\gam_i + \mubargami $ are defined similarly. Let $\deltagam, \mubargam, \ugam$ be the vectors that collect these quantities for all buyers. The observed revenue is $\REVgam \defeq \sigma \sumtau \pgam(\thetau)$, and NSW is $\NSWgam \defeq \sumiton b_i \log \ugami$.

      The observed FPPE has a similar convex program characterization. By taking $\sigma = \frac1t$ and replacing $s$ with the empirical measure $\frac1t \sumtau \delta_\thetau$ in \cref{eq:pop_deg}, it can be shown that the observed FPPE pacing multiplier solves the sample dual EG program
      \begin{align}
          \min_{\beta \in B}
           H_t(\beta) \defeq \frac1t \sumtau  F(\thetau, \beta)
           \;.
          \tag{\small S-DualEG}
          \label{eq:sample_deg}
      \end{align}
    inherits: []
    depends_on: ["Definition 1"]
    readings:
      - choice: "whether the supply per item sigma is 1/t"
        reading: "any sigma > 0 in the definition; sigma = 1/t for the equilibrium quantities and limit theorems"
        evidence: "the definition takes sigma as a parameter; Section 4 uses pi/t_1 and (1-pi)/t_0"
  - label: "Definition 3"
    kind: "definition"
    source: "own"
    statement: |
      \begin{defn}[Observed FPPE, formal]
          Given $(b,v,\sigma,\gamma)$, an observed FPPE is a tuple
          $(\beta,x_1,\dots, x_n) \in [0,1]^n \times ([0, 1]^{t})^{n}$
       such that
       \begin{itemize}
          \item (First-price) For all $\thetau$, $p_j (\thetau) = \max_i \betai v_i(\thetau)$. Moreover, $x_i(\thetau) > 0$ implies $\betai \vithe =\max_i \betai x_i (\thetau)$ for all $i$ and $\thetau$.
          \item (Supply and budget feasible)  For all $i$, $ \sigma \sumtau x_i(\thetau) p(\thetau)  \leq b_i$. For all $\thetau$, $\sumiton x_i (\thetau) \leq 1$.
          \item (Revenue maximizing and market clearing) For all $i$, $ \sigma \sumtau x_i(\thetau) p(\thetau)  < b_i$ implies $\betai = 1$. For all $\thetau$, $p(\thetau)
      > 0$ implies $ \sumiton x_i(\thetau) = 1 $.
      \end{itemize}

      \end{defn}
    inherits: []
    depends_on: ["Definition 2"]
    readings:
      - choice: "the first-price condition prints max_i beta_i x_i(theta^tau), and names the price p_j"
        reading: "x_i(theta^tau) > 0 implies beta_i v_i(theta^tau) = max_k beta_k v_k(theta^tau)"
        evidence: "misprint: Definition 1 and the last item of Lemma 7 have v, and the printed form compares a value with an allocation"
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{Assumption}[\textsf{\scriptsize{SMO}}]
          \label{as:smoothness}
      Assume the map $\beta \mapsto \E_s[\max_i \betai \vithe ]$ is $C^2$ in a neighborhood of the limit FPPE pacing multiplier $\betast$.
      \end{Assumption}
    inherits: []
    depends_on: ["Definition 1"]
    readings: []
  - label: "Lemma 1"
    kind: "result"
    source: "own"
    statement: |
      \cref{as:smoothness} implies a number of nice regularity conditions. One is that the set of items that are tied at the limit FPPE is $s$-measure zero. The set of tied items is
      $
          \Thetatie \defeq \{\theta \in \Theta: \betasti \vithe = \beta^*_k v_k(\theta)\text{ for some $i\neq k$} \} \;.
      $

      \begin{lemma}
          \label{lm:hessian_implications}
          Under \nameref{as:smoothness}, the set $\Thetatie$ is $s$-zero measure (up to a measure-zero set), and the equilibrium allocation $\xst$, the leftover budget $\deltast$ and the item utility $\mubarst$ are all unique.  Moreover, there is a neighborhood $\Ndiff$ of $\betast$ such that each pacing strategy in this neighborhood results in no tie.
          Proof in \cref{sec:fppe_properties}.
      \end{lemma}
    inherits: ["Assumption 1"]
    depends_on: ["Definition 1"]
    readings:
      - choice: "the printed tie set is any i != k with beta*_i v_i = beta*_k v_k, not only ties for the highest bid"
        reading: "ties for the highest bid: max_i beta*_i v_i(theta) is attained by two or more buyers"
        evidence: "the proof uses epsilon(theta, beta) = 0 (highest minus second highest). The printed set can have full measure under SMO (two identical buyers who always lose), so the literal statement is false (finding 5; by hand and in Python, not in Lean)"
      - choice: "items that every buyer values at 0 are tied at bid 0 and do not affect differentiability"
        reading: "ties count only on items with a positive price"
        evidence: "f(theta, .) is identically 0 on such items, so SMO allows a positive measure of them, and any allocation of them is an equilibrium"
  - label: "Equation (6)"
    kind: "result"
    source: "own"
    statement: |
      From a technical viewpoint, \nameref{as:constraint_qualification} is a stronger form of the first-order optimality condition.
      Note $\nabla H(\betast) = -\deltast$ (cf.\ \cref{sec:fppe_properties}).
      The usual first-order optimality condition is
      \begin{align}
          - \nabla H(\betast) \in \cN_B(\betast) \;,
          \label{eq:usual_foc}
      \end{align}
      where $\cN_B(\beta) = \prod_{i=1}^n J_i(\beta)$ is the normal cone with $J_i (\beta)= [0,\infty)$
      if $\betai = 1$ and $J_i (\beta)= \{0\}$ if $\betai < 1$ for $\beta \in \Rnpp$.
      Then \cref{eq:usual_foc} translates to the condition that $\betasti = 1$ implies $\deltasti \geq 0$.
    inherits: ["Assumption 1"]
    depends_on: ["Definition 1", "Equation (1)"]
    readings:
      - choice: "the gradient of H needs differentiability at beta*"
        reading: "H is differentiable at beta* and grad H(beta*) = -delta*"
        evidence: "Lemma 4 gives delta* = -grad H(beta*) under SMO"
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{Assumption}[\textsf{\scriptsize{SCS}}]
          \label{as:constraint_qualification} Strict complementary slackness holds:
           $\betasti = 1$ implies  $\delta^*_i  > 0$.
      \end{Assumption}
    inherits: []
    depends_on: ["Equation (1)"]
    readings: []
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      As mentioned previously, the difficulty of analyzing the above convex programs lies in the nonsmoothness of the sample function $F$ and that the population optimum could lie on the boundary of $B$. We define the set of constraints that are active/inactive at $\betast$ by
      \begin{align}
          I \defeq \{i : \betasti = 1\} \;,\;\;\Ic \defeq  \{ i: \betasti < 1\}\;.
      \end{align}

      In order to state our main CLT results, we define
      \begin{align}
          \label{def:Omega}
          \must(\theta) \defeq \xst(\theta)\odot v(\theta)\; , \;\;
          \cH\defeq \nabla\sq H (\betast) \;.
      \end{align}

      We let $\cP \defeq \Diag( \indi(i \in \Ic \,) )$ be an ``indicator matrix'' of buyers whose $\betasti < 1$, and define the projected Hessian
      \begin{align}
          \label{def:cHB}
          \cH_B \defeq \cP \cH \cP \;.
      \end{align}

      Define the \emph{influence functions}
      \begin{equation} \label{eq:def_inf_func}
          \begin{aligned}
          D_\beta(\theta) & \defeq - (\cH_B)^\dagger (\must(\theta) - \mubarst) ,
          \\
          D_\REV(\theta) & \defeq \pst(\theta) - \REV^* + (\mubarst) \tp D_\beta(\theta) .
          \end{aligned}
      \end{equation}

      \begin{theorem}
          \label{thm:clt}
          It holds that $\betagam \toprob \betast$ and $\REV^\gamma \toprob \REV^*$. Furthermore, if
          \nameref{as:constraint_qualification} and \nameref{as:smoothness} hold, then
          \begin{align*}
              &\sqrt{t}(\betagam - \betast) =  \invtroot \sumtau D_\beta (\thetau) + o_p(1) \; ,
              \\
              &\sqrt{t} (\REV^\gam - \REV^*) = \invtroot \sumtau D_\REV(\thetau) + o_p(1)  \;.
          \end{align*}
          Consequently, $ \sqrt{t}(\betagam - \betast )$ and $\sqrt {t} (\REV^\gamma - \REV^*) $
          are asymptotically normal with means zero and variances $\Sigma_\beta\defeq \E[D_\beta \ot ] =  (\cH_B)\pinv \var(\must) (\cH_B)\pinv$ and $\sigma^2_\REV \defeq \E[D_\REV (\theta)^2]$.
          Proof in \cref{sec:proof:thm:clt}.
      \end{theorem}
    inherits: []
    depends_on: ["Definition 1", "Definition 2", "Assumption 1", "Assumption 2"]
    readings:
      - choice: "consistency is stated before \"Furthermore\", with no assumption"
        reading: "beta^gamma and REV^gamma converge without SMO or SCS; the expansions and CLTs need both"
        evidence: "sentence structure of the theorem"
  - label: "Corollary 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{corollary}
          \label{cor:clt_u_and_nsw}
          Under the same conditions as \cref{thm:clt},
             $\sqrt{t} (\ugam - \ust) $, $\sqrt t(\deltagam - \deltast)$ and $\sqrt{t}(\NSW^\gam - \NSW^*) $
             are asymptotically normal with means zero and
      (co)variances defined in \cref{sec:full:cor:clt_u_and_nsw}.
      \end{corollary}

      \emph{Full statement of \cref{cor:clt_u_and_nsw}.}     Under the same conditions as \cref{thm:clt},
             $\sqrt{t} (\ugam - \ust) $, $\sqrt t(\deltagam - \deltast)$ and $\sqrt{t}(\NSW^\gam - \NSW^*) $
             are asymptotically normal with
      (co)variances
      $\Sigma_u \defeq\allowbreak \Diag{({b_i}/({\betasti})\sq)} \allowbreak \Sigma_\beta  \allowbreak    \Diag({b_i}/({\betasti})\sq)$,
      $\Sigma_\delta \defeq \allowbreak  (I_n - \cH(\cH_B)\pinv) \allowbreak \Omega \allowbreak (I_n - \cH(\cH_B)\pinv) \tp$, and
      $\sigma^2_\NSW \defeq\Vec(b_i/\betasti)\tp \allowbreak \Sigma_\beta \allowbreak\Vec(b_i / \betasti)$, respectively.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Theorem 1"]
    readings:
      - choice: "Omega: the proof of Theorem 1 sets cov[mu*] equal to a diagonal matrix, and the proof of this corollary sets it to cov[x* v - mubar*]"
        reading: "Omega = cov[mu*], with off-diagonal entries -mubar*_i mubar*_k"
        evidence: "the joint limit from Shapiro's theorem has the full covariance; at most one buyer wins an item, so distinct coordinates of mu* have product 0"
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      Let $g\in G_d = \{g:\Theta \to \R^d: \E[g]=0, \E[\|g\|\sq]<\infty\}$ be a direction along which we wish to perturb the supply $s$.
      Given a vector $\alpha \in \R^d $ signifying the magnitude of perturbation,
      we want to scale the original supply of item $\theta$ by  $\exp(\alpha\tp g(\theta))$ and then obtain a perturbed supply distribution by appropriate normalization.
      To do this we define the perturbed supply by
      \footnote{
          In \citet{duchi2021asymptotic} they allow more general classes of perturbations, we specialize their results for our purposes.
      }
      \begin{align}
          \label{eq:perturbed_is_roughly_expo}
          s_{\alpha,g} (\theta) \defeq C \inv [{1 + \alpha\tp g(\theta)}] s(\theta)
      \end{align}

      with a normalizing constant $C = 1 + \int \alpha\tp g(\theta) s(\theta)\diff\theta$.
      As $\alpha\to 0$, the perturbed supply $s_{\alpha,g}$ effectively approximates
      $
      s_{\alpha,g} (\theta) \propto \exp(\alpha\tp g(\theta)) s(\theta)
      .$
      \paragraph{Asymptotic local minimax optimality for $\beta$.}
      We first focus on estimation of pacing multipliers.\
      For a given perturbation ${(\alpha,g)}$, we let $\betast_{\alpha,g}$, $\pst_{\alpha,g}$ and $\REVst_{\alpha,g}$ be the limit FPPE pacing multiplier, price and revenue under supply distribution $s_{\alpha,g}$.
      Clearly $\betast = \betast_{0,g}$ for any $g$ and similarly for $\pst_{\alpha,g}$ and $\REV_{\alpha, g}$.
      More interesting is the asymptotic minimax result of revenue estimation.
      Given a symmetric quasi-convex loss $L:\R\to\R$, we define the local asymptotic risk for any procedure $\{\hat r _t : \Theta^t \to \R\}$ that aims to estimate the revenue: $\LAR_\REV ( \{\hat r_t \}) \defeq$
      \begin{align*} \hspace{-.2cm}
          \sup_{ g\in G_d, d\in \mathbb{N}}
          \lim_{c\to \infty}
          \liminf_{t \to \infty}
          \sup_{\|\alpha\|_2\leq \frac{c}{\sqrt t}}
          \E_{s_{\alpha,g} ^{\otimes t}}[L(\sqrt{t} (\hat r_t  - \REVst_{\alpha,g} ))] \;.
      \end{align*}

      \begin{theorem}[Asymptotic local minimaxity for revenue]
          \label{thm:rev_localopt}
         If \nameref{as:smoothness} and \nameref{as:constraint_qualification} hold, then
          \begin{align*}
             \inf_{ \{\hat r_t\}} \LAR_\REV ( \{\hat r_t \}) \geq \E[L(\cN(0, \sigma\sq_\REV))] \;.
          \end{align*}
      \end{theorem}
    inherits: []
    depends_on: ["Theorem 1", "Assumption 1", "Assumption 2"]
    readings: []
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |
      Given a sequence of smoothing parameters $\varepsilon_t = o(1)$, we estimate $\cP$ by
      $
          \hat \cP \defeq \Diag(\indi(\betagami < 1 - \varepsilon_t )) \;.
      $
      For the same sequence $\varepsilon_t$, we introduce a numerical difference estimator $\hat \cH$ for the Hessian matrix $\cH$, whose $(i,j)$-th entry is $  \hat{\cH}_{i j}\defeq$
      $
        [H_t(\betagam_{++})-H_t(\betagam_{+-})
           -H_t(\betagam_{-+})
          +H_t(\betagam_{--})] / 4 \varepsilon_t^2
      $
      with
      $\betagam_{\pm \pm} \defeq  \betagam \pm e_i \varepsilon_t \pm e_j \varepsilon_t$,
      and $H_t$ is defined in \cref{eq:sample_deg}. Then $\hat \cH_B = \hat \cP \hat \cH \hat \cP$ is a natural estimator of $\cH_B$.
      Also, $\xst, \pst$ will be estimated by $\xgam, \pgam$.
      Let $\xgami(\thetau) \defeq (\xgami)^\tau \in [0,1]$ be the proportion of $\thetau$ allocated to buyer $i$ and $\pgam(\thetau) \defeq (\pgam)^\tau$ be the price.

      Mirroring the definitions in \cref{eq:def_inf_func}, we  define the following influence function estimators
      \begin{align*}
          \hat D_\beta^\tau & \defeq - (\hat \cH_B)\pinv (\xgam(\thetau) \odot v(\thetau) - \mubargam) \;,
          \\
          \hat D _\REV ^\tau &\defeq \pgam (\thetau) - \REV^\gamma + (\mubargam) \tp\hat D_\beta^\tau \;.
      \end{align*}
      Given that the asymptotic variance of $\betagam$ (resp.\ $\REVgam$) is
      $\E[D_\beta\ot]$ (resp.\ $\E[D_\REV\sq]$), plug-in estimators of the (co)variance are naturally
      \begin{align}
          \hat \Sigma_\beta \defeq \frac{1}{t} \sumtau \hat D_\beta^\tau  (\hat D_\beta^\tau )\tp \; , \;\;
          \hat \sigma \sq_\REV \defeq \frac{1}{t} \sumtau (\hat D_\REV ^\tau)\sq \; .
          \label{eq:plugin variance}
      \end{align}

      For any $\alpha \in (0,1)$, the $(1-\alpha)$-confidence region/interval for $\betast$ and $\REVst$ are
      \begin{align}
         & \CR_\beta\defeq \betagam + (\chi_{n, \alpha} / \sqrt{t})\hat \Sigma_\beta^{1/2} \B \; ,\label{eq:beta CI}
          \\
         & \CI_\REV \defeq[\REVgam\pm z_{\alpha/2}  \hat \sigma_{\REV}/\sqrt t] \; .
         \label{eq:rev_variance}
      \end{align}

      \begin{theorem}
          \label{thm:variance_estimation}
          Under the conditions of \cref{thm:clt},
          let $\varepsilon_t \sqrt{t}\to \infty$ and $\varepsilon_t \downarrow 0$.
          Then $\hat \Sigma_\beta \toprob \Sigma_\beta$ and $\hat \sigma_\REV \sq \toprob \sigma_\REV \sq$.
          Consequently, for any $\alpha \in (0,1)$,
          $\P (\betast \in \CR_\beta ) \to 1-\alpha$ and $\P(\REVst \in \CI_\REV ) \to 1-\alpha$.
          Proof in \cref{sec:proof:thm:variance_estimation}.
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Theorem 1", "Definition 2"]
    readings:
      - choice: "chi_{n,alpha} is defined after the display as the (1-alpha)-th quantile of a chi-square distribution with degree n, and is used as a radius"
        reading: "as printed; the repair is the square root of the quantile, with degrees of freedom the rank of Sigma_beta"
        evidence: "the squared norm of the standardized error is what has a chi-square limit (finding 3)"
  - label: "Section 4 (budget-split design)"
    kind: "definition"
    source: "own"
    statement: |
      To model treatment application we introduce the \emph{potential value functions}
      $$ \hspace{-.2cm} v(0) \defeq (v_1(0,\cdot),\dots, v_n(0,\cdot)),\;v(1)\defeq (v_1(1,\cdot),\dots, v_n(1,\cdot)).$$
      If item $\theta$ is exposed to treatment $w \in \{0,1\}$, then its value to buyer $i$ will be $v_i(w,\theta)$. %Let $s$ is the supply distribution of items.

      Suppose we are interested in estimating the change in the auction market when treatment 1 is deployed to the entire item set $\Theta$.
      In this section we describe how to do this using A/B testing, specifically for estimating the treatment effect on revenue. %Analogous results can be readily developed for pacing multipliers using \cref{eq:beta CI}.
      We discuss other quantities like Nash social welfare in \cref{sec:abtesting_more}.
      Formally, we wish to look at the difference in revenues between the markets
      $$
          \FPPE(b, v(0), s) \text{ and }  \FPPE(b,v(1), s),
      $$
      where $\FPPE(b, v(0), s)$ is the market with treatment 1, and $\FPPE(b,v(1), s)$ is the one with treatment 0. %, both defined in \cref{def:limit_fppe}.
      The treatment effects on revenue is defined as $$\tau_{\REV} \defeq \REVst(1) - \REVst(0)\;,$$
      where $\REVst(w)$ is revenue in the equilibrium $\FPPE(b,v(w), s)$.

      We will refer to the experiment design as \emph{budget splitting with item randomization}.
      \textbf{Step 1. Budget splitting.}
          We replicate buyers by splitting their budgets and form two markets with the same set of buyers.
          For each buyer $i$ we allocate $\pi b_i$ of their budget to the market with treatment $w=1$, and the remaining budget, $(1-\pi)b_i$, to the market with treatment $w=0$.
      \textbf{Step 2. Item randomization.}
      Let $(\theta^1,\theta^2,\dots)$ be i.i.d.\ draws from the supply distribution $s$.
      For each sampled item, it is applied treatment $1$ with probability $\pi$ and treatment $0$ with probability $1-\pi$.
      The total A/B testing horizon is $t$. When the end of horizon is reached, two observed FPPEs are formed. Assume each item has a supply of $\pi/t_1$ in the 1-treated market and $(1-\pi)/t_0$ in the 0-treated market. The $1/t_1$ is the scaling required for our CLTs and the $\pi$ factor ensures the budget-supply ratio agrees with the limit market; see \cref{lm:scale_invariance_fppe} regarding scale-invariance of FPPE.

      Let $t_0$ be the number of $0$-treated items, and $t_1$ be the number of $1$-treated items. Conditional on the total number of items $t=t_1 + t_0$, the random variable $t_1$ is a binomial random variable with mean $\pi t$. Let $\gamma(0) = (\theta^{1,1},\dots, \theta^{1,t_1})$ be the set of $0$-treated items, and similarly $\gamma(1) = (\theta^{0,1},\dots, \theta^{0,t_0})$.
      The total item set $\gamma = \gamma(0) \cup \gamma(1)$.
      Compactly, the observables in the described A/B testing experiment are
      $$ \hspace{-.1cm}
      \oFPPE \big(\pi b, v(1), \tfrac{\pi}{t_1}, \gamma(1)  \big),\;
          \oFPPE \big( (1-\pi ) b,  v(0), \tfrac{1-\pi}{t_0}, \gamma(0)\big ), $$
      both defined in \cref{def:observed_fppe}.
      Let $\REVgam(w)$ denote the observed revenue in the $w$-treated market.
      The estimator of revenue treatment effect is
      $$
           \hat \tau_{\REV} \defeq \REVgam(1) - \REVgam(0).$$
    inherits: []
    depends_on: ["Definition 1", "Definition 2", "Lemma 5"]
    readings:
      - choice: "the text calls FPPE(b,v(0),s) the market with treatment 1, and v(1) the one with treatment 0"
        reading: "market w uses v(w); w = 1 is the treatment"
        evidence: "tau_REV = REV*(1) - REV*(0) and Step 1 give budget pi b_i to w = 1"
      - choice: "the text sets gamma(0) to t_1 items labelled 0-treated and gamma(1) to t_0 items labelled 1-treated"
        reading: "gamma(w) holds the t_w items given treatment w"
        evidence: "the observed markets pair v(1), pi/t_1, gamma(1) and v(0), (1-pi)/t_0, gamma(0)"
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[Revenue treatment effects CLT]
          \label{thm:clt_ab_testing}
          Suppose \nameref{as:smoothness} and \nameref{as:constraint_qualification} hold in the limit markets $\FPPE(b,v(1),s)$ and $\FPPE(b,v(0),s)$. Then
       $\sqrt{t} (\hat \tau_\REV - \tau_\REV) \tod\cN\allowbreak \big(0, \frac{ \sigma\sq_\REV(1)}{\pi} \allowbreak + \allowbreak\frac{ \sigma\sq_\REV(0)}{(1-\pi)} \big) .$
      Proof in \cref{sec:proof:thm:clt_ab_testing}.
      \end{theorem}

      Based on the theorem, an A/B testing procedure is the following.
      Compute the revenue variance as \cref{eq:plugin variance} for each market, obtaining $ \hat \sigma\sq_\REV(1)$ and $ \hat \sigma\sq_\REV(0)$, and form the confidence interval
      \begin{align}
          \hat \tau_\REV \pm z_{\alpha/2} \bigg( \frac{ \hat \sigma\sq_\REV(1)}{\pi} \allowbreak + \allowbreak\frac{ \hat \sigma\sq_\REV(0)}{(1-\pi)}  \bigg)
          \label{eq:ab_rev_ci}
      \end{align}
    inherits: []
    depends_on: ["Section 4 (budget-split design)", "Theorem 1", "Assumption 1", "Assumption 2"]
    readings:
      - choice: "what REV^gamma(w) is when the supply per item is pi/t_1 or (1-pi)/t_0"
        reading: "sigma times the sum of prices, with sigma the arm's own supply per item"
        evidence: "Section 2 defines REV^gamma as sigma sum p^gamma for a general sigma, and Section 4 calls REV^gamma(w) the observed revenue in the w-treated market"
  - label: "Theorem 5"
    kind: "result"
    source: "own"
    statement: |
      Other metrics of treatment effects could be
      (i) treatment effects on revenue: $\tau_{\REV} \defeq \REVst(1) - \REVst(0) $,
      (ii) treatment effects on Nash social welfare: $\tau_{\NSW}  \defeq \sumiton b_i \log \usti(1) -\sumiton b_i \log \usti(0)$,
      (iii) treatment effects on pacing multiplier: $\tau_{\beta} \defeq \betast (1) - \betast (0)$, and
      (vi) treatment effects on utilities: $\tau_{u} \defeq \ust (1) - \ust(0)$.
      The estimators of treatment effects are
      $
           \hat \tau_{\REV} \defeq \REVgam(1) - \REVgam(0) \;, \; $
         $ \hat \tau_{\beta} \defeq \betagam(1) - \betagam(0)\;, $
         $  \hat \tau_{ \NSW}  \defeq \NSWgam(1) - \NSWgam(0) \;, \; $ and
          $ \hat \tau_{u} \defeq \ugam(1) - \ugam (0) \; .$

      For given $(b, s)$, the (co)variances $\Sigma_\beta,\Sigma_u,\sigma\sq_\NSW, \sigma\sq_\REV$ in \cref{thm:clt} and \cref{cor:clt_u_and_nsw} are functionals of the value functions. We will use $\Sigma_\beta (w),\Sigma_u (w),\sigma\sq_\NSW (w), \sigma\sq_\REV(w)$ to represents the (co)variances in the market formed with value functions $\{v_i(w,\cdot)\}_i$.
      Each variance can be estimated the same way as in \cref{sec:inference}.
      Let $\betagam(w), \ugam(w)$, $\REVgam(w)$ and $\NSWgam(w)$ denote the observed FPPE quantities for treatment $w \in \{0,1\}$.

      \begin{theorem}[Treatment effects CLT]
      Suppose \nameref{as:smoothness} and \nameref{as:constraint_qualification} hold in the limit markets $\FPPE(b,v(1),s)$ and $\FPPE(b,v(0),s)$. Then
       $\sqrt{t} (\hat \tau_\REV - \tau_\REV) \tod\cN\allowbreak \big(0, \frac{ \sigma\sq_\REV(1)}{\pi} \allowbreak + \allowbreak\frac{ \sigma\sq_\REV(0)}{(1-\pi)} \big) $,
       $\sqrt{t} (\hat \tau_{\NSW} - \tau_{\NSW}) \tod \cN\allowbreak \big(0, \frac{ \sigma\sq_\NSW(1)}{\pi} \allowbreak + \allowbreak\frac{ \sigma\sq_\NSW(0)}{(1-\pi)}\big)$,
       $\sqrt{t} (\hat \tau_\beta - \tau_\beta) \tod \cN \big(0, \frac{1}{\pi} \Sigma_{\beta}(1) + \frac{1}{(1-\pi)} \Sigma_{\beta}(0)\big)$, and
       $\sqrt{t} (\hat \tau_u - \tau_u) \tod \cN\big(0, \frac{1}{\pi} \Sigma_{u}(1) + \frac{1}{(1-\pi)} \Sigma_{u}(0)\big)$.
      Proof in \cref{sec:proof:thm:clt_ab_testing}.
      \end{theorem}
    inherits: []
    depends_on: ["Section 4 (budget-split design)", "Theorem 1", "Corollary 1", "Assumption 1", "Assumption 2"]
    readings: []
  - label: "Lemma 2"
    kind: "result"
    source: "cited: gao2021infinite"
    statement: |
      A limit FPPE allocation $x$ and the limit FPPE pacing multiplier $\beta$ can be recovered through the convex programs, the population primal EG
      \begin{align*}
          \label{eq:pop_eg}
          \max_{x \in L^\infty_+(\Theta), u, \delta \geq 0} \,
          \sumiton( b_i \log  (u_i) - \delta_i)
          \tag{\small{P-EG}}
          \\ \text{s.t. }     u_i   \leq  \langle v_i, s {x}_{i} \rangle + \delta_i
          , \,
          \sumiton {x}_{i}(\theta) \leq 1%\;\; \forall \tau \in [t]
          \notag
      \end{align*}
      and the population dual EG
      \begin{align*}
          \min_{0 < \betai \leq 1, i\in[n]}
           H(\beta)= \E[F(\theta, \beta)] = \E[ f(\beta,\theta) ] + \Psi(\theta)
          \tag{\small P-DualEG}
      \end{align*}

      where $F (\theta, \beta) = f(\beta,\theta) + \Psi(\theta)$, $f(\theta,\beta) = \max_{i\in[n]} \beta_i v_i(\theta) $ and $\Psi(\beta) = -  \sumiton b_i \log \beta_i $.

      \begin{lemma}[FPPE $\Leftrightarrow$ EG]
         The limit FPPE $\betast$ is the unique solution to \cref{eq:pop_deg}, and any limit FPPE $(\xst, \ust, \deltast)$ belongs to the set of optimal solutions to \cref{eq:pop_eg} \citep{gao2021infinite}.
      \end{lemma}
    inherits: []
    depends_on: ["Definition 1"]
    readings: []
  - label: "Lemma 3"
    kind: "result"
    source: "cited: gao2021infinite, Theorem 10"
    statement: |
      \begin{lemma}[First-order conditions of limit FPPE, Theorem 10 from \citet{gao2021infinite}]
          \label{lm:first_order_limit_FPPE}
          Given $(b,v,s)$, the limit FPPE satisfies the following.
      \begin{itemize}
          \item $\usti = b_i / \betasti$ all $i$.
          \item $\betasti \vithe \leq \pst(\theta)$ all $i,\theta$.
          \item $\xsti(\theta), \deltasti , \betasti, \pst(\theta) \geq 0$ all $i,\theta$.
          \item $\pst(\theta) > 0 \implies \sumiton \xsti(\theta) = 1$ all $\theta$.
          \item $\deltasti > 0 \implies \betasti = 1$ all $i$.
          \item $\xsti(\theta)> 0 \implies \betasti = \pst(\theta) / \vithe$ all $i,\theta$.
      \end{itemize}
      \end{lemma}
    inherits: []
    depends_on: ["Definition 1"]
    readings: []
  - label: "Lemma 4"
    kind: "result"
    source: "cited: gao2021infinite"
    statement: |
      \begin{lemma}[From EG to FPPE]
          \label{lm:from_eg_to_fppe}
          Recall the definition of $H$ in \cref{eq:pop_deg}. Under \nameref{as:smoothness}
      \begin{align*}
      & \deltast = - \nabla H(\betast),
      \\
      & \pst(\theta) = f(\theta,\betast),
      \\
      & \must (\theta) = \xst(\theta)\odot v(\theta) = \nabla_\beta f (\theta, \betast)  ,
      \\
      & \mubarst = \E[\nabla f(\theta,\betast)] = \nabla \fbar (\betast) ,
      \\
      & \REVst= \fbar(\betast), \text{ and}
      \\
      & \NSWst = \Psi(\betast) + \sumiton b_i\log b_i.
      \end{align*}
      \end{lemma}
    inherits: ["Assumption 1"]
    depends_on: ["Lemma 2", "Lemma 3"]
    readings: []
  - label: "Lemma 5"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}[Scale-invariance]\label{lm:scale_invariance_fppe}
      Scaling the budget and values at the same time does not change the market equilibrium.
      Scaling the value and the supply inversely does not change the market equilibrium.
      That is, given a positive scalar $\alpha$, if $(x,\beta,p) \in \FPPE(b,v,s)$, then
      \begin{align*}
          &   (x,\beta,  \alpha p) \in \FPPE(\alpha b, \alpha v,s)\;,
          \\
          &   (x, \beta, p ) \in \FPPE(b, \alpha v, \tfrac1\alpha s) \;.
      \end{align*}

      Similarly, for a given observed FPPE $\oFPPE(b,v,\sigma, \gamma)$ defined in \cref{def:observed_fppe}, and any positive scalar $\alpha$, if $    (x,\beta, p) \in \oFPPE (b, v, \sigma, \gamma)$, then
      \begin{align}
          (x,\beta, \alpha p) \in \oFPPE (\alpha b, \alpha v, \sigma, \gamma),
          \\
          (x,\beta , p) \in \oFPPE(  b, \alpha v, \tfrac1\alpha \sigma, \gamma)
      \end{align}
      \end{lemma}
    inherits: []
    depends_on: ["Definition 1", "Definition 2"]
    readings:
      - choice: "the second display of each pair keeps the price p after scaling values by alpha and supply by 1/alpha"
        reading: "the price becomes alpha p: (x, beta, alpha p) is in FPPE(b, alpha v, s/alpha), and likewise observed"
        evidence: "Definition 1 sets p = max_i beta_i v_i, so p as printed fails unless alpha = 1 or p = 0"
  - label: "Lemma 6"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma} \label{lm:p_equal_muHinvmu}
          Let $(\xst, \betast, \pst) = \FPPE(b,v,s)$. Assume \nameref{as:smoothness} holds.
          Then $ \betasti < 1$ for all $i$ implies $\pst (\theta) = (\mubarst) \tp \cH \inv \must(\theta)$.
      \end{lemma}
    inherits: ["Assumption 1"]
    depends_on: ["Lemma 3"]
    readings: []
  - label: "Lemma 7"
    kind: "result"
    source: "cited: conitzer2022pacing Sec. 5 and gao2021infinite"
    statement: |
      \begin{lemma}[First-order conditions of observed FPPE, from EG to FPPE]
          Given $ (b,v,\gamma)$, the observed FPPE $\oFPPE(b, v, \tfrac1t, \gamma)$ satisfies the following.
          \begin{itemize}
              \item $\ugami = b_i / \betagami$ all $i$.
              \item $\betagami \vithe \leq \pgam(\thetau)$ all $i,\thetau$.
              \item $\xgami(\thetau), \deltagami , \betagami, \pgam(\thetau) \geq 0$ all $i,\thetau$.
              \item $\pgam(\thetau) > 0 \implies \sumiton \xgami(\thetau) = 1 $ all $\thetau$.
              \item $\deltagami > 0 \implies \betagami = 1$ all $i$.
              \item $\xgami(\thetau)> 0 \implies \betagami = \pgam(\thetau) / v_i(\thetau)$ all $i,\thetau$.
          \end{itemize}

          Moreover, recall the definition of $H_t$ in \cref{eq:sample_deg}. Then
          \begin{align*}
          &  \delta^\gam \in - \partial H_t(\betagam) , \mubargam \in \partial \bigg(\frac1t \sumtau f(\thetau,\betagam)\bigg), \pgam(\thetau) = f(\thetau,\betagam) ,
          \\
          & \mugam
          (\thetau) =  \xgam(\thetau)\odot v(\thetau) \in \partial_\beta f (\thetau, \betagam)
          \\
          & \REVgam= \frac1t \sumtau f(\thetau,\betagam), \NSWgam = \Psi(\betagam) + \sumiton b_i\log b_i.
          \end{align*}
      \end{lemma}
    inherits: []
    depends_on: ["Definition 2", "Definition 3"]
    readings: []
symbols:
  - name: "\\betast, \\betagam"
    meaning: "limit and observed pacing multipliers; a superscript * is the limit market, gamma the observed one"
  - name: "\\mubarst, \\deltast, \\ust"
    meaning: "item utility, leftover budget, and total utility (Equation (1))"
  - name: "\\must(\\theta)"
    meaning: "x*(theta) times v(theta) elementwise, the per-item utility vector; distinct from its mean mubar*"
  - name: "\\sigma"
    meaning: "supply per observed item in oFPPE(b,v,sigma,gamma); sigma^2_REV and sigma^2_NSW are variances"
  - name: "\\pi"
    meaning: "treatment probability and budget share in Section 4"
  - name: "\\defeq, \\tp, \\pinv, \\toprob, \\tod"
    meaning: "defined as, transpose, pseudo-inverse, convergence in probability and in distribution"
```

## Findings

### 1. Section 4, Theorem 4, and Theorem 5: the estimator is not rescaled (major)

Section 2 defines observed revenue as `REV^gamma = sigma sum_tau p^gamma(theta^tau)`. In the arm
`oFPPE(pi b, v(1), pi/t_1, gamma(1))` the supply per item is `pi/t_1`. That market has the same
multipliers and unit prices as `oFPPE(b, v(1), 1/t_1, gamma(1))`, and `pi` times its revenue. So
`REV^gamma(1) - REV^gamma(0)` converges to `pi REV*(1) - (1 - pi) REV*(0)`, not to
`tau_REV = REV*(1) - REV*(0)`.

Witness: one buyer who values every item at 1, with budget 1/2, in both arms. The limit market has
`beta* = 1/2`, SMO holds because `E[max_i beta_i v_i] = beta`, and SCS holds because no buyer is
unpaced. For every `t_1, t_0 >= 1` the arms' revenues are `pi/2` and `(1 - pi)/2`, so the estimator is
`(2 pi - 1)/2`, while the effect and the limiting variance are 0. At `pi = 1/2` the estimator is half
of a nonzero effect: with value 1 if treated and 1/4 if not, it is 1/8 and the effect is 1/4.

The proof of Theorem 4 notes that `beta` does not change when budget and supply are scaled together,
and then says "repeat the same argument" for revenue, which does change. In Theorem 5 the same failure
hits utilities (`u^gamma(1)` converges to `pi u*(1)`) and Nash social welfare: with the weights `b` as
printed it is off by `log(pi/(1 - pi)) sum_i b_i`, which is 0 only at `pi = 1/2`. The part for `beta` is
unaffected.

Repair: `REV^gamma(1)/pi - REV^gamma(0)/(1 - pi)`, and likewise for utilities. The printed limiting
variance `sigma^2(1)/pi + sigma^2(0)/(1 - pi)` is the right one for the repaired estimator (by hand).

Checked: `printedEstimator_ne_effect` and `printedEstimator_ne_effect_half` prove the arms' revenues
for the paper's own markets and any numbers of items. `budgetSplit_estimator_eq_global` proves that the
rescaled estimator is exact in a proportional market, a deterministic identity that says nothing about
sampled arms. That Theorems 4 and 5 fail in the limit follows by hand. The severity is major because a
platform that uses the printed estimator with `pi` other than 1/2 reports an effect when there is none.

### 2. The confidence interval after Theorem 4 (major; by hand and in Python)

The interval, printed in Section 4 and in Algorithm 1, is
`tau_hat ± z (sigma^2(1)/pi + sigma^2(0)/(1 - pi))`. Theorem 4's own limit needs
`z sqrt((sigma^2(1)/pi + sigma^2(0)/(1 - pi))/t)`. The printed width does not shrink, so with a
consistent estimator and a positive variance its coverage tends to 1. The label is Theorem 4.

### 3. Theorem 3: the confidence region for `beta` (moderate; by hand and in Python)

`CR_beta` is an ellipsoid of radius `chi_{n,alpha}/sqrt(t)`, where the paper defines `chi_{n,alpha}` as
the `1 - alpha` quantile of a chi-square distribution with `n` degrees of freedom. The radius should be
the square root of that quantile, and the degrees of freedom the rank of `Sigma_beta`, the number of
paced buyers. Witness: one paced buyer with random values and `alpha = 0.1`. The region covers when
`|Z| <= 2.706`, which has probability 0.993, not 0.9. Consistency of the variance estimators and the
form of the revenue interval are not affected.

When every buyer is paced, `sigma_REV = 0` and observed revenue equals `REV*` with probability tending
to 1, so the revenue interval covers with probability tending to 1, not `1 - alpha`. This is a
degenerate case (remark).

### 4. Lemma 5: the price in the second display (minor; Lean)

Scaling values by `alpha` and supply by `1/alpha` multiplies unit prices by `alpha`, because
Definition 1 sets `p = max_i beta_i v_i`. Both the limit and the observed display print `p`. Witness:
one item, value 1, budget 2, `alpha = 2`: the price is 2, not 1 (`lemma5_printed_price_fails`; the
general failure is `not_isObservedFPPE_scale_value_supply_printed`). The corrected display is
`isObservedFPPE_scale_value_supply`, for the observed market. The correction for the limit market is
the same by hand and is not in Lean. Spends are unchanged, so nothing downstream breaks. The severity
is minor for that reason. The slip was hidden before because `IsFPPE` folds supply into values.

### 5. Lemma 1: the tie set (minor; by hand and in Python)

The tie set is printed as the items with `beta*_i v_i = beta*_k v_k` for some `i != k`, which includes
ties between losers. Witness: values `(1, 1/4, 1/4)` on every item, `b_1 = 1/2`, and `b_2, b_3 > 0`.
Then `beta* = (1/2, 1, 1)`, buyer 1 wins every item, `E[max_i beta_i v_i] = beta_1` near `beta*` so SMO
holds, and buyers 2 and 3 tie on every item. The proof uses ties for the top bid only, which is what
the lemma should say.

Even so, items that every buyer values at 0 need excluding (remark). They are tied at 0, they do not
affect SMO, and any allocation of them is an equilibrium, so `x*` is not unique on them. `delta*` and
`mubar*` stay unique.

### 6. Corollary 1: the covariance `Omega` (minor; by hand and in Python)

The proof of Theorem 1 writes `Omega = cov[mu*] = Diag(var[x*_i v_i])`. At most one buyer wins an item,
so the off-diagonal entries are `-mubar*_i mubar*_k`, which are not 0. Witness: two buyers who each win
half of the items at value 1 have covariance -1/4. `Sigma_delta` in Corollary 1 is right with the full
covariance, which is how that corollary's own proof later defines `Omega`, and wrong with the
diagonal one. The statement of Theorem 1 uses `var(mu*)` and is not affected.

### 7. Misprints (nit)

- Definition 3: the first-price condition prints `max_i beta_i x_i(theta^tau)` for
  `max_i beta_i v_i(theta^tau)`, and names the price `p_j`.
- Section 4 calls `FPPE(b, v(0), s)` the market with treatment 1, and swaps the labels of `gamma(0)` and
  `gamma(1)`.
- The proof of Theorem 4 prints `1/sqrt(floor(pi t))` where `1/floor(pi t)` is needed.
- The appendix on other estimands writes the dual program as a maximum. The programs of Lemma 2 print
  `Psi(theta)` for `Psi(beta)`. The proof of Lemma 6 prints `grad fbar` for `fbar` on the left of
  Euler's identity.

### 8. Fact 1 without the unit bound (remark; Lean, finite market)

Each buyer's FPPE allocation maximizes its quasi-linear utility over all nonnegative affordable
bundles, not only those with `y <= 1` (`buyer_satisfaction`). A bundle that costs `S <= b_i` is worth at
most `S/beta_i + b_i - S <= b_i/beta_i`.

## Changed verdicts

All changes are dated 2026-12-21 and come from the re-derivation and back-translation reviews. The
finite-market rows change because the paper states the result for the limit market.

| Label | Old | New | Reason |
|---|---|---|---|
| Equation (1) | asStated | partialProof | Defined for the limit market; finite only in Lean |
| Equation (2) | asStated | partialProof | Same |
| Fact 1 | asStated, remark | partialProof, remark | Same |
| Assumption 2 | asStated | partialProof | Same |
| Equation (6) | asStated | partialProof | Same, and the normal-cone form is not stated |
| Definition 3 | asStated | asStated, nit | Misprinted first-price condition |
| Lemma 5 | asStated | corrected, minor | Finding 4 |
| Section 4 (budget-split design) | asStated | corrected, major | Finding 1 |
| Lemma 1 | not formalized | not formalized, minor | Finding 5 |
| Corollary 1 | not formalized | not formalized, minor | Finding 6 |
| Theorem 3 | not formalized | not formalized, moderate | Finding 3 |
| Theorem 4 | not formalized | not formalized, major | Findings 1 and 2 |
| Theorem 5 | not formalized | not formalized, major | Finding 1 |

Lemma 2 and Lemma 7 stay partialProof.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Equations (1), (2), and (6), Fact 1, Assumption 2, Lemmas 2 and 5 | finitely many items | sums in place of integrals over the item space | a restriction for the limit-market statements; implied by the setting for the observed market |
| Definitions 2 and 3 (`IsFPPE`) | `beta_i > 0` | `log beta_i` and `b_i/beta_i` | implied by `b_i > 0` (`IsObservedFPPE.beta_pos`) |
| Definition 3 (`isObservedFPPE_iff`) | `sigma > 0`, `b_i > 0` | dividing by the supply; `beta_i > 0` | implied by the setting |
| Lemma 2, Lemma 7, Section 4 | `v >= 0` | prices are nonnegative | stated in the paper (`v_i` in `L^1_+`) |
| Lemma 2 (unique minimizer and uniqueness), Section 4 | `b_i > 0` | strict convexity in every coordinate | implied by the setting; `egObjective_le` needs only `b_i >= 0` |
| Lemma 2, Section 4 | an FPPE exists | the statements are about a given FPPE | existence is cited by the paper and is not proved here |
| Lemma 7 (gradient) | `NoTies` | `H` is not differentiable at a tie | added; the paper states subgradient inclusions instead |
| Section 4 (`budget_split`) | each arm holds every item at an exact share | makes the identity exact | not the paper's design, whose arms are random samples; said in the finding |

## What is formalized

The market has buyers `ι` and items `J`. `IsFPPE v b β x` folds each item's supply weight into the
values; `IsObservedFPPE b v σ β p x` keeps the supply and the price, and `isObservedFPPE_iff` shows
that the two agree.

- In `Economics/Market/EisenbergGale.lean`, for a finite market: Equations (1) and (2) (`utility`,
  `utility_eq_div`, `sub_one_mul_leftover`); revenue identities; Fact 1 (`buyer_satisfaction`); SCS;
  Equation (6) in its translated form (`first_order_condition`); Lemma 2's dual program
  (`egObjective_le`, `egObjective_sub_ge`, `egObjective_lt`, `beta_unique`); the first display of
  Lemma 5 with supply folded (`isFPPE_scale_iff`); and, without ties, the gradient of Lemma 7
  (`partialDeriv_egObjective`). The Hessian (`hasDerivAt_partialDeriv_egObjective`) is a side result:
  Lemma 7 states none.
- In `Economics/Market/Observed.lean`: Definition 3 and both displays of Lemma 5, the second corrected.
- In `Counterexample.lean`: the counterexample to Lemma 5.
- In `Economics/Market/BudgetSplit.lean`: the rescaled and the printed estimator in a proportional
  market, and the counterexamples to the Section 4 estimator.

## What is not formalized, and why

- Theorems 1 to 5 and Corollary 1: asymptotic results for i.i.d. items. Theorems 4 and 5 are false as
  printed. Theorem 3's region for `beta` is miscalibrated.
- Definition 1, Assumption 1, and Lemmas 1, 3, 4, and 6: the limit market over a general item space.
  PaperLib has this market (see "Upstream search"), so limit versions of Equation (6) and of the dual
  part of Lemma 2 look within reach; this was not tried.
- The primal program in Lemma 2 and FPPE existence (Conitzer et al.).
- The subgradient inclusions and the Nash social welfare identity of Lemma 7.
- Lemmas 8 to 20, the technical lemmas behind Theorems 1 to 5.

## Upstream search

Logs from the re-derivation review, in `~/data/experiment-lib/logs/upstream-search/`:
`2026-12-21-liao-kroer-rederiv.txt` and `2026-12-21-liao-kroer-rederiv2.txt`. An earlier version of this
note said that PaperLib has no pacing material and that no M-estimation or empirical-process library
exists upstream. Both claims were wrong. Paths are in PaperLib unless noted.

| Ingredient | Verdict | Declarations |
|---|---|---|
| Pacing equilibrium, limit and finite | present | `Optimization/GameTheory/PacingEquilibrium/Basic.lean`: `GameTheory.IsLimitFPPE`, `IsFiniteFPPE`, `IsLimitFPPE.leftover_eq_zero_of_lt_one`, `.leftover_nonneg`, `.egDualObj_le`, `.egDualObj_lt`, `.eq_of_isLimitFPPE_of_budget_pos`, `.scale_budget_supply`, `IsFiniteFPPE.toLimit` |
| Buyer satisfaction (Fact 1), value scaling (Lemma 5) | partial | the same module has neither: it scales budget and supply together, and shows that rescaling a single buyer's values breaks the equilibrium (`not_exists_isFiniteFPPE_scale_valuations_witness`) |
| Eisenberg-Gale program for linear Fisher markets | present | `Optimization/GameTheory/FisherMarket/Basic.lean`; cslib-frontier `GameTheory/Market/EisenbergGale.lean` |
| CLT for a convex M-estimator | partial | `Statistics/Asymptotic/ConvexArgmin.lean`, `tendstoInDistribution_of_convexOn_quad_approx`: unconstrained, so it lacks the constraint `beta <= 1` |
| M- and Z-estimators | partial | `Statistics/Asymptotic/MEstimator.lean`, `ZEstimatorLipschitz.lean`; `vendor/Causalean/Stat/MEstimation/`; none handles a parameter on the boundary |
| Constrained M-estimation CLT (Shapiro 1989, Duchi and Ruan) | absent | terms `Shapiro`, `constrained.*(estimator\|M-)`; the hits are unrelated |
| Donsker classes, VC-subgraph bounds, equicontinuity | partial | `Probability/EmpiricalProcess/{VCSubgraphMaximal,EmpProcessDonsker,DonskerPermanence}.lean`, `Statistics/Asymptotic/StochasticEquicontinuity.lean`; not checked for the paper's class of winner indicators |
| Delta method | present | `Statistics/Asymptotic/DeltaMethod.lean` |
| Local asymptotic minimax bound | partial | `Statistics/Asymptotic/HajekConvolution/LocalMinimax.lean`, `localAsymptoticMinimax_bowlShaped`: for a locally asymptotically normal experiment, without the constrained perturbation step |
| Consistency of a numerical-difference Hessian | absent | term `numerical (difference\|derivative\|Hessian)`, no match |

The local `IsFPPE` duplicates `GameTheory.IsFiniteFPPE`, as `docs/notes/upstream-map.md` records, and so
does `IsObservedFPPE`. They are kept because the PaperLib module is not in this repo's build cache,
the other pacing papers here use the local form, and Lemma 5 needs value scaling, which PaperLib
does not have.

## Statement grades

The back-translations come from the review of 2026-12-21, which read only the Lean. The entries for
`def_3_observed`, `def_3_iff`, `lemma_2_unique_min`, `lemma_5_budget_value`, `lemma_5_value_supply`,
`lemma_5_counterexample`, `budget_split_printed`, `budget_split_counterexample`, and
`budget_split_counterexample_half` were written from the Lean by the agent that applied the
corrections. A second reviewer then read them, and `budget_split`, from the Lean and agreed with
every grade (`~/data/experiment-lib/logs/jrn-714/batch-1/new-statement-grades.md`). `budget_split` was graded drift under its
old `asStated` tag; its statement is unchanged, and it is now graded as the repair of finding 1.
`lemma_5_value_supply` is graded as the repair of finding 4 for the observed market.

```yaml
- alias: eq_1
  label: "Equation (1)"
  grade: weaker
  back_translation: |
    Definition in a finite market (finite nonempty buyers I, finite item set J, supply weights folded into the values v),
    for arbitrary real v, b, beta, x: u_i = mu_i + delta_i, with mu_i = sum_j x_ij v_ij and
    delta_i = b_i - sum_j x_ij max_k beta_k v_kj. No continuum of items.
- alias: eq_2_utility
  label: "Equation (2)"
  grade: weaker
  back_translation: |
    In a finite market (finite nonempty buyers I, finite item set J, supply weights folded into the values v),
    if (beta, x) is an FPPE of (v, b), then u_i = b_i / beta_i for every buyer i (beta_i > 0 by
    the definition).
- alias: eq_2_slackness
  label: "Equation (2)"
  grade: weaker
  back_translation: |
    In a finite market (finite nonempty buyers I, finite item set J, supply weights folded into the values v),
    if (beta, x) is an FPPE of (v, b), then (beta_i - 1) delta_i = 0 for every buyer i.
- alias: fact_1
  label: "Fact 1"
  grade: weaker
  back_translation: |
    In a finite market (finite nonempty buyers I, finite item set J, supply weights folded into the values v),
    if (beta, x) is an FPPE of (v, b) with prices p_j = max_k beta_k v_kj, then for every buyer i:
    0 <= x_ij <= 1, sum_j x_ij p_j <= b_i, the quasi-linear utility of x_i equals u_i, and x_i
    maximizes sum_j y_j v_ij + (b_i - sum_j y_j p_j) over all y >= 0 with sum_j y_j p_j <= b_i
    (no bound y <= 1).
- alias: def_2
  label: "Definition 2"
  grade: regularity
  back_translation: |
    (beta, x) is an FPPE of (v, b) in a finite market
    (finite nonempty buyers I, finite item set J, supply weights folded into the values v) iff beta_i is in (0, 1]; x >= 0; sum_i x_ij <= 1;
    x_ij > 0 implies beta_i v_ij = p_j,
    where p_j = max_k beta_k v_kj; p_j > 0 implies sum_i x_ij = 1; sum_j x_ij p_j <= b_i; and
    beta_i < 1 implies sum_j x_ij p_j = b_i. Signs of v and b are not part of the definition.
    beta_i > 0 is required where the paper writes [0, 1] (implied when b_i > 0). The same Lean
    object serves Definitions 2 and 3.
- alias: def_3
  label: "Definition 3"
  grade: regularity
  back_translation: |
    (beta, x) is an FPPE of (v, b) in a finite market
    (finite nonempty buyers I, finite item set J, supply weights folded into the values v) iff beta_i is in (0, 1]; x >= 0; sum_i x_ij <= 1;
    x_ij > 0 implies beta_i v_ij = p_j,
    where p_j = max_k beta_k v_kj; p_j > 0 implies sum_i x_ij = 1; sum_j x_ij p_j <= b_i; and
    beta_i < 1 implies sum_j x_ij p_j = b_i. Signs of v and b are not part of the definition.
    beta_i > 0 is required where the paper writes [0, 1] (implied when b_i > 0). The same Lean
    object serves Definitions 2 and 3.
- alias: def_3_observed
  label: "Definition 3"
  grade: matched
  back_translation: |
    For finitely many buyers (at least one) and items, budgets b, values v (per unit of supply),
    supply sigma per item, multipliers beta, prices p, and allocation x: beta_i is in [0, 1];
    x_ij is in [0, 1]; p_j = max_k beta_k v_kj; x_ij > 0 implies beta_i v_ij = max_k beta_k v_kj;
    sigma sum_j x_ij p_j <= b_i; sum_i x_ij <= 1; sigma sum_j x_ij p_j < b_i implies beta_i = 1; and
    p_j > 0 implies sum_i x_ij = 1. Signs of b, v, and sigma are not part of the definition. The
    first-price condition has v where the paper misprints x.
- alias: def_3_iff
  label: "Definition 3"
  grade: side result
  back_translation: |
    If sigma > 0 and every b_i > 0, then (beta, p, x) satisfies Definition 3 for (b, v, sigma) iff
    (beta, x) is an FPPE of values sigma v and budgets b in the folded sense of def_3, and
    p_j = max_k beta_k v_kj for every item j.
- alias: assumption_2
  label: "Assumption 2"
  grade: weaker
  back_translation: |
    Property SCS(v, b, beta, x) in a finite market
    (finite nonempty buyers I, finite item set J, supply weights folded into the values v): every buyer with beta_i = 1 has delta_i = b_i - sum_j x_ij p_j > 0.
- alias: eq_6
  label: "Equation (6)"
  grade: weaker
  back_translation: |
    In a finite market (finite nonempty buyers I, finite item set J, supply weights folded into the values v),
    if (beta, x) is an FPPE of (v, b), then for every i, beta_i < 1 implies delta_i = 0 and
    beta_i = 1 implies delta_i >= 0. The statement does not mention H, its gradient, or the
    normal cone of (0, 1]^I.
- alias: lemma_2
  label: "Lemma 2"
  grade: weaker
  back_translation: |
    In a finite market (finite nonempty buyers I, finite item set J, supply weights folded into the values v),
    with v >= 0, b >= 0 and (beta, x) an FPPE: H(beta) <= H(beta') for every beta' in (0, 1]^I,
    where H(beta) = sum_j max_i beta_i v_ij - sum_i b_i log beta_i. Nothing about the primal
    program.
- alias: lemma_2_margin
  label: "Lemma 2"
  grade: weaker
  back_translation: |
    In a finite market (finite nonempty buyers I, finite item set J, supply weights folded into the values v),
    with v >= 0 and (beta, x) an FPPE: for every beta' in (0, 1]^I, with r_i = beta'_i / beta_i,
    sum_i b_i (r_i - 1 - log r_i) <= H(beta') - H(beta).
- alias: lemma_2_unique_min
  label: "Lemma 2"
  grade: weaker
  back_translation: |
    In a finite market (finite nonempty buyers I, finite item set J, supply weights folded into the values v),
    with v >= 0, b > 0, and (beta, x) an FPPE: H(beta) < H(beta') for every beta' in (0, 1]^I other
    than beta, where H(beta) = sum_j max_i beta_i v_ij - sum_i b_i log beta_i. Existence of an FPPE
    is assumed.
- alias: lemma_2_unique
  label: "Lemma 2"
  grade: weaker
  back_translation: |
    In a finite market (finite nonempty buyers I, finite item set J, supply weights folded into the values v),
    with v >= 0 and b > 0, two FPPEs of (v, b) have the same multipliers. This is uniqueness
    among FPPEs, not uniqueness of the minimizer of H.
- alias: lemma_2_utility_unique
  label: "Lemma 2"
  grade: side result
  back_translation: |
    In a finite market (finite nonempty buyers I, finite item set J, supply weights folded into the values v),
    with v >= 0 and b > 0, two FPPEs of (v, b) give every buyer the same total utility u_i
    (allocations may differ).
- alias: lemma_5_counterexample
  label: "Lemma 5"
  grade: counterexample
  back_translation: |
    One buyer with budget 2, one item of value 1 and supply 1: beta = 1, p = 1, x = 1 is an observed
    FPPE. With value 2 and supply 1/2, (beta, p, x) = (1, 1, 1) is not an observed FPPE, and
    (1, 2, 1) is.
- alias: lemma_5_value_supply
  label: "Lemma 5"
  grade: repair
  back_translation: |
    For finitely many items: if alpha > 0 and (beta, p, x) is an observed FPPE (Definition 3) of
    budgets b, values v, and supply sigma per item, then (beta, alpha p, x) is an observed FPPE of
    budgets b, values alpha v, and supply (1/alpha) sigma. The paper has p in place of alpha p. The
    limit market is not covered.
- alias: lemma_5_budget_value
  label: "Lemma 5"
  grade: weaker
  back_translation: |
    For finitely many items: if alpha > 0 and (beta, p, x) is an observed FPPE (Definition 3) of
    budgets b, values v, and supply sigma per item, then (beta, alpha p, x) is an observed FPPE of
    budgets alpha b, values alpha v, and supply sigma. The limit market is not covered.
- alias: lemma_5
  label: "Lemma 5"
  grade: weaker
  back_translation: |
    In a finite market (finite nonempty buyers I, finite item set J, supply weights folded into the values v),
    for every c > 0, (beta, x) is an FPPE of values c v and budgets c b iff it is an FPPE of
    values v and budgets b. Prices do not appear, and nothing is said about scaling values and
    supply inversely.
- alias: lemma_7_gradient
  label: "Lemma 7"
  grade: weaker
  back_translation: |
    In a finite market (finite nonempty buyers I, finite item set J, supply weights folded into the values v),
    with v >= 0, (beta, x) an FPPE, and no ties (every positive-price item has a single highest
    bidder): for every buyer k the partial derivative of H in beta_k exists at beta and equals
    mu_k - b_k/beta_k = -delta_k.
- alias: lemma_7_hessian
  label: "Lemma 7"
  grade: side result
  back_translation: |
    In a finite market (finite nonempty buyers I, finite item set J, supply weights folded into the values v),
    with v >= 0, (beta, x) a paced allocation (no budget conditions), and no ties: the derivative
    in beta_l of the k-th partial derivative of H at beta is b_k/beta_k^2 if k = l and 0
    otherwise.
- alias: budget_split_counterexample
  label: "Section 4 (budget-split design)"
  grade: counterexample
  back_translation: |
    One buyer values every item at 1. Let pi be in (0, 1), not 1/2, and t1, t0, m >= 1. The market
    with budget pi/2 and t1 items of supply pi/t1 has an observed FPPE (Definition 3), and all its
    observed FPPEs have revenue (supply times the sum of prices) pi/2. The market with budget
    (1 - pi)/2 and t0 items of supply (1 - pi)/t0 likewise has revenue (1 - pi)/2, and the market
    with budget 1/2 and m items of supply 1/m has revenue 1/2. And
    pi/2 - (1 - pi)/2 is not 1/2 - 1/2.
- alias: budget_split_counterexample_half
  label: "Section 4 (budget-split design)"
  grade: counterexample
  back_translation: |
    One buyer, t1, t0, m >= 1. In the same sense (an observed FPPE exists and all have the stated
    revenue): budget 1/4 and t1 items of value 1 and supply (1/2)/t1 give revenue 1/4; budget 1/4 and
    t0 items of value 1/4 and supply (1/2)/t0 give 1/8; budget 1/2 and m items of supply 1/m give 1/2
    at value 1 and 1/4 at value 1/4. And 1/4 - 1/8 equals half of 1/2 - 1/4, and is not 1/2 - 1/4.
- alias: budget_split
  label: "Section 4 (budget-split design)"
  grade: repair
  back_translation: |
    In a finite market (finite nonempty buyers I, finite item set J, supply weights folded into the values v),
    with v1, v0 >= 0, b > 0 and 0 < pi < 1: let (beta1, x1) be an FPPE of (pi v1, pi b),
    (beta0, x0) an FPPE of ((1 - pi) v0, (1 - pi) b), and (gamma1, y1), (gamma0, y0) FPPEs of
    (v1, b), (v0, b). Then beta1 = gamma1, beta0 = gamma0, and
    REV(pi v1, beta1)/pi - REV((1 - pi) v0, beta0)/(1 - pi) = REV(v1, gamma1) - REV(v0, gamma0).
    Each arm is an exact scaled copy of the whole item set, and nothing is random.
- alias: budget_split_printed
  label: "Section 4 (budget-split design)"
  grade: side result
  back_translation: |
    In the setting of budget_split, with the same hypotheses:
    REV(pi v1, beta1) - REV((1 - pi) v0, beta0) = pi REV(v1, gamma1) - (1 - pi) REV(v0, gamma0).
```

## Proof sketches

```yaml
- label: "Equation (1)"
  sketch: |
    This is a definition, so there is nothing to prove. `utility` is `itemUtility` (the value of the
    items won) plus `leftover` (the budget less `auctionSpend`), for a finite item set with each
    item's supply folded into the values. The limit market over a general item space is not covered.
- label: "Equation (2)"
  sketch: |
    Winners pay their own bid, so spend equals `βᵢ` times item utility (`spend_eq_mul_itemUtility`).
    If `βᵢ` is below 1 the buyer spends the whole budget, so item utility is `bᵢ/βᵢ` and the
    leftover is zero. If `βᵢ = 1`, spend equals item utility and utility is `bᵢ`. Both cases give
    `utility_eq_div` and `sub_one_mul_leftover`, for the finite market only.
- label: "Fact 1"
  sketch: |
    Every price is at least `βᵢ v_ij`, so a bundle costing `S` is worth at most `S/βᵢ` in items.
    Its quasi-linear utility is then at most `bᵢ + S (1/βᵢ − 1)`, which is at most `bᵢ/βᵢ` because
    `S` is at most `bᵢ` and `βᵢ` at most 1. By `utility_eq_div` the equilibrium bundle attains
    `bᵢ/βᵢ`. The bound `y ≤ 1` on competing bundles is never used.
- label: "Definition 2"
  sketch: |
    This is a definition: `IsFPPE` is a paced allocation (multipliers in (0, 1], winners bid the
    price, items with a positive price fully allocated) that is budget feasible, with every paced
    buyer spending its budget. Positivity of the multipliers is built in; with positive budgets the
    paper's definition forces it.
- label: "Definition 3"
  sketch: |
    `IsObservedFPPE` is the printed definition, with the supply `σ` and the price as separate
    arguments and `v_i` read for the misprinted `x_i`. `isObservedFPPE_iff` shows that for `σ > 0`
    and positive budgets it is `IsFPPE` at the values `σ v`: every price, spend, and bid scales by
    `σ` (`auctionPrice_scale`, `auctionSpend_scale`). A buyer with `βᵢ = 0` would win only items of
    price 0, spend nothing, and so have `βᵢ = 1`, which gives the positivity built into `IsFPPE`.
- label: "Assumption 2"
  sketch: |
    This is a definition: `SCS` says that every buyer with `βᵢ = 1` has positive leftover, stated
    for the finite observed market. The witness instance satisfies it.
- label: "Equation (6)"
  sketch: |
    A paced buyer spends its whole budget, so its leftover is zero. Budget feasibility makes every
    leftover nonnegative. The Lean states these two conditions directly; the gradient form
    `∇H = −δ` is proved separately, without ties, by `partialDeriv_egObjective`.
- label: "Lemma 2"
  sketch: |
    The equilibrium allocation gives the Euler bound `∑ β'ᵢ µ̄ᵢ ≤ REV(β')`, with equality at the
    equilibrium `β`. Substituting `µ̄ᵢ + δᵢ = bᵢ/βᵢ` and noting that `(β'ᵢ − βᵢ) δᵢ` is never
    positive gives `H(β') − H(β) ≥ ∑ bᵢ (rᵢ − 1 − log rᵢ)` with `rᵢ = β'ᵢ/βᵢ`
    (`egObjective_sub_ge`). The right side is nonnegative and, with positive budgets, vanishes only
    at `r = 1`, which gives the unique minimizer (`egObjective_lt`) and, applied between two
    equilibria, uniqueness of multipliers and utilities. Only the dual program, for finitely many
    items, is covered.
- label: "Lemma 5"
  sketch: |
    Scaling values by `α`, supply by `c`, and budgets by `cα` multiplies every price by `α` and every
    spend by `cα`, so each condition of Definition 3 carries over with the price `αp`
    (`IsObservedFPPE.scale`). Taking `c = 1` gives the first display, and `c = 1/α` the second, with
    `αp` in place of the printed `p`. The printed price fails because the first-price condition fixes
    the price at `max βᵢ α vᵢ = αp`: with one item, value 1, budget 2, and `α = 2`, the price is 2,
    not 1. The paper gives no proof of the lemma. Only the observed market is covered.
- label: "Lemma 7"
  sketch: |
    Without ties, each positive-price item keeps its single winner for multipliers near `β`
    (`auctionPrice_eventually`), so near `β` the objective is the separable function
    `∑ (βᵢ µ̄ᵢ − bᵢ log βᵢ)`. Differentiating along each coordinate gives `µ̄ₖ − bₖ/βₖ`, which
    `utility_eq_div` turns into `−δₖ`. A second derivative gives `diag(bᵢ/βᵢ²)`, which the printed
    lemma does not state. The no-ties hypothesis is not in the printed lemma, which states
    subgradient inclusions.
- label: "Section 4 (budget-split design)"
  sketch: |
    With one buyer of value `a` and budget `s b`, facing `m` items of supply `s/m`, the price is `β a`
    on every item and the buyer wins them all; the budget and pacing conditions then force revenue
    `s min(a, b)` (`oneBuyer_hasObservedRevenue`). At `a = 1`, `b = 1/2` the printed estimator is
    `π/2 − (1 − π)/2` while the effect is 0, and at `π = 1/2` it halves the effect of raising `a` from
    1/4 to 1. The proof of Theorem 4 fails where it carries the invariance of `β` to a joint scaling
    of budget and supply over to revenue, which scales with the arm. For the repair, each arm is a
    scaled copy of the whole market, so `isFPPE_scale_iff` makes its equilibrium one of the full
    market, `beta_unique` identifies the multipliers, and dividing by the share undoes the scaling
    (`auctionRevenue_scale`).
```

## Verification

- Lean: `scripts/lake-locked.sh build ExperimentLib.Papers.LiaoKroer.Paper` and
  `scripts/axcheck.sh LiaoKroer` pass (2026-12-21).
- Python: `tests/test_exact_liao_kroer.py` checks the Section 4 estimators and Lemma 5 in exact
  arithmetic against Definition 3, and the witnesses for findings 2, 3, 5, and 6, which are not in Lean.
- By hand only: that Theorems 4 and 5 fail in the limit (their finite-sample values are in Lean or
  Python), the variance of the repaired estimator, the corrected second display of Lemma 5 in the
  limit market, and the remarks on zero-value items and on `sigma_REV = 0`.
- Review: a re-derivation from the LaTeX and a back-translation from the Lean, both on 2026-12-21.
  Not checked: the equicontinuity and VC arguments of Theorem 1, Lemmas 8 to 20 line by line, the
  consistency proof in Theorem 3, Theorem 2 beyond its influence function, the cited sources, the
  experiments, and the ICML version.
