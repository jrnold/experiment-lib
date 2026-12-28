# Proof check: Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price Pacing Equilibrium" (arXiv:2402.02303v6)

Source: arXiv 2402.02303v6 (9 March 2025). LaTeX source at
`~/data/experiment-lib/papers/2402.02303/src/` (`icml_main.tex` inputs `maintext.tex`,
`tech_lemma.tex`, and `proofs.tex`); compiled to `~/data/experiment-lib/papers/2402.02303/build/`
to confirm the printed numbering from the `.aux` file. Licence: CC BY 4.0.

Read from: LaTeX source

Status: the formalization is done, except for Definition 10 (see "What is not formalized, and why").
Independent reviews of commit 89da365 and of the later additions found no drift and no major or
moderate problem; their fixes are in. A finding is checked in Lean only where it names a Lean
theorem. Elsewhere "verified" means derived by hand and, where a script is named, confirmed by it.
The scripts are in `~/data/experiment-lib/papers/2402.02303/checks/`: `proof_check.py` (exact
arithmetic, sympy and `Fraction`) and `simulate.py` (Monte Carlo, output in `simulate.out`).

## Summary

The bootstrap consistency theorems (Theorems 1, 3, 4, 7, and 8), the coverage theorem (Theorem 6),
and the closed forms of the limit law (Examples 1, 5, and 6) are right once three hypotheses are
read or added: a moment bound on the weights that is uniform in `t` (Theorem 1), a consistent
Hessian estimate (Theorem 8), and a nonconstant value (Theorem 2). All of them are proved in Lean
with these hypotheses, for exact or approximate minimizers. That includes the numerical bootstrap
(Theorems 3.1 and 7), whose objective is not convex: its proof uses the maximal inequality that also
proves Claims 1 and 2 uniformly over directions.

The main error is in the Hessian-estimation theorem. Its rates are true as upper bounds, but they are
not the exact order that it claims, and the step size recommended from them is not the best one.
Findings, most severe first:

1. **Moderate (Theorems 5 and 9, Section 4.4).** The variance of the finite-difference Hessian is
   `O(1/(tη))`, not `Θ(1/(tη²))`. The proof bounds the second moment of a four-point difference from
   its separate terms and misses that their leading parts cancel. So the printed rates hold as upper
   bounds, and the exact order fails. With a nonzero bias term and competing buyers the best step is
   `η ≍ t^(-1/5)`, not `t^(-1/6)`. Checked in Lean: the sharper bound in general, for `Ȟ` at `β*`, and
   for the feasible `Ĥ` at `β^γ` when `tη³ → ∞` (which `t^(-1/5)` satisfies); the exact order for `Ȟ`
   in a two-buyer market; and, in that market, that `Ĥ` contradicts the printed rate and has a
   smaller error at `t^(-1/5)` than at `t^(-1/6)`.
2. **Minor (Definition 5, Theorem 1).** Condition (3) asks for a finite moment of `W_1`, with no
   uniformity in `t`. Weights with one heavy draw satisfy the printed definition and give a
   two-point conditional limit instead of a normal one. Checked in Lean that the weights satisfy
   the definition and that their moments are not bounded in `t`; the limit is verified by hand. The
   verdict on Definition 5 is `corrected`, with the uniform bound as condition (3).
3. **Minor (Theorem 2, proof).** The proof shows that the bootstrap law fails to converge along a
   data-dependent subsequence, almost surely. Consistency is defined in probability, which this
   does not refute. The theorem is true and has a shorter proof: the data and the bootstrap
   statistic have a joint limit that is not a product. It also needs `Var(v_1) > 0`. Checked in Lean.
4. **Minor (Section 4.2).** The displayed conditional limit `min{Z_1+Z_2, 0} − min{Z_1, 0}` is the
   unconditional limit. The conditional law has no fixed limit, so the claim is false with the
   paper's own meaning of the arrow. Checked in Lean, with the joint limit that replaces it.
5. **Minor (Claim 3).** The quadratic term lacks its factor 1/2, which makes the printed claim
   false. The proof and Theorem 10 use the right one. Checked in Lean, with the corrected claim.
6. **Minor (Theorem 8).** The hypothesis that the Hessian estimate is consistent is missing from
   the statement. With a fixed differencing step the limit variance is wrong. Verified exactly.
7. **Minor (Definition 6).** The formal definition of a finite Fisher market caps each buyer's
   demand at the supply. With the cap, equilibrium multipliers are not unique and need not solve the
   program (4). Checked in Lean on two buyers and two items.
8. **Minor (Lemma 1, Definition 9).** Epi-convergence is not preserved by sums, so the "Slutsky"
   lemma is false as stated, even for deterministic functions. No proof in the paper cites it. The
   two conditions in Definition 9 are not equivalent. Checked in Lean.
9. **Minor (Theorems 3.1 and 7, proof).** The numerical bootstrap puts negative weights on items
   once `ε_t √t > 1`, so its objective is not convex and is not an Eisenberg-Gale program. The
   consistency step argues from convexity. Verified exactly on two items. The theorems are true, and
   proved in Lean without convexity.
10. **Nit (Section 4.1).** The support of the normal law can be smaller than stated: its covariance
    can be singular although every buyer wins something. Checked in Lean.
11. **Nit (proofs).** Several slips that don't change a result, listed under finding 11.
12. **Remarks.** The continuity condition in Theorem 6 holds automatically unless
    `∇F(·, β*)` is almost surely constant (by hand). Equation (24) counts tied programs twice
    (checked in Lean).

Not checked: the cited sources themselves (Hong and Li 2020, cited as `li2020numerical`; Li 2023;
Shapiro 1989; Præstgaard and Wellner 1993; Wellner and Zhan 1996; Liao and Kroer 2023). See
"Unsettled".

## Paper outline

```yaml
estimand: "J_LFM and J_FPPE, the limit laws of sqrt t (beta^gamma - beta*), and, in Theorem 6, the pair (beta*, delta*)"
settings:
  limit-market:
    random: "nothing"
    fixed: "buyers with budgets b_i > 0, bounded nonnegative values v_i, unit supply s; beta* minimizes H"
    law: "none; H is an integral against P = s d theta"
    results: ["Definition 1", "Definition 3", "Assumption 1", "Assumption 2", "Equation (4)", "Equation (6)", "Section 2.3 (Hessian positive definite)", "Equation (10)"]
  sampled-market:
    random: "the items theta^1, ..., theta^t"
    fixed: "b, v, s"
    law: "i.i.d. draws from s, asymptotics as t tends to infinity"
    results: ["Definition 2", "Definition 4", "Definition 6", "Definition 7", "Equation (5)", "Equation (8)", "Section 4.1 (limit distribution of FPPE)", "Section 4.1 (buyers with leftover budget)", "Claim 3", "Theorem 9", "Theorem 5", "Section 4.4 (optimal differencing step)"]
  bootstrap:
    random: "the items and, independently, the weights W; bootstrap laws are conditional on the items"
    fixed: "b, v, s, the sequences eps_t, delta_t, eta_t, and kappa"
    law: "i.i.d. items; exchangeable weights in Theorem 1 and Claims 1 and 2, multinomial weights elsewhere"
    results: ["Definition 5", "Theorem 1", "Theorem 2", "Section 4.2 (limits in the one-buyer example)", "Theorem 3.1", "Theorem 3.2", "Theorem 4", "Theorem 6", "Theorem 7", "Theorem 8", "Theorem 10", "Claim 1", "Claim 2", "Claim 4", "Example 2", "Example 3", "Example 4"]
  gaussian-limit:
    random: "G, normal with mean 0 and covariance Cov[grad F(., beta*)]"
    fixed: "the Hessian H (positive definite) and the index sets"
    law: "the limit experiment; the closed forms hold for each value of G"
    results: ["Section 4.1 (support of the limit)", "Example 1", "Example 5", "Example 6", "Equation (24)"]
  epi-convergence:
    random: "random lower semicontinuous functions on R^n"
    fixed: "the limit Y in Lemma 1"
    law: "arbitrary"
    results: ["Lemma 1", "Definition 8", "Definition 9", "Definition 10"]
results:
  - label: "Definition 1"
    kind: "definition"
    source: "cited: gao2022infinite, liao2023fisher"
    statement: |
      [Limit Linear Fisher Market Equilibrium]
      The limit equilibrium, denoted $\LFM (b,v,s, \Theta)$, is an allocation-price tuple
      $(x,p(\cd))$ such that the following holds.
      \begin{enumerate}
      \item Supply feasibility and market clearance: $\sum_i x_i \leq 1$ and $\int p (1 - \sum_i x_i)
      s \diff \t= 0$.
      \item Buyer optimality: $x_i \in D_i (p)$ all $i$.
      \end{enumerate}
    inherits: []
    depends_on: []
    readings:
      - choice: "the demand set"
        reading: "D_i(p) ranges over all x_i in L^infty_+ within budget, with no cap x_i <= 1"
        evidence: "the text after the display of D_i says the demand set allows x_i to take values greater than one"
      - choice: "the item space"
        reading: "a probability space with law P = s d theta, values bounded and nonnegative"
        evidence: "Section 2 normalizes the total supply to one and writes E[g] for the integral against s"
  - label: "Definition 2"
    kind: "definition"
    source: "own"
    statement: |
      The finite LFM equilibrium, denoted $\oLFM$, is a limit LFM equilibrium where the item set
      $\Theta$ is the finite set of observed items $\gamma$.
    inherits: []
    depends_on: ["Definition 1"]
    readings:
      - choice: "which formal definition it abbreviates"
        reading: "Definition 1 with the empirical measure P_t in place of P, so without a cap"
        evidence: "the words 'a limit LFM equilibrium where the item set is the finite set'; Definition 6 differs (finding 7)"
  - label: "Definition 3"
    kind: "definition"
    source: "cited: gao2022infinite, conitzer2022pacing"
    statement: |
      [Limit FPPE, \citet{gao2022infinite,conitzer2022pacing}]
      A limit FPPE, denoted $\FPPE(b,v,s, \Theta)$, is the unique tuple $(\beta, p(\cd)) \in [0,1]^n
      \times L^1_+ (\Theta)$ such that there exist $x_i : \Theta \to [0,1]$, $i\in[n]$ satisfying
      \begin{enumerate}[series = tobecont,itemjoin = \quad]
      \item (First-price)
      Prices are determined by first-price auctions:
      for all items $\theta \in \Theta$, $p(\theta) = \max_i \betai v_i(\theta)$.
      Only the highest bidders win:
      for all $i$ and~$\theta$, $x_i(\theta) > 0$ implies $\betai \vithe =\max_k \beta_k v_k (\theta)$
      \item (Feasibility, market clearing)
      Let $\pay_i = \int x_i(\theta) p(\theta) s(\theta)\diff \theta $.
      Buyers satisfy budgets:
      for all~$i$, $\pay_i  \leq b_i$.
      There is no overselling:
      for all $\theta$, $\sumiton x_i (\theta) \leq 1$.
      All items are fully allocated:
      for all~$\theta$, $p(\theta) > 0$ implies $ \sumiton x_i(\theta) = 1$.
      \item (No unnecessary pacing) For all $i$, $\pay_i < b_i$ implies $\betai = 1$.
      \end{enumerate}
    inherits: []
    depends_on: []
    readings:
      - choice: "'the unique tuple'"
        reading: "uniqueness is a property, not part of the definition"
        evidence: "it is a theorem of the cited papers"
  - label: "Definition 4"
    kind: "definition"
    source: "own"
    statement: |
      A finite FPPE, $\oFPPE$, is a limit FPPE where the item set is the finite set of observed items
      $\gamma$.
    inherits: []
    depends_on: ["Definition 3", "Definition 7"]
    readings: []
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |
      There are no degenerate buyers, i.e.,
      $\betasti = 1$ implies  $\delta^*_i  > 0$.
    inherits: ["Definition 3"]
    depends_on: ["Definition 3"]
    readings:
      - choice: "the leftover budget"
        reading: "delta*_i = b_i - pay_i = -(partial_i H)(beta*)"
        evidence: "the proof of Theorem 10 recalls grad H(beta*) = -delta*"
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |
      The EG population objective $H(\cd)$ in \cref{eq:def_pop_eg} is twice continuously
      differentiable in a neighborhood of $\betast$.
    inherits: []
    depends_on: ["Definition 1", "Definition 3"]
    readings:
      - choice: "which beta*"
        reading: "the LFM minimizer over the positive orthant, or the FPPE minimizer over (0,1]^n"
        evidence: "the sentence after the assumption"
      - choice: "neighborhood at beta*_i = 1"
        reading: "a full neighborhood in R^n, also above 1"
        evidence: "H is defined on the open positive orthant and the proofs expand it in all directions"
  - label: "Definition 5"
    kind: "definition"
    source: "cited: praestgaard1993exchangeably"
    statement: |
      [Exchangable bootstrap weights]
      (1) The random vector $W=(W_{1}, \ldots, W_{t})\tp$ is exchangeable.
      (2) $W_{ \tau} \geq 0$, and $\sum_{\tau=1}^t W_{ \tau}=t$.
      (3) $W_1$ has finite $(2+\epsilon)$ moment for some $\epsilon > 0$.
      (4) $\frac1t \sum_{\tau=1}^t\left(W_{ \tau}-1\right)^2 \toprob c^2>0$ as $t\to\infty$.
    inherits: []
    depends_on: []
    readings:
      - choice: "condition (3) for a triangular array"
        reading: "sup_t E[W_{t,1}^(2+eps)] is finite: the bound is uniform in t"
        evidence: "the weights change with t, and with a bound only at each t Theorem 1 is false (finding 2)"
      - choice: "relation to the data"
        reading: "the weights are independent of the items"
        evidence: "the paragraph 'Bootstrap Consistency' assumes it"
  - label: "Equation (4)"
    kind: "result"
    source: "cited: eisenberg1959consensus, gao2022infinite"
    statement: |
      the equilibrium inverse bang-per-buck $\betast$ in an limit (resp.\ finite) LFM uniquely solves
      the population (resp.\ sample) dual EG program
      \begin{align}
      \betast = \argmin_{\beta \in \Rnp}
      H(\beta) \; , \;
      \betagam = \argmin_{\b\in \Rnp} H_t(\b) \; .
      \end{align}
    inherits: ["Definition 1"]
    depends_on: ["Definition 1", "Definition 2"]
    readings:
      - choice: "existence"
        reading: "every buyer values some item of positive supply"
        evidence: "if v_i = 0 almost surely then H decreases to minus infinity in beta_i; for the sample version this holds with probability tending to one"
  - label: "Equation (5)"
    kind: "result"
    source: "cited: liao2023fisher"
    statement: |
      They show $\sqrt t (\betagam - \betast)  \tod \cJ_\LFM$, where
      \begin{align}
      \cJ_\LFM  = \cN \big(0, \cH\inv \E[\nabla F(\cd,\betast) \nabla F(\cd,\betast) \tp ] \cH
      \inv\big)  \;.
      \end{align}
    inherits: ["Definition 1", "Assumption 2"]
    depends_on: ["Equation (4)"]
    readings: []
  - label: "Equation (6)"
    kind: "result"
    source: "cited: cole2017convex, conitzer2022pacing, gao2022infinite"
    statement: |
      $\beta$ in a limit (resp.\ finite) FPPE uniquely solves
      the population (resp.\ sample) dual EG program
      \begin{align}
      \betast =  \argmin_{\beta \in (0, 1]^{n}}
      H(\beta) \;, \;
      \betagam = \argmin_{\b\in(0,1]^n} H_t(\b)  \;,
      \end{align}
    inherits: ["Definition 3"]
    depends_on: ["Definition 3", "Definition 4"]
    readings: []
  - label: "Equation (8)"
    kind: "result"
    source: "cited: liao2023stat"
    statement: |
      They show that, with the strict complementary slackness assumption
      \nameref{as:constraint_qualification}, the distribution $\cJ_\FPPE$ simplifies to
      \begin{align}
      \cN \big(0, \,(P\cH P)\pinv \cov[\nabla F(\cd,\betast) ] (P \cH P) \pinv \big) \;,
      \end{align}
    inherits: ["Definition 3", "Assumption 2", "Assumption 1"]
    depends_on: ["Equation (6)"]
    readings: []
  - label: "Section 2.3 (Hessian positive definite)"
    kind: "result"
    source: "own"
    statement: |
      \cref{as:twice_diff} implies that the Hessian $\cH = \nabla\sq H(\betast)$ is positive definite.
    inherits: ["Assumption 2"]
    depends_on: ["Assumption 2"]
    readings: []
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      $ \sqrt t (\betab_{\mathsf{ex, LFM}} - \betagam ) \topw  c\cdot \cJ_\LFM$ where
      the constant $c$ is defined in \cref{as:exboot}.
    inherits: ["Definition 1", "Assumption 2", "Definition 5"]
    depends_on: ["Claim 1", "Equation (5)"]
    readings:
      - choice: "the mode of convergence"
        reading: "the bounded Lipschitz distance between the law of the statistic given the data and the fixed limit law tends to 0 in probability"
        evidence: "Section 1, 'Bootstrap Consistency', defines the arrow this way"
  - label: "Equation (10)"
    kind: "result"
    source: "own"
    statement: |
      Define $h:\Rn\to \Rn$,
      \begin{align}
      h(\xi) =  \argmin_{h \in \Rn;  h_i = 0, i \in I_{=>};  h_i \leq 0, i \in I_{==}} \| h + \cH\inv
      \xi \|_{\cH} \sq \; ,
      \end{align}
      where $\|a\|_\cH \sq = a\tp \cH a$.
      The program \cref{eq:fppe_asym_program} can be interpreted as projecting the vector $-\cH\inv
      \xi$ onto the cone $\{h: h_i=0, i\in I_{=>}; h_i \leq 0, j\in I_{==} \}$ w.r.t.\ the norm
      $\|\cd\|_\cH$.
      The function $h$ is continuous and positively homogeneous of degree 1, i.e., $h(t \xi) = t
      h(\xi)$ for $t > 0$, but not necessarily linear. When $I_{==} = \emptyset$, i.e.,
      \nameref{as:constraint_qualification} holds, the function $h(\xi) = - (P\cH P)\pinv \xi$.
    inherits: ["Definition 3", "Assumption 2"]
    depends_on: []
    readings:
      - choice: "P"
        reading: "P = Diag(1(beta*_i < 1))"
        evidence: "defined after Equation (8)"
  - label: "Section 4.1 (limit distribution of FPPE)"
    kind: "result"
    source: "cited: shapiro1989asymptotic, Theorem 3.3, with liao2023stat"
    statement: |
      Combining Theorem 3.3 from \citet{shapiro1989asymptotic} with the equicontinuity results of
      \citet{liao2023stat}, we have that under the \nameref{as:twice_diff} assumption,
      $$\cJ_\FPPE \defeq h\Big( \cN \big(0, \cov[\nabla F(\cd,\betast)] \big) \Big)\;.$$
    inherits: ["Definition 3", "Assumption 2"]
    depends_on: ["Equation (10)", "Equation (6)"]
    readings:
      - choice: "what is claimed"
        reading: "sqrt t (beta^gamma - beta*) converges in distribution to h(G), G centered normal with covariance Cov[grad F(., beta*)]"
        evidence: "Equation (7) defines J_FPPE as that limit"
  - label: "Section 4.1 (buyers with leftover budget)"
    kind: "result"
    source: "own"
    statement: |
      Another feature of $\cJ_\FPPE$ is that the limit distribution of $\sqrt{t}(\betagam_i - 1)$ is degenerate (a point mass at zero) if $i\in I_{=>}$. This also implies $\betagami - 1 = o_p(\frac{1}{\sqrt t})$ if $i \in I_{=>}$.
    inherits: ["Definition 3", "Assumption 2"]
    depends_on: ["Section 4.1 (limit distribution of FPPE)"]
    readings:
      - choice: "the index set"
        reading: "the buyers with beta*_i = 1 and positive leftover budget"
        evidence: "the definition of I_{=>} in Section 4.1"
  - label: "Section 4.1 (support of the limit)"
    kind: "result"
    source: "own"
    statement: |
      Buyers who do not win anything ($ \betasti = 1, \deltasti = b_i $) determine the support of
      $\cN( 0, \cov[\nabla F(\cd,\betast)])$, which is $
      \{ g\in \Rn : g_i = 0  \text{ if $i$ does not win anything}\}$.
    inherits: ["Definition 3", "Assumption 2"]
    depends_on: []
    readings:
      - choice: "'the support is'"
        reading: "equality of the two sets, as printed"
        evidence: "the display is an equality; only the inclusion is true in general (finding 9)"
  - label: "Example 1"
    kind: "result"
    source: "own"
    statement: |
      [The case with $|I_{==}| = 1$.]
      Let $I_{=>} = \emptyset$, $I_{==} = \{ 1\}$ and $\Ic = \{2, \dots, n\}$.
      Then $\cJ_\FPPE = - \cH\inv G$ if $Z_1 < 0$, otherwise, if $Z_1 \geq 0$, then
      \begin{equation}
      \cJ_\FPPE  \defeq
      D \begin{bmatrix}
      0 \\
      Z_{ 2}-\rho_{12} Z_{ 1} \\
      \vdots \\
      Z_{ n}-\rho_{1 n} Z_{ 1}
      \end{bmatrix} \;.
      \end{equation}
    inherits: ["Definition 3", "Assumption 2"]
    depends_on: ["Equation (10)"]
    readings:
      - choice: "D, rho, Z"
        reading: "D = Diag(H^{-1})^{1/2}, rho = D^{-1} H^{-1} D^{-1}, Z = -D^{-1} H^{-1} G"
        evidence: "defined just before the example"
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      The limit conditional distribution of $\sqrt t (\betab - \betagam)$ is not equal to the limit
      distribution of $\sqrt t (\betagam - \betast)$.
    inherits: ["Definition 4"]
    depends_on: ["Equation (6)"]
    readings:
      - choice: "the setting"
        reading: "one buyer, b_1 = 1, E[v_1] = 1, multinomial weights, objective (12) over (0,1]"
        evidence: "the paragraph before the theorem"
      - choice: "'is not equal'"
        reading: "the conditional law of sqrt t (beta^b - beta^gamma) does not converge to J_FPPE in the paper's sense (bounded Lipschitz distance to 0 in probability)"
        evidence: "this is the consistency notion of Section 1; the conditional law has no fixed limit, so equality of two limits can't be meant literally"
  - label: "Section 4.2 (limits in the one-buyer example)"
    kind: "result"
    source: "own"
    statement: |
      $\sqrt t(\betagam - \betast) \tod \min\{Z_1, 0\}$, while
      $ \sqrt t (\betab - \betagam) \topw \min \{Z_1 + Z_2, 0\} - \min\{ Z_1, 0 \}$
      where $Z_1,Z_2$ are independent copies of $\cN(0, \var(v_1))$.
    inherits: ["Theorem 2"]
    depends_on: ["Theorem 2"]
    readings:
      - choice: "the second arrow"
        reading: "conditional convergence in probability to the fixed law of min(Z_1+Z_2,0) - min(Z_1,0), by the paper's definition of the arrow; false (finding 4)"
        evidence: "Section 1 defines the symbol; the claim is true for the unconditional law"
  - label: "Theorem 3.1"
    kind: "result"
    source: "own"
    statement: |
      If all buyers exhaust their budgets ($I_{=>} = \emptyset$), $\dtt = o(1) $, $\sqrt t\dtt  \to
      \infty$, then
      \epsilon_t\inv (\betab_{\mathsf{nu, FPPE}} - \betagam) \topw \cJ_\FPPE
    inherits: ["Definition 3", "Assumption 2"]
    depends_on: ["Equation (10)", "Claim 1", "Claim 2"]
    readings:
      - choice: "the objective when a weight 1 + eps_t sqrt t (W - 1) is negative"
        reading: "any exact minimizer of the possibly nonconvex program (14)"
        evidence: "eps_t sqrt t tends to infinity, so weights with W = 0 are eventually negative"
  - label: "Theorem 3.2"
    kind: "result"
    source: "own"
    statement: |
      If all buyers exhaust their budgets ($I_{=>} = \emptyset$), $\dtt = o(1) $, $\sqrt t\dtt  \to
      \infty$, then
      If $ \hat \cH \toprob \cH$, then
      $\epsilon_t
      \inv (\betab_{\mathsf{pr, FPPE}} - \betagam ) \topw \cJ_\FPPE$
    inherits: ["Definition 3", "Assumption 2"]
    depends_on: ["Equation (10)", "Claim 4"]
    readings: []
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |
      Let \nameref{as:constraint_qualification} hold in FPPE ($I_{==}=\emptyset$).
      Let $\dwt$, $\dtt = o(1) $, $\sqrt t\dtt  \to \infty$, $ \sqrt t \dwt \to c \in (0, \infty]$.
      If $ \hat \cH \toprob \cH$,
      then
      $    \dtt ^{-1} ( \beta^{\boot} - \betagam) \topw \cJ_\FPPE$.
    inherits: ["Definition 3", "Assumption 2", "Assumption 1"]
    depends_on: ["Equation (10)", "Claim 4"]
    readings:
      - choice: "delta_t against epsilon_t"
        reading: "delta_t is the threshold in the estimated unpaced set, epsilon_t the bootstrap step"
        evidence: "the notation table; the proof's cone uses 1 - beta*_i over delta_t where epsilon_t is meant"
  - label: "Theorem 5"
    kind: "result"
    source: "own"
    statement: |
      Consider the finite difference estimate defined in \cref{eq:def_Gb_H} with differencing
      stepsize $\eta_t = o(1)$ and $\eta_t\sqrt t \to \infty$.
      Under regularity conditions,  $\hat \cH_{k\ell} - \cH_{k\ell} \asymp \eta_t^2 + \frac{1}{\eta_t
      \sqrt t} + \text{higher order terms}$.
    inherits: ["Definition 3", "Assumption 2"]
    depends_on: ["Theorem 9"]
    readings:
      - choice: "the asymptotic equivalence sign"
        reading: "the error is of the same order: in root mean square for the oracle part, as in Theorem 9, and in probability for the feasible estimate"
        evidence: "Theorem 9 is introduced as the formal version"
  - label: "Section 4.4 (optimal differencing step)"
    kind: "result"
    source: "own"
    statement: |
      By setting $\eta_t\sq = 1/(\eta_t \sqrt t)$ we obtain the optimal choice $\eta_t \asymp
      t^{-1/6}$.
    inherits: ["Theorem 5"]
    depends_on: ["Theorem 5"]
    readings: []
  - label: "Theorem 6"
    kind: "result"
    source: "own"
    statement: |
      Suppose
      $\dtt = o(1)$,
      $\dtt \sqrt t \to \infty$, $\hat \cH \toprob \cH$.
      Let $T^ \infty$ be the limit distribution of $T^\gam (\betast, \deltast)$.
      If the CDF of $T^\infty$ is continuous at the $(1-\alpha)$-th quantile of $T^\infty$, then
      $\liminf_{t\to\infty} \P( ( \betast,\deltast) \in C^\gamma(c^b_{1-\alpha})) \geq 1-\alpha$.
    inherits: ["Definition 3", "Assumption 2"]
    depends_on: ["Theorem 10"]
    readings:
      - choice: "the inner minimization near the boundary"
        reading: "over the whole ball around beta, not intersected with (0,1]^n"
        evidence: "the limit in Theorem 10 is an infimum over the full ball; intersecting only lowers the statistic"
      - choice: "c^b"
        reading: "the left (1 - alpha)-quantile of the law of T^b given the data"
        evidence: "the display defining it as an infimum"
  - label: "Example 2"
    kind: "result"
    source: "own"
    statement: |
      The multinomial bootstrap corresponds to sampling with replacement. It satisfies
      \cref{as:exboot} with the constant $c^2 = 1$.
    inherits: []
    depends_on: ["Definition 5"]
    readings: []
  - label: "Example 3"
    kind: "result"
    source: "own"
    statement: |
      Sample without replacement.
      Let $h = \lfloor \alpha t \rfloor$ be the number of samples not chosen for some $\alpha \in
      (0,1)$. Concretely, let $w_\tau = \frac{t}{t-h}$ for $1\leq \tau \leq t-h$ and $0$ otherwise.
      Then $W$ is the vector of $(w_1,\dots, w_t)$ ordered at random independent of data.
      \cref{as:exboot} is satisfied with the constant $c^2 = \alpha / (1-\alpha)$.
    inherits: []
    depends_on: ["Definition 5"]
    readings: []
  - label: "Example 4"
    kind: "result"
    source: "own"
    statement: |
      I.i.d.\ weights.
      Let $w_1, \dots, w_t$ be i.i.d.\ draws from some distribution with finite $(2+\epsilon)$
      moment, and $\bar w = \frac1t \sumtau w_\tau$. Define the bootstrap weights $W_\tau = w_\tau /
      \bar w$.
      \cref{as:exboot} is satisfied with the constant $c^2 = \var(w_1) / (\E[w_1])^2$.
    inherits: []
    depends_on: ["Definition 5"]
    readings:
      - choice: "'some distribution'"
        reading: "nonnegative, nonconstant, with positive mean"
        evidence: "Definition 5 (2) needs nonnegative weights and (4) needs c^2 positive"
  - label: "Definition 6"
    kind: "definition"
    source: "own"
    statement: |
      The finite observed LFM, denoted $\oLFM(b,v,\sigma, \gamma)$, is a allocation-price tuple
      $({x}, p) \in \R^{t\times n}_+ \times \Rnp $ such that the following hold:
      \begin{enumerate}
      \item Supply feasibility and market clearance: $\sumi\xtaui \leq 1 $ and  $\sum_\tau \ptau (1-
      \sumi \xitau)  = 0$.
      \item Buyer optimality: $x_i \in D_i (p) = \argmax_{x_i} \{ \sum_\tau \xitau \vitau : \sigma
      \sum_\tau \xitau \ptau \leq b_i , 0 \leq \xitau \leq 1 \}$, the demand set given the prices.
    inherits: []
    depends_on: []
    readings:
      - choice: "the cap 0 <= x_i^tau <= 1 in the demand set"
        reading: "dropped, so that the definition agrees with Definition 2 and with Equation (4)"
        evidence: "with the cap the equilibrium multipliers are not unique (finding 7)"
      - choice: "the space of p"
        reading: "R^t_+, one price per item"
        evidence: "the indices p^tau; the printed R^n_+ is a slip"
  - label: "Definition 7"
    kind: "definition"
    source: "cited: conitzer2022pacing"
    statement: |
      [Finite FPPE, \citet{conitzer2022pacing}]
      The finite observed FPPE, $\oFPPE(b,v, \sigma , \gamma)$, is the unique tuple
      $(\beta,p) \in [0,1]^n \times \R^t_+ $
      such that there exists $x_i^\tau \in [0,1]$ satisfying:
      \begin{enumerate}
      \item
      (First-price) For all $\tau$, $\ptau = \max_i \betai \vitau$. For all $i$ and $\tau$, $\xitau >
      0$ implies $\betai \vitau =\max_k \beta_k v_k^\tau$.
      \item
      (Supply and budget feasible)  For all $i$, $ \sigma \sum_\tau \xitau \ptau  \leq b_i$. For all
      $\tau$, $\sumi\xitau \leq 1$.
      \item
      (Market clearing)  For all $\tau$, $\ptau > 0$ implies $ \sumi\xitau = 1 $.
      \item
      (No unnecessary pacing) For all $i$, $ \sigma \sum_\tau \xitau \ptau  < b_i$ implies $\betai =
      1$.
      \end{enumerate}
    inherits: []
    depends_on: []
    readings: []
  - label: "Theorem 7"
    kind: "result"
    source: "own"
    statement: |
      Let $\epsilon_t = o(1)$ and $\epsilon_t\sqrt{t}\to \infty$.
      Then
      $\epsilon_t\inv(\betab_{\mathsf{nu, LFM}} - \betagam ) \topw \cJ_\LFM$.
    inherits: ["Definition 1", "Assumption 2"]
    depends_on: ["Claim 1", "Claim 2"]
    readings:
      - choice: "existence of the minimizer"
        reading: "on the event that one exists, whose probability tends to one"
        evidence: "with negative weights the objective can be unbounded below for a fixed sample"
  - label: "Theorem 8"
    kind: "result"
    source: "own"
    statement: |
      Let $\epsilon_t\sqrt{t}\to \infty$ and $\ept \downarrow 0$.
      Then
      $\epsilon_t\inv(\betab_{\mathsf{pr, LFM}} - \betagam ) \topw \cJ_\LFM$.
    inherits: ["Definition 1", "Assumption 2"]
    depends_on: ["Claim 4"]
    readings:
      - choice: "the differencing step of the Hessian estimate"
        reading: "chosen so that the estimate converges in probability to H"
        evidence: "assumed in Theorems 3.2 and 4 and used in the proof, but not in this statement (finding 6)"
  - label: "Example 5"
    kind: "result"
    source: "own"
    statement: |
      [The case with $I_{==} = \emptyset$, \nameref{as:constraint_qualification} holds]
      Suppose $|I| = k$.
      Assume $I_{==} = \emptyset$, $I_{=>} = \{1,\dots, k\}$.
      Let $\tcH = \cH_{\Ic\Ic}$, a square matrix of size $(n-k)$ and $\tG = G_\Ic$.
      Then
      \begin{align}
      \cJ_\FPPE = [0_{k \times 1};  - \tcH\inv \tG]
      \end{align}
      which is the same as \cref{eq:fppe_with_scs}. This agrees with the result from
      \citet{liao2023stat}.
    inherits: ["Definition 3", "Assumption 2", "Assumption 1"]
    depends_on: ["Equation (10)", "Equation (8)"]
    readings: []
  - label: "Example 6"
    kind: "result"
    source: "own"
    statement: |
      [The case with $ |I_{==}| = 2$.]
      Let $I_{=>} = \emptyset$, $I_{==} = \{ 1, 2\}$ and $\Ic = \{3, \dots, n\}$.
      Then
      \begin{equation}
      \cJ_\FPPE \defeq
      \begin{cases}
      DZ = - \cH \inv G & \text{if $Z_1 < 0, Z_2 < 0$}
      \\
      D \begin{bmatrix}
      0 \\
      Z_{ 2}-\rho_{12} Z_{ 1} \\
      \vdots \\
      Z_{ n}-\rho_{1 n} Z_{ 1}
      \end{bmatrix}  & \text{if $Z_1 \geq 0, Z_2 - \rho_{12}Z_1 < 0$}
      \\
      D \begin{bmatrix}
      Z_{ 1}-\rho_{21} Z_{ 2} \\
      0 \\
      Z_{ 3}-\rho_{23} Z_{ 2}  \\
      \vdots \\
      Z_{ n}-\rho_{2 n} Z_{ 2}
      \end{bmatrix}  & \text{if $Z_2 \geq 0, Z_1 - \rho_{21}Z_2 < 0$}
      \\
      [0_{2\times 1}; - \tcH \inv \tG]& \text{o.w.}
      \end{cases}
      ,
      \end{equation}
      where $\tcH = \cH_{\Ic\Ic}$ and $\tG = G_\Ic$.
      We present the derivation in \cref{sec:detailsofexample}.
    inherits: ["Definition 3", "Assumption 2"]
    depends_on: ["Equation (10)"]
    readings: []
  - label: "Equation (24)"
    kind: "result"
    source: "own"
    statement: |
      Define the projection matrix $  P_j
      = I - \cH \inv \Gamma_j\tp (\Gamma_j \cH \inv \Gamma_j\tp)\inv \Gamma_j$.
      Then the closed-form expressions for $Q_j$ and $h_j$ are
      \begin{align*}
      Q_j & = \| (I-P_j) \cH\inv G\|_{\cH}\sq = (\cH  \inv G)\tp \Gamma_j\tp (\Gamma_j \cH \inv
      \Gamma_j \tp )\inv \Gamma_j (\cH \inv G)
      \\
      h_j & = - P_j\cH \inv G,
      \end{align*}
      Then it is obvious that
      \begin{align}
      \cJ_\FPPE \defeq h_{j(G)} = - P_{j(G)}\cH \inv G
      \end{align}
      where $j(G) = \argmin _j \{Q_j : B h_j \leq 0 \}$.
      Equivalently,
      \begin{align}
      & \cJ_\FPPE =
      \\
      & \sum_{j=1}^{2^{|I_{==}|}}  -  \bigg(\indi(B h_j \leq 0) \prod_{\ell = 1}^{2^{|I_{==}|}} \indi
      ( Q_j \leq Q_\ell \text{ or } B h_\ell \not\leq 0)\bigg)P_j\cH \inv G
      \end{align}
    inherits: ["Definition 3", "Assumption 2"]
    depends_on: ["Equation (10)"]
    readings:
      - choice: "ties between candidate programs"
        reading: "at most one term is nonzero only off a null set of G"
        evidence: "if two feasible programs share the optimal value their solutions coincide, and the sum counts that solution twice"
  - label: "Lemma 1"
    kind: "result"
    source: "cited: kosorok2008introduction, Theorem 7.15"
    statement: |
      Let $(Z_t)_t, (Y_t)_t$ and $Z$ be
      random lsc, extended real-valued functions
      and $Y$ be a deterministic element in $\cL_n$.
      If $Y_t \toepi Y$ in probability and $Z_t \todepi Z$. Then $Z_t + Y_t \todepi Z + Y$.
    inherits: []
    depends_on: ["Definition 8", "Definition 9"]
    readings:
      - choice: "the class of functions"
        reading: "proper lower semicontinuous, no convexity"
        evidence: "the definition of the space L_n"
  - label: "Definition 8"
    kind: "definition"
    source: "own"
    statement: |
      Let $Z_t: \Omega\times \Rn \to \bar \R$ and $Z:\Omega\times \Rn \to \bar \R$ be random lsc,
      extended real-valued functions.
      We write $Z_t \toepi Z$ in probability if for any $\epsilon > 0$ it holds $\P( \omega :
      d_\epi(Z_t(\omega, \cd),Z(\omega, \cd)) > \epsilon) \to 0$ as $t\to \infty$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Definition 9"
    kind: "definition"
    source: "cited: knight1999epi"
    statement: |
      We say $Z_t \todepi Z$ if for any closed rectangles $R_1, \dots, R_k$ with open interiors
      $R_1^o, \dots, R_k^o$, it holds
      the random vector $(\inf_{R_j} Z_t(\cd), j = 1,\dots, k) \tod (\inf_{R_j} Z(\cd), j = 1,\dots,
      k) $ and
      $(\inf_{R_j^o} Z_t(\cd), j = 1,\dots, k) \tod (\inf_{R_j^o} Z(\cd), j = 1,\dots, k) $, or
      equivalently, for any real numbers $a_1,\dots, a_k$,
      \begin{align*}
      \P & \left(\inf _{u \in R_1} Z(u)>a_1, \cdots, \inf _{u \in R_k} Z(u)>a_k\right) \\
      & \leq \liminf _{t \rightarrow \infty} \P\left(\inf _{u \in R_1} Z_t(u)>a_1, \cdots, \inf _{u
      \in R_k} Z_t(u)>a_k\right) \\
      & \leq \limsup _{t \rightarrow \infty} \P\left(\inf _{u \in R_1^o} Z_t(u) \geq a_1, \cdots,
      \inf _{u \in R_k^o} Z_t(u) \geq a_k\right) \\
      & \leq \P\left(\inf _{u \in R_1^o} Z(u) \geq a_1, \cdots, \inf _{u \in R_k^o} Z(u) \geq
      a_k\right)
      \end{align*}
    inherits: []
    depends_on: []
    readings:
      - choice: "the two displayed conditions"
        reading: "the second (the chain of inequalities)"
        evidence: "the two printed forms differ: the first is strictly stronger, so 'equivalently' fails (finding 8); the second is the one that matches epi-convergence of constants"
  - label: "Definition 10"
    kind: "definition"
    source: "own"
    statement: |
      Let $BL$ denote the space of Lipschitz functions $f: (\cL_n, d_{\text{AW}}) \to \R$ with
      Lipschitz parameter equal 1, i.e., $\sup |f| \leq 1$ and $|f(x) - f(y)| \leq d_{AW}(x,y)$.
      And suppose $Z_t = Z_t(X, W)$ is defined on a product probability space, where $W$ represents
      bootstrap weights, and $X$ represents data.
      The process $Z_t$ converges to $Z$ in the sense of weak  epi-convergence conditionally in
      probability if
      $\sup_{f \in BL} |\E_W[f(Z_t)| X ] - \E[f(Z)]| \to 0$ in probability, along with certain
      measurability conditions.
    inherits: []
    depends_on: []
    readings: []
  - label: "Claim 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{align*}
      \sup_{h\in K} (P_t - P) ( F(\betast + \ept h) - F(\betast) - \ept h \tp D_F\st(\cd) ) =
      o_p(\ept / \sqrt t)
      \\
      \sup_{h\in K} (\Pexbt - P_t) ( F(\betast + \ept h) - F(\betast) - \ept h \tp D_F\st(\cd) ) =
      o_p(\ept / \sqrt t)
      \end{align*}
    inherits: ["Assumption 2"]
    depends_on: []
    readings:
      - choice: "sup of a signed quantity"
        reading: "sup of the absolute value"
        evidence: "the ratio form used in the proof and in Theorem 1"
      - choice: "the weights P^{ex,b}"
        reading: "those of Definition 5"
        evidence: "the proof cites it"
  - label: "Claim 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{align*}
      \sup_{\|h - s \nmt = o(1), s, h \in K} (P_t - P) (F(\betast + \ept h ) - F(\betast  + \ept s))
      = o_p(\ept / \sqrt t)
      \\
      \sup_{\|h - s \nmt = o(1), s, h \in K} (\Pexbt - P_t) (F(\betast + \ept h ) - F(\betast  + \ept
      s))
      = o_p(\ept / \sqrt t)
      \end{align*}
    inherits: ["Assumption 2"]
    depends_on: ["Claim 1"]
    readings: []
  - label: "Claim 3"
    kind: "result"
    source: "own"
    statement: |
      \begin{align*}
      \sup_{h \in K} P_t ( F(\betast + \ept h) - F(\betast) - \ept h \tp D\st(\cd) - \ept \sq h \tp
      \cH h ) = o_p(\ept / \sqrt t + \ept \sq)
      \end{align*}
    inherits: ["Assumption 2"]
    depends_on: ["Claim 1"]
    readings:
      - choice: "the quadratic term"
        reading: "printed without the factor 1/2; the intended term has it (finding 5)"
        evidence: "the remainder defined in the proof has the factor, and Theorem 10 uses it"
  - label: "Theorem 9"
    kind: "result"
    source: "own"
    statement: |
      Assume $H(\cd)$ is four times continuously differentiable in a neighborhood of $\betast$.
      Consider the finite difference estimate defined in \cref{eq:def_Gb_H} with differencing
      stepsize $\eta_t = o(1)$ and $\eta_t\sqrt t \to \infty$.
      For some intermediate quantity $\check H _{k\ell}$, it holds
      $    \hat \cH_{k\ell}  - \check \cH_{k\ell}=   o_p(\eta_t\sq + \tfrac{1}{\sqrt{t\eta_t\sq}}) +
      O_p(\frac{1}{\sqrt{t}})
      $,
      $    \E[(\check \cH_{k\ell} - \cH_{k\ell})\sq] =
      { \Theta(\eta_t ^ 4 + \frac{1}{t\eta_t\sq} )}+ o(\eta_t^4 + \frac{1}{t\eta_t\sq})
      $
      where the $O_p(1/\sqrt t)$ part does not depend on $\eta_t$.
    inherits: ["Assumption 2"]
    depends_on: ["Claim 2"]
    readings:
      - choice: "the intermediate quantity"
        reading: "the same second difference taken at beta* instead of beta^gamma"
        evidence: "the first display of the proof"
      - choice: "Theta"
        reading: "bounded above and below by positive multiples"
        evidence: "the usual meaning; the proof claims a positive limit for the second moment"
  - label: "Claim 4"
    kind: "result"
    source: "own"
    statement: |
      $X_t(h) \rightsquigarrow (\topw)G\tp h + \frac 12 h \tp \cH h$ in $\ell^\infty (K)$ for any
      compact $K \subset \Rn$.
    inherits: ["Assumption 2"]
    depends_on: []
    readings:
      - choice: "hypotheses"
        reading: "eps_t to 0, eps_t sqrt t to infinity, and the Hessian estimate consistent"
        evidence: "those of Theorem 4, where the claim is stated"
      - choice: "the mode of convergence"
        reading: "conditional on the data, in probability; the unconditional limit follows by averaging bounded Lipschitz test functions and is not a separate Lean statement"
        evidence: "the second arrow is printed in parentheses"
  - label: "Theorem 10"
    kind: "result"
    source: "own"
    statement: |
      $T^b  \topw - \inf_{h \in \Rn}
      ( G \tp h + \frac12 h\tp \cH h) =: T^{b,\infty}$, and
      $ T^\gam(\betast, \deltast)
      \tod -\inf_{h \in \B_\kappa }
      ( G \tp h + \frac12 h\tp \cH h) =: T$.
      For all $\kappa \in (0, \infty)$, $T^\infty \leq_{st} T^{b,\infty}$.
      When $\kappa = \infty$, $T^\infty = T^{b,\infty}$.
    inherits: ["Definition 3", "Assumption 2"]
    depends_on: ["Claim 3", "Claim 4"]
    readings:
      - choice: "T^infty"
        reading: "the limit printed as T"
        evidence: "Theorem 6 introduces T^infty as the limit law of T^gamma(beta*, delta*)"
      - choice: "hypotheses"
        reading: "those of Theorem 6 without the condition on the CDF"
        evidence: "it is a step in the proof of Theorem 6"
symbols:
  - name: "delta"
    meaning: "delta*_i is a leftover budget; delta_t is the threshold in Theorem 4; delta alone is a dual variable in Theorem 6"
  - name: "epsilon, eta"
    meaning: "epsilon_t is the bootstrap step; eta_t the differencing step (written epsilon in the appendix operator and in the experiments)"
  - name: "H, script H"
    meaning: "H is the population objective; script H its Hessian at beta*"
  - name: "P"
    meaning: "the diagonal projection in Equation (8), the expectation operator in the proofs, and P_j a projection in Equation (24)"
  - name: "I_=, I_=>, I_==, I_<"
    meaning: "unpaced buyers; unpaced with leftover budget; unpaced without (degenerate); paced"
  - name: "T^infty, T"
    meaning: "both denote the limit of T^gamma(beta*, delta*)"
```

## Findings

### 1. The variance rate of the Hessian estimate, and the recommended step (moderate)

*Printed.* Theorem 9: `E[(Ȟ_kl − H_kl)²] = Θ(η⁴ + 1/(tη²))`, where `Ȟ` is the second difference of
`H_t` at `β*`. Theorem 5 gives `Ĥ_kl − H_kl ≍ η² + 1/(η√t)`, and Section 4.4 concludes that
`η ≍ t^(-1/6)` is optimal.

*The error.* `Ȟ_kl = P_t d/(4η²)`, with
`d = F(β*+η(e_k+e_l)) − F(β*+η(−e_k+e_l)) − F(β*+η(e_k−e_l)) + F(β*−η(e_k+e_l))`. The proof shows
that `η⁻² E[(F(β*+η(e_k+e_l)) − F(β*))²]` has a positive limit and concludes `E[d²] = Θ(η²)`. But
`F(θ, ·)` is differentiable at `β*` for almost every item, and the four directions, with their
signs, sum to zero. So `d/η → 0` almost surely, `|d/η|` is bounded, and `E[d²] = o(η²)` in every
market that satisfies Assumption 2.

*What is true.* The logarithms are deterministic, so only `f = max_i β_i v_i` contributes to the
variance. For `k ≠ l` the maximum has decreasing differences, so its four-point difference
satisfies `−2ηv̄ ≤ d_f ≤ 0`. For `k = l` convexity gives `0 ≤ d_f ≤ 2ηv̄`. Either way
`E[d_f²] ≤ 2ηv̄ |E d_f|`, and `E d_f = 4η² Δ` with `Δ` the second difference of `E f`. Therefore, for
every `t` and every `η` small enough to keep the points positive,

    Var(Ȟ_kl) ≤ v̄ |Δ| / (2tη).

No smoothness is needed. Under Assumption 2, `Δ` converges to the Hessian entry of `E f`, so the
variance is `O(1/(tη))`.

*Consequences.* As upper bounds, the printed rates are true; what fails is the exact order, and with
it the best step. The printed `Θ` fails in every market whenever `η = o(t^(-1/6))`, a range the
theorem allows (it asks only for `η√t → ∞`). It also fails at any step if the fourth-derivative
bias term vanishes, for example when buyers `k` and `l` never compete and `Ȟ_kl` is exactly 0. Balancing `η⁴` with `1/(tη)` gives `η ≍ t^(-1/5)` and mean
squared error `t^(-4/5)`; the recommended `t^(-1/6)` gives `t^(-2/3)`.

*Witness.* Two buyers, `v = (1, 2u)` for the item `u`, uniform on `[0, 1]`, budgets `(2/5, 3/5)`.
The supply has no atoms, mean values are 1, and budgets sum to 1. Near `β* = (4/5, 4/5)`,
`E f = β_2 + β_1²/(4β_2)`, so the dual objective is smooth, and both buyers are paced. The mean
squared error lies between `(η⁴ + 1/(tη))/60` and a constant times `η⁴ + 1/(tη)` for every `t` and
small `η`. At `η = t^(-1/4)`, which the theorem allows, its ratio to the printed rate tends to 0. The
ratio of the error at `t^(-1/5)` to that at `t^(-1/6)` tends to 0, and no step beats order `t^(-4/5)`.
(`simulate.py` uses budgets `(1/2, 3/4)` and `β* = (1, 1)`; there the feasible `Ĥ_12` has mean
squared error 0.00066 at `t = 10⁴` and `η = t^(-0.4)`, where `η⁴ + 1/(tη²)` is 0.158.)

*The estimator at `β^γ`.* The first display of Theorem 9 holds: `√t η (Ĥ − Ȟ) → 0` in probability
when `η → 0` and `√t η → ∞`. This is weaker than what the step `t^(-1/5)` needs. When `tη³ → ∞`, which
that step satisfies, also `√(tη) (Ĥ − Ȟ) → 0`, so `Ĥ − 𝓗 = O_p(η² + 1/√(tη))`. The proof replaces the
uniform Claim 2 with convexity: at scale `1/√t` the four terms are convex in the direction, and
pointwise mean square bounds become uniform on balls. The condition `tη³ → ∞` is sufficient but not
necessary. Only items near a tie contribute to `Ĥ − Ȟ`, and a maximal inequality with
their envelope shows, by hand only, that `√t η → ∞` is enough when `H` is `C³`; Lean has only the
version with `tη³ → ∞`.

*Theorem 5 is refuted for `Ĥ` itself.* If `tη³ → ∞` and `√t η³ → 0`, for example `η = t^(-1/4)`, then
`(Ĥ − 𝓗) / (η² + 1/(√t η)) → 0` in probability in every market with a `C⁴` objective, because
`√t η (η² + 1/√(tη)) = √t η³ + √η`. So the printed `≍` fails there for the paper's estimator, and not
only for `Ȟ`. In the two-buyer market, for its sampled pacing and Fisher equilibria, all the
conditions of the theorem hold.

*Section 4.4 is refuted for `Ĥ` too.* In the two-buyer market, `η = t^(-1/6)` gives
`t^(1/3) (Ĥ_12 − 𝓗_12) → −125/128` in probability: the bias is `−(125/128) η²` to leading order, the noise
is `O_p(t^(-5/12))`, and `Ĥ − Ȟ = o_p(t^(-1/3))`. With `η = t^(-1/5)`, `t^(1/3) (Ĥ − 𝓗) → 0` for every
entry, since the error is `O_p(t^(-2/5))`. These are statements about orders in probability; Lean has
no lower bound for `Ĥ` over all steps, only for `Ȟ` (`stepMarket_mse_lower_bound`).

*Agreement with Liao and Kroer (2406.15522).* That paper uses the same estimator and claims only
consistency for `η → 0` and `√t η → ∞`; `Economics/Market/NumericalHessian.lean` proves that. It
states no rate and no optimal step, so nothing there conflicts with this finding.

*Severity.* Moderate rather than major: the bootstrap theorems only need `Ĥ` consistent, and
`t^(-1/6)` is consistent. A reader choosing a step from Section 4.4 gets a slower rate. (The
experiments of Appendix B.2 use `t^(-0.4)`, which is not the printed advice either.)

*Checked in.* Lean: `stepMarket_mse_bounds`, `stepMarket_printed_rate_fails`,
`stepMarket_ratio_tendsto_zero`, `stepMarket_mse_lower_bound`, `oracle_hessian_mse`,
`feasible_sub_oracle_pacing`, `feasible_hessian_rate_pacing`, `feasible_printed_rate_pacing`, and the
last three for the Fisher market; `stepMarket_feasible_printed_rate_fails` and
`stepMarket_feasible_step`.
Also `proof_check.py` part 1 and `simulate.py` part (a).

### 2. The moment condition on the weights must be uniform in `t` (minor)

*Printed.* Definition 5 (3): "`W_1` has finite `(2+ε)` moment for some `ε > 0`."

*Witness.* Fix `c > 0`. Pick `J` uniformly, set `W_J = 1 + c√t` and the other weights to
`1 − c√t/(t−1)`. The weights are exchangeable, nonnegative for large `t`, sum to `t`, and have
`(1/t)Σ(W_τ−1)² = c²(1 + 1/(t−1)) → c²`. Every moment is finite for each `t`. Take one buyer with
`b = 1` and values 1/2 or 3/2 with probability 1/2, so `β* = 1` and `β^γ = 1/v̄^t`. Then
`√t(v̄^{ex} − v̄^t) = c(v_J − v̄_{−J})`, where `v̄_{−J}` averages the other items, so the conditional
law of `√t(β^{ex} − β^γ)` tends to the uniform law on `{−c/2, c/2}`. Theorem 1 claims `N(0, c²/4)`.
Here `E[W_1^{2+ε}]` grows like `t^(ε/2)`.

*Repair.* Ask for `sup_t E[W_{t,1}^{2+ε}] < ∞`. This is the natural reading for weights that change
with `t`, but it is stronger than what is printed, so Definition 5 has the verdict `corrected`. Lean: `isExchangeableWeights_spike` and
`not_hasUniformWeightMoment_spike`; the two-point limit is not in Lean. Part 2 of
`proof_check.py`.

### 3. Theorem 2 is true, but the proof refutes the wrong mode of convergence (minor)

The proof uses the law of the iterated logarithm: almost surely there is a subsequence, depending
on the data, with `√t_k (1 − v̄^{t_k}) ≥ c`, along which the bootstrap law stays away from
`min{Z, 0}`. That rules out convergence for almost every data sequence. The paper defines
consistency as convergence of the bounded Lipschitz distance to 0 in probability, and a sequence
can tend to 0 in probability while failing to do so along random subsequences almost surely.

*Repair, which also drops the iterated logarithm.* Let `z_t = √t(1 − v̄^t)` and let `T_t` be
`√t(β^b − β^γ)`. If the conditional law of `T_t` converged in probability to a fixed law `ν`, then
`(z_t, T_t)` would converge to `N(0, σ²) ⊗ ν`. But the pair converges to `(Z_1, D)` with
`D = min{Z_1+Z_2, 0} − min{Z_1, 0}`. On `Z_1 > 0` we have `D ≤ 0`, so `ν(0, ∞) = 0`. On `Z_1 < 0 < Z_2` we
have `D > 0`, and this event has positive probability: a contradiction. So the conditional laws have
no limit at all, which proves both Theorem 2 and finding 4. Lean: `multinomial_bootstrap_fails`,
`not_condLawTendsto` (all exchangeable weights with a uniform moment bound), and the witness
`oneBuyer_bootstrap_witness`.

If `Var(v_1) = 0`, all quantities are 0 and the bootstrap is consistent. That is a degenerate case:
it goes in the ledger.

### 4. The conditional limit displayed in Section 4.2 (minor)

*Printed.* `√t(β^b − β^γ)` converges, in the conditional sense, to `min{Z_1+Z_2, 0} − min{Z_1, 0}`
with `Z_1`, `Z_2` independent.

*What is true.* This is the limit of the unconditional law. Given the data, the law is close to that
of `min{z + Z_2, 0} − min{z, 0}`, with `z = √t(1 − v̄^t)` fixed by the data. It depends on `z`: near 0
for large positive `z`, near `N(0, σ²)` for large negative `z`. Both events keep positive
probability, so no fixed law is a conditional limit in probability. The correct statement is joint:
`√t(1 − v̄^t)` and `√t(v̄^t − v̄^{t,b})` converge to independent normals. `simulate.py` part (b) shows
the conditional mean of a test function moving with `z` (`v` exponential, `t = 2000`). Lean:
`tendstoInDistribution_joint` and `not_condLawTendsto`.

### 5. The factor 1/2 in Claim 3 (minor)

With one buyer, `v = 1`, `b = 1`, `F = β − log β`, and `β* = 1`, the left side of Claim 3 is
deterministic: `ε h − log(1 + ε h) − ε² h² = −ε² h²/2 + O(ε³)`, which is not `o(ε²)`. With the factor
the claim holds, uniformly over bounded sets of directions, for every `ε_t → 0`. (The printed claim
fails only when `ε_t √t` does not tend to 0, since the error is compared with `ε_t/√t + ε_t²`.) The proof's remainder `r_{2,F}` has the factor, and Theorem 10 uses the right expansion. Lean:
`tendsto_localError_printed` and `claim_3_uniform`.

### 6. Theorem 8 omits consistency of the Hessian estimate (minor)

The statement has only `ε_t √t → ∞` and `ε_t ↓ 0`, and nothing constrains the differencing step.
The proof says "Also `Ĥ → H`". Theorems 3.2 and 4 assume it. With one buyer, `b = 1`, `E v = 1`, and a
fixed step 1/4, the estimate tends to `4 log(4/3) ≈ 1.151` instead of 1, and the limit variance is
off by the factor `1.151⁻²`. Add the hypothesis.

### 7. The formal definition of a finite Fisher market (minor)

Definition 6 restricts demand to `0 ≤ x_i^τ ≤ 1`. Definition 1 has no such cap and says so. With the
cap, take two items with `σ = 1/2`, budgets `(1/2, 1/2)`, values `(1, 0)` and `(1, 1)`. Prices `(1, 1)` give
`β = (1, 1)`. Prices `(3/2, 1/2)`, with the first item split 2/3 and 1/3, are also an equilibrium,
with `β = (3/2, 3/4)`. So `β^γ` is not determined, and Equation (4) fails for the second. The informal
Definition 2 is the right one. This is the "supply-aware" equilibrium of Kroer et al.;
`Economics/Market/Fisher.lean` has both notions (`IsEquilibrium` with the cap, `IsWalrasian`
without). The price vector is also printed in `R^n_+` instead of `R^t_+`. Lean:
`cappedLFM_counterexample`.

### 8. Lemma 1 and Definition 9 (minor)

*Lemma 1.* On the real line let `Z_t = Z = 1 − 1_{x=0}` and `Y_t(x) = min{1, t|x − 1/t|}`. Both are
proper and lower semicontinuous. `Y_t` epi-converges to `Y = 1 − 1_{x=0}`. But `Z + Y_t ≥ 1`
everywhere, while `(Z + Y)(0) = 0`, so `Z + Y_t` does not epi-converge to `Z + Y`. Slutsky's theorem
needs addition to be continuous, and it isn't on this space. *Repair:* assume that `Y_t` is finite
and converges locally uniformly in probability to a continuous `Y`. The application the paper has
in mind (a locally uniform limit plus the indicator of a set) satisfies this.

*Definition 9.* For the deterministic `Z_t(x) = min{1, t|x − 1/t|}` with limit `Z` as above, take
the rectangle `[−1, 0]`. There `inf Z_t = 1` for all `t` and `inf Z = 0`, so the first condition
fails, although `Z_t` epi-converges and the second condition holds. The first condition is
strictly stronger. So the two printed forms differ, and the paper's "equivalently" is wrong. Lean takes
the second, the chain of inequalities, as the definition. No theorem of the paper uses either. Lean: `lemma_1_counterexample` and
`definition_9_counterexample`, with the paper's metric. The repair of Lemma 1 is by hand only.

### 9. The numerical bootstrap objective is not convex (minor)

The weights in (14) are `1 + ε_t√t(W_τ − 1)`, which is negative for `W_τ = 0` once `ε_t√t > 1`, and
`ε_t√t → ∞`. A negative weight on a maximum is concave. With two buyers, two items,
`W = (2, 0)`, and `ε_t√t = 2`, the objective is not convex (`proof_check.py`, part 6); with one buyer
a total weighted value below 0 makes it unbounded below on the positive orthant. So (14) is not an
Eisenberg-Gale program, contrary to Appendix A.5's "it requires solving EG programs", and a
solver can return a local minimum. The verification of condition (ii) argues from convexity of the
bootstrap objective `P^b F`, which is a different function.

*Repair of the consistency step.* `f` is homogeneous of degree 1, so
`sup_{|β|=1} |ε_t√t(P^b − P_t) f| = O_p(ε_t)`, while `P_t f` is bounded below on the unit sphere of
the positive orthant with probability tending to 1. That gives existence, compactness, and then
consistency.

The Lean proof takes a related route. It compares the bootstrap objective with the population
objective at every distance from `β*` at once: the population objective grows at least like the
smaller of a quadratic and a linear function, the weighted remainder is bounded at every dyadic
distance by chaining, and the solution is then within `O_p(ε_t)` of `β*`. The same maximal inequality,
which also proves Claims 1 and 2, gives the local quadratic expansion uniformly over bounded sets. Lean: `numerical_pacing`, `numerical_fisher`.

### 10. The support of the limiting normal (nit)

With values `(2, 0)` on half of the items and `(0, 2)` on the other half, both buyers win and
Assumption 2 holds, but the covariance of `∇F` is `[[1, −1], [−1, 1]]` and `G` lives on a line. Only the inclusion of
the support in `{g : g_i = 0 if i wins nothing}` is true. Nothing uses the equality. Lean:
`IsLimitFPPE.support_subset` and `support_counterexample`.

### 11. Slips in proofs (nit)

- Theorem 1, Step 3 compares `β^b` with `β* + Δ` where `Δ = Δ^b + Δ^γ`; the minimizer of the
  quadratic is `−Δ`. As printed the second equality is off by `2‖Δ‖²`, which is not `o_p(1/t)`. With
  `β* − Δ` the display and the conclusion are right.
- Theorem 1, Step 2 writes `o_p(1)` for terms that Claim 1 bounds by `o_p(t^(-1/2))`; the rate
  `O_p(t^(-1/2))` needs the latter.
- Theorem 7: the Lipschitz constant `v̄ + 2√n` presumes a normalization of values and budgets that
  the paper doesn't state. Take one buyer with `b = 10` and `v = 0` with probability 1/10, `v = 10`
  otherwise. Then `E v = 9` and `β* = 10/9`, and at an item with `v = 0` the slope at `β*/2` is −18,
  larger in absolute value than `v̄ + 2 = 12`. Without the normalization `β*_i` can also exceed 1, as
  here, so the box `∏[β*_i/2, 1]` need not contain `β*`. With mean values 1 and budgets that sum to 1,
  every `β*_i` and every utility `b_i/β*_i` is at most 1, and the paper's constant and box are right.
  Otherwise any finite constant on any compact neighborhood does. (`proof_check.py`, part 8.)
- Theorem 4: the estimated cone has `(1 − β*_i)/δ_t`, where the change of variables gives
  `(1 − β*_i)/ε_t`. The event that the distance of cones exceeds a level is contained in, not
  equal to, the event of a wrong index set.
- Claim 4: `‖β^γ − β*‖ = o_p(ε_t²)` should have the norm squared.
- Example 6, details: the denominator of `Q_2` is `(H⁻¹)_11`, not its square, and `B h_1` is
  `Z_i √((H⁻¹)_ii)`, not `Z_i/√((H⁻¹)_ii)`. The conclusions are right.
- Section 4.1: "is always negative" should be "is never positive". In the one-buyer example
  `β^γ = 1` with probability near 1/2.
- The remark after Theorem 1 (`maintext.tex:396-397`) allows errors in the objective of order
  `o_p(1/n)`. `n` is the number of buyers; the rate should be `o_p(1/t)`. With that rate the remark is
  right (`exchangeable_bootstrap_approx`).
- Appendix, comparison of the bootstraps (`tech_lemma.tex:193`): "the numerical bootstrap requires
  estimation of the Hessian" should say the proximal bootstrap. The numerical one does not use it.
- Proof of Theorem 2 (`proofs.tex:475-478`): the upper limit in the law of the iterated logarithm is
  `sd(v_1)`, not 1. The conclusion `P(A_c) = 1` only needs it to be positive.

### 12. Remarks

- **Theorem 6, the condition on the CDF.** It can be dropped unless `Cov ∇F(·, β*) = 0`. As a
  function of `g`, `T(g) = sup_{|h| ≤ κ} (−gᵀh − hᵀHh/2)` is convex, is 0 at 0, and is positive
  elsewhere. So it is strictly increasing along rays from 0, each positive level set meets a ray
  once, and it is null for a nonzero centered Gaussian. The quantile is positive because `G ≠ 0`
  almost surely. This answers part of the paper's "Future Directions". Verified by hand.
- **Equation (24)** sums over all optimal candidate programs. If two feasible candidates tie, their
  solutions are equal and the sum doubles it: `H = I`, `I_== = {1}`, `G = (0, 1)` gives `(0, −2)` for
  `(0, −1)`. The set of ties is null when the law of `G` gives probability zero to hyperplanes. The
  paper doesn't state this, and finding 10 shows that the covariance can be singular, so the sum form
  is `conditional`. The argmin form holds for every `G`.
- **Example 4** needs nonnegative, nonconstant weights, which Definition 5 implies. If `w` can be 0,
  all `t` draws are 0 with positive probability and `w / w̄` is undefined; the Lean version sets the
  weights to 1 there.

## Unsettled

- I did not open the cited sources. The claims that Theorems 4.1 and 4.2 of Hong and Li (2020) and
  the argument of Li (2023) apply rest on the paper's restatement. The paper says that a condition of
  Hong and Li looks wrong as printed there (Appendix D.3, footnote to item xi); I did not check that.
- Coverage in Theorem 6 when `Cov ∇F(·, β*) = 0`, which its hypothesis excludes.

## Assumption ledger

Rows marked "in Lean" are hypotheses of the statements; the others are not used there.

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| all | `b_i > 0`; values measurable, nonnegative, and bounded; items i.i.d. from `P` | the objective is finite and strictly convex | stated in the paper |
| LFM results | `β*` is a minimizer with positive coordinates | a buyer who values nothing has no minimizer | implied by the setting |
| Theorem 1 | `β^b` minimizes the weighted dual up to `o_p(1/t)` with probability tending to 1 | a buyer can lose every item of positive value in the resample, so a minimizer need not exist | in Lean; weaker than the paper's exact minimizer |
| Theorems 3.2, 4, and 8 | `β^b` solves the proximal program up to `o_p(ε_t²)` with probability tending to 1 | same form; exact solutions qualify | in Lean; weaker than the paper's exact minimizer |
| Theorems 1, 3.2, 4, and 8 | given the data, `β^b` is measurable in the weights | the conditional law must exist | in Lean; regularity |
| Theorems 3.2, 4, 6, 8, and 10, Claim 4 | the subgradients at `β^γ` are measurable functions of the data | any selection is allowed; `firstWinnerGrad` is one | in Lean; regularity |
| Theorem 8 | `β^γ` is measurable for large `t` | the sampled Fisher market can lack an equilibrium on a small event | in Lean; regularity |
| Theorem 1, approximate form | `β^γ` minimizes the sample objective up to `o_p(1/t)` | the remark after the theorem, with `1/n` read as `1/t` | in Lean; weaker than an exact equilibrium |
| Theorems 3.1 and 7 | `β^b` minimizes the numerical objective up to `o_p(ε_t²)` with probability tending to 1 | the objective is not convex, and on the orthant (Theorem 7) a minimizer can fail to exist for a fixed sample | in Lean; weaker than the paper's exact minimizer |
| Theorems 3.1 and 7 | given the data, `β^b` is measurable in the weights | the conditional law must exist | in Lean; regularity |
| Theorems 3.1 and 7, for general exchangeable weights | `sup_t E[W_{t,1}^p] < ∞` for some `p > 2` | finding 2 | in Lean; true for the paper's multinomial weights |
| Theorem 1 | `sup_t E[W_{t,1}^p] < ∞` for some `p > 2` | finding 2 | in Lean; omitted by the paper |
| Theorems 3.2, 4, 6, 8, and 10, for general exchangeable weights | the same moment bound | finding 2 | in Lean; true for the paper's multinomial weights |
| Theorem 4 | the threshold is positive for large `t`, in place of `√t δ_t → c` in `(0, ∞]` | implied by the paper's condition | in Lean; weaker than the paper's |
| Theorems 6 and 10 | the infimum in `T^γ` is over the ball intersected with positive multipliers, and is 0 by convention where unbounded below | the objective has `log β_i`; the second case has vanishing probability | in Lean; reading |
| Theorem 6 | `c^b` is the left quantile of the conditional law, and `C^γ` carries the constraints on `(β, δ)` | they hold exactly at `(β*, δ*)` | in Lean; reading |
| Claim 1 | almost no item is tied at `β*` | the remainder of the maximum is small only off ties | in Lean; implied by Assumption 2 |
| Theorem 2, Section 4.2 (no conditional limit) | `Var(v_1) > 0` | otherwise both laws are the point mass at 0 | in Lean; degenerate case |
| Section 4.2, for general exchangeable weights | moments of an order above two, bounded over `t` | finding 2 | in Lean; true for multinomial weights |
| Theorem 2, Section 4.2 | `β^γ` and `β^b` solve programs (6) and (12) for every sample | the solutions exist and are unique (`isBoxMin_sample`, `isBoxMin_weighted`) | in Lean; stated in the paper |
| Theorem 8 | the Hessian estimate converges in probability to `H` | finding 6 | in Lean; stated elsewhere in the paper |
| Theorem 8, numerical form | `η_t → 0` and `√t η_t → ∞` for the differencing step | make the numerical Hessian estimate consistent | in Lean; stated in the paper for Theorem 5 |
| Theorem 6, for general exchangeable weights | the weights have limit variance `c = 1` | otherwise the bootstrap law has the wrong scale | in Lean; true for multinomial weights |
| Theorem 10, dominance | `H` is positive definite | implied by positive budgets | in Lean; implied by the setting |
| Claim 4, for a general estimator | `√t (β^γ − β*) = O_p(1)` | the claim is about directions at scale `1/√t` | in Lean; proved for the sampled equilibria |
| Theorem 6 | `Cov ∇F(·, β*) ≠ 0` could replace the condition on the CDF | remark 12 | by hand only; Lean keeps the paper's condition |
| Example 4 | `w ≥ 0`, `Var w > 0` | Definition 5 (2) and (4) | in Lean; implied by the setting |
| Equation (24), sum form | the law of `G` gives probability 0 to hyperplanes | ties are counted twice | in Lean; omitted by the paper |
| Theorem 5, corrected | `H` is `C⁴` near `β*` | "regularity conditions" of the statement, spelled out in Theorem 9 | in Lean |
| Theorem 5, corrected | `tη³ → ∞` | makes `Ĥ − Ȟ` of smaller order than `1/√(tη)`; true at `t^(-1/5)`. It is sufficient but not necessary: by hand, `√t η → ∞` is enough | in Lean; added by the correction |
| Theorem 5, refutation in general | `tη³ → ∞` and `√t η³ → 0` | the printed rate is then dominated by its second term, which is too large | in Lean; the step `t^(-1/4)` satisfies it |
| Claim 4 at the Fisher multipliers | `β^γ` is measurable for large `t` | as in Theorem 8 | in Lean; regularity |
| Equation (5) | the sampled multipliers are measurable | the sampled market can lack an equilibrium on a small event | in Lean; regularity |

## What is formalized

The companion paper by the same authors (arXiv:2406.15522) is in this library. Its markets have a
finite measure of items as supply, so the population and the sample are the same definitions at two
measures. Definitions 1 to 4 and 7, Equations (4), (5), (6), and (8) are reused from
`Economics/Market/`. New in part A:

- `Economics/Market/HessianEstimate.lean`, `HessianRate.lean`: the variance bound for the second
  difference, and the rate at estimated multipliers. `SequenceExistence.lean`: equilibria of all
  sampled markets can be selected.
- `Statistics/Asymptotics/SecondDifference.lean`, `ConvexProcess.lean`: the bias, and pointwise to
  uniform convergence for convex processes.
- `Statistics/Resampling/ExchangeableWeights.lean`, `IndependentWeights.lean`: Definition 5 and
  Examples 2 to 4.
- `Optimization/ConeQuadratic.lean`: Equation (10).
- `Papers/LiaoKroerBootstrap/`: `Setting.lean` (assumptions, Definition 6, Claim 3, the support),
  `HessianExample.lean` and `HessianTheorem.lean` (finding 1), `LimitExamples.lean` (Examples 1, 5,
  and 6, and Equation (24)), `SpikeWeights.lean`, and `EpiConvergence.lean`.

`Economics/Market/OneBuyer.lean` holds lemmas on one buyer moved from the folder of 2406.15522, and
the selection of pacing equilibria there now calls `SequenceExistence.lean`.

New in part B:

- `Statistics/Resampling/ConditionalLaw.lean`: `CondLawTendsto`, the paper's consistency (bounded
  Lipschitz distance to zero in probability), and the joint limit that it implies.
- `Statistics/Resampling/PermutationCLT.lean`, `ExchangeableCLT.lean`: the conditional central limit
  theorem for exchangeable weights and bounded data, scalar and multivariate.
- `Economics/Market/WeightedSample.lean`: the dual objective with weighted items.
- `Papers/LiaoKroerBootstrap/OneBuyerBootstrap.lean`: Theorem 2 and Section 4.2.

New in part C (general tools):

- `Statistics/Resampling/ConditionalSlutsky.lean`: `jointLaw`, one probability space for the data
  and the weights of every sample size; Slutsky's lemma, continuous mappings, and tightness for
  conditional laws in probability.
- `Statistics/Resampling/ExchangeableVariance.lean`: given the data, a bootstrap sum has second
  moment at most `2 E(W_1 − 1)²` times the average of the squared terms.
- `Optimization/ConeStability.lean`: near-minimizers of a perturbed quadratic program over a set
  that is locally close to a sign cone. It covers the box, the estimated cone of Theorem 4, and the
  orthant.
- `Statistics/Resampling/ProximalBootstrap.lean`: the conditional limit of a quadratic program with
  estimated data, allowing approximate minimizers.
- `Statistics/Asymptotics/QuadraticArgmin.lean`: minimizers of objectives with a quadratic expansion
  at random points. No uniform convergence is assumed.
- `Economics/Market/BootstrapGradient.lean`: the conditional limit of `G^b` for any subgradients at
  `β^γ`. `WeightedExpansion.lean`: the quadratic expansion of the bootstrap objective.

New in part D:

- `Economics/Market/ConstrainedLimit.lean`: Section 4.1, the limit of `β^γ` with degenerate buyers.
- `Statistics/Asymptotics/QuadraticValue.lean`: the value of a quadratic program over a convex set,
  and of objectives with a quadratic expansion.
- `Statistics/Resampling/QuantileCoverage.lean`: coverage when the threshold is the quantile of a
  conditional law whose limit dominates that of the statistic.
- `Papers/LiaoKroerBootstrap/Proximal.lean`: Theorems 3.2, 4, and 8. `Lagrangian.lean`: Claim 4 and
  Theorems 6 and 10. `ExchangeableBootstrap.lean`: Theorem 1. `LocalClaims.lean`: Claims 1 to 3.
  `ProximalWitness.lean` and `LagrangianWitness.lean`: witnesses in a market with one buyer, all
  with limits of positive variance.

Added after the reviews:

- `Probability/EmpiricalProcess/LipschitzClass.lean`: a maximal inequality for weighted sums of
  independent terms over a class that is Lipschitz in a finite-dimensional parameter, from PaperLib's
  form of Dudley's theorem.
- `Statistics/Resampling/ExchangeableProcess.lean`: the same for sums with exchangeable weights,
  uniformly over bounded sets and over all dyadic distances.
- `Economics/Market/BidProcess.lean`: the Lipschitz classes of the maximum bid and its remainder, and
  growth of the dual objective away from `β*`.
- `Papers/LiaoKroerBootstrap/NumericalBootstrap.lean`: Theorems 3.1 and 7, with a witness.
  `LocalClaims.lean` now has Claims 1 and 2 uniformly over directions, and Claim 3 without a condition
  on `t ε_t²`.
- `Papers/LiaoKroerBootstrap/Unpaced.lean`: Section 4.1, buyers with leftover budget.
- `Papers/LiaoKroerBootstrap/FeasibleSteps.lean`: Theorem 5 and Section 4.4 refuted for `Ĥ`.
- `ExchangeableBootstrap.lean`: Theorem 1 with an approximate `β^γ`. `Lagrangian.lean`: Claim 4 at the
  pacing and Fisher multipliers, with the numerical Hessian.

The theorems for multinomial weights are proved for exchangeable weights, with the constant `c`.
Theorems 3.2, 4, 6, and 8 are stated for any consistent Hessian estimate, and again for the paper's
numerical estimate, whose consistency is then proved and not assumed.

In `Economics/Market/VarianceEstimation.lean`, from the companion paper, the consistency proof of the
numerical Hessian is now a general lemma for multipliers within `O_p(1/√t)` of the limit. The FPPE
statement there is unchanged. The Fisher case is used in Theorem 8.

### Verdicts

`Paper.lean` has them. For the theorems and claims: Theorem 1 `conditional` (minor, finding 2),
Theorem 2 `conditional` (minor), Theorems 3.1, 3.2, 4, 6, 7, and 10 and Claims 1, 2, and 4 `asStated`,
Theorems 5 and 9 and Section 4.4 `corrected` (moderate), Theorem 8 `conditional` (minor, finding 6),
and Claim 3 and Definition 5 `corrected` (minor).

## What is not formalized, and why

- **Definition 10**, because its measurability conditions are not specified and no theorem here
  needs weak epi-convergence.
- **Repair of Lemma 1** (by hand, finding 8).
- **A lower bound for `Ĥ` over all steps.** Section 4.4 is refuted for `Ĥ` by comparing two steps; that
  no step beats `t^(-4/5)` in mean square is proved for `Ȟ` only.
- **The remark at `maintext.tex:396` beyond Theorem 1.** An approximate `β^γ` is allowed there only in
  Theorem 1. The other theorems take the exact equilibrium of the sample, as the paper does.
- The experiments (numbers only).

## Upstream search

Logs in `~/data/experiment-lib/logs/upstream-search/`, prefix `2026-12-27-liao-kroer-bootstrap-`:
`boot`, `epi`, `clt`, `fd`, `perm`, `condslutsky`, and `quantile`. Run from the main checkout, which has all libraries.

**Present in this library, from the companion paper** (used)

- *Markets, equilibria, duality:* `Economics/Market/LimitMarket.lean` (`IsLimitLFM`, `IsLimitFPPE`),
  `Continuum/`, and `ObservedFisher.lean`; for general item spaces.
- *Limit laws of `β^γ`:* `IsLimitLFM.tendstoInDistribution_multipliers` and
  `IsLimitFPPE.tendstoInDistribution_pacing`, `Economics/Market/MarketCLT.lean`.
- *Consistency of the numerical Hessian:* `IsLimitFPPE.tendstoInMeasure_hessianHat`,
  `Economics/Market/VarianceEstimation.lean`. No rate, hence `HessianRate.lean`.

**Present** (statements read)

- *Conditional bootstrap CLT, multivariate, multinomial resampling:*
  `ProbabilityTheory.ae_tendstoInDistribution_bootstrap_finiteMean_multivariateGaussian`, PaperLib
  `Statistics/Resampling/BootstrapCLTExt.lean`. For almost every data sequence, finite second
  moments, singular covariance allowed. Scalar versions are in `BootstrapCLT.lean`
  (`bickelFreedman_ae_tendstoInDistribution_sampleMean`).
- *Bounded Lipschitz distance and weak convergence:* `MeasureTheory.boundedLipschitzDist`,
  `tendsto_boundedLipschitzDist_iff_tendsto`, TauCeti
  `MeasureTheory/Measure/BoundedLipschitzDist.lean`.
- *Combinatorial CLT with an explicit bound:*
  `ProbabilityTheory.bolthausen_combinatorial_clt_gaussianReal`, PaperLib
  `Probability/SteinMethod/CombinatorialCLT/BerryEsseen.lean`.

**Present** (names and module docstrings read, statements to be read before use)

- *Triangular-array CLT:* `TauCeti.tendstoInDistribution_sum_of_lindeberg` (multivariate), TauCeti
  `Probability/CentralLimitTheorem/Multivariate.lean`; scalar in PaperLib
  `Probability/CentralLimitTheorem/LindebergFeller.lean`.
- *Moments of multinomial weights:* `covariance_resampleCount_uniformOn`,
  `variance_sampleMean_bootstrapSampleLaw`, PaperLib `Statistics/Resampling/Bootstrap.lean`.
- *Box-constrained quadratic programs:* `isBoxQPMinimizer_iff_coord`,
  `existsUnique_isBoxQPMinimizer`, PaperLib `Optimization/Control/BoxQuadraticProgram.lean`.
- *Real Moore-Penrose inverse:* `ExperimentLib/ForMathlib/LinearAlgebra/Matrix/MoorePenroseReal.lean`.
- *Cramér-Wold with varying spaces:* `TendstoInDistribution.multivariateGaussian_of_linear`,
  `ExperimentLib/ForMathlib/Probability/CramerWold.lean`.

**Partial**

- *Argmin of convex processes:* `PaperLib.Statistics.convex_argmin_tendstoInMeasure` and
  `convex_quadratic_lan_uniform_on_closedBall`, PaperLib
  `Statistics/Estimation/QuantileRegression/ConvexArgminLimit.lean`. Statements read. No constraint
  set, one probability space rather than conditional laws, and convexity required on all of `R^n`,
  where the logarithm is not defined.
- *M-estimators:* PaperLib `Statistics/Asymptotic/MEstimator.lean` and `HessianMEstimator.lean`, and
  Causalean `Stat/MEstimation/ZEstimatorCLT.lean`. By their module docstrings these cover interior
  optima, with a Hessian for the sample criterion or a linear estimating equation. The sample EG
  objective is not differentiable, and the FPPE optimum is on the boundary.
  `exists_boundary_mEstimator_nonGaussian_counterexample` shows non-normal limits at a boundary.
- *Epi-convergence:* deterministic, in PaperLib `Analysis/Convex/EpiConvergence.lean` (`EpiTendsto`,
  by sequences) and TauCeti `Topology/Semicontinuity/EpiConvergence.lean` (by Kuratowski limits of
  epigraphs). Lower approximation in probability is in PaperLib
  `Optimization/VariationalStability/StochasticEpiConvergence.lean`. The Attouch-Wets metric is in
  PaperLib `Topology/Hyperspace/AttouchWets.lean`. I found no weak epi-convergence of random
  functions.
- *Continuity of the argmin:* Berge's theorem in PaperLib `Topology/Semicontinuity/BergeMaximum.lean`
  (title only read). It treats a parametric problem, not a sequence of random programs.
  `exists_norm_sub_coneArgmin_le` is elementary and quantitative. PaperLib
  `Probability/MonteCarlo/SampleAverageConvergence.lean` has argmin stability on finite decision
  sets only (log `condslutsky`).
- *Slutsky's lemma for conditional laws:* many unconditional versions (for example TauCeti
  `MeasureTheory/Function/ConvergenceInMeasure/Slutsky.lean`, and PaperLib
  `Probability/CentralLimitTheorem/StableSlutsky.lean` for stable convergence), and
  quenched-to-annealed limits for almost sure convergence in PaperLib
  `Probability/FunctionalLimit/PathSlutsky.lean`. The paper's mode itself is
  in TauCeti `Probability/RandomLaw/TendstoInLaw.lean` (`TendstoInLawInProbability`), with
  Kolmogorov forms in `RandomLaw/KolmogorovDist.lean`; `CondLawTendsto` is the same notion for the
  image laws `(Q t).map (T t ω)` (`condLawTendsto_iff_tendstoInLawInProbability`). TauCeti has no
  Slutsky lemma, continuous mapping theorem, or joint limit for it (terms `Slutsky`, `conditional
  (law|distribution)s? given`, logs `condslutsky` and `rederivation2b`). Hence
  `ConditionalSlutsky.lean`.
- *Stochastic equicontinuity, uniformly over the class (Claims 1 and 2):* no library has it for
  exchangeable weights or for a class that shrinks with `t`. The pieces are there, and are now used:
  PaperLib `Probability/EmpiricalProcess/DudleyContinuity.lean`
  (`IsSubgaussianIncrementProcess.ae_continuous_and_bounds_of_isSeparableProcess`, Dudley's theorem
  with tail bounds for sub-Gaussian increments on a pseudometric space) and Mathlib's Hoeffding
  lemma. Given the weights, `∑ a_τ (g_y(Z_τ) - E g_y)` has sub-Gaussian increments when `g` is
  Lipschitz in `y`. `LipschitzClass.lean` does this, and `ExchangeableProcess.lean` removes the
  conditioning. What the neighbouring files give instead (statements read):
  - `EmpiricalProcess/Symmetrization.lean`
    (`integral_empiricalSupDiscrepancy_le_two_mul_of_bdd`): the expected supremum for a countable,
    bounded class is at most twice its Rademacher complexity. It is for i.i.d. averages with equal
    weights, and the complexity still has to be bounded by chaining.
  - `Shattering.lean`, `L2VCCovering.lean`, `HalfspaceVC.lean`: discrepancy bounds of order `√(d/t)`
    for indicators of VC classes of sets. The remainders here are real-valued, and the bound has no
    factor that is small when the functions are, which `o_p(ε_t/√t)` needs.
  - `Bracketing.lean`: the Glivenko-Cantelli theorem from finite `L¹` bracketing numbers. No rate.
  - `L2Bracketing.lean` (`integral_sSup_abs_normalizedWeightedProcess_le_of_compact_lipschitz`):
    chaining for `t^(-1/2) ∑ ξ_τ g_y(x_τ)` with fixed points `x_τ` and independent sub-Gaussian
    multipliers `ξ_τ`. Here the points are random and the weights are exchangeable, not independent.
  - cslib-frontier `MachineLearning/Rademacher/Dudley.lean`
    (`empiricalRademacherComplexity_lipschitz_ball_le_of_pointwise`,
    `lipschitz_ball_generalization_bound`): classes that are Lipschitz in a finite-dimensional
    parameter, but only with equal weights, and the population bound needs a finite item space.
  - `Chaining.lean`: a Dudley bound in expectation over finite sets.
  - Causalean `Stat/EmpiricalProcess/Equicontinuity/Modulus.lean`: the class-level property is a
    hypothesis (`AsymptoticEquicont`), and `empProcVec_isLittleOp_of_L2` is pointwise.
- *Quantiles under weak convergence:* TauCeti `Probability/Quantile.lean`
  (`tendsto_quantile_of_continuousWithinAt`) gives convergence at continuity points. Theorem 6 needs
  only the lower bound, without continuity, for conditional laws. Its `Measure.quantile` is used.
- *Coverage of bootstrap quantiles:* PaperLib `Statistics/Resampling/BootstrapPercentile.lean`
  (`tendsto_coverage_bootstrap_percentile_Icc`) for smooth functions of means, resampled with
  replacement, with a normal limit; and exact Gaussian cases in
  `Probability/Cdf/QuantileConvergence.lean`. Neither allows two different limits (terms `bootstrap
  (quantile|coverage|confidence)`, `liminf.*coverage`, log `quantile`). Hence
  `QuantileCoverage.lean`.
- *Eisenberg-Gale and pacing equilibria:* `ExperimentLib/Economics/Market/` and cslib-frontier
  `GameTheory/Market/EisenbergGale.lean`, for finitely many items.

**Absent**

- *Exchangeable bootstrap (Præstgaard and Wellner):* terms `Pr(ae|æ)stgaard`, `exchangeable`,
  `conditional (central limit|CLT)`, log `boot`. No match for the first; the others are arrays,
  e-values, sampling, martingale tails, and CLTs in this repo's paper folders. Now proved
  from the combinatorial CLT in `Statistics/Resampling/ExchangeableCLT.lean`.
- *Numerical and proximal bootstrap:* terms `numerical bootstrap`, `proximal bootstrap`, no match in
  any library, log `boot`.
- *Asymptotics of constrained stochastic programs (Shapiro, Geyer):* terms `Shapiro`, `Geyer`,
  `arg.?max theorem`, log `epi`. The hits are unrelated (Shapiro's lemma in cohomology,
  Rudin-Shapiro).
- *Second-difference estimate of a Hessian of a sample average:* terms `finite.?differences?`,
  `numerical (Hessian|derivative|differentiation)`, log `fd`. The hits are deterministic
  discretizations and gradient estimators.
- *Bootstrap test inversion (Beran):* term `Beran`, log `fd`. Unrelated hits.

## Statement grades

```yaml
- alias: "def_1"
  label: "Definition 1"
  grade: "matched"
  back_translation: |
    Definition. For a finite set of buyers, a measure $\mu$ on items, values $v_i$, and budgets
    $B_i$, $(x, p)$ is an equilibrium when $p$ is $\mu$-integrable and nonnegative a.e.; each
    $x_i$ is a.e. strongly measurable and nonnegative with $\sum_i x_i \le 1$ a.e.; each $x_i$ is
    an essentially bounded nonnegative bundle with $\int p x_i\, d\mu \le B_i$ and $\int v_i z\,
    d\mu \le \int v_i x_i\, d\mu$ for every essentially bounded nonnegative bundle $z$ with $\int
    p z\, d\mu \le B_i$ (no cap $z \le 1$); and $\int p (1 - \sum_i x_i)\, d\mu = 0$.

- alias: "def_1_iff"
  label: "Definition 1"
  grade: "side result"
  back_translation: |
    Let $\mu$ be finite, $v_i$ measurable with values in $[0, V]$, $\int v_i\, d\mu > 0$, and $b_i
    > 0$. Then $(x, p)$ is an equilibrium by demands (the definition of the first alias) if and
    only if there is $\beta$ with all $\beta_i > 0$ such that $x$ is priced at $\beta$: each $x_i$
    is a.e. strongly measurable, $x_i \ge 0$ a.e., $x_i(\theta) > 0$ implies $\beta_i v_i(\theta)
    = \max_k \beta_k v_k(\theta)$ a.e., $\sum_i x_i \le 1$ a.e., and $\sum_i x_i = 1$ a.e. where
    $\max_k \beta_k v_k > 0$, each buyer spends exactly $\int x_i \max_k \beta_k v_k\, d\mu =
    b_i$, and $p = \max_k \beta_k v_k$ a.e.

- alias: "def_1_exists"
  label: "Definition 1"
  grade: "side result"
  back_translation: |
    For finite $\mu$, $v_i$ measurable with values in $[0, V]$, $\int v_i\, d\mu > 0$, and $b_i >
    0$, there exist $\beta$ and $x$ such that all $\beta_i > 0$, $x$ is priced at $\beta$: each
    $x_i$ is a.e. strongly measurable, $x_i \ge 0$ a.e., $x_i(\theta) > 0$ implies $\beta_i
    v_i(\theta) = \max_k \beta_k v_k(\theta)$ a.e., $\sum_i x_i \le 1$ a.e., and $\sum_i x_i = 1$
    a.e. where $\max_k \beta_k v_k > 0$, and each buyer spends $\int x_i \max_k \beta_k v_k\, d\mu
    = b_i$.

- alias: "def_2"
  label: "Definition 2"
  grade: "matched"
  back_translation: |
    Definition. For finitely many buyers and items $j$, budgets $b$, values $v_{ij}$, and supply
    $\sigma$ per item, $(x, p)$ is an observed linear Fisher equilibrium when $p_j \ge 0$, $x_{ij}
    \ge 0$, $\sum_i x_{ij} \le 1$, $\sum_j p_j (1 - \sum_i x_{ij}) = 0$, $\sigma \sum_j x_{ij} p_j
    \le b_i$, and $\sum_j z_j v_{ij} \le \sum_j x_{ij} v_{ij}$ for every $z \ge 0$ (no cap) with
    $\sigma \sum_j z_j p_j \le b_i$. The paper's case is $\sigma = 1/t$.

- alias: "def_2_iff"
  label: "Definition 2"
  grade: "side result"
  back_translation: |
    Let $\sigma > 0$, $b_i > 0$, $v_{ij} \in [0, V]$, and let every buyer have some item with
    $v_{ij} > 0$. Then $(x, p)$ is an observed linear Fisher equilibrium if and only if there is
    $\beta > 0$ such that, for $\mu = \sigma$ times counting measure, $x$ is priced at $\beta$:
    each $x_i$ is a.e. strongly measurable, $x_i \ge 0$ a.e., $x_i(\theta) > 0$ implies $\beta_i
    v_i(\theta) = \max_k \beta_k v_k(\theta)$ a.e., $\sum_i x_i \le 1$ a.e., and $\sum_i x_i = 1$
    a.e. where $\max_k \beta_k v_k > 0$, each buyer spends exactly $b_i$, and $p_j = \max_i
    \beta_i v_{ij}$ for every $j$. The right side is the first-order (multiplier) form, not the
    demand form of Definition 1.

- alias: "def_3"
  label: "Definition 3"
  grade: "matched"
  back_translation: |
    Definition. $(\beta, x)$ is a first-price pacing equilibrium of $(\mu, v, b)$ when $x$ is
    priced at $\beta$: each $x_i$ is a.e. strongly measurable, $x_i \ge 0$ a.e., $x_i(\theta) > 0$
    implies $\beta_i v_i(\theta) = \max_k \beta_k v_k(\theta)$ a.e., $\sum_i x_i \le 1$ a.e., and
    $\sum_i x_i = 1$ a.e. where $\max_k \beta_k v_k > 0$; $0 \le \beta_i \le 1$; the spend $\int
    x_i \max_k \beta_k v_k\, d\mu$ is at most $b_i$; and spend strictly below $b_i$ implies
    $\beta_i = 1$. The price is $\max_k \beta_k v_k(\theta)$.

- alias: "def_3_exists"
  label: "Definition 3"
  grade: "side result"
  back_translation: |
    For finite $\mu$, $v_i$ measurable with values in $[0, V]$, and $b_i > 0$, there exist $\beta$
    and $x$ forming a first-price pacing equilibrium.

- alias: "def_3_unique"
  label: "Definition 3"
  grade: "side result"
  back_translation: |
    For finite $\mu$, $v_i$ measurable with values in $[0, V]$, and $b_i > 0$: if $(\beta, x)$ and
    $(\beta', x')$ are both first-price pacing equilibria then $\beta' = \beta$.

- alias: "def_4"
  label: "Definition 4"
  grade: "matched"
  back_translation: |
    Definition. For finitely many buyers and items, $(\beta, p, x)$ is an observed pacing
    equilibrium at supply $\sigma$ per item when $0 \le \beta_i \le 1$, $0 \le x_{ij} \le 1$, $p_j
    = \max_i \beta_i v_{ij}$, $x_{ij} > 0$ implies $\beta_i v_{ij} = p_j$, $\sigma \sum_j x_{ij}
    p_j \le b_i$, $\sum_i x_{ij} \le 1$, $\sigma \sum_j x_{ij} p_j < b_i$ implies $\beta_i = 1$,
    and $p_j > 0$ implies $\sum_i x_{ij} = 1$.

- alias: "def_4_iff"
  label: "Definition 4"
  grade: "side result"
  back_translation: |
    For $\sigma > 0$: $(\beta, p, x)$ is an observed pacing equilibrium if and only if $(\beta,
    x)$ is a first-price pacing equilibrium of the market whose supply is $\sigma$ times counting
    measure on the items, and $p_j = \max_i \beta_i v_{ij}$.

- alias: "def_6_printed"
  label: "Definition 6"
  grade: "matched"
  back_translation: |
    Definition (the printed one). $(x, p)$ with $p_j \ge 0$, $x_{ij} \ge 0$, $\sum_i x_{ij} \le
    1$, $\sum_j p_j (1 - \sum_i x_{ij}) = 0$, $\sigma \sum_j x_{ij} p_j \le b_i$, and $\sum_j z_j
    v_{ij} \le \sum_j x_{ij} v_{ij}$ for every $z$ with $0 \le z_j \le 1$ and $\sigma \sum_j z_j
    p_j \le b_i$.

- alias: "def_6_counterexample"
  label: "Definition 6"
  grade: "counterexample"
  back_translation: |
    Two buyers with budgets $1/2$, two items with $\sigma = 1/2$, values $(1, 0)$ and $(1, 1)$.
    Both $x^1 = ((1,0),(0,1))$ at prices $(1,1)$ and $x^2 = ((2/3, 0), (1/3, 1))$ at prices $(3/2,
    1/2)$ satisfy the capped definition. The ratios $b_i / (\sigma \sum_j x_{ij} v_{ij})$ are
    $(1,1)$ and $(3/2, 3/4)$. The sample dual objective at $(1,1)$ is strictly smaller than at
    $(3/2, 3/4)$, and $(x^2, (3/2, 1/2))$ is not an equilibrium without the cap. So only the
    second equilibrium is shown to fail Equation (4); the statement says nothing against the
    first, which does minimize the dual objective (checked by hand).

- alias: "def_6"
  label: "Definition 6"
  grade: "repair"
  back_translation: |
    Definition. The capped definition with the cap removed from the competing bundles: $p \ge 0$,
    $x \ge 0$, $\sum_i x_{ij} \le 1$, $\sum_j p_j (1 - \sum_i x_{ij}) = 0$, $\sigma \sum_j x_{ij}
    p_j \le b_i$, and $x_i$ is best for $v_i$ among all $z \ge 0$ with $\sigma \sum_j z_j p_j \le
    b_i$. The same object as the Definition 2 alias.

- alias: "def_7"
  label: "Definition 7"
  grade: "matched"
  back_translation: |
    Definition. $(\beta, p, x)$ with $0 \le \beta_i \le 1$, $0 \le x_{ij} \le 1$, $p_j = \max_i
    \beta_i v_{ij}$, only highest bidders receive an item, $\sigma \sum_j x_{ij} p_j \le b_i$,
    $\sum_i x_{ij} \le 1$, a buyer spending strictly less than $b_i$ has $\beta_i = 1$, and every
    item with positive price is fully allocated.

- alias: "assumption_1"
  label: "Assumption 1"
  grade: "matched"
  back_translation: |
    Definition. For given $(\mu, v, b, \beta, x)$: every buyer with $\beta_i = 1$ has $b_i - \int
    x_i \max_k \beta_k v_k\, d\mu > 0$.

- alias: "assumption_2"
  label: "Assumption 2"
  grade: "matched"
  back_translation: |
    Definition. $H(\beta) = \int \max_i \beta_i v_i\, d\mu - \sum_i b_i \log \beta_i$ is twice
    continuously differentiable at $\beta$ (on a neighborhood of $\beta$ in $\mathbb R^n$).

- alias: "assumption_2_iff"
  label: "Assumption 2"
  grade: "side result"
  back_translation: |
    If all $\beta_i > 0$, then $H$ is $C^2$ at $\beta$ if and only if $\beta \mapsto \int \max_i
    \beta_i v_i\, d\mu$ is $C^2$ at $\beta$.

- alias: "eq_4"
  label: "Equation (4)"
  grade: "matched"
  back_translation: |
    Let $\mu$ be finite, $v_i$ measurable with values in $[0, V]$, $b_i > 0$, and $(\beta, x)$ a
    linear Fisher equilibrium in first-order form ($\beta > 0$, $x$ priced at $\beta$, each buyer
    spends exactly $b_i$). Then $H(\beta) \le H(y)$ for every $y > 0$, where $H(\beta) = \int
    \max_i \beta_i v_i\, d\mu - \sum_i b_i \log \beta_i$.

- alias: "eq_4_unique"
  label: "Equation (4)"
  grade: "matched"
  back_translation: |
    Under the same hypotheses, any $y > 0$ with $H(y) \le H(\beta)$ equals $\beta$.

- alias: "eq_6"
  label: "Equation (6)"
  grade: "matched"
  back_translation: |
    Let $\mu$ be finite, $v_i$ measurable with values in $[0, V]$, $b_i > 0$, $(\beta, x)$ a
    first-price pacing equilibrium, and $y_i \in (0, 1]$. Then $\sum_i b_i (y_i/\beta_i - 1 -
    \log(y_i/\beta_i)) \le H(y) - H(\beta)$. The left side is nonnegative, so $\beta$ minimizes
    $H$ over $(0,1]^n$.

- alias: "eq_6_unique"
  label: "Equation (6)"
  grade: "matched"
  back_translation: |
    Under the same hypotheses, any $y \in (0,1]^n$ with $H(y) \le H(\beta)$ equals $\beta$.

- alias: "eq_5"
  label: "Equation (5)"
  grade: "regularity"
  back_translation: |
    Let the items $\theta_\tau$ be i.i.d. $\mu$, $v$ measurable in $[0,V]$, $b > 0$, $(\beta, x)$
    a limit linear Fisher equilibrium, and $\int \max_i \beta_i v_i\, d\mu$ $C^2$ at $\beta$. Let
    $(\beta^t, x^t)$ satisfy, with probability tending to one, the equilibrium conditions of the
    market of the first $t$ items with supply $1/t$ each, and let $\beta^t$ be a.e. measurable for
    every $t \ne 0$. Then $\sqrt t (\beta^t - \beta)$ converges in distribution to $N(0, E[D
    D^\top])$, where $D(\xi) = -\mathcal H^{-1} (g(\xi) - E g)$, $\mathcal H$ is the matrix of
    second derivatives of $H$ at $\beta$, and $g_i(\xi) = v_i(\xi)$ if $i$ strictly outbids all
    others at $\beta$ and $0$ otherwise. The printed sandwich form follows from the next alias.
    The added condition is measurability of $\beta^t$.

- alias: "eq_5_variance"
  label: "Equation (5)"
  grade: "side result"
  back_translation: |
    For finite $\mu$, $v$ measurable in $[0,V]$, $\beta > 0$, and $\int \max_i \beta_i v_i\, d\mu$
    $C^2$ at $\beta$: $E[D D^\top] = \mathcal H^{-1} \Omega \mathcal H^{-1}$, with $D$ over all
    buyers as above and $\Omega_{ik} = \int (g_i - E g_i)(g_k - E g_k)\, d\mu$.

- alias: "eq_8"
  label: "Equation (8)"
  grade: "matched"
  back_translation: |
    Let items be i.i.d. $\mu$, $v$ measurable in $[0,V]$, $b > 0$, $(\beta, x)$ a limit pacing
    equilibrium, $\int \max_i \beta_i v_i\, d\mu$ $C^2$ at $\beta$, every buyer with $\beta_i = 1$
    with positive leftover budget, and for every $t \ne 0$ almost surely $(\beta^t, x^t)$ a pacing
    equilibrium of the first $t$ items with supply $1/t$. Then $\sqrt t (\beta^t - \beta)$
    converges in distribution to $N(0, E[D D^\top])$, where $D = -A (g - E g)$, $g$ is the
    winner's value gradient, $J = \{i : \beta_i < 1\}$, $P$ is the diagonal projection on $J$, and
    $A = (P \mathcal H P + I - P)^{-1} - (I - P)$, which equals $(P \mathcal H P)^+$ here because
    $\mathcal H$ is positive definite.

- alias: "eq_8_variance"
  label: "Equation (8)"
  grade: "side result"
  back_translation: |
    For finite $\mu$, bounded measurable nonnegative $v$, $\beta > 0$, $C^2$ mean highest bid, and
    any set $J$ of buyers: $E[D D^\top] = A \Omega A$ with $A = (P \mathcal H P + I - P)^{-1} - (I
    - P)$, $P$ the projection on $J$, and $\Omega$ the covariance of $g$. The statement is in
    terms of $A$, not of a Moore-Penrose inverse.

- alias: "sec_2_3"
  label: "Section 2.3 (Hessian positive definite)"
  grade: "matched"
  back_translation: |
    For finite $\mu$, $v$ measurable in $[0,V]$, $b > 0$, any $\beta > 0$ at which $H$ is $C^2$:
    the matrix of second derivatives of $H$ at $\beta$ is positive definite.

- alias: "def_5"
  label: "Definition 5"
  grade: "repair"
  back_translation: |
    Definition. A sequence of laws $Q_t$ is an exchangeable weight scheme with constant $c$ when
    for every $t$, $Q_t$ is a probability law on $\mathbb R^t$, invariant under every permutation
    of coordinates, with $W_\tau \ge 0$ and $\sum_\tau W_\tau = t$ a.s.; $t^{-1}\sum_\tau (W_\tau
    - 1)^2 \to c^2$ in probability; and $c > 0$. These are conditions (1), (2), and (4); condition
    (3) is the next alias.

- alias: "def_5_moment"
  label: "Definition 5"
  grade: "repair"
  back_translation: |
    Definition. For an exponent $p$: there is a constant $C$ with $E_{Q_t}|W_\tau|^p \le C$ for
    all $t$ and all $\tau \le t$. The exponent is a free parameter; the corrected condition (3) is
    this for some $p > 2$, which users of the definition supply.

- alias: "def_5_spike"
  label: "Definition 5"
  grade: "side result"
  back_translation: |
    For $c > 0$, let the weights be a uniformly random ordering of one weight $1 + c\sqrt t$ and
    $t - 1$ weights $1 - c\sqrt t/(t-1)$ when $t \ge 2$ and $c\sqrt t \le t - 1$, and all ones
    otherwise. They are an exchangeable weight scheme with constant $c$, and for every $p > 0$,
    $t$, and $\tau$, $E|W_\tau|^p$ is finite.

- alias: "def_5_spike_moment"
  label: "Definition 5"
  grade: "side result"
  back_translation: |
    For the same weights with $c > 0$ and any $p > 2$, there is no bound on $E|W_\tau|^p$ that is
    uniform in $t$ and $\tau$.

- alias: "example_2"
  label: "Example 2"
  grade: "matched"
  back_translation: |
    The counts of each of $t$ items in $t$ uniform draws with replacement form an exchangeable
    weight scheme with $c = 1$, and their third moments are bounded uniformly in $t$.

- alias: "example_3"
  label: "Example 3"
  grade: "matched"
  back_translation: |
    For $0 < \alpha < 1$, the uniformly random ordering of the vector with $t - \lfloor \alpha t
    \rfloor$ entries $t/(t - \lfloor \alpha t \rfloor)$ and $\lfloor \alpha t \rfloor$ zeros is an
    exchangeable weight scheme with $c = \sqrt{\alpha/(1-\alpha)}$, and moments of every positive
    order are bounded uniformly in $t$.

- alias: "example_4"
  label: "Example 4"
  grade: "regularity"
  back_translation: |
    Let $\rho$ be a probability law on $\mathbb R$ with $w \ge 0$ a.s., $E|w|^{2+\varepsilon} <
    \infty$ for some $\varepsilon > 0$, and $\operatorname{Var} w > 0$. Draw $w_1, \dots, w_t$
    i.i.d. $\rho$ and set $W_\tau = w_\tau/\bar w$, or $W \equiv 1$ if $\sum w_\sigma = 0$. These
    form an exchangeable weight scheme with $c^2 = \operatorname{Var} w/(E w)^2$, with
    $(2+\varepsilon)$-moments bounded uniformly in $t$. Nonconstancy is forced by $c^2 > 0$;
    nonnegativity is forced by $W \ge 0$ up to the sign flip $w \to -w$, which leaves $W$
    unchanged.

- alias: "eq_10"
  label: "Equation (10)"
  grade: "matched"
  back_translation: |
    For positive definite $H$, sets $A, B$ of coordinates, and any $g$, the vector $h(g)$ (a
    chosen minimizer) lies in the cone $\{h : h_i = 0 \ (i \in A), h_i \le 0 \ (i \in B)\}$ and
    minimizes $g^\top h + \tfrac12 h^\top H h$ over it.

- alias: "eq_10_unique"
  label: "Equation (10)"
  grade: "side result"
  back_translation: |
    For positive definite $H$, two minimizers of that program over that cone are equal.

- alias: "eq_10_norm"
  label: "Equation (10)"
  grade: "matched"
  back_translation: |
    For positive definite $H$ and all $g, h$: $g^\top h + \tfrac12 h^\top H h = \tfrac12 \|h +
    H^{-1} g\|_H^2 - \tfrac12 g^\top H^{-1} g$.

- alias: "eq_10_continuous"
  label: "Equation (10)"
  grade: "matched"
  back_translation: |
    For positive definite $H$ and any $A, B$, the map $g \mapsto h(g)$ is continuous.

- alias: "eq_10_homogeneous"
  label: "Equation (10)"
  grade: "matched"
  back_translation: |
    For positive definite $H$, any $s > 0$ and $g$: $h(sg) = s h(g)$.

- alias: "eq_10_linear"
  label: "Equation (10)"
  grade: "matched"
  back_translation: |
    For positive definite $H$ and $B$ empty: $h(g) = -(P H P)^+ g$, with $P$ the diagonal
    projection on the complement of $A$ and $^+$ the Moore-Penrose inverse.

- alias: "sec_4_1_support"
  label: "Section 4.1 (support of the limit)"
  grade: "repair"
  back_translation: |
    For finite $\mu$, $v$ measurable in $[0,V]$, $b > 0$, and a pacing equilibrium $(\beta, x)$:
    the support of $N(0, \Omega)$, with $\Omega$ the covariance of the winner's value gradient at
    $\beta$, is contained in the set of $g$ with $g_i = 0$ for every buyer $i$ whose spend is
    zero. Only the inclusion is claimed.

- alias: "sec_4_1_support_counterexample"
  label: "Section 4.1 (support of the limit)"
  grade: "counterexample"
  back_translation: |
    Two buyers, supply uniform on $[0,1]$, buyer 1 values $u < 1/2$ at $2$ and others at $0$,
    buyer 2 the reverse, budgets $(1/2,1/2)$. The supply is atomless, mean values are $1$, $\beta
    = (1/2,1/2)$ with each buyer taking its half is a pacing equilibrium, both assumptions hold,
    both buyers spend a nonzero amount, $\Omega = ((1,-1),(-1,1))$, the support of $N(0,\Omega)$
    lies in $g_1 + g_2 = 0$, and it differs from the printed set, which is all of $\mathbb R^2$.

- alias: "example_1"
  label: "Example 1"
  grade: "matched"
  back_translation: |
    $H$ positive definite, $A$ empty, $B = \{a\}$. Let $D_i = \sqrt{(H^{-1})_{ii}}$, $\rho =
    D^{-1} H^{-1} D^{-1}$, and $Z = -D^{-1} H^{-1} g$. If $Z_a < 0$ then $h(g) = -H^{-1} g$; if
    $Z_a \ge 0$ then $h(g)_a = 0$ and $h(g)_i = D_i (Z_i - \rho_{ai} Z_a)$ for $i \ne a$.

- alias: "example_5"
  label: "Example 5"
  grade: "matched"
  back_translation: |
    $H$ positive definite, $B$ empty, any $A$. Then $h(g)$ vanishes on $A$, its restriction to the
    complement is $-(H_{A^c A^c})^{-1} g_{A^c}$, and $h(g) = -(P H P)^+ g$ with $P$ the projection
    on $A^c$.

- alias: "example_6"
  label: "Example 6"
  grade: "matched"
  back_translation: |
    $H$ positive definite, $A$ empty, $B = \{a, c\}$ with $a \ne c$; $D, \rho, Z$ as in Example 1.
    If $Z_a < 0$ and $Z_c < 0$, $h(g) = -H^{-1} g$. If $Z_a \ge 0$ and $Z_c - \rho_{ac} Z_a < 0$,
    then $h_a = 0$ and $h_i = D_i (Z_i - \rho_{ai} Z_a)$ otherwise. Symmetrically with $a$ and $c$
    exchanged. In all remaining cases $h_a = h_c = 0$ and the other coordinates are
    $-(H_{II})^{-1} g_I$, $I$ the complement of $\{a,c\}$.

- alias: "eq_24"
  label: "Equation (24)"
  grade: "matched"
  back_translation: |
    $H$ positive definite, finite sets $A, B$. For $J \subseteq B$ let $\Gamma$ select the rows in
    $A \cup J$, $P_J = I - H^{-1}\Gamma^\top (\Gamma H^{-1}\Gamma^\top)^{-1} \Gamma$, $h_J = -P_J
    H^{-1} g$, and $Q_J = (h_J + H^{-1}g)^\top H (h_J + H^{-1}g)$. Call $J$ best if $h_J \le 0$ on
    $B$ and $Q_J \le Q_K$ for every $K \subseteq B$ with $h_K \le 0$ on $B$. Then a best $J$
    exists, and every best $J$ has $h(g) = -P_J H^{-1} g$.

- alias: "eq_24_value"
  label: "Equation (24)"
  grade: "matched"
  back_translation: |
    For positive definite $H$, any set $S$ of rows, and $g$, with $w = H^{-1} g$: $Q_S = w^\top
    \Gamma^\top (\Gamma H^{-1} \Gamma^\top)^{-1} \Gamma w$ and $Q_S = ((I - P_S) w)^\top H (I -
    P_S) w$.

- alias: "eq_24_sum"
  label: "Equation (24)"
  grade: "extra hypothesis"
  back_translation: |
    $H$ positive definite, $A$ and $B$ disjoint, and $\nu$ a measure on $\mathbb R^n$ with $\nu\{g
    : c^\top g = 0\} = 0$ for every $c \ne 0$. Then for $\nu$-a.e. $g$, $h(g) = \sum_{J \subseteq
    B} -\mathbf 1\{J \text{ best}\}\, P_{A \cup J} H^{-1} g$. The condition on the law of $g$ is
    not in the paper.

- alias: "eq_24_tie"
  label: "Equation (24)"
  grade: "side result"
  back_translation: |
    With $H = I_2$, $A$ empty, $B = \{1\}$ (the first coordinate), and $g = (0,1)$: $h(g) =
    (0,-1)$ while the sum over best $J$ equals $(0,-2)$.

- alias: "thm_9_counterexample"
  label: "Theorem 9"
  grade: "counterexample"
  back_translation: |
    For i.i.d. uniform items in the two-buyer step market (values $1$ and $2\max(0,\min(1,u))$,
    budgets $(2/5,3/5)$, $\beta = (4/5,4/5)$), let $M(t,\eta) = E[(\check H_{12}(t,\eta) -
    \mathcal H_{12})^2]$, where $\check H$ is the central second difference with step $\eta$ of
    the sample dual objective at $\beta$. With $\eta_t = t^{-1/4}$: $\eta_t \to 0$, $\sqrt t\,
    \eta_t \to \infty$, and $M(t,\eta_t)/(\eta_t^4 + 1/(t\eta_t^2)) \to 0$. That $\beta$ is the
    equilibrium and that $H$ is $C^4$ there are separate lemmas, not part of this statement.

- alias: "thm_9_exact"
  label: "Theorem 9"
  grade: "repair"
  back_translation: |
    Same market and $M(t,\eta)$: there are $c, C, r > 0$ such that for all $t \ne 0$ and $0 < \eta
    \le r$, $c (\eta^4 + 1/(t\eta)) \le M(t,\eta) \le C (\eta^4 + 1/(t\eta))$. Entry $(1,2)$ only.

- alias: "thm_9"
  label: "Theorem 9"
  grade: "repair"
  back_translation: |
    For i.i.d. items from $\mu$, $v$ measurable in $[0,V]$, any $\beta > 0$ with $\int \max_i
    \beta_i v_i\, d\mu$ $C^4$ at $\beta$, and each $i, k$: there are $C \ge 0$, $r > 0$ with
    $E[(\check H_{ik} - \mathcal H_{ik})^2] \le C (\eta^4 + 1/(t\eta))$ for all $t \ne 0$ and $0 <
    \eta \le r$.

- alias: "thm_9_feasible"
  label: "Theorem 9"
  grade: "matched"
  back_translation: |
    Items i.i.d., $v$ bounded measurable nonnegative, $b > 0$, $(\beta, x)$ a limit pacing
    equilibrium, $(\beta^t, x^t)$ sampled pacing equilibria a.s. for each $t \ne 0$, $\int \max_i
    \beta_i v_i\, d\mu$ $C^3$ at $\beta$, $\eta_t \to 0$, $\eta_t > 0$ eventually, and $\sqrt t\,
    \eta_t \to \infty$. Then $\sqrt t\, \eta_t (\hat H_{ik} - \check H_{ik}) \to 0$ in
    probability, where $\hat H$ and $\check H$ are the second differences of the sample dual
    objective at $\beta^t$ and at $\beta$. This is stronger than the printed first display and
    needs less smoothness.

- alias: "thm_9_feasible_fisher"
  label: "Theorem 9"
  grade: "matched"
  back_translation: |
    The same conclusion for the linear Fisher market: $(\beta, x)$ the limit Fisher equilibrium
    and $(\beta^t, x^t)$ satisfying the sampled equilibrium conditions with probability tending to
    one, under the same smoothness and step conditions: $\sqrt t\, \eta_t (\hat H_{ik} - \check
    H_{ik}) \to 0$ in probability.

- alias: "thm_5_counterexample"
  label: "Theorem 5"
  grade: "counterexample"
  back_translation: |
    In the two-buyer step market with i.i.d. uniform items, take any sampled pacing equilibria and
    any sampled Fisher equilibria, and $\eta_t = t^{-1/4}$. Then $\eta_t \to 0$, $\sqrt t\, \eta_t
    \to \infty$, and for every $i, k$, $(\hat H_{ik} - \mathcal H_{ik})/(\eta_t^2 + 1/(\sqrt t\,
    \eta_t)) \to 0$ in probability, at both the pacing and the Fisher multipliers $\beta^t$.

- alias: "thm_5_printed_rate"
  label: "Theorem 5"
  grade: "counterexample"
  back_translation: |
    Shared notation for these entries. Items $\theta_1, \theta_2, \dots$ are i.i.d. from $\mu$. Each of
    finitely many buyers $i$ has a measurable valuation with $0 \le v_i \le V$ and a budget $b_i > 0$.
    $H(\beta) = E \max_i \beta_i v_i(\theta) - \sum_i b_i \log \beta_i$ and $H_t$ is the same with the
    average over the first $t$ items. $\beta$ is the limit multiplier: of a limit FPPE (some allocation
    gives items only to highest bidders, supply at most 1 and equal to 1 where the top bid is
    positive, $0 \le \beta \le 1$, spend at most $b_i$, and spend below $b_i$ only if $\beta_i = 1$) or
    of a limit Fisher market (LFM: the same allocation rules, $\beta > 0$, every budget spent).
    $\beta^\gamma_t$ is a sampled multiplier: for FPPE it is, for every $t \ne 0$, almost surely an FPPE
    of the market of the first $t$ items; for Fisher it is an LFM of that market with probability
    tending to 1. $\mathcal H$ is the matrix of second derivatives of the population dual objective at
    $\beta$. $\hat H_{ik}(x, e)$ is the four-point second difference of $H_t$ at $x$ in coordinates
    $i, k$ with step $e$, divided by $4e^2$; $\hat H = \hat H(\beta^\gamma_t, e_t)$ and
    $\check H = \hat H(\beta, e_t)$.

    This entry. FPPE case. Assume the expected highest bid is $C^4$ near $\beta$, $e_t \to 0$,
    $e_t > 0$ eventually, $t e_t^3 \to \infty$, and $\sqrt t e_t^3 \to 0$. Then for every $i, k$,
    $(e_t^2 + 1/(\sqrt t e_t))^{-1} (\hat H_{ik} - \mathcal H_{ik}) \to 0$ in probability.

- alias: "thm_5_printed_rate_fisher"
  label: "Theorem 5"
  grade: "counterexample"
  back_translation: |
    Fisher case of the previous entry: the same hypotheses with $\beta$ an LFM and $\beta^\gamma_t$ the
    sampled Fisher multipliers. For every $i, k$,
    $(e_t^2 + 1/(\sqrt t e_t))^{-1} (\hat H_{ik} - \mathcal H_{ik}) \to 0$ in probability.

- alias: "thm_5"
  label: "Theorem 5"
  grade: "repair"
  back_translation: |
    FPPE case. Assume the expected highest bid is $C^4$ near $\beta$, $e_t \to 0$, $e_t > 0$
    eventually, and $t e_t^3 \to \infty$. Then for every $i, k$, the sequence
    $(e_t^2 + 1/\sqrt{t e_t})^{-1} (\hat H_{ik} - \mathcal H_{ik})$ is bounded in probability, where
    $\hat H$ is evaluated at the sampled pacing multipliers.

- alias: "thm_5_fisher"
  label: "Theorem 5"
  grade: "repair"
  back_translation: |
    Fisher case of the previous entry: the same hypotheses with an LFM and sampled Fisher multipliers.
    $(e_t^2 + 1/\sqrt{t e_t})^{-1} (\hat H_{ik} - \mathcal H_{ik})$ is bounded in probability for every
    $i, k$.

- alias: "sec_4_4_counterexample"
  label: "Section 4.4 (optimal differencing step)"
  grade: "counterexample"
  back_translation: |
    The step market has two buyers, one item coordinate $u$ uniform on $[0,1]$, values $1$ and $2u$
    (clamped to $[0,2]$), budgets $2/5$ and $3/5$, and limit multipliers $\beta^* = (4/5, 4/5)$. For any
    sampled pacing sequence and any sampled Fisher sequence in this market, and for both:
    $t^{1/3} (\hat H_{12}(\beta^\gamma_t, t^{-1/6}) - \mathcal H_{12}) \to -125/128$ in probability, and
    $t^{1/3} (\hat H_{ik}(\beta^\gamma_t, t^{-1/5}) - \mathcal H_{ik}) \to 0$ in probability for all
    $i, k$.

- alias: "sec_4_4_oracle"
  label: "Section 4.4 (optimal differencing step)"
  grade: "counterexample"
  back_translation: |
    In the step market, let $\check H_{12}(e)$ be the second difference of $H_t$ at the true $\beta^*$
    with step $e$. The ratio of $E(\check H_{12}(t^{-1/5}) - \mathcal H_{12})^2$ to
    $E(\check H_{12}(t^{-1/6}) - \mathcal H_{12})^2$ tends to 0.

- alias: "sec_4_4"
  label: "Section 4.4 (optimal differencing step)"
  grade: "repair"
  back_translation: |
    In the step market, for every $t \ne 0$ and every $0 < e \le 1/20$,
    $E(\check H_{12}(e) - \mathcal H_{12})^2 \ge t^{-4/5} / 60$, where $\check H_{12}(e)$ is the second
    difference at the true $\beta^*$. This is a lower bound only, for the cross entry of the oracle
    estimate only.

- alias: "def_8"
  label: "Definition 8"
  grade: "matched"
  back_translation: |
    For random extended-real functions $Z_t$ and $Z$ on $R^n$ and a probability $P$: for every
    $\varepsilon > 0$, $P(d(Z_t, Z) > \varepsilon) \to 0$, where $d$ is the Attouch-Wets distance of the
    epigraphs $\{(x, a) : f(x) \le a\}$ in $R^{n+1}$ with the Euclidean norm,
    $d(f, g) = \int_0^\infty \sup_{\|p\| \le \rho} |d(p, \mathrm{epi} f) - d(p, \mathrm{epi} g)|
    e^{-\rho} d\rho$. The distance to an empty epigraph is 0 by convention.

- alias: "def_9"
  label: "Definition 9"
  grade: "repair"
  back_translation: |
    $Z_t \to Z$ in epi-distribution, on a common probability space, means: for every $k$, all boxes
    $R_1, \dots, R_k$ with lower corners strictly below upper corners in every coordinate, and all reals
    $a_j$,
    $P(\inf_{R_j} Z > a_j \ \forall j) \le \liminf P(\inf_{R_j} Z_t > a_j \ \forall j)$ and
    $\limsup P(\inf_{R_j^o} Z_t \ge a_j \ \forall j) \le P(\inf_{R_j^o} Z \ge a_j \ \forall j)$.
    This is the displayed chain of inequalities; its middle inequality is not written because it holds
    for every $t$ (the open box is inside the closed one).

- alias: "def_9_counterexample"
  label: "Definition 9"
  grade: "counterexample"
  back_translation: |
    For any probability, the deterministic moving dip $Z_t(x) = \min(1, t |x - 1/t|)$ and the limit
    $Z = 1 - 1_{\{x = 0\}}$ satisfy: $Z_t \to Z$ in probability in the epi-distance, $Z_t \to Z$ in the
    chain-of-inequalities sense of the previous entry, and it is false that for all finite families of
    closed boxes the vector of infima of $Z_t$ converges in distribution to the vector of infima of
    $Z$.

- alias: "lemma_1_counterexample"
  label: "Lemma 1"
  grade: "counterexample"
  back_translation: |
    On the real line with $Z = 1 - 1_{\{x = 0\}}$ and $Y_t(x) = \min(1, t |x - 1/t|)$: both limits and
    terms are proper lower semicontinuous functions with values in $[0, 1]$; $Y_t \to Z$ in probability
    in the epi-distance; the constant sequence $Z$ converges to $Z$ in epi-distribution; and
    $Z + Y_t$ does not converge in epi-distribution to $Z + Z$.

- alias: "claim_3_counterexample"
  label: "Claim 3"
  grade: "counterexample"
  back_translation: |
    One buyer with value 1 and budget 1, uniform supply on $[0,1]$, and any $e_t > 0$ with $e_t \to 0$
    and $\sqrt t e_t \to \infty$. The supply is atomless with mean value 1, $\beta = 1$ is a limit FPPE
    and LFM, and the objective is smooth. For every item sequence,
    $[H_t(1 + e_t) - H_t(1) - e_t (\text{average gradient} - b) - e_t^2 \mathcal H] /
    (e_t/\sqrt t + e_t^2) \to -1/2$, with coefficient 1 (not $1/2$) on the quadratic term.

- alias: "claim_3_corrected"
  label: "Claim 3"
  grade: "repair"
  back_translation: |
    Items i.i.d., bounded values, any $\beta > 0$ (budgets arbitrary), expected highest bid $C^2$ near
    $\beta$, $e_t > 0$, $e_t \to 0$, a bounded set $K$ of directions, and $\delta > 0$. Let $D$ be the
    sample average of the winner's-value gradient at $\beta$ minus $b_i/\beta_i$. The probability that
    some $h \in K$ has
    $|H_t(\beta + e_t h) - H_t(\beta) - e_t h^T D - \tfrac12 e_t^2 h^T \mathcal H h| \ge
    \delta (e_t/\sqrt t + e_t^2)$ tends to 0.

- alias: "sec_4_1_limit"
  label: "Section 4.1 (limit distribution of FPPE)"
  grade: "matched"
  back_translation: |
    Items i.i.d., bounded values, $b > 0$, $\beta$ a limit FPPE, expected highest bid $C^2$ near
    $\beta$, and $\beta^\gamma_t$ a sampled pacing sequence. Then
    $\sqrt t (\beta^\gamma_t - \beta)$ converges in distribution to the minimizer of
    $G^T h + \tfrac12 h^T \mathcal H h$ over the cone $h_i = 0$ for unpaced buyers with leftover budget
    and $h_i \le 0$ for buyers with $\beta_i = 1$ and no leftover, where $G \sim N(0, \Omega)$ and
    $\Omega$ is the covariance of the winner's-value gradient at $\beta$.

- alias: "sec_4_1_unpaced"
  label: "Section 4.1 (buyers with leftover budget)"
  grade: "matched"
  back_translation: |
    Under the hypotheses of the limit distribution entry, for a buyer $i$ with $\beta_i = 1$ and
    positive leftover budget, and for any real sequence $a_t$,
    $a_t (\beta^\gamma_{t,i} - 1) \to 0$ in probability.

- alias: "sec_4_1_unpaced_exact"
  label: "Section 4.1 (buyers with leftover budget)"
  grade: "matched"
  back_translation: |
    Under the same hypotheses and for the same buyer, $P(\beta^\gamma_{t,i} \ne 1) \to 0$.

- alias: "sec_4_1_unpaced_limit"
  label: "Section 4.1 (buyers with leftover budget)"
  grade: "matched"
  back_translation: |
    For a finite supply, bounded values, $b > 0$, a limit FPPE with $C^2$ expected highest bid, and a
    buyer $i$ with $\beta_i = 1$ and positive leftover: under the cone-constrained Gaussian limit law of
    FPPE, the coordinate $y_i$ equals 0 almost surely.

- alias: "thm_1"
  label: "Theorem 1"
  grade: "extra hypothesis"
  back_translation: |
    Items i.i.d., bounded values, $b > 0$, $\beta$ an LFM with $C^2$ expected highest bid, and
    $\beta^\gamma_t$ a sampled Fisher sequence. The weights $W$ in $R^t$ are drawn independently of the
    items from laws $Q_t$ that are exchangeable, nonnegative, sum to $t$, satisfy
    $t^{-1} \sum (W_\tau - 1)^2 \to c^2$ in probability with $c > 0$, and have
    $E |W_\tau|^p \le C$ uniformly in $t, \tau$ for some $p > 2$. $\beta^b_t$ is measurable in $W$ and,
    with probability tending to 1, is positive and within $r_t = o_p(1/t)$ of the minimum over the
    positive orthant of the weighted dual $t^{-1} \sum W_\tau \max_i \beta_i v_i - \sum b_i \log
    \beta_i$. Then, conditionally on the items (bounded Lipschitz distance to the limit tends to 0 in
    probability), the law of $\sqrt t (\beta^b_t - \beta^\gamma_t)$ converges to that of $c h$ with
    $h \sim N(0, E[DD^T]) = N(0, \mathcal H^{-1} \Omega \mathcal H^{-1})$.

- alias: "thm_1_approximate"
  label: "Theorem 1"
  grade: "extra hypothesis"
  back_translation: |
    The previous entry with $\beta^\gamma_t$ only required to be positive and within $o_p(1/t)$ of the
    minimum of the unweighted sample dual, with probability tending to 1, instead of an exact sampled
    Fisher equilibrium. Same conclusion, same uniform moment bound on the weights.

- alias: "thm_2"
  label: "Theorem 2"
  grade: "extra hypothesis"
  back_translation: |
    One buyer with budget 1 and value $w(\theta)$, $w$ measurable with $|w| \le V$ (nonnegativity not
    assumed), $E w = 1$, and $\mathrm{Var}(w) > 0$, items i.i.d. $\beta^\gamma_t$ and $\beta^b_t$ are, for
    every $t$, data, and weight vector, minimizers over $(0, 1]$ of the sample and weighted duals. Then
    $\sqrt t (\beta^\gamma_t - 1)$ converges in distribution to $\min(Z, 0)$ with
    $Z \sim N(0, \mathrm{Var}\, w)$, and with multinomial weights it is false that the conditional law of
    $\sqrt t (\beta^b_t - \beta^\gamma_t)$ converges in probability to the law of $\min(Z, 0)$.

- alias: "sec_4_2_sample"
  label: "Section 4.2 (limits in the one-buyer example)"
  grade: "matched"
  back_translation: |
    Same one-buyer setting without the variance assumption: $\sqrt t (\beta^\gamma_t - 1)$ converges in
    distribution to $\min(Z, 0)$, $Z \sim N(0, \mathrm{Var}\, w)$.

- alias: "sec_4_2_joint"
  label: "Section 4.2 (limits in the one-buyer example)"
  grade: "repair"
  back_translation: |
    Same setting, exchangeable weights with scale $c$ and a uniform moment of order $p > 2$. Under the
    joint law of items and weights, the pair
    $(\sqrt t (1 - \bar v_t), \sqrt t (\beta^b_t - \beta^\gamma_t))$ converges in distribution to
    $(Z_1, \min(Z_1 + Z_2, 0) - \min(Z_1, 0))$ with independent $Z_1 \sim N(0, \sigma^2)$ and
    $Z_2 \sim N(0, c^2 \sigma^2)$, $\sigma^2 = \mathrm{Var}\, w$. This is an unconditional limit.

- alias: "sec_4_2_no_conditional_limit"
  label: "Section 4.2 (limits in the one-buyer example)"
  grade: "counterexample"
  back_translation: |
    Same setting with $\mathrm{Var}\, w \ne 0$ and $c \ne 0$: for no probability measure $\nu$ does the
    conditional law of $\sqrt t (\beta^b_t - \beta^\gamma_t)$ converge in probability to $\nu$.

- alias: "claim_1_data"
  label: "Claim 1"
  grade: "matched"
  back_translation: |
    Items i.i.d., bounded values, any $\beta$ at which almost every item with a nonzero value vector has
    no tie for the highest bid, $e_t > 0$, $e_t \to 0$, $K$ bounded, $\delta > 0$. With $F$ the maximum
    bid part of the objective, the outer probability that some $h \in K$ has
    $|(P_t - P)[F(\beta + e_t h) - F(\beta)] - e_t h^T (\text{sample gradient} - E \text{ gradient})|
    \ge \delta e_t / \sqrt t$ tends to 0.

- alias: "claim_1_weights"
  label: "Claim 1"
  grade: "matched"
  back_translation: |
    The bootstrap version, under the joint law of items and exchangeable weights (no moment condition):
    the probability that some $h \in K$ has
    $|(P^b_t - P_t)[F(\beta + e_t h) - F(\beta)] - e_t h^T t^{-1} \sum (W_\tau - 1) \nabla F(\theta_\tau,
    \beta)| \ge \delta e_t / \sqrt t$ tends to 0.

- alias: "claim_2_data"
  label: "Claim 2"
  grade: "matched"
  back_translation: |
    Items i.i.d., bounded values, any $\beta$, $e_t > 0$ eventually, $K$ bounded, $r_t \to 0$,
    $\delta > 0$. With $\Delta_t(y) = H_t(y) - H(y)$, the probability that some $h, s \in K$ with
    $\|h - s\| \le r_t$ have $|\Delta_t(\beta + e_t h) - \Delta_t(\beta + e_t s)| \ge
    \delta e_t / \sqrt t$ tends to 0.

- alias: "claim_2_weights"
  label: "Claim 2"
  grade: "matched"
  back_translation: |
    The same with $\Delta_t$ replaced by the weighted objective minus $H_t$, under the joint law of
    items and exchangeable weights.

- alias: "claim_4"
  label: "Claim 4"
  grade: "regularity"
  back_translation: |
    Items i.i.d., bounded values, any $\beta > 0$ with $C^2$ expected highest bid. $\beta^\gamma_t$ is any
    estimator with $\sqrt t (\beta^\gamma_t - \beta) = O_p(1)$, measurable for large $t$, $g$ is a
    measurable array of subgradients of $y \mapsto \max_i y_i v_i(\theta_\tau)$ at $\beta^\gamma_t$, the
    weights are exchangeable with scale $c$ and a uniform moment of order $p > 2$,
    $M_t \to \mathcal H$ in probability, $\sqrt t e_t \to \infty$, and $K$ is compact. Let $G^b$ be
    $\sqrt t$ times the weighted minus unweighted average of $g_{t\tau} - b/\beta^\gamma_t$, and
    $X_t(h) = (G^b)^T z + \tfrac12 z^T M_t z$ with $z = h + (\beta - \beta^\gamma_t)/e_t$. Then, as a random
    element of $C(K)$ with the sup norm, the conditional law of $X_t$ converges to the law of
    $h \mapsto G^T h + \tfrac12 h^T \mathcal H h$, $G \sim N(0, c^2 \Omega)$.

- alias: "claim_4_pacing"
  label: "Claim 4"
  grade: "regularity"
  back_translation: |
    The previous entry for a limit FPPE with $b > 0$ and a sampled pacing sequence, with $M_t$ the
    numerical Hessian $\hat H(\beta^\gamma_t, \eta_t)$, $\eta_t > 0$, $\eta_t \to 0$,
    $\sqrt t \eta_t \to \infty$, and also $\sqrt t e_t \to \infty$. Same conclusion.

- alias: "claim_4_fisher"
  label: "Claim 4"
  grade: "regularity"
  back_translation: |
    The same for an LFM and sampled Fisher multipliers that are measurable for large $t$.

- alias: "thm_3_1"
  label: "Theorem 3.1"
  grade: "regularity"
  back_translation: |
    Items i.i.d., bounded values, $b > 0$, a limit FPPE with $C^2$ expected highest bid in which every
    buyer's leftover budget is 0, and a sampled pacing sequence. Exchangeable weights with scale $c$ and
    a uniform moment of order $p > 2$, $e_t \to 0$, $\sqrt t e_t \to \infty$. $\beta^b_t$ is measurable
    in the weights and, with probability tending to 1, lies in $(0,1]^n$ within $o_p(e_t^2)$ of the
    minimum there of the dual with item weights $1 + e_t \sqrt t (W_\tau - 1)$. Then the conditional law
    of $(\beta^b_t - \beta^\gamma_t)/e_t$ converges to the law of $c$ times a draw from the FPPE limit
    law (the cone-constrained Gaussian minimizer).

- alias: "thm_3_2"
  label: "Theorem 3.2"
  grade: "regularity"
  back_translation: |
    Same FPPE setting with all leftovers 0, measurable subgradients at $\beta^\gamma_t$, and
    $M_t \to \mathcal H$ in probability. $\beta^b_t$ is measurable in the weights and, with probability
    tending to 1, lies in $[0,1]^n$ within $o_p(e_t^2)$ of the minimum over $[0,1]^n$ of
    $e_t (G^b)^T (y - \beta^\gamma_t) + \tfrac12 (y - \beta^\gamma_t)^T M_t (y - \beta^\gamma_t)$. Then the
    conditional law of $(\beta^b_t - \beta^\gamma_t)/e_t$ converges to $c$ times the FPPE limit law.

- alias: "thm_3_2_numerical"
  label: "Theorem 3.2"
  grade: "side result"
  back_translation: |
    The previous entry with $M_t = \hat H(\beta^\gamma_t, \eta_t)$, $\eta_t > 0$, $\eta_t \to 0$,
    $\sqrt t \eta_t \to \infty$.

- alias: "thm_4"
  label: "Theorem 4"
  grade: "regularity"
  back_translation: |
    FPPE setting with strict complementary slackness ($\beta_i = 1$ implies positive leftover),
    measurable subgradients, $M_t \to \mathcal H$, $e_t \to 0$, $\sqrt t e_t \to \infty$, and thresholds
    $w_t \to 0$ with $w_t > 0$ eventually (no rate on $\sqrt t w_t$). $\beta^b_t$ approximately solves,
    to $o_p(e_t^2)$, the proximal program over
    $\{y \in [0,1]^n : y_i = 1 \text{ whenever } \beta^\gamma_{t,i} > 1 - w_t\}$. Then the conditional law of
    $(\beta^b_t - \beta^\gamma_t)/e_t$ converges to $c$ times the FPPE limit law.

- alias: "thm_4_numerical"
  label: "Theorem 4"
  grade: "side result"
  back_translation: |
    The previous entry with the numerical Hessian, $\eta_t \to 0$, $\sqrt t \eta_t \to \infty$.

- alias: "thm_6"
  label: "Theorem 6"
  grade: "regularity"
  back_translation: |
    Items i.i.d., bounded values, $b > 0$, limit FPPE $\beta^*$ with leftover $\delta^*$, $C^2$ expected
    highest bid, a sampled pacing sequence, measurable subgradients, exchangeable weights with $c = 1$
    and a uniform moment of order $p > 2$, $e_t \to 0$, $\sqrt t e_t \to \infty$,
    $M_t \to \mathcal H$, $\kappa \in [0, \infty]$, and $\alpha \in (0,1)$. Let
    $L_t(y, \delta) = H_t(y) - \sum \delta_i (1 - y_i)$,
    $T_t(\beta, \delta) = -\inf \{t (L_t(y, \delta) - L_t(\beta, \delta)) : y > 0,
    \|\sqrt t (y - \beta)\| \le \kappa\}$,
    $T^b_t = -\inf_{y \ge 0} [e_t (G^b)^T (y - \beta^\gamma_t) + \tfrac12 \|y - \beta^\gamma_t\|^2_{M_t}]/e_t^2$,
    and $T^\infty = -\inf_{\|h\| \le \kappa} (G^T h + \tfrac12 h^T \mathcal H h)$,
    $G \sim N(0, \Omega)$. If the CDF of $T^\infty$ is continuous at its $(1-\alpha)$-quantile, then
    $\liminf P((\beta^*, \delta^*) \in C_t(q_t)) \ge 1 - \alpha$, where $q_t$ is the $(1-\alpha)$-quantile
    of $T^b_t$ given the data and $C_t(q)$ is the set of $(\beta, \delta)$ with $T_t \le q$,
    $\sum (1 - \beta_i) \delta_i = 0$, $0 \le \beta \le 1$, and $0 \le \delta \le b$.

- alias: "thm_6_numerical"
  label: "Theorem 6"
  grade: "side result"
  back_translation: |
    The previous entry with $M_t = \hat H(\beta^\gamma_t, \eta_t)$, $\eta_t \to 0$,
    $\sqrt t \eta_t \to \infty$.

- alias: "thm_7"
  label: "Theorem 7"
  grade: "regularity"
  back_translation: |
    Items i.i.d., bounded values, $b > 0$, an LFM with $C^2$ expected highest bid, a sampled Fisher
    sequence, exchangeable weights with scale $c$ and a uniform moment of order $p > 2$, $e_t \to 0$,
    $\sqrt t e_t \to \infty$. $\beta^b_t$, measurable in the weights, minimizes to $o_p(e_t^2)$ over the
    positive orthant the dual with weights $1 + e_t \sqrt t (W_\tau - 1)$, with probability tending to 1.
    Then the conditional law of $(\beta^b_t - \beta^\gamma_t)/e_t$ converges to $c$ times the LFM limit
    law $N(0, \mathcal H^{-1} \Omega \mathcal H^{-1})$.

- alias: "thm_8"
  label: "Theorem 8"
  grade: "extra hypothesis"
  back_translation: |
    LFM setting with a sampled Fisher sequence whose multipliers are measurable for large $t$,
    measurable subgradients, exchangeable weights with scale $c$ and uniform moment, $e_t \to 0$,
    $\sqrt t e_t \to \infty$, and $M_t \to \mathcal H$ in probability. $\beta^b_t$ solves, to
    $o_p(e_t^2)$ over the nonnegative orthant, the proximal program. Then the conditional law of
    $(\beta^b_t - \beta^\gamma_t)/e_t$ converges to $c$ times the LFM limit law.

- alias: "thm_8_numerical"
  label: "Theorem 8"
  grade: "extra hypothesis"
  back_translation: |
    The previous entry with $M_t = \hat H(\beta^\gamma_t, \eta_t)$, adding the step conditions
    $\eta_t > 0$, $\eta_t \to 0$, $\sqrt t \eta_t \to \infty$.

- alias: "thm_10_bootstrap"
  label: "Theorem 10"
  grade: "regularity"
  back_translation: |
    Items i.i.d., bounded values, $b > 0$, any $\beta > 0$ (not necessarily an equilibrium) with $C^2$
    expected highest bid, $\beta^\gamma_t$ with $\sqrt t (\beta^\gamma_t - \beta) = O_p(1)$, measurability,
    measurable subgradients, exchangeable weights with scale $c$ and uniform moment,
    $M_t \to \mathcal H$, $e_t \to 0$, $\sqrt t e_t \to \infty$. The conditional law of $T^b_t$ converges to
    the law of $-\inf_{h \in R^n} (G^T h + \tfrac12 h^T \mathcal H h)$, $G \sim N(0, c^2 \Omega)$.

- alias: "thm_10_statistic"
  label: "Theorem 10"
  grade: "matched"
  back_translation: |
    Items i.i.d., bounded values, $b > 0$, a limit FPPE $(\beta^*, \delta^*)$ with $C^2$ expected highest
    bid, and $\kappa \in [0, \infty]$: $T_t(\beta^*, \delta^*)$ converges in distribution to
    $-\inf_{\|h\| \le \kappa} (G^T h + \tfrac12 h^T \mathcal H h)$, $G \sim N(0, \Omega)$.

- alias: "thm_10_dominance"
  label: "Theorem 10"
  grade: "regularity"
  back_translation: |
    For a positive definite matrix $H$, any covariance matrix $\Gamma$, any $\kappa$, and any real $y$,
    $P(y < -\inf_{\|h\| \le \kappa} (G^T h + \tfrac12 h^T H h)) \le
    P(y < -\inf_{h \in R^n} (G^T h + \tfrac12 h^T H h))$ for $G \sim N(0, \Gamma)$.

- alias: "thm_10_equality"
  label: "Theorem 10"
  grade: "matched"
  back_translation: |
    For $\kappa = \infty$ the value over the ball equals the value over $R^n$.

- alias: "sec_4_4_attained"
  label: "Section 4.4 (optimal differencing step)"
  grade: "repair"
  back_translation: |
    In the two-buyer market with values $1$ and $2u$, $u$ uniform on $[0,1]$, and independent samples, there is a constant $C > 0$ such that for all large $t$ the mean squared error of the cross entry of $\check{\mathcal H}$, computed at $\beta^*$ with the step $\eta = t^{-1/5}$, is at most $C\,t^{-4/5}$.
```

## Proof sketches

```yaml
- label: "Definition 1"
  sketch: |
    `def_1` is the definition by demands. `isEquilibrium_iff_isLimitLFM` shows that, for positive budgets and positive mean values, the KKT conditions of an equilibrium give an allocation to highest bidders at prices `max_k β_k v_k` in which each buyer spends the budget, and conversely. Existence (`exists_isLimitLFM`) comes from `exists_isEquilibrium` for the continuum market, transported through that equivalence.

- label: "Definition 2"
  sketch: |
    The observed market is defined by demands with supply `σ` per item and no cap on a buyer's share. `isObservedLFM_iff_isLimitLFM` identifies it with a market on a measure space whose supply is `σ` times the counting measure, so every result for a general finite supply applies to it.

- label: "Definition 3"
  sketch: |
    The pacing equilibrium is stated by first-order conditions. Existence (`exists_isLimitFPPE`) takes an optimal point of the primal program with quasilinear buyers (`exists_isQLPrimalOptimal`) and converts it through `isQLEquilibrium_iff_isLimitFPPE`. Uniqueness of the multipliers (`IsLimitFPPE.beta_unique`) follows from the dual objective being strictly convex in `β`, through its logarithms.

- label: "Definition 4"
  sketch: |
    The observed pacing equilibrium keeps the supply per item and the price separate. `isObservedFPPE_iff_isLimitFPPE` rewrites it as the limit definition for `σ` times the counting measure, with each price equal to the first-price auction price.

- label: "Definition 6"
  sketch: |
    The printed definition caps each share at one. `cappedLFM_counterexample` checks, in a market with two buyers, two items, supply one half per item, and equal budgets, that two different allocations and price vectors both satisfy the capped conditions, with different multipliers `b_i / u_i`; the second does not minimize the dual objective and is not an equilibrium without the cap. The repair drops the cap, which gives Definition 2.

- label: "Definition 7"
  sketch: |
    A definition: the observed first-price pacing equilibrium of the sampled items.

- label: "Assumption 1"
  sketch: |
    A definition: every buyer whose multiplier equals one has a positive leftover budget.

- label: "Assumption 2"
  sketch: |
    `SmoothDual` asks for the dual objective to be twice continuously differentiable near `β*`. `smoothDual_iff` removes the logarithms, which are smooth at positive multipliers, so only the mean highest bid matters.

- label: "Equation (4)"
  sketch: |
    The equilibrium allocation is a subgradient of the mean highest bid, and in a Fisher market each buyer spends the budget, so the utility is `b_i / β_i`. Adding the subgradient inequality to the concavity bound for the logarithms shows that `β` minimizes the dual objective over the positive orthant (`IsLimitLFM.dualObjective_le`). Strict convexity of the logarithmic part gives uniqueness.

- label: "Equation (6)"
  sketch: |
    For a pacing market the same subgradient argument is used on `(0,1]^n`, where the leftover budget of a buyer at the bound has the right sign. `IsLimitFPPE.dualObjective_sub_ge` keeps the curvature of `-log`, which gives a quadratic lower bound on the excess of the dual objective and hence uniqueness.

- label: "Equation (5)"
  sketch: |
    The multipliers of the sampled Fisher markets are asymptotically linear with influence function `-H^{-1}(u - E u)`, where `u` is the vector of values won (`IsLimitLFM.isAsymptoticallyLinear`); the root-`t` rate is borrowed from pacing markets by rescaling values. The multivariate central limit theorem then gives `IsLimitLFM.tendstoInDistribution_multipliers`, and `multiplierVar_univ` writes the covariance as `H^{-1} Ω H^{-1}`.

- label: "Equation (8)"
  sketch: |
    Under strict complementary slackness, unpaced buyers have multiplier exactly one in large samples and the paced buyers satisfy an unconstrained first-order expansion, so the multipliers are asymptotically linear (`IsLimitFPPE.isAsymptoticallyLinear`). The central limit theorem gives `IsLimitFPPE.tendstoInDistribution_pacing`, and `multiplierVar_eq` identifies the covariance as `(P H P)^+ Ω (P H P)^+`.

- label: "Section 2.3 (Hessian positive definite)"
  sketch: |
    The dual objective is a convex function (the mean highest bid) minus `Σ b_i log β_i`. Its second derivative in any nonzero direction is therefore at least that of the logarithmic part, which is positive when all budgets are positive.

- label: "Definition 5"
  sketch: |
    `IsExchangeableWeights` collects exchangeability, nonnegativity, the sum `t`, and the limit of the average squared deviation; the moment condition is a separate predicate, corrected from the printed one: its bound is uniform in `t`. The uniformity matters: put weight `1 + c√t` on one randomly chosen item and `1 - c√t/(t-1)` on each other item. These weights satisfy the other conditions, with average squared deviation `c²(1 + 1/(t-1))`, and have all moments for each `t` (`isExchangeableWeights_spike`), but no moment above order two is bounded in `t` (`not_hasUniformWeightMoment_spike`).

- label: "Example 2"
  sketch: |
    Multinomial weights count how often each item is drawn in `t` draws with replacement, so they are exchangeable and sum to `t`. The average squared deviation minus `1 - 1/t` is an average of centred tie indicators over ordered pairs of draws; these are uncorrelated across different pairs, so its mean square is at most `2/t` (`multinomial_mse_le`) and Chebyshev's inequality gives `c² = 1`. Third moments are bounded using `n^3 ≤ 4·2^n` and `(1 + 1/t)^t ≤ e`.

- label: "Example 3"
  sketch: |
    The weights are the fixed vector that drops `⌊αt⌋` items and rescales the others, in a uniformly random order. The average squared deviation is then not random and tends to `α/(1-α)`, and every weight is bounded uniformly in `t`, so all moments are bounded.

- label: "Example 4"
  sketch: |
    Independent draws are divided by their average, with all weights set to one when the sum is zero. The strong law on an infinite product space gives the limit `Var w / (E w)²` of the average squared deviation. For the moments, the event that the average falls below half the mean has exponentially small probability (truncation and a Hoeffding bound), on it each weight is at most `t`, and off it the weight is at most `2w/E w`.

- label: "Equation (10)"
  sketch: |
    Completing the square writes the objective as half the squared distance to `-H^{-1}ξ` in the norm of `H`, up to a constant, so a minimizer over the closed cone exists by compactness and is unique by strict convexity. A variational inequality for two minimizers gives a Lipschitz bound in `ξ`, hence continuity; scaling the variable gives homogeneity; without sign constraints the first-order conditions on the free coordinates give the projected inverse.

- label: "Section 4.1 (support of the limit)"
  sketch: |
    A buyer who wins no item has a zero partial derivative of the highest bid almost everywhere, so the corresponding component of the Gaussian is degenerate at zero (`IsLimitFPPE.support_subset`). The printed equality fails in a market where the two buyers each win half the items: the two components of the gradient are perfectly negatively correlated, so the limit lives on a line (`support_counterexample`). Only the inclusion is used later.

- label: "Example 1"
  sketch: |
    With one degenerate buyer the cone has a single inequality. The proof checks the KKT conditions of the closed form in each of the two cases, the sign of the multiplier of the inequality, and concludes by uniqueness (`eq_coneArgmin_of_multiplier`), for every value of `G`.

- label: "Example 5"
  sketch: |
    With no degenerate buyers the cone is a linear subspace, and `coneArgmin` equals the projected inverse of `H` applied to `-G`, obtained from the first-order conditions and uniqueness.

- label: "Example 6"
  sketch: |
    With two degenerate buyers the four cases are the four active sets. In each, the closed form and its Lagrange multipliers satisfy the KKT conditions, so it is the minimizer by uniqueness. The formulas agree with the paper's; two factors in the printed derivation (the denominator of `Q_2` and `B h_1`) are wrong but do not affect them.

- label: "Equation (24)"
  sketch: |
    The minimizer over the sign cone is the minimizer on the face given by its own active set, so some candidate set attains the smallest value among the feasible candidates, and each such candidate equals `h(G)` by uniqueness. The indicator sum equals `h(G)` only if exactly one candidate is best: `ae_sum_candidates_eq` gets this almost surely when the law of `G` charges no hyperplane, because a tie forces a coordinate of a face minimizer, a nonzero linear function of `G`, to vanish. `sum_candidates_tie` shows that with a tie the sum returns twice the solution.

- label: "Theorem 9"
  sketch: |
    The market with values `1` and `2u`, budgets `2/5` and `3/5`, and uniform `u` has mean highest bid `β₂ + β₁²/(4β₂)` near `β* = (4/5, 4/5)`. The second difference of the highest bid at one item vanishes unless the two bids are within `8e` of each other, so its second moment is of order `1/e`, not `1/e²`; the mean squared error of the cross derivative is therefore of exact order `e⁴ + 1/(te)` (`stepMarket_mse_bounds`), and divided by the printed `e⁴ + 1/(te²)` it tends to zero for `e = t^(-1/4)`. The printed proof adds the second moments of separate first differences and misses the cancellation. The repair proves the upper bound `e⁴ + 1/(te)` in general (`oracle_hessian_mse`, with the objective `C⁴`) and, separately, that the estimated multipliers change the estimate by `o_p(1/(√t e))` (`feasible_sub_oracle_pacing` and `_fisher`, with `C³`).

- label: "Theorem 5"
  sketch: |
    The printed rate is an upper bound but not the exact order. The repair (`feasible_hessian_rate_pacing` and `_fisher`) splits the error of `Ĥ` into the deterministic bias, of order `e²` by Taylor's theorem, the fluctuation at `β*`, of order `1/√(te)` from the second-moment bound near ties, and the effect of estimating `β*`, which is of smaller order when `t e³ → ∞` (sufficient for this proof; by hand, `√t e → ∞` is enough). The printed rate has `1/(√t e)` in place of `1/√(te)`, so the ratio of the two rates is at most `√t e³ + √e`; when this tends to zero, the error of `Ĥ` divided by the printed rate tends to zero in probability in every smooth market (`feasible_printed_rate_pacing` and `_fisher`). In the market with values `1` and `2u`, the step `t^(-1/4)` meets the conditions of the theorem and gives the counterexample. The printed argument inherits the missed cancellation of Theorem 9.

- label: "Section 4.4 (optimal differencing step)"
  sketch: |
    In the two-buyer market the cross difference of the objective minus the Hessian entry is `-(5/8)e²/(16/25 - e²)`. The noise of `Ȟ` divided by `e²` has mean square at most `1/(t e⁵)`, and `Ĥ - Ȟ` divided by `e²` also vanishes when `t e⁵ → ∞`, so at the recommended `e = t^(-1/6)` the error of `Ĥ` times `t^(1/3)` tends to `-125/128` in probability (`stepMarket_feasible_bias`). At `t^(-1/5)` the corrected Theorem 5 gives `O_p(t^(-2/5))`, which is of smaller order. For `Ȟ` more is proved: the lower bound `(e⁴ + 1/(te))/60` on the mean squared error holds for every `t` and every small `e`, and splitting on whether `e` exceeds `t^(-1/5)` shows that no step beats order `t^(-4/5)`. The upper bound of Theorem 9 at `e = t^(-1/5)` shows that this step attains it (`stepMarket_mse_optimal_step`).

- label: "Definition 8"
  sketch: |
    A definition: the Attouch–Wets distance between the epigraphs tends to zero in probability. The witness is a sequence of functions with a dip that moves to the origin.

- label: "Definition 9"
  sketch: |
    The Lean definition keeps the two outer inequalities of the displayed chain, for the infima over finitely many open and closed rectangles. `definition_9_counterexample` shows that the moving dip converges in probability and satisfies these inequalities but that its infima over closed rectangles do not converge in distribution to those of the limit, which is the other printed form of the definition. The middle inequality of the chain always holds, because each open rectangle lies in the closed one.

- label: "Lemma 1"
  sketch: |
    Let `X_t = dip`, a function that is lower at the origin only, and `Y_t` the dip moved to `1/t`. Then `Y_t` epi-converges to `dip` in probability and `X_t` converges in distribution to `dip`. The sum `X_t + Y_t` has infimum at least one on `(-1, 1)` for every large `t`, because the two dips never coincide, whereas the limit `2·dip` has a smaller infimum there, which violates the upper inequality for the open rectangle.

- label: "Claim 3"
  sketch: |
    For one buyer with value one the local error computed with the printed coefficient does not vanish when `e√t → ∞` (`tendsto_localError_printed`), because the quadratic term needs the factor one half. With that factor, `claim_3_uniform` splits the error into the centred sample average of the highest-bid remainder, which is `o_p(e/√t)` uniformly on bounded sets by Claim 1, and the Taylor remainder of the population objective, which is `o(e²)`.

- label: "Section 4.1 (limit distribution of FPPE)"
  sketch: |
    Buyers with budget left over have multiplier exactly one with probability tending to one. In the local coordinates the sample dual objective is a quadratic `G_t·h + h'Hh/2` plus `o_p(1)` at bounded random `h`, and the constraint set becomes a sign cone, so the rescaled estimation error is within `o_p(1)` of `coneArgmin` at `G_t` (`IsLimitFPPE.tendstoInMeasure_sub_coneArgmin`). The central limit theorem for `G_t` and continuity of `coneArgmin` finish the proof.

- label: "Section 4.1 (buyers with leftover budget)"
  sketch: |
    The sampled mean utility of the buyer converges in probability to its limit, which is below the budget. In a pacing equilibrium of the sample a buyer with leftover budget has multiplier exactly one, so the sampled multiplier equals one with probability tending to one (`IsLimitFPPE.tendsto_prob_unpaced`, from the companion paper). On that event `β^γ_i - 1` is zero, whatever it is multiplied by, which gives `o_p(1/√t)` and the point mass. The coordinate of `J_FPPE` is zero because the cone of the limit program fixes it at zero.

- label: "Theorem 1"
  sketch: |
    Given the data, `t^(-1/2) Σ (W_τ - 1) ∇F(θ^τ, β*)` has the limit `N(0, c² Cov ∇F)`: the Lean proof conditions on the values of the weights and applies Bolthausen's combinatorial central limit theorem to their random order. The weighted dual objective has the quadratic expansion of the sample one, with a remainder whose conditional second moment is small, and convexity gives the rate, so `√t (β^b - β*)` is close to the minimizer of the quadratic with the reweighted gradient. Subtracting the expansion of `√t (β^γ - β*)` cancels the data part, and Slutsky's lemma for conditional laws gives the result; no empirical process theory is needed because the data side enters only at `β*`. `exchangeable_bootstrap_approx` replaces the exact `β^γ` by a minimizer up to `o_p(1/t)`, for which the same expansion of `√t (β^γ - β*)` holds.

- label: "Theorem 2"
  sketch: |
    In the one-buyer market `β^γ` is `min(1, 1/mean value)`, so `√t (β^γ - 1)` converges to `min(Z₁, 0)` and, jointly with the bootstrap error, the pair converges to `(Z₁, min(Z₁ + Z₂, 0) - min(Z₁, 0))` with independent `Z₁, Z₂`. If the conditional law converged to that of `min(Z, 0)`, the bootstrap error would be asymptotically independent of the data with that law. The joint limit is not the product: the second component is nonpositive when `Z₁ > 0` and is positive when `Z₁ < 0 < Z₂`. The statement assumes a nonconstant value and proves failure of convergence in probability.

- label: "Section 4.2 (limits in the one-buyer example)"
  sketch: |
    The closed form of the one-buyer multiplier and the central limit theorem give the limit `min(Z, 0)` of the sample error, and the multinomial bootstrap central limit theorem gives the joint limit with the bootstrap error. The printed conditional limit given `Z₁` cannot hold in probability: `not_condLawTendsto` rules out convergence of the conditional law, in probability, to any fixed law, and so to that of `min(Z, 0)`, since the bootstrap error stays dependent on the data.

- label: "Claim 1"
  sketch: |
    The remainder `F(β + e h) - F(β) - e ∇F·h` divided by `e` is Lipschitz in `h` with a constant that does not depend on `e`, and it vanishes at items without a tie at `β` once `e` is small, so its second moment tends to zero at each `h`. Given the weights, the centred sum has sub-Gaussian increments by Hoeffding's lemma, and Dudley's theorem makes it equicontinuous in probability; a finite net then turns the pointwise bound into one over a bounded set. For the bootstrap the weights are fixed first, and the average of their squared deviations from one is bounded in probability by Definition 5.

- label: "Claim 2"
  sketch: |
    The highest bid at `β + e h`, divided by `e` and centred at `β`, is Lipschitz in `h` with a constant that does not depend on `e`. The chaining bound used for Claim 1 gives a modulus of continuity in probability for the centred sample average and for the bootstrap average, uniformly over pairs in a bounded set at distance at most `r_t → 0`. No smoothness is used.

- label: "Claim 4"
  sketch: |
    The bootstrap gradient converges conditionally to `c G` (`condLawTendsto_bootGrad`), and the map from a gradient to the quadratic process in `C(K)` is continuous, so the process at the limiting Hessian and centre converges by the continuous mapping theorem. Replacing the Hessian by its estimate and moving the centre by `(β* - β^γ)/e`, which is `o_p(1)`, changes the process by `o_p(1)` uniformly on `K`. `process_pacing` and `process_fisher` apply this to the multipliers of the sampled equilibria, whose root-`t` rate is known, and to the numerical Hessian, which is consistent.

- label: "Theorem 3.2"
  sketch: |
    The bootstrap gradient converges conditionally to `c G`. With no buyer having budget left over, the rescaled set `([0,1]^n - β^γ)/e` is close on every ball to the sign cone of the degenerate buyers, because `(β^γ - β*)/e` vanishes when `√t e → ∞`. `condLawTendsto_coneArgmin` then shows that the approximate minimizer is close to `coneArgmin` at the bootstrap gradient, and homogeneity turns the limit into `c J_FPPE`; the numerical version uses consistency of `Ĥ`.

- label: "Theorem 4"
  sketch: |
    Under strict complementary slackness, `{i : β^γ_i > 1 - w_t}` equals the set of unpaced buyers and those buyers have `β^γ_i = 1`, with probability tending to one, for any positive `w_t → 0`. The reduced set then looks like the subspace with those coordinates fixed, and the proximal argument of Theorem 3.2 (`condLawTendsto_proximal`) applies. The paper's condition on `√t w_t` is not needed.

- label: "Theorem 6"
  sketch: |
    The sample statistic is within `o_p(1)` of the value of the quadratic program over the ball at the sample gradient, so it converges to that value at `G`. The bootstrap statistic converges conditionally to the value over the whole space, which dominates it. `le_liminf_prob_le_quantile` then gives coverage of at least `1 - α` from continuity of the limiting distribution function at the quantile, and the true pair satisfies the region's constraints by the equilibrium conditions; `κ = ∞` is included.

- label: "Theorem 8"
  sketch: |
    The rescaled orthant contains every fixed ball with probability tending to one, so the proximal argument applies with the whole space as the cone, and the limit is that of `-H^{-1} G` times `c`. The statement adds consistency of the Hessian estimate, which the paper omits; `proximal_fisher_numerical` supplies it for the finite-difference estimate with `η → 0` and `√t η → ∞`.

- label: "Theorem 10"
  sketch: |
    `T^b` is the value of the proximal quadratic over the rescaled orthant, which is within `o_p(1)` of the value over the whole space at the bootstrap gradient, so it converges conditionally (`condLawTendsto_bootStat`). `T^γ` is treated the same way with the sample gradient and the ball (`tendstoInDistribution_lagrangianStat`). Dominance holds pointwise in `G` because a value over a smaller set is smaller, and the two coincide for `κ = ∞`.

- label: "Theorem 3.1"
  sketch: |
    The weights can be negative, so convexity is not available. First, the population objective grows at least like the smaller of a quadratic and a linear function of the distance from `β*`, while the weighted remainder of the bids is bounded at every dyadic distance by chaining, so the approximate minimizer is within `O_p(e)` of `β*`. Then the maximal inequality behind Claim 1, for the sample and for the weights, gives, uniformly over bounded sets of directions, the expansion `G·h + h'Hh/2` of the local objective, with `G` the bootstrap gradient plus a term from the sample that vanishes because `e√t → ∞`. The box looks like the sign cone of the degenerate buyers at this scale, so the solution is within `o_p(1)` of `coneArgmin` at the bootstrap gradient, whose conditional limit is `c G`.

- label: "Theorem 7"
  sketch: |
    The proof of Theorem 3.1 with the positive orthant in place of the box. Near `β*`, whose coordinates are positive, the rescaled orthant contains every ball in the limit, so the cone is the whole space and the limit is that of `-H^{-1} G` times `c`. Far from `β*` the growth of the objective keeps the solution close with probability tending to one, although a minimizer can fail to exist for a fixed sample.
```

## Verification

- **Lean.** `axcheck.sh LiaoKroerBootstrap` passes: 118 aliases, none vacuous, no witness missing.
- **Mirror test.** `tests/test_exact_liao_kroer_bootstrap.py` (40 tests, mostly exact fractions).
- **Exact checks.** `proof_check.py`: all checks pass. They cover findings 1, 2, 5 to 10, the sign
  slip and the Lipschitz constant in finding 11, the ties in Equation (24), the constants in Examples
  2 and 3, and Examples 1 and 6 against an exact enumeration of active sets on 400 random integer
  instances with all four cases of Example 6 hit.
- **Simulation.** `simulate.py`: the mean squared error of the feasible Hessian estimate for `t` up to
  `10⁵`, and the conditional bootstrap laws of Theorem 2.
- **By hand only.** The CDF remark, the two-point limit in finding 2, and the repair of Lemma 1.
- **Independent review.** Two re-derivations from the source, of commit 89da365 and of the later
  additions (Theorems 1, 3.1, 5, and 7, Claims 1 to 4, Definition 5, and Sections 4.1 and 4.4), and
  a back-translation of every tagged statement. None found a major or moderate problem. Two later
  additions had no second reader: `sec_4_4_attained`, a corollary of `thm_9_exact`, and
  `condLawTendsto_iff_tendstoInLawInProbability`.

## Upstream results used

- PaperLib `bolthausen_combinatorial_clt_gaussianReal`, for `tendsto_permAverage`. PaperLib's
  bootstrap CLT covers multinomial resampling only; the exchangeable theorem includes that case, so
  it is not used.
- PaperLib `IsSubgaussianIncrementProcess.ae_continuous_and_bounds_of_isSeparableProcess`, for the
  maximal inequality in `LipschitzClass.lean`.
- PaperLib `convex_tendstoInMeasure_uniform_on_closedBall`, for `tendsto_prob_convex_ball`.
- TauCeti `tendstoInProbability_pi_iff` and continuous mappings, through
  `Statistics/Asymptotics/AsymptoticallyLinear.lean`.
- TauCeti `Measure.quantile` and `lt_quantile_iff`, for Theorem 6.
- TauCeti `boundedLipschitzDist` and its equivalence with weak convergence, for `CondLawTendsto`.
- Mathlib `tendstoInDistribution_inv_sqrt_mul_sum_sub`, the central limit theorem, for Section 4.2.
