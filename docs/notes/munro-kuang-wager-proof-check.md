# Proof check: Munro, Kuang & Wager, "Treatment Effects in Market Equilibrium" (arXiv:2109.11647)

Lean: `ExperimentLib/Papers/MunroKuangWager/` (namespace
`ExperimentLib.MunroKuangWager`): `MarketEquilibrium.lean` (the exact results),
`Witness.lean` (a linear market, a two-unit sample and a two-cell targeting problem), `Paper.lean`
(the index). Built by the `ExperimentLib.Papers.MunroKuangWager.+` glob. Sorry-free; the
aliases use only `propext`, `Classical.choice` and `Quot.sound`. No Python mirror: the source had
none.

Provenance: moved on 2026-12-13 from the budget-splitting project's `prior-work/`
(`PriorWork/MunroKuangWager.lean`, `PriorWork/Witness/MunroKuangWager.lean`, written 2026-12-11).
Statements are unchanged.

Source: arXiv v4 (1 Feb 2025, the latest on 2026-12-13); LaTeX in
`~/data/experiment-lib/papers/2109.11647/src/`. Licence: arXiv non-exclusive
distribution license 1.0 (`formalPapers := .ineligible`). Theorems, propositions and lemmas share
one counter (Theorem 1 to Proposition 23); assumptions (1 to 6) and designs (1, 2) are numbered
separately. Equations are numbered consecutively through the paper.

Read from: LaTeX source (arXiv 2109.11647v4, `paper2.tex`), for the outline below and the
re-check of the findings on 2026-12-14. The original formalization (2026-12-11) read a PDF text
extraction of the same v4 (`pdftotext` output in CausalSmith's
`doc/research/_topics/20261104-172520_budget_interference/sources/2109.11647.txt`); every
finding that depends on printed symbols (the closed forms (10), the definitions of `σ_D²` in
Theorem 5 and `σ̄_D²` in (18), and the `τ_TOT` remark after (2)) has since been checked against
the LaTeX and stands.

## Summary

The exact content of the paper is right. Theorem 2's closed forms sum to the derivative of the
population policy value, and the implicit-function step behind it can be derived rather than
assumed. Proposition 6's variance gap is an identity, not just an inequality. `τ_TOT` is indeed
not identified from local quantities. The asymptotic results (CLTs, consistency) are not
formalized.

Findings:

1. **Theorem 2 is proved at the population level (remark; Lean).** The paper states it as limits
   `τ*_ADE = lim E[τ_ADE]`, `τ*_AIE = lim E[τ_AIE]` of finite-market quantities. What is proved is
   that the closed forms (10) sum to `V'(π)` for `V(π) = y_π(p*_π)` (`hasDerivAt_value`), the
   population form of `τ_MPE = τ_ADE + τ_AIE`. The derivative of `p*` needs `p*_π` interior and
   `ξ_z` invertible (Assumption 3) plus strict differentiability of `z(w, ·)` at `p*` (implied by
   Assumption 6.3's `C²`); uniqueness is needed only locally (`exists_hasDerivAt_pstar`, from
   Mathlib's implicit function theorem).
2. **Proposition 6's gap is exact (remark; Lean).** `σ_D² − σ̄_D² = E[(a(1) − a(0))²]` with
   `a(1) = ε(1) − π Δ(1)`, `a(0) = ε(0) + (1 − π) Δ(0)` (`sigmaD2_sub_sigmaBarD2`); the proof's
   AM–GM and Cauchy–Schwarz steps are not needed. In eq. (16) `W` is independent of `(ε, Δ)`;
   `sigmaD2` averages it out explicitly.
3. **`τ_TOT` is not identified (confirmed; Lean witness).** Two markets with the same net demand
   and outcomes below price `3/4` agree in `p*`, `ξ_z`, `ξ_y`, `τ_ADE`, `τ_AIE` and `τ_MPE` near
   `π = 1/2` but have total effects `1` and `5/4` (`tot_not_identified`).

   The witness's second outcome `p + max(p − 3/4, 0)` has a kink at `3/4`, so it lies outside
   Assumption 6.3's `C²` class. That is enough for the remark, which says `τ_TOT` cannot be
   estimated "without further assumptions" and inherits only Assumptions 1 and 2; replacing the
   kink by `max(p − 3/4, 0)³` would keep the conclusion inside the smooth class (total effects `1`
   and `1 + 1/64`), but is not formalized (remark).

The 2026-12-14 re-check against the LaTeX found slips in results that are not formalized. Each was
found while transcribing the outline, derived independently by the re-derivation reviewer, and
checked by hand; (4) and (5) were also checked against the LaTeX by the lead.

4. **Eq. (24) has the wrong normalization, so Theorem 8 fails as printed (moderate; by hand).**
   `σ̂_I²` is normalized by `1/(n √h_n)`. Under Design 2, `|U_ij| = h_n`, so each summand
   `((Y_i − Z_iᵀ[ξ̂_zᵀ]⁻¹ξ̂_y) U_iᵀ ξ̂_z⁻¹ τ̂ᶻ)²` is `O_p(h_n²)` and the printed `σ̂_I²` is
   `O_p(h_n^{3/2}) → 0`, while `σ_I² = Q_zᵀ E[ν_i²] Q_z` does not depend on `h_n`. The intended
   normalization is `1/(n h_n²)`: the confidence interval `τ̂_I ± 1.96 σ̂_I/(√n h_n)` and the
   second-order adjustment in Appendix `ap:2ndorder` both treat `σ̂_I` as `O(1)`. Theorem 8's
   claim `σ̂_I² → σ_I²` holds with that normalization; the appendix gives no proof.
5. **Theorem 3's CLT variance, eq. (13), prints `Δ_i(1)` twice (minor; by hand).** The expansion
   (11) just above has `π_i Δ_i(1, p*) + (1 − π_i) Δ_i(0, p*)`; (13) has `(1 − π_i) Δ_i(1, p*)`.
   With `ε = 0`, `π = 1/2`, `Z(1) = ζ`, `Z(0) = −ζ`, the true variance is 0 and the printed one is
   `Var ζ` (up to the `Δ` scaling).
6. **Lemma 15 repeats the slip (minor; by hand).** Both displays have `Δ_i(1)` where the second
   should be `Δ_i(0)`; its proof also has a sign slip (nit).
7. **Lemma 16 has the wrong sign (minor; by hand).** It prints
   `τ*_MPE = … + ξ_yᵀ ξ_z⁻¹ (z(1) − z(0))`. Differentiating the clearing condition gives
   `dp*/dπ = −ξ_z⁻¹ (z(1) − z(0))`, so the term enters with a minus, as in Theorem 2 and the
   paper's own `eq:Bn`.
8. **Lemma 14 omits the sandwich (minor; by hand).** Its limit law is printed `N(0, Var Z_i)`;
   Theorem 1, which it feeds, has `ξ_z⁻¹ Var(Z_i) ξ_z⁻ᵀ`, which is right.
9. **Theorem 5's expansion prints remainder `o_p(1)` (nit; by hand).** That is true but too weak
   for the `√n` CLT; the appendix uses `o_p(n^{-1/2})`. The appendix proof of Theorem 5 also
   prints `+ε_i(0)` in a variance display where the theorem has `−ε_i(0)` (nit; the sign matters
   in principle because `ε(0)` and `Δ(0)` are correlated, but the theorem's own display is right).

Findings 4 to 9 are on results tagged `paper_not_formalized`; their severities are on those tags.

## Paper outline

Reconstructed from the LaTeX after the Lean was written (this template postdates the
formalization), so it is not the frozen pre-Lean outline the guide asks for. Equation labels use
the paper's consecutive numbering.

```yaml
estimand: "tau_MPE = tau_ADE + tau_AIE in the sample, and the population limits tau*_ADE, tau*_AIE (eq. (6))"
settings:
  large-market:
    random: "the sample of unit-level functions (Y_i(w, p), Z_i(w, p), X_i), the treatments W_i and the price shifters U_i"
    fixed: "the population distribution, the treatment policy pi (constant, pi_i, or pi(x)), the number of goods J"
    law: "(Y_i(w, .), Z_i(w, .), X_i) i.i.d. from the population (Assumption 1); W_i ~ Bernoulli(pi_i) (Design 1), plus U_ij uniform on {-h_n, +h_n} under Design 2; P_n(W) as in Assumption 2; n -> infinity"
    results: ["Remark (τ_TOT not identified)", "Theorem 1", "Theorem 2", "Theorem 3", "Theorem 4", "Theorem 5", "Proposition 6", "Theorem 7", "Theorem 8", "Theorem 10", "Theorem 11", "Lemma 14", "Lemma 15", "Lemma 16", "Lemma 17", "Proposition 23"]
  design-expectation:
    random: "the treatment vector W only (E_pi holds the sample fixed); in Proposition 9 also the sample, through the outer E[. | X_k = x]"
    fixed: "the potential outcomes Y_i(w) for w in {0,1}^n, with arbitrary interference"
    law: "W_i independent Bernoulli(pi_i), 0 < pi_i < 1"
    results: ["Equation (5)", "Proposition 9"]
  population-targeting:
    random: "the covariate X_i drawn from the population"
    fixed: "the population CADE functions tau*_CADE(x), tau*,z_CADE(x), the baseline policy pi(.) and its clearing price p*_pi"
    law: "the population distribution of X_i; values and constraints are population expectations"
    results: ["Proposition 12", "Theorem 13", "Proposition 18", "Lemma 19"]
  empirical-process:
    random: "i.i.d. random functions F_in of the price"
    fixed: "the compact price set S and the constants C, L, zeta"
    law: "a distribution Q_n over random functions, for each n"
    results: ["Lemma 20", "Lemma 21", "Lemma 22"]
results:
  - label: "Assumption 1"
    kind: assumption
    source: own
    statement: |
      Each market participant is characterized by a latent
      outcome function $Y_{i}(w_i, \, p)$ and a net demand function $Z_{i}(w_i, \ p)$,
      such that given treatment $W_i \in \cb{0, \, 1}$, market prices $P_n \in \RR^J$ and
      (optional) price perturbations $U_i \in \RR^J$,
      we have $Y_i = Y_i(W_i, \, P_n + U_i)$ and $Z_i = Z_i(W_i, \, P_n + U_i)$.
      The quantities $Y_{i}(w_i, \, p)$, $Z_{i}(w_i, \ p)$ and $X_i$ for
      $i = 1, \, \ldots, \, n$ are drawn independently from a population distribution.
    inherits: []
    depends_on: []
    readings:
      - choice: "independent or i.i.d."
        reading: "i.i.d. draws from one population distribution"
        evidence: "the same sentence says 'from a population distribution', and the population moments y(w, p), z(w, p) of Section 2.2 are unit-free"
  - label: "Assumption 2"
    kind: assumption
    source: own
    statement: |
      The market prices satisfy $P_n = P_n(\wvec)$, where $P_n(\wvec)$
      endogenously sets net demand to approximately 0 with high probability in the following sense.
      There exists a sequence $a_n$ with $\lim \limits_{n \to \infty} a_n \, \sqrt{n} = 0$ and
      constants $b, \, c_1 > 0$ such that, for every
      $\wvec \in \cb{0,\, 1}^n$ and for $U_i$ drawn IID from any distribution on $[-b, +b]^J$,
      \begin{equation}
      \set_{\wvec} = \cb{p \in \RR^J : \Norm{\frac{1}{n} \sum \limits_{i=1}^n
      Z_{i}(w_i, p + U_i)}_2 \leq a_n }
      \end{equation}
      is non-empty with probability at least $1 - e^{-c_1n}$ for all $n$. On the event where this
      set is non-empty, the market price is in this set, $P_n(\wvec) \in \set_{\wvec}$.
    inherits: ["Assumption 1"]
    depends_on: []
    readings: []
  - label: "Design 1"
    kind: assumption
    source: own
    statement: |
      \textbf{Bernoulli Randomized Trial.}
      Each unit has a known randomization probability $\pi_i$ satisfying
      $\eta \leq \pi_i \leq 1 - \eta$ for some $\eta > 0$, and treatment is generated as
      $W_i \sim \text{Bernoulli}(\pi_i)$. The $\pi_i$ may be constant, functions of $X_i$, or
      random.\footnote{In Design \ref{def:rct} there are no price perturbations, i.e., $U_i = 0$
      for all $i \in \{1, \ldots, n \}$.}
    inherits: []
    depends_on: []
    readings: []
  - label: "Design 2"
    kind: assumption
    source: own
    statement: |
      \textbf{Augmented Randomized Trial.} Treatment $W_i$ is randomized according to Design
      \ref{def:rct}. In addition, the experimenter generates random price perturbations
      $U_i \in \RR^J$, such that for $i \in \{ 1, \, \ldots, n \} $ and
      $j \in \{1, \, \ldots, J \}$, $ U_{ij}$ is drawn independently and uniformly at random from
      $\{-h_n , +h_n \}$ where $h_n = c n^{-\alpha}$ with $\frac{1}{4} < \alpha < \frac{1}{2}$ and
      $c > 0$ is a constant.
    inherits: []
    depends_on: ["Design 1"]
    readings: []
  - label: "Eq. (2)"
    kind: definition
    source: own
    statement: |
      The total treatment effect is the average difference in outcomes from treating everyone
      versus no one in the market,
      \tau_{\text{TOT}} = \frac{1}{n} \sum_{i = 1}^n \p{Y_{i}(1, \, P_n(\mathbf{1}_n) + U_i )
      - Y_{i}(0, \, P_n(\mathbf{0}_n)+ U_i )},
      where $\mathbf{1}_n$ and $\mathbf{0}_n$ are $n$-length vectors of 1s and 0s.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: []
    readings: []
  - label: "Remark (τ_TOT not identified)"
    kind: result
    source: own
    statement: |
      However, without further assumptions, estimating $\tau_{\text{TOT}}$ from a single
      (connected) market is impossible, as it requires predicting behavior at prices that are far
      from anything seen in the experiment.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Eq. (2)"]
    readings:
      - choice: "what 'impossible' means; the text gives no proof"
        reading: "tau_TOT is not a function of the local quantities the experiment identifies (p*_pi, xi_z, xi_y, tau_ADE, tau_AIE, tau_MPE): two markets can agree on all of them and differ in tau_TOT"
        evidence: "the stated reason is that tau_TOT needs behavior at prices far from those seen; footnote in Section 3.2 says the experiment cannot identify full demand curves"
  - label: "Eqs. (3)-(4)"
    kind: definition
    source: own
    statement: |
      For any $n$-length vector of Bernoulli randomization probabilities $\pivec$, write
      V_n(\pivec) = \EE[\pivec]{\frac{1}{n} \sum_{i = 1}^n Y_i},
      where we use the notation
      $\EE[\pivec]{\cdot} = \EE{\cdot \cond \cb{Y_i(w, \, p), \, Z_i(w, \, p), U_i}_{i=1}^n}$
      to denote expectations over the Bernoulli treatment assignment while holding the sample
      (i.e., the potential outcomes) fixed. [...]
      \tau_{\text{MPE}} = \frac{d}{d\varepsilon} V(\pivec + \varepsilon \mathbf{1}_n)|_{\varepsilon=0}.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: []
    readings:
      - choice: "V versus V_n in (4)"
        reading: "V in (4) is V_n of (3)"
        evidence: "(4) is stated for the sample, right after (3); no other V is defined there"
  - label: "Equation (5)"
    kind: result
    source: "cited: Hu, Li and Wager (2022), Theorem 1 (hu2021average in the paper)"
    statement: |
      \citet{hu2021average} show that the marginal policy effect can be decomposed into the sum
      of two sample average treatment effects [...]. Here, the notation $(W_i = a ; \bm W_{-i})$
      represents the random vector we obtain by first sampling $ \bm W $, and then setting its
      $ i $-th coordinate to a fixed value $ a $:
      & \tau_{\text{MPE}} = \tau_{\text{ADE}} + \tau_{\text{AIE}}, \\
      & \tau_{\text{ADE}} = \frac{1}{n} \sum \limits_{i=1}^n \mathbb E_{\pi}[ Y_i(W_i = 1,
        P_n( W_i = 1 ; \bm W_{-i}) + U_i )- Y_i(W_i = 0, P_n(W_i = 0; \bm W_{-i}) + U_i ) ], \\
      & \tau_{\text{AIE}} = \frac{1}{n} \sum \limits_{i=1}^n \sum \limits_{j \neq i}
        \mathbb E_{\pi}[ Y_j(W_j, P_n(W_i = 1; \bm W_{-i}) + U_i )
        - Y_j(W_j, P_n(W_i = 0; \bm W_{-i}) + U_i) ].
    inherits: []
    depends_on: ["Eqs. (3)-(4)"]
    readings:
      - choice: "the shifter in the AIE summand, printed U_i for unit j's outcome"
        reading: "U_j, unit j's own shifter"
        evidence: "Assumption 1 gives Y_j = Y_j(W_j, P_n + U_j); the identity is an instance of Hu et al.'s result for arbitrary potential outcomes Y_j(w), which holds for either"
      - choice: "the interference model"
        reading: "arbitrary potential outcomes Y_i(w), w in {0,1}^n; the price structure is not used"
        evidence: "Hu et al. (2022) prove it for general interference; Section 4.1 restates it as 'valid under general patterns of interference'"
  - label: "Eq. (6)"
    kind: definition
    source: own
    statement: |
      & \tau^*_{\text{ADE}} = \lim \limits_{n \rightarrow \infty} \mathbb E[\tau_{\text{ADE}}]
        = \lim \limits_{n \rightarrow \infty} \mathbb E[ Y_i (W_i = 1; \bm W_{-i})
        - Y_i(W_i =0; \bm W_{-i})], \\
      & \tau^*_{\text{AIE}} = \lim \limits_{n \rightarrow \infty} \mathbb E[\tau_{\text{AIE}} ]
        = \lim \limits_{n \rightarrow \infty} (n-1) \cdot \mathbb E[ Y_{j} (W_i = 1; \bm W_{-i})
        - Y_{j}( W_i = 0; \bm W_{-i}) ].
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Equation (5)"]
    readings: []
  - label: "Section 2.2 notation"
    kind: definition
    source: own
    statement: |
      Let $y(p) = \mathbb E[Y_i(W_i, p)]$ and $z(p) = \mathbb E[Z_i(W_i, p)]$. For
      $w \in \{0, 1\}$, let $y(w, p) = \mathbb E [ Y_i(w, p)]$ and
      $ z(w, p) = \mathbb E[ Z_i(w, p)]$. Define $ p^*_{\pi}$ to be the price that clears the
      population market when the treatment is allocated according to $\pi(\cdot)$, i.e.,
      $p^*_{\pi} = \{ p: z( p) = 0 \}$.
    inherits: ["Assumption 1"]
    depends_on: []
    readings:
      - choice: "z(p) with W_i random"
        reading: "z(p) = E[pi(X_i) z(1, p, X_i) + (1 - pi(X_i)) z(0, p, X_i)], which is pi z(1, p) + (1 - pi) z(0, p) for constant pi"
        evidence: "W_i ~ Bernoulli(pi_i) independently of the potential outcomes (Design 1)"
  - label: "Assumption 3"
    kind: assumption
    source: own
    statement: |
      Market prices take values in a compact set $\set \subset \RR^J$ almost surely.
      Given any randomization policy $\pi$, there is a unique population market-clearing price
      $p^*_\pi \in \set$ that satisfies $z(p^*_{\pi}) = 0.$
      The Jacobian $\xi_z = \nabla_{ p} z(p^*_{\pi}) $ (i.e., the $J \times J$ matrix with
      $j$-th row $\nabla^{\top}_p z_j(p^*_{\pi})$) is full rank.
    inherits: []
    depends_on: ["Section 2.2 notation"]
    readings: []
  - label: "Assumption 4"
    kind: assumption
    source: own
    statement: |
      For each market participant $i$, net demand for the $j$-th good is approximately monotone
      decreasing in the price of the $j$-th good. There exists a constant $C > 0$ such that the
      following holds almost surely for all units $i$, goods $j$, treatment levels
      $w \in \cb{0, \, 1}$, and prices $p \in \mathcal{S}$, and for any
      $0 < \varepsilon \leq 1$:
      Z_{ij}(w, \, p - \varepsilon e_j) \geq Z_{ij}(w, \, p + \delta)
      \geq Z_{ij}(w, \, p + \varepsilon e_j), \ \text{ for all } \ \Norm{\delta}_2 \leq C\varepsilon,
      where $e_j$ denotes the $j$-th basis vector.
    inherits: []
    depends_on: ["Assumption 3"]
    readings: []
  - label: "Assumption 5"
    kind: assumption
    source: own
    statement: |
      The outcome function is the sum of a random Lipschitz function of $p$, $H_i(w, \, p)$, and a
      fixed transformation $\psi(\cdot)$ of $Z_i(w, \, p)$, prices $p$, and a (possibly
      unobserved) bounded random variable $\Gamma_i(w) \in \mathcal G \subset \mathbb R^m$, that
      is Lipschitz in each of its arguments:
      Y_i(w,\, p) = H_i(w, \, p) + \psi(\Gamma_i(w), \, Z_i(w, \, p), \, p).
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 6"
    kind: assumption
    source: own
    statement: |
      The following regularity conditions hold:
      1. Net demand and outcome functions are uniformly bounded, i.e., there is a constant
      $M < \infty$ such that, almost surely, $\abs{Y_i(w, \, p)} \leq M$ and
      $\abs{Z_{ij}(w, \ p)} \leq M$ for all $w \in \{0, 1\}$, $p \in \mathcal S$ and
      $j \in \{1, \ldots, J \}$.
      2. Net demand is weakly continuous in $p$. There is a constant $L > 0$ such that for all
      pairs of prices $p ,\, p'$, all $w$, and all $j$, we have
      $\mathbb E[ (Z_{ij}(w, p) - Z_{ij}(w, p'))^2] \leq L \Norm{p - p'}_2$.
      3. For all $p \in \mathcal S$ and $w \in \{0, 1\}$, $y(w, p)$, $z(w, p)$, $ y(p)$ and
      $z(p)$ are twice continuously differentiable in $p$ with bounded first and second
      derivatives.
      4. We have non-trivial variation in responses: For all $w \in \cb{0, \, 1}$ and
      $p \in \set$, $\Var{Y_i(w, \ p)} > 0$, and $\Var{Z_i(w, \ p)}$ is positive definite, i.e.,
      $\Var{Z_i(w, \ p)} \succ 0$.
    inherits: []
    depends_on: ["Section 2.2 notation"]
    readings: []
  - label: "Theorem 1"
    kind: result
    source: own
    statement: |
      Under Assumptions 1, 2, 3, 4 and 6 and either Design 1 or 2, the equilibrium price satisfies
      &P_n(\bm W) - p^*_{\pi} = - \xi_z^{-1} \, \frac{1}{n}\sum \limits_{i=1}^n
        Z_i(W_i, p^*_{\pi}) + o_p(n^{-1/2}), \\
      &\sqrt{n}\p{P_n(\bm W) - p^*_{\pi}} \Rightarrow \nn\p{0, \, \xi_z^{-1}
        \Var{Z_i(W_i, p^*_{\pi})} \p{ \xi_z^{-1}}^\top},
      where $\xi_z$ is as defined in Assumption 3.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 6", "Design 1", "Design 2"]
    depends_on: ["Lemma 14", "Lemma 21", "Lemma 22"]
    readings: []
  - label: "Theorem 2"
    kind: result
    source: own
    statement: |
      Under Assumptions 1, 2, 3, 4, 5 and 6 and either Design 1 or 2,
      the population estimands are
      & \tau^*_{\text{ADE}} = y(1, p^*_{\pi}) - y(0, p^*_{\pi}), \\
      & \tau^*_{\text{AIE}} = - \xi_y^{\top} \xi_z^{-1} [z(1, p^*_{\pi}) - z(0, p^*_{\pi})],
      where $\xi_y = \nabla_p \mathbb E[Y_i(W_i, p^*_{\pi})]$ is a $J \times 1$ vector
      and $\xi_z$ is as defined in Assumption 3.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6", "Design 1", "Design 2"]
    depends_on: ["Eq. (6)", "Section 2.2 notation", "Theorem 1", "Lemma 15", "Lemma 16"]
    readings:
      - choice: "what 'the population estimands are' asserts"
        reading: "the limits in (6) exist and equal the closed forms (10); their sum is the derivative of the population policy value y(p*_pi) in pi"
        evidence: "(6) defines tau* 'whenever the limits below exist', and the text after (6) says the next section shows 'these limits in fact exist'; Lemma 16 gives tau*_MPE as the sum"
      - choice: "xi_y"
        reading: "the gradient at p*_pi of the mixed outcome y(p) = E[Y_i(W_i, p)], i.e. pi grad y(1, p*) + (1 - pi) grad y(0, p*) for constant pi"
        evidence: "Section 2.2 defines y(p) = E[Y_i(W_i, p)]"
  - label: "Theorem 3"
    kind: result
    source: own
    statement: |
      Under the conditions of Theorem 2,
      \tau_{\text{ADE}} = \frac{1}{n} \sum \limits_{i=1}^n \Big (Y_i(1, p^*_{\pi})
      - Y_i(0, p^*_{\pi}) - \p{\pi_i \Delta_i(1, \, p^*_\pi) + (1 - \pi_i) \Delta_i(0, \, p^*_\pi) }
      \Big ) + o_p(1/\sqrt{n}),
      where
      \Delta_i(w, \, p) = \nabla_p^{\top}[ y(1, p) - y(0, p) ] \xi_z^{-1} Z_i(w, \, p).
      Furthermore, writing $\varepsilon_i(w) = Y_i(w, p^*_{\pi}) - y(w, p^*_{\pi})$, we have
      \sqrt{n}\p{\tau_{\text{ADE}} - \tau^*_{\text{ADE}}} \Rightarrow \nn\p{0, \, \Var{
      \varepsilon_i(1) - \varepsilon_i(0) - \p{\pi_i \Delta_i(1, \, p^*_\pi)
      + (1 - \pi_i) \Delta_i(1, \, p^*_\pi) }}}.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6"]
    depends_on: ["Theorem 2", "Lemma 15"]
    readings:
      - choice: "the second Delta in the CLT variance (13), printed Delta_i(1, p*)"
        reading: "Delta_i(0, p*_pi)"
        evidence: "the expansion (11) just above has (1 - pi_i) Delta_i(0, p*_pi), and the CLT is that expansion's variance"
  - label: "Theorem 4"
    kind: result
    source: own
    statement: |
      Under the assumptions of Theorem 2,
      $\tau_{\text{AIE}} \overset{p}{\to} \tau^*_{\text{AIE}}$,
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6"]
    depends_on: ["Theorem 2", "Lemma 16"]
    readings: []
  - label: "Eq. (14)"
    kind: definition
    source: own
    statement: |
      \hat \tau_{\text{ADE}} = \frac{1}{n} \sum \limits_{i=1}^n \left [ \frac{W_i Y_i }{\hat \pi}
      - \frac{(1-W_i)Y_i}{ 1 - \hat \pi} \right], \ \ \ \
      \hat \pi = \frac{1}{n} \sum \limits_{i=1}^n W_i.
    inherits: []
    depends_on: []
    readings: []
  - label: "Theorem 5"
    kind: result
    source: own
    statement: |
      Under the conditions of Theorem 2 and with uniform treatment randomization probabilities
      $\pi_i=\pi$ for all $i$, under Design 1 or Design 2,
      \hat \tau_{\text{ADE}} = \tau^*_{\text{ADE}} + \frac{1}{n} \sum \limits_{i=1}^n
      \p{\frac{W_i \varepsilon_i(1)}{\pi} - \frac{(1 - W_i) \varepsilon_i(0)}{1 - \pi}
      - \Delta_i(W_i, \, p^*_\pi)} + o_p(1),
      where $\varepsilon_i(w) = Y_i(w, p^*_\pi) - y(w, p^*_\pi)$ and $\Delta_i(w, \, p)$ is as in
      Theorem 3. Furthermore,
      \sqrt{n} \left ( \hat \tau_{\text{ADE}} - \tau^*_{\text{ADE}} \right) \Rightarrow
      \mathcal{N} (0, \sigma^2_D), \ \ \ \
      \sigma^2_D = \EE{\p{ \frac{W_i \varepsilon_i(1)}{ \pi} - \frac{( 1- W_i) \varepsilon_i(0)}{
      1- \pi } - \Delta_i(W_i, p^*_{\pi})}^2}.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6", "Design 1", "Design 2"]
    depends_on: ["Theorem 2", "Theorem 3", "Eq. (14)"]
    readings:
      - choice: "the remainder printed o_p(1) in the expansion"
        reading: "o_p(1/sqrt(n)), as the CLT that follows needs"
        evidence: "Theorem 3's analogous expansion has o_p(1/sqrt n), and the CLT at rate sqrt(n) would not follow from o_p(1)"
  - label: "Eq. (18)"
    kind: definition
    source: own
    statement: |
      &\sqrt n \p{\hat \tau_{\text{ADE}} - \tau_{\text{ADE}}} \Rightarrow \nn\p{0, \, \bsigma_D^2}, \\
      &\bsigma_D^2 = \pi \p{1 - \pi} \EE{ \left (\frac{ \varepsilon_i(1) }{\pi}
      + \frac{ \varepsilon_i(0)}{1 - \pi} - \p{\Delta_i(1, p^*_{\pi}) - \Delta_i(0, p^*_{\pi})}
      \right )^2}.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6"]
    depends_on: ["Theorem 3", "Theorem 5"]
    readings: []
  - label: "Proposition 6"
    kind: result
    source: own
    statement: |
      Under the conditions of Theorem 5, $\bsigma^2_D \leq \sigma^2_D$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6", "Design 1"]
    depends_on: ["Theorem 5", "Eq. (18)"]
    readings:
      - choice: "the joint law of W_i and (epsilon_i, Delta_i) inside sigma_D^2"
        reading: "W_i ~ Bernoulli(pi) independent of (epsilon_i(0), epsilon_i(1), Delta_i(0, p*), Delta_i(1, p*))"
        evidence: "Design 1 with pi_i = pi (Theorem 5's condition) randomizes W_i independently of the sampled unit"
  - label: "Eqs. (19)-(20)"
    kind: definition
    source: own
    statement: |
      \hat \tau_{\text{AIE}} = - \hat \gamma^{\top} \cdot \hat {\tau}^{z}_{\text{ADE}}, \ \ \ \
      \hat {\gamma} = (\bm U^{\top} \bm Z)^{-1} (\bm U^{\top} \bm Y),
      where $\hat {\gamma}$ is a $J \times 1$ vector that estimates $[\xi^{\top}_z]^{-1} \xi_y $.
      The direct effect of the treatment on net demand is estimated via a difference-in-means
      estimator,
      \hat {\tau}^z_{\text{ADE}} = \frac{1}{n} \sum \limits_{i=1}^n \left [ \frac{W_i { Z}_i}{\hat
      \pi }- \frac{(1- W_i) {Z}_i}{ 1 - \hat \pi } \right ] .
    inherits: ["Design 2"]
    depends_on: ["Eq. (14)"]
    readings: []
  - label: "Theorem 7"
    kind: result
    source: own
    statement: |
      Suppose the Assumptions of Theorem 2 hold and that treatment and price-shifters are assigned
      according to Design 2. Then, the estimated average indirect effect can be written as:
      \hat \tau_{\text{AIE}} = \tau^*_{\text{AIE}} - \frac{1 }{n h_n^2} \, \sum \limits_{i=1}^n
      Q_z^{\top} U_{i} \nu_i(W_i) + o_p\p{\frac{1}{\sqrt{n} h_n}},
      where $\nu_i(W_i) = Y_i(W_i, p^*_{\pi}) - Z_i(W_i, p^*_{\pi}) ^{\top} [\xi_z^{-1}]^{\top}
      \xi_y $ and $Q_z = \xi_z^{-1} [\tau^{*,z}_\text{ADE}]$.
      Furthermore, this estimator satisfies a central limit theorem
      \sqrt{n}{h_n} \left ( \hat \tau_{\text{AIE}} - \tau^*_{\text{AIE}} \right) \Rightarrow
      \mathcal{N}(0, \sigma^2_I), \ \ \ \
      \sigma^2_I = Q_z^{\top} \mathbb E[\nu^2_i(W_i) \, I_{J \times J}] Q_z
      where $I_{J \times J}$ is the $J \times J$ identity matrix.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6", "Design 2"]
    depends_on: ["Theorem 2", "Eqs. (19)-(20)"]
    readings:
      - choice: "tau^{*,z}_ADE, not defined before Theorem 7"
        reading: "z(1, p*_pi) - z(0, p*_pi), the net-demand analogue of tau*_ADE"
        evidence: "Theorem 10 defines tau^{*,z}_CADE(x) = z(1, p*, x) - z(0, p*, x), and Q_z must make -xi_y^T Q_z equal tau*_AIE of Theorem 2"
  - label: "Eqs. (23)-(24)"
    kind: definition
    source: own
    statement: |
      & \hat \sigma^2_D = \frac{1}{n} \sum \limits_{i=1}^n \left [ \frac{W_i \hat \varepsilon_i(1)
      }{ \hat \pi} - \frac{(1 - W_i )\hat \varepsilon_i(0)} {1 - \hat \pi} - (\hat {\xi}_{y1}
      - \hat {\xi}_{y0})^{\top} [\hat {\xi}_z]^{-1} Z_i \right ]^2, \\
      & \hat \varepsilon_i(w) = Y_i - \frac{1}{n_w} \sum \limits_{i : W_i = w} Y_i, \\
      [...]
      \hat \sigma^2_I = \frac{1}{n \sqrt h_n} \sum \limits_{i=1}^n \left ( (Y_i -{ Z}_i^{\top}
      [\hat {\xi}^{\top}_z]^{-1}\hat { \xi}_y) U^{\top}_{i} \hat {\xi}_z ^{-1} \hat
      {\tau}^z_{\text{ADE}} \right)^2
    inherits: ["Design 2"]
    depends_on: ["Eqs. (19)-(20)"]
    readings:
      - choice: "the normalization 1/(n sqrt(h_n)) in sigma-hat_I^2"
        reading: "1/(n h_n^2), so that the estimator targets sigma_I^2 of Theorem 7"
        evidence: "each summand is of order h_n^2 since U_i has entries of size h_n; only 1/(n h_n^2) gives the limit Q_z^T E[nu^2] Q_z that Theorem 8 claims"
  - label: "Theorem 8"
    kind: result
    source: own
    statement: |
      Under the Assumptions of Theorem 7, $ \hat {\sigma}^2_D \overset{p}{\to} \sigma^2_D$ and
      $ \hat {\sigma}^2_I \overset{p}{\to} \sigma^2_I$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6", "Design 2"]
    depends_on: ["Theorem 5", "Theorem 7", "Eqs. (23)-(24)"]
    readings: []
  - label: "Eqs. (26)-(27)"
    kind: definition
    source: own
    statement: |
      \bar \tau_{\text{CADE}}(x) = \mathbb E[Y_i(W_i = 1; W_{-i}) - Y_i(W_i = 0; W_{-i}) | X_i = x]
      [...]
      \bar \tau_{\text{CAIE}}(x) = (n-1) \mathbb E[Y_{j}(W_i = 1; W_{-i}) - Y_{j} (W_i =0 ; W_{-i})
      | X_i = x]
    inherits: ["Assumption 1"]
    depends_on: []
    readings: []
  - label: "Proposition 9"
    kind: result
    source: own
    statement: |
      Let $Y_i(\wvec)$ be potential outcome functions with an arbitrary sampling distribution,
      and let treatment be generated as $W_i \sim \text{Bernoulli}(\pi_i)$ with treatment
      assignment probabilities $0 < \pi_i < 1$ that may be dependent on the $Y_i(\wvec)$. Then,
      \bar \tau_{\text{MPE}}(x) = \bar \tau_{\text{CADE}}(x) + \bar \tau_{\text{CAIE}}(x), \ \ \ \
      \bar \tau_{\text{MPE}}(x) := \mathbb E \left [ \frac{\partial}{\partial \pi_k}
      \sum \limits_{i=1}^n \mathbb E_{\pi}[Y_i(\bm W) ]\Big | X_k = x\right].
    inherits: []
    depends_on: ["Eqs. (26)-(27)", "Equation (5)"]
    readings:
      - choice: "the unit index: tau-bar_MPE conditions on X_k, while (26)-(27) condition on X_i"
        reading: "the CADE and CAIE on the right are those of the perturbed unit k (i = k in (26)-(27))"
        evidence: "the proof applies Hu et al. (2022, Theorem 1) to the partial derivative in pi_k"
  - label: "Theorem 10"
    kind: result
    source: own
    statement: |
      Under the Assumptions of Theorem 2, and the additional assumption that for all
      $x \in \mathcal S$, $y(w, p, x)$ and $z(w, p, x)$ is continuously differentiable in $p$ for
      all $p \in \mathcal S$. Then, the population conditional average direct effect is:
      \lim \limits_{n \rightarrow \infty} \bar \tau_{\text{CADE}}(x) = \tau^{*}_{\text{CADE}}(x)
      = y(1, p^*_{\pi}, x) - y(0, p^*_{\pi}, x).
      The population conditional average indirect effect is:
      \tau^*_{\text{CAIE}}(x) = -\xi_y^{\top} \xi_z^{-1}\tau^{*,z}_{\text{CADE}}(x) , \ \ \ \
      \tau^{*,z}_{\text{CADE}}(x) = z(1, p^*_{\pi}, x) - z(0, p^*_{\pi}, x),
      and is the limit of $ \bar \tau_{\text{CAIE}}(x)$, where the convergence is over all sets
      with positive measure:
      \lim \limits_{n \rightarrow \infty} \EE{\bar \tau_{\text{CAIE}}(X)
      - \tau^*_{\text{CAIE}}(X) \cond X \in S} = 0
      for all sets $S \subseteq \xx$ such that $\PP{X \in S} > 0$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6"]
    depends_on: ["Theorem 2", "Eqs. (26)-(27)"]
    readings:
      - choice: "'for all x in S', where S is the price set"
        reading: "for all x in the covariate space X"
        evidence: "x is a covariate value; the same sentence uses S for prices"
  - label: "Theorem 11"
    kind: result
    source: own
    statement: |
      Let $N_k(x)$ be the $k$ closest observations to $x$ in terms of covariate distance
      $\Norm{X_i - x}_2$, breaking ties randomly if needed. Suppose that we collect data under
      Design 1, and construct the $k$-nearest neighbor estimator for $\tau_{\text{CADE}}(x)$ as
      \htau_{\text{CADE}}(x) = \frac{\sum_{\cb{i \in N_k(x) : W_i = 1}} Y_i}{\abs{\cb{i \in N_k(x)
      : W_i = 1}}} - \frac{\sum_{\cb{i \in N_k(x) : W_i = 0}} Y_i}{\abs{\cb{i \in N_k(x) : W_i =
      0}}}.
      Under the assumptions of Theorem 10, suppose furthermore that the conditional distribution
      of $\cb{Y_i(w, \, p), \, Z_i(w, \, p)}$ given $X_i = x$ varies continuously in $x$. Then,
      given any sequence $k \rightarrow \infty, \, k/n \rightarrow 0$, the $k$-nearest neighbor
      estimator is consistent,
      \htau_{\text{CADE}}(x) \rightarrow_p \tau_{\text{CADE}}^*(x),
      at any point $x \in \xx$ with positive local mass, i.e., with
      $\PP{\Norm{X_i - x}_2 \leq \varepsilon} > 0$ for any $\varepsilon > 0$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6", "Design 1"]
    depends_on: ["Theorem 10"]
    readings: []
  - label: "Eqs. (34)-(35)"
    kind: definition
    source: own
    statement: |
      V(\nu) = \limn \EE{\EE[\nu]{Y_i}} = \EE{(1 - \nu(X_i)) Y_i(0, \, p^*_\nu)
      + \nu(X_i) Y_i(1, \, p^*_\nu) },
      where $\EE[\nu]{Y_i}$ denotes expected rewards under the considered new policy
      $\nu(\cdot)$. The optimal policy is defined as
      \nu^*(\cdot) = \stackrel[{\nu \, : \, \xx \rightarrow [0, \, 1]}]{}{\argmax} \cb{ V(\nu):
      p^*_{\nu} = p^*_{\pi} },
      where $p^*_{\nu}$ is the population equilibrium price under $\nu(\cdot)$.
    inherits: ["Assumption 1", "Assumption 3"]
    depends_on: ["Section 2.2 notation"]
    readings: []
  - label: "Proposition 12"
    kind: result
    source: own
    statement: |
      Under the assumptions of Theorem 2, optimizing the target (34) across all asymptotically
      equilibrium-stable policies is equivalent to solving the following linear optimization
      problem:
      \nu^*(\cdot) = \stackrel[{\nu \, : \, \xx \rightarrow [0, \, 1]}]{}{\argmax}
      \cb{\EE{\nu(X_i) \, \tau^*_{\text{CADE}}(X_i)} : \EE{\p{\nu(X_i) - \pi(X_i)}
      \tau^{*,z}_{\text{CADE}}(X_i)} = 0}.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6"]
    depends_on: ["Eqs. (34)-(35)", "Theorem 10"]
    readings:
      - choice: "'asymptotically equilibrium-stable'"
        reading: "p*_nu = p*_pi, the constraint in (35)"
        evidence: "(35) defines the problem with that constraint, and the text before it says the policy maintains the population equilibrium price p*_pi"
      - choice: "tau*_CADE and tau*,z_CADE"
        reading: "evaluated at the common clearing price p*_pi, as in Theorem 10"
        evidence: "for a stable nu, p*_nu = p*_pi, so V(nu) = E[Y_i(0, p*_pi)] + E[nu(X_i) tau*_CADE(X_i)]"
  - label: "Theorem 13"
    kind: result
    source: own
    statement: |
      Under the conditions of Proposition 12, there exists a vector $c \in \RR^J$ for which the
      asymptotic equilibrium-stable targeting problem (36) admits a solution $\nu(\cdot)$ with the
      following property: $\nu(x) = 1$ whenever
      $\tau^{*}_{\text{CADE}}(x) > c^{\top} \, \tau_{\text{CADE}}^{*,z}(x)$ and $\nu(x) = 0$
      whenever $\tau^{*}_{\text{CADE}}(x) < c^{\top} \, \tau_{\text{CADE}}^{*,z}(x)$. Furthermore,
      if there exists $b \in [0, 1]$ for which the policy
      \nu_{c,b}(x) = \begin{cases}
      1& \text{if} \ \ \tau^{*}_{\text{CADE}}(x) > c^{\top} \, \tau_{\text{CADE}}^{*,z}(x), \\
      b & \text{if} \ \ \tau^{*}_{\text{CADE}}(x) = c^{\top} \, \tau_{\text{CADE}}^{*,z}(x), \\
      0 & \text{else,}
      \end{cases}
      satisfies the constraints in (36), then this policy is optimal.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6"]
    depends_on: ["Proposition 12"]
    readings:
      - choice: "which c in the 'Furthermore' clause"
        reading: "any c in R^J (not only the one from the existence part)"
        evidence: "the sufficiency argument (weak duality with multiplier c) works for every c whose threshold rule is feasible"
      - choice: "the existence part, which the paper does not prove in the text"
        reading: "it rests on the Neyman-Pearson-type lemma of Dantzig and Wald (1951), cited before the theorem"
        evidence: "the text before Theorem 13 says 'following dantzig1951fundamental, we can verify that its solution takes on a simple parametric form'"
  - label: "Lemma 14"
    kind: result
    source: own
    statement: |
      Under the setting of Theorem 1, suppose furthermore that the market may have random price
      perturbations $U_{i}$ as in Design 2 with $\EE{U_{i}} = 0$ and $\Norm{U_{i}} \leq h_n$
      almost surely with $h_n = o(n^{-1/4})$. Then,
      P_n(\bm W) - p^*_{\pi} = -\xi_z^{-1}\, \frac{1}{n} \sum \limits_{i=1}^n
      Z_i(W_i, p^*_{\pi}+U_i) + o_p(n^{-1/2}).
      and $\mathbb E\left [ \left | \left | P_n(\bm W) - p^*_{\pi}) + \xi_z^{-1}\, \frac{1}{n}
      \sum \limits_{i=1}^n Z_i(W_i, p^*_{\pi}+U_i) \right | \right|_2^2 \right ] = o(1/n)$.
      Furthermore, $\sqrt{n}\p{P_n(\bm W) - p^*_{\pi}} \Rightarrow \nn\p{0, \,
      \Var{Z_i(W_i, p^*_{\pi})}}$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 6"]
    depends_on: ["Theorem 1", "Lemma 21", "Lemma 22"]
    readings:
      - choice: "the limit covariance, printed Var{Z_i(W_i, p*)}"
        reading: "xi_z^{-1} Var{Z_i(W_i, p*_pi)} (xi_z^{-1})^T"
        evidence: "the expansion just above it multiplies the average by -xi_z^{-1}; Theorem 1 states this covariance"
  - label: "Lemma 15"
    kind: result
    source: own
    statement: |
      Under the setting of Theorem 2, suppose furthermore that the market may have random price
      perturbations $U_{i}$ as in Design 2 with $\EE{U_{i}} = 0$ and $\Norm{U_{i}} \leq h_n$
      almost surely with $h_n = o(n^{-1/4})$. Then,
      \tau_{\text{ADE}} = \frac{1}{n} \sum \limits_{i=1}^n \p{ Y_i(1, p^*_{\pi})
      - Y_i(0, p^*_{\pi}) - \pi_i \Delta_i(1, \, p^*_\pi)- (1 - \pi_i) \Delta_i(1, \, p^*_\pi) }
      + o_p(1/\sqrt{n}),
      with $\Delta_i(w, \, p)$ as defined in (12).
      Furthermore, writing $\varepsilon_i(w) = Y_i(w, p^*_{\pi}) - y(w, p^*_{\pi})$, we have
      \sqrt{n}\p{\tau_{\text{ADE}} - \tau^*_{\text{ADE}}} \Rightarrow \nn\p{0, \, \Var{
      \varepsilon_i(1) - \varepsilon_i(0) -\pi_i \Delta_i(1, \, p^*_\pi)
      - (1 - \pi_i) \Delta_i(1, \, p^*_\pi)}}.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6"]
    depends_on: ["Theorem 3", "Lemma 14", "Lemma 17", "Lemma 22"]
    readings:
      - choice: "the second Delta, printed Delta_i(1, p*) in both displays"
        reading: "(1 - pi_i) Delta_i(0, p*_pi)"
        evidence: "Theorem 3's expansion (11), which this lemma extends to Design 2, has Delta_i(0, p*_pi)"
  - label: "Lemma 16"
    kind: result
    source: own
    statement: |
      Under the setting of Lemma 15,
      &\EE{\abs{\tau_{\text{MPE}} - \tau^*_{\text{MPE}}}} = o(1), \\
      &\tau^*_{\text{MPE}} = y(1, \, p^*_\pi) - y(0, \, p^*_\pi) + \xi_y^\top \xi_z^{-1}
      \p{z(1, \, p^*_\pi) - z(0, \, p^*_\pi)}.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6"]
    depends_on: ["Lemma 15", "Lemma 14"]
    readings:
      - choice: "the sign of the xi term, printed +"
        reading: "minus: tau*_MPE = tau*_ADE + tau*_AIE with tau*_AIE = -xi_y^T xi_z^{-1}[z(1, p*) - z(0, p*)]"
        evidence: "Theorem 2, which this lemma proves, has the minus sign; differentiating z_pi(p*_pi) = 0 gives dp*/dpi = -xi_z^{-1}[z(1, p*) - z(0, p*)]"
  - label: "Lemma 17"
    kind: result
    source: own
    statement: |
      Under the conditions of Lemma 14, changing the treatment given to any one unit cannot change
      the equilibrium price much:
      \sup_{i = 1, \ldots, \ n} \mathbb E_{\pi} [ \Norm{P_n(w_i = 1; \bm W_{-i})
      - P_n(w_i = 0; \bm W_{-i})}_2] = o_p(1/\sqrt{n}).
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 6"]
    depends_on: ["Lemma 14"]
    readings: []
  - label: "Proposition 18"
    kind: result
    source: own
    statement: |
      For every $v \in S^{J-1}$ and $b \in \mathbb R^{+}$, where $S^{J-1}$ is the unit sphere in
      $\mathbb R^J$, assume that the random variable $ \tau^*_{\text{CADE}}(X_i) - b \cdot v^{\top}
      \tau^{z, *}_{\text{CADE}}(X_i)$ has uniformly bounded density, and for every
      $v \in S^{J-1}$ that $v^{\top} \tau^{z, *}_{\text{CADE}}(X_i)$ has uniformly bounded
      density. In addition, assume that the covariance matrix of
      $ \tau^{*, z}_{\text{CADE}}(X_i)$ is positive definite, and that
      $\hat G_n(\hat c; \hat \tau) = o_p(1)$. Finally, assume that
      $\hat \tau: \mathcal X \to \mathbb R$ and $\hat \tau^z: \mathcal X \to \mathbb R$ are
      functions that are uniformly bounded and are consistent estimators of the population
      conditional average treatment effects in the following sense:
      & \mathbb E_{T}[ (\hat \tau(X_i) - \tau^*_{\text{CADE}}(X_i))^2] = o_p(1), \\
      & \mathbb E_{T} [ || \hat \tau^z_j(X_i) - \tau^{*, z}_{j, \text{CADE}}(X_i))||_2^2] = o_p(1),
      where $\mathbb E_{T}[\cdot]$ is the expectation over a random sample of test data,
      conditional on the training data used for estimation.
      Then, the estimated targeting rule is consistent for the optimal equilibrium-stable
      targeting rule in the population, \[ \hat c = c^* + o_p(1). \]
    inherits: []
    depends_on: ["Theorem 13", "Lemma 19"]
    readings: []
  - label: "Lemma 19"
    kind: result
    source: own
    statement: |
      Under the Assumptions (and notation) of Proposition 18,
      & P( \nu (X_i; \theta_n, \tau^*) \neq \nu (X_i; \theta_0, \tau^*))
        = O( || \theta_n - \theta_0||_2 ), \\
      & \sup \limits_{\theta \in \Theta} P( \nu(X_i; \theta, \hat \tau) \neq
        \nu(X_i; \theta, \tau^*)) = O( || \hat \tau^z(X_i) - \tau^{*, z}(X_i) ||_2
        + | \tau^*(X_i) - \hat \tau(X_i) |).
    inherits: []
    depends_on: ["Proposition 18"]
    readings: []
  - label: "Lemma 20"
    kind: result
    source: own
    statement: |
      Consider a class of random functions $F_{in} : \RR^J \rightarrow \RR$ with
      $F_{in} \in \mathcal G_n$ almost surely, and $\set$ is a compact subset of $\RR^J$. Let
      $\mathcal F_n = \{ F_{in}(\cdot) \to F_{in}(p) : p \in \mathcal S \}$. Suppose that, for all
      $p \in \mathcal S$, $\varepsilon \leq 1$ and $\Norm{\delta}_2 \leq C \varepsilon$, we have
      F_{in}(p - \varepsilon e_j) \geq F_{in}(p + \delta) \geq F_{in}(p + \varepsilon e_j).
      Suppose also that the $F_{in}$ have a distribution $Q_n$ under which
      \EE[Q_n]{\p{F_{in}(p) - F_{in}(p')}^2} \leq L \Norm{p - p'}_2 \text{ for all }
      p,\, p' \in \RR^J.
      Then, there exists $\theta(\set, \, C, \, L)$ depending only on the geometry of $\set$ and
      the constants given above such that, for all $\varepsilon \leq 1$,
      N_{[]} (\varepsilon, \, \mathcal F_n, \, L_2(Q_n)) \leq \theta(\set, \, C, \, L) \,
      \varepsilon^{-2J}.
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma 21"
    kind: result
    source: own
    statement: |
      We say that a random function $F_{in}$ is $\zeta$-subgaussian over $\set$ if there exists a
      constant $C$ such that, for all $n \geq 1$ and $t>0$, that
      \PP{\sup_{p \in \set} \abs{\frac{1}{n} \sum_{i = 1}^n F_{in}(p) - f(p)} >
      \frac{t}{\sqrt{n}}} \leq C t^\zeta e^{-2t^2}.
      Under Assumptions 4, 5 and 6, let $U_{i}$ be random price perturbations with
      $\EE{U_{i}} = 0$ and $\abs{U_{i}} \leq h_n$ almost surely for some sequence
      $h_n \rightarrow 0$. Suppose furthermore that $W_i$ is Bernoulli-randomized as in Design 1.
      Then, the following random functions are $\zeta$-subgaussian:
      - $Z_i(w, \, p + U_{i})$ for $w = 0,\, 1$.
      - $Z_i(W_i, \, p + U_{i})$ and $(W_i / \pi_i - (1 - W_i) / (1 - \pi_i)) Z_i(W_i, \, p + U_{i})$.
      - $Y_i(w, \, p + U_{i})$ for $w = 0,\, 1$.
      - $Y_i(W_i, \, p + U_{i})$ and $(W_i / \pi_i - (1 - W_i) / (1 - \pi_i)) Y_i(W_i, \, p + U_{i})$.
    inherits: ["Assumption 4", "Assumption 5", "Assumption 6", "Design 1"]
    depends_on: ["Lemma 20"]
    readings: []
  - label: "Lemma 22"
    kind: result
    source: own
    statement: |
      For $n = 1, \, 2, \, \ldots$, let $F_{in}(p)$ be IID random functions that are
      $\zeta$-subgaussian and weakly continuous, and whose covariances converge pointwise to a
      finite limit $\Sigma$,
      \limn \Cov{F_{in}(p) ,\ F_{in}(p')} = \Sigma(p, \, p') \text{ for all } p, \, p'.
      Then, averages of that function are asymptotically equicontinuous, i.e., they satisfy
      (asymptotic_equicont) at all $p \in \set$. Furthermore, the residuals in the asymptotic
      equicontinuty expansion,
      R_n = \sup \cb{\abs{\frac{1}{n} \sum_{i = 1}^n \p{F_{in}(p) - F_{in}(p^*) - \p{f_n(p)
      - f_n(p^*)}}} : \Norm{p - p^*} \leq \delta_n, \ p \in \set}
      satisfy $\limsup_{n \rightarrow \infty} n \, \EE{R_n^2} = 0$.
      In particular, under the assumptions of Lemma 21, averages of the following random
      functions are asymptotically equicontinuous and have residuals in the asymptotic
      equicontinuity expansion meeting the above condition:
      - $Z_i(w, \, p + U_{i})$ for $w = 0,\, 1$.
      - $Z_i(W_i, \, p + U_{i})$ and $(W_i / \pi_i - (1 - W_i) / (1 - \pi_i)) Z_i(W_i, \, p + U_{i})$.
      - $Y_i(w, \, p + U_{i})$ for $w = 0,\, 1$.
      - $Y_i(W_i, \, p + U_{i})$ and $(W_i / \pi_i - (1 - W_i) / (1 - \pi_i)) Y_i(W_i, \, p + U_{i})$.
    inherits: []
    depends_on: ["Lemma 21"]
    readings: []
  - label: "Proposition 23"
    kind: result
    source: own
    statement: |
      \textbf{Single-Good Market}. In a market with $J=1$ goods, assume that outcomes and net
      demand functions are bounded, and for all $p \in \mathcal S$ and $w \in \{0, 1\}$,
      $\mathbb P(Z_i(w, p) \text{ is continuous at } p) = 1$ and
      $\mathbb P(Y_i(w, p) \text{ is continuous at } p) = 1$. In addition, assume that
      - $\mathbb E[Z_i(w, 0) ] > 0$ and there exists a finite $b > 0$ such that
        $\mathbb E[Z_i(w, b) ] < 0 $ for $ w \in \{0, 1\}$.
      - With probability 1, $Z_i(w, p)$ is monotonically non-increasing in $p$ for
        $ w \in \{0, 1\}$.
      Let $Z_n(\bm w, p) = \frac{1}{n} \sum \limits_{i=1}^n Z_i(w_i, p)$ and
      $P_n(\bm w) = \arg \min \limits_p | Z_n(\bm w, p) |$ for $\bm w \in \{0, 1\}^n$. In cases
      where there are multiple minimizers, choose one by some deterministic rule.
      Then, Assumption 2 holds, with $U_i =0$. That is, there exist a sequence $a_n$ with
      $\lim \limits_{n \to \infty} a_n \, \sqrt{n} = 0$ and a constant $c > 0$ such that, given
      any treatment vector $\wvec \in \cb{0,\, 1}^n$,
      \set_{\wvec} = \cb{p \in \RR^J : \Norm{\frac{1}{n} \sum \limits_{i=1}^n
      Z_{i}(w_i, p)}_2 \leq a_n }.
      is non-empty with probability $1 - e^{-c_1n}$. And $P_n(\bm w) \in \set_{\wvec}$ when it is
      non-empty.
    inherits: ["Assumption 1"]
    depends_on: ["Assumption 2"]
    readings: []
symbols:
  - name: "pi"
    meaning: "the treatment policy: a constant probability (Theorems 5, 7, Proposition 6), unit probabilities pi_i (Design 1), or a function pi(x) of covariates (Section 4); p*_pi is the population clearing price under it"
  - name: "E_pi[.]"
    meaning: "expectation over the Bernoulli assignment with the sample (potential outcomes, shifters) held fixed (after (3)); E[.] without subscript averages over sampling too (before (6))"
  - name: "tau, tau*, tau-bar"
    meaning: "tau_ADE, tau_AIE are sample quantities (5); tau* are their population limits (6) and the closed forms (10); tau-bar_CADE(x), tau-bar_CAIE(x) are conditional expectations in a market of size n (26)-(27)"
  - name: "xi_y"
    meaning: "the J x 1 gradient at p*_pi of the mixed outcome y(p) = E[Y_i(W_i, p)] (Theorem 2), not of y(1, .) or y(0, .)"
  - name: "xi_z"
    meaning: "the J x J Jacobian of the mixed net demand z(p) at p*_pi, row j the gradient of z_j (Assumption 3)"
  - name: "sigma_D^2 and bsigma_D^2"
    meaning: "sigma_D^2 (Theorem 5) is the variance of tau-hat_ADE around the population tau*_ADE; bsigma_D^2 (eq. (18), printed with a bold sigma) is its variance around the sample tau_ADE"
  - name: "eta"
    meaning: "the overlap constant in Design 1 (eta <= pi_i <= 1 - eta); unrelated to any later use"
  - name: "nu"
    meaning: "a targeting policy X -> [0, 1] in Section 4.2; nu_i(W_i) in Theorem 7 is an unrelated residual"
```

## What is formalized

Population market (Section 2.1), with prices in a normed space: `ade`, `aie` (eq. (10)), the
price response `hasDerivAt_pstar_eq`, Theorem 2 (`hasDerivAt_value`, `hasDerivAt_value_of_unique`,
one good `hasDerivAt_value_scalar`, coordinates `aie_matrix` and the target of `γ̂` in eq. (19)).
Finite sample: the Bernoulli design expectation `expect`, Hu et al. (2022, Theorem 1)
(`hasDerivAt_expect_update`), and eqs. (3) to (5) (`hasDerivAt_sampleValue`). Proposition 9 is
formalized without conditioning on `X_k = x`; the conditional version averages the same identity
over units with `X_k = x`. Targeting (Section 4.2) on a finite covariate space with population
moments at the limit price: Proposition 12 (`stable_iff`, `policyMix_eq_base`) and the
sufficiency part of Theorem 13 (`threshold_optimal`, `stable_policy_optimal`).

Not formalized: Theorem 1 (asymptotic linearity and CLT of `P_n`); the limit statements of
Theorems 2 and 10; Theorems 3 to 5, 7, 8 and 11 (CLTs and consistency); the price-shifter IV
asymptotics; Proposition 18 and Lemmas 14 to 22 (empirical-process arguments); Proposition 23
(sufficient conditions for Assumption 2); the existence part of Theorem 13 (Dantzig–Wald, which
needs a non-atomic law); Assumptions 1 to 6 and Designs 1 and 2 as separate statements.

## Upstream search

Rerun by the re-derivation reviewer with `scripts/find-upstream.py -s munro-kuang-wager` (log
`~/data/experiment-lib/logs/upstream-search/2026-12-14-munro-kuang-wager.txt`). The note's earlier
line, that no M-estimation or empirical-process library exists upstream, was wrong.

- **Implicit function theorem: present.** Mathlib's
  `HasStrictFDerivAt.implicitFunctionOfProdDomain`, used for `exists_hasDerivAt_pstar`.
- **Lindeberg CLT: present.** PaperLib's `LindebergFeller.lean`.
- **Z-estimation and sandwich CLT (Theorem 1, Lemma 14): partial.** PaperLib's
  `HessianMEstimator.lean` (`tendsto_prob_bahadur_mEstimator_of_rate`) and Causalean's
  `Stat/MEstimation/ExtremumConsistency.lean`. Not checked: whether they accept approximate roots
  and the shrinking price shifts `U_i` of Design 2.
- **Stochastic equicontinuity (Lemma 22): partial.** Causalean's `Equicontinuity/Modulus.lean` and
  PaperLib's `EmpProcessDonsker.lean` cover Lipschitz and second-moment classes, not the
  subgaussian, weakly continuous setting used here.
- **Conservative variance (Proposition 6's use): partial.** Causalean's
  `Variance/Conservative.lean` is finite-population only.

So the asymptotic results are not formalized for want of a bridge to these upstream results, not
for want of any upstream library; formalizing Theorems 1, 3 and 5 is a candidate follow-up.

## Review

Independent re-derivation (Sonnet, 2026-12-14; report
`~/data/experiment-lib/logs/jrn-714/munro-kuang-wager-rederivation.md`): the reviewer re-derived
(10), the Proposition 6 gap and the `τ_TOT` remark from the LaTeX before reading the findings,
confirmed findings 1 to 3 and their severities, confirmed findings 4 to 9, and spot-checked every
alias against the paper (no sign, bar or index discrepancy on the formalized side, the risk with
the original PDF-text reading).

Back-translation (Sonnet, fresh context, 2026-12-14; blind phase in
`~/data/experiment-lib/logs/jrn-714/munro-kuang-wager-backtranslation.md`): thirteen aliases; no
drift or assumed crux; the grades support each verdict.

## Statement grades

<!--
Written by the step-9 back-translation reviewer, who read only the Lean first (docs/proof-check-guide.md,
section 2). Phase-1 (blind) back-translations: ~/data/experiment-lib/logs/jrn-714/munro-kuang-wager-backtranslation.md.
-->

```yaml
- alias: "remark_tot"
  label: "Remark (τ_TOT not identified)"
  grade: "matched"
  back_translation: |
    Take net demand z(w,p) = 1{w} - p and outcomes yA(w,p) = p, yB(w,p) = p + max(p - 3/4, 0), with
    V(π) = π y(1,π) + (1-π) y(0,π) (the clearing price is p*_π = π). Then (a) for all π, p:
    π z(1,p) + (1-π) z(0,p) = 0 iff p = π; (b) yA(w,·) = yB(w,·) on a neighbourhood of 1/2 for each w;
    (c) VA = VB on a neighbourhood of π = 1/2; (d) VA(1) - VA(0) = 1 and VB(1) - VB(0) = 5/4. So two
    markets can agree on every local quantity at π = 1/2 (p*, ξ_z, ξ_y, τ_ADE, τ_AIE, τ_MPE) and differ
    in τ_TOT. A concrete example at the population level, no hypotheses.
- alias: "eq_5"
  label: "Equation (5)"
  grade: "matched"
  back_translation: |
    For a finite unit set I with n = |I| (1/n read as 0 if n = 0), arbitrary potential outcomes
    Y_i(w), w in {0,1}^I (any interference), and any real vector π (not restricted to (0,1)), with
    E_π the Bernoulli(π_i) product expectation over W holding Y fixed:
    d/dε V_n(π + ε·1)|_{ε=0} exists and equals τ_ADE + τ_AIE, where V_n(π) = E_π[(1/n) Σ_i Y_i(W)],
    τ_ADE = (1/n) Σ_i E_π[Y_i(1_i, W_{-i}) - Y_i(0_i, W_{-i})],
    τ_AIE = (1/n) Σ_i Σ_{j≠i} E_π[Y_j(1_i, W_{-i}) - Y_j(0_i, W_{-i})].
- alias: "thm_2"
  label: "Theorem 2"
  grade: "weaker"
  back_translation: |
    Let E, F be real normed spaces, z: {0,1}×E→F, y: {0,1}×E→R, p*: R→E, π0 in R. Assume the
    market clears for π near π0 (π z(1,p*_π) + (1-π) z(0,p*_π) = 0), p* is differentiable at π0
    (assumed), z(w,·) and y(w,·) are Frechet differentiable at p*_{π0} with derivatives Dz_w, Dy_w, and
    ξ_z = π0 Dz_1 + (1-π0) Dz_0 is a continuous linear isomorphism E→F. Then the policy value
    V(π) = π y(1,p*_π) + (1-π) y(0,p*_π) is differentiable at π0 with
    V'(π0) = [y(1,p*) - y(0,p*)] - ξ_y ξ_z^{-1} [z(1,p*) - z(0,p*)], ξ_y = π0 Dy_1 + (1-π0) Dy_0.
    That is V' = τ*_ADE + τ*_AIE for the closed forms (10). No limits of finite-market quantities.
- alias: "thm_2_ift"
  label: "Theorem 2"
  grade: "weaker"
  back_translation: |
    As thm_2 with E, F complete, but p* is not assumed differentiable. Instead: z(w,·) is strictly
    differentiable at p*_{π0} (derivative Dz_w), ξ_z = mixture of Dz_w is invertible, the market clears
    along p* near π0, and p*_π is locally the unique clearing price: there is a neighbourhood S of
    p*_{π0} such that for π near π0, every p in S with π z(1,p) + (1-π) z(0,p) = 0 equals p*_π.
    Conclusion: V'(π0) = τ*_ADE + τ*_AIE (closed forms) as in thm_2. p*_{π0} is interior to S.
- alias: "thm_2_scalar"
  label: "Theorem 2"
  grade: "weaker"
  back_translation: |
    One good (E = F = R). Market clears near π0, p* differentiable at π0, z(w,·), y(w,·) have slopes
    dz_w, dy_w at p*_{π0}, and ξ_z = π0 dz_1 + (1-π0) dz_0 ≠ 0. Then V'(π0) = y(1,p*) - y(0,p*)
    - ξ_y [z(1,p*) - z(0,p*)]/ξ_z, ξ_y = π0 dy_1 + (1-π0) dy_0.
- alias: "thm_2_matrix"
  label: "Theorem 2"
  grade: "side result"
  back_translation: |
    Coordinates form of the closed form for τ_AIE. For a J×J real matrix M with unit determinant,
    ξ_z = (x ↦ Mx), a functional ξ_y(x) = g·x, any z: {0,1}×R^J→R^J and price p, with τ^z = z(1,p) - z(0,p):
    -ξ_y ξ_z^{-1} τ^z = -g·(M^{-1} τ^z) = -((M^T)^{-1} g)·τ^z, i.e. -γ^T τ^z with γ = (M^T)^{-1} g.
    A linear-algebra identity about the notation of (10); no market or limit content.
- alias: "prop_6"
  label: "Proposition 6"
  grade: "regularity"
  back_translation: |
    For any measure μ on Ω (not necessarily a probability), π in (0,1) and ε1, ε0, Δ1, Δ0 in L²(μ):
    σ̄_D² ≤ σ_D², where σ_D² = π ∫(ε1/π - Δ1)² dμ + (1-π) ∫(-ε0/(1-π) - Δ0)² dμ (the second moment of
    Wε1/π - (1-W)ε0/(1-π) - Δ(W) with W ~ Bernoulli(π) independent of the unit) and
    σ̄_D² = π(1-π) ∫(ε1/π + ε0/(1-π) - (Δ1 - Δ0))² dμ.
- alias: "prop_6_gap"
  label: "Proposition 6"
  grade: "regularity"
  back_translation: |
    Same setting as prop_6: σ_D² - σ̄_D² = ∫[(ε1 - πΔ1) - (ε0 + (1-π)Δ0)]² dμ, an exact identity
    (so the gap is nonnegative). L² integrability is the only side condition.
- alias: "prop_9"
  label: "Proposition 9"
  grade: "weaker"
  back_translation: |
    For a finite unit set I, unit k, probability vector π and any f: {0,1}^I → R (e.g. f = Σ_i Y_i,
    arbitrary interference), t ↦ E_{π[k:=t]}[f(W)] is differentiable at t = π_k with derivative
    E_π[f(1_k, W_{-k}) - f(0_k, W_{-k})]. No conditioning on X_k = x, no split of the right side into
    unit-k's own effect (CADE) and the effect on others (CAIE), no outcome or sampling structure.
- alias: "prop_12"
  label: "Proposition 12"
  grade: "extra hypothesis"
  back_translation: |
    Finite covariate space X with arbitrary real weights q, price space P (any type), z: {0,1}×P×X→G.
    Write M_ν(p) = Σ_x q_x [ν_x z(1,p,x) + (1-ν_x) z(0,p,x)]. If M_π(p0) = 0, M_ν(pν) = 0 and pν is the
    only zero of M_ν, then pν = p0 iff Σ_x q_x (ν_x - π_x)[z(1,p0,x) - z(0,p0,x)] = 0. Population
    expectations with no limits; policies are arbitrary real vectors.
- alias: "prop_12_objective"
  label: "Proposition 12"
  grade: "extra hypothesis"
  back_translation: |
    Finite X, weights q, f: {0,1}×P×X→G, any policy ν and price p:
    Σ_x q_x[ν_x f(1,p,x) + (1-ν_x) f(0,p,x)] = Σ_x q_x f(0,p,x) + Σ_x q_x ν_x [f(1,p,x) - f(0,p,x)].
    A pure algebraic identity at an arbitrary price; it says nothing about stability or about the
    argmax equivalence, which the paper asserts.
- alias: "thm_13"
  label: "Theorem 13"
  grade: "weaker"
  back_translation: |
    Finite X, q ≥ 0, τ: X→R, τ^z: X→G, c a linear functional G→R, π, ν, ν': X→R with ν_x in [0,1]
    (ν' is not assumed to lie in [0,1]). If Σ q(ν-π)τ^z = 0 and Σ q(ν'-π)τ^z = 0, and ν'_x = 1 where
    τ_x > c(τ^z_x) and ν'_x = 0 where τ_x < c(τ^z_x), then Σ q ν τ ≤ Σ q ν' τ. Sufficiency only; no
    existence of c or of a threshold policy, no tie rule b.
- alias: "thm_13_combined"
  label: "Theorem 13"
  grade: "weaker"
  back_translation: |
    Finite X, q ≥ 0, z: {0,1}×P×X→G, y: {0,1}×P×X→R, and a price map p*: (X→R)→P such that for EVERY
    real policy ν, M_ν(p*_ν) = 0 and p*_ν is the only zero of M_ν. Let ν in [0,1]^X and ν' be stable
    (p*_ν = p*_π = p*_ν'), ν' a threshold rule for a linear functional c with τ = y(1,p*_π,·) - y(0,p*_π,·)
    and τ^z the same for z. Then the mean outcome Σ q[ν y(1,p*_ν,·) + (1-ν) y(0,p*_ν,·)] is at most the
    one for ν' at p*_ν'. Sufficiency only; clearing and uniqueness are assumed for all real policies
    (also outside [0,1]), not only the three used.
```

## Proof sketches

```yaml
- label: "Remark (τ_TOT not identified)"
  sketch: |
    `tot_not_identified` is a concrete pair of markets with net demand `z(w, p) = 1{w} − p`,
    so the mixed demand vanishes exactly at `p = π` and `p*_π = π`. The outcomes are
    `y_A(w, p) = p` and `y_B(w, p) = p + max(p − 3/4, 0)`, which agree on `p < 3/4`, a
    neighbourhood of `1/2`; hence the policy values `V_A` and `V_B` agree for `π < 3/4` and
    every local quantity at `π = 1/2` coincides. The proof rewrites `max` away on that
    neighbourhood and evaluates `V(1) − V(0)` by `norm_num`, giving `1` for A and `5/4` for B.
    There is nothing to prove in the paper beyond the claim; the Lean makes the
    counterexample explicit.
- label: "Equation (5)"
  sketch: |
    `hasDerivAt_sampleValue` reduces the derivative of `V_n(π + ε·1)` to the directional
    derivative `hasDerivAt_expect_dir`: the design probability is a finite product of affine
    factors in `ε`, so the product rule gives `d/dε E[f] = Σ_k v_k E_π[f(1; W_{−k}) − f(0; W_{−k})]`
    (the signed sum is regrouped by `sum_prodErase_sign`). With `f = (1/n) Σ_i Y_i` and
    `v = 1`, linearity of `expect` (`expect_sum`) gives `(1/n) Σ_k Σ_i E[flip_k Y_i]`. Splitting
    off the `i = k` term (`Finset.add_sum_erase`) yields `τ_ADE + τ_AIE`. No interference
    structure is assumed, as in the paper's citation of Hu et al. (2022).
- label: "Theorem 2"
  sketch: |
    Only the population form is proved: the closed forms (10) are the derivative of the policy
    value `V(π) = π y(1, p*_π) + (1 − π) y(0, p*_π)`. `hasDerivAt_mix_comp` is the chain and
    product rule for a mixture along a price path, giving
    `y(1, p*) − y(0, p*) + ξ_y p*'`. Differentiating the clearing identity `mix z π (p*_π) = 0`
    the same way and using `HasDerivAt.unique` gives `p*' = −ξ_z⁻¹ [z(1, p*) − z(0, p*)]`
    (`hasDerivAt_pstar_eq`); substituting gives `hasDerivAt_value`. `hasDerivAt_value_of_unique`
    derives differentiability of `p*` from strict differentiability of `z(w, ·)`, an
    invertible `ξ_z` and local uniqueness, via the implicit function theorem
    (`HasStrictFDerivAt.implicitFunctionOfProdDomain`) in `exists_hasDerivAt_pstar`;
    `hasDerivAt_value_scalar` and `aie_matrix` restate the result for one good and in matrix
    coordinates. The limits `τ* = lim E[τ]` of the finite-market effects are not proved.
- label: "Proposition 6"
  sketch: |
    `sigmaD2_sub_sigmaBarD2` proves the exact identity
    `σ_D² − σ̄_D² = E[(a(1) − a(0))²]` with `a(1) = ε(1) − π Δ(1)` and
    `a(0) = ε(0) + (1 − π) Δ(0)`. All three integrands are integrable by `MemLp` closure
    (`MemLp.integrable_sq`), the integrals are combined with `integral_add` and
    `integral_sub`, and the pointwise difference is cleared of denominators by `field_simp`
    and `ring`. `sigmaBarD2_le_sigmaD2` follows because the right side is an integral of a
    square (`integral_nonneg`). This differs from the paper's AM-GM and Cauchy-Schwarz route,
    which is not needed.
- label: "Proposition 9"
  sketch: |
    `hasDerivAt_expect_update` is the partial derivative in `π_k` of the design expectation
    `E_π[f(W)]`, for any `f` (any interference). It specializes the directional derivative
    `hasDerivAt_expect_dir` (product rule on `assignProb`, with `sum_prodErase_sign` identifying
    the sum as `E_π[f(1; W_{−k}) − f(0; W_{−k})]`) to the direction `Pi.single k 1`, then
    composes with `t ↦ t − π_k`. The conditional version on `X_k = x` and the CADE/CAIE split
    of the paper are not formalized.
- label: "Proposition 12"
  sketch: |
    On a finite covariate space the population mean under policy `ν` is `policyMix q f ν p`.
    The algebraic identity `policyMix_eq_add` shows that moving from `π` to `ν` at a fixed
    price shifts the mean by `Σ q (ν − π) τ^z_CADE`. For `stable_iff`: if `p*_ν = p_0`, both
    mixtures vanish at `p_0`, so the shift is zero; conversely if the shift is zero then
    `policyMix ν p_0 = 0`, and uniqueness of the clearing price under `ν` forces `p_ν = p_0`.
    `policyMix_eq_base` gives the objective `E[Y(0)] + E[ν τ_CADE]` by the same pointwise
    rewriting. Uniqueness of the clearing price is an added hypothesis.
- label: "Theorem 13"
  sketch: |
    Only sufficiency of a stable threshold rule is proved, as a finite Dantzig-Wald argument in
    `threshold_optimal`. Subtracting the two stability constraints gives
    `Σ q (ν' − ν) τ^z = 0`, and applying the linear functional `c` gives
    `Σ q (ν' − ν) c(τ^z) = 0`. Hence `E[ν' τ] − E[ν τ] = Σ q (ν' − ν)(τ − c(τ^z))`, and each
    term is nonnegative: `ν' = 1 ≥ ν` where `τ > c(τ^z)`, `ν' = 0 ≤ ν` where `τ < c(τ^z)`,
    and zero on ties. `stable_policy_optimal` combines this with `stable_iff` and
    `policyMix_eq_base` to turn price stability `p*_ν = p*_π` into the constraint and the
    objective into `E[ν τ]`. Existence of the shadow price and of a threshold rule is not
    proved.
```
