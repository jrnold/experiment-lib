# Proof check: Liao, Kroer, Leonenkov, Schrijvers, Shi, Stier-Moses, and Zhang, "Interference Among First-Price Pacing Equilibria: A Bias and Variance Analysis" (arXiv:2402.07322v3)

Source: arXiv 2402.07322v3 (30 January 2025), the ICLR 2025 version. LaTeX source at
`~/data/experiment-lib/papers/2402.07322/src/` (`iclr2025_conference.tex` inputs `maintext.tex`
and `app_theory.tex`); compiled locally to `~/data/experiment-lib/papers/2402.07322/build/` to
confirm the printed numbering from the `.aux` file. Licence: CC BY 4.0. Linear issue JRN-663.

Read from: LaTeX source

The paper numbers each environment separately. Definitions: 1 (limit FPPE), 2 (SMO), 3 (SCS),
4 (finite FPPE, informal), 5 (finite FPPE, formal, Appendix C). Theorems: 1 (analysis of bias),
2 (consistency), 3 (asymptotic normality), 4 (revenue, Appendix E). Lemmas: 1 (Shapiro 1990,
Theorem 1) and 2 (Stewart 1977, Theorem 2.2). Equations (1) to (8) are in the main text;
(9) and (10) are inside Lemma 1.

## Summary

Theorem 1 (the analysis of bias) holds in the finite-item case, where the formalization proves
it and more: the contaminated equilibrium is explicit, the debiased error is exactly
`−bᵢ α² (aᵢ − cᵢ)²/(aᵢ D_i(α)²)`, so the printed `o(α)` is `O(α²)`. The definitions, the
EG characterization (Equation (4)), and the two unnumbered claims of Section 2 hold as stated in
the finite case. The statistical results (Theorems 2 to 4) and the limit-market versions are not
formalized. Findings, most severe first, all verified in Lean, in the mirror test, or by
reading the source:

1. **Minor (Theorem 1, Equation (6)).** "Well-defined in a neighborhood of zero" fails for
   `α ≤ 0`: `s_α` is not a supply when `α < 0`, so `dβ*(0)` is undefined. The proof applies
   Shapiro's lemma with `Q = 2s − s'`, outside its hypotheses. The Lean proves the repair: the
   derivative exists on `(0, ᾱ)` and the one-sided limit at `0` is what Step 4 uses.
2. **Nit (Theorem 1).** Step 1 writes the quotient as `(β*_0 − β*_{−ε})/ε`, the negative of
   Equation (5); on the witness it tends to `−1` while the formula is `1`.
3. **Nit (Theorem 1).** The index sets in the proof are printed with `β*_i = 0` and `β*_i < 0`
   for `β*_i = 1` and `β*_i < 1`.
4. **Nit (Theorem 1).** The extra hypothesis (`∇² ∫F s'` twice continuously differentiable)
   asks for `C⁴` where the proof uses `C²`; the Lean assumes `C²`.
5. **Remark (Theorem 1).** In the finite case the rate is `O(α²)`, with an explicit constant.
6. **Remark (Section 4.1).** `β*_α − β* = Θ(α)` needs some paced buyer to spend at different
   rates on `s` and `s'`; otherwise the bias is `0` for small `α`.
7. **Remark (Theorem 1, scope of the finite case).** With finitely many items and several
   buyers, ties at `β*` are common, so SMO is a real restriction rather than the measure-zero
   technicality it is for an atomless supply. The re-derivation reviewer found 107 of 400 random
   markets satisfying it. The finite-case result covers an open but proper set of markets.

## Paper outline

```yaml
estimand: "\\beta^* = \\beta^*_0, the pacing multipliers of the uncontaminated limit market M_0 = FPPE(b, v, s, Theta)"
settings:
  deterministic-market:
    random: "nothing; Theorem 1 is a statement about limit (population) markets"
    fixed: "n buyers with budgets b_i > 0; values v_i in L^1_+ with sup bounded; supplies s, s' in L^infty_+ (s with unit mass, s' a supply distribution); the contamination level alpha"
    law: "none"
    results: ["Definition 1", "Definition 2", "Definition 3", "Equation (1)", "Equation (2)", "Equation (3)", "Equation (5)", "Equation (6)", "Equation (7)", "Theorem 1", "Section 2 (SMO rules out ties)", "Section 2 (gradient of f)", "Section 4.1 (bias of the contaminated multipliers)", "Lemma 1", "Lemma 2"]
  finite-market:
    random: "nothing in the definition; in the paper gamma is t i.i.d. draws from s or s_alpha"
    fixed: "the observed items theta^1, ..., theta^t, each with supply sigma"
    law: "the empirical supply sigma * sum_tau delta_{theta^tau}"
    results: ["Definition 4", "Definition 5", "Equation (4)"]
  sampled-market:
    random: "gamma = t i.i.d. draws from s_alpha"
    fixed: "b, v, s, s', alpha (known)"
    law: "i.i.d. sampling of items from s_alpha; asymptotics in t -> infinity"
    results: ["Equation (8)", "Theorem 2", "Theorem 3", "Theorem 4"]
results:
  - label: "Definition 1"
    kind: "definition"
    source: "cited: gao2022infinite, conitzer2022pacing"
    statement: |
      A limit FPPE, denoted as $\FPPE(\bm b , \bm v,s, \Theta)$, is the unique tuple
      $({\boldsymbol \beta}, p(\cd)) \in [0,1]^n \times L^1_+ (\Theta)$ such that there exist an
      allocation $x_i : \Theta \to [0,1]$ for all $i\in[n]$ such that,
      1. (First-price) Prices and allocations are determined by first price auctions: for all
      items $\theta \in \Theta$, $p(\theta) = \max_i \betai v_i(\theta)$, and only the highest
      bidders obtain items: for all $i$ and $\theta$, $x_i(\theta) > 0$ implies
      $\betai \vithe =\max_k \beta_k v_k (\theta)$
      2. (Feasiblity, market clearing) Budget are respected: for all~$i$,
      $\int x_i(\theta) p(\theta) s(\theta)\diff \theta \leq b_i$. There is no overselling: for
      all $\theta$, $\sumiton x_i (\theta) \leq 1$. Items with nonzero price are fully allocated:
      for all $\theta$, $p(\theta) > 0$ implies $ \sumiton x_i(\theta) = 1$.
      3. (No unnecessary pacing) For all $i$, $\int x_i(\theta) p(\theta) s(\theta) \diff \theta
      < b_i$ implies $\betai = 1$.
    inherits: []
    depends_on: []
    readings:
      - choice: "a general item space Theta with an integrating measure"
        reading: "not formalized; the finite case is Definitions 4 and 5"
        evidence: "Section 2 takes Theta with an arbitrary integrating measure d theta"
  - label: "Definition 2"
    kind: "definition"
    source: "own"
    statement: |
      We say the smoothness condition holds if the map
      ${\boldsymbol \beta} \mapsto \E_s[\max_i \betai \vithe ]$ is twice continuously
      differentiable in a neighborhood of $\betast$.
    inherits: ["Definition 1"]
    depends_on: ["Definition 1"]
    readings:
      - choice: "the item space"
        reading: "finitely many items j with supply weights s_j >= 0, so E_s[max_i beta_i v_i] = sum_j s_j max_i beta_i v_ij"
        evidence: "Definition 4 says a finite FPPE is a limit FPPE whose supply is a discrete measure; the Lean statement takes that instance"
      - choice: "what beta* is"
        reading: "the FPPE multipliers of the market in which the condition is imposed (M_0 in Theorem 1)"
        evidence: "the sentence after Definition 1 fixes beta* as the equilibrium multipliers"
  - label: "Definition 3"
    kind: "definition"
    source: "own"
    statement: |
      We say strict complementary slackness holds if, whenever a buyer is unpaced
      ($\betasti = 1$), then her leftover budget is strictly positive ($\deltasti  > 0$).
    inherits: ["Definition 1"]
    depends_on: ["Definition 1"]
    readings:
      - choice: "which allocation defines the leftover delta*_i"
        reading: "the leftover b_i - spend_i at the equilibrium allocation x* carried with beta*"
        evidence: "delta*_i is defined after Definition 1 as b_i - int p* s x*_i; under SMO the allocation of positive-price items is unique, so the choice does not matter there"
  - label: "Definition 4"
    kind: "definition"
    source: "own"
    statement: |
      A finite FPPE, $\oFPPE(\bm b, \bm v,\sigma, \gamma)$, is a limit FPPE where the item set is
      the finite set of observed items $\gamma$. See \cref{sec:formal_def_finite_fppe} for the
      full definition.
    inherits: []
    depends_on: ["Definition 1", "Definition 5"]
    readings:
      - choice: "how the supply sigma enters"
        reading: "folded into the values: the market with values sigma v_i(theta^tau)"
        evidence: "Definition 5 puts sigma in front of the spend, which is the same as scaling every value by sigma"
  - label: "Definition 5"
    kind: "definition"
    source: "cited: conitzer2022pacing"
    statement: |
      Given $(b,v,\sigma, \gamma)$, the finite FPPE, $\oFPPE(\bm b, \bm v, \sigma , \gamma)$, is
      the unique tuple $({\boldsymbol \beta},p) \in [0,1]^n \times \R^t_+ $ such that there exist
      $x_i^\tau \in [0,1]$: (First-price) For all $\tau$, $\ptau = \max_i \betai \vitau$. For all
      $i$ and $\tau$, $\xitau > 0$ implies $\betai \vitau =\max_k \beta_k v_k^\tau$. (Supply and
      budget feasible) For all $i$, $ \sigma \sumtau \xitau \ptau \leq b_i$. For all $\tau$,
      $\sumiton \xitau \leq 1$. (Market clearing) For all $\tau$, $\ptau > 0$ implies
      $ \sumiton \xitau = 1 $. (No unnecessary pacing) For all $i$,
      $ \sigma \sumtau \xitau \ptau < b_i$ implies $\betai = 1$.
    inherits: []
    depends_on: []
    readings:
      - choice: "beta in [0,1]^n or (0,1]^n"
        reading: "(0,1]^n; with b_i > 0 the two agree, since beta_i = 0 gives spend 0 < b_i and then beta_i = 1"
        evidence: "the EG programs (3) and (4) range over (0,1]^n"
      - choice: "the word 'unique'"
        reading: "a property (proved for beta and p), not part of the definition"
        evidence: "uniqueness is a theorem of Conitzer et al.; Definition 1 uses the same phrasing"
  - label: "Equation (1)"
    kind: "definition"
    source: "own"
    statement: |
      F (\t, \b) = f(\t,\b) -  \sumiton b_i \log \beta_i \;, \quad
      f(\t,\b)=\max_{i\in[n]} \beta_i v_i(\theta) \;.
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (2)"
    kind: "definition"
    source: "own"
    statement: |
      H({\boldsymbol \beta}) = \E[F(\t,\b)] \;, \quad
      H_t({\boldsymbol \beta}) = \frac1t \sumtau F(\thetau, \b) \;.
    inherits: []
    depends_on: ["Equation (1)"]
    readings:
      - choice: "the integrating supply"
        reading: "E integrates against a supply w, so H(beta) = sum_j w_j F(theta_j, beta) in a finite market; H_t is the case w_j = 1/t on the observed items"
        evidence: "Section 2 defines E[g] = int g s d theta; Section 3 integrates F against s_alpha in the same way"
  - label: "Equation (3)"
    kind: "result"
    source: "cited: chen2007note, conitzer2022pacing, gao2022infinite"
    statement: |
      \betast = \argmin_{{\boldsymbol \beta} \in (0, 1]^{n}} H({\boldsymbol \beta}) \;.
      The pacing multiplier vector $\betast$ is the unique solution to \cref{eq:pop_deg}.
    inherits: ["Definition 1"]
    depends_on: ["Equation (2)"]
    readings: []
  - label: "Equation (4)"
    kind: "result"
    source: "cited: conitzer2022pacing"
    statement: |
      Let $\betagam$ be the equilibrium pacing multiplier in $\oFPPE(\bm b, \bm v,1/t, \gamma)$.
      Then $\betagam$ solves the sample analogue of \cref{eq:pop_deg}:
      \betagam = \argmin_{\b\in(0,1]^n} H_t(\b) \;.
    inherits: ["Definition 5"]
    depends_on: ["Equation (2)"]
    readings:
      - choice: "'solves' an argmin"
        reading: "beta^gamma is the unique minimizer of H_t over (0,1]^n"
        evidence: "the argmin is written as a point, as in (3), where uniqueness is stated"
  - label: "Equation (5)"
    kind: "definition"
    source: "own"
    statement: |
      \diff \betast(\alpha )= \lim_{ \epsilon \to 0^+}
      \frac{  \betast_{\alpha - \epsilon} - \betasta }{\epsilon}
      \;. if the limit exists.
    inherits: []
    depends_on: ["Definition 1"]
    readings:
      - choice: "the domain of alpha"
        reading: "beta*_alpha is defined for alpha in [0, 1], where s_alpha = alpha s' + (1 - alpha) s is a supply; the limit needs beta*_{alpha - epsilon}, so it is defined at alpha > 0"
        evidence: "M_alpha = FPPE(b, v, s_alpha, Theta) needs s_alpha in L^infty_+ (Definition 1); for alpha < 0, s_alpha = s - |alpha|(s' - s) can be negative"
  - label: "Equation (6)"
    kind: "result"
    source: "own"
    statement: |
      Define ${\boldsymbol \delta} \sa =  \int \nabla f (\theta, \betasta) (s - s') \diff \theta$.
      Let $\cH\sa = \nabla_{\b\b}\sq \int F(\t,\betasta) s\sa\diff\t$ be the Hessian matrix in the
      market $\cM\sa $ and $  {\boldsymbol P} \sa = \Diag( 1 (\betast_{\alpha, i} < 1) )$. Then,
      under the regularity conditions given in \cref{thm:bias} below,
      \biasformula  = - ({\boldsymbol P} \sa \cH\sa {\boldsymbol P} \sa )\pinv {\boldsymbol \delta} \sa \;.
    inherits: ["Theorem 1"]
    depends_on: ["Equation (5)", "Equation (1)"]
    readings:
      - choice: "the pseudo-inverse"
        reading: "the Moore-Penrose pseudo-inverse"
        evidence: "the proof of Theorem 1 (Step 3) inverts the paced block and pads with zeros, which is the Moore-Penrose inverse of P H P for positive definite H"
      - choice: "the Hessian of F"
        reading: "the matrix of second partial derivatives of beta -> int F(theta, beta) s_alpha(theta) d theta at beta*_alpha"
        evidence: "the definition of H_alpha"
  - label: "Equation (7)"
    kind: "definition"
    source: "own"
    statement: |
      \betastt  = \betasta + \alpha \cdot (- ( \boldsymbol{P} \sa \cH\sa {\boldsymbol P} \sa )\pinv
      {\boldsymbol \delta} \sa) \;.
    inherits: []
    depends_on: ["Equation (6)"]
    readings: []
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      Suppose that in the market $\cM_0$ conditions \nameref{as:smoothness} and
      \nameref{as:constraint_qualification} hold, and assume that
      $\b \mapsto \nabla \sq \int F(\t,\b)s'\diff\t$ is twice continuously differentiable in a
      neighborhood of $\betast$. Then the directional derivative $\diff \betast(\cd)$ is
      well-defined in a neighborhood of zero, and is given by \cref{eq:defbias}. Moreover, as
      $\alpha \downarrow 0$,
      \| \betastt - \betast \|_2 = o (\alpha ) \;.
    inherits: ["Definition 1", "Definition 2", "Definition 3"]
    depends_on: ["Equation (5)", "Equation (6)", "Equation (7)", "Lemma 1"]
    readings:
      - choice: "the item space"
        reading: "finitely many items with supply weights s_j, s'_j >= 0 (the Lean statement covers this case only)"
        evidence: "the scope of the formalization; a finite market is a limit market with a discrete supply (Definition 4)"
      - choice: "the extra hypothesis on s'"
        reading: "beta -> int F(theta, beta) s'(theta) d theta is C^2 near beta*, equivalently (beta* > 0) beta -> E_{s'}[max_i beta_i v_i] is C^2 near beta*"
        evidence: "the proof (Step 3) uses it only to get beta -> grad^2 int F s_alpha continuous, that is C^2 of int F s_alpha; the printed condition (grad^2 of it C^2, so C^4) is stronger and implies this reading"
      - choice: "'well-defined in a neighborhood of zero'"
        reading: "for every alpha in (0, alpha-bar); at alpha = 0 the one-sided limit from the right"
        evidence: "M_alpha is a market only for alpha in [0, 1] (Equation (5) reading); the conclusion is used only as alpha decreases to 0"
      - choice: "s and s' normalized"
        reading: "int s = int s' = 1"
        evidence: "Section 2 assumes unit total supply without loss of generality and calls s' another supply distribution; with these masses int F s_alpha is the EG objective whose minimizer is beta*_alpha"
      - choice: "the norm"
        reading: "the Euclidean norm on R^n"
        evidence: "printed as ||.||_2"
  - label: "Section 2 (SMO rules out ties)"
    kind: "result"
    source: "own"
    statement: |
      The condition \nameref{as:smoothness} ensures that in the limit market, items that incur a
      tie are measure zero.
    inherits: ["Definition 2"]
    depends_on: ["Definition 2"]
    readings:
      - choice: "which ties"
        reading: "ties among the highest bids at beta* on items of positive price and positive supply"
        evidence: "a zero-price item has every bid zero, and in the finite case 'measure zero' means zero supply weight"
  - label: "Section 2 (gradient of f)"
    kind: "result"
    source: "own"
    statement: |
      When $\max_i \betai v_i(\t)$ is attained by a unique $i^*$, the function $f(\cdot,\theta)$ is
      differentiable. In that case, all entries of $\nabla_\b f(\b,\t)$ are zero expect that the
      $i^*$-th entry is filled with the value $v_{i^*}(\t)$.
    inherits: []
    depends_on: ["Equation (1)"]
    readings:
      - choice: "where differentiability holds"
        reading: "at beta in (0, infinity)^n with a unique highest bidder i*; the claim also needs the maximum to be positive or the values nonnegative, which the setting gives"
        evidence: "values are in L^1_+"
  - label: "Section 4.1 (bias of the contaminated multipliers)"
    kind: "result"
    source: "own"
    statement: |
      The limit pacing multipliers $\betasta$ of the contaminated market $\cM\sa$ will have bias
      of order $\betasta - \betast = \Theta(\alpha)$.
    inherits: ["Theorem 1"]
    depends_on: ["Theorem 1"]
    readings:
      - choice: "Theta(alpha)"
        reading: "||beta*_alpha - beta*|| is bounded above and below by positive multiples of alpha as alpha decreases to 0"
        evidence: "the contrast with the o(alpha) bias of the debiased surrogate"
  - label: "Lemma 1"
    kind: "result"
    source: "cited: shapiro1990differential, Theorem 1"
    statement: |
      (Shapiro's perturbation theorem for constrained stochastic programs, specialized to
      deterministic constraints.) Under differentiability, a constraint qualification,
      twice-differentiability, and a second-order sufficient condition at beta*, (i) there exists a
      positive $K$ such that $\| \betast(\alpha) - \betast\| \leq K \alpha $ for all positive
      $\alpha$ in a neighborhood of zero. (ii) If, in addition, the function $b$ has a unique
      minimizer ${\bm u }$ over ${\Sigma}$, then the limit
      $\lim _ {\alpha \downarrow 0} ( \betast (\alpha) - \betast) / \alpha$ exists and equals to
      ${\bm u }$.
    inherits: []
    depends_on: []
    readings:
      - choice: "the perturbation"
        reading: "phi(beta, alpha) = (P + alpha (Q - P)) F(., beta) with P, Q probability measures and alpha in [0, 1]"
        evidence: "the setup paragraph before the lemma"
  - label: "Lemma 2"
    kind: "result"
    source: "cited: stewart1977perturbation, Theorem 2.2"
    statement: |
      Let ${\bm A}$ and ${\bm B} = {\bm A} + {\bm E}$ be nonsingular square matrices, and
      $\|{\bm A} \inv \| \|{\bm E} \|< 1$. Here $\| \cd \|$ is the operator norm. Then
      \| {\bm B}\inv - {\bm A} \inv \| \leq  \frac{\|{\bm A} \inv \| \sq }{ 1 - \|{\bm E}\|
      \|{\bm A}\inv \| } \| {\bm E}\|.
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (8)"
    kind: "definition"
    source: "own"
    statement: |
      \widehat{\boldsymbol \beta} = \betagama -  \alpha  \,\cd \,  (\widehat {\boldsymbol P} \sa
      \widehat \cH\sa \widehat {\boldsymbol P} \sa)\pinv \widehat {\boldsymbol \delta} \sa \;.
    inherits: []
    depends_on: ["Equation (6)"]
    readings: []
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      Suppose that in the market $\cM\sa$ conditions \nameref{as:smoothness} and
      \nameref{as:constraint_qualification} hold. If the Hessian estimation error satisfies
      $\eta_t = o(1)$, then $\widehat {\boldsymbol \beta} \toprob \betastt$.
    inherits: ["Definition 2", "Definition 3"]
    depends_on: ["Equation (8)"]
    readings: []
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |
      Let \nameref{as:constraint_qualification} and \nameref{as:smoothness} hold in $\cM\sa$.
      1. Asymptotic Normality in a General Market. It holds that
      $\widehat {\boldsymbol \beta} - \betastt  = {\bm z_t} + O_p(\eta_t) + o_p(\tfrac{1}{\sqrt t })$,
      where $\sqrt t \bm z_t \tod \cN(\bm 0, {\bm \Sigma}_1)$ with
      ${\bm \Sigma}_1 = \cov\sa(\IF_1)$, and $\eta_t$ is the Hessian estimation error.
      2. Asymptotic Normality under a Bid Gap Condition. If in addition
      $\E\sa [1 / \bidgap(\betasta, \theta)] < \infty$, then
      $\cH\sa = \Diag( b_i / (\betastai)\sq )$. Suppose we estimate $\cH\sa$ with
      $ \widehat \cH \sa = \Diag(b_i / (\betagamai)\sq )$. Then
      $\sqrt t (\widehat {\boldsymbol \beta} - \betastt) \tod \cN(0, {\bm \Sigma}_2)$ where
      ${\bm \Sigma} _ 2 = \cov\sa (\IF_2)$.
    inherits: ["Definition 2", "Definition 3"]
    depends_on: ["Equation (8)", "Lemma 2"]
    readings: []
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |
      Let the conditions from \cref{thm:bias} and \cref{thm:betaclt} hold. The debiased revenue
      removes first-order bias: $\widetilde{\REV} ^* = \REVst + o(\alpha)$. Assume that
      $\sqrt t (\widehat {\boldsymbol \beta} - \betastt)$ has influence function $\IF$, i.e.,
      $\sqrt t (\widehat {\boldsymbol \beta} - \betastt) = \frac{1}{\sqrt t}\sumtau \IF(\thetau)
      + o_p(1)$, then $\sqrt t (\widehat{\REV}  - \widetilde{\REV} ^*  ) \tod \cN(0,
      \sigma\sq_\REV)$ where $\sigma\sq_\REV =  \cov\sa (\IF_\REV)$, $\IF_\REV(\cd) =
      \frac{1}{1-\alpha} \big( 1_{\Theta_\good}(\cd) f(\cd, \betastt) + \E\sa[\nabla f(\theta,
      \betastt) 1_{\Theta_\good}(\theta)] \tp \IF(\cd)\big) $.
    inherits: ["Theorem 1", "Theorem 3"]
    depends_on: ["Theorem 1", "Theorem 3"]
    readings: []
symbols:
  - name: "s_alpha"
    meaning: "alpha s' + (1 - alpha) s, the contaminated supply (Section 3.1)"
  - name: "d beta*(alpha)"
    meaning: "the limit of (beta*_{alpha - epsilon} - beta*_alpha)/epsilon as epsilon decreases to 0: the derivative in the direction s - s', so minus the left derivative of alpha -> beta*_alpha"
  - name: "I, I_+, I^c"
    meaning: "the proof of Theorem 1 writes I = {i : beta*_i = 0} and I^c = {i : beta*_i < 0}; from Step 2's own sentence ('if a constraint beta_i <= 1 is strongly active') the sets meant are {beta*_i = 1} and {beta*_i < 1}"
  - name: "P_alpha"
    meaning: "Diag(1(beta*_{alpha,i} < 1)), the projection onto the paced buyers"
```

## Findings

### 1. "Well-defined in a neighborhood of zero" fails at α ≤ 0, and Step 1 applies Shapiro's lemma outside its hypotheses (minor; Theorem 1 and Equation (6))

Theorem 1 says the directional derivative `dβ*(·)` of Equation (5) "is well-defined in a
neighborhood of zero". The market `M_α = FPPE(b, v, s_α, Θ)` exists only while
`s_α = α s' + (1 − α) s` is a supply. For `α < 0` it has a negative entry wherever `s'` puts mass
that `s` does not: on the witness below, `s_{−ε} = (1 + ε, −ε)`. So `β*_α` is undefined for
`α < 0`, and `dβ*(0) = lim_{ε↓0} (β*_{−ε} − β*_0)/ε` is undefined too.

The proof has the same gap. Step 1 applies Lemma 1 (Shapiro 1990) at `P = s` with
`Q − P = s − s'`, that is `Q = 2s − s'`, which is not a probability measure, while Lemma 1 takes
`P` and `Q` to be probability measures and `α ∈ [0, 1]`. Step 3 does the same at `P = s_α`.

The repair is easy, and the Lean proves it:
- For `α > 0` the direction `s − s'` from `s_α` points toward `s`, since `s − s_α = α (s − s')`.
  Rescaling `t = ε/α` puts it inside Lemma 1 with `Q = s`. `hasSupplyDirDeriv_contamBeta` proves
  that the limit exists and equals Equation (6) for every `α ∈ (0, ᾱ)`.
- At `α = 0`, Step 4 needs only the one-sided limit `(β* − β*_ε)/ε → −(P_0 H_0 P_0)⁺ δ_0` as
  `ε ↓ 0`. That is Lemma 1 with `Q = s'` and the sign flipped; `tendsto_rightSlope_contamBeta`
  proves it.

Severity minor: the domain of a limit is misstated, and the main conclusion `o(α)` survives
unchanged. Verified in Lean, and the negative supply in `test_negative_alpha_not_a_supply`.

### 2. Step 1 writes the quotient with the opposite sign (nit; Theorem 1)

Step 1 concludes "`dβ(s; s − s') = lim_{ε→0+} (β*_0 − β*_{−ε})/ε = −(P H_0 P)⁺ δ_0`". By the
definition of the directional derivative just above it, and by Equation (5), the quotient is
`(β*_{−ε} − β*_0)/ε`. As printed, the limit is the negative of the formula. In the finite case,
extending the closed form below to `α = −ε`, the printed quotient tends to `bᵢ(aᵢ − cᵢ)/aᵢ²`, while
`−(P H_0 P)⁺ δ_0` has entries `bᵢ(cᵢ − aᵢ)/aᵢ²`. On the witness these are `−1` and `1`. Step 4
uses the correct sign. Checked with sympy (`~/data/experiment-lib/logs/jrn-663/probe/derive.py`)
and in `test_step1_sign`.

### 3. Index sets printed with 0 for 1 (nit; Theorem 1)

The proof of Theorem 1 defines:
- `I_+ = {i : β*_i = 0}` (Step 1);
- `I = {i : β*_i = 0}` (Step 2);
- `I^c = {i : β*_i < 0}` (Step 3).

Step 2's own gloss ("`{i : β*_i = 1} ⊆ {i : β*_{α,i} = 1}`") and the definition of `P` show the
sets meant are `{β*_i = 1}` and `{β*_i < 1}`. Every `β*_i` lies in `(0, 1]`, so as printed `I` and
`I^c` are empty. Verified by reading the source (`app_theory.tex`, lines 80, 88, and 115).

### 4. The extra hypothesis of Theorem 1 asks for more smoothness than the proof uses (nit; Theorem 1)

Theorem 1 assumes "`β ↦ ∇² ∫F(θ, β) s'(θ) dθ` is twice continuously differentiable near `β*`".
That makes `∫F s'` four times continuously differentiable. Step 3 uses it only to make
`β ↦ ∇² ∫F s_α` continuous near `β*_α`, which needs `∫F s'` to be `C²`. Step 3 repeats the
printed wording, so the `∇²` is most likely a slip. The Lean statement assumes the weaker `C²`
condition, so it is stronger than the printed theorem. Graded nit: the printed hypothesis implies
the one used.

### 5. In the finite case the rate is `O(α²)` and the error is explicit (remark; Theorem 1)

With finitely many items, SMO at `β*` means no item of positive supply and price is tied
(`noTies_of_smo`). The winners and the paced set of `M_0` then persist for small `α ≥ 0`, and the
contaminated equilibrium is explicit. Write:
- `aᵢ = ∑_j s_j v_ij [i wins j]` and `cᵢ` the same with `s'`;
- `D_i(α) = α cᵢ + (1 − α) aᵢ`.

Then:
- `β*_{α,i} = bᵢ/D_i(α)` for paced buyers and `1` otherwise (`contamBeta_eq_betaExpl'`);
- `H_α = Diag(bᵢ/β*_{α,i}²)` and `δ_α = a − c` (`contamHessian_eq`, `contamDelta_eq`);
- Equation (6) is `−bᵢ(aᵢ − cᵢ)/D_i(α)²` (`biasFormula_eq`);
- for paced buyers `β̃_{α,i} − β*_i = −bᵢ α² (aᵢ − cᵢ)²/(aᵢ D_i(α)²)`, and `0` otherwise
  (`debiasedBeta_sub_eq`).

Since `D_i(α) > bᵢ` this gives `‖β̃_α − β*‖_∞ ≤ α² ∑ᵢ (aᵢ − cᵢ)²/(aᵢ bᵢ)`
(`norm_debiasedBeta_sub_le`). That is sharper than the printed `o(α)`, and consistent with
Shapiro-type second-order expansions. Verified in Lean and in exact arithmetic in
`test_debiased_error_and_bound`.

### 6. `β*_α − β* = Θ(α)` (Section 4.1) needs a first-order effect (remark; Section 4.1)

Section 4.1 says the contaminated multipliers "will have bias of order `Θ(α)`". In the finite
case `β*_{α,i} − β*_i = bᵢ α (aᵢ − cᵢ)/(aᵢ D_i(α))` for paced buyers (`contamBeta_sub_eq`).

The bias is `Θ(α)` when some paced buyer has `aᵢ ≠ cᵢ` (`contamBeta_sub_isTheta`). When every
paced buyer has `aᵢ = cᵢ` (for example `s' = s`), it is exactly `0` for small `α`
(`contamBeta_eq_of_balanced`).

The sentence describes the generic case, and the paper does not claim it for every market.
Recorded as a remark, with verdict `conditional` because the Lean result carries the extra
hypothesis.

### 7. SMO is restrictive in finite markets (remark; Theorem 1)

In the paper's atomless setting SMO makes ties a null set. With finitely many items and `n ≥ 2`
buyers, ties at `β*` are common: in 400 random markets (budgets in (0.05, 0.6), values in
(0.1, 2), Dirichlet supplies) the re-derivation reviewer found only 107 with unique winners and an
FPPE with `β* a = b`; in the rest the equilibrium sits at a tie, with fractional allocations, and
`β*_α` is only piecewise smooth. So the finite-case theorem covers an open but proper set of
markets, which is also why it is exact there: Shapiro's second-order term vanishes. This is a
measurement on one sampling scheme, not a theorem, and changes no verdict. Evidence:
`rederive_check.py` in `~/data/experiment-lib/reviews/liao-kroer-et-al/`.

### Coordinator's items

| Item | What was checked | Outcome | Severity |
|---|---|---|---|
| (a) | The extra hypothesis is printed as `C⁴` | Confirmed; finding 4 | nit |
| (b) | Index-set typos | Confirmed; finding 3. Step 1's `I_+` has the same typo, beyond Steps 2 and 3 | nit |
| (c) | Negative `α` | Confirmed; finding 1. Graded minor, since a limit's domain is misstated and the proof steps applying Lemma 1 are outside its hypotheses | minor |
| (d) | The rate | Confirmed `O(α²)` in the finite case; finding 5 | remark |

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 1, Equation (6), Section 4.1 | Finitely many items (`J` a `Fintype`) | The Lean covers the finite case only | Scope of the formalization (verdict `partialProof`) |
| Theorem 1, Equation (6) | `∑_j s_j = ∑_j s'_j = 1` (`hs1`, `hs'1`) | Makes `∫F s_α` the EG objective whose minimizer is `β*_α`, so `H_α` is its Hessian | Stated in Section 2 ("without loss of generality" unit supply; `s'` a supply distribution) |
| Theorem 1 | `v ≥ 0`, `b > 0`, `s, s' ≥ 0` (`hv`, `hb`, `hs`, `hs'`) | The market model | Implied by the setting (`v_i ∈ L¹_+`, budgets positive, supplies in `L^∞_+`) |
| Theorem 1 | An FPPE `(β*, x*)` of `M_0` exists (`h0`) | `β*` must be given before SMO and SCS can be stated | Cited existence (Conitzer et al. 2022), taken as a hypothesis; the witness satisfies it |
| Theorem 1 | `β ↦ E_{s'}[max_i βᵢ vᵢ]` is `C²` near `β*` (`hsmo'`) | Rules out ties on items that only `s'` supplies | The printed extra hypothesis, read weaker (finding 4) |
| Theorem 1 | The conclusion holds for `α ∈ (0, ᾱ)`, plus the one-sided limit at `0` | `M_α` is undefined for `α < 0` | Correction of the printed domain (finding 1) |
| Equation (6) | `⁺` is the Moore–Penrose inverse (`Matrix.moorePenrose`) | Gives `⁺` a meaning | Reading; Step 3's block inverse is this matrix |
| Equation (6) | `H_α` is the matrix of iterated partial derivatives (`partialDeriv`) | Gives `∇²` a meaning | Reading; equals the Fréchet Hessian where `∫F s_α` is `C²` |
| Definitions 4, 5 and every theorem | `IsFPPE` requires `βᵢ > 0`, where the paper allows `β ∈ [0, 1]ⁿ` | `log βᵢ` in the EG objective | Equivalent when `b > 0`, which the theorems assume: `βᵢ = 0` gives spend `0 < bᵢ`, so `βᵢ = 1`. The paper's "unique tuple" is the theorem `Economics.beta_unique`, not part of the predicate |
| Section 4.1 | Some paced buyer has `aᵢ ≠ cᵢ` (`hne`) | Without it the bias is `0` | A hypothesis the paper omits (finding 6) |

## What is formalized

All in `ExperimentLib/Papers/LiaoKroerEtAl/`, with the market model in
`ExperimentLib/Economics/Market/` and the pseudo-inverse in
`ExperimentLib/ForMathlib/LinearAlgebra/Matrix/MoorePenroseReal.lean`.

| Label | Lean | Verdict | Severity |
|---|---|---|---|
| Theorem 1 | `analysis_of_bias`, `contamBeta_eq_betaExpl'`, `tendsto_rightSlope_contamBeta`, `Standing.debiasedBeta_sub_eq`, `norm_debiasedBeta_sub_le` | partialProof (finite items) | minor |
| Equation (6) | `hasSupplyDirDeriv_contamBeta`, `Standing.biasFormula_eq` | partialProof (finite items) | minor |
| Section 4.1 (bias of the contaminated multipliers) | `contamBeta_sub_isTheta`, `contamBeta_sub_eq`, `contamBeta_eq_of_balanced` | conditional | remark |
| Section 2 (SMO rules out ties) | `noTies_of_smo` | partialProof (finite items) | none |
| Section 2 (gradient of f) | `Economics.hasFDerivAt_auctionPrice`, `Economics.hasDerivAt_auctionPrice_line` | asStated | none |
| Definitions 2 and 4 | `SMO`, `Economics.IsFPPE` | asStated (finite items) | none |
| Definitions 3 and 5 | `Economics.SCS`, `Economics.IsFPPE` | asStated | none |
| Equations (1), (2), (7) | `egIntegrand`, `egIntegral`, `debiasedBeta` | asStated (finite items) | none |
| Equation (5) | `HasSupplyDirDeriv` | asStated | none |
| Equation (4) | `egIntegral_lt_of_isFPPE` | asStated | none |

`hasSupplyDirDeriv_contamBeta` (Equation (6)) and `norm_debiasedBeta_sub_le` take `Standing` (an
FPPE of `M_0` with unique winners and SCS) and `Good α` for every `α ∈ [0, ᾱ)` as hypotheses.
These are not extra assumptions: `Standing.exists_alphaBar` produces such an `ᾱ` from `Standing`,
and `analysis_of_bias` derives `Standing` from SMO for `s` and `s'` and SCS.

`analysis_of_bias` states Theorem 1 with the Euclidean norm (`EuclideanSpace ℝ ι`) and the
little-o along `𝓝[>] 0`. The Hessian and `δ_α` are defined from real derivatives
(`contamHessian`, `contamDelta`), not from the closed form, so `biasFormula_eq` is a theorem. The
same holds for the projection `P_α` (`pacedProj`) and the pseudo-inverse.

The witness (`Witness.lean`) has:
- one buyer with budget `1/2`;
- a good item of value `1`, where `s` puts all its mass;
- a bad item of value `3`, where `s'` puts all its mass.

It applies `analysis_of_bias` and computes:
- `β*_α = 1/(2(1 + 2α))`;
- `dβ*(α) = 1/(1 + 2α)²`;
- `β̃_α − β* = −2α²/(1 + 2α)²`;
- `β*_α − β* = Θ(α)`.

## What is not formalized, and why

- **Definition 1 and Equation (3).** These concern the limit market over a general item space. PaperLib has
  `GameTheory.IsLimitFPPE`, but Theorem 1's continuum case would need Shapiro's perturbation
  theory with non-unique multipliers over a general item space, which no library has. PaperLib
  has the smooth, unique-multiplier case (below).
- **Lemma 1 (Shapiro 1990) and Lemma 2 (Stewart 1977).** These are cited results. In the finite case the
  explicit formula for `β*_α` replaces Lemma 1. PaperLib has the smooth, unique-multiplier case
  (`Optimization.hasFDerivWithinAt_postOptimalSensitivity`), which would also cover the finite
  case once continuity of `α ↦ β*_α` is supplied (Upstream search). Lemma 2 is used only for Theorem 3.
- **Equation (8) and Theorems 2 and 3.** These are statistical results about the plug-in estimator. They rest
  on the consistency and CLT theory of Liao and Kroer (2023), which is not formalized for
  multipliers with a general Hessian estimate (`Papers/LiaoKroer` covers the budget-split
  estimator only).
- **Theorem 4.** The debiased revenue and its CLT need Theorem 3. Its first half (revenue bias
  `o(α)`) would follow from Theorem 1 and the Lipschitz continuity of revenue in `β`, but was
  not done.

## Upstream search

Logs are at `~/data/experiment-lib/logs/upstream-search/2026-12-17-liao-kroer-et-al-<slug>.txt`.
Every search ran `scripts/find-upstream.py`. The author ran the slugs `fppe`, `eg`, `pinv`,
`shapiro`, `maxdiff`, and `stewart`; the re-derivation reviewer reran with their own terms as
`review-shapiro`, `review-pinv`, `review-stewart`, and `review-danskin` (and an exploratory
`review`), which found the Lemma 1, Lemma 2, and Danskin matches below.

| Ingredient | Verdict | Evidence |
|---|---|---|
| FPPE, EG program, uniqueness | present (duplicate) | PaperLib `GameTheory.IsLimitFPPE`, `IsFiniteFPPE` in `PaperLib/Optimization/GameTheory/PacingEquilibrium/Basic.lean`; this repo's `Economics.IsFPPE`, which the LiaoKroer formalization already used. Slug `fppe`, terms `pacing equilibri`, `FPPE`, `first.?price`, `pacing multiplier`. Recorded in `docs/notes/upstream-map.md` |
| EG convex program | partial | cslib-frontier and PaperLib treat the linear Fisher market EG program, not the quasi-linear FPPE form. Slug `eg`, terms `Eisenberg.?Gale`, `Fisher market`, `market equilibri` |
| Moore–Penrose inverse | partial | PaperLib `Matrix.pinv` and `pinv_eq_iff_isMoorePenroseInverse` (`PaperLib/LinearAlgebra/Matrix/GeneralizedInverse.lean`) do not build on this Mathlib pin (errors at lines 464 to 538), and the PaperLib matrix pseudo-inverse files import it, including `LinearAlgebra/Matrix/PartitionedPinv.lean` (`pinv_blockDiagonal`). PaperLib `Analysis/Matrix/SpectralPseudoinverse.lean` (Hermitian spectral pseudo-inverse) imports only TauCeti and Mathlib; its build was not checked. TauCeti `Matrix.covariancePseudoInverse` (`TauCeti/Analysis/Matrix/CovariancePseudoInverse.lean`) equals the Moore–Penrose inverse only on positive semidefinite matrices. TauCeti `LinearMap.moorePenroseInverse` is for linear maps between inner product spaces, and LMLExplore `Analysis/InnerProductSpace/MoorePenrose.lean` builds on it (`LinearMap.IsSymmetric.moorePenroseInverse_apply_coe_of_apply_coe_eq`, Step 3's block claim, and `ContinuousLinearMap.moorePenroseInverse_eq_ringInverse`). Not used because a matrix-level `Matrix.moorePenrose` with explicit uniqueness is simpler than going through `EuclideanSpace` and `toEuclideanLin`. Slugs `pinv` and `review-pinv`. The general matrix version, with uniqueness and the diagonal case (about 60 lines), is in `ForMathlib/LinearAlgebra/Matrix/MoorePenroseReal.lean` |
| Pseudo-inverse of a diagonal matrix | partial | PaperLib `pinv_diagonal_real` (private, in `PseudoinversePerturbation.lean`, which does not build here); TauCeti `covariancePseudoInverse_diagonal` (nonnegative entries only). Found by `rg -i diagonal` in the pseudo-inverse files after the `pinv` search |
| Shapiro's perturbation theorem (Lemma 1) | partial | PaperLib `Optimization/NonlinearProgramming/ParametricSensitivity/Basic.lean`: `hasFDerivWithinAt_postOptimalSensitivity` and `hasStrictFDerivAt_postOptimalSensitivity` (smooth post-optimal sensitivity via the implicit function theorem: jointly `C^{n+1}` objective, invertible Hessian, a continuous stationary branch). `ParametricKKT/ActiveSystem.lean`: `activeKKTMap_sensitivity_eq_zero` and `exists_nhds_unique_isKKTPoint` (LICQ and strict complementarity). `ParametricSensitivity/DirectionalSensitivity.lean`: `hasDerivWithinAt_optValue_Ioi_minimax` (the directional derivative of the optimal value, not of the solution). They lack Shapiro's directional derivative of the solution under non-unique multipliers, the quadratic program over the critical cone, and the measures `P`, `Q`. In the finite case with SMO and SCS the paced block is unconstrained with invertible Hessian `Diag(b/β²)`, so `hasFDerivWithinAt_postOptimalSensitivity` would apply once continuity of `α ↦ β*_α` is supplied. The explicit formula was used instead because that continuity is the hard hypothesis, and the formula gives it and the exact error at once. Slugs `shapiro` (terms `Shapiro`, `directional derivative`, `second.?order sufficient`, `sensitivity analysis`) and `review-shapiro` (terms `post.?optimal`, `sensitivity`, `parametric (optimization\|program\|nonlinear)`, `Fiacco`, `strict complementarity`) |
| Differentiability of a max of linear functions | partial | PaperLib `Optimization/Minimax/CompactDanskinSubdiff.lean` (Danskin, subdifferential only), `Optimization/Minimax/GeneralizedDanskin.lean`, `Optimization/Minimax/DanskinEnvelope.lean`, and `Optimization/Bilevel/SmoothEnvelope.lean` (differentiability of value functions at singleton optima), and PaperLib BidGap (`bidGap_pos_iff_existsUnique`, `existsUnique_maximizer_of_abs_sub_lt_half_bidGap`, no derivative). None gives the gradient `v_wj e_w` of `β ↦ max_i βᵢ v_ij` at a unique winner. The exact phrase `derivative of (a\|the )?max` matches nothing. Slugs `maxdiff` and `review-danskin`. Proved here as `Economics.hasFDerivAt_auctionPrice` and `noTies_of_differentiableAt` |
| Stewart's inverse perturbation bound (Lemma 2) | partial | PaperLib `Analysis/InnerProductSpace/MoorePenrosePerturbation.lean` (Wedin–Stewart estimates for `‖B⁺‖` and `‖B⁺ − A⁺‖`, and the Neumann bound `‖B⁻¹‖ ≤ 1/(1 − ‖B − 1‖)`); Lemma 2 is its invertible special case, given a bridge from `Matrix` to `EuclideanSpace`. PaperLib `Analysis/Matrix/PseudoinverseNorm.lean` (Wedin for `Matrix.pinv`) and `LinearAlgebra/Matrix/PseudoinversePerturbation.lean`. Mathlib `NormedRing.inverse_add_norm_diff_first_order` (`Mathlib/Analysis/Normed/Ring/Units.lean`) gives only a big-O. Builds not checked. Slugs `stewart` and `review-stewart`. Not needed: Lemma 2 is used only for Theorem 3 |
| Implicit function theorem | not needed | The explicit formula for `β*_α` replaces it |

## Statement grades

By the independent back-translation grader (step 9), who read the Lean before the paper.

```yaml
- alias: "def_2"
  label: "Definition 2"
  grade: "matched"
  back_translation: |
    For values v : buyers x items (finite), supply weights w : items -> R and multipliers beta,
    SMO v w beta says: there is a neighborhood U of beta in R^buyers on which
    beta' |-> sum_j w_j max_i beta'_i v_ij is C^2 (ContDiffOn 2 on U). This is the paper's SMO,
    "beta |-> E_s[max_i beta_i v_i(theta)] is C^2 near beta*", for the discrete supply w.
    Lean takes beta and w as arguments and asks nothing of them. The paper's item space is general;
    the finite case is the paper's own finite FPPE (a discrete supply).
- alias: "def_3"
  label: "Definition 3"
  grade: "matched"
  back_translation: |
    SCS v b beta x: for every buyer i with beta_i = 1, the leftover b_i - sum_j x_ij p_j(beta) is
    strictly positive, where p_j(beta) = max_k beta_k v_kj (v already carries the supply weights).
    Same as the paper: unpaced buyers have strictly positive leftover budget.
- alias: "def_4"
  label: "Definition 4"
  grade: "regularity"
  back_translation: |
    IsFPPE v b beta x, for values v (supply weights folded in), budgets b, multipliers beta and
    allocation x: beta_i in (0, 1] for all i; x_ij ≥ 0 and sum_i x_ij ≤ 1; x_ij > 0 implies
    beta_i v_ij = max_k beta_k v_kj; every item with positive price has sum_i x_ij = 1; spend_i =
    sum_j x_ij p_j ≤ b_i; and beta_i < 1 implies spend_i = b_i. This is a limit FPPE with a
    discrete supply, as Definition 4 says. Added: beta_i > 0 (the paper allows [0, 1]); with
    b_i > 0 the paper's conditions force beta_i > 0, since beta_i = 0 gives spend 0 < b_i and
    then beta_i = 1. The paper's "unique tuple" is not part of the Lean predicate (it is the
    theorem beta_unique).
- alias: "def_5"
  label: "Definition 5"
  grade: "regularity"
  back_translation: |
    The same predicate as def_4. Against the formal Definition 5 (beta in [0, 1]^n, prices
    p^tau = max_i beta_i v_i^tau, x in [0, 1], sigma sum_tau x p ≤ b_i, clearing, no unnecessary
    pacing): the Lean folds sigma into the values (v_ij sigma), takes x_ij ≥ 0 with column sums
    ≤ 1 (so x ≤ 1), and restricts beta to (0, 1]. The restriction is harmless for b > 0, which
    every theorem using IsFPPE assumes; the predicate alone does not assume b > 0.
- alias: "eq_1"
  label: "Equation (1)"
  grade: "matched"
  back_translation: |
    egIntegrand v b beta j = max_i beta_i v_ij - sum_i b_i log beta_i, the dual EG objective
    F(theta_j, beta) = f(theta_j, beta) - sum_i b_i log beta_i. Same as the paper (log is Real.log,
    meaningful for beta > 0, the paper's domain).
- alias: "eq_2"
  label: "Equation (2)"
  grade: "matched"
  back_translation: |
    egIntegral v b w beta = sum_j w_j F(theta_j, beta), the integral of F against the discrete
    supply w. With w_j = 1/t it is H_t of the paper's Equation (2); with a general discrete s it is
    H = E[F].
- alias: "eq_4"
  label: "Equation (4)"
  grade: "regularity"
  back_translation: |
    Let v ≥ 0, b > 0, w ≥ 0 with sum_j w_j = 1, and (beta, x) an FPPE of the market with values
    v w (supply folded in). Then beta_i in (0, 1] for all i, and for every beta' in (0, 1]^n
    other than beta, H(beta) < H(beta') where H = sum_j w_j F(theta_j, .). So beta is the unique
    minimizer of the sample EG objective over (0, 1]^n, which is the paper's "beta = argmin
    H_t over (0, 1]^n" given that the finite FPPE exists (the paper presupposes it; Lean takes it
    as a hypothesis). Added: v ≥ 0, b > 0, nonnegative weights of unit mass (the setting).
- alias: "eq_5"
  label: "Equation (5)"
  grade: "matched"
  back_translation: |
    HasSupplyDirDeriv beta_f alpha d: (beta_f(alpha - eps) - beta_f(alpha))/eps tends to d as
    eps -> 0 from above. This is the paper's dbeta*(alpha) = lim_{eps -> 0+} (beta*_{alpha - eps}
    - beta*_alpha)/eps, for any family beta_f : R -> R^n.
- alias: "eq_6"
  label: "Equation (6)"
  grade: "weaker"
  back_translation: |
    Finitely many items. Assume v ≥ 0, b > 0, s, s' ≥ 0 with unit mass, (beta*, x*) an FPPE of
    M_0 (values v s), UniqueWinners at beta* (every item with positive s- or s'-supply and
    positive price has one highest bidder; in Theorem 1 this comes from SMO for s and s'), SCS in
    M_0, and a number abar with Good(alpha) for alpha in [0, abar) (Good is the local closeness
    of M_alpha to M_0; Standing.exists_alphaBar proves it for some abar > 0, so the hypothesis
    costs nothing). Then for alpha in (0, abar), the family alpha |-> beta*_alpha (the FPPE
    multipliers of the market with supply s_alpha = alpha s' + (1 - alpha) s) has directional
    derivative biasFormula(alpha) = -(P_alpha H_alpha P_alpha)^+ delta_alpha, with P_alpha =
    Diag(1[beta*_{alpha,i} < 1]), H_alpha the matrix of iterated partial derivatives of
    beta |-> sum_j s_alpha,j F(theta_j, beta) at beta*_alpha, delta_alpha_i = sum_j (s_j - s'_j)
    d_i max_k beta_k v_kj at beta*_alpha, and ^+ the Moore-Penrose inverse. Equal to the paper's
    Equation (6) in the finite-item case (with a weaker hypothesis, UniqueWinners, than SMO for
    s'); the general item space is not covered, so weaker.
- alias: "eq_6_closedForm"
  label: "Equation (6)"
  grade: "side result"
  back_translation: |
    Under Standing, unit masses and Good(alpha) with alpha ≥ 0: biasFormula(alpha)_i =
    -b_i (a_i - c_i)/D_i(alpha)^2 if beta*_i < 1, and 0 otherwise, where a_i = sum_j s_j v_ij
    1[i wins j at beta*], c_i the same with s', D_i(alpha) = alpha c_i + (1 - alpha) a_i. The
    paper does not print this closed form; it evaluates Equation (6) in the finite case.
- alias: "eq_7"
  label: "Equation (7)"
  grade: "matched"
  back_translation: |
    debiasedBeta = beta*_alpha + alpha * biasFormula(alpha), that is beta*_alpha + alpha
    (-(P_alpha H_alpha P_alpha)^+ delta_alpha). Same as the paper's Equation (7) with the
    objects of eq_6.
- alias: "thm_1"
  label: "Theorem 1"
  grade: "weaker"
  back_translation: |
    Finitely many items. Let v ≥ 0, b > 0, s, s' ≥ 0 with unit mass, (beta*, x*) an FPPE of M_0,
    SMO for s at beta*, SMO for s' at beta* (beta |-> E_{s'}[max_i beta_i v_i] is C^2 near beta*),
    and SCS in M_0. Then there is abar > 0 such that (a) for every alpha in (0, abar) the
    directional derivative dbeta*(alpha) exists and equals -(P_alpha H_alpha P_alpha)^+ delta_alpha,
    and (b) ||beta~_alpha - beta*||_2 = o(alpha) as alpha -> 0 from above, with beta~_alpha =
    beta*_alpha + alpha(-(P_alpha H_alpha P_alpha)^+ delta_alpha). The paper's extra hypothesis
    reads "beta |-> nabla^2 int F s' is C^2" (a C^4 condition on int F s'); the Lean assumes the C^2
    condition (SMO for s'), which is weaker, so the Lean hypothesis is implied by the printed one
    (equivalent in the finite case, where SMO already forces local linearity). The paper's
    "well-defined in a neighborhood of zero" is read as alpha in (0, abar) (see thm_1_atZero).
    The general (continuum) item space is not covered, so weaker.
- alias: "thm_1_closedForm"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    Under Standing there is abar > 0 such that for alpha in [0, abar) the explicit pair
    (betaExpl(alpha), winAlloc) is an FPPE of M_alpha and the FPPE multipliers of M_alpha equal
    betaExpl(alpha): b_i/D_i(alpha) for buyers paced at beta*, 1 for the others. A proof step of
    the paper (Step 2: the paced set persists) made explicit; not a statement of the theorem.
- alias: "thm_1_atZero"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    Under Standing and unit masses, (beta*_0 - beta*_eps)/eps tends to biasFormula(0) =
    -(P_0 H_0 P_0)^+ delta_0 as eps -> 0 from above: the right-hand version of the derivative at
    alpha = 0, in place of the paper's quotient (beta*_{-eps} - beta*_0)/eps, which needs the
    non-market supply s_{-eps}. This is the form Step 4 of the proof uses; it is the replacement
    for the printed claim at alpha = 0, not a version of it.
- alias: "thm_1_error"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    Under Standing, unit masses, alpha ≥ 0 and Good(alpha): beta~_{alpha,i} - beta*_i =
    -b_i alpha^2 (a_i - c_i)^2 / (a_i D_i(alpha)^2) for buyers paced at beta*, and 0 otherwise.
    An exact finite-case value of the error whose order the theorem states.
- alias: "thm_1_bound"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    Under Standing, unit masses, Good on [0, abar) and alpha in [0, abar): the sup norm of
    beta~_alpha - beta* is at most (sum_i (a_i - c_i)^2/(a_i b_i)) alpha^2. A finite-case bound
    sharper than o(alpha); it is what thm_1 uses to prove the little-o.
- alias: "sec_2_ties"
  label: "Section 2 (SMO rules out ties)"
  grade: "weaker"
  back_translation: |
    Finitely many items. For v ≥ 0, w ≥ 0, beta > 0 and SMO v w beta: every item j with positive
    price in the weighted market (so w_j > 0 and max_i beta_i v_ij > 0) has exactly one highest
    bidder at beta. The paper says SMO makes the items that incur a tie measure zero; for a
    discrete supply with atoms that means no tied atom of positive mass, which is the Lean
    statement. The general item space is not covered, so weaker. Added: beta > 0, which holds for
    beta* in (0, 1]^n.
- alias: "sec_2_gradient"
  label: "Section 2 (gradient of f)"
  grade: "matched"
  back_translation: |
    If bidder w attains the maximum of beta_i v_ij at beta and every other bid is strictly lower,
    then beta' |-> max_i beta'_i v_ij is (Frechet) differentiable at beta with derivative
    beta' |-> v_wj beta'_w, that is gradient v_wj e_w. This is the paper's remark: with a unique
    maximizer i*, f(., theta) is differentiable and every entry of the gradient is zero except
    entry i*, which is v_{i*}(theta).
- alias: "sec_2_gradient_partial"
  label: "Section 2 (gradient of f)"
  grade: "side result"
  back_translation: |
    Under the same unique-maximizer hypotheses, for each coordinate i the function
    t |-> max_k (beta with beta_i replaced by t)_k v_kj has derivative v_wj at t = beta_i when
    i = w and 0 otherwise. The entries of the gradient of the previous alias, in the form used for
    delta_alpha; it carries no differentiability claim on its own.
- alias: "sec_4_1_theta"
  label: "Section 4.1 (bias of the contaminated multipliers)"
  grade: "extra hypothesis"
  back_translation: |
    Under Standing (finite items), if some buyer i paced at beta* has a_i != c_i (spends at
    different rates under s and s' at the M_0 winners), then ||beta*_alpha - beta*|| = Theta(alpha)
    as alpha -> 0 from above (both big-O and big-Omega, sup norm). The paper states the Theta(alpha)
    bias without the condition a_i != c_i; the Lean hypothesis is not entailed, and
    contamBeta_eq_of_balanced shows the claim is false without it.
- alias: "sec_4_1_exact"
  label: "Section 4.1 (bias of the contaminated multipliers)"
  grade: "side result"
  back_translation: |
    Under Standing, alpha ≥ 0 and Good(alpha): beta*_{alpha,i} - beta*_i = b_i alpha (a_i - c_i)
    / (a_i D_i(alpha)) for buyers paced at beta*, and 0 otherwise. The exact finite-case bias
    behind the Theta(alpha) remark.
- alias: "sec_4_1_balanced"
  label: "Section 4.1 (bias of the contaminated multipliers)"
  grade: "side result"
  back_translation: |
    Under Standing, if a_i = c_i for every buyer paced at beta* (for example s' = s), then
    beta*_alpha = beta* for all alpha in [0, abar). A check that the hypothesis of sec_4_1_theta is
    needed.
```

## Proof sketches

By the independent re-derivation reviewer (step 9).

```yaml
- label: "Definition 2"
  sketch: |
    SMO says beta -> E_s[max_i beta_i v_i(theta)] is twice continuously differentiable near beta*.
    For a finite item set this is `ContDiffOn R 2 (supplyRevenue v w) U` for a neighbourhood U of
    beta, and a function C^2 on a neighbourhood U is C^2 on the open interior of U, so it is the
    paper's condition. Only the definition is formalized; its use is `noTies_of_smo` (Section 2).
- label: "Definition 3"
  sketch: |
    SCS says that a buyer with beta_i = 1 has strictly positive leftover budget. `Economics.SCS`
    states `leftover v b beta x i > 0` for every i with beta i = 1, where the leftover is
    b_i minus the equilibrium spend. The allocation x is explicit because leftover depends on it;
    for an FPPE the spend is unique (`auctionPrice_unique`, from uniqueness of beta), so the
    condition does not depend on the choice of x.
- label: "Definition 4"
  sketch: |
    A finite market with supply w is the limit market with a discrete supply. Folding the supply
    into the values (v_ij w_j) turns the limit-FPPE conditions into the finite ones, so
    `IsFPPE (weighted v w) b beta x` is the informal Definition 4: bids beta_i v_ij w_j,
    allocation to the highest bid, spend at most b_i, equality where beta_i < 1.
- label: "Definition 5"
  sketch: |
    The formal finite FPPE: beta in (0, 1]^n, x a paced allocation (positive x_ij only on highest
    bids, full allocation of items with positive price), spend at most the budget, with equality
    for paced buyers. `Economics.IsFPPE` is this structure. With b > 0 the closed cube [0, 1]^n
    and the half-open one give the same equilibria, since beta_i = 0 would make buyer i win
    nothing and have spend 0 < b_i with beta_i < 1, contradicting spend_eq; uniqueness of beta is
    `Economics.beta_unique`.
- label: "Equation (1)"
  sketch: |
    F(theta, beta) = max_i beta_i v_i(theta) - sum_i b_i log beta_i is the EG integrand.
    `egIntegrand v b beta j` is `auctionPrice v beta j - sum_i b_i * log (beta i)` with
    `auctionPrice` the max bid. Definition only.
- label: "Equation (2)"
  sketch: |
    H(beta) = int F(theta, beta) w(theta) dtheta; for a finite supply w this is
    sum_j w_j F(theta_j, beta), `egIntegral`. With unit-mass nonnegative w it equals the EG
    objective of the market with weights folded in (`egIntegral_eq`): the max part is
    sum_j w_j max_i beta_i v_ij = sum_j max_i beta_i (v_ij w_j) for w_j >= 0, and the log part
    is (sum_j w_j) sum_i b_i log beta_i = sum_i b_i log beta_i.
- label: "Equation (4)"
  sketch: |
    Let (beta, x) be an FPPE of the weighted market and beta' in (0, 1]^n different from beta.
    Revenue R(beta') = sum_j max_i beta'_i v_ij >= sum_j sum_i x_ij beta'_i v_ij, because
    sum_i x_ij <= 1 and values are nonnegative, with equality at beta (each positive-price item
    is fully allocated to a highest bidder). So R(beta') - R(beta) >= sum_i u_i (beta'_i - beta_i)
    with u_i = sum_j x_ij v_ij. Paced buyers have u_i = b_i / beta_i, giving the term
    b_i (t - 1 - log t) with t = beta'_i / beta_i, which is >= 0 and > 0 for t != 1. Unpaced buyers
    have beta_i = 1, u_i <= b_i, beta'_i <= 1, so (beta'_i - 1) u_i >= (beta'_i - 1) b_i and the term
    is >= b_i (beta'_i - 1 - log beta'_i) >= 0. Summing, H(beta') > H(beta) strictly. The Lean uses
    `egObjective_lt` after folding the weights (`egIntegral_eq`).
- label: "Equation (5)"
  sketch: |
    Definition of the directional derivative d beta*(alpha) = lim_{eps -> 0+} (beta*_{alpha - eps}
    - beta*_alpha)/eps. Since s_{alpha - eps} = s_alpha + eps (s - s') this is the derivative of
    the solution of the EG program along the direction s - s' from s_alpha, equivalently minus the
    left alpha-derivative of alpha -> beta*_alpha. `HasSupplyDirDeriv` is this limit along
    `nhdsWithin 0 (Ioi 0)`.
- label: "Equation (6)"
  sketch: |
    Finite items, alpha in (0, alphaBar). Let a_i, c_i be the winners' rates at beta* under s and
    s', D_i(alpha) = alpha c_i + (1 - alpha) a_i. Step 1: beta*_{alpha,i} = b_i / D_i(alpha) for paced
    i and 1 otherwise (see Theorem 1). Step 2: Equation (5) is
    (b_i/D_i(alpha - eps) - b_i/D_i(alpha))/eps = b_i (c_i - a_i)/(D_i(alpha - eps) D_i(alpha)),
    which tends to b_i (c_i - a_i)/D_i(alpha)^2 for paced i and is 0 for unpaced
    i (`slope_eq`, `continuousAt_slopeExpl`, `hasSupplyDirDeriv_contamBeta`). Step 3: without ties
    max_i beta_i v_ij is locally linear in beta, so H_alpha = Diag(b_i / beta*_i^2) (the second
    derivative of -b_i log), delta_alpha = a - c (gradient v_wj e_w, unit-mass supplies cancel the
    log part), P_alpha = Diag(1[paced]) because betaExpl < 1 exactly for paced i. The
    pseudo-inverse of a diagonal matrix inverts the nonzero entries (`moorePenrose_diagonal`), so
    -(P H P)^+ delta = -1[paced] (beta*_i^2/b_i)(a_i - c_i) = -b_i (a_i - c_i)/D_i^2, equal to the
    limit of Step 2 (`biasFormula_eq`). The closed form is a computation; the paper's proof
    uses Shapiro's Lemma 1 and the quadratic program over the critical cone, which is not needed
    here.
- label: "Equation (7)"
  sketch: |
    beta~_alpha = beta*_alpha + alpha (-(P_alpha H_alpha P_alpha)^+ delta_alpha) is a definition
    (`debiasedBeta`), the first-order Taylor correction of alpha -> beta*_alpha toward alpha = 0:
    beta*_0 is approximated by beta*_alpha + alpha d beta*(alpha). In the finite case the
    exact error is - b_i alpha^2 (a_i - c_i)^2/(a_i D_i(alpha)^2) (`debiasedBeta_sub_eq`).
- label: "Theorem 1"
  sketch: |
    Finite items. Write a_i, c_i, D_i(alpha) as in Equation (6). (1) SMO for s and s' makes
    beta -> E_w[max_i beta_i v_i] differentiable at beta* for w = s, s'; a tie of two bidders on an
    item with positive weight and price adds a kink of size w_j v_ij along one coordinate that
    the convex remaining items cannot cancel (`noTies_of_smo`, `uniqueWinners_of_smo`), so every
    item with positive s- or s'-supply and positive price has a unique winner at beta*. (2) The
    FPPE of M_0 then has beta*_i a_i = b_i for paced i, and a_i < b_i for unpaced i by SCS; also
    a_i > b_i for paced i since beta*_i < 1. (3) Put betaExpl_i(alpha) = b_i / D_i(alpha) for paced
    i, 1 for unpaced, and let the allocation give each item to its beta*-winner. D_i(alpha) is
    continuous in alpha, so for alpha in [0, alphaBar) the strict inequalities D_i > b_i (paced),
    D_i < b_i (unpaced) and the strict winner inequalities persist (`eventually_good`,
    `exists_alphaBar`), and `isFPPE_betaExpl` checks the FPPE conditions of M_alpha: bids
    betaExpl_i v_ij s_alpha(j), full allocation to the unique highest bidder, spend betaExpl_i D_i
    = b_i for paced i, spend D_i < b_i for unpaced i. By uniqueness of FPPE multipliers
    (`beta_unique`, from strict EG minimality) contamBeta = betaExpl
    (`contamBeta_eq_betaExpl'`). (4) The derivative formula is Equation (6) (`hasSupplyDirDeriv_contamBeta`
    for alpha in (0, alphaBar), `tendsto_rightSlope_contamBeta` for the one-sided limit at 0). (5)
    For paced i, with x = alpha (c_i - a_i): beta~_i - beta*_i = b/D + b x/D^2 - b/a
    = b (a (a + 2x) - (a + x)^2)/(a D^2) = -b x^2/(a D^2), and 0 for unpaced i
    (`debiasedBeta_sub_eq`). Since D_i > b_i this is at most alpha^2 (a_i - c_i)^2/(a_i b_i) in
    absolute value (`norm_debiasedBeta_sub_le`); the Euclidean norm is within a constant of the sup
    norm, and O(alpha^2) is o(alpha) as alpha -> 0+ (`isLittleO` via `isLittleO_pow_id`). The paper's
    own route is Shapiro's Lemma 1 for the directional derivative plus continuity of the derivative
    in alpha; the sharper finite statement is exact. The printed "neighbourhood of zero" is
    repaired to (0, alphaBar) plus the one-sided limit at 0 (finding 1).
- label: "Section 2 (SMO rules out ties)"
  sketch: |
    Suppose items j with positive weight w_j and positive price has two highest bidders i, k at
    beta > 0. Along beta + t e_i, item j's price is price_j + v_ij max(t, 0), so w_j times it has
    a right derivative exceeding its left derivative by w_j v_ij > 0 at t = 0. Every other item
    contributes a convex piecewise-linear function of t, whose right derivative is at least its
    left derivative, so the sum has a kink at t = 0 and cannot be differentiable. Hence
    differentiability of E_w[max_i beta_i v_i] at beta forces unique winners
    (`noTies_of_differentiableAt`, `noTies_of_smo`). For a continuum of items this is the
    measure-zero statement of the paper; only the finite case is formalized.
- label: "Section 2 (gradient of f)"
  sketch: |
    If i* is the unique highest bidder on item theta at beta, the strict inequality
    beta'_{i*} v_{i*} > beta'_k v_k for k != i* persists for beta' near beta by continuity, so
    near beta the price is the linear map beta' -> beta'_{i*} v_{i*}(theta) and its gradient is
    v_{i*}(theta) e_{i*} (`hasFDerivAt_auctionPrice`); the coordinate-line version
    (`hasDerivAt_auctionPrice_line`) is the same on the line beta with beta_i := t. If all values
    of the item are zero the price is identically 0 and the partials are 0.
- label: "Section 4.1 (bias of the contaminated multipliers)"
  sketch: |
    From beta*_{alpha,i} = b_i/D_i(alpha) for paced i and beta*_i = b_i/a_i:
    beta*_{alpha,i} - beta*_i = b_i (a_i - D_i)/(a_i D_i) = b_i alpha (a_i - c_i)/(a_i D_i(alpha))
    (`contamBeta_sub_eq`), and 0 for unpaced i. If some paced i has a_i != c_i, then for small alpha
    D_i is between a_i/2 and 2 a_i, so |beta*_{alpha,i} - beta*_i| is between positive constants
    times alpha, i.e. Theta(alpha) (`contamBeta_sub_isTheta`). If a_i = c_i for every paced i
    (for instance s' = s), the bias is exactly 0 for small alpha
    (`contamBeta_eq_of_balanced`), so the paper's "Theta(alpha)" holds only in the generic
    case, as a remark.
```

## Verification

- **Lean build.** `scripts/lake-locked.sh build ExperimentLib.Papers.LiaoKroerEtAl.Paper` completes
  with no errors, warnings, or `sorry`.
- **Axiom check.** `scripts/axcheck.sh LiaoKroerEtAl` gives `rc=0`, with no alias failed or vacuous
  and no witness missing. Every alias uses only `propext`, `Classical.choice`, and `Quot.sound`.
- **Moved code.** Part of `Papers/LiaoKroer/PacingEquilibrium.lean` moved to
  `Economics/Market/EisenbergGale.lean`, with `@[deprecated]` aliases in
  `Papers/LiaoKroer/Deprecated.lean`. `scripts/axcheck.sh LiaoKroer` still passes 23/23, and the
  LiaoKroer `paper_result` lines are unchanged.
- **Mirror test.** `tests/test_exact_liao_kroer_et_al.py` runs 245 tests with `Fraction` arithmetic
  over 60 random markets of one to three buyers and three to six items, both paced and unpaced.
  It checks:
  - that the closed form satisfies every condition of Definition 5 in `M_α`;
  - the exact difference quotient and the error and bias identities;
  - the `O(α²)` bound;
  - Equation (6) against a Hessian and `δ` computed by finite differences of the EG objective,
    independently of the closed form;
  - the witness;
  - the sign in Step 1 and the negative supply at `α < 0`.
- **sympy.** The closed forms were first derived with sympy
  (`~/data/experiment-lib/logs/jrn-663/probe/derive.py`).
- **Review.** Two independent step-9 reviews, both confirming every finding and verdict:
  a re-derivation review (`~/data/experiment-lib/reviews/liao-kroer-et-al/rederivation.md`),
  which re-derived the finite-case closed form, wrote the proof sketches, and reran the upstream
  search; and a back-translation review
  (`~/data/experiment-lib/reviews/liao-kroer-et-al/grades.md`), which graded every alias with no
  `drift` and no `assumed crux`.

## Upstream results used

- This repo: `Economics.IsFPPE`, `auctionPrice`, `egObjective` and its minimization and
  uniqueness (`egObjective_le`, `egObjective_lt`, `beta_unique`). Also the Hessian of the EG
  objective without ties (`hasDerivAt_partialDeriv_egObjective`), now in
  `Economics/Market/EisenbergGale.lean`.
- Mathlib: `HasFDerivAt`, `HasDerivAt`, `IsLocalMin.hasDerivAt_eq_zero` (for SMO ⟹ no ties), and
  `Asymptotics` (`IsLittleO`, `IsTheta`, `isLittleO_pow_id`). Also `PiLp.continuousLinearEquiv`,
  for the equivalence of the sup and Euclidean norms.
