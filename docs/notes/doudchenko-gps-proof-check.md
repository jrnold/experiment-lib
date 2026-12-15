# Proof check: Doudchenko, Zhang, Zhao, Drynkin, Airoldi, Mirrokni, and Pouget-Abadie, "Causal inference with bipartite designs: a generalized propensity score approach" (arXiv:2010.02108v4)

Source: arXiv:2010.02108v4 (14 September 2026), LaTeX source and PDF in
`~/data/experiment-lib/papers/2010.02108/` (`src/main_vEMA_20260914c.tex`, `paper-v4.pdf`),
licence arXiv non-exclusive distribution 1.0.

Read from: LaTeX source

## Summary

The identification core of Section 3 holds once the exposure is discrete and the generalized
propensity score (GPS) is read as a conditional probability, `r(e, w) = Pr(E = e | W = w)`, which
is how every proof uses it: Lemmas 1 and 2 are the Rosenbaum and Rubin balancing and sufficiency
properties applied to the binary treatment `1(E = e)`, Lemma 3 is immediate, and Theorem 1 holds
by the tower property. The weighting identities and several secondary claims fail as printed:

1. **Theorems 2 and 3 need positivity, and the bipartite setting violates it** (moderate,
   verified in Lean and in the mirror test). Both identities are claimed for every exposure level,
   with no positivity hypothesis. In general the weighted mean equals
   `E[Y(e) 1{r(e, W) > 0}]`, so it misses `E[Y(e); r(e, W) = 0]`. The paper's own worked example
   (Appendix A.1) has `r(1/2, W) = 0` for single-edge units; with baseline outcome 1 for those
   units, both weighted means are 1/4 at `e = 1/2` while `mu(1/2) = 3/4`. With
   `r(e, W) >= delta > 0` almost surely, both identities hold. The focal estimand
   `mu(1) - mu(0)` is unaffected under Bernoulli designs, where `r(0, W)` and `r(1, W)` are
   positive.
2. **Proposition 1 is false under its stated assumptions** (moderate, verified in Lean and in the
   mirror test). Two outcome units with independent fair exposures and `Y_1(e) = E_2`,
   `Y_2(e) = E_1` satisfy Assumptions 0 and 2 and `E[Y_i(e) | W] = mu(e) = 1/2`, yet the naive
   mean at `e = 1`, averaged over the assignments where it is defined, is 1/3. The proof
   factorizes `E[D_i(e) / sum_k D_k(e) * Y_i(e) | W]`, which needs `Y_i(e)` independent of every
   unit's exposure, not only its own; it also uses `sum_i E[D_i / sum_k D_k | W] = 1`, which is
   `Pr(J(e) nonempty | W)`.
3. **Proposition 2 is false** (moderate, verified in Lean and in the mirror test). The proof takes
   `E[beta_OLS] = Cov(Y_i, E_i) / Var(E_i)`, a ratio of expectations, and uses strong
   unconfoundedness, which the statement does not list. Two units with
   `Y_1(e) = e + E_2 - 1/2` and `Y_2(e) = e + E_1 - 1/2` satisfy Assumptions 0, 1, and 2 and
   `E[Y_i(e) | W] = e`, but the OLS slope is 0 whenever it is defined, while `Delta = 1`.
4. **The variance upper bound of Section 3.3.2 omits the hypothesis its proof needs** (moderate,
   verified in Lean and in the mirror test). The main text states
   `Var(mu_hat(e)) <= M^2 Pr(E = e) / (n delta^2)` "under standard assumptions of bounded outcomes
   and positivity"; the appendix proof also assumes the summands are uncorrelated, which fails in
   bipartite designs whenever outcome units share diversion units. If five outcome units share
   one diversion unit with `p = 1/2` and `Y = 3`, the variance is 9 and the bound is 18/5. Under
   the appendix's uncorrelatedness the bound holds (proved in Lean).
5. **Definition 1 calls the GPS a conditional density** (minor). The proofs, Section 3.3.2, and
   the worked example use the conditional probability `Pr(E = e | W)`. Under the density reading
   with a continuous exposure, `1(E = e) = 0` almost surely and the left side of Theorem 2 is 0.
   We formalize the probability reading.
6. **Theorem 5's statement about the naive bootstrap** (minor, suspected for the bootstrap
   itself, exact for the two targets). The first display, the conditional covariance of
   `sqrt(N)(beta_hat - beta)`, holds exactly at each `N` (proved in Lean). The second claim, that
   the naive bootstrap averages `(sigma_eps^2 + sigma_gamma^2 N^{-1} tr(W W')) Q^{-1}`, is the
   classical homoskedastic formula; the pairs bootstrap targets the Eicker, Huber, and White
   sandwich `Q^{-1} (N^{-1} sum_i Sigma_ii Phi_i Phi_i') Q^{-1}` [freedman1981], which differs
   unless the row norms of `W` are unrelated to `Phi_i Phi_i'` (exact example in the mirror
   test). The paper gives no proof of this claim. Either way the naive procedure is invalid, which
   is the theorem's point.
7. **The proof of Theorem 6** (minor, verified in the mirror test for the variance step). It uses
   `Var(eps' P_W eps) = 2 tr(P_W)`, which omits `sigma^4` and holds only for Gaussian errors
   (Rademacher errors give `2 tr(P) - 2 sum_i P_ii^2`); it writes `K` for the number of columns
   of `W`, which is `M`, while `K` is the dimension of `beta`; it needs `M / N -> 0`, which the
   statement does not impose; and a variance tending to 0 gives convergence in probability, not
   almost surely.
8. **The proof of Theorem 3** (minor). It asserts `E[beta(e, r) | W] = Y(e)` "by Lemma 1"; in
   fact `E[beta(e, r(e, W)) | W] = beta(e, r(e, W))`. The conclusion follows instead from
   Theorem 1(ii), `E[beta(e, r(e, W))] = mu(e)`.

Remarks: Assumption 0 is used by no proof. Lemma 3 holds for any function of `r(e, W)`; it needs
no assumption. Theorem 4's proof invokes independence of the errors (its footnote), while the
model (equation 4) assumes only uncorrelated errors; a central limit theorem needs more than
uncorrelatedness.

## Paper outline

```yaml
estimand: "mu(e) = E[Y_i(e)], the exposure-response function; mu(1) - mu(0) in Section 2.2"
settings:
  superpopulation-gps:
    random: "the network weights W, the exposure E = f_E(Z, W), and the potential outcomes Y(e); one outcome unit is drawn from the population"
    fixed: "the exposure mapping and the exposure level e"
    law: "an unspecified joint law of (W, E, {Y(e)}) satisfying Assumptions 0 to 2"
    results: ["Assumption 0", "Assumption 1", "Assumption 2", "Definition 1", "Lemma 1", "Lemma 2", "Theorem 1", "Theorem 2", "Lemma 3", "Theorem 3", "Proposition 1", "Proposition 2"]
  ipw-variance:
    random: "n outcome units' (E_i, W_i, Y_i)"
    fixed: "e, the bounds M and delta"
    law: "bounded outcomes, propensity bounded below; the appendix proof adds uncorrelated summands (for instance i.i.d.)"
    results: ["Section 3.3.2 variance upper bound"]
  linear-model:
    random: "the errors epsilon and gamma; Theorems 4 to 6 condition on (E, W)"
    fixed: "Phi(W, E), W, beta, sigma_eps^2, sigma_gamma^2 given (E, W)"
    law: "Y = Phi beta + eps (equation 4) or Y = Phi beta + W gamma + eps (equation 5), gamma_j i.i.d. N(0, sigma_gamma^2)"
    results: ["Theorem 4", "Theorem 5", "Theorem 6", "Assumption 3", "Assumption 4"]
results:
  - label: "Assumption 0"
    kind: "assumption"
    source: "own"
    statement: |
      The graph weights $\left\{W_{i j}\right\}_{N, M}$ must remain unaffected by the treatment
      assignment $\mathbf{Z}$. Formally, $\mathbf{Z} \perp\left\{W_{i j}\right\}_{N, M}$
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |
      Conditioned on the bipartite graph weights $\mathbf{W}$, the observed exposure $E_i$ for
      outcome unit $i$ is independent of all its potential outcomes over the entire range of
      exposure levels: $E_i \perp\left\{Y_i(e): e \in[0,1]\right\} \mid \mathbf{W}$
    inherits: []
    depends_on: []
    readings:
      - choice: "the exposure set"
        reading: "a measurable exposure space; [0,1] is the linear-exposure example"
        evidence: "Section 2.2 says the results do not rely on a specific exposure function"
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |
      for each specific exposure level $e$, the potential outcome $Y_i(e)$ is conditionally
      independent of the realized exposure $E_i$, given the graph weights:
      $Y_i(e) \perp E_i \mid \mathbf{W}$, for each $e \in[0,1]$
    inherits: []
    depends_on: []
    readings: []
  - label: "Definition 1"
    kind: "definition"
    source: "own"
    statement: |
      Let $r(e, w)=f_{E \mid W}(e \mid w)$ be the conditional density of the exposure $E$ given
      the network $W$. We define the GPS as $R=r(E, W)$
    inherits: []
    depends_on: []
    readings:
      - choice: "density or probability"
        reading: "r(e, W) = Pr(E = e | W) = E[1(E = e) | W], exposure discrete"
        evidence: "the proofs of Lemmas 1 to 3 and Theorems 2 and 3 use r(e, W) = E[I(e) | W]; Section 3.3.2 writes r(e, w) = Pr(E_i = e | W_i = w); the worked example uses probabilities. Under the density reading Theorem 2 fails (Finding 5)."
  - label: "Lemma 1"
    kind: "result"
    source: "own"
    statement: |
      For a specific exposure level $e$, if $r(e, W)$ is held constant, then the probability
      $\operatorname{Pr}(E=e)$ does not depend on the pre-exposure network $W$. Formally,
      $W \perp \mathbb{I}(E=e) \mid r(e, W), \quad \forall e \in \mathcal{E}$
    inherits: ["Definition 1"]
    depends_on: ["Definition 1"]
    readings: []
  - label: "Lemma 2"
    kind: "result"
    source: "own"
    statement: |
      Under Assumption 2, $\mathbb{I}(E=e) \perp Y(e) \mid r(e, W), \quad \forall e \in \mathcal{E}$
    inherits: ["Assumption 2", "Definition 1"]
    depends_on: ["Lemma 1"]
    readings: []
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      Under previous assumptions, we have:
      1. Outcome Model: ... $\beta(e, r)=\mathbb{E}[Y(e) \mid r(e, W)=r]=\mathbb{E}[Y(e) \mid E=e, R=r]$
      2. Exposure-Outcome Function: ... $\mu(e)=\mathbb{E}[\beta(e, r(e, W))]$
    inherits: ["Assumption 1", "Assumption 2", "Definition 1"]
    depends_on: ["Lemma 2"]
    readings:
      - choice: "conditioning on the event E = e"
        reading: "E[Y 1(E = e) | R] = r(e, W) beta(e, R) on the event, equivalently beta = E[Y 1(E=e) | R] / r(e, W) where r(e, W) > 0"
        evidence: "the proof conditions on I(e) = 1; conditioning on an event presupposes positive probability"
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      Under the preceding assumptions, one can estimate the exposure-outcome function $\mu(e)$ by
      averaging the reweighted responses at a particular exposure stratum $e$:
      $\mathbb{E}\left[\frac{Y \cdot \mathbb{I}(e)}{r(E, W)}\right]=\mathbb{E}[Y(e)]$
    inherits: ["Assumption 2", "Definition 1"]
    depends_on: []
    readings:
      - choice: "positivity"
        reading: "not assumed; the statement is claimed for every e"
        evidence: "no positivity hypothesis appears in Section 3; the following paragraph notes that Pr(E = e) > 0 can fail for intermediate e"
  - label: "Lemma 3"
    kind: "result"
    source: "own"
    statement: |
      Under the same assumptions, let $\beta(e, r)=\mathbb{E}[Y(e) \mid r(e, W)=r]$. Then,
      $\mathbb{I}(E=e) \perp \beta(e, r) \mid r(e, W), \quad \forall e \in \mathcal{E}$
    inherits: ["Assumption 2", "Definition 1"]
    depends_on: ["Theorem 1"]
    readings:
      - choice: "the argument r of beta"
        reading: "beta(e, r(e, W))"
        evidence: "the proof conditions on beta(e, r) and r(e, W) jointly"
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |
      Under the previous assumptions, we can estimate $\mathbb{E}[Y(e)]$ by averaging the
      reweighted model-based predictions at exposure level $e$:
      $\mathbb{E}\left[\frac{\beta(e, r) \mathbb{I}(e)}{r(E, W)}\right]=\mathbb{E}[Y(e)]$
    inherits: ["Assumption 2", "Definition 1"]
    depends_on: ["Theorem 1", "Lemma 3"]
    readings:
      - choice: "the argument r of beta"
        reading: "beta(e, r(e, W)), the true conditional mean (not a fitted model)"
        evidence: "the proof uses beta(e, r) = E[Y(e) | r(e, W) = r]"
  - label: "Section 3.3.2 variance upper bound"
    kind: "result"
    source: "own"
    statement: |
      Under standard assumptions of bounded outcomes and positivity (detailed in Appendix), we can
      establish that
      $\operatorname{Var}(\hat{\mu}(e)) \leq \frac{M^2}{\delta^2} \frac{\operatorname{Pr}(E=e)}{n}$
      where $M$ is the bound on the outcome and $\delta$ is the lower bound on the propensity
      score. Since $\operatorname{Pr}(E=e) \leq 1$, this leads to a simpler (though slightly
      looser) bound: $\operatorname{Var}(\hat{\mu}(e)) \leq \frac{M^2}{n \delta^2}$
    inherits: ["Definition 1"]
    depends_on: []
    readings:
      - choice: "the estimator"
        reading: "mu_hat(e) = n^{-1} sum_i 1(E_i = e) Y_i / r(e, W_i)"
        evidence: "the display just above"
      - choice: "dependence between units"
        reading: "none assumed in the main text; the appendix proof adds uncorrelated summands"
        evidence: "the main text lists only bounded outcomes and positivity"
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |
      Under the response model of Equation~\ref{eq:uncorrmodel}, both the na\"ive bootstrap- and
      the asymptotic OLS-based methods lead to valid confidence intervals.
    inherits: ["Assumption 3"]
    depends_on: []
    readings: []
  - label: "Theorem 5"
    kind: "result"
    source: "own"
    statement: |
      Under some regularity assumptions on $\Phi(W_i, E_i)$ (discussed in the Appendix) and the
      response model of Equation~\ref{eq:corrmodel}, we have:
      $\Var\left(\sqrt{N}(\hat\beta - \beta) \,\middle|\, E, W\right) = \sigma^2_\varepsilon
      Q_\Phi^{-1} + \sigma^2_\gamma Q_\Phi^{-1} Q_{\Phi W} Q_\Phi^{-1}$, where
      $Q_\Phi = N^{-1}\Phi^{T}\Phi$ and $Q_{\Phi W} = N^{-1}\Phi^{T} W W^{T} \Phi$. Furthermore,
      the na\"ive bootstrap estimator results in a sample average of
      $(\sigma^2_\varepsilon + \sigma^2_\gamma N^{-1}\operatorname{tr}(WW^{T}))\,Q_\Phi^{-1}$.
    inherits: ["Assumption 3", "Assumption 4"]
    depends_on: []
    readings:
      - choice: "finite N or the limit"
        reading: "the display at each N with the finite-sample Q_Phi and Q_PhiW; the proof's last line takes the a.s. limit under Assumptions 3 and 4"
        evidence: "Q_Phi and Q_PhiW are defined with N^{-1} in the statement"
      - choice: "the law of (gamma, eps) given (E, W)"
        reading: "mean zero, Cov(eps) = sigma_eps^2 I, Cov(gamma) = sigma_gamma^2 I, eps and gamma uncorrelated"
        evidence: "the proof's Var(u | E, W) = sigma_eps^2 I_N + sigma_gamma^2 W W'"
  - label: "Theorem 6"
    kind: "result"
    source: "own"
    statement: |
      The parametric bootstrap procedure outlined in Algorithm~\ref{alg:parboot} leads to valid
      confidence intervals under the model assumptions of Theorem~\ref{thm:naivefail}.
    inherits: ["Assumption 3", "Assumption 4"]
    depends_on: ["Theorem 5"]
    readings: []
  - label: "Proposition 1"
    kind: "result"
    source: "own"
    statement: |
      Suppose that Assumptions 0 and 2 hold. If for some $e \in [0,1]$,
      $\mathbb{E}[Y_i(e) \mid W] = \mu(e)$, then
      $\mathbb{E}\left[\frac{1}{|J(e)|} \sum_{i \in J(e)} Y_i\right] = \mu(e).$
    inherits: ["Assumption 0", "Assumption 2"]
    depends_on: []
    readings:
      - choice: "J(e) empty"
        reading: "the expectation over assignments with J(e) nonempty, E[avg; J nonempty] = mu(e) Pr(J nonempty)"
        evidence: "the average is undefined on the empty set; any fixed value there gives a different statement"
  - label: "Proposition 2"
    kind: "result"
    source: "own"
    statement: |
      Suppose that Assumptions 0 and 2 hold. If for all $e \in [0,1]$,
      $\mathbb{E}[Y_i(e) \mid W] = \alpha + \beta e$, then $\hat\Delta = \hat\beta_{\mathrm{OLS}}$,
      where $\hat\beta_{\mathrm{OLS}}$ is the slope estimate from the regression of $Y_i$ on
      $E_i$, is an unbiased estimate of $\Delta = \mu(1) - \mu(0)$.
    inherits: ["Assumption 0", "Assumption 2"]
    depends_on: []
    readings:
      - choice: "slope undefined when all E_i are equal"
        reading: "the expectation over assignments where the slope is defined"
        evidence: "as for Proposition 1"
  - label: "Assumption 3"
    kind: "assumption"
    source: "own"
    statement: |
      The cumulative distribution function of $\Phi(W, E)$ produced by the data generating
      process converges almost surely to $F^{\Phi}(\cdot\,; \nu)$, where $\nu$ is
      $S_0$-measurable.
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 4"
    kind: "assumption"
    source: "own"
    statement: |
      $\frac{1}{N}\Phi' W W' \Phi \to_{a.s.} Q_{\Phi W}(\nu)$ with $\nu$ being $S_0$-measurable.
    inherits: []
    depends_on: []
    readings: []
symbols:
  - name: "K"
    meaning: "the dimension of beta in equation 4; the proof of Theorem 5 also writes K for the number of diversion units (columns of W), which is M"
  - name: "M"
    meaning: "the number of diversion units in Section 2, and the outcome bound in Section 3.3.2"
  - name: "I(e), D(e)"
    meaning: "the indicator 1(E = e); the appendix writes D_i(e)"
```

## Findings

### 1. Theorems 2 and 3 need positivity (moderate)

**Printed.** `E[Y 1(e) / r(E, W)] = E[Y(e)]` and `E[beta(e, r) 1(e) / r(E, W)] = E[Y(e)]`,
"under the preceding assumptions", for every exposure level.

**What is true.** On the event `E = e`, `r(e, W) > 0` almost surely, so the left sides are
well defined without positivity. Conditioning on `W` gives
`E[1(E = e) Y(e) / r(e, W) | W] = r(e, W) E[Y(e) | W] / r(e, W) = 1{r(e, W) > 0} E[Y(e) | W]`, so
the left side of Theorem 2 is `E[Y(e) 1{r(e, W) > 0}]`, and the same holds for Theorem 3 with
`beta` in place of `Y(e)`. The identities hold exactly when `E[Y(e); r(e, W) = 0] = 0`, and in
particular when `r(e, W) > 0` almost surely. The printed proof divides by `r(e, W)` in its last
line.

**Witness.** The worked example of Appendix A.1 (type S units with one edge of weight 1, type D
units with two edges of weight 1/2, equal shares, fair coins). At `e = 1/2`, `r(1/2, W) = 0` for
type S and 1/2 for type D. With `Y(e) = 1` for type S and `Y(e) = e` for type D (the paper has
0 for type S, which makes the gap vanish by coincidence),
`E[Y 1(E = 1/2) / r] = 1/4` and `mu(1/2) = 3/4`.

**Severity.** Moderate: Theorems 2 and 3 are main results, but under Bernoulli designs with
normalized linear exposure `r(0, W)` and `r(1, W)` are positive, so the focal estimand
`mu(1) - mu(0)` is identified. The paper's following paragraph mentions that `Pr(E = e) > 0`
can fail at intermediate exposures, but only in connection with stabilized weights.

**Checked.** `DoudchenkoEtAl.integral_ipw_eq_setIntegral_pos` (general identity),
`thm_2_repair`, `thm_3_repair` (under `r >= delta > 0`), `thm_2_counterexample`,
`thm_3_counterexample`; mirror test `test_theorems_2_and_3_need_positivity`.

### 2. Proposition 1 is false under its assumptions (moderate)

**Printed.** Under Assumptions 0 and 2 and `E[Y_i(e) | W] = mu(e)`, the naive mean of the
outcomes at exposure `e` is unbiased.

**Witness.** Two outcome units, independent fair exposures `E_1, E_2` in `{0, 1}`, a single fixed
network, `Y_1(e) = E_2` and `Y_2(e) = E_1` for every `e`. Each `Y_i(e)` is independent of `E_i`
(Assumption 2; Assumption 0 holds trivially) and `E[Y_i(e)] = 1/2`. At `e = 1` the naive mean is
1 when both units are exposed and 0 when one is, so
`E[avg; J(1) nonempty] = 1/4` while `mu(1) Pr(J(1) nonempty) = 3/8`; conditional on being defined
the mean is 1/3. Any fixed value assigned on the empty set other than one outcome-dependent
constant also gives a bias.

**Where the proof fails.** The third line factorizes
`E[D_i / sum_k D_k * Y_i(e) | W]`; `D_i / sum_k D_k` depends on every unit's exposure, so the
factorization needs `Y_i(e)` independent of `(E_1, ..., E_N)` given `W`. It then uses
`sum_i E[D_i / sum_k D_k | W] = 1`, which is `Pr(J(e) nonempty | W)`. With joint unconfoundedness
the corrected statement `E[avg; J(e) nonempty] = mu(e) Pr(J(e) nonempty)` holds (mirror test
`test_prop_a1_repair_joint_independence`; not formalized). In a randomized experiment where `Z` is
independent of all potential outcomes, joint unconfoundedness holds.

**Severity.** Moderate: an appendix proposition whose stated assumptions are too weak.

**Checked.** `DoudchenkoEtAl.prop_1_counterexample`; mirror test `test_prop_a1_counterexample`.

### 3. Proposition 2 is false (moderate)

**Printed.** Under Assumptions 0 and 2 and `E[Y_i(e) | W] = alpha + beta e` for all `e`, the OLS
slope of `Y_i` on `E_i` is unbiased for `Delta = mu(1) - mu(0)`.

**Witness.** Two units, independent fair exposures, `Y_1(e) = e + E_2 - 1/2`,
`Y_2(e) = e + E_1 - 1/2`. The whole map `e -> Y_i(e)` depends only on the other unit's exposure,
so Assumptions 1 and 2 hold, and `E[Y_i(e)] = e`, so `Delta = 1`. The slope is defined when
`E_1 != E_2` and equals 0 there. The same construction in independent pairs gives a biased slope
for `N = 4` (mirror test).

**Where the proof fails.** It sets `E[beta_OLS] = Cov(Y_i, E_i) / Var(E_i)`, a population
regression coefficient, not the expectation of the sample slope; and it uses strong
unconfoundedness (Assumption 1), which the statement does not list. Even with Assumption 1 the
sample slope is biased, because `E[Y_i | E_1, ..., E_N]` need not be linear in `E_i`.

**Severity.** Moderate.

**Checked.** `DoudchenkoEtAl.prop_2_counterexample`; mirror test `test_prop_a2_counterexample`.

### 4. The Section 3.3.2 variance bound omits a hypothesis (moderate)

**Printed.** `Var(mu_hat(e)) <= M^2 Pr(E = e) / (n delta^2) <= M^2 / (n delta^2)` under bounded
outcomes and positivity.

**What is true.** The appendix proof assumes the summands `X_i = 1(E_i = e) Y_i / r(e, W_i)` are
uncorrelated; then `Var(mu_hat) = n^{-2} sum Var(X_i) <= n^{-2} sum E[X_i^2]` and the bound
follows (with `Pr(E = e)` read as the average of `Pr(E_i = e)`). Without it the bound fails, and
bipartite designs make the summands correlated whenever outcome units share diversion units.

**Witness.** Five outcome units linked only to one diversion unit, `Z ~ Bernoulli(1/2)`, so
`E_i = Z` and `r(1, W_i) = delta = 1/2`, with `Y_i(1) = 3`. Then `mu_hat(1) = 6 Z`, whose
variance is 9, above both `M^2 Pr(E = 1) / (n delta^2) = 18/5` and `M^2 / (n delta^2) = 36/5`
(with four units the second bound is 9 and holds with equality, so five is the smallest count at
which both fail). Lean: `variance_bound_counterexample`.

**Severity.** Moderate: the main text gives a rate `1/n` that the paper's own setting does not
deliver.

**Checked.** `DoudchenkoEtAl.variance_bound_repair` (uncorrelated summands),
`variance_bound_counterexample`; mirror tests `test_variance_bound_*`.

### 5. Definition 1 says density (minor)

Definition 1 defines `r(e, w)` as the conditional density of `E` given `W`. Every proof uses
`r(e, W) = E[1(e) | W]`, Section 3.3.2 writes `r(e, w) = Pr(E_i = e | W_i = w)`, and the worked
example uses probabilities, so the probability reading is the paper's, and we formalize it. Under
the density reading with a continuous exposure (the assumptions quantify over `e` in `[0, 1]`),
`1(E = e) = 0` almost surely and Theorem 2's left side is 0. The Hirano and Imbens GPS
[hirano2004] is a density and identifies `mu(e)` through the regression route
(Theorem 1), not through `1(E = e)`. Severity minor: a definition whose intended meaning the
derivations make plain, but which matters for continuous exposures.

### 6. Theorem 5's naive-bootstrap claim (minor)

The first display is an exact identity at each `N` once `Cov(u | E, W) = sigma_eps^2 I +
sigma_gamma^2 W W'` (proved in Lean from the covariance of a linear map of `u`). The second
sentence is not proved in the paper. The value it gives, `(sigma_eps^2 + sigma_gamma^2 N^{-1}
tr(W W')) Q^{-1}`, is `E[u'u / N] Q^{-1}`, the homoskedastic formula. The pairs bootstrap
resamples `(Y_i, Phi_i)` and, by the standard argument [freedman1981], approximates the HC0
sandwich, whose target here is `Q^{-1} (N^{-1} sum_i (sigma_eps^2 + sigma_gamma^2 ||W_i||^2)
Phi_i Phi_i') Q^{-1}`. The mirror test computes both targets exactly in a five-unit example and
finds them different; they coincide when all rows of `W` have the same norm. We record this as
suspected for the bootstrap (we did not derive the bootstrap's limit) and exact for the two
targets. Severity minor: either way the naive procedure misses the off-diagonal term, which is the
theorem's point. Verdict `partialProof`: only the first display is formalized.

### 7. The proof of Theorem 6 (minor)

The consistency argument for `sigma_eps^2` writes `Var(eps' P_W eps) = 2 tr(P_W^T P_W) = 2K`.
This omits the factor `sigma_eps^4`, holds only for Gaussian errors (for errors with fourth moment
`mu_4` it is `2 sigma^4 tr(P^2) + (mu_4 - 3 sigma^4) sum_i P_ii^2`; Rademacher errors give
`2 tr(P) - 2 sum_i P_ii^2`, mirror test `test_theorem_6_quadratic_form_variance_needs_gaussian`),
and uses `K` for the rank of `W`, which is the number of diversion units `M`. The conclusion
needs `M / N -> 0`, which the theorem does not state, and a vanishing variance yields convergence
in probability, not the almost-sure convergence claimed. Not formalized (see below); severity
minor, verified by hand and in the mirror test for the variance formula.

Suspected, not tested (raised in review): consistency of
`sigma_gamma_hat^2 = (u_hat' u_hat - N sigma_eps_hat^2) / tr(W W')` needs
`gamma' W' W gamma / tr(W' W) -> sigma_gamma^2`. That fails when `gamma` has fixed dimension `M`
or `W' W` has bounded effective rank, since the ratio is then a non-degenerate weighted
chi-square.

### 8. The proof of Theorem 3 (minor)

The proof's last step reads "By Lemma 1, given the network information `W`,
`E[beta(e, r) | W] = Y(e)`". Since `beta(e, r(e, W))` is a function of `W`,
`E[beta(e, r(e, W)) | W] = beta(e, r(e, W))`, not `Y(e)`. The conclusion follows from
`E[beta(e, r(e, W))] = E[Y(e)]`, which is Theorem 1(ii). The Lean proof uses that route. This
is folded into Theorem 3's severity (moderate, from Finding 1).

### Remarks

- Assumption 0 (`Z` independent of `W`) is used by no proof; the results condition on `W`.
- The Proposition 1 counterexample makes `Y_i(e)` the other unit's realized coin, which breaks
  randomization of `Z` with respect to all potential outcomes. The paper's Assumptions 0 and 2
  do not require that, so the counterexample refutes the proposition as printed; a repair would
  add independence of `Y_i(e)` from every unit's exposure (the mirror test checks this repair).
- Lemma 3 holds for any function of `r(e, W)`, with no assumption: a random variable measurable
  with respect to the conditioning sigma-algebra is conditionally independent of everything.
- Theorem 1(i)'s middle term `E[Y(e) | E = e, R = r]` conditions on `E = e` and so presupposes
  `r > 0`; the Lean states it in product form, `E[Y 1(E = e) | R] = R beta(e, R)`, which needs no
  division.
- Theorem 3 needs no unconfoundedness once positivity holds: `beta(e, r(e, W))` is
  `sigma(r)`-measurable, so the weighting identity and Theorem 1(ii) give `mu(e)` directly. The
  Lean repair `thm_3_repair` takes positivity and measurability only. As an identification result,
  "double deconfounding" therefore adds nothing beyond Theorem 1(ii).
- Theorem 5's bootstrap remark, made exact: the pairs bootstrap targets
  `Q^{-1} N^{-1} sum_i (sigma_eps^2 + sigma_gamma^2 ||W_i||^2) Phi_i Phi_i' Q^{-1}`, which equals the
  printed formula if and only if `sum_i (||W_i||^2 - avg) Phi_i Phi_i' = 0`, that is, when
  `||W_i||^2` is uncorrelated with `Phi_i Phi_i'`. Equal row norms are sufficient, not necessary.
- In `thm_5_cov` the parameters `sigma_eps` and `sigma_gamma` stand for the variances
  `sigma_eps^2` and `sigma_gamma^2`.
- Theorem 4: the model of equation 4 assumes uncorrelated errors, while the proof's central limit
  step (footnote) uses independence. Not formalized.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| all of Section 3 | the exposure space has measurable singletons, and `r(e, W) = Pr(E = e | W)` | the GPS is a conditional probability (Finding 5) | reading of Definition 1 |
| all of Section 3 | `Omega` is a standard Borel space; `E`, `W`, `Y(e)` measurable; `Y(e)` integrable | conditional independence and conditional expectations | regularity the expressions presuppose |
| Theorem 1(i), ratio form | `r(e, W) > 0` almost surely | conditioning on `E = e` | regularity; the product form needs none |
| Theorems 2 and 3, repair | `r(e, W) >= delta > 0` almost surely | Finding 1 | omitted by the paper (a finding) |
| Theorems 2 and 3, general identity | integrability of the weighted summand | the expectation must exist | regularity |
| variance bound, repair | the summands `X_i` are pairwise uncorrelated | Finding 4 | stated in the appendix proof, omitted in the main text |
| variance bound | `Pr(E = e)` read as `n^{-1} sum_i Pr(E_i = e)` | the proof's last step treats units as identically distributed | reading |
| Theorem 5 | `Cov(u) = sigma_eps^2 I + sigma_gamma^2 W W'`, `u` square integrable, `Phi' Phi` invertible | the conditional law of the errors | stated in the proof; regularity |

## What is formalized

Folder `ExperimentLib/Papers/DoudchenkoEtAl/`, namespace `ExperimentLib.DoudchenkoEtAl`, with two
general files: `ExperimentLib/Statistics/Causal/PropensityWeighting.lean` (inverse propensity
weighting at one treatment level, with and without positivity) and
`ExperimentLib/Statistics/Regression/OLSCovariance.lean` (the covariance of the OLS estimator
under a general error covariance).

| Label | Lean (`Paper.lean` alias ← declaration) | Verdict | Severity |
|---|---|---|---|
| Assumption 0 | `assumption_0` ← `FixedNetworkWeights` | asStated | none |
| Assumption 1 | `assumption_1` ← `StrongUnconfoundedness` | asStated | none |
| Assumption 2 | `assumption_2` ← `WeakUnconfoundedness` | asStated | none |
| Definition 1 | `definition_1` ← `gps` | asStated | minor |
| Lemma 1 | `lemma_1` | asStated | none |
| Lemma 2 | `lemma_2` | asStated | none |
| Theorem 1 | `thm_1_i`, `thm_1_i_ratio`, `thm_1_ii` | asStated | none |
| Theorem 2 | `thm_2_general` ← `integral_ipw_eq_setIntegral_pos`, `thm_2_repair`, `thm_2_counterexample` ← `Positivity.thm_2_counterexample` | corrected | moderate |
| Lemma 3 | `lemma_3` | asStated | none |
| Theorem 3 | `thm_3_general` ← `integral_dd_eq_setIntegral_pos`, `thm_3_repair`, `thm_3_counterexample` ← `Positivity.thm_3_counterexample` | corrected | moderate |
| Section 3.3.2 variance upper bound | `variance_bound_repair`, `variance_bound_repair_simple`, `variance_bound_counterexample` (file `Variance.lean`) | corrected | moderate |
| Theorem 5 | `thm_5_error_cov` ← `cov_error`, `thm_5_cov` (file `Bootstrap.lean`) | partialProof | minor |
| Proposition 1 | `prop_1_counterexample` ← `Naive.prop_1_counterexample` | falseCounterexample | moderate |
| Proposition 2 | `prop_2_counterexample` ← `Naive.prop_2_counterexample` | falseCounterexample | moderate |

Declarations live in namespace `ExperimentLib.DoudchenkoEtAl` (files `Setting.lean`,
`Variance.lean`, `Bootstrap.lean`), with the counterexamples to Theorems 2 and 3 in
`ExperimentLib.DoudchenkoEtAl.Positivity` (`Positivity.lean`) and to Propositions 1 and 2 in
`ExperimentLib.DoudchenkoEtAl.Naive` (`Naive.lean`). The aliases are in
`ExperimentLib.DoudchenkoEtAl.Paper`. A general lemma, `ProbabilityTheory.condIndep_comap_const_of_indep`
(independence is conditional independence given a constant), is in
`ExperimentLib/ForMathlib/Probability/Independence/Conditional.lean`.

## What is not formalized, and why

- **Theorems 4 and 6** ("valid confidence intervals"): the statements leave the regularity
  conditions to a sketch (Assumptions 3 and 4 and an informal sequence of sigma-algebras).
  PaperLib has bootstrap CLTs for i.i.d. observations and a conditional bootstrap delta method
  (see Upstream search), so the pairs bootstrap of Theorem 4 is reachable when the rows
  `(Phi_i, Y_i)` are i.i.d.; the paper conditions on `(E, W)`, which makes the rows independent
  but not identically distributed and needs a triangular-array bootstrap CLT for the OLS
  functional, and the parametric bootstrap needs a separate argument. Left for later. Theorem 6
  carries the minor finding above.
- **Assumptions 3 and 4**: used only by Theorems 4 to 6 in their limit forms; Theorem 5's finite
  display needs neither.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-15-doudchenko-propensity.txt`,
`2026-12-15-doudchenko-ols.txt`.

- **Propensity score, balancing, unconfoundedness (Lemmas 1 and 2): present.** PaperLib
  `PaperLib/Statistics/Causal/PotentialOutcome.lean`: `ProbabilityTheory.propensityScore`,
  `isBalancingSigma_comap_propensityScore` (Rosenbaum and Rubin balancing),
  `IsUnconfounded.comap_propensityScore` (sufficiency). Used with the binary treatment
  `1(E = e)`.
- **Conditional regression factorization: present.** Same file,
  `condExp_indicator_true_mul_realizedOutcome_ae_eq`: `E[1_A Y | G] = e E[Y(1) | G]`. Used for
  Theorems 1 and 2.
- **IPW identification: partial.** Same file, `integral_horvitzThompsonContrast` identifies the
  contrast `E[Y(1) - Y(0)]` under two-sided strict overlap; it does not give one arm under a
  one-sided bound, nor the positivity-free identity. We prove both in
  `Statistics/Causal/PropensityWeighting.lean`. No "generalized propensity" or "Hirano" match
  upstream.
- **Conditional independence monotonicity: present.** Mathlib
  `condIndep_of_condIndep_of_le_left` and `_right`.
- **Variance of a sum: present.** Mathlib `ProbabilityTheory.variance_sum`
  (`Mathlib/Probability/Moments/Variance.lean`).
- **OLS covariance under a general error covariance: partial.** PaperLib
  `Statistics/LinearModel/GeneralizedLeastSquares.lean`, `cov_glsEstimator`, gives the covariance
  of the GLS estimator when the weighting matrix is the error covariance; it does not cover OLS
  with `Sigma != sigma^2 I`. We follow its proof (Mathlib `covariance_fun_sum_fun_sum`) and use
  PaperLib's `multipleOlsEstimate` and `gramMatrix` (`Statistics/LinearModel/MultipleOLS.lean`).
- **Bootstrap consistency (Theorems 4 and 6): partial.** (Corrected in review: the first search
  missed PaperLib `Statistics/Resampling/`; log
  `~/data/experiment-lib/logs/upstream-search/2026-12-15-doudchenko-gps-review.txt`.) PaperLib
  `Statistics/Resampling/BootstrapCLTExt.lean`,
  `ae_tendstoInDistribution_bootstrap_finiteMean_multivariateGaussian` (multivariate bootstrap
  CLT for i.i.d. observations, after Bickel and Freedman); `BootstrapCLT.lean`,
  `tendstoInDistribution_bootstrapSampleLaw_sampleMean_of_lindeberg` (a triangular-array
  Lindeberg bootstrap CLT for the sample mean); `BootstrapPercentile.lean`,
  `ae_tendstoInDistribution_bootstrap_delta_multivariateGaussian` (conditional bootstrap delta
  method). These lack the OLS functional for independent, non-identically distributed rows given
  `(E, W)`, and the parametric bootstrap under the Gaussian error model. PaperLib
  `Statistics/LinearModel/EickerHuberWhite.lean`, `RobustVariance.lean`, and
  `Statistics/Causal/RegressionAdjustmentEHW.lean` give HC sandwich estimators and EHW variance
  consistency.

## Proof sketches

```yaml
- label: "Assumption 0"
  sketch: |
    Formalized as a definition, `FixedNetworkWeights`: the assignment `Z` is independent of the
    network weights `W` under the law (`IndepFun Z W μ`). Nothing is proved; no proof in the paper
    uses it. In `Naive.lean` it is checked for the constant network by `indepFun_const_right`.
- label: "Assumption 1"
  sketch: |
    Formalized as a definition, `StrongUnconfoundedness`: the exposure sigma-algebra is
    conditionally independent of the sigma-algebra generated by the whole potential-outcome path
    `e ↦ Y(e)`, given `σ(W)` (`CondIndep`). In the examples it is proved from independence of
    unit `i`'s own coin from the other unit's coin (`condIndep_net`, via
    `condIndep_comap_const_of_indep`) or because `Y` is a function of `W` alone.
- label: "Assumption 2"
  sketch: |
    Formalized as a definition, `WeakUnconfoundedness`: for each `e`, `E` and `Y(e)` are
    conditionally independent given `σ(W)`. Lemmas 2 and 3 and Theorems 1 and 2 use it only through
    `isUnconfounded_of_weak`, which weakens it to PaperLib's `IsUnconfounded` for the treatment
    `1{E = e}` with `condIndep_of_condIndep_of_le_left` and `_right`.
- label: "Definition 1"
  sketch: |
    Formalized as `gps E W e μ = propensityScore (atLevel E e) (netSigma W) μ`, the conditional
    probability `Pr(E = e | W) = E[1{E = e} | σ(W)]`, not a density. This is the reading every
    proof in the paper uses. Under the density reading with a continuous exposure, `1{E = e} = 0`
    almost surely and the left side of Theorem 2 is 0, so the probability reading is forced.
- label: "Lemma 1"
  sketch: |
    This is the Rosenbaum and Rubin balancing property for the binary treatment `1{E = e}` with
    propensity score `r(e, W)`. `lemma_1` is `isBalancingSigma_comap_propensityScore` (PaperLib),
    flipped with `.symm`: `E[1{E = e} | W, r] = r = E[1{E = e} | r]`, so `W` and `1{E = e}` are
    conditionally independent given `σ(r)`. This matches the paper's proof.
- label: "Lemma 2"
  sketch: |
    `isUnconfounded_of_weak` turns Assumption 2 into PaperLib's `IsUnconfounded` for `1{E = e}`
    and `Y(e)` given `σ(W)`; `IsUnconfounded.comap_propensityScore` then conditions on the coarser
    `σ(r(e, W))` (the tower property: `E[1{E = e} | Y(e), r] = E[r | Y(e), r] = r`). A
    monotonicity step (`condIndep_of_condIndep_of_le_right`) drops the duplicated copy of `Y(e)`.
    The paper's proof is the same two-line tower computation.
- label: "Lemma 3"
  sketch: |
    The outcome model `β(e, r(e, W)) = E[Y(e) | σ(r)]` is `σ(r)`-measurable, and a variable
    measurable with respect to the conditioning sigma-algebra is conditionally independent of
    everything (`condIndep_of_le_right`, with `stronglyMeasurable_condExp`). So the lemma needs no
    assumption, which is stronger than the paper's proof (which reruns the tower argument under
    Assumption 2).
- label: "Theorem 1"
  sketch: |
    Part (i), product form (`thm_1_i`): since `1{E = e} Y = 1{E = e} Y(e)`
    (`treatedIndicator_mul_observed`), `condExp_indicator_mul_ae_eq_of_isUnconfounded` (applied to
    the unconfoundedness given `σ(r)` from Lemma 2's route) gives
    `E[1{E = e} Y | r] = E[1{E = e} | r] E[Y(e) | r] = r β`, using `propensityScore_gpsSigma`
    (the propensity of `1{E = e}` given `σ(r)` is `r`). The ratio form `thm_1_i_ratio` divides by
    `r` where `r > 0`; this is the paper's conditioning on `{E = e}`, which needs positivity.
    Part (ii) (`thm_1_ii`) is `integral_condExp`: `E[E[Y(e) | σ(r)]] = E[Y(e)]`. The Lean route
    avoids conditioning on a possibly null event.
- label: "Theorem 2"
  sketch: |
    Without positivity (`integral_ipw_eq_setIntegral_pos`): `condExp_indicator_mul_ae_eq_of_isUnconfounded`
    gives `E[1{E = e} Y(e) | W] = r E[Y(e) | W]`, so
    `E[1{E = e} Y(e) / r] = E[1{r ≠ 0} E[Y(e) | W]] = E[Y(e); r ≠ 0]` by
    `integral_indicator_mul_div_propensityScore` (Lean's `x / 0 = 0` matches the convention that
    the weight is dropped where `r = 0`). The paper's proof divides and multiplies by `r`, which
    is `E[Y(e)]` only where `r > 0`. Repair (`thm_2_repair`): with `r ≥ δ > 0` almost surely the
    indicator is 1 almost surely, via `integral_indicator_mul_div_propensityScore_of_le`.
    Counterexample (`thm_2_counterexample`): in the worked example with baseline outcome 1 for
    single-edge units, `Y(e)` is a function of `W` (so Assumption 2 holds), `r(1/2, W) = 0` on
    single-edge units (`gps_half_eq_zero_of_single`, by `setIntegral_condExp` and a nonnegativity
    argument), so the weighted mean is at most `1/4` while `μ(1/2) = 3/4`, computed by
    `integral_law` over the eight outcomes of the type and two coins.
- label: "Theorem 3"
  sketch: |
    `β(e, r(e, W))` is `σ(r)`-measurable, hence `σ(W)`-measurable, so
    `E[1{E = e} β | W] = r β` (`condExp_indicator_mul_ae_eq_of_stronglyMeasurable`). Hence
    `E[1{E = e} β / r] = E[1{r ≠ 0} β]`, which equals `E[Y(e); r ≠ 0]` because the indicator
    `1{r ≠ 0}` is `σ(r)`-measurable and commutes with `E[· | σ(r)]` (`condExp_indicator`,
    `integral_condExp`); this is `integral_dd_eq_setIntegral_pos`, and it uses no unconfoundedness.
    With `r ≥ δ > 0` (`thm_3_repair`) the indicator drops and `thm_1_ii` gives `E[Y(e)]`. The
    paper's proof cites Lemma 1 for `E[β | W] = Y(e)`, which is wrong; the Lean route uses
    Theorem 1(ii) instead. The counterexample (`thm_3_counterexample`) is the same example as for
    Theorem 2, through `integral_dd_eq_setIntegral_pos` and `setIntegral_pos_lt`.
- label: "Section 3.3.2 variance upper bound"
  sketch: |
    Repair (`variance_bound_repair`): the summands `X_i = 1{A_i} Y_i / r_i` are bounded by `M/δ`
    (`abs_ipwTerm_le`), hence in `L²`. Uncorrelatedness turns `Var(Σ X_i)` into `Σ Var(X_i)`
    (Mathlib `variance_fun_sum'`), and `Var(X_i) ≤ E[X_i²] ≤ (M²/δ²) Pr(A_i)`
    (`variance_le_expectation_sq`, `sq_ipwTerm_le`). Dividing by `n²` gives the bound with
    `Pr(E = e)` read as the average of the `Pr(E_i = e)`; `variance_bound_repair_simple` uses
    `Pr ≤ 1`. This is the paper's route with the uncorrelatedness hypothesis stated.
    Counterexample (`variance_bound_counterexample`): five outcome units share one fair-coin
    diversion unit, so all five summands equal `6 · 1{Z = 1}` (`Y = 3`, `r = 1/2`) and are
    perfectly correlated; the variance is `36 · 1/4 = 9`, above `18/5` and `36/5`.
- label: "Theorem 5"
  sketch: |
    Only the first display is proved, exactly at each `N` with `Φ` and `W` fixed (conditioning on
    `(E, W)`). `cov_error` expands `Cov(Wγ + ε)` by bilinearity of covariance
    (`covariance_fun_sum_fun_sum`) into `σ_ε² I + σ_γ² W Wᵀ`, using that `γ` and `ε` are
    uncorrelated. Then `cov_multipleOlsEstimate` (this repo's OLS covariance sandwich) gives
    `Cov(β̂) = A S Aᵀ` with `A = (ΦᵀΦ)⁻¹Φᵀ`, and `olsMap_mul_transpose` simplifies `A Aᵀ`. Scaling
    by `N` converts to `Q_Φ = N⁻¹ΦᵀΦ` and `Q_{ΦW}`. The paper takes a limit under
    Assumption 4; the identity holds before the limit. The claim about the naive bootstrap is not
    formalized.
- label: "Proposition 1"
  sketch: |
    Counterexample, not a proof. Two outcome units on one constant network, each with its own fair
    coin, so `E_i ∈ {0, 1}` independently. Let `Y_i(e) = E_j` for `j ≠ i`. Then `Y_i(e)` is
    independent of `E_i` (`condIndep_net`) and `E[Y_i(e) | W] = 1/2 = μ(e)`, so Assumptions 0
    and 2 and the hypothesis hold. At `e = 1` the observed naive mean is 1 if both coins are 1,
    0 if exactly one is 1, and undefined if neither is. The restriction to the defined event gives
    `E[mean; J(1) ≠ ∅] = 1/4` against `μ(1) Pr(J(1) ≠ ∅) = 3/8` (equivalently `1/3` against `1/2`),
    computed with `integral_law`. The failing step of the paper's proof is the factorization
    `E[D_i/ΣD_k · Y_i(e) | W] = E[D_i/ΣD_k | W] E[Y_i(e) | W]`, which needs `Y_i(e)` independent
    of every unit's exposure, not only `E_i`.
- label: "Proposition 2"
  sketch: |
    Counterexample, not a proof. Same two-coin setting with `Y_i(e) = e + E_j - 1/2`. Assumptions
    0, 1, and 2 hold, `E[Y_i(e) | W] = e` (so `α = 0`, `β = 1`, `Δ = 1`). The observed outcomes are
    `Y_1 = Y_2 = E_1 + E_2 - 1/2`, so the OLS slope of `Y` on `E` is 0 whenever the exposures differ
    and undefined otherwise; hence `E[slope; defined] = 0` against `Δ Pr(defined) = 1/2`
    (`naiveSlope`, `olsSlope`, by `integral_law`). The failing step is the paper's
    `E[β̂_OLS] = Cov(Y_i, E_i)/Var(E_i)`, a ratio of expectations, together with unstated strong
    unconfoundedness across units.
```

## Statement grades

```yaml
- alias: "assumption_0"
  label: "Assumption 0"
  grade: "matched"
  back_translation: |
    For an assignment Z and network weights W on one probability space, Z and W are independent
    random elements. This is the paper's Z independent of {W_ij}, for any value spaces.
- alias: "assumption_1"
  label: "Assumption 1"
  grade: "regularity"
  back_translation: |
    E and the whole path of potential outcomes e -> Y(e) (a random element of the product
    space with the product sigma-algebra) are conditionally independent given sigma(W). This is
    the paper's E_i independent of {Y_i(e): e} given W. The only additions are the standing
    ones that make conditional independence defined: Omega standard Borel, finite measure.
- alias: "assumption_2"
  label: "Assumption 2"
  grade: "regularity"
  back_translation: |
    For each exposure level e, Y(e) and E are conditionally independent given sigma(W). This is
    the paper's Y_i(e) independent of E_i given W for each e. Same standing conditions as
    Assumption 1.
- alias: "definition_1"
  label: "Definition 1"
  grade: "matched"
  back_translation: |
    For an exposure space with measurable singletons, r(e, W) is a version of the conditional
    probability E[1{E = e} | sigma(W)], a sigma(W)-measurable function (hence a function of W by
    Doob-Dynkin). This is the paper's r(e, w) = Pr(E = e | W = w), which is the conditional
    density with respect to counting measure when the exposure is discrete; it differs from the
    printed word "density" when the exposure is continuous (then 1{E = e} = 0 a.s. and r = 0
    a.s.). Graded matched under the reading recorded in the outline (the paper's proofs,
    Section 3.3.2 and the worked example all use the probability), which is the only reading
    under which the downstream statements are meaningful.
- alias: "lemma_1"
  label: "Lemma 1"
  grade: "regularity"
  back_translation: |
    For measurable E and W, W and 1{E = e} are conditionally independent given sigma(r(e, W)),
    for every e. No further assumption. This is the paper's W independent of I(E = e) given
    r(e, W), for all e. Adds only measurability and the standing conditions.
- alias: "lemma_2"
  label: "Lemma 2"
  grade: "regularity"
  back_translation: |
    If Y(e') is conditionally independent of E given sigma(W) for every e' (Assumption 2) and
    Y(e) is measurable, then 1{E = e} and Y(e) are conditionally independent given sigma(r(e, W)).
    The paper has Assumption 2 for each e and the conclusion for each e; the hypothesis quantified
    over all e is the same assumption, and only the level e is used. Adds measurability of Y(e).
- alias: "thm_1_i"
  label: "Theorem 1"
  grade: "regularity"
  back_translation: |
    Under Assumption 2, with Y(e) measurable and integrable, E[1{E = e} Y(E) | sigma(r(e, W))]
    = r(e, W) * beta(e, r(e, W)) a.s., where beta(e, r(e, W)) = E[Y(e) | sigma(r(e, W))] and
    1{E = e} Y(E) = 1{E = e} Y(e). This is Theorem 1(i) in product form: where r > 0 it says
    beta = E[1{E = e} Y | r] / Pr(E = e | r) = E[Y | E = e, R = r], the paper's middle term, which
    the Lean does not write as a conditional expectation given the event. The product form needs
    no division; the equivalence to the printed form on {r > 0} is the reading in the outline.
    Assumption 1 (inherited in the paper) is not used, so the Lean hypotheses are weaker.
- alias: "thm_1_i_ratio"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    Under the hypotheses of thm_1_i and r(e, W) > 0 almost surely, beta(e, r(e, W)) =
    E[1{E = e} Y | sigma(r)] / r(e, W) a.s. A division-form corollary of the product form. It
    assumes positivity globally, which the paper's conditioning on E = e only needs on {r > 0},
    so it is not a version of the claim in its own right; thm_1_i carries the claim.
- alias: "thm_1_ii"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    For measurable W, E[beta(e, r(e, W))] = E[Y(e)], where beta(e, r(e, W)) = E[Y(e) |
    sigma(r(e, W))] (the tower property; sigma(r) is a sub-sigma-algebra of the ambient one). This
    is the paper's mu(e) = E[beta(e, r(e, W))]. No unconfoundedness, integrability or
    measurability of Y is assumed, so the Lean proves more.
- alias: "thm_2_general"
  label: "Theorem 2"
  grade: "repair"
  back_translation: |
    Under Assumption 2 with Y(e) measurable and integrable and the weighted summand
    1{E = e} Y(E) / r(e, W) integrable (division by zero is 0 in Lean, but r > 0 a.s. on
    {E = e}, so the summand is the paper's a.s.): E[1{E = e} Y / r(e, W)] = E[Y(e) 1{r(e, W) != 0}].
    So the printed identity E[...] = E[Y(e)] holds exactly when E[Y(e); r(e, W) = 0] = 0. Graded
    against Finding 1, which states this. The integrability hypothesis is regularity (the
    expectation must exist).
- alias: "thm_2_repair"
  label: "Theorem 2"
  grade: "repair"
  back_translation: |
    Under Assumption 2, Y(e) measurable and integrable, and r(e, W) >= delta > 0 a.s. for some
    delta: E[1{E = e} Y / r(e, W)] = E[Y(e)]. The printed Theorem 2 with the positivity the proof
    uses in its last line added; graded against Finding 1.
- alias: "thm_2_counterexample"
  label: "Theorem 2"
  grade: "counterexample"
  back_translation: |
    On the eight-point space (type, Z1, Z2) with uniform law, W = type, exposure Z1 for type S
    and (Z1 + Z2)/2 for type D, Y(e) = 1 for type S and e for type D (a function of W): Assumption
    2 holds and, at e = 1/2, E[1{E = 1/2} Y / r(1/2, W)] < E[Y(1/2)] (1/4 against 3/4). The
    statement asserts only Assumption 2 and the strict inequality; it does not assert
    Assumption 0 (true in the example) although the Paper.lean docstring says it does. Theorem 2
    inherits only Assumption 2 and Definition 1 (outline), so it is a counterexample to the
    printed statement.
- alias: "lemma_3"
  label: "Lemma 3"
  grade: "matched"
  back_translation: |
    For measurable E and W, 1{E = e} and beta(e, r(e, W)) = E[Y(e) | sigma(r(e, W))] are
    conditionally independent given sigma(r(e, W)), with no assumption on Y or on
    unconfoundedness (beta is sigma(r)-measurable). The paper has this under Assumption 2 and
    Definition 1, so the Lean hypotheses are weaker. The reading beta(e, r) = beta(e, r(e, W)) is
    the one in the outline.
- alias: "thm_3_general"
  label: "Theorem 3"
  grade: "repair"
  back_translation: |
    For Y(e) integrable and the summand 1{E = e} beta(e, r(e, W)) / r(e, W) integrable, with no
    unconfoundedness at all: E[1{E = e} beta / r(e, W)] = E[Y(e) 1{r(e, W) != 0}], beta =
    E[Y(e) | sigma(r(e, W))]. So the printed Theorem 3 holds iff E[Y(e); r = 0] = 0. Graded
    against Finding 1.
- alias: "thm_3_repair"
  label: "Theorem 3"
  grade: "repair"
  back_translation: |
    If r(e, W) >= delta > 0 a.s. then E[1{E = e} beta(e, r(e, W)) / r(e, W)] = E[Y(e)], with
    beta = E[Y(e) | sigma(r(e, W))]; no unconfoundedness or integrability of Y is needed (the
    proof goes through Theorem 1(ii)). The printed Theorem 3 with positivity added, which also
    replaces the printed proof's wrong last step (Finding 8) by Theorem 1(ii).
- alias: "thm_3_counterexample"
  label: "Theorem 3"
  grade: "counterexample"
  back_translation: |
    In the same eight-point example, Assumption 2 holds and at e = 1/2,
    E[1{E = 1/2} beta(1/2, r) / r(1/2, W)] < E[Y(1/2)], with beta the conditional expectation
    given sigma(r). Asserts only Assumption 2 (not Assumption 0, despite the Paper.lean
    docstring); Theorem 3 inherits Assumption 2 and Definition 1.
- alias: "variance_bound_repair"
  label: "Section 3.3.2 variance upper bound"
  grade: "repair"
  back_translation: |
    For n >= 1 units with binary events A_i, outcomes Y_i with |Y_i| <= M a.s., arbitrary
    measurable weights r_i >= delta > 0 a.s., if the summands X_i = 1{A_i} Y_i / r_i are
    pairwise uncorrelated, then Var(n^-1 sum X_i) <= (M^2/delta^2) * (n^-1 sum Pr(A_i)) / n.
    The weights are not tied to the GPS, so the bound is more general than the paper's setting
    (A_i = {E_i = e}, r_i = r(e, W_i), Y_i the observed outcome is an instance). It adds the
    appendix proof's uncorrelated summands and reads Pr(E = e) as the average of Pr(E_i = e)
    (both in the ledger). Graded against Finding 4.
- alias: "variance_bound_repair_simple"
  label: "Section 3.3.2 variance upper bound"
  grade: "repair"
  back_translation: |
    Same hypotheses as variance_bound_repair; conclusion Var(n^-1 sum X_i) <= M^2 / (n delta^2),
    from Pr(A_i) <= 1. The paper's second, simpler bound with the uncorrelated hypothesis added.
- alias: "variance_bound_counterexample"
  label: "Section 3.3.2 variance upper bound"
  grade: "counterexample"
  back_translation: |
    One fair coin Z with exposure E_i = Z for all five units (so the estimator is a sum of
    five identical terms divided by 5), W constant, Y_i(e) = 3 so M = 3, r(1, W) = 1/2 = delta,
    Pr(E = 1) = 1/2: the estimator equals 6 Z with variance 9, which exceeds both
    M^2 Pr(E = e)/(n delta^2) = 18/5 and M^2/(n delta^2) = 36/5. The units are encoded as five
    copies of one term rather than five distinct units, which is faithful for the estimator's
    value. It satisfies the main text's hypotheses (bounded outcomes, positivity, no
    independence stated), so it refutes the printed bound.
- alias: "thm_5_error_cov"
  label: "Theorem 5"
  grade: "side result"
  back_translation: |
    If gamma and eps are square integrable with Cov(gamma) = s_g I, Cov(eps) = s_e I (the Lean
    names s_g, s_e are the variances sigma_gamma^2, sigma_eps^2) and Cov(gamma, eps) = 0, then
    for a fixed matrix W the error u = W gamma + eps has Cov(u_i, u_k) = s_e 1{i = k} + s_g
    (W W^T)_ik. Means need not be zero, and normality is not used. The proof step of Theorem 5
    that gives the error covariance; not a version of the theorem.
- alias: "thm_5_cov"
  label: "Theorem 5"
  grade: "weaker"
  back_translation: |
    For N >= 1, fixed matrices Phi (N x p) with Phi^T Phi invertible and W (N x m), a parameter
    beta, and Y = Phi beta + W gamma + eps under the error assumptions above (the probability
    law is read as the law given (E, W), which makes Phi and W fixed), the entrywise covariance
    of sqrt(N)(beta_hat - beta_) equals s_e Q^-1 + s_g Q^-1 Q_PhiW Q^-1 with Q = N^-1 Phi^T Phi,
    Q_PhiW = N^-1 Phi^T W W^T Phi, exact at each N. This is the first display of Theorem 5, with
    weaker hypotheses (only uncorrelatedness, no Assumptions 3 and 4). The theorem's second
    sentence (the naive bootstrap's limit) is not stated, so the alias is graded weaker.
- alias: "prop_1_counterexample"
  label: "Proposition 1"
  grade: "counterexample"
  back_translation: |
    Two outcome units, independent fair coins, one constant network; unit i's exposure is its
    own coin, Y_i(e) = the other unit's coin for every e. Then: the assignment is independent of
    the constant W (Assumption 0); for each i, Y_i(e) is conditionally independent of E_i given
    W (Assumption 2, per unit as the paper states it); E[Y_i(1) | W] = 1/2 = mu(1); but with
    the naive mean taken as 0 when J(1) is empty, E[naive mean] = 1/4 differs from
    mu(1) Pr(J(1) nonempty) = 3/8. Since Lean's x/0 = 0 makes the integral the expectation
    restricted to {J(1) nonempty}, this refutes E[mean; J nonempty] = mu Pr(J nonempty), equally
    E[mean | J nonempty] = mu (the reading in the outline). Y_i(e) depends on another unit's
    realized exposure, so it violates a randomization assumption that Z is independent of all
    potential outcomes, which the paper's Assumptions 0 and 2 do not state.
- alias: "prop_2_counterexample"
  label: "Proposition 2"
  grade: "counterexample"
  back_translation: |
    Same two-unit setup, Y_i(e) = e + (other coin) - 1/2. Assumptions 0, 1 and 2 all hold (the
    paper's statement lists 0 and 2; asserting 1 as well makes the counterexample stronger),
    E[Y_i(e) | W] = 0 + 1 * e for all e so Delta = mu(1) - mu(0) = 1, but the OLS slope of Y on
    E (with intercept, N = 2, taken as 0 when the two exposures are equal) has
    E[slope] = 0 (slope is 0 where defined) while Delta Pr(defined) = 1/2. This refutes
    "E[beta_OLS; defined] = Delta Pr(defined)", the reading in the outline.
```

## Verification

- Mirror test `tests/test_exact_doudchenko_gps.py` (13 checks, exact `Fraction` arithmetic).

## Upstream results used

See "Upstream search": PaperLib `PotentialOutcome.lean` and `MultipleOLS.lean`; Mathlib
`CondIndep`, `variance_sum`, `covariance_fun_sum_fun_sum`.
