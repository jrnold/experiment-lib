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

### 8. The proof of Theorem 3 (minor)

The proof's last step reads "By Lemma 1, given the network information `W`,
`E[beta(e, r) | W] = Y(e)`". Since `beta(e, r(e, W))` is a function of `W`,
`E[beta(e, r(e, W)) | W] = beta(e, r(e, W))`, not `Y(e)`. The conclusion follows from
`E[beta(e, r(e, W))] = E[Y(e)]`, which is Theorem 1(ii). The Lean proof uses that route. This
is folded into Theorem 3's severity (moderate, from Finding 1).

### Remarks

- Assumption 0 (`Z` independent of `W`) is used by no proof; the results condition on `W`.
- Lemma 3 holds for any function of `r(e, W)`, with no assumption: a random variable measurable
  with respect to the conditioning sigma-algebra is conditionally independent of everything.
- Theorem 1(i)'s middle term `E[Y(e) | E = e, R = r]` conditions on `E = e` and so presupposes
  `r > 0`; the Lean states it in product form, `E[Y 1(E = e) | R] = R beta(e, R)`, which needs no
  division.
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
  conditions to a sketch (Assumptions 3 and 4 and an informal sequence of sigma-algebras), and
  bootstrap consistency needs conditional weak convergence of the bootstrap law, which no upstream
  library has (see Upstream search). Theorem 6 carries the minor finding above.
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
- **Bootstrap consistency (Theorems 4 and 6): absent.** Terms `bootstrap`, `parametric
  bootstrap`, `Freedman`, `sandwich`, `heteroske\w*`: the only statistical bootstrap file is
  PaperLib `Probability/Gaussian/Hilbert/BootstrapCalibration.lean` (Gaussian multiplier
  calibration in Hilbert spaces), which does not cover the pairs or parametric bootstrap for OLS.
  PaperLib `Statistics/LinearModel/EickerHuberWhite.lean` and `RobustVariance.lean` define HC
  sandwich estimators (finite algebra), without bootstrap limits.

## Statement grades

```yaml
[]
```

## Verification

- Mirror test `tests/test_exact_doudchenko_gps.py` (13 checks, exact `Fraction` arithmetic).

## Upstream results used

See "Upstream search": PaperLib `PotentialOutcome.lean` and `MultipleOLS.lean`; Mathlib
`CondIndep`, `variance_sum`, `covariance_fun_sum_fun_sum`.
