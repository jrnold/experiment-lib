# Proof check: Deng, Knoblich & Lu, "Applying the Delta Method in Metric Analytics: A Practical Guide with Novel Ideas" (arXiv:1803.06336)

Lean: `ExperimentLib/Papers/DengKnoblichLu/` (namespace `ExperimentLib.DengKnoblichLu`).
Sorry-free; `#print axioms` on every alias in `Paper.lean` shows only `propext`,
`Classical.choice` and `Quot.sound`. Built by the `ExperimentLib.Papers.DengKnoblichLu.+` glob
in `lakefile.toml`. Python mirror: `tests/test_exact_deng_knoblich_lu.py` (exact `Fraction`
enumeration and algebra, floats only for Fieller's square root and the Edgeworth check; 84 tests
pass). Linear: JRN-678. Zotero: `NGEAJV72`.

Source: arXiv v4 (latest on 2026-12-12), LaTeX source in
`~/data/experiment-lib/papers/1803.06336/src/delta-arxiv.tex`, licence arXiv
non-exclusive distribution 1.0 (so `formalPapers := .ineligible`). The paper has no numbered
theorems. Its numbered displays are eqs. (1)–(8): (1) the univariate Delta method, (2) Fieller's
interval, (3) the ratio linearization, (4) the Delta-method interval for a percent change, (5)
Donner's cluster variance, (6) the Delta-method cluster variance, (7) the quantile CLT, (8) the
cross-over mean model. It also has Algorithm 1 (Delta method with bias correction) and several
unnumbered claims, which I check below under their section.

## Summary

The method is sound and the main formulas are right. The Delta-method variance of a ratio metric
(eqs. (3), (4) and (6)), Algorithm 1's variance, Donner's formula (5), the outer-interval reduction of
Section 4 and the GLS formulas of Section 5 all check out. I prove the ratio CLT and the
percent-change CLT from Mathlib's CLT, strong law and Slutsky theorem, with an exact identity
in place of the Taylor remainder: `ȳ/x̄ − μy/μx = (μx/x̄) W(x̄, ȳ)` where `W` is the paper's
linearization. The same theorem, applied with clusters as the iid unit, is eq. (6) and the
unit-of-analysis argument.

I found one moderate error, three minor errors, and four nits. The moderate error is a sign: the bias
correction is added where it should be subtracted. The minor errors and nits are each in a
formula that the paper's own later text or algorithm gets right:

0. **The bias correction has the wrong sign (moderate).** Section 2.2 says to "add" the
   second-order term to the point estimate, and Algorithm 1 sets `pest = Ȳ/X̄ − 1 + bc`. But `bc`
   is the plug-in of `(R σx² − σxy)/(n μx²)`, which is the mean of the second-order term of
   `Ȳ/X̄ − R` (`E_second_order_term`), so it estimates the bias of `Ȳ/X̄` itself. Adding it
   doubles the bias; the corrected estimate is `Ȳ/X̄ − 1 − bc`. Verified by exact enumeration in
   `test_bias_correction_sign` (X uniform on {1, 2}, Y ≡ 1, n = 2: the bias of `1/X̄` is
   `+1/24` and the population `bc` is `+1/27`, so adding it moves the estimate away from `R`) and
   by a reviewer's Monte Carlo (X ~ Exp(1), Y ≡ 1, n = 20: bias `+0.0525`, `bc = +0.05`). The
   Lean lemmas prove the mean of the second-order term; the sign of the correction is a finding
   about the paper, not a separate Lean theorem.

1. **Fieller's interval (eq. (2)) for the percent change is shifted by `g/(1 − g)` (minor).** The
   printed interval puts the `− 1` inside the factor `1/(1 − g)`, so it subtracts `1/(1 − g)`
   from Fieller's ratio interval instead of `1`. Proved in Lean (`printed_center_sub`,
   `printed_center_ne`) and checked numerically against the roots of Fieller's quadratic.
2. **Fieller's `g` is printed as `n s_x² t²/x̄²`; it should be `t² s_x²/(n x̄²)` (minor).** The
   printed `g` is `n²` times Fieller's (`printed_g_eq`), grows with `n`, and contradicts the
   paper's own "`g → 0`". Proved in Lean.
3. **The Edgeworth correction's coefficient is `6 n^{-1/2} κ`; it should be `κ/(6√n)` (minor).**
   Checked numerically against the exact Gamma law of a mean of exponentials; the printed
   coefficient is 36 times too large. Not formalized (Edgeworth expansions are not in the
   library).
4. **The in-text bias correction divides by `(n x̄)²`; Algorithm 1 divides by `n x̄²` (nit).**
   Algorithm 1's magnitude is right (its sign is not; see finding 0): it is the mean of the exact second-order term
   (`E_second_order_term`). The text's term is Algorithm 1's divided by `n` (`bias_text_eq`,
   `bias_text_ne_alg`).
5. **Section 2.1's interval reads `Δ̂ ± z_α × V̂ar(Δ̂)`; it should be `Δ̂ ± z_{α/2} √V̂ar(Δ̂)`
   (nit).** A notational slip; not formalized.
7. **Algorithm 1's `vest` prints `s_{xt}` for `s_{xy}` (nit).** A typo; not formalized.
6. **The pre-adjusted outer interval's step 5 drops a `1/√n` (nit).** The display above it has
   `L = n(p − z σ/√n)`, step 5 has `n(p ± z σ)`. Not formalized.

One claim is false as stated, though harmless for the paper's argument:

7. **"The two definitions will be the same if and only if either there is no heterogeneity ... or
   all clusters have the same size" (Section 3.3) is false in the "only if" direction (minor).**
   The size-weighted mean of cluster means equals their plain mean exactly when sizes and means
   are uncorrelated across clusters (`weighted_eq_unweighted_iff`). Sizes `(1, 2, 3)` with means
   `(0, 1, 0)` give `1/3` both ways (`weighted_eq_unweighted_counterexample`). The "if"
   direction, which is all the paper uses, holds.

Remarks: the Edgeworth display uses only the skewness of the linearized `W`, but the ratio's
`n^{-1/2}` Edgeworth term also has a contribution from the curvature of `y/x` (Hall 1992, the
smooth function model); I suspect, but have not verified, that this matters at the paper's small
`n`. The GLS estimate of `Δ` in the cross-over model (eq. (8)) weights the two period contrasts
by `(b + c)` and `(a + c)`, not equally, unless the two period variances agree; this is a
consequence the paper does not state, not an error. The quantile CLT (7) and its clustered version
are cited, not proved, and the post-adjusted interval is a heuristic the paper tests by
simulation.

## Setting as formalized

- `ratioW μx μy x y = (y − (μy/μx) x)/μx` is the paper's `Wᵢ`. Sample means are
  `smean X n = n⁻¹ ∑_{k<n} Xₖ`.
- The asymptotic results take pairs `(Xₖ, Yₖ)` iid across `k` (`iIndepFun` of the pairs and
  `IdentDistrib` to the first pair), measurable, with `X₀, Y₀ ∈ L²` and `E X₀ ≠ 0`. Any
  covariance between `Xₖ` and `Yₖ` is allowed, as in the paper's `σxy`; independent treatment and
  control groups are the case `σxy = 0`. The limit is a random variable `Z` with
  `HasLaw Z (gaussianReal 0 σ²_W)`.
- The ratio statistic uses Lean's `y/0 = 0`. The proofs show the statistic agrees with
  `(μx/X̄ₙ) √n W̄ₙ` once `X̄ₙ ≠ 0`, which holds for all large `n` almost surely.
- The cluster variance (5) takes the covariance structure `Cov(Yᵢⱼ, Yᵢ'ⱼ') = 1{i = i'}(τ² + 1{j = j'}σ²)`
  as its hypothesis. This is what the paper's model (equal sizes, within-cluster iid with a common
  `σ²`, iid clusters with `Var μᵢ = τ²`) implies by the law of total covariance; I did not
  formalize that step. The hypothesis is weaker than the paper's model, so the result is at least
  as general.
- Order statistics allow ties: `orderStat x r` is the least observation `v` with
  `#{i : xᵢ ≤ v} ≥ r`. The Python mirror checks it equals the `r`th element of the sorted list.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (1) | univariate Delta method | not formalized in general; the ratio case the paper uses is `ratio_clt` | none |
| §2.1 | `Var Δ̂ = (σy² + σx² − 2σxy)/n` | correct | `variance_sub_eq`, `cov_mean_mean_iid` |
| §2.1 | interval `Δ̂ ± z_α V̂ar(Δ̂)` | nit (finding 5) | not formalized |
| Eq. (2) | Fieller's interval for `Δ%` | ratio interval correct; `g` and the `− 1` wrong (findings 1, 2) | `fieller_mem_iff`, `fiellerQuad_eq`, `fiellerQ_nonneg`, `printed_center_sub`, `printed_center_ne`, `printed_g_eq` |
| Eq. (3) | `Ȳ/X̄ − μy/μx ≈ (Ȳ − μy)/μx − μy(X̄ − μx)/μx²` | correct; exact form proved | `linearized_ratio_eq_ratioW`, `ratio_sub_eq`, `ratioW_mean` |
| Eq. (4) | Delta-method interval for `Δ%` | correct (variance exact, CLT proved) | `variance_ratioW`, `variance_mean_ratioW`, `ratio_clt`, `pct_change_clt`, `pct_change_sub` |
| §2.2 | Edgeworth CDF `Φ(t) − 6n^{-1/2}κ(t² − 1)φ(t)` | coefficient wrong (finding 3) | not formalized; Python check |
| §2.2 | bias correction `(ȳ s_x²/x̄ − s_xy)/(n x̄)²` | typo for `n x̄²` (finding 4) | `bias_text_eq`, `bias_text_ne_alg`, `ratio_sub_second_order`, `E_second_order_term` |
| Algorithm 1 | `bc`, `pest`, `vest` | `vest` and `|bc|` correct; `pest` adds `bc` where it should subtract it (finding 0); `vest` prints `s_{xt}` for `s_{xy}` (nit) | `vestAlg_eq_ratio_variance`, `E_second_order_term` |
| Eq. (5) | Donner's `Var Ȳ = (σ² + τ²)(1 + (m − 1)ρ)/(K m)` and the two extreme cases | correct (remark: from the implied covariance structure) | `variance_cluster_mean`, `donner_eq`, `donner_sigma_zero`, `donner_tau_zero` |
| §3.2 | `Ȳ = S̄/N̄`, a ratio of iid cluster means | correct | `clusterMean_eq_ratio` |
| Eq. (6) | Delta-method cluster variance | correct (CLT with clusters as the unit) | `cluster_clt`, `variance_ratioW`, `clusterVar_eq_of_const_size` |
| §3.3 | weighted equals unweighted iff homogeneous or equal sizes | "only if" false (finding 7) | `weighted_eq_unweighted_iff`, `weighted_eq_unweighted_counterexample` |
| Eq. (7) | quantile CLT, iid and clustered | not formalized (cited; needs a Bahadur representation) | none |
| §4.2 | outer interval from ranks `L, U` | exact reduction to the count `n Ȳ`, any dependence | `orderStat_le_iff`, `lt_orderStat_iff`, `outerCI_iff`, `outerCI_event_eq` |
| §4.2 | pre-adjustment step 5 `n(p ± zσ)` | nit (finding 6) | not formalized |
| §5.2 | `X̄ₜ = ∑ Xᵢₜ/∑ Iᵢₜ = X̄ₜ/Īₜ` after augmentation | correct | `augmented_mean_eq` |
| §5.2 | `Cov(X̄ₜ, X̄ₜ')` from the linearizations and `Σ` | correct | `cov_ratioW` |
| §5.1 | `Var(X̄ₜ − X̄ₜ₋₁) = Var + Var − 2 Cov` | correct | `variance_sub_eq` |
| Eq. (8) and §5.2 | GLS `θ̂ = (MᵀΣ⁻¹M)⁻¹MᵀΣ⁻¹X̄`, `Var θ̂ = I⁻¹` | correct | `gls_unbiased`, `gls_cov`, `crossover_unbiased`, `crossover_var`, `crossover_equal_var` |

## Findings

### 1. Fieller's interval for the percent change is shifted (minor)

Eq. (2) prints

`(1/(1 − g)) { Ȳ/X̄ − 1 − g s_xy/s_x² ± (t/(√n X̄)) √(…) }`.

Fieller's set for the ratio `ρ = μy/μx` is `{ρ : (Ȳ − ρX̄)² ≤ t²(v₂₂ − 2ρv₁₂ + ρ²v₁₁)}` with
`v = Σ̂/n`. Completing the square (`fiellerQuad_eq`) gives the interval
`c ± h`, `c = (R − g v₁₂/v₁₁)/(1 − g)`, `h = (t/|X̄|)√Q/(1 − g)` (`fieller_mem_iff`), which
matches eq. (2) without the `− 1`. The percent change is `ρ − 1`, so its interval is `c ± h − 1`.
The printed centre is `(c − 1) − g/(1 − g)` (`printed_center_sub`), different whenever `g ≠ 0`
(`printed_center_ne`). The error is `O(1/n)`, so it does not affect the paper's large-sample
comparison, but a reader who implements eq. (2) for small `n` gets an interval shifted down by
about `g`. The Python mirror checks `c ± h` against the roots of the quadratic.

`fieller_mem_iff` needs `g < 1` (otherwise Fieller's set is unbounded or empty) and a positive
semidefinite `v` (which gives `Q ≥ 0`, `fiellerQ_nonneg`). The paper does not state the `g < 1`
condition; it is standard.

### 2. Fieller's `g` carries `n` instead of `1/n` (minor)

The paper defines `g = n s_x² t²_{α/2}(r)/X̄²`. Fieller's `g` is `t² V̂ar(X̄)/X̄² =
t² s_x²/(n X̄²)`. The printed value is `n²` times this (`printed_g_eq`) and tends to infinity,
contradicting the next paragraph's "`g → 0`". Verified by hand and in Lean.

### 3. The Edgeworth coefficient (minor)

The one-term Edgeworth expansion of a standardized mean with skewness `κ` is
`Φ(t) − κ(t² − 1)φ(t)/(6√n)`. The paper prints `6n^{-1/2}κ`. For the mean of `n = 20`
exponentials (`κ = 2`), the correct expansion is closer to the exact Gamma CDF than `Φ` is, and
the printed one is more than ten times further off (`test_edgeworth_coefficient`). Not
formalized. A related remark, which I have not verified: the paper expands only the linearized
`W̄`, but for a ratio the `n^{-1/2}` term also collects the curvature of `y/x`, so even the
corrected display is not the ratio's own Edgeworth expansion. The paper's simulation (Table 1)
shows small differences only, consistent with either reading.

### 4. The bias correction in the text (nit)

The text gives `(Ȳ s_x²/X̄ − s_xy)/(n X̄)²`; Algorithm 1 gives
`Ȳ s_x²/(n X̄³) − s_xy/(n X̄²) = (Ȳ s_x²/X̄ − s_xy)/(n X̄²)`. The exact second-order expansion
`ȳ/x̄ − R = W − W(x̄ − μx)/μx + W(x̄ − μx)²/(μx x̄)` (`ratio_sub_second_order`) has middle term
with mean `(R σx² − σxy)/(n μx²)` for iid pairs (`E_second_order_term`), so Algorithm 1 is the
plug-in estimate and the text has an extra `1/n` (`bias_text_eq`). The third term is
`O_p(n^{-3/2})` but its mean is not bounded without moment conditions on `1/x̄`; I did not
formalize a bias statement for `ȳ/x̄` itself.

### 5–6. Notational slips (nit)

Section 2.1's interval uses the variance where the standard error belongs and `z_α` for
`z_{α/2}`. Section 4.2's step 5 (`L, U = n(p ± z_{α/2}σ)`) drops the `1/√n` of the display above
it, where `σ²/n` is defined as eq. (6)'s variance. Also, eq. (7) writes `X_{⌊np⌋}` for
`X_{(⌊np⌋)}`, and the footnote on the mixed-effect target writes `N_j` for `N_i`. Step 6 of the
post-adjusted interval ("apply [the correction factor] to `X_(L)` and `X_(U)`") means scaling
the distances `X_(L) − X̂`, `X_(U) − X̂`, not the endpoints themselves.

### 7. The mixed-effect target (minor)

The paper says the cluster-weighted mean `∑ Nᵢ μᵢ/∑ Nᵢ` and the double average `∑ μᵢ/K` "will be
the same if and only if either there is no heterogeneity ... or all clusters have the same size".
They are equal exactly when `∑ᵢ (Nᵢ − N̄)(μᵢ − μ̄) = 0` (`weighted_eq_unweighted_iff`), which
neither condition is necessary for. Counterexample: `N = (1, 2, 3)`, `μ = (0, 1, 0)`
(`weighted_eq_unweighted_counterexample`). In expectation over clusters the same holds with
`Cov(N, μ) = 0`. The paper's point, that the mixed-effect estimate is biased for the page-level
mean when size and effect are correlated, is right, and its simulation has that correlation. The
paper's ground truth `E(Ȳ) = 0.667` is `E[Nμ]/E[N] = 5.45/8.1667 = 327/490 ≈ 0.66735`, checked
exactly in the Python mirror.

## What is formalized

- **Ratio and percent change (Section 2).** The exact linearization identity, the exact
  second-order expansion, the variance of `W` and of `W̄ₙ` for iid pairs, `E W̄ₙ = 0`, the
  bias term, Algorithm 1's variance, Fieller's interval for the ratio, and the two Fieller
  errors. Asymptotically, `ratio_ae_tendsto` (strong consistency), `ratio_clt` and
  `pct_change_clt` (√n asymptotic normality with variance `(σy² − 2Rσxy + R²σx²)/μx²`). The proof
  uses Mathlib's `tendstoInDistribution_inv_sqrt_mul_sum_sub` (CLT), `strong_law_ae_real` and
  `TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const` (Slutsky). No Taylor
  remainder is needed because `ȳ/x̄ − R = (μx/x̄) W(x̄, ȳ)` exactly; Causalean's `SmoothTaylor`
  was not required.
- **Clusters (Section 3).** `clusterMean_eq_ratio` and `cluster_clt` are the unit-of-analysis
  argument: the analysis-unit mean is a ratio of randomization-unit means, and the CLT holds with
  the cluster as the iid unit and eq. (6)'s variance. `variance_cluster_mean` is eq. (5) exactly;
  `clusterVar_eq_of_const_size` shows eq. (6) reduces to eq. (5) for equal sizes.
- **Quantiles (Section 4).** The order-statistic and count duality and the exact reduction of the
  outer interval's coverage event to `L ≤ n Ȳ < U`, pointwise in the data, so valid under any
  dependence. This is the step that lets the paper replace `p(1 − p)/n` by eq. (6)'s variance.
- **Missing data (Section 5).** The augmentation identity, the covariance of two linearized ratios
  (`cov_ratioW`), and the GLS formulas, with the cross-over estimator made explicit.

## What is not formalized, and why

- **Eq. (7), the quantile CLT** (iid and clustered). It needs a Bahadur representation or the
  functional Delta method for the empirical quantile, which neither Mathlib, PaperLib nor the
  vendored Causalean supplies. The paper cites van der Vaart (2000) for it. The asymptotic
  coverage of the outer interval follows from the exact reduction (`outerCI_event_eq`) plus a CLT
  for `n Ȳ`; I proved the reduction only.
- **The Edgeworth expansion** (finding 3): no Edgeworth theory in the library.
- **The bias of `Ȳ/X̄` itself**: requires moment bounds on `1/X̄`; only the mean of the
  second-order term is proved.
- **The law of total covariance step** behind eq. (5)'s covariance structure (see Setting).
- **The plug-in variance estimators' consistency** (`s_x², s_xy, s_y²` for the unknown moments)
  and the coverage of the intervals: these follow from the strong law and Slutsky, but I stopped
  at the CLT with known variance.
- **Simulations** (Tables 1–5) and the comparisons with mixed-effect models: empirical, not
  mathematical.
- **Sections 2.1 and 4.2's notational slips** (findings 5–6): nothing to prove.
