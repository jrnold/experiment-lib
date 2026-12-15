# Proof check: Wong, Lewis & Wardrop, "Efficient Computation of Linear Model Treatment Effects in an Experimentation Platform" (arXiv:1910.01305), with Wong, Forsell, Lewis, Mao & Wardrop, "You Only Compress Once" (arXiv:2102.11297)

Lean: `ExperimentLib/Papers/WongLewisWardrop/` (namespace
`ExperimentLib.WongLewisWardrop`). Sorry-free; `#print axioms` on all 36 aliases in
`Paper.lean`, and on all 97 theorems in the folder, shows only `propext`, `Classical.choice`, and
`Quot.sound`. Built by the `ExperimentLib.Papers.WongLewisWardrop.+` glob in
`lakefile.toml`. Python mirror: `tests/test_exact_wong_lewis_wardrop.py` (exact `Fraction` checks
of every identity on small random datasets and of both counterexamples; the logistic
log-likelihood in floating point; 38 tests pass).

This note covers two papers. `Paper.lean` and its metadata index the first one. The results index
keys a paper by its folder, so the second paper has no `Paper.lean` of its own; its results are
listed in the YOCO section below with that paper's section numbers.

| Paper | Files | Source |
|---|---|---|
| Wong, Lewis & Wardrop (2019), 1910.01305 | `TwoSample.lean`, `Counterfactual.lean`, `Multiresponse.lean`, `Paper.lean` | arXiv v2 (13 October 2019, the latest, checked 2026-12-12), `~/data/experiment-lib/papers/1910.01305/src/main.tex` |
| Wong, Forsell, Lewis, Mao & Wardrop (2021), 2102.11297 (YOCO) | `YocoCompression.lean`, `YocoCluster.lean` | arXiv v3 (3 March 2021, the latest), `~/data/experiment-lib/papers/2102.11297/src/main_v2.tex` |

Both are under the arXiv non-exclusive licence (so `formalPapers := .ineligible`). Neither has
numbered theorems. The first has one Claim, four numbered equations (Definitions 1), and
computational identities stated in prose. The second states its identities as displays inside
Sections 4, 5, and 7 and Appendix A.

## Summary

Both papers are correct in substance. Every identity I formalized holds exactly, most of them
with no rank or distributional assumption. I found three errors in printed formulas, all local,
and a proof that covers less than its claim.

Wong, Lewis & Wardrop (2019):

1. **The variance of the ATE in the interaction model has the wrong cross term (minor).**
   Section 3.1 prints `Var(β̂₁) + w̄² Var(β̂₃) + 2 w̄² Cov(β̂₃, β̂₁)`. The cross term is
   `2 w̄ Cov(β̂₁, β̂₃)`. The printed expression can be negative. The paper's own general formula
   `K Cov(β̂) Kᵀ` gives the right answer, so a system built on Definitions 1 is unaffected.
2. **The Claim's proof covers the point estimate only (remark).** The Claim also says that
   inference on `β₁ = 0` "reduces to the two-sample t-test". That is true for Student's pooled
   test with the homoskedastic OLS covariance, and I prove it. With the HC0 covariance of Section
   3.2 the same regression gives an unequal-variance statistic instead.
3. **Eq. (4) is the variance for a fixed `ΔM` (remark).** When `ΔM` contains covariates, as in
   the interaction model, `K Cov(β̂) Kᵀ` is the variance given the covariates.

Wong et al. (2021), YOCO:

4. **The logistic covariance is printed as the Fisher information (minor).** Section 7.3 gives
   `V(β̂) = M̃ᵀ W M̃`. That matrix is the information; the covariance is its inverse. The weight
   is also printed with `s⁻¹` where `s` is meant.
5. **The balanced-panel `(1,2)` block does not conform (nit).** Section 5.3.3 prints
   `(1_Cᵀ M̃₁)(M̃₂ᵀ 1_C)`. The block is `(M̃₁ᵀ 1_C)(1_Tᵀ M̃₂)`.
6. **"Homoskedastic ... covariances are special cases of cluster robust covariances where
   `n = C`" holds for the error structure, not for the estimator (remark).** With one
   observation per cluster the cluster-robust meat is the EHW meat, not `σ̂² MᵀM`.
7. **Section 7.2's `σ̂² = WSS/(n − p)` needs `n`, which is not among the weighted statistics
   (nit).**

Findings 1, 2, 4, 5, and 6 are verified in Lean. Finding 3 is a reading of what the Lean
statement needs (a fixed `K`); I did not compute the extra term. Finding 7 is from reading only.

## Setting as formalized

- **Regression.** Observations `ι`, features `M : Matrix ι κ ℝ`, outcomes `y : ι → ℝ`.
  `olsCoef M y = (MᵀM)⁻¹ Mᵀy` uses Mathlib's total inverse, so statements about it need no rank
  hypothesis; `NormalEq M y β` is `MᵀM β = Mᵀy`. `covHomo` is `RSS/(n − p) · (MᵀM)⁻¹`, `covEHW`
  is the HC0 sandwich, and `meatNW` is the cluster-robust meat. The covariance results hold for
  any coefficient vector `β`, not only the fitted one.
- **Compression.** `IsCompression M grp Mt` says row `i` of `M` is row `grp i` of `Mt`.
  `gsum grp a g` is the sum of `a` over group `g`; `gcount`, `gmean` are the counts and means.
  YOCO groups by distinct feature rows. Nothing needs the rows of `Mt` to be distinct, so any
  grouping with constant features works, including grouping by features and cluster.
- **Two-sample regression.** Treatment is `z : ι → Bool`, and the arms are the two groups of the
  compression `grp = z` with `Mt2 = [[1, 0], [1, 1]]`. `n_T = gcount z true`. Both arms nonempty
  is the hypothesis `0 < gcount z b`.
- **Counterfactual scoring.** `deltaM`, `deltaScore` (the paper's `Δŷ`), `sel g` (the paper's
  `S`), `cateHat`, `ateHat`, and `colMeans ΔM g = Sᵀ ΔM` are stated for any feature index `κ`.
  The two worked models take one covariate: `addM x w = [1 x w]` and `intM x w = [1 x w x·w]`.
  A vector of covariates is covered by the general theorems, not by the two displays.
- **Variance.** `β̂` is a random vector on a finite probability space (Causalean's
  `FiniteDesign`), `covMat D b` is its covariance matrix, and `teVar K Σ = K Σ Kᵀ`. Finite
  support keeps Eq. (4) free of integrability conditions. The paper applies Eq. (4) with an
  estimated covariance; then it is a definition.

## Results: Wong, Lewis & Wardrop (2019)

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| §2.1 Claim | `β̂₁ = Cov(x, y)/Var(x)` is the difference in means | correct; needs both arms nonempty | `slopeOLS_eq_diffMeans`, `olsCoef_twoSample`, `score_diff_twoSample` |
| §2.1 Claim | inference reduces to the two-sample t-test | correct for the pooled test; not proved in the paper (finding 2) | `rss_twoSample`, `covHomo_twoSample`, `tStat_twoSample` |
| §2.2 | OLS consistency under exogeneity | not formalized (asymptotic, cited) | none |
| Eq. (1) | `ΔM = M^Treatment − M^Control` | definition | `deltaM` |
| Eq. (2) | `Δŷ = ΔM β̂` | correct | `deltaScore_eq_sub` |
| Eq. (3) | `ATÊ = n⁻¹ 1ᵀ Δŷ` | correct | `ateHat_eq_colMeans` |
| Eq. (4) | `Var(ATÊ) = K Cov(β̂) Kᵀ` | correct for fixed `ΔM` (finding 3) | `Var_dot`, `Var_ateHat`, `E_dot`, `E_cateHat` |
| §3 | additive model: `ATÊ = β̂₁`, `Var = Var(β̂₁)` | correct | `deltaM_add`, `ateHat_add`, `cateHat_add`, `teVar_add`, `Var_ateHat_add` |
| §3.1 | interaction model: `ΔM = [0 1 0 W]`, `ATÊ = β̂₁ + w̄ β̂₃` | correct | `deltaM_int`, `ateHat_int` |
| §3.1 | variance in the interaction model | cross term wrong (finding 1) | `teVar_int`, `Var_ateHat_int`, `printedVarInt_eq_iff`, `printed_var_counterexample` |
| §3.1 | `CATÊ(g) = Sᵀ Δŷ`, its variance, ATE as the CATE of all users | correct | `cateHat_eq_gavg`, `Var_cateHat`, `ateHat_eq_cateHat_univ`, `cateHat_int`, `Var_cateHat_int` |
| §3.2 | HC-robust covariances change the variance, not the estimate | correct; worked for the two-sample regression | `covEHW_twoSample` |
| §3.3 | clustered covariances change only `Cov(β̂)` | not formalized here; see YOCO §5.3 | none |
| §5.1 | multiresponse regression | correct | `olsCoefMulti_col`, `residMulti_col`, `covHomo_col` |
| §5.2 | sparse `MᵀM` costs `(n·s)p²` | not formalized (cost model) | none |
| §5.3 | compress to `n`, `∑y`, `∑y²` per distinct row | correct (cites YOCO) | `normalEq_iff_wNormalEq`, `olsCoef_eq_wlsCoef`, `covHomo_compress`, `covEHW_compress`, `olsCoefMulti_compress` |
| §5.4 | aggregate from the column means of `ΔM` | correct, for any `ΔM` | `cateHat_eq_colMeans`, `colMeans_apply`, `colMeans_add`, `colMeans_int` |
| §5.5 | sorting costs `O(n log n + n)` against `O(nG)` | not formalized (remark) | none |

## Findings: Wong, Lewis & Wardrop (2019)

### 1. The interaction-model variance (minor)

Section 3.1: "The `ATÊ` and its variance are now
`Var(ATÊ) = Var(β̂₁) + (n⁻¹∑wᵢ)² Var(β̂₃) + 2 (n⁻¹∑wᵢ)² Cov(β̂₃, β̂₁)`." The estimate is
`β̂₁ + w̄ β̂₃` (`ateHat_int`), so the variance is
`Var(β̂₁) + w̄² Var(β̂₃) + 2 w̄ Cov(β̂₁, β̂₃)` (`Var_ateHat_int`, and `teVar_int` for the
quadratic form). The printed cross term has `w̄²` where `w̄` belongs.

The two expressions agree exactly when `w̄ = 0`, `w̄ = 1`, or the covariance is zero
(`printedVarInt_eq_iff`). Otherwise the printed one is wrong in either direction, and it can be
negative: on a fair coin with `β̂₁ = ±1`, `β̂₃ = −β̂₁`, and `w̄ = 2`, the estimate `−β̂₁` has
variance `1` and the printed expression is `1 + 4 − 8 = −3` (`printed_var_counterexample`). On
random fitted interaction models the printed value differs from `K Σ̂ Kᵀ` for every group tried
(`test_interaction_model`).

Severity minor. It is a transposed exponent in an illustrative display. The paper's recommended
computation is `K Cov(β̂) Kᵀ` with `K = [0 1 0 w̄]`, which is right, and the text goes on to
say that the general form spares developers from combining coefficients and covariances by
hand. The sentence also
announces "the `ATÊ` and its variance" and displays only the variance; the estimate follows a few
lines later. Verified in Lean and Python.

### 2. What the Claim's proof covers (remark)

The Claim has three parts: `ATE = β₁` in the model `y = α + Xβ₁ + ε`, the OLS slope is the
difference in means, and "inference on the hypothesis `H₀: β₁ = 0` reduces to the two-sample
t-test". The proof establishes the second part, and its algebra is right
(`slopeOLS_eq_diffMeans` follows the paper's own route through `Cov(x, y)/Var(x)`). It needs
`n_T, n_C > 0`, which the paper leaves implicit. The first part needs `E[ε | X] = 0`, which
randomization supplies; "mean-zero random error" alone is not enough.

The third part is asserted without proof. I prove it for the homoskedastic OLS covariance: the
fitted values are the arm means, so the residual sum of squares is the within-arm sum of squares
(`rss_twoSample`), the `(1,1)` entry of `σ̂²(MᵀM)⁻¹` is `s_p²(1/n_T + 1/n_C)` with
`s_p² = (SS_T + SS_C)/(n − 2)` (`covHomo_twoSample`), and the t-statistics coincide
(`tStat_twoSample`). This is Student's equal-variance test on `n − 2` degrees of freedom.

Welch's unequal-variance test is the other common two-sample t-test, and the Claim does not say
which is meant. The regression reproduces an unequal-variance statistic only with a robust covariance: with HC0 the
variance of `β̂₁` is `SS_T/n_T² + SS_C/n_C²` (`covEHW_twoSample`), which is Welch's
`s_T²/n_T + s_C²/n_C` with divisors `n_g` in place of `n_g − 1`. The Python test checks that the
HC2 variant gives Welch's variance exactly (`test_claim_two_sample`); that fact is standard and is
not in Lean. Welch's degrees of freedom are a separate approximation that the regression does not
supply.

### 3. Eq. (4) holds for a fixed `ΔM` (remark)

`Var(K β̂) = K Cov(β̂) Kᵀ` is exact when `K` is not random (`Var_dot`). In the additive model
`K = [0 1 0]` is a constant. In the interaction model `K = [0 1 0 w̄]` contains the sample mean of
the covariate, so the formula is the variance given the covariates, the variance of the estimate
of the sample average effect `β₁ + w̄ β₃`. As an estimate of `β₁ + E[W] β₃` it omits the
variability of `w̄`. The paper does not say which estimand it has in mind. I did not formalize
the unconditional variance.

### Smaller points

- Section 2.2: "`X` is randomized so it is uncorrelated with all possible variables" is true of
  pre-treatment variables. A covariate measured after assignment can be correlated with `X`. The
  displayed exogeneity condition `E[Wᵢᵀε | W₁, W₂, …] = 0` is also loosely written.
- Section 3.1 writes `CATÊ(g) = Sᵀ Δy` for `Sᵀ Δŷ`.
- Section 3.3 writes `ATÊ = n⁻¹ ∑ᵢ ∑ₜ (…)` for panel data. With `n` the number of users this is a
  sum over periods, not a mean. It agrees with the general form if `n` is the number of rows.
- Section 5.4 says the shortcut applies "for 0-1 treatment variables". `cateHat_eq_colMeans`
  holds for any `ΔM`. What the binary case adds is that the column means of `ΔM` are known
  without building `ΔM`.
- Section 5.5 compares `O(n log n + n)` with `O(nG)`. A single hashing pass groups the rows in
  `O(n)`, so sorting is one good choice, not the only one. Not formalized.

## Results: Wong et al. (2021), YOCO

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| §4, Eq. (1) | WLS of group means with weights `ñ` gives the OLS coefficients | correct, with no rank condition | `sum_mul_comp`, `moment_compress`, `normalEq_iff_wNormalEq`, `olsCoef_eq_wlsCoef`, `normalEq_olsCoef` |
| §4 | the covariance from WLS on group means is not the OLS covariance | correct (example) | Python `test_yoco_group_regression_variance_is_lossy` |
| §5 | bread: `MᵀM = M̃ᵀ diag(ñ) M̃` | correct | `gram_compress`, `bread_compress` |
| §5.1 | `RSS = ∑_g (ŷ_g² ñ_g − 2 ŷ_g ỹ'_g + ỹ''_g)`, homoskedastic covariance | correct, for any `β` | `gsum_wsq_resid`, `rss_compress`, `card_eq_sum_count`, `covHomo_compress` |
| §5.2 | EHW meat `Mᵀ diag(e²) M = M̃ᵀ diag(ẽ'') M̃` | correct, for any `β` | `meatEHW_compress`, `covEHW_compress` |
| §5.3 | cluster-robust meat `= ∑_c M_cᵀ e_c e_cᵀ M_c` | correct | `meatNW_eq_score`, `clusterScore_apply`, `meatNW_apply` |
| §5.3 | homoskedastic and EHW are the case `n = C` | EHW only (finding 6) | `meatNW_id` |
| §5.3.1 | within-cluster compression with `ẽ' = ỹ' − ñ ⊙ M̃β̂` | correct | `gsum_resid`, `clusterScore_within_compress`, `meatNW_within_compress` |
| §5.3.2 | between-cluster compression with sums of outer products | correct | `meatNW_between_group` |
| §5.3.3 | `Π`, `β̂`, and the meat from `K¹_c`, `K²_c` | correct | `sum_K1`, `sum_K2`, `K2_sub_K1`, `meatNW_static` |
| §5.3.3 | blocks of `K¹_c`, `K¹_c β̂`, `K²_c` with static features | top blocks correct; lower blocks read, not formalized | `K1_inl_inl`, `K1_inl_inr`, `fitted_static`, `K1_mulVec_inl`, `K2_inl` |
| §5.3.3 | balanced panel `∑_c K¹_c` | `(1,2)` block misprinted (finding 5) | `panel_gram_inl_inr`, `panel_gram_inr_inr`, `kron_gram` |
| App. A | Kronecker reductions | items on `M₃ᵀM₃` and `M₃ᵀ diag(y) W_C` proved; the `Matrix`/`Vec` reshapes read only | `kron_gram`, `kron_score` |
| §6 | binning keeps the treatment-effect estimator consistent | not formalized (asymptotic, informal) | none |
| §7.1 | several outcomes | correct | `olsCoefMulti_compress` |
| §7.2 | weighted statistics: coefficients, `WSS`, EHW meat with `w²` | correct (finding 7 on `σ̂²`) | `wGram_compress`, `wlsCoef_compress`, `wss_compress`, `meatEHWw_compress` |
| §7.3 | logistic log-likelihood from `(ỹ', ñ)` | correct, for any real `y` | `logLikelihood_compress` |
| §7.3 | logistic covariance | printed formula is the information (finding 4) | `logitInfo_compress`, `logit_printed_counterexample` |

## Findings: Wong et al. (2021), YOCO

### 4. The logistic covariance (minor)

Section 7.3: "The covariance matrix of the logistic regression parameters is
`V(β̂) = M̃ᵀ W^LR M̃`, where `W^LR` is a diagonal matrix with g-th diagonal entry equal to
`s⁻¹(m̃_gᵀβ)(1 − s⁻¹(m̃_gᵀβ)) ñ_g`." Two slips.

- `M̃ᵀ W M̃` with `W_gg = s_g(1 − s_g) ñ_g` is the Fisher information, and the covariance estimate
  is its inverse. `logitInfo_compress` proves that the full-data information
  `∑ᵢ sᵢ(1 − sᵢ) mᵢmᵢᵀ` equals this compressed matrix, so the compression claim itself is right.
  `logit_printed_counterexample` is the smallest case: intercept only, eight observations,
  `β = 0`. The printed matrix is `2`; the variance of the fitted logit is `1/2`.
- `s⁻¹` has no reading that works. The inverse function of `s` is the logit, which is undefined
  at a linear predictor outside `(0, 1)`. The reciprocal `1/s` exceeds one, so `1 − 1/s` is
  negative. The weight is `s(1 − s)`.

Severity minor: a reader who codes the display gets standard errors that grow with the sample
size. Verified in Lean (information identity and the counterexample) and Python. The `s⁻¹` reading is argued in prose only: the Lean `logitPrintedCov` already uses `s`, so the counterexample shows only that the information is not the covariance.

### 5. The balanced-panel `(1,2)` block (nit)

Section 5.3.3 gives the `(1,2)` block of `∑_c K¹_c` as `(1_Cᵀ M̃₁)(M̃₂ᵀ 1_C)`. `M̃₂` has `T`
rows, so `M̃₂ᵀ 1_C` needs `T = C`, and the product of a `1 × p₁` row and a `p₂ × 1` column is not
a `p₁ × p₂` block. The block is the outer product `(M̃₁ᵀ 1_C)(1_Tᵀ M̃₂)`
(`panel_gram_inl_inr`); the transposes and the subscript of the second ones vector are
misplaced. The `(2,2)` block `C · M̃₂ᵀM̃₂` and the `(3,3)` block
`(M̃₁ᵀM̃₁) ⊗ (M̃₂ᵀM̃₂)` are right (`panel_gram_inr_inr`, `kron_gram`). I checked the `(1,3)` and
`(2,3)` blocks by hand and found them correct up to the paper's stacking conventions; they are
not in Lean. Verified in Lean and Python for the three blocks named.

### 6. `n = C` gives EHW, not the homoskedastic estimate (remark)

"Homoskedastic and heteroskedasticity-consistent covariances are special cases of cluster robust
covariances where `n = C`." As a statement about `Ω` it is right: a diagonal matrix is block
diagonal with blocks of size one. As a statement about estimators it holds for EHW only. With
one observation per cluster the cluster-robust meat is `Mᵀ diag(e²) M` (`meatNW_id`), which
differs from `σ̂² MᵀM` in general (`test_yoco_cluster_within`).

### 7. Section 7.2's degrees of freedom (nit)

With weights the paper stores `∑ w y`, `∑ w y²`, and `∑ w` per group and sets
`σ̂² = WSS/(n − p)`. The number of observations `n` is not recoverable from those three
statistics unless the counts `ñ` are also kept. The next sentence, "With the exception when `w`
are frequency weights, `σ̂²` should be `WSS/(∑ wᵢ − p)`", reads as the opposite of what is meant
(frequency weights are the case where the divisor is `∑ wᵢ − p`). `wss_compress` proves the
`WSS` identity; the divisor is a convention and is not formalized. From reading only.

### Smaller points

- Section 5.3.3 writes `Π = ([K¹_c] I_{pC×p})⁻¹`; the multiplier is `1_C ⊗ I_p`. The third term of
  the expanded meat drops the brackets and the subscript, `(K¹β̂ [K²_c]ᵀ)ᵀ`.
- Section 5.3.2's efficiency condition `G¹ ≤ C/(T + 2)` follows from counting
  `G¹T + G¹(T² + T) ≤ CT`. Checked by hand.
- The identities for `RSS`, the EHW meat, and the cluster meats hold for every `β`, so they also
  serve for restricted or iterated fits. The paper states them at `β̂`.

## Not formalized

- **Asymptotics.** Consistency of OLS (1910.01305 §2.2) and consistency after binning
  (2102.11297 §6). Both are cited or argued informally, and neither is a new result.
- **Cost models.** Sparse operation counts, sorting costs, compression rates, and benchmarks.
- **Reshaping identities.** The lower blocks of `[K¹_c β̂]` and the `Matrix(·)`/`Vec(·)` forms in
  YOCO §5.3.3 and Appendix A items 2 and 3. They restate `K¹_c β̂` and `K²_c`, whose defining
  identities (`K2_sub_K1`, `meatNW_static`) are proved; the reshaped forms would need a fixed
  vectorization convention that the paper does not pin down.
- **The unconditional variance** of the interaction-model ATE (finding 3).
- **Welch's test.** The HC2 equivalence and the Welch-Satterthwaite degrees of freedom.
