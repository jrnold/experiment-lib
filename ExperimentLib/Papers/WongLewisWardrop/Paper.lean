/-
Index of Wong, Lewis & Wardrop, "Efficient Computation of Linear Model Treatment Effects in an
Experimentation Platform" (arXiv:1910.01305v2), by the paper's numbering. The paper has no
numbered theorems. Its mathematical content is the Claim of Section 2.1, the four numbered
equations of Definitions 1, the worked models of Sections 3 and 3.1, and the computational
identities of Sections 5.1, 5.3 and 5.4. The verdicts are explained in
`docs/notes/wong-lewis-wardrop-proof-check.md`.

Section 5.3 cites an unpublished 2019 paper by Wong and Wardrop. Its successor is Wong, Forsell,
Lewis, Mao & Wardrop, "You Only Compress Once" (arXiv:2102.11297v3), whose identities are in
`YocoCompression.lean` and `YocoCluster.lean` in this folder; the ones Section 5.3 relies on are
indexed here under the Section 5.3 label, and the note lists the rest with that paper's own
section numbers.

Not formalized: the consistency statement of Section 2.2 (asymptotic, cited), the sparse
operation count of Section 5.2, the sorting cost of Section 5.5, the checklists and the
benchmarks.
-/
module

public import ExperimentLib.Papers.WongLewisWardrop.TwoSample
public import ExperimentLib.Papers.WongLewisWardrop.Population
public import ExperimentLib.Papers.WongLewisWardrop.Counterfactual
public import ExperimentLib.Papers.WongLewisWardrop.Multiresponse
public import ExperimentLib.Papers.WongLewisWardrop.YocoCluster
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace WongLewisWardrop
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Efficient Computation of Linear Model Treatment Effects in an Experimentation Platform"
  authors := ["Jeffrey Wong", "Randall Lewis", "Matthew Wardrop"]
  arxiv := "1910.01305"
  arxivVersion := 2
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := ["JRN-684"]
  note := "docs/notes/wong-lewis-wardrop-proof-check.md"
  folders := ["ExperimentLib/Papers/WongLewisWardrop"]
  source := .latex
  review := .rederivation

/-! ### §2.1: simple OLS and the two-sample t-test -/

/-- §2.1 Claim, the part the paper proves: with a binary regressor and both arms nonempty, the
slope `Cov(x, y)/Var(x)` is the difference in means. -/
@[paper_result "Section 2.1, Claim" (verdict := asStated) (severity := remark)]
alias claim_slope := slopeOLS_eq_diffMeans
/-- §2.1 Claim in matrix form: `(MᵀM)⁻¹Mᵀy = (ȳ_C, ȳ_T − ȳ_C)` for `M = [1 x]`. -/
@[paper_result "Section 2.1, Claim" (verdict := asStated) (severity := remark)]
alias claim_coef := olsCoef_twoSample
/-- §2.1 Claim: `ATE = E[y | X = 1] − E[y | X = 0] = β₁` in `y = α + Xβ₁ + ε`, reading the paper's
"mean-zero random error" as `E[ε | X] = 0`, which randomization supplies. -/
@[paper_result "Section 2.1, Claim" (verdict := asStated) (severity := remark)]
alias claim_ate := ate_simple
/-- §2.1 Claim: the difference of the two model scores, `(1, 1)β − (1, 0)β`, is `β₁`. -/
@[paper_result "Section 2.1, Claim" (verdict := asStated) (severity := remark)]
alias claim_score := score_diff_twoSample
/-- §2.1 Claim: the residual sum of squares is the within-arm sum of squares. -/
@[paper_result "Section 2.1, Claim" (verdict := asStated) (severity := remark)]
alias claim_rss := rss_twoSample
/-- §2.1 Claim, the inference part, which the paper asserts without proof: the homoskedastic
variance of `β̂₁` is `s_p²(1/n_T + 1/n_C)` with the pooled variance on `n − 2` degrees of
freedom. -/
@[paper_result "Section 2.1, Claim" (verdict := asStated) (severity := remark)]
alias claim_se := covHomo_twoSample
/-- §2.1 Claim: the OLS t-statistic with the homoskedastic covariance equals Student's pooled
two-sample t-statistic. -/
@[paper_result "Section 2.1, Claim" (verdict := asStated) (severity := remark)]
alias claim_tstat := tStat_twoSample

/-- OLS consistency under exogeneity and full rank is asymptotic and cited from Wooldridge.
Randomization makes `X` uncorrelated with pre-treatment variables only, not with "all possible
variables". -/
paper_not_formalized "Section 2.2, consistency" (severity := remark) (scope := noClaim)

/-! ### Definitions 1: the four fundamental equations -/

/-- Eq. (1): `ΔM = M^Treatment − M^Control`. -/
@[paper_result "Equation (1)" (verdict := asStated) (scope := definition)]
alias eq_1 := deltaM
/-- Eq. (2): `Δŷ = ΔM β̂` is the difference of the two counterfactual scores. -/
@[paper_result "Equation (2)" (verdict := asStated) (scope := definition)]
alias eq_2 := deltaScore_eq_sub
/-- Eq. (3): `ATÊ = n⁻¹ 1ᵀ Δŷ = K β̂` with `K = n⁻¹ 1ᵀ ΔM`. -/
@[paper_result "Equation (3)" (verdict := asStated) (scope := definition)]
alias eq_3 := ateHat_eq_colMeans
/-- Eq. (4): `Var(K β̂) = K Cov(β̂) Kᵀ`, exactly, for a fixed `K` and the true covariance of a
random coefficient vector with finite second moments. -/
@[paper_result "Equation (4)" (verdict := asStated) (severity := remark)]
alias eq_4_dot := Var_dot
/-- Eq. (4): `Var(ATÊ) = K Cov(β̂) Kᵀ` for a fixed `ΔM`. When `ΔM` contains covariates this is
the variance given the covariates. -/
@[paper_result "Equation (4)" (verdict := asStated) (severity := remark)]
alias eq_4 := Var_ateHat

/-! ### §3: the additive model -/

/-- §3: in `y = α + Xβ₁ + Wβ₂ + ε`, `E[y | X = b] = α + b β₁ + E[W] β₂`, the two terms of the
paper's display, when `E[ε | X] = 0` and `W` is independent of `X`. -/
@[paper_result "Section 3, additive model" (verdict := asStated)]
alias sec_3_arm := armMean_add
/-- §3: `ATE = β₁` in the additive model, under the same conditions. -/
@[paper_result "Section 3, additive model" (verdict := asStated)]
alias sec_3_pop := ate_add
/-- §3: in `y = α + Xβ₁ + Wβ₂`, with a block `W` of covariates, the estimate is `ATÊ = β̂₁`. -/
@[paper_result "Section 3, additive model" (verdict := asStated)]
alias sec_3_ate := ateHat_add
/-- §3: in the additive model `Var(ATÊ) = Var(β̂₁)`. -/
@[paper_result "Section 3, additive model" (verdict := asStated)]
alias sec_3_var := Var_ateHat_add

/-! ### §3.1: interactions and conditional effects -/

/-- §3.1: `M^Treatment = [1 1 W W]`, `M^Control = [1 0 W 0]`, `ΔM = [0 1 0 W]`. -/
@[paper_result "Section 3.1, interaction model estimate" (verdict := asStated)]
alias sec_3_1_deltaM := deltaM_int
/-- §3.1: `ATÊ = β̂₁ + (n⁻¹∑wᵢ) β̂₃`, summed over the covariates when `W` is a block. -/
@[paper_result "Section 3.1, interaction model estimate" (verdict := asStated)]
alias sec_3_1_ate := ateHat_int

/-- §3.1 variance, corrected: `Var(ATÊ) = Var(β̂₁) + w̄² Var(β̂₃) + 2 w̄ Cov(β̂₁, β̂₃)`, with one
covariate as displayed. The paper prints the cross term as `2 w̄² Cov(β̂₁, β̂₃)`. -/
@[paper_result "Section 3.1, interaction model variance" (verdict := corrected)
  (severity := minor)]
alias sec_3_1_var := Var_ateHat_int
/-- §3.1 variance, corrected: `[0 1 0 m] Σ [0 1 0 m]ᵀ = Σ₁₁ + m² Σ₃₃ + 2 m Σ₁₃`. -/
@[paper_result "Section 3.1, interaction model variance" (verdict := corrected)
  (severity := minor)]
alias sec_3_1_var_quad := teVar_int
/-- §3.1 variance: the printed expression equals `K Σ Kᵀ` iff `w̄ = 0`, `w̄ = 1` or
`Cov(β̂₁, β̂₃) = 0`. -/
@[paper_result "Section 3.1, interaction model variance" (verdict := corrected)
  (severity := minor)]
alias sec_3_1_var_iff := printedVarInt_eq_iff
/-- §3.1 variance: with `β̂₃ = −β̂₁` and `w̄ = 2` the variance is `1` and the printed expression
is `−3`. -/
@[paper_result "Section 3.1, interaction model variance" (verdict := corrected)
  (severity := minor)]
alias sec_3_1_var_counterexample := printed_var_counterexample

/-- §3.1: `CATÊ(g) = Sᵀ Δŷ` is the mean of `Δŷ` over the users in `g`. -/
@[paper_result "Section 3.1, CATE" (verdict := asStated)]
alias sec_3_1_cate := cateHat_eq_gavg
/-- §3.1: `Var(CATÊ(g)) = (Sᵀ ΔM) Cov(β̂) (Sᵀ ΔM)ᵀ` for a fixed `ΔM`. -/
@[paper_result "Section 3.1, CATE" (verdict := asStated)]
alias sec_3_1_cate_var := Var_cateHat
/-- §3.1: the ATE is the CATE computed over all users. -/
@[paper_result "Section 3.1, CATE" (verdict := asStated)]
alias sec_3_1_ate_is_cate := ateHat_eq_cateHat_univ
/-- In the interaction model `CATÊ(g) = β̂₁ + W̄_g β̂₃`. §3.1 does not print this; it follows from
the column means printed in §5.4. -/
@[paper_result "Section 3.1, CATE" (verdict := asStated)]
alias sec_3_1_cate_int := cateHat_int
/-- In the interaction model with a block `W` of covariates,
`Var(CATÊ(g)) = Var(β̂₁) + W̄_g Cov(β̂₃) W̄_gᵀ + 2 W̄_g Cov(β̂₃, β̂₁)`. The paper does not print
this. -/
@[paper_result "Section 3.1, CATE" (verdict := asStated)]
alias sec_3_1_cate_int_var := Var_cateHat_int

/-! ### §3.2–3.3: covariance types -/

/-- §3.2, "HC-robust covariances do change `Cov(β̂)`", and not the point estimates: six units with
the one estimate `β̂₁ = 1`, homoskedastic variance `3/8`, and HC0 variance `1/2`. -/
@[paper_result "Section 3.2, HC-robust covariance" (verdict := asStated) (severity := remark)]
alias sec_3_2_change := hc_changes_covariance
/-- §3.2 applied to the two-sample regression: the HC0 variance of `β̂₁` is
`SS_T/n_T² + SS_C/n_C²`. -/
@[paper_result "Section 3.2, HC-robust covariance" (verdict := asStated) (severity := remark)]
alias sec_3_2_hc0 := covEHW_twoSample

/-- The section states a panel regression with user fixed effects, says that its ATE is still the
average difference of counterfactual scores, and that clustered covariances change only `Cov(β̂)`.
If treatment is constant within user, `X` is a combination of the user dummies, so `β₁` and the
ATE are not identified; they need treatment that varies within user. The cluster-robust meat and
its compressed forms are in `YocoCluster.lean`. -/
paper_not_formalized "Section 3.3, clustered covariance" (severity := remark)

/-! ### §5: computation -/

/-- §5.1: column `j` of `(MᵀM)⁻¹(MᵀY)` is the OLS coefficient vector of outcome `j`. -/
@[paper_result "Section 5.1, multiresponse regression" (verdict := asStated)]
alias sec_5_1_coef := olsCoefMulti_col
/-- §5.1: the residual matrix `Y − Mβ̂`, column by column. -/
@[paper_result "Section 5.1, multiresponse regression" (verdict := asStated)]
alias sec_5_1_resid := residMulti_col
/-- §5.1: every outcome's homoskedastic covariance uses the one matrix `(MᵀM)⁻¹`. -/
@[paper_result "Section 5.1, multiresponse regression" (verdict := asStated)]
alias sec_5_1_cov := covHomo_col

/-- The operation count `(n·s)p²` for a sparse `MᵀM` is a cost model, not a theorem. -/
paper_not_formalized "Section 5.2, sparse data structures" (scope := imprecise)

/-- §5.3: OLS on the full data and weighted least squares of the group means on the distinct
feature rows, with the counts as weights, have the same normal equations. -/
@[paper_result "Section 5.3, compression to sufficient statistics" (verdict := asStated)]
alias sec_5_3_normal := normalEq_iff_wNormalEq
/-- §5.3: the coefficient formulas agree. When `MᵀM` is invertible they are the OLS estimate; when
it is singular both formulas return `0`, because Mathlib's inverse does. -/
@[paper_result "Section 5.3, compression to sufficient statistics" (verdict := asStated)]
alias sec_5_3_coef := olsCoef_eq_wlsCoef
/-- §5.3: the homoskedastic covariance from the counts, `∑y` and `∑y²` of each group. -/
@[paper_result "Section 5.3, compression to sufficient statistics" (verdict := asStated)]
alias sec_5_3_homo := covHomo_compress
/-- §5.3: the heteroskedasticity-robust (EHW) covariance from the same statistics. -/
@[paper_result "Section 5.3, compression to sufficient statistics" (verdict := asStated)]
alias sec_5_3_ehw := covEHW_compress
/-- §5.3 with several outcomes: `(M̃ᵀ diag(ñ) M̃)⁻¹ M̃ᵀ Ỹ'`. -/
@[paper_result "Section 5.3, compression to sufficient statistics" (verdict := asStated)]
alias sec_5_3_multi := olsCoefMulti_compress

/-- §5.4: `CATÊ(g) = (Sᵀ ΔM) β̂`, so the effect needs the column means of `ΔM` over `g` and
not the vector `Δŷ`. It holds for any `ΔM`, not only 0-1 treatments. -/
@[paper_result "Section 5.4, aggregating without materializing" (verdict := asStated)]
alias sec_5_4 := cateHat_eq_colMeans
/-- §5.4: in the additive model, with a block `W` of covariates, the column means of `ΔM` are
`[0 1 0]`. -/
@[paper_result "Section 5.4, aggregating without materializing" (verdict := asStated)]
alias sec_5_4_add := colMeans_add
/-- §5.4: in the interaction model, with a block `W`, the column means of `ΔM_g` are
`[0 1 0 W̄_g]`. -/
@[paper_result "Section 5.4, aggregating without materializing" (verdict := asStated)]
alias sec_5_4_int := colMeans_int

/-- The costs `O(n log n + n)` with sorting and `O(nG)` without are operation counts for one
implementation; a single hashing pass also groups the rows in `O(n)`. -/
paper_not_formalized "Section 5.5, sorting" (severity := remark) (scope := imprecise)

end Paper
end WongLewisWardrop
end ExperimentLib
