/-
Index of Wong, Lewis & Wardrop, "Efficient Computation of Linear Model Treatment Effects in an
Experimentation Platform" (arXiv:1910.01305v2), by the paper's numbering. The paper has no
numbered theorems. Its mathematical content is the Claim of Section 2.1, the four numbered
equations of Definitions 1, the worked models of Sections 3 and 3.1, and the computational
identities of Sections 5.1, 5.3 and 5.4. The verdicts are explained in
`docs/notes/wong-lewis-wardrop-proof-check.md`.

Section 5.3 cites the compression method of Wong, Forsell, Lewis, Mao & Wardrop, "You Only
Compress Once" (arXiv:2102.11297v3). That paper's identities are formalized in
`YocoCompression.lean` and `YocoCluster.lean` in this folder; the ones Section 5.3 relies on are
indexed here under the Section 5.3 label, and the note lists the rest with that paper's own
section numbers.

Not formalized: the consistency statement of Section 2.2 (asymptotic, cited), the sparse
operation count of Section 5.2, the sorting cost of Section 5.5, the checklists and the
benchmarks.
-/
module

public import ExperimentLib.Papers.WongLewisWardrop.TwoSample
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

/-! ### §2.1: simple OLS and the two-sample t-test -/

/-- §2.1 Claim, the part the paper proves: with a binary regressor and both arms nonempty, the
slope `Cov(x, y)/Var(x)` is the difference in means. -/
@[paper_result "Section 2.1, Claim" (verdict := asStated) (severity := remark)]
alias claim_slope := slopeOLS_eq_diffMeans
/-- §2.1 Claim in matrix form: `(MᵀM)⁻¹Mᵀy = (ȳ_C, ȳ_T − ȳ_C)` for `M = [1 x]`. -/
@[paper_result "Section 2.1, Claim" (verdict := asStated) (severity := remark)]
alias claim_coef := olsCoef_twoSample
/-- §2.1 Claim: the difference of the two counterfactual scores is `β₁`. -/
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
/-- §2.1 Claim: the OLS t-statistic is Student's pooled two-sample t-statistic. The equivalence
is with the equal-variance test, not Welch's. -/
@[paper_result "Section 2.1, Claim" (verdict := asStated) (severity := remark)]
alias claim_tstat := tStat_twoSample

/-- OLS consistency under exogeneity and full rank is asymptotic and cited from Wooldridge.
Randomization makes `X` uncorrelated with pre-treatment variables only, not with "all possible
variables". -/
paper_not_formalized "Section 2.2, consistency" (severity := remark)

/-! ### Definitions 1: the four fundamental equations -/

/-- Eq. (1): `ΔM = M^Treatment − M^Control`. -/
@[paper_result "Equation (1)" (verdict := asStated)]
alias eq_1 := deltaM
/-- Eq. (2): `Δŷ = ΔM β̂` is the difference of the two counterfactual scores. -/
@[paper_result "Equation (2)" (verdict := asStated)]
alias eq_2 := deltaScore_eq_sub
/-- Eq. (3): `ATÊ = n⁻¹ 1ᵀ Δŷ = K β̂` with `K = n⁻¹ 1ᵀ ΔM`. -/
@[paper_result "Equation (3)" (verdict := asStated)]
alias eq_3 := ateHat_eq_colMeans
/-- Eq. (4): `Var(K β̂) = K Cov(β̂) Kᵀ`, exactly, for a fixed `K` and the true covariance of a
random coefficient vector. -/
@[paper_result "Equation (4)" (verdict := asStated) (severity := remark)]
alias eq_4_dot := Var_dot
/-- Eq. (4): `Var(ATÊ) = K Cov(β̂) Kᵀ` for a fixed `ΔM`. When `ΔM` contains covariates this is
the variance given the covariates. -/
@[paper_result "Equation (4)" (verdict := asStated) (severity := remark)]
alias eq_4 := Var_ateHat

/-! ### §3: the additive model -/

/-- §3: in `y = α + Xβ₁ + Wβ₂` the estimate is `ATÊ = β̂₁`. -/
@[paper_result "Section 3, additive model" (verdict := asStated)]
alias sec_3_ate := ateHat_add
/-- §3: in the additive model `Var(ATÊ) = Var(β̂₁)`. -/
@[paper_result "Section 3, additive model" (verdict := asStated)]
alias sec_3_var := Var_ateHat_add

/-! ### §3.1: interactions and conditional effects -/

/-- §3.1: `M^Treatment = [1 1 W W]`, `M^Control = [1 0 W 0]`, `ΔM = [0 1 0 W]`. -/
@[paper_result "Section 3.1, interaction model estimate" (verdict := asStated)]
alias sec_3_1_deltaM := deltaM_int
/-- §3.1: `ATÊ = β̂₁ + (n⁻¹∑wᵢ) β̂₃`. -/
@[paper_result "Section 3.1, interaction model estimate" (verdict := asStated)]
alias sec_3_1_ate := ateHat_int

/-- §3.1 variance, corrected: `Var(ATÊ) = Var(β̂₁) + w̄² Var(β̂₃) + 2 w̄ Cov(β̂₁, β̂₃)`. The
paper prints the cross term as `2 w̄² Cov(β̂₃, β̂₁)`. -/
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
/-- §3.1: in the interaction model `CATÊ(g) = β̂₁ + W̄_g β̂₃`. -/
@[paper_result "Section 3.1, CATE" (verdict := asStated)]
alias sec_3_1_cate_int := cateHat_int
/-- §3.1: in the interaction model
`Var(CATÊ(g)) = Var(β̂₁) + W̄_g² Var(β̂₃) + 2 W̄_g Cov(β̂₁, β̂₃)`. -/
@[paper_result "Section 3.1, CATE" (verdict := asStated)]
alias sec_3_1_cate_int_var := Var_cateHat_int

/-! ### §3.2–3.3: covariance types -/

/-- §3.2, "HC-robust covariances do change `Cov(β̂)`": in the two-sample regression the HC0
variance of `β̂₁` is `SS_T/n_T² + SS_C/n_C²`, against the pooled `s_p²(1/n_T + 1/n_C)`. -/
@[paper_result "Section 3.2, HC-robust covariance" (verdict := asStated) (severity := remark)]
alias sec_3_2_hc0 := covEHW_twoSample

/-- The section says only that clustered covariances change `Cov(β̂)` and nothing else. The
cluster-robust meat and its compressed forms are in `YocoCluster.lean`. -/
paper_not_formalized "Section 3.3, clustered covariance"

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
paper_not_formalized "Section 5.2, sparse data structures"

/-- §5.3: OLS on the full data and weighted least squares of the group means on the distinct
feature rows, with the counts as weights, have the same normal equations. -/
@[paper_result "Section 5.3, compression to sufficient statistics" (verdict := asStated)]
alias sec_5_3_normal := normalEq_iff_wNormalEq
/-- §5.3: the coefficient formulas agree, with no rank condition. -/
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
/-- §5.4: in the additive model the column means of `ΔM` are `[0 1 0]`. -/
@[paper_result "Section 5.4, aggregating without materializing" (verdict := asStated)]
alias sec_5_4_add := colMeans_add
/-- §5.4: in the interaction model the column means of `ΔM_g` are `[0 1 0 W̄_g]`. -/
@[paper_result "Section 5.4, aggregating without materializing" (verdict := asStated)]
alias sec_5_4_int := colMeans_int

/-- The costs `O(n log n + n)` with sorting and `O(nG)` without are operation counts for one
implementation; a single hashing pass also groups the rows in `O(n)`. -/
paper_not_formalized "Section 5.5, sorting" (severity := remark)

end Paper
end WongLewisWardrop
end ExperimentLib
