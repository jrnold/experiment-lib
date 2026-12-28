/-
Index of Shekhar and Howard, "Choosing Online Experiment Designs under Interference in Ads,
Recommendations, and Member-Experience Systems" (arXiv:2605.25290v1), by the paper's numbering.
Theorems, propositions and lemmas share one counter per section (Theorem 4.1, Theorem 4.2,
Proposition 4.3, Proposition 4.4, Theorem 4.5, Lemma B.1); definitions are numbered
separately. `docs/notes/shekhar-howard-proof-check.md` gives the verdicts.

Not formalized: Definition 1 (exposure mappings), the assignment-unit variance score, the shortlist
tolerance of Algorithm 1 (both checked in Python), and the empirical results.
-/
module

public import ExperimentLib.Papers.ShekharHoward.Witness
public import ExperimentLib.Papers.ShekharHoward.Duality
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace ShekharHoward
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Choosing Online Experiment Designs under Interference in Ads, Recommendations, and \
    Member-Experience Systems"
  authors := ["Prashant Shekhar", "Caroline Howard"]
  arxiv := "2605.25290"
  arxivVersion := 1
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/shekhar-howard-proof-check.md"
  folders := ["ExperimentLib/Papers/ShekharHoward"]
  source := .latex
  review := .rederivation

/-- Definition 2: the planning risk, a weighted sum of six component scores. -/
@[paper_result "Definition 2" (verdict := asStated) (scope := definition)]
alias def_2 := risk

/-- Definition 3: `d` is feasible and minimizes `sup_{θ ∈ U} R(d; θ)` over the feasible set, for any
feasible set and any ambiguity set. The definition doesn't say that a minimizer exists. -/
@[paper_result "Definition 3" (verdict := asStated) (scope := definition)]
alias def_3 := IsRobustTarget
/-- Definition 3 over a finite catalog and ambiguity set: `d` is a robust target iff `Q(d) = Q⋆`. -/
@[paper_result "Definition 3" (verdict := asStated) (scope := definition)]
alias def_3_finite := isRobustTarget_univ_iff

/-- Eq. (4): the empirical exposure-geometry score. Its expectation is the same for every design
that treats each unit with the same probability, so it can't rank such designs, although the paper
explains the cluster result by it. -/
@[paper_result "Empirical exposure geometry (Eq. 4)" (verdict := asStated) (severity := moderate)
  (scope := definition)]
alias eq_4 := empiricalGeometry
/-- Eq. (4): the expected score is `1 − p` for every design that treats each unit with probability
`p` now and in the previous period, whatever the graph, the budget pools, and the grid point. -/
@[paper_result "Empirical exposure geometry (Eq. 4)" (verdict := asStated) (severity := moderate)
  (scope := definition)]
alias eq_4_mean := integral_empiricalGeometry
/-- The population term of eq. (3) under the paired `L¹` metric of eq. (4):
`W1(P_d, P_⋆) = (1 + γ_g + γ_b + λ)(1 − p)` for every such design. -/
@[paper_result "Empirical exposure geometry (Eq. 4)" (verdict := asStated) (severity := moderate)
  (scope := definition)]
alias eq_4_population := W1_designExposure
/-- Eq. (4) for one draw, with shares taken within a partition: the score depends on the assignment
only through its current and lagged treated fractions. -/
@[paper_result "Empirical exposure geometry (Eq. 4)" (verdict := asStated) (severity := moderate)
  (scope := definition)]
alias eq_4_realized := empiricalGeometry_eq_of_balanced

/-- Theorem 4.1: `|B_d| ≤ L G_d + E_d` when `τ_d = ∫ r dP_d`, with `G_d` the Wasserstein-1 distance.
A treated-minus-control estimator need not satisfy that representation, and the bound can then
fail for the true response function. -/
@[paper_result "Theorem 4.1" (verdict := asStated) (severity := remark)]
alias thm_4_1 := abs_bias_le
/-- Theorem 4.1, `W1` form: `|∫ r dP − ∫ r dQ| ≤ L W1(P, Q)`. -/
@[paper_result "Theorem 4.1" (verdict := asStated) (severity := remark)]
alias thm_4_1_W1 := abs_integral_sub_le_W1
/-- Theorem 4.1, coupling form, for any coupling. -/
@[paper_result "Theorem 4.1" (verdict := asStated) (severity := remark)]
alias thm_4_1_coupling := enorm_integral_sub_le_coupling

/-- Theorem 4.2 (6) as printed: on a Polish space, for `P`, `Q` with finite first moments,
`sup_{F_L} |∫ r dP − ∫ r dQ| = L W1(P, Q)`, with the supremum attained (Kantorovich–Rubinstein
duality from TauCeti, attainment from PaperLib). -/
@[paper_result "Theorem 4.2" (verdict := asStated)]
alias thm_4_2 := isGreatest_absLipGaps
/-- Theorem 4.2 (6), signed form: `L W1(P, Q)` is the largest `∫ r dP − ∫ r dQ` over `F_L`. -/
@[paper_result "Theorem 4.2" (verdict := asStated)]
alias thm_4_2_signed := isGreatest_lipGaps
/-- Theorem 4.2, the adversarial-residual consequence: `L W1(P, Q) + E` is the largest
`|∫ r dP − ∫ r dQ − ΔE|` over `r ∈ F_L`, `|ΔE| ≤ E`. -/
@[paper_result "Theorem 4.2" (verdict := asStated)]
alias thm_4_2_bias := isGreatest_biasGaps
/-- Theorem 4.2, the duality in `ℝ≥0∞` on a second-countable standard Borel space:
`W1(P, Q) = ⨆_{f 1-Lipschitz} (∫ f dP − ∫ f dQ)`. -/
@[paper_result "Theorem 4.2" (verdict := asStated)]
alias thm_4_2_iSup := W1_eq_iSup
/-- Theorem 4.2 (6), `≤` direction for the signed gaps: probability measures with finite first
moments on any pseudometric Borel space. -/
@[paper_result "Theorem 4.2" (verdict := asStated)]
alias thm_4_2_le := W1_mem_upperBounds_lipGaps
/-- Theorem 4.2 (6) for signed gaps with a Dirac launch exposure, on any pseudometric Borel space:
equality, with the supremum attained. -/
@[paper_result "Theorem 4.2" (verdict := asStated)]
alias thm_4_2_dirac_right := isGreatest_lipGaps_dirac_right
/-- Theorem 4.2 (6) for signed gaps with a Dirac design exposure, on any pseudometric Borel
space. -/
@[paper_result "Theorem 4.2" (verdict := asStated)]
alias thm_4_2_dirac_left := isGreatest_lipGaps_dirac_left
/-- Theorem 4.2, the adversarial-residual consequence, `≤` direction. -/
@[paper_result "Theorem 4.2" (verdict := asStated)]
alias thm_4_2_bias_le := mem_upperBounds_biasGaps
/-- Theorem 4.2, the adversarial-residual consequence with a Dirac launch exposure. -/
@[paper_result "Theorem 4.2" (verdict := asStated)]
alias thm_4_2_bias_dirac_right := isGreatest_biasGaps_dirac_right
/-- Theorem 4.2, the adversarial-residual consequence with a Dirac design exposure. -/
@[paper_result "Theorem 4.2" (verdict := asStated)]
alias thm_4_2_bias_dirac_left := isGreatest_biasGaps_dirac_left

/-- Proposition 4.3: a finite `η`-net catalog loses at most `L_D η` in robust risk. -/
@[paper_result "Proposition 4.3" (verdict := asStated)]
alias prop_4_3 := finiteCatalog_le
/-- From the appendix proof of Proposition 4.3: a maximum of `L_D`-Lipschitz risks over a finite
ambiguity set is `L_D`-Lipschitz. -/
@[paper_result "Proposition 4.3" (verdict := asStated)]
alias prop_4_3_lipschitz := lipschitzWith_sup'

/-- Proposition 4.4: `d₂` has the smaller surrogate risk iff `γ` exceeds the threshold. The
surrogates are upper bounds, so this doesn't order the risks themselves. -/
@[paper_result "Proposition 4.4" (verdict := asStated) (severity := remark)]
alias prop_4_4 := surrogate_lt_iff
/-- Proposition 4.4: the surrogate bounds the risk when `Ḡ ≤ γ g`. -/
@[paper_result "Proposition 4.4" (verdict := asStated) (severity := remark)]
alias prop_4_4_surrogate := risk_le_surrogate
/-- Beside Proposition 4.4: for every `γ > 0` there are two designs whose surrogates and risks are
in opposite orders. -/
@[paper_result "Proposition 4.4" (verdict := asStated) (severity := remark)]
alias prop_4_4_risk_order := surrogate_order_ne_risk_order

/-- Theorem 4.5: the robust selector's guarantees from componentwise errors. -/
@[paper_result "Theorem 4.5" (verdict := asStated)]
alias thm_4_5 := robustSelector
/-- Theorem 4.5, first step of the proof: `|R̂ − R| ≤ ε_T`, with `ε_T` of eq. (10). -/
@[paper_result "Theorem 4.5" (verdict := asStated)]
alias thm_4_5_eq_10 := abs_risk_sub_le
/-- Theorem 4.5, eq. (11): `Q(d̂) − Q(d) ≤ 2ε`. -/
@[paper_result "Theorem 4.5" (verdict := asStated)]
alias thm_4_5_eq_11 := excess_le
/-- Theorem 4.5: exact recovery under the margin. -/
@[paper_result "Theorem 4.5" (verdict := asStated)]
alias thm_4_5_recovery := robustRisk_eq_opt_of_sep
/-- Theorem 4.5: every shortlisted design has regret at most `κ + 2ε`. -/
@[paper_result "Theorem 4.5" (verdict := asStated)]
alias thm_4_5_shortlist := shortlist_regret_le
/-- Theorem 4.5: every robust-optimal design is in the shortlist at tolerance `2ε` (the paper says
at least one). -/
@[paper_result "Theorem 4.5" (verdict := asStated)]
alias thm_4_5_coverage := mem_shortlist_of_opt

/-- Lemma B.1: a design that is optimal for every nonnegative weight vector is componentwise no
larger than every other design. -/
@[paper_result "Lemma B.1" (verdict := asStated)]
alias lemma_B_1 := componentwise_le_of_forall_weights

/-! ### Witnesses -/

/-- `P = (δ₀ + δ₁)/2`, `Q = δ₀`: the bias bound of Theorem 4.1 applies. -/
@[paper_witness "Theorem 4.1"]
alias witness_thm_4_1 := Witness.witness_bias

/-- The largest gap over 1-Lipschitz functions is `W1(P, δ₀) = 1/2`. -/
@[paper_witness "Theorem 4.2"]
alias witness_thm_4_2 := Witness.witness_minimax

/-- The general duality applies on `ℝ` to `P = (δ₀ + δ₁)/2` and `Q = (δ₀ + δ₂)/2`, neither a
Dirac mass: the largest absolute gap is `W1(P, Q)`. -/
@[paper_witness "Theorem 4.2"]
alias witness_thm_4_2_general := Witness.witness_minimax_general

/-- With `E = 1/4` the worst-case bias is `3/4`. -/
@[paper_witness "Theorem 4.2"]
alias witness_thm_4_2_bias := Witness.witness_minimax_bias

/-- The catalog `{0, 1}` is a `1/2`-net of `[0, 1]`. -/
@[paper_witness "Proposition 4.3"]
alias witness_prop_4_3 := Witness.witness_catalog

/-- Every hypothesis of Theorem 4.5 holds on a two-design, two-mechanism instance. -/
@[paper_witness "Theorem 4.5" "Definition 2"]
alias witness_thm_4_5 := Witness.witness_selector

/-- Design `false` is the robust target of the same instance. -/
@[paper_witness "Definition 3"]
alias witness_def_3 := Witness.witness_target

/-- Lemma B.1 applies to the same instance, where design `false` is optimal for all weights. -/
@[paper_witness "Lemma B.1"]
alias witness_lemma_B_1 := Witness.witness_dominance

/-- Treating a whole cluster and treating one unit per cluster both have expected score `1/2`. -/
@[paper_witness "Empirical exposure geometry (Eq. 4)"]
alias witness_eq_4 := Witness.witness_geometry

/-! ### Not formalized -/

/-- Exposure mappings: a modelling definition. -/
paper_not_formalized "Definition 1" (scope := definition)

/-- The score `V̂_d` is the variance of an assignment-unit outcome, not of the estimator: it changes
with the size of the units when precision doesn't. Checked exactly in Python. -/
paper_not_formalized "Assignment-unit variance score (Section 3)" (severity := moderate)
  (scope := definition)

/-- Algorithm 1 sets `ε_T` to a tenth of the smallest estimated risk, which nothing ties to the
estimation errors, so Theorem 4.5 doesn't certify the reported shortlists. Checked exactly in
Python. -/
paper_not_formalized "Shortlist tolerance (Algorithm 1)" (severity := moderate)
  (scope := definition)

end Paper
end ShekharHoward
end ExperimentLib
