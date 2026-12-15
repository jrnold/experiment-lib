/-
Index of Shekhar and Howard, "Choosing Online Experiment Designs under Interference in Ads,
Recommendations, and Member-Experience Systems" (arXiv:2605.25290v1), by the paper's numbering.
Theorems, propositions and lemmas share one counter per section (Theorem 4.1, Theorem 4.2,
Proposition 4.3, Proposition 4.4, Theorem 4.5, Lemma B.1); definitions are numbered
separately. `docs/notes/shekhar-howard-proof-check.md` gives the verdicts.

Not formalized: Definition 1 (exposure mappings), Lemma B.1 and the empirical sections.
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

/-- Definition 2: the planning risk, a weighted sum of six component scores. -/
@[paper_result "Definition 2" (verdict := asStated)]
alias def_2 := risk

/-- Definition 3: the robust objective `max_θ R(d; θ)` over a finite ambiguity set, minimized over
a finite catalog. The paper allows a general feasible set and a supremum. -/
@[paper_result "Definition 3" (verdict := conditional)]
alias def_3 := robustRisk

/-- Theorem 4.1: `|B_d| ≤ L G_d + E_d`, with `G_d` the Wasserstein-1 distance. -/
@[paper_result "Theorem 4.1" (verdict := asStated)]
alias thm_4_1 := abs_bias_le
/-- Theorem 4.1, `W1` form: `|∫ r dP − ∫ r dQ| ≤ L W1(P, Q)`. -/
@[paper_result "Theorem 4.1" (verdict := asStated)]
alias thm_4_1_W1 := abs_integral_sub_le_W1
/-- Theorem 4.1, coupling form, for any coupling. -/
@[paper_result "Theorem 4.1" (verdict := asStated)]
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
/-- Theorem 4.2 (6), `≤` direction, for all `P`, `Q` with finite first moments on any
pseudometric Borel space. -/
@[paper_result "Theorem 4.2" (verdict := asStated)]
alias thm_4_2_le := W1_mem_upperBounds_lipGaps
/-- Theorem 4.2 (6) with a Dirac launch exposure: equality, with the supremum attained. -/
@[paper_result "Theorem 4.2" (verdict := asStated)]
alias thm_4_2_dirac_right := isGreatest_lipGaps_dirac_right
/-- Theorem 4.2 (6) with a Dirac design exposure. -/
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
/-- The remark after Proposition 4.3: a finite maximum of `L_D`-Lipschitz risks is
`L_D`-Lipschitz. -/
@[paper_result "Proposition 4.3" (verdict := asStated)]
alias prop_4_3_lipschitz := lipschitzWith_sup'

/-- Proposition 4.4: `d₂` has the smaller surrogate risk iff `γ` exceeds the threshold; the
paper states only "if". -/
@[paper_result "Proposition 4.4" (verdict := asStated) (severity := remark)]
alias prop_4_4 := surrogate_lt_iff
/-- Proposition 4.4: the surrogate bounds the risk when `Ḡ ≤ γ g`. -/
@[paper_result "Proposition 4.4" (verdict := asStated) (severity := remark)]
alias prop_4_4_surrogate := risk_le_surrogate

/-- Theorem 4.5: the robust selector's guarantees from componentwise errors. -/
@[paper_result "Theorem 4.5" (verdict := asStated)]
alias thm_4_5 := robustSelector
/-- Theorem 4.5, eq. (10): `|R̂ − R| ≤ ε_T`. -/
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
/-- Theorem 4.5: every robust-optimal design is shortlisted. -/
@[paper_result "Theorem 4.5" (verdict := asStated)]
alias thm_4_5_coverage := mem_shortlist_of_opt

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
@[paper_witness "Theorem 4.5" "Definition 2" "Definition 3"]
alias witness_thm_4_5 := Witness.witness_selector

/-! ### Not formalized -/

/-- Exposure mappings: a modelling definition. -/
paper_not_formalized "Definition 1"

/-- No uniformly best design without componentwise dominance. -/
paper_not_formalized "Lemma B.1"

end Paper
end ShekharHoward
end ExperimentLib
