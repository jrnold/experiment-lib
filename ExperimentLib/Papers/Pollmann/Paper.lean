/-
Index of Pollmann, "Causal inference for spatial treatments" (arXiv:2011.00373v3), by the paper's
numbering. Each numbered result, assumption and displayed estimator with Lean content has an alias
pointing to the Lean result that formalizes it. Where the printed statement is wrong, the alias
names the counterexample and the repair; `docs/notes/pollmann-proof-check.md` gives the verdicts
and severities.

Each alias carries a `paper_result` tag (label, verdict, severity of the finding) for the results
index (`lake exe results_index`, `docs/notes/results-index.md`).
-/
module

public import ExperimentLib.Papers.Pollmann.Witness
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace Pollmann
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Causal inference for spatial treatments"
  authors := ["Michael Pollmann"]
  arxiv := "2011.00373"
  arxivVersion := 3
  venue := some "Econometrica 94(5), 1529–1561 (2026)"
  doi := some "10.3982/ecta21571"
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/pollmann-proof-check.md"
  folders := ["ExperimentLib/Papers/Pollmann"]

/-! ### Section 2 to 3: estimands and estimators -/

/-- Eq. (1): the ATT at distance `d`. -/
@[paper_result "Eq. (1)" (verdict := asStated)]
alias eq_1 := tauATT
/-- Eq. (2): the marginal ATT at distance `d`. -/
@[paper_result "Eq. (2)" (verdict := asStated)]
alias eq_2 := tauMarg
/-- Eq. (3): the feasible ratio estimator `τ̂`. -/
@[paper_result "Eq. (3)" (verdict := asStated)]
alias eq3 := tauHat
/-- The infeasible estimator `τ̃` before Theorem 1; the paper prints `1{s ∋ S}` for `1{S ∋ s}`. -/
@[paper_result "Estimator τ̃" (verdict := asStated) (severity := nit)]
alias tauTildeEstimate := tauTilde
/-- Online Appendix 5: `τ_marg = μ_t − μ_c`. -/
@[paper_result "Online Appendix 5, τ_marg = μ_t − μ_c" (verdict := asStated)]
alias app5_tauMarg := tauMarg_eq_muT_sub_muC

/-- Theorem 1(i): `τ̂ − τ̃ →p 0`, as an explicit bound; the statement is weaker than what the
paper uses it for (`o_p(σ)`). -/
@[paper_result "Theorem 1(i)" (verdict := asStated) (severity := remark)]
alias thm_1_i := tendstoInProb_tauHat_sub_tauTilde
/-- Theorem 1(i): the exact identity `τ̂ − τ̃ = (T/W_t − μ_t)(1 − W_t/W̄) − (C/W_c − μ_c)(1 −
W_c/W̄)`. -/
@[paper_result "Theorem 1(i)" (verdict := asStated) (severity := remark)]
alias thm_1_i_identity := tauHat_sub_tauTilde
/-- Theorem 1(i): the pointwise bound on `|τ̂ − τ̃|`. -/
@[paper_result "Theorem 1(i)" (verdict := asStated) (severity := remark)]
alias thm_1_i_bound := abs_tauHat_sub_tauTilde_le
/-- Theorem 1(ii): `E τ̃ = τ(d)` under additive separability. -/
@[paper_result "Theorem 1(ii)" (verdict := asStated)]
alias thm_1_ii := E_tauTilde_eq_tauATT_of_additiveSep
/-- Theorem 1(ii): `τ_marg = τ(d)` under additive separability, for any design. -/
@[paper_result "Theorem 1(ii)" (verdict := asStated)]
alias thm_1_ii_marg := tauMarg_eq_tauATT
/-- Theorem 1(iii): `E τ̃ = τ_marg(d)` under independent assignment; needs only `π_s < 1`. -/
@[paper_result "Theorem 1(iii)" (verdict := asStated)]
alias thm_1_iii := E_tauTilde_eq_tauMarg
/-- Theorem 1(iv): the exact variance of `τ̃`; the printed display has notational slips, and
Assumption 1 is not needed. -/
@[paper_result "Theorem 1(iv)" (verdict := asStated) (severity := nit)]
alias thm_1_iv := var_tauTilde_eq_of_noEffectBeyond
/-- Theorem 1(iv): the variance for any design and any properly specified exposure mapping. -/
@[paper_result "Theorem 1(iv)" (verdict := asStated) (severity := nit)]
alias thm_1_iv_exposure := var_tauTilde_exposure
/-- Remark after Theorem 1: the variance estimator is conservative (uses `w ≥ 0`). -/
@[paper_result "Remark after Theorem 1" (verdict := asStated)]
alias remark_1_conservative := var_tauTilde_le
/-- Remark after Theorem 1: `Ṽ_aa ≥ 0`. -/
@[paper_result "Remark after Theorem 1" (verdict := asStated)]
alias remark_1_VAA := VAA_nonneg
/-- Remark after Theorem 1: `Ṽ_ct ≥ 0`. -/
@[paper_result "Remark after Theorem 1" (verdict := asStated)]
alias remark_1_VCT := VCT_nonneg
/-- Theorem 1(v): the CLT for `τ̃`, proved under Assumption 3(a) with explicit rate and
non-degeneracy conditions; the paper's proof needs a comparable non-degeneracy condition it does
not state, and the 3(b) version is not formalized. -/
@[paper_result "Theorem 1(v)" (verdict := partialProof) (severity := minor)]
alias thm_1_v := tauTilde_clt

/-- Assumption 4 as printed allows `s' = s`, which forces `Yᵢ(S) = Yᵢ(∅)`; the intended
assumption (`OnlyNearest`, `s' ≠ s`) is the repair. -/
@[paper_result "Assumption 4" (verdict := corrected) (severity := minor)]
alias assumption_4_printed_const := onlyNearestPrinted_const
/-- Assumption 4 as printed gives `τ(d) = 0`. -/
@[paper_result "Assumption 4" (verdict := corrected) (severity := minor)]
alias assumption_4_printed_zero := tauATT_eq_zero_of_printed
/-- Theorem 2: identification of `τ(d)` from observable conditional means, with Assumption 4 read
as `s' ≠ s`. -/
@[paper_result "Theorem 2" (verdict := asStated) (severity := remark)]
alias thm_2 := tauATT_eq_of_onlyNearest
/-- Theorem 2: in a finite population, full support identifies `τ(d)` without Assumptions 3(a)
and 4. -/
@[paper_result "Theorem 2" (verdict := asStated) (severity := remark)]
alias thm_2_full_support := tauATT_identified_full_support

/-- Online Appendix 6: with the strict inequality `d(s, rᵢ) < d₀` in `Nᵢ(0)`, a location at
exactly `d₀` breaks identification. -/
@[paper_result "Online Appendix 6, event Nᵢ(0)" (verdict := corrected) (severity := moderate)]
alias app6_noneNear_counterexample := noneNearStrict_counterexample
/-- Online Appendix 6: `Pr(Nᵢ(s) = 1)`, repairing the typos in the printed conditional
probabilities. -/
@[paper_result "Online Appendix 6, conditional probabilities" (verdict := corrected)
  (severity := nit)]
alias app6_isNearest := Pr_isNearest_eq
/-- Online Appendix 6: `Pr(Nᵢ(0) = 1) = ∏_{s': d(s', rᵢ) ≤ d₀} (1 − π_{s'})`, repairing the typos
in the printed conditional probabilities. -/
@[paper_result "Online Appendix 6, conditional probabilities" (verdict := corrected)
  (severity := nit)]
alias app6_noneNear := Pr_noneNear_eq

/-! ### Section 4.1: the propensity estimator -/

/-- The definition of `π̂` before Theorem 4 prints `1{S ∋ s}` for `1{S ∋ s'}`, which makes `π̂_s`
the treatment indicator. -/
@[paper_result "Definition of π̂" (verdict := corrected) (severity := nit)]
alias pi_hat_printed := typeMeanPrinted_eq
/-- Theorem 4: a finite bound on the rate of the type-mean `π̂`. -/
@[paper_result "Theorem 4" (verdict := asStated)]
alias thm_4_bound := E_sum_sq_typeMean_le
/-- Theorem 4: the rate of `π̂`. -/
@[paper_result "Theorem 4" (verdict := asStated)]
alias thm_4 := tendstoInProb_typeMean_sq_err
/-- Assumption 6(iii): the type-mean `π̂` of Theorem 4 never satisfies it (it equals 1 when every
location of a type is realized). -/
@[paper_result "Assumption 6(iii)" (verdict := falseCounterexample) (severity := minor)]
alias assumption_6_iii_fails := not_propBound_typeMean

/-! ### Witnesses -/

/-- A sequence satisfying the hypotheses of Theorem 1(i). -/
@[paper_witness "Theorem 1(i)"]
alias witness_thm_1_i := ExperimentLib.Witness.Pollmann.tauHat_sub_tauTilde_witness
/-- A sequence satisfying the hypotheses of Theorem 1(v). -/
@[paper_witness "Theorem 1(v)"]
alias witness_thm_1_v := ExperimentLib.Witness.Pollmann.tauTilde_clt_witness
/-- A sequence satisfying the hypotheses of Theorem 4. -/
@[paper_witness "Theorem 4"]
alias witness_thm_4 := ExperimentLib.Witness.Pollmann.typeMean_sq_err_witness

/-! ### Not formalized -/

/-- The 3(b) version needs the conditional-expectation exposure outcomes, a variance identity for
the new summands and a Slutsky step in CDF form; feasible, not done. -/
paper_not_formalized "Theorem 1(v) under Assumption 3(b)"
/-- The rate `τ̂ − τ̃ = o_p(σ)` needs `T/W_t − μ_t →p 0` at rate `|𝕊|^{-1/2}`, a ratio
estimator. -/
paper_not_formalized "Theorem 1(i) at rate o_p(σ)"
/-- Cross-fitted estimator with spatial folds; a large formalization, and the theorem assumes the
CLT it would most need. -/
paper_not_formalized "Theorem 3" (severity := remark)
/-- The LASSO rate needs the LASSO basic inequality and restricted-eigenvalue theory, which
neither Mathlib nor Causalean has. -/
paper_not_formalized "Theorem 5"
/-- Online Appendix 6 only claims `E τ̂_nearest ≈ τ(d)`, with no statement to check. -/
paper_not_formalized "Online Appendix 6, τ̂_nearest"

end Paper
end Pollmann
end ExperimentLib
