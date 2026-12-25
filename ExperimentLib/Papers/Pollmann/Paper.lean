/-
Index of Pollmann, "Causal inference for spatial treatments" (arXiv:2011.00373v3), by the paper's
numbering. Each numbered result, assumption and displayed estimator with Lean content has an alias
pointing to the Lean result that formalizes it. Where the printed statement is wrong, the alias
names the counterexample and the repair; `docs/notes/pollmann-proof-check.md` gives the verdicts
and severities. Everything here is about arXiv v3. The published version (Econometrica) was not
read, so a finding may not apply to it.

Each alias carries a `paper_result` tag (label, verdict, severity of the finding) for the results
index (`lake exe results_index`, `docs/notes/results-index.md`).
-/
module

public import ExperimentLib.Papers.Pollmann.RareTreatment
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
  source := .latex
  review := .rederivation
  note := "docs/notes/pollmann-proof-check.md"
  folders := ["ExperimentLib/Papers/Pollmann"]

/-! ### Section 2 to 3: estimands and estimators -/

/-- Eq. (1): the ATT at distance `d`. -/
@[paper_result "Eq. (1)" (verdict := asStated) (scope := definition)]
alias eq_1 := tauATT
/-- Eq. (2): the marginal ATT at distance `d`. -/
@[paper_result "Eq. (2)" (verdict := asStated) (scope := definition)]
alias eq_2 := tauMarg
/-- Eq. (3): the feasible ratio estimator `τ̂`. -/
@[paper_result "Eq. (3)" (verdict := asStated) (scope := definition)]
alias eq3 := tauHat
/-- The infeasible estimator `τ̃` before Theorem 1; the paper prints `1{s ∋ S}` for `1{S ∋ s}`. -/
@[paper_result "Estimator τ̃" (verdict := asStated) (severity := nit) (scope := definition)]
alias tauTildeEstimate := tauTilde
/-- Online Appendix 5: `τ_marg = μ_t − μ_c`. -/
@[paper_result "Online Appendix 5, τ_marg = μ_t − μ_c" (verdict := asStated)]
alias app5_tauMarg := tauMarg_eq_muT_sub_muC

/-- Theorem 1(i): `τ̂ − τ̃ →p 0`, proved given `n̄(d) ≥ n_min > 0`. arXiv v3 does not state this
bound, and without it the claim fails (`thm_1_i_rare_counterexample`). -/
@[paper_result "Theorem 1(i)" (verdict := conditional) (severity := minor)]
alias thm_1_i := tendstoInProb_tauHat_sub_tauTilde
/-- Theorem 1(i): the exact identity `τ̂ − τ̃ = (T/W_t − μ_t)(1 − W_t/W̄) − (C/W_c − μ_c)(1 −
W_c/W̄)`, when `W̄ ≠ 0` and an arm with zero total weight has a zero outcome total. -/
@[paper_result "Theorem 1(i)" (verdict := conditional) (severity := minor)]
alias thm_1_i_identity := tauHat_sub_tauTilde
/-- Theorem 1(i): the pointwise bound on `|τ̂ − τ̃|`, when `W̄ ≠ 0`. -/
@[paper_result "Theorem 1(i)" (verdict := conditional) (severity := minor)]
alias thm_1_i_bound := abs_tauHat_sub_tauTilde_le
/-- Theorem 1(i): the lower bound on `n̄(d)` is needed. With one individual at each of `K`
locations, no effect, and `π_s = 2/K`, Assumptions 1, 3(a), and 8(a) to (c) hold and `τ̂ − τ̃` does
not converge to zero. -/
@[paper_result "Theorem 1(i)" (verdict := conditional) (severity := minor)]
alias thm_1_i_rare_counterexample := RareTreatment.tauHat_sub_tauTilde_counterexample
/-- Theorem 1(ii): `E τ̃ = τ(d)` under independent assignment and additive separability. -/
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
/-- Remark after Theorem 1: `Var τ̃ ≤ (Ṽ_t + Ṽ_c + Ṽ_×)/|𝕊|` (uses `w ≥ 0`), a bound between
population quantities. -/
@[paper_result "Remark after Theorem 1" (verdict := asStated)]
alias remark_1_conservative := var_tauTilde_le
/-- Remark after Theorem 1: `Ṽ_aa ≥ 0`. -/
@[paper_result "Remark after Theorem 1" (verdict := asStated)]
alias remark_1_VAA := VAA_nonneg
/-- Remark after Theorem 1: `Ṽ_ct ≥ 0`. -/
@[paper_result "Remark after Theorem 1" (verdict := asStated)]
alias remark_1_VCT := VCT_nonneg
/-- Theorem 1(v): the CLT for `τ̃`, proved under Assumption 3(a) with `n̄(d) ≥ n_min > 0`,
`|𝕀| ≤ ρ|𝕊|`, and `√|𝕊| σ ≥ σ_min > 0`. arXiv v3 omits the first bound, and its non-degeneracy
condition, Assumption 8(c), is scaled by `|𝕀|` instead of `|𝕊|`; the claim fails with either gap.
The version under Assumption 3(b) is not formalized. -/
@[paper_result "Theorem 1(v)" (verdict := partialProof) (severity := minor)]
alias thm_1_v := tauTilde_clt
/-- Theorem 1(v): the lower bound on `n̄(d)` is needed. In the example of
`thm_1_i_rare_counterexample`, `τ̃ = τ_marg` with probability tending to `e⁻²`, so there is no
normal limit. -/
@[paper_result "Theorem 1(v)" (verdict := partialProof) (severity := minor)]
alias thm_1_v_rare_counterexample := RareTreatment.tauTilde_clt_counterexample

/-- Assumption 4 as printed allows `s' = s`, which forces `Yᵢ(S) = Yᵢ(∅)`. -/
@[paper_result "Assumption 4" (verdict := corrected) (severity := minor) (scope := definition)]
alias assumption_4_printed_const := onlyNearestPrinted_const
/-- Assumption 4 as printed gives `τ(d) = 0`. -/
@[paper_result "Assumption 4" (verdict := corrected) (severity := minor) (scope := definition)]
alias assumption_4_printed_zero := tauATT_eq_zero_of_printed
/-- Assumption 4 as intended, with `s' ≠ s`; Theorem 2 is proved under it. -/
@[paper_result "Assumption 4" (verdict := corrected) (severity := minor) (scope := definition)]
alias assumption_4_repaired := OnlyNearest
/-- Theorem 2: identification of `τ(d)` from observable conditional means, with Assumption 4 read
as `s' ≠ s`. -/
@[paper_result "Theorem 2" (verdict := asStated) (severity := remark)]
alias thm_2 := tauATT_eq_of_onlyNearest
/-- Theorem 2: in a finite population, full support identifies `τ(d)` without Assumptions 3(a)
and 4. -/
@[paper_result "Theorem 2" (verdict := asStated) (severity := remark)]
alias thm_2_full_support := tauATT_identified_full_support

/-- Online Appendix 6: with the strict inequality `d(s, rᵢ) < d₀` in `Nᵢ(0)`, a location at
exactly `d₀` can move `Yᵢ` while `Nᵢ(0) = 1`. The sentence that defines the event says "within"
`d₀`, so this is a slip in the display. -/
@[paper_result "Online Appendix 6, event Nᵢ(0)" (verdict := corrected) (severity := nit)
  (scope := definition)]
alias app6_noneNear_counterexample := noneNearStrict_counterexample
/-- Online Appendix 6: with `d(s, rᵢ) ≤ d₀` in `Nᵢ(0)`, Assumption 3(a) gives `Yᵢ = Yᵢ(∅)` on the
event. -/
@[paper_result "Online Appendix 6, event Nᵢ(0)" (verdict := corrected) (severity := nit)
  (scope := definition)]
alias app6_noneNear_repair := eq_noLoc_of_noneNear
/-- Online Appendix 6: `Pr(Nᵢ(s) = 1 ∣ S ∋ s)`; the display prints `π_s` for `π_{s'}`. -/
@[paper_result "Online Appendix 6, conditional probabilities" (verdict := corrected)
  (severity := nit)]
alias app6_isNearest_cond := condE_isNearest_eq
/-- Online Appendix 6: `Pr(Nᵢ(0) = 1 ∣ S ∌ s)`; the display has the wrong exponent, and a factor
`1/(1 − π_s)` that is right only for `s` within `d₀` of `i`. -/
@[paper_result "Online Appendix 6, conditional probabilities" (verdict := corrected)
  (severity := nit)]
alias app6_noneNear_cond := condE_noneNear_eq
/-- Online Appendix 6: the joint probability `Pr(Nᵢ(s) = 1)`. -/
@[paper_result "Online Appendix 6, conditional probabilities" (verdict := corrected)
  (severity := nit)]
alias app6_isNearest := Pr_isNearest_eq
/-- Online Appendix 6: the unconditional `Pr(Nᵢ(0) = 1) = ∏_{s': d(s', rᵢ) ≤ d₀} (1 − π_{s'})`. -/
@[paper_result "Online Appendix 6, conditional probabilities" (verdict := corrected)
  (severity := nit)]
alias app6_noneNear := Pr_noneNear_eq

/-! ### Section 4.1: the propensity estimator -/

/-- The definition of `π̂` before Theorem 4 prints `1{S ∋ s}` for `1{S ∋ s'}`, which makes `π̂_s`
the treatment indicator. -/
@[paper_result "Definition of π̂" (verdict := corrected) (severity := nit) (scope := definition)]
alias pi_hat_printed := typeMeanPrinted_eq
/-- The type-mean estimator `π̂` as intended, with `1{S ∋ s'}` inside the sum. -/
@[paper_result "Definition of π̂" (verdict := corrected) (severity := nit) (scope := definition)]
alias pi_hat := typeMean
/-- Theorem 4, both conclusions: the rate of `π̂` over the candidate set, and `π̂_s = 0` with
probability one outside it. -/
@[paper_result "Theorem 4" (verdict := asStated) (severity := remark)]
alias thm_4_full := typeMean_rate_and_zero
/-- Theorem 4: the finite bound `E ∑_s (π̂_s − π_s)² ≤ |ℤ|/4` behind the rate. -/
@[paper_result "Theorem 4" (verdict := asStated) (severity := remark)]
alias thm_4_bound := E_sum_sq_typeMean_le
/-- Theorem 4: the rate of `π̂` summed over all known locations. -/
@[paper_result "Theorem 4" (verdict := asStated) (severity := remark)]
alias thm_4 := tendstoInProb_typeMean_sq_err
/-- Theorem 4: `π̂_s = 0` with probability one for a location with `π_s = 0`. -/
@[paper_result "Theorem 4" (verdict := asStated) (severity := remark)]
alias thm_4_off_support := Pr_typeMean_eq_zero
/-- Remark on Theorem 4: with some location and `0 < π_s < 1`, this `π̂` does not satisfy
`π̂_s ∈ [0, 1 − c]` (part of Assumption 6(iii)) with probability one, so using it in Theorem 3 takes
clipping. The paper does not claim otherwise. -/
@[paper_result "Theorem 4" (verdict := asStated) (severity := remark)]
alias thm_4_propBound_fails := not_propBound_typeMean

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
/-- A sequence satisfying the hypotheses of Theorem 4, with locations outside the candidate set. -/
@[paper_witness "Theorem 4"]
alias witness_thm_4_full := ExperimentLib.Witness.Pollmann.typeMean_rate_and_zero_witness

/-! ### Not formalized -/

/-- The 3(b) version needs the conditional-expectation exposure outcomes, a variance identity for
the new summands and a Slutsky step in CDF form; feasible, not done. -/
paper_not_formalized "Theorem 1(v) under Assumption 3(b)"
/-- The rate `τ̂ − τ̃ = o_p(σ)` needs `T/W_t − μ_t →p 0` at rate `|𝕊|^{-1/2}`, a ratio
estimator. -/
paper_not_formalized "Theorem 1(i) at rate o_p(σ)"
/-- Cross-fitted estimator with spatial folds; a large formalization. The theorem assumes the CLT
it would most need, and its proof uses that `π̂_s` depends on `s` only through `Z_s` and the fold,
which the statement does not say. -/
paper_not_formalized "Theorem 3" (severity := remark)
/-- The LASSO rate under restricted eigenvalues is upstream (PaperLib `SparseRegression`, TauCeti
`Lasso/Rates`). The noise bound over clusters and the design-based assembly are not done. -/
paper_not_formalized "Theorem 5"
/-- Online Appendix 6 only claims `E τ̂_nearest ≈ τ(d)`, with no statement to check. -/
paper_not_formalized "Online Appendix 6, τ̂_nearest" (scope := imprecise)
/-- The second Conley example says `σ²_rect < n Var(β̃₁)` except at `a₂ = 1`. By the paper's own
formulas the gap is `(1 + a₂)²/32`, so equality is at `a₂ = −1` (exact enumeration in the mirror
test). -/
paper_not_formalized "Online Appendix 2, second example" (severity := nit)

end Paper
end Pollmann
end ExperimentLib
