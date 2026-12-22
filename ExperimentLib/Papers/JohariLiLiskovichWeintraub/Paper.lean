/-
Index of Johari, Li, Liskovich and Weintraub, "Experimental Design in Two-Sided Platforms: An
Analysis of Bias" (arXiv:2002.05670v5; Management Science 68(10), 2022), by the paper's
numbering. Theorems, propositions, corollaries and lemmas have separate counters numbered through
the paper (INFORMS `TheoremsNumberedThrough`); the appendix lemmas are Lemmas 1 to 3.
`docs/notes/johari-li-liskovich-weintraub-proof-check.md` gives the verdicts.

This is the two-sided randomization paper, not Johari, Koomen, Pekelis and Walsh on always-valid
inference (`Papers/JohariKoomenPekelisWalsh`).

Not formalized: Proposition 1 (ODE well-posedness), the global asymptotic stability and
optimization parts of Theorem 1, the "generically nonzero" bias of Theorems 3 and 4, Theorem 2
(Kurtz mean-field limit), the transient estimators, the TSRI heuristics, and Appendix Lemmas 1 to 3.
-/
module

public import ExperimentLib.Papers.JohariLiLiskovichWeintraub.Witness
public import ExperimentLib.Papers.JohariLiLiskovichWeintraub.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace JohariLiLiskovichWeintraub
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Experimental Design in Two-Sided Platforms: An Analysis of Bias"
  authors := ["Ramesh Johari", "Hannah Li", "Inessa Liskovich", "Gabriel Y. Weintraub"]
  arxiv := "2002.05670"
  arxivVersion := 5
  venue := some "Management Science"
  doi := some "10.1287/mnsc.2021.4247"
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/johari-li-liskovich-weintraub-proof-check.md"
  folders := ["ExperimentLib/Papers/JohariLiLiskovichWeintraub"]
  source := .latex
  review := .rederivation

/-- Theorem 1: a steady state of (9) exists (Knaster–Tarski on the box `S`). Global asymptotic
stability and the convex-program characterization are not proved. -/
@[paper_result "Theorem 1" (verdict := partialProof)]
alias thm_1_exists := Prim.exists_isSteady
/-- Theorem 1: the steady state is unique (a max-ratio argument). -/
@[paper_result "Theorem 1" (verdict := partialProof)]
alias thm_1_unique := Prim.isSteady_unique
/-- Theorem 1: the steady state is interior, `0 < s*(θ) < ρ(θ)`, when `λ/τ > 0`, `ρ(θ) > 0`, and
`∑_γ φ_γ w_γ(θ) > 0` (all three hold in the paper's setting). -/
@[paper_result "Theorem 1" (verdict := partialProof)]
alias thm_1_interior := Prim.steady_mem_Ioo

/-- Proposition 2 (`λ/τ → 0`), step 1 of the proof: the steady state tends to `ρ`, along any
filter and with `φ`, `ρ` allowed to move. -/
@[paper_result "Proposition 2" (verdict := asStated)]
alias prop_2_steady := Prim.tendsto_steady_demand
/-- Proposition 2: the booking flow `φ_c p_c(l | s*)` tends to its value at `ρ`. -/
@[paper_result "Proposition 2" (verdict := asStated)]
alias prop_2_flow := Prim.tendsto_flow_demand
/-- Proposition 2 for the TSR system: `Q_ij/λ` converges. -/
@[paper_result "Proposition 2" (verdict := asStated)]
alias prop_2_tsr := Market.tendsto_Q_div_lam

/-- Proposition 3 (`λ/τ → ∞`): the steady state tends to `0`. -/
@[paper_result "Proposition 3" (verdict := asStated)]
alias prop_3_steady := Prim.tendsto_steady_supply
/-- Proposition 3: `κ s*(l) → ρ_l ν_l / G_l`. -/
@[paper_result "Proposition 3" (verdict := asStated)]
alias prop_3_kappa := Prim.tendsto_kappa_mul_steady
/-- Proposition 3: the booking rates scaled by `τ` converge. -/
@[paper_result "Proposition 3" (verdict := asStated)]
alias prop_3_flow := Prim.tendsto_flow_supply
/-- Proposition 3 for the TSR system: `Q_ij/τ` converges. -/
@[paper_result "Proposition 3" (verdict := asStated)]
alias prop_3_tsr := Market.tendsto_Q_div_tau

/-- Theorem 3: the CR bias scaled by `λ` tends to `0` in the demand-constrained limit. The paper's
"generically nonzero" LR bias is not proved; `thm_3_lr` has a positive intervention instead. -/
@[paper_result "Theorem 3" (verdict := partialProof) (severity := remark)]
alias thm_3_cr := Market.cr_unbiased_demand
/-- Theorem 3: under a positive intervention, the LR bias scaled by `λ` has a positive limit in the
demand-constrained limit. -/
@[paper_result "Theorem 3" (verdict := partialProof) (severity := remark)]
alias thm_3_lr := Market.lr_biased_demand

/-- Theorem 4: the LR bias scaled by `τ` tends to `0` in the supply-constrained limit.
The severity is for the paper's remark after the theorem, that the relative bias of LR need not
vanish, which is false (by hand); the theorem itself is right. -/
@[paper_result "Theorem 4" (verdict := partialProof) (severity := moderate)]
alias thm_4_lr := Market.lr_unbiased_supply
/-- Theorem 4: `GTE/τ → 0` in the supply-constrained limit.
The severity is for the paper's remark after the theorem, that the relative bias of LR need not
vanish, which is false (by hand); the theorem itself is right. -/
@[paper_result "Theorem 4" (verdict := partialProof) (severity := moderate)]
alias thm_4_gte := Market.gte_div_tau_tendsto_zero
/-- Theorem 4: the LR estimate scaled by `τ` tends to `0` in the supply-constrained limit.
The severity is for the paper's remark after the theorem, that the relative bias of LR need not
vanish, which is false (by hand); the theorem itself is right. -/
@[paper_result "Theorem 4" (verdict := partialProof) (severity := moderate)]
alias thm_4_lr_zero := Market.lr_div_tau_tendsto_zero
/-- Theorem 4: under a positive intervention, the CR bias scaled by `τ` has a positive limit in the
supply-constrained limit; the paper's "generically nonzero" claim is not proved.
The severity is for the paper's remark after the theorem, that the relative bias of LR need not
vanish, which is false (by hand); the theorem itself is right. -/
@[paper_result "Theorem 4" (verdict := partialProof) (severity := moderate)]
alias thm_4_cr := Market.cr_biased_supply

/-- Proposition 4 (1): under a positive intervention, the LR bias scaled by `λ` tends to a positive
limit as `λ/τ → 0`. -/
@[paper_result "Proposition 4" (verdict := asStated)]
alias prop_4_lr_limit := Market.lr_biased_demand
/-- Proposition 4 (2): under a positive intervention, the CR bias scaled by `τ` tends to a positive
limit as `λ/τ → ∞`. -/
@[paper_result "Proposition 4" (verdict := asStated)]
alias prop_4_cr_limit := Market.cr_biased_supply
/-- Proposition 4 (1), sign step: under a positive intervention the closed-form value `lrBiasDemand`
is positive. The limit itself is `prop_4_lr_limit`. -/
@[paper_result "Proposition 4" (verdict := asStated)]
alias prop_4_lr := Market.lrBiasDemand_pos
/-- Proposition 4 (2), sign step: under a positive intervention the closed-form value `crBiasSupply`
is positive. The limit itself is `prop_4_cr_limit`. -/
@[paper_result "Proposition 4" (verdict := asStated)]
alias prop_4_cr := Market.crBiasSupply_pos

/-- Corollary 1, demand side: the printed unscaled claim can fail when `λ` and `τ` both diverge
(the bias tends to `101/432` in a homogeneous market, by hand and numerically, not in Lean).
Repair: with the design (26), the TSRN bias scaled by `λ` tends to `0`. -/
@[paper_result "Corollary 1" (verdict := corrected) (severity := minor)]
alias cor_1_demand := Market.tsrn_unbiased_demand
/-- Corollary 1, supply side: the printed unscaled claim can fail when `λ` and `τ` both diverge
(the bias tends to `3/8` in a homogeneous market, by hand and numerically, not in Lean).
Repair: with the design (26), the TSRN bias scaled by `τ` tends to `0`. -/
@[paper_result "Corollary 1" (verdict := corrected) (severity := minor)]
alias cor_1_supply := Market.tsrn_unbiased_supply

/-! ### Witnesses -/

/-- The homogeneous market of Section 6.1.3 has an interior steady state. -/
@[paper_witness "Theorem 1"]
alias witness_thm_1 := Witness.witness_steady_interior

/-- Proposition 2 applies along `λ = 1`, `τ = n + 1`. -/
@[paper_witness "Proposition 2"]
alias witness_prop_2 := Witness.witness_tendsto_Q_div_lam

/-- Proposition 3 applies along `λ = n + 1`, `τ = 1`. -/
@[paper_witness "Proposition 3"]
alias witness_prop_3 := Witness.witness_tendsto_Q_div_tau

/-- Theorem 3 applies, with LR bias `7/30`. -/
@[paper_witness "Theorem 3"]
alias witness_thm_3 := Witness.witness_lr_biased_demand

/-- Theorem 4 applies, with CR bias `2/3`. -/
@[paper_witness "Theorem 4"]
alias witness_thm_4 := Witness.witness_cr_biased_supply
/-- Theorem 3 applied to the homogeneous market in the demand limit: CR unbiased, LR biased, after
scaling by `λ`. -/
@[paper_witness "Theorem 3"]
alias witness_thm_3_applied := WitnessApplied.thm_3_model
/-- Theorem 4 applied to the homogeneous market in the supply limit: LR unbiased, CR biased, after
scaling by `τ`. -/
@[paper_witness "Theorem 4"]
alias witness_thm_4_applied := WitnessApplied.thm_4_model

/-- The sign step of Proposition 4 (1) applies: the closed-form LR bias is positive. -/
@[paper_witness "Proposition 4"]
alias witness_prop_4 := Witness.witness_lrBiasDemand_pos
/-- Proposition 4 (1) applies along `λ = 1`, `τ = n + 1`. -/
@[paper_witness "Proposition 4"]
alias witness_prop_4_lr_limit := Witness.witness_lr_biased_demand'
/-- Proposition 4 (2) applies along `λ = n + 1`, `τ = 1`. -/
@[paper_witness "Proposition 4"]
alias witness_prop_4_cr_limit := Witness.witness_cr_biased_supply'

/-- The scaled form of Corollary 1 applies on the demand side. -/
@[paper_witness "Corollary 1"]
alias witness_cor_1_demand := Witness.witness_tsrn_demand

/-- The scaled form of Corollary 1 applies on the supply side. -/
@[paper_witness "Corollary 1"]
alias witness_cor_1_supply := Witness.witness_tsrn_supply

/-! ### Not formalized -/

/-- Well-posedness of the mean-field ODE. -/
paper_not_formalized "Proposition 1"

/-- The Kurtz mean-field limit of the finite system. -/
paper_not_formalized "Theorem 2"

/-- A Lipschitz bound for the logit share in the outside option. -/
paper_not_formalized "Lemma 1"

/-- A bound on the expected logit share. -/
paper_not_formalized "Lemma 2"

/-- Binomial concentration. -/
paper_not_formalized "Lemma 3"

end Paper
end JohariLiLiskovichWeintraub
end ExperimentLib
