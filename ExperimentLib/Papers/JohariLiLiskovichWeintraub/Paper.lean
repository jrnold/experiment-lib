/-
Index of Johari, Li, Liskovich and Weintraub, "Experimental Design in Two-Sided Platforms: An
Analysis of Bias" (arXiv:2002.05670v5; Management Science 68(10), 2022), by the paper's
numbering. Theorems, propositions, corollaries and lemmas have separate counters numbered through
the paper (INFORMS `TheoremsNumberedThrough`); the appendix lemmas are Lemmas 1 to 3.
`docs/notes/johari-li-liskovich-weintraub-proof-check.md` gives the verdicts.

This is the two-sided randomization paper, not Johari, Koomen, Pekelis and Walsh on always-valid
inference (`Papers/JohariKoomenPekelisWalsh`).

Not formalized: Proposition 1 (ODE well-posedness), the global asymptotic stability part of
Theorem 1, Theorem 2 (Kurtz mean-field limit), the transient estimators, the TSRI heuristics and
Appendix Lemmas 1 to 3.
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

/-- Theorem 1: a steady state of (9) exists (Knaster–Tarski on the box `S`). Global asymptotic
stability and the convex-program characterization are not proved. -/
@[paper_result "Theorem 1" (verdict := partialProof)]
alias thm_1_exists := Prim.exists_isSteady
/-- Theorem 1: the steady state is unique (a max-ratio argument). -/
@[paper_result "Theorem 1" (verdict := partialProof)]
alias thm_1_unique := Prim.isSteady_unique
/-- Theorem 1: the steady state is interior, `0 < s*(θ) < ρ(θ)`. -/
@[paper_result "Theorem 1" (verdict := partialProof)]
alias thm_1_interior := Prim.steady_mem_Ioo

/-- Proposition 2 (`λ/τ → 0`), steps 1 to 3: the steady state tends to `ρ`, along any filter and
with `φ`, `ρ` allowed to move. -/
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

/-- Theorem 3: CR is unbiased in the demand-constrained limit. "Generically nonzero" LR bias is
formalized as a positive limit under a positive intervention (Proposition 4). -/
@[paper_result "Theorem 3" (verdict := partialProof) (severity := remark)]
alias thm_3_cr := Market.cr_unbiased_demand
/-- Theorem 3: LR is biased in the demand-constrained limit under a positive intervention. -/
@[paper_result "Theorem 3" (verdict := partialProof) (severity := remark)]
alias thm_3_lr := Market.lr_biased_demand

/-- Theorem 4: LR is unbiased in the supply-constrained limit (after scaling by `τ`). -/
@[paper_result "Theorem 4" (verdict := partialProof) (severity := remark)]
alias thm_4_lr := Market.lr_unbiased_supply
/-- Theorem 4: `GTE/τ → 0`. -/
@[paper_result "Theorem 4" (verdict := partialProof) (severity := remark)]
alias thm_4_gte := Market.gte_div_tau_tendsto_zero
/-- Theorem 4: the LR estimate scaled by `τ` tends to `0`. -/
@[paper_result "Theorem 4" (verdict := partialProof) (severity := remark)]
alias thm_4_lr_zero := Market.lr_div_tau_tendsto_zero
/-- Theorem 4: CR is biased in the supply-constrained limit under a positive intervention. -/
@[paper_result "Theorem 4" (verdict := partialProof) (severity := remark)]
alias thm_4_cr := Market.cr_biased_supply

/-- Proposition 4 (1): under a positive intervention the limiting LR bias is positive. -/
@[paper_result "Proposition 4" (verdict := asStated)]
alias prop_4_lr := Market.lrBiasDemand_pos
/-- Proposition 4 (2): under a positive intervention the limiting CR bias is positive. -/
@[paper_result "Proposition 4" (verdict := asStated)]
alias prop_4_cr := Market.crBiasSupply_pos

/-- Corollary 1 with the design (26), demand side: the TSRN bias scaled by `λ` tends to `0`.
Propositions 2 and 3 control only scaled rates, so the paper's unscaled claim does not follow
from them when `λ` and `τ` both diverge. -/
@[paper_result "Corollary 1" (verdict := partialProof) (severity := minor)]
alias cor_1_demand := Market.tsrn_unbiased_demand
/-- Corollary 1, supply side: the TSRN bias scaled by `τ` tends to `0`. -/
@[paper_result "Corollary 1" (verdict := partialProof) (severity := minor)]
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
/-- Theorem 3 applied to the homogeneous market in the demand limit: CR unbiased, LR biased. -/
@[paper_witness "Theorem 3"]
alias witness_thm_3_applied := WitnessApplied.thm_3_model
/-- Theorem 4 applied to the homogeneous market in the supply limit: LR unbiased, CR biased. -/
@[paper_witness "Theorem 4"]
alias witness_thm_4_applied := WitnessApplied.thm_4_model

/-- Proposition 4 applies: the LR bias is positive. -/
@[paper_witness "Proposition 4"]
alias witness_prop_4 := Witness.witness_lrBiasDemand_pos

/-- Corollary 1 applies on the demand side. -/
@[paper_witness "Corollary 1"]
alias witness_cor_1_demand := Witness.witness_tsrn_demand

/-- Corollary 1 applies on the supply side. -/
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
