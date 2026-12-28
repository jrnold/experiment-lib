/-
Index of Li & Wager, "Random graph asymptotics for treatment effect estimation under network
interference" (arXiv:2007.13302v6), by the paper's numbering. Propositions, lemmas, theorems,
corollaries and conjectures share one counter, and the appendix continues it: Proposition 1
(`prop:estimands`), Lemma 2 (`lemm:direct`), Proposition 3 (`prop:function_mi_ni`), Theorem 4
(`theo:directCLT`), Proposition 5 (`prop:unbiased_rate`), Theorem 6 (`theo:IND_CLT`), Corollary 7,
Lemma 8 (`lemm:a_psi_close`), Propositions 9–14, Lemmas 15–30, Theorem 31 (cited) and
Proposition 32 (`prop:var_estimator`). Assumptions 1–5, Examples 1–3 and Procedure 1 have their own
counters.

The direct-effect results are formalized design-based, conditional on the graph and the outcome
functions: Lemma 2 for HT as an `L²` bound, and Theorem 4 for HT with the convergence of the
variance as a hypothesis (a step the paper proves), through Park & Wager's route
(`Statistics/DesignBased/AnonymousInterference/`). The variance comparison, eq. `CS_bound` and
Examples 1 and 2 are for general random variables or graphons. The graphon identification of the
variance, the Hájek half of Theorem 4 and the indirect-effect CLT (Theorem 6 and the random-matrix
lemmas behind it) are not formalized.
`docs/notes/li-wager-proof-check.md` gives the verdicts.

Each alias carries a `paper_result` or `paper_witness` tag for the results index
(`lake exe results_index`, `docs/notes/results-index.md`); the results without Lean content are
recorded with `paper_not_formalized`.
-/
module

public import ExperimentLib.Papers.LiWager.Witness
public import ExperimentLib.Papers.LiWager.Estimands
public import ExperimentLib.Papers.LiWager.UnbiasedRate
public import ExperimentLib.Papers.LiWager.VarianceAlgebra
public import ExperimentLib.Papers.LiWager.Graphon
public import ExperimentLib.Papers.LiWager.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace LiWager
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Random graph asymptotics for treatment effect estimation under network interference"
  authors := ["Shuangning Li", "Stefan Wager"]
  arxiv := "2007.13302"
  arxivVersion := 6
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := ["JRN-654"]
  note := "docs/notes/li-wager-proof-check.md"
  folders := ["ExperimentLib/Papers/LiWager"]
  source := .latex
  review := .rederivation

/-! ### §2: setting -/

/-- Assumption 3 (anonymous interference): `Yᵢ(w) = fᵢ(wᵢ, Mᵢ/Nᵢ)`, with `0/0 = 0`. The i.i.d.
sampling of `(Uᵢ, fᵢ)` is not part of the definition: the results here fix the graph and `f`. -/
@[paper_result "Assumption 3" (verdict := asStated) (scope := definition)]
alias assumption_3 := anonOutcome
/-- Under Assumption 3, `i`'s treatment moves `j`'s outcome only if `j ∈ Nᵢ`. -/
@[paper_result "Assumption 3" (verdict := asStated) (scope := definition)]
alias assumption_3_respects_graph := lw_respectsGraph
/-- Eq. `HT_unb`: HT is unbiased for `τ̄_DIR` under Bernoulli assignment, for arbitrary potential
outcomes. -/
@[paper_result "Eq. HT_unb" (verdict := asStated)]
alias eq_ht_unbiased := hlw_ht_ade_unbiased

/-! ### §3: direct effects -/

/-- Proposition 1, direct part, as a finite-`n` bound `B π(1 − π)(1/n)∑ᵢ 1/Nᵢ`; the graphon
limits of the targets are not formalized. -/
@[paper_result "Proposition 1" (verdict := partialProof)]
alias prop_1_direct := abs_ade_sub_le
/-- Proposition 1, direct part, with the minimum degree: `O(B/minᵢ Nᵢ)`. -/
@[paper_result "Proposition 1" (verdict := partialProof)]
alias prop_1_direct_min := abs_ade_sub_le_of_minDeg
/-- Proposition 1, indirect part, as a finite-`n` bound: the average over `j` of
`B(2√(π(1 − π)/Nⱼ) + 2/Nⱼ)`, which is `O(B/√minᵢ Nᵢ)`. -/
@[paper_result "Proposition 1" (verdict := partialProof)]
alias prop_1_indirect := abs_aie_sub_le

/-- Lemma 2, the exact seven-term decomposition of `τ̂ᴴᵀ − τ̄_DIR` (eq. `lemma2_major_decompose`).
Only the HT line is formalized. Two nits: the Hájek line centers at `E[R]`, undefined given `f`
(finding 4), and the bound on the sixth term passes through a false inequality (finding 5). -/
@[paper_result "Lemma 2" (verdict := partialProof) (severity := nit)]
alias lemma_2_decomposition := htEst_sub_ade_decomp
/-- Lemma 2, the index swap `∑ⱼ (Mⱼ/Nⱼ − π)dⱼ = ∑ᵢ (Wᵢ − π)∑_{j ∈ Nᵢ} dⱼ/Nⱼ`. -/
@[paper_result "Lemma 2" (verdict := partialProof) (severity := nit)]
alias lemma_2_index_swap := lw_index_swap_of_nonempty
/-- Lemma 2 for HT: the remainder's second moment is `O(δ²)`, `δ` as in eq. `delta`. -/
@[paper_result "Lemma 2" (verdict := partialProof) (severity := nit)]
alias lemma_2_ht := E_htEst_remainder_sq_le
/-- Lemma 2 for HT in `O_p(δ)` form (Chebyshev). -/
@[paper_result "Lemma 2" (verdict := partialProof) (severity := nit)]
alias lemma_2_ht_prob := Pr_htEst_remainder_ge_le
/-- Non-vacuity: Lemma 2 (HT) on `K₃`. -/
@[paper_witness "Lemma 2"]
alias lemma_2_witness := LiWagerWitness.witness_E_htEst_remainder_sq_le

/-- Proposition 3 as a second-moment bound `E[(∑(Wᵢ − π)αᵢ)²] ≤ ∑(π(1 − π) + Nᵢ)cᵢ`. -/
@[paper_result "Proposition 3" (verdict := asStated)]
alias prop_3_sq := E_sq_sum_dev_mul_frac_le
/-- Proposition 3: `Sₙ = O_p(B/√(n minᵢ Nᵢ))`. -/
@[paper_result "Proposition 3" (verdict := asStated)]
alias prop_3 := avg_dev_mul_frac_bounds

/-- Theorem 4 (HT), conditional on the graph. Three things the paper proves or derives from
the graphon are hypotheses: the convergence of the variance, `minᵢ Nᵢ ≥ c′nρₙ`, and
`∑Nᵢ⁴ ≤ C′n⁵ρₙ⁴` (stronger than the paper's second moment). The paper's proof bounds the
degree-fluctuation term by `CB²/(n²ρₙ²)`, which is false (a term of order `B²/n` is missing); the
theorem's conclusion survives (finding 3). -/
@[paper_result "Theorem 4" (verdict := partialProof) (severity := minor)]
alias thm_4_ht := htEst_clt_of_tendsto_var
/-- Theorem 4: Li & Wager's `Mᵢ/Nᵢ` is Park & Wager's share, so their Theorem 1 machinery
applies. -/
@[paper_result "Theorem 4" (verdict := partialProof) (severity := minor)]
alias thm_4_bridge := fracTreated_eq_share
/-- Theorem 4: `Rᵢ + Qᵢ` is Park & Wager's `ψᵢ`. -/
@[paper_result "Theorem 4" (verdict := partialProof) (severity := minor)]
alias thm_4_psi := lw_psi_eq
/-- Non-vacuity: Theorem 4 (HT) on `Kₙ`, `π = 1/2`, limit `N(0, 1)`. -/
@[paper_witness "Theorem 4"]
alias thm_4_witness := LiWagerWitness.witness_htEst_clt

/-- Theorem 4's two forms of the Hájek variance agree: `Var(R + Q) + (EQ)² = Var R + 2Cov + EQ²`. -/
@[paper_result "Theorem 4: variance comparison" (verdict := asStated)]
alias thm_4_hajek_var := lw_hajek_var_eq
/-- Theorem 4: Hájek's variance is at most HT's iff `(EQ)² ≤ (E[R + Q])²`. -/
@[paper_result "Theorem 4: variance comparison" (verdict := asStated)]
alias thm_4_hajek_le_ht := lw_hajek_le_ht_iff

/-! ### §4: indirect and total effects -/

/-- §4.1, eq. `tau_ind_unbiased_def`: `τ̂ᵁ_TOT = τ̂ᴴᵀ_DIR + τ̂ᵁ_IND`. -/
@[paper_result "§4.1" (verdict := asStated)]
alias sec_4_1_split := lw_uTot_eq_ht_add_uInd
/-- §4.1: `τ̂ᵁ_IND` is unbiased for `τ̄_IND`. -/
@[paper_result "§4.1" (verdict := asStated)]
alias sec_4_1_ind_unbiased := lw_uInd_unbiased
/-- §4.1: `τ̂ᵁ_TOT` is unbiased for `d/dπ E_π[Ȳ]`. -/
@[paper_result "§4.1" (verdict := asStated)]
alias sec_4_1_tot_unbiased := lw_uTot_unbiased
/-- §4.1 under Assumption 3: both unbiasedness claims. -/
@[paper_result "§4.1" (verdict := asStated)]
alias sec_4_1_anon := lw_unbiased_anon
/-- Eq. `tau_tot_unbiased`: `τ̂ᵁ_TOT` is the derivative of `V̂(π′)` at `π′ = π`. -/
@[paper_result "§4.1" (verdict := asStated)]
alias sec_4_1_derivative := lw_hasDerivAt_vHat

/-- Proposition 5: the proof's weight on `Wᵢ − π` is `Aᵢ = ∑_{j ∈ Nᵢ} bⱼ`, not `bᵢNᵢ`. -/
@[paper_result "Proposition 5" (verdict := falseCounterexample) (severity := moderate)]
alias prop_5_relabel := lw_sum_mul_nbrDev
/-- Proposition 5: the variance of the leading term is `∑ᵢ Aᵢ²/(n²π(1 − π))`. -/
@[paper_result "Proposition 5" (verdict := falseCounterexample) (severity := moderate)]
alias prop_5_linear_variance := lw_var_linear_term
/-- Proposition 5: the exact split of `τ̂ᵁ_IND` into linear, bilinear and remainder terms. -/
@[paper_result "Proposition 5" (verdict := falseCounterexample) (severity := moderate)]
alias prop_5_decomposition := lw_uInd_decomp
/-- Proposition 5: on a path of three units the proof's weight and the display differ from the exact
variance (off by `2` or `1/2`); this is a finite-`n` illustration, and the `Kₙ` limit below is the
actual counterexample to the asymptotic proposition. -/
@[paper_result "Proposition 5" (verdict := falseCounterexample) (severity := moderate)]
alias prop_5_counterexample := lw_unbiased_rate_counterexample
/-- Proposition 5: on `Kₙ` with constant outcomes `c`, where the paper's `ν` is `c²`,
`Var(τ̂ᵁ_IND)/(nρₙ²) → c²/(π(1 − π))`. The rate `nρₙ²` is right and the constant is not; the
corrected constant for general outcomes is derived by hand only (finding 1). -/
@[paper_result "Proposition 5" (verdict := falseCounterexample) (severity := moderate)]
alias prop_5_complete_limit := lw_unbiased_rate_complete_tendsto
/-- Proposition 5: the claim for `Var(τ̂ᵁ_TOT)` fails with the same limit `c²/(π(1 − π))`. -/
@[paper_result "Proposition 5" (verdict := falseCounterexample) (severity := moderate)]
alias prop_5_total_limit := lw_unbiased_rate_complete_total_tendsto
/-- Proposition 5: `c²/(π(1 − π)) ≠ c²` for `c ≠ 0`. -/
@[paper_result "Proposition 5" (verdict := falseCounterexample) (severity := moderate)]
alias prop_5_limit_ne := lw_unbiased_rate_ne
/-- The hypotheses of `lw_unbiased_rate_complete_tendsto` are satisfiable. -/
@[paper_witness "Proposition 5"]
alias witness_prop_5 := ExperimentLib.LiWagerWitness.witness_prop_5_complete_limit

/-! ### §5: variance inflation -/

/-- Eq. `CS_bound`: `V ≤ V₀ + 2√(V₀ E Q²) + E Q²`. -/
@[paper_result "Eq. CS_bound" (verdict := asStated)]
alias eq_cs_bound := lw_cs_bound
/-- Example 1: additive interference gives `Q = 0`, hence `V = V₀`, for every graphon. -/
@[paper_result "Example 1" (verdict := asStated)]
alias example_1 := graphonQ_eq_zero_of_additive
/-- Example 1 at finite `n`: `Qᵢ = 0` on every graph when `fⱼ'(1, π) = fⱼ'(0, π)`. -/
@[paper_result "Example 1" (verdict := asStated)]
alias example_1_graph := lwQ_eq_zero_of_additive
/-- Example 2 as printed is false when `φ = E[f′(1, π) − f′(0, π) | U]` changes sign: a
counterexample with `φ = (1, −1)`. -/
@[paper_result "Example 2" (verdict := corrected) (severity := minor)]
alias example_2_counterexample := exQ_sq_bound_fails_of_neg_phi
/-- Example 2, eq. `disjoint_bound`, with the condition that `φ` has one sign added. -/
@[paper_result "Example 2" (verdict := corrected) (severity := minor)]
alias example_2_repair := half_integral_comQ_sq_le
/-- Example 2 on a step graphon with `φ ≥ 0`, the setting of the counterexample. -/
@[paper_result "Example 2" (verdict := corrected) (severity := minor)]
alias example_2_bound := half_E_exQ_sq_le
/-- Non-vacuity: the repaired bound for `G ≡ 1/2` on `[0, 1]`. -/
@[paper_witness "Example 2"]
alias example_2_repair_witness := LiWagerWitness.witness_half_integral_comQ_sq_le
/-- Non-vacuity: the step-graphon bound on two cells. -/
@[paper_witness "Example 2"]
alias example_2_witness := LiWagerWitness.witness_half_E_exQ_sq_le

/-! ### Appendix -/

/-- Proposition 32's convergence in probability is not formalized; this is the variance identity its
proof starts from. One bound in the proof writes `=` for `≤`, harmlessly. -/
@[paper_result "Proposition 32" (verdict := notFormalized) (severity := nit)]
alias prop_32_identity := lw_var_identity

/-- Lemma 24: `E[(∑ᵢ (Mᵢ − πNᵢ)aᵢ)²] = π(1 − π)‖Ea‖²` exactly; by Chebyshev the sum is
`O_p(‖Ea‖)`. -/
@[paper_result "Lemma 24" (verdict := asStated)]
alias lemma_24 := E_sq_sum_nbrDev_mul_eq

/-! ### Not formalized -/

/-- The population-level CLT (eq. `CLT_DIR_POP`) and the graphon form of `V` in Theorem 4: random
graphons and the identification of the variance limit. -/
paper_not_formalized "Eq. CLT_DIR_POP"
/-- Theorem 4 for Hájek: a ratio estimator; the linearization with coefficient `Rᵢ − R̄ + Qᵢ` is
worked out in the note but not formalized; centering at `E[R]` is a presentational nit (an
`O_p(1/n)` change to the estimator). Two final displays of the appendix write `E[Q²]` for
`(EQ)²`. -/
paper_not_formalized "Theorem 4 (Hájek)" (severity := nit)
/-- The CLT for the PC-balancing estimator of the indirect effect in sparse rank-`r` graphons:
random-matrix concentration, eigenvector perturbation and Ross's local-dependence Stein CLT. The
main tools exist upstream (the note's "Upstream search"); assembling them is not done. -/
paper_not_formalized "Theorem 6"
/-- The PC-balancing estimator is asymptotically normal around the total effect (from Theorem 6). -/
paper_not_formalized "Corollary 7"
/-- Closeness of the estimated and population eigenvectors (random matrices). -/
paper_not_formalized "Lemma 8"
/-- The second term in the proof of Theorem 6 is `τ_IND + O_p(Bρₙ)` (random graphs). -/
paper_not_formalized "Proposition 9"
/-- A remainder bound in the proof of Theorem 6 (relies on Lemma 8). -/
paper_not_formalized "Proposition 10"
/-- A remainder bound in the proof of Theorem 6 (relies on Lemma 8). -/
paper_not_formalized "Proposition 11"
/-- A remainder bound in the proof of Theorem 6 (relies on Lemma 8). -/
paper_not_formalized "Proposition 12"
/-- The summary bound of Theorem 6's proof; its `ξⱼ` writes `fᵢ` for `fⱼ`. -/
paper_not_formalized "Proposition 13" (severity := nit)
/-- The leading-term CLT; `σ²_IND` is checked exactly by hand and in Python. -/
paper_not_formalized "Proposition 14"
/-- Concentration of `Mᵢ` and `Nᵢ` under the graphon model (random graphs). -/
paper_not_formalized "Lemma 15"
/-- Expectations of the edge indicators `Eᵢⱼ` (graphons). -/
paper_not_formalized "Lemma 16"
/-- Common-neighbor counts are small (random graphs); `γᵢⱼ = ∑ₖ EᵢₖEᵢⱼ` is a typo for
`EᵢₖEⱼₖ`. Park & Wager's `sum_gamma_eq` gives the deterministic identity `∑ᵢⱼ γᵢⱼ = ∑ₖ Nₖ²` used in
`lemma_2_ht`. -/
paper_not_formalized "Lemma 17" (severity := nit)
/-- A covariance inequality for nonnegative variables with independence structure. -/
paper_not_formalized "Lemma 18"
/-- Finite higher moments of `G(Uᵢ, Uⱼ)` under the Bernstein condition (graphons). -/
paper_not_formalized "Lemma 19"
/-- Decompositions of sums over index tuples, used for Theorem 6's moment bounds. -/
paper_not_formalized "Lemma 20"
/-- Cross terms vanish in expectation for i.i.d. node and edge variables. -/
paper_not_formalized "Lemma 21"
/-- A Bernstein-type moment bound. -/
paper_not_formalized "Lemma 22" (scope := cited)
/-- Moments and tail of `G(U₁, U₂)`, and `E|G − Gₙ/ρₙ|^m`, under the Bernstein condition. -/
paper_not_formalized "Lemma 23"
/-- Operator-norm bounds on the adjacency matrix (random matrices). -/
paper_not_formalized "Lemma 25"
/-- Closeness of the empirical eigenvalues and eigenvectors to the graphon's (random matrices). -/
paper_not_formalized "Lemma 26"
/-- Rates of the eigenvalues of `E`, `E[E | U]` and the kernel matrix, and their gaps. -/
paper_not_formalized "Lemma 27"
/-- `‖E(ψ̂ᴿₖ − ψₖ)‖ = O_p(nρₙ)` (random matrices). -/
paper_not_formalized "Lemma 28"
/-- The rotation identity `∑ₖ β̂ₖψ̂ₖᵢ = ∑ₖ β̂ᴿₖψ̂ᴿₖᵢ` and the rates of `β̂ₖ` (random matrices). -/
paper_not_formalized "Lemma 29"
/-- `F = E + Δ`, `Δ = (ρₙG − 1)1{ρₙG > 1}`, is close to `E` in mean square (random graphs). -/
paper_not_formalized "Lemma 30"
/-- Ross's Stein-method CLT under local dependence, cited. PaperLib has it for `σ = 1` and fourth
moments: `ProbabilityTheory.wassersteinEDist_one_localDependence_variance_le`. -/
paper_not_formalized "Theorem 31" (scope := cited)
/-- The star graphon: `ηE[Q²] → (Eφ)²` as `η → 0`, checked by hand and numerically. -/
paper_not_formalized "Example 3"
/-- PC balancing; eq. `PC_oracle` writes `β̃_l` for `β̃_k`. -/
paper_not_formalized "Procedure 1" (severity := nit) (scope := definition)
/-- The sensitivity analysis of Duflo et al.: "standard error 0.99" and `V₀ = 4 × 473 × 0.99²`
are typos for `0.099`, the test writes `Φ(1 − α/2)` for `Φ⁻¹(1 − α/2)`, and eq. `dir_recap` centers
at `τ̄_DIR` where `σ₀²` belongs to `τ_DIR`; the other numbers are checked in Python. -/
paper_not_formalized "§5 sensitivity analysis" (severity := nit) (scope := numerical)

end Paper
end LiWager
end ExperimentLib
