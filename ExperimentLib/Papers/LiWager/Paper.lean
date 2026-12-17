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
functions: Lemma 2 for HT as an `L²` bound, and Theorem 4 for HT with the limiting variance as a
hypothesis, through Park & Wager's route (`Statistics/DesignBased/AnonymousInterference/`). The
graphon identification of the variance, the Hájek half of Theorem 4 and the indirect-effect CLT
(Theorem 6 and the random-matrix lemmas behind it) are not formalized.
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

/-! ### §2: setting -/

/-- Assumption 3 (anonymous interference): `i`'s treatment moves `j`'s outcome only if `j ∈ Nᵢ`. -/
@[paper_result "Assumption 3" (verdict := asStated)]
alias assumption_3_respects_graph := lw_respectsGraph
/-- Eq. `HT_unb`: HT is unbiased for `τ̄_DIR` under anonymous interference and Bernoulli(`π`). -/
@[paper_result "Eq. HT_unb" (verdict := asStated)]
alias eq_ht_unbiased := lw_ht_dir_unbiased

/-! ### §3: direct effects -/

/-- Proposition 1, direct part, as a finite-`n` bound `B π(1 − π)(1/n)∑ᵢ 1/Nᵢ`; the graphon
limits of the targets are not formalized. -/
@[paper_result "Proposition 1" (verdict := partialProof)]
alias prop_1_direct := abs_ade_sub_le
/-- Proposition 1, direct part, with the minimum degree: `O(B/minᵢ Nᵢ)`. -/
@[paper_result "Proposition 1" (verdict := partialProof)]
alias prop_1_direct_min := abs_ade_sub_le_of_minDeg
/-- Proposition 1, indirect part, as a finite-`n` bound `O(B/√minᵢ Nᵢ)`. -/
@[paper_result "Proposition 1" (verdict := partialProof)]
alias prop_1_indirect := abs_aie_sub_le

/-- Lemma 2, the exact seven-term decomposition of `τ̂ᴴᵀ − τ̄_DIR` (eq. `lemma2_major_decompose`);
the Hájek line centers at `E[R]` although the lemma is conditional on the graph and `f`, where
`E[Rᵢ]` is undefined and `R̄` is the natural centering; this is a presentational nit, since the
estimator changes by `O_p(1/n) ≲ δ` (finding 4). The minor tag is for the HT-only coverage. -/
@[paper_result "Lemma 2" (verdict := partialProof) (severity := minor)]
alias lemma_2_decomposition := htEst_sub_ade_decomp
/-- Lemma 2, the index swap `∑ⱼ (Mⱼ/Nⱼ − π)dⱼ = ∑ᵢ (Wᵢ − π)∑_{j ∈ Nᵢ} dⱼ/Nⱼ`. -/
@[paper_result "Lemma 2" (verdict := partialProof) (severity := minor)]
alias lemma_2_index_swap := lw_index_swap_of_nonempty
/-- Lemma 2 for HT: the remainder's second moment is `O(δ²)`, `δ` as in eq. `delta`. -/
@[paper_result "Lemma 2" (verdict := partialProof) (severity := minor)]
alias lemma_2_ht := E_htEst_remainder_sq_le
/-- Lemma 2 for HT in `O_p(δ)` form (Chebyshev). -/
@[paper_result "Lemma 2" (verdict := partialProof) (severity := minor)]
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

/-- Theorem 4 (HT), conditional on the graph, with the limiting variance as a hypothesis. -/
@[paper_result "Theorem 4" (verdict := conditional) (severity := minor)]
alias thm_4_ht := htEst_clt_of_tendsto_var
/-- Theorem 4: Li & Wager's `Mᵢ/Nᵢ` is Park & Wager's share, so their Theorem 1 machinery
applies. -/
@[paper_result "Theorem 4" (verdict := conditional) (severity := minor)]
alias thm_4_bridge := fracTreated_eq_share
/-- Theorem 4: `Rᵢ + Qᵢ` is Park & Wager's `ψᵢ`. -/
@[paper_result "Theorem 4" (verdict := conditional) (severity := minor)]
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
@[paper_result "Proposition 5" (verdict := corrected) (severity := moderate)]
alias prop_5_relabel := lw_sum_mul_nbrDev
/-- Proposition 5, repaired leading term: its variance is `∑ᵢ Aᵢ²/(n²π(1 − π))`. -/
@[paper_result "Proposition 5" (verdict := corrected) (severity := moderate)]
alias prop_5_linear_variance := lw_var_linear_term
/-- Proposition 5: the exact split of `τ̂ᵁ_IND` into linear, bilinear and remainder terms. -/
@[paper_result "Proposition 5" (verdict := corrected) (severity := moderate)]
alias prop_5_decomposition := lw_uInd_decomp
/-- Proposition 5: on a path of three units the proof's weight and the display differ from the exact
variance (off by `2` or `1/2`); this is a finite-`n` illustration, and the `Kₙ` limit below is the
actual counterexample to the asymptotic proposition. -/
@[paper_result "Proposition 5" (verdict := corrected) (severity := moderate)]
alias prop_5_counterexample := lw_unbiased_rate_counterexample
/-- Proposition 5: on `Kₙ` with constant outcomes the limit is `c²/(π(1 − π))`, not `ν = c²`. The
paper's claim `Var(τ̂ᵁ_TOT) ~ ν nρₙ²` fails the same way, since `τ̂ᵁ_TOT = τ̂ᵁ_IND +` the HT term
and HT's variance is `O(1/n)`. -/
@[paper_result "Proposition 5" (verdict := corrected) (severity := moderate)]
alias prop_5_complete_limit := lw_unbiased_rate_complete_tendsto
/-- Proposition 5: `c²/(π(1 − π)) ≠ c²` for `c ≠ 0`. -/
@[paper_result "Proposition 5" (verdict := corrected) (severity := moderate)]
alias prop_5_limit_ne := lw_unbiased_rate_ne
/-- The hypotheses of `lw_unbiased_rate_complete_tendsto` are satisfiable. -/
@[paper_witness "Proposition 5"]
alias witness_prop_5 := ExperimentLib.LiWagerWitness.witness_prop_5_complete_limit

/-! ### §5: variance inflation -/

/-- Eq. `CS_bound`: `V ≤ V₀ + 2√(V₀ E Q²) + E Q²`. -/
@[paper_result "Eq. CS_bound" (verdict := asStated)]
alias eq_cs_bound := lw_cs_bound
/-- Example 1: additive interference gives `Q = 0`. -/
@[paper_result "Example 1" (verdict := asStated)]
alias example_1 := lwQ_eq_zero_of_additive
/-- Example 2 needs `φ = E[f′(1, π) − f′(0, π) | U]` sign-definite (`φ ≥ 0` or, by symmetry,
`φ ≤ 0`): a counterexample with `φ = (1, −1)`. -/
@[paper_result "Example 2" (verdict := corrected) (severity := minor)]
alias example_2_counterexample := exQ_sq_bound_fails_of_neg_phi
/-- Example 2, eq. `disjoint_bound`, on a step graphon with `φ ≥ 0` added (the case `φ ≤ 0` is
symmetric and not proved separately). -/
@[paper_result "Example 2" (verdict := corrected) (severity := minor)]
alias example_2_bound := half_E_exQ_sq_le
/-- Non-vacuity: Example 2's repaired bound on two cells. -/
@[paper_witness "Example 2"]
alias example_2_witness := LiWagerWitness.witness_half_E_exQ_sq_le

/-! ### Appendix -/

/-- Proposition 32, the variance identity in its proof (the proof drops a harmless `π(1 − π)`). -/
@[paper_result "Proposition 32" (verdict := partialProof) (severity := nit)]
alias prop_32_identity := lw_var_identity

/-- Lemma 24: `E[(∑ᵢ (Mᵢ − πNᵢ)aᵢ)²] = π(1 − π)‖Ea‖²` exactly, so the sum is `O_p(‖Ea‖)`. -/
@[paper_result "Lemma 24" (verdict := asStated)]
alias lemma_24 := E_sq_sum_nbrDev_mul_eq

/-! ### Not formalized -/

/-- The population-level CLT (eq. `CLT_DIR_POP`) and the graphon form of `V` in Theorem 4: random
graphons and the identification of the variance limit. -/
paper_not_formalized "Eq. CLT_DIR_POP"
/-- Theorem 4 for Hájek: a ratio estimator; the linearization with coefficient `Rᵢ − R̄ + Qᵢ` is
worked out in the note but not formalized; centering at `E[R]` is a presentational nit (an
`O_p(1/n)` change to the estimator). The appendix's last display writes `E[Q²]` for
`(EQ)²`. -/
paper_not_formalized "Theorem 4 (Hájek)" (severity := nit)
/-- The CLT for the PC-balancing estimator of the indirect effect in sparse rank-`r` graphons:
random-matrix concentration, eigenvector perturbation and Ross's local-dependence Stein CLT. -/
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
paper_not_formalized "Lemma 22"
/-- Spectral closeness of the graphon and its empirical kernel matrix (random matrices). -/
paper_not_formalized "Lemma 23"
/-- Operator-norm bounds on the adjacency matrix (random matrices). -/
paper_not_formalized "Lemma 25"
/-- Closeness of the empirical eigenvalues and eigenvectors to the graphon's (random matrices). -/
paper_not_formalized "Lemma 26"
/-- Eigenvector alignment for distinct eigenvalues (random matrices). -/
paper_not_formalized "Lemma 27"
/-- `‖E(ψ̂ᴿₖ − ψₖ)‖ = O_p(nρₙ)` (random matrices). -/
paper_not_formalized "Lemma 28"
/-- The rotation identity `∑ₖ β̂ₖψ̂ₖᵢ = ∑ₖ β̂ᴿₖψ̂ᴿₖᵢ` and the rates of `β̂ₖ` (random matrices). -/
paper_not_formalized "Lemma 29"
/-- `F` (the thinned graph) is close to `E` in mean square (random graphs). -/
paper_not_formalized "Lemma 30"
/-- Ross's Stein-method CLT under local dependence, cited. -/
paper_not_formalized "Theorem 31"
/-- The star graphon: `ηE[Q²] → (Eφ)²` as `η → 0`, checked by hand and numerically. -/
paper_not_formalized "Example 3"
/-- PC balancing; eq. `PC_oracle` writes `β̃_l` for `β̃_k`. -/
paper_not_formalized "Procedure 1" (severity := nit)
/-- The sensitivity analysis of Duflo et al.: "standard error 0.99" and `V₀ = 4 × 473 × 0.99²`
are typos for `0.099`; the other numbers are checked in Python. -/
paper_not_formalized "§5 sensitivity analysis" (severity := nit)

end Paper
end LiWager
end ExperimentLib
