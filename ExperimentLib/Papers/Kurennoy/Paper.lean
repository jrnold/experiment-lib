/-
Index of Kurennoy, "EARL: Exposure- and Allocation-Reweighted Linear Estimator for Bipartite
Experiments with Partial Assignment" (arXiv:2609.31022v1, CC BY 4.0), by the paper's numbering.
Each numbered result with mathematical content has an alias pointing to the Lean result that
formalizes it. `docs/notes/kurennoy-proof-check.md` gives the verdicts and findings.

Not formalized:
* Assumption A6 (only its consequence, an invertible `Σ`, enters, through
  `isCalibrated_inv_mulVec`).
* The consistency and studentized-CLT claims of Theorem 3.5 (Steps 2 and 3).
* Theorem 3.6: only Step 1 of its proof, `variance_earlRV_strongNull`, is proved; neither of the
  theorem's conclusions is.
* Section 4 (simulations).
-/
module

public import ExperimentLib.Papers.Kurennoy.Bias
public import ExperimentLib.Papers.Kurennoy.CLT
public import ExperimentLib.Papers.Kurennoy.Examples
public import ExperimentLib.Papers.Kurennoy.Variance
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace Kurennoy
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "EARL: Exposure- and Allocation-Reweighted Linear Estimator for Bipartite \
    Experiments with Partial Assignment"
  authors := ["Alexey Kurennoy"]
  arxiv := "2609.31022"
  arxivVersion := 1
  license := "CC BY 4.0"
  formalPapers := .eligible
  linear := ["JRN-733"]
  note := "docs/notes/kurennoy-proof-check.md"
  folders := ["ExperimentLib/Papers/Kurennoy"]
  source := .latex
  review := .rederivation

/-! ### Assumptions -/

/-- A1: independent Bernoulli(`q`) allocations and Bernoulli(`p`) assignments. -/
@[paper_result "Assumption A1" (verdict := asStated)]
alias assumption_A1 := Assumption1
/-- A1 is satisfiable for every `q, p ∈ (0, 1)`: the product space of cells. -/
@[paper_witness "Assumption A1"]
alias witness_A1 := assumption1_witness
/-- A2: locality (i) and exclusion of would-be assignments (ii) of the conditional means. -/
@[paper_result "Assumption A2" (verdict := asStated)]
alias assumption_A2 := Assumption2
/-- A3: additivity of the conditional means across randomisation units. -/
@[paper_result "Assumption A3" (verdict := asStated)]
alias assumption_A3 := Assumption3
/-- A3*: `e_a = B₀ + B₁ G_a + B₂ F_a`. The remark that A3* implies A3 fails in the degenerate
graph with no randomisation units when `B₀ ≠ 0`; nothing in the paper depends on that case. -/
@[paper_result "Assumption A3*" (verdict := asStated) (severity := remark)]
alias assumption_A3_star := Assumption3Star
/-- A3* implies A2, as the paper remarks after A3*. -/
@[paper_result "Assumption A3*" (verdict := asStated) (severity := remark)]
alias assumption_A3_star_imp_A2 := Assumption3Star.assumption2
/-- A4: square-integrable outcomes with conditionally uncorrelated errors. -/
@[paper_result "Assumption A4" (verdict := asStated)]
alias assumption_A4 := Assumption4
/-- A4*: errors mutually independent and independent of `(S, Z)`. -/
@[paper_result "Assumption A4*" (verdict := asStated)]
alias assumption_A4_star := Assumption4Star
/-- A4* implies A4, for measurable square-integrable outcomes, as the paper states. -/
@[paper_result "Assumption A4*" (verdict := asStated)]
alias assumption_A4_star_imp := Assumption4Star.assumption4
/-- A5: `N Var(τ̂_EARL) > δ > 0` eventually. -/
@[paper_result "Assumption A5" (verdict := asStated)]
alias assumption_A5 := Assumption5
/-- A6 (a uniform eigenvalue bound `λ_N` on the monomial covariance matrices with
`d_A³ d_R³ = o(N λ_N²)`) is used only for the invertibility of `Σ`, which enters Theorem 3.5's
unbiasedness through `isCalibrated_inv_mulVec`, and for the rate in its unformalized consistency
step. -/
paper_not_formalized "Assumption A6"

/-! ### Section 3.2 -/

/-- At `q = 1` with full allocation, EARL equals Harshaw et al.'s ERL with exposure `H_a`. -/
@[paper_result "EARL at q = 1 (Section 3.2)" (verdict := asStated)]
alias earl_at_q_one := earl_one_eq_erl
/-- The same, in the second form of eq. (6). -/
@[paper_result "EARL at q = 1 (Section 3.2)" (verdict := asStated)]
alias earl_at_q_one_weights := earl_one_eq

/-- The Example: `GATE = N⁻¹ ∑_a |D(a)|`. -/
@[paper_result "Example (Section 3.2)" (verdict := asStated)]
alias example_sec_3_2_gate := example_gate
/-- The Example: EARL is unbiased whatever `α`. -/
@[paper_result "Example (Section 3.2)" (verdict := asStated)]
alias example_sec_3_2_earl := example_earl_unbiased
/-- The Example: the reduced-graph estimator has mean `q · GATE`. -/
@[paper_result "Example (Section 3.2)" (verdict := asStated)]
alias example_sec_3_2_drop := example_drop_biased

/-! ### Section 3.3 -/

/-- Proposition 3.1(a): `E[τ̂_c] = E[τ̂_EARL]` for every admissible model iff `q c(1) = 1`. -/
@[paper_result "Proposition 3.1" (verdict := asStated)]
alias prop_3_1_a_mean := prop_3_1_a
/-- Proposition 3.1(a), "in particular": unbiased for the GATE for every model iff `q c(1) = 1`. -/
@[paper_result "Proposition 3.1" (verdict := asStated)]
alias prop_3_1_a_unbiased := prop_3_1_a_gate
/-- Proposition 3.1(b): `Var(τ̂_c) = Var(τ̂_EARL) + c(0)² Var(τ̂_U)`. -/
@[paper_result "Proposition 3.1" (verdict := asStated)]
alias prop_3_1_b := variance_estCRV
/-- Proposition 3.1(b), consequence: EARL has the least variance in the unbiased class. -/
@[paper_result "Proposition 3.1" (verdict := asStated)]
alias prop_3_1_b_le := variance_earlRV_le

/-- Theorem 3.2(a): the bias bound by the mixed third derivatives of `μ`. -/
@[paper_result "Theorem 3.2" (verdict := asStated)]
alias thm_3_2_a := earl_bias_le
/-- Theorem 3.2(b): under A3, EARL is unbiased for the GATE. -/
@[paper_result "Theorem 3.2" (verdict := asStated)]
alias thm_3_2_b := earl_unbiased

/-- Remark 1: each `γ̂_a` is unbiased for `γ_a`. -/
@[paper_result "Remark 1" (verdict := asStated)]
alias remark_1_unbiased := remark_1

/-- Theorem 3.3: consistency under `d_R d_A³ = o(N)`. -/
@[paper_result "Theorem 3.3" (verdict := asStated)]
alias thm_3_3 := earl_consistent
/-- Theorem 3.3, the finite-`N` mean squared error bound of its proof. -/
@[paper_result "Theorem 3.3" (verdict := asStated)]
alias thm_3_3_mse := mse_earlRV_le

/-- Theorem 3.4: asymptotic normality. Proved as stated (on a probability space per `N`) with
the sharper constant `2√(2/π)` of the Chen–Shao bound for the paper's `√(26/π)`, and with the
closed-neighbourhood size `max(1, d_A d_R)`. -/
@[paper_result "Theorem 3.4" (verdict := asStated) (severity := remark)]
alias thm_3_4 := earl_asymptotically_normal
/-- Theorem 3.4, the finite-`N` Wasserstein bound `C √(d_R⁴ d_A¹⁰ / N)`. -/
@[paper_result "Theorem 3.4" (verdict := asStated) (severity := remark)]
alias thm_3_4_rate := earl_w1_le_rate
/-- Theorem 3.4, the dependency-graph Wasserstein bound with Lemma A.3 substituted. -/
@[paper_result "Theorem 3.4" (verdict := asStated) (severity := remark)]
alias thm_3_4_w1 := earl_w1_le

/-- Theorem 3.5: only the exact unbiasedness `E[V̂] = Var(τ̂_EARL)` is proved, for any calibrated
correction (`Σ c = u`); consistency and the studentized CLT are not formalized. -/
@[paper_result "Theorem 3.5" (verdict := partialProof) (severity := remark)]
alias thm_3_5_unbiased := integral_vHat
/-- Theorem 3.5: `E[V̂] = Var(τ̂_EARL)` with the paper's `c = Σ⁻¹ u`, for invertible `Σ`. -/
@[paper_result "Theorem 3.5" (verdict := partialProof) (severity := remark)]
alias thm_3_5_unbiased_inv := integral_vHat_inv
/-- Theorem 3.5: the paper's `c = Σ⁻¹ u` is calibrated whenever `Σ` is invertible. -/
@[paper_result "Theorem 3.5" (verdict := partialProof) (severity := remark)]
alias thm_3_5_inv := isCalibrated_inv_mulVec

/-- Theorem 3.6 (`V̂_RI / Var(τ̂_EARL) → 1` and the asymptotic size of the randomisation test
under the strong null) is not formalized: both conclusions need the re-randomisation layer, a
product space for the `J` Monte Carlo draws with conditional variances given the data, and a
Slutsky step. Only Step 1 of its proof is proved, as `variance_earlRV_strongNull`:
`Var(τ̂_EARL) = N⁻² ∑ E[φ_{a₁} φ_{a₂}] E[Y_{a₁} Y_{a₂}]` under the strong null. -/
paper_not_formalized "Theorem 3.6"

/-! ### Appendix A -/

/-- Lemma A.1(a): `E[Y_{a₁} Y_{a₂} | S, Z] = e_{a₁} e_{a₂}` for `a₁ ≠ a₂`. -/
@[paper_result "Lemma A.1" (verdict := asStated)]
alias lemma_A_1_a_alias := lemma_A_1_a
/-- Lemma A.1(b): units with disjoint neighbourhoods have uncorrelated unit errors. -/
@[paper_result "Lemma A.1" (verdict := asStated)]
alias lemma_A_1_b_alias := lemma_A_1_b
/-- Lemma A.2: `|φ_a| ≤ K_w`. -/
@[paper_result "Lemma A.2" (verdict := asStated)]
alias lemma_A_2 := abs_phi_le
/-- Lemma A.3: `E|γ̂_a - γ_a|^k ≤ (2K_w)^k E|Y_a|^k`. -/
@[paper_result "Lemma A.3" (verdict := asStated)]
alias lemma_A_3_alias := lemma_A_3
/-- Lemma A.4, in the Chebyshev form its proof gives, with a strict inequality in the event so
that the degenerate case `|Q| κ B = 0` is included. -/
@[paper_result "Lemma A.4" (verdict := asStated)]
alias lemma_A_4_alias := lemma_A_4

end Paper
end Kurennoy
end ExperimentLib
