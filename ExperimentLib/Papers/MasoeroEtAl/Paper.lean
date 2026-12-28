/-
Index of Masoero, Vijaykumar, Richardson, McQueen, Rosen, Burdick, Bajari & Imbens, "Multiple
Randomization Designs: Estimation and Inference with Interference" (arXiv:2112.13495v4): the
paper's results, by its numbering. Each alias points to a Lean result in this directory and
carries a `paper_result` tag (label, verdict, severity of the finding) for the results index
(`lake exe results_index`, `docs/notes/results-index.md`).
`docs/notes/masoero-mrd-proof-check.md` gives the verdicts and findings in prose.
-/
module

public import ExperimentLib.Papers.MasoeroEtAl.Witness
public import ExperimentLib.Papers.MasoeroEtAl.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib.MasoeroEtAl
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Multiple Randomization Designs: Estimation and Inference with Interference"
  authors := ["Lorenzo Masoero", "Suhas Vijaykumar", "Thomas Richardson", "James McQueen",
    "Ido Rosen", "Brian Burdick", "Pat Bajari", "Guido Imbens"]
  arxiv := "2112.13495"
  arxivVersion := 4
  license := "arXiv non-exclusive distribution license 1.0"
  source := .latex
  formalPapers := .ineligible
  linear := ["JRN-701"]
  note := "docs/notes/masoero-mrd-proof-check.md"
  folders := ["ExperimentLib/Papers/MasoeroEtAl"]
  review := .rederivation

/-! ### §2: interference assumptions -/

/-- Assumption 2.1 (no interference): `y_ij(w)` depends on `w` only through `w_ij`. -/
@[paper_result "Assumption 2.1" (verdict := asStated) (scope := definition)]
alias assumption_2_1 := ExperimentLib.MasoeroEtAl.StrongNoInterference
/-- Assumption 2.2 (no buyer interference). -/
@[paper_result "Assumption 2.2" (verdict := asStated) (scope := definition)]
alias assumption_2_2 := ExperimentLib.MasoeroEtAl.NoBuyerInterference
/-- Assumption 2.3 (no seller interference). -/
@[paper_result "Assumption 2.3" (verdict := asStated) (scope := definition)]
alias assumption_2_3 := ExperimentLib.MasoeroEtAl.NoSellerInterference
/-- Assumption 2.4 (local interference): `y_ij(w)` depends on `w_ij`, the number of treated
pairs in row `i` and in column `j` (the paper uses the fractions, the same thing for fixed
`I`, `J`). -/
@[paper_result "Assumption 2.4" (verdict := asStated) (scope := definition)]
alias assumption_2_4 := ExperimentLib.MasoeroEtAl.LocalInterference
/-- No interference implies local interference. -/
@[paper_result "Assumption 2.4" (verdict := asStated) (scope := definition)]
alias assumption_2_4_of_2_1 := ExperimentLib.MasoeroEtAl.localInterference_of_strong

/-- Example 2.5: the equilibrium revenue `y_ij` satisfies local interference. The final formula
is right; an intermediate first-order condition drops the bracket `(m_ij + η w_ij)`. The formula is
taken from the paper; that it is the Nash equilibrium is not proved. -/
@[paper_result "Example 2.5" (verdict := asStated) (severity := minor)]
alias example_2_5 := ExperimentLib.MasoeroEtAl.example_2_5_localInterference
/-- Example 2.5: the equilibrium profit `π_ij` satisfies local interference. As for the revenue, the
formula is taken from the paper. -/
@[paper_result "Example 2.5" (verdict := asStated) (severity := minor)]
alias example_2_5_profit := ExperimentLib.MasoeroEtAl.example_2_5_profit_localInterference

/-! ### §3: designs -/

/-- Definition 3.4: the SMRD, a uniform `I_T`-subset of buyers crossed with an independent
uniform `J_T`-subset of sellers. -/
@[paper_result "Definition 3.4" (verdict := asStated) (scope := definition)]
alias definition_3_4 := ExperimentLib.MasoeroEtAl.smrd

/-- Lemma 3.5: under local interference, two assignments of the same SMRD that give a pair the
same type give it the same outcome. -/
@[paper_result "Lemma 3.5" (verdict := asStated)]
alias lemma_3_5 := ExperimentLib.MasoeroEtAl.outcome_eq_of_tyOf_eq
/-- Lemma 3.5, type-indexed form: the outcome of a pair is `y_ij(γ)` for its type `γ`. -/
@[paper_result "Lemma 3.5" (verdict := asStated)]
alias lemma_3_5_typeOutcomes := ExperimentLib.MasoeroEtAl.outcome_eq_typeOutcomes

/-- Lemma A.1 restates Lemma 3.5 under the appendix's standing restriction to one conjunctive SMRD.
Its proof argues the converse direction (that (a) to (c) imply equal types). -/
@[paper_result "Lemma A.1" (verdict := asStated) (severity := minor)]
alias lemma_A_1 := ExperimentLib.MasoeroEtAl.outcome_eq_of_tyOf_eq

/-! ### §4.2 and §4.3: unbiasedness and covariances -/

/-- Lemma 4.1: `E[Ȳ̂γ] = ȳ(γ)`. -/
@[paper_result "Lemma 4.1" (verdict := asStated)]
alias lemma_4_1 := ExperimentLib.MasoeroEtAl.E_ybarHat
/-- Lemma A.5 restates Lemma 4.1. -/
@[paper_result "Lemma A.5" (verdict := asStated)]
alias lemma_A_5 := ExperimentLib.MasoeroEtAl.E_ybarHat
/-- Theorem 4.2: `E[τ̂(β)] = τ(β)`. -/
@[paper_result "Theorem 4.2" (verdict := asStated)]
alias thm_4_2 := ExperimentLib.MasoeroEtAl.E_tauHat
/-- Theorem A.6 restates Theorem 4.2. -/
@[paper_result "Theorem A.6" (verdict := asStated)]
alias thm_A_6 := ExperimentLib.MasoeroEtAl.E_tauHat

/-- Lemma A.2: on the support, `Ȳ̂γ = ȳ + (1/I_γ)∑δ^B + (1/J_γ)∑δ^S + (1/(I_γJ_γ))∑∑δ^{BS}`
over the selected rows and columns. -/
@[paper_result "Lemma A.2" (verdict := asStated)]
alias lemma_A_2 := ExperimentLib.MasoeroEtAl.lemma_A_2

/-- Lemma A.3: `E[D_i] = 0`. -/
@[paper_result "Lemma A.3" (verdict := asStated)]
alias lemma_A_3_mean := ExperimentLib.MasoeroEtAl.lemma_A_3_mean
/-- Lemma A.3: `Var(D_i) = I_T I_C/I²` and `Cov(D_i, D_i') = −I_T I_C/(I²(I − 1))`. -/
@[paper_result "Lemma A.3" (verdict := asStated)]
alias lemma_A_3_cov := ExperimentLib.MasoeroEtAl.lemma_A_3_cov
/-- Lemma A.3: buyer and seller indicators are uncorrelated. -/
@[paper_result "Lemma A.3" (verdict := asStated)]
alias lemma_A_3_indep := ExperimentLib.MasoeroEtAl.lemma_A_3_indep

/-- Lemma A.7: `Var(Ȳ̂γ) = α^B Σ^B + α^S Σ^S + α^B α^S Σ^{BS}`. -/
@[paper_result "Lemma A.7" (verdict := asStated)]
alias lemma_A_7 := ExperimentLib.MasoeroEtAl.Var_ybarHat

/-- Theorem A.9: `Cov(Ȳ̂γ, Ȳ̂γ') = ν^B ζ^B + ν^S ζ^S + 2ν^B ν^S ζ^{BS}`. -/
@[paper_result "Theorem A.9" (verdict := asStated)]
alias thm_A_9 := ExperimentLib.MasoeroEtAl.Cov_ybarHat

/-- Theorem 4.3 drops the factor `2` on the interaction term that Theorem A.9 has; the correct
covariance is Theorem A.9. -/
@[paper_result "Theorem 4.3" (verdict := corrected) (severity := major)]
alias thm_4_3 := ExperimentLib.MasoeroEtAl.Cov_ybarHat
/-- Theorem 4.3 as printed is off by `ν^B ν^S ζ^{BS}`, which is positive for a single treated
cell. -/
@[paper_result "Theorem 4.3" (verdict := corrected) (severity := major)]
alias thm_4_3_counterexample := ExperimentLib.MasoeroEtAl.thm_4_3_printed_false

/-- Lemma A.8: three of the six pairwise covariances are misprinted: `(tt, is)` has `I` for
`I − 1` in the interaction coefficient, `(ib, cc)` gives the seller term the wrong sign and the
ratio `J_C/J_T` for `J_T/J_C` (the interaction coefficient has the inverted ratio too), and
`(is, cc)` has `I_C/I_T` for `I_T/I_C`. Theorem A.9 is the correct form. -/
@[paper_result "Lemma A.8" (verdict := corrected) (severity := moderate)]
alias lemma_A_8 := ExperimentLib.MasoeroEtAl.Cov_ybarHat
/-- Lemma A.8, `(ib, cc)` as printed: for a single-column table the printed covariance is
negative and the true one positive. -/
@[paper_result "Lemma A.8" (verdict := corrected) (severity := moderate)]
alias lemma_A_8_counterexample := ExperimentLib.MasoeroEtAl.lemma_A_8_ib_cc_printed_false
/-- Lemma A.8, `(tt, is)` as printed: for a single-cell table the true covariance is strictly
below the printed one, because the interaction weight has `I` for `I − 1`. -/
@[paper_result "Lemma A.8" (verdict := corrected) (severity := moderate)]
alias lemma_A_8_tt_is_counterexample := ExperimentLib.MasoeroEtAl.lemma_A_8_tt_is_printed_false
/-- Lemma A.8, `(is, cc)` as printed: for a single-row table the true and printed covariances
differ whenever `I_T ≠ I − I_T`, because the buyer weight inverts `I_T/I_C`. -/
@[paper_result "Lemma A.8" (verdict := corrected) (severity := moderate)]
alias lemma_A_8_is_cc_counterexample := ExperimentLib.MasoeroEtAl.lemma_A_8_is_cc_printed_false

/-! ### §4.4: variance estimation -/

/-- Theorem 4.4 with `J`, `I` in place of the printed `J − 1`, `I − 1` in the two correction
terms: `E[Σ̂(γ)] = Var(Ȳ̂γ)` when `I_γ, J_γ ≥ 2`. -/
@[paper_result "Theorem 4.4" (verdict := corrected) (severity := major)]
alias thm_4_4 := ExperimentLib.MasoeroEtAl.E_sigmaHat
/-- The printed `Σ̂(γ)` has bias `−biasB E[R̂^B] − biasS E[R̂^S]` (nonpositive by
`E_sigmaHatPrinted_le`). -/
@[paper_result "Theorem 4.4" (verdict := corrected) (severity := major)]
alias thm_4_4_bias := ExperimentLib.MasoeroEtAl.E_sigmaHatPrinted
/-- For a single-column table the printed `Σ̂(γ)` is strictly biased downward, in every SMRD and
for every type with `I_γ, J_γ ≥ 2`. -/
@[paper_result "Theorem 4.4" (verdict := corrected) (severity := major)]
alias thm_4_4_counterexample := ExperimentLib.MasoeroEtAl.thm_4_4_printed_false
/-- Theorem A.16 restates Theorem 4.4 with the same coefficients. -/
@[paper_result "Theorem A.16" (verdict := corrected) (severity := major)]
alias thm_A_16 := ExperimentLib.MasoeroEtAl.E_sigmaHat
/-- Theorem A.16 as printed is biased downward. -/
@[paper_result "Theorem A.16" (verdict := corrected) (severity := major)]
alias thm_A_16_counterexample := ExperimentLib.MasoeroEtAl.thm_4_4_printed_false

/-- Theorem 4.5 holds with the corrected `Σ̂`: `2(Σ̂(ib) + Σ̂(cc))` is conservative for
`Var(Ȳ̂ib − Ȳ̂cc)`, and for any pair of types. -/
@[paper_result "Theorem 4.5" (verdict := corrected) (severity := moderate)]
alias thm_4_5 := ExperimentLib.MasoeroEtAl.thm_4_5
/-- With the printed `Σ̂`, Theorem 4.5 fails: outcomes `1{j = j₀}` under `ib` and `−1{j = j₀}`
under `cc`. -/
@[paper_result "Theorem 4.5" (verdict := corrected) (severity := moderate)]
alias thm_4_5_counterexample := ExperimentLib.MasoeroEtAl.thm_4_5_printed_false
/-- Theorem A.17 restates Theorem 4.5. -/
@[paper_result "Theorem A.17" (verdict := corrected) (severity := moderate)]
alias thm_A_17 := ExperimentLib.MasoeroEtAl.thm_4_5
/-- Theorem A.17 fails with the printed `Σ̂`. -/
@[paper_result "Theorem A.17" (verdict := corrected) (severity := moderate)]
alias thm_A_17_counterexample := ExperimentLib.MasoeroEtAl.thm_4_5_printed_false

/-- Lemma A.18 (and eq. (15) in §4.4), with the printed `Σ̂` of Theorem A.16, uses the signed
products `β_γ β_γ'`. For the average treatment effect, reading the sum over ordered pairs, its
expectation can be negative while `Var(τ̂) > 0`. -/
@[paper_result "Lemma A.18" (verdict := corrected) (severity := major)]
alias lemma_A_18_printed_counterexample := ExperimentLib.MasoeroEtAl.lemma_A_18_printed_false
/-- Lemma A.18 with the corrected, unbiased `Σ̂` fails too: for the average treatment effect the
expectation over ordered pairs is `−(Var(Ȳ̂cc) + Var(Ȳ̂tt)) < 0 < Var(τ̂)`. -/
@[paper_result "Lemma A.18" (verdict := corrected) (severity := major)]
alias lemma_A_18_counterexample := ExperimentLib.MasoeroEtAl.lemma_A_18_false
/-- Lemma A.18 read with unordered pairs: the expectation for the average treatment effect is
`0 < Var(τ̂)`, so it is not conservative either. -/
@[paper_result "Lemma A.18" (verdict := corrected) (severity := major)]
alias lemma_A_18_unordered_counterexample :=
  ExperimentLib.MasoeroEtAl.lemma_A_18_unordered_false
/-- The repair, eq. (15) with `|β_γ β_γ'|` over unordered pairs: `(∑|β|)(∑|β| Σ̂)` is conservative
for every `β`. -/
@[paper_result "Lemma A.18" (verdict := corrected) (severity := major)]
alias lemma_A_18 := ExperimentLib.MasoeroEtAl.E_l1Hat_ge

/-- Lemma A.10, mean of one arm. -/
@[paper_result "Lemma A.10" (verdict := asStated)]
alias lemma_A_10_mean := ExperimentLib.MasoeroEtAl.lemma_A_10_mean
/-- Lemma A.10, `Var(Ȳ̂) = (N − n)/(n(N − 1)) s`. -/
@[paper_result "Lemma A.10" (verdict := asStated)]
alias lemma_A_10_var := ExperimentLib.MasoeroEtAl.lemma_A_10_var
/-- Lemma A.10, `E[Ŝ] = (n − 1)/n · N/(N − 1) · s`. -/
@[paper_result "Lemma A.10" (verdict := asStated)]
alias lemma_A_10_sampleVar := ExperimentLib.MasoeroEtAl.lemma_A_10_sampleVar
/-- Lemma A.10, the unbiased variance estimator `(N − n)/((n − 1)N) Ŝ`. -/
@[paper_result "Lemma A.10" (verdict := asStated)]
alias lemma_A_10_unbiased := ExperimentLib.MasoeroEtAl.lemma_A_10_unbiased

/-- Lemma A.11: `E[∑_{I_γ}(r̂ᵢ − ȳ)²] = I_γ(Σ^B + B^B)`, with `B^B` in closed form. -/
@[paper_result "Lemma A.11" (verdict := asStated)]
alias lemma_A_11 := ExperimentLib.MasoeroEtAl.lemma_A_11
/-- Lemma A.12: `E[Σ̂^B] = Σ^B − Var(Ȳ̂γ) + B^B`. -/
@[paper_result "Lemma A.12" (verdict := asStated)]
alias lemma_A_12 := ExperimentLib.MasoeroEtAl.lemma_A_12
/-- Lemma A.13: `E[Σ̂^S] = Σ^S − Var(Ȳ̂γ) + B^S`. The proof's `B^S` step uses the sample mean
where the population mean is meant. -/
@[paper_result "Lemma A.13" (verdict := asStated) (severity := nit)]
alias lemma_A_13 := ExperimentLib.MasoeroEtAl.lemma_A_13
/-- Lemma A.14 with `I` on the column term; the statement prints `J`. -/
@[paper_result "Lemma A.14" (verdict := corrected) (severity := nit)]
alias lemma_A_14 := ExperimentLib.MasoeroEtAl.lemma_A_14
/-- Lemma A.14 as printed fails when `I ≠ J` and `J ≥ 2`, for a single-column table. -/
@[paper_result "Lemma A.14" (verdict := corrected) (severity := nit)]
alias lemma_A_14_counterexample := ExperimentLib.MasoeroEtAl.lemma_A_14_printed_false
/-- Lemma A.15: `E[Σ̂^{BS}] = Σ^{BS} + Var(Ȳ̂γ) − B^B − B^S`. A square is missing in one line
of the proof. -/
@[paper_result "Lemma A.15" (verdict := asStated) (severity := nit)]
alias lemma_A_15 := ExperimentLib.MasoeroEtAl.lemma_A_15

/-! ### Witnesses -/

/-- A `4 × 4` SMRD with `I_T = J_T = 2` satisfies the design hypotheses. -/
@[paper_witness "Lemma 4.1" "Theorem 4.2" "Theorem A.9" "Lemma A.7"]
alias witness_interior := ExperimentLib.MasoeroEtAl.Witness.interior_four
/-- In that SMRD every type has two buyers and two sellers. -/
@[paper_witness "Theorem 4.4" "Theorem 4.5" "Lemma A.18"]
alias witness_counts := ExperimentLib.MasoeroEtAl.Witness.counts_four
/-- Both arms of a complete randomization of `2` of `4` units have two units. -/
@[paper_witness "Lemma A.10"]
alias witness_cnt := ExperimentLib.MasoeroEtAl.Witness.cnt_four
/-- A `5 × 5` SMRD with `I_T = 2` is interior and unbalanced, so the `(is, cc)` counterexample
applies. -/
@[paper_witness "Lemma A.8"]
alias witness_unbalanced := ExperimentLib.MasoeroEtAl.Witness.interior_five_unbalanced
/-- Two buyers and three sellers make Lemma A.14's counterexample apply. -/
@[paper_witness "Lemma A.14"]
alias witness_card_ne := ExperimentLib.MasoeroEtAl.Witness.card_ne
/-- A concrete instance of Example 2.5's outcome model. -/
@[paper_witness "Example 2.5"]
alias witness_example_2_5 := ExperimentLib.MasoeroEtAl.Witness.example_2_5_instance
/-- The hypotheses of `E_ybarHat` are satisfiable. -/
@[paper_witness "Lemma 4.1"]
alias witness_E_ybarHat_four_applied := ExperimentLib.MasoeroEtAl.WitnessApplied.E_ybarHat_four
/-- The hypotheses of `E_tauHat` are satisfiable. -/
@[paper_witness "Theorem 4.2"]
alias witness_E_tauHat_four_applied := ExperimentLib.MasoeroEtAl.WitnessApplied.E_tauHat_four
/-- The hypotheses of `Cov_ybarHat` are satisfiable. -/
@[paper_witness "Theorem A.9"]
alias witness_Cov_ybarHat_four_applied := ExperimentLib.MasoeroEtAl.WitnessApplied.Cov_ybarHat_four
/-- The hypotheses of `Var_ybarHat` are satisfiable. -/
@[paper_witness "Lemma A.7"]
alias witness_Var_ybarHat_four_applied := ExperimentLib.MasoeroEtAl.WitnessApplied.Var_ybarHat_four
/-- The hypotheses of `E_sigmaHat` are satisfiable. -/
@[paper_witness "Theorem 4.4"]
alias witness_E_sigmaHat_four_applied := ExperimentLib.MasoeroEtAl.WitnessApplied.E_sigmaHat_four
/-- The hypotheses of `thm_4_5` are satisfiable. -/
@[paper_witness "Theorem 4.5"]
alias witness_thm_4_5_four_applied := ExperimentLib.MasoeroEtAl.WitnessApplied.thm_4_5_four
/-- The hypotheses of `E_l1Hat_ge` are satisfiable. -/
@[paper_witness "Lemma A.18"]
alias witness_E_l1Hat_ge_four_applied := ExperimentLib.MasoeroEtAl.WitnessApplied.E_l1Hat_ge_four
/-- The hypotheses of `lemma_A_10_unbiased` are satisfiable. -/
@[paper_witness "Lemma A.10"]
alias witness_lemma_A_10_unbiased_four_applied :=
  ExperimentLib.MasoeroEtAl.WitnessApplied.lemma_A_10_unbiased_four
/-- The hypotheses of `Cov_ybarHat` are satisfiable. -/
@[paper_witness "Lemma A.8"]
alias witness_Cov_ybarHat_five_applied := ExperimentLib.MasoeroEtAl.WitnessApplied.Cov_ybarHat_five
/-- The hypotheses of `lemma_A_8_is_cc_printed_false` are satisfiable. -/
@[paper_witness "Lemma A.8"]
alias witness_lemma_A_8_is_cc_printed_false_five_applied :=
  ExperimentLib.MasoeroEtAl.WitnessApplied.lemma_A_8_is_cc_printed_false_five
/-- The hypotheses of `lemma_A_14` are satisfiable. -/
@[paper_witness "Lemma A.14"]
alias witness_lemma_A_14_two_three_applied :=
  ExperimentLib.MasoeroEtAl.WitnessApplied.lemma_A_14_two_three

/-! ### Not formalized -/

/-- Definition 3.1 (general MRDs) is a definition with a side claim that no design puts probability
one on a single assignment. The text credits exchangeability (condition (i)), which alone does not
exclude a point mass on a constant matrix; the codomain `[0,1)` does. The formalization works with
the SMRD of Definition 3.4. -/
paper_not_formalized "Definition 3.1" (severity := nit) (scope := definition)
/-- Definition 3.2 (homogeneous experience) is a definition used only to motivate the SMRD. -/
paper_not_formalized "Definition 3.2" (scope := definition)
/-- Remark 3.3 discusses design choices; no mathematical claim. -/
paper_not_formalized "Remark 3.3" (scope := noClaim)
/-- Lemma A.4 is Lemma A.2 with `W` replaced by the demeaned `D`; the Lean proofs of Lemma A.7
and Theorem A.9 go through the four basic sums instead. As printed, the error terms carry
`1/I_T` and `D` for every type (right only for `tt`), and part (c) is stated for `γ ≠ γ'` but
used for `γ = γ'`. -/
paper_not_formalized "Lemma A.4" (severity := minor)
/-- Assumption 4.6 (balance and bounded outcomes) is a regularity condition for the asymptotic
results. -/
paper_not_formalized "Assumption 4.6" (scope := definition)
/-- Theorem 4.7 (ratio consistency of the conservative variance estimator) is asymptotic. Its
estimator is the one of Lemma A.18, whose expectation can be negative, so the normalization by
`E[V̂^hi]` needs the repaired estimator. -/
paper_not_formalized "Theorem 4.7" (severity := remark)
/-- Theorem A.19 restates Theorem 4.7. -/
paper_not_formalized "Theorem A.19" (severity := remark) (scope := noClaim)
/-- Theorem 4.8 (Berry–Esseen CLT) rests on Li and Ding (2017), Shi and Ding (2022) and
Talagrand's concentration for random permutations. Upstream PaperLib has the two-arm Li–Ding
CLT and Talagrand's product-space Theorem 4.1.1, but not Shi–Ding's Theorem S4 or Talagrand's
permutation Theorem 5.1 (details in the proof-check note); the proof was read but not checked
line by line. -/
paper_not_formalized "Theorem 4.8"
/-- Remark 4.9 discusses the CLT's conditions. -/
paper_not_formalized "Remark 4.9" (scope := noClaim)
/-- Lemmas A.20 to A.26: high-probability bounds for the consistency proof (asymptotic). -/
paper_not_formalized "Lemmas A.20–A.26"
/-- Appendix B (Theorems B.1–B.2 cited, Lemmas B.3–B.19, Definition B.11, Corollary B.20): the
CLT proof; asymptotic and resting on cited results only partly available upstream. -/
paper_not_formalized "Appendix B"

end Paper
end ExperimentLib.MasoeroEtAl
