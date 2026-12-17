/-
Index of Kojevnikov, Marmer & Song, "Limit theorems for network dependent random variables"
(arXiv:1903.01059v6; J. Econometrics 222(2), 2021), by the paper's numbering. Each numbered
result with mathematical content has an alias pointing to the Lean result that formalizes it.
`docs/notes/kojevnikov-marmer-song-proof-check.md` gives the verdicts.

Scope: the formalization is unconditional (no conditioning σ-field `𝒞ₙ`) and scalar (`v = 1`),
with ψ-dependence in the form of Assumption 2.1(a) (`IsPsiDependent`). The LLN (Theorem 3.1),
Proposition 3.1, the CLT (Theorem 3.2) and the covariance inequalities the CLT uses are proved.
The printed proof of the CLT needs one hypothesis that Assumption 3.4 does not supply
(`n² θ_{n,m}^{1−2/p}/σ² → 0`); no counterexample to the theorem itself is known.

Not formalized: network embeddings (Definition 2.1, Proposition 2.1), the examples of Section 2
(Propositions 2.2–2.5, Corollary 2.1), the network
formation model (Condition NF, Lemma 3.1), the HAC estimator (Section 4), the general covariance
inequalities (Theorems A.1–A.2 for general `F, G, ψ`; only the product cases the CLT uses are
proved), and the supplement's Lemmas B.1–B.2.
-/
module

public import ExperimentLib.Papers.KojevnikovMarmerSong.Witness
public import ExperimentLib.Papers.KojevnikovMarmerSong.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace KMS
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Limit theorems for network dependent random variables"
  authors := ["Denis Kojevnikov", "Vadim Marmer", "Kyungchul Song"]
  arxiv := "1903.01059"
  arxivVersion := 6
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := ["JRN-602"]
  note := "docs/notes/kojevnikov-marmer-song-proof-check.md"
  folders := ["ExperimentLib/Papers/KojevnikovMarmerSong"]

/-! ### §2: ψ-dependence -/

/-- Definition 2.2 (conditional ψ-dependence) with Assumption 2.1(a), unconditional and scalar: `|Cov(f(Y_A), g(Y_B))| ≤
C |A| |B| (‖f‖∞ + Lip f)(‖g‖∞ + Lip g) θ_s` for sets at distance `≥ s`. -/
@[paper_result "Definition 2.2" (verdict := partialProof) (severity := remark)]
alias def_2_2 := IsPsiDependent
/-- Assumption 2.1(a): the form of `ψ_{a,b}` built into `IsPsiDependent`. -/
@[paper_result "Assumption 2.1" (verdict := partialProof) (severity := remark)]
alias assumption_2_1 := IsPsiDependent
/-- Lemma 2.1 (scalar, deterministic weights): `Zᵢ = cᵢ Yᵢ` with `|cᵢ| ≤ 1` is ψ-dependent with the
same coefficients. -/
@[paper_result "Lemma 2.1" (verdict := partialProof) (severity := remark)]
alias lemma_2_1 := Witness.isPsiDependent_smul

/-! ### §3.1: law of large numbers -/

/-- Theorem 3.1 (unconditional): `E|n⁻¹ ∑ (Yᵢ − E Yᵢ)| → 0` under Assumptions 2.1(a), 3.1, 3.2. -/
@[paper_result "Theorem 3.1" (verdict := partialProof) (severity := remark)]
alias thm_3_1 := lln
/-- Theorem 3.1, finite-`n` bound from the proof (censoring at `K`). -/
@[paper_result "Theorem 3.1" (verdict := partialProof) (severity := remark)]
alias thm_3_1_bound := lln_bound
/-- Proposition 3.1 (unconditional): `Var(n⁻¹ ∑ g(Yᵢ)) → 0` for bounded Lipschitz `g`. -/
@[paper_result "Proposition 3.1" (verdict := partialProof) (severity := remark)]
alias prop_3_1 := lln_lipschitz
/-- The display before Proposition 3.1: `Var(∑ g(Yᵢ)) ≤ n(2‖g‖² δ^∂(0) + C(‖g‖ + Lip g)² ∑_{s≥1}
δ^∂(s) θ_s)`. -/
@[paper_result "Proposition 3.1" (verdict := partialProof) (severity := remark)]
alias prop_3_1_display := variance_sum_comp_le

/-! ### §3.2: central limit theorem -/

/-- Theorem 3.2 (unconditional, scalar), with the added hypothesis `n² θ_{n,mₙ}^{1−2/p}/σₙ² → 0`
that the printed proof needs (the `R_{n,2}` term of Lemma A.2) and Assumption 3.4 does not imply.
No counterexample to the theorem as printed is known. -/
@[paper_result "Theorem 3.2" (verdict := conditional) (severity := moderate)]
alias thm_3_2 := clt
/-- Theorem 3.2 from raw rate conditions on the triple and quadruple sums. -/
@[paper_result "Theorem 3.2" (verdict := conditional) (severity := moderate)]
alias thm_3_2_raw := clt_of_raw
/-- The network statistic `c_n(s, m; k)` of eq. (3.6). -/
@[paper_result "Condition ND" (verdict := partialProof) (severity := remark)]
alias condition_ND_cn := cn
/-- Hölder step `∑ᵢ ∑_{k ∈ N^∂(i;s)} |N(i;m) \ N(k;s−1)|^q ≤ n c_n(s, m; q)`. -/
@[paper_result "Condition ND" (verdict := partialProof) (severity := remark)]
alias condition_ND_holder := shellCount_le_cn

/-! ### Appendix A: covariance inequalities -/

/-- Corollary A.1 for single coordinates (`p = q`): `|Cov(Yᵢ, Yⱼ)| ≤ (4C max(1,θ) + 3M + M(1+M))
min(θ,1)^{1−2/p}`. -/
@[paper_result "Corollary A.1" (verdict := partialProof) (severity := remark)]
alias cor_A_1 := abs_pcov_pair_le
/-- Corollary A.1 against a bounded Lipschitz function of far coordinates (the `A_{n,3}` term). -/
@[paper_result "Corollary A.1" (verdict := partialProof) (severity := remark)]
alias cor_A_1_far := abs_pcov_far_le
/-- Corollary A.2 for `a = 2, b = 1` (`|Yᵢ| Yⱼ` against `Y_k`). -/
@[paper_result "Corollary A.2" (verdict := partialProof) (severity := remark)]
alias cor_A_2_triple := abs_pcov_triple_le
/-- Corollary A.2 for `a = b = 2`. -/
@[paper_result "Corollary A.2" (verdict := partialProof) (severity := remark)]
alias cor_A_2_quad := abs_pcov_quad_le
/-- Lemma A.2, Stein form: a `W₁` bound for sums with approximately local dependence, for the
Stein solutions of 1-Lipschitz test functions rather than the paper's `C²` functions `g`. -/
@[paper_result "Lemma A.2" (verdict := partialProof) (severity := nit)]
alias lemma_A_2_stein := wasserstein_le_of_approxLocalDep
/-- Lemma A.2: the four-term `W₁` bound for ψ-dependent sums. -/
@[paper_result "Lemma A.2" (verdict := partialProof) (severity := nit)]
alias lemma_A_2 := wasserstein_le
/-- The `A_{n,2}` triple count, with the factor `2` missing from the printed display. -/
@[paper_result "Lemma A.2" (verdict := partialProof) (severity := nit)]
alias lemma_A_2_triple_count := sumTriple_le
/-- Eq. (A.4): `|H_n(s, m)| ≤ 4 ∑ᵢ ∑_{j ∈ N^∂(i;s)} |N(i;m) \ N(j;s−1)|²`, weighted. -/
@[paper_result "Lemma A.2" (verdict := partialProof) (severity := nit)]
alias lemma_A_2_quad_count := sumQuad_le
/-- Lemma A.3: `sup_t |P(S/σ ≤ t) − Φ(t)| ≤ 2√B`, a weaker rate than the paper's (every term under
a square root) but enough for Theorem 3.2. -/
@[paper_result "Lemma A.3" (verdict := partialProof) (severity := remark)]
alias lemma_A_3 := kolmogorov_le

/-! ### Non-vacuity -/

/-- Independent variables are ψ-dependent with `θ ≡ 0`. -/
@[paper_witness "Definition 2.2"]
alias witness_indep := Witness.isPsiDependent_of_iIndepFun
/-- An i.i.d. Rademacher array (`θ ≡ 0`, nodes pairwise at distance 2) satisfies the hypotheses of
`clt_of_raw` jointly. It does not exercise the `cₙ` form `clt` or any positive `θ`. -/
@[paper_witness "Theorem 3.2"]
alias witness_clt := Witness.rademacher_clt
/-- The Rademacher array is ψ-dependent with `θ ≡ 0` and `C = 0`: Assumption 2.1(a) holds. -/
@[paper_witness "Assumption 2.1"]
alias witness_rad_psi_applied := WitnessApplied.rad_psi
/-- The hypotheses of `isPsiDependent_smul` are satisfiable. -/
@[paper_witness "Lemma 2.1"]
alias witness_isPsiDependent_smul_model_applied := WitnessApplied.isPsiDependent_smul_model
/-- The hypotheses of `lln` are satisfiable. -/
@[paper_witness "Theorem 3.1"]
alias witness_lln_model_applied := WitnessApplied.lln_model
/-- The hypotheses of `lln_lipschitz` are satisfiable. -/
@[paper_witness "Proposition 3.1"]
alias witness_lln_lipschitz_model_applied := WitnessApplied.lln_lipschitz_model
/-- The hypotheses of `abs_pcov_pair_le` are satisfiable. -/
@[paper_witness "Corollary A.1"]
alias witness_abs_pcov_pair_le_model_applied := WitnessApplied.abs_pcov_pair_le_model
/-- The hypotheses of `abs_pcov_triple_le` are satisfiable. -/
@[paper_witness "Corollary A.2"]
alias witness_abs_pcov_triple_le_model_applied := WitnessApplied.abs_pcov_triple_le_model
/-- The hypotheses of `wasserstein_le` are satisfiable. -/
@[paper_witness "Lemma A.2"]
alias witness_wasserstein_le_model_applied := WitnessApplied.wasserstein_le_model
/-- The hypotheses of `kolmogorov_le` are satisfiable. -/
@[paper_witness "Lemma A.3"]
alias witness_kolmogorov_le_model_applied := WitnessApplied.kolmogorov_le_model

/-! ### Not formalized -/

/-- Isometric embeddings of a network into a metric space. -/
paper_not_formalized "Definition 2.1"

/-- A connected network embeds isometrically only if its clique number is at most `e(𝒳)`. -/
paper_not_formalized "Proposition 2.1"

/-- Conditional strong mixing gives ψ-dependence (via Prakasa Rao's covariance inequality). -/
paper_not_formalized "Proposition 2.2"

/-- Functional-causal models with independent shocks. -/
paper_not_formalized "Proposition 2.3"

/-- Functional-causal models with ψ-dependent shocks. -/
paper_not_formalized "Proposition 2.4"

/-- Positively or negatively associated processes. -/
paper_not_formalized "Proposition 2.5"

/-- Associated processes with `ψ_{a,b} = ab Lip f Lip g`. -/
paper_not_formalized "Corollary 2.1"

/-- The Erdős–Rényi-type network formation condition. -/
paper_not_formalized "Condition NF"

/-- Condition NF implies Condition ND (proved in the supplement via Chung–Lu tail bounds). -/
paper_not_formalized "Lemma 3.1"

/-- Uniform `L^{1+ε}` moments: the hypothesis `MomentBound P Y p M` with `p = 1 + ε`. -/
paper_not_formalized "Assumption 3.1"

/-- `n⁻¹ ∑_{s≥1} δ^∂(s) θ_s → 0`: the hypothesis `hA` of `lln`. -/
paper_not_formalized "Assumption 3.2"

/-- `p > 4` moments: the hypothesis `MomentBound P Y p M` with `4 < p`. -/
paper_not_formalized "Assumption 3.3"

/-- The CLT rate conditions: hypotheses `hk1`, `hk2`, `h1` of `clt`. -/
paper_not_formalized "Assumption 3.4"

/-- HAC estimation (Section 4). -/
paper_not_formalized "Assumption 4.1"

/-- HAC estimation (Section 4). -/
paper_not_formalized "Assumption 4.2"

/-- HAC consistency. -/
paper_not_formalized "Proposition 4.1"

/-- HAC with a kernel. -/
paper_not_formalized "Proposition 4.2"

/-- HAC with a partially observed network. -/
paper_not_formalized "Proposition 4.3"

/-- `(𝓕, 𝓖, ψ)`-dependence in general. -/
paper_not_formalized "Definition A.1"

/-- Preservation of general ψ-dependence under transformations. -/
paper_not_formalized "Lemma A.1"

/-- General ψ-dependence assumption. -/
paper_not_formalized "Assumption A.1"

/-- The general covariance inequality; only its single-coordinate case is formalized
(`abs_pcov_pair_le`, Corollary A.1). -/
paper_not_formalized "Theorem A.1"

/-- The covariance inequality with truncated domains; only the product cases `a = 2, b ∈ {1, 2}`
are formalized (Corollary A.2). -/
paper_not_formalized "Theorem A.2"

/-- Supplement: tail bounds for `δ^∂_n(s; k)` in the network formation model. -/
paper_not_formalized "Lemma B.1"

/-- Supplement: used for Lemma 3.1. -/
paper_not_formalized "Lemma B.2"

end Paper
end KMS
end ExperimentLib
