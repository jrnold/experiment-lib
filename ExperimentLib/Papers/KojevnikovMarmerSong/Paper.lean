/-
Index of Kojevnikov, Marmer & Song, "Limit theorems for network dependent random variables"
(arXiv:1903.01059v6; J. Econometrics 222(2), 2021), by the paper's numbering. Each numbered
result with mathematical content has an alias pointing to the Lean result that formalizes it.
`docs/notes/kojevnikov-marmer-song-proof-check.md` gives the verdicts.

Scope: the formalization is unconditional (no conditioning σ-field `𝒞ₙ`) and scalar (`v = 1`),
with ψ-dependence in the form of Assumption 2.1(a) (`IsPsiDependent`). The LLN (Theorem 3.1),
Proposition 3.1, the CLT (Theorem 3.2) and the covariance inequalities the CLT uses are proved.
The printed proof of the CLT needs one hypothesis (`n² θ_{n,m}^{1−2/p}/σ² → 0`) that the rates in
Assumption 3.4 do not supply for `4 < p < 6`; for `p ≥ 6` they do (checked by hand, not in Lean).
No counterexample to the theorem itself is known.

Distances are `ℕ`-valued here, so pairs of nodes in different components have a finite distance and
enter the sums over shells. With the paper's `dₙ = ∞` for such pairs (its Section 4), the sums omit
them, and Theorem 3.1 and Proposition 3.1 fail as printed (empty graph, all `Yᵢ` equal; checked by
hand and in the Python test, not in Lean).

Not formalized: network embeddings (Definition 2.1, Proposition 2.1), the examples of Section 2
(Propositions 2.2–2.5, Corollary 2.1), the network
formation model (Condition NF, Lemma 3.1), Condition ND (only the statistic `c_n` is defined), the
HAC estimator (Section 4), the general covariance inequalities (Theorems A.1–A.2 and Corollary A.1
for general `F, G, ψ`; only the instances the CLT uses are proved), and the supplement's
Lemmas B.1–B.2.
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
  source := .latex
  review := .rederivation

/-! ### §2: ψ-dependence -/

/-- Definition 2.2 (conditional ψ-dependence) with Assumption 2.1(a), unconditional and scalar:
`|Cov(f(Y_A), g(Y_B))| ≤ C |A| |B| (‖f‖∞ + Lip f)(‖g‖∞ + Lip g) θ_s` for sets at distance `≥ s`. -/
@[paper_result "Definition 2.2" (verdict := partialProof) (severity := remark)
  (scope := definition)]
alias def_2_2 := IsPsiDependent
/-- Assumption 2.1(a): the form of `ψ_{a,b}` built into `IsPsiDependent`. Part (b), bounded
coefficients, is not part of the definition; it is the hypothesis `hΘ` of `clt`. -/
@[paper_result "Assumption 2.1" (verdict := partialProof) (severity := remark)
  (scope := definition)]
alias assumption_2_1 := IsPsiDependent
/-- Lemma 2.1 (scalar, deterministic weights): `Zᵢ = cᵢ Yᵢ` with `|cᵢ| ≤ 1` is ψ-dependent with the
same coefficients. -/
@[paper_result "Lemma 2.1" (verdict := partialProof) (severity := remark)]
alias lemma_2_1 := Witness.isPsiDependent_smul

/-! ### §3.1: law of large numbers -/

/-- Theorem 3.1 (unconditional): `E|n⁻¹ ∑ (Yᵢ − E Yᵢ)| → 0` under Assumptions 2.1(a), 3.1, 3.2, with
every pair of nodes at a finite distance. If disconnected nodes are at distance `∞`, as in the
paper's Section 4, the sum in Assumption 3.2 omits them and the printed theorem fails (empty graph,
all `Yᵢ` equal; checked by hand, not in Lean). -/
@[paper_result "Theorem 3.1" (verdict := partialProof) (severity := minor)]
alias thm_3_1 := lln
/-- Theorem 3.1, a finite-`n` bound from the proof (censoring at `K ≥ 1`), with every pair of nodes
at a finite distance. -/
@[paper_result "Theorem 3.1" (verdict := partialProof) (severity := minor)]
alias thm_3_1_bound := lln_bound
/-- Proposition 3.1 (unconditional): `Var(n⁻¹ ∑ g(Yᵢ)) → 0` for bounded Lipschitz `g`, with every
pair of nodes at a finite distance. The printed proposition has the same gap for disconnected
networks as Theorem 3.1. -/
@[paper_result "Proposition 3.1" (verdict := partialProof) (severity := minor)]
alias prop_3_1 := lln_lipschitz
/-- The display before Proposition 3.1, times `n²` and with every pair of nodes at a finite
distance: `Var(∑ g(Yᵢ)) ≤ n(2‖g‖² δ^∂(0) + C(‖g‖ + Lip g)² ∑_{s≥1} δ^∂(s) θ_s)`. -/
@[paper_result "Proposition 3.1" (verdict := partialProof) (severity := minor)]
alias prop_3_1_display := variance_sum_comp_le

/-! ### §3.2: central limit theorem -/

/-- Theorem 3.2 (unconditional, scalar), with the added hypothesis `n² θ_{n,mₙ}^{1−2/p}/σₙ² → 0`
that the printed proof needs (the `R_{n,2}` term of Lemma A.2). The rates in Assumption 3.4 do not
supply it for `4 < p < 6`; for `p ≥ 6` they do (checked by hand, not in Lean). No counterexample to
the theorem as printed is known. -/
@[paper_result "Theorem 3.2" (verdict := partialProof) (severity := moderate)]
alias thm_3_2 := clt
/-- The conclusion of Theorem 3.2 (unconditional, scalar) from rate conditions on the triple and
quadruple sums of covariance bounds, in place of the paper's conditions on `c_n`. -/
@[paper_result "Theorem 3.2" (verdict := partialProof) (severity := moderate)]
alias thm_3_2_raw := clt_of_raw
/-- The network statistic `c_n(s, m; k)` of eq. (3.3), which Condition ND(b) uses. The condition
itself is not formalized. -/
@[paper_result "Condition ND" (verdict := notFormalized) (severity := remark)]
alias condition_ND_cn := cn
/-- A fact about `c_n`, not Condition ND itself: the Hölder step
`∑ᵢ ∑_{k ∈ N^∂(i;s)} |N(i;m) \ N(k;s−1)|^q ≤ n c_n(s, m; q)`. -/
@[paper_result "Condition ND" (verdict := notFormalized) (severity := remark)]
alias condition_ND_holder := shellCount_le_cn

/-! ### Appendix A: covariance inequalities -/

/-- Not Corollary A.1, but a bound of the type of Theorem A.1 for two single coordinates, with its
own constant: `|Cov(Yᵢ, Yⱼ)| ≤ (4C max(1,θ) + 3M + M(1+M)) min(θ,1)^{1−2/p}` when `E|Y|^p ≤ M`. The
constant `ψ̌` of Corollary A.1 is infinite when `ψ` is the bound of Assumption 2.1(a) and both
transforms are the identity (checked by hand). -/
@[paper_result "Corollary A.1" (verdict := notFormalized) (severity := remark)]
alias cor_A_1 := abs_pcov_pair_le
/-- Not Corollary A.1, but a bound of the type of Theorem A.1 for one coordinate against a bounded
Lipschitz function of far coordinates (the `A_{n,3}` term), with its own constant. -/
@[paper_result "Corollary A.1" (verdict := notFormalized) (severity := remark)]
alias cor_A_1_far := abs_pcov_far_le
/-- A bound of the shape of Corollary A.2 for `|Yᵢ| Yⱼ` against `Y_k`, which the proof of Lemma A.2
uses. The corollary covers only products of the `Y`s, not `|Yᵢ| Yⱼ`. -/
@[paper_result "Corollary A.2" (verdict := partialProof) (severity := remark)]
alias cor_A_2_triple := abs_pcov_triple_le
/-- Corollary A.2 for `a = b = 2` and equal moment orders, with a constant that is not specified:
`|Cov(YᵢYⱼ, Y_kY_l)| ≤ K max(1,θ) min(θ,1)^{1−4/p}`, with `K` depending only on `(C, M, p)`. The
proof of Lemma A.2 uses the explicit constant of `abs_pcov_quad_le`. -/
@[paper_result "Corollary A.2" (verdict := partialProof) (severity := remark)]
alias cor_A_2_quad := exists_abs_pcov_quad_le
/-- The analytic step behind Lemma A.2: a `W₁` bound for sums with approximately local dependence.
The statement has no network and no ψ-dependence. -/
@[paper_result "Lemma A.2" (verdict := partialProof) (severity := nit)]
alias lemma_A_2_stein := wasserstein_le_of_approxLocalDep
/-- A four-term `W₁` bound for ψ-dependent sums, from the decomposition in the proof of Lemma A.2.
The paper's lemma instead bounds `|E[g'(S) − S g(S)]|` for a bounded `C²` function `g`. -/
@[paper_result "Lemma A.2" (verdict := partialProof) (severity := nit)]
alias lemma_A_2 := wasserstein_le
/-- An upper bound for the triple sum (the `A_{n,2}` term), with a factor `2` that the printed
display does not have. That the factor is needed is checked in the Python test, not here. -/
@[paper_result "Lemma A.2" (verdict := partialProof) (severity := nit)]
alias lemma_A_2_triple_count := sumTriple_le
/-- The count behind eq. (A.13), weighted by the covariance bounds `ρ₄` and summed over `s`:
`S₄ ≤ 4 ∑_s ρ₄(s) ∑ᵢ ∑_{j ∈ N^∂(i;s)} |N(i;m) \ N(j;s−1)|²`. The bound on `|H_n(s, m)|` for a single
`s` is not stated. -/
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
`clt_of_raw` jointly. It does not exercise any positive `θ`. -/
@[paper_witness "Theorem 3.2"]
alias witness_clt := Witness.rademacher_clt
/-- The same Rademacher array satisfies the hypotheses of `clt` jointly, including the rate
conditions on `cₙ`. It has `θ ≡ 0` and `mₙ = 1`, so it does not exercise any positive `θ`. -/
@[paper_witness "Theorem 3.2"]
alias witness_clt_model_applied := WitnessApplied.clt_model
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
/-- The hypotheses of `exists_abs_pcov_quad_le` are satisfiable. -/
@[paper_witness "Corollary A.2"]
alias witness_exists_abs_pcov_quad_le_model_applied := WitnessApplied.exists_abs_pcov_quad_le_model
/-- The hypotheses of `wasserstein_le` are satisfiable. -/
@[paper_witness "Lemma A.2"]
alias witness_wasserstein_le_model_applied := WitnessApplied.wasserstein_le_model
/-- The hypotheses of `kolmogorov_le` are satisfiable. -/
@[paper_witness "Lemma A.3"]
alias witness_kolmogorov_le_model_applied := WitnessApplied.kolmogorov_le_model

/-! ### Not formalized -/

/-- Isometric embeddings of a network into a metric space. -/
paper_not_formalized "Definition 2.1" (scope := definition)

/-- A connected network embeds isometrically only if its clique number is at most `e(𝒳)`. -/
paper_not_formalized "Proposition 2.1"

/-- Conditional strong mixing gives ψ-dependence (via Prakasa Rao's covariance inequality). -/
paper_not_formalized "Proposition 2.2" (scope := cited)

/-- Functional-causal models with independent shocks. -/
paper_not_formalized "Proposition 2.3"

/-- Functional-causal models with ψ-dependent shocks. -/
paper_not_formalized "Proposition 2.4"

/-- Positively or negatively associated processes. -/
paper_not_formalized "Proposition 2.5" (scope := cited)

/-- Associated processes with `ψ_{a,b} = ab Lip f Lip g`. -/
paper_not_formalized "Corollary 2.1"

/-- The Erdős–Rényi-type network formation condition. -/
paper_not_formalized "Condition NF" (scope := definition)

/-- Condition NF implies Condition ND (proved in the supplement via Chung–Lu tail bounds). -/
paper_not_formalized "Lemma 3.1"

/-- Uniform `L^{1+ε}` moments: the hypothesis `MomentBound P Y p M` with `p = 1 + ε`. -/
paper_not_formalized "Assumption 3.1" (scope := definition)

/-- `n⁻¹ ∑_{s≥1} δ^∂(s) θ_s → 0`: the hypothesis `hA` of `lln`. -/
paper_not_formalized "Assumption 3.2" (scope := definition)

/-- `p > 4` moments: the hypothesis `MomentBound P Y p M` with `4 < p`. -/
paper_not_formalized "Assumption 3.3" (scope := definition)

/-- The CLT rate conditions: hypotheses `hk1`, `hk2`, `h1` of `clt`, which asks for `mₙ ≥ 1` instead
of `mₙ → ∞`. -/
paper_not_formalized "Assumption 3.4" (scope := definition)

/-- HAC estimation (Section 4). -/
paper_not_formalized "Assumption 4.1" (scope := definition)

/-- HAC estimation (Section 4). -/
paper_not_formalized "Assumption 4.2" (scope := definition)

/-- HAC consistency. -/
paper_not_formalized "Proposition 4.1"

/-- HAC with a kernel. -/
paper_not_formalized "Proposition 4.2"

/-- HAC with a partially observed network. -/
paper_not_formalized "Proposition 4.3"

/-- `(𝓕, 𝓖, ψ)`-dependence in general. -/
paper_not_formalized "Definition A.1" (scope := definition)

/-- Preservation of general ψ-dependence under transformations. -/
paper_not_formalized "Lemma A.1"

/-- General ψ-dependence assumption. -/
paper_not_formalized "Assumption A.1" (scope := definition)

/-- The general covariance inequality; only bounds of its type for single coordinates are proved,
with their own constants (`abs_pcov_pair_le`, `abs_pcov_far_le`). -/
paper_not_formalized "Theorem A.1"

/-- The covariance inequality with truncated domains; only bounds of its type for `|Yᵢ|Yⱼ` against
`Y_k` and `YᵢYⱼ` against `Y_kY_l` are proved (`abs_pcov_triple_le`, `abs_pcov_quad_le`). -/
paper_not_formalized "Theorem A.2"

/-- Supplement: tail bounds for `δ^∂_n(s; k)` in the network formation model. -/
paper_not_formalized "Lemma B.1"

/-- Supplement: used for Lemma 3.1. -/
paper_not_formalized "Lemma B.2"

end Paper
end KMS
end ExperimentLib
