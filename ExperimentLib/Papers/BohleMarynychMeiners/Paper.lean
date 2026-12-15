/-
Index of Bohle, Marynych & Meiners, "A fundamental problem of hypothesis testing with finite
inventory in e-commerce" (arXiv:2006.05786v1), by the paper's numbering (results numbered within
sections; equations `(s.k)`). `docs/notes/bohle-marynych-meiners-proof-check.md` gives the
verdicts.

The paper's results are limit theorems for a two-dimensional random walk in a strip (strong laws
and a functional CLT in Skorokhod space). The library has neither Donsker's invariance principle
nor the Skorokhod `J₁` topology, so those are not formalized. What is formalized is every exact
step: the chi-squared algebra, the covariance `V₁`, the reduction of the Corollary 3.7 limit to
`(𝒩 + a)²` in the proof of Theorem 3.1, the power event of Example 3.8, and the numbers of the
ranking examples.
-/
module

public import ExperimentLib.Papers.BohleMarynychMeiners.Covariance
public import ExperimentLib.Papers.BohleMarynychMeiners.Examples
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace BohleMarynychMeiners
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "A fundamental problem of hypothesis testing with finite inventory in e-commerce"
  authors := ["Dennis Bohle", "Alexander Marynych", "Matthias Meiners"]
  arxiv := "2006.05786"
  arxivVersion := 1
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := ["JRN-684"]
  note := "docs/notes/bohle-marynych-meiners-proof-check.md"
  folders := ["ExperimentLib/Papers/BohleMarynychMeiners"]

/-! ### §2: the model and the running example -/

/-- §2, notation: the covariance of `μ_p` is not `pC₁ + (1 − p)C₀`; the mixture adds
`p(1 − p)(m₁ − m₀)(m₁ − m₀)ᵀ`. Used only in `V` (eq. (3.8)) and so only for `c_∞ > 0`. -/
@[paper_result "Section 2, covariance of mu_p" (verdict := corrected) (severity := minor)]
alias sec_2_cov := mixVar_eq
/-- §2, notation: with `μ₀ = δ₀`, `μ₁ = δ₁`, `p = 1/2`, `C₀ = C₁ = 0` but the mixture variance
is `1/4`. -/
@[paper_result "Section 2, covariance of mu_p" (verdict := corrected) (severity := minor)]
alias sec_2_cov_counterexample := mixVar_counterexample

/-- Example 2.1: the decision trees give `μ₀ = (948, 4, 48)/1000` on `(0,0), (0,1), (1,0)`. -/
@[paper_result "Example 2.1" (verdict := asStated) (severity := nit)]
alias ex_2_1_mu0 := Ranking.alg0_tree_probs
/-- Example 2.1: `μ₁ = (91, 8, 1)/100`. -/
@[paper_result "Example 2.1" (verdict := asStated) (severity := nit)]
alias ex_2_1_mu1 := Ranking.alg1_tree_probs
/-- Example 2.1: `p₀ = 52/1000`, `p₁ = 9/100`, `m^η = 42/1000`. -/
@[paper_result "Example 2.1" (verdict := asStated) (severity := nit)]
alias ex_2_1_rates := Ranking.ranking_rates
/-- Example 2.1: neither law charges `(1,1)`, so the running example violates (A2) as printed; no
proof uses that positivity. -/
@[paper_result "Example 2.1" (verdict := asStated) (severity := nit)]
alias ex_2_1_A2 := Ranking.not_forall_mu0_pos_and_mu1_pos

/-! ### §3: the chi-squared test -/

/-- Eq. (3.1): Pearson's statistic equals `n(L₀N₁ − L₁N₀)²/(N₀N₁L(n − L))`. -/
@[paper_result "Equation (3.1)" (verdict := asStated)]
alias eq_3_1 := chiSq_eq

/-- Theorem 3.1, the exact step of its proof: the Corollary 3.7 limit is
`W²/(p(1 − p)p_θ(1 − p_θ))`. The weak convergence itself is not formalized. -/
@[paper_result "Theorem 3.1" (verdict := partialProof) (severity := remark)]
alias thm_3_1_reduce := chiInf_eq
/-- Theorem 3.1: `Var W = p(1 − p)p_θ(1 − p_θ)` from `V₁`. -/
@[paper_result "Theorem 3.1" (verdict := partialProof) (severity := remark)]
alias thm_3_1_var := var_W
/-- Theorem 3.1: `E W = d_∞ p(1 − p)(p₀ − p₁)/m^η`. -/
@[paper_result "Theorem 3.1" (verdict := partialProof) (severity := remark)]
alias thm_3_1_mean := mean_W
/-- Theorem 3.1: the standardized drift is `d_∞(p₀ − p₁)√(p(1 − p))/(m^η √(p_θ(1 − p_θ)))`. -/
@[paper_result "Theorem 3.1" (verdict := partialProof) (severity := remark)]
alias thm_3_1_drift := drift_eq
/-- Theorem 3.1: the drift vanishes when `p₀ = p₁`, so the test keeps its level for the null it
tests; the inflated rejection rate is against a different null (equal stand-alone performance). -/
@[paper_result "Theorem 3.1" (verdict := partialProof) (severity := remark)]
alias thm_3_1_null := drift_zero

/-- Eq. (3.2): the drift of the ranking example is `−5√19/21`. -/
@[paper_result "Equation (3.2)" (verdict := asStated)]
alias eq_3_2 := Ranking.ranking_drift_eq

/-- Eq. (3.4): `V₁` is the covariance of one post-sell-out step `(p − I, (1 − I)Z − (1 − p)p_θ,
I·Z − p p_θ)`. -/
@[paper_result "Equation (3.4)" (verdict := asStated)]
alias eq_3_4 := V1_eq_stepCov

/-- Example 3.6: `(p₀ − p_θ)/m₀^η = 1/2 = (p₁ − p_θ)/m₁^η`. -/
@[paper_result "Example 3.6" (verdict := asStated)]
alias ex_3_6 := Ranking.drift_ratios_eq_half

/-- Corollary 3.7, exact part: its limit simplifies to `W²/(p(1 − p)p_θ(1 − p_θ))`. -/
@[paper_result "Corollary 3.7" (verdict := partialProof)]
alias cor_3_7 := chiInf_eq

/-- Example 3.8: `349/896 > 223/842`, so Algorithm 0 is better on separate inventory. -/
@[paper_result "Example 3.8" (verdict := asStated) (severity := remark)]
alias ex_3_8_rates := Ranking.picky_drift_ratios
/-- Example 3.8: eq. (3.7) and the sign condition hold together iff one Gaussian
`A > ½√(p_θ(1 − p_θ)q)`, so the power is `1 − Φ(z_{1−α/2} + a)` exactly (`≈ 0.00192` at
`d_∞ = 1/2`) and is below `α/2` for every `d_∞ > 0`; the Monte Carlo is unnecessary. -/
@[paper_result "Example 3.8" (verdict := asStated) (severity := remark)]
alias ex_3_8_power := power_event_iff

/-! ### Not formalized -/

/-- The motivating simulation; no mathematical claim beyond eq. (3.1). -/
paper_not_formalized "Example 1.1"

/-- The step rule. Its second case defines `R_k` through `S_k` itself; it should read
`(S_{k−1} + ξ_k, (T_{k−1} + η_k) ∧ c_n)`. -/
paper_not_formalized "Assumption (A5)" (severity := nit)

/-- The rejection probability `P((𝒩 + 1.0378)² > q_{95%}) = 0.1795898…`, from eq. (3.2) and
Theorem 3.1; checked in Python. -/
paper_not_formalized "Example 3.2"

/-- Regular variation of `c_n`: a hypothesis of the limit theorems. -/
paper_not_formalized "Equation (2.1)"

/-- Strong law for `C_n^{(p)}` under `P_p`; a consequence of Theorem 3.4. Needs the strong law for
the hitting time `τ₁(n)`. -/
paper_not_formalized "Theorem 3.3"

/-- Strong laws for `L_n^{(i)}`; the limits are the fluid values `(1 − p)p_θ + c_∞(1 − p)(p₀ −
p_θ)/m^η` (checked by hand). The case `c_∞ = 1/m^η` is not covered. -/
paper_not_formalized "Theorem 3.4" (severity := remark)

/-- Joint CLT for `(N⁽⁰⁾, N⁽¹⁾, L⁽⁰⁾, L⁽¹⁾)` at scale `√n`; follows from Theorem 3.9 at `t = 1`
with `c_∞ = 0`. Its mean and `V₁` are checked (`eq_3_4`). -/
paper_not_formalized "Theorem 3.5"

/-- The pure-strategy limits; consistent with `V₁` at `p ∈ {0, 1}` (checked by hand). -/
paper_not_formalized "Equation (3.5)"

/-- The pure-strategy limit under `P₁`. -/
paper_not_formalized "Equation (3.6)"

/-- The limit form of `χ² > q` with `p = 1/2`; its use is formalized in `ex_3_8_power`. -/
paper_not_formalized "Equation (3.7)"

/-- The `7 × 7` step covariance `V`. Every entry matches the step covariance except the
`(ξ, η)` block, which inherits the §2 mixture error (Python check). -/
paper_not_formalized "Equation (3.8)" (severity := minor)

/-- The functional CLT. For `0 < c_∞ < 1/m^η` the printed limit mixes time scales of correlated
Brownian coordinates (`B₁(t/m^η)` with `B₅(t)`, and `B₆(t/m^η)` with `B₆(t)`); its variance at
`t = 1` disagrees with a simulation of the walk (`0.0429` printed, `0.0319` derived, `0.032 ±
0.001` simulated). The case `c_∞ = 0`, which gives Theorems 3.1 and 3.5, is unaffected. -/
paper_not_formalized "Theorem 3.9" (severity := moderate)

/-- The FCLT display for `0 < c_∞ < 1/m^η`; see Theorem 3.9. -/
paper_not_formalized "Equation (3.9)" (severity := moderate)

/-- The FCLT display for `c_∞ > 1/m^η`. -/
paper_not_formalized "Equation (3.10)"

/-- `sup |τ₂ − τ₁|/√c_n → 0` in probability. -/
paper_not_formalized "Lemma 4.1"

/-- `(τ₂ − τ₁)/c_n → 0` almost surely. -/
paper_not_formalized "Lemma 4.2"

/-- Donsker's invariance principle for the step sums. -/
paper_not_formalized "Proposition 4.3"

end Paper
end BohleMarynychMeiners
end ExperimentLib
