/-
Index of Bohle, Marynych & Meiners, "A fundamental problem of hypothesis testing with finite
inventory in e-commerce" (arXiv:2006.05786v1), by the paper's numbering (results numbered within
sections; equations `(s.k)`). `docs/notes/bohle-marynych-meiners-proof-check.md` gives the
verdicts.

The paper's results are limit theorems for a two-dimensional random walk in a strip (strong laws
and a functional CLT in Skorokhod space). None is formalized. PaperLib has the scalar Donsker
theorem and the Skorokhod `J₁` topology; the seven-dimensional version and the first-passage
functional CLT that Theorem 3.9 uses were not found. Theorems 3.1 and 3.5 need neither and look
formalizable from existing results (see the note). What is formalized is exact algebra: the
chi-squared identity (3.1), the covariance `V₁`, the algebra that follows the weak limit in the
proof of Theorem 3.1, the event identity in Example 3.8, and the arithmetic of the ranking
examples.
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
  source := .latex
  review := .rederivation

/-! ### §2: the model and the running example -/

/-- §2, notation: for weights on a finite set and a real function `f`,
`Var_{μ_p} f = p Var_{μ₁} f + (1 − p) Var_{μ₀} f + p(1 − p)(E_{μ₁} f − E_{μ₀} f)²`; the paper's
`C = pC₁ + (1 − p)C₀` drops the last term. -/
@[paper_result "Section 2, covariance of mu_p" (verdict := corrected) (severity := minor)]
alias sec_2_cov := mixVar_eq
/-- §2, notation: for the point masses at `0` and `1` and `p = 1/2`, both variances are `0` but
the mixture variance is `1/4`. (Point masses violate (A2).) -/
@[paper_result "Section 2, covariance of mu_p" (verdict := corrected) (severity := minor)]
alias sec_2_cov_counterexample := mixVar_counterexample
/-- §2, notation: a counterexample with both laws positive on `{0,1}²`, as (A2) requires. At
`p = 1/2` the mixture variance of `η` is `1/4`, but `p Var_{μ₁} η + (1 − p) Var_{μ₀} η = 3/16`. -/
@[paper_result "Section 2, covariance of mu_p" (verdict := corrected) (severity := minor)]
alias sec_2_cov_counterexample_pos := mixVar_counterexample_pos

/-- Example 2.1: the arithmetic behind `μ₀ = (948, 4, 48)/1000` on `(0,0), (0,1), (1,0)`, from the
printed branch probabilities; no law or decision tree is formalized. -/
@[paper_result "Example 2.1" (verdict := partialProof) (severity := nit) (scope := numerical)]
alias ex_2_1_mu0 := Ranking.alg0_tree_probs
/-- Example 2.1: the arithmetic behind `μ₁ = (91, 8, 1)/100`, likewise. -/
@[paper_result "Example 2.1" (verdict := partialProof) (severity := nit) (scope := numerical)]
alias ex_2_1_mu1 := Ranking.alg1_tree_probs
/-- Example 2.1: the sums `p₀ = 52/1000`, `p₁ = 9/100`, `m^η = 42/1000`, on typed-in values. -/
@[paper_result "Example 2.1" (verdict := partialProof) (severity := nit) (scope := numerical)]
alias ex_2_1_rates := Ranking.ranking_rates
/-- Example 2.1: neither `μ₀` nor `μ₁` is positive at every point of `{0,1}²`, so the running
example violates (A2) as printed. -/
@[paper_result "Example 2.1" (verdict := partialProof) (severity := nit) (scope := numerical)]
alias ex_2_1_A2 := Ranking.not_forall_mu0_pos_and_mu1_pos

/-! ### §3: the chi-squared test -/

/-- Eq. (3.1): Pearson's statistic equals `n(L₀N₁ − L₁N₀)²/(N₀N₁L(n − L))`. -/
@[paper_result "Equation (3.1)" (verdict := asStated)]
alias eq_3_1 := chiSq_eq

/-- Theorem 3.1 is not formalized. This is an algebraic step of its proof: the expression printed as
the Corollary 3.7 limit equals `W²/(p(1 − p)p_θ(1 − p_θ))`. -/
@[paper_result "Theorem 3.1" (verdict := notFormalized) (severity := remark)]
alias thm_3_1_reduce := chiInf_eq
/-- Theorem 3.1 (not formalized), a step: `wᵀ V₁ w = p(1 − p)p_θ(1 − p_θ)` for the coefficients
`w = (−p_θ, p, −(1 − p))` of `W`. -/
@[paper_result "Theorem 3.1" (verdict := notFormalized) (severity := remark)]
alias thm_3_1_var := var_W
/-- Theorem 3.1 (not formalized), a step: `p d₂ − (1 − p) d₃ = d_∞ p(1 − p)(p₀ − p₁)/m^η` for the
paper's `d₂`, `d₃`. -/
@[paper_result "Theorem 3.1" (verdict := notFormalized) (severity := remark)]
alias thm_3_1_mean := mean_W
/-- Theorem 3.1 (not formalized), a step: `d_∞ p(1 − p)(p₀ − p₁)/m^η` divided by
`√(p(1 − p)p_θ(1 − p_θ))` is the printed drift, `d_∞(p₀ − p₁)√(p(1 − p))/(m^η √(p_θ(1 − p_θ)))`. -/
@[paper_result "Theorem 3.1" (verdict := notFormalized) (severity := remark)]
alias thm_3_1_drift := drift_eq
/-- Theorem 3.1 (not formalized): the numerator of the drift is zero at `p₀ = p₁`. That the test
then keeps its asymptotic level follows from Theorem 3.1, by hand. -/
@[paper_result "Theorem 3.1" (verdict := notFormalized) (severity := remark)]
alias thm_3_1_null := drift_zero

/-- Eq. (3.2): `(½ · (−38/1000) · ½)/((42/1000)√(19/400)) = −5√19/21`. The decimal `−1.037833` is
checked in Python. -/
@[paper_result "Equation (3.2)" (verdict := asStated) (scope := numerical)]
alias eq_3_2 := Ranking.ranking_drift_eq

/-- Eq. (3.4): `V₁` is the second-moment matrix of one post-sell-out step
`(p − I, (1 − I)Z − (1 − p)p_θ, I·Z − p p_θ)`, which is centred (`step_mean`). -/
@[paper_result "Equation (3.4)" (verdict := asStated) (scope := definition)]
alias eq_3_4 := V1_eq_stepCov

/-- Example 3.6: `(p₀ − p_θ)/m₀^η = 1/2 = (p₁ − p_θ)/m₁^η`, on the printed values. That the limit
laws (3.5) and (3.6) then coincide is not stated in Lean. -/
@[paper_result "Example 3.6" (verdict := partialProof)]
alias ex_3_6 := Ranking.drift_ratios_eq_half

/-- Corollary 3.7 is not formalized: no convergence is stated. The expression printed as its limit
simplifies to `W²/(p(1 − p)p_θ(1 − p_θ))` (the same identity as `thm_3_1_reduce`). -/
@[paper_result "Corollary 3.7" (verdict := notFormalized)]
alias cor_3_7 := chiInf_eq

/-- Example 3.8: the two printed ratios are `349/896` and `223/842`, and `349/896 > 223/842`. The
comparison of the algorithms, which rests on (3.5) and (3.6), is not stated in Lean. -/
@[paper_result "Example 3.8" (verdict := partialProof) (severity := remark)]
alias ex_3_8_rates := Ranking.picky_drift_ratios
/-- Example 3.8: eq. (3.7) and the sign condition hold together iff `A > ½√(p_θ(1 − p_θ)q)`. By
hand, `A` is Gaussian, so the power is `1 − Φ(z_{1−α/2} + a)`, about `0.00192`; that step is not in
Lean. -/
@[paper_result "Example 3.8" (verdict := partialProof) (severity := remark)]
alias ex_3_8_power := power_event_iff

/-! ### Not formalized -/

/-- The motivating simulation; no mathematical claim beyond eq. (3.1). -/
paper_not_formalized "Example 1.1" (scope := noClaim)

/-- The step rule. Its second case defines `R_k` through `S_k` itself; it should read
`(S_{k−1} + ξ_k, (T_{k−1} + η_k) ∧ c_n)`. -/
paper_not_formalized "Assumption (A5)" (severity := nit) (scope := definition)

/-- The rejection probability `P((𝒩 + 1.0378)² > q_{95%}) = 0.1795898…`, from eq. (3.2) and
Theorem 3.1; checked in Python. -/
paper_not_formalized "Example 3.2" (scope := numerical)

/-- Regular variation of `c_n`: a hypothesis of the limit theorems. -/
paper_not_formalized "Equation (2.1)" (scope := definition)

/-- Strong law for `C_n^{(p)}` under `P_p`; a consequence of Theorem 3.4 at `c_∞ = 0`, where the
boundary error does not matter. Needs the strong law for the hitting time `τ₁(n)`. -/
paper_not_formalized "Theorem 3.3"

/-- Strong laws for `L_n^{(i)}`, false as printed (checked by hand and in Python, not in Lean). The
two regimes should be `c_∞ < m^η` and `c_∞ > m^η`, not `1/m^η`, since `τ₁(n)/n → c_∞/m^η`. With
`(ξ, η)` uniform on `{0,1}²` in both arms, `p = 1/2`, `θ = 0` and `c_n = n + 1`, the good never
sells out and `L_n^{(0)}/n → 3/8`; the printed limit is `3/4`. -/
paper_not_formalized "Theorem 3.4" (severity := moderate)

/-- Joint CLT for `(N⁽⁰⁾, N⁽¹⁾, L⁽⁰⁾, L⁽¹⁾)` at scale `√n`; the paper takes Theorem 3.9 at `t = 1`
with `c_∞ = 0`. `V₁` is checked (`eq_3_4`). It looks formalizable without a functional limit
theorem, from a multivariate CLT, the strong law and Lemma 4.1; future work. -/
paper_not_formalized "Theorem 3.5"

/-- The pure-strategy limits; consistent with `V₁` at `p ∈ {0, 1}` (checked by hand). -/
paper_not_formalized "Equation (3.5)"

/-- The pure-strategy limit under `P₁`. -/
paper_not_formalized "Equation (3.6)"

/-- The limit form of `χ² > q` with `p = 1/2`; `ex_3_8_power` simplifies the inequality. -/
paper_not_formalized "Equation (3.7)"

/-- The `7 × 7` step covariance `V`. Every entry matches the step covariance except the
`(ξ, η)` block, which inherits the §2 mixture error (Python check). -/
paper_not_formalized "Equation (3.8)" (severity := minor) (scope := definition)

/-- The functional CLT, wrong as printed for `c_∞ > 0` (by hand and in Python, not in Lean). The
regime boundary should be `m^η`, not `1/m^η` (see Theorem 3.4). For `0 < c_∞ < m^η` the printed
limit also reads correlated Brownian coordinates at different times (`B₁(t/m^η)` with `B₅(t)`, and
`B₆(t/m^η)` with `B₆(t)`) and inverts the exponent of `m^η` on `B₅`; its variance at `t = 1` is
`0.0429` in a test case, against `0.0319` derived and `0.032 ± 0.001` simulated. The case `c_∞ = 0`,
which gives Theorems 3.1 and 3.5, is unaffected. -/
paper_not_formalized "Theorem 3.9" (severity := moderate)

/-- The FCLT display for small `c_∞`. The condition should read `c_∞ < m^η`, not `c_∞ < 1/m^η`, and
for `c_∞ > 0` the limit law is wrong; see Theorem 3.9. -/
paper_not_formalized "Equation (3.9)" (severity := moderate)

/-- The FCLT display for large `c_∞`. The condition should read `c_∞ > m^η`, not `c_∞ > 1/m^η`. With
`m^η = 2`, `c_n = n`, `θ = 0`, `p = 1/2` and `p₀ = 0.9`, the display centres `L⁽⁰⁾` at `0.45 nt`,
but the good sells out near `n/2` and `L⁽⁰⁾/n → 0.225` (by hand and in Python). -/
paper_not_formalized "Equation (3.10)" (severity := moderate)

/-- `sup |τ₂ − τ₁|/√c_n → 0` in probability. True, but the printed proof needs `q > 0`, and (A1)
allows `q = 0`; there use the steps with `η = 1`, which (A2) gives positive probability (by hand).
-/
paper_not_formalized "Lemma 4.1" (severity := minor)

/-- `(τ₂ − τ₁)/c_n → 0` almost surely. True, but the printed proof needs `q > 0`; the repair is that
of Lemma 4.1 (by hand). -/
paper_not_formalized "Lemma 4.2" (severity := minor)

/-- Donsker's invariance principle for the seven-dimensional step sums. The stated covariance `V`
inherits the §2 mixture error in its `(ξ, η)` block whenever `m₁ ≠ m₀`. -/
paper_not_formalized "Proposition 4.3" (severity := minor)

end Paper
end BohleMarynychMeiners
end ExperimentLib
