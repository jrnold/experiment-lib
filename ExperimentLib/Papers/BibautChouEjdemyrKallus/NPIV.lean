/-
Proposition 1 of Bibaut, Chou, Ejdemyr & Kallus (arXiv:2402.17637v2), §3.3: the OLS parameter
under the nonparametric IV model `S = μ_S(T) + π_S(T)A + η`, `Y = μ_Y(T) + h(S) + ε`.

The paper claims `θ₁(Λ_K) = (∑ₜ πₜπₜᵀ)⁻¹ ∑ₜ πₜπₜᵀ E[∇h(S(t, 0))] + O(Mε)` under small effects
(`‖πₜ‖∞ ≤ ε`) and a bounded Hessian (`‖∇²h‖ ≤ M`). Its proof replaces the centred covariances of
`Λ_K` with uncentred second moments, which is valid only when the effects average to zero.

* `uncentred_lead_counterexample`: one secondary metric, `K = 2`, `h(s) = s²/2` (`M = 1`), control
  means `(0, 1)` and effects `(ε, 2ε)`: `θ₁ = 2 + 3ε/2` while the paper's leading term is `4/5`, so
  the gap is at least `6/5` for every `ε > 0`, not `O(Mε)`.
* `abs_theta1_sub_centred_lead_le`: with the centred leading term `Cov_K(π, πg)/Var_K(π)` and a
  conditioning assumption `Var_K(π) ≥ c ε²`, the remainder is at most `Mε/c` (one secondary metric).
  Here the Taylor bound `|rₜ| ≤ M πₜ²/2` is a hypothesis; `prop1_centred` (`NPIVModel.lean`) proves
  it from the model and Assumption 2.
-/
module

public import ExperimentLib.Papers.BibautChouEjdemyrKallus.Identification

@[expose] public section

open scoped BigOperators
open Finset Matrix

namespace ExperimentLib
namespace BibautChouEjdemyrKallus

/-- The structural function of the counterexample, `h(s) = s²/2`: `h'' = 1`, so `M = 1`. -/
noncomputable def hQuad (s : ℝ) : ℝ := s ^ 2 / 2

/-- **Proposition 1 is false as stated.** Take one secondary metric, `K = 2` experiments,
`η = 0`, control means `S(t, 0) = μₜ` with `μ = (0, 1)`, first-stage effects `π = (ε, 2ε)` and
`h(s) = s²/2`, so `τ_Y(t) = h(μₜ + πₜ) − h(μₜ)` and `E[∇h(S(t, 0))] = μₜ`. For
[every `ε ≠ 0`](hyp:hε), [`θ₁(Λ_K) = 2 + 3ε/2` while the paper's leading term
`(∑ πₜ²)⁻¹ ∑ πₜ² μₜ = 4/5`](goal). As `ε → 0` the gap `6/5 + 3ε/2`
tends to `6/5`, so it is not `O(Mε)` with `M = 1`. -/
theorem uncentred_lead_counterexample (ε : ℝ) (hε : ε ≠ 0) :
    let μ : Fin 2 → ℝ := ![0, 1]
    let π : Fin 2 → ℝ := ![ε, 2 * ε]
    let τS : Fin 2 → Fin 1 → ℝ := fun t _ => π t
    let τY : Fin 2 → ℝ := fun t => hQuad (μ t + π t) - hQuad (μ t)
    theta1 τS τY 0 = 2 + 3 * ε / 2 ∧
      (∑ t, π t ^ 2)⁻¹ * ∑ t, π t ^ 2 * μ t = 4 / 5 := by
  intro μ π τS τY
  refine ⟨?_, ?_⟩
  · rw [theta1_fin_one]
    simp [lamSY, lamSS, covK, Fin.sum_univ_two, τS, τY, μ, π, hQuad]
    field_simp; ring
  · simp [Fin.sum_univ_two, π, μ]
    field_simp; ring

/-- `Cov_K(π, r)` is bounded by `2 ε max |r|` when every `|πₜ| ≤ ε`. -/
lemma abs_covK_le {K : ℕ} (hK : K ≠ 0) (π r : Fin K → ℝ) (ε R : ℝ)
    (hπ : ∀ t, |π t| ≤ ε) (hr : ∀ t, |r t| ≤ R) :
    |covK π r| ≤ 2 * ε * R := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have hR : 0 ≤ R := le_trans (abs_nonneg _) (hr ⟨0, Nat.pos_of_ne_zero hK⟩)
  have hbar : |(1 / K : ℝ) * ∑ s, π s| ≤ ε := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / K)]
    calc 1 / K * |∑ s, π s| ≤ 1 / K * ∑ s, |π s| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ 1 / K * ∑ _s : Fin K, ε :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hπ s) (by positivity)
      _ = ε := by simp; field_simp
  rw [covK_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / K)]
  calc 1 / K * |∑ t, (π t - 1 / K * ∑ s, π s) * r t|
      ≤ 1 / K * ∑ t, |(π t - 1 / K * ∑ s, π s) * r t| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ 1 / K * ∑ _t : Fin K, (2 * ε * R) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
        rw [abs_mul]
        have h1 : |π t - 1 / K * ∑ s, π s| ≤ 2 * ε :=
          (abs_sub _ _).trans (by linarith [hπ t, hbar])
        exact mul_le_mul h1 (hr t) (abs_nonneg _) (by linarith [abs_nonneg (π t), hπ t])
    _ = 2 * ε * R := by simp; field_simp

/-- **Proposition 1, repaired (one secondary metric).** Write the Taylor expansion as
[`τ_Y(t) = πₜ gₜ + rₜ`](hyp:hτ) with [`|rₜ| ≤ M πₜ²/2`](hyp:hr). In the paper
`gₜ = E[h'(S(t, 0))]`, and `prop1_centred` proves the expansion.
Under [small effects `|πₜ| ≤ ε`](hyp:hπ) and [the conditioning assumption
`Var_K(π) ≥ c ε²`](hyp:hvar), [`|θ₁(Λ_K) − Cov_K(π, πg)/Var_K(π)| ≤ Mε/c`](goal). The leading
term uses centred moments; the paper's uncentred `(∑ π²)⁻¹ ∑ π² g` is a different number
(`uncentred_lead_counterexample`). -/
theorem abs_theta1_sub_centred_lead_le {K : ℕ} (hK : K ≠ 0) (π g r τY : Fin K → ℝ) (ε M c : ℝ)
    (hτ : ∀ t, τY t = π t * g t + r t) (hM : 0 ≤ M) (hr : ∀ t, |r t| ≤ M * π t ^ 2 / 2)
    (hπ : ∀ t, |π t| ≤ ε) (hε : 0 < ε) (hc : 0 < c) (hvar : c * ε ^ 2 ≤ covK π π) :
    |theta1 (fun t (_ : Fin 1) => π t) τY 0 - covK π (fun t => π t * g t) / covK π π| ≤ M * ε
    / c := by
  have hvpos : 0 < covK π π := lt_of_lt_of_le (by positivity) hvar
  have hrb : ∀ t, |r t| ≤ M * ε ^ 2 / 2 := by
    intro t
    refine (hr t).trans ?_
    have : π t ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hπ t) 2
    have := mul_le_mul_of_nonneg_left this hM
    linarith
  rw [theta1_fin_one]
  simp only [lamSY, lamSS]
  have hτ' : τY = fun t => π t * g t + r t := funext hτ
  rw [hτ', covK_add_right, add_div, add_sub_cancel_left, abs_div, abs_of_pos hvpos,
    div_le_div_iff₀ hvpos hc]
  have hcov := abs_covK_le hK π r ε (M * ε ^ 2 / 2) hπ hrb
  calc |covK π r| * c ≤ (2 * ε * (M * ε ^ 2 / 2)) * c :=
        mul_le_mul_of_nonneg_right hcov hc.le
    _ = M * ε * (c * ε ^ 2) := by ring
    _ ≤ M * ε * covK π π := mul_le_mul_of_nonneg_left hvar (by positivity)

end BibautChouEjdemyrKallus
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.BibautChouEjdemyrKallus

@[deprecated (since := "2026-12-13")] alias prop1_counterexample := uncentred_lead_counterexample
@[deprecated (since := "2026-12-13")] alias prop1_repaired := abs_theta1_sub_centred_lead_le

end ExperimentLib.BibautChouEjdemyrKallus
