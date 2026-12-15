/-
The variance formulas of Dimmery, Bakshy & Sekhon (arXiv:1904.12918v1): Eq. (3) in §2 and its
appendix derivation, Eqs. (9)–(11), plus the mixture view of Appendix B.

* `posterior_first_term`, `posterior_second_term`: with `τ⁻² | m ~ Gamma((K − 3)/2, s²/2)` (the
  untruncated posterior of Appendix B), `E[(1 − σ²τ⁻²)σ²] = (1 − ξ)σ²` and
  `σ⁴(E[τ⁻²]/K + d² Var(τ⁻²)) = σ²ξ/K + 2ξ²d²/(K − 3)` with `ξ = σ²(K − 3)/s²` and `d = mₖ − m̄`.
  Eqs. (10)–(11) write `≈`; given the Gamma posterior both are exact (`varApp`).
* `varMain_sub_varApp`: Eq. (3) in §2 prints `ξ s²/K` where the derivation gives `ξ σ²/K`; the
  two differ by `ξ (s² − σ²)/K`. With the unclipped `ξ`, the printed term is `σ²(K − 3)/K`, which
  does not shrink with `ξ`, and `varMain_ge` shows Eq. (3) is at least the unshrunk variance `σ²`
  whenever `s² ≥ Kσ²` (`ξ ≤ (K − 3)/K`).
* `mixture_mean`, `mixture_var`: the two-component mixture of Appendix B has mean `mₖᴶˢ` and
  variance `(1 − ξ)σ² + ξσ²/K + ξ(1 − ξ)(mₖ − m̄)²`, as printed.
-/
module

public import TauCeti.Probability.Distributions.Gamma.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace DimmeryBakshySekhon

/-- Eq. (9) (Appendix B): `(1 − ξ)σ² + ξσ²/K + 2ξ²d²/(K − 3)`. -/
noncomputable def varApp (σ2 K ξ d : ℝ) : ℝ :=
  (1 - ξ) * σ2 + ξ * σ2 / K + 2 * ξ ^ 2 * d ^ 2 / (K - 3)

/-- Eq. (3) (§2) as printed: `(1 − ξ)σ² + ξ s²/K + 2ξ²d²/(K − 3)`. -/
noncomputable def varMain (σ2 K ξ s2 d : ℝ) : ℝ :=
  (1 - ξ) * σ2 + ξ * s2 / K + 2 * ξ ^ 2 * d ^ 2 / (K - 3)

/-- Eq. (10): `E[(1 − σ²τ⁻²)σ²] = (1 − ξ)σ²` under `τ⁻² ~ Gamma((K − 3)/2, s²/2)`. -/
theorem posterior_first_term {σ2 K s2 : ℝ} (hK : 3 < K) (hs : 0 < s2) :
    ∫ l, (1 - σ2 * l) * σ2 ∂(gammaMeasure ((K - 3) / 2) (s2 / 2)) =
      (1 - σ2 * (K - 3) / s2) * σ2 := by
  have ha : 0 < (K - 3) / 2 := by linarith
  have hr : 0 < s2 / 2 := by linarith
  have _ := isProbabilityMeasure_gammaMeasure ha hr
  have hint : Integrable (fun l : ℝ => l) (gammaMeasure ((K - 3) / 2) (s2 / 2)) :=
    (TauCeti.Probability.memLp_id_gammaMeasure ha hr).integrable one_le_two
  rw [integral_mul_const, integral_sub (integrable_const 1) (hint.const_mul σ2), integral_const,
    integral_const_mul, TauCeti.Probability.integral_id_gammaMeasure ha hr]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  field_simp

/-- Eq. (11): `σ⁴ (E[τ⁻²]/K + d² Var(τ⁻²)) = σ²ξ/K + 2ξ²d²/(K − 3)` with `ξ = σ²(K − 3)/s²`. -/
theorem posterior_second_term {σ2 K s2 : ℝ} (d : ℝ) (hK : 3 < K) (hs : 0 < s2) (hK0 : K ≠ 0) :
    σ2 ^ 2 * ((∫ l, l ∂(gammaMeasure ((K - 3) / 2) (s2 / 2))) / K +
        d ^ 2 * variance id (gammaMeasure ((K - 3) / 2) (s2 / 2))) =
      (σ2 * (K - 3) / s2) * σ2 / K + 2 * (σ2 * (K - 3) / s2) ^ 2 * d ^ 2 / (K - 3) := by
  have ha : 0 < (K - 3) / 2 := by linarith
  have hr : 0 < s2 / 2 := by linarith
  rw [TauCeti.Probability.integral_id_gammaMeasure ha hr,
    TauCeti.Probability.variance_id_gammaMeasure ha hr]
  have : K - 3 ≠ 0 := by linarith
  field_simp

/-- Eqs. (9)–(11) combined: the posterior variance under the Gamma posterior is `varApp`. -/
theorem posterior_var_eq {σ2 K s2 : ℝ} (d : ℝ) (hK : 3 < K) (hs : 0 < s2) (hK0 : K ≠ 0) :
    (∫ l, (1 - σ2 * l) * σ2 ∂(gammaMeasure ((K - 3) / 2) (s2 / 2))) +
      σ2 ^ 2 * ((∫ l, l ∂(gammaMeasure ((K - 3) / 2) (s2 / 2))) / K +
        d ^ 2 * variance id (gammaMeasure ((K - 3) / 2) (s2 / 2))) =
      varApp σ2 K (σ2 * (K - 3) / s2) d := by
  rw [posterior_first_term hK hs, posterior_second_term d hK hs hK0, varApp]
  ring

/-- Eq. (3) and Eq. (9) differ by `ξ (s² − σ²)/K`. -/
theorem varMain_sub_varApp (σ2 K ξ s2 d : ℝ) :
    varMain σ2 K ξ s2 d - varApp σ2 K ξ d = ξ * (s2 - σ2) / K := by
  unfold varMain varApp; ring

/-- With the unclipped `ξ = σ²(K − 3)/s²`, Eq. (3)'s middle term is `σ²(K − 3)/K`, whatever `s²`. -/
theorem varMain_middle {σ2 K s2 : ℝ} (hs : s2 ≠ 0) :
    (σ2 * (K - 3) / s2) * s2 / K = σ2 * (K - 3) / K := by
  field_simp

/-- Eq. (3) as printed is at least the unshrunk variance `σ²` whenever `ξ ≤ (K − 3)/K`, i.e.
`s² ≥ Kσ²`: the interval for the shrunk estimate is then no narrower than the unshrunk one. -/
theorem varMain_ge {σ2 K s2 : ℝ} (d : ℝ) (hK : 3 < K) (hσ : 0 ≤ σ2) (hs : K * σ2 ≤ s2)
    (hs0 : 0 < s2) : σ2 ≤ varMain σ2 K (σ2 * (K - 3) / s2) s2 d := by
  have hK0 : 0 < K := by linarith
  have h3 : 0 < K - 3 := by linarith
  have hextra : 0 ≤ 2 * (σ2 * (K - 3) / s2) ^ 2 * d ^ 2 / (K - 3) := by positivity
  have hξ : σ2 * (K - 3) / s2 ≤ (K - 3) / K := by
    rw [div_le_div_iff₀ hs0 hK0]; nlinarith
  unfold varMain
  rw [varMain_middle hs0.ne']
  have : (1 - σ2 * (K - 3) / s2) * σ2 + σ2 * (K - 3) / K ≥ σ2 := by
    have : σ2 * (K - 3) / s2 * σ2 ≤ (K - 3) / K * σ2 := mul_le_mul_of_nonneg_right hξ hσ
    have e : σ2 * (K - 3) / K = (K - 3) / K * σ2 := by ring
    nlinarith
  linarith

/-- A numerical instance (`K = 10`, `σ² = 1`, `s² = 70`, `d = 1`, so `ξ = 1/10`): Eq. (3) gives
`1.6029`, Eq. (9) gives `0.9129`, and the unshrunk variance is `1`. -/
theorem var_example :
    varMain 1 10 (1 / 10) 70 1 = 561 / 350 ∧ varApp 1 10 (1 / 10) 1 = 639 / 700 := by
  unfold varMain varApp; constructor <;> norm_num

/-- Appendix B, mixture view: weight `1 − ξ` on `N(mₖ, σ²)` and `ξ` on `N(m̄, σ²/K)`. The mean is
the James–Stein estimate. -/
theorem mixture_mean (ξ mk mb : ℝ) : (1 - ξ) * mk + ξ * mb = mb + (1 - ξ) * (mk - mb) := by ring

/-- The mixture's variance (second moment minus squared mean) is
`(1 − ξ)σ² + ξσ²/K + ξ(1 − ξ)(mₖ − m̄)²`, as printed. -/
theorem mixture_var (ξ mk mb σ2 K : ℝ) :
    ((1 - ξ) * (σ2 + mk ^ 2) + ξ * (σ2 / K + mb ^ 2)) - ((1 - ξ) * mk + ξ * mb) ^ 2 =
      (1 - ξ) * σ2 + σ2 * ξ / K + ξ * (1 - ξ) * (mk - mb) ^ 2 := by ring

end DimmeryBakshySekhon
end ExperimentLib
