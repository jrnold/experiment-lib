/-
The variance formulas of Dimmery, Bakshy & Sekhon (arXiv:1904.12918v1): Eq. (3) in §2 against its
appendix derivation, Eq. (9), and the first term, Eq. (10). `Posterior.lean` derives Eq. (9).

* `posterior_first_term`: with `τ⁻² | m ~ Gamma((K − 3)/2, s²/2)` (the untruncated posterior of
  Appendix B), `E[(1 − σ²τ⁻²)σ²] = (1 − ξ)σ²` exactly.
* `varMain_sub_varApp`: Eq. (3) prints `ξ s²/K` where the derivation gives `ξ σ²/K`; the two differ
  by `ξ (s² − σ²)/K`.
* Too large: when the cap on `ξ` does not bind, Eq. (3) is at least Eq. (9) (`varApp_le_varMain`),
  its middle term is `σ²(K − 3)/K` whatever `s²` (`varMain_middle`), and for `s² ≥ Kσ²` it is at
  least the unshrunk variance `σ²` (`varMain_ge`).
* Too small: for `s² < σ²` Eq. (3) is below Eq. (9) (`varMain_lt_varApp`), and with `ξ = 1` it goes
  to zero with `s²` (`varMain_capped_le`, `var_collapse_example`).
* `varApp_neg_example`: Eq. (9) with `ξ` not capped can be negative.
-/
module

public import ExperimentLib.Papers.DimmeryBakshySekhon.Estimator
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

/-- Eq. (3) and Eq. (9) differ by `ξ (s² − σ²)/K`. -/
theorem varMain_sub_varApp (σ2 K ξ s2 d : ℝ) :
    varMain σ2 K ξ s2 d - varApp σ2 K ξ d = ξ * (s2 - σ2) / K := by
  unfold varMain varApp; ring

/-- With `ξ = σ²(K − 3)/s²` not capped, Eq. (3)'s middle term is `σ²(K − 3)/K`, whatever `s²`. -/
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

/-- Eq. (9) is at most Eq. (3) when the cap on `ξ` does not bind (`σ²(K − 3) ≤ s²`, `K ≥ 4`): the
printed formula is then too large. -/
theorem varApp_le_varMain {σ2 K s2 : ℝ} (d : ℝ) (hK : 4 ≤ K) (hσ : 0 ≤ σ2) (hs : 0 < s2)
    (hcap : σ2 * (K - 3) ≤ s2) :
    varApp σ2 K (σ2 * (K - 3) / s2) d ≤ varMain σ2 K (σ2 * (K - 3) / s2) s2 d := by
  have h : 0 ≤ σ2 * (K - 3) / s2 * (s2 - σ2) / K := by
    have h1 : 0 ≤ σ2 * (K - 3) / s2 := div_nonneg (mul_nonneg hσ (by linarith)) hs.le
    have h2 : 0 ≤ s2 - σ2 := by nlinarith
    exact div_nonneg (mul_nonneg h1 h2) (by linarith)
  linarith [varMain_sub_varApp σ2 K (σ2 * (K - 3) / s2) s2 d]

/-- Eq. (3) is below Eq. (9) when `ξ > 0` and `s² < σ²`: the printed formula is then too small. -/
theorem varMain_lt_varApp {σ2 K ξ s2 : ℝ} (d : ℝ) (hK : 0 < K) (hξ : 0 < ξ) (hs : s2 < σ2) :
    varMain σ2 K ξ s2 d < varApp σ2 K ξ d := by
  have h : ξ * (s2 - σ2) / K < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hξ (by linarith)) hK
  linarith [varMain_sub_varApp σ2 K ξ s2 d]

/-- With `ξ` capped at one, Eq. (3) is at most `s²(1/K + 2/(K − 3))`, so it goes to zero as the
sample means come together (`d² ≤ s²`), while Eq. (9) stays at least `σ²/K`. -/
theorem varMain_capped_le {σ2 K s2 d : ℝ} (hK : 3 < K) (hd : d ^ 2 ≤ s2) :
    varMain σ2 K 1 s2 d ≤ s2 * (1 / K + 2 / (K - 3)) ∧ σ2 / K ≤ varApp σ2 K 1 d := by
  have h3 : 0 < K - 3 := by linarith
  unfold varMain varApp
  constructor
  · have : 2 * 1 ^ 2 * d ^ 2 / (K - 3) ≤ 2 * s2 / (K - 3) := by gcongr; linarith
    calc (1 - 1) * σ2 + 1 * s2 / K + 2 * 1 ^ 2 * d ^ 2 / (K - 3)
        ≤ (1 - 1) * σ2 + 1 * s2 / K + 2 * s2 / (K - 3) := by linarith
      _ = s2 * (1 / K + 2 / (K - 3)) := by ring
  · have : 0 ≤ 2 * 1 ^ 2 * d ^ 2 / (K - 3) := by positivity
    linarith [show (1 - 1) * σ2 + 1 * σ2 / K = σ2 / K by ring]

/-- **Eq. (3) can be far too small.** For `K = 4`, `σ = 1`, and `m = (−1/10, 0, 0, 1/10)`, Eq. (1)'s
`ξ` is `1`. At arm 1 Eq. (3) gives `1/40` and Eq. (9) gives `27/100`; at arm 2 they give `1/200`
and `1/4`. -/
theorem var_collapse_example :
    (varMain 1 4 (xi (fun _ => 1) closeM 0) (s2 closeM) (closeM 0 - mbar closeM) = 1 / 40 ∧
      varApp 1 4 (xi (fun _ => 1) closeM 0) (closeM 0 - mbar closeM) = 27 / 100) ∧
    (varMain 1 4 (xi (fun _ => 1) closeM 1) (s2 closeM) (closeM 1 - mbar closeM) = 1 / 200 ∧
      varApp 1 4 (xi (fun _ => 1) closeM 1) (closeM 1 - mbar closeM) = 1 / 4) := by
  simp only [xi_closeM, s2_closeM, mbar_closeM, varMain, varApp]
  norm_num [closeM]

/-- Eq. (9) with `ξ` not capped can be negative: `K = 10`, `σ² = 1`, `s² = 1`, `d = 0` (so `ξ = 7`)
gives `−53/10`. The untruncated Gamma law puts mass on `τ² < σ²`. -/
theorem varApp_neg_example : varApp 1 10 (1 * (10 - 3) / 1) 0 = -(53 / 10) := by
  unfold varApp; norm_num

end DimmeryBakshySekhon
end ExperimentLib
