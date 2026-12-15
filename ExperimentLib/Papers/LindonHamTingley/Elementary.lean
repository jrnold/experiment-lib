/-
Two elementary lemmas from the appendices of Lindon, Ham, Tingley & Bojinov
(arXiv:2210.08589v5).

* `inverse_one_sub_eq_tsum` (**Lemma B.4**): the Neumann series `(I - T)⁻¹ = Σ_{k ≥ 0} T^k` for
  `‖T‖ < 1`, in any complete normed ring (matrices with an operator norm included), from Mathlib's
  `NormedRing.inverse_one_sub`.
* `hasSum_neg_log_one_sub` (**Lemma B.5**, `d = 1`): `log(1 - t) = -Σ_{k ≥ 1} t^k/k` for `|t| < 1`,
  from Mathlib's `Real.hasSum_pow_div_log_of_abs_lt_one`. The matrix version (log-determinant
  as a trace series) is not formalized; the paper states it without proof.
* `rpow_sub_rpow_one_sub_le` (**Lemma C.3**): `v^λ - v^{1-λ} ≤ (1 - λ)(1 - v)` for `v ∈ (0, 1]`,
  `λ ∈ [0, 1]`. The paper's proof argues by curvature and swaps "convex" and "concave"; for
  `λ < 1/2` (the case Theorem 5.5 uses) the function is concave, and concavity with the endpoint
  values does not give the bound. The proof here is Bernoulli's inequality `v^λ ≤ 1 + λ(v - 1)`
  together with `v ≤ v^{1-λ}`.
-/
module

public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace ExperimentLib
namespace LindonHamTingley

/-- **Lemma B.4.** `(1 - t)⁻¹ = Σ_{k ≥ 0} tᵏ` when `‖t‖ < 1`. -/
theorem inverse_one_sub_eq_tsum {R : Type*} [NormedRing R] [HasSummableGeomSeries R] (t : R)
    (h : ‖t‖ < 1) :
    Ring.inverse (1 - t) = ∑' n : ℕ, t ^ n := by
  rw [NormedRing.inverse_one_sub t h]
  rfl

/-- **Lemma B.5, `d = 1`.** `-log(1 - t) = Σ_{k ≥ 0} t^{k+1}/(k+1)` when `|t| < 1`. -/
theorem hasSum_neg_log_one_sub {t : ℝ} (h : |t| < 1) :
    HasSum (fun k : ℕ => t ^ (k + 1) / (k + 1)) (-Real.log (1 - t)) :=
  Real.hasSum_pow_div_log_of_abs_lt_one h

/-- **Lemma C.3.** `v^λ - v^{1-λ} ≤ (1 - λ)(1 - v)` for `0 < v ≤ 1` and `0 ≤ λ ≤ 1`. -/
theorem rpow_sub_rpow_one_sub_le {v l : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    v ^ l - v ^ (1 - l) ≤ (1 - l) * (1 - v) := by
  have h1 : v ^ l ≤ 1 + l * (v - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := v - 1) (by linarith) hl0 hl1
    simpa using this
  have h2 : v ≤ v ^ (1 - l) := by
    have := Real.rpow_le_rpow_of_exponent_ge hv0 hv1 (show 1 - l ≤ 1 by linarith)
    simpa using this
  nlinarith

end LindonHamTingley
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonHamTingley

@[deprecated (since := "2026-12-13")] alias lemma_B_4 := inverse_one_sub_eq_tsum
@[deprecated (since := "2026-12-13")] alias lemma_B_5_scalar := hasSum_neg_log_one_sub
@[deprecated (since := "2026-12-13")] alias lemma_C_3 := rpow_sub_rpow_one_sub_le

end ExperimentLib.LindonHamTingley
