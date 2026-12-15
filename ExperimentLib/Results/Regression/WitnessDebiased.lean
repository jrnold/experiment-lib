/-
Vacuity sweep (M28): the hypotheses of the debiased-regression theorems
(`RegressionDebiased.lean`) have models, and the conclusions have content. See
`docs/notes/regression-estimator.md` § Lean.

* `G5` is M26's witness (units 0 and 1 adjacent, both adjacent to 2 and 3, unit 4 isolated;
  clusters `{0}, {1, 2}, {3, 4}`), with real interference (`G5_interference` in
  `Witness/Regression.lean`). At every `p ∈ (0, 1)`, `P(ns) = 3p(1 − p) > 0`, every singular
  draw has an empty arm, and `E[Dᵢ | ns]` is the same for every unit, so the hypotheses of
  `regDebiasedBias_linearOutcome_eq_zero` hold (`eq_zero_hyps_G5`). At `p ≠ 1/2`, `m ≠ 0`
  (`regWMean_G5_ne_zero`): the debiasing removes M26's nonzero bias rather than doing nothing.
* `G4` (0 and 1 adjacent, 2 and 3 isolated; clusters `{0, 2}, {1}, {3}`): `P(ns) = p(1 − p) > 0`
  and `m = (1 − 2p)(−1/2, 1/2, 3/2, −3/2) ≠ 0` at `p ≠ 1/2`. There the hypotheses of
  `regDebiasedBias_linearOutcome_eq_zero` fail (`not_eq_zero_hyps_G4`), as does
  `RegSingularOnlyEmpty` (`not_singularOnlyEmpty_G4`), and the conditional bias is nonzero
  (`regDebiasedBias_example_ne_zero`), while the unconditional estimator `(w − m̄) ⬝ Y / P(ns)`
  is still exactly unbiased (`E_regDebiasedU_G4`). So the two normalizations differ.
-/
module

public import ExperimentLib.Results.Regression.RegressionDebiased
@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix
open Causalean.Experimentation.DesignBased
open ExperimentLib.RegressionExample ExperimentLib.RegressionDebiasedExample

namespace ExperimentLib.Witness.RegressionDebiased

variable (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

lemma hP5 : (design (C := Fin 3) p hp0.le hp1.le).E (regNs G5 clus5) ≠ 0 := by
  rw [E_regNs_G5]
  have : 0 < 1 - p := by linarith
  positivity

/-- On `G5`, `E[Dᵢ | ns]` is the same for every unit. -/
theorem regCondTreat_G5_const (i j : Fin 5) :
    regCondTreat G5 clus5 (design (C := Fin 3) p hp0.le hp1.le) i
      = regCondTreat G5 clus5 (design (C := Fin 3) p hp0.le hp1.le) j :=
  regCondTreat_eq_of_onlyEmpty p (E_lift_design p hp0.le hp1.le) singularOnlyEmpty_G5 i j

/-- **The hypotheses of `regDebiasedBias_linearOutcome_eq_zero` hold on `G5`**, with
`q = E[D₀ | ns]`. -/
theorem eq_zero_hyps_G5 : ∃ q,
    (∀ i, regCondTreat G5 clus5 (design (C := Fin 3) p hp0.le hp1.le) i = q)
      ∧ ∀ i, regCondShare G5 clus5 (design (C := Fin 3) p hp0.le hp1.le) i = q * hasNbr G5 i :=
  ⟨_, fun i => regCondTreat_G5_const p hp0 hp1 i 0,
    regCondShare_of_treat G5 clus5 _ _ fun i => regCondTreat_G5_const p hp0 hp1 i 0⟩

theorem eq_zero_G5 (α : Fin 5 → ℝ) (τd φ : ℝ) :
    regDebiasedBias G5 clus5 (design (C := Fin 3) p hp0.le hp1.le) (linearOutcome G5 α τd φ φ)
      = 0 := by
  obtain ⟨q, hD, hs⟩ := eq_zero_hyps_G5 p hp0 hp1
  exact regDebiasedBias_linearOutcome_eq_zero G5 clus5 _ α τd φ (hP5 p hp0 hp1) q hD hs

/-- **`m ≠ 0` on `G5` at `p ≠ 1/2`**: `m ⬝ α₅ = E[τ̂ | ns] − GATE = 23(1 − 2p)/15`. -/
theorem regWMean_G5_ne_zero (hp : p ≠ 1 / 2) :
    regWMean G5 clus5 (design (C := Fin 3) p hp0.le hp1.le) ≠ 0 := by
  intro hm
  have h := regBias_linearOutcome G5 clus5 α5 0 0 _ (hP5 p hp0 hp1)
  rw [regBias_example 0 0 p hp0 hp1] at h
  have hα : regCondE G5 clus5 (design (C := Fin 3) p hp0.le hp1.le)
      (regHat G5 clus5 fun i _ => α5 i)
      = regWMean G5 clus5 (design (C := Fin 3) p hp0.le hp1.le) ⬝ᵥ α5 := by
    rw [regWMean_dotProduct]
    rfl
  rw [hα, hm, zero_dotProduct] at h
  exact hp (by linarith)

/-- The unconditional estimator on `G5` is exactly unbiased too. -/
theorem E_regDebiasedU_G5 (α : Fin 5 → ℝ) (τd φ : ℝ) :
    (design (C := Fin 3) p hp0.le hp1.le).E
        (fun z => regDebiasedU G5 clus5 (design (C := Fin 3) p hp0.le hp1.le)
            (linearOutcome G5 α τd φ φ) z
          / (design (C := Fin 3) p hp0.le hp1.le).E (regNs G5 clus5))
      = gate (linearOutcome G5 α τd φ φ) :=
  E_regDebiasedU_design G5 clus5 α τd φ p hp0.le hp1.le (hP5 p hp0 hp1)

/-- **`m ≠ 0` on `G4` at `p ≠ 1/2`.** -/
theorem regWMean_G4_ne_zero (hp : p ≠ 1 / 2) :
    regWMean G4 clus4 (design (C := Fin 3) p hp0.le hp1.le) ≠ 0 := by
  intro hm
  have h := congrFun hm 0
  rw [regWMean_G4 p hp0 hp1] at h
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  norm_num at h
  exact hp (by linarith)

/-- **The hypotheses of `regDebiasedBias_linearOutcome_eq_zero` fail on `G4` at `p ≠ 1/2`**:
no `q` equals both `E[D₀ | ns] = 1 − p` and `E[D₁ | ns] = p`. -/
theorem not_eq_zero_hyps_G4 (hp : p ≠ 1 / 2) :
    ¬∃ q, ∀ i, regCondTreat G4 clus4 (design (C := Fin 3) p hp0.le hp1.le) i = q := by
  rintro ⟨q, hq⟩
  obtain ⟨h0, h1⟩ := regCondTreat_G4 p hp0 hp1
  rw [hq] at h0 h1
  exact hp (by linarith)

/-- **On `G4` the unconditional estimator is exactly unbiased** although the conditional one is
not (`regDebiasedBias_example_ne_zero`). -/
theorem E_regDebiasedU_G4 (α : Fin 4 → ℝ) (τd φ : ℝ) :
    (design (C := Fin 3) p hp0.le hp1.le).E
        (fun z => regDebiasedU G4 clus4 (design (C := Fin 3) p hp0.le hp1.le)
            (linearOutcome G4 α τd φ φ) z
          / (design (C := Fin 3) p hp0.le hp1.le).E (regNs G4 clus4))
      = gate (linearOutcome G4 α τd φ φ) :=
  E_regDebiasedU_design G4 clus4 α τd φ p hp0.le hp1.le (E_regNs_G4_ne p hp0 hp1)

/-- The `G4` conditional bias at `p = 1/4` with `τ_d = 1`, `φ = 0`: `−1/4`. -/
example (α : Fin 4 → ℝ) :
    regDebiasedBias G4 clus4 (design (C := Fin 3) (1 / 4) (by norm_num) (by norm_num))
      (linearOutcome G4 α 1 0 0) = -1 / 4 := by
  rw [regDebiasedBias_example α 1 0 (1 / 4) (by norm_num) (by norm_num)]
  norm_num

/-- The general bias formula at `q = p` on `G4`, evaluated. -/
example (α : Fin 4 → ℝ) (τd φ : ℝ) :
    -τd * ∑ i, regWMean G4 clus4 (design (C := Fin 3) p hp0.le hp1.le) i
        * (regCondTreat G4 clus4 (design (C := Fin 3) p hp0.le hp1.le) i - p)
      - φ * ∑ i, regWMean G4 clus4 (design (C := Fin 3) p hp0.le hp1.le) i
        * (regCondShare G4 clus4 (design (C := Fin 3) p hp0.le hp1.le) i - p * hasNbr G4 i)
      = -(1 - 2 * p) ^ 2 * (τd + φ / 2) := by
  rw [← regDebiasedBias_linearOutcome G4 clus4 _ α τd φ (E_regNs_G4_ne p hp0 hp1) p,
    regDebiasedBias_example α τd φ p hp0 hp1]

/-- At `p = 1/2` the debiased and plain estimates agree on every draw. -/
example (μ : Fin 4 → (Fin 4 → Bool) → ℝ) (z : Fin 3 → Bool) :
    regDebiased G4 clus4 (design (C := Fin 3) (1 / 2) (by norm_num) (by norm_num)) μ z
      = regHat G4 clus4 μ z :=
  regDebiased_half G4 clus4 μ z

end ExperimentLib.Witness.RegressionDebiased
