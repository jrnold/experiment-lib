/-
Vacuity sweep (M26): the hypotheses of the regression theorems (`Regression.lean`) have a model
with interference, and the bias statements have content. See `docs/notes/regression-estimator.md`
§ Lean.

The model is `RegressionExample`: five units on `G5` (0 and 1 adjacent, both adjacent to 2 and 3,
unit 4 isolated, so `c` varies), clusters `{0}, {1, 2}, {3, 4}`, baseline `α = (1, 0, 0, 0, 0)`
and Bernoulli(`p`) cluster randomization. A unit's outcome moves with its neighbors' treatments
(`G5_interference`). Of the eight draws, the two with an empty arm are singular and the other six
are nonsingular (`nsA`, `E_regNs_G5`: `P(ns) = 3p(1 − p) > 0` on `(0, 1)`), so every pointwise
theorem is applied to the draw "only cluster 0 treated" and every conditional one to every
`p ∈ (0, 1)`.

* The weight identities, the per-draw identity, the effect terms adding no error, the unequal
  spillover decomposition and the `span(1, c)` case on that draw.
* The conditional bias is the baseline term at every `p`; it is `23(1 − 2p)/15`
  (`regBias_example`), minus itself at `1 − p` and `0` at `p = 1/2`, as the flip theorems say.
* `H5` adds the edge `3–4` to `G5`. Analyzed on `G5`, its uncovered share is `4/45` at every `p`
  (`regUncovered_H5`), so the `reg:new` term `−φ u` is not zero; on `G5` itself it is zero.
-/
module

public import ExperimentLib.Results.Regression.Regression
@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix
open Causalean.Experimentation.DesignBased
open ExperimentLib.RegressionExample

namespace ExperimentLib.Witness.Regression

/-- The [draw with only cluster 0 treated](goal). -/
abbrev zA : Fin 3 → Bool := ![true, false, false]

lemma nsA : RegNonsingular G5 (lift clus5 zA) := regW_A.1

/-- **The interference is real**: [unit 0's outcome changes with unit 1's treatment](goal). -/
theorem G5_interference :
    linearOutcome G5 α5 0 1 1 0 (fun _ => false)
      ≠ linearOutcome G5 α5 0 1 1 0 (fun j => decide (j = 1)) := by
  simp [linearOutcome, treatedShare_G5, α5]

lemma hP_G5 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (design (C := Fin 3) p hp0.le hp1.le).E (regNs G5 clus5) ≠ 0 := by
  rw [E_regNs_G5]
  have : 0 < 1 - p := by linarith
  positivity

/-! ### Pointwise theorems on the draw `zA` -/

theorem regW_sum_one_witness : ∑ i, regW G5 (lift clus5 zA) i = 0 :=
  regW_sum_one G5 _ nsA

theorem regW_sum_treat_witness :
    ∑ i, regW G5 (lift clus5 zA) i * (if lift clus5 zA i then 1 else 0) = 1 :=
  regW_sum_treat G5 _ nsA

theorem regW_sum_share_witness :
    ∑ i, regW G5 (lift clus5 zA) i * treatedShare G5 i (lift clus5 zA) = 4 / 5 := by
  rw [regW_sum_share G5 _ nsA, nbrShare_G5]

theorem regW_sum_hasNbr_witness : ∑ i, regW G5 (lift clus5 zA) i * hasNbr G5 i = 0 :=
  regW_sum_hasNbr G5 _ nsA

/-- The flip negates a nonzero weight vector. -/
theorem regW_not_witness :
    regW G5 (lift clus5 ![false, true, true]) = -![1, -39/5, 17/5, 17/5, 0] := by
  rw [flip_A, lift_flipZ, regW_not, regW_A.2]

theorem regHat_linearOutcome_witness (τd φ : ℝ) :
    regHat G5 clus5 (linearOutcome G5 α5 τd φ φ) zA = τd + φ * (4 / 5) + 1 := by
  rw [regHat_linearOutcome G5 clus5 α5 τd φ zA nsA, nbrShare_G5, regHat_A]

theorem regHat_linearOutcome_sub_baseline_witness (τd φ : ℝ) :
    regHat G5 clus5 (linearOutcome G5 α5 τd φ φ) zA - regHat G5 clus5 (fun i _ => α5 i) zA
      = gate (linearOutcome G5 α5 τd φ φ) :=
  regHat_linearOutcome_sub_baseline G5 clus5 α5 τd φ zA nsA

theorem regHat_linearOutcome_unequal_witness (τd φ₁ φ₀ : ℝ) :
    regHat G5 clus5 (linearOutcome G5 α5 τd φ₁ φ₀) zA
      = τd + φ₀ * nbrShare G5
        + (φ₁ - φ₀) * ∑ i, regW G5 (lift clus5 zA) i
            * ((if lift clus5 zA i then 1 else 0) * treatedShare G5 i (lift clus5 zA))
        + regHat G5 clus5 (fun i _ => α5 i) zA :=
  regHat_linearOutcome_unequal G5 clus5 α5 τd φ₁ φ₀ zA nsA

theorem regHat_span_witness (b₀ b₁ : ℝ) :
    regHat G5 clus5 (fun i _ => b₀ + b₁ * hasNbr G5 i) zA = 0 :=
  regHat_span G5 clus5 b₀ b₁ zA nsA

/-! ### Conditional theorems under Bernoulli(`p`) cluster randomization -/

lemma regCondE_baseline_G5 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    regCondE G5 clus5 (design (C := Fin 3) p hp0.le hp1.le) (regHat G5 clus5 fun i _ => α5 i)
      = 23 * (1 - 2 * p) / 15 := by
  have hp' : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  unfold regCondE
  rw [E_regNs_regHat_G5, E_regNs_G5]
  field_simp
  ring

theorem regBias_linearOutcome_witness (τd φ p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    regBias G5 clus5 (design (C := Fin 3) p hp0.le hp1.le) (linearOutcome G5 α5 τd φ φ)
      = 23 * (1 - 2 * p) / 15 := by
  rw [regBias_linearOutcome G5 clus5 α5 τd φ _ (hP_G5 p hp0 hp1),
    regCondE_baseline_G5 p hp0 hp1]

theorem regBias_linearOutcome_span_witness (τd φ p b₀ b₁ : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    regBias G5 clus5 (design (C := Fin 3) p hp0.le hp1.le)
      (linearOutcome G5 (fun i => b₀ + b₁ * hasNbr G5 i) τd φ φ) = 0 :=
  regBias_linearOutcome_span G5 clus5 τd φ _ (hP_G5 p hp0 hp1) b₀ b₁

theorem regBias_linearOutcome_flip_witness (τd φ p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    regBias G5 clus5 (design (C := Fin 3) p hp0.le hp1.le) (linearOutcome G5 α5 τd φ φ)
      = -regBias G5 clus5 (design (C := Fin 3) (1 - p) (by linarith) (by linarith))
          (linearOutcome G5 α5 τd φ φ) :=
  regBias_linearOutcome_flip G5 clus5 α5 τd φ p hp0.le hp1.le (hP_G5 p hp0 hp1)

theorem regBias_linearOutcome_half_witness (τd φ : ℝ) :
    regBias G5 clus5 (design (C := Fin 3) (1 / 2) (by norm_num) (by norm_num))
      (linearOutcome G5 α5 τd φ φ) = 0 :=
  regBias_linearOutcome_half G5 clus5 α5 τd φ (hP_G5 (1 / 2) (by norm_num) (by norm_num))

/-! ### A truth on a different graph -/

/-- The [truth's graph](goal): `G5` plus the edge `3–4`, so every unit has a neighbor. -/
def H5 : Graph (Fin 5) where
  N := ![{1, 2, 3}, {0, 2, 3}, {0, 1}, {0, 1, 4}, {3}]
  symm := by decide
  irrefl := by decide

lemma nbrShare_H5 : nbrShare H5 = 1 := by
  simp [nbrShare, Fin.sum_univ_five, H5, Graph.degC]
  norm_num

lemma treatedShare_H5 (d : Fin 5 → Bool) (i : Fin 5) :
    treatedShare H5 i d = ![((if d 1 then 1 else 0) + (if d 2 then 1 else 0)
        + (if d 3 then 1 else 0)) / 3,
      ((if d 0 then 1 else 0) + (if d 2 then 1 else 0) + (if d 3 then 1 else 0)) / 3,
      ((if d 0 then 1 else 0) + (if d 1 then 1 else 0)) / 2,
      ((if d 0 then 1 else 0) + (if d 1 then 1 else 0) + (if d 4 then 1 else 0)) / 3,
      if d 3 then 1 else 0] i := by
  fin_cases i <;> simp [treatedShare, H5, Graph.degC, -Finset.sum_boole] <;> ring

/-- The [weighted truth exposure](goal) `w ⬝ s_H` on a draw. -/
noncomputable abbrev vH (z : Fin 3 → Bool) : ℝ :=
  regW G5 (lift clus5 z) ⬝ᵥ fun i => treatedShare H5 i (lift clus5 z)

lemma vH_A : vH ![true, false, false] = 7 / 30 := by
  rw [vH, regW_A.2]
  simp [dotProduct, Fin.sum_univ_five, treatedShare_H5, lift, clus5]
  norm_num

lemma vH_B : vH ![false, true, false] = 41 / 30 := by
  rw [vH, regW_B.2]
  simp [dotProduct, Fin.sum_univ_five, treatedShare_H5, lift, clus5]
  norm_num

lemma vH_C : vH ![false, false, true] = 17 / 15 := by
  rw [vH, regW_C.2]
  simp [dotProduct, Fin.sum_univ_five, treatedShare_H5, lift, clus5]
  norm_num

lemma vH_A' : vH ![false, true, true] = 7 / 30 := by
  rw [vH, flip_A, lift_flipZ, regW_not, regW_A.2]
  simp [dotProduct, Fin.sum_univ_five, treatedShare_H5, lift, clus5]
  norm_num

lemma vH_B' : vH ![true, false, true] = 41 / 30 := by
  rw [vH, flip_B, lift_flipZ, regW_not, regW_B.2]
  simp [dotProduct, Fin.sum_univ_five, treatedShare_H5, lift, clus5]
  norm_num

lemma vH_C' : vH ![true, true, false] = 17 / 15 := by
  rw [vH, flip_C, lift_flipZ, regW_not, regW_C.2]
  simp [dotProduct, Fin.sum_univ_five, treatedShare_H5, lift, clus5]
  norm_num

/-- **The uncovered share of `H5` analyzed on `G5` is `4/45`**, at every `p ∈ (0, 1)`: `π_H = 1`
and `E[w ⬝ s_H | ns]` is the mean of `7/30, 41/30, 17/15`. -/
theorem regUncovered_H5 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    regUncovered G5 H5 clus5 (design (C := Fin 3) p hp0.le hp1.le) = 4 / 45 := by
  have hp' : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  have hE : (design (C := Fin 3) p hp0.le hp1.le).E (fun z => regNs G5 clus5 z * vH z)
      = p * (1 - p) * (41 / 15) := by
    simp only [FiniteDesign.E, design, clusterDesign, bernoulliDesign, prodDesign_p]
    rw [sum_fin3_bool]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, regNs_const, regNs_A, regNs_B,
      regNs_C, regNs_A', regNs_B', regNs_C', vH_A, vH_B, vH_C, vH_A', vH_B', vH_C']
    simp [Fin.prod_univ_three, coinDesign]
    ring
  unfold regUncovered regCondE
  rw [show (fun z => regNs G5 clus5 z * (regW G5 (lift clus5 z) ⬝ᵥ
      fun i => treatedShare H5 i (lift clus5 z))) = fun z => regNs G5 clus5 z * vH z from rfl,
    hE, E_regNs_G5, nbrShare_H5]
  field_simp
  ring

theorem regHat_linearOutcome_other_witness (τd φ : ℝ) :
    regHat G5 clus5 (linearOutcome H5 α5 τd φ φ) zA = τd + φ * (7 / 30) + 1 := by
  rw [regHat_linearOutcome_other G5 H5 clus5 α5 τd φ zA nsA, regHat_A]
  have := vH_A
  simp only [vH] at this
  rw [this]

theorem regBias_linearOutcome_other_witness (τd φ p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    regBias G5 clus5 (design (C := Fin 3) p hp0.le hp1.le) (linearOutcome H5 α5 τd φ φ)
      = -φ * (4 / 45) + 23 * (1 - 2 * p) / 15 := by
  rw [regBias_linearOutcome_other G5 H5 clus5 α5 τd φ _ (hP_G5 p hp0 hp1),
    regUncovered_H5 p hp0 hp1, regCondE_baseline_G5 p hp0 hp1]

theorem regUncovered_self_witness (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    regUncovered G5 G5 clus5 (design (C := Fin 3) p hp0.le hp1.le) = 0 :=
  regUncovered_self G5 clus5 _ (hP_G5 p hp0 hp1)

end ExperimentLib.Witness.Regression
