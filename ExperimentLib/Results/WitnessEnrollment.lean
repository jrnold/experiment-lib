/-
Vacuity sweep (partial enrollment): every theorem of `Enrollment.lean` applied to a concrete model
with each hypothesis discharged and a nonzero answer.

The model has three units in two clusters, `{0, 1} | {2}` (`clus3`). The arms are
`q_T = q_C = 1/4`, so a cluster is out of the experiment with probability `1/2`.
* Weighted theorems: the weighted path `0 —1— 1 —2— 2` (`w3`, degrees `1, 3, 2`), enrollment
  `e = (1, 1/2, 1/2)` (`e3`), and `Y_i = D_i S_i` or `Y_i = S_i` (`μ3`). Unit 0's outcome moves
  with unit 1's treatment (`interference`).
* Graph theorems: the path `0 — 1 — 2` (`enrPath`), with `b_n = 1/2` and `c̄ = 1`.

Each number was checked by exact enumeration of every arm and enrollment pattern
(`tests/test_enrollment.py::test_lean_witness_values`).
-/
module

public import ExperimentLib.Results.Enrollment
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Witness.Enrollment

open ExperimentLib.Enrollment

/-- The [clustering](goal) `{0, 1} | {2}`. -/
def clus3 (i : Fin 3) : Fin 2 := if i = 2 then 1 else 0

/-- The [weighted path](goal) `0 —1— 1 —2— 2`, with no self-loops. -/
def w3 (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2 else 0

/-- The [enrollment probabilities](goal) `(1, 1/2, 1/2)`: unit 0 always, units 1 and 2 by a coin. -/
noncomputable def e3 (j : Fin 3) : ℝ := if j = 0 then 1 else 1 / 2

lemma e3_nonneg : ∀ j, 0 ≤ e3 j := by intro j; fin_cases j <;> norm_num [e3]

lemma e3_le_one : ∀ j, e3 j ≤ 1 := by intro j; fin_cases j <;> norm_num [e3]

/-- [Enrollment is genuinely partial](goal), and [a cluster is out with positive
probability](goal). -/
theorem partial_and_out : 0 < e3 1 ∧ e3 1 < 1 ∧ 0 < 1 - (1 / 4 : ℝ) - 1 / 4 := by
  norm_num [e3]

lemma w3_diag : ∀ i, w3 i i = 0 := by intro i; fin_cases i <;> simp [w3]

lemma wShare_w3_diag : ∀ i, wShare w3 i i = 0 := by
  intro i; simp [wShare, w3_diag i]

lemma pop_e3 : pop e3 = univ := by
  ext j; fin_cases j <;> norm_num [pop, e3]

/-- The [model](goal) `Y_i = φ₁ D_i S_i + φ₀ (1 − D_i) S_i` with `S_i = ∑_j w_ij D_j / deg_i`:
no baseline and no direct effect. -/
noncomputable abbrev μ3 (φ₁ φ₀ : ℝ) : Fin 3 → (Fin 3 → Bool) → ℝ :=
  linearOutcomeW (wShare w3) (fun _ => 0) (fun _ => 0) φ₁ φ₀

/-- **The interference is real**: [unit 0's outcome changes with unit 1's treatment](goal). -/
theorem interference : μ3 1 0 0 (fun _ => true) ≠ μ3 1 0 0 (fun j => decide (j = 0)) := by
  simp only [linearOutcomeW, expoShare, wShare, wdeg, Fin.sum_univ_three]
  norm_num [w3, e3, clus3, Fin.ext_iff]

/-! ### The general and weighted theorems -/

lemma expoT_w3 : expoT clus3 (wShare w3) e3 (1 / 4) 0 = 1 / 2
    ∧ expoT clus3 (wShare w3) e3 (1 / 4) 1 = 5 / 12
    ∧ expoT clus3 (wShare w3) e3 (1 / 4) 2 = 1 / 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [expoT, wShare, wdeg, Fin.sum_univ_three] <;>
    norm_num [w3, e3, clus3, Fin.ext_iff]

lemma expoC_w3 : expoC clus3 (wShare w3) e3 (1 / 4) 0 = 0
    ∧ expoC clus3 (wShare w3) e3 (1 / 4) 1 = 1 / 12
    ∧ expoC clus3 (wShare w3) e3 (1 / 4) 2 = 1 / 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [expoC, wShare, wdeg, Fin.sum_univ_three] <;>
    norm_num [w3, e3, clus3, Fin.ext_iff]

lemma rowSum_w3 (i : Fin 3) : rowSum (wShare w3) i = 1 := by
  simp only [rowSum, wShare, wdeg, Fin.sum_univ_three]
  fin_cases i <;> norm_num [w3, e3, clus3, Fin.ext_iff]

lemma meanP_e3 (f : Fin 3 → ℝ) : meanP e3 f = (1 / 3) * (f 0 + f 1 + f 2) := by
  simp [meanP, pop_e3, Fin.sum_univ_three]

/-- **`E_partialHT` is not vacuous**: on the weighted model with `Y_i = D_i S_i`, [the estimator's
expectation is `25/72`](goal). -/
theorem E_partialHT_witness :
    (enrollDesign (C := Fin 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) e3
        e3_nonneg e3_le_one).E (partialHT (1 / 4) (1 / 4) e3 clus3 (μ3 1 0))
      = 25 / 72 := by
  rw [E_partialHT clus3 (wShare w3) (fun _ => 0) (fun _ => 0) 1 0 (1 / 4) (1 / 4) (by norm_num)
    (by norm_num) (by norm_num) e3 e3_nonneg e3_le_one wShare_w3_diag, meanP_e3]
  obtain ⟨h0, h1, h2⟩ := expoT_w3
  obtain ⟨c0, c1, c2⟩ := expoC_w3
  rw [h0, h1, h2, c0, c1, c2]
  norm_num

lemma meanP_gapT_w3 : meanP e3 (gapT clus3 (wShare w3) e3 (1 / 4)) = 47 / 72 := by
  obtain ⟨h0, h1, h2⟩ := expoT_w3
  rw [meanP_e3]
  simp only [gapT, rowSum_w3, h0, h1, h2]
  norm_num

lemma meanP_gapC_w3 : meanP e3 (gapC clus3 (wShare w3) e3 (1 / 4)) = 5 / 72 := by
  obtain ⟨c0, c1, c2⟩ := expoC_w3
  rw [meanP_e3]
  simp only [gapC, c0, c1, c2]
  norm_num

/-- **`bias_partialHT` is not vacuous**: on the weighted model with `Y_i = S_i` (`φ₁ = φ₀ = 1`),
[the bias is `−(47/72 + 5/72) = −13/18`](goal). -/
theorem bias_partialHT_witness :
    (enrollDesign (C := Fin 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) e3
        e3_nonneg e3_le_one).E (partialHT (1 / 4) (1 / 4) e3 clus3 (μ3 1 1))
      - gateP e3 (μ3 1 1) = -13 / 18 := by
  rw [bias_partialHT clus3 (wShare w3) (fun _ => 0) (fun _ => 0) 1 1 (1 / 4) (1 / 4) (by norm_num)
    (by norm_num) (by norm_num) e3 e3_nonneg e3_le_one wShare_w3_diag, meanP_gapT_w3,
    meanP_gapC_w3]
  norm_num

/-- **`bias_partialHT_weighted` is not vacuous**: [the note's formula, evaluated on the weighted
model with `φ₁ = 1, φ₀ = 0`, is `−47/72`](goal). -/
theorem bias_partialHT_weighted_witness :
    (enrollDesign (C := Fin 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) e3
        e3_nonneg e3_le_one).E (partialHT (1 / 4) (1 / 4) e3 clus3 (μ3 1 0))
      - gateP e3 (μ3 1 0) = -47 / 72 := by
  rw [bias_partialHT_weighted clus3 w3 (fun _ => 0) (fun _ => 0) 1 0 (1 / 4) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) e3 e3_nonneg e3_le_one w3_diag, pop_e3]
  simp only [Fin.sum_univ_three, wdeg]
  norm_num [w3, e3, clus3, Fin.ext_iff]

/-- **`bias_partialHT_equal` is not vacuous**: with `φ₁ = φ₀ = 1`, [the bias is `−φ mean_P b_eff`
with `mean_P b_eff = 13/18`](goal). -/
theorem bias_partialHT_equal_witness :
    (enrollDesign (C := Fin 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) e3
        e3_nonneg e3_le_one).E (partialHT (1 / 4) (1 / 4) e3 clus3 (μ3 1 1))
      - gateP e3 (μ3 1 1) = -1 * meanP e3 (effCutShare clus3 (wShare w3) e3)
    ∧ meanP e3 (effCutShare clus3 (wShare w3) e3) = 13 / 18 := by
  refine ⟨bias_partialHT_equal clus3 (wShare w3) (fun _ => 0) (fun _ => 0) (1 / 4) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) e3 e3_nonneg e3_le_one 1 wShare_w3_diag, ?_⟩
  rw [meanP_e3]
  simp only [effCutShare, crossShare, wShare, wdeg, Fin.sum_univ_three]
  norm_num [w3, e3, clus3, Fin.ext_iff]

/-- **`bias_partialHT_equal_indep` is not vacuous**: [the 25%/25% design and the 50%/50% design
have the same bias](goal), here `−13/18`. -/
theorem bias_partialHT_equal_indep_witness :
    (enrollDesign (C := Fin 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) e3
        e3_nonneg e3_le_one).E (partialHT (1 / 4) (1 / 4) e3 clus3 (μ3 1 1))
      - gateP e3 (μ3 1 1)
      = (enrollDesign (C := Fin 2) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) e3
        e3_nonneg e3_le_one).E (partialHT (1 / 2) (1 / 2) e3 clus3 (μ3 1 1))
      - gateP e3 (μ3 1 1) :=
  bias_partialHT_equal_indep clus3 (wShare w3) (fun _ => 0) (fun _ => 0) (1 / 4) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) e3 e3_nonneg e3_le_one 1 wShare_w3_diag (1 / 2)
    (1 / 2) (by norm_num) (by norm_num) (by norm_num)

/-! ### The graph theorems (the note's table) -/

/-- The [path](goal) `0 — 1 — 2`. -/
def enrPath : Graph (Fin 3) where
  N i := if i = 1 then {0, 2} else {1}
  symm := by decide
  irrefl := by decide

/-- The [library's linear exposure model on the path](goal), no baseline or direct effect. -/
noncomputable abbrev μP (φ₁ φ₀ : ℝ) : Fin 3 → (Fin 3 → Bool) → ℝ :=
  linearOutcome enrPath (fun _ => 0) 0 φ₁ φ₀

lemma bn_enrPath : enrPath.bn clus3 = 1 / 2 := by
  have h0 : enrPath.cut clus3 0 = 0 := by decide
  have h1 : enrPath.cut clus3 1 = 1 := by decide
  have h2 : enrPath.cut clus3 2 = 1 := by decide
  have c0 : (enrPath.N 0).card = 1 := by decide
  have c1 : (enrPath.N 1).card = 2 := by decide
  have c2 : (enrPath.N 2).card = 1 := by decide
  simp only [Graph.bn, Graph.degC, Fin.sum_univ_three, h0, h1, h2, c0, c1, c2]
  norm_num

lemma cbar_enrPath : cbar enrPath = 1 := by
  have h : (univ.filter fun i : Fin 3 => (enrPath.N i).Nonempty) = univ := by decide
  simp [cbar, h]

/-- **`bias_partialHT_uniform` is not vacuous**: unit sampling at `q = 1/2` on the path with
`φ₁ = φ₀ = 1` has [bias `−3/4`](goal). -/
theorem bias_partialHT_uniform_witness :
    (enrollDesign (C := Fin 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
        (fun _ : Fin 3 => (1 / 2 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num)).E
        (partialHT (1 / 4) (1 / 4) (fun _ => 1 / 2) clus3 (μP 1 1))
      - gateP (fun _ => 1 / 2) (μP 1 1) = -3 / 4 := by
  rw [bias_partialHT_uniform clus3 (fun _ => 0) 0 1 1 (1 / 4) (1 / 4) (by norm_num) (by norm_num)
    (by norm_num) enrPath (1 / 2) (by norm_num) (by norm_num), bn_enrPath, cbar_enrPath]
  norm_num

/-- **`bias_partialHT_wholeCluster` is not vacuous**: whole-cluster enrollment at 25%/25% with
`φ₁ = 1, φ₀ = 0` has [bias `−(3/4) b_n = −3/8`](goal). -/
theorem bias_partialHT_wholeCluster_witness :
    (enrollDesign (C := Fin 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
        (fun _ : Fin 3 => (1 : ℝ)) (fun _ => zero_le_one) (fun _ => le_rfl)).E
        (partialHT (1 / 4) (1 / 4) (fun _ => 1) clus3 (μP 1 0))
      - gateP (fun _ => 1) (μP 1 0) = -3 / 8 := by
  rw [bias_partialHT_wholeCluster clus3 (fun _ => 0) 0 1 0 (1 / 4) (1 / 4) (by norm_num)
    (by norm_num) (by norm_num) enrPath, bn_enrPath]
  norm_num

/-- **`bias_partialHT_full` is not vacuous**: at `p = 1/2` with `φ₁ = 1, φ₀ = 0`, [the estimator
has M1's expectation and the bias is `−1/4`](goal). -/
theorem bias_partialHT_full_witness :
    ((enrollDesign (C := Fin 2) (1 / 2) (1 - 1 / 2) (by norm_num) (by norm_num) (by norm_num)
        (fun _ : Fin 3 => (1 : ℝ)) (fun _ => zero_le_one) (fun _ => le_rfl)).E
        (partialHT (1 / 2) (1 - 1 / 2) (fun _ => 1) clus3 (μP 1 0))
      = (design (C := Fin 2) (1 / 2) (by norm_num) (by norm_num)).E
        (tauHat (1 / 2) clus3 (μP 1 0)))
    ∧ (enrollDesign (C := Fin 2) (1 / 2) (1 - 1 / 2) (by norm_num) (by norm_num) (by norm_num)
        (fun _ : Fin 3 => (1 : ℝ)) (fun _ => zero_le_one) (fun _ => le_rfl)).E
        (partialHT (1 / 2) (1 - 1 / 2) (fun _ => 1) clus3 (μP 1 0))
      - gateP (fun _ => 1) (μP 1 0) = -1 / 4 := by
  obtain ⟨h1, h2⟩ := bias_partialHT_full clus3 (fun _ => 0) 0 1 0 enrPath (1 / 2) (by norm_num)
    (by norm_num)
  refine ⟨h1, ?_⟩
  rw [h2, bn_enrPath]
  norm_num

/-- **`bias_partialHT_unitSampling_equal` is not vacuous**: unit sampling at `q = 1/2` with
`φ = 1` has [bias `−((1/2) c̄ + (1/2) b_n) = −3/4`](goal). -/
theorem bias_partialHT_unitSampling_equal_witness :
    (enrollDesign (C := Fin 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
        (fun _ : Fin 3 => (1 / 2 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num)).E
        (partialHT (1 / 4) (1 / 4) (fun _ => 1 / 2) clus3 (μP 1 1))
      - gateP (fun _ => 1 / 2) (μP 1 1) = -3 / 4 := by
  rw [bias_partialHT_unitSampling_equal clus3 (fun _ => 0) 0 (1 / 4) (1 / 4) (by norm_num)
    (by norm_num) (by norm_num) enrPath 1 (1 / 2) (by norm_num) (by norm_num), bn_enrPath,
    cbar_enrPath]
  norm_num

lemma shareW_enrPath (i j : Fin 3) :
    enrPath.shareW i j
      = if i = 1 then (if j = 1 then 0 else 1 / 2) else (if j = 1 then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> simp [Graph.shareW, enrPath, Graph.degC]

/-- **`bias_partialHT_excluded` is not vacuous**: excluding unit 0 on the path, with
`φ₁ = 0, φ₀ = 1`, the bias is [`−φ₀ mean_P g_C = −3/16`](goal). Full enrollment would give
`−q_T b_n = −1/8`; the formula of `bias_linearOutcome` does not apply. -/
theorem bias_partialHT_excluded_witness :
    (enrollDesign (C := Fin 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
        (fun j : Fin 3 => if j ∈ ({0} : Finset (Fin 3)) then 0 else 1)
        (fun j => by split_ifs <;> norm_num) (fun j => by split_ifs <;> norm_num)).E
        (partialHT (1 / 4) (1 / 4) (fun j => if j ∈ ({0} : Finset (Fin 3)) then 0 else 1) clus3
          (linearOutcomeW enrPath.shareW (fun _ => 0) (fun _ => 0) 0 1))
      - gateP (fun j => if j ∈ ({0} : Finset (Fin 3)) then 0 else 1)
          (linearOutcomeW enrPath.shareW (fun _ => 0) (fun _ => 0) 0 1) = -3 / 16 := by
  rw [bias_partialHT_excluded clus3 enrPath.shareW (fun _ => 0) 0 1 (1 / 4) (1 / 4) (by norm_num)
    (by norm_num) (by norm_num) (fun _ => 0) (shareW_diag enrPath) {0}]
  have hc : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
  rw [hc]
  simp only [crossShare, shareW_enrPath, Fin.sum_univ_three]
  norm_num [clus3, Fin.ext_iff]

/-- **The excluded set moves cross-cluster edges from `g_C` to `g_T`.** Excluding unit 1, whose
edge to unit 2 crosses clusters, with `φ₁ = 0, φ₀ = 1`: [the bias is `0`](goal). Unit 2's only
neighbor is never treated, so a control unit gets no dose (`g_C,2 = 0`, not `q_T b_2 = 1/4`);
reading the note's table row 4 as `g_C = q_T b_i` would give `−1/8`. -/
theorem bias_partialHT_excluded_cross_witness :
    (enrollDesign (C := Fin 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
        (fun j : Fin 3 => if j ∈ ({1} : Finset (Fin 3)) then 0 else 1)
        (fun j => by split_ifs <;> norm_num) (fun j => by split_ifs <;> norm_num)).E
        (partialHT (1 / 4) (1 / 4) (fun j => if j ∈ ({1} : Finset (Fin 3)) then 0 else 1) clus3
          (linearOutcomeW enrPath.shareW (fun _ => 0) (fun _ => 0) 0 1))
      - gateP (fun j => if j ∈ ({1} : Finset (Fin 3)) then 0 else 1)
          (linearOutcomeW enrPath.shareW (fun _ => 0) (fun _ => 0) 0 1) = 0 := by
  rw [bias_partialHT_excluded clus3 enrPath.shareW (fun _ => 0) 0 1 (1 / 4) (1 / 4) (by norm_num)
    (by norm_num) (by norm_num) (fun _ => 0) (shareW_diag enrPath) {1}]
  have hc : ({1} : Finset (Fin 3))ᶜ = {0, 2} := by decide
  rw [hc]
  simp only [crossShare, shareW_enrPath, Fin.sum_univ_three]
  norm_num [clus3, Fin.ext_iff]

/-- **`bias_partialHT_excluded_equal` is not vacuous**: excluding unit 0 with `φ = 1`, [the bias
is `−1`](goal): unit 1 misses its edge to the excluded unit 0, unit 2 its cross-cluster edge. -/
theorem bias_partialHT_excluded_equal_witness :
    (enrollDesign (C := Fin 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
        (fun j : Fin 3 => if j ∈ ({0} : Finset (Fin 3)) then 0 else 1)
        (fun j => by split_ifs <;> norm_num) (fun j => by split_ifs <;> norm_num)).E
        (partialHT (1 / 4) (1 / 4) (fun j => if j ∈ ({0} : Finset (Fin 3)) then 0 else 1) clus3
          (linearOutcomeW enrPath.shareW (fun _ => 0) (fun _ => 0) 1 1))
      - gateP (fun j => if j ∈ ({0} : Finset (Fin 3)) then 0 else 1)
          (linearOutcomeW enrPath.shareW (fun _ => 0) (fun _ => 0) 1 1) = -1 := by
  rw [bias_partialHT_excluded_equal clus3 enrPath.shareW (fun _ => 0) (1 / 4) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => 0) 1 (shareW_diag enrPath) {0}]
  have hc : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
  rw [hc]
  simp only [crossShare, shareW_enrPath, Fin.sum_univ_three]
  norm_num [clus3, Fin.ext_iff]

end ExperimentLib.Witness.Enrollment
