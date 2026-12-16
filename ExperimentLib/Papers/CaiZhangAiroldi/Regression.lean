module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Statistics.LinearModel.MultipleOLS

/-!
# Theorems 3 and 4: regression estimators of spillover and total effects

Cai, Zhang, and Airoldi (2023), Sections 2.3.2 and 3.3.2, Appendices C and D. Under the linear
model (5), `Y_i = α + β Z_i + γ ρ_i + ε_i`, the independent units' outcomes are regressed by OLS on
`[1, Z_I, ρ_I]`; `γ̂` estimates the spillover effect (with `Z_I = z 1`, when the regression is on
`[1, ρ_I]`) and `β̂ + γ̂` the total effect.

Both theorems hold when the errors are random with mean zero, common variance `σ²` and no
correlation, and the design `(Z_I, ρ_I)` is fixed (`spillover_mean_variance`,
`total_mean_variance`, `total_variance_ge`). Theorem 4's variance conditions on `(𝒢, Z_A, Z_I)`
and holds as printed. The paper's means, and Theorem 3's variance, condition on the potential
outcomes table `𝒴`, which fixes the errors; then `γ̂` and `β̂ + γ̂` are fixed numbers that can
differ from the effect. `spillover_given_outcomes_counterexample` and
`total_given_outcomes_counterexample` state only the arithmetic of such a case; the conditioning
step is argued in the proof-check note.

`contrast_mean_variance` overlaps `ExperimentLib.Statistics.Regression.cov_multipleOlsEstimate`,
which gives the coordinate covariances `(A Σ Aᵀ)_{jk}`; the contrast form with its mean is
proved here directly.

## Main definitions

* `avg`, `pcov`, `pvar`: means, covariances and variances of vectors with divisor `n_I`.
* `design2`, `design3`: the design matrices `[1, ρ_I]` and `[1, Z_I, ρ_I]`.
* `gammaHat`, `tauTotalHat`: `γ̂` and `β̂ + γ̂` from PaperLib's `multipleOlsEstimate`.
* `HomoskedasticErrors`: mean zero, variance `σ²`, uncorrelated errors.

## Main results

* `contrast_mean_variance`: for any full-rank design and `w` with `XᵀX w = v`, the OLS contrast
  `v ⬝ β̂` has mean `v ⬝ β` and variance `σ² w ⬝ v`.
* `spillover_mean_variance`: Theorem 3, `E γ̂ = γ`, `Var γ̂ = σ²/(n_I Var ρ_I)`.
* `total_mean_variance`, `total_variance_ge`: Theorem 4's mean, variance and lower bound.
* `sum_sq_dev_le_card_div_four`: the objective of (4) is at most `n_I/4` (the remark after (4)
  says "below").

## References

* [caizhangairoldi2023]
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix MeasureTheory ProbabilityTheory

namespace ExperimentLib.CaiZhangAiroldi

/-! ### Moments of vectors -/

section Moments

variable {ι : Type*} [Fintype ι]

/-- The [mean](goal) `n⁻¹ ∑_i x_i` of [a vector](hyp:x). -/
noncomputable def avg (x : ι → ℝ) : ℝ := (∑ i, x i) / (Fintype.card ι : ℝ)

/-- The [covariance with divisor `n`](goal) of [two vectors](hyp:x,y), the paper's
`Cov[x, y]`. -/
noncomputable def pcov (x y : ι → ℝ) : ℝ :=
  (∑ i, (x i - avg x) * (y i - avg y)) / (Fintype.card ι : ℝ)

/-- The [variance with divisor `n`](goal) of [a vector](hyp:x), the paper's `Var[x]`. -/
noncomputable def pvar (x : ι → ℝ) : ℝ :=
  (∑ i, (x i - avg x) ^ 2) / (Fintype.card ι : ℝ)

lemma pvar_eq_pcov (x : ι → ℝ) : pvar x = pcov x x := by
  simp [pvar, pcov, sq]

lemma sum_sub_avg (x : ι → ℝ) : ∑ i, (x i - avg x) = 0 := by
  rcases (Fintype.card ι).eq_zero_or_pos with h | h
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
    simp
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [avg, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

lemma sum_mul_sub_avg (x y : ι → ℝ) :
    ∑ i, x i * (y i - avg y) = (Fintype.card ι : ℝ) * pcov x y := by
  rcases (Fintype.card ι).eq_zero_or_pos with h | h
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
    simp
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have h0 : ∑ i, avg x * (y i - avg y) = 0 := by rw [← mul_sum, sum_sub_avg, mul_zero]
  have : ∑ i, x i * (y i - avg y) = ∑ i, (x i - avg x) * (y i - avg y) := by
    rw [← sub_eq_zero, ← sum_sub_distrib, ← h0]
    exact sum_congr rfl fun i _ => by ring
  rw [this, pcov]
  field_simp

lemma sum_eq_card_mul_avg (x : ι → ℝ) : ∑ i, x i = (Fintype.card ι : ℝ) * avg x := by
  rcases (Fintype.card ι).eq_zero_or_pos with h | h
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
    simp
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  rw [avg]
  field_simp

lemma pvar_sub (x y : ι → ℝ) :
    pvar (fun i => x i - y i) = pvar x + pvar y - 2 * pcov x y := by
  have havg : avg (fun i => x i - y i) = avg x - avg y := by
    simp only [avg, sum_sub_distrib, sub_div]
  have hs : ∑ i, (x i - y i - (avg x - avg y)) ^ 2 = ∑ i, (x i - avg x) ^ 2 +
      ∑ i, (y i - avg y) ^ 2 - 2 * ∑ i, (x i - avg x) * (y i - avg y) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [pvar, pcov, havg]
  rw [hs]
  ring

lemma pvar_nonneg (x : ι → ℝ) : 0 ≤ pvar x :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

end Moments

/-! ### OLS contrasts under homoskedastic, uncorrelated errors -/

section Contrast

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
/-- For [a design whose Gram matrix is invertible](hyp:hX) and [`w` with `XᵀX w = v`](hyp:hw),
the [OLS contrast `v ⬝ β̂(y)` is the linear statistic `(X w) ⬝ y`](goal). -/
theorem dotProduct_multipleOlsEstimate {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det)
    {v w : κ → ℝ} (hw : gramMatrix X *ᵥ w = v) (y : ι → ℝ) :
    v ⬝ᵥ multipleOlsEstimate X y = (X *ᵥ w) ⬝ᵥ y := by
  have hn := gramMatrix_mulVec_multipleOlsEstimate hX y
  rw [← hw, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, gramMatrix_transpose, hn,
    mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]

omit [DecidableEq ι] in
/-- The Gram matrix is invertible as soon as [every vector is in its range](hyp:h). -/
theorem isUnit_det_gramMatrix_of_forall {X : Matrix ι κ ℝ}
    (h : ∀ v, ∃ w, gramMatrix X *ᵥ w = v) : IsUnit (gramMatrix X).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  exact h

omit [DecidableEq ι] [DecidableEq κ] in
lemma dotProduct_mulVec_mulVec (X : Matrix ι κ ℝ) (w b : κ → ℝ) :
    (X *ᵥ w) ⬝ᵥ (X *ᵥ b) = (gramMatrix X *ᵥ w) ⬝ᵥ b := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, gramMatrix_def]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Errors that are [square-integrable with mean zero, common variance `σ²`, and
uncorrelated](goal) across [the units](hyp:u) under [a measure](hyp:P): PaperLib's
Gauss–Markov condition `IsGaussMarkovError P u σ² 1`, restated with covariances. -/
structure HomoskedasticErrors (P : Measure Ω) (u : Ω → ι → ℝ) (σSq : ℝ) : Prop where
  /-- Each error is square-integrable. -/
  memLp : ∀ i, MemLp (fun ω => u ω i) 2 P
  /-- Each error has mean zero. -/
  mean_zero : ∀ i, ∫ ω, u ω i ∂P = 0
  /-- The errors are uncorrelated with common variance `σ²`. -/
  cov_eq : ∀ i j, cov[fun ω => u ω i, fun ω => u ω j; P] = if i = j then σSq else 0

variable {P : Measure Ω} [IsProbabilityMeasure P] {u : Ω → ι → ℝ} {σSq : ℝ}

lemma HomoskedasticErrors.integral_const_add (h : HomoskedasticErrors P u σSq) (C : ℝ)
    (c : ι → ℝ) : ∫ ω, (C + c ⬝ᵥ u ω) ∂P = C := by
  have hint : ∀ i, Integrable (fun ω => c i * u ω i) P :=
    fun i => ((h.memLp i).integrable one_le_two).const_mul (c i)
  have hsum : Integrable (fun ω => ∑ i, c i * u ω i) P :=
    (memLp_finsetSum _ fun i _ => (h.memLp i).const_mul (c i)).integrable one_le_two
  simp only [dotProduct]
  rw [integral_add (integrable_const C) hsum, integral_finsetSum _ fun i _ => hint i]
  simp [integral_const_mul, h.mean_zero]

lemma HomoskedasticErrors.variance_const_add (h : HomoskedasticErrors P u σSq) (C : ℝ)
    (c : ι → ℝ) : variance (fun ω => C + c ⬝ᵥ u ω) P = σSq * ∑ i, c i ^ 2 := by
  have hL : ∀ i, MemLp (fun ω => c i * u ω i) 2 P := fun i => (h.memLp i).const_mul (c i)
  have hsum : MemLp (fun ω => ∑ i, c i * u ω i) 2 P := memLp_finsetSum _ fun i _ => hL i
  have hfun : (fun ω => C + c ⬝ᵥ u ω) = fun ω => C + ∑ i, c i * u ω i := by
    funext ω; simp [dotProduct]
  rw [hfun, ← covariance_self (hsum.aemeasurable.const_add C),
    covariance_const_add_left (hsum.integrable one_le_two),
    covariance_const_add_right (hsum.integrable one_le_two),
    covariance_fun_sum_fun_sum hL hL]
  simp only [covariance_const_mul_left, covariance_const_mul_right, h.cov_eq]
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- **OLS contrasts.** For [a design `X` with invertible Gram matrix](hyp:hX),
[`w` with `XᵀX w = v`](hyp:hw), and outcomes `y = X b + u` with
[homoskedastic uncorrelated errors](hyp:h), the contrast `v ⬝ β̂` has
[mean `v ⬝ b` and variance `σ² (w ⬝ v)`](goal), that is `σ² vᵀ(XᵀX)⁻¹v`. -/
theorem contrast_mean_variance (h : HomoskedasticErrors P u σSq) {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) {v w : κ → ℝ} (hw : gramMatrix X *ᵥ w = v) (b : κ → ℝ) :
    ∫ ω, v ⬝ᵥ multipleOlsEstimate X (X *ᵥ b + u ω) ∂P = v ⬝ᵥ b ∧
      variance (fun ω => v ⬝ᵥ multipleOlsEstimate X (X *ᵥ b + u ω)) P = σSq * (w ⬝ᵥ v) := by
  have key : (fun ω => v ⬝ᵥ multipleOlsEstimate X (X *ᵥ b + u ω)) =
      fun ω => v ⬝ᵥ b + (X *ᵥ w) ⬝ᵥ u ω := by
    funext ω
    rw [dotProduct_multipleOlsEstimate hX hw, dotProduct_add, dotProduct_mulVec_mulVec, hw]
  refine ⟨?_, ?_⟩
  · rw [show (fun ω => v ⬝ᵥ multipleOlsEstimate X (X *ᵥ b + u ω)) =
      fun ω => v ⬝ᵥ b + (X *ᵥ w) ⬝ᵥ u ω from key]
    exact h.integral_const_add _ _
  · rw [key, h.variance_const_add]
    congr 1
    rw [← dotProduct_comm v w, ← hw, ← dotProduct_mulVec_mulVec]
    simp [dotProduct, sq]

end Contrast

/-! ### The independent-set regressions -/

section Designs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The [design matrix `[1, ρ_I]`](goal) of [the interference vector](hyp:ρ). -/
def design2 (ρ : ι → ℝ) : Matrix ι (Fin 2) ℝ := Matrix.of fun i => ![1, ρ i]

/-- The [design matrix `[1, Z_I, ρ_I]`](goal) of [the treatments and interference](hyp:Z,ρ). -/
def design3 (Z ρ : ι → ℝ) : Matrix ι (Fin 3) ℝ := Matrix.of fun i => ![1, Z i, ρ i]

/-- The [OLS spillover estimate `γ̂`](goal): the slope of [outcomes](hyp:y) on
[the interference](hyp:ρ), with intercept (Appendix C). -/
noncomputable def gammaHat (ρ y : ι → ℝ) : ℝ := multipleOlsEstimate (design2 ρ) y 1

/-- The [OLS total-effect estimate `β̂ + γ̂`](goal) from the regression of [outcomes](hyp:y) on
`[1, Z_I, ρ_I]` for [treatments and interference](hyp:Z,ρ). -/
noncomputable def tauTotalHat (Z ρ y : ι → ℝ) : ℝ :=
  multipleOlsEstimate (design3 Z ρ) y 1 + multipleOlsEstimate (design3 Z ρ) y 2

/-- The solution `w` of `[1, ρ]ᵀ[1, ρ] w = v`. -/
noncomputable def solve2 (ρ : ι → ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let w1 := (v 1 - avg ρ * v 0) / ((Fintype.card ι : ℝ) * pvar ρ)
  ![v 0 / (Fintype.card ι : ℝ) - avg ρ * w1, w1]

/-- The solution `w` of `[1, Z, ρ]ᵀ[1, Z, ρ] w = v`. -/
noncomputable def solve3 (Z ρ : ι → ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let n : ℝ := Fintype.card ι
  let S := pvar Z * pvar ρ - pcov Z ρ ^ 2
  let a := v 1 - avg Z * v 0
  let b := v 2 - avg ρ * v 0
  let w1 := (pvar ρ * a - pcov Z ρ * b) / (n * S)
  let w2 := (pvar Z * b - pcov Z ρ * a) / (n * S)
  ![v 0 / n - avg Z * w1 - avg ρ * w2, w1, w2]

omit [DecidableEq ι] in
lemma card_pos_of_pvar_pos {ρ : ι → ℝ} (hρ : 0 < pvar ρ) : (0 : ℝ) < Fintype.card ι := by
  rcases (Fintype.card ι).eq_zero_or_pos with h | h
  · simp [pvar, h] at hρ
  · exact_mod_cast h

omit [DecidableEq ι] in
lemma gramMatrix_design2_solve2 {ρ : ι → ℝ} (hρ : 0 < pvar ρ) (v : Fin 2 → ℝ) :
    gramMatrix (design2 ρ) *ᵥ solve2 ρ v = v := by
  have hn := card_pos_of_pvar_pos hρ
  have hsρ := sum_eq_card_mul_avg ρ
  have hρρ := sum_mul_sub_avg ρ ρ
  rw [← pvar_eq_pcov] at hρρ
  rw [gramMatrix_def, ← mulVec_mulVec]
  have hc : design2 ρ *ᵥ solve2 ρ v = fun i =>
      v 0 / (Fintype.card ι : ℝ) + (ρ i - avg ρ) * solve2 ρ v 1 := by
    funext i
    simp [design2, solve2, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [hc]
  funext k
  fin_cases k
  · simp [mulVec, dotProduct, design2, sum_add_distrib, ← sum_mul, hsρ]
    field_simp
  · simp only [mulVec, dotProduct, design2, transpose_apply, of_apply]
    simp [mul_add, sum_add_distrib, ← sum_mul, ← mul_assoc, hsρ]
    rw [hρρ]
    simp only [solve2]
    simp
    field_simp
    ring

omit [DecidableEq ι] in
lemma isUnit_det_gramMatrix_design2 {ρ : ι → ℝ} (hρ : 0 < pvar ρ) :
    IsUnit (gramMatrix (design2 ρ)).det :=
  isUnit_det_gramMatrix_of_forall fun v => ⟨_, gramMatrix_design2_solve2 hρ v⟩

omit [DecidableEq ι] in
lemma gramMatrix_design3_solve3 {Z ρ : ι → ℝ} (hS : 0 < pvar Z * pvar ρ - pcov Z ρ ^ 2)
    (v : Fin 3 → ℝ) : gramMatrix (design3 Z ρ) *ᵥ solve3 Z ρ v = v := by
  have hn : (0 : ℝ) < Fintype.card ι := by
    rcases (Fintype.card ι).eq_zero_or_pos with h | h
    · simp [pvar, pcov, h] at hS
    · exact_mod_cast h
  have hsZ := sum_eq_card_mul_avg Z
  have hsρ := sum_eq_card_mul_avg ρ
  have hZZ := sum_mul_sub_avg Z Z
  have hZρ := sum_mul_sub_avg Z ρ
  have hρZ := sum_mul_sub_avg ρ Z
  have hρρ := sum_mul_sub_avg ρ ρ
  rw [← pvar_eq_pcov] at hZZ hρρ
  have hcomm : pcov ρ Z = pcov Z ρ := by
    simp only [pcov]; congr 1; exact sum_congr rfl fun i _ => mul_comm _ _
  rw [hcomm] at hρZ
  rw [gramMatrix_def, ← mulVec_mulVec]
  have hc : design3 Z ρ *ᵥ solve3 Z ρ v = fun i => v 0 / (Fintype.card ι : ℝ) +
      (Z i - avg Z) * solve3 Z ρ v 1 + (ρ i - avg ρ) * solve3 Z ρ v 2 := by
    funext i
    simp [design3, solve3, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [hc]
  have hS' : pvar Z * pvar ρ - pcov Z ρ ^ 2 ≠ 0 := hS.ne'
  have hS'' : -pcov Z ρ ^ 2 + pvar ρ * pvar Z ≠ 0 := by
    intro h0; apply hS'; linarith
  funext k
  fin_cases k
  · simp [mulVec, dotProduct, design3, sum_add_distrib, ← sum_mul, hsZ, hsρ]
    field_simp
  · simp only [mulVec, dotProduct, design3, transpose_apply, of_apply]
    simp [mul_add, sum_add_distrib, ← sum_mul, ← mul_assoc, hsZ]
    rw [hZZ, hZρ]
    simp only [solve3]
    simp
    field_simp
    ring
  · simp only [mulVec, dotProduct, design3, transpose_apply, of_apply]
    simp [mul_add, sum_add_distrib, ← sum_mul, ← mul_assoc, hsρ]
    rw [hρZ, hρρ]
    simp only [solve3]
    simp
    field_simp
    ring_nf
    field_simp
    ring

omit [DecidableEq ι] in
lemma isUnit_det_gramMatrix_design3 {Z ρ : ι → ℝ} (hS : 0 < pvar Z * pvar ρ - pcov Z ρ ^ 2) :
    IsUnit (gramMatrix (design3 Z ρ)).det :=
  isUnit_det_gramMatrix_of_forall fun v => ⟨_, gramMatrix_design3_solve3 hS v⟩

omit [DecidableEq ι] in
/-- `γ̂` is the [linear statistic `∑_i (ρ_i − ρ̄) y_i / (n Var ρ)`](goal) when
[`Var ρ > 0`](hyp:hρ). -/
theorem gammaHat_eq {ρ : ι → ℝ} (hρ : 0 < pvar ρ) (y : ι → ℝ) :
    gammaHat ρ y = ∑ i, (ρ i - avg ρ) / ((Fintype.card ι : ℝ) * pvar ρ) * y i := by
  have h := dotProduct_multipleOlsEstimate (isUnit_det_gramMatrix_design2 hρ)
    (gramMatrix_design2_solve2 hρ ![0, 1]) y
  have hl : ![0, 1] ⬝ᵥ multipleOlsEstimate (design2 ρ) y = gammaHat ρ y := by
    simp [dotProduct, Fin.sum_univ_two, gammaHat]
  rw [← hl, h]
  simp only [dotProduct]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  simp [design2, solve2, mulVec, dotProduct, Fin.sum_univ_two]
  ring

omit [DecidableEq ι] in
/-- `β̂ + γ̂` is the [linear statistic
`∑_i ((Var ρ − C)(Z_i − Z̄) + (Var Z − C)(ρ_i − ρ̄)) y_i / (n S)`](goal) with
`C = Cov(Z, ρ)` and [`S = Var Z Var ρ − C² > 0`](hyp:hS). -/
theorem tauTotalHat_eq {Z ρ : ι → ℝ} (hS : 0 < pvar Z * pvar ρ - pcov Z ρ ^ 2) (y : ι → ℝ) :
    tauTotalHat Z ρ y = ∑ i, ((pvar ρ - pcov Z ρ) * (Z i - avg Z) +
      (pvar Z - pcov Z ρ) * (ρ i - avg ρ)) /
        ((Fintype.card ι : ℝ) * (pvar Z * pvar ρ - pcov Z ρ ^ 2)) * y i := by
  have h := dotProduct_multipleOlsEstimate (isUnit_det_gramMatrix_design3 hS)
    (gramMatrix_design3_solve3 hS ![0, 1, 1]) y
  have hl : ![0, 1, 1] ⬝ᵥ multipleOlsEstimate (design3 Z ρ) y = tauTotalHat Z ρ y := by
    simp [dotProduct, Fin.sum_univ_three, tauTotalHat]
  rw [← hl, h]
  simp only [dotProduct]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  simp [design3, solve3, mulVec, dotProduct, Fin.sum_univ_three]
  field_simp
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- With [`Z_I = z 1` constant](hyp:Z), the design `[1, Z_I, ρ_I]` has
[dependent columns](goal), so the three-coefficient OLS of the theorem's statement is undefined
and Appendix C's regression on `[1, ρ_I]` is the reading. -/
theorem design3_const_not_injective (z : ℝ) (ρ : ι → ℝ) :
    ¬ Function.Injective (design3 (fun _ => z) ρ).mulVec := by
  intro h
  have h0 : (design3 (fun _ => z) ρ) *ᵥ ![z, -1, 0] = (design3 (fun _ => z) ρ) *ᵥ 0 := by
    funext i; simp [design3, mulVec, dotProduct, Fin.sum_univ_three]
  have := congrFun (h h0) 1
  simp at this

omit [Fintype ι] [DecidableEq ι] in
/-- With [`Z_I = ρ_I`](hyp:Z), where Appendix D says the lower bound is attained, the design
`[1, Z_I, ρ_I]` has [dependent columns](goal): `S = 0` and the variance formula is undefined. -/
theorem design3_self_not_injective (ρ : ι → ℝ) :
    ¬ Function.Injective (design3 ρ ρ).mulVec := by
  intro h
  have h0 : (design3 ρ ρ) *ᵥ ![0, 1, -1] = (design3 ρ ρ) *ᵥ 0 := by
    funext i; simp [design3, mulVec, dotProduct, Fin.sum_univ_three]
  have := congrFun (h h0) 1
  simp at this

end Designs

/-! ### Theorems 3 and 4 -/

section Theorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {u : Ω → ι → ℝ} {σSq : ℝ}

/-- The linear potential outcomes (5), `Y_i(z, ρ) = α + β z + γ ρ + ε_i`. -/
def linPO (α β γ : ℝ) (ε : ι → ℝ) (i : ι) (z ρ : ℝ) : ℝ := α + β * z + γ * ρ + ε i

omit [DecidableEq ι] in
/-- Under (5) the [average spillover effect `τ̄^{(i)}(z, 1, 0)` is `γ`](goal) over
[any nonempty set of units](hyp:ι). -/
theorem avg_spillover_linPO [Nonempty ι] (α β γ z : ℝ) (ε : ι → ℝ) :
    avg (fun i => linPO α β γ ε i z 1 - linPO α β γ ε i z 0) = γ := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, linPO]

omit [DecidableEq ι] in
/-- Under (5) the [average total effect `τ̄^{(t)} = τ̄(1, 1, 0, 0)` is `β + γ`](goal) over
[any nonempty set of units](hyp:ι). -/
theorem avg_total_linPO [Nonempty ι] (α β γ : ℝ) (ε : ι → ℝ) :
    avg (fun i => linPO α β γ ε i 1 1 - linPO α β γ ε i 0 0) = β + γ := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, linPO]
  field_simp
  ring

/-- **Theorem 3, conditional on the design.** With [the interference `ρ_I` fixed and not
constant](hyp:hρ), [every independent unit at treatment `z`](hyp:z), and outcomes
`Y_i = α + β z + γ ρ_i + ε_i` with [homoskedastic uncorrelated errors](hyp:h), the OLS slope of
`Y_I` on `[1, ρ_I]` has [mean `γ = τ̄^{(i)}(z, 1, 0)` and variance `σ²/(n_I Var[ρ_I])`](goal). -/
theorem spillover_mean_variance (h : HomoskedasticErrors P u σSq) {ρ : ι → ℝ}
    (hρ : 0 < pvar ρ) (α β γ z : ℝ) :
    ∫ ω, gammaHat ρ (fun i => α + β * z + γ * ρ i + u ω i) ∂P = γ ∧
      variance (fun ω => gammaHat ρ (fun i => α + β * z + γ * ρ i + u ω i)) P =
        σSq / ((Fintype.card ι : ℝ) * pvar ρ) := by
  have hn := card_pos_of_pvar_pos hρ
  have hy : ∀ ω, (fun i => α + β * z + γ * ρ i + u ω i) =
      design2 ρ *ᵥ ![α + β * z, γ] + u ω := by
    intro ω; funext i; simp [design2]
  have hg : ∀ y, gammaHat ρ y = ![0, 1] ⬝ᵥ multipleOlsEstimate (design2 ρ) y := by
    intro y; simp [dotProduct, Fin.sum_univ_two, gammaHat]
  obtain ⟨hm, hv⟩ := contrast_mean_variance h (isUnit_det_gramMatrix_design2 hρ)
    (gramMatrix_design2_solve2 hρ ![0, 1]) ![α + β * z, γ]
  simp only [hy, hg]
  refine ⟨by rw [hm]; simp [dotProduct, Fin.sum_univ_two], ?_⟩
  rw [hv]
  simp [dotProduct, Fin.sum_univ_two, solve2]
  field_simp

/-- **Theorem 4, conditional on the design.** With [`Z_I` and `ρ_I` fixed and
`Var[Z_I] Var[ρ_I] − Cov²[Z_I, ρ_I] > 0`](hyp:hS) (that is, `|Corr(Z_I, ρ_I)| < 1`) and outcomes
`Y_i = α + β Z_i + γ ρ_i + ε_i` with [homoskedastic uncorrelated errors](hyp:h), `β̂ + γ̂` has
[mean `β + γ = τ̄^{(t)}` and variance
`(σ²/n_I) Var[Z_I − ρ_I] / (Var[Z_I] Var[ρ_I] − Cov²[Z_I, ρ_I])`](goal). -/
theorem total_mean_variance (h : HomoskedasticErrors P u σSq) {Z ρ : ι → ℝ}
    (hS : 0 < pvar Z * pvar ρ - pcov Z ρ ^ 2) (α β γ : ℝ) :
    ∫ ω, tauTotalHat Z ρ (fun i => α + β * Z i + γ * ρ i + u ω i) ∂P = β + γ ∧
      variance (fun ω => tauTotalHat Z ρ (fun i => α + β * Z i + γ * ρ i + u ω i)) P =
        σSq / (Fintype.card ι : ℝ) *
          (pvar (fun i => Z i - ρ i) / (pvar Z * pvar ρ - pcov Z ρ ^ 2)) := by
  have hn : (0 : ℝ) < Fintype.card ι := by
    rcases (Fintype.card ι).eq_zero_or_pos with h0 | h0
    · simp [pvar, pcov, h0] at hS
    · exact_mod_cast h0
  have hy : ∀ ω, (fun i => α + β * Z i + γ * ρ i + u ω i) =
      design3 Z ρ *ᵥ ![α, β, γ] + u ω := by
    intro ω; funext i; simp [design3]; ring
  have hg : ∀ y, tauTotalHat Z ρ y = ![0, 1, 1] ⬝ᵥ multipleOlsEstimate (design3 Z ρ) y := by
    intro y; simp [dotProduct, Fin.sum_univ_three, tauTotalHat]
  obtain ⟨hm, hv⟩ := contrast_mean_variance h (isUnit_det_gramMatrix_design3 hS)
    (gramMatrix_design3_solve3 hS ![0, 1, 1]) ![α, β, γ]
  simp only [hy, hg]
  refine ⟨by rw [hm]; simp [dotProduct, Fin.sum_univ_three], ?_⟩
  rw [hv, pvar_sub]
  simp [dotProduct, Fin.sum_univ_three, solve3]
  field_simp
  ring

omit [Fintype ι] [IsProbabilityMeasure P] in
lemma HomoskedasticErrors.sigmaSq_nonneg (h : HomoskedasticErrors P u σSq) (i : ι) :
    0 ≤ σSq := by
  have := h.cov_eq i i
  simp only [↓reduceIte] at this
  rw [covariance_self (h.memLp i).aemeasurable] at this
  exact this ▸ variance_nonneg _ _

/-- The algebra of Theorem 4's lower bound: for [`b > 0` and `ab − c² > 0`](hyp:hb,hS),
[`(a + b − 2c)/(ab − c²) ≥ 1/b`](goal), with equality iff `c = b`. -/
theorem one_div_le_var_ratio {a b c : ℝ} (hb : 0 < b) (hS : 0 < a * b - c ^ 2) :
    1 / b ≤ (a + b - 2 * c) / (a * b - c ^ 2) := by
  rw [div_le_div_iff₀ hb hS]
  nlinarith [sq_nonneg (b - c)]

/-- **Theorem 4, lower bound.** In the setting of `total_mean_variance`,
[`Var(β̂ + γ̂) ≥ σ²/(n_I Var[ρ_I])`](goal). -/
theorem total_variance_ge (h : HomoskedasticErrors P u σSq) {Z ρ : ι → ℝ}
    (hS : 0 < pvar Z * pvar ρ - pcov Z ρ ^ 2) (α β γ : ℝ) :
    σSq / ((Fintype.card ι : ℝ) * pvar ρ) ≤
      variance (fun ω => tauTotalHat Z ρ (fun i => α + β * Z i + γ * ρ i + u ω i)) P := by
  have hρ : 0 < pvar ρ := by
    rcases (pvar_nonneg ρ).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0] at hS; nlinarith [sq_nonneg (pcov Z ρ)]
  have hn := card_pos_of_pvar_pos hρ
  have : Nonempty ι := Fintype.card_pos_iff.mp (by exact_mod_cast hn)
  obtain ⟨i⟩ := this
  have hσ := h.sigmaSq_nonneg i
  rw [(total_mean_variance h hS α β γ).2, pvar_sub]
  have hb := one_div_le_var_ratio hρ hS
  calc σSq / ((Fintype.card ι : ℝ) * pvar ρ) = σSq / (Fintype.card ι : ℝ) * (1 / pvar ρ) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (div_nonneg hσ hn.le)

/-! ### Conditioning on the outcomes -/

/-- **Theorem 3 given the outcomes, the arithmetic.** For the design `ρ_I = (0, 1)` and errors
`ε = (0, 1)`, [the OLS slope is `γ̂ = γ + 1`](goal). Only this identity is in Lean. The note
argues the rest: conditioning on `𝒴` fixes the errors, a graph law with one point mass satisfies
Assumption 3, so `E[γ̂ | 𝒴] = γ̂ ≠ τ̄^{(i)} = γ`, and the conditional variance is `0`, not
`σ²/(n_I Var[ρ_I])`. -/
theorem spillover_given_outcomes_counterexample (a γ : ℝ) :
    gammaHat ![0, 1] (fun i => a + γ * (![0, 1] : Fin 2 → ℝ) i + (![0, 1] : Fin 2 → ℝ) i) =
      γ + 1 := by
  have hρ : 0 < pvar (![0, 1] : Fin 2 → ℝ) := by
    norm_num [pvar, avg, Fin.sum_univ_two]
  rw [gammaHat_eq hρ]
  norm_num [pvar, avg, Fin.sum_univ_two]
  ring

/-- **Theorem 4's mean given the outcomes, the arithmetic.** For the design `Z_I = (0, 0, 1)`,
`ρ_I = (0, 1/2, 1)` and errors `ε = (0, 0, 1)`, [the estimate is `β̂ + γ̂ = β + γ + 1`](goal).
Only this identity is in Lean; the note argues that under a point-mass graph law it gives
`E[τ̂^{(t)} | 𝒴] ≠ τ̄^{(t)}`. Theorem 4's variance, conditional on `(𝒢, Z_A, Z_I)`, is not
affected. -/
theorem total_given_outcomes_counterexample (α β γ : ℝ) :
    tauTotalHat ![0, 0, 1] ![0, 1 / 2, 1]
      (fun i => α + β * (![0, 0, 1] : Fin 3 → ℝ) i + γ * (![0, 1 / 2, 1] : Fin 3 → ℝ) i +
        (![0, 0, 1] : Fin 3 → ℝ) i) = β + γ + 1 := by
  have hS : 0 < pvar (![0, 0, 1] : Fin 3 → ℝ) * pvar (![0, 1 / 2, 1] : Fin 3 → ℝ) -
      pcov (![0, 0, 1] : Fin 3 → ℝ) ![0, 1 / 2, 1] ^ 2 := by
    norm_num [pvar, pcov, avg, Fin.sum_univ_three]
  rw [tauTotalHat_eq hS]
  norm_num [pvar, pcov, avg, Fin.sum_univ_three]
  ring

/-- Theorem 4's lower bound is [attained with a binary `Z_I`](goal): for `Z_I = (0, 0, 1)` and
`ρ_I = (0, 1/2, 1)`, `Var[Z − ρ]/(Var Z Var ρ − Cov²) = 1/Var ρ`. -/
theorem total_lower_bound_attained :
    pvar (fun i => (![0, 0, 1] : Fin 3 → ℝ) i - (![0, 1 / 2, 1] : Fin 3 → ℝ) i) /
        (pvar (![0, 0, 1] : Fin 3 → ℝ) * pvar (![0, 1 / 2, 1] : Fin 3 → ℝ) -
          pcov (![0, 0, 1] : Fin 3 → ℝ) ![0, 1 / 2, 1] ^ 2) =
      1 / pvar (![0, 1 / 2, 1] : Fin 3 → ℝ) := by
  norm_num [pvar, pcov, avg, Fin.sum_univ_three]

end Theorems

/-! ### The remark after Equation (4) -/

section Objective

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The objective of (4) is `n_I` times the variance of `ρ_I = Γ Z_A`:
[`xᵀ(I − n⁻¹ 1 1ᵀ)x = ∑_i (x_i − x̄)²`](goal) for [any vector](hyp:x). -/
theorem centering_quadForm (x : ι → ℝ) :
    x ⬝ᵥ ((1 - (Fintype.card ι : ℝ)⁻¹ • Matrix.of fun _ _ => (1 : ℝ)) *ᵥ x) =
      ∑ i, (x i - avg x) ^ 2 := by
  have hsx := sum_eq_card_mul_avg x
  have h1 : ∑ i, (x i - avg x) ^ 2 = ∑ i, x i * (x i - avg x) := by
    have h0 : ∑ i, avg x * (x i - avg x) = 0 := by rw [← mul_sum, sum_sub_avg, mul_zero]
    rw [← sub_zero (∑ i, x i * (x i - avg x)), ← h0, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hv : (1 - (Fintype.card ι : ℝ)⁻¹ • Matrix.of fun _ _ => (1 : ℝ)) *ᵥ x =
      fun i => x i - avg x := by
    funext i
    rw [sub_mulVec, one_mulVec, smul_mulVec]
    simp [mulVec, dotProduct, avg, div_eq_inv_mul]
  rw [hv, h1]
  rfl

omit [DecidableEq ι] in
/-- **Remark after (4), corrected.** For [`ρ_I ∈ [0, 1]^{n_I}`](hyp:hx), the objective of (4)
is [at most `n_I/4`](goal): `n_I/4` is an upper bound, not a lower bound. -/
theorem sum_sq_dev_le_card_div_four (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, (x i - avg x) ^ 2 ≤ (Fintype.card ι : ℝ) / 4 := by
  have hsx := sum_eq_card_mul_avg x
  have hexp : ∑ i, (x i - avg x) ^ 2 = ∑ i, x i ^ 2 - (Fintype.card ι : ℝ) * avg x ^ 2 := by
    have : ∀ i, (x i - avg x) ^ 2 = x i ^ 2 - 2 * avg x * x i + avg x ^ 2 := fun i => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsx, sum_const, card_univ,
      nsmul_eq_mul]
    ring
  have hsq : ∑ i, x i ^ 2 ≤ ∑ i, x i :=
    sum_le_sum fun i _ => by nlinarith [(hx i).1, (hx i).2]
  rw [hexp]
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  nlinarith [mul_nonneg hn (sq_nonneg (avg x - 1 / 2))]

/-- **Remark after (4) as printed.** Read as a lower bound over `[0, 1]^{n_I}`, the objective is
[not bounded below by `n_I/4`](goal): `Z_A = 0` gives `ρ_I = 0` and objective `0 < n_I/4`. The
instance is `n_I = 2`. -/
theorem objective_lower_bound_counterexample :
    ∃ x : Fin 2 → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, (x i - avg x) ^ 2 < (Fintype.card (Fin 2) : ℝ) / 4 :=
  ⟨fun _ => 0, fun _ => by simp, by norm_num [avg]⟩

/-- The bound `n_I/4` is [attained at `ρ_I = (1, 0)`](goal), the `n_I = 2` instance of the
paper's witness `(1, …, 1, 0, …, 0)`. For odd `n_I` the maximum is `(n_I² − 1)/(4 n_I)`. -/
theorem objective_bound_attained :
    ∑ i, ((![1, 0] : Fin 2 → ℝ) i - avg (![1, 0] : Fin 2 → ℝ)) ^ 2 =
      (Fintype.card (Fin 2) : ℝ) / 4 := by
  norm_num [avg, Fin.sum_univ_two]

end Objective

end ExperimentLib.CaiZhangAiroldi
