module

public import ExperimentLib.Results.Hajek.HajekExposure

/-!
# Exact Horvitz–Thompson variance when interference crosses clusters

Outcomes are linear in everyone's treatment, with separate weights when the unit is treated and
when it is in control: `Yᵢ = αᵢ + τᵢDᵢ + Dᵢ ∑ⱼ B1ᵢⱼDⱼ + (1 − Dᵢ) ∑ⱼ B0ᵢⱼDⱼ`. The weights may have
any range, so this covers the linear models used with decaying interference [leung2025]. Under
Bernoulli(`p`) cluster randomization the estimator is a polynomial of degree two in the
independent centered cluster coins, which gives its mean and variance exactly for any number of
clusters.

## Main definitions

* `linTwoArm`: the outcome model.
* `cutIn`, `cutOut`: a unit's weight from its own cluster and from the other clusters.
* `levelTotal`: a cluster's own contribution to the first-order term.
* `effectSpill`: a cluster's effect on the treatment contrasts of units in other clusters.

## Main results

* `linearOutcomeW_eq_linTwoArm`: the library's linear exposure model is a special case.
* `tauHat_linTwoArm`: the decomposition into a constant, a linear part, and a pair part.
* `bias_linTwoArm`: the bias is `−(1/n) ∑ᵢ ((1 − p) cut1ᵢ + p cut0ᵢ)`.
* `E_quadSum_sq`: the second moment of a quadratic form in independent centered coins.
* `var_linTwoArm`: the exact variance.
* `var_linTwoArm_half`: with equal weights and `p = 1/2`, the variance is the no-interference
  formula at `Y(1)` and `Y(0)` plus the pair term.

## References

* [leung2025]
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

/-! ### Second moment of a quadratic form -/

section Quad

variable {C : Type*} [Fintype C] [DecidableEq C] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

/-- [`E[(∑_{k ≠ l} Q_{kl} εₖ εₗ)²] = σ⁴ · ½ ∑_{k ≠ l} (Q_{kl} + Q_{lk})²`](goal), with
`σ² = p(1 − p)`: distinct pairs of centered coins are uncorrelated. -/
theorem E_quadSum_sq (Q : C → C → ℝ) (T : Finset C) :
    (design (C := C) p hp0.le hp1.le).E (fun z => quadSum p Q T z ^ 2)
      = (p * (1 - p)) ^ 2 * (1 / 2 * offSum (fun k l => (Q k l + Q l k) ^ 2) T) := by
  induction T using Finset.induction_on with
  | empty => simp [quadSum, offSum]
  | insert c T hc ih =>
    have e : (fun z => quadSum p Q (insert c T) z ^ 2) = fun z =>
        quadSum p Q T z ^ 2
        + (2 * (quadSum p Q T z * coinSum p (fun l => Q c l + Q l c) T z)) * cen p c z
        + (coinSum p (fun l => Q c l + Q l c) T z
            * coinSum p (fun l => Q c l + Q l c) T z) * cen p c z ^ 2
        + (fun _ => (0 : ℝ)) z * cen p c z ^ 3 + (fun _ => (0 : ℝ)) z * cen p c z ^ 4 := by
      funext z; rw [quadSum_insert p Q T c hc]; ring
    rw [e, E_poly_coord p hp0 hp1 T c hc _ _ _ _ _
      (fun w w' h => by simp only [quadSum_dep p Q T w w' h, coinSum_dep p _ T w w' h])
      (fun w w' h => by simp only [coinSum_dep p _ T w w' h])
      (fun _ _ _ => rfl) (fun _ _ _ => rfl), ih, cmom_one, cmom_two, offSum_insert _ T c hc,
      E_coinSum_mul p hp0 hp1]
    have h2 : ∑ l ∈ T, ((Q c l + Q l c) ^ 2 + (Q l c + Q c l) ^ 2)
        = 2 * ∑ l ∈ T, (Q c l + Q l c) * (Q c l + Q l c) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [h2]
    simp only [FiniteDesign.E_const]
    ring

end Quad

/-! ### The model and its decomposition -/

section Model

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- The [two-arm linear outcome model](goal): [baselines](hyp:α), [direct effects](hyp:τ), and
interference weights that apply when the unit is [treated](hyp:B1) or [in control](hyp:B0). The
diagonal `B1 i i` acts as part of the direct effect and `B0 i i` has no effect; the Python
`ht_linear_moments` sets both to zero. -/
noncomputable def linTwoArm (α τ : U → ℝ) (B1 B0 : U → U → ℝ) : U → (U → Bool) → ℝ := fun i d =>
  let D : U → ℝ := fun j => if d j then 1 else 0
  α i + τ i * D i + D i * ∑ j, B1 i j * D j + (1 - D i) * ∑ j, B0 i j * D j

omit [DecidableEq U] in
/-- The weighted linear exposure model `linearOutcomeW` is the case `B1 = φ₁ a`, `B0 = φ₀ a`. -/
theorem linearOutcomeW_eq_linTwoArm (a : U → U → ℝ) (α τ : U → ℝ) (φ₁ φ₀ : ℝ) :
    linearOutcomeW a α τ φ₁ φ₀
      = linTwoArm α τ (fun i j => φ₁ * a i j) (fun i j => φ₀ * a i j) := by
  funext i d
  simp only [linearOutcomeW, linTwoArm, expoShare, mul_assoc, ← Finset.mul_sum]
  ring

variable (clus : U → C) (p : ℝ) (α τ : U → ℝ) (B1 B0 : U → U → ℝ)

/-- The [interference weight a unit receives from its own cluster](goal). -/
noncomputable def cutIn (B : U → U → ℝ) (i : U) : ℝ :=
  ∑ j, if clus i = clus j then B i j else 0

/-- The [interference weight a unit receives from other clusters](goal). -/
noncomputable def cutOut (B : U → U → ℝ) (i : U) : ℝ :=
  ∑ j, if clus i = clus j then 0 else B i j

/-- [The unit's mean outcome when its cluster is treated](goal),
`αᵢ + τᵢ + in1ᵢ + p·cut1ᵢ`. -/
noncomputable def armMean1 (i : U) : ℝ := α i + τ i + cutIn clus B1 i + p * cutOut clus B1 i

/-- [The unit's mean outcome when its cluster is in control](goal), `αᵢ + p·cut0ᵢ`. -/
noncomputable def armMean0 (i : U) : ℝ := α i + p * cutOut clus B0 i

/-- [Cluster `c`'s own contribution](goal) `L_c = ∑_{i ∈ c} (mᵢ(1)/p + mᵢ(0)/(1 − p))`. -/
noncomputable def levelTotal (c : C) : ℝ :=
  clusterTotal clus (fun i => armMean1 clus p α τ B1 i / p + armMean0 clus p α B0 i / (1 - p)) c

/-- [Cluster `c`'s effect on the treatment contrasts of other clusters' units](goal),
`E_c = ∑_{i ∉ c} ∑_{j ∈ c} (B1ᵢⱼ − B0ᵢⱼ)`. -/
noncomputable def effectSpill (c : C) : ℝ :=
  clusterTotal clus (fun j => ∑ i, if clus i = clus j then 0 else B1 i j - B0 i j) c

/-- [The unit-pair weight](goal) `B1ᵢⱼ/p + B0ᵢⱼ/(1 − p)`. -/
noncomputable def pairWeight (i j : U) : ℝ := B1 i j / p + B0 i j / (1 - p)

omit [DecidableEq U] [Fintype C] in
/-- A unit's received spillover, split into its own cluster (all in the unit's arm), the mean of
the other clusters, and their centered coins. -/
lemma sum_weight_split (B : U → U → ℝ) (i : U) (z : C → Bool) :
    ∑ j, B i j * unitTreatInd clus j z
      = cutIn clus B i * unitTreatInd clus i z + p * cutOut clus B i
        + ∑ j, if clus i = clus j then 0 else B i j * cen p (clus j) z := by
  unfold cutIn cutOut
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : clus i = clus j
  · simp [h, unitTreatInd]
  · simp only [h, ite_false, cen, unitTreatInd]; ring

omit [DecidableEq U] [Fintype C] in
/-- One unit's Horvitz–Thompson term, in the centered coins. -/
lemma integrand_linTwoArm (hp0 : 0 < p) (hp1 : p < 1) (i : U) (z : C → Bool) :
    (unitTreatInd clus i z / p - (1 - unitTreatInd clus i z) / (1 - p)) *
        linTwoArm α τ B1 B0 i (lift clus z)
      = (τ i + cutIn clus B1 i + p * cutOut clus B1 i - p * cutOut clus B0 i)
        + (armMean1 clus p α τ B1 i / p + armMean0 clus p α B0 i / (1 - p)) * cen p (clus i) z
        + (∑ j, if clus i = clus j then 0 else (B1 i j - B0 i j) * cen p (clus j) z)
        + ∑ j, pairWeight p B1 B0 i j *
            (if clus i = clus j then 0 else cen p (clus i) z * cen p (clus j) z) := by
  have hp : p ≠ 0 := hp0.ne'
  have hq : 1 - p ≠ 0 := by linarith
  have hY : linTwoArm α τ B1 B0 i (lift clus z)
      = α i + τ i * unitTreatInd clus i z
        + unitTreatInd clus i z * ∑ j, B1 i j * unitTreatInd clus j z
        + (1 - unitTreatInd clus i z) * ∑ j, B0 i j * unitTreatInd clus j z := rfl
  have h3 : (∑ j, if clus i = clus j then 0 else (B1 i j - B0 i j) * cen p (clus j) z)
      = (∑ j, if clus i = clus j then 0 else B1 i j * cen p (clus j) z)
        - ∑ j, if clus i = clus j then 0 else B0 i j * cen p (clus j) z := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have h4 : (∑ j, pairWeight p B1 B0 i j *
        (if clus i = clus j then 0 else cen p (clus i) z * cen p (clus j) z))
      = cen p (clus i) z *
        ((∑ j, if clus i = clus j then 0 else B1 i j * cen p (clus j) z) / p
          + (∑ j, if clus i = clus j then 0 else B0 i j * cen p (clus j) z) / (1 - p)) := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold pairWeight
    split_ifs <;> ring
  rw [hY, h3, h4, sum_weight_split clus p B1, sum_weight_split clus p B0]
  have hc : cen p (clus i) z = unitTreatInd clus i z - p := rfl
  rw [hc]
  unfold armMean1 armMean0
  rcases unitTreatInd_cases clus i z with h | h <;> rw [h] <;> field_simp <;> ring

omit [DecidableEq U] in
/-- **Decomposition.** The Horvitz–Thompson estimate is its mean, plus a linear part
`∑_c (L_c + E_c) ε_c` and a pair part, over `n`. -/
theorem tauHat_linTwoArm (hp0 : 0 < p) (hp1 : p < 1) (z : C → Bool) :
    tauHat p clus (linTwoArm α τ B1 B0) z
      = (1 / (Fintype.card U : ℝ)) *
          ((∑ i, (τ i + cutIn clus B1 i + p * cutOut clus B1 i - p * cutOut clus B0 i))
          + coinSum p (fun c => levelTotal clus p α τ B1 B0 c + effectSpill clus B1 B0 c) univ z
          + quadU clus p (pairWeight p B1 B0) z) := by
  unfold tauHat
  congr 1
  rw [Finset.sum_congr rfl fun i _ => integrand_linTwoArm clus p α τ B1 B0 hp0 hp1 i z,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hL : ∑ i, (armMean1 clus p α τ B1 i / p + armMean0 clus p α B0 i / (1 - p))
        * cen p (clus i) z = ∑ c, levelTotal clus p α τ B1 B0 c * cen p c z :=
    (sum_clusterTotal_mul clus _ (fun c => cen p c z)).symm
  have hE : (∑ i, ∑ j, if clus i = clus j then 0 else (B1 i j - B0 i j) * cen p (clus j) z)
      = ∑ c, effectSpill clus B1 B0 c * cen p c z := by
    unfold effectSpill
    rw [sum_clusterTotal_mul clus _ (fun c => cen p c z), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [hL, hE]
  unfold coinSum quadU
  simp only [add_mul, Finset.sum_add_distrib]
  ring

/-! ### Mean, bias, and variance -/

omit [DecidableEq U] in
/-- The exact mean of the estimator. -/
theorem E_linTwoArm (hp0 : 0 < p) (hp1 : p < 1) :
    (design (C := C) p hp0.le hp1.le).E (tauHat p clus (linTwoArm α τ B1 B0))
      = (1 / (Fintype.card U : ℝ)) *
          ∑ i, (τ i + cutIn clus B1 i + p * cutOut clus B1 i - p * cutOut clus B0 i) := by
  rw [FiniteDesign.E_congr _ (tauHat_linTwoArm clus p α τ B1 B0 hp0 hp1)]
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const]
  have h1 := E_coinSum p hp0 hp1
    (fun c => levelTotal clus p α τ B1 B0 c + effectSpill clus B1 B0 c) (univ : Finset C)
  have h2 := E_quadU clus p hp0 hp1 (pairWeight p B1 B0)
  rw [h1, h2, add_zero, add_zero]

omit [DecidableEq U] [Fintype C] in
/-- The global effect under the model. -/
theorem gate_linTwoArm :
    gate (linTwoArm α τ B1 B0)
      = (1 / (Fintype.card U : ℝ)) * ∑ i, (τ i + cutIn clus B1 i + cutOut clus B1 i) := by
  unfold gate
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : cutIn clus B1 i + cutOut clus B1 i = ∑ j, B1 i j := by
    unfold cutIn cutOut
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [add_assoc, hs]
  simp [linTwoArm]
  ring

omit [DecidableEq U] in
/-- **Exact bias.** For any interference range, any number of clusters and any `p`, the bias is
minus the average weight cut by the clustering, with the treated-arm weights scaled by `1 − p`
and the control-arm weights by `p`. -/
theorem bias_linTwoArm (hp0 : 0 < p) (hp1 : p < 1) :
    (design (C := C) p hp0.le hp1.le).E (tauHat p clus (linTwoArm α τ B1 B0))
        - gate (linTwoArm α τ B1 B0)
      = -((1 / (Fintype.card U : ℝ)) *
          ∑ i, ((1 - p) * cutOut clus B1 i + p * cutOut clus B0 i)) := by
  rw [E_linTwoArm clus p α τ B1 B0 hp0 hp1, gate_linTwoArm clus α τ B1 B0, ← mul_sub,
    ← Finset.sum_sub_distrib, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq U] in
/-- **Exact variance.** With `σ² = p(1 − p)`, the Horvitz–Thompson variance is
`(σ²/n²) ∑_c (L_c + E_c)² + (σ⁴/n²) ∑_{c < c'} S_{cc'}²`, where `S_{cc'}` is the total pair weight
between two clusters. The pair sum is written as half the sum over ordered pairs. -/
theorem var_linTwoArm (hp0 : 0 < p) (hp1 : p < 1) :
    (design (C := C) p hp0.le hp1.le).Var (tauHat p clus (linTwoArm α τ B1 B0))
      = (1 / (Fintype.card U : ℝ)) ^ 2 *
          (p * (1 - p) *
              ∑ c, (levelTotal clus p α τ B1 B0 c + effectSpill clus B1 B0 c) ^ 2
            + (p * (1 - p)) ^ 2 * (1 / 2 * offSum (fun k l =>
                (pairAgg clus (pairWeight p B1 B0) k l
                  + pairAgg clus (pairWeight p B1 B0) l k) ^ 2) univ)) := by
  set a : C → ℝ := fun c => levelTotal clus p α τ B1 B0 c + effectSpill clus B1 B0 c with ha
  have hdev : ∀ z, (tauHat p clus (linTwoArm α τ B1 B0) z
      - (design (C := C) p hp0.le hp1.le).E (tauHat p clus (linTwoArm α τ B1 B0))) ^ 2
      = (1 / (Fintype.card U : ℝ)) ^ 2 *
        (coinSum p a univ z * coinSum p a univ z
          + 2 * (quadU clus p (pairWeight p B1 B0) z * coinSum p a univ z)
          + quadSum p (pairAgg clus (pairWeight p B1 B0)) univ z ^ 2) := fun z => by
    rw [E_linTwoArm clus p α τ B1 B0 hp0 hp1, tauHat_linTwoArm clus p α τ B1 B0 hp0 hp1,
      ← quadU_eq]
    ring
  have hV : (design (C := C) p hp0.le hp1.le).Var (tauHat p clus (linTwoArm α τ B1 B0))
      = (design (C := C) p hp0.le hp1.le).E (fun z => (tauHat p clus (linTwoArm α τ B1 B0) z
        - (design (C := C) p hp0.le hp1.le).E (tauHat p clus (linTwoArm α τ B1 B0))) ^ 2) := rfl
  rw [hV, FiniteDesign.E_congr _ hdev, FiniteDesign.E_const_mul, FiniteDesign.E_add,
    FiniteDesign.E_add, FiniteDesign.E_const_mul, E_coinSum_mul p hp0 hp1,
    E_quadU_mul clus p hp0 hp1, E_quadSum_sq p hp0 hp1]
  simp only [ha, mul_zero, add_zero, pow_two]

omit [DecidableEq U] in
/-- The pair term only adds variance: the first-order term is a lower bound. -/
theorem var_linTwoArm_ge (hp0 : 0 < p) (hp1 : p < 1) :
    (1 / (Fintype.card U : ℝ)) ^ 2 * (p * (1 - p) *
        ∑ c, (levelTotal clus p α τ B1 B0 c + effectSpill clus B1 B0 c) ^ 2)
      ≤ (design (C := C) p hp0.le hp1.le).Var (tauHat p clus (linTwoArm α τ B1 B0)) := by
  rw [var_linTwoArm clus p α τ B1 B0 hp0 hp1]
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (sq_nonneg _)
  refine mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) ?_)
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => by
    dsimp only; split_ifs <;> positivity

omit [DecidableEq U] in
/-- **Equal weights at `p = 1/2`.** The variance is the no-interference variance at the outcomes
under full treatment and full control, plus the pair term. So ignoring cross-cluster
interference misses only the pair term here. -/
theorem var_linTwoArm_half (B : U → U → ℝ) :
    (design (C := C) (1 / 2) (by norm_num) (by norm_num)).Var
        (tauHat (1 / 2) clus (linTwoArm α τ B B))
      = (design (C := C) (1 / 2) (by norm_num) (by norm_num)).Var
          (tauHat (1 / 2) clus (noInterference
            (fun i => linTwoArm α τ B B i (fun _ => true))
            (fun i => linTwoArm α τ B B i (fun _ => false))))
        + (1 / (Fintype.card U : ℝ)) ^ 2 * (1 / 32 * offSum (fun k l =>
            (pairAgg clus (pairWeight (1 / 2) B B) k l
              + pairAgg clus (pairWeight (1 / 2) B B) l k) ^ 2) univ) := by
  rw [var_linTwoArm clus (1 / 2) α τ B B (by norm_num) (by norm_num),
    var_tauHat_noInterference clus (1 / 2) (by norm_num) (by norm_num)]
  have hE : ∀ c, effectSpill clus B B c = 0 := fun c => by
    simp [effectSpill, clusterTotal]
  have hsplit : ∀ i, ∑ j, B i j = cutIn clus B i + cutOut clus B i := fun i => by
    unfold cutIn cutOut
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hL : ∀ c, levelTotal clus (1 / 2) α τ B B c
      = clusterTotal clus (fun i => linTwoArm α τ B B i (fun _ => true)) c / (1 / 2)
        + clusterTotal clus (fun i => linTwoArm α τ B B i (fun _ => false)) c / (1 - 1 / 2) := by
    intro c
    unfold levelTotal clusterTotal
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [linTwoArm, armMean1, armMean0, ite_true, Bool.false_eq_true, ite_false, mul_one,
      mul_zero, Finset.sum_const_zero, hsplit]
    ring
  simp only [hE, hL, add_zero]
  rw [← Finset.mul_sum]
  ring

end Model

end ExperimentLib
