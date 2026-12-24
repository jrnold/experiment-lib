/-
Park & Wager (arXiv:2604.24017v2): satisfiability witnesses for the theorems on general product
measures (`General.lean`, `BiasGeneral.lean`, `IPWGeneral.lean`, `Coverage.lean`), on a model with
no atoms.

The model: `n` independent uniform draws on `[0, 1]`; unit `i` is treated iff `Wᵢ ≤ 1/2`, so `Nᵢ =
{i}`, `pᵢ = qᵢ = 1/2`; `Yᵢ(1) = 1`, `Yᵢ(0) = 0`, so `ψᵢ = 2 · 1{Wᵢ ≤ 1/2}`; singleton parts. Then
`Var τ̂ = 1/n` (`unif_variance`), and all of Proposition 14's conditions hold with `C = 2`, `b = c₁
= c = 1`, `c₂ = 1/2`.
-/
module

public import ExperimentLib.Papers.NeymanJackknife.Coverage
public import Mathlib.MeasureTheory.Constructions.UnitInterval

@[expose] public section

open scoped BigOperators ENNReal Topology
open Finset MeasureTheory ProbabilityTheory Filter

namespace ExperimentLib
namespace NeymanJackknife
namespace WitnessGeneral

/-- `n` independent uniform draws on `[0, 1]`. -/
noncomputable abbrev unif (n : ℕ) : ∀ _ : Fin n, Measure unitInterval := fun _ => volume

/-- The point `1/2` of `[0, 1]`. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- `1{x ≤ 1/2}`. -/
noncomputable def low (x : unitInterval) : ℝ := (Set.Iic half).indicator (fun _ => 1) x

lemma low_or (x : unitInterval) : low x = 0 ∨ low x = 1 := by
  by_cases h : x ∈ Set.Iic half
  · exact Or.inr (Set.indicator_of_mem h _)
  · exact Or.inl (Set.indicator_of_notMem h _)

lemma measurable_low : Measurable low := measurable_const.indicator measurableSet_Iic

lemma bd_low : Bd low := ⟨measurable_low, 1, fun x => by rcases low_or x with h | h <;> simp [h]⟩

lemma integral_low : ∫ x, low x = 1 / 2 := by
  unfold low
  rw [integral_indicator_const _ measurableSet_Iic, measureReal_def, unitInterval.volume_Iic,
    smul_eq_mul, mul_one, ENNReal.toReal_ofReal (by norm_num [half])]
  rfl

lemma integral_coord (n : ℕ) (i : Fin n) (F : unitInterval → ℝ) (hF : Measurable F) :
    ∫ w, F (w i) ∂Measure.pi (unif n) = ∫ x, F x := by
  have h := measurePreserving_eval (unif n) i
  have h2 := integral_map (μ := Measure.pi (unif n)) h.measurable.aemeasurable
    (f := F) hF.aestronglyMeasurable
  rw [h.map_eq] at h2
  exact h2.symm

/-- The IPW structure of the model. -/
noncomputable def ipwU (n : ℕ) : IPWM (unif n) (Fin n) where
  T i w := low (w i)
  C i w := 1 - low (w i)
  N1 i := {i}
  N0 i := {i}
  Y1 _ := 1
  Y0 _ := 0
  measT i := measurable_low.comp (measurable_pi_apply i)
  measC i := measurable_const.sub (measurable_low.comp (measurable_pi_apply i))
  T01 i w := low_or _
  C01 i w := by rcases low_or (w i) with h | h <;> simp [h]
  TC i w := by rcases low_or (w i) with h | h <;> simp [h]
  depT i := by rw [dependsOn_iff]; intro w w' h; simp only [h i (by simp)]
  depC i := by rw [dependsOn_iff]; intro w w' h; simp only [h i (by simp)]
  p_pos i := by rw [integral_coord n i low measurable_low, integral_low]; norm_num
  q_pos i := by
    rw [integral_coord n i (fun x => 1 - low x) (measurable_const.sub measurable_low),
      integral_sub (integrable_const _) (bd_low.integrable _), integral_low]
    norm_num

variable (n : ℕ)

lemma ipwU_N : (ipwU n).N = fun i => {i} := by funext i; simp [IPWM.N, ipwU]

lemma ipwU_psi (i : Fin n) (w : Fin n → unitInterval) : (ipwU n).psi i w = 2 * low (w i) := by
  have hp : (ipwU n).p i = 1 / 2 := by
    unfold IPWM.p
    exact (integral_coord n i low measurable_low).trans integral_low
  unfold IPWM.psi
  rw [hp]
  simp only [ipwU]
  ring

lemma ipwU_psi_bound (i : Fin n) (w : Fin n → unitInterval) : |(ipwU n).psi i w| ≤ 2 := by
  rw [ipwU_psi]; rcases low_or (w i) with h | h <;> simp [h]

lemma halo_singleton (A : Finset (Fin n)) : halo (ipwU n).N A = A := by
  ext i; rw [ipwU_N, mem_halo_iff]; simp

lemma part_id (k : Fin n) : part (id : Fin n → Fin n) k = {k} := by ext i; simp [part]

lemma stars_le : NStar (ipwU n).N ≤ 1 ∧ hStar (ipwU n).N ≤ 1 ∧ dStar (ipwU n).N id ≤ 1 := by
  refine ⟨Finset.sup_le fun i _ => ?_, Finset.sup_le fun j _ => ?_, Finset.sup_le fun k _ => ?_⟩
  · simp [ipwU_N]
  · rw [halo_singleton]; simp
  · rw [halo_singleton, part_id]; simp

/-- [`Var τ̂ = 1/n`](goal) in the model. -/
lemma unif_variance : Var[tauHat (ipwU n).psi; Measure.pi (unif n)] = 1 / n := by
  have hb : Bd fun x : unitInterval => 2 * low x := bd_low.const_mul 2
  have h1 : tauHat (ipwU n).psi
      = fun w => (1 / (n : ℝ))
          * (∑ i : Fin n, fun w : Fin n → unitInterval => 2 * low (w i)) w := by
    funext w
    simp only [tauHat, ipwU_psi, Fintype.card_fin, Finset.sum_apply]
  have h2 : Var[fun x : unitInterval => 2 * low x; volume] = 1 := by
    rw [variance_eq_sub (hb.memLp _ 2)]
    have e : ((fun x : unitInterval => 2 * low x) ^ 2) = fun x => 4 * low x := by
      funext x
      simp only [Pi.pow_apply]
      rcases low_or x with h | h <;> rw [h] <;> norm_num
    rw [e, integral_const_mul, integral_const_mul, integral_low]
    norm_num
  rw [h1, variance_const_mul, variance_sum_pi (X := fun _ x => 2 * low x) fun _ => hb.memLp _ 2]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rcases eq_or_ne (n : ℝ) 0 with h | h
  · simp [h]
  · field_simp

/-- **Theorem 11 on the model**, with two draws, a uniformly random coordinate, `f = τ̂` and the
drop-and-recompute proxy. -/
theorem nj_conservative_meas_min_model :
    ENNReal.ofReal Var[tauHat (ipwU 2).psi; Measure.pi (unif 2)]
      ≤ ∫⁻ w, ENNReal.ofReal ((Fintype.card (Fin 2) / sEffIndep (qParts (id : Fin 2 → Fin 2)))
        * ∑ A, qParts (id : Fin 2 → Fin 2) A * (tauHat (ipwU 2).psi w
          - dropProxy (ipwU 2).N (ipwU 2).psi A w) ^ 2) ∂Measure.pi (unif 2) :=
  nj_conservative_meas_min (unif 2) (qParts id) (qParts_nonneg id)
    (by rw [sEffIndep_qParts]; norm_num)
    (bd_tauHat _ (fun i => ((ipwU 2).bd_psi i).1) 2 (ipwU_psi_bound 2)).1
    ((bd_tauHat _ (fun i => ((ipwU 2).bd_psi i).1) 2 (ipwU_psi_bound 2)).memLp _ 2)
    (fun A => (bd_dropProxy _ _ (fun i => ((ipwU 2).bd_psi i).1) 2 (ipwU_psi_bound 2) A).1)
    (dropProxy_computable _ _ (ipwU 2).dependsOn_psi)

/-- **Eq. (two_stage_NJ) on the model**, with singleton parts. -/
theorem nj_conservative_parts_meas_model :
    ENNReal.ofReal Var[tauHat (ipwU 2).psi; Measure.pi (unif 2)]
      ≤ ∫⁻ w, ENNReal.ofReal (∑ k, (tauHat (ipwU 2).psi w
        - dropProxy (ipwU 2).N (ipwU 2).psi (part (id : Fin 2 → Fin 2) k) w) ^ 2)
          ∂Measure.pi (unif 2) :=
  nj_conservative_parts_meas (unif 2) id
    (bd_tauHat _ (fun i => ((ipwU 2).bd_psi i).1) 2 (ipwU_psi_bound 2)).1
    ((bd_tauHat _ (fun i => ((ipwU 2).bd_psi i).1) 2 (ipwU_psi_bound 2)).memLp _ 2)
    (fun A => (bd_dropProxy _ _ (fun i => ((ipwU 2).bd_psi i).1) 2 (ipwU_psi_bound 2) A).1)
    (dropProxy_computable _ _ (ipwU 2).dependsOn_psi)

/-- The model meets the conditions of Corollary 13, for `n ≥ 2` draws. -/
lemma conditions (r : ℕ) :
    (NStar (ipwU (r + 2)).N : ℝ) ≤ 1 ∧ (hStar (ipwU (r + 2)).N : ℝ) ≤ 1
    ∧ (dStar (ipwU (r + 2)).N id : ℝ)
        ≤ 1 * Fintype.card (Fin (r + 2)) / Fintype.card (Fin (r + 2))
    ∧ (1 / 2 : ℝ) * Fintype.card (Fin (r + 2))
        ≤ (Fintype.card (Fin (r + 2)) : ℝ) - dStar (ipwU (r + 2)).N id := by
  obtain ⟨h1, h2, h3⟩ := stars_le (r + 2)
  have h3' : (dStar (ipwU (r + 2)).N id : ℝ) ≤ 1 := by exact_mod_cast h3
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, ?_, ?_⟩
  · rw [one_mul, div_self (by simp; positivity)]; exact h3'
  · simp only [Fintype.card_fin]; push_cast; linarith

/-- **Corollary 13 on the model** (which applies Lemma 12's bias and variance bounds), for `r +
2` draws. -/
theorem bounded_deg_bv_meas_model (r : ℕ) :
    ∫ w, vHatParts (ipwU (r + 2)).N id (ipwU (r + 2)).psi w ∂Measure.pi (unif (r + 2))
        - Var[tauHat (ipwU (r + 2)).psi; Measure.pi (unif (r + 2))]
        - heteroM (unif (r + 2)) (ipwU (r + 2)).N id (ipwU (r + 2)).psi
      ≤ 2 ^ 2 * 1 ^ 2 * (boundary (ipwU (r + 2)).N id).card / (Fintype.card (Fin (r + 2)) : ℝ) ^ 2
        + 2 ^ 2 * 1 * 1 ^ 2 / (1 / 2)
          / ((Fintype.card (Fin (r + 2)) : ℝ) * Fintype.card (Fin (r + 2)))
    ∧ Var[vHatParts (ipwU (r + 2)).N id (ipwU (r + 2)).psi; Measure.pi (unif (r + 2))]
      ≤ 8 * 2 ^ 2 * 1 ^ 3 * 1 / (1 / 2) ^ 2
        * (∫ w, vHatParts (ipwU (r + 2)).N id (ipwU (r + 2)).psi w ∂Measure.pi (unif (r + 2)))
          / ((Fintype.card (Fin (r + 2)) : ℝ) * Fintype.card (Fin (r + 2))) :=
  (  bounded_deg_bv_meas (unif (r + 2)) (ipwU (r + 2)).N id (ipwU (r + 2)).psi
    (fun i => ((ipwU (r + 2)).bd_psi i).1) (ipwU (r + 2)).dependsOn_psi 2 (ipwU_psi_bound (r + 2))
    1 1 (1 / 2) (by norm_num) (conditions r).1 (conditions r).2.1 (conditions r).2.2.1
    (conditions r).2.2.2).2

/-- **Lemma 12 on the model**, two draws: the bias bound as printed and the variance bound. -/
theorem bias_var_delete_model :
    (∫ w, vHatParts (ipwU 2).N id (ipwU 2).psi w ∂Measure.pi (unif 2)
        - Var[tauHat (ipwU 2).psi; Measure.pi (unif 2)]
        - heteroM (unif 2) (ipwU 2).N id (ipwU 2).psi
      ≤ 2 ^ 2 * hStar (ipwU 2).N / (Fintype.card (Fin 2) : ℝ) ^ 2
        * (∑ i, ((nu (ipwU 2).N id i : ℝ) - 1)
          + ∑ k, ((halo (ipwU 2).N (part id k)).card : ℝ) ^ 2
            / ((Fintype.card (Fin 2) : ℝ) - (halo (ipwU 2).N (part id k)).card)))
    ∧ Var[vHatParts (ipwU 2).N id (ipwU 2).psi; Measure.pi (unif 2)]
      ≤ 8 * 2 ^ 2 * hStar (ipwU 2).N * ((NStar (ipwU 2).N : ℝ) * nuStar (ipwU 2).N id
          * dStar (ipwU 2).N id / ((Fintype.card (Fin 2) : ℝ) - dStar (ipwU 2).N id) ^ 2)
        * ∫ w, vHatParts (ipwU 2).N id (ipwU 2).psi w ∂Measure.pi (unif 2) :=
  ⟨(bias_var_delete_bias_paper_meas (unif 2) (ipwU 2).N id (ipwU 2).psi
      (fun i => ((ipwU 2).bd_psi i).1) (ipwU 2).dependsOn_psi 2 (ipwU_psi_bound 2)
      (ipwU 2).N_nonempty).2,
    bias_var_delete_var_meas (unif 2) (ipwU 2).N id (ipwU 2).psi
      (fun i => ((ipwU 2).bd_psi i).1) (ipwU 2).dependsOn_psi 2 (ipwU_psi_bound 2)
      fun k => by rw [halo_singleton, part_id]; simp⟩

/-- **Prop 15 on the model**, and `E ψᵢ = 1 = Yᵢ(1) − Yᵢ(0)`. -/
theorem oracle_bias_model :
    (∀ i, ∫ w, (ipwU 2).psi i w ∂Measure.pi (unif 2) = 1)
    ∧ 0 ≤ oracleUBM (unif 2) id (tauHat (ipwU 2).psi)
        - Var[tauHat (ipwU 2).psi; Measure.pi (unif 2)]
    ∧ oracleUBM (unif 2) id (tauHat (ipwU 2).psi)
        - Var[tauHat (ipwU 2).psi; Measure.pi (unif 2)]
      ≤ 2 ^ 2 * hStar (ipwU 2).N / (Fintype.card (Fin 2) : ℝ) ^ 2
        * ∑ i, ((nu (ipwU 2).N id i : ℝ) - 1) :=
  ⟨fun i => by rw [IPWM.integral_psi]; simp [IPWM.tau, ipwU],
    (ipwU 2).oracle_bias_prop id 2 (ipwU_psi_bound 2)⟩

/-- **Prop 16 on the model**, with zero imputations. -/
theorem proxy_error_model :
    0 ≤ (ipwU 2).proxyErr id (fun _ _ => 0) (fun _ _ => 0)
        - (ipwU 2).hetero id (fun _ _ => 0) (fun _ _ => 0)
    ∧ (ipwU 2).proxyErr id (fun _ _ => 0) (fun _ _ => 0)
        - (ipwU 2).hetero id (fun _ _ => 0) (fun _ _ => 0)
      ≤ 2 ^ 2 * hStar (ipwU 2).N / (Fintype.card (Fin 2) : ℝ) ^ 2
        * ∑ i, ((nu (ipwU 2).N id i : ℝ) - 1) :=
  (ipwU 2).proxy_error_prop id _ _ 2 fun k i w => by
    have : (ipwU 2).psiHat (fun _ _ => 0) (fun _ _ => 0) k i w = (ipwU 2).psi i w := by
      simp [IPWM.psiHat, IPWM.psi]
    rw [this]; exact ipwU_psi_bound 2 i w

/-- **Prop 14 on the model**: `r + 2` draws and units, singleton parts, `r → ∞`. Every hypothesis
holds with constants free of `r`, so the 95% interval covers `τ = 1` with limiting probability at
least `0.95`. -/
theorem wald_coverage_model :
    1 - (1 / 20 : ℝ) ≤ liminf (fun r : ℕ => (Measure.pi (unif (r + 2))).real
      {w | (1 / (Fintype.card (Fin (r + 2)) : ℝ)) * ∑ i, (ipwU (r + 2)).tau i ∈
        Set.Icc (tauHat (ipwU (r + 2)).psi w - zCrit (1 / 20)
            * √(vHatParts (ipwU (r + 2)).N id (ipwU (r + 2)).psi w))
          (tauHat (ipwU (r + 2)).psi w + zCrit (1 / 20)
            * √(vHatParts (ipwU (r + 2)).N id (ipwU (r + 2)).psi w))}) atTop := by
  have hinf : Tendsto (fun r : ℕ => (Fintype.card (Fin (r + 2)) : ℝ)) atTop atTop := by
    simp only [Fintype.card_fin]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  exact IPWM.wald_coverage (fun r => unif (r + 2)) (fun r => ipwU (r + 2)) (fun _ => id)
    (C := 2) (b := 1) (c₁ := 1) (c₂ := 1 / 2) (c := 1) (fun r => ipwU_psi_bound (r + 2))
    (by norm_num) one_pos (fun r => (conditions r).1) (fun r => (conditions r).2.1)
    (fun r => (conditions r).2.2.1) (fun r => (conditions r).2.2.2)
    (fun r => by rw [unif_variance]; simp) hinf hinf (by norm_num) (by norm_num)

end WitnessGeneral
end NeymanJackknife
end ExperimentLib
