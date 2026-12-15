/-
Vacuity sweep (M27): the hypotheses of `MixedSelection.lean` have models, and the statement that
the exact and working minimizers differ has content. See `docs/notes/extensions-results.md` §2
(Lean).

* The pure effect `y₁ = 1`, `y₀ = 0` (the variance of `w'D`) on four units in two clusters of
  two: `V_C = (1 − p)/(2p)`, `V_B = (1 − p)/(4p)` and `T = 1/2`, so `T (V_C − V_B) ≠ 0`. For
  every `p ∈ (0, 1)` and `ρ ∉ {0, 1}`, Jiang & Wang's exact minimizer differs from the working
  formula's (`shares_differ_witness`), and at the working minimizer the exact variance is
  strictly above its minimum (`working_suboptimal_witness`).
* Random effects with positive variance (the coin model of `Witness/RandomEffects.lean`):
  `E_var_tauM_re_null` holds on it (`E_var_tauM_re_null_witness`).
* `mix:train` on `splitG` (four units, no isolated units; under clusters `{0, 1}`, `{2, 3}` the
  cut share is `b_n = 5/12`, `bn_split`): a training cut share `b' = 1/3` leaves the bias
  `−φ̄/8` (`bias_mixTrain_graph_witness`).
* The minimax weight: the oracle-weight theorem on `splitG` with `φ̄ = 1`
  (`mse_oracle_witness`); a spillover variance that sends `ρ_opt` to `1` instead of `ρ* = 2`
  (`spill_limit_witness`); and `max((x − 1)², (x + 1)²)`, minimized at the crossing `0`, which is
  neither vertex (`minimax_crossing_witness`).
-/
module

public import ExperimentLib.Results.MixedSelection
public import ExperimentLib.Results.WitnessRandomEffects
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Mixed ExperimentLib.MixedSplit ExperimentLib.MixedSelection
open ExperimentLib.Witness.RandomEffects

namespace ExperimentLib.Witness.MixedSelection

/-- The [clustering](goal) `{0, 1}`, `{2, 3}` of four units. -/
abbrev clus4 : Fin 4 → Fin 2 := ![0, 0, 1, 1]

lemma clusterSize_clus4 (c : Fin 2) : clusterSize clus4 c = 2 := by
  fin_cases c <;> decide

lemma eta_clus4 : eta clus4 = 1 / 2 := by
  unfold eta
  simp [clusterSize_clus4]
  norm_num

lemma vClus_clus4 (p : ℝ) (hp : p ≠ 0) :
    vClus p clus4 (fun _ => 1) (fun _ => 0) = (1 - p) / (2 * p) := by
  rw [vClus_effect p hp, eta_clus4]
  field_simp

lemma vBern_clus4 (p : ℝ) (hp : p ≠ 0) :
    vBern p (fun _ : Fin 4 => (1 : ℝ)) (fun _ => 0) = (1 - p) / (4 * p) := by
  rw [vBern_effect p hp (by decide)]
  simp

lemma tSplit_clus4 : tSplit clus4 (fun _ => 1) (fun _ => 0) = 1 / 2 := by
  rw [tSplit_effect, eta_clus4]

/-- **The exact and working minimizers differ** for the pure effect on `clus4`, for [every
`p ∈ (0, 1)`](hyp:hp0,hp1) and [every `ρ ∉ {0, 1}`](hyp:hρ0,hρ1). -/
theorem shares_differ_witness (p ρ : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hρ0 : ρ ≠ 0)
    (hρ1 : ρ ≠ 1) :
    jwShare p ρ clus4 (fun _ => 1) (fun _ => 0)
      ≠ workingShare p ρ clus4 (fun _ => 1) (fun _ => 0) := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 0 < 1 - p := by linarith
  have hVC : 0 < vClus p clus4 (fun _ => 1) (fun _ => 0) := by
    rw [vClus_clus4 p hp]; positivity
  have hVB : 0 < vBern p (fun _ : Fin 4 => (1 : ℝ)) (fun _ => 0) := by
    rw [vBern_clus4 p hp]; positivity
  intro h
  rw [jwShare_eq_workingShare_iff p ρ clus4 _ _ hρ0 hρ1 hVC hVB, tSplit_clus4, vClus_clus4 p hp,
    vBern_clus4 p hp] at h
  have h' : (1 / 2 : ℝ) * ((1 - p) / (2 * p) - (1 - p) / (4 * p)) = (1 - p) / (8 * p) := by
    field_simp
    ring
  rw [h'] at h
  have : 0 < (1 - p) / (8 * p) := by positivity
  linarith

/-- **The working minimizer is strictly suboptimal** for the pure effect on `clus4`: it lies in
`(0, 1)`, and there the exact variance of `w'D` is strictly above its minimum, for [every
`p ∈ (0, 1)`](hyp:hp0,hp1) and [every `ρ ∉ {0, 1}`](hyp:hρ0,hρ1). -/
theorem working_suboptimal_witness (p ρ : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hρ0 : ρ ≠ 0)
    (hρ1 : ρ ≠ 1) :
    ∃ (hq0 : 0 < workingShare p ρ clus4 (fun _ => 1) (fun _ => 0))
      (hq1 : workingShare p ρ clus4 (fun _ => 1) (fun _ => 0) < 1),
      (Real.sqrt (jwA p ρ clus4 (fun _ => 1) (fun _ => 0))
          + Real.sqrt (jwB p ρ clus4 (fun _ => 1) (fun _ => 0))) ^ 2
          - tSplit clus4 (fun _ => 1) (fun _ => 0)
        < (mixedDesign (C := Fin 2) (U := Fin 4) (workingShare p ρ clus4 (fun _ => 1) (fun _ => 0))
            p hq0.le hq1.le hp0.le hp1.le).Var
            (tauM (workingShare p ρ clus4 (fun _ => 1) (fun _ => 0)) p ρ clus4
              (noInterference (fun _ => 1) (fun _ => 0))) := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 0 < 1 - p := by linarith
  have hr : 0 < ρ ^ 2 := by positivity
  have hr' : 0 < (1 - ρ) ^ 2 := by
    have : 1 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ1)
    positivity
  have hVC : 0 < vClus p clus4 (fun _ => 1) (fun _ => 0) := by
    rw [vClus_clus4 p hp]; positivity
  have hVB : 0 < vBern p (fun _ : Fin 4 => (1 : ℝ)) (fun _ => 0) := by
    rw [vBern_clus4 p hp]; positivity
  obtain ⟨hq0, hq1⟩ := optShare_mem _ _ (mul_pos hr hVC) (mul_pos hr' hVB)
  have hAB : 0 < jwA p ρ clus4 (fun _ => 1) (fun _ => 0)
      + jwB p ρ clus4 (fun _ => 1) (fun _ => 0) := by
    have hA : 0 < jwA p ρ clus4 (fun _ => 1) (fun _ => 0) := by
      unfold jwA
      rw [tSplit_clus4]
      positivity
    have := jwB_nonneg p hp0.le hp1.le ρ clus4 (fun _ => 1) (fun _ => 0)
    linarith
  exact ⟨hq0, hq1, var_at_workingShare_gt _ p hq0 hq1 hp0 hp1 ρ clus4 _ _ hAB rfl
    (shares_differ_witness p ρ hp0 hp1 hρ0 hρ1)⟩

/-- **`E_var_tauM_re_null` is not vacuous.** On the coin model (`σu² = σe² = 1`), for any
[nonempty population](hyp:hU), [clustering](hyp:clus), [weight](hyp:ρ) and [arm and treatment
probabilities in `(0, 1)`](hyp:hq0,hq1,hp0,hp1), the expected variance is the working formula
with `s₀² = 2/(n p(1 − p))`, `ICC = 1/2` and `k = ρ − 1`. -/
theorem E_var_tauM_re_null_witness {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C]
    [DecidableEq C] (q p ρ : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (clus : U → C) (hU : 0 < Fintype.card U) :
    (coins (C ⊕ U)).E (fun ω => (mixedDesign (C := C) (U := U) q p hq0.le hq1.le hp0.le hp1.le).Var
        (tauM q p ρ clus (noInterference (reOutcome clus 0 uRE eRE ω)
          (reOutcome clus 0 uRE eRE ω))))
      = workingVar ((1 + 1) / ((Fintype.card U : ℝ) * (p * (1 - p))))
          (1 + 1 / (1 + 1) * ((∑ c, (clusterSize clus c : ℝ) ^ 2) / (Fintype.card U : ℝ) - 1))
          (ρ - 1) q :=
  E_var_tauM_re_null q p hq0 hq1 hp0 hp1 ρ clus (coins (C ⊕ U)) uRE eRE 1 1 re_model
    (by norm_num) hU

/-- The [cut share of `splitG` under `splitClus`](goal) is `b_n = 5/12`. -/
lemma bn_split : splitG.bn splitClus = 5 / 12 := by
  unfold Graph.bn
  simp only [Fin.sum_univ_four, Fintype.card_fin]
  rw [show splitG.cut splitClus 0 = 2 by decide, show splitG.cut splitClus 1 = 0 by decide,
    show splitG.cut splitClus 2 = 1 by decide, show splitG.cut splitClus 3 = 1 by decide]
  simp [Graph.degC, splitG]
  norm_num

lemma splitG_nonempty (i : Fin 4) : (splitG.N i).Nonempty :=
  Finset.card_pos.mp (by fin_cases i <;> decide)

/-- **`bias_mixTrain_graph` is not vacuous and the bias has content.** On `splitG` (no isolated
units, `b_n = 5/12`), the weight `ρ' = 1/(1 − 1/3)` from a training cut share `b' = 1/3` has bias
`−φ̄/8` for [any baselines](hyp:α), [direct effects](hyp:β), [spillovers](hyp:φ₁,φ₀) and [arm
and treatment probabilities in `(0, 1)`](hyp:hq0,hq1,hp0,hp1). -/
theorem bias_mixTrain_graph_witness (q p φ₁ φ₀ : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (α β : Fin 4 → ℝ) :
    (mixedDesign (C := Fin 2) (U := Fin 4) q p hq0.le hq1.le hp0.le hp1.le).E
        (tauM q p (1 / (1 - 1 / 3)) splitClus (wlinOutcome (graphWeights splitG) α β φ₁ φ₀))
        - gate (wlinOutcome (graphWeights splitG) α β φ₁ φ₀)
      = -(phiBar p φ₁ φ₀ / 8) := by
  rw [bias_mixTrain_graph q p hq0 hq1 hp0 hp1 splitG splitClus α β φ₁ φ₀ (1 / 3) (by norm_num)
    (by decide) splitG_nonempty, bn_split]
  ring

/-! ### The minimax weight (target 5) -/

/-- **`mse_tauM_rhoOpt_le_of_ne` is not vacuous**: on `splitG` with row-normalized weights
(`W_in = 4 · 7/12 ≠ 0`) and equal spillovers `φ₁ = φ₀ = 1` (`φ̄ = 1`), the oracle weight beats
every other weight in exact MSE, for [any baselines](hyp:α), [direct effects](hyp:β),
[weight](hyp:ρ) and [arm and treatment probabilities in `(0, 1)`](hyp:hq0,hq1,hp0,hp1). -/
theorem mse_oracle_witness (q p ρ : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (α β : Fin 4 → ℝ) :
    (mixedDesign (C := Fin 2) (U := Fin 4) q p hq0.le hq1.le hp0.le hp1.le).E
        (fun ω => (tauM q p (rhoOpt (phiBar p 1 1) (jwBeta (graphWeights splitG) splitClus)
          (jwRho (graphWeights splitG) splitClus)
          ((mixedDesign q p hq0.le hq1.le hp0.le hp1.le).Var
            (tauC q p splitClus (wlinOutcome (graphWeights splitG) α β 1 1)))
          ((mixedDesign q p hq0.le hq1.le hp0.le hp1.le).Var
            (tauB q p splitClus (wlinOutcome (graphWeights splitG) α β 1 1)))
          ((mixedDesign q p hq0.le hq1.le hp0.le hp1.le).Cov
            (tauC q p splitClus (wlinOutcome (graphWeights splitG) α β 1 1))
            (tauB q p splitClus (wlinOutcome (graphWeights splitG) α β 1 1))))
          splitClus (wlinOutcome (graphWeights splitG) α β 1 1) ω
        - gate (wlinOutcome (graphWeights splitG) α β 1 1)) ^ 2)
      ≤ (mixedDesign (C := Fin 2) (U := Fin 4) q p hq0.le hq1.le hp0.le hp1.le).E
        (fun ω => (tauM q p ρ splitClus (wlinOutcome (graphWeights splitG) α β 1 1) ω
          - gate (wlinOutcome (graphWeights splitG) α β 1 1)) ^ 2) := by
  have hin : inW (graphWeights splitG) splitClus ≠ 0 := by
    rw [inW_graphWeights splitG splitClus splitG_nonempty, bn_split]
    norm_num
  exact mse_tauM_rhoOpt_le_of_ne q p hq0 hq1 hp0 hp1 _ (graphWeights_diag splitG) α β 1 1 ρ
    splitClus hin (by simp [phiBar]) (by decide)

/-- **The spillover-variance caveat is real**: with `β = 1`, `ρ* = 2` and a spillover variance
`φ²` in the cluster arm only (`w_a = 1`, `w_b = w_c = 0`), `ρ_opt → 1 ≠ ρ*` as `φ_max → ∞`, for
[any noise moments](hyp:a,b,c). -/
theorem spill_limit_witness (a b c : ℝ) :
    Filter.Tendsto (fun φ => rhoOpt φ 1 2 (a + φ ^ 2) b c) Filter.atTop (nhds 1)
      ∧ (1 : ℝ) ≠ 2 := by
  refine ⟨?_, by norm_num⟩
  have h := tendsto_rhoOpt_spill 1 2 a b c 1 0 0 (by norm_num)
  norm_num at h
  exact h

/-- The [two pieces](goal) `(x − 1)²` and `(x + 1)²`. -/
abbrev crossA : Fin 2 → ℝ := ![1, 1]
/-- Linear coefficients of the two pieces. -/
abbrev crossB : Fin 2 → ℝ := ![-2, 2]
/-- Constant coefficients of the two pieces. -/
abbrev crossC : Fin 2 → ℝ := ![1, 1]

/-- **`minimax_candidate_optimal` has content**: `max((x − 1)², (x + 1)²)` is minimized at the
crossing `x = 0`, which is neither piece's vertex, and the candidate set `{1, −1, 0}` (the
vertices and the root of the difference `−4x`) finds it. -/
theorem minimax_crossing_witness :
    ∀ y, maxQuad crossA crossB crossC 0 ≤ maxQuad crossA crossB crossC y := by
  have h0 : maxQuad crossA crossB crossC 0 ≤ 1 := by
    refine Finset.sup'_le _ _ fun k _ => ?_
    fin_cases k <;> simp [quad]
  have h1 : 4 ≤ maxQuad crossA crossB crossC 1 :=
    le_trans (by simp [quad]; norm_num) (quad_le_maxQuad crossA crossB crossC 1 1)
  have hm1 : 4 ≤ maxQuad crossA crossB crossC (-1) :=
    le_trans (by simp [quad]; norm_num) (quad_le_maxQuad crossA crossB crossC 0 (-1))
  refine minimax_candidate_optimal crossA crossB crossC (fun k => by fin_cases k <;> simp)
    {x | x = 1 ∨ x = -1 ∨ x = 0} (fun k => ?_) (fun j k x hjk hx => ?_) 0 ?_
  · fin_cases k <;> simp
  · have ha0 : crossA j - crossA k = 0 := by fin_cases j <;> fin_cases k <;> simp
    have hb : crossB j - crossB k ≠ 0 := by
      rcases hjk with h | h
      · exact absurd (sub_eq_zero.mp ha0) h
      · exact sub_ne_zero.mpr h
    simp only [quad, ha0, zero_mul, zero_add, add_zero] at hx
    exact Or.inr (Or.inr ((mul_eq_zero.mp hx).resolve_left hb))
  · rintro t (rfl | rfl | rfl)
    · linarith
    · linarith
    · exact le_refl _

end ExperimentLib.Witness.MixedSelection
