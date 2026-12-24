/-
The nonparametric IV model of Bibaut, Chou, Ejdemyr & Kallus (arXiv:2402.17637v2), Section 3.3, with
one secondary metric, and the repaired Proposition 1 from Assumptions 1 and 2.

* `NPIVExperiment`: one experiment under `S = μ_S + π_S A + η`, `Y = μ_Y + h(S) + ε`, with `A`
  randomized.
* `abs_taylor_two_le`: `|h(x + v) − h(x) − v h'(x)| ≤ M v²/2` when `h` is twice differentiable and
  `|h''| ≤ M`.
* `NPIVExperiment.tauY_taylor`: `τ_Y(t) = π_S(t) E[h'(S(t, 0))] + r` with `|r| ≤ M π_S(t)²/2`.
* `prop1_centred`: Proposition 1 with the centred leading term.
* `centred_lead_negative_weight`: that leading term is not a weighted average of the gradients.
-/
module

public import ExperimentLib.Papers.BibautChouEjdemyrKallus.NPIV
public import ExperimentLib.Papers.BibautChouEjdemyrKallus.Structural
public import TauCeti.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace BibautChouEjdemyrKallus

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### The Taylor step -/

/-- [`h'` is `M`-Lipschitz](goal) when [`|h''| ≤ M`](hyp:hH). -/
lemma abs_deriv_sub_le {h : ℝ → ℝ} {M : ℝ} (hd2 : Differentiable ℝ (deriv h))
    (hH : ∀ x, |deriv (deriv h) x| ≤ M) (x y : ℝ) : |deriv h y - deriv h x| ≤ M * |y - x| := by
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := deriv h) (C := M)
    (fun z _ => hd2 z) (fun z _ => hH z) (Set.mem_univ x) (Set.mem_univ y)
  simpa [Real.norm_eq_abs] using this

/-- **Second-order Taylor bound.** If `h` is [twice differentiable](hyp:hd1,hd2) with
[`|h''| ≤ M`](hyp:hH), then [`|h(x + v) − h(x) − v h'(x)| ≤ M v²/2`](goal). No continuity of `h''`
is needed. -/
theorem abs_taylor_two_le {h : ℝ → ℝ} {M : ℝ} (hd1 : Differentiable ℝ h)
    (hd2 : Differentiable ℝ (deriv h)) (hH : ∀ x, |deriv (deriv h) x| ≤ M) (x v : ℝ) :
    |h (x + v) - h x - v * deriv h x| ≤ M * v ^ 2 / 2 := by
  have key := TauCeti.abs_sub_sub_apply_le_of_norm_sub_le (f := h) (x := x) (h := v) (L := M)
    (D := fun y => ContinuousLinearMap.toSpanSingleton ℝ (deriv h y))
    (fun y _ => (hd1 y).hasDerivAt.hasFDerivAt.hasFDerivWithinAt) (fun y _ => by
      have e : ContinuousLinearMap.toSpanSingleton ℝ (deriv h y)
          - ContinuousLinearMap.toSpanSingleton ℝ (deriv h x)
          = ContinuousLinearMap.toSpanSingleton ℝ (deriv h y - deriv h x) := by
        ext; simp
      rw [e, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, Real.norm_eq_abs]
      exact abs_deriv_sub_le hd2 hH x y)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs,
    sq_abs] at key
  linarith

/-! ### The model -/

/-- [One experiment under the nonparametric IV model of §3.3](goal), with one secondary metric.
[Both arms have positive probability](hyp:overlap), [`A` is independent of `η`](hyp:rand)
(randomization, which the paper's proof invokes), and [`E[ε | A] = 0`](hyp:condε). The paper's
`E[η | A] = 0` is not needed. -/
structure NPIVExperiment (P : Measure Ω) (h : ℝ → ℝ) where
  /-- Treatment arm. -/
  A : Ω → Bool
  /-- Error of the secondary metric. -/
  η : Ω → ℝ
  /-- Error of the primary metric. -/
  ε : Ω → ℝ
  /-- Experiment fixed effect on `S`. -/
  μS : ℝ
  /-- First-stage effect. -/
  πS : ℝ
  /-- Experiment fixed effect on `Y`. -/
  μY : ℝ
  measA : Measurable A
  measη : Measurable η
  measε : Measurable ε
  intη : Integrable η P
  intε : Integrable ε P
  overlap : ∀ a, P.real (A ⁻¹' {a}) ≠ 0
  rand : IndepFun A η P
  condε : P[ε | MeasurableSpace.comap A inferInstance] =ᵐ[P] 0

namespace NPIVExperiment

variable {h : ℝ → ℝ}

/-- [The potential outcome](goal) `S(t, a)`. -/
def Sdo (M : NPIVExperiment P h) (a : Bool) (ω : Ω) : ℝ := M.μS + M.πS * arm a + M.η ω

/-- [The observed secondary metric](goal) `S = S(t, A)`. -/
def S (M : NPIVExperiment P h) (ω : Ω) : ℝ := M.Sdo (M.A ω) ω

/-- [The observed primary metric](goal) `Y = μ_Y + h(S) + ε`. -/
def Y (M : NPIVExperiment P h) (ω : Ω) : ℝ := M.μY + h (M.S ω) + M.ε ω

/-- [The estimand](goal) `τ_S(t) = E[S | A = 1, T = t] − E[S | A = 0, T = t]`. -/
noncomputable def tauS (M : NPIVExperiment P h) : ℝ :=
  armMean P M.A true M.S - armMean P M.A false M.S

/-- [The estimand](goal) `τ_Y(t) = E[Y | A = 1, T = t] − E[Y | A = 0, T = t]`. -/
noncomputable def tauY (M : NPIVExperiment P h) : ℝ :=
  armMean P M.A true M.Y - armMean P M.A false M.Y

variable [IsProbabilityMeasure P] (M : NPIVExperiment P h)

lemma armMean_Sdo_comp {f : ℝ → ℝ} (hf : Measurable f) (a : Bool) :
    armMean P M.A a (fun ω => f (M.Sdo a ω)) = ∫ ω, f (M.Sdo a ω) ∂P :=
  armMean_of_indepFun (f := fun e => f (M.μS + M.πS * arm a + e)) M.measA M.measη M.rand
    (by fun_prop) a (M.overlap a)

lemma integrable_Sdo (a : Bool) : Integrable (M.Sdo a) P := (integrable_const _).add M.intη

/-- [`τ_S(t) = π_S(t)`](goal). -/
theorem tauS_eq : M.tauS = M.πS := by
  have key : ∀ a, armMean P M.A a M.S = M.μS + M.πS * arm a + ∫ ω, M.η ω ∂P := by
    intro a
    rw [armMean_congr (W := fun ω => id (M.Sdo a ω)) M.measA a (fun ω h => by simp [S, h]),
      M.armMean_Sdo_comp measurable_id]
    simp only [id, Sdo]
    rw [integral_add (integrable_const _) M.intη]; simp
  rw [tauS, key, key]; simp [arm]

variable {B : ℝ}

/-- The remainder of the first-order expansion of `h(S(t, 1))` at `S(t, 0)`. -/
noncomputable def rem (ω : Ω) : ℝ :=
  h (M.Sdo true ω) - h (M.Sdo false ω) - M.πS * deriv h (M.Sdo false ω)

omit [IsProbabilityMeasure P] in
lemma abs_rem_le (hd1 : Differentiable ℝ h) (hd2 : Differentiable ℝ (deriv h))
    (hH : ∀ x, |deriv (deriv h) x| ≤ B) (ω : Ω) : |M.rem ω| ≤ B * M.πS ^ 2 / 2 := by
  have e : M.Sdo true ω = M.Sdo false ω + M.πS := by simp [Sdo, arm]; ring
  rw [rem, e]; exact abs_taylor_two_le hd1 hd2 hH _ _

lemma integrable_deriv (hd2 : Differentiable ℝ (deriv h)) (hH : ∀ x, |deriv (deriv h) x| ≤ B) :
    Integrable (fun ω => deriv h (M.Sdo false ω)) P := by
  have hb : Integrable (fun ω => |deriv h 0| + B * |M.Sdo false ω|) P :=
    (integrable_const _).add ((M.integrable_Sdo false).abs.const_mul B)
  refine hb.mono' (hd2.continuous.measurable.comp
    (measurable_const.add M.measη)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have h1 := abs_deriv_sub_le hd2 hH 0 (M.Sdo false ω)
  have h2 := abs_sub_abs_le_abs_sub (deriv h (M.Sdo false ω)) (deriv h 0)
  rw [sub_zero] at h1
  rw [Real.norm_eq_abs]; linarith

lemma integrable_rem (hd1 : Differentiable ℝ h) (hd2 : Differentiable ℝ (deriv h))
    (hH : ∀ x, |deriv (deriv h) x| ≤ B) : Integrable M.rem P := by
  have hS : ∀ a, Measurable (M.Sdo a) := fun a => measurable_const.add M.measη
  have hm : Measurable M.rem :=
    ((hd1.continuous.measurable.comp (hS true)).sub (hd1.continuous.measurable.comp (hS false))).sub
      ((hd2.continuous.measurable.comp (hS false)).const_mul _)
  exact Integrable.of_bound hm.aestronglyMeasurable (B * M.πS ^ 2 / 2)
    (ae_of_all _ fun ω => M.abs_rem_le hd1 hd2 hH ω)

/-- **The Taylor step of Proposition 1.** For `h` [twice differentiable](hyp:hd1,hd2) with
[`|h''| ≤ B`](hyp:hH) and [`h(S(t, 0))` integrable](hyp:hint),
[`|τ_Y(t) − π_S(t) E[h'(S(t, 0))]| ≤ B π_S(t)²/2`](goal). -/
theorem tauY_taylor (hd1 : Differentiable ℝ h) (hd2 : Differentiable ℝ (deriv h))
    (hH : ∀ x, |deriv (deriv h) x| ≤ B) (hint : Integrable (fun ω => h (M.Sdo false ω)) P) :
    |M.tauY - M.πS * ∫ ω, deriv h (M.Sdo false ω) ∂P| ≤ B * M.πS ^ 2 / 2 := by
  have hI1 := (M.integrable_deriv hd2 hH).const_mul M.πS
  have hR := M.integrable_rem hd1 hd2 hH
  have e1 : (fun ω => h (M.Sdo true ω))
      = fun ω => (h (M.Sdo false ω) + M.πS * deriv h (M.Sdo false ω)) + M.rem ω := by
    funext ω; simp only [rem]; ring
  have hint1 : Integrable (fun ω => h (M.Sdo true ω)) P := by
    rw [e1]; exact (hint.add hI1).add hR
  have hintdo : ∀ a, Integrable (fun ω => h (M.Sdo a ω)) P := by
    intro a; cases a
    · exact hint
    · exact hint1
  have key : ∀ a, armMean P M.A a M.Y = M.μY + ∫ ω, h (M.Sdo a ω) ∂P := by
    intro a
    have h1 : Integrable (fun ω => M.μY + h (M.Sdo a ω)) P := (integrable_const _).add (hintdo a)
    have h0 : armMean P M.A a M.ε = 0 :=
      armMean_eq_zero_of_condExp (g := id) M.intε M.measA measurable_id (fun _ => rfl) M.condε a
    rw [armMean_congr (W := fun ω => (M.μY + h (M.Sdo a ω)) + M.ε ω) M.measA a
        (fun ω h => by simp only [Y, S, h]),
      armMean_add _ _ h1 M.intε, armMean_add _ _ (integrable_const _) (hintdo a),
      armMean_const _ _ (M.overlap a), M.armMean_Sdo_comp hd1.continuous.measurable, h0, add_zero]
  have e2 : M.tauY - M.πS * ∫ ω, deriv h (M.Sdo false ω) ∂P = ∫ ω, M.rem ω ∂P := by
    have h01 : Integrable (fun ω => h (M.Sdo false ω) + M.πS * deriv h (M.Sdo false ω)) P :=
      hint.add hI1
    rw [tauY, key, key, e1, integral_add h01 hR, integral_add hint hI1,
      integral_const_mul]
    ring
  rw [e2]
  have := norm_integral_le_of_norm_le_const (μ := P) (f := M.rem) (C := B * M.πS ^ 2 / 2)
    (ae_of_all _ fun ω => M.abs_rem_le hd1 hd2 hH ω)
  simpa using this

end NPIVExperiment

/-- **Proposition 1, repaired (one secondary metric).** `K` experiments follow the nonparametric
IV model with a common `h` that is [twice differentiable](hyp:hd1,hd2) with [`|h''| ≤ B`](hyp:hH)
(Assumption 2), [each `h(S(t, 0))` is integrable](hyp:hint), and [`|π_S(t)| ≤ ε`](hyp:hπ)
(Assumption 1). If also [`Var_K(π_S) ≥ c ε²`](hyp:hvar), a condition the paper omits, then
[`θ₁(Λ_K)` is within `Bε/c` of `Cov_K(π_S, π_S g)/Var_K(π_S)`, where
`g(t) = E[h'(S(t, 0))]`](goal). -/
theorem prop1_centred {K : ℕ} {Pt : Fin K → Measure Ω} [∀ t, IsProbabilityMeasure (Pt t)]
    {h : ℝ → ℝ} (M : ∀ t, NPIVExperiment (Pt t) h) {B ε c : ℝ} (hd1 : Differentiable ℝ h)
    (hd2 : Differentiable ℝ (deriv h)) (hH : ∀ x, |deriv (deriv h) x| ≤ B)
    (hint : ∀ t, Integrable (fun ω => h ((M t).Sdo false ω)) (Pt t))
    (hπ : ∀ t, |(M t).πS| ≤ ε) (hε : 0 < ε) (hc : 0 < c)
    (hvar : c * ε ^ 2 ≤ covK (fun t => (M t).πS) fun t => (M t).πS) :
    |theta1 (fun t (_ : Fin 1) => (M t).tauS) (fun t => (M t).tauY) 0
        - covK (fun t => (M t).πS)
            (fun t => (M t).πS * ∫ ω, deriv h ((M t).Sdo false ω) ∂(Pt t))
          / covK (fun t => (M t).πS) fun t => (M t).πS| ≤ B * ε / c := by
  have hK : K ≠ 0 := by
    rintro rfl
    simp [covK] at hvar
    exact absurd hvar (not_le.2 (by positivity))
  simp only [(M _).tauS_eq]
  exact abs_theta1_sub_centred_lead_le hK _ (fun t => ∫ ω, deriv h ((M t).Sdo false ω) ∂(Pt t))
    (fun t => (M t).tauY - (M t).πS * ∫ ω, deriv h ((M t).Sdo false ω) ∂(Pt t)) _ ε B c
    (fun t => by ring) ((abs_nonneg _).trans (hH 0))
    (fun t => (M t).tauY_taylor hd1 hd2 hH (hint t)) hπ hε hc hvar

/-- **The repaired leading term is not a weighted average of gradients.** Take `h(s) = s²/2`,
control means `(1, 0)`, so that the gradients are 1 and 0, and first-stage effects `(ε, 2ε)`. For
[every `ε ≠ 0`](hyp:hε), [`θ₁(Λ_K) = −1 + 3ε/2` and the centred leading term is `−1`](goal), outside
the range `[0, 1]` of the gradients. -/
theorem centred_lead_negative_weight (ε : ℝ) (hε : ε ≠ 0) :
    let μ : Fin 2 → ℝ := ![1, 0]
    let π : Fin 2 → ℝ := ![ε, 2 * ε]
    theta1 (fun t (_ : Fin 1) => π t) (fun t => hQuad (μ t + π t) - hQuad (μ t)) 0
        = -1 + 3 * ε / 2 ∧
      covK π (fun t => π t * μ t) / covK π π = -1 := by
  intro μ π
  refine ⟨?_, ?_⟩
  · rw [theta1_fin_one]
    simp [lamSY, lamSS, covK, Fin.sum_univ_two, μ, π, hQuad]
    field_simp; ring
  · simp [covK, Fin.sum_univ_two, π, μ]
    field_simp; ring

/-- [A fair-coin experiment with no errors](goal) under the nonparametric IV model. -/
noncomputable def coinNPIV (h : ℝ → ℝ) (μS πS : ℝ) : NPIVExperiment coin h where
  A := id
  η _ := 0
  ε _ := 0
  μS := μS
  πS := πS
  μY := 0
  measA := measurable_id
  measη := measurable_const
  measε := measurable_const
  intη := integrable_const _
  intε := integrable_const _
  overlap a := by cases a <;> simp [coin, Measure.real]
  rand := indepFun_const_right _ _
  condε := (condExp_zero (μ := coin) (E := ℝ)).eventuallyEq

end BibautChouEjdemyrKallus
end ExperimentLib
