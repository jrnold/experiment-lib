/-
The linear structural models of Bibaut, Chou, Ejdemyr & Kallus (arXiv:2402.17637v2), Sections 3.1
and 3.2, as probability models, and what they imply about true ATEs, `θ₁`, and `θ₂,Ψ`.

* `LinExperiment`: one experiment under `S = μ_S + π_S A + ΓU + η`,
  `Y = μ_Y + π_Y A + Sβ + δU + ε`, with `A` independent of `U`, `E[η | U, A] = 0`, and
  `E[ε | S, U, A] = 0`. Section 3.1 is the case `π_Y = 0`. Different experiments have different
  probability measures.
* `LinExperiment.tauS_eq`, `LinExperiment.tauY_eq`: the differences in arm means identify `π_S` and
  `π_Sᵀβ + π_Y`.
* `IsTheta2`, `isTheta2_iff`: the parameter `θ₂,Ψ`, and `θ₂,Ψ(Λ_K) = β` when `τ_Y = τ_Sᵀβ`.
* `surrogate_index` (§3.1) and `natural_indirect_effect`, `mediated_ate` (§3.2).
* `mediated_counterexample`: under the printed INSIDE condition the last equality of §3.2 fails.
-/
module

public import ExperimentLib.Papers.BibautChouEjdemyrKallus.Identification
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Data.Matrix.Block

@[expose] public section

open scoped BigOperators ENNReal
open Finset Matrix MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace BibautChouEjdemyrKallus

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### Arm means -/

/-- [The arm mean](goal) `E[Z | A = a]`: the integral of `Z` over the event `A = a`, divided by
the probability of that event. -/
noncomputable def armMean (P : Measure Ω) (A : Ω → Bool) (a : Bool) (Z : Ω → ℝ) : ℝ :=
  (∫ ω in A ⁻¹' {a}, Z ω ∂P) / P.real (A ⁻¹' {a})

/-- The treatment indicator as a real number. -/
def arm (a : Bool) : ℝ := if a then 1 else 0

lemma armMean_congr {A : Ω → Bool} (hA : Measurable A) (a : Bool) {Z W : Ω → ℝ}
    (h : ∀ ω, A ω = a → Z ω = W ω) : armMean P A a Z = armMean P A a W := by
  unfold armMean
  rw [setIntegral_congr_fun (hA (measurableSet_singleton a)) fun ω hω => h ω hω]

lemma armMean_add (A : Ω → Bool) (a : Bool) {Z W : Ω → ℝ} (hZ : Integrable Z P)
    (hW : Integrable W P) :
    armMean P A a (fun ω => Z ω + W ω) = armMean P A a Z + armMean P A a W := by
  unfold armMean
  rw [integral_add hZ.integrableOn hW.integrableOn, add_div]

lemma armMean_const_mul (A : Ω → Bool) (a : Bool) (c : ℝ) (Z : Ω → ℝ) :
    armMean P A a (fun ω => c * Z ω) = c * armMean P A a Z := by
  unfold armMean
  rw [integral_const_mul, mul_div_assoc]

lemma armMean_sum {ι : Type*} (s : Finset ι) (A : Ω → Bool) (a : Bool) {Z : ι → Ω → ℝ}
    (hZ : ∀ i, Integrable (Z i) P) :
    armMean P A a (fun ω => ∑ i ∈ s, Z i ω) = ∑ i ∈ s, armMean P A a (Z i) := by
  unfold armMean
  rw [integral_finsetSum _ fun i _ => (hZ i).integrableOn, Finset.sum_div]

lemma armMean_const (A : Ω → Bool) (a : Bool) (hP : P.real (A ⁻¹' {a}) ≠ 0) (c : ℝ) :
    armMean P A a (fun _ => c) = c := by
  unfold armMean
  rw [setIntegral_const, smul_eq_mul, mul_div_cancel_left₀ _ hP]

/-- Under randomization, [the arm mean of a function of `X` is its mean](goal) when
[`A` is independent of `X`](hyp:h). -/
lemma armMean_of_indepFun [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E] {A : Ω → Bool}
    {X : Ω → E} (hA : Measurable A) (hX : Measurable X) (h : IndepFun A X P) {f : E → ℝ}
    (hf : Measurable f) (a : Bool) (hP : P.real (A ⁻¹' {a}) ≠ 0) :
    armMean P A a (fun ω => f (X ω)) = ∫ ω, f (X ω) ∂P := by
  have hs : MeasurableSet (A ⁻¹' {a}) := hA (measurableSet_singleton a)
  have hφ : Measurable fun b : Bool => if b = a then (1 : ℝ) else 0 := measurable_of_finite _
  have e : (A ⁻¹' {a}).indicator (fun ω => f (X ω))
      = fun ω => (if A ω = a then (1 : ℝ) else 0) * f (X ω) := by
    funext ω; by_cases h' : A ω = a <;> simp [Set.indicator, h']
  have e1 : (fun ω => if A ω = a then (1 : ℝ) else 0)
      = (A ⁻¹' {a}).indicator (fun _ => (1 : ℝ)) := by
    funext ω; by_cases h' : A ω = a <;> simp [Set.indicator, h']
  have hi := (h.comp hφ hf).integral_fun_mul_eq_mul_integral
    (hφ.comp hA).aestronglyMeasurable (hf.comp hX).aestronglyMeasurable
  simp only [Function.comp_apply] at hi
  unfold armMean
  rw [← integral_indicator hs, e, hi, e1, integral_indicator hs, setIntegral_const, smul_eq_mul,
    mul_one, mul_div_cancel_left₀ _ hP]

/-- [The arm mean of an error is zero](goal) when [its conditional expectation given `X` is
zero](hyp:h) and [the arm is a function of `X`](hyp:hAX). -/
lemma armMean_eq_zero_of_condExp [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E]
    {A : Ω → Bool} {e : Ω → ℝ} {X : Ω → E} {g : E → Bool} (he : Integrable e P)
    (hX : Measurable X) (hg : Measurable g) (hAX : ∀ ω, A ω = g (X ω))
    (h : P[e | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0) (a : Bool) :
    armMean P A a e = 0 := by
  have hs : MeasurableSet[MeasurableSpace.comap X inferInstance] (A ⁻¹' {a}) :=
    ⟨g ⁻¹' {a}, hg (measurableSet_singleton a), by ext ω; simp [hAX]⟩
  unfold armMean
  rw [← setIntegral_condExp hX.comap_le he hs,
    setIntegral_congr_ae (g := fun _ => (0 : ℝ)) (hX.comap_le _ hs) (h.mono fun ω hω _ => hω)]
  simp

/-! ### The structural model of one experiment -/

/-- The right side of the first structural equation, `μ_S + π_S a + Γu + e`. -/
def eqS {k p : ℕ} (μS πS : Fin k → ℝ) (Γ : Fin k → Fin p → ℝ) (a : Bool) (u : Fin p → ℝ)
    (e : Fin k → ℝ) : Fin k → ℝ :=
  fun i => μS i + πS i * arm a + ∑ j, Γ i j * u j + e i

/-- The right side of the second structural equation, `μ_Y + π_Y a + sᵀβ + δᵀu + e`. -/
def eqY {k p : ℕ} (μY πY : ℝ) (β : Fin k → ℝ) (δ : Fin p → ℝ) (a : Bool) (s : Fin k → ℝ)
    (u : Fin p → ℝ) (e : ℝ) : ℝ :=
  μY + πY * arm a + ∑ i, s i * β i + ∑ j, δ j * u j + e

/-- [One experiment under the linear structural model of §3.2](goal) (§3.1 is `πY = 0`): `P` is
the experiment's superpopulation, `A` the arm, `U` the unmeasured confounders, and `η`, `ε` the
errors. [Both arms have positive probability](hyp:overlap), [`A` is independent of
`U`](hyp:rand) (randomization), [`E[η | U, A] = 0`](hyp:condη), and
[`E[ε | S, U, A] = 0`](hyp:condε). The paper prints `E[η | S, U, A] = 0`, which forces `η = 0` and
implies the condition used here. -/
structure LinExperiment (P : Measure Ω) {k p : ℕ} (β : Fin k → ℝ) (Γ : Fin k → Fin p → ℝ)
    (δ : Fin p → ℝ) where
  /-- Treatment arm. -/
  A : Ω → Bool
  /-- Unmeasured confounders. -/
  U : Ω → Fin p → ℝ
  /-- Errors of the secondary metrics. -/
  η : Ω → Fin k → ℝ
  /-- Error of the primary metric. -/
  ε : Ω → ℝ
  /-- Experiment fixed effects on `S`. -/
  μS : Fin k → ℝ
  /-- First-stage effects. -/
  πS : Fin k → ℝ
  /-- Experiment fixed effect on `Y`. -/
  μY : ℝ
  /-- Direct effect on `Y`. -/
  πY : ℝ
  measA : Measurable A
  measU : Measurable U
  measη : Measurable η
  measε : Measurable ε
  intU : ∀ j, Integrable (fun ω => U ω j) P
  intη : ∀ i, Integrable (fun ω => η ω i) P
  intε : Integrable ε P
  overlap : ∀ a, P.real (A ⁻¹' {a}) ≠ 0
  rand : IndepFun A U P
  condη : ∀ i, P[fun ω => η ω i | MeasurableSpace.comap (fun ω => (U ω, A ω)) inferInstance]
    =ᵐ[P] 0
  condε : P[ε | MeasurableSpace.comap
    (fun ω => (eqS μS πS Γ (A ω) (U ω) (η ω), U ω, A ω)) inferInstance] =ᵐ[P] 0

namespace LinExperiment

variable {k p : ℕ} {β : Fin k → ℝ} {Γ : Fin k → Fin p → ℝ} {δ : Fin p → ℝ}

/-- [The potential outcome](goal) `S(t, a)`. -/
def Sdo (M : LinExperiment P β Γ δ) (a : Bool) (ω : Ω) : Fin k → ℝ :=
  eqS M.μS M.πS Γ a (M.U ω) (M.η ω)

/-- [The potential outcome](goal) `Y(t, a, s)`. -/
def Ydo (M : LinExperiment P β Γ δ) (a : Bool) (s : Fin k → ℝ) (ω : Ω) : ℝ :=
  eqY M.μY M.πY β δ a s (M.U ω) (M.ε ω)

/-- [The observed secondary metrics](goal) `S = S(t, A)`. -/
def S (M : LinExperiment P β Γ δ) (ω : Ω) : Fin k → ℝ := M.Sdo (M.A ω) ω

/-- [The observed primary metric](goal) `Y = Y(t, A, S)`. -/
def Y (M : LinExperiment P β Γ δ) (ω : Ω) : ℝ := M.Ydo (M.A ω) (M.S ω) ω

/-- [The estimand](goal) `τ_S(t) = E[S | A = 1, T = t] − E[S | A = 0, T = t]`. -/
noncomputable def tauS (M : LinExperiment P β Γ δ) (i : Fin k) : ℝ :=
  armMean P M.A true (fun ω => M.S ω i) - armMean P M.A false (fun ω => M.S ω i)

/-- [The estimand](goal) `τ_Y(t) = E[Y | A = 1, T = t] − E[Y | A = 0, T = t]`. -/
noncomputable def tauY (M : LinExperiment P β Γ δ) : ℝ :=
  armMean P M.A true M.Y - armMean P M.A false M.Y

variable [IsProbabilityMeasure P] (M : LinExperiment P β Γ δ)

omit [IsProbabilityMeasure P] in
lemma integrable_confounder (c : Fin p → ℝ) : Integrable (fun ω => ∑ j, c j * M.U ω j) P :=
  integrable_finsetSum _ fun j _ => (M.intU j).const_mul _

lemma integrable_Sdo (a : Bool) (i : Fin k) : Integrable (fun ω => M.Sdo a ω i) P :=
  (((integrable_const _).add (integrable_const _)).add (M.integrable_confounder _)).add (M.intη i)

lemma armMean_confounder (c : Fin p → ℝ) (a : Bool) :
    armMean P M.A a (fun ω => ∑ j, c j * M.U ω j) = ∫ ω, ∑ j, c j * M.U ω j ∂P :=
  armMean_of_indepFun (f := fun u : Fin p → ℝ => ∑ j, c j * u j) M.measA M.measU M.rand
    (by fun_prop) a (M.overlap a)

lemma armMean_η (a : Bool) (i : Fin k) : armMean P M.A a (fun ω => M.η ω i) = 0 := by
  exact armMean_eq_zero_of_condExp (g := Prod.snd) (M.intη i) (M.measU.prodMk M.measA)
    measurable_snd (fun _ => rfl) (M.condη i) a

omit [IsProbabilityMeasure P] in
lemma measurable_eqS : Measurable fun ω => eqS M.μS M.πS Γ (M.A ω) (M.U ω) (M.η ω) := by
  have h1 : Measurable fun ω => arm (M.A ω) := (measurable_of_finite arm).comp M.measA
  have h2 := M.measU
  have h3 := M.measη
  unfold eqS
  fun_prop

lemma armMean_ε (a : Bool) : armMean P M.A a M.ε = 0 := by
  exact armMean_eq_zero_of_condExp (g := fun x => x.2.2) M.intε
    (M.measurable_eqS.prodMk (M.measU.prodMk M.measA)) (measurable_snd.comp measurable_snd)
    (fun _ => rfl) M.condε a

/-- `E[S | A = a] = μ_S + π_S a + E[ΓU]`. -/
lemma armMean_S (a : Bool) (i : Fin k) :
    armMean P M.A a (fun ω => M.S ω i)
      = M.μS i + M.πS i * arm a + ∫ ω, ∑ j, Γ i j * M.U ω j ∂P := by
  have h1 : ∀ i, Integrable (fun ω => (M.μS i + M.πS i * arm a) + ∑ j, Γ i j * M.U ω j) P :=
    fun i => (integrable_const _).add (M.integrable_confounder _)
  rw [armMean_congr
      (W := fun ω => (M.μS i + M.πS i * arm a) + (∑ j, Γ i j * M.U ω j) + M.η ω i) M.measA a
      (fun ω h => by simp only [S, Sdo, eqS, h]),
    armMean_add _ _ (h1 i) (M.intη i),
    armMean_add _ _ (integrable_const _) (M.integrable_confounder _),
    armMean_const _ _ (M.overlap a), M.armMean_confounder, M.armMean_η, add_zero]

lemma integrable_S (i : Fin k) : Integrable (fun ω => M.S ω i) P := by
  have h1 : Measurable fun ω => arm (M.A ω) := (measurable_of_finite arm).comp M.measA
  have hb : Integrable (fun ω => M.πS i * arm (M.A ω)) P := by
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound (C := 1) h1.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    cases M.A ω <;> simp [arm]
  exact (((integrable_const _).add hb).add (M.integrable_confounder _)).add (M.intη i)

/-- **§3.1.** [The estimand `τ_S(t)` identifies the first-stage effects `π_S(t)`](goal). -/
theorem tauS_eq (i : Fin k) : M.tauS i = M.πS i := by
  simp only [tauS, armMean_S, arm]; simp

/-- **§3.1 and §3.2.** [The estimand `τ_Y(t)` equals `π_S(t)ᵀβ + π_Y(t)`](goal), which is
`π_S(t)ᵀβ` without direct effects. -/
theorem tauY_eq : M.tauY = ∑ i, M.πS i * β i + M.πY := by
  have key : ∀ a, armMean P M.A a M.Y = (M.μY + M.πY * arm a)
      + ∑ i, β i * armMean P M.A a (fun ω => M.S ω i) + ∫ ω, ∑ j, δ j * M.U ω j ∂P := by
    intro a
    have hs : ∀ i, Integrable (fun ω => β i * M.S ω i) P := fun i => (M.integrable_S i).const_mul _
    have h1 : Integrable (fun ω => (M.μY + M.πY * arm a) + ∑ i, β i * M.S ω i) P :=
      (integrable_const _).add (integrable_finsetSum _ fun i _ => hs i)
    have h2 : Integrable (fun ω => (M.μY + M.πY * arm a) + (∑ i, β i * M.S ω i)
        + ∑ j, δ j * M.U ω j) P := h1.add (M.integrable_confounder _)
    rw [armMean_congr (W := fun ω => (M.μY + M.πY * arm a) + (∑ i, β i * M.S ω i)
        + (∑ j, δ j * M.U ω j) + M.ε ω) M.measA a
        (fun ω h => by simp only [Y, Ydo, eqY, h, mul_comm]),
      armMean_add _ _ h2 M.intε, armMean_add _ _ h1 (M.integrable_confounder _),
      armMean_add _ _ (integrable_const _) (integrable_finsetSum _ fun i _ => hs i),
      armMean_const _ _ (M.overlap a), armMean_sum _ _ _ hs, M.armMean_confounder, M.armMean_ε,
      add_zero]
    simp only [armMean_const_mul]
  have e : ∀ i, β i * armMean P M.A true (fun ω => M.S ω i)
      - β i * armMean P M.A false (fun ω => M.S ω i) = M.πS i * β i := by
    intro i; rw [← mul_sub, show armMean P M.A true (fun ω => M.S ω i)
      - armMean P M.A false (fun ω => M.S ω i) = M.tauS i from rfl, M.tauS_eq, mul_comm]
  have e2 := Finset.sum_congr (rfl : (univ : Finset (Fin k)) = univ) fun i _ => e i
  rw [Finset.sum_sub_distrib] at e2
  rw [tauY, key, key, ← e2]
  simp only [arm, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- `τ_Y(t) = τ_S(t)ᵀβ + π_Y(t)`: the relation between estimands. -/
lemma tauY_eq_tauS : M.tauY = ∑ i, M.tauS i * β i + M.πY := by
  simp only [M.tauY_eq, M.tauS_eq]

/-- `E[S(t, 1) − S(t, 0)] = π_S(t)`. -/
lemma integral_Sdo_sub (i : Fin k) :
    ∫ ω, (M.Sdo true ω i - M.Sdo false ω i) ∂P = M.πS i := by
  have : ∀ ω, M.Sdo true ω i - M.Sdo false ω i = M.πS i := by
    intro ω; simp only [Sdo, eqS, arm]; simp
  simp [this]

/-- **§3.2, the natural indirect effect.** [For either arm `a`,
`E[Y(a, S(1)) − Y(a, S(0))] = E[S(1) − S(0)]ᵀβ`](goal). This step needs no INSIDE condition. -/
theorem natural_indirect_effect (a : Bool) :
    ∫ ω, (M.Ydo a (M.Sdo true ω) ω - M.Ydo a (M.Sdo false ω) ω) ∂P
      = ∑ i, (∫ ω, (M.Sdo true ω i - M.Sdo false ω i) ∂P) * β i := by
  have : ∀ ω, M.Ydo a (M.Sdo true ω) ω - M.Ydo a (M.Sdo false ω) ω = ∑ i, M.πS i * β i := by
    intro ω
    have h : ∑ i, M.Sdo true ω i * β i - ∑ i, M.Sdo false ω i * β i = ∑ i, M.πS i * β i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Sdo, eqS, arm]; simp; ring
    rw [← h]; simp only [Ydo, eqY]; ring
  simp [this, M.integral_Sdo_sub]

/-- `E[Y(1, S(1)) − Y(0, S(0))] = E[S(1) − S(0)]ᵀβ + π_Y`, the total effect on `Y`. -/
lemma integral_Ydo_sub :
    ∫ ω, (M.Ydo true (M.Sdo true ω) ω - M.Ydo false (M.Sdo false ω) ω) ∂P
      = ∑ i, (∫ ω, (M.Sdo true ω i - M.Sdo false ω i) ∂P) * β i + M.πY := by
  have : ∀ ω, M.Ydo true (M.Sdo true ω) ω - M.Ydo false (M.Sdo false ω) ω
      = ∑ i, M.πS i * β i + M.πY := by
    intro ω
    have h : ∑ i, M.Sdo true ω i * β i - ∑ i, M.Sdo false ω i * β i = ∑ i, M.πS i * β i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Sdo, eqS, arm]; simp; ring
    rw [← h]; simp only [Ydo, eqY, arm]; simp; ring
  simp [this, M.integral_Sdo_sub]

/-- [The difference in arm means of the index `h(S) = Sᵀθ` is `τ_Sᵀθ`](goal). -/
lemma index_ate (θ : Fin k → ℝ) :
    armMean P M.A true (fun ω => ∑ i, M.S ω i * θ i)
      - armMean P M.A false (fun ω => ∑ i, M.S ω i * θ i) = ∑ i, M.tauS i * θ i := by
  have h : ∀ a, armMean P M.A a (fun ω => ∑ i, M.S ω i * θ i)
      = ∑ i, θ i * armMean P M.A a (fun ω => M.S ω i) := by
    intro a
    simp only [mul_comm _ (θ _)]
    rw [armMean_sum _ _ _ fun i => (M.integrable_S i).const_mul (θ i)]
    simp only [armMean_const_mul]
  rw [h, h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tauS]; ring

end LinExperiment

/-! ### The parameter `θ₂,Ψ` -/

/-- [The matrix `Λ_K`](goal) in blocks `(Y, S)`. -/
noncomputable def lamMat {K k : ℕ} (τS : Fin K → Fin k → ℝ) (τY : Fin K → ℝ) :
    Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ :=
  fromBlocks (of fun _ _ => lamYY τY) (of fun _ j => lamSY τS τY j)
    (of fun i _ => lamSY τS τY i) (lamSS τS)

/-- [`γ` is a generalized eigenvector `(Λ − κΨ)γ = 0` for the smallest `κ ≥ 0` for which a
solution exists](goal) (§2.3). -/
def IsSmallestGenEig {n : Type*} [Fintype n] (Λ Ψ : Matrix n n ℝ) (κ : ℝ) (γ : n → ℝ) : Prop :=
  0 ≤ κ ∧ γ ≠ 0 ∧ Λ *ᵥ γ = κ • (Ψ *ᵥ γ) ∧
    ∀ κ' : ℝ, ∀ γ' : n → ℝ, 0 ≤ κ' → γ' ≠ 0 → Λ *ᵥ γ' = κ' • (Ψ *ᵥ γ') → κ ≤ κ'

/-- [`θ` is a value of `θ₂,Ψ(Λ) = −γ_S/γ_Y`](goal) (§2.3), where `γ = (γ_Y, γ_S)` is a generalized
eigenvector for the smallest `κ ≥ 0` and `γ_Y ≠ 0`. -/
def IsTheta2 {k : ℕ} (Ψ Λ : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ) (θ : Fin k → ℝ) : Prop :=
  ∃ κ γ, IsSmallestGenEig Λ Ψ κ γ ∧ γ (Sum.inl ()) ≠ 0 ∧
    ∀ i, θ i = -γ (Sum.inr i) / γ (Sum.inl ())

section Theta2

variable {K k : ℕ}

lemma lamMat_mulVec_eq_zero (τS : Fin K → Fin k → ℝ) (τY : Fin K → ℝ) (γ : Unit ⊕ Fin k → ℝ) :
    lamMat τS τY *ᵥ γ = 0 ↔ LamKernel τS τY (γ (Sum.inl ())) (γ ∘ Sum.inr) := by
  rw [lamMat, fromBlocks_mulVec, LamKernel]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrFun h (Sum.inl ())
      simpa [mulVec, dotProduct] using this
    · funext i
      have := congrFun h (Sum.inr i)
      simpa [mulVec, dotProduct, mul_comm] using this
  · rintro ⟨h1, h2⟩
    funext x
    rcases x with x | i
    · simpa [mulVec, dotProduct] using h1
    · have := congrFun h2 i
      simpa [mulVec, dotProduct, mul_comm] using this

/-- **§3.1, TLS.** With [`τ_Y(t) = τ_S(t)ᵀβ`](hyp:hY) and [`Λ_SS,K` invertible](hyp:hdet), for every
`Ψ`: [every generalized eigenvector for the smallest `κ ≥ 0` has `κ = 0` and `γ_Y ≠ 0`, and
`θ₂,Ψ(Λ_K)` exists and equals `β`](goal). -/
theorem isTheta2_iff (τS : Fin K → Fin k → ℝ) (τY : Fin K → ℝ) (β : Fin k → ℝ)
    (hY : ∀ t, τY t = ∑ i, τS t i * β i) (hdet : IsUnit (lamSS τS).det)
    (Ψ : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ) :
    (∀ κ γ, IsSmallestGenEig (lamMat τS τY) Ψ κ γ → κ = 0 ∧ γ (Sum.inl ()) ≠ 0) ∧
      ∀ θ, IsTheta2 Ψ (lamMat τS τY) θ ↔ θ = β := by
  set g0 : Unit ⊕ Fin k → ℝ := Sum.elim (fun _ => 1) (-β) with hg0
  have h0 : lamMat τS τY *ᵥ g0 = 0 :=
    (lamMat_mulVec_eq_zero τS τY g0).2 (lam_kernel_witness τS τY β hY hdet)
  have hne : g0 ≠ 0 := fun h => by simpa [hg0] using congrFun h (Sum.inl ())
  have main : ∀ κ γ, IsSmallestGenEig (lamMat τS τY) Ψ κ γ →
      κ = 0 ∧ γ (Sum.inl ()) ≠ 0 ∧ ∀ i, -γ (Sum.inr i) / γ (Sum.inl ()) = β i := by
    rintro κ γ ⟨hκ, hγ, he, hmin⟩
    have hκ0 : κ = 0 := le_antisymm (hmin 0 g0 le_rfl hne (by rw [h0, zero_smul])) hκ
    subst hκ0
    rw [zero_smul] at he
    have hne' : γ (Sum.inl ()) ≠ 0 ∨ γ ∘ Sum.inr ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hγ; funext x
      rcases x with x | i
      · exact hc.1
      · exact congrFun hc.2 i
    exact ⟨rfl, theta2_eq_of_linear τS τY β hY hdet _ _
      ((lamMat_mulVec_eq_zero τS τY γ).1 he) hne'⟩
  refine ⟨fun κ γ h => ⟨(main κ γ h).1, (main κ γ h).2.1⟩, fun θ => ⟨?_, ?_⟩⟩
  · rintro ⟨κ, γ, h, -, hθ⟩
    funext i; rw [hθ i, (main κ γ h).2.2 i]
  · rintro rfl
    exact ⟨0, g0, ⟨le_rfl, hne, by rw [h0, zero_smul], fun κ' _ h _ _ => h⟩, by simp [hg0],
      fun i => by simp [hg0]⟩

/-- **§3.2, TLS with direct effects.** Under [centred INSIDE](hyp:hins), with [`β ≠ 0`](hyp:hβ) and
[direct effects that vary across experiments](hyp:hvar), [`θ₂,Ψ(Λ_K) ≠ β` for `Ψ = I`](goal). -/
theorem not_isTheta2_of_direct (τS : Fin K → Fin k → ℝ) (τY : Fin K → ℝ) (β : Fin k → ℝ)
    (πY : Fin K → ℝ) (hY : ∀ t, τY t = ∑ i, τS t i * β i + πY t) (hins : lamSY τS πY = 0)
    (hβ : β ≠ 0) (hvar : covK πY πY ≠ 0) : ¬ IsTheta2 1 (lamMat τS τY) β := by
  rintro ⟨κ, γ, ⟨-, -, he, -⟩, h0, hθ⟩
  obtain ⟨hYY, hSY⟩ := lam_inside τS τY β πY hY hins
  have hγ : γ ∘ Sum.inr = -(γ (Sum.inl ()) • β) := by
    funext i
    have := hθ i
    simp only [Function.comp_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    rw [this]; field_simp
  rw [one_mulVec, lamMat, fromBlocks_mulVec] at he
  have hS : ∀ i, κ * γ (Sum.inr i) = 0 := by
    intro i
    have h1 := congrFun he (Sum.inr i)
    have h2 : (lamSS τS *ᵥ (γ ∘ Sum.inr)) i = -(γ (Sum.inl ()) * lamSY τS τY i) := by
      rw [hγ, mulVec_neg, mulVec_smul, ← hSY]; simp
    simp only [Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2] at h1
    rw [← h1]; simp [mulVec, dotProduct, mul_comm]
  obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
    by_contra hc; push Not at hc; exact hβ (funext hc)
  have hκ : κ = 0 := by
    have hgi : γ (Sum.inr i) ≠ 0 := by
      have := congrFun hγ i
      simp only [Function.comp_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [this]; exact neg_ne_zero.2 (mul_ne_zero h0 hi)
    exact (mul_eq_zero.1 (hS i)).resolve_right hgi
  have h1 := congrFun he (Sum.inl ())
  have h2 : (fun j => lamSY τS τY j) ⬝ᵥ (γ ∘ Sum.inr)
      = -(γ (Sum.inl ()) * (β ⬝ᵥ (lamSS τS *ᵥ β))) := by
    rw [hγ, dotProduct_neg, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    change -(_ * (β ⬝ᵥ lamSY τS τY)) = _
    rw [hSY]
  have h3 : lamYY τY * γ (Sum.inl ()) + (fun j => lamSY τS τY j) ⬝ᵥ (γ ∘ Sum.inr) = 0 := by
    simpa [mulVec, dotProduct, hκ] using h1
  rw [h2, hYY] at h3
  exact mul_ne_zero hvar h0 (by linarith)

end Theta2

/-! ### Section 3.1: no direct effects -/

section NoDirect

variable {K k p : ℕ} {β : Fin k → ℝ} {Γ : Fin k → Fin p → ℝ} {δ : Fin p → ℝ}
  {Pt : Fin K → Measure Ω} [∀ t, IsProbabilityMeasure (Pt t)]

/-- **§3.1, `β = θ₁(Λ_K)`.** For `K` experiments under the structural model with
[no direct effects](hyp:hdir) and [`Λ_SS,K` invertible](hyp:hdet), [`τ_S(t) = π_S(t)`,
`τ_Y(t) = π_S(t)ᵀβ`, and `θ₁(Λ_K) = β`](goal). -/
theorem theta1_eq_beta (M : ∀ t, LinExperiment (Pt t) β Γ δ) (hdir : ∀ t, (M t).πY = 0)
    (hdet : IsUnit (lamSS fun t => (M t).tauS).det) :
    (∀ t i, (M t).tauS i = (M t).πS i) ∧ (∀ t, (M t).tauY = ∑ i, (M t).πS i * β i) ∧
      theta1 (fun t => (M t).tauS) (fun t => (M t).tauY) = β :=
  ⟨fun t i => (M t).tauS_eq i, fun t => by rw [(M t).tauY_eq, hdir t, add_zero],
    theta1_eq_of_linear _ _ β (fun t => by rw [(M t).tauY_eq_tauS, hdir t, add_zero]) hdet⟩

/-- **§3.1, `β = θ₂,Ψ(Λ_K)`.** Under the same model, for [every `Ψ`](hyp:Ψ), [the smallest
generalized eigenvalue is 0, its eigenvectors have `γ_Y ≠ 0`, and `θ₂,Ψ(Λ_K)` exists and equals
`β`](goal). -/
theorem theta2_eq_beta (M : ∀ t, LinExperiment (Pt t) β Γ δ) (hdir : ∀ t, (M t).πY = 0)
    (hdet : IsUnit (lamSS fun t => (M t).tauS).det)
    (Ψ : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ) :
    (∀ κ γ, IsSmallestGenEig (lamMat (fun t => (M t).tauS) fun t => (M t).tauY) Ψ κ γ →
        κ = 0 ∧ γ (Sum.inl ()) ≠ 0) ∧
      ∀ θ, IsTheta2 Ψ (lamMat (fun t => (M t).tauS) fun t => (M t).tauY) θ ↔ θ = β :=
  isTheta2_iff _ _ β (fun t => by rw [(M t).tauY_eq_tauS, hdir t, add_zero]) hdet Ψ

/-- **§3.1, the surrogate index.** `K` historical experiments and a new one (`N`) follow the
structural model with the same `β` and [no direct effects](hyp:hdir,hN), and [`Λ_SS,K` is
invertible](hyp:hdet). If [`θ` is `θ₁(Λ_K)` or a value of `θ₂,Ψ(Λ_K)`](hyp:hθ), then [the ATE on `Y`
in the new experiment is `E[S(1) − S(0)]ᵀβ`, which is `τ_Sᵀθ`, which is the difference in arm
means of the index `h(S) = Sᵀθ`](goal). -/
theorem surrogate_index (M : ∀ t, LinExperiment (Pt t) β Γ δ) (hdir : ∀ t, (M t).πY = 0)
    (hdet : IsUnit (lamSS fun t => (M t).tauS).det) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (N : LinExperiment Q β Γ δ) (hN : N.πY = 0) (θ : Fin k → ℝ)
    (hθ : θ = theta1 (fun t => (M t).tauS) (fun t => (M t).tauY) ∨
      ∃ Ψ, IsTheta2 Ψ (lamMat (fun t => (M t).tauS) fun t => (M t).tauY) θ) :
    ∫ ω, (N.Ydo true (N.Sdo true ω) ω - N.Ydo false (N.Sdo false ω) ω) ∂Q
        = ∑ i, (∫ ω, (N.Sdo true ω i - N.Sdo false ω i) ∂Q) * β i ∧
      ∑ i, (∫ ω, (N.Sdo true ω i - N.Sdo false ω i) ∂Q) * β i = ∑ i, N.tauS i * θ i ∧
      ∑ i, N.tauS i * θ i = armMean Q N.A true (fun ω => ∑ i, N.S ω i * θ i)
        - armMean Q N.A false (fun ω => ∑ i, N.S ω i * θ i) := by
  have hβ : θ = β := by
    rcases hθ with h | ⟨Ψ, h⟩
    · rw [h]; exact (theta1_eq_beta M hdir hdet).2.2
    · exact ((theta2_eq_beta M hdir hdet Ψ).2 θ).1 h
  refine ⟨by rw [N.integral_Ydo_sub, hN, add_zero], ?_, (N.index_ate θ).symm⟩
  simp only [N.integral_Sdo_sub, N.tauS_eq, hβ]

/-! ### Section 3.2: the S-mediated effect -/

/-- **§3.2, the `S`-mediated ATE, repaired.** If the historical experiments' direct effects are
[uncorrelated with the first-stage effects](hyp:hins) (centred INSIDE) and [`Λ_SS,K` is
invertible](hyp:hdet), then in a new experiment with any direct effect, for either arm `a`,
[the natural indirect effect is `E[S(1) − S(0)]ᵀβ = τ_Sᵀθ₁(Λ_K)`, the difference in arm means of
`h(S) = Sᵀθ₁(Λ_K)`](goal). -/
theorem mediated_ate (M : ∀ t, LinExperiment (Pt t) β Γ δ)
    (hins : lamSY (fun t => (M t).πS) (fun t => (M t).πY) = 0)
    (hdet : IsUnit (lamSS fun t => (M t).tauS).det) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (N : LinExperiment Q β Γ δ) (a : Bool) :
    let θ := theta1 (fun t => (M t).tauS) (fun t => (M t).tauY)
    ∫ ω, (N.Ydo a (N.Sdo true ω) ω - N.Ydo a (N.Sdo false ω) ω) ∂Q
        = ∑ i, (∫ ω, (N.Sdo true ω i - N.Sdo false ω i) ∂Q) * β i ∧
      ∑ i, (∫ ω, (N.Sdo true ω i - N.Sdo false ω i) ∂Q) * β i = ∑ i, N.tauS i * θ i ∧
      ∑ i, N.tauS i * θ i = armMean Q N.A true (fun ω => ∑ i, N.S ω i * θ i)
        - armMean Q N.A false (fun ω => ∑ i, N.S ω i * θ i) := by
  intro θ
  have hS : (fun t => (M t).tauS) = fun t => (M t).πS := by
    funext t i; exact (M t).tauS_eq i
  have hβ : θ = β :=
    (theta1_eq_iff _ _ β (fun t => (M t).πY) (fun t => (M t).tauY_eq_tauS) hdet).2
      (by rw [hS]; exact hins)
  refine ⟨N.natural_indirect_effect a, ?_, (N.index_ate θ).symm⟩
  simp only [N.integral_Sdo_sub, N.tauS_eq, hβ]

end NoDirect

/-! ### A concrete experiment: a fair coin and no noise -/

/-- The law of a fair coin on `Bool`. -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- [An experiment with a fair-coin assignment, no confounding, and no errors](goal). -/
noncomputable def coinExperiment {k p : ℕ} (β : Fin k → ℝ) (Γ : Fin k → Fin p → ℝ)
    (δ : Fin p → ℝ) (μS πS : Fin k → ℝ) (μY πY : ℝ) : LinExperiment coin β Γ δ where
  A := id
  U _ := 0
  η _ := 0
  ε _ := 0
  μS := μS
  πS := πS
  μY := μY
  πY := πY
  measA := measurable_id
  measU := measurable_const
  measη := measurable_const
  measε := measurable_const
  intU _ := integrable_const _
  intη _ := integrable_const _
  intε := integrable_const _
  overlap a := by cases a <;> simp [coin, Measure.real]
  rand := indepFun_const_right _ _
  condη _ := by
    simp only [Pi.zero_apply]
    exact (condExp_zero (μ := coin) (E := ℝ)).eventuallyEq
  condε := (condExp_zero (μ := coin) (E := ℝ)).eventuallyEq

/-- **§3.2, the printed condition is not enough for the `S`-mediated ATE.** Take one secondary
metric, three historical experiments with first-stage effects `(1, 2, 3)` and direct effects
`(2, −1, 0)`, and a new experiment with first-stage effect 1. [The printed INSIDE condition
`π_Yᵀ Π_S = 0` holds, the natural indirect effect in the new experiment is `b`, and
`τ_S θ₁(Λ_K) = b − 1`](goal). -/
theorem mediated_counterexample (b : ℝ) (a : Bool) :
    let πY : Fin 3 → ℝ := ![2, -1, 0]
    let M : ∀ _ : Fin 3, LinExperiment coin (fun _ : Fin 1 => b) (fun _ (_ : Fin 1) => 0) 0 :=
      fun t => coinExperiment _ _ _ 0 (fun _ => (t : ℝ) + 1) 0 (πY t)
    let N : LinExperiment coin (fun _ : Fin 1 => b) (fun _ (_ : Fin 1) => 0) 0 :=
      coinExperiment _ _ _ 0 (fun _ => 1) 0 0
    ∑ t, (M t).πY * (M t).πS 0 = 0 ∧
      ∫ ω, (N.Ydo a (N.Sdo true ω) ω - N.Ydo a (N.Sdo false ω) ω) ∂coin = b ∧
      ∑ i, N.tauS i * theta1 (fun t => (M t).tauS) (fun t => (M t).tauY) i = b - 1 := by
  intro πY M N
  have hS : (fun t => (M t).tauS) = fun (t : Fin 3) (_ : Fin 1) => (t : ℝ) + 1 := by
    funext t i; exact (M t).tauS_eq i
  have hY : (fun t => (M t).tauY) = fun t : Fin 3 => ((t : ℝ) + 1) * b + πY t := by
    funext t; rw [(M t).tauY_eq]; simp [M, coinExperiment]
  refine ⟨?_, ?_, ?_⟩
  · simp [M, coinExperiment, Fin.sum_univ_three, πY]; norm_num
  · rw [N.natural_indirect_effect a]
    simp only [N.integral_Sdo_sub]; simp [N, coinExperiment]
  · rw [hS, hY]
    have h := inside_counterexample_value b
    simp only at h
    simp only [N.tauS_eq, Fin.sum_univ_one, πY, h]
    simp [N, coinExperiment]

end BibautChouEjdemyrKallus
end ExperimentLib
