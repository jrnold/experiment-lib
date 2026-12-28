module

public import ExperimentLib.Papers.Wald1945.Mixture
public import ExperimentLib.Statistics.Sequential.DensitySPRT
public import TauCeti.Probability.Independence.HasLawWithDensity

/-!
# Wald (1945): the test for densities that may vanish

[wald1945] §3.1 allows the densities `f₀`, `f₁` to be zero. `density_error_bounds` and its
companions state the error bounds in that generality for given joint densities. This file supplies
the joint densities of §3 (independent observations) and of §6.1 (the weighted alternative).

## Main results

* `iid_hasJointDensities`: i.i.d. observations with density `f` have joint densities
  `f(x₁) ⋯ f(x_n)`, (3.1)–(3.2).
* `mixture_hasJointDensities`: the weighted alternative has joint densities
  `∫ f(x₁, θ) ⋯ f(x_n, θ) dw(θ)`, (6.1).
* `mixture_density_sprt`: (6.2)–(6.5), with densities that may vanish.
* `density_model`, `mixture_density_model`: instances in which exactly one density vanishes.

## References

* [wald1945]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open ExperimentLib.Statistics.Sequential

namespace ExperimentLib
namespace Wald1945

variable {Θ α : Type*} [MeasurableSpace Θ] [MeasurableSpace α]

/-- I.i.d. observations with density `f` have joint densities `f(x₁) ⋯ f(x_n)`. -/
theorem iid_hasJointDensities {ν μ : Measure α} [SigmaFinite ν] [IsProbabilityMeasure μ]
    {f : α → ℝ≥0∞} (hf : Measurable f) (h : μ = ν.withDensity f) :
    HasJointDensities (iidModel μ) coord (fun n => Measure.pi fun _ : Fin n => ν)
      fun _ x => ∏ i, f (x i) where
  measurable n := Finset.measurable_fun_prod _ fun i _ => hf.comp (measurable_pi_apply i)
  hasLaw n := by
    have hσ : SigmaFinite (ν.withDensity f) := h ▸ inferInstance
    have hind : iIndepFun (fun (i : Fin n) (ω : ℕ → α) => ω i) (iidModel μ) :=
      (iIndepFun_coord μ).precomp Fin.val_injective
    refine ⟨(measurable_pi_iff.2 fun i => measurable_pi_apply _).aemeasurable, ?_⟩
    change (iidModel μ).map (fun ω (i : Fin n) => ω i) = _
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (measurable_pi_apply _).aemeasurable).1 hind]
    simp only [Measure.infinitePi_map_eval]
    simp only [h]
    exact TauCeti.pi_withDensity (fun _ => ν) fun _ => hf

variable {ν : Measure α} [SigmaFinite ν] {w : Measure Θ} [IsProbabilityMeasure w]
  {κ : Kernel Θ α} [IsMarkovKernel κ] {f : Θ → α → ℝ≥0∞}

/-- **The mixture density (6.1)**: under the weighted alternative the first `n` observations have
joint density `∫ f(x₁, θ) ⋯ f(x_n, θ) dw(θ)`. -/
theorem mixture_hasJointDensities (hf : Measurable fun p : Θ × α => f p.1 p.2)
    (h : ∀ θ, κ θ = ν.withDensity (f θ)) :
    HasJointDensities (mixtureModel w κ) coord (fun n => Measure.pi fun _ : Fin n => ν)
      fun _ x => ∫⁻ θ, ∏ i, f θ (x i) ∂w := by
  have hprod : ∀ n, Measurable fun p : (Fin n → α) × Θ => ∏ i, f p.2 (p.1 i) := fun n =>
    Finset.measurable_fun_prod _ fun i _ =>
      hf.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
  have hθ : ∀ θ, Measurable (f θ) := fun θ => hf.comp measurable_prodMk_left
  have hobs : ∀ n, Measurable (firstObs (coord (α := α)) n) := fun n =>
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  refine ⟨fun n => (hprod n).lintegral_prod_right', fun n => ⟨(hobs n).aemeasurable, ?_⟩⟩
  ext s hs
  rw [Measure.map_apply (hobs n) hs, mixtureModel,
    Measure.bind_apply (hobs n hs) (measurable_iidModel κ).aemeasurable, withDensity_apply _ hs,
    lintegral_lintegral_swap (hprod n).aemeasurable]
  refine lintegral_congr fun θ => ?_
  rw [← Measure.map_apply (hobs n) hs,
    ((iid_hasJointDensities (hθ θ) (h θ)).hasLaw n).map_eq, withDensity_apply _ hs]

/-- **Wald's §6.1, (6.1)–(6.5)**, for densities that may vanish: the test (6.2)–(6.4) of `f₀`
against the weighted alternative (6.1), with thresholds `B < A`. Write `D₀`, `D₁` for the events
that it accepts `H₀`, `H₁`, and `β(θ) = P_θ(D₀)`. Then `∫ β(θ) dw(θ)` is the probability `β` of
`D₀` under the mixture (6.5), and `A α ≤ 1 - β` and `β ≤ B (1 - α)` for `α = P₀(D₁)`. -/
theorem mixture_density_sprt {μ₀ : Measure α} [IsProbabilityMeasure μ₀] {f₀ : α → ℝ≥0}
    (hf₀ : Measurable f₀) (h₀ : μ₀ = ν.withDensity fun x => f₀ x)
    (hf : Measurable fun p : Θ × α => f p.1 p.2) (h : ∀ θ, κ θ = ν.withDensity (f θ))
    {A B : ℝ≥0} (hBA : B < A) :
    let R := densityRatio (fun _ x => ∏ i, f₀ (x i)) (fun _ x => ∫⁻ θ, ∏ i, f θ (x i) ∂w)
      (coord (α := α))
    let D₀ := densityAcceptZero R B A
    let D₁ := densityAcceptOne R B A
    ∫ θ, (iidModel (κ θ)).real D₀ ∂w = (mixtureModel w κ).real D₀ ∧
      A * (iidModel μ₀).real D₁ ≤ 1 - (mixtureModel w κ).real D₀ ∧
      (mixtureModel w κ).real D₀ ≤ B * (1 - (iidModel μ₀).real D₁) := by
  intro R D₀ D₁
  have hP : HasJointDensities (iidModel μ₀) coord (fun n => Measure.pi fun _ : Fin n => ν)
      fun n x => ((∏ i, f₀ (x i) : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.ofNNReal_finsetProd] using iid_hasJointDensities hf₀.coe_nnreal_ennreal h₀
  have hQ := mixture_hasJointDensities (w := w) hf h
  have hm₀ : ∀ n, Measurable fun x : Fin n → α => ∏ i, f₀ (x i) := fun n =>
    Finset.measurable_fun_prod _ fun i _ => hf₀.comp (measurable_pi_apply i)
  refine ⟨?_, density_error_bounds hP hQ hm₀ measurable_coord hBA⟩
  have hD₀ : MeasurableSet D₀ := MeasurableSet.iUnion fun n =>
    measurableSet_acceptAt (measurable_densityRatio hQ hm₀ measurable_coord) measurableSet_Iic n
  have hm : Measurable fun θ => iidModel (κ θ) D₀ :=
    (Measure.measurable_coe hD₀).comp (measurable_iidModel κ)
  simp only [measureReal_def]
  rw [integral_toReal hm.aemeasurable (ae_of_all _ fun θ => measure_lt_top _ _), mixtureModel,
    Measure.bind_apply hD₀ (measurable_iidModel κ).aemeasurable]

/-! ### Instances in which exactly one density vanishes -/

/-- The density, with respect to counting measure, of a coin that always shows `θ`. -/
def pureDensity (θ x : Bool) : ℝ≥0 := if x = θ then 1 else 0

/-- The density of a fair coin. -/
noncomputable def fairDensity (_ : Bool) : ℝ≥0 := 1 / 2

theorem dirac_eq_withDensity (θ : Bool) :
    Measure.dirac θ = Measure.count.withDensity fun x => (pureDensity θ x : ℝ≥0∞) := by
  refine Measure.ext_of_singleton fun b => ?_
  rw [withDensity_apply _ (measurableSet_singleton b), lintegral_singleton,
    Measure.count_singleton, Measure.dirac_apply' _ (measurableSet_singleton b)]
  cases θ <;> cases b <;> simp [pureDensity]

theorem fair_eq_withDensity :
    bernoulli (1 / 2) = Measure.count.withDensity fun x => (fairDensity x : ℝ≥0∞) := by
  refine Measure.ext_of_singleton fun b => ?_
  rw [withDensity_apply _ (measurableSet_singleton b), lintegral_singleton,
    Measure.count_singleton]
  have h : ENNReal.ofReal (1 / 2) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal]; congr 1; ext; simp
  have h' : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  cases b <;> simp [bernoulli, fairDensity, h', h, -one_div]

instance : IsProbabilityMeasure (bernoulli (1 / 2)) :=
  isProbabilityMeasure_bernoulli (by norm_num) (by norm_num)

theorem pure_hasJointDensities (θ : Bool) :
    HasJointDensities (iidModel (Measure.dirac θ)) coord
      (fun n => Measure.pi fun _ : Fin n => Measure.count)
      fun _ x => ((∏ i, pureDensity θ (x i) : ℝ≥0) : ℝ≥0∞) := by
  simpa only [ENNReal.ofNNReal_finsetProd] using
    iid_hasJointDensities (measurable_of_finite _) (dirac_eq_withDensity θ)

theorem fair_hasJointDensities :
    HasJointDensities (iidModel (bernoulli (1 / 2))) coord
      (fun n => Measure.pi fun _ : Fin n => Measure.count)
      fun _ x => ∏ i, (fairDensity (x i) : ℝ≥0∞) :=
  iid_hasJointDensities (measurable_of_finite _) fair_eq_withDensity

/-- **(3.12), (3.13), and (3.16)–(3.21) applied** to `H₀`: the coin always shows `true`, against
`H₁`: it is fair, with `B = 1/3` and `A = 2`. After a `false` the null density is zero and the
ratio is `∞`. -/
theorem density_model :
    type_of% (density_accept_one_le (A := 2) (B := 1 / 3) (pure_hasJointDensities true)
        fair_hasJointDensities (fun _ => measurable_of_finite _) measurable_coord) ∧
      type_of% (density_accept_zero_le (A := 2) (B := 1 / 3) (pure_hasJointDensities true)
        fair_hasJointDensities (fun _ => measurable_of_finite _) measurable_coord) ∧
      type_of% (density_error_bounds (A := 2) (B := 1 / 3) (pure_hasJointDensities true)
        fair_hasJointDensities (fun _ => measurable_of_finite _) measurable_coord
        (by rw [← NNReal.coe_lt_coe]; norm_num)) :=
  ⟨density_accept_one_le (pure_hasJointDensities true) fair_hasJointDensities
      (fun _ => measurable_of_finite _) measurable_coord,
    density_accept_zero_le (pure_hasJointDensities true) fair_hasJointDensities
      (fun _ => measurable_of_finite _) measurable_coord,
    density_error_bounds (pure_hasJointDensities true) fair_hasJointDensities
      (fun _ => measurable_of_finite _) measurable_coord
      (by rw [← NNReal.coe_lt_coe]; norm_num)⟩

/-- **(3.15) applied** to the same two coins: the test stops by the second toss on every path. -/
theorem density_total_model (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] :
    let R := densityRatio (fun _ x => ∏ i, pureDensity true (x i))
      (fun _ x => ∏ i, (fairDensity (x i) : ℝ≥0∞)) (coord (α := Bool))
    μ.real (densityAcceptOne R (1 / 3) 2) + μ.real (densityAcceptZero R (1 / 3) 2) = 1 := by
  intro R
  refine measureReal_densityAccept_add_eq_one
    (measurable_densityRatio fair_hasJointDensities (fun _ => measurable_of_finite _)
      measurable_coord) (by rw [← NNReal.coe_lt_coe]; norm_num) μ
    (measure_mono_null (fun ω hω => ?_) measure_empty)
  have h := hω 2 one_le_two
  have hne : (2⁻¹ : ℝ≥0∞) ^ 2 ≠ 0 := by simp
  have hle : (2⁻¹ : ℝ≥0∞) ^ 2 ≤ 3⁻¹ := by
    rw [← ENNReal.inv_pow, ENNReal.inv_le_inv]
    norm_num
  cases h0 : ω 0 <;> cases h1 : ω 1 <;>
    simp [densityRatio, firstObs, pureDensity, fairDensity, Fin.prod_univ_two, h0, h1,
      ENNReal.div_zero hne, hle.not_gt] at h

/-- **(3.26)–(3.30) applied** to the same two coins, at `α = β = 1/20`. -/
theorem density_thresholds_model :
    type_of% (density_errors_le_of_wald_thresholds (α₀ := 1 / 20) (β₀ := 1 / 20)
      (pure_hasJointDensities true) fair_hasJointDensities (fun _ => measurable_of_finite _)
      measurable_coord (by norm_num) (by norm_num) (by norm_num)) :=
  density_errors_le_of_wald_thresholds (pure_hasJointDensities true) fair_hasJointDensities
    (fun _ => measurable_of_finite _) measurable_coord (by norm_num) (by norm_num) (by norm_num)

/-- **(6.1)–(6.5) and §3.2 (dependent observations) applied** to `H₀`: the coin is fair, against
the alternative that every toss shows the same face, either one with weight `1/2`. The
observations are dependent under the alternative, and its density vanishes once both faces have
been seen. -/
theorem mixture_density_model :
    type_of% (mixture_density_sprt (w := bernoulli (1 / 2))
      (κ := Kernel.deterministic id measurable_id) (A := 2) (B := 1 / 3)
      (f := fun θ x => pureDensity θ x) (measurable_of_finite _) fair_eq_withDensity
      (measurable_of_finite _) (fun θ => (Kernel.deterministic_apply _ θ).trans
        (dirac_eq_withDensity θ)) (by rw [← NNReal.coe_lt_coe]; norm_num)) :=
  mixture_density_sprt (w := bernoulli (1 / 2)) (κ := Kernel.deterministic id measurable_id)
    (f := fun θ x => pureDensity θ x) (measurable_of_finite _) fair_eq_withDensity
    (measurable_of_finite _) (fun θ => (Kernel.deterministic_apply _ θ).trans
      (dirac_eq_withDensity θ)) (by rw [← NNReal.coe_lt_coe]; norm_num)

end Wald1945
end ExperimentLib
