module

public import ExperimentLib.Papers.DengLuChen.General
public import ExperimentLib.Papers.DengLuChen.Normal
public import ExperimentLib.Statistics.Sequential.LikelihoodRatio
public import ExperimentLib.Statistics.Sequential.NormalMartingale
public import ExperimentLib.Statistics.Sequential.NormalMixture
public import PaperLib.Statistics.Sequential.WaldIdentity
public import TauCeti.MeasureTheory.Measure.PiWithDensity
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

/-!
# Sequential normal data, and replications of a test

Deng, Lu & Chen (arXiv:1602.05549v1), Sections 3.1 and 5.

## Main definitions

* `xbar X n`: the mean of the first `n` observations.
* `obsFiltration`: the information in the first `n` observations.
* `normalModel μ`: independent `N(μ, 1)` observations on the sequence space `ℕ → ℝ`.
* `normalBF δ X`: the Bayes factor of equation (3) at each time `n`.
* `mixedLR π x`: the Bayes factor of independent `N(μ, 1)` observations `x` with a common mean
  drawn from the prior `π`, against `μ = 0`.

## Main results

* `isBayesFactor_normal`: `normalBF δ` is the Bayes factor of the whole path of the first `n`
  observations, not only of the sample mean.
* `replications_mul`: for a point alternative, the Bayes factor of independent replications is the
  product of their Bayes factors.
* `replications_composite_counterexample`: for a composite alternative it is not.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open ExperimentLib.Statistics.Sequential (IsIIDNormal)

namespace ExperimentLib
namespace DengLuChen

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The [mean of the first `n` observations](goal). -/
noncomputable def xbar (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := (∑ i ∈ Finset.range n, X i ω) / n

/-- The [information in the first `n` observations](goal). -/
abbrev obsFiltration (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) : Filtration ℕ mΩ :=
  ProbabilityTheory.prefixFiltration X hX

/-- The [Bayes factor of equation (3)](goal) after `n` observations,
`exp(n δ(2x̄_n − δ)/2)`. -/
noncomputable def normalBF (δ : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (n / 2 * δ * (2 * xbar X n ω - δ))

/-- `N(δ, 1)` has density `exp(δx − δ²/2)` with respect to `N(0, 1)`. The same computation is
private in PaperLib's `Statistics/Asymptotic/Contiguity/LeCamFirst.lean`, which this proof
follows. -/
theorem gaussianReal_eq_withDensity_std (δ : ℝ) :
    gaussianReal δ 1
      = (gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (Real.exp (δ * x - δ ^ 2 / 2)) := by
  rw [gaussianReal_of_var_ne_zero δ one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul volume (measurable_gaussianPDF 0 1) (by fun_prop)]
  refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
  congr 1
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **Equation (3) for the whole path.** If the observations are independent `N(0, 1)` under `H₀`
and independent `N(δ, 1)` under `H₁`, then `exp(n δ(2x̄_n − δ)/2)` is the Bayes factor of the first
`n` observations, for every `n`. -/
theorem isBayesFactor_normal {P₀ P₁ : Measure Ω} {X : ℕ → Ω → ℝ} {δ : ℝ}
    (h₀ : IsIIDNormal P₀ X 0 1) (h₁ : IsIIDNormal P₁ X δ 1) :
    IsBayesFactor (obsFiltration X h₀.meas) P₀ P₁ (normalBF δ X) := by
  have : IsProbabilityMeasure P₀ := h₀.indep.isProbabilityMeasure
  have : IsProbabilityMeasure P₁ := h₁.indep.isProbabilityMeasure
  have hz : Measurable fun x : ℝ => δ * x - δ ^ 2 / 2 := by fun_prop
  have hL := Statistics.Sequential.isLogLRProcess_walk h₀.meas h₀.indep h₁.indep hz fun n => by
    rw [h₀.law n, h₁.law n]
    exact gaussianReal_eq_withDensity_std δ
  have e : ∀ n ω, normalBF δ X n ω
      = Real.exp (Probability.StoppingRule.walk X (fun x => δ * x - δ ^ 2 / 2) n ω) := by
    intro n ω
    unfold normalBF xbar Probability.StoppingRule.walk
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
  refine ⟨fun n => ?_, fun n ω => (Real.exp_pos _).le, fun n A hA => ?_⟩
  · have hm := Probability.StoppingRule.measurable_pastSigma_sum X hz (le_refl n)
    have : normalBF δ X n
        = fun ω => Real.exp (∑ k ∈ Finset.range n, (δ * X k ω - δ ^ 2 / 2)) := funext (e n)
    rw [this]
    exact Real.measurable_exp.comp hm
  · simp only [e]
    exact hL n A hA

/-! ### The model on the sequence space -/

/-- [Independent `N(μ, 1)` observations](goal), realized as the coordinates of `ℕ → ℝ`. -/
noncomputable abbrev normalModel (μ : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => gaussianReal μ 1

theorem isIIDNormal_model (μ : ℝ) : IsIIDNormal (normalModel μ) (fun i (x : ℕ → ℝ) => x i) μ 1 where
  meas i := measurable_pi_apply i
  indep := iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  law i := by rw [Measure.infinitePi_map_eval]

/-! ### Independent replications of a test (Section 5) -/

/-- **Section 5, the product rule, for a point alternative.** In `m` independent replications,
replication `i` has law `ν i` under `H₀` and a fixed law with Bayes factor `L i` under `H₁`. Then
the Bayes factor of all the replications together is the product `∏ L i`. -/
theorem replications_mul {m : ℕ} {E : Fin m → Type*} [∀ i, MeasurableSpace (E i)]
    {ν ν' : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (ν' i)] {L : ∀ i, E i → ℝ} (hL : ∀ i, Measurable (L i))
    (hL0 : ∀ i x, 0 ≤ L i x)
    (hν : ∀ i, ν' i = (ν i).withDensity fun x => ENNReal.ofReal (L i x)) :
    Measure.pi ν' = (Measure.pi ν).withDensity fun x => ENNReal.ofReal (∏ i, L i (x i)) := by
  have hs : ∀ i, SigmaFinite ((ν i).withDensity fun x => ENNReal.ofReal (L i x)) := fun i => by
    rw [← hν i]; infer_instance
  rw [show ν' = fun i => (ν i).withDensity fun x => ENNReal.ofReal (L i x) from funext hν,
    TauCeti.pi_withDensity ν fun i => (hL i).ennreal_ofReal]
  congr 1
  funext x
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => hL0 i _]

/-- The [Bayes factor](goal) of independent `N(μ, 1)` observations `x 0, …, x (m − 1)` whose
common mean `μ` has prior `π` under `H₁`, against `μ = 0`: the likelihood ratio
`∏ᵢ exp(μ xᵢ − μ²/2)` averaged over the prior. -/
noncomputable def mixedLR (π : Measure ℝ) {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  ∫ μ, ∏ i, Real.exp (μ * x i - μ ^ 2 / 2) ∂π

/-- **Section 5, the product rule fails for a composite alternative.** With the prior
`μ ~ N(0, 1)` under `H₁` and one observation in each of two replications, both equal to `0`, each
replication has Bayes factor `1/√2`, so the product is `1/2`, but the Bayes factor of the two
together is `1/√3`. -/
theorem replications_composite_counterexample :
    mixedLR (gaussianReal 0 1) (fun _ : Fin 1 => 0) = 1 / √2 ∧
    mixedLR (gaussianReal 0 1) (fun _ : Fin 2 => 0) = 1 / √3 ∧
    mixedLR (gaussianReal 0 1) (fun _ : Fin 2 => 0)
      ≠ mixedLR (gaussianReal 0 1) (fun _ : Fin 1 => 0)
        * mixedLR (gaussianReal 0 1) (fun _ : Fin 1 => 0) := by
  have key : ∀ m : ℕ, 0 < m →
      mixedLR (gaussianReal 0 1) (fun _ : Fin m => 0) = 1 / √(1 + m) := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h := Statistics.Sequential.gauss_mixture_closed_form hm0 (η2 := 1) one_ne_zero 0
    have e : ∀ μ : ℝ, ∏ _i : Fin m, Real.exp (μ * 0 - μ ^ 2 / 2)
        = Real.exp (μ * 0 - μ ^ 2 * m / 2) := fun μ => by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_natCast_mul]
      congr 1
      ring
    unfold mixedLR
    simp only [e]
    rw [h]
    simp
  have h1 : mixedLR (gaussianReal 0 1) (fun _ : Fin 1 => 0) = 1 / √2 := by
    rw [key 1 one_pos]; norm_num
  have h2 : mixedLR (gaussianReal 0 1) (fun _ : Fin 2 => 0) = 1 / √3 := by
    rw [key 2 two_pos]; norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  intro h
  have h3 : √(3 : ℝ) = 2 := by
    have : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
    field_simp at h
    linarith
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [h3] at this
  norm_num at this

end DengLuChen
end ExperimentLib
