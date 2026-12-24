/-
Donner's variance formula, eq. (5) of Deng, Knoblich & Lu (arXiv:1803.06336v4), from the
two-level model of Section 3.1.

`𝒢` is the information in the cluster parameters. Given `𝒢`, the observations are conditionally
independent, `Yᵢⱼ` has conditional mean `μᵢ` and conditional variance `σ²`, and the cluster means
`μᵢ` are independent with variance `τ²`. The laws of total variance and covariance give
`Cov(Yᵢⱼ, Yᵢ'ⱼ') = 1{i = i'}(τ² + 1{j = j'} σ²)` (`covariance_two_level`), and
`variance_cluster_mean` then gives eq. (5) (`donner_two_level`).
-/
module

public import ExperimentLib.Papers.DengKnoblichLu.Cluster
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Independence.Conditional
public import PaperLib.Probability.Independence.ConditionalFactorization

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace ExperimentLib
namespace DengKnoblichLu

variable {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **The covariances of the two-level model** (Section 3.1 with equal cluster sizes and a common
within-cluster variance): `Cov(Yᵢⱼ, Yᵢ'ⱼ') = 1{i = i'}(τ² + 1{j = j'} σ²)`. -/
theorem covariance_two_level (h𝒢 : 𝒢 ≤ mΩ) {K m : ℕ} {Y : Fin K → Fin m → Ω → ℝ}
    {μc : Fin K → Ω → ℝ} {σ2 τ2 : ℝ}
    (hYm : ∀ i j, Measurable (Y i j)) (hY : ∀ i j, MemLp (Y i j) 2 P)
    (hmean : ∀ i j, P[Y i j | 𝒢] =ᵐ[P] μc i)
    (hvar : ∀ i j, Var[Y i j; P | 𝒢] =ᵐ[P] fun _ => σ2)
    (hcond : ∀ i j i' j', (i, j) ≠ (i', j') → CondIndepFun 𝒢 h𝒢 (Y i j) (Y i' j') P)
    (hind : Pairwise fun i i' => IndepFun (μc i) (μc i') P)
    (hτ : ∀ i, Var[μc i; P] = τ2) (i : Fin K) (j : Fin m) (i' : Fin K) (j' : Fin m) :
    cov[Y i j, Y i' j'; P] = if i = i' then τ2 + (if j = j' then σ2 else 0) else 0 := by
  have hμ : ∀ i, Fin m → MemLp (μc i) 2 P := fun i j =>
    (memLp_congr_ae (hmean i j)).mp ((hY i j).condExp one_le_two)
  have htot := integral_condCov_add_covariance_condExp h𝒢 (hY i j) (hY i' j')
  have hcμ : cov[P[Y i j | 𝒢], P[Y i' j' | 𝒢]; P] = cov[μc i, μc i'; P] := by
    unfold covariance
    rw [integral_congr_ae (hmean i j), integral_congr_ae (hmean i' j')]
    refine integral_congr_ae ?_
    filter_upwards [hmean i j, hmean i' j'] with ω h1 h2
    rw [h1, h2]
  rw [hcμ] at htot
  by_cases h : (i, j) = (i', j')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [condCov_self, integral_congr_ae (hvar i j), covariance_self (hμ i j).aemeasurable,
      hτ] at htot
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at htot
    simp only [ite_true]
    linarith
  · rw [integral_congr_ae ((hcond i j i' j' h).condCov_ae_eq_zero (hYm i j) (hYm i' j')
      (hY i j) (hY i' j'))] at htot
    simp only [Pi.zero_apply, integral_zero, zero_add] at htot
    rw [← htot]
    by_cases hi : i = i'
    · subst hi
      have hj : j ≠ j' := fun hj => h (by rw [hj])
      rw [covariance_self (hμ i j).aemeasurable, hτ]
      simp [hj]
    · simp only [hi, ite_false]
      exact (hind hi).covariance_eq_zero (hμ i j) (hμ i' j')

/-- **Eq. (5), Donner's formula, from the two-level model**: with `K` clusters of `m` units,
`Var Ȳ = (σ² + τ²)/(K m) · (1 + (m − 1) ρ)`, `ρ = τ²/(σ² + τ²)`. Within clusters only pairwise
conditional independence, a common conditional mean and the conditional variance `σ²` are used;
across clusters, pairwise independent means with variance `τ²`. -/
theorem donner_two_level (h𝒢 : 𝒢 ≤ mΩ) {K m : ℕ} {Y : Fin K → Fin m → Ω → ℝ}
    {μc : Fin K → Ω → ℝ} {σ2 τ2 : ℝ}
    (hYm : ∀ i j, Measurable (Y i j)) (hY : ∀ i j, MemLp (Y i j) 2 P)
    (hmean : ∀ i j, P[Y i j | 𝒢] =ᵐ[P] μc i)
    (hvar : ∀ i j, Var[Y i j; P | 𝒢] =ᵐ[P] fun _ => σ2)
    (hcond : ∀ i j i' j', (i, j) ≠ (i', j') → CondIndepFun 𝒢 h𝒢 (Y i j) (Y i' j') P)
    (hind : Pairwise fun i i' => IndepFun (μc i) (μc i') P)
    (hτ : ∀ i, Var[μc i; P] = τ2) (h0 : σ2 + τ2 ≠ 0) :
    Var[fun ω => (∑ i, ∑ j, Y i j ω) / (K * m); P] =
      (σ2 + τ2) / (K * m) * (1 + (m - 1) * (τ2 / (σ2 + τ2))) := by
  rw [donner_eq σ2 τ2 K m h0]
  exact variance_cluster_mean K m Y hY σ2 τ2
    (covariance_two_level h𝒢 hYm hY hmean hvar hcond hind hτ)

end DengKnoblichLu
end ExperimentLib
