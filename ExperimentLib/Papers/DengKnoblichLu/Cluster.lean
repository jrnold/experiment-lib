/-
Cluster randomization, Deng, Knoblich & Lu (arXiv:1803.06336v4), Section 3.

* `clusterMean_eq_ratio`: the analysis-unit mean `∑ᵢⱼ Yᵢⱼ/∑ᵢ Nᵢ` is the ratio `S̄/N̄` of two
  randomization-unit means (the step before eq. (6)); `cluster_clt` (in `Asymptotic`) is eq. (6).
* `donner_eq`, `donner_sigma_zero`, `donner_tau_zero`: eq. (5) is `(σ² + m τ²)/(K m)`, with the
  two extreme cases of Section 3.2.
* `variance_cluster_mean`: eq. (5) from the covariance structure of equal-size clusters with a
  common within-cluster variance (`Cov(Yᵢⱼ, Yᵢ'ⱼ') = 1{i = i'}(τ² + 1{j = j'} σ²)`).
* `clusterVar_eq_of_const_size`: with equal sizes `Nᵢ = m`, eq. (6) is `σS²/(K m²)`, and with
  `σS² = m σ² + m² τ²` it is eq. (5).
* `weighted_eq_unweighted_iff`, `weighted_eq_unweighted_counterexample`: the size-weighted mean
  of cluster means equals their plain mean iff the sizes and means are uncorrelated across
  clusters, so the paper's "if and only if either there is no heterogeneity ... or all clusters
  have the same size" is false in the "only if" direction.
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace ExperimentLib
namespace DengKnoblichLu

/-- The analysis-unit mean `∑ᵢ ∑ⱼ Yᵢⱼ/∑ᵢ Nᵢ` equals `S̄/N̄`, a ratio of means of iid
randomization-unit quantities `Sᵢ = ∑ⱼ Yᵢⱼ` and `Nᵢ`. -/
theorem clusterMean_eq_ratio (K : ℕ) (N : ℕ → ℕ) (y : (i : ℕ) → Fin (N i) → ℝ) :
    (∑ i ∈ range K, ∑ j, y i j) / (∑ i ∈ range K, (N i : ℝ)) =
      ((∑ i ∈ range K, ∑ j, y i j) / K) / ((∑ i ∈ range K, (N i : ℝ)) / K) := by
  rcases Nat.eq_zero_or_pos K with h0 | hK
  · simp [h0]
  · have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    rw [div_div_div_cancel_right₀ this]

/-- Eq. (5): `(σ² + τ²)/(K m) · (1 + (m − 1) ρ) = (σ² + m τ²)/(K m)` with
`ρ = τ²/(σ² + τ²)`. -/
theorem donner_eq (σ2 τ2 K m : ℝ) (h : σ2 + τ2 ≠ 0) :
    (σ2 + τ2) / (K * m) * (1 + (m - 1) * (τ2 / (σ2 + τ2))) = (σ2 + m * τ2) / (K * m) := by
  rw [div_mul_eq_mul_div]
  congr 1
  field_simp
  ring

/-- Eq. (5), first extreme case: `σ = 0` gives `ρ = 1` and `Var Ȳ = τ²/K`. -/
theorem donner_sigma_zero (τ2 K m : ℝ) (hτ : τ2 ≠ 0) (hm : m ≠ 0) :
    τ2 / (τ2 + 0) = 1 ∧
      (0 + τ2) / (K * m) * (1 + (m - 1) * (τ2 / (0 + τ2))) = τ2 / K := by
  refine ⟨by simp [hτ], ?_⟩
  rw [donner_eq 0 τ2 K m (by simpa using hτ)]
  field_simp
  ring

/-- Eq. (5), second extreme case: `τ = 0` gives `ρ = 0` and `Var Ȳ = σ²/(K m)`. -/
theorem donner_tau_zero (σ2 K m : ℝ) (_hσ : σ2 ≠ 0) :
    (σ2 + 0) / (K * m) * (1 + (m - 1) * (0 / (σ2 + 0))) = σ2 / (K * m) := by
  simp

/-- Eq. (6) with equal cluster sizes `Nᵢ = m` (so `σN² = σSN = 0`) is `σS²/(K m²)`; with
`σS² = m σ² + m² τ²` this is eq. (5). -/
theorem clusterVar_eq_of_const_size (σS2 μS K m σ2 τ2 : ℝ) (hm : m ≠ 0)
    (hS : σS2 = m * σ2 + m ^ 2 * τ2) :
    1 / (K * m ^ 2) * (σS2 - 2 * (μS / m) * 0 + (μS / m) ^ 2 * 0) =
      (σ2 + m * τ2) / (K * m) := by
  rw [hS]
  field_simp
  ring

section Variance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Eq. (5) from the covariance structure.** For `K` clusters of `m` units with
`Cov(Yᵢⱼ, Yᵢ'ⱼ') = 1{i = i'} (τ² + 1{j = j'} σ²)`, the covariance implied by the paper's model
(within-cluster iid with common variance `σ²`, iid clusters with `Var μᵢ = τ²`),
`Var Ȳ = (σ² + m τ²)/(K m)`. -/
theorem variance_cluster_mean (K m : ℕ) (Y : Fin K → Fin m → Ω → ℝ)
    (hY : ∀ i j, MemLp (Y i j) 2 P) (σ2 τ2 : ℝ)
    (hcov : ∀ i j i' j', cov[Y i j, Y i' j'; P] =
      if i = i' then τ2 + (if j = j' then σ2 else 0) else 0) :
    Var[fun ω => (∑ i, ∑ j, Y i j ω) / (K * m); P] = (σ2 + m * τ2) / (K * m) := by
  have hA : ∀ i, MemLp (fun ω => ∑ j, Y i j ω) 2 P := fun i => memLp_finsetSum _ fun j _ => hY i j
  have hsum : MemLp (fun ω => ∑ i, ∑ j, Y i j ω) 2 P := memLp_finsetSum _ fun i _ => hA i
  have hmeas : AEMeasurable (fun ω => (∑ i, ∑ j, Y i j ω) / (K * m)) P :=
    (hsum.aestronglyMeasurable.aemeasurable).div_const _
  rw [← covariance_self hmeas, covariance_fun_div_left, covariance_fun_div_right,
    covariance_fun_sum_fun_sum hA hA]
  have hinner : ∀ i i', cov[fun ω => ∑ j, Y i j ω, fun ω => ∑ j, Y i' j ω; P] =
      if i = i' then (m : ℝ) * (m * τ2 + σ2) else 0 := by
    intro i i'
    rw [covariance_fun_sum_fun_sum (hY i) (hY i')]
    simp only [hcov]
    split_ifs with h
    · simp [Finset.sum_add_distrib, Finset.sum_ite_eq]
      ring
    · simp
  simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos K with h0 | hK
  · simp [h0]
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · simp [h0]
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

end Variance

/-- **The mixed-effect target.** The size-weighted mean of cluster means `∑ Nᵢ μᵢ/∑ Nᵢ` equals the
plain mean `∑ μᵢ/K` iff `∑ᵢ (Nᵢ − N̄)(μᵢ − μ̄) = 0`. -/
theorem weighted_eq_unweighted_iff (K : ℕ) (hK : 0 < K) (N μ : Fin K → ℝ)
    (hN : ∑ i, N i ≠ 0) :
    (∑ i, N i * μ i) / (∑ i, N i) = (∑ i, μ i) / K ↔
      ∑ i, (N i - (∑ i, N i) / K) * (μ i - (∑ i, μ i) / K) = 0 := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have key : ∑ i, (N i - (∑ i, N i) / K) * (μ i - (∑ i, μ i) / K) =
      ∑ i, N i * μ i - (∑ i, N i) * (∑ i, μ i) / K := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [key, div_eq_div_iff hN hK', sub_eq_zero]
  constructor
  · intro h; field_simp; linarith
  · intro h; field_simp at h; linarith

/-- **Counterexample to the "only if".** Sizes `(1, 2, 3)` and cluster means `(0, 1, 0)` are
heterogeneous and unequal, yet the weighted and plain means are both `1/3`. -/
theorem weighted_eq_unweighted_counterexample :
    let N : Fin 3 → ℝ := ![1, 2, 3]
    let μ : Fin 3 → ℝ := ![0, 1, 0]
    (∑ i, N i * μ i) / (∑ i, N i) = (∑ i, μ i) / 3 ∧ N 0 ≠ N 1 ∧ μ 0 ≠ μ 1 := by
  simp [Fin.sum_univ_three]
  norm_num

end DengKnoblichLu
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.DengKnoblichLu

@[deprecated (since := "2026-12-13")] alias eq6_const_size := clusterVar_eq_of_const_size

end ExperimentLib.DengKnoblichLu
