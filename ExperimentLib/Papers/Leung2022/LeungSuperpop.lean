/-
M13f: Theorem SA of Leung (2022), Section 7: the bias term of the variance estimator vanishes.

Theorem 4 says `σ̂² − Rₙ` estimates `σₙ²`, with the bias term

  `Rₙ = (m/n²) ∑ᵢ∑ⱼ Aᵢⱼ (Z̃ᵢ − Z̃̄)(Z̃ⱼ − Z̃̄)`,   `Z̃ᵢ = E[Zᵢ | potential outcomes]`

(`biasR`). In Section 7 the potential outcomes are random, and Theorem SA shows `Rₙ = o_p(1)`
by applying Jenish's (2016) spatial-HAC theorem to `Z̃` under α-mixing. Here the dependence
of `Z̃` is of **finite range** `h`: pairs `(Z̃ᵢ, Z̃ⱼ)` and `(Z̃ₖ, Z̃ₗ)` are independent once all
four cross distances exceed `h` (α-mixing with `α̂(r) = 0` for `r > h`, restricted to sets of
size two, which is all the proof needs). Then a direct second-moment bound replaces the HAC
theory.

* `sum_centered_eq`: `Rₙ` is the quadratic form `∑ᵢ∑ⱼ wᵢⱼ XᵢXⱼ` in `Xᵢ = Z̃ᵢ − ν` with
  centered weights `w = centW A`; the sample-mean centering of Theorem 4 is exact, so no
  `E[Z̃̄]` vs `Z̃̄` gap remains.
* `integral_quadForm_sq_le`: `E[(∑ wᵢⱼXᵢXⱼ)²] ≤ ∑ |w||w| β + (∑ |w| γ)²` whenever the
  fourth-order covariances are bounded by `β` and the second moments by `γ`.
* `abs_cov4_le_of_indep`, `abs_m2_le_of_indep`: finite-range dependence gives
  `β = 2B⁴ · 1[some cross pair is near]`, `γ = B² · 1[near]`.
* `sum_quad_le`: the near-quadruple count `≤ 4 n a² Δ` (row/column sums `≤ a`, `Δ` near
  neighbors).
* `integral_biasR_sq_le_of_indep`: `E[Rₙ²] ≤ (2W₄Y)⁴ (128 c² Δ/n + ((m + 3c) Δ/n)²)` when the rows
  of `A` sum to at most `c n/m`.
* `tendsto_prob_biasR_of_separated`: `Rₙ → 0` in probability whenever `mₙ/n → 0`, for units on a
  separated set in the plane with finite dependence range `h` (`Δ ≤ (2h/ρ₀ + 1)²`).
* `integral_hac_eq_of_cover`, `var_hac_le`: the paper's parts (a) and (b) for the `ν`-centered
  statistic: `E σ̃̂² = Var(n^{-1/2} ∑ Z̃ᵢ)` exactly once `A ⊇` the dependence graph, and
  `Var σ̃̂² ≤ 8B⁴ c² Δ n/m²`, which is `O(n/m²)`, sharper than the paper's `O(n²/m³)`.
-/
module

public import ExperimentLib.Papers.Leung2022.LeungVarEst
public import ExperimentLib.Papers.Leung2022.LeungGrid
public import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import PaperLib.Statistics.TimeSeries.MixingCovariance

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory Filter Topology
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Leung

/-! ### The bias term is a quadratic form in the centered conditional means -/

section Algebra

variable {U : Type*} [Fintype U]

/-- The [centered kernel weights](goal)
`wᵢⱼ = Aᵢⱼ − (∑ₖ Aᵢₖ)/n − (∑ₖ Aₖⱼ)/n + (∑ₖ∑ₗ Aₖₗ)/n²` for [a kernel `A`](hyp:A). -/
noncomputable def centW (A : U → U → ℝ) (i j : U) : ℝ :=
  A i j - (∑ k, A i k) / (Fintype.card U : ℝ) - (∑ k, A k j) / (Fintype.card U : ℝ)
    + (∑ k, ∑ l, A k l) / (Fintype.card U : ℝ) ^ 2

/-- **Sample-mean centering is a quadratic form.** For [any kernel `A`](hyp:A),
[values `a`](hyp:a) and [any centre `ν`](hyp:ν),
`∑ᵢ∑ⱼ Aᵢⱼ (aᵢ − ā)(aⱼ − ā) = ∑ᵢ∑ⱼ wᵢⱼ (aᵢ − ν)(aⱼ − ν)` with `w = centW A`. -/
theorem sum_centered_eq (A : U → U → ℝ) (a : U → ℝ) (ν : ℝ) (hN : 0 < Fintype.card U) :
    ∑ i, ∑ j, A i j * ((a i - 1 / (Fintype.card U : ℝ) * ∑ k, a k)
        * (a j - 1 / (Fintype.card U : ℝ) * ∑ k, a k))
      = ∑ i, ∑ j, centW A i j * ((a i - ν) * (a j - ν)) := by
  set N : ℝ := (Fintype.card U : ℝ)
  have hN0 : N ≠ 0 := by simp only [N]; exact_mod_cast hN.ne'
  set x : U → ℝ := fun i => a i - ν
  set s := ∑ k, x k
  have hsa : ∑ k, a k = s + N * ν := by
    simp only [s, x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      N]; ring
  have ha : ∀ i, a i - 1 / N * ∑ k, a k = x i - s / N := by
    intro i; rw [hsa]; simp only [x]; field_simp; ring
  have hx : ∀ i, a i - ν = x i := fun i => rfl
  simp only [ha, hx]
  set t := s / N
  set r : U → ℝ := fun i => ∑ k, A i k
  set c : U → ℝ := fun j => ∑ k, A k j
  set T := ∑ k, ∑ l, A k l
  have L : ∑ i, ∑ j, A i j * ((x i - t) * (x j - t))
      = ∑ i, ∑ j, A i j * (x i * x j) - t * ∑ i, ∑ j, A i j * x i
        - t * ∑ i, ∑ j, A i j * x j + t ^ 2 * ∑ i, ∑ j, A i j := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have R : ∑ i, ∑ j, centW A i j * (x i * x j)
      = ∑ i, ∑ j, A i j * (x i * x j) - 1 / N * ∑ i, ∑ j, r i * x i * x j
        - 1 / N * ∑ i, ∑ j, c j * x i * x j + T / N ^ 2 * ∑ i, ∑ j, x i * x j := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [centW, r, c, T, N]; ring
  have P1 : ∑ i, ∑ j, A i j * x i = ∑ i, r i * x i := by
    simp only [r, Finset.sum_mul]
  have P2 : ∑ i, ∑ j, r i * x i * x j = (∑ i, r i * x i) * s := by
    simp only [s]; rw [Finset.sum_mul_sum]
  have P3 : ∑ i, ∑ j, A i j * x j = ∑ j, c j * x j := by
    rw [Finset.sum_comm]; simp only [c, Finset.sum_mul]
  have P4 : ∑ i, ∑ j, c j * x i * x j = s * ∑ j, c j * x j := by
    simp only [s]; rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have P5 : ∑ i, ∑ j, x i * x j = s ^ 2 := by
    simp only [s]; rw [sq, Finset.sum_mul_sum]
  rw [L, R, P1, P2, P3, P4, P5]
  simp only [t]
  field_simp
  ring

omit [Fintype U] in
lemma sum_nonneg_of_nonneg' {s : Finset U} {f : U → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i :=
  Finset.sum_nonneg fun i _ => h i

/-- The centered weights are bounded by `Aᵢⱼ + 3Δ/n` when [`A ≥ 0`](hyp:hA0) has
[row](hyp:hrow) and [column](hyp:hcol) sums at most `Δ`. -/
lemma abs_centW_le (A : U → U → ℝ) (hA0 : ∀ i j, 0 ≤ A i j) (Δ : ℝ)
    (hrow : ∀ i, ∑ j, A i j ≤ Δ) (hcol : ∀ j, ∑ i, A i j ≤ Δ) (hN : 0 < Fintype.card U)
    (i j : U) : |centW A i j| ≤ A i j + 3 * Δ / (Fintype.card U : ℝ) := by
  set N : ℝ := (Fintype.card U : ℝ)
  have hN0 : 0 < N := by simp only [N]; exact_mod_cast hN
  have hr0 : 0 ≤ ∑ k, A i k := sum_nonneg_of_nonneg' fun k => hA0 i k
  have hc0 : 0 ≤ ∑ k, A k j := sum_nonneg_of_nonneg' fun k => hA0 k j
  have hT0 : 0 ≤ ∑ k, ∑ l, A k l := sum_nonneg_of_nonneg' fun k => sum_nonneg_of_nonneg' fun l =>
    hA0 k l
  have hT : ∑ k, ∑ l, A k l ≤ N * Δ := by
    calc ∑ k, ∑ l, A k l ≤ ∑ _k : U, Δ := Finset.sum_le_sum fun k _ => hrow k
      _ = N * Δ := by simp [N]
  have h1 : (∑ k, ∑ l, A k l) / N ^ 2 ≤ Δ / N := by
    rw [div_le_div_iff₀ (by positivity) hN0]; nlinarith
  unfold centW
  have := abs_add_le (A i j - (∑ k, A i k) / N - (∑ k, A k j) / N) ((∑ k, ∑ l, A k l) / N ^ 2)
  have := abs_sub (A i j - (∑ k, A i k) / N) ((∑ k, A k j) / N)
  have := abs_sub (A i j) ((∑ k, A i k) / N)
  rw [abs_of_nonneg (hA0 i j)] at this
  have e1 : |(∑ k, A i k) / N| ≤ Δ / N := by
    rw [abs_of_nonneg (by positivity)]; exact div_le_div_of_nonneg_right (hrow i) hN0.le
  have e2 : |(∑ k, A k j) / N| ≤ Δ / N := by
    rw [abs_of_nonneg (by positivity)]; exact div_le_div_of_nonneg_right (hcol j) hN0.le
  have e3 : |(∑ k, ∑ l, A k l) / N ^ 2| ≤ Δ / N := by rw [abs_of_nonneg (by positivity)]; exact h1
  have : 3 * Δ / N = Δ / N + Δ / N + Δ / N := by ring
  linarith

end Algebra

/-! ### Second moment of a quadratic form -/

section Moments

variable {U : Type*} [Fintype U] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P]

/-- The [quadratic form](goal) `∑ᵢ∑ⱼ wᵢⱼ XᵢXⱼ` of [weights `w`](hyp:w) and
[random variables `X`](hyp:X). -/
noncomputable def quadForm (w : U → U → ℝ) (X : U → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, ∑ j, w i j * (X i ω * X j ω)

omit [IsProbabilityMeasure P] in
lemma integrable_of_abs_le' [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]; exact h ω)

lemma abs_integral_le_of_abs_le {f : Ω → ℝ} (C : ℝ) (h : ∀ ω, |f ω| ≤ C) :
    |∫ ω, f ω ∂P| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := P) (C := C) (f := f)
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h ω)
  simpa [Real.norm_eq_abs] using this

variable (X : U → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (B : ℝ) (hB0 : 0 ≤ B)
  (hB : ∀ i ω, |X i ω| ≤ B)

omit [Fintype U] [MeasurableSpace Ω] in
include hB0 hB in
lemma abs_mul2_le (i j : U) (ω : Ω) : |X i ω * X j ω| ≤ B ^ 2 := by
  rw [abs_mul, sq]; exact mul_le_mul (hB i ω) (hB j ω) (abs_nonneg _) hB0

omit [Fintype U] [MeasurableSpace Ω] in
include hB0 hB in
lemma abs_mul4_le (i j k l : U) (ω : Ω) : |X i ω * X j ω * (X k ω * X l ω)| ≤ B ^ 4 := by
  rw [abs_mul, show B ^ 4 = B ^ 2 * B ^ 2 by ring]
  exact mul_le_mul (abs_mul2_le X B hB0 hB i j ω) (abs_mul2_le X B hB0 hB k l ω) (abs_nonneg _)
    (by positivity)

omit [Fintype U] in
include hX hB0 hB in
lemma integrable_mul2 (i j : U) : Integrable (fun ω => X i ω * X j ω) P :=
  integrable_of_abs_le' P ((hX i).mul (hX j)) _ (abs_mul2_le X B hB0 hB i j)

omit [Fintype U] in
include hX hB0 hB in
lemma integrable_mul4 (i j k l : U) :
    Integrable (fun ω => X i ω * X j ω * (X k ω * X l ω)) P :=
  integrable_of_abs_le' P (((hX i).mul (hX j)).mul ((hX k).mul (hX l))) _
    (abs_mul4_le X B hB0 hB i j k l)

include hX hB0 hB in
lemma integral_quadForm (w : U → U → ℝ) :
    ∫ ω, quadForm w X ω ∂P = ∑ i, ∑ j, w i j * ∫ ω, X i ω * X j ω ∂P := by
  unfold quadForm
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_mul2 P X hX B hB0 hB i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (integrable_mul2 P X hX B hB0 hB i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

include hX hB0 hB in
lemma integral_quadForm_sq (w : U → U → ℝ) :
    ∫ ω, quadForm w X ω ^ 2 ∂P = ∑ i, ∑ j, ∑ k, ∑ l,
      w i j * w k l * ∫ ω, X i ω * X j ω * (X k ω * X l ω) ∂P := by
  have hpt : ∀ ω, quadForm w X ω ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l,
      w i j * w k l * (X i ω * X j ω * (X k ω * X l ω)) := by
    intro ω
    simp only [quadForm, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [hpt]
  have hI := integrable_mul4 P X hX B hB0 hB
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      (hI i j k l).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => (hI i j k l).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (hI i j k l).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (hI i j k l).const_mul _]
  exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _

lemma integral_sub_sq {f : Ω → ℝ} (hf : Integrable f P) (hf2 : Integrable (fun ω => f ω ^ 2) P) :
    ∫ ω, (f ω - ∫ ω', f ω' ∂P) ^ 2 ∂P = ∫ ω, f ω ^ 2 ∂P - (∫ ω, f ω ∂P) ^ 2 := by
  set c := ∫ ω', f ω' ∂P
  have hpt : ∀ ω, (f ω - c) ^ 2 = f ω ^ 2 - 2 * c * f ω + c ^ 2 := fun ω => by ring
  simp only [hpt]
  have h1 : Integrable (fun ω => f ω ^ 2 - 2 * c * f ω) P := hf2.sub (hf.const_mul _)
  rw [integral_add h1 (integrable_const _), integral_sub hf2 (hf.const_mul _),
    integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  ring

include hX hB0 hB in
lemma integrable_quadForm (w : U → U → ℝ) : Integrable (quadForm w X) P :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_mul2 P X hX B hB0 hB i j).const_mul _

include hX hB0 hB in
lemma integrable_quadForm_sq (w : U → U → ℝ) :
    Integrable (fun ω => quadForm w X ω ^ 2) P := by
  have hm : Measurable (quadForm w X) := by
    unfold quadForm
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      ((hX i).mul (hX j)).const_mul _
  refine integrable_of_abs_le' P (hm.pow_const 2)
    ((∑ i, ∑ j, |w i j| * B ^ 2) ^ 2) fun ω => ?_
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  unfold quadForm
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_mul2_le X B hB0 hB i j ω) (abs_nonneg _)

include hX hB0 hB in
/-- **Variance of a quadratic form.** If [the fourth-order covariances are bounded by
`β`](hyp:h4), then `Var(∑ wᵢⱼ XᵢXⱼ) ≤ ∑ᵢⱼₖₗ |wᵢⱼ||wₖₗ| βᵢⱼₖₗ`. -/
theorem var_quadForm_le (w : U → U → ℝ) (β : U → U → U → U → ℝ)
    (h4 : ∀ i j k l, |∫ ω, X i ω * X j ω * (X k ω * X l ω) ∂P
        - (∫ ω, X i ω * X j ω ∂P) * ∫ ω, X k ω * X l ω ∂P| ≤ β i j k l) :
    ∫ ω, (quadForm w X ω - ∫ ω', quadForm w X ω' ∂P) ^ 2 ∂P
      ≤ ∑ i, ∑ j, ∑ k, ∑ l, |w i j| * |w k l| * β i j k l := by
  rw [integral_sub_sq P (integrable_quadForm P X hX B hB0 hB w)
    (integrable_quadForm_sq P X hX B hB0 hB w),
    integral_quadForm_sq P X hX B hB0 hB, integral_quadForm P X hX B hB0 hB]
  have hsq : (∑ i, ∑ j, w i j * ∫ ω, X i ω * X j ω ∂P) ^ 2
      = ∑ i, ∑ j, ∑ k, ∑ l, w i j * w k l *
        ((∫ ω, X i ω * X j ω ∂P) * ∫ ω, X k ω * X l ω ∂P) := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hsq, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h4 i j k l) (by positivity)

include hX hB0 hB in
/-- **Second moment of a quadratic form.** If [fourth-order covariances are bounded by
`β`](hyp:h4) and [second moments by `γ`](hyp:h2), then
`E[(∑ wᵢⱼ XᵢXⱼ)²] ≤ ∑ᵢⱼₖₗ |wᵢⱼ||wₖₗ| βᵢⱼₖₗ + (∑ᵢⱼ |wᵢⱼ| γᵢⱼ)²`. -/
theorem integral_quadForm_sq_le (w : U → U → ℝ) (β : U → U → U → U → ℝ) (γ : U → U → ℝ)
    (h4 : ∀ i j k l, |∫ ω, X i ω * X j ω * (X k ω * X l ω) ∂P
        - (∫ ω, X i ω * X j ω ∂P) * ∫ ω, X k ω * X l ω ∂P| ≤ β i j k l)
    (h2 : ∀ i j, |∫ ω, X i ω * X j ω ∂P| ≤ γ i j) :
    ∫ ω, quadForm w X ω ^ 2 ∂P
      ≤ ∑ i, ∑ j, ∑ k, ∑ l, |w i j| * |w k l| * β i j k l + (∑ i, ∑ j, |w i j| * γ i j) ^ 2 := by
  have hV := var_quadForm_le P X hX B hB0 hB w β h4
  rw [integral_sub_sq P (integrable_quadForm P X hX B hB0 hB w)
    (integrable_quadForm_sq P X hX B hB0 hB w)] at hV
  have hE : |∫ ω, quadForm w X ω ∂P| ≤ ∑ i, ∑ j, |w i j| * γ i j := by
    rw [integral_quadForm P X hX B hB0 hB]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h2 i j) (abs_nonneg _)
  have : (∫ ω, quadForm w X ω ∂P) ^ 2 ≤ (∑ i, ∑ j, |w i j| * γ i j) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hE 2
  linarith

end Moments

/-! ### Finite-range dependence -/

section FiniteRange

variable {U : Type*} [Fintype U] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P]
  (X : U → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (B : ℝ) (hB0 : 0 ≤ B)
  (hB : ∀ i ω, |X i ω| ≤ B) (near : U → U → Prop) [DecidableRel near]
  (hind : ∀ i j k l, ¬(near i k ∨ near i l ∨ near j k ∨ near j l) →
    IndepFun (fun ω => (X i ω, X j ω)) (fun ω => (X k ω, X l ω)) P)

omit [Fintype U] in
include hX hB0 hB hind in
/-- **Fourth-order covariances under finite-range dependence.** If [pairs with no near
cross pair are independent](hyp:hind), then
`|E[XᵢXⱼXₖXₗ] − E[XᵢXⱼ] E[XₖXₗ]| ≤ 2B⁴ · 1[some cross pair is near]`. -/
lemma abs_cov4_le_of_indep (i j k l : U) :
    |∫ ω, X i ω * X j ω * (X k ω * X l ω) ∂P
        - (∫ ω, X i ω * X j ω ∂P) * ∫ ω, X k ω * X l ω ∂P|
      ≤ if near i k ∨ near i l ∨ near j k ∨ near j l then 2 * B ^ 4 else 0 := by
  split_ifs with h
  · have e4 := abs_integral_le_of_abs_le P _ (abs_mul4_le X B hB0 hB i j k l)
    have e2 := abs_integral_le_of_abs_le P _ (abs_mul2_le X B hB0 hB i j)
    have e2' := abs_integral_le_of_abs_le P _ (abs_mul2_le X B hB0 hB k l)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have : |∫ ω, X i ω * X j ω ∂P| * |∫ ω, X k ω * X l ω ∂P| ≤ B ^ 2 * B ^ 2 :=
      mul_le_mul e2 e2' (abs_nonneg _) (by positivity)
    nlinarith
  · have hm : Measurable fun q : ℝ × ℝ => q.1 * q.2 := measurable_fst.mul measurable_snd
    have hI := (hind i j k l h).comp hm hm
    have := hI.integral_fun_mul_eq_mul_integral
      (((hX i).mul (hX j)).aestronglyMeasurable) (((hX k).mul (hX l)).aestronglyMeasurable)
    simp only [Function.comp_apply] at this
    rw [this]; simp

omit [Fintype U] [IsProbabilityMeasure P] [DecidableRel near] in
include hX hind in
/-- **Second moments under finite-range dependence.** If [the `Xᵢ` have mean zero](hyp:hmean)
and [far pairs are independent](hyp:hind), then `E[XᵢXⱼ] = 0` unless `i` and `j` are near. -/
lemma integral_mul2_eq_zero_of_indep (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (i j : U)
    (h : ¬ near i j) : ∫ ω, X i ω * X j ω ∂P = 0 := by
  have hI := (hind i i j j (by tauto)).comp measurable_fst measurable_fst
  have := hI.integral_fun_mul_eq_mul_integral (hX i).aestronglyMeasurable
    (hX j).aestronglyMeasurable
  simp only [Function.comp_apply] at this
  rw [this, hmean i, zero_mul]

omit [Fintype U] in
include hX hB0 hB hind in
lemma abs_m2_le_of_indep (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (i j : U) :
    |∫ ω, X i ω * X j ω ∂P| ≤ if near i j then B ^ 2 else 0 := by
  split_ifs with h
  · exact abs_integral_le_of_abs_le P _ (abs_mul2_le X B hB0 hB i j)
  · rw [integral_mul2_eq_zero_of_indep P X hX near hind hmean i j h, abs_zero]

include hX hB0 hB hind in
/-- **The kernel recovers the long-run variance.** If [the `Xᵢ` have mean zero](hyp:hmean) and
[the kernel is `1` on every near pair](hyp:hA), then `E[∑ᵢ∑ⱼ Aᵢⱼ XᵢXⱼ] = E[(∑ᵢ Xᵢ)²]`. -/
lemma integral_quadForm_cover (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (A : U → U → ℝ)
    (hA : ∀ i j, near i j → A i j = 1) :
    ∫ ω, quadForm A X ω ∂P = ∫ ω, (∑ i, X i ω) ^ 2 ∂P := by
  have hsq : ∀ ω, (∑ i, X i ω) ^ 2 = quadForm (fun _ _ => 1) X ω := fun ω => by
    simp only [quadForm, one_mul, sq, Finset.sum_mul_sum]
  simp only [hsq]
  rw [integral_quadForm P X hX B hB0 hB, integral_quadForm P X hX B hB0 hB]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : near i j
  · rw [hA i j h]
  · rw [integral_mul2_eq_zero_of_indep P X hX near hind hmean i j h]; simp

end FiniteRange

/-! ### Counting near quadruples -/

section Counting

variable {U : Type*} [Fintype U] (near : U → U → Prop) [DecidableRel near]

lemma sum_near_le (u : U → U → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hrow : ∀ i, ∑ j, u i j ≤ a) (hcol : ∀ j, ∑ i, u i j ≤ a) (Δ : ℝ)
    (hdeg : ∀ i, ((Finset.univ.filter (near i)).card : ℝ) ≤ Δ) (x : U) :
    ∑ k, ∑ l, u k l * (if near x k then 1 else 0) ≤ a * Δ
      ∧ ∑ k, ∑ l, u k l * (if near x l then 1 else 0) ≤ a * Δ := by
  have hcount : ∑ k, (if near x k then (1 : ℝ) else 0) ≤ Δ := by
    rw [Finset.sum_boole]; exact hdeg x
  constructor
  · calc ∑ k, ∑ l, u k l * (if near x k then 1 else 0)
          = ∑ k, (if near x k then 1 else 0) * ∑ l, u k l := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ ∑ k, (if near x k then (1 : ℝ) else 0) * a := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hrow k) (by split_ifs <;> norm_num)
      _ = (∑ k, (if near x k then (1 : ℝ) else 0)) * a := by rw [Finset.sum_mul]
      _ ≤ Δ * a := mul_le_mul_of_nonneg_right hcount ha
      _ = a * Δ := mul_comm _ _
  · rw [Finset.sum_comm]
    calc ∑ l, ∑ k, u k l * (if near x l then 1 else 0)
          = ∑ l, (if near x l then 1 else 0) * ∑ k, u k l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ l, (if near x l then (1 : ℝ) else 0) * a := Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_left (hcol l) (by split_ifs <;> norm_num)
      _ = (∑ l, (if near x l then (1 : ℝ) else 0)) * a := by rw [Finset.sum_mul]
      _ ≤ Δ * a := mul_le_mul_of_nonneg_right hcount ha
      _ = a * Δ := mul_comm _ _

/-- **Near-quadruple count.** For [nonnegative weights `u`](hyp:hu0) with
[row](hyp:hrow) and [column](hyp:hcol) sums at most `a`, and [at most `Δ` near
neighbors](hyp:hdeg) per unit,
`∑ᵢⱼₖₗ uᵢⱼ uₖₗ 1[some cross pair near] ≤ 4 n a² Δ`. -/
theorem sum_quad_le (u : U → U → ℝ) (hu0 : ∀ i j, 0 ≤ u i j) (a : ℝ) (ha : 0 ≤ a)
    (hrow : ∀ i, ∑ j, u i j ≤ a) (hcol : ∀ j, ∑ i, u i j ≤ a) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ i, ((Finset.univ.filter (near i)).card : ℝ) ≤ Δ) :
    ∑ i, ∑ j, ∑ k, ∑ l, u i j * u k l *
        (if near i k ∨ near i l ∨ near j k ∨ near j l then 1 else 0)
      ≤ 4 * (Fintype.card U : ℝ) * a ^ 2 * Δ := by
  have hS := sum_near_le near u a ha hrow hcol Δ hdeg
  have hinner : ∀ i j, ∑ k, ∑ l, u k l *
      (if near i k ∨ near i l ∨ near j k ∨ near j l then (1 : ℝ) else 0) ≤ 4 * (a * Δ) := by
    intro i j
    have hpt : ∀ k l, u k l * (if near i k ∨ near i l ∨ near j k ∨ near j l then (1 : ℝ) else 0)
        ≤ u k l * (if near i k then 1 else 0) + u k l * (if near i l then 1 else 0)
          + u k l * (if near j k then 1 else 0) + u k l * (if near j l then 1 else 0) := by
      intro k l
      have := hu0 k l
      split_ifs <;> simp only [mul_one, mul_zero] <;> first | linarith | (exfalso; tauto)
    calc _ ≤ ∑ k, ∑ l, (u k l * (if near i k then 1 else 0) + u k l * (if near i l then 1 else 0)
          + u k l * (if near j k then 1 else 0) + u k l * (if near j l then 1 else 0)) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hpt k l
      _ ≤ 4 * (a * Δ) := by
          simp only [Finset.sum_add_distrib]
          linarith [(hS i).1, (hS i).2, (hS j).1, (hS j).2]
  have haΔ : 0 ≤ a * Δ := mul_nonneg ha hΔ
  calc _ = ∑ i, ∑ j, u i j * ∑ k, ∑ l, u k l *
        (if near i k ∨ near i l ∨ near j k ∨ near j l then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    _ ≤ ∑ i, ∑ j, u i j * (4 * (a * Δ)) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum
        fun j _ => mul_le_mul_of_nonneg_left (hinner i j) (hu0 i j)
    _ = ∑ i, (∑ j, u i j) * (4 * (a * Δ)) := by simp only [Finset.sum_mul]
    _ ≤ ∑ _i : U, a * (4 * (a * Δ)) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hrow i) (by positivity)
    _ = _ := by simp; ring

/-- The near-pair sum: `∑ᵢⱼ uᵢⱼ 1[i, j near] ≤ n ū Δ` for [weights at most `ū`](hyp:hu). -/
theorem sum_pair_le (u : U → U → ℝ) (ub : ℝ) (hu : ∀ i j, u i j ≤ ub) (Δ : ℝ)
    (hdeg : ∀ i, ((Finset.univ.filter (near i)).card : ℝ) ≤ Δ) (hub : 0 ≤ ub) :
    ∑ i, ∑ j, u i j * (if near i j then 1 else 0) ≤ (Fintype.card U : ℝ) * ub * Δ := by
  calc _ ≤ ∑ i, ∑ j, ub * (if near i j then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hu i j) (by split_ifs <;> norm_num)
    _ = ∑ i, ub * ((Finset.univ.filter (near i)).card : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, Finset.sum_boole]
    _ ≤ ∑ _i : U, ub * Δ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdeg i) hub
    _ = _ := by simp; ring

end Counting

/-! ### α-mixing -/

section Mixing

/-- **Ibragimov's inequality for functions of two random vectors.** If [events of `X` and `Y`
are `a`-close to independent](hyp:hmix), then for [bounded measurable `φ`, `ψ`](hyp:hφF,hψG),
`|E[φ(X) ψ(Y)] − E[φ(X)] E[ψ(Y)]| ≤ 4 a F G`. The hypothesis says the α-mixing coefficient of
the σ-algebras generated by `X` and `Y` is at most `a`, so this is PaperLib's
`ProbabilityTheory.abs_covariance_le_four_mul_alphaMixing` for those σ-algebras. -/
theorem abs_cov_comp_le_of_mixing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ × ℝ} (hX : Measurable X) (hY : Measurable Y)
    {φ ψ : ℝ × ℝ → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) (F G a : ℝ)
    (hφF : ∀ ω, |φ (X ω)| ≤ F) (hψG : ∀ ω, |ψ (Y ω)| ≤ G)
    (hmix : ∀ S T : Set (ℝ × ℝ), MeasurableSet S → MeasurableSet T →
      |P.real (X ⁻¹' S ∩ Y ⁻¹' T) - P.real (X ⁻¹' S) * P.real (Y ⁻¹' T)| ≤ a) :
    |∫ ω, φ (X ω) * ψ (Y ω) ∂P - (∫ ω, φ (X ω) ∂P) * ∫ ω, ψ (Y ω) ∂P| ≤ 4 * a * (F * G) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hFG : 0 ≤ F * G :=
    mul_nonneg ((abs_nonneg _).trans (hφF ω₀)) ((abs_nonneg _).trans (hψG ω₀))
  have hU : StronglyMeasurable[MeasurableSpace.comap X inferInstance] fun ω => φ (X ω) :=
    (hφ.comp (comap_measurable X)).stronglyMeasurable
  have hV : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] fun ω => ψ (Y ω) :=
    (hψ.comp (comap_measurable Y)).stronglyMeasurable
  have hα : alphaMixing (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap Y inferInstance) P ≤ a := by
    refine alphaMixing_le_iff.mpr fun A B hA hB => ?_
    obtain ⟨S, hS, rfl⟩ := hA
    obtain ⟨T, hT, rfl⟩ := hB
    exact hmix S T hS hT
  have h := abs_covariance_le_four_mul_alphaMixing (μ := P) hX.comap_le hY.comap_le hU hV
    (ae_of_all _ hφF) (ae_of_all _ hψG)
  rw [covariance_eq_sub
    (MemLp.of_bound (hU.mono hX.comap_le).aestronglyMeasurable F
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hφF ω)))
    (MemLp.of_bound (hV.mono hY.comap_le).aestronglyMeasurable G
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hψG ω)))] at h
  calc _ ≤ 4 * alphaMixing (MeasurableSpace.comap X inferInstance)
        (MeasurableSpace.comap Y inferInstance) P * (F * G) := by
        rw [← mul_assoc]; exact h
    _ ≤ 4 * a * (F * G) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα (by norm_num)) hFG

variable {U : Type*} [Fintype U] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] (Z : U → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (ν B : ℝ) (hB0 : 0 < B)
  (hB : ∀ i ω, |Z i ω - ν| ≤ B) (a : U → U → U → U → ℝ)
  (hmix : ∀ i j k l (S T : Set (ℝ × ℝ)), MeasurableSet S → MeasurableSet T →
    |P.real ((fun ω => (Z i ω, Z j ω)) ⁻¹' S ∩ (fun ω => (Z k ω, Z l ω)) ⁻¹' T)
      - P.real ((fun ω => (Z i ω, Z j ω)) ⁻¹' S) * P.real ((fun ω => (Z k ω, Z l ω)) ⁻¹' T)|
      ≤ a i j k l)

omit [Fintype U] in
include hZ hB0 hB hmix in
/-- **Fourth-order covariances under α-mixing.** If [events of `(Zᵢ, Zⱼ)` and `(Zₖ, Zₗ)` are
`aᵢⱼₖₗ`-close to independent](hyp:hmix), then with `Xᵢ = Zᵢ − ν`,
`|E[XᵢXⱼXₖXₗ] − E[XᵢXⱼ] E[XₖXₗ]| ≤ 4 aᵢⱼₖₗ B⁴` (Ibragimov, `abs_cov_comp_le_of_mixing`). -/
lemma abs_cov4_le_of_mixing (i j k l : U) :
    |∫ ω, (Z i ω - ν) * (Z j ω - ν) * ((Z k ω - ν) * (Z l ω - ν)) ∂P
        - (∫ ω, (Z i ω - ν) * (Z j ω - ν) ∂P) * ∫ ω, (Z k ω - ν) * (Z l ω - ν) ∂P|
      ≤ 4 * a i j k l * (B ^ 2 * B ^ 2) := by
  have hb : ∀ x y ω, |(Z x ω - ν) * (Z y ω - ν)| ≤ B ^ 2 := fun x y ω => by
    rw [abs_mul, sq]; exact mul_le_mul (hB x ω) (hB y ω) (abs_nonneg _) hB0.le
  have hm : Measurable fun q : ℝ × ℝ => (q.1 - ν) * (q.2 - ν) :=
    (measurable_fst.sub_const ν).mul (measurable_snd.sub_const ν)
  exact abs_cov_comp_le_of_mixing P ((hZ i).prodMk (hZ j)) ((hZ k).prodMk (hZ l)) hm hm
    (B ^ 2) (B ^ 2) (a i j k l) (hb i j) (hb k l) (hmix i j k l)

omit [Fintype U] in
include hZ hB0 hB hmix in
-- `hB0` is kept so the statement is unchanged; PaperLib's inequality no longer needs it
set_option linter.unusedSectionVars false in
/-- **Second moments under α-mixing.** If [`Xᵢ = Zᵢ − ν` has mean zero](hyp:hmean), then
`|E[XᵢXⱼ]| ≤ 4 aᵢᵢⱼⱼ B²`. -/
@[nolint unusedArguments]
lemma abs_m2_le_of_mixing (hmean : ∀ i, ∫ ω, Z i ω - ν ∂P = 0) (i j : U) :
    |∫ ω, (Z i ω - ν) * (Z j ω - ν) ∂P| ≤ 4 * a i i j j * (B * B) := by
  have hm : Measurable fun q : ℝ × ℝ => q.1 - ν := measurable_fst.sub_const ν
  have h := abs_cov_comp_le_of_mixing P ((hZ i).prodMk (hZ i)) ((hZ j).prodMk (hZ j)) hm hm
    B B (a i i j j) (hB i) (hB j) (hmix i i j j)
  rwa [hmean i, zero_mul, sub_zero] at h

end Mixing

/-! ### Counting with a decaying dependence weight -/

section DecayCounting

variable {U : Type*} [Fintype U]

/-- **Decay-weighted quadruple count.** For [nonnegative weights `u`](hyp:hu0) with
[row](hyp:hrow) and [column](hyp:hcol) sums at most `a`, and [a nonnegative dependence weight
`g`](hyp:hg0) with [row sums at most `Λ`](hyp:hg),
`∑ᵢⱼₖₗ uᵢⱼ uₖₗ (gᵢₖ + gᵢₗ + gⱼₖ + gⱼₗ) ≤ 4 n a² Λ`. -/
theorem sum_quad_decay_le (u : U → U → ℝ) (hu0 : ∀ i j, 0 ≤ u i j) (a : ℝ) (ha : 0 ≤ a)
    (hrow : ∀ i, ∑ j, u i j ≤ a) (hcol : ∀ j, ∑ i, u i j ≤ a) (g : U → U → ℝ)
    (hg0 : ∀ i j, 0 ≤ g i j) (Λ : ℝ) (hg : ∀ i, ∑ k, g i k ≤ Λ) :
    ∑ i, ∑ j, ∑ k, ∑ l, u i j * u k l * (g i k + g i l + g j k + g j l)
      ≤ 4 * (Fintype.card U : ℝ) * a ^ 2 * Λ := by
  have hΛ : ∀ x : U, 0 ≤ Λ := fun x =>
    (Finset.sum_nonneg fun k _ => hg0 x k).trans (hg x)
  have hk : ∀ x, ∑ k, ∑ l, u k l * g x k ≤ a * Λ := fun x => by
    calc ∑ k, ∑ l, u k l * g x k = ∑ k, g x k * ∑ l, u k l := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ ∑ k, g x k * a := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hrow k) (hg0 x k)
      _ = (∑ k, g x k) * a := by rw [Finset.sum_mul]
      _ ≤ Λ * a := mul_le_mul_of_nonneg_right (hg x) ha
      _ = a * Λ := mul_comm _ _
  have hl : ∀ x, ∑ k, ∑ l, u k l * g x l ≤ a * Λ := fun x => by
    rw [Finset.sum_comm]
    calc ∑ l, ∑ k, u k l * g x l = ∑ l, g x l * ∑ k, u k l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ l, g x l * a := Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (hcol l) (hg0 x l)
      _ = (∑ l, g x l) * a := by rw [Finset.sum_mul]
      _ ≤ Λ * a := mul_le_mul_of_nonneg_right (hg x) ha
      _ = a * Λ := mul_comm _ _
  have hinner : ∀ i j, ∑ k, ∑ l, u k l * (g i k + g i l + g j k + g j l) ≤ 4 * (a * Λ) := by
    intro i j
    have e : ∀ k l, u k l * (g i k + g i l + g j k + g j l)
        = u k l * g i k + u k l * g i l + u k l * g j k + u k l * g j l := fun k l => by ring
    simp only [e, Finset.sum_add_distrib]
    linarith [hk i, hl i, hk j, hl j]
  rcases isEmpty_or_nonempty U with hU | ⟨⟨x⟩⟩
  · simp
  have haΛ : 0 ≤ a * Λ := mul_nonneg ha (hΛ x)
  calc _ = ∑ i, ∑ j, u i j * ∑ k, ∑ l, u k l * (g i k + g i l + g j k + g j l) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    _ ≤ ∑ i, ∑ j, u i j * (4 * (a * Λ)) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum
        fun j _ => mul_le_mul_of_nonneg_left (hinner i j) (hu0 i j)
    _ = ∑ i, (∑ j, u i j) * (4 * (a * Λ)) := by simp only [Finset.sum_mul]
    _ ≤ ∑ _i : U, a * (4 * (a * Λ)) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hrow i) (by positivity)
    _ = _ := by simp; ring

/-- The decay-weighted pair sum: `∑ᵢⱼ uᵢⱼ gᵢⱼ ≤ n ū Λ` for [weights at most `ū`](hyp:hu). -/
theorem sum_pair_decay_le (u : U → U → ℝ) (ub : ℝ) (hu : ∀ i j, u i j ≤ ub) (hub : 0 ≤ ub)
    (g : U → U → ℝ) (hg0 : ∀ i j, 0 ≤ g i j) (Λ : ℝ) (hg : ∀ i, ∑ k, g i k ≤ Λ) :
    ∑ i, ∑ j, u i j * g i j ≤ (Fintype.card U : ℝ) * ub * Λ := by
  calc _ ≤ ∑ i, ∑ j, ub * g i j := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hu i j) (hg0 i j)
    _ = ∑ i, ub * ∑ j, g i j := by simp only [Finset.mul_sum]
    _ ≤ ∑ _i : U, ub * Λ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) hub
    _ = _ := by simp; ring

/-- **Decay sums on a separated set in the plane.** For [`α̃ ≥ 0`](hyp:hα0)
[nonincreasing](hyp:hanti) with [`∑ₛ (s+1) α̃(s) ≤ S`](hyp:hS),
`∑ₖ α̃(ρ(x, k)) ≤ 4(1/ρ₀ + 1)(2/ρ₀ + 1) S` for every unit `x`. -/
theorem decay_sum_le {ρ₀ : ℝ} (hρ : 0 < ρ₀) (pos : U → ℝ × ℝ)
    (hsep : ∀ i j, i ≠ j → ρ₀ ≤ dist (pos i) (pos j)) (α : ℝ → ℝ) (hα0 : ∀ s, 0 ≤ α s)
    (hanti : Antitone α) (S : ℝ) (hS : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * α s ≤ S)
    (i : U) :
    ∑ k, α (dist (pos i) (pos k)) ≤ 4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * S := by
  classical
  set c := 4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1)
  have hc : 0 ≤ c := by positivity
  set ring : U → ℕ := fun j => ⌊dist (pos i) (pos j)⌋₊
  set N := (Finset.univ.sup ring) + 1
  have h1 : ∑ k, α (dist (pos i) (pos k)) ≤ ∑ j, α (ring j : ℝ) :=
    Finset.sum_le_sum fun j _ => hanti (Nat.floor_le dist_nonneg)
  have h2 : ∑ j, α (ring j : ℝ)
      = ∑ s ∈ Finset.range N, ((Finset.univ.filter fun j => ring j = s).card : ℝ) * α s := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range N) (g := ring)
      (fun j _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  have h3 : ∀ s : ℕ, ((Finset.univ.filter fun j => ring j = s).card : ℝ) ≤ c * ((s : ℝ) + 1) := by
    intro s
    set F := Finset.univ.filter fun j => ring j = s
    rw [← card_image_pos pos (injective_of_sep hρ pos hsep) F]
    refine ExperimentLib.Deps.card_annulus_le (x := pos i) hρ (Nat.cast_nonneg s)
      (sep_image pos hsep F) ?_
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hs := (Finset.mem_filter.mp hj).2
    have hd : 0 ≤ dist (pos i) (pos j) := dist_nonneg
    constructor
    · rw [← hs]; exact Nat.floor_le hd
    · rw [← hs]; exact Nat.lt_floor_add_one _
  rw [h2] at h1
  refine h1.trans ?_
  calc ∑ s ∈ Finset.range N, ((Finset.univ.filter fun j => ring j = s).card : ℝ) * α s
      ≤ ∑ s ∈ Finset.range N, c * ((s : ℝ) + 1) * α s :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (h3 s) (hα0 _)
    _ = c * ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * α s := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ c * S := mul_le_mul_of_nonneg_left (hS N) hc

end DecayCounting

/-! ### Theorem SA -/

section TheoremSA

variable {U C : Type*} [Fintype U] [Fintype C] [DecidableEq C]
  {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- The [conditional mean `Z̃ᵢ = E[Zᵢ | potential outcomes]`](goal) of unit `i`'s exposure
contrast when [the potential outcomes `μ ω`](hyp:μ) are drawn from a superpopulation. -/
noncomputable def condMean (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C)
    (Γ : U → Finset C) (μ : Ω → U → (U → Bool) → ℝ) (i : U) (ω : Ω) : ℝ :=
  (design (C := C) p hp0.le hp1.le).E (expZ p clus Γ (μ ω) i)

variable (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (Γ : U → Finset C)
  (μ : Ω → U → (U → Bool) → ℝ)

omit [MeasurableSpace Ω] in
/-- `Rₙ` evaluated at the drawn potential outcomes is `(m/n²)` times the quadratic form of
the centered weights in `Z̃ᵢ − ν`, for [any centre `ν`](hyp:ν). -/
lemma biasR_eq_quadForm (M ν : ℝ) (hN : 0 < Fintype.card U) (ω : Ω) :
    biasR p hp0 hp1 clus Γ (μ ω) M
      = M / (Fintype.card U : ℝ) ^ 2 * quadForm (centW (depA Γ))
          (fun i ω => condMean p hp0 hp1 clus Γ μ i ω - ν) ω := by
  have hE : (design (C := C) p hp0.le hp1.le).E (expHat p clus Γ (μ ω))
      = 1 / (Fintype.card U : ℝ) * ∑ k, condMean p hp0 hp1 clus Γ μ k ω := by
    have : expHat p clus Γ (μ ω) = fun z => 1 / (Fintype.card U : ℝ) *
        ∑ k, expZ p clus Γ (μ ω) k z := by funext z; rfl
    rw [this, FiniteDesign.E_const_mul, FiniteDesign.E_sum]; rfl
  unfold biasR quadForm
  rw [hE]
  congr 1
  exact sum_centered_eq (depA Γ) (fun i => condMean p hp0 hp1 clus Γ μ i ω) ν hN

omit [Fintype U] in
lemma measurable_condMean (hμ : ∀ i d, Measurable fun ω => μ ω i d) (i : U) :
    Measurable (condMean p hp0 hp1 clus Γ μ i) := by
  unfold condMean FiniteDesign.E expZ
  exact Finset.measurable_sum _ fun z _ => ((hμ _ _).const_mul _).const_mul _

omit [Fintype U] [MeasurableSpace Ω] in
lemma abs_condMean_le (Y : ℝ) (hY : ∀ ω k d, |μ ω k d| ≤ Y) (hΓ4 : ∀ i, (Γ i).card ≤ 4)
    (i : U) (ω : Ω) :
    |condMean p hp0 hp1 clus Γ μ i ω| ≤ (1 / p ^ 4 + 1 / (1 - p) ^ 4) * Y := by
  have hW0 : 0 ≤ 1 / p ^ 4 + 1 / (1 - p) ^ 4 := by
    have : (0 : ℝ) < p ^ 4 := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ 4 := pow_pos (by linarith) _
    positivity
  refine FiniteDesign.abs_E_le _ fun z => ?_
  unfold expZ; rw [abs_mul]
  exact mul_le_mul ((abs_weight_le p hp0 hp1 _ z).trans (weight_le_four p hp0 hp1 _ (hΓ4 i)))
    (hY ω i _) (abs_nonneg _) hW0

omit [Fintype U] [IsProbabilityMeasure P] in
/-- The centered conditional means `Xᵢ = Z̃ᵢ − ν` inherit independence of far pairs. -/
lemma indep_sub (ν : ℝ) (i j k l : U)
    (h : IndepFun (fun ω => (condMean p hp0 hp1 clus Γ μ i ω, condMean p hp0 hp1 clus Γ μ j ω))
      (fun ω => (condMean p hp0 hp1 clus Γ μ k ω, condMean p hp0 hp1 clus Γ μ l ω)) P) :
    IndepFun (fun ω => (condMean p hp0 hp1 clus Γ μ i ω - ν, condMean p hp0 hp1 clus Γ μ j ω - ν))
      (fun ω => (condMean p hp0 hp1 clus Γ μ k ω - ν, condMean p hp0 hp1 clus Γ μ l ω - ν)) P := by
  have hm : Measurable fun q : ℝ × ℝ => (q.1 - ν, q.2 - ν) :=
    (measurable_fst.sub_const ν).prodMk (measurable_snd.sub_const ν)
  exact h.comp hm hm

set_option maxHeartbeats 800000 in
/-- **Theorem SA, finite sample.** Let [the potential outcomes be drawn at random](hyp:μ),
[measurably](hyp:hμ) and [bounded by `Y`](hyp:hY), with [at most four watched clusters per
unit](hyp:hΓ4) and [rows of `A` summing to at most `c n/m`](hyp:hdeg). Suppose [the conditional
means share a common mean `ν`](hyp:hν) (Assumption SA.2(a)) and have **finite-range
dependence**: [`(Z̃ᵢ, Z̃ⱼ)` and `(Z̃ₖ, Z̃ₗ)` are independent unless some cross pair is
near](hyp:hind), with [at most `Δ` near units per unit](hyp:hnear). Then
`E[Rₙ²] ≤ (2W₄Y)⁴ (128 c² Δ/n + ((m + 3c) Δ/n)²)`. -/
theorem integral_biasR_sq_le_of_indep (hμ : ∀ i d, Measurable fun ω => μ ω i d)
    (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ ω k d, |μ ω k d| ≤ Y) (hΓ4 : ∀ i, (Γ i).card ≤ 4)
    (M : ℝ) (hM : 0 < M) (hN : 0 < Fintype.card U)
    (c : ℝ) (hc : 0 ≤ c) (hdeg : ∀ i, ∑ j, depA Γ i j ≤ c * (Fintype.card U : ℝ) / M)
    (ν : ℝ) (hν : ∀ i, ∫ ω, condMean p hp0 hp1 clus Γ μ i ω ∂P = ν)
    (near : U → U → Prop) [DecidableRel near] (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hnear : ∀ i, ((Finset.univ.filter (near i)).card : ℝ) ≤ Δ)
    (hind : ∀ i j k l, ¬(near i k ∨ near i l ∨ near j k ∨ near j l) →
      IndepFun (fun ω => (condMean p hp0 hp1 clus Γ μ i ω, condMean p hp0 hp1 clus Γ μ j ω))
        (fun ω => (condMean p hp0 hp1 clus Γ μ k ω, condMean p hp0 hp1 clus Γ μ l ω)) P) :
    ∫ ω, biasR p hp0 hp1 clus Γ (μ ω) M ^ 2 ∂P
      ≤ (2 * ((1 / p ^ 4 + 1 / (1 - p) ^ 4) * Y)) ^ 4
        * (128 * c ^ 2 * Δ / Fintype.card U + ((M + 3 * c) * Δ / Fintype.card U) ^ 2) := by
  set N : ℝ := (Fintype.card U : ℝ)
  have hN0 : (0 : ℝ) < N := by simp only [N]; exact_mod_cast hN
  set WY := (1 / p ^ 4 + 1 / (1 - p) ^ 4) * Y
  have hWY : ∀ i ω, |condMean p hp0 hp1 clus Γ μ i ω| ≤ WY :=
    abs_condMean_le p hp0 hp1 clus Γ μ Y hY hΓ4
  have hW0 : 0 ≤ 1 / p ^ 4 + 1 / (1 - p) ^ 4 := by
    have : (0 : ℝ) < p ^ 4 := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ 4 := pow_pos (by linarith) _
    positivity
  have hWY0 : 0 ≤ WY := mul_nonneg hW0 hY0
  obtain ⟨i₀⟩ : Nonempty U := Fintype.card_pos_iff.mp hN
  set X : U → Ω → ℝ := fun i ω => condMean p hp0 hp1 clus Γ μ i ω - ν
  set B := 2 * WY
  have hB0 : 0 ≤ B := by positivity
  have hXm : ∀ i, Measurable (X i) := fun i =>
    (measurable_condMean p hp0 hp1 clus Γ μ hμ i).sub_const ν
  have hν0 : |ν| ≤ WY := by rw [← hν i₀]; exact abs_integral_le_of_abs_le P _ (hWY i₀)
  have hB : ∀ i ω, |X i ω| ≤ B := fun i ω => by
    have := abs_sub (condMean p hp0 hp1 clus Γ μ i ω) ν
    have := hWY i ω
    simp only [X, B]; linarith
  have hmean : ∀ i, ∫ ω, X i ω ∂P = 0 := fun i => by
    have hint : Integrable (condMean p hp0 hp1 clus Γ μ i) P :=
      integrable_of_abs_le' P (measurable_condMean p hp0 hp1 clus Γ μ hμ i) _ (hWY i)
    simp only [X]
    rw [integral_sub hint (integrable_const ν), integral_const, hν i]
    simp
  have hindX : ∀ i j k l, ¬(near i k ∨ near i l ∨ near j k ∨ near j l) →
      IndepFun (fun ω => (X i ω, X j ω)) (fun ω => (X k ω, X l ω)) P := fun i j k l h =>
    indep_sub P p hp0 hp1 clus Γ μ ν i j k l (hind i j k l h)
  set w := centW (depA Γ)
  have hQ := integral_quadForm_sq_le P X hXm B hB0 hB w _ _
    (abs_cov4_le_of_indep P X hXm B hB0 hB near hindX)
    (abs_m2_le_of_indep P X hXm B hB0 hB near hindX hmean)
  -- kernel bounds
  set ΔA := c * N / M
  have hΔA : 0 ≤ ΔA := by positivity
  have hrowA : ∀ i, ∑ j, depA Γ i j ≤ ΔA := hdeg
  have hcolA : ∀ j, ∑ i, depA Γ i j ≤ ΔA := fun j => by
    simpa only [depA_symm Γ _ j] using hdeg j
  set u : U → U → ℝ := fun i j => depA Γ i j + 3 * ΔA / N
  have hu0 : ∀ i j, 0 ≤ u i j := fun i j => by
    have := depA_nonneg Γ i j; simp only [u]; positivity
  have hwu : ∀ i j, |w i j| ≤ u i j :=
    abs_centW_le (depA Γ) (depA_nonneg Γ) ΔA hrowA hcolA hN
  have hconst : ∑ _j : U, 3 * ΔA / N = 3 * ΔA := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change N * (3 * ΔA / N) = 3 * ΔA
    field_simp
  have hrowu : ∀ i, ∑ j, u i j ≤ 4 * ΔA := fun i => by
    simp only [u]; rw [Finset.sum_add_distrib, hconst]; linarith [hrowA i]
  have hcolu : ∀ j, ∑ i, u i j ≤ 4 * ΔA := fun j => by
    simp only [u]; rw [Finset.sum_add_distrib, hconst]; linarith [hcolA j]
  have hub : ∀ i j, u i j ≤ 1 + 3 * ΔA / N := fun i j => by
    simp only [u]; linarith [depA_le_one Γ i j]
  -- the two sums
  have hβ : ∑ i, ∑ j, ∑ k, ∑ l, |w i j| * |w k l| *
        (if near i k ∨ near i l ∨ near j k ∨ near j l then 2 * B ^ 4 else 0)
      ≤ 2 * B ^ 4 * (4 * N * (4 * ΔA) ^ 2 * Δ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_quad_le near u hu0 (4 * ΔA) (by positivity) hrowu hcolu Δ hΔ hnear) (by positivity))
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    have h1 : |w i j| * |w k l| ≤ u i j * u k l :=
      mul_le_mul (hwu i j) (hwu k l) (abs_nonneg _) (hu0 i j)
    split_ifs
    · nlinarith [pow_nonneg hB0 4]
    · simp
  have hγ : ∑ i, ∑ j, |w i j| * (if near i j then B ^ 2 else 0)
      ≤ B ^ 2 * (N * (1 + 3 * ΔA / N) * Δ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_pair_le near u (1 + 3 * ΔA / N) hub Δ hnear (by positivity)) (by positivity))
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · nlinarith [hwu i j, sq_nonneg B]
    · simp
  have hγ0 : 0 ≤ ∑ i, ∑ j, |w i j| * (if near i j then B ^ 2 else 0) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (by split_ifs <;> positivity)
  have hQ' : ∫ ω, quadForm w X ω ^ 2 ∂P
      ≤ 2 * B ^ 4 * (4 * N * (4 * ΔA) ^ 2 * Δ) + (B ^ 2 * (N * (1 + 3 * ΔA / N) * Δ)) ^ 2 :=
    hQ.trans (add_le_add hβ (pow_le_pow_left₀ hγ0 hγ 2))
  -- assemble
  have hR : ∀ ω, biasR p hp0 hp1 clus Γ (μ ω) M ^ 2 = (M / N ^ 2) ^ 2 * quadForm w X ω ^ 2 :=
    fun ω => by rw [biasR_eq_quadForm p hp0 hp1 clus Γ μ M ν hN ω, mul_pow]
  simp only [hR]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hQ' (by positivity)).trans (le_of_eq ?_)
  simp only [ΔA, B]
  field_simp
  ring

/-- **Chebyshev for `Rₙ`.** `P(|Rₙ| ≥ η) ≤ E[Rₙ²]/η²`. -/
lemma prob_abs_biasR_ge_le (hμ : ∀ i d, Measurable fun ω => μ ω i d)
    (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ ω k d, |μ ω k d| ≤ Y) (hΓ4 : ∀ i, (Γ i).card ≤ 4)
    (M : ℝ) (hN : 0 < Fintype.card U) (η : ℝ) (hη : 0 < η) :
    P.real {ω | η ≤ |biasR p hp0 hp1 clus Γ (μ ω) M|}
      ≤ (∫ ω, biasR p hp0 hp1 clus Γ (μ ω) M ^ 2 ∂P) / η ^ 2 := by
  set WY := (1 / p ^ 4 + 1 / (1 - p) ^ 4) * Y
  have hWY : ∀ i ω, |condMean p hp0 hp1 clus Γ μ i ω| ≤ WY :=
    abs_condMean_le p hp0 hp1 clus Γ μ Y hY hΓ4
  have hW0 : 0 ≤ 1 / p ^ 4 + 1 / (1 - p) ^ 4 := by
    have : (0 : ℝ) < p ^ 4 := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ 4 := pow_pos (by linarith) _
    positivity
  set X : U → Ω → ℝ := fun i ω => condMean p hp0 hp1 clus Γ μ i ω - 0
  have hXm : ∀ i, Measurable (X i) := fun i =>
    (measurable_condMean p hp0 hp1 clus Γ μ hμ i).sub_const 0
  have hB : ∀ i ω, |X i ω| ≤ WY := fun i ω => by simp only [X, sub_zero]; exact hWY i ω
  have hR : ∀ ω, biasR p hp0 hp1 clus Γ (μ ω) M ^ 2
      = (M / (Fintype.card U : ℝ) ^ 2) ^ 2 * quadForm (centW (depA Γ)) X ω ^ 2 :=
    fun ω => by rw [biasR_eq_quadForm p hp0 hp1 clus Γ μ M 0 hN ω, mul_pow]
  have hint : Integrable (fun ω => biasR p hp0 hp1 clus Γ (μ ω) M ^ 2) P := by
    simp only [hR]
    exact (integrable_quadForm_sq P X hXm WY (mul_nonneg hW0 hY0) hB _).const_mul _
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (ae_of_all _ fun ω => sq_nonneg (biasR p hp0 hp1 clus Γ (μ ω) M)) hint (η ^ 2)
  have hsub : {ω | η ≤ |biasR p hp0 hp1 clus Γ (μ ω) M|}
      ⊆ {ω | η ^ 2 ≤ biasR p hp0 hp1 clus Γ (μ ω) M ^ 2} := fun ω hω => by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← sq_abs (biasR p hp0 hp1 clus Γ (μ ω) M)]; exact pow_le_pow_left₀ hη.le hω 2
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans hmk

/-- The centered conditional means `Z̃ᵢ − ν` are measurable, bounded by `2W₄Y`, and have mean
zero when [`ν` is their common mean](hyp:hν). -/
lemma condMean_centered (hμ : ∀ i d, Measurable fun ω => μ ω i d)
    (Y : ℝ) (hY : ∀ ω k d, |μ ω k d| ≤ Y) (hΓ4 : ∀ i, (Γ i).card ≤ 4)
    (hN : 0 < Fintype.card U) (ν : ℝ)
    (hν : ∀ i, ∫ ω, condMean p hp0 hp1 clus Γ μ i ω ∂P = ν) :
    (∀ i, Measurable fun ω => condMean p hp0 hp1 clus Γ μ i ω - ν)
      ∧ (∀ i ω, |condMean p hp0 hp1 clus Γ μ i ω - ν| ≤ 2 * ((1 / p ^ 4 + 1 / (1 - p) ^ 4) * Y))
      ∧ (∀ i, ∫ ω, condMean p hp0 hp1 clus Γ μ i ω - ν ∂P = 0) := by
  have hWY : ∀ i ω, |condMean p hp0 hp1 clus Γ μ i ω| ≤ (1 / p ^ 4 + 1 / (1 - p) ^ 4) * Y :=
    abs_condMean_le p hp0 hp1 clus Γ μ Y hY hΓ4
  obtain ⟨i₀⟩ : Nonempty U := Fintype.card_pos_iff.mp hN
  have hν0 : |ν| ≤ (1 / p ^ 4 + 1 / (1 - p) ^ 4) * Y := by
    rw [← hν i₀]; exact abs_integral_le_of_abs_le P _ (hWY i₀)
  refine ⟨fun i => (measurable_condMean p hp0 hp1 clus Γ μ hμ i).sub_const ν,
    fun i ω => ?_, fun i => ?_⟩
  · have := abs_sub (condMean p hp0 hp1 clus Γ μ i ω) ν
    linarith [hWY i ω]
  · have hint : Integrable (condMean p hp0 hp1 clus Γ μ i) P :=
      integrable_of_abs_le' P (measurable_condMean p hp0 hp1 clus Γ μ hμ i) _ (hWY i)
    rw [integral_sub hint (integrable_const ν), integral_const, hν i]
    simp

/-- **Theorem SA(a), finite-range form.** If [the kernel `A` is `1` on every near
pair](hyp:hcover) (Leung's lower sandwich `1{ρ ≤ κₙ} ≤ Aᵢⱼ`, once `κₙ ≥ h`), the
`ν`-centered HAC statistic `σ̃̂² = (1/n) ∑ᵢ∑ⱼ Aᵢⱼ (Z̃ᵢ − ν)(Z̃ⱼ − ν)` is **exactly** unbiased
for `Var(n^{-1/2} ∑ Z̃ᵢ) = E[(1/n)(∑ (Z̃ᵢ − ν))²]`. -/
theorem integral_hac_eq_of_cover (hμ : ∀ i d, Measurable fun ω => μ ω i d)
    (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ ω k d, |μ ω k d| ≤ Y) (hΓ4 : ∀ i, (Γ i).card ≤ 4)
    (hN : 0 < Fintype.card U) (ν : ℝ)
    (hν : ∀ i, ∫ ω, condMean p hp0 hp1 clus Γ μ i ω ∂P = ν)
    (near : U → U → Prop) [DecidableRel near]
    (hind : ∀ i j k l, ¬(near i k ∨ near i l ∨ near j k ∨ near j l) →
      IndepFun (fun ω => (condMean p hp0 hp1 clus Γ μ i ω, condMean p hp0 hp1 clus Γ μ j ω))
        (fun ω => (condMean p hp0 hp1 clus Γ μ k ω, condMean p hp0 hp1 clus Γ μ l ω)) P)
    (hcover : ∀ i j, near i j → depA Γ i j = 1) :
    ∫ ω, 1 / (Fintype.card U : ℝ) * ∑ i, ∑ j, depA Γ i j *
        ((condMean p hp0 hp1 clus Γ μ i ω - ν) * (condMean p hp0 hp1 clus Γ μ j ω - ν)) ∂P
      = ∫ ω, 1 / (Fintype.card U : ℝ) * (∑ i, (condMean p hp0 hp1 clus Γ μ i ω - ν)) ^ 2 ∂P := by
  obtain ⟨hXm, hB, hmean⟩ := condMean_centered P p hp0 hp1 clus Γ μ hμ Y hY hΓ4 hN ν hν
  have hW0 : 0 ≤ 1 / p ^ 4 + 1 / (1 - p) ^ 4 := by
    have : (0 : ℝ) < p ^ 4 := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ 4 := pow_pos (by linarith) _
    positivity
  rw [integral_const_mul, integral_const_mul]
  congr 1
  exact integral_quadForm_cover P (fun i ω => condMean p hp0 hp1 clus Γ μ i ω - ν) hXm _
    (by positivity) hB near (fun i j k l h => indep_sub P p hp0 hp1 clus Γ μ ν i j k l
      (hind i j k l h)) hmean (depA Γ) hcover

/-- **Theorem SA(b), finite-range form.** Under [rows of `A` summing to at most
`c n/m`](hyp:hdeg) and [at most `Δ` near units](hyp:hnear), the `ν`-centered HAC statistic
`σ̃̂² = (1/n) ∑ᵢ∑ⱼ Aᵢⱼ (Z̃ᵢ − ν)(Z̃ⱼ − ν)` has `Var σ̃̂² ≤ 8 (2W₄Y)⁴ c² Δ n/m²`, i.e.
`O(n/m²)`; the paper states `O(n²/m³)`, which is weaker since `m ≤ n`. -/
theorem var_hac_le (hμ : ∀ i d, Measurable fun ω => μ ω i d)
    (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ ω k d, |μ ω k d| ≤ Y) (hΓ4 : ∀ i, (Γ i).card ≤ 4)
    (M : ℝ) (hM : 0 < M) (hN : 0 < Fintype.card U)
    (c : ℝ) (hc : 0 ≤ c) (hdeg : ∀ i, ∑ j, depA Γ i j ≤ c * (Fintype.card U : ℝ) / M)
    (ν : ℝ) (hν : ∀ i, ∫ ω, condMean p hp0 hp1 clus Γ μ i ω ∂P = ν)
    (near : U → U → Prop) [DecidableRel near] (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hnear : ∀ i, ((Finset.univ.filter (near i)).card : ℝ) ≤ Δ)
    (hind : ∀ i j k l, ¬(near i k ∨ near i l ∨ near j k ∨ near j l) →
      IndepFun (fun ω => (condMean p hp0 hp1 clus Γ μ i ω, condMean p hp0 hp1 clus Γ μ j ω))
        (fun ω => (condMean p hp0 hp1 clus Γ μ k ω, condMean p hp0 hp1 clus Γ μ l ω)) P) :
    let S := fun ω => 1 / (Fintype.card U : ℝ) * ∑ i, ∑ j, depA Γ i j *
        ((condMean p hp0 hp1 clus Γ μ i ω - ν) * (condMean p hp0 hp1 clus Γ μ j ω - ν))
    ∫ ω, (S ω - ∫ ω', S ω' ∂P) ^ 2 ∂P
      ≤ 8 * (2 * ((1 / p ^ 4 + 1 / (1 - p) ^ 4) * Y)) ^ 4 * c ^ 2 * Δ
          * (Fintype.card U : ℝ) / M ^ 2 := by
  intro S
  set N : ℝ := (Fintype.card U : ℝ)
  have hN0 : (0 : ℝ) < N := by simp only [N]; exact_mod_cast hN
  obtain ⟨hXm, hB, hmean⟩ := condMean_centered P p hp0 hp1 clus Γ μ hμ Y hY hΓ4 hN ν hν
  have hW0 : 0 ≤ 1 / p ^ 4 + 1 / (1 - p) ^ 4 := by
    have : (0 : ℝ) < p ^ 4 := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ 4 := pow_pos (by linarith) _
    positivity
  set B := 2 * ((1 / p ^ 4 + 1 / (1 - p) ^ 4) * Y)
  have hB0 : 0 ≤ B := by positivity
  set X : U → Ω → ℝ := fun i ω => condMean p hp0 hp1 clus Γ μ i ω - ν
  set u : U → U → ℝ := fun i j => depA Γ i j / N
  have hS : S = quadForm u X := by
    funext ω
    simp only [S, quadForm, u, X, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hu0 : ∀ i j, 0 ≤ u i j := fun i j => div_nonneg (depA_nonneg Γ i j) hN0.le
  have hrow : ∀ i, ∑ j, u i j ≤ c / M := fun i => by
    simp only [u, ← Finset.sum_div]
    rw [div_le_iff₀ hN0]
    calc _ ≤ c * N / M := hdeg i
      _ = c / M * N := by ring
  have hcol : ∀ j, ∑ i, u i j ≤ c / M := fun j => by
    simpa only [u, depA_symm Γ _ j] using hrow j
  have hV := var_quadForm_le P X hXm B hB0 hB u _
    (abs_cov4_le_of_indep P X hXm B hB0 hB near fun i j k l h =>
      indep_sub P p hp0 hp1 clus Γ μ ν i j k l (hind i j k l h))
  have hcount := sum_quad_le near u hu0 (c / M) (by positivity) hrow hcol Δ hΔ hnear
  rw [hS]
  refine hV.trans ?_
  calc _ ≤ 2 * B ^ 4 * ∑ i, ∑ j, ∑ k, ∑ l, u i j * u k l *
        (if near i k ∨ near i l ∨ near j k ∨ near j l then 1 else 0) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
        rw [abs_of_nonneg (hu0 i j), abs_of_nonneg (hu0 k l)]
        split_ifs <;> simp; ring_nf; rfl
    _ ≤ 2 * B ^ 4 * (4 * N * (c / M) ^ 2 * Δ) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by field_simp; ring

set_option maxHeartbeats 800000 in
/-- **Theorem SA under α-mixing, finite sample.** As `integral_biasR_sq_le_of_indep`, but with
[events of `(Z̃ᵢ, Z̃ⱼ)` and `(Z̃ₖ, Z̃ₗ)` `aᵢⱼₖₗ`-close to independent](hyp:hmix) (the α-mixing
coefficient of the two pairs) and [`aᵢⱼₖₗ ≤ gᵢₖ + gᵢₗ + gⱼₖ + gⱼₗ`](hyp:ha) for [a nonnegative
weight `g`](hyp:hg0) with [row sums at most `Λ`](hyp:hg). Then
`E[Rₙ²] ≤ (2W₄Y)⁴ (256 c² Λ/n + 256 ((m + 3c) Λ/n)²)`. -/
theorem integral_biasR_sq_le_of_mixing (hμ : ∀ i d, Measurable fun ω => μ ω i d)
    (Y : ℝ) (hY0 : 0 < Y) (hY : ∀ ω k d, |μ ω k d| ≤ Y) (hΓ4 : ∀ i, (Γ i).card ≤ 4)
    (M : ℝ) (hM : 0 < M) (hN : 0 < Fintype.card U)
    (c : ℝ) (hc : 0 ≤ c) (hdeg : ∀ i, ∑ j, depA Γ i j ≤ c * (Fintype.card U : ℝ) / M)
    (ν : ℝ) (hν : ∀ i, ∫ ω, condMean p hp0 hp1 clus Γ μ i ω ∂P = ν)
    (a : U → U → U → U → ℝ)
    (hmix : ∀ i j k l (S T : Set (ℝ × ℝ)), MeasurableSet S → MeasurableSet T →
      |P.real ((fun ω => (condMean p hp0 hp1 clus Γ μ i ω, condMean p hp0 hp1 clus Γ μ j ω)) ⁻¹' S
          ∩ (fun ω => (condMean p hp0 hp1 clus Γ μ k ω, condMean p hp0 hp1 clus Γ μ l ω)) ⁻¹' T)
        - P.real ((fun ω => (condMean p hp0 hp1 clus Γ μ i ω,
            condMean p hp0 hp1 clus Γ μ j ω)) ⁻¹' S)
          * P.real ((fun ω => (condMean p hp0 hp1 clus Γ μ k ω,
            condMean p hp0 hp1 clus Γ μ l ω)) ⁻¹' T)| ≤ a i j k l)
    (g : U → U → ℝ) (hg0 : ∀ i j, 0 ≤ g i j) (Λ : ℝ) (hg : ∀ i, ∑ k, g i k ≤ Λ)
    (ha : ∀ i j k l, a i j k l ≤ g i k + g i l + g j k + g j l) :
    ∫ ω, biasR p hp0 hp1 clus Γ (μ ω) M ^ 2 ∂P
      ≤ (2 * ((1 / p ^ 4 + 1 / (1 - p) ^ 4) * Y)) ^ 4
        * (256 * c ^ 2 * Λ / Fintype.card U
          + 256 * ((M + 3 * c) * Λ / Fintype.card U) ^ 2) := by
  set N : ℝ := (Fintype.card U : ℝ)
  have hN0 : (0 : ℝ) < N := by simp only [N]; exact_mod_cast hN
  obtain ⟨hXm, hB, hmean⟩ := condMean_centered P p hp0 hp1 clus Γ μ hμ Y hY hΓ4 hN ν hν
  have hW0 : 0 < 1 / p ^ 4 + 1 / (1 - p) ^ 4 := by
    have : (0 : ℝ) < p ^ 4 := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ 4 := pow_pos (by linarith) _
    positivity
  set B := 2 * ((1 / p ^ 4 + 1 / (1 - p) ^ 4) * Y)
  have hB0 : 0 < B := by positivity
  obtain ⟨i₀⟩ : Nonempty U := Fintype.card_pos_iff.mp hN
  have hΛ : 0 ≤ Λ := (Finset.sum_nonneg fun k _ => hg0 i₀ k).trans (hg i₀)
  set Z := condMean p hp0 hp1 clus Γ μ
  set X : U → Ω → ℝ := fun i ω => Z i ω - ν
  have hZm : ∀ i, Measurable (Z i) := measurable_condMean p hp0 hp1 clus Γ μ hμ
  set w := centW (depA Γ)
  have hQ := integral_quadForm_sq_le P X hXm B hB0.le hB w _ _
    (abs_cov4_le_of_mixing P Z hZm ν B hB0 hB a hmix)
    (abs_m2_le_of_mixing P Z hZm ν B hB0 hB a hmix hmean)
  -- kernel bounds
  set ΔA := c * N / M
  have hΔA : 0 ≤ ΔA := by positivity
  have hrowA : ∀ i, ∑ j, depA Γ i j ≤ ΔA := hdeg
  have hcolA : ∀ j, ∑ i, depA Γ i j ≤ ΔA := fun j => by
    simpa only [depA_symm Γ _ j] using hdeg j
  set u : U → U → ℝ := fun i j => depA Γ i j + 3 * ΔA / N
  have hu0 : ∀ i j, 0 ≤ u i j := fun i j => by
    have := depA_nonneg Γ i j; simp only [u]; positivity
  have hwu : ∀ i j, |w i j| ≤ u i j :=
    abs_centW_le (depA Γ) (depA_nonneg Γ) ΔA hrowA hcolA hN
  have hconst : ∑ _j : U, 3 * ΔA / N = 3 * ΔA := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change N * (3 * ΔA / N) = 3 * ΔA
    field_simp
  have hrowu : ∀ i, ∑ j, u i j ≤ 4 * ΔA := fun i => by
    simp only [u]; rw [Finset.sum_add_distrib, hconst]; linarith [hrowA i]
  have hcolu : ∀ j, ∑ i, u i j ≤ 4 * ΔA := fun j => by
    simp only [u]; rw [Finset.sum_add_distrib, hconst]; linarith [hcolA j]
  have hub : ∀ i j, u i j ≤ 1 + 3 * ΔA / N := fun i j => by
    simp only [u]; linarith [depA_le_one Γ i j]
  have hG0 : ∀ i j k l, 0 ≤ g i k + g i l + g j k + g j l := fun i j k l => by
    linarith [hg0 i k, hg0 i l, hg0 j k, hg0 j l]
  -- the two sums
  have hβ : ∑ i, ∑ j, ∑ k, ∑ l, |w i j| * |w k l| * (4 * a i j k l * (B ^ 2 * B ^ 2))
      ≤ 4 * B ^ 4 * (4 * N * (4 * ΔA) ^ 2 * Λ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_quad_decay_le u hu0 (4 * ΔA) (by positivity) hrowu hcolu g hg0 Λ hg) (by positivity))
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    have h1 : |w i j| * |w k l| ≤ u i j * u k l :=
      mul_le_mul (hwu i j) (hwu k l) (abs_nonneg _) (hu0 i j)
    have h2 : |w i j| * |w k l| * a i j k l ≤ u i j * u k l * (g i k + g i l + g j k + g j l) :=
      (mul_le_mul_of_nonneg_left (ha i j k l) (by positivity)).trans
        (mul_le_mul_of_nonneg_right h1 (hG0 i j k l))
    have e : |w i j| * |w k l| * (4 * a i j k l * (B ^ 2 * B ^ 2))
        = 4 * B ^ 4 * (|w i j| * |w k l| * a i j k l) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hγ : ∑ i, ∑ j, |w i j| * (4 * a i i j j * (B * B))
      ≤ 16 * B ^ 2 * (N * (1 + 3 * ΔA / N) * Λ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_pair_decay_le u (1 + 3 * ΔA / N) hub (by positivity) g hg0 Λ hg) (by positivity))
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h2 : a i i j j ≤ 4 * g i j := by linarith [ha i i j j]
    have h3 : |w i j| * a i i j j ≤ u i j * (4 * g i j) :=
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hwu i j) (by linarith [hg0 i j]))
    have e : |w i j| * (4 * a i i j j * (B * B)) = 4 * B ^ 2 * (|w i j| * a i i j j) := by ring
    rw [e]
    calc 4 * B ^ 2 * (|w i j| * a i i j j) ≤ 4 * B ^ 2 * (u i j * (4 * g i j)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 16 * B ^ 2 * (u i j * g i j) := by ring
  have hγ0 : 0 ≤ ∑ i, ∑ j, |w i j| * (4 * a i i j j * (B * B)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      have : 0 ≤ a i i j j := (abs_nonneg _).trans
        (hmix i i j j Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ)
      positivity
  have hQ' : ∫ ω, quadForm w X ω ^ 2 ∂P
      ≤ 4 * B ^ 4 * (4 * N * (4 * ΔA) ^ 2 * Λ) + (16 * B ^ 2 * (N * (1 + 3 * ΔA / N) * Λ)) ^ 2 :=
    hQ.trans (add_le_add hβ (pow_le_pow_left₀ hγ0 hγ 2))
  have hR : ∀ ω, biasR p hp0 hp1 clus Γ (μ ω) M ^ 2 = (M / N ^ 2) ^ 2 * quadForm w X ω ^ 2 :=
    fun ω => by rw [biasR_eq_quadForm p hp0 hp1 clus Γ μ M ν hN ω, mul_pow]
  simp only [hR]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hQ' (by positivity)).trans (le_of_eq ?_)
  simp only [ΔA, B]
  field_simp
  ring

end TheoremSA

/-! ### Theorem SA, asymptotic form -/

section Asymptotic

/-- **Theorem SA (finite-range dependence): `Rₙ = o_p(1)`.** For each `n`, let
[`n` units](hyp:hcard) carry [random potential outcomes](hyp:μ) (measurable, [bounded by
`Y`](hyp:hY)), with [at most four watched clusters](hyp:hΓ4), [rows of `A` summing to at most
`c n/mₙ`](hyp:hdeg) and [`mₙ/n → 0`](hyp:hMn). Suppose [the conditional means `Z̃ᵢ` share a
mean `νₙ`](hyp:hν) (Assumption SA.2(a)) and [pairs `(Z̃ᵢ, Z̃ⱼ)`, `(Z̃ₖ, Z̃ₗ)` with no near cross
pair are independent](hyp:hind), [each unit having at most `Δ` near units](hyp:hnear). Then
`P(|Rₙ| ≥ η) → 0` for every [`η > 0`](hyp:hη). -/
theorem tendsto_prob_biasR_of_depGraph {U C : ℕ → Type*} [∀ n, Fintype (U n)]
    [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (clus : ∀ n, U n → C n) (Γ : ∀ n, U n → Finset (C n))
    (μ : ∀ n, Ω n → U n → (U n → Bool) → ℝ) (hμ : ∀ n i d, Measurable fun ω => μ n ω i d)
    (hcard : ∀ n, Fintype.card (U n) = n) (hΓ4 : ∀ n i, (Γ n i).card ≤ 4)
    (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ n ω k d, |μ n ω k d| ≤ Y)
    (M : ℕ → ℝ) (hMpos : ∀ n, 0 < M n) (hMn : Tendsto (fun n => M n / n) atTop (𝓝 0))
    (c : ℝ) (hc : 0 ≤ c) (hdeg : ∀ n i, ∑ j, depA (Γ n) i j ≤ c * n / M n)
    (ν : ℕ → ℝ) (hν : ∀ n i, ∫ ω, condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω ∂(P n) = ν n)
    (near : ∀ n, U n → U n → Prop) [∀ n, DecidableRel (near n)] (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hnear : ∀ n i, ((Finset.univ.filter (near n i)).card : ℝ) ≤ Δ)
    (hind : ∀ n i j k l, ¬(near n i k ∨ near n i l ∨ near n j k ∨ near n j l) →
      IndepFun (fun ω => (condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω,
          condMean p hp0 hp1 (clus n) (Γ n) (μ n) j ω))
        (fun ω => (condMean p hp0 hp1 (clus n) (Γ n) (μ n) k ω,
          condMean p hp0 hp1 (clus n) (Γ n) (μ n) l ω)) (P n))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => (P n).real
      {ω | η ≤ |biasR p hp0 hp1 (clus n) (Γ n) (μ n ω) (M n)|}) atTop (𝓝 0) := by
  set K := (2 * ((1 / p ^ 4 + 1 / (1 - p) ^ 4) * Y)) ^ 4
  set b : ℕ → ℝ := fun n => K * (128 * c ^ 2 * Δ / n + ((M n + 3 * c) * Δ / n) ^ 2) / η ^ 2
  have hb : Tendsto b atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 128 * c ^ 2 * Δ / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h2 : Tendsto (fun n : ℕ => (M n + 3 * c) * Δ / n) atTop (𝓝 0) := by
      have e : ∀ n : ℕ, (M n + 3 * c) * Δ / n = M n / n * Δ + 3 * c * Δ / n := fun n => by ring
      simp only [e]
      simpa using (hMn.mul_const Δ).add (tendsto_const_div_atTop_nhds_zero_nat (3 * c * Δ))
    have := ((h1.add (h2.pow 2)).const_mul K).div_const (η ^ 2)
    simpa [b] using this
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ hb
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hN : 0 < Fintype.card (U n) := by rw [hcard n]; omega
  refine (prob_abs_biasR_ge_le (P n) p hp0 hp1 (clus n) (Γ n) (μ n) (hμ n) Y hY0 (hY n)
    (hΓ4 n) (M n) hN η hη).trans ?_
  have := integral_biasR_sq_le_of_indep (P n) p hp0 hp1 (clus n) (Γ n) (μ n) (hμ n) Y hY0 (hY n)
    (hΓ4 n) (M n) (hMpos n) hN c hc (by simpa only [hcard n] using hdeg n) (ν n) (hν n)
    (near n) Δ hΔ (hnear n) (hind n)
  rw [hcard n] at this
  exact div_le_div_of_nonneg_right this (by positivity)

/-- Packing: at most `(2h/ρ₀ + 1)²` units of a `ρ₀`-separated set lie within `h` of a unit. -/
lemma card_within_le {U : Type*} [Fintype U] {ρ₀ : ℝ} (hρ : 0 < ρ₀) (h : ℝ) (hh : 0 ≤ h)
    (pos : U → ℝ × ℝ) (hsep : ∀ i j, i ≠ j → ρ₀ ≤ dist (pos i) (pos j)) (i : U) :
    ((Finset.univ.filter fun j => dist (pos i) (pos j) ≤ h).card : ℝ) ≤ (2 * h / ρ₀ + 1) ^ 2 := by
  classical
  set F := Finset.univ.filter fun j => dist (pos i) (pos j) ≤ h
  rw [← card_image_pos pos (injective_of_sep hρ pos hsep) F]
  refine ExperimentLib.Deps.card_ball_le (x := pos i) hρ hh (sep_image pos hsep F) ?_
  intro y hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  rw [Metric.mem_closedBall, dist_comm]
  exact (Finset.mem_filter.mp hj).2

/-- **Theorem SA on a separated set in the plane.** As `tendsto_prob_biasR_of_depGraph`, with
[units at `ρ₀`-separated positions](hyp:hsep) and [conditional means of dependence range
`h`](hyp:hind): `(Z̃ᵢ, Z̃ⱼ)` and `(Z̃ₖ, Z̃ₗ)` are independent once all four cross distances
exceed `h`. Then `Rₙ → 0` in probability whenever [`mₙ/n → 0`](hyp:hMn). -/
theorem tendsto_prob_biasR_of_separated {U C : ℕ → Type*} [∀ n, Fintype (U n)]
    [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (clus : ∀ n, U n → C n) (Γ : ∀ n, U n → Finset (C n))
    (μ : ∀ n, Ω n → U n → (U n → Bool) → ℝ) (hμ : ∀ n i d, Measurable fun ω => μ n ω i d)
    (hcard : ∀ n, Fintype.card (U n) = n) (hΓ4 : ∀ n i, (Γ n i).card ≤ 4)
    (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ n ω k d, |μ n ω k d| ≤ Y)
    (M : ℕ → ℝ) (hMpos : ∀ n, 0 < M n) (hMn : Tendsto (fun n => M n / n) atTop (𝓝 0))
    (c : ℝ) (hc : 0 ≤ c) (hdeg : ∀ n i, ∑ j, depA (Γ n) i j ≤ c * n / M n)
    (ν : ℕ → ℝ) (hν : ∀ n i, ∫ ω, condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω ∂(P n) = ν n)
    (ρ₀ : ℝ) (hρ : 0 < ρ₀) (pos : ∀ n, U n → ℝ × ℝ)
    (hsep : ∀ n i j, i ≠ j → ρ₀ ≤ dist (pos n i) (pos n j)) (h : ℝ) (hh : 0 ≤ h)
    (hind : ∀ n i j k l, h < dist (pos n i) (pos n k) → h < dist (pos n i) (pos n l) →
      h < dist (pos n j) (pos n k) → h < dist (pos n j) (pos n l) →
      IndepFun (fun ω => (condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω,
          condMean p hp0 hp1 (clus n) (Γ n) (μ n) j ω))
        (fun ω => (condMean p hp0 hp1 (clus n) (Γ n) (μ n) k ω,
          condMean p hp0 hp1 (clus n) (Γ n) (μ n) l ω)) (P n))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => (P n).real
      {ω | η ≤ |biasR p hp0 hp1 (clus n) (Γ n) (μ n ω) (M n)|}) atTop (𝓝 0) := by
  classical
  exact tendsto_prob_biasR_of_depGraph P p hp0 hp1 clus Γ μ hμ hcard hΓ4 Y hY0 hY M hMpos hMn c hc
    hdeg ν hν (fun n i j => dist (pos n i) (pos n j) ≤ h) ((2 * h / ρ₀ + 1) ^ 2)
    (by positivity) (fun n i => card_within_le hρ h hh (pos n) (hsep n) i)
    (fun n i j k l hn => by
      simp only [not_or, not_le] at hn
      exact hind n i j k l hn.1 hn.2.1 hn.2.2.1 hn.2.2.2) η hη

lemma min4_le_sum {α : ℝ → ℝ} (hα0 : ∀ s, 0 ≤ α s) (x y z t : ℝ) :
    α (min (min x y) (min z t)) ≤ α x + α y + α z + α t := by
  have := hα0 x; have := hα0 y; have := hα0 z; have := hα0 t
  rcases min_choice x y with h1 | h1 <;> rcases min_choice z t with h2 | h2 <;>
    rcases min_choice (min x y) (min z t) with h3 | h3 <;> rw [h3] <;>
    (first | rw [h1] | rw [h2]) <;> linarith

/-- **Theorem SA under α-mixing (Leung's setting).** As `tendsto_prob_biasR_of_separated`, but the
conditional means are only [α-mixing](hyp:hmix): for any events `S, T` of `(Z̃ᵢ, Z̃ⱼ)` and
`(Z̃ₖ, Z̃ₗ)`, `|P(S ∩ T) − P(S)P(T)| ≤ α̃(ρ({i,j},{k,l}))` with `ρ` the minimum cross distance, for
[`α̃ ≥ 0` nonincreasing](hyp:hα0,hanti) with [`∑ₛ (s+1) α̃(s) < ∞`](hyp:hS). This is implied by
Leung's Assumption SA.1 (`α̃(r) = ᾱ(2,2,r) ≤ 4^ς α̂(r)`, and `r ≤ r^{2ς+1}`). Then `Rₙ → 0`
in probability whenever [`mₙ/n → 0`](hyp:hMn). -/
theorem tendsto_prob_biasR_of_mixing {U C : ℕ → Type*} [∀ n, Fintype (U n)]
    [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (clus : ∀ n, U n → C n) (Γ : ∀ n, U n → Finset (C n))
    (μ : ∀ n, Ω n → U n → (U n → Bool) → ℝ) (hμ : ∀ n i d, Measurable fun ω => μ n ω i d)
    (hcard : ∀ n, Fintype.card (U n) = n) (hΓ4 : ∀ n i, (Γ n i).card ≤ 4)
    (Y : ℝ) (hY0 : 0 < Y) (hY : ∀ n ω k d, |μ n ω k d| ≤ Y)
    (M : ℕ → ℝ) (hMpos : ∀ n, 0 < M n) (hMn : Tendsto (fun n => M n / n) atTop (𝓝 0))
    (c : ℝ) (hc : 0 ≤ c) (hdeg : ∀ n i, ∑ j, depA (Γ n) i j ≤ c * n / M n)
    (ν : ℕ → ℝ) (hν : ∀ n i, ∫ ω, condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω ∂(P n) = ν n)
    (ρ₀ : ℝ) (hρ : 0 < ρ₀) (pos : ∀ n, U n → ℝ × ℝ)
    (hsep : ∀ n i j, i ≠ j → ρ₀ ≤ dist (pos n i) (pos n j))
    (α : ℝ → ℝ) (hα0 : ∀ s, 0 ≤ α s) (hanti : Antitone α) (Sα : ℝ)
    (hS : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * α s ≤ Sα)
    (hmix : ∀ n i j k l (S T : Set (ℝ × ℝ)), MeasurableSet S → MeasurableSet T →
      |(P n).real ((fun ω => (condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω,
            condMean p hp0 hp1 (clus n) (Γ n) (μ n) j ω)) ⁻¹' S
          ∩ (fun ω => (condMean p hp0 hp1 (clus n) (Γ n) (μ n) k ω,
            condMean p hp0 hp1 (clus n) (Γ n) (μ n) l ω)) ⁻¹' T)
        - (P n).real ((fun ω => (condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω,
            condMean p hp0 hp1 (clus n) (Γ n) (μ n) j ω)) ⁻¹' S)
          * (P n).real ((fun ω => (condMean p hp0 hp1 (clus n) (Γ n) (μ n) k ω,
            condMean p hp0 hp1 (clus n) (Γ n) (μ n) l ω)) ⁻¹' T)|
        ≤ α (min (min (dist (pos n i) (pos n k)) (dist (pos n i) (pos n l)))
              (min (dist (pos n j) (pos n k)) (dist (pos n j) (pos n l)))))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => (P n).real
      {ω | η ≤ |biasR p hp0 hp1 (clus n) (Γ n) (μ n ω) (M n)|}) atTop (𝓝 0) := by
  set Λ := 4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * Sα
  set K := (2 * ((1 / p ^ 4 + 1 / (1 - p) ^ 4) * Y)) ^ 4
  set b : ℕ → ℝ := fun n =>
    K * (256 * c ^ 2 * Λ / n + 256 * ((M n + 3 * c) * Λ / n) ^ 2) / η ^ 2
  have hb : Tendsto b atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 256 * c ^ 2 * Λ / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h2 : Tendsto (fun n : ℕ => (M n + 3 * c) * Λ / n) atTop (𝓝 0) := by
      have e : ∀ n : ℕ, (M n + 3 * c) * Λ / n = M n / n * Λ + 3 * c * Λ / n := fun n => by ring
      simp only [e]
      simpa using (hMn.mul_const Λ).add (tendsto_const_div_atTop_nhds_zero_nat (3 * c * Λ))
    have := ((h1.add ((h2.pow 2).const_mul 256)).const_mul K).div_const (η ^ 2)
    simpa [b] using this
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ hb
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hN : 0 < Fintype.card (U n) := by rw [hcard n]; omega
  refine (prob_abs_biasR_ge_le (P n) p hp0 hp1 (clus n) (Γ n) (μ n) (hμ n) Y hY0.le (hY n)
    (hΓ4 n) (M n) hN η hη).trans ?_
  have := integral_biasR_sq_le_of_mixing (P n) p hp0 hp1 (clus n) (Γ n) (μ n) (hμ n) Y hY0 (hY n)
    (hΓ4 n) (M n) (hMpos n) hN c hc (by simpa only [hcard n] using hdeg n) (ν n) (hν n)
    _ (hmix n) (fun i k => α (dist (pos n i) (pos n k))) (fun i k => hα0 _) Λ
    (fun i => decay_sum_le hρ (pos n) (hsep n) α hα0 hanti Sα hS i)
    (fun i j k l => min4_le_sum hα0 _ _ _ _)
  rw [hcard n] at this
  exact div_le_div_of_nonneg_right this (by positivity)

end Asymptotic


end ExperimentLib.Leung

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Leung

@[deprecated (since := "2026-12-13")] alias leung_theoremSA_fixed := integral_biasR_sq_le_of_indep
@[deprecated (since := "2026-12-13")]
alias leung_theoremSA_mixing_fixed := integral_biasR_sq_le_of_mixing
@[deprecated (since := "2026-12-13")] alias leung_theoremSA_a := integral_hac_eq_of_cover
@[deprecated (since := "2026-12-13")] alias leung_theoremSA_b := var_hac_le
@[deprecated (since := "2026-12-13")]
alias leung_theoremSA_depGraph := tendsto_prob_biasR_of_depGraph
@[deprecated (since := "2026-12-13")] alias leung_theoremSA := tendsto_prob_biasR_of_separated
@[deprecated (since := "2026-12-13")] alias leung_theoremSA_mixing := tendsto_prob_biasR_of_mixing

end ExperimentLib.Leung
