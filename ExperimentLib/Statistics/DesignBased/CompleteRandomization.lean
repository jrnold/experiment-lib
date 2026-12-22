module

public import Causalean.Experimentation.TwoStageInterference.CompleteRandomization
public import PaperLib.Statistics.SurveySampling.BlockDesign

/-!
# Complete randomization

The bridge between Causalean's `FiniteDesign` presentation of complete randomization and
PaperLib's `Measure` presentation, and the facts about the completely randomized design on
`U → Bool`.

Causalean's `completeRandomization n₁ hn` is the uniform `FiniteDesign` on the subtype
`{S : Finset U // S.card = n₁}`; PaperLib's `uniformSubsetMeasure U n₁` is the uniform
probability measure on the same sets, viewed inside `Finset U`. They describe the same design, so
expectations and variances agree. Through this bridge, PaperLib's survey-sampling results
(inclusion moments up to order four, the exact variance of a sample total, the Horvitz–Thompson
and difference-in-means variances, see [cochran1977]) apply to statements made with Causalean's
design-based API. Causalean's `crdOn K hK` is the same design pushed to `U → Bool`.

## Main results

* `E_completeRandomization_eq_integral`, `Var_completeRandomization_eq_variance`: the two
  presentations have the same expectations and variances.
* `E_crdOn`: expectations under `crdOn` are expectations over the uniform `K`-subset;
  `E_crdOn_eq_integral`: the same, as an integral against `uniformSubsetMeasure`.
* `E_crdOn_prod`: `E[∏_{a ∈ A} z_a] = K^{(|A|)} / N^{(|A|)}` (falling factorials), PaperLib's
  `jointInclusionProb_uniformSubsetMeasure_eq_descFactorial` read through the bridge.
* `crdOn_prob`, `crdOn_prob_pair`: `P(z_i) = K/N`, `P(z_i ∧ z_j) = K(K-1)/(N(N-1))`.
* `Var_crdOn_linear`: `Var(Σ_j c_j z_j) = K(N-K)/(N(N-1)) · Σ_j (c_j - c̄)²`, PaperLib's
  `variance_sampleTotal_uniformSubsetMeasure` read through the bridge; `Var_crdOn_linear'` is the
  `(N Σ c² - (Σ c)²)` form the papers use.

## Implementation notes

Before this file, three paper folders defined the design again (`crd` in YuAiroldiBorgsChayes,
`balancedDesign` in EcklesKarrerUgander, `crUnits` in Core/Dyadic) and two proved the variance
of a linear statistic by hand (YuAiroldiBorgsChayes `var_crd_lin`; CortezEichhornYu's
multi-stage form).

## References

* [cochran1977]
-/

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased Causalean.Experimentation.TwoStageInterference

namespace ExperimentLib.Statistics.DesignBased

variable {U : Type*} [Fintype U]

/-- The integral of any real function against `uniformSubsetMeasure U q` is the average over the
`q`-subsets. (PaperLib proves this as a private lemma.) -/
theorem integral_uniformSubsetMeasure_eq_sum (q : ℕ) (g : Finset U → ℝ) :
    ∫ S, g S ∂(uniformSubsetMeasure U q) =
      (Nat.choose (Fintype.card U) q : ℝ)⁻¹ * ∑ S ∈ Finset.univ.powersetCard q, g S := by
  classical
  rw [uniformSubsetMeasure_def, integral_fintype Integrable.of_finite]
  have hcard : #((Finset.univ : Finset U).powersetCard q) = Nat.choose (Fintype.card U) q := by
    simp [Finset.card_powersetCard]
  have hmass : ∀ S : Finset U,
      (uniformOn ((Finset.univ : Finset U).powersetCard q : Set (Finset U))).real {S} =
        if S ∈ (Finset.univ : Finset U).powersetCard q then
          (Nat.choose (Fintype.card U) q : ℝ)⁻¹
        else 0 := by
    intro S
    rw [Measure.real,
      show ({S} : Set (Finset U)) = (({S} : Finset (Finset U)) : Set (Finset U)) by simp,
      uniformOn_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      hcard]
    by_cases hS : S ∈ (Finset.univ : Finset U).powersetCard q
    · have hinter : (Finset.univ : Finset U).powersetCard q ∩ {S} = {S} :=
        Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hS)
      rw [hinter]; simp [hS, div_eq_inv_mul]
    · simp [hS]
  calc ∑ S : Finset U,
          (uniformOn ((Finset.univ : Finset U).powersetCard q : Set (Finset U))).real {S} • g S
      = ∑ S : Finset U, if S ∈ (Finset.univ : Finset U).powersetCard q then
          (Nat.choose (Fintype.card U) q : ℝ)⁻¹ * g S else 0 :=
        Finset.sum_congr rfl fun S _ ↦ by rw [smul_eq_mul, hmass S]; split_ifs <;> simp
    _ = ∑ S ∈ (Finset.univ : Finset U).powersetCard q,
          (Nat.choose (Fintype.card U) q : ℝ)⁻¹ * g S := by
        rw [← Finset.sum_filter]; congr 1; ext S; simp
    _ = (Nat.choose (Fintype.card U) q : ℝ)⁻¹ *
          ∑ S ∈ (Finset.univ : Finset U).powersetCard q, g S := by rw [Finset.mul_sum]

/-- **The bridge.** Causalean's complete randomization and PaperLib's uniform subset measure are
the same design: [the expectation of `g` of the treated set under
`completeRandomization n₁`](goal) is [its integral against
`uniformSubsetMeasure U n₁`](goal). -/
theorem E_completeRandomization_eq_integral (n₁ : ℕ) (hn : n₁ ≤ Fintype.card U)
    (g : Finset U → ℝ) :
    (completeRandomization n₁ hn).E (fun S => g S.val) = ∫ S, g S ∂(uniformSubsetMeasure U n₁) := by
  classical
  rw [integral_uniformSubsetMeasure_eq_sum]
  unfold FiniteDesign.E completeRandomization
  simp only
  rw [← Finset.mul_sum, completeRandomization_card, one_div]
  congr 1
  exact (Finset.sum_subtype _ (fun S => by simp [Finset.mem_powersetCard]) g).symm

/-- Variances agree too: [the design variance of `g` of the treated set under
`completeRandomization n₁`](goal) is [its variance under `uniformSubsetMeasure U n₁`](goal). -/
theorem Var_completeRandomization_eq_variance (n₁ : ℕ) (hn : n₁ ≤ Fintype.card U)
    (g : Finset U → ℝ) :
    (completeRandomization n₁ hn).Var (fun S => g S.val) =
      variance g (uniformSubsetMeasure U n₁) := by
  classical
  have := isProbabilityMeasure_uniformSubsetMeasure hn
  have hmeas : AEMeasurable g (uniformSubsetMeasure U n₁) := by
    have : Measurable g := by
      intro s _
      have hfin : (g ⁻¹' s).Finite := Set.toFinite _
      exact hfin.measurableSet
    exact this.aemeasurable
  rw [variance_eq_integral hmeas, FiniteDesign.Var,
    E_completeRandomization_eq_integral n₁ hn g,
    ← E_completeRandomization_eq_integral n₁ hn (fun S => (g S - ∫ T, g T ∂_) ^ 2)]

/-! ### Complete randomization on `U → Bool` -/

variable [DecidableEq U]

/-- Expectations under [`crdOn K`](hyp:K,hK) are [expectations over the uniform `K`-subset of
`g` of its indicator vector](goal). -/
theorem E_crdOn (K : ℕ) (hK : K ≤ Fintype.card U) (g : (U → Bool) → ℝ) :
    (crdOn K hK).E g =
      (completeRandomization K hK).E (fun S => g (fun i => decide (i ∈ S.val))) := by
  rw [crdOn, FiniteDesign.E_map]; rfl

/-- Expectations under [`crdOn K`](hyp:K,hK) are [integrals against
`uniformSubsetMeasure U K`](goal). -/
theorem E_crdOn_eq_integral (K : ℕ) (hK : K ≤ Fintype.card U) (g : (U → Bool) → ℝ) :
    (crdOn K hK).E g = ∫ S, g (fun i => decide (i ∈ S)) ∂(uniformSubsetMeasure U K) := by
  rw [E_crdOn, E_completeRandomization_eq_integral K hK (fun S => g (fun i => decide (i ∈ S)))]

/-- Variances under [`crdOn K`](hyp:K,hK) are [variances under
`uniformSubsetMeasure U K`](goal). -/
theorem Var_crdOn_eq_variance (K : ℕ) (hK : K ≤ Fintype.card U) (g : (U → Bool) → ℝ) :
    (crdOn K hK).Var g = variance (fun S : Finset U => g (fun i => decide (i ∈ S)))
      (uniformSubsetMeasure U K) := by
  rw [← Var_completeRandomization_eq_variance K hK, FiniteDesign.Var, FiniteDesign.Var,
    E_crdOn, E_crdOn]

/-- **Product moments of complete randomization.** Under [`crdOn K`](hyp:K,hK), [the product of
the treatment indicators of any set `A` of units](hyp:A) has [expectation
`K(K-1)⋯(K-|A|+1) / (N(N-1)⋯(N-|A|+1))`](goal). -/
theorem E_crdOn_prod (K : ℕ) (hK : K ≤ Fintype.card U) (A : Finset U) :
    (crdOn K hK).E (fun z => ∏ a ∈ A, (if z a = true then (1 : ℝ) else 0)) =
      (K.descFactorial A.card : ℝ) / ((Fintype.card U).descFactorial A.card : ℝ) := by
  rw [E_crdOn_eq_integral, ← jointInclusionProb_uniformSubsetMeasure_eq_descFactorial hK rfl,
    jointInclusionProb_def, ← integral_indicator_one (Set.toFinite _).measurableSet]
  congr 1
  funext S
  simp [Finset.prod_boole, Set.indicator_apply, Finset.subset_iff]

/-- **First-order inclusion probability**, for any Boolean test: [each unit is treated with
probability `K/N`](goal) under [`crdOn K`](hyp:K,hK). -/
theorem crdOn_prob (K : ℕ) (hK : K ≤ Fintype.card U) (i : U) :
    (crdOn K hK).E (fun z => if z i = true then (1 : ℝ) else 0) = (K : ℝ) / Fintype.card U :=
  crdOn_mean K hK i

/-- **Second-order inclusion probability**: [two distinct units](hyp:hij) are [jointly treated
with probability `K(K-1)/(N(N-1))`](goal) under [`crdOn K`](hyp:K,hK). -/
theorem crdOn_prob_pair (K : ℕ) (hK : K ≤ Fintype.card U) {i j : U} (hij : i ≠ j) :
    (crdOn K hK).E (fun z => if z i = true ∧ z j = true then (1 : ℝ) else 0) =
      ((K : ℝ) * ((K : ℝ) - 1)) / ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1)) := by
  rw [← crdOn_pair K hK i j hij]
  refine FiniteDesign.E_congr _ fun z => ?_
  by_cases hi : z i = true <;> by_cases hj : z j = true <;> simp [FiniteDesign.ind, hi, hj]

/-- **Variance of a linear statistic under complete randomization.** Under [`crdOn K` with
`N ≥ 2`](hyp:hK,hN), [`Var(Σ_j c_j z_j) = K(N-K)/(N(N-1)) · Σ_j (c_j - c̄)²`](goal). This is
PaperLib's `variance_sampleTotal_uniformSubsetMeasure` read through the bridge. -/
theorem Var_crdOn_linear (K : ℕ) (hK : K ≤ Fintype.card U) (hN : 2 ≤ Fintype.card U)
    (c : U → ℝ) :
    (crdOn K hK).Var (fun z => ∑ j, c j * (if z j = true then (1 : ℝ) else 0)) =
      ((K : ℝ) * ((Fintype.card U : ℝ) - K) /
        ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1))) *
        ∑ u : U, (c u - (Fintype.card U : ℝ)⁻¹ * ∑ j : U, c j) ^ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK1
  · -- Nobody is treated: the statistic is the constant `0` on the support.
    simp only [Nat.cast_zero, zero_mul, zero_div]
    have h0 : ∀ S : {S : Finset U // S.card = 0},
        (∑ j, c j * (if decide (j ∈ S.val) = true then (1 : ℝ) else 0)) = 0 := by
      intro S
      have hS : S.val = ∅ := Finset.card_eq_zero.mp S.property
      simp [hS]
    rw [FiniteDesign.Var, E_crdOn, E_crdOn]
    have hE : (completeRandomization 0 hK).E
        (fun S => ∑ j, c j * (if decide (j ∈ S.val) = true then (1 : ℝ) else 0)) = 0 := by
      rw [FiniteDesign.E_congr _ h0, FiniteDesign.E_const]
    simp only [hE, h0, sub_zero]
    simp
  · rw [Var_crdOn_eq_variance]
    have hN' : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hN
    have h0 : (Fintype.card U : ℝ) ≠ 0 := by linarith
    have h1 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
    have hsq : ∑ u : U, (c u - (Fintype.card U : ℝ)⁻¹ * ∑ j : U, c j) ^ 2 =
        ∑ j, c j ^ 2 - (Fintype.card U : ℝ)⁻¹ * (∑ j, c j) ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
      ring
    have h : variance (fun S : Finset U => ∑ i ∈ S, c i) (uniformSubsetMeasure U K) =
        ((K : ℝ) * ((Fintype.card U : ℝ) - K) /
          ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1))) *
          ∑ u : U, (c u - (Fintype.card U : ℝ)⁻¹ * ∑ j : U, c j) ^ 2 := by
      refine (variance_sampleTotal_uniformSubsetMeasure hN hK1 hK c).trans ?_
      rw [hsq]
      field_simp
    rw [← h]
    congr 1
    funext S
    simp only [decide_eq_true_eq, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- `Var_crdOn_linear` in the form the papers use: with `p = K/N`,
[`Var(Σ_j c_j z_j) = p(1-p)/(N-1) · (N Σ_j c_j² - (Σ_j c_j)²)`](goal), under [`crdOn K` with
`N ≥ 2`](hyp:hK,hN). -/
theorem Var_crdOn_linear' (K : ℕ) (hK : K ≤ Fintype.card U) (hN : 2 ≤ Fintype.card U)
    (c : U → ℝ) :
    (crdOn K hK).Var (fun z => ∑ j, c j * (if z j = true then (1 : ℝ) else 0)) =
      (K : ℝ) / Fintype.card U * (1 - (K : ℝ) / Fintype.card U) / ((Fintype.card U : ℝ) - 1) *
        ((Fintype.card U : ℝ) * ∑ j, c j ^ 2 - (∑ j, c j) ^ 2) := by
  rw [Var_crdOn_linear K hK hN c]
  have hN' : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hN
  have h0 : (Fintype.card U : ℝ) ≠ 0 := by linarith
  have h1 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  have hsq : ∑ u : U, (c u - (Fintype.card U : ℝ)⁻¹ * ∑ j : U, c j) ^ 2 =
      ∑ j, c j ^ 2 - (Fintype.card U : ℝ)⁻¹ * (∑ j, c j) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  rw [hsq]
  field_simp

end ExperimentLib.Statistics.DesignBased


/-! ### Deprecated names from the former `Foundations/` folder -/

namespace ExperimentLib.Foundations.DesignBased

@[deprecated (since := "2026-12-13")]
alias integral_uniformSubsetMeasure_eq_sum :=
  ExperimentLib.Statistics.DesignBased.integral_uniformSubsetMeasure_eq_sum
@[deprecated (since := "2026-12-13")]
alias E_completeRandomization_eq_integral :=
  ExperimentLib.Statistics.DesignBased.E_completeRandomization_eq_integral
@[deprecated (since := "2026-12-13")]
alias Var_completeRandomization_eq_variance :=
  ExperimentLib.Statistics.DesignBased.Var_completeRandomization_eq_variance
@[deprecated (since := "2026-12-13")]
alias E_crdOn := ExperimentLib.Statistics.DesignBased.E_crdOn
@[deprecated (since := "2026-12-13")]
alias E_crdOn_eq_integral := ExperimentLib.Statistics.DesignBased.E_crdOn_eq_integral
@[deprecated (since := "2026-12-13")]
alias Var_crdOn_eq_variance := ExperimentLib.Statistics.DesignBased.Var_crdOn_eq_variance
@[deprecated (since := "2026-12-13")]
alias E_crdOn_prod := ExperimentLib.Statistics.DesignBased.E_crdOn_prod
@[deprecated (since := "2026-12-13")]
alias crdOn_prob := ExperimentLib.Statistics.DesignBased.crdOn_prob
@[deprecated (since := "2026-12-13")]
alias crdOn_prob_pair := ExperimentLib.Statistics.DesignBased.crdOn_prob_pair
@[deprecated (since := "2026-12-13")]
alias Var_crdOn_linear := ExperimentLib.Statistics.DesignBased.Var_crdOn_linear
@[deprecated (since := "2026-12-13")]
alias Var_crdOn_linear' := ExperimentLib.Statistics.DesignBased.Var_crdOn_linear'

end ExperimentLib.Foundations.DesignBased
