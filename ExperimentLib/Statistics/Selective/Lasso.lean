module

public import ExperimentLib.Statistics.Selective.Coverage
public import ExperimentLib.Statistics.Regression.LassoSelection

/-!
# Exact post-selection inference for the lasso

Combines the polyhedral form of the lasso selection event
(`ExperimentLib.Statistics.Regression.LassoSelection`) with the truncated-Gaussian pivot
(`ExperimentLib.Statistics.Selective.Polyhedral`) [leesunsuntaylor2016, Sections 4 to 6].

The lasso event `{(Ê, ŝ) = (E, s)}` is `{A₁y ≤ b₁, A₀y < b₀}`, not the closed polyhedron
`{Ay ≤ b}`. The two differ only on `{A₀y = b₀}`, which is null when every row `a` of `A₀` has
`aᵀSa > 0`. Under that condition the pivot and the confidence interval keep their exact
conditional guarantees given the lasso event itself.

## Main results

* `lassoSelects_ae_eq_polyhedron`: the lasso event and the closed polyhedron agree a.s.
* `lasso_signs_pivot_uniform`: the pivot is uniform given `(Ê, ŝ) = (E, s)`.
* `lasso_model_coverage`: the interval obtained by conditioning on `Ê = E` only (union over the
  `2^|E|` sign vectors with `V⁰ₛ(z) ≥ 0`) covers `ηᵀμ` with conditional probability exactly
  `1 - α` [leesunsuntaylor2016, Theorem 6.1, corrected].

The lasso results assume `aᵀSa > 0` for every row `a` of `A₀`, which fails when `A₀ = 0`
(columns of `X_E` spanning `ℝⁿ`, such as `|E| = n < p`); then the inactive constraint is
deterministic.

## References

* [leesunsuntaylor2016].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Matrix Filter
open scoped ENNReal

namespace ExperimentLib
namespace Statistics
namespace Selective

open ExperimentLib.Probability ExperimentLib.Statistics.Regression

variable {o ι : Type*} [Fintype o] [Fintype ι] [DecidableEq ι] [DecidableEq o]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The stacked lasso constraints `A = [A₀; A₁]`. -/
noncomputable def lassoA (X : Matrix o ι ℝ) (E : Finset ι) (lam : ℝ) (s : E → ℝ) :
    Matrix (({i // i ∉ E} ⊕ {i // i ∉ E}) ⊕ E) o ℝ :=
  fromRows (lassoA0 X E lam) (lassoA1 X E s)

/-- The stacked lasso offsets `b = [b₀; b₁]`. -/
noncomputable def lassoB (X : Matrix o ι ℝ) (E : Finset ι) (lam : ℝ) (s : E → ℝ) :
    ({i // i ∉ E} ⊕ {i // i ∉ E}) ⊕ E → ℝ :=
  Sum.elim (lassoB0 X E s) (lassoB1 X E lam s)

omit [Fintype o] [Fintype ι] [DecidableEq ι] [DecidableEq o] in
private theorem measure_and_congr {p q r : Ω → Prop} (h : {ω | p ω} =ᵐ[P] {ω | q ω}) :
    P {ω | p ω ∧ r ω} = P {ω | q ω ∧ r ω} :=
  measure_congr (h.inter (EventuallyEqSet.rfl (s := {ω | r ω})))

/-- A linear functional of a Gaussian vector with positive variance has no atoms. -/
theorem measure_dotProduct_eq_zero {y : Ω → EuclideanSpace ℝ o} (hym : Measurable y)
    {μ : EuclideanSpace ℝ o} {S : Matrix o o ℝ} (hS : S.PosSemidef)
    (hy : HasLaw y (multivariateGaussian μ S) P) (a : o → ℝ) (ha : 0 < a ⬝ᵥ S *ᵥ a) (β : ℝ) :
    P {ω | a ⬝ᵥ (y ω).ofLp = β} = 0 := by
  have hv : (a ⬝ᵥ S *ᵥ a).toNNReal ≠ 0 := by simpa using ha
  have := nullSingletonClass_gaussianReal (μ := a ⬝ᵥ μ.ofLp) hv
  have hm : Measurable fun ω ↦ a ⬝ᵥ (y ω).ofLp := by simp only [dotProduct]; fun_prop
  have h := map_dotProduct_of_hasLaw hS hy a
  rw [show {ω | a ⬝ᵥ (y ω).ofLp = β} = (fun ω ↦ a ⬝ᵥ (y ω).ofLp) ⁻¹' {β} from rfl,
    ← Measure.map_apply hm (measurableSet_singleton β), h]
  exact measure_singleton β

/-- A linear functional of a Gaussian vector either has no atom at `β` or is a.s. at least `β`
(when `aᵀSa = 0` it is a.s. the constant `aᵀμ`). -/
theorem measure_dotProduct_eq_zero_or_lt_zero {y : Ω → EuclideanSpace ℝ o} (hym : Measurable y)
    {μ : EuclideanSpace ℝ o} {S : Matrix o o ℝ} (hS : S.PosSemidef)
    (hy : HasLaw y (multivariateGaussian μ S) P) (a : o → ℝ) (β : ℝ) :
    P {ω | a ⬝ᵥ (y ω).ofLp = β} = 0 ∨ P {ω | a ⬝ᵥ (y ω).ofLp < β} = 0 := by
  rcases lt_or_ge 0 (a ⬝ᵥ S *ᵥ a) with ha | ha
  · exact Or.inl (measure_dotProduct_eq_zero hym hS hy a ha β)
  have hm : Measurable fun ω ↦ a ⬝ᵥ (y ω).ofLp := by simp only [dotProduct]; fun_prop
  have h := map_dotProduct_of_hasLaw hS hy a
  rw [Real.toNNReal_eq_zero.2 ha, gaussianReal_zero_var] at h
  have key : ∀ B : Set ℝ, MeasurableSet B →
      P {ω | a ⬝ᵥ (y ω).ofLp ∈ B} = Measure.dirac (a ⬝ᵥ μ.ofLp) B := fun B hB ↦ by
    rw [← h, Measure.map_apply hm hB]; rfl
  rcases lt_or_ge (a ⬝ᵥ μ.ofLp) β with hlt | hge
  · left
    have := key {β} (measurableSet_singleton β)
    simp only [mem_singleton_iff] at this
    rw [this, Measure.dirac_apply' _ (measurableSet_singleton β)]
    simp [hlt.ne]
  · right
    have := key (Iio β) measurableSet_Iio
    simp only [mem_Iio] at this
    rw [this, Measure.dirac_apply' _ measurableSet_Iio]
    simp [not_lt.2 hge]

/-- **The lasso event is a.s. the closed polyhedron when the inactive boundary is null.** -/
theorem lassoSelects_ae_eq_polyhedron_of_null {y : Ω → EuclideanSpace ℝ o}
    (X : Matrix o ι ℝ) (E : Finset ι) {lam : ℝ}
    (hlam : 0 < lam) (hG : IsUnit (activeGram X E).det) {s : E → ℝ} (hs : ∀ i, |s i| = 1)
    (hb : ∀ k, P {ω | lassoA0 X E lam k ⬝ᵥ (y ω).ofLp = lassoB0 X E s k} = 0) :
    {ω | LassoSelects X lam (y ω).ofLp E s} =ᵐ[P]
      {ω | ∀ j, (lassoA X E lam s *ᵥ (y ω).ofLp) j ≤ lassoB X E lam s j} := by
  have hsub : {ω | LassoSelects X lam (y ω).ofLp E s} ⊆
      {ω | ∀ j, (lassoA X E lam s *ᵥ (y ω).ofLp) j ≤ lassoB X E lam s j} := by
    intro ω hω
    rw [mem_ofPred_eq, lassoSelects_iff_polyhedron X E hlam hG hs] at hω
    rintro (k | i)
    · simpa [lassoA, lassoB] using (hω.2 k).le
    · simpa [lassoA, lassoB] using hω.1 i
  have hnull : P ({ω | ∀ j, (lassoA X E lam s *ᵥ (y ω).ofLp) j ≤ lassoB X E lam s j} \
      {ω | LassoSelects X lam (y ω).ofLp E s}) = 0 := by
    refine measure_mono_null (t := ⋃ k, {ω | lassoA0 X E lam k ⬝ᵥ (y ω).ofLp = lassoB0 X E s k})
      ?_ (measure_iUnion_null hb)
    intro ω ⟨hC, hL⟩
    rw [mem_ofPred_eq, lassoSelects_iff_polyhedron X E hlam hG hs] at hL
    have h1 : ∀ i, (lassoA1 X E s *ᵥ (y ω).ofLp) i ≤ lassoB1 X E lam s i := fun i ↦ by
      simpa [lassoA, lassoB] using hC (Sum.inr i)
    have h0 : ∀ k, (lassoA0 X E lam *ᵥ (y ω).ofLp) k ≤ lassoB0 X E s k := fun k ↦ by
      simpa [lassoA, lassoB] using hC (Sum.inl k)
    push Not at hL
    obtain ⟨k, hk⟩ := hL h1
    exact mem_iUnion.2 ⟨k, le_antisymm (h0 k) hk⟩
  exact (ae_subset.2 (by rw [sdiff_eq_empty.2 hsub, measure_empty])).antisymm (ae_subset.2 hnull)

/-- **The lasso event is a.s. the closed polyhedron.** If every row `a` of `A₀` has `aᵀSa > 0`,
or is zero with a nonzero offset `b₀`, then `{(Ê, ŝ) = (E, s)}` and `{Ay ≤ b}` differ by a null set.
The second case covers models whose columns span `ℝⁿ`, such as `|E| = n < p`: there `I - P_E = 0`,
so `A₀ = 0` and the inactive constraint `0 < b₀` does not depend on `y`. -/
theorem lassoSelects_ae_eq_polyhedron {y : Ω → EuclideanSpace ℝ o} (hym : Measurable y)
    {μ : EuclideanSpace ℝ o} {S : Matrix o o ℝ} (hS : S.PosSemidef)
    (hy : HasLaw y (multivariateGaussian μ S) P) (X : Matrix o ι ℝ) (E : Finset ι) {lam : ℝ}
    (hlam : 0 < lam) (hG : IsUnit (activeGram X E).det) {s : E → ℝ} (hs : ∀ i, |s i| = 1)
    (hA0 : ∀ k, 0 < lassoA0 X E lam k ⬝ᵥ S *ᵥ lassoA0 X E lam k ∨
      lassoA0 X E lam k = 0 ∧ lassoB0 X E s k ≠ 0) :
    {ω | LassoSelects X lam (y ω).ofLp E s} =ᵐ[P]
      {ω | ∀ j, (lassoA X E lam s *ᵥ (y ω).ofLp) j ≤ lassoB X E lam s j} :=
  lassoSelects_ae_eq_polyhedron_of_null X E hlam hG hs fun k ↦ by
    rcases hA0 k with h | ⟨h, hb⟩
    · exact measure_dotProduct_eq_zero hym hS hy _ h _
    · simp [h, hb.symm]

/-- **The pivot is uniform given the lasso's model and signs** [leesunsuntaylor2016, Theorems 4.3
and 5.2 combined], with no condition on `A₀`. Each inactive row either has a null boundary
`{aᵀy = b₀ₖ}`, or `aᵀy` is a.s. at least `b₀ₖ`; in the second case the event is null and both
sides vanish, otherwise the event is a.s. the closed polyhedron. -/
theorem lasso_signs_pivot_uniform [IsProbabilityMeasure P] {y : Ω → EuclideanSpace ℝ o}
    (hym : Measurable y) {μ : EuclideanSpace ℝ o} {S : Matrix o o ℝ} (hS : S.PosSemidef)
    (hy : HasLaw y (multivariateGaussian μ S) P) (η : o → ℝ) (hη : 0 < η ⬝ᵥ S *ᵥ η)
    (X : Matrix o ι ℝ) (E : Finset ι) {lam : ℝ} (hlam : 0 < lam)
    (hG : IsUnit (activeGram X E).det) {s : E → ℝ} (hs : ∀ i, |s i| = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    P {ω | LassoSelects X lam (y ω).ofLp E s ∧
        truncCdf (gaussianReal (η ⬝ᵥ μ.ofLp) (η ⬝ᵥ S *ᵥ η).toNNReal)
          (polySlice (lassoA X E lam s) (lassoB X E lam s) (gaussDirection S η)
            (residual (gaussDirection S η) η (y ω).ofLp))
          (η ⬝ᵥ (y ω).ofLp) ≤ t} =
      ENNReal.ofReal t * P {ω | LassoSelects X lam (y ω).ofLp E s} := by
  by_cases hbad : ∃ k, P {ω | lassoA0 X E lam k ⬝ᵥ (y ω).ofLp < lassoB0 X E s k} = 0
  · obtain ⟨k, hk⟩ := hbad
    have hsub : {ω | LassoSelects X lam (y ω).ofLp E s} ⊆
        {ω | lassoA0 X E lam k ⬝ᵥ (y ω).ofLp < lassoB0 X E s k} := fun ω hω ↦ by
      rw [mem_ofPred_eq, lassoSelects_iff_polyhedron X E hlam hG hs] at hω
      exact hω.2 k
    have h0 := measure_mono_null hsub hk
    rw [h0, mul_zero]
    exact measure_mono_null (fun ω hω ↦ hω.1) h0
  push Not at hbad
  have hAE := lassoSelects_ae_eq_polyhedron_of_null (P := P) X E hlam hG hs fun k ↦
    (measure_dotProduct_eq_zero_or_lt_zero hym hS hy _ _).resolve_right (hbad k)
  have key := polyhedral_pivot_uniform hym hS hy η hη (lassoA X E lam s) (lassoB X E lam s)
    ht0 ht1
  rw [measure_congr hAE, ← key]
  exact measure_and_congr hAE

/-- The sign vector `s(σ)ᵢ = ±1` encoded by `σ : E → Bool`. -/
def signOf {E : Finset ι} (σ : E → Bool) : E → ℝ := fun i ↦ if σ i then 1 else -1

omit [Fintype ι] [DecidableEq ι] in
theorem abs_signOf {E : Finset ι} (σ : E → Bool) (i : E) : |signOf σ i| = 1 := by
  unfold signOf; split_ifs <;> simp

omit [DecidableEq ι] [DecidableEq o] in
theorem lassoModel_iff_exists_signOf (X : Matrix o ι ℝ) (lam : ℝ) (y : o → ℝ)
    (E : Finset ι) : LassoModel X lam y E ↔ ∃ σ : E → Bool, LassoSelects X lam y E (signOf σ) := by
  rw [lassoModel_iff]
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨fun i ↦ decide (s i = 1), ?_⟩
    convert h using 1
    funext i
    rcases abs_eq (zero_le_one) |>.1 (hs i) with h1 | h1 <;> norm_num [signOf, h1]
  · rintro ⟨σ, h⟩
    exact ⟨_, abs_signOf σ, h⟩

/-- **Exact conditional coverage for the lasso** [leesunsuntaylor2016, Theorem 6.1]. Conditional
on the lasso selecting the model `E` (signs free), the interval obtained by inverting the pivot
truncated to `⋃_s [V⁻ₛ(z), V⁺ₛ(z)]` over the sign vectors with `V⁰ₛ(z) ≥ 0` covers `ηᵀμ` with
probability exactly `1 - α`. For `η = (X_E^†)ᵀeⱼ` and `S = σ²I` this is the paper's interval for
`βⱼ^E`. Every row `a` of `A₀` must have `aᵀSa > 0`, or be zero with offsets `b₀ ≠ 0`. For `S = σ²I`
and columns in general position this always holds: a zero row with `b₀ = 0` would put `|E| + 1`
signed columns in the affine hull of `|E|` of them. -/
theorem lasso_model_coverage [IsProbabilityMeasure P] {y : Ω → EuclideanSpace ℝ o}
    (hym : Measurable y) {μ : EuclideanSpace ℝ o} {S : Matrix o o ℝ} (hS : S.PosSemidef)
    (hy : HasLaw y (multivariateGaussian μ S) P) (η : o → ℝ) (hη : 0 < η ⬝ᵥ S *ᵥ η)
    (X : Matrix o ι ℝ) (E : Finset ι) {lam : ℝ} (hlam : 0 < lam)
    (hG : IsUnit (activeGram X E).det)
    (hA0 : ∀ k, 0 < lassoA0 X E lam k ⬝ᵥ S *ᵥ lassoA0 X E lam k ∨
      lassoA0 X E lam k = 0 ∧ ∀ σ : E → Bool, lassoB0 X E (signOf σ) k ≠ 0)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    P {ω | LassoModel X lam (y ω).ofLp E ∧
        η ⬝ᵥ μ.ofLp ∈ selectiveCI (η ⬝ᵥ S *ᵥ η).toNNReal
          (⋃ σ : E → Bool, polySlice (lassoA X E lam (signOf σ)) (lassoB X E lam (signOf σ))
            (gaussDirection S η) (residual (gaussDirection S η) η (y ω).ofLp))
          (η ⬝ᵥ (y ω).ofLp) α} =
      ENNReal.ofReal (1 - α) * P {ω | LassoModel X lam (y ω).ofLp E} := by
  have hAE : {ω | LassoModel X lam (y ω).ofLp E} =ᵐ[P]
      {ω | ∃ σ : E → Bool, ∀ j, (lassoA X E lam (signOf σ) *ᵥ (y ω).ofLp) j ≤
        lassoB X E lam (signOf σ) j} := by
    have h1 : {ω | LassoModel X lam (y ω).ofLp E} =
        ⋃ σ : E → Bool, {ω | LassoSelects X lam (y ω).ofLp E (signOf σ)} := by
      ext ω; simp [lassoModel_iff_exists_signOf]
    have h2 : {ω | ∃ σ : E → Bool, ∀ j, (lassoA X E lam (signOf σ) *ᵥ (y ω).ofLp) j ≤
        lassoB X E lam (signOf σ) j} = ⋃ σ : E → Bool,
          {ω | ∀ j, (lassoA X E lam (signOf σ) *ᵥ (y ω).ofLp) j ≤ lassoB X E lam (signOf σ) j} := by
      ext ω; simp
    rw [h1, h2]
    exact EventuallyEqSet.countable_iUnion fun σ ↦
      lassoSelects_ae_eq_polyhedron hym hS hy X E hlam hG (abs_signOf σ)
        fun k ↦ (hA0 k).imp_right fun h ↦ ⟨h.1, h.2 σ⟩
  have key := union_selectiveCI_coverage hym hS hy η hη (fun σ : E → Bool ↦
    lassoA X E lam (signOf σ)) (fun σ ↦ lassoB X E lam (signOf σ)) hα0 hα1
  rw [measure_congr hAE, ← key]
  exact measure_and_congr hAE

end Selective
end Statistics
end ExperimentLib
