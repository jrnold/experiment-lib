module

public import ExperimentLib.Statistics.Selective.Polyhedral

/-!
# Monotonicity of the truncated Gaussian CDF and selective confidence intervals

The CDF of `N(μ, v)` truncated to any measurable set `T`, at a fixed point `x`, is antitone in
the mean `μ` [leesunsuntaylor2016, Lemma A.1, stated there for an interval]. Inverting the
uniform pivot of `ExperimentLib.Statistics.Selective.Polyhedral` therefore gives a set of
means that is an interval and covers `ηᵀμ` with conditional probability exactly `1 - α`
[leesunsuntaylor2016, Theorem 6.1].

## Main definitions

* `selectiveCI v T x α`: the means `β` with `α/2 ≤ F^T_{β,v}(x) ≤ 1 - α/2`.

## Main results

* `truncCdf_gaussianReal_antitone`: `β ↦ F^T_{β,v}(x)` is antitone (any measurable `T`).
* `ordConnected_selectiveCI`: the inverted set is an interval.
* `union_selectiveCI_coverage`: given a finite union of polyhedra, the interval covers `ηᵀμ`
  with conditional probability exactly `1 - α`.

## References

* [leesunsuntaylor2016], Theorem 6.1 and Lemma A.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Matrix Real
open scoped ENNReal NNReal

namespace ExperimentLib
namespace Statistics
namespace Selective

open ExperimentLib.Probability

/-- The ratio of two Gaussian densities with the same variance is an exponential tilt. -/
private theorem gaussianPDFReal_shift (μ₀ μ₁ : ℝ) (v : ℝ≥0) (y : ℝ) :
    gaussianPDFReal μ₁ v y =
      rexp ((μ₁ - μ₀) * (2 * y - μ₀ - μ₁) / (2 * v)) * gaussianPDFReal μ₀ v y := by
  rw [gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private theorem tilt_mono {μ₀ μ₁ : ℝ} (v : ℝ≥0) (hμ : μ₀ ≤ μ₁) {y x : ℝ} (hyx : y ≤ x) :
    rexp ((μ₁ - μ₀) * (2 * y - μ₀ - μ₁) / (2 * v)) ≤
      rexp ((μ₁ - μ₀) * (2 * x - μ₀ - μ₁) / (2 * v)) := by
  gcongr

private theorem gaussianPDF_shift (μ₀ μ₁ : ℝ) (v : ℝ≥0) (y : ℝ) :
    gaussianPDF μ₁ v y =
      ENNReal.ofReal (rexp ((μ₁ - μ₀) * (2 * y - μ₀ - μ₁) / (2 * v))) * gaussianPDF μ₀ v y := by
  rw [gaussianPDF, gaussianPDF, gaussianPDFReal_shift μ₀ μ₁,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Below `x`, the `N(μ₁, v)` mass is at most the tilt at `x` times the `N(μ₀, v)` mass. -/
private theorem gaussianReal_le_tilt (μ₀ μ₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (hμ : μ₀ ≤ μ₁)
    {A : Set ℝ} (hAm : MeasurableSet A) {x : ℝ} (hA : A ⊆ Iic x) :
    gaussianReal μ₁ v A ≤
      ENNReal.ofReal (rexp ((μ₁ - μ₀) * (2 * x - μ₀ - μ₁) / (2 * v))) * gaussianReal μ₀ v A := by
  rw [gaussianReal_apply _ hv, gaussianReal_apply _ hv, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hAm fun y hy ↦ ?_
  rw [gaussianPDF_shift μ₀ μ₁]
  gcongr
  exact hA hy

/-- Above `x`, the `N(μ₁, v)` mass is at least the tilt at `x` times the `N(μ₀, v)` mass. -/
private theorem tilt_le_gaussianReal (μ₀ μ₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (hμ : μ₀ ≤ μ₁)
    {A : Set ℝ} (hAm : MeasurableSet A) {x : ℝ} (hA : A ⊆ Ioi x) :
    ENNReal.ofReal (rexp ((μ₁ - μ₀) * (2 * x - μ₀ - μ₁) / (2 * v))) * gaussianReal μ₀ v A ≤
      gaussianReal μ₁ v A := by
  rw [gaussianReal_apply _ hv, gaussianReal_apply _ hv, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hAm fun y hy ↦ ?_
  rw [gaussianPDF_shift μ₀ μ₁ v y]
  gcongr
  exact (hA hy).le

/-- **Monotonicity of the truncated Gaussian CDF in its mean** [leesunsuntaylor2016, Lemma A.1,
for any measurable truncation set]. For fixed `T` and `x`, `μ ↦ F^T_{μ,v}(x)` is antitone. -/
theorem truncCdf_gaussianReal_antitone {v : ℝ≥0} (hv : v ≠ 0) {T : Set ℝ}
    (hT : MeasurableSet T) (x : ℝ) :
    Antitone fun μ ↦ truncCdf (gaussianReal μ v) T x := by
  intro μ₀ μ₁ hμ
  simp only
  set ν₀ := gaussianReal μ₀ v
  set ν₁ := gaussianReal μ₁ v
  set L := T ∩ Iic x
  set R := T ∩ Ioi x
  have hLm : MeasurableSet L := hT.inter measurableSet_Iic
  have hRm : MeasurableSet R := hT.inter measurableSet_Ioi
  have hTLR : T = L ∪ R := by
    ext y; simp only [L, R, mem_union, mem_inter_iff, mem_Iic, mem_Ioi]; constructor
    · intro hy; rcases le_or_gt y x with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint L R := by
    rw [Set.disjoint_left]; intro y hL hR; exact absurd hL.2 (not_le.2 hR.2)
  set r := ENNReal.ofReal (rexp ((μ₁ - μ₀) * (2 * x - μ₀ - μ₁) / (2 * v)))
  -- The key cross inequality `ν₁(L) ν₀(R) ≤ ν₀(L) ν₁(R)`.
  have hcross : ν₁ L * ν₀ R ≤ ν₀ L * ν₁ R := by
    calc ν₁ L * ν₀ R ≤ (r * ν₀ L) * ν₀ R := by
          gcongr; exact gaussianReal_le_tilt μ₀ μ₁ hv hμ hLm inter_subset_right
      _ = ν₀ L * (r * ν₀ R) := by ring
      _ ≤ ν₀ L * ν₁ R := by
          gcongr; exact tilt_le_gaussianReal μ₀ μ₁ hv hμ hRm inter_subset_right
  have hT₀ : ν₀ T = ν₀ L + ν₀ R := by rw [hTLR, measure_union hdisj hRm]
  have hT₁ : ν₁ T = ν₁ L + ν₁ R := by rw [hTLR, measure_union hdisj hRm]
  -- Pass to real numbers.
  have hcrossR : ν₁.real L * ν₀.real T ≤ ν₀.real L * ν₁.real T := by
    have h : ν₁ L * ν₀ T ≤ ν₀ L * ν₁ T := by
      rw [hT₀, hT₁, mul_add, mul_add, mul_comm (ν₁ L) (ν₀ L)]
      gcongr
    simpa [measureReal_def, ENNReal.toReal_mul] using
      (ENNReal.toReal_mono (by finiteness) h)
  rcases (measureReal_nonneg (μ := ν₁) (s := T)).eq_or_lt with h₁ | h₁
  · rw [truncCdf, ← h₁, div_zero]; exact truncCdf_nonneg _ _ _
  rcases (measureReal_nonneg (μ := ν₀) (s := T)).eq_or_lt with h₀ | h₀
  · -- `ν₀ T = 0` forces `ν₁ T = 0`: both are equivalent to Lebesgue measure.
    exfalso
    have hz₀ : ν₀ T = 0 := (measureReal_eq_zero_iff (by finiteness)).1 h₀.symm
    have hvol : volume T = 0 := gaussianReal_absolutelyContinuous' μ₀ hv hz₀
    have hz₁ : ν₁ T = 0 := gaussianReal_absolutelyContinuous μ₁ hv hvol
    rw [measureReal_def, hz₁, ENNReal.toReal_zero] at h₁
    exact lt_irrefl _ h₁
  rw [truncCdf, truncCdf, div_le_div_iff₀ h₁ h₀]
  linarith

/-- The confidence set obtained by inverting the truncated-Gaussian pivot:
`{β | α/2 ≤ F^T_{β,v}(x) ≤ 1 - α/2}` [leesunsuntaylor2016, Eq. (6.1)]. -/
def selectiveCI (v : ℝ≥0) (T : Set ℝ) (x α : ℝ) : Set ℝ :=
  {β | truncCdf (gaussianReal β v) T x ∈ Icc (α / 2) (1 - α / 2)}

/-- **The inverted set is an interval** [leesunsuntaylor2016, Theorem 6.1]: it follows from the
monotonicity of the pivot in the mean alone. -/
theorem ordConnected_selectiveCI {v : ℝ≥0} (hv : v ≠ 0) {T : Set ℝ} (hT : MeasurableSet T)
    (x α : ℝ) : (selectiveCI v T x α).OrdConnected := by
  refine ⟨fun β₁ h₁ β₂ h₂ β hβ ↦ ?_⟩
  have hanti := truncCdf_gaussianReal_antitone hv hT x
  exact ⟨h₂.1.trans (hanti hβ.2), (hanti hβ.1).trans h₁.2⟩

section Coverage

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [Fintype m] in
/-- **Exact conditional coverage** [leesunsuntaylor2016, Theorem 6.1, general form]. Given a
finite (countable) union of polyhedra, the interval obtained by inverting the pivot of
`union_pivot_uniform` covers `ηᵀμ` with probability exactly `1 - α` conditional on the union:
`P{∪ₛ{Aₛy ≤ bₛ}, ηᵀμ ∈ C} = (1 - α) P{∪ₛ{Aₛy ≤ bₛ}}`. -/
theorem union_selectiveCI_coverage {ι : Type*} [Countable ι]
    {y : Ω → EuclideanSpace ℝ n} (hym : Measurable y) {μ : EuclideanSpace ℝ n}
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (hy : HasLaw y (multivariateGaussian μ S) P)
    (η : n → ℝ) (hη : 0 < η ⬝ᵥ S *ᵥ η) (A : ι → Matrix m n ℝ) (b : ι → m → ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    P {ω | (∃ s, ∀ j, (A s *ᵥ (y ω).ofLp) j ≤ b s j) ∧
        η ⬝ᵥ μ.ofLp ∈ selectiveCI (η ⬝ᵥ S *ᵥ η).toNNReal
          (⋃ s, polySlice (A s) (b s) (gaussDirection S η)
            (residual (gaussDirection S η) η (y ω).ofLp))
          (η ⬝ᵥ (y ω).ofLp) α} =
      ENNReal.ofReal (1 - α) * P {ω | ∃ s, ∀ j, (A s *ᵥ (y ω).ofLp) j ≤ b s j} := by
  set c := gaussDirection S η
  have hv : (η ⬝ᵥ S *ᵥ η).toNNReal ≠ 0 := by simpa using hη
  have := nullSingletonClass_gaussianReal (μ := η ⬝ᵥ μ.ofLp) hv
  have hY : Measurable fun ω ↦ η ⬝ᵥ (y ω).ofLp := by
    simp only [dotProduct]; fun_prop
  have hZ : Measurable fun ω ↦ residual c η (y ω).ofLp := by
    simp only [residual, dotProduct]; fun_prop
  have key := measure_truncCdf_mem_Icc_of_indepFun hY hZ
    (indepFun_dotProduct_residual hS hy η hη.ne') (map_dotProduct_of_hasLaw hS hy η)
    (MeasurableSet.iUnion fun s ↦ measurableSet_polyRegion (A s) (b s) c) hα0 hα1
  have hsl : ∀ z, slice (⋃ s, polyRegion (A s) (b s) c) z = ⋃ s, polySlice (A s) (b s) c z := by
    intro z; ext t; simp [slice, polyRegion]
  simp only [slicePivot, hsl] at key
  simp only [mem_iUnion, polyRegion, mem_ofPred_eq, mem_polySlice_residual_iff] at key
  exact key

end Coverage

end Selective
end Statistics
end ExperimentLib
