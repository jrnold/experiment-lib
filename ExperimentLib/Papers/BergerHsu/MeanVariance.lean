/-
Berger & Hsu (1996), Section 6.2: the TOST combined with an IUT of two one-sided variance-ratio
tests does not have size `α`.

The model has pivots `Z`, `W > 0` and `V` on a fixed probability space, with `Z/W` independent of
`V`. The parameter is `(δ, σ, κ)`, with `κ = σT²/σR²`; the data are `D = δ + σZ`, `SE = σW` and the
estimated variance ratio `F = κV`. With independent variance estimates on `d₁` and `d₂` degrees of
freedom, `V` has the `F(d₁, d₂)` law. The lower variance test rejects `κ ≤ κL` when `F/κL > fU`, and
the upper one rejects `κ ≥ κU` when `F/κU < fL`; each has size `α` when `P(V > fU) = P(V < fL) = α`.

* `varianceIut_le`: the IUT of the two variance tests has rejection probability at most some
  `β < α` on its whole null.
* `meanVariance_isLevel_lt`, `meanVariance_not_isSize`: the same for the combination with the TOST,
  so it is not a size-`α` test.
* `meanVariance_not_isSize_fisher`: the case `V ~ F(d₁, d₂)`.
-/
module

public import ExperimentLib.Papers.BergerHsu.TOST
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.FisherSnedecor.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace BergerHsu

open Statistics.Testing

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
variable {Z W V : Ω₀ → ℝ}

/-- The data `(D, SE, F) = (δ + σZ, σW, κV)` at the parameter `(δ, σ, κ)`. -/
def meanVarData (Z W V : Ω₀ → ℝ) (θ : ℝ × ℝ × ℝ) (ω : Ω₀) : ℝ × ℝ × ℝ :=
  (θ.1 + θ.2.1 * Z ω, θ.2.1 * W ω, θ.2.2 * V ω)

/-- The law of the data at `(δ, σ, κ)`. -/
noncomputable def meanVarLaw (μ : Measure Ω₀) (Z W V : Ω₀ → ℝ) (θ : ℝ × ℝ × ℝ) :
    Measure (ℝ × ℝ × ℝ) :=
  μ.map (meanVarData Z W V θ)

/-- The null (25): `δ ≤ θL`, `δ ≥ θU`, `κ ≤ κL` or `κ ≥ κU`, with `σ > 0` and `κ > 0`. -/
def meanVarNull (θL θU κL κU : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {θ | 0 < θ.2.1 ∧ 0 < θ.2.2 ∧ (θ.1 ≤ θL ∨ θU ≤ θ.1 ∨ θ.2.2 ≤ κL ∨ κU ≤ θ.2.2)}

/-- The combined rejection region: the TOST (7) rejects and both variance-ratio tests reject. -/
def meanVarTest (θL θU κL κU t fL fU : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | (t < (x.1 - θL) / x.2.1 ∧ (x.1 - θU) / x.2.1 < -t) ∧
    (fU < x.2.2 / κL ∧ x.2.2 / κU < fL)}

/-- **The variance IUT.** With `P(V > fU) = P(V < fL) = α` and a pivot `V` that charges every
interval of `(0, ∞)`, the IUT of the two variance-ratio tests rejects with probability at most some
`β < α` at every `κ ≤ κL` and every `κ ≥ κU`. -/
theorem varianceIut_le (hV : Measurable V)
    (hsupp : ∀ a b, 0 < a → a < b → 0 < μ.real {ω | a < V ω ∧ V ω < b})
    {κL κU fL fU α : ℝ} (hκL : 0 < κL) (hκU : κL < κU) (hfL : 0 < fL) (hfU : 0 < fU)
    (hup : μ.real {ω | fU < V ω} = α) (hlo : μ.real {ω | V ω < fL} = α) :
    ∃ β < α, ∀ κ, 0 < κ → (κ ≤ κL ∨ κU ≤ κ) →
      μ.real {ω | fU < κ * V ω / κL ∧ κ * V ω / κU < fL} ≤ β := by
  have hκU0 : 0 < κU := hκL.trans hκU
  have hIoo : ∀ a b, MeasurableSet {ω | a < V ω ∧ V ω < b} := fun a b =>
    (measurableSet_lt measurable_const hV).inter (measurableSet_lt hV measurable_const)
  -- `B` bounds `V` when `κL/2 < κ ≤ κL`, and `A` bounds it when `κU ≤ κ < 2κU`
  set B := 2 * (κU * fL) / κL with hB
  set A := κL * fU / (2 * κU) with hA
  have hB0 : 0 < B := by positivity
  have hA0 : 0 < A := by positivity
  have h1 : μ.real {ω | 2 * fU < V ω} < α := by
    rw [← hup]
    refine real_lt_of_disjoint (hIoo fU (2 * fU)) (fun ω h => ?_) (fun ω h => h.1) ?_
      (hsupp _ _ hfU (by linarith))
    · simp only [Set.mem_ofPred_eq] at h ⊢; linarith
    · exact Set.disjoint_left.2 fun ω h h' => lt_asymm h h'.2
  have h2 : μ.real {ω | fU < V ω ∧ V ω < B} < α := by
    rw [← hup]
    refine real_lt_of_disjoint (hIoo (max B fU) (max B fU + 1)) (fun ω h => h.1)
      (fun ω h => (le_max_right _ _).trans_lt h.1) ?_
      (hsupp _ _ (lt_max_of_lt_left hB0) (by linarith))
    exact Set.disjoint_left.2 fun ω h h' => lt_asymm h.2 ((le_max_left _ _).trans_lt h'.1)
  have h3 : μ.real {ω | V ω < fL / 2} < α := by
    rw [← hlo]
    refine real_lt_of_disjoint (hIoo (fL / 2) fL) (fun ω h => ?_) (fun ω h => h.2) ?_
      (hsupp _ _ (by positivity) (by linarith))
    · simp only [Set.mem_ofPred_eq] at h ⊢; linarith
    · exact Set.disjoint_left.2 fun ω h h' => lt_asymm h h'.1
  have hm0 : 0 < min A fL := lt_min hA0 hfL
  have h4 : μ.real {ω | A < V ω ∧ V ω < fL} < α := by
    rw [← hlo]
    refine real_lt_of_disjoint (hIoo (min A fL / 2) (min A fL)) (fun ω h => h.2)
      (fun ω h => h.2.trans_le (min_le_right _ _)) ?_ (hsupp _ _ (by positivity) (by linarith))
    exact Set.disjoint_left.2 fun ω h h' => lt_asymm h.1 (h'.2.trans_le (min_le_left _ _))
  refine ⟨max (max (μ.real {ω | 2 * fU < V ω}) (μ.real {ω | fU < V ω ∧ V ω < B}))
    (max (μ.real {ω | V ω < fL / 2}) (μ.real {ω | A < V ω ∧ V ω < fL})),
    max_lt (max_lt h1 h2) (max_lt h3 h4), fun κ hκ hnull => ?_⟩
  have key : ∀ ω, (fU < κ * V ω / κL ∧ κ * V ω / κU < fL) →
      κL * fU < κ * V ω ∧ κ * V ω < κU * fL := fun ω h => by
    rw [lt_div_iff₀ hκL, div_lt_iff₀ hκU0] at h
    constructor <;> linarith [h.1, h.2]
  rcases hnull with hle | hge
  · refine le_max_of_le_left ?_
    rcases le_or_gt κ (κL / 2) with hs | hs
    · refine le_max_of_le_left (measureReal_mono fun ω h => ?_)
      have h := (key ω h).1
      simp only [Set.mem_ofPred_eq]
      by_contra hc
      nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc) hκ.le,
        mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ 2 * fU)]
    · refine le_max_of_le_right (measureReal_mono fun ω h => ?_)
      obtain ⟨ha, hb⟩ := key ω h
      have hV0 : 0 < V ω := pos_of_mul_pos_right ((by positivity : 0 < κL * fU).trans ha) hκ.le
      refine ⟨?_, ?_⟩
      · by_contra hc
        nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc) hκ.le,
          mul_le_mul_of_nonneg_right hle hfU.le]
      · rw [hB, lt_div_iff₀ hκL]
        nlinarith [mul_lt_mul_of_pos_right hs hV0]
  · refine le_max_of_le_right ?_
    rcases le_or_gt (2 * κU) κ with hs | hs
    · refine le_max_of_le_left (measureReal_mono fun ω h => ?_)
      have h := (key ω h).2
      simp only [Set.mem_ofPred_eq]
      by_contra hc
      nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc) hκ.le,
        mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ fL / 2)]
    · refine le_max_of_le_right (measureReal_mono fun ω h => ?_)
      obtain ⟨ha, hb⟩ := key ω h
      have hV0 : 0 < V ω := pos_of_mul_pos_right ((by positivity : 0 < κL * fU).trans ha) hκ.le
      refine ⟨?_, ?_⟩
      · rw [hA, div_lt_iff₀ (by positivity)]
        nlinarith [mul_lt_mul_of_pos_right hs hV0]
      · by_contra hc
        nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc) hκ.le,
          mul_le_mul_of_nonneg_right hge hfL.le]

lemma measurable_meanVarData (hZ : Measurable Z) (hW : Measurable W) (hV : Measurable V)
    (θ : ℝ × ℝ × ℝ) : Measurable (meanVarData Z W V θ) :=
  (measurable_const.add (measurable_const.mul hZ)).prodMk
    ((measurable_const.mul hW).prodMk (measurable_const.mul hV))

lemma measurableSet_meanVarTest (θL θU κL κU t fL fU : ℝ) :
    MeasurableSet (meanVarTest θL θU κL κU t fL fU) := by
  have h1 : Measurable fun x : ℝ × ℝ × ℝ => (x.1 - θL) / x.2.1 := by fun_prop
  have h2 : Measurable fun x : ℝ × ℝ × ℝ => (x.1 - θU) / x.2.1 := by fun_prop
  have h3 : Measurable fun x : ℝ × ℝ × ℝ => x.2.2 / κL := by fun_prop
  have h4 : Measurable fun x : ℝ × ℝ × ℝ => x.2.2 / κU := by fun_prop
  exact ((measurableSet_lt measurable_const h1).inter (measurableSet_lt h2 measurable_const)).inter
    ((measurableSet_lt measurable_const h3).inter (measurableSet_lt h4 measurable_const))

/-- **Section 6.2.** The combined test is level `β` for some `β < α`: at the variance boundary the
two variance tests cannot both reject often enough (`varianceIut_le`), and at the TOST boundary the
rejection probability is at most `α` times a probability below `1`, by independence. -/
theorem meanVariance_isLevel_lt (hZ : Measurable Z) (hW : Measurable W) (hV : Measurable V)
    (hWpos : ∀ ω, 0 < W ω) (hind : IndepFun (fun ω => Z ω / W ω) V μ)
    (hsupp : ∀ a b, 0 < a → a < b → 0 < μ.real {ω | a < V ω ∧ V ω < b})
    {θL θU κL κU t fL fU α : ℝ} (hκL : 0 < κL) (hκU : κL < κU) (hfL : 0 < fL) (hfU : 0 < fU)
    (htlo : μ.real {ω | t < Z ω / W ω} = α) (htup : μ.real {ω | Z ω / W ω < -t} = α)
    (hup : μ.real {ω | fU < V ω} = α) (hlo : μ.real {ω | V ω < fL} = α) :
    ∃ β < α, IsLevel (meanVarLaw μ Z W V) (meanVarNull θL θU κL κU)
      (meanVarTest θL θU κL κU t fL fU) β := by
  obtain ⟨β, hβ, hβle⟩ := varianceIut_le hV hsupp hκL hκU hfL hfU hup hlo
  have hκU0 : 0 < κU := hκL.trans hκU
  have hα : 0 < α := by
    rw [← hup]
    exact (hsupp fU (fU + 1) hfU (by linarith)).trans_le (measureReal_mono fun ω h => h.1)
  set M := κU * fL / κL with hM
  have hM0 : 0 < M := by positivity
  have hq : μ.real {ω | V ω < M} < 1 := by
    rw [← probReal_univ (μ := μ)]
    refine real_lt_of_disjoint ((measurableSet_lt measurable_const hV).inter
      (measurableSet_lt hV measurable_const)) (Set.subset_univ _) (Set.subset_univ _) ?_
      (hsupp M (M + 1) hM0 (by linarith))
    exact Set.disjoint_left.2 fun ω h h' => lt_asymm h h'.1
  refine ⟨max β (α * μ.real {ω | V ω < M}), max_lt hβ (by nlinarith), ?_⟩
  rintro ⟨δ, σ, κ⟩ ⟨hσ, hκ, hnull⟩
  simp only at hσ hκ hnull
  rw [meanVarLaw, map_measureReal_apply (measurable_meanVarData hZ hW hV _)
    (measurableSet_meanVarTest _ _ _ _ _ _ _)]
  by_cases hvar : κ ≤ κL ∨ κU ≤ κ
  · refine le_max_of_le_left (le_trans (measureReal_mono fun ω h => ?_) (hβle κ hκ hvar))
    exact (show _ ∧ _ from h).2
  · obtain ⟨hκ1, hκ2⟩ := not_or.1 hvar
    have hprod : ∀ S : Set ℝ, MeasurableSet S → μ.real ((fun ω => Z ω / W ω) ⁻¹' S) = α →
        μ.real ((fun ω => Z ω / W ω) ⁻¹' S ∩ V ⁻¹' Set.Iio M) = α * μ.real {ω | V ω < M} := by
      intro S hS hSα
      rw [measureReal_def, hind.measure_inter_preimage_eq_mul _ _ hS measurableSet_Iio,
        ENNReal.toReal_mul, ← measureReal_def, hSα]
      rfl
    have hVlt : ∀ ω, κ * V ω / κU < fL → V ω < M := fun ω h => by
      rw [div_lt_iff₀ hκU0] at h
      rw [hM, lt_div_iff₀ hκL]
      by_cases hv : V ω ≤ 0
      · have : 0 < κU * fL := by positivity
        nlinarith
      · nlinarith [mul_lt_mul_of_pos_right (not_le.1 hκ1) (not_le.1 hv)]
    refine le_max_of_le_right ?_
    rcases hnull with h | h | h | h
    · rw [← hprod (Set.Ioi t) measurableSet_Ioi htlo]
      refine measureReal_mono fun ω hω => ⟨?_, hVlt ω hω.2.2⟩
      have h1 := hω.1.1
      simp only [meanVarData] at h1
      rw [stat_eq hσ (hWpos ω)] at h1
      have : (δ - θL) / (σ * W ω) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hσ (hWpos ω)).le
      simp only [Set.mem_preimage, Set.mem_Ioi]; linarith
    · rw [← hprod (Set.Iio (-t)) measurableSet_Iio htup]
      refine measureReal_mono fun ω hω => ⟨?_, hVlt ω hω.2.2⟩
      have h1 := hω.1.2
      simp only [meanVarData] at h1
      rw [stat_eq hσ (hWpos ω)] at h1
      have : 0 ≤ (δ - θU) / (σ * W ω) :=
        div_nonneg (by linarith) (mul_pos hσ (hWpos ω)).le
      simp only [Set.mem_preimage, Set.mem_Iio]; linarith
    · exact absurd h hκ1
    · exact absurd h hκ2

/-- **Section 6.2.** The combined test does not have size `α`. -/
theorem meanVariance_not_isSize (hZ : Measurable Z) (hW : Measurable W) (hV : Measurable V)
    (hWpos : ∀ ω, 0 < W ω) (hind : IndepFun (fun ω => Z ω / W ω) V μ)
    (hsupp : ∀ a b, 0 < a → a < b → 0 < μ.real {ω | a < V ω ∧ V ω < b})
    {θL θU κL κU t fL fU α : ℝ} (hκL : 0 < κL) (hκU : κL < κU) (hfL : 0 < fL) (hfU : 0 < fU)
    (htlo : μ.real {ω | t < Z ω / W ω} = α) (htup : μ.real {ω | Z ω / W ω < -t} = α)
    (hup : μ.real {ω | fU < V ω} = α) (hlo : μ.real {ω | V ω < fL} = α) :
    ¬ IsSize (meanVarLaw μ Z W V) (meanVarNull θL θU κL κU)
      (meanVarTest θL θU κL κU t fL fU) α := by
  obtain ⟨β, hβ, h⟩ := meanVariance_isLevel_lt (θL := θL) (θU := θU) hZ hW hV hWpos hind hsupp
    hκL hκU hfL hfU htlo htup hup hlo
  intro hs
  exact absurd (hs.2 (by rintro _ ⟨θ, hθ, rfl⟩; exact h θ hθ)) (not_le.2 hβ)

omit [IsProbabilityMeasure μ] in
/-- Fisher's `F` law charges every interval of `(0, ∞)`. -/
lemma fisher_real_pos {d₁ d₂ : ℝ} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hV : HasLaw V (TauCeti.Probability.fisherSnedecorMeasure d₁ d₂) μ) (a b : ℝ) (ha : 0 < a)
    (hab : a < b) : 0 < μ.real {ω | a < V ω ∧ V ω < b} := by
  rw [hV.measureReal_eq (p := fun x => a < x ∧ x < b) measurableSet_Ioo]
  have := TauCeti.Probability.isProbabilityMeasure_fisherSnedecorMeasure h₁ h₂
  have hmem : (a + b) / 2 ∈ (TauCeti.Probability.fisherSnedecorMeasure d₁ d₂).support := by
    rw [TauCeti.Probability.support_fisherSnedecorMeasure h₁ h₂, Set.mem_Ici]; linarith
  have hpos := (Measure.mem_support_iff_forall _).1 hmem (Set.Ioo a b)
    (Ioo_mem_nhds (by linarith) (by linarith))
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-- **Section 6.2, two independent variance estimates.** The IUT of the size-`α` TOST and the two
size-`α` one-sided `F` tests of `κ = σT²/σR²`, with the `F` statistic independent of the TOST's,
does not have size `α`. -/
theorem meanVariance_not_isSize_fisher (hZ : Measurable Z) (hW : Measurable W) (hV : Measurable V)
    (hWpos : ∀ ω, 0 < W ω) (hind : IndepFun (fun ω => Z ω / W ω) V μ) {d₁ d₂ : ℝ} (h₁ : 0 < d₁)
    (h₂ : 0 < d₂) (hF : HasLaw V (TauCeti.Probability.fisherSnedecorMeasure d₁ d₂) μ)
    {θL θU κL κU t fL fU α : ℝ} (hκL : 0 < κL) (hκU : κL < κU) (hfL : 0 < fL) (hfU : 0 < fU)
    (htlo : μ.real {ω | t < Z ω / W ω} = α) (htup : μ.real {ω | Z ω / W ω < -t} = α)
    (hup : μ.real {ω | fU < V ω} = α) (hlo : μ.real {ω | V ω < fL} = α) :
    ¬ IsSize (meanVarLaw μ Z W V) (meanVarNull θL θU κL κU)
      (meanVarTest θL θU κL κU t fL fU) α :=
  meanVariance_not_isSize hZ hW hV hWpos hind (fisher_real_pos h₁ h₂ hF) hκL hκU hfL hfU htlo htup
    hup hlo

end BergerHsu
end ExperimentLib
