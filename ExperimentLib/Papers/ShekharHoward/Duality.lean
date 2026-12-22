module

public import ExperimentLib.Papers.ShekharHoward.DesignChoice
public import PaperLib.MeasureTheory.OptimalTransport.RubinsteinAttainment

/-!
# Shekhar & Howard, Theorem 4.2: Kantorovich–Rubinstein duality in general

This file proves Theorem 4.2 of [shekhar2026] for all probability measures with finite first
moments on a Polish (pseudo)metric exposure space, the setting the paper states, by relating the
folder's own `W1` to TauCeti's coupling-infimum distance `TauCeti.wassersteinEDist 1` and using
the Polish attainment of the Kantorovich–Rubinstein supremum from PaperLib.

`DesignChoice.lean` proves the `≤` direction for all `P`, `Q` and equality only when one measure
is a Dirac mass; the results here give equality, with the supremum attained, for every pair.

## Main results

* `ExperimentLib.ShekharHoward.W1_eq_wassersteinEDist_one`: `W1 P Q` is TauCeti's
  `wassersteinEDist 1 P Q` on a second-countable Borel space (so that the distance is jointly
  measurable), with no moment condition; `W1_le_wassersteinEDist_one` gives `≤` on any
  pseudometric space.
* `ExperimentLib.ShekharHoward.hasFiniteFirstMoment_iff_hasFiniteMoment_one`: the folder's
  finite first moment is TauCeti's `HasFiniteMoment 1`.
* `ExperimentLib.ShekharHoward.W1_eq_iSup`: `W1(P, Q)` is the supremum of `∫ f dP − ∫ f dQ` over
  `1`-Lipschitz `f`, on a second-countable space with a standard Borel structure
  (`TauCeti.wassersteinEDist_one_eq_iSup`).
* `ExperimentLib.ShekharHoward.isGreatest_lipGaps`: **Theorem 4.2 (6)**, signed form: on a Polish
  space, `L W1(P, Q)` is the largest gap `∫ r dP − ∫ r dQ` over `L`-Lipschitz `r`.
* `ExperimentLib.ShekharHoward.isGreatest_absLipGaps`: **Theorem 4.2 (6)** as printed, with the
  absolute value.
* `ExperimentLib.ShekharHoward.isGreatest_biasGaps`: **Theorem 4.2**, the adversarial-residual
  consequence `sup |∫ r dP − ∫ r dQ − ΔE| = L W1(P, Q) + E`.

## References

* [shekhar2026] P. Shekhar and C. Howard, *Choosing Online Experiment Designs under Interference
  in Ads, Recommendations, and Member-Experience Systems*, arXiv:2605.25290, Theorem 4.2.
* C. Villani, *Optimal Transport: Old and New*, Springer 2009, Theorem 5.10 and Remark 6.5.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

@[expose] public section

namespace ExperimentLib.ShekharHoward

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
  {P Q : Measure M} {π : Measure (M × M)}

/-! ### The folder's `W1` is TauCeti's `wassersteinEDist 1` -/

omit [PseudoMetricSpace M] in
/-- [The folder's couplings](goal) are TauCeti's couplings. -/
lemma isCoupling_iff_tauCeti : IsCoupling P Q π ↔ TauCeti.IsCoupling π P Q :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.fst_eq, h.snd_eq⟩⟩

/-- [The transport cost of a coupling is at most the `L¹` seminorm of the distance](goal), with
equality when the distance is measurable (`transportCost_eq_eLpNorm`). -/
lemma transportCost_le_eLpNorm (π : Measure (M × M)) :
    transportCost π ≤ eLpNorm (fun z : M × M => edist z.1 z.2) 1 π := by
  simpa [transportCost] using lintegral_eNorm_le_eLpNorm_one (μ := π)
    (f := fun z : M × M => edist z.1 z.2)

/-- [`W1` is at most TauCeti's `wassersteinEDist 1`](goal), for any two measures on a pseudometric
space. -/
theorem W1_le_wassersteinEDist_one (P Q : Measure M) :
    W1 P Q ≤ TauCeti.wassersteinEDist 1 P Q :=
  TauCeti.le_wassersteinEDist fun π hπ =>
    iInf_le_of_le ⟨π, isCoupling_iff_tauCeti.2 hπ⟩ (transportCost_le_eLpNorm π)

variable [BorelSpace M]

/-- On a second-countable Borel space, [the transport cost of a coupling is the `L¹` seminorm of
the distance](goal). -/
lemma transportCost_eq_eLpNorm [SecondCountableTopology M] (π : Measure (M × M)) :
    transportCost π = eLpNorm (fun z : M × M => edist z.1 z.2) 1 π := by
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
  simp [transportCost]

/-- On a second-countable Borel space (for example a Polish one),
[`W1` is TauCeti's `wassersteinEDist 1`](goal). -/
theorem W1_eq_wassersteinEDist_one [SecondCountableTopology M] (P Q : Measure M) :
    W1 P Q = TauCeti.wassersteinEDist 1 P Q := by
  refine le_antisymm (W1_le_wassersteinEDist_one P Q) (le_iInf fun π => ?_)
  exact (TauCeti.wassersteinEDist_le (isCoupling_iff_tauCeti.1 π.2) 1).trans
    (transportCost_eq_eLpNorm π.1).ge

/-- [A finite first moment in the folder's sense is TauCeti's `HasFiniteMoment 1`](goal). -/
theorem hasFiniteFirstMoment_iff_hasFiniteMoment_one :
    HasFiniteFirstMoment P ↔ TauCeti.HasFiniteMoment 1 P := by
  have key : ∀ x₀ : M, eLpNorm (fun y => edist x₀ y) 1 P = ∫⁻ x, edist x x₀ ∂P := fun x₀ => by
    have hm : AEStronglyMeasurable (fun y : M => edist x₀ y) P :=
      (continuous_const.edist continuous_id).measurable.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hm]
    simp [edist_comm x₀]
  rw [TauCeti.hasFiniteMoment_def]
  constructor
  · rintro ⟨x₀, hx₀⟩
    exact ⟨x₀, (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 ((key x₀).trans_lt hx₀)⟩
  · rintro ⟨x₀, hx₀⟩
    exact ⟨x₀, (key x₀) ▸ (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).1 hx₀⟩

/-- [A finite first moment](hyp:hP) [is TauCeti's `HasFiniteMoment 1`](goal). -/
lemma HasFiniteFirstMoment.hasFiniteMoment_one (hP : HasFiniteFirstMoment P) :
    TauCeti.HasFiniteMoment 1 P :=
  hasFiniteFirstMoment_iff_hasFiniteMoment_one.1 hP

/-! ### Theorem 4.2 in general -/

/-- **Kantorovich–Rubinstein duality for `W1`.** On a second-countable pseudometric space with a
standard Borel structure, for probability measures with [finite](hyp:hP)
[first moments](hyp:hQ), [`W1(P, Q) = sup_{f 1-Lipschitz} (∫ f dP − ∫ f dQ)`](goal), in `ℝ≥0∞`.
This is `TauCeti.wassersteinEDist_one_eq_iSup`. -/
theorem W1_eq_iSup [SecondCountableTopology M] [StandardBorelSpace M] [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : HasFiniteFirstMoment P) (hQ : HasFiniteFirstMoment Q) :
    W1 P Q = ⨆ (f : M → ℝ) (_ : LipschitzWith 1 f),
      ENNReal.ofReal (∫ x, f x ∂P - ∫ x, f x ∂Q) := by
  rw [W1_eq_wassersteinEDist_one]
  exact TauCeti.wassersteinEDist_one_eq_iSup hP.hasFiniteMoment_one hQ.hasFiniteMoment_one

omit [MeasurableSpace M] [BorelSpace M] in
/-- [`L f` is `L`-Lipschitz](goal) when [`f` is `1`-Lipschitz](hyp:hf). -/
lemma lipschitzWith_const_mul_of_one {f : M → ℝ} (hf : LipschitzWith 1 f) (L : ℝ≥0) :
    LipschitzWith L fun x => (L : ℝ) * f x :=
  LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg L.coe_nonneg, ← Real.dist_eq]
    simpa using mul_le_mul_of_nonneg_left (hf.dist_le_mul a b) L.coe_nonneg

variable [PolishSpace M]

/-- On a Polish space, for probability measures with [finite](hyp:hP) [first moments](hyp:hQ),
[some `L`-Lipschitz `r` has `∫ r dP − ∫ r dQ = L W1(P, Q)`](goal). This is PaperLib's attainment
`MeasureTheory.exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one`, scaled by `L`. -/
theorem exists_lipschitzWith_integral_sub_eq_W1 [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : HasFiniteFirstMoment P) (hQ : HasFiniteFirstMoment Q) (L : ℝ≥0) :
    ∃ r : M → ℝ, LipschitzWith L r ∧ ∫ x, r x ∂P - ∫ x, r x ∂Q = (L : ℝ) * (W1 P Q).toReal := by
  obtain ⟨f, hf, heq⟩ := exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one
    hP.hasFiniteMoment_one hQ.hasFiniteMoment_one
  refine ⟨fun x => (L : ℝ) * f x, lipschitzWith_const_mul_of_one hf L, ?_⟩
  rw [integral_const_mul, integral_const_mul, ← mul_sub, heq, W1_eq_wassersteinEDist_one]

/-- **Theorem 4.2 (6), signed form.** On a Polish space, for probability measures with
[finite](hyp:hP) [first moments](hyp:hQ), [`L W1(P, Q)` is the largest gap
`∫ r dP − ∫ r dQ` over `L`-Lipschitz `r`](goal), and it is attained. -/
theorem isGreatest_lipGaps [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : HasFiniteFirstMoment P) (hQ : HasFiniteFirstMoment Q) (L : ℝ≥0) :
    IsGreatest (lipGaps L P Q) ((L : ℝ) * (W1 P Q).toReal) := by
  obtain ⟨r, hr, heq⟩ := exists_lipschitzWith_integral_sub_eq_W1 hP hQ L
  exact ⟨⟨r, hr, heq.symm⟩, W1_mem_upperBounds_lipGaps hP hQ L⟩

/-- The absolute gaps `|∫ r dP − ∫ r dQ|` over the class `F_L` of `L`-Lipschitz `r`, the set
whose supremum Theorem 4.2 (6) takes. -/
def absLipGaps (L : ℝ≥0) (P Q : Measure M) : Set ℝ :=
  {x | ∃ r : M → ℝ, LipschitzWith L r ∧ x = |∫ y, r y ∂P - ∫ y, r y ∂Q|}

/-- **Theorem 4.2 (6).** On a Polish space, for probability measures with [finite](hyp:hP)
[first moments](hyp:hQ), [`sup_{r ∈ F_L} |∫ r dP − ∫ r dQ| = L W1(P, Q)`](goal), and the
supremum is attained. -/
theorem isGreatest_absLipGaps [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : HasFiniteFirstMoment P) (hQ : HasFiniteFirstMoment Q) (L : ℝ≥0) :
    IsGreatest (absLipGaps L P Q) ((L : ℝ) * (W1 P Q).toReal) := by
  obtain ⟨r, hr, heq⟩ := exists_lipschitzWith_integral_sub_eq_W1 hP hQ L
  refine ⟨⟨r, hr, ?_⟩, ?_⟩
  · rw [heq, abs_of_nonneg (mul_nonneg L.coe_nonneg ENNReal.toReal_nonneg)]
  · rintro x ⟨r, hr, rfl⟩
    exact abs_integral_sub_le_W1 hP hQ hr

/-- **Theorem 4.2, consequence.** On a Polish space, for [`E ≥ 0`](hyp:hE) and probability
measures with [finite](hyp:hP) [first moments](hyp:hQ), [`L W1(P, Q) + E` is the largest
`|∫ r dP − ∫ r dQ − ΔE|` over `r ∈ F_L` and `|ΔE| ≤ E`](goal), and it is attained. -/
theorem isGreatest_biasGaps [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : HasFiniteFirstMoment P) (hQ : HasFiniteFirstMoment Q) (L : ℝ≥0) {E : ℝ} (hE : 0 ≤ E) :
    IsGreatest (biasGaps L E P Q) ((L : ℝ) * (W1 P Q).toReal + E) :=
  ⟨add_mem_biasGaps hE (isGreatest_lipGaps hP hQ L).1
      (mul_nonneg L.coe_nonneg ENNReal.toReal_nonneg),
    mem_upperBounds_biasGaps hP hQ L E⟩

end ExperimentLib.ShekharHoward
