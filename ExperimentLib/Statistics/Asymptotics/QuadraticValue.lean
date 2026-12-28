module

public import ExperimentLib.Statistics.Asymptotics.QuadraticArgmin
public import Mathlib.Analysis.Convex.Continuous

/-!
# The minimum value of an approximately quadratic objective

Local objectives `Z t` that agree with a random quadratic `G t · h + (1/2) h · H h` at every random
point bounded in probability have nearly the same infimum as the quadratic, also over unbounded
sets, if points where they are negative stay so on the way to the origin.

## Main definitions

* `quadValue H B g`: minus the infimum over `B` of `g · h + (1/2) h · H h`.

## Main results

* `continuous_quadValue`, `quadValue_mono`, `quadValue_univ`: properties of the value.
* `measurable_sInf_image`: an infimum over a set of a jointly nice function is measurable.
* `BoundedInProbability.tendstoInMeasure_comp_sub`: a continuous function of a bounded sequence and
  a convergent one.
* `tendstoInMeasure_neg_sInf_sub`: the values converge.
-/

@[expose] public section

open ExperimentLib.Optimization MeasureTheory Filter Topology Finset
open scoped Matrix ENNReal

namespace ExperimentLib.Statistics.Asymptotics

section Value

variable {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} {B B' : Set (ι → ℝ)}

/-- [Minus the infimum over `B`](goal) of the quadratic `g · h + (1/2) h · H h`. -/
noncomputable def quadValue (H : Matrix ι ι ℝ) (B : Set (ι → ℝ)) (g : ι → ℝ) : ℝ :=
  -sInf (coneQuad H g '' B)

theorem bddBelow_coneQuad (hH : H.PosDef) (g : ι → ℝ) (B : Set (ι → ℝ)) :
    BddBelow (coneQuad H g '' B) := by
  classical
  refine ⟨coneQuad H g (coneArgmin H ∅ ∅ g), ?_⟩
  rintro _ ⟨h, -, rfl⟩
  exact (isConeArgmin_coneArgmin hH ∅ ∅ g).2 h (by simp [signCone])

theorem coneQuad_ge_neg_quadValue (hH : H.PosDef) (g : ι → ℝ) {h : ι → ℝ} (hh : h ∈ B) :
    -quadValue H B g ≤ coneQuad H g h := by
  rw [quadValue, neg_neg]
  exact csInf_le (bddBelow_coneQuad hH g B) ⟨h, hh, rfl⟩

theorem coneQuad_zero (g : ι → ℝ) : coneQuad H g 0 = 0 := by simp [coneQuad]

/-- [The value is nonnegative](goal) when [the set contains zero](hyp:h0). -/
theorem quadValue_nonneg (hH : H.PosDef) (h0 : 0 ∈ B) (g : ι → ℝ) : 0 ≤ quadValue H B g := by
  have := coneQuad_ge_neg_quadValue hH g h0
  rw [coneQuad_zero] at this
  linarith

/-- [A larger set](hyp:hBB) has [a larger value](goal). -/
theorem quadValue_mono (hH : H.PosDef) (hB : B.Nonempty) (hBB : B ⊆ B') (g : ι → ℝ) :
    quadValue H B g ≤ quadValue H B' g :=
  neg_le_neg (csInf_le_csInf (bddBelow_coneQuad hH g B') (hB.image _) (Set.image_mono hBB))

/-- [Over the whole space the value is `(1/2) g · H⁻¹ g`](goal). -/
theorem quadValue_univ [DecidableEq ι] (hH : H.PosDef) (g : ι → ℝ) :
    quadValue H Set.univ g = 2⁻¹ * (g ⬝ᵥ H⁻¹ *ᵥ g) := by
  rw [quadValue, neg_eq_iff_eq_neg]
  refine IsLeast.csInf_eq ⟨⟨-(H⁻¹ *ᵥ g), trivial, ?_⟩, ?_⟩
  · rw [coneQuad_eq_norm hH]; simp
  · rintro _ ⟨h, -, rfl⟩
    rw [coneQuad_eq_norm hH]
    linarith [quad_nonneg hH (h + H⁻¹ *ᵥ g)]

/-- [The value is a convex function of the linear term](goal). -/
theorem convexOn_quadValue (hH : H.PosDef) (hB : B.Nonempty) :
    ConvexOn ℝ Set.univ (quadValue H B) := by
  refine ⟨convex_univ, fun g _ g' _ a a' ha ha' h1a => ?_⟩
  rw [quadValue, neg_le]
  refine le_csInf (hB.image _) ?_
  rintro _ ⟨h, hh, rfl⟩
  have h1 := mul_le_mul_of_nonneg_left (coneQuad_ge_neg_quadValue hH g hh) ha
  have h2 := mul_le_mul_of_nonneg_left (coneQuad_ge_neg_quadValue hH g' hh) ha'
  have h3 : coneQuad H (a • g + a' • g') h = a * coneQuad H g h + a' * coneQuad H g' h := by
    simp only [coneQuad, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linear_combination (-(2⁻¹ * (h ⬝ᵥ H *ᵥ h))) * h1a
  rw [h3, smul_eq_mul, smul_eq_mul]
  linarith

theorem continuous_quadValue (hH : H.PosDef) (hB : B.Nonempty) : Continuous (quadValue H B) :=
  continuousOn_univ.mp ((convexOn_quadValue hH hB).continuousOn isOpen_univ)

/-- Where [the quadratic form is nonnegative](hyp:hq), [a point with a nonpositive value](hyp:h1)
has [nonpositive values on the segment to the origin](goal). -/
theorem coneQuad_smul_nonpos {g h : ι → ℝ} (hq : 0 ≤ h ⬝ᵥ H *ᵥ h) (h1 : coneQuad H g h ≤ 0) {s : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) : coneQuad H g (s • h) ≤ 0 := by
  have h2 : coneQuad H g (s • h) = s * coneQuad H g h - s * (1 - s) * (2⁻¹ * (h ⬝ᵥ H *ᵥ h)) := by
    simp only [coneQuad, dotProduct_smul, smul_dotProduct, Matrix.mulVec_smul, smul_eq_mul]
    ring
  rw [h2]
  have h3 := mul_nonpos_of_nonneg_of_nonpos hs h1
  have h4 : 0 ≤ s * (1 - s) * (2⁻¹ * (h ⬝ᵥ H *ᵥ h)) :=
    mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hs1)) (by positivity)
  linarith

end Value

/-- **Measurable infima.** If [`f ω` is continuous on `C`](hyp:hc) and [`f · x` is measurable for
each `x` in `C`](hyp:hf), then [the infimum of `f ω` over `C` is measurable](goal). Where the values
are unbounded below, `sInf` is zero. -/
theorem measurable_sInf_image {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [SecondCountableTopology X] {f : Ω → X → ℝ} {C : Set X}
    (hf : ∀ x ∈ C, Measurable fun ω => f ω x) (hc : ∀ ω, ContinuousOn (f ω) C) :
    Measurable fun ω => sInf (f ω '' C) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  have : Nonempty C := hne.to_subtype
  have key : ∀ ω, sInf (f ω '' C) = ⨅ n, f ω (TopologicalSpace.denseSeq C n) := fun ω => by
    have h1 : closure (Set.range fun n => f ω (TopologicalSpace.denseSeq C n)) =
        closure (f ω '' C) := by
      have h2 : Continuous fun x : C => f ω x := continuousOn_iff_continuous_domRestrict.mp (hc ω)
      have h3 := h2.range_subset_closure_image_dense (TopologicalSpace.denseRange_denseSeq C)
      rw [← Set.range_comp] at h3
      refine subset_antisymm (closure_mono ?_) (closure_minimal ?_ isClosed_closure)
      · rintro _ ⟨n, rfl⟩
        exact ⟨_, (TopologicalSpace.denseSeq C n).2, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact h3 ⟨⟨x, hx⟩, rfl⟩
    have h4 : lowerBounds (f ω '' C) =
        lowerBounds (Set.range fun n => f ω (TopologicalSpace.denseSeq C n)) := by
      rw [← lowerBounds_closure (s := f ω '' C), ← h1, lowerBounds_closure]
    by_cases hb : BddBelow (f ω '' C)
    · have hb' : BddBelow (Set.range fun n => f ω (TopologicalSpace.denseSeq C n)) := by
        rw [BddBelow, ← h4]; exact hb
      refine (isGLB_csInf (hne.image _) hb).unique ?_
      rw [IsGLB, h4]
      exact isGLB_csInf (Set.range_nonempty _) hb'
    · have hb' : ¬ BddBelow (Set.range fun n => f ω (TopologicalSpace.denseSeq C n)) := by
        rw [BddBelow, ← h4]; exact hb
      rw [iInf, Real.sInf_of_not_bddBelow hb, Real.sInf_of_not_bddBelow hb']
  simp only [key]
  exact Measurable.iInf fun n => hf _ (TopologicalSpace.denseSeq C n).2

section Probability

theorem exists_ofReal_le {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ δ' : ℝ, 0 < δ' ∧ ENNReal.ofReal δ' ≤ δ := by
  rcases eq_or_ne δ ⊤ with rfl | h
  · exact ⟨1, one_pos, le_top⟩
  · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' h, ENNReal.ofReal_toReal_le⟩

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {R : Measure Ω}

/-- If [`U` is bounded in probability](hyp:hU) and [`V` converges in probability to `a`](hyp:hV),
then [`Φ(U, V) - Φ(U, a) → 0` in probability](goal) for [continuous `Φ`](hyp:hΦ). -/
theorem BoundedInProbability.tendstoInMeasure_comp_sub {E F K : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [PseudoMetricSpace F] [NormedAddCommGroup K] {U : ℕ → Ω → E}
    (hU : BoundedInProbability R U) {V : ℕ → Ω → F} {a : F}
    (hV : TendstoInMeasure R V atTop fun _ => a) {Φ : E × F → K} (hΦ : Continuous Φ) :
    TendstoInMeasure R (fun t ω => Φ (U t ω, V t ω) - Φ (U t ω, a)) atTop fun _ => 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨δ', hδ', hδ1⟩ := exists_ofReal_le (ENNReal.half_pos hδ.ne')
  obtain ⟨M, -, hM⟩ := hU δ' hδ'
  have h1 : ∀ᶠ f in 𝓝 a, ∀ u ∈ Metric.closedBall (0 : E) M, dist (Φ (u, f)) (Φ (u, a)) < ε := by
    refine (isCompact_closedBall (0 : E) M).eventually_forall_of_forall_eventually fun u _ => ?_
    have h2 : Continuous fun q : F × E => dist (Φ (q.2, q.1)) (Φ (q.2, a)) := by fun_prop
    have h3 := h2.tendsto (a, u)
    simp only [dist_self] at h3
    exact h3.eventually_lt_const hε
  obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff.mp h1
  filter_upwards [hM, ENNReal.tendsto_nhds_zero.mp (tendstoInMeasure_iff_dist.mp hV r hr) (δ / 2)
    (ENNReal.half_pos hδ.ne')] with t h2 h3
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (h2.trans hδ1) h3).trans_eq (ENNReal.add_halves δ)))
  by_contra hcon
  rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt, not_le] at hcon
  have h4 := hr1 hcon.2 (U t ω) (mem_closedBall_zero_iff.mpr hcon.1)
  rw [Set.mem_ofPred_eq, dist_zero_right, ← dist_eq_norm] at hω
  exact absurd hω (not_le.mpr h4)

/-- **Convergence of the minimum value.** Let [`Z t` agree with `G t · y + (1/2) y · H y` up to
vanishing terms at all random points bounded in probability](hyp:hZ), with [`H` positive
definite](hyp:hH) and [`G` bounded in probability](hyp:hG). Let [`Z t` vanish at the
origin](hyp:hZ0), and let [the segment from the origin to a point of the feasible set with a
nonpositive value have nonpositive values, with probability tending to one](hyp:hconv). Suppose [the
feasible sets `D t` lie in `B`](hyp:hDB) and [contain every bounded part of `B`, with probability
tending to one](hyp:hD). Then [the infimum of `Z t` over `D t` is close to that of the quadratic
over `B`](goal). -/
theorem tendstoInMeasure_neg_sInf_sub [IsFiniteMeasure R] {H : Matrix ι ι ℝ}
    {G : ℕ → Ω → ι → ℝ} {Z : ℕ → Ω → (ι → ℝ) → ℝ} {B : Set (ι → ℝ)} {D : ℕ → Ω → Set (ι → ℝ)}
    (hH : H.PosDef) (hG : BoundedInProbability R G)
    (hZ : ∀ z : ℕ → Ω → ι → ℝ, BoundedInProbability R z →
      TendstoInMeasure R (fun t ω => Z t ω (z t ω) - coneQuad H (G t ω) (z t ω)) atTop fun _ => 0)
    (hZ0 : ∀ t ω, Z t ω 0 = 0)
    (hconv : Tendsto (fun t => R {ω | ¬ ∀ y ∈ D t ω, Z t ω y ≤ 0 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      Z t ω (s • y) ≤ 0}) atTop (𝓝 0))
    (h0 : 0 ∈ B) (hDB : ∀ t ω, D t ω ⊆ B)
    (hD : ∀ ρ : ℝ, Tendsto (fun t => R {ω | ¬ ∀ h ∈ B, ‖h‖ ≤ ρ → h ∈ D t ω}) atTop (𝓝 0)) :
    TendstoInMeasure R (fun t ω => -sInf (Z t ω '' D t ω) - quadValue H B (G t ω)) atTop
      fun _ => 0 := by
  classical
  have hB : B.Nonempty := ⟨0, h0⟩
  -- a point that nearly attains the infimum of the objective
  have hy : ∀ (t : ℕ) (ω : Ω), ∃ y : ι → ℝ, (0 ∈ D t ω → y ∈ D t ω ∧ Z t ω y ≤ 0 ∧
      (BddBelow (Z t ω '' D t ω) → Z t ω y ≤ sInf (Z t ω '' D t ω) + ((t : ℝ) + 1)⁻¹) ∧
      (¬ BddBelow (Z t ω '' D t ω) → Z t ω y ≤ -t)) ∧ (0 ∉ D t ω → y = 0) := fun t ω => by
    by_cases h1 : 0 ∈ D t ω
    · have h2 : (Z t ω '' D t ω).Nonempty := ⟨_, 0, h1, rfl⟩
      have h3 : (0 : ℝ) < ((t : ℝ) + 1)⁻¹ := by positivity
      by_cases h4 : BddBelow (Z t ω '' D t ω)
      · rcases le_or_gt 0 (sInf (Z t ω '' D t ω) + ((t : ℝ) + 1)⁻¹) with h5 | h5
        · exact ⟨0, fun _ => ⟨h1, (hZ0 t ω).le, fun _ => by rwa [hZ0], fun h => absurd h4 h⟩,
            fun h => absurd h1 h⟩
        · obtain ⟨_, ⟨y, hy, rfl⟩, h6⟩ := exists_lt_of_csInf_lt h2
            (lt_add_of_pos_right (sInf (Z t ω '' D t ω)) h3)
          exact ⟨y, fun _ => ⟨hy, (h6.trans h5).le, fun _ => h6.le, fun h => absurd h4 h⟩,
            fun h => absurd h1 h⟩
      · obtain ⟨_, ⟨y, hy, rfl⟩, h6⟩ := not_bddBelow_iff.mp h4 (-t)
        exact ⟨y, fun _ => ⟨hy, h6.le.trans (neg_nonpos.mpr (Nat.cast_nonneg t)),
          fun h => absurd h h4, fun _ => h6.le⟩, fun h => absurd h1 h⟩
    · exact ⟨0, fun h => absurd h h1, fun _ => rfl⟩
  choose y hy1 hy2 using hy
  -- a point that nearly attains the infimum of the quadratic
  have hz : ∀ (t : ℕ) (ω : Ω), ∃ z ∈ B, coneQuad H (G t ω) z ≤ 0 ∧
      coneQuad H (G t ω) z ≤ -quadValue H B (G t ω) + ((t : ℝ) + 1)⁻¹ := fun t ω => by
    have h3 : (0 : ℝ) < ((t : ℝ) + 1)⁻¹ := by positivity
    rw [quadValue, neg_neg]
    rcases le_or_gt 0 (sInf (coneQuad H (G t ω) '' B) + ((t : ℝ) + 1)⁻¹) with h5 | h5
    · exact ⟨0, h0, (coneQuad_zero _).le, by rwa [coneQuad_zero]⟩
    · obtain ⟨_, ⟨z, hz, rfl⟩, h6⟩ := exists_lt_of_csInf_lt (hB.image _)
        (lt_add_of_pos_right (sInf (coneQuad H (G t ω) '' B)) h3)
      exact ⟨z, hz, (h6.trans h5).le, h6.le⟩
  choose z hz1 hz2 hz3 using hz
  have h00 : Tendsto (fun t => R {ω | 0 ∉ D t ω}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hD 0) (fun _ => zero_le)
      fun t => measure_mono fun ω hω h => hω (h 0 h0 (by simp))
  have hyb : BoundedInProbability R y := by
    refine boundedInProbability_of_expansion (r := fun _ _ => 0) hH hG hZ
      (MeasureTheory.tendstoInMeasure_const _) ?_
    have h1 := h00.add hconv
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun t => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hcon
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at hcon
    exact hω (hcon.2 _ (hy1 t ω hcon.1).1 (hy1 t ω hcon.1).2.1)
  have hzb : BoundedInProbability R z := by
    refine boundedInProbability_of_expansion (r := fun _ _ => 0)
      (Z := fun t ω => coneQuad H (G t ω)) hH hG (fun _ _ => by
        simpa using MeasureTheory.tendstoInMeasure_const (l := atTop) (μ := R) fun _ : Ω => (0 : ℝ))
      (MeasureTheory.tendstoInMeasure_const _) ?_
    have : ∀ t, {ω | ¬ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → coneQuad H (G t ω) (s • z t ω) ≤ 0} = ∅ := fun t =>
      Set.eq_empty_of_forall_notMem fun ω hω => hω fun s hs hs1 =>
        coneQuad_smul_nonpos (quad_nonneg hH _) (hz2 t ω) hs hs1
    simp only [this, measure_empty, tendsto_const_nhds]
  have hzD : Tendsto (fun t => R {ω | z t ω ∉ D t ω}) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    obtain ⟨δ', hδ', hδ1⟩ := exists_ofReal_le (ENNReal.half_pos hδ.ne')
    obtain ⟨M, -, hM⟩ := hzb δ' hδ'
    filter_upwards [hM, ENNReal.tendsto_nhds_zero.mp (hD M) (δ / 2) (ENNReal.half_pos hδ.ne')]
      with t h2 h3
    refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
      ((add_le_add (h2.trans hδ1) h3).trans_eq (ENNReal.add_halves δ)))
    by_contra hcon
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt, not_not] at hcon
    exact hω (hcon.2 _ (hz1 t ω) hcon.1)
  have ha := hZ y hyb
  have hc := hZ z hzb
  have hq := hG.comp_continuous (continuous_quadValue hH hB)
  -- the infimum is finite
  have hun : Tendsto (fun t : ℕ => R {ω | (t : ℝ) ≤ 1 + |quadValue H B (G t ω)|}) atTop
      (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    obtain ⟨δ', hδ', hδ1⟩ := exists_ofReal_le hδ
    obtain ⟨M, -, hM⟩ := hq δ' hδ'
    filter_upwards [hM, tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 + M)] with t h2 h3
    refine (measure_mono fun ω hω => ?_).trans (h2.trans hδ1)
    rw [Set.mem_ofPred_eq] at hω ⊢
    rw [Real.norm_eq_abs]
    linarith
  have hinv : TendstoInMeasure R (fun (t : ℕ) (_ : Ω) => ((t : ℝ) + 1)⁻¹) atTop fun _ => 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (.of_forall fun _ =>
      ?_)
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 := tendstoInMeasure_prodMk ha (tendstoInMeasure_prodMk hc hinv)
  have h2 := tendstoInMeasure_comp h1
    (g := fun p : ℝ × ℝ × ℝ => |p.1| + |p.2.1| + |p.2.2|) (by fun_prop)
  simp only [abs_zero, add_zero] at h2
  refine tendstoInMeasure_of_dist_le' (Y := fun _ _ => (0 : ℝ))
    (MeasureTheory.tendstoInMeasure_const _) h2 ?_
  have h3 := (h00.add hzD).add (hun.add (tendstoInMeasure_iff_dist.mp ha 1 one_pos))
  simp only [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun t => (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add
      (measure_union_le _ _) (measure_union_le _ _)))
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le,
    dist_zero_right, Real.norm_eq_abs] at hcon
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hcon
  obtain ⟨m1, m2, m3, m4⟩ := hy1 t ω k1
  have k5 := coneQuad_ge_neg_quadValue hH (G t ω) (hDB t ω m1)
  have k6 := (abs_lt.mp k4).1
  have hbdd : BddBelow (Z t ω '' D t ω) := by
    by_contra h4
    linarith [m4 h4, le_abs_self (quadValue H B (G t ω))]
  refine hω ?_
  have k7 := csInf_le hbdd ⟨z t ω, k2, rfl⟩
  have k8 := m3 hbdd
  have k9 := hz3 t ω
  have k10 : (0 : ℝ) < ((t : ℝ) + 1)⁻¹ := by positivity
  rw [dist_zero_right, Real.norm_eq_abs, abs_le, abs_of_pos k10]
  constructor <;> linarith [neg_abs_le (Z t ω (y t ω) - coneQuad H (G t ω) (y t ω)),
    le_abs_self (Z t ω (z t ω) - coneQuad H (G t ω) (z t ω)),
    abs_nonneg (Z t ω (y t ω) - coneQuad H (G t ω) (y t ω)),
    abs_nonneg (Z t ω (z t ω) - coneQuad H (G t ω) (z t ω))]

end Probability

end ExperimentLib.Statistics.Asymptotics
