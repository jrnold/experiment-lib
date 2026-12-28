/-
Faridani & Leung (arXiv 2609.08335 v1), §3.3: the two examples given for Assumption 5
(`ScaledSiteMeans`).

* Example 2 says that translation-invariant outcomes satisfy Assumption 5. They need not: with
  `η` = Lebesgue measure plus a unit point mass at `0`, `Δ = [0, 1]`, and
  `Yₓ(S) = 1{S ∩ B(x, 1/2) ≠ ∅}`, the mean `μ(s, {s})` is `2/3` for `|s| ≤ 1/2` and `1/2` for
  `|s| > 1` (`translationInvariant_not_scaledSiteMeans`). If `η` is translation invariant too, both
  site means are constants (`scaledSiteMeans_of_translationInvariant`).
* Example 1 says that `Yₓ(S) = g(x/λₙ, S/λₙ)` with `g` free of `n` satisfies Assumption 5. It need
  not, because the annulus does not scale with `λₙ`: with `g(y, S) = min(y², 1)`, Lebesgue `η`, and
  `Δ = [0, 1]`, `μ(λₙx, ∅) = x² + 1/(3λₙ²)` (`scaledOutcome_not_scaledSiteMeans`). What holds is
  convergence, at every `x` where `g(·, {x})` and `g(·, ∅)` are continuous
  (`tendsto_siteMean_scaledOutcome`).
* `eq_of_scaledOutcome_spillover`: if the outcomes of Example 1 satisfy Assumption 1 with constants
  that do not depend on `n`, then `g(y, S)` depends on `S` only through whether `y ∈ S`, so a
  treatment has no effect on a unit at any other location.

See `docs/notes/faridani-leung-proof-check.md`.
-/
module

public import ExperimentLib.Papers.FaridaniLeung.Setting
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open MeasureTheory Set Filter Topology

namespace ExperimentLib.FaridaniLeung

/-! ### Example 2 -/

section Translation

variable {E : Type*} [NormedAddCommGroup E]

/-- [Translation-invariant outcomes](goal): `Yₓ(S) = Y_{x+z}(S + z)` for every `z`, for [an outcome
model](hyp:Y). -/
def TranslationInvariant (Y : E → Finset E → ℝ) : Prop :=
  ∀ x z S, Y x S = Y (x + z) (S.map (addRightEmbedding z))

variable [MeasurableSpace E] [BorelSpace E] {η : Measure E} {Δ : Set ℝ} {Y : E → Finset E → ℝ}

lemma measurableSet_annulus (hΔ : MeasurableSet Δ) (s : E) : MeasurableSet (annulus Δ s) :=
  (continuous_id.dist continuous_const).measurable hΔ

/-- With [a translation-invariant unit measure](hyp:η) and [translation-invariant
outcomes](hyp:hY), [the mean at `s` under `S + s` is the mean at `0` under `S`](goal). -/
lemma siteMean_translate [η.IsAddRightInvariant] (hΔ : MeasurableSet Δ)
    (hY : TranslationInvariant Y) (s : E) (S : Finset E) :
    siteMean η Δ Y s (S.map (addRightEmbedding s)) = siteMean η Δ Y 0 S := by
  have hpre : annulus Δ s = (fun x => x + -s) ⁻¹' annulus Δ (0 : E) := by
    ext x
    simp [annulus, dist_eq_norm, sub_eq_add_neg]
  have hden : η.real (annulus Δ s) = η.real (annulus Δ (0 : E)) := by
    rw [hpre, Measure.real, measure_preimage_add_right]; rfl
  have hnum : ∫ x in annulus Δ s, Y x (S.map (addRightEmbedding s)) ∂η
      = ∫ x in annulus Δ (0 : E), Y x S ∂η := by
    rw [← integral_indicator (measurableSet_annulus hΔ s),
      ← integral_indicator (measurableSet_annulus hΔ 0),
      ← integral_add_right_eq_self (μ := η) ((annulus Δ (0 : E)).indicator fun x => Y x S) (-s)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hx : x ∈ annulus Δ s ↔ x + -s ∈ annulus Δ (0 : E) := by rw [hpre]; rfl
    by_cases h : x ∈ annulus Δ s
    · simp only [indicator_of_mem h, indicator_of_mem (hx.mp h)]
      rw [hY (x + -s) s S, neg_add_cancel_right]
    · simp only [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hx.mpr h'))]
  unfold siteMean
  rw [hnum, hden]

/-- **Example 2, repaired.** If [the outcomes are translation invariant](hyp:hY) and do not change
with `n`, and [the unit measure `η` is translation invariant](hyp:η) as well, then [Assumption 5
holds](goal) for every sequence of scales and every law of the proto-sites. The proof takes `μ¹`
and `μ⁰` constant. -/
theorem scaledSiteMeans_of_translationInvariant [SMul ℝ E] [η.IsAddRightInvariant]
    (hΔ : MeasurableSet Δ) (hY : TranslationInvariant Y) (lam : ℕ → ℝ) (F₀ : Measure E) :
    ScaledSiteMeans η Δ (fun _ => Y) lam F₀ := by
  refine ⟨fun _ => siteMean η Δ Y 0 {0}, fun _ => siteMean η Δ Y 0 ∅, continuousOn_const,
    continuousOn_const, fun n => Eventually.of_forall fun x => ⟨?_, ?_⟩⟩
  · simpa using siteMean_translate hΔ hY (lam n • x) {0}
  · simpa using siteMean_translate hΔ hY (lam n • x) ∅

end Translation

/-- [Lebesgue measure plus a unit point mass at `0`](goal). -/
noncomputable def atomMeasure : Measure ℝ := volume + Measure.dirac 0

open Classical in
/-- [The outcome `Yₓ(S) = 1{S ∩ B(x, 1/2) ≠ ∅}`](goal) of [a unit](hyp:x) under [a treatment
set](hyp:S). -/
noncomputable def nearY (x : ℝ) (S : Finset ℝ) : ℝ := if ∃ y ∈ S, dist x y ≤ 1 / 2 then 1 else 0

lemma translationInvariant_nearY : TranslationInvariant nearY := by
  intro x z S
  simp [nearY]

lemma ptSpillover_nearY : PtSpillover nearY 1 1 := by
  intro x s hs S S' h
  rw [Real.rpow_neg_one, one_mul]
  by_cases hs2 : 1 / 2 ≤ s
  · have : (∃ y ∈ S, dist x y ≤ 1 / 2) ↔ ∃ y ∈ S', dist x y ≤ 1 / 2 :=
      ⟨fun ⟨y, hy, hd⟩ => ⟨y, (h y (hd.trans hs2)).mp hy, hd⟩,
        fun ⟨y, hy, hd⟩ => ⟨y, (h y (hd.trans hs2)).mpr hy, hd⟩⟩
    simp only [nearY, this, sub_self, abs_zero]
    positivity
  · have h1 : |nearY x S - nearY x S'| ≤ 1 := by
      unfold nearY; split_ifs <;> norm_num
    have h2 := inv_anti₀ hs (not_le.mp hs2).le
    norm_num at h2
    linarith

lemma annulus_Icc (s : ℝ) {a : ℝ} : annulus (Icc 0 a) s = Icc (s - a) (s + a) := by
  ext x
  simp only [annulus, mem_setOf_eq, mem_Icc, Real.dist_eq]
  constructor
  · rintro ⟨-, h⟩
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  · rintro ⟨h1, h2⟩
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma atomMeasure_real_Icc {a b : ℝ} (h : a ≤ b) :
    atomMeasure.real (Icc a b) = b - a + if a ≤ 0 ∧ 0 ≤ b then 1 else 0 := by
  rw [atomMeasure, measureReal_add_apply (by simp) (measure_ne_top _ _),
    Real.volume_real_Icc_of_le h]
  congr 1
  rw [Measure.real, Measure.dirac_apply' _ measurableSet_Icc]
  by_cases h0 : a ≤ 0 ∧ 0 ≤ b
  · rw [if_pos h0, indicator_of_mem (mem_Icc.mpr h0)]; simp
  · rw [if_neg h0, indicator_of_notMem (fun h' => h0 (mem_Icc.mp h'))]; simp

/-- [`μ(s, {s}) = η([s − 1/2, s + 1/2])/η([s − 1, s + 1])`](goal) for the outcome `nearY`. -/
lemma siteMean_nearY (s : ℝ) :
    siteMean atomMeasure (Icc 0 1) nearY s {s}
      = (1 + if s - 1 / 2 ≤ 0 ∧ 0 ≤ s + 1 / 2 then 1 else 0)
        / (2 + if s - 1 ≤ 0 ∧ 0 ≤ s + 1 then 1 else 0) := by
  have hf : (fun x => nearY x {s}) = (Icc (s - 1 / 2) (s + 1 / 2)).indicator 1 := by
    funext x
    have : (∃ y ∈ ({s} : Finset ℝ), dist x y ≤ 1 / 2) ↔ x ∈ Icc (s - 1 / 2) (s + 1 / 2) := by
      simp only [Finset.mem_singleton, exists_eq_left, mem_Icc, Real.dist_eq, abs_le]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases h : x ∈ Icc (s - 1 / 2) (s + 1 / 2)
    · rw [indicator_of_mem h, nearY, if_pos (this.mpr h)]; rfl
    · rw [indicator_of_notMem h, nearY, if_neg (fun h' => h (this.mp h'))]
  have hsub : Icc (s - 1 / 2) (s + 1 / 2) ⊆ Icc (s - 1) (s + 1) :=
    Icc_subset_Icc (by linarith) (by linarith)
  unfold siteMean
  rw [annulus_Icc, hf, integral_indicator_one measurableSet_Icc,
    measureReal_restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub,
    atomMeasure_real_Icc (by linarith), atomMeasure_real_Icc (by linarith)]
  congr 2 <;> ring

/-- **Example 2 is false as printed.** For `η` = Lebesgue measure plus a unit point mass at `0`,
`Δ = [0, 1]`, the outcome `Yₓ(S) = 1{S ∩ B(x, 1/2) ≠ ∅}`, `λₙ = n + 1`, and proto-sites uniform on
`[0, λₙ]`: [the outcome is translation invariant, satisfies Assumption 1 with `c = γ = 1`, and lies
in `[0, 1]`, every annulus has mass at least `2`, and Assumption 5 fails](goal). -/
theorem translationInvariant_not_scaledSiteMeans :
    TranslationInvariant nearY ∧ PtSpillover nearY 1 1 ∧ (∀ x S, 0 ≤ nearY x S ∧ nearY x S ≤ 1) ∧
      (∀ s, 2 ≤ atomMeasure.real (annulus (Icc 0 1) s)) ∧
      ¬ ScaledSiteMeans atomMeasure (Icc 0 1) (fun _ => nearY) (fun n => n + 1)
        (volume.restrict (Icc 0 1)) := by
  refine ⟨translationInvariant_nearY, ptSpillover_nearY, fun x S => ?_, fun s => ?_, ?_⟩
  · unfold nearY; split_ifs <;> norm_num
  · rw [annulus_Icc, atomMeasure_real_Icc (by linarith)]
    split_ifs <;> linarith
  rintro ⟨m₁, m₀, -, -, h⟩
  have h' := (ae_restrict_iff' measurableSet_Icc).mp (ae_all_iff.mpr h)
  have hpos : ∃ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo (0 : ℝ) (1 / 2) :=
    frequently_ae_mem_iff.mpr (by simp)
  obtain ⟨x, hx, hxm⟩ := (hpos.and_eventually h').exists
  have hm := hxm ⟨hx.1.le, by linarith [hx.2]⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / x)
  have hnx : 1 < ((n : ℝ) + 1) * x := by
    rw [div_lt_iff₀ hx.1] at hn
    nlinarith [hx.1]
  have e0 := (hm 0).1
  have en := (hm n).1
  simp only [smul_eq_mul, siteMean_nearY] at e0 en
  rw [if_pos (by constructor <;> push_cast <;> linarith [hx.1, hx.2]),
    if_pos (by constructor <;> push_cast <;> linarith [hx.1, hx.2])] at e0
  rw [if_neg (by rintro ⟨h1, -⟩; linarith), if_neg (by rintro ⟨h1, -⟩; linarith)] at en
  rw [← e0] at en
  norm_num at en

/-! ### Example 1 -/

section Scaled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- [The scale-normalized outcomes `Yₓ(S) = g(x/λₙ, S/λₙ)`](goal) of Example 1, for [a function
`g`](hyp:g), [the scales](hyp:lam), [an index](hyp:n), [a unit](hyp:x), and [a treatment
set](hyp:S). -/
noncomputable def scaledOutcome (g : E → Finset E → ℝ) (lam : ℕ → ℝ) (n : ℕ) (x : E)
    (S : Finset E) : ℝ :=
  g ((lam n)⁻¹ • x) (S.image fun y => (lam n)⁻¹ • y)

open Classical in
lemma scaledOutcome_smul (g : E → Finset E → ℝ) {lam : ℕ → ℝ} {n : ℕ} (h : lam n ≠ 0) (y : E)
    (S : Finset E) : scaledOutcome g lam n (lam n • y) (S.image fun z => lam n • z) = g y S := by
  have hS : (S.image fun z => lam n • z).image (fun z => (lam n)⁻¹ • z) = S := by
    ext z
    simp [inv_smul_smul₀ h]
  unfold scaledOutcome
  rw [hS, inv_smul_smul₀ h]

/-- **Example 1 under Assumption 1 has no spillovers.** Suppose [`λₙ → ∞`](hyp:hlam) and, for every
`n`, [the outcomes `g(x/λₙ, S/λₙ)` satisfy Assumption 1 with the same constants](hyp:h) and
[`γ > 0`](hyp:hγ). Then [`g(y, S) = g(y, S')` whenever `S` and `S'` agree about the
point `y` itself](hyp:hy). -/
theorem eq_of_scaledOutcome_spillover {g : E → Finset E → ℝ} {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop atTop) {c γ : ℝ} (hγ : 0 < γ)
    (h : ∀ n, PtSpillover (scaledOutcome g lam n) c γ) {y : E} {S S' : Finset E}
    (hy : y ∈ S ↔ y ∈ S') : g y S = g y S' := by
  classical
  obtain ⟨t, ht, hsep⟩ : ∃ t > 0, ∀ z ∈ S ∪ S', dist y z ≤ t → z = y := by
    have hcl : IsClosed (((S ∪ S').erase y : Finset E) : Set E) := Finset.isClosed _
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl y (by simp)
    refine ⟨ε / 2, by positivity, fun z hz hd => ?_⟩
    by_contra hne
    exact hball (Metric.mem_ball'.mpr (by linarith : dist y z < ε))
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hz⟩))
  have hbound : ∀ᶠ n in atTop, |g y S - g y S'| ≤ c * (lam n * t) ^ (-γ) := by
    filter_upwards [hlam.eventually_gt_atTop 0] with n hn
    rw [← scaledOutcome_smul g hn.ne' y S, ← scaledOutcome_smul g hn.ne' y S']
    refine h n (lam n • y) (lam n * t) (by positivity) _ _ fun w hw => ?_
    have key : ∀ T ⊆ S ∪ S', w ∈ T.image (fun z => lam n • z) → w = lam n • y ∧ y ∈ T := by
      intro T hT hwT
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hwT
      rw [dist_smul₀, Real.norm_of_nonneg hn.le] at hw
      have := hsep z (hT hz) (le_of_mul_le_mul_left hw hn)
      subst this
      exact ⟨rfl, hz⟩
    constructor
    · intro hwS
      obtain ⟨rfl, h1⟩ := key S Finset.subset_union_left hwS
      exact Finset.mem_image_of_mem _ (hy.mp h1)
    · intro hwS
      obtain ⟨rfl, h1⟩ := key S' Finset.subset_union_right hwS
      exact Finset.mem_image_of_mem _ (hy.mpr h1)
  have hlim : Tendsto (fun n => c * (lam n * t) ^ (-γ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hγ).comp (hlam.atTop_mul_const ht)).const_mul c
  have := ge_of_tendsto hlim hbound
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm this (abs_nonneg _)))

variable [MeasurableSpace E]

open Classical in
lemma tendsto_siteMean_scaledOutcome_aux {g : E → Finset E → ℝ} {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop atTop) {η : Measure E} {Δ : Set ℝ} {δ : ℝ} (hΔ : ∀ t ∈ Δ, t ≤ δ)
    (hη0 : ∀ s, η (annulus Δ s) ≠ 0) (hη : ∀ s, η (annulus Δ s) ≠ ⊤) {x : E} {T : Finset E}
    (hg : ContinuousAt (fun y => g y T) x)
    (hint : ∀ n s, ∀ S : Finset E,
      IntegrableOn (fun u => scaledOutcome g lam n u S) (annulus Δ s) η) :
    Tendsto (fun n => siteMean η Δ (scaledOutcome g lam n) (lam n • x)
      (T.image fun z => lam n • z)) atTop (𝓝 (g x T)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨κ, hκ, hclose⟩ := Metric.continuousAt_iff.mp hg (ε / 2) (by positivity)
  filter_upwards [hlam.eventually_gt_atTop 0, hlam.eventually_gt_atTop (δ / κ)] with n hn hnκ
  set A := annulus Δ (lam n • x)
  have hAr : η.real A ≠ 0 := by
    simp only [Measure.real, ne_eq, ENNReal.toReal_eq_zero_iff, not_or]
    exact ⟨hη0 _, hη _⟩
  have hc : (∫ _u in A, g x T ∂η) / η.real A = g x T := by
    rw [setIntegral_const, smul_eq_mul]; field_simp
  have hle := abs_average_sub_le (η := η) (A := A) (ε := ε / 2)
    (f := fun u => scaledOutcome g lam n u (T.image fun z => lam n • z)) (g := fun _ => g x T)
    (by positivity) (hint n _ _) (integrableOn_const (hη _)) (fun u hu => by
      have hu' : u = lam n • ((lam n)⁻¹ • u) := by rw [smul_inv_smul₀ hn.ne']
      have hd : dist ((lam n)⁻¹ • u) x < κ := by
        have h1 : dist u (lam n • x) ≤ δ := hΔ _ hu
        have h2 : dist ((lam n)⁻¹ • u) x = (lam n)⁻¹ * dist u (lam n • x) := by
          conv_lhs => rw [← inv_smul_smul₀ hn.ne' x]
          rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr hn).le]
        rw [h2, inv_mul_lt_iff₀ hn]
        rw [div_lt_iff₀ hκ] at hnκ
        linarith
      rw [hu', scaledOutcome_smul g hn.ne']
      exact (hclose hd).le)
  rw [hc] at hle
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hle (by linarith)

/-- **Example 1, repaired: convergence in place of equality.** Let [`λₙ → ∞`](hyp:hlam), let [`Δ` be
bounded](hyp:hΔ), and let [every annulus have positive](hyp:hη0) and [finite](hyp:hη) `η`-mass, with
[the outcomes integrable over it](hyp:hint). At every `x` where [`g(·, {x})`](hyp:hg1) and
[`g(·, ∅)`](hyp:hg0) are continuous, [the outcomes `Yₓ(S) = g(x/λₙ, S/λₙ)` have
`μ(λₙx, {λₙx}) → g(x, {x})` and `μ(λₙx, ∅) → g(x, ∅)`](goal). -/
theorem tendsto_siteMean_scaledOutcome {g : E → Finset E → ℝ} {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop atTop) {η : Measure E} {Δ : Set ℝ} {δ : ℝ} (hΔ : ∀ t ∈ Δ, t ≤ δ)
    (hη0 : ∀ s, η (annulus Δ s) ≠ 0) (hη : ∀ s, η (annulus Δ s) ≠ ⊤) {x : E}
    (hg1 : ContinuousAt (fun y => g y {x}) x) (hg0 : ContinuousAt (fun y => g y ∅) x)
    (hint : ∀ n s, ∀ S : Finset E,
      IntegrableOn (fun u => scaledOutcome g lam n u S) (annulus Δ s) η) :
    Tendsto (fun n => siteMean η Δ (scaledOutcome g lam n) (lam n • x) {lam n • x}) atTop
        (𝓝 (g x {x})) ∧
      Tendsto (fun n => siteMean η Δ (scaledOutcome g lam n) (lam n • x) ∅) atTop
        (𝓝 (g x ∅)) := by
  constructor
  · simpa using tendsto_siteMean_scaledOutcome_aux hlam hΔ hη0 hη hg1 hint
  · simpa using tendsto_siteMean_scaledOutcome_aux hlam hΔ hη0 hη hg0 hint

end Scaled

/-- [The function `g(y, S) = min(y², 1)`](goal) of [a location](hyp:y), which ignores the
treatments. -/
def capSq (y : ℝ) (_S : Finset ℝ) : ℝ := min (y ^ 2) 1

lemma continuous_scaledOutcome_capSq (lam : ℕ → ℝ) (n : ℕ) (S : Finset ℝ) :
    Continuous fun u => scaledOutcome capSq lam n u S := by
  unfold scaledOutcome capSq
  fun_prop

/-- For [`λ > 0`](hyp:hl) and [`|s| + 1 ≤ λ`](hyp:h1,h2), [the mean of `min((x/λ)², 1)` over
`[s − 1, s + 1]` is `(s² + 1/3)/λ²`](goal). -/
lemma siteMean_capSq {lam : ℕ → ℝ} {n : ℕ} {s : ℝ} (hl : 0 < lam n) (h1 : -lam n ≤ s - 1)
    (h2 : s + 1 ≤ lam n) (S : Finset ℝ) :
    siteMean volume (Icc 0 1) (scaledOutcome capSq lam n) s S = (s ^ 2 + 1 / 3) / lam n ^ 2 := by
  unfold siteMean
  rw [annulus_Icc, Real.volume_real_Icc_of_le (by linarith)]
  have e : ∫ x in Icc (s - 1) (s + 1), scaledOutcome capSq lam n x S
      = ∫ x in Icc (s - 1) (s + 1), ((lam n) ^ 2)⁻¹ * x ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    have hx2 : x ^ 2 ≤ lam n ^ 2 := by
      rw [sq_le_sq, abs_of_pos hl, abs_le]
      exact ⟨h1.trans hx.1, hx.2.trans h2⟩
    simp only [scaledOutcome, capSq, smul_eq_mul, mul_pow, inv_pow]
    refine min_eq_left ?_
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact hx2
  rw [e, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_const_mul, integral_pow]
  field_simp
  push_cast
  ring

/-- **Example 1 is false as printed.** Take Lebesgue `η`, `Δ = [0, 1]`, `λₙ = n + 4`, proto-sites
uniform on `[0, λₙ]`, and `Yₓ(S) = min((x/λₙ)², 1)`, which has the form `g(x/λₙ, S/λₙ)` with `g`
continuous and free of `n`. [The outcomes satisfy Assumption 1 with `c = γ = 1` for every `n`, and
Assumption 5 fails](goal), because `μ(λₙx, ∅) = x² + 1/(3λₙ²)`. -/
theorem scaledOutcome_not_scaledSiteMeans :
    (∀ n, PtSpillover (scaledOutcome capSq (fun n => (n : ℝ) + 4) n) 1 1) ∧
      ¬ ScaledSiteMeans volume (Icc 0 1) (scaledOutcome capSq fun n => (n : ℝ) + 4)
        (fun n => (n : ℝ) + 4) (volume.restrict (Icc 0 1)) := by
  constructor
  · intro n x s hs S S' _
    simp only [scaledOutcome, capSq, sub_self, abs_zero]
    positivity
  rintro ⟨m₁, m₀, -, -, h⟩
  have h' := (ae_restrict_iff' measurableSet_Icc).mp (ae_all_iff.mpr h)
  have hpos : ∃ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo (0 : ℝ) (1 / 2) :=
    frequently_ae_mem_iff.mpr (by simp)
  obtain ⟨x, hx, hxm⟩ := (hpos.and_eventually h').exists
  have hm := hxm ⟨hx.1.le, by linarith [hx.2]⟩
  have e0 := (hm 0).2
  have e1 := (hm 1).2
  rw [siteMean_capSq (by norm_num) (by simp only [smul_eq_mul]; push_cast; linarith [hx.1])
    (by simp only [smul_eq_mul]; push_cast; linarith [hx.2])] at e0
  rw [siteMean_capSq (by norm_num) (by simp only [smul_eq_mul]; push_cast; linarith [hx.1])
    (by simp only [smul_eq_mul]; push_cast; linarith [hx.2])] at e1
  rw [← e0] at e1
  simp only [smul_eq_mul] at e1
  push_cast at e1
  field_simp at e1
  norm_num at e1
  nlinarith

/-! ### Non-vacuity -/

/-- **The repaired Example 2 is not vacuous**: [with Lebesgue `η`, `Δ = [0, 1]`, and the outcome
`nearY`, Assumption 5 holds](goal) for `λₙ = n + 1` and uniform proto-sites. -/
theorem scaledSiteMeans_nearY :
    ScaledSiteMeans volume (Icc 0 1) (fun _ => nearY) (fun n => (n : ℝ) + 1)
      (volume.restrict (Icc (0 : ℝ) 1)) :=
  scaledSiteMeans_of_translationInvariant measurableSet_Icc translationInvariant_nearY _ _

/-- **The repaired Example 1 is not vacuous**: [in the counterexample's configuration, `μ(λₙx, ∅)`
and `μ(λₙx, {λₙx})` both converge to `min(x², 1)`](goal) at [every `x`](hyp:x). -/
theorem tendsto_siteMean_capSq (x : ℝ) :
    Tendsto (fun n : ℕ => siteMean volume (Icc 0 1) (scaledOutcome capSq (fun n => (n : ℝ) + 4) n)
        (((n : ℝ) + 4) • x) {((n : ℝ) + 4) • x}) atTop (𝓝 (min (x ^ 2) 1)) ∧
      Tendsto (fun n : ℕ => siteMean volume (Icc 0 1)
        (scaledOutcome capSq (fun n => (n : ℝ) + 4) n) (((n : ℝ) + 4) • x) ∅) atTop
        (𝓝 (min (x ^ 2) 1)) :=
  tendsto_siteMean_scaledOutcome (g := capSq) (lam := fun n => (n : ℝ) + 4)
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) (Δ := Icc 0 1) (δ := 1)
    (fun _ ht => ht.2)
    (fun s => by rw [annulus_Icc]; simp) (fun s => by rw [annulus_Icc]; simp)
    (by unfold capSq; fun_prop) (by unfold capSq; fun_prop)
    (fun n s S => by
      rw [annulus_Icc]
      exact (continuous_scaledOutcome_capSq _ n S).integrableOn_Icc)

end ExperimentLib.FaridaniLeung
