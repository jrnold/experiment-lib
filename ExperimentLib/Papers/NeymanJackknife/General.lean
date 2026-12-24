/-
Park & Wager (arXiv:2604.24017v2), §5.1: Theorem 11 (`main_indep`) and eq. (two_stage_NJ) as the
paper states them, for independent entries in arbitrary measurable spaces.

`W ∼ Measure.pi μ` on `∀ i, X i`, with `μ i` any probability measures.

* `integral_swap`: exchanging the `A`-coordinates of two independent copies preserves integrals.
* `intOutM μ A f`: `E[f | W_{−A}]`, by averaging over fresh coordinates in `A`
  (`condExp_ae_eq_intOutM` identifies it with Mathlib's conditional expectation).
* `Bd f` (bounded and measurable), and `projFam μ`, the instance of `ProjFamily` on such `f`.
* Theorem 11: `nj_conservative_meas` (any `λ ≤ min_j Pr(j ∈ S)`), `nj_conservative_meas_min`
  (`s_eff = m min_j Pr(j ∈ S)`). `f` is square integrable, the proxies are measurable, and `E V̂`
  is the integral of a nonnegative function, which may be `∞`. The bounded case is the Hoeffding
  algebra of `Projections.lean`; truncating `f` and the proxies gives the rest.
* Eq. (two_stage_NJ), any `f` and any proxies: `njSum_qParts_gen`, `nj_conservative_parts_meas`.
-/
module

public import ExperimentLib.Papers.NeymanJackknife.Projections
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

@[expose] public section

open scoped BigOperators ENNReal Topology
open Finset MeasureTheory ProbabilityTheory Filter

namespace ExperimentLib
namespace NeymanJackknife

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-! ### Swapping coordinates of two independent copies -/

omit [Fintype ι] in
lemma measurable_mergeOn (A : Finset ι) :
    Measurable (fun p : (∀ i, X i) × (∀ i, X i) => mergeOn A p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : i ∈ A
  · simpa [mergeOn, h, Function.comp_def] using (measurable_pi_apply i).comp measurable_fst
  · simpa [mergeOn, h, Function.comp_def] using (measurable_pi_apply i).comp measurable_snd

/-- **The swap lemma.** [Exchanging the `A`-coordinates of two independent copies preserves their
joint law](goal). -/
theorem measurePreserving_swap (A : Finset ι) :
    MeasurePreserving (fun p : (∀ i, X i) × (∀ i, X i) => (mergeOn A p.1 p.2, mergeOn A p.2 p.1))
      ((Measure.pi μ).prod (Measure.pi μ)) ((Measure.pi μ).prod (Measure.pi μ)) := by
  have hm : Measurable
      (fun p : (∀ i, X i) × (∀ i, X i) => (mergeOn A p.1 p.2, mergeOn A p.2 p.1)) :=
    (measurable_mergeOn A).prodMk ((measurable_mergeOn A).comp measurable_swap)
  refine ⟨hm, ?_⟩
  have span : (Measure.pi μ).FiniteSpanningSetsIn
      (Set.pi Set.univ '' Set.pi Set.univ fun i => { s : Set (X i) | MeasurableSet s }) :=
    ⟨fun _ => Set.univ, fun _ => ⟨fun _ => Set.univ, by simp, by simp⟩,
      fun _ => measure_lt_top _ _, Set.iUnion_const _⟩
  refine (Measure.prod_eq_generateFrom generateFrom_pi generateFrom_pi isPiSystem_pi
    isPiSystem_pi span span ?_).symm
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have hs' : ∀ i, MeasurableSet (s i) := fun i => hs i (Set.mem_univ i)
  have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ i)
  rw [Measure.map_apply hm ((MeasurableSet.univ_pi hs').prod (MeasurableSet.univ_pi ht'))]
  have hpre : (fun p : (∀ i, X i) × (∀ i, X i) => (mergeOn A p.1 p.2, mergeOn A p.2 p.1)) ⁻¹'
        (Set.pi Set.univ s ×ˢ Set.pi Set.univ t)
      = (Set.pi Set.univ fun i => if i ∈ A then s i else t i) ×ˢ
          (Set.pi Set.univ fun i => if i ∈ A then t i else s i) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies,
      ← forall_and]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ A <;> simp [mergeOn, h, and_comm]
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ A <;> simp [h, mul_comm]

/-- [`E G(swapped pair) = E G(pair)`](goal) for [measurable `G`](hyp:hG). -/
lemma integral_swap (A : Finset ι) {G : (∀ i, X i) × (∀ i, X i) → ℝ} (hG : Measurable G) :
    ∫ p, G (mergeOn A p.1 p.2, mergeOn A p.2 p.1) ∂(Measure.pi μ).prod (Measure.pi μ)
      = ∫ p, G p ∂(Measure.pi μ).prod (Measure.pi μ) := by
  have mp := measurePreserving_swap μ A
  conv_rhs => rw [← mp.map_eq]
  rw [integral_map mp.measurable.aemeasurable hG.aestronglyMeasurable]

/-! ### Bounded measurable functions -/

/-- [`f` is measurable and bounded](goal). -/
def Bd {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∃ C, ∀ w, |f w| ≤ C

section Bd

variable {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}

lemma Bd.const (c : ℝ) : Bd (fun _ : Ω => c) :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma Bd.add (hf : Bd f) (hg : Bd g) : Bd (fun w => f w + g w) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, C', hC'⟩ := hg
  exact ⟨hf.add hg, C + C', fun w => (abs_add_le _ _).trans (add_le_add (hC w) (hC' w))⟩

lemma Bd.mul (hf : Bd f) (hg : Bd g) : Bd (fun w => f w * g w) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, C', hC'⟩ := hg
  exact ⟨hf.mul hg, C * C', fun w => by
    rw [abs_mul]
    exact mul_le_mul (hC w) (hC' w) (abs_nonneg _) ((abs_nonneg _).trans (hC w))⟩

lemma Bd.const_mul (c : ℝ) (hf : Bd f) : Bd (fun w => c * f w) := (Bd.const c).mul hf

lemma Bd.sub (hf : Bd f) (hg : Bd g) : Bd (fun w => f w - g w) := by
  have := hf.add (hg.const_mul (-1))
  simpa [sub_eq_add_neg] using this

lemma Bd.sq (hf : Bd f) : Bd (fun w => f w ^ 2) := by simpa only [pow_two] using hf.mul hf

lemma Bd.sum {κ : Type*} (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ k ∈ s, Bd (f k)) :
    Bd (fun w => ∑ k ∈ s, f k w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bd.const (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

lemma Bd.comp {Ω' : Type*} [MeasurableSpace Ω'] (hf : Bd f) {φ : Ω' → Ω} (hφ : Measurable φ) :
    Bd (fun w => f (φ w)) := ⟨hf.1.comp hφ, hf.2.imp fun _ h _ => h _⟩

lemma Bd.integrable (hf : Bd f) (P : Measure Ω) [IsFiniteMeasure P] : Integrable f P := by
  obtain ⟨hm, C, hC⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)

lemma Bd.memLp (hf : Bd f) (P : Measure Ω) [IsFiniteMeasure P] (p : ℝ≥0∞) : MemLp f p P := by
  obtain ⟨hm, C, hC⟩ := hf
  exact MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)

end Bd

/-! ### `E[f | W_{−A}]` -/

/-- [`E[f | W_{−A}]`](goal) under [the product law](hyp:μ): average [`f`](hyp:f) over fresh
coordinates in [`A`](hyp:A). -/
noncomputable def intOutM (A : Finset ι) (f : (∀ i, X i) → ℝ) (w : ∀ i, X i) : ℝ :=
  ∫ v, f (mergeOn A v w) ∂Measure.pi μ

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma depOutside_intOutM (A : Finset ι) (f : (∀ i, X i) → ℝ) : DepOutside A (intOutM μ A f) := by
  intro w w' h
  unfold intOutM
  congr 1; funext v; congr 1; funext i
  by_cases hi : i ∈ A
  · simp [mergeOn, hi]
  · simp [mergeOn, hi, h i hi]

lemma intOutM_of_depOutside (A : Finset ι) (g : (∀ i, X i) → ℝ) (hg : DepOutside A g) :
    intOutM μ A g = g := by
  funext w
  have : ∀ v, g (mergeOn A v w) = g w := fun v => hg _ w fun i hi => mergeOn_eq_outside A v w i hi
  simp [intOutM, this]

lemma Bd.intOutM {f : (∀ i, X i) → ℝ} (hf : Bd f) (A : Finset ι) : Bd (intOutM μ A f) := by
  obtain ⟨hm, C, hC⟩ := hf
  refine ⟨?_, C, fun w => ?_⟩
  · have h : StronglyMeasurable (fun p : (∀ i, X i) × (∀ i, X i) => f (mergeOn A p.2 p.1)) :=
      (hm.comp ((measurable_mergeOn A).comp measurable_swap)).stronglyMeasurable
    exact h.integral_prod_right.measurable
  · have := norm_integral_le_of_norm_le_const (μ := Measure.pi μ)
      (f := fun v => f (mergeOn A v w)) (C := C) (ae_of_all _ fun v => hC _)
    simpa [NeymanJackknife.intOutM] using this

omit [Fintype ι] in
lemma bd_mergeOn {f : (∀ i, X i) → ℝ} (hf : Bd f) (A : Finset ι) (w : ∀ i, X i) :
    Bd (fun v => f (mergeOn A v w)) :=
  hf.comp ((measurable_mergeOn A).comp (measurable_id.prodMk measurable_const))

/-- [`E E' h(merge) = E h`](goal): merging two independent copies gives a copy. -/
lemma integral_merge {h : (∀ i, X i) → ℝ} (hh : Bd h) (B : Finset ι) :
    ∫ w, ∫ v, h (mergeOn B v w) ∂Measure.pi μ ∂Measure.pi μ = ∫ w, h w ∂Measure.pi μ := by
  have hb : Bd (fun p : (∀ i, X i) × (∀ i, X i) => h (mergeOn B p.1 p.2)) :=
    hh.comp (measurable_mergeOn B)
  have h1 := integral_swap μ B (G := fun p => h p.1) (hh.1.comp measurable_fst)
  have h2 := integral_prod_symm _ (hb.integrable ((Measure.pi μ).prod (Measure.pi μ)))
  have h3 := integral_prod (fun p : (∀ i, X i) × (∀ i, X i) => h p.1)
    ((hh.comp measurable_fst).integrable ((Measure.pi μ).prod (Measure.pi μ)))
  simp only at h1 h2 h3
  rw [← h2, h1, h3]
  simp

/-- **`E[· | W_{−A}]` is self-adjoint**: [`E[E[f|W_{−A}] g] = E[f E[g|W_{−A}]]`](goal). -/
lemma integral_intOutM_mul {f g : (∀ i, X i) → ℝ} (hf : Bd f) (hg : Bd g) (A : Finset ι) :
    ∫ w, intOutM μ A f w * g w ∂Measure.pi μ = ∫ w, f w * intOutM μ A g w ∂Measure.pi μ := by
  have hb1 : Bd (fun p : (∀ i, X i) × (∀ i, X i) => f (mergeOn A p.1 p.2) * g p.2) :=
    (hf.comp (measurable_mergeOn A)).mul (hg.comp measurable_snd)
  have hb2 : Bd (fun p : (∀ i, X i) × (∀ i, X i) => f p.1 * g (mergeOn A p.2 p.1)) :=
    (hf.comp measurable_fst).mul (hg.comp ((measurable_mergeOn A).comp measurable_swap))
  have h1 := integral_swap μ A hb2.1
  simp only [mergeOn_mergeOn_swap] at h1
  have h2 := integral_prod_symm _ (hb1.integrable ((Measure.pi μ).prod (Measure.pi μ)))
  have h3 := integral_prod _ (hb2.integrable ((Measure.pi μ).prod (Measure.pi μ)))
  simp only at h2 h3
  simp only [intOutM, ← integral_mul_const, ← integral_const_mul]
  rw [← h2, ← h3, h1]

/-- [Integrating out `B` then `A` integrates out `A ∪ B`](goal). -/
lemma intOutM_intOutM {f : (∀ i, X i) → ℝ} (hf : Bd f) (A B : Finset ι) :
    intOutM μ A (intOutM μ B f) = intOutM μ (A ∪ B) f := by
  funext w
  have hm : ∀ u v, mergeOn B u (mergeOn A v w) = mergeOn (A ∪ B) (mergeOn B u v) w := by
    intro u v; funext i
    by_cases hB : i ∈ B <;> by_cases hA : i ∈ A <;> simp [mergeOn, hA, hB]
  unfold intOutM
  simp only [hm]
  exact integral_merge μ (h := fun z => f (mergeOn (A ∪ B) z w)) (bd_mergeOn hf _ w) B

/-- [Bounded measurable functions](goal), as a real vector space. -/
def BdFun (X : ι → Type*) [∀ i, MeasurableSpace (X i)] : Submodule ℝ ((∀ i, X i) → ℝ) where
  carrier := {f | Bd f}
  add_mem' hf hg := Bd.add hf hg
  zero_mem' := Bd.const 0
  smul_mem' c _ hf := Bd.const_mul c hf

/-- **The projections `E[· | W_{−A}]` on bounded measurable functions**, [a
`ProjFamily`](goal) for [a product law](hyp:μ), with form `⟨f, g⟩ = E[fg]`. -/
noncomputable def projFam : ProjFamily ι (BdFun X) where
  form := LinearMap.mk₂ ℝ (fun f g => ∫ w, f.1 w * g.1 w ∂Measure.pi μ)
    (fun f f' g => by
      rw [← integral_add ((Bd.mul f.2 g.2).integrable _) ((Bd.mul f'.2 g.2).integrable _)]
      exact integral_congr_ae (ae_of_all _ fun w => add_mul (f.1 w) (f'.1 w) (g.1 w)))
    (fun c f g => by
      rw [smul_eq_mul, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun w => mul_assoc c (f.1 w) (g.1 w)))
    (fun f g g' => by
      rw [← integral_add ((Bd.mul f.2 g.2).integrable _) ((Bd.mul f.2 g'.2).integrable _)]
      exact integral_congr_ae (ae_of_all _ fun w => mul_add (f.1 w) (g.1 w) (g'.1 w)))
    (fun c f g => by
      rw [smul_eq_mul, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun w => mul_left_comm (f.1 w) c (g.1 w)))
  form_comm f g := integral_congr_ae (ae_of_all _ fun w => mul_comm (f.1 w) (g.1 w))
  form_nonneg f := integral_nonneg fun w => mul_self_nonneg (f.1 w)
  P A :=
    { toFun := fun f => ⟨intOutM μ A f.1, Bd.intOutM μ f.2 A⟩
      map_add' := fun f g => Subtype.ext (funext fun w =>
        integral_add ((bd_mergeOn f.2 A w).integrable _) ((bd_mergeOn g.2 A w).integrable _))
      map_smul' := fun c f => Subtype.ext (funext fun w => integral_const_mul c _) }
  P_symm A f g := integral_intOutM_mul μ f.2 g.2 A
  P_P A B f := Subtype.ext (intOutM_intOutM μ f.2 A B)
  P_empty f := Subtype.ext (intOutM_of_depOutside μ ∅ f.1 fun w w' h => by
    rw [funext fun i => h i (Finset.notMem_empty i)])

lemma projFam_nsq (f : BdFun X) : (projFam μ).nsq f = ∫ w, f.1 w ^ 2 ∂Measure.pi μ :=
  integral_congr_ae (ae_of_all _ fun w => (pow_two (f.1 w)).symm)

lemma projFam_P (A : Finset ι) (f : BdFun X) : ((projFam μ).P A f).1 = intOutM μ A f.1 := rfl

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma intOutM_univ (f : (∀ i, X i) → ℝ) (w : ∀ i, X i) :
    intOutM μ Finset.univ f w = ∫ v, f v ∂Measure.pi μ := by
  have h : ∀ v : ∀ i, X i, mergeOn Finset.univ v w = v := fun v => funext fun i => by simp [mergeOn]
  simp [intOutM, h]

lemma projFam_var (f : BdFun X) : (projFam μ).var f = Var[f.1; Measure.pi μ] := by
  rw [variance_eq_integral f.2.1.aemeasurable, ProjFamily.var, projFam_nsq]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  change (f.1 w - intOutM μ Finset.univ f.1 w) ^ 2 = _
  rw [intOutM_univ]

/-- [`intOutM μ A f` is a version of the conditional expectation of `f` given `W_{−A}`](goal), for
[bounded measurable `f`](hyp:hf). -/
theorem condExp_ae_eq_intOutM {f : (∀ i, X i) → ℝ} (hf : Bd f) (A : Finset ι) :
    (Measure.pi μ)[f | MeasurableSpace.comap
        (fun (w : ∀ i, X i) (i : {i // i ∉ A}) => w i) inferInstance]
      =ᵐ[Measure.pi μ] intOutM μ A f := by
  have hr : Measurable (fun (w : ∀ i, X i) (i : {i // i ∉ A}) => w i) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hdep := depOutside_intOutM μ A f
  refine (ae_eq_condExp_of_forall_setIntegral_eq hr.comap_le (hf.integrable _)
    (fun _ _ _ => ((hf.intOutM μ A).integrable _).integrableOn) ?_ ?_).symm
  · rintro _ ⟨t, ht, rfl⟩ _
    set s := (fun (w : ∀ i, X i) (i : {i // i ∉ A}) => w i) ⁻¹' t
    have hs : MeasurableSet s := hr ht
    set g : (∀ i, X i) → ℝ := s.indicator fun _ => 1
    have hg : Bd g := ⟨measurable_const.indicator hs, 1, fun w => by
      by_cases h : w ∈ s <;> simp [g, h]⟩
    have hgd : DepOutside A g := fun w w' h => by
      have : w ∈ s ↔ w' ∈ s := by
        change (fun i : {i // i ∉ A} => w i) ∈ t ↔ (fun i : {i // i ∉ A} => w' i) ∈ t
        have e : (fun i : {i // i ∉ A} => w i.1) = fun i : {i // i ∉ A} => w' i.1 :=
          funext fun i => h i.1 i.2
        rw [e]
      by_cases hw : w ∈ s
      · have hw' := this.mp hw
        simp [g, hw, hw']
      · have hw' : w' ∉ s := fun h' => hw (this.mpr h')
        simp [g, hw, hw']
    have key := integral_intOutM_mul μ hf hg A
    rw [intOutM_of_depOutside μ A g hgd] at key
    have e : ∀ F : (∀ i, X i) → ℝ, ∫ w in s, F w ∂Measure.pi μ = ∫ w, F w * g w ∂Measure.pi μ :=
      fun F => by
        rw [← integral_indicator hs]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        by_cases h : w ∈ s <;> simp [g, h]
    rw [e, e, key]
  · -- `intOutM μ A f` is measurable with respect to `W_{−A}`
    refine StronglyMeasurable.aestronglyMeasurable ?_
    obtain ⟨w0⟩ : Nonempty (∀ i, X i) := (Measure.pi μ).nonempty_of_neZero
    set ext : (∀ i : {i // i ∉ A}, X i) → ∀ i, X i :=
      fun z i => if h : i ∈ A then w0 i else z ⟨i, h⟩
    have hext : Measurable ext := measurable_pi_iff.mpr fun i => by
      by_cases h : i ∈ A
      · simp [ext, h]
      · simpa [ext, h] using measurable_pi_apply (⟨i, h⟩ : {i // i ∉ A})
    have : intOutM μ A f
        = (intOutM μ A f ∘ ext) ∘ fun (w : ∀ i, X i) (i : {i // i ∉ A}) => w i := by
      funext w
      exact hdep _ _ fun i hi => by simp [ext, hi]
    rw [this]
    exact (((hf.intOutM μ A).1.comp hext).comp (comap_measurable _)).stronglyMeasurable

/-! ### Theorem 11 -/

/-- Theorem 11 for bounded `f` and proxies. -/
lemma nj_conservative_bdd (q : Finset ι → ℝ) (hq : ∀ A, 0 ≤ q A) (lam : ℝ)
    (hlam : ∀ j, lam ≤ inclProb q j) {f : (∀ i, X i) → ℝ} (hf : Bd f)
    {g : Finset ι → (∀ i, X i) → ℝ} (hgb : ∀ A, Bd (g A)) (hg : Computable g) :
    lam * Var[f; Measure.pi μ] ≤ ∫ w, ∑ A, q A * (f w - g A w) ^ 2 ∂Measure.pi μ := by
  set F := projFam μ
  have h := F.efronStein_subset ⟨f, hf⟩ q hq lam hlam
  rw [projFam_var] at h
  rw [integral_finsetSum _ fun A _ => (((hf.sub (hgb A)).sq.const_mul (q A)).integrable _)]
  refine h.trans (Finset.sum_le_sum fun A _ => ?_)
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hq A)
  have h2 := F.nsq_sub_eq_add A ⟨f, hf⟩ ⟨g A, hgb A⟩
    (Subtype.ext (intOutM_of_depOutside μ A (g A) (hg A)))
  have h3 : F.nsq (⟨f, hf⟩ - ⟨g A, hgb A⟩) = ∫ w, (f w - g A w) ^ 2 ∂Measure.pi μ :=
    projFam_nsq μ _
  rw [← h3, h2]
  exact le_add_of_nonneg_right (F.nsq_nonneg _)

/-- [Truncation at `±n`](goal). -/
noncomputable def clip (n : ℕ) (x : ℝ) : ℝ := max (min x n) (-n)

lemma measurable_clip (n : ℕ) : Measurable (clip n) :=
  (measurable_id.min measurable_const).max measurable_const

lemma abs_clip_le (n : ℕ) (x : ℝ) : |clip n x| ≤ n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

lemma abs_clip_le_abs (n : ℕ) (x : ℝ) : |clip n x| ≤ |x| := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine abs_le.mpr ⟨?_, max_le ((min_le_left _ _).trans (le_abs_self x))
    (by linarith [abs_nonneg x])⟩
  rcases le_total x n with h | h
  · rw [clip, min_eq_left h]; exact (neg_abs_le x).trans (le_max_left _ _)
  · rw [clip, min_eq_right h]
    exact (neg_nonpos.mpr (abs_nonneg x)).trans (hn.trans (le_max_left _ _))

lemma abs_clip_sub_le (n : ℕ) (x y : ℝ) : |clip n x - clip n y| ≤ |x - y| := by
  unfold clip
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

lemma tendsto_clip (x : ℝ) : Tendsto (fun n : ℕ => clip n x) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with n hn
  have h : |x| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [clip, min_eq_left ((le_abs_self x).trans h), max_eq_left (neg_le.mp
    ((neg_le_abs x).trans h))]

/-- [The variances of the truncations converge](goal) for [square-integrable `f`](hyp:hf). -/
lemma tendsto_variance_clip {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hfm : Measurable f) (hf : MemLp f 2 P) :
    Tendsto (fun n : ℕ => Var[fun w => clip n (f w); P]) atTop (𝓝 Var[f; P]) := by
  have hb : ∀ n : ℕ, Bd (fun w => clip n (f w)) := fun n =>
    ⟨(measurable_clip n).comp hfm, n, fun w => abs_clip_le n _⟩
  have h1 : Tendsto (fun n : ℕ => ∫ w, clip n (f w) ∂P) atTop (𝓝 (∫ w, f w ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun w => |f w|)
      (fun n => (hb n).1.aestronglyMeasurable) (hf.integrable (by norm_num)).abs
      (fun n => ae_of_all _ fun w => abs_clip_le_abs n _)
      (ae_of_all _ fun w => tendsto_clip _)
  have h2 : Tendsto (fun n : ℕ => ∫ w, clip n (f w) ^ 2 ∂P) atTop (𝓝 (∫ w, f w ^ 2 ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun w => f w ^ 2)
      (fun n => (hb n).sq.1.aestronglyMeasurable) hf.integrable_sq
      (fun n => ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_pow, ← sq_abs (f w)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_clip_le_abs n _) 2)
      (ae_of_all _ fun w => (tendsto_clip _).pow 2)
  have e : ∀ n : ℕ, Var[fun w => clip n (f w); P]
      = ∫ w, clip n (f w) ^ 2 ∂P - (∫ w, clip n (f w) ∂P) ^ 2 := fun n =>
    variance_eq_sub ((hb n).memLp P 2)
  simp only [e]
  rw [show Var[f; P] = ∫ w, f w ^ 2 ∂P - (∫ w, f w ∂P) ^ 2 from variance_eq_sub hf]
  exact h2.sub (h1.pow 2)

/-- **Theorem 11, any `λ`, as the paper states it.** Let [`W` have independent entries in arbitrary
measurable spaces](hyp:μ) and `S`, independent of `W`, have [nonnegative weights `q`](hyp:hq). For
[positive](hyp:hpos) [`λ ≤ Pr(j ∈ S)` for every `j`](hyp:hlam), [square-integrable `f`](hyp:hf) and
[measurable](hyp:hgm) [proxies computable from `W_{−A}`](hyp:hg), [`Var f(W) ≤ E[(1/λ) ∑_A q_A
(f(W) − g(A, W_{−A}))²]`](goal), the right side in `[0, ∞]`. -/
theorem nj_conservative_meas (q : Finset ι → ℝ) (hq : ∀ A, 0 ≤ q A) (lam : ℝ) (hpos : 0 < lam)
    (hlam : ∀ j, lam ≤ inclProb q j) {f : (∀ i, X i) → ℝ} (hfm : Measurable f)
    (hf : MemLp f 2 (Measure.pi μ)) {g : Finset ι → (∀ i, X i) → ℝ} (hgm : ∀ A, Measurable (g A))
    (hg : Computable g) :
    ENNReal.ofReal Var[f; Measure.pi μ]
      ≤ ∫⁻ w, ENNReal.ofReal ((1 / lam) * ∑ A, q A * (f w - g A w) ^ 2) ∂Measure.pi μ := by
  set V : (∀ i, X i) → ℝ := fun w => (1 / lam) * ∑ A, q A * (f w - g A w) ^ 2
  have hVm : Measurable V := by
    refine measurable_const.mul (Finset.measurable_sum _ fun A _ => ?_)
    exact measurable_const.mul ((hfm.sub (hgm A)).pow_const 2)
  have hV0 : ∀ w, 0 ≤ V w := fun w => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun A _ => mul_nonneg (hq A) (sq_nonneg _))
  rcases eq_or_ne (∫⁻ w, ENNReal.ofReal (V w) ∂Measure.pi μ) ⊤ with htop | htop
  · rw [htop]; exact le_top
  have hVi : Integrable V (Measure.pi μ) :=
    (lintegral_ofReal_ne_top_iff_integrable hVm.aestronglyMeasurable (ae_of_all _ hV0)).mp htop
  rw [← ofReal_integral_eq_lintegral_ofReal hVi (ae_of_all _ hV0)]
  refine ENNReal.ofReal_le_ofReal (le_of_tendsto (tendsto_variance_clip _ hfm hf)
    (Eventually.of_forall fun n => ?_))
  have hfb : Bd (fun w => clip n (f w)) :=
    ⟨(measurable_clip n).comp hfm, n, fun w => abs_clip_le n _⟩
  have hgb : ∀ A, Bd (fun w => clip n (g A w)) := fun A =>
    ⟨(measurable_clip n).comp (hgm A), n, fun w => abs_clip_le n _⟩
  have h := nj_conservative_bdd μ q hq lam hlam hfb hgb
    (fun A w w' hw => congrArg (clip n) (hg A w w' hw))
  have h' : Var[fun w => clip n (f w); Measure.pi μ] ≤ (1 / lam) *
      ∫ w, ∑ A, q A * (clip n (f w) - clip n (g A w)) ^ 2 ∂Measure.pi μ := by
    rw [one_div, le_inv_mul_iff₀ hpos]; exact h
  refine h'.trans ?_
  rw [← integral_const_mul]
  refine integral_mono ((Bd.const_mul _ (Bd.sum _ fun A _ =>
    (hfb.sub (hgb A)).sq.const_mul (q A))).integrable _) hVi fun w => ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ =>
    mul_le_mul_of_nonneg_left ?_ (hq A)) (by positivity)
  exact sq_le_sq.mpr (abs_clip_sub_le n _ _)

/-- **Theorem 11 (main_indep).** Let [`W` have independent entries in arbitrary measurable
spaces](hyp:μ), `S ⊥ W` have [weights `q`](hyp:hq), and [`s_eff = m · min_j Pr(j ∈ S) >
0`](hyp:hs). For [square-integrable `f`](hyp:hf) and [measurable](hyp:hgm) [proxies computable
from `W_{−A}`](hyp:hg), [`Var f(W) ≤ E V̂`, `V̂ = (m/s_eff) ∑_A Pr(S = A)(f(W) −
f^{(−A)}(W_{−A}))²`](goal), with `E V̂` in `[0, ∞]`. -/
theorem nj_conservative_meas_min [Nonempty ι] (q : Finset ι → ℝ) (hq : ∀ A, 0 ≤ q A)
    (hs : 0 < sEffIndep q) {f : (∀ i, X i) → ℝ} (hfm : Measurable f)
    (hf : MemLp f 2 (Measure.pi μ)) {g : Finset ι → (∀ i, X i) → ℝ} (hgm : ∀ A, Measurable (g A))
    (hg : Computable g) :
    ENNReal.ofReal Var[f; Measure.pi μ]
      ≤ ∫⁻ w, ENNReal.ofReal
          ((Fintype.card ι / sEffIndep q) * ∑ A, q A * (f w - g A w) ^ 2) ∂Measure.pi μ := by
  have hm : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hmin : 0 < Finset.univ.inf' Finset.univ_nonempty (inclProb q) := by
    unfold sEffIndep at hs; exact pos_of_mul_pos_right hs hm.le
  have h := nj_conservative_meas μ q hq _ hmin
    (fun j => Finset.inf'_le _ (Finset.mem_univ j)) hfm hf hgm hg
  have e : (Fintype.card ι : ℝ) / sEffIndep q
      = 1 / Finset.univ.inf' Finset.univ_nonempty (inclProb q) := by
    unfold sEffIndep; rw [div_mul_cancel_left₀ hm.ne', one_div]
  rwa [e]

/-! ### Eq. (two_stage_NJ) -/

section Parts

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [∀ i, MeasurableSpace (X i)] in
/-- **Eq. (two_stage_NJ)**, for [any estimator](hyp:f) and [any proxies](hyp:g). With `S` a
uniformly random part of [a partition](hyp:pt), `s_eff = m/K` and [`(m/s_eff) ∑_A Pr(S = A)(f −
f^{(−A)})² = ∑ₖ (f − f^{(−V_k)})²`](goal). -/
theorem njSum_qParts_gen [Nonempty ι] (pt : ι → κ) (f : (∀ i, X i) → ℝ)
    (g : Finset ι → (∀ i, X i) → ℝ) (w : ∀ i, X i) :
    (Fintype.card ι / sEffIndep (qParts pt)) * ∑ A, qParts pt A * (f w - g A w) ^ 2
      = ∑ k, (f w - g (part pt k) w) ^ 2 := by
  have : Nonempty κ := ⟨pt (Classical.arbitrary ι)⟩
  have hK : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hm : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [sEffIndep_qParts, sum_qParts_mul (g := fun A => (f w - g A w) ^ 2)]
  field_simp

/-- **Theorem 11 for eq. (two_stage_NJ).** For [independent entries in arbitrary measurable
spaces](hyp:μ), [a partition](hyp:pt), [square-integrable `f`](hyp:hf) and [measurable](hyp:hgm)
[computable proxies](hyp:hg), [`Var f(W) ≤ E ∑ₖ (f(W) − f^{(−V_k)}(W_{−V_k}))²`](goal). -/
theorem nj_conservative_parts_meas [Nonempty ι] (pt : ι → κ) {f : (∀ i, X i) → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (Measure.pi μ)) {g : Finset ι → (∀ i, X i) → ℝ}
    (hgm : ∀ A, Measurable (g A)) (hg : Computable g) :
    ENNReal.ofReal Var[f; Measure.pi μ]
      ≤ ∫⁻ w, ENNReal.ofReal (∑ k, (f w - g (part pt k) w) ^ 2) ∂Measure.pi μ := by
  have : Nonempty κ := ⟨pt (Classical.arbitrary ι)⟩
  have hs : 0 < sEffIndep (qParts pt) := by
    rw [sEffIndep_qParts]
    exact div_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have h := nj_conservative_meas_min μ (qParts pt) (qParts_nonneg pt) hs hfm hf hgm hg
  simpa only [njSum_qParts_gen] using h

end Parts

end NeymanJackknife
end ExperimentLib
