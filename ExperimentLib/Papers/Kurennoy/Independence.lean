module

public import ExperimentLib.Papers.Kurennoy.Consistency
public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Probability.Independence.Integration

/-!
# Independence structure under A1 and A4*

Under A1 the cells `(S_r, Z_r)` are mutually independent, and under A4* the errors `ε_a` are
mutually independent and independent of the cells. We collect them in one independent family of
"sources" indexed by `A ⊕ R`. Each unit error `γ̂_a - γ_a = φ_a (e_a + ε_a) - γ_a` reads only
`ε_a` and the cells of `D(a)` (A2(i)), so the unit errors have the overlap graph (distinct units
sharing a randomisation unit) as a dependency graph. This is the dependency-neighbourhood claim
in the proof of Theorem 3.4.

## Main definitions

* `src`: the sources, errors on the left and cells on the right.
* `overlapGraph`: `a ~ b` iff `a ≠ b` and `D(a) ∩ D(b) ≠ ∅`.

## Main results

* `Assumption1.iIndepFun_cell`: under A1 the cells are mutually independent.
* `iIndepFun_src`: under A1 and A4* the sources are mutually independent.
* `isStrongDependencyGraph_gerr`: the unit errors have `overlapGraph D` as a dependency graph.
* `card_dependencyNeighborhood_le`: closed neighbourhoods have at most `max 1 (d_A d_R)` units.
* `Assumption4Star.assumption4`: A4* with square-integrable outcomes implies A4.

## References

* [kurennoy2026earl], Appendix A, proof of Theorem 3.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace ExperimentLib.Kurennoy

open Bipartite (ind)

variable {R A : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q p : ℝ} {S Z : Ω → R → Bool}

set_option linter.unusedSectionVars false

/-! ### The cells are independent under A1 -/

/-- Under A1, `P((S_r, Z_r) = v) = q^{s}(1-q)^{1-s} p^{z}(1-p)^{1-z}`. -/
lemma Assumption1.measure_cell (h : Assumption1 q p P S Z) (r : R) (v : Bool × Bool) :
    P ((fun ω => cfg S Z ω r) ⁻¹' {v}) = ENNReal.ofReal (cellW q p v) := by
  have hset : (fun ω => cfg S Z ω r) ⁻¹' {v} =
      (fun ω => S ω r) ⁻¹' {v.1} ∩ (fun ω => Z ω r) ⁻¹' {v.2} := by
    ext ω; simp [cfg, Prod.ext_iff]
  have hind : IndepFun (fun ω => S ω r) (fun ω => Z ω r) P :=
    h.indepSZ.comp (measurable_pi_apply r) (measurable_pi_apply r)
  rw [hset, hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
      (measurableSet_singleton _),
    Assumption1.measure_bool_eq (h.measS r) (h.probS r),
    Assumption1.measure_bool_eq (h.measZ r) (h.probZ r),
    ← ENNReal.ofReal_mul (bw_nonneg h.q_pos.le h.q_lt_one.le _)]
  rfl

/-- **The cells are independent.** Under A1, the cells `(S_r, Z_r)`, `r ∈ R`, are mutually
independent. -/
theorem Assumption1.iIndepFun_cell (h : Assumption1 q p P S Z) :
    iIndepFun (fun r ω => cfg S Z ω r) P := by
  have hm : ∀ r, Measurable fun ω => cfg S Z ω r := fun r =>
    (measurable_pi_apply r).comp h.measurable_cfg
  rw [iIndepFun_iff_map_fun_eq_pi_map fun r => (hm r).aemeasurable]
  refine Measure.ext_iff_singleton.mpr fun c => ?_
  have hcfg : (fun ω r => cfg S Z ω r) = cfg S Z := rfl
  rw [hcfg, Measure.map_apply h.measurable_cfg (measurableSet_singleton c),
    ← Set.univ_pi_singleton c, Measure.pi_pi]
  simp only [Measure.map_apply (hm _) (measurableSet_singleton _), h.measure_cell]
  rw [← ENNReal.ofReal_prod_of_nonneg (s := univ) (f := fun r => cellW q p (c r)) fun r _ =>
      mul_nonneg (bw_nonneg h.q_pos.le h.q_lt_one.le _) (bw_nonneg h.p_pos.le h.p_lt_one.le _),
    show (∏ r, cellW q p (c r)) = wt q p c from rfl, ← h.measureReal_cfg_preimage c,
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), Set.univ_pi_singleton c]

/-! ### The sources -/

variable (P S Z) in
/-- The sources: the error `ε_a` (left, as `(ε_a, (false, false))`) and the cell `(S_r, Z_r)`
(right, as `(0, (S_r, Z_r))`), all valued in `ℝ × (Bool × Bool)`. -/
noncomputable def src (Y : A → Ω → ℝ) : A ⊕ R → Ω → ℝ × (Bool × Bool)
  | .inl a => fun ω => (err P S Z Y a ω, (false, false))
  | .inr r => fun ω => (0, cfg S Z ω r)

lemma measurable_err (h : Assumption1 q p P S Z) {Y : A → Ω → ℝ} (hYm : ∀ a, Measurable (Y a))
    (a : A) : Measurable (err P S Z Y a) :=
  (hYm a).sub ((measurable_of_finite _).comp h.measurable_cfg)

lemma measurable_src (h : Assumption1 q p P S Z) {Y : A → Ω → ℝ} (hYm : ∀ a, Measurable (Y a))
    (i : A ⊕ R) : Measurable (src P S Z Y i) := by
  cases i with
  | inl a => exact (measurable_err h hYm a).prodMk measurable_const
  | inr r => exact measurable_const.prodMk ((measurable_pi_apply r).comp h.measurable_cfg)

/-- **The sources are independent.** Under A1 and A4*, the errors and the cells are mutually
independent. -/
theorem iIndepFun_src (h : Assumption1 q p P S Z) {Y : A → Ω → ℝ}
    (h4 : Assumption4Star P S Z Y) : iIndepFun (src P S Z Y) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T sets hsets
  set t : A → Set ℝ := fun a => {x | (x, (false, false)) ∈ sets (.inl a)}
  set u : R → Set (Bool × Bool) := fun r => {v | ((0 : ℝ), v) ∈ sets (.inr r)}
  have ht : ∀ a ∈ T.toLeft, MeasurableSet (t a) := fun a ha =>
    measurable_prodMk_right (hsets _ (Finset.mem_toLeft.mp ha))
  have hE1 : MeasurableSet (Set.pi (T.toLeft : Set A) t) :=
    MeasurableSet.pi (Finset.countable_toSet _) ht
  have hE2 : MeasurableSet (Set.pi (T.toRight : Set R) u) := .of_discrete
  have hset : ⋂ i ∈ T, src P S Z Y i ⁻¹' sets i =
      (fun ω a => err P S Z Y a ω) ⁻¹' Set.pi (T.toLeft : Set A) t ∩
        cfg S Z ⁻¹' Set.pi (T.toRight : Set R) u := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, Set.mem_pi,
      Finset.mem_coe, Finset.mem_toLeft, Finset.mem_toRight, Sum.forall, src, t, u,
      Set.mem_ofPred_eq]
  have hL : P ((fun ω a => err P S Z Y a ω) ⁻¹' Set.pi (T.toLeft : Set A) t) =
      ∏ a ∈ T.toLeft, P (err P S Z Y a ⁻¹' t a) := by
    rw [← h4.1.measure_inter_preimage_eq_mul T.toLeft ht]
    congr 1; ext ω; simp
  have hR : P (cfg S Z ⁻¹' Set.pi (T.toRight : Set R) u) =
      ∏ r ∈ T.toRight, P ((fun ω => cfg S Z ω r) ⁻¹' u r) := by
    rw [← h.iIndepFun_cell.measure_inter_preimage_eq_mul T.toRight fun _ _ => .of_discrete]
    congr 1; ext ω; simp
  rw [hset, h4.2.measure_inter_preimage_eq_mul _ _ hE1 hE2, hL, hR,
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  rfl

/-! ### The dependency graph of the unit errors -/

/-- The overlap graph: distinct analysis units that share a randomisation unit. -/
def overlapGraph (D : A → Finset R) : SimpleGraph A where
  Adj a b := a ≠ b ∧ ¬ Disjoint (D a) (D b)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance (D : A → Finset R) : DecidableRel (overlapGraph D).Adj :=
  Classical.decRel _

/-- The sources read by unit `a`: its error and the cells of `D(a)`. -/
def srcSupp (D : A → Finset R) (a : A) : Finset (A ⊕ R) :=
  insert (.inl a) ((D a).map Function.Embedding.inr)

lemma inr_mem_srcSupp {D : A → Finset R} {a : A} {r : R} (hr : r ∈ D a) :
    (.inr r : A ⊕ R) ∈ srcSupp D a :=
  mem_insert_of_mem (mem_map_of_mem _ hr)

/-- The configuration read off the sources of unit `a` (cells outside `D(a)` set to a default). -/
def cfgOf (D : A → Finset R) (a : A) (t : ∀ _ : srcSupp D a, ℝ × (Bool × Bool)) : Cfg R :=
  fun r => if hr : (.inr r : A ⊕ R) ∈ srcSupp D a then (t ⟨_, hr⟩).2 else (false, false)

/-- The unit error `γ̂_a - γ_a` as a function of the sources of `a`. -/
noncomputable def gerrOf (q p : ℝ) (D : A → Finset R) (e : A → Cfg R → ℝ) (a : A)
    (t : ∀ _ : srcSupp D a, ℝ × (Bool × Bool)) : ℝ :=
  phi q p D a (cfgOf D a t) * (e a (cfgOf D a t) + (t ⟨.inl a, mem_insert_self _ _⟩).1) -
    gammaA (e a)

lemma measurable_cfgOf (D : A → Finset R) (a : A) : Measurable (cfgOf D a) := by
  refine measurable_pi_iff.2 fun r => ?_
  by_cases hr : (.inr r : A ⊕ R) ∈ srcSupp D a
  · simp only [cfgOf, hr, ↓reduceDIte]
    exact measurable_snd.comp (measurable_pi_apply _)
  · simp only [cfgOf, hr, ↓reduceDIte]
    exact measurable_const

lemma measurable_gerrOf (q p : ℝ) (D : A → Finset R) (e : A → Cfg R → ℝ) (a : A) :
    Measurable (gerrOf q p D e a) := by
  have hc := measurable_cfgOf D a
  exact (((measurable_of_finite _).comp hc).mul (((measurable_of_finite _).comp hc).add
    (measurable_fst.comp (measurable_pi_apply _)))).sub_const _

lemma cfgOf_src (D : A → Finset R) (a : A) (Y : A → Ω → ℝ) (ω : Ω) {r : R} (hr : r ∈ D a) :
    cfgOf D a (fun i => src P S Z Y i.1 ω) r = cfg S Z ω r := by
  simp [cfgOf, inr_mem_srcSupp hr, src]

lemma gerr_eq_gerrOf (D : A → Finset R) {Y : A → Ω → ℝ} (h2 : Assumption2 D (eOf P S Z Y))
    (a : A) (ω : Ω) :
    gerr q p D P S Z Y a ω = gerrOf q p D (eOf P S Z Y) a (fun i => src P S Z Y i.1 ω) := by
  have hagree : ∀ r ∈ D a, cfgOf D a (fun i => src P S Z Y i.1 ω) r = cfg S Z ω r :=
    fun r hr => cfgOf_src D a Y ω hr
  rw [gerr, gerrOf, phi_isLocal D a _ _ hagree, (h2 a).1 _ _ hagree]
  simp only [src, err]
  ring

/-- **The dependency graph of the unit errors.** Under A1, A2 and A4*, with measurable
outcomes, the unit errors `γ̂_a - γ_a` have `overlapGraph D` as a (strong) dependency graph. -/
theorem isStrongDependencyGraph_gerr (h : Assumption1 q p P S Z) (D : A → Finset R)
    {Y : A → Ω → ℝ} (hYm : ∀ a, Measurable (Y a)) (h2 : Assumption2 D (eOf P S Z Y))
    (h4 : Assumption4Star P S Z Y) :
    IsStrongDependencyGraph (overlapGraph D) (gerr q p D P S Z Y) P := by
  refine isStrongDependencyGraph_blockFactor (measurable_src h hYm) (iIndepFun_src h h4)
    (srcSupp D) (gerrOf q p D (eOf P S Z Y)) (fun a => measurable_gerrOf q p D _ a)
    (fun a ω => gerr_eq_gerrOf D h2 a ω) (overlapGraph D) fun u v huv hnd => ⟨huv, ?_⟩
  obtain ⟨i, hiu, hiv⟩ := Finset.not_disjoint_iff.mp hnd
  cases i with
  | inl w =>
    simp only [srcSupp, mem_insert, Sum.inl.injEq, mem_map, Function.Embedding.inr_apply,
      reduceCtorEq, and_false, exists_false, or_false] at hiu hiv
    exact absurd (hiu.symm.trans hiv) huv
  | inr r =>
    simp only [srcSupp, mem_insert, reduceCtorEq, mem_map, Function.Embedding.inr_apply,
      Sum.inr.injEq, exists_eq_right, false_or] at hiu hiv
    exact Finset.not_disjoint_iff.mpr ⟨r, hiu, hiv⟩

/-- The closed neighbourhood of `a` in the overlap graph has at most `max 1 (d_A d_R)` units. -/
lemma card_insert_neighborFinset_le (D : A → Finset R) (a : A) :
    (insert a ((overlapGraph D).neighborFinset a)).card ≤ max 1 (dA D * dR D) := by
  rcases (D a).eq_empty_or_nonempty with he | hne
  · have : (overlapGraph D).neighborFinset a = ∅ := by
      ext b
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
      exact fun hab => hab.2 (by simp [he])
    simp [this]
  · refine le_max_of_le_right ((card_le_card fun b hb => ?_).trans (card_overlap_le D a))
    simp only [mem_filter, mem_univ, true_and]
    rcases mem_insert.mp hb with rfl | hb
    · exact Finset.not_disjoint_iff.mpr ⟨_, hne.choose_spec, hne.choose_spec⟩
    · exact ((overlapGraph D).mem_neighborFinset a b |>.mp hb).2

/-! ### A4* implies A4 -/

/-- Under A1, if `f` is independent of `(S, Z)`, its conditional mean given `(S, Z) = c` is its
mean. -/
lemma condMean_of_indepFun (h : Assumption1 q p P S Z) {f : Ω → ℝ} (hf : Measurable f)
    (hind : IndepFun f (cfg S Z) P) (c : Cfg R) : condMean P S Z f c = ∫ ω, f ω ∂P := by
  have hpos : P (cfg S Z ⁻¹' {c}) ≠ 0 := by
    intro h0
    have := h.measureReal_cfg_preimage c
    rw [Measure.real, h0] at this
    exact (wt_pos h.q_pos h.q_lt_one h.p_pos h.p_lt_one c).ne' (by simpa using this.symm)
  have hmeas : MeasurableSet (cfg S Z ⁻¹' {c}) := h.measurable_cfg (measurableSet_singleton c)
  have hI : ∫ ω in cfg S Z ⁻¹' {c}, f ω ∂P = P.real (cfg S Z ⁻¹' {c}) * ∫ ω, f ω ∂P := by
    rw [← integral_indicator hmeas]
    have hind' : IndepFun ((cfg S Z ⁻¹' {c}).indicator (fun _ => (1 : ℝ))) f P := by
      have := hind.symm.comp (φ := ({c} : Set (Cfg R)).indicator fun _ => (1 : ℝ))
        (ψ := id) (measurable_of_finite _) measurable_id
      have heq2 : (cfg S Z ⁻¹' {c}).indicator (fun _ => (1 : ℝ)) =
          (({c} : Set (Cfg R)).indicator fun _ => (1 : ℝ)) ∘ cfg S Z := by
        funext ω
        by_cases hω : cfg S Z ω = c <;> simp [hω]
      rw [heq2]
      exact this
    have heq : (cfg S Z ⁻¹' {c}).indicator f =
        fun ω => (cfg S Z ⁻¹' {c}).indicator (fun _ => (1 : ℝ)) ω * f ω := by
      funext ω; by_cases hω : ω ∈ cfg S Z ⁻¹' {c} <;> simp [hω]
    rw [heq, hind'.integral_fun_mul_eq_mul_integral
      ((measurable_const.indicator hmeas).aestronglyMeasurable) hf.aestronglyMeasurable,
      integral_indicator hmeas]
    simp [Measure.real]
  rw [condMean, setAverage_eq, hI, smul_eq_mul, ← mul_assoc, Measure.real]
  rw [inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hpos,
      measure_ne_top _ _⟩), one_mul]

/-- **A4* implies A4.** Under A1, with measurable square-integrable outcomes, A4* (errors
mutually independent and independent of `(S, Z)`) implies A4 (conditionally uncorrelated
errors). The paper notes this after stating A4*. -/
theorem Assumption4Star.assumption4 (h : Assumption1 q p P S Z) {Y : A → Ω → ℝ}
    (hYm : ∀ a, Measurable (Y a)) (hL2 : ∀ a, MemLp (Y a) 2 P) (h4 : Assumption4Star P S Z Y) :
    Assumption4 P S Z Y := by
  refine ⟨hL2, fun a a' hne c => ?_⟩
  have hm := measurable_err h hYm
  have hcomp : ∀ g : (A → ℝ) → ℝ, Measurable g →
      IndepFun (fun ω => g fun b => err P S Z Y b ω) (cfg S Z) P := fun g hg =>
    h4.2.comp (ψ := id) hg measurable_id
  have hia := hcomp (fun x => x a) (by fun_prop)
  have hia' := hcomp (fun x => x a') (by fun_prop)
  have hprod := hcomp (fun x => x a * x a') (by fun_prop)
  rw [condMean_of_indepFun (f := fun ω => err P S Z Y a ω * err P S Z Y a' ω) h
      ((hm a).mul (hm a')) hprod c, condMean_of_indepFun h (hm a) hia c,
    condMean_of_indepFun h (hm a') hia' c]
  exact (h4.1.indepFun hne).integral_fun_mul_eq_mul_integral (hm a).aestronglyMeasurable
    (hm a').aestronglyMeasurable

end ExperimentLib.Kurennoy
