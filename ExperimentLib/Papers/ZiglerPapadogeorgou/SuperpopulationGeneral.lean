/-
Super-population consistency and asymptotic normality of the IPTW estimator (16) of Zigler &
Papadogeorgou (arXiv:1807.08660v1, §5.2, l. 321), known propensity, general covariates.

`Superpopulation.lean` proves the claim on finitely many cluster types. Here the cluster types
(covariates and potential outcomes) lie in arbitrary measurable spaces, so covariates may be
continuous, and there may be countably many size classes. The assumptions are those of the paper
that l. 321 cites (Papadogeorgou, Mealli, and Zigler, arXiv:1711.01280): iid clusters,
ignorability, a propensity bounded below by some `ρ > 0`, and bounded outcomes.

* `KnownPropensity`: ignorability with propensity `e`, on a general law of a cluster observation
  `(s, ω, z)` (size class, type, treatment vector): `Pr(s, ω ∈ B, z) = ∫_B e_s(c ω, z) dR_s(ω)`,
  with `R_s` the law of the type in size class `s`. The treatment depends on the type only
  through the covariates `c ω`.
* `genLaw`: the law with a given `R` and `e`; it satisfies `KnownPropensity`
  (`genLaw_knownPropensity`), and it is the only one (`eq_genLaw`).
* `integral_gIPW`: identification, `E Ŷ^k(a) = E[Ȳ^k(A_{i*} = a, α)]`.
* `consistent`, `asymp_normal`: eq. (16) is strongly consistent and `√K`-asymptotically normal
  for that estimand; `contrast_consistent` and
  `contrast_asymp_normal` cover the direct and indirect effects.
-/
module

public import ExperimentLib.Papers.ZiglerPapadogeorgou.Superpopulation

@[expose] public section

open scoped BigOperators Topology ENNReal
open Finset Filter MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace ZP
namespace GeneralSuper

variable {Sz : Type*} {Ωc : Sz → Type*} [∀ s, MeasurableSpace (Ωc s)] {N M C : Sz → Type*}

/-- A [cluster observation](goal) `(s, ω, z)`: size class, cluster type (covariates and potential
outcomes), and treatment vector, with the σ-algebra built from those of the type spaces. -/
abbrev GObs (Ωc N : Sz → Type*) := Σ s, Ωc s × (N s → Bool)

/-! ### The σ-algebra on cluster observations -/

lemma measurable_of_fiber {f : GObs Ωc N → ℝ} (h : ∀ s, Measurable fun p => f ⟨s, p⟩) :
    Measurable f :=
  fun _ ht => MeasurableSpace.measurableSet_iInf.2 fun s => h s ht

lemma measurable_mk (s : Sz) (z : N s → Bool) :
    Measurable (fun ω : Ωc s => (⟨s, ω, z⟩ : GObs Ωc N)) := by
  intro t ht
  have h : MeasurableSet (Sigma.mk s ⁻¹' t) := MeasurableSpace.measurableSet_iInf.1 ht s
  exact (measurable_id.prodMk measurable_const) h

/-- The [event](goal) that the cluster has size class `s`, type in `B`, and treatment `z`. -/
def rect (s : Sz) (B : Set (Ωc s)) (z : N s → Bool) : Set (GObs Ωc N) :=
  (fun ω => ⟨s, ω, z⟩) '' B

omit [∀ s, MeasurableSpace (Ωc s)] in
lemma mk_mem_rect {s : Sz} {B : Set (Ωc s)} {z z' : N s → Bool} {ω : Ωc s} :
    (⟨s, ω, z'⟩ : GObs Ωc N) ∈ rect s B z ↔ ω ∈ B ∧ z' = z := by
  constructor
  · rintro ⟨ω', h', h⟩
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h
    exact ⟨h.1 ▸ h', h.2.symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨ω, h, rfl⟩

omit [∀ s, MeasurableSpace (Ωc s)] in
lemma fst_of_mem_rect {s : Sz} {B : Set (Ωc s)} {z : N s → Bool} {o : GObs Ωc N}
    (h : o ∈ rect s B z) : o.1 = s := by
  obtain ⟨ω, _, rfl⟩ := h
  rfl

variable [∀ s, Fintype (N s)]

lemma measurableSet_rect {s : Sz} {B : Set (Ωc s)} (hB : MeasurableSet B) (z : N s → Bool) :
    MeasurableSet (rect s B z) := by
  refine MeasurableSpace.measurableSet_iInf.2 fun s' => ?_
  change MeasurableSet (Sigma.mk s' ⁻¹' rect s B z)
  by_cases hs : s' = s
  · subst hs
    have : Sigma.mk s' ⁻¹' rect s' B z = B ×ˢ ({z} : Set (N s' → Bool)) := by
      ext ⟨ω, z'⟩
      exact mk_mem_rect
    rw [this]
    exact hB.prod (measurableSet_singleton z)
  · have : Sigma.mk s' ⁻¹' rect s B z = (∅ : Set (Ωc s' × (N s' → Bool))) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      exact fun h => hs (fst_of_mem_rect h)
    rw [this]
    exact MeasurableSet.empty

variable [∀ s, DecidableEq (N s)]

/-! ### Ignorability with a known propensity -/

/-- **Assumption 2 with a known propensity, general covariates.** For [the law `Q` of a cluster
observation](hyp:Q), [the law `R_s` of the type in size class `s`](hyp:R) (its total mass is the
probability of the class), [the covariates `c`](hyp:c), and [the propensity `e`](hyp:e): [the
treatment vector `z` has conditional probability `e_s(c ω, z)` given the type `ω`](goal),
`Q(s, ω ∈ B, z) = ∫_B e_s(c ω, z) dR_s(ω)`. It depends on the type only through the covariates,
which is ignorability. -/
def KnownPropensity (Q : Measure (GObs Ωc N)) (R : ∀ s, Measure (Ωc s)) (c : ∀ s, Ωc s → C s)
    (e : ∀ s, C s → (N s → Bool) → ℝ) : Prop :=
  ∀ s (z : N s → Bool) (B : Set (Ωc s)), MeasurableSet B →
    Q (rect s B z) = ∫⁻ ω in B, ENNReal.ofReal (e s (c s ω) z) ∂R s

variable (R : ∀ s, Measure (Ωc s)) (c : ∀ s, Ωc s → C s) (e : ∀ s, C s → (N s → Bool) → ℝ)

/-- The [law of a cluster observation](goal) with [type laws `R`](hyp:R) and [propensity
`e`](hyp:e). -/
noncomputable def genLaw : Measure (GObs Ωc N) :=
  Measure.sum fun s => ∑ z : N s → Bool,
    ((R s).withDensity fun ω => ENNReal.ofReal (e s (c s ω) z)).map fun ω => ⟨s, ω, z⟩

lemma genLaw_apply {t : Set (GObs Ωc N)} (ht : MeasurableSet t) :
    genLaw R c e t = ∑' s, ∑ z : N s → Bool,
      ∫⁻ ω in (fun ω => (⟨s, ω, z⟩ : GObs Ωc N)) ⁻¹' t, ENNReal.ofReal (e s (c s ω) z) ∂R s := by
  rw [genLaw, Measure.sum_apply _ ht]
  refine tsum_congr fun s => ?_
  rw [sum_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Measure.map_apply (measurable_mk s z) ht, withDensity_apply _ (measurable_mk s z ht)]

/-- [`genLaw` satisfies ignorability with propensity `e`](goal). -/
theorem genLaw_knownPropensity : KnownPropensity (genLaw R c e) R c e := by
  classical
  intro s z B hB
  rw [genLaw_apply R c e (measurableSet_rect hB z), tsum_eq_single s, Finset.sum_eq_single z]
  · have : (fun ω => (⟨s, ω, z⟩ : GObs Ωc N)) ⁻¹' rect s B z = B := by
      ext ω; simp [mk_mem_rect]
    rw [this]
  · intro z' _ hz
    have : (fun ω => (⟨s, ω, z'⟩ : GObs Ωc N)) ⁻¹' rect s B z = ∅ := by
      ext ω; simp [mk_mem_rect, hz]
    rw [this]; simp
  · simp
  · intro s' hs
    refine Finset.sum_eq_zero fun z' _ => ?_
    have : (fun ω => (⟨s', ω, z'⟩ : GObs Ωc N)) ⁻¹' rect s B z = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      exact fun h => hs (fst_of_mem_rect h)
    rw [this]; simp

variable {R c e}

/-- [A law with ignorability and propensity `e`](hyp:hQ) [is `genLaw`](goal) (countably many size
classes). -/
theorem eq_genLaw [Countable Sz] {Q : Measure (GObs Ωc N)} (hQ : KnownPropensity Q R c e) :
    Q = genLaw R c e := by
  refine Measure.ext fun t ht => ?_
  have hU : t = ⋃ i : Σ s, (N s → Bool),
      rect i.1 ((fun ω => (⟨i.1, ω, i.2⟩ : GObs Ωc N)) ⁻¹' t) i.2 := by
    ext ⟨s, ω, z⟩
    simp only [Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨⟨s, z⟩, mk_mem_rect.2 ⟨h, rfl⟩⟩
    · rintro ⟨⟨s', z'⟩, ω', h, h'⟩
      rw [← h']; exact h
  have hd : Pairwise (Function.onFun Disjoint fun i : Σ s, (N s → Bool) =>
      rect i.1 ((fun ω => (⟨i.1, ω, i.2⟩ : GObs Ωc N)) ⁻¹' t) i.2) := by
    intro i i' hne
    refine Set.disjoint_left.2 fun o h h' => hne ?_
    obtain ⟨s, z⟩ := i
    obtain ⟨s', z'⟩ := i'
    obtain ⟨ω, _, rfl⟩ := h
    have hs : s = s' := fst_of_mem_rect h'
    subst hs
    have hz : z = z' := (mk_mem_rect.1 h').2
    rw [hz]
  rw [genLaw_apply R c e ht]
  conv_lhs => rw [hU]
  rw [measure_iUnion hd fun i => measurableSet_rect (measurable_mk i.1 i.2 ht) i.2,
    tsum_sigma']
  refine tsum_congr fun s => ?_
  rw [tsum_fintype]
  exact Finset.sum_congr rfl fun z _ => hQ s z _ (measurable_mk s z ht)

/-- [`genLaw` is a probability](goal) when [the class probabilities sum to one](hyp:hR) and [the
propensities sum to one](hyp:he0,he1). -/
theorem isProbabilityMeasure_genLaw (hR : ∑' s, R s Set.univ = 1)
    (hem : ∀ s z, Measurable fun ω => e s (c s ω) z) (he0 : ∀ s x z, 0 ≤ e s x z)
    (he1 : ∀ s x, ∑ z, e s x z = 1) : IsProbabilityMeasure (genLaw R c e) := by
  refine ⟨?_⟩
  rw [genLaw_apply R c e MeasurableSet.univ, ← hR]
  refine tsum_congr fun s => ?_
  simp only [Set.preimage_univ, Measure.restrict_univ]
  rw [← lintegral_finsetSum _ fun z _ => (hem s z).ennreal_ofReal]
  simp_rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => he0 s _ z, he1]
  simp

/-! ### Integrals under the law -/

lemma integrable_fiber (hem : ∀ s z, Measurable fun ω => e s (c s ω) z)
    (he0 : ∀ s x z, 0 ≤ e s x z) {F : GObs Ωc N → ℝ} (hi : Integrable F (genLaw R c e))
    (s : Sz) (z : N s → Bool) :
    Integrable (fun ω => e s (c s ω) z * F ⟨s, ω, z⟩) (R s) := by
  have h0 : (∑ z : N s → Bool, ((R s).withDensity fun ω => ENNReal.ofReal (e s (c s ω) z)).map
      fun ω => (⟨s, ω, z⟩ : GObs Ωc N)) ≤ genLaw R c e :=
    Measure.le_sum (fun s => ∑ z : N s → Bool, ((R s).withDensity fun ω =>
      ENNReal.ofReal (e s (c s ω) z)).map fun ω => (⟨s, ω, z⟩ : GObs Ωc N)) s
  have h1 := integrable_finsetSum_measure.1 (hi.mono_measure h0) z (Finset.mem_univ z)
  have h2 := h1.comp_measurable (measurable_mk s z)
  rw [integrable_withDensity_iff_integrable_smul' (hem s z).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h2
  refine h2.congr (ae_of_all _ fun ω => ?_)
  simp [ENNReal.toReal_ofReal (he0 s _ z)]

/-- [The mean under the law averages over the treatment with the propensity, then over the
type](goal). -/
lemma integral_genLaw (hem : ∀ s z, Measurable fun ω => e s (c s ω) z)
    (he0 : ∀ s x z, 0 ≤ e s x z) {F : GObs Ωc N → ℝ} (hF : Measurable F)
    (hi : Integrable F (genLaw R c e)) :
    ∫ o, F o ∂genLaw R c e
      = ∑' s, ∫ ω, ∑ z : N s → Bool, e s (c s ω) z * F ⟨s, ω, z⟩ ∂R s := by
  have hi' := hi
  unfold genLaw at hi' ⊢
  rw [integral_sum_measure hi']
  refine tsum_congr fun s => ?_
  have h0 : (∑ z : N s → Bool, ((R s).withDensity fun ω => ENNReal.ofReal (e s (c s ω) z)).map
      fun ω => (⟨s, ω, z⟩ : GObs Ωc N)) ≤ genLaw R c e :=
    Measure.le_sum (fun s => ∑ z : N s → Bool, ((R s).withDensity fun ω =>
      ENNReal.ofReal (e s (c s ω) z)).map fun ω => (⟨s, ω, z⟩ : GObs Ωc N)) s
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.1 (hi.mono_measure h0)),
    integral_finsetSum _ fun z _ => integrable_fiber hem he0 hi s z]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_map (measurable_mk s z).aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (hem s z).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp [ENNReal.toReal_ofReal (he0 s _ z)]

/-! ### Identification -/

variable [∀ s, Fintype (M s)]
  (π : ∀ s, Alloc (Sfull (N := N) (M := M) s))
  (key : ∀ s, (j : M s) → ↥(Sfull (N := N) (M := M) s j))
  (Y : ∀ s, Ωc s → (j : M s) → PSIM.Loc (Sfull (N := N) (M := M) s) j → ℝ)

variable (c e) in
/-- **Eq. (15)** (`clusterIPW`) [on a general cluster observation](goal). -/
noncomputable def gIPW (a : Bool) (o : GObs Ωc N) : ℝ :=
  clusterIPW c π key Y e a (show ZObs Ωc N from o)

/-- **Eq. (10)** (`clusterTarget`), `Ȳ^k(A_{i*} = a, α)`, [on a general cluster
observation](goal). -/
noncomputable def gTarget (a : Bool) (o : GObs Ωc N) : ℝ :=
  clusterTarget π key Y a (show ZObs Ωc N from o)

omit [∀ s, MeasurableSpace (Ωc s)] in
/-- [Averaging eq. (15) over the treatment with the propensity gives eq. (10)](goal), at every
cluster type. -/
lemma sum_mul_gIPW (hpos : ∀ s x z, 0 < e s x z) (a : Bool) (s : Sz) (ω : Ωc s)
    (z₀ : N s → Bool) :
    ∑ z, e s (c s ω) z * gIPW c e π key Y a ⟨s, ω, z⟩ = gTarget π key Y a ⟨s, ω, z₀⟩ := by
  have h : ∀ z, e s (c s ω) z * gIPW c e π key Y a ⟨s, ω, z⟩
      = (∑ j, gKey (π s) (key s) a j (PSIM.res (Sfull s) j z)
          * Y s ω j (PSIM.res (Sfull s) j z)) / (Fintype.card (M s) : ℝ) := fun z => by
    have hz := (hpos s (c s ω) z).ne'
    simp only [gIPW, clusterIPW]
    rw [← Finset.sum_div]
    field_simp
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [gTarget, clusterTarget]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_res_univ (Sfull s) j rfl (fun v => gKey (π s) (key s) a j v * Y s ω j v)]
  exact sum_gAt_Y (Y s ω) (π s) a j (key s j)

omit [∀ s, DecidableEq (N s)] in
lemma measurable_gIPW (hem : ∀ s z, Measurable fun ω => e s (c s ω) z)
    (hYm : ∀ s j v, Measurable fun ω => Y s ω j v) (a : Bool) :
    Measurable (gIPW c e π key Y a) := by
  refine measurable_of_fiber fun s => measurable_from_prod_countable_left fun z => ?_
  change Measurable fun ω : Ωc s => (∑ j, gKey (π s) (key s) a j (PSIM.res (Sfull s) j z)
    * Y s ω j (PSIM.res (Sfull s) j z) / e s (c s ω) z) / (Fintype.card (M s) : ℝ)
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro j _
  exact Measurable.div ((hYm s j _).const_mul _) (hem s z)

lemma measurable_gTarget (hYm : ∀ s j v, Measurable fun ω => Y s ω j v) (a : Bool) :
    Measurable (gTarget π key Y a) := by
  refine measurable_of_fiber fun s => measurable_from_prod_countable_left fun z => ?_
  change Measurable fun ω : Ωc s =>
    (∑ j, ∑ t, Y s ω j (ins (key s j) a t) * π s j (key s j) a t) / (Fintype.card (M s) : ℝ)
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro t _
  exact Measurable.mul_const (hYm s j (ins (key s j) a t)) (π s j (key s j) a t)

section Bounded

variable {B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ) (he : ∀ s x z, ρ ≤ e s x z)
  (hπ : ∀ s j i b t, |π s j i b t| ≤ 1) (hY : ∀ s ω j v, |Y s ω j v| ≤ B)
include hB hρ he hπ hY

omit [∀ s, MeasurableSpace (Ωc s)] [∀ s, DecidableEq (N s)] in
lemma abs_gIPW_le (a : Bool) (o : GObs Ωc N) : |gIPW c e π key Y a o| ≤ B / ρ :=
  abs_clusterIPW_le c π key Y e hB hρ hπ hY he a _

omit [∀ s, MeasurableSpace (Ωc s)] in
lemma abs_gTarget_le (c : ∀ s, Ωc s → C s) (he1 : ∀ s x, ∑ z, e s x z = 1) (a : Bool)
    (o : GObs Ωc N) :
    |gTarget π key Y a o| ≤ B / ρ := by
  obtain ⟨s, ω, z₀⟩ := o
  have hp : ∀ s x z, 0 < e s x z := fun s x z => hρ.trans_le (he s x z)
  rw [← sum_mul_gIPW (c := c) (e := e) π key Y hp a s ω z₀]
  calc _ ≤ ∑ z, |e s (c s ω) z * gIPW c e π key Y a ⟨s, ω, z⟩| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, e s (c s ω) z * (B / ρ) := Finset.sum_le_sum fun z _ => by
        rw [abs_mul, abs_of_pos (hp _ _ _)]
        exact mul_le_mul_of_nonneg_left (abs_gIPW_le π key Y hB hρ he hπ hY a _) (hp _ _ _).le
    _ = B / ρ := by rw [← Finset.sum_mul, he1, one_mul]

variable (hem : ∀ s z, Measurable fun ω => e s (c s ω) z)
  (hYm : ∀ s j v, Measurable fun ω => Y s ω j v) (he1 : ∀ s x, ∑ z, e s x z = 1)
include hem hYm he1

/-- **Identification, general covariates.** For [a law with ignorability and propensity
`e`](hyp:hQ) that is [at least `ρ > 0`](hyp:hρ,he), with [outcomes `|Y| ≤ B`](hyp:hB,hY), [eq.
(15) has mean `E[Ȳ^k(A_{i*} = a, α)]`](goal). -/
theorem integral_gIPW [Countable Sz] {Q : Measure (GObs Ωc N)} [IsProbabilityMeasure Q]
    (hQ : KnownPropensity Q R c e) (a : Bool) :
    ∫ o, gIPW c e π key Y a o ∂Q = ∫ o, gTarget π key Y a o ∂Q := by
  have hp : ∀ s x z, 0 < e s x z := fun s x z => hρ.trans_le (he s x z)
  have he0 : ∀ s x z, 0 ≤ e s x z := fun s x z => (hp s x z).le
  have hmI := measurable_gIPW π key Y hem hYm a
  have hmT := measurable_gTarget π key Y hYm a
  have hiI : Integrable (gIPW c e π key Y a) Q :=
    .of_bound hmI.aestronglyMeasurable (B / ρ) (ae_of_all _ fun o => by
      rw [Real.norm_eq_abs]; exact abs_gIPW_le π key Y hB hρ he hπ hY a o)
  have hiT : Integrable (gTarget π key Y a) Q :=
    .of_bound hmT.aestronglyMeasurable (B / ρ) (ae_of_all _ fun o => by
      rw [Real.norm_eq_abs]; exact abs_gTarget_le π key Y hB hρ he hπ hY c he1 a o)
  have hQ' := eq_genLaw hQ
  rw [hQ'] at hiI hiT ⊢
  rw [integral_genLaw hem he0 hmI hiI, integral_genLaw hem he0 hmT hiT]
  refine tsum_congr fun s => integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [sum_mul_gIPW π key Y hp a s ω fun _ => false]
  have h : ∀ z, gTarget π key Y a (⟨s, ω, z⟩ : GObs Ωc N)
      = gTarget π key Y a ⟨s, ω, fun _ => false⟩ := fun _ => rfl
  simp_rw [h]
  rw [← Finset.sum_mul, he1, one_mul]

/-! ### Consistency and asymptotic normality -/

variable {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]

lemma integral_gIPW_comp [Countable Sz] {X : Ω' → GObs Ωc N} (hX : AEMeasurable X μ)
    (hQ : KnownPropensity (μ.map X) R c e) (a : Bool) :
    ∫ ω, gIPW c e π key Y a (X ω) ∂μ = ∫ ω, gTarget π key Y a (X ω) ∂μ := by
  have := (Measure.isProbabilityMeasure_map_iff hX).2 ‹IsProbabilityMeasure μ›
  rw [← integral_map hX (measurable_gIPW π key Y hem hYm a).aestronglyMeasurable,
    ← integral_map hX (measurable_gTarget π key Y hYm a).aestronglyMeasurable]
  exact integral_gIPW π key Y hB hρ he hπ hY hem hYm he1 hQ a

omit he1 [∀ s, DecidableEq (N s)] in
lemma memLp_gIPW {X : Ω' → GObs Ωc N} (hX : AEMeasurable X μ) (a : Bool) :
    MemLp (fun ω => gIPW c e π key Y a (X ω)) 2 μ :=
  MemLp.of_bound
    ((measurable_gIPW π key Y hem hYm a).comp_aemeasurable hX).aestronglyMeasurable (B / ρ)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact abs_gIPW_le π key Y hB hρ he hπ hY a (X ω))

/-- **§5.2 (l. 321), known propensity, general covariates: consistency.** For [iid
clusters](hyp:hindep,hident) with cluster types in any measurable spaces and countably many size
classes, [ignorability with the known propensity `e`](hyp:hQ), [`e ≥ ρ > 0`](hyp:hρ,he), and
[outcomes `|Y| ≤ B`](hyp:hB,hY), [eq. (16) converges almost surely to the super-population
estimand `E[Ȳ^k(A_{i*} = a, α)]`](goal). -/
theorem consistent [Countable Sz] (a : Bool) (X : ℕ → Ω' → GObs Ωc N) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hQ : KnownPropensity (μ.map (X 0)) R c e) :
    ∀ᵐ ω ∂μ, Tendsto (fun K => sampleMean (gIPW c e π key Y a) X K ω) atTop
      (𝓝 (∫ ω, gTarget π key Y a (X 0 ω) ∂μ)) := by
  have hX := (hident 0).aemeasurable_fst
  rw [← integral_gIPW_comp π key Y hB hρ he hπ hY hem hYm he1 hX hQ a]
  exact sampleMean_ae_tendsto _ (measurable_gIPW π key Y hem hYm a) X hindep hident
    ((memLp_gIPW π key Y hB hρ he hπ hY hem hYm hX a).integrable one_le_two)

/-- **§5.2 (l. 321), known propensity, general covariates: asymptotic normality.** Under the
hypotheses of `consistent` and for [`Z ~ N(0, Var Ŷ^k)`](hyp:hZ), [`√K (Ŷ_K − E[Ȳ^k(A_{i*} = a,
α)])` converges in distribution to `Z`](goal). -/
theorem asymp_normal [Countable Sz] {Ω'' : Type*} [MeasurableSpace Ω''] {P' : Measure Ω''}
    [IsProbabilityMeasure P'] {Z : Ω'' → ℝ} (a : Bool) (X : ℕ → Ω' → GObs Ωc N)
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hQ : KnownPropensity (μ.map (X 0)) R c e)
    (hZ : HasLaw Z (gaussianReal 0
      (Var[fun ω => gIPW c e π key Y a (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (K : ℕ) ω => Real.sqrt K *
        (sampleMean (gIPW c e π key Y a) X K ω - ∫ ω, gTarget π key Y a (X 0 ω) ∂μ)) atTop Z
      (fun _ => μ) P' := by
  have hX := (hident 0).aemeasurable_fst
  rw [← integral_gIPW_comp π key Y hB hρ he hπ hY hem hYm he1 hX hQ a]
  exact sampleMean_clt _ (measurable_gIPW π key Y hem hYm a) X hindep hident
    (memLp_gIPW π key Y hB hρ he hπ hY hem hYm hX a) hZ

/-- **§5.2, known propensity, general covariates: consistency for the effects.** For two arms
`(a, π)` and `(a', π')` under the hypotheses of `consistent`, [the contrast of eq. (16) converges
almost surely to the contrast of the estimands](goal). -/
theorem contrast_consistent [Countable Sz] (a a' : Bool)
    (π' : ∀ s, Alloc (Sfull (N := N) (M := M) s)) (hπ' : ∀ s j i b t, |π' s j i b t| ≤ 1)
    (X : ℕ → Ω' → GObs Ωc N) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hQ : KnownPropensity (μ.map (X 0)) R c e) :
    ∀ᵐ ω ∂μ, Tendsto (fun K => sampleMean (gIPW c e π key Y a) X K ω
        - sampleMean (gIPW c e π' key Y a') X K ω) atTop
      (𝓝 (∫ ω, gTarget π key Y a (X 0 ω) ∂μ - ∫ ω, gTarget π' key Y a' (X 0 ω) ∂μ)) := by
  filter_upwards [consistent π key Y hB hρ he hπ hY hem hYm he1 a X hindep hident hQ,
    consistent π' key Y hB hρ he hπ' hY hem hYm he1 a' X hindep hident hQ] with ω h h'
  exact h.sub h'

/-- **§5.2, known propensity, general covariates: the effects.** For two arms `(a, π)` and
`(a', π')` under the hypotheses of `consistent`, [the contrast of eq. (16) is `√K`-asymptotically
normal around the contrast of the estimands](goal). The direct effect (13) is `a = 1`, `a' = 0`,
`π' = π`; the indirect effect (14) is `a' = a`. -/
theorem contrast_asymp_normal [Countable Sz] {Ω'' : Type*} [MeasurableSpace Ω'']
    {P' : Measure Ω''} [IsProbabilityMeasure P'] {Z : Ω'' → ℝ} (a a' : Bool)
    (π' : ∀ s, Alloc (Sfull (N := N) (M := M) s)) (hπ' : ∀ s j i b t, |π' s j i b t| ≤ 1)
    (X : ℕ → Ω' → GObs Ωc N)
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hQ : KnownPropensity (μ.map (X 0)) R c e)
    (hZ : HasLaw Z (gaussianReal 0 (Var[fun ω => gIPW c e π key Y a (X 0 ω)
      - gIPW c e π' key Y a' (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (K : ℕ) ω => Real.sqrt K *
        ((sampleMean (gIPW c e π key Y a) X K ω - sampleMean (gIPW c e π' key Y a') X K ω)
          - (∫ ω, gTarget π key Y a (X 0 ω) ∂μ - ∫ ω, gTarget π' key Y a' (X 0 ω) ∂μ))) atTop Z
      (fun _ => μ) P' := by
  have hX := (hident 0).aemeasurable_fst
  have h1 := memLp_gIPW π key Y hB hρ he hπ hY hem hYm hX a
  have h2 := memLp_gIPW π' key Y hB hρ he hπ' hY hem hYm hX a'
  rw [← integral_gIPW_comp π key Y hB hρ he hπ hY hem hYm he1 hX hQ a,
    ← integral_gIPW_comp π' key Y hB hρ he hπ' hY hem hYm he1 hX hQ a',
    ← integral_sub (h1.integrable one_le_two) (h2.integrable one_le_two)]
  simp_rw [sampleMean_sub]
  exact sampleMean_clt (fun o => gIPW c e π key Y a o - gIPW c e π' key Y a' o)
    ((measurable_gIPW π key Y hem hYm a).sub (measurable_gIPW π' key Y hem hYm a')) X hindep
    hident (h1.sub h2) hZ

end Bounded

end GeneralSuper
end ZP
end ExperimentLib
