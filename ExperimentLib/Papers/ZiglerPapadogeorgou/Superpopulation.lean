/-
Super-population consistency and asymptotic normality of the IPTW estimator (16) of Zigler &
Papadogeorgou (arXiv:1807.08660v1, §5.2), with a known propensity score.

The paper asserts (l. 294, l. 321) that eq. (16) is consistent and asymptotically normal "as the
number of clusters `K` increases", "under superpopulation (of clusters) versions of Assumption 1
and 2" as stated in Papadogeorgou, Mealli, and Zigler (arXiv:1711.01280), and gives no proof. That
paper draws the clusters iid, bounds the propensity below by some `ρ > 0`, and its theorems also
assume a bounded outcome. This file treats finitely many cluster types and the generic layer;
`SuperpopulationGeneral.lean` proves the claim for general covariates.

**Generic iid layer.** Cluster observations `X_k : Ω → O` are iid; the estimator is the sample
mean `Ŷ_K = K⁻¹ ∑_{k < K} h(X_k)` of a per-cluster statistic `h` (`sampleMean`).
* `sampleMean_ae_tendsto`: if `h(X₀)` is integrable, `Ŷ_K → E h(X₀)` almost surely (strong law).
* `sampleMean_clt`: if `h(X₀) ∈ L²`, `√K (Ŷ_K − E h(X₀)) → N(0, Var h(X₀))` in distribution.
* On a finite observation type with law `P` (`μ.map X₀ = P`), `h(X₀) ∈ L²` for every `h`
  (`memLp_of_fintype`), the mean is `P.E h` and the variance `P.Var h` (`fin_consistent`,
  `fin_clt`).

**Clusters of several sizes.** A cluster has a size class `s` (finitely many), a type `ω`
(covariates and potential outcomes, finitely many per class) and a treatment vector of its own
units `N_s`; the observation type is `CObs = Σ s, Ω_s × (N_s → Bool)`. Its law is the mixture
`mixLaw w P` of a size-class law `w` and per-class joint laws `P_s` of type and treatment; every
law on `CObs` is of this form. Under partial interference (`T_j = P^k`), the per-cluster statistic
`clusterIPW` is eq. (15) with a propensity model `e`; with the known propensity
`e_s = prop (P s) (c s)` it has mean `E[Ȳ^k(A_{i*} = a, α)]` (`E_clusterIPW`) under ignorability
and positivity in every size class of positive probability (`obs_hatYk`).
* `ae_tendsto_clusterIPW`, `clusterIPW_asymp_normal`: eq. (16) is strongly consistent for
  `E[Ȳ^k(A_{i*} = a, α)]` and `√K`-asymptotically normal with variance `Var Ŷ^k`.
* `ae_tendsto_clusterIPW_DE`, `clusterIPW_DE_asymp_normal`, `ae_tendsto_clusterIPW_IE`,
  `clusterIPW_IE_asymp_normal`: the same for the contrasts of eqs. (13)–(14).

**Do the printed assumptions suffice?** On finitely many cluster types they do: every statistic
has finite variance, and positivity is needed only for identification. In general they do not.
* `memLp_ipw_of_overlap`, `ipw_clt_of_overlap`: with bounded numerators and the cited paper's
  floor `e ≥ ρ > 0`, the IPW statistic is in `L²` and the CLT holds on any observation space.
* `clusterIPW_consistent_of_overlap`, `clusterIPW_clt_of_overlap`: the same for eq. (15) itself,
  with any size classes and possibly infinite cluster types, on the discrete σ-algebra
  (`abs_clusterIPW_le`: `|Ŷ^k| ≤ B/ρ`). They centre at `E Ŷ^k`, for any `e ≥ ρ`; the identified
  version with general covariates is in `SuperpopulationGeneral.lean`.
* `Counterexample`: one unit per cluster, a covariate `n ∈ ℕ` with `Pr(X = n) = 2^{-(n+1)}`,
  propensity `e(n) = 2^{-(n+1)} > 0` (Assumption 1 holds) and `Y ≡ 1` (Assumption 2 holds
  trivially). The IPW statistic `A Y/e(X)` has mean `1 = E Y(1)` but infinite second moment, so
  the √K normal limit with finite variance is unavailable: the printed Assumption 1 (propensity
  `> 0`) is not enough alone in a general covariate space. The floor `ρ > 0` that the cited
  super-population assumption adds is, with bounded outcomes.
-/
module

public import ExperimentLib.Papers.ZiglerPapadogeorgou.Observational
public import Causalean.Stat.FiniteDesign.FiniteDesignMeasure
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open scoped BigOperators Topology ENNReal
open Finset Filter MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace ZP

/-! ### Sample means of iid cluster observations -/

section Generic

variable {O : Type*} [MeasurableSpace O] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The [sample mean](goal) `Ŷ_K = K⁻¹ ∑_{k < K} h(X_k)` of [a per-cluster statistic `h`](hyp:h)
over [the first `K` cluster observations](hyp:X,K). This is eq. (16) when `h` is eq. (15). -/
noncomputable def sampleMean (h : O → ℝ) (X : ℕ → Ω → O) (K : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range K, h (X k ω)) / (K : ℝ)

omit [MeasurableSpace O] [MeasurableSpace Ω] in
/-- [A difference of sample means is the sample mean of the difference](goal). -/
lemma sampleMean_sub (h h' : O → ℝ) (X : ℕ → Ω → O) (K : ℕ) (ω : Ω) :
    sampleMean h X K ω - sampleMean h' X K ω = sampleMean (fun o => h o - h' o) X K ω := by
  unfold sampleMean
  rw [← sub_div, ← Finset.sum_sub_distrib]

/-- `(√K)⁻¹ (S − K m) = √K (S/K − m)`. -/
lemma inv_sqrt_mul_sub (K : ℕ) (S m : ℝ) :
    (Real.sqrt K)⁻¹ * (S - K * m) = Real.sqrt K * (S / K - m) := by
  rcases Nat.eq_zero_or_pos K with h0 | hK
  · simp [h0]
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set r := Real.sqrt K with hr
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hK').ne'
  have hKr : (K : ℝ) = r * r := (Real.mul_self_sqrt hK'.le).symm
  rw [hKr]
  field_simp

/-- **Consistency.** For [iid cluster observations](hyp:hindep,hident), [a measurable
per-cluster statistic](hyp:hh) with [`h(X₀)` integrable](hyp:hint), [`Ŷ_K → E h(X₀)` almost
surely](goal). -/
theorem sampleMean_ae_tendsto (h : O → ℝ) (hh : Measurable h) (X : ℕ → Ω → O)
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hint : Integrable (fun ω => h (X 0 ω)) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun K => sampleMean h X K ω) atTop (𝓝 (∫ ω, h (X 0 ω) ∂μ)) := by
  have hind' : iIndepFun (fun k ω => h (X k ω)) μ := hindep.comp (fun _ => h) (fun _ => hh)
  exact strong_law_ae_real (fun k ω => h (X k ω)) hint (fun i j hij => hind'.indepFun hij)
    (fun k => (hident k).comp hh)

/-- **Asymptotic normality.** For [iid cluster observations](hyp:hindep,hident) on a probability
space, [a measurable per-cluster statistic](hyp:hh) with [`h(X₀) ∈ L²`](hyp:hL2), and [a random
variable `Z ~ N(0, Var h(X₀))`](hyp:hZ), [`√K (Ŷ_K − E h(X₀))` converges in distribution to
`Z`](goal). -/
theorem sampleMean_clt [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (h : O → ℝ) (hh : Measurable h) (X : ℕ → Ω → O)
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hL2 : MemLp (fun ω => h (X 0 ω)) 2 μ)
    (hZ : HasLaw Z (gaussianReal 0 (Var[fun ω => h (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution
      (fun (K : ℕ) ω => Real.sqrt K * (sampleMean h X K ω - ∫ ω, h (X 0 ω) ∂μ)) atTop Z
      (fun _ => μ) P' := by
  have hind' : iIndepFun (fun k ω => h (X k ω)) μ := hindep.comp (fun _ => h) (fun _ => hh)
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun k ω => h (X k ω)) hZ hL2
    hind' (fun k => (hident k).comp hh)
  convert hclt using 3 with K ω
  rw [inv_sqrt_mul_sub]
  rfl

/-! ### Finite observation types -/

section Finite

variable [Fintype O] [MeasurableSingletonClass O]

/-- [Every statistic of an observation with finitely many values is in `Lᵖ`](goal) for
[a finite measure](hyp:μ) and [an a.e.-measurable observation](hyp:hX). No positivity is
needed. -/
lemma memLp_of_fintype [IsFiniteMeasure μ] (h : O → ℝ) {X : Ω → O} (hX : AEMeasurable X μ)
    (p : ℝ≥0∞) : MemLp (fun ω => h (X ω)) p μ := by
  refine MemLp.of_bound
    ((Measurable.of_discrete (f := h)).comp_aemeasurable hX).aestronglyMeasurable
    (∑ o, |h o|) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun o => |h o|) (fun o _ => abs_nonneg _) (Finset.mem_univ _)

/-- [The mean of `h(X₀)` is the design mean `P.E h`](goal) when [`X₀` has law `P`](hyp:hlaw). -/
lemma integral_eq_E (P : FiniteDesign O) (h : O → ℝ) {X : Ω → O} (hX : AEMeasurable X μ)
    (hlaw : μ.map X = P.toMeasure) : ∫ ω, h (X ω) ∂μ = P.E h := by
  rw [← integral_map hX (Measurable.of_discrete (f := h)).aestronglyMeasurable, hlaw,
    FiniteDesign.integral_toMeasure]

/-- [The variance of `h(X₀)` is the design variance `P.Var h`](goal) when [`X₀` has law
`P`](hyp:hlaw). -/
lemma variance_eq_Var (P : FiniteDesign O) (h : O → ℝ) {X : Ω → O} (hX : AEMeasurable X μ)
    (hlaw : μ.map X = P.toMeasure) : Var[fun ω => h (X ω); μ] = P.Var h := by
  have := variance_map (X := h) (μ := μ) (Y := X)
    (Measurable.of_discrete (f := h)).aemeasurable hX
  rw [hlaw, FiniteDesign.variance_toMeasure] at this
  exact this.symm

/-- **Consistency on a finite observation type.** For [iid cluster
observations](hyp:hindep,hident) with [law `P`](hyp:hlaw) and any statistic `h`, [`Ŷ_K → P.E h`
almost surely](goal). -/
theorem fin_consistent [IsProbabilityMeasure μ] (P : FiniteDesign O) (h : O → ℝ)
    (X : ℕ → Ω → O) (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hlaw : μ.map (X 0) = P.toMeasure) :
    ∀ᵐ ω ∂μ, Tendsto (fun K => sampleMean h X K ω) atTop (𝓝 (P.E h)) := by
  have hX0 := (hident 0).aemeasurable_fst
  rw [← integral_eq_E P h hX0 hlaw]
  exact sampleMean_ae_tendsto h Measurable.of_discrete X hindep hident
    ((memLp_of_fintype h hX0 1).integrable le_rfl)

/-- **Asymptotic normality on a finite observation type.** For [iid cluster
observations](hyp:hindep,hident) with [law `P`](hyp:hlaw), any statistic `h` and [`Z ~ N(0,
P.Var h)`](hyp:hZ), [`√K (Ŷ_K − P.E h) → Z` in distribution](goal). -/
theorem fin_clt [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (P : FiniteDesign O) (h : O → ℝ)
    (X : ℕ → Ω → O) (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hlaw : μ.map (X 0) = P.toMeasure) (hZ : HasLaw Z (gaussianReal 0 (P.Var h).toNNReal) P') :
    TendstoInDistribution (fun (K : ℕ) ω => Real.sqrt K * (sampleMean h X K ω - P.E h)) atTop Z
      (fun _ => μ) P' := by
  have hX0 := (hident 0).aemeasurable_fst
  rw [← integral_eq_E P h hX0 hlaw]
  rw [← variance_eq_Var P h hX0 hlaw] at hZ
  exact sampleMean_clt h Measurable.of_discrete X hindep hident (memLp_of_fintype h hX0 2) hZ

end Finite

/-! ### Overlap in a general observation space -/

/-- **Overlap gives a finite variance.** On [a finite measure](hyp:μ), if [the numerator is
bounded by `A`](hyp:hG) and [the propensity is at least `ρ > 0`](hyp:hρ,he) (the cited paper's
super-population positivity, arXiv:1711.01280), then [the IPW statistic `G(X)/e(X)` is in
`L²`](goal), whatever the observation space. -/
lemma memLp_ipw_of_overlap [IsFiniteMeasure μ] {G e : O → ℝ} (hGm : Measurable G)
    (hem : Measurable e) {X : Ω → O} (hX : AEMeasurable X μ) {A ρ : ℝ} (hρ : 0 < ρ)
    (hG : ∀ o, |G o| ≤ A) (he : ∀ o, ρ ≤ e o) : MemLp (fun ω => G (X ω) / e (X ω)) 2 μ := by
  refine MemLp.of_bound (((hGm.div hem).comp_aemeasurable hX).aestronglyMeasurable) (A / ρ)
    (ae_of_all _ fun ω => ?_)
  have hpos : 0 < e (X ω) := lt_of_lt_of_le hρ (he _)
  have hA : 0 ≤ A := le_trans (abs_nonneg _) (hG (X ω))
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  calc |G (X ω)| / e (X ω) ≤ A / e (X ω) := div_le_div_of_nonneg_right (hG _) hpos.le
    _ ≤ A / ρ := div_le_div_of_nonneg_left hA hρ (he _)

/-- **CLT under overlap, any observation space.** For [iid cluster
observations](hyp:hindep,hident), [a bounded numerator](hyp:hG) and [a propensity at least
`ρ > 0`](hyp:hρ,he), [`√K (Ŷ_K − E[G/e]) → N(0, Var(G/e))` in distribution](goal). -/
theorem ipw_clt_of_overlap [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ} {G e : O → ℝ}
    (hGm : Measurable G) (hem : Measurable e) (X : ℕ → Ω → O)
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) {A ρ : ℝ}
    (hρ : 0 < ρ) (hG : ∀ o, |G o| ≤ A) (he : ∀ o, ρ ≤ e o)
    (hZ : HasLaw Z (gaussianReal 0 (Var[fun ω => G (X 0 ω) / e (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (K : ℕ) ω => Real.sqrt K *
        (sampleMean (fun o => G o / e o) X K ω - ∫ ω, G (X 0 ω) / e (X 0 ω) ∂μ)) atTop Z
      (fun _ => μ) P' :=
  sampleMean_clt (fun o => G o / e o) (hGm.div hem) X hindep hident
    (memLp_ipw_of_overlap hGm hem (hident 0).aemeasurable_fst hρ hG he) hZ

end Generic

/-! ### Cluster observations with several cluster sizes -/

section Clusters

variable {Sz : Type*} [Fintype Sz] {Ωc Zc : Sz → Type*} [∀ s, Fintype (Ωc s)]
  [∀ s, Fintype (Zc s)]

/-- The [cluster observation](goal): [a size class `s`](hyp:Sz), [a cluster type `ω : Ω_s`
(covariates and potential outcomes)](hyp:Ωc) and [a treatment vector `z : Z_s`](hyp:Zc). -/
def CObs (Ωc Zc : Sz → Type*) : Type _ := Σ s, Ωc s × Zc s

instance : Fintype (CObs Ωc Zc) := inferInstanceAs (Fintype (Σ s, Ωc s × Zc s))

/-- Cluster observations carry the discrete σ-algebra. -/
instance : MeasurableSpace (CObs Ωc Zc) := ⊤

instance : MeasurableSingletonClass (CObs Ωc Zc) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

lemma sum_cobs (f : CObs Ωc Zc → ℝ) : ∑ o, f o = ∑ s, ∑ q : Ωc s × Zc s, f ⟨s, q⟩ :=
  Fintype.sum_sigma (α := fun s => Ωc s × Zc s) f

/-- The [law of a cluster observation](goal) as [a size-class law `w`](hyp:w) mixed with [per-class
joint laws `P_s` of type and treatment](hyp:P): `Pr(s, ω, z) = w(s) P_s(ω, z)`. -/
noncomputable def mixLaw (w : FiniteDesign Sz) (P : ∀ s, FiniteDesign (Ωc s × Zc s)) :
    FiniteDesign (CObs Ωc Zc) where
  p o := w.p o.1 * (P o.1).p o.2
  p_nonneg o := mul_nonneg (w.p_nonneg _) ((P _).p_nonneg _)
  p_sum := by
    rw [sum_cobs]
    simp_rw [← Finset.mul_sum, (P _).p_sum, mul_one]
    exact w.p_sum

/-- [The mean under the mixture is the `w`-average of the per-class means](goal). -/
lemma E_mixLaw (w : FiniteDesign Sz) (P : ∀ s, FiniteDesign (Ωc s × Zc s))
    (f : CObs Ωc Zc → ℝ) :
    (mixLaw w P).E f = ∑ s, w.p s * (P s).E (fun q => f ⟨s, q⟩) := by
  unfold FiniteDesign.E
  rw [sum_cobs]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by simp only [mixLaw]; ring

end Clusters

/-! ### The IPTW estimator under partial interference -/

section IPTW

variable {Sz : Type*} [Fintype Sz] {Ωc : Sz → Type*} [∀ s, Fintype (Ωc s)]
  {N M C : Sz → Type*} [∀ s, Fintype (N s)] [∀ s, DecidableEq (N s)] [∀ s, Fintype (M s)]
  [∀ s, DecidableEq (C s)]

/-- The [partial-interference sets](goal) `T_j = P^k`: every outcome unit of a cluster of
[size class `s`](hyp:s) is affected by all of the cluster's interventional units. -/
abbrev Sfull (s : Sz) : M s → Finset (N s) := fun _ => Finset.univ

/-- The [observations of clusters of several sizes under partial interference](goal). -/
abbrev ZObs (Ωc N : Sz → Type*) := CObs Ωc (fun s => N s → Bool)

variable (c : ∀ s, Ωc s → C s) (π : ∀ s, Alloc (Sfull (N := N) (M := M) s))
  (key : ∀ s, (j : M s) → ↥(Sfull (N := N) (M := M) s j))
  (Y : ∀ s, Ωc s → (j : M s) → PSIM.Loc (Sfull (N := N) (M := M) s) j → ℝ)

/-- **Eq. (15) as a per-cluster statistic.** For [covariates `c`](hyp:c), [an allocation
`π`](hyp:π), [key units](hyp:key), [potential outcomes `Y`](hyp:Y), [a propensity model
`e_s(x, z)`](hyp:e) and [the key unit's treatment `a`](hyp:a), the [cluster IPTW
estimate](goal) of [an observation `(s, ω, z)`](hyp:o) is
`|M_s|⁻¹ ∑_j π(z_{(-i*)} | a) 1(z_{i*} = a) Y_j(z)/e_s(c ω, z)`. With the known propensity
`e_s = prop (P s) (c s)` it is the paper's eq. (15); `EstimatedPropensity.lean` plugs in
an estimated parametric `e`. -/
noncomputable def clusterIPW (e : ∀ s, C s → (N s → Bool) → ℝ) (a : Bool) (o : ZObs Ωc N) : ℝ :=
  (∑ j, gKey (π o.1) (key o.1) a j (PSIM.res (Sfull o.1) j o.2.2)
      * Y o.1 o.2.1 j (PSIM.res (Sfull o.1) j o.2.2) / e o.1 (c o.1 o.2.1) o.2.2)
    / (Fintype.card (M o.1) : ℝ)

/-- The [cluster-level average potential outcome](goal) `Ȳ^k(A_{i*} = a, α)` (eq. (10)) of
[an observation](hyp:o); the super-population estimand is its mean. -/
noncomputable def clusterTarget (a : Bool) (o : ZObs Ωc N) : ℝ :=
  (∑ j, Yi (Y o.1 o.2.1) (π o.1) j (key o.1 j) a) / (Fintype.card (M o.1) : ℝ)

omit [Fintype Sz] [∀ s, Fintype (Ωc s)] [∀ s, DecidableEq (N s)] [∀ s, DecidableEq (C s)] in
/-- [The cluster IPTW statistic uses only observed data](goal): [two clusters of the same class
and treatment](hyp:s,z) with [the same covariates](hyp:hc) and [the same observed
outcomes](hyp:hY) have the same estimate. -/
lemma clusterIPW_observed (e : ∀ s, C s → (N s → Bool) → ℝ) (a : Bool) (s : Sz) (ω ω' : Ωc s)
    (z : N s → Bool) (hc : c s ω = c s ω')
    (hY : ∀ j, Y s ω j (PSIM.res (Sfull s) j z) = Y s ω' j (PSIM.res (Sfull s) j z)) :
    clusterIPW c π key Y e a ⟨s, ω, z⟩ = clusterIPW c π key Y e a ⟨s, ω', z⟩ := by
  unfold clusterIPW
  simp only [hc, hY]

variable (w : FiniteDesign Sz) (P : ∀ s, FiniteDesign (Ωc s × (N s → Bool)))

/-- The [known propensity score](goal) `f_s(z | x)` of [size class `s`](hyp:s) under [the
per-class joint laws `P`](hyp:P). -/
noncomputable def knownProp (s : Sz) : C s → (N s → Bool) → ℝ := prop (P s) (c s)

/-- **§5.2, super-population identification with clusters of several sizes.** Under
[ignorability](hyp:hI) and [positivity](hyp:hpos) in every size class of positive probability,
[eq. (15) with the known propensity has mean `E[Ȳ^k(A_{i*} = a, α)]`](goal), the super-population
cluster-average estimand. -/
theorem E_clusterIPW (a : Bool) (hI : ∀ s, w.p s ≠ 0 → Ignorable (P s) (c s))
    (hpos : ∀ s, w.p s ≠ 0 → Positivity (P s) (c s)) :
    (mixLaw w P).E (clusterIPW c π key Y (knownProp c P) a)
      = (mixLaw w P).E (clusterTarget π key Y a) := by
  rw [E_mixLaw, E_mixLaw]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : w.p s = 0
  · simp [hs]
  congr 1
  exact obs_hatYk (c s) (Sfull s) (fun _ => rfl) (P s) (Y s) (π s) (key s) a (hI s hs) (hpos s hs)

variable {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]

/-- **§5.2, consistency of eq. (16).** For [iid clusters](hyp:hindep,hident) whose [law is the
mixture of size classes](hyp:hlaw), under [ignorability](hyp:hI) and [positivity](hyp:hpos)
(Assumptions 1–2) in every size class of positive probability, [the population IPTW estimator
`Ŷ_K = K⁻¹ ∑_{k<K} Ŷ^k` with the known propensity converges almost surely to
`E[Ȳ^k(A_{i*} = a, α)]`](goal). -/
theorem ae_tendsto_clusterIPW (a : Bool) (X : ℕ → Ω' → ZObs Ωc N) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (hlaw : μ.map (X 0) = (mixLaw w P).toMeasure)
    (hI : ∀ s, w.p s ≠ 0 → Ignorable (P s) (c s))
    (hpos : ∀ s, w.p s ≠ 0 → Positivity (P s) (c s)) :
    ∀ᵐ ω ∂μ, Tendsto (fun K => sampleMean (clusterIPW c π key Y (knownProp c P) a) X K ω) atTop
      (𝓝 ((mixLaw w P).E (clusterTarget π key Y a))) := by
  rw [← E_clusterIPW c π key Y w P a hI hpos]
  exact fin_consistent _ _ X hindep hident hlaw

/-- **§5.2, asymptotic normality of eq. (16).** Under the hypotheses of `ae_tendsto_clusterIPW` and
for [`Z ~ N(0, Var Ŷ^k)`](hyp:hZ), [`√K (Ŷ_K − E[Ȳ^k(A_{i*} = a, α)])` converges in distribution
to `Z`](goal), where `Var Ŷ^k` is the variance of one cluster's eq. (15) under the mixture law. -/
theorem clusterIPW_asymp_normal {Ω'' : Type*} [MeasurableSpace Ω''] {P' : Measure Ω''}
    [IsProbabilityMeasure P'] {Z : Ω'' → ℝ} (a : Bool) (X : ℕ → Ω' → ZObs Ωc N)
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hlaw : μ.map (X 0) = (mixLaw w P).toMeasure)
    (hI : ∀ s, w.p s ≠ 0 → Ignorable (P s) (c s))
    (hpos : ∀ s, w.p s ≠ 0 → Positivity (P s) (c s))
    (hZ : HasLaw Z (gaussianReal 0
      ((mixLaw w P).Var (clusterIPW c π key Y (knownProp c P) a)).toNNReal) P') :
    TendstoInDistribution (fun (K : ℕ) ω => Real.sqrt K *
        (sampleMean (clusterIPW c π key Y (knownProp c P) a) X K ω
          - (mixLaw w P).E (clusterTarget π key Y a))) atTop Z (fun _ => μ) P' := by
  rw [← E_clusterIPW c π key Y w P a hI hpos]
  exact fin_clt _ _ X hindep hident hlaw hZ

/-- The [direct-effect statistic](goal) `Ŷ^k(A_{i*} = 1; α) − Ŷ^k(A_{i*} = 0; α)`. -/
noncomputable def clusterDE (o : ZObs Ωc N) : ℝ :=
  clusterIPW c π key Y (knownProp c P) true o - clusterIPW c π key Y (knownProp c P) false o

/-- **§5.2, consistency of the direct-effect estimator.** Under the hypotheses of
`ae_tendsto_clusterIPW`, [`Ŷ_K(A_{i*} = 1; α) − Ŷ_K(A_{i*} = 0; α)` converges almost surely to the
super-population `DE^*(α) = E[Ȳ^k(1, α)] − E[Ȳ^k(0, α)]`](goal) (eq. (13)). -/
theorem ae_tendsto_clusterIPW_DE (X : ℕ → Ω' → ZObs Ωc N) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (hlaw : μ.map (X 0) = (mixLaw w P).toMeasure)
    (hI : ∀ s, w.p s ≠ 0 → Ignorable (P s) (c s))
    (hpos : ∀ s, w.p s ≠ 0 → Positivity (P s) (c s)) :
    ∀ᵐ ω ∂μ, Tendsto (fun K => sampleMean (clusterIPW c π key Y (knownProp c P) true) X K ω
        - sampleMean (clusterIPW c π key Y (knownProp c P) false) X K ω) atTop
      (𝓝 ((mixLaw w P).E (clusterTarget π key Y true)
        - (mixLaw w P).E (clusterTarget π key Y false))) := by
  filter_upwards [ae_tendsto_clusterIPW c π key Y w P true X hindep hident hlaw hI hpos,
    ae_tendsto_clusterIPW c π key Y w P false X hindep hident hlaw hI hpos] with ω h1 h0
  exact h1.sub h0

/-- **§5.2, asymptotic normality of the direct-effect estimator.** Under the hypotheses of
`ae_tendsto_clusterIPW` and for [`Z ~ N(0, Var(Ŷ^k(1) − Ŷ^k(0)))`](hyp:hZ),
[`√K (D̂E_K − DE^*(α)) → Z` in distribution](goal). -/
theorem clusterIPW_DE_asymp_normal {Ω'' : Type*} [MeasurableSpace Ω''] {P' : Measure Ω''}
    [IsProbabilityMeasure P'] {Z : Ω'' → ℝ} (X : ℕ → Ω' → ZObs Ωc N)
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hlaw : μ.map (X 0) = (mixLaw w P).toMeasure)
    (hI : ∀ s, w.p s ≠ 0 → Ignorable (P s) (c s))
    (hpos : ∀ s, w.p s ≠ 0 → Positivity (P s) (c s))
    (hZ : HasLaw Z (gaussianReal 0 ((mixLaw w P).Var (clusterDE c π key Y P)).toNNReal) P') :
    TendstoInDistribution (fun (K : ℕ) ω => Real.sqrt K *
        ((sampleMean (clusterIPW c π key Y (knownProp c P) true) X K ω
          - sampleMean (clusterIPW c π key Y (knownProp c P) false) X K ω)
          - ((mixLaw w P).E (clusterTarget π key Y true)
            - (mixLaw w P).E (clusterTarget π key Y false)))) atTop Z (fun _ => μ) P' := by
  have hE : (mixLaw w P).E (clusterDE c π key Y P)
      = (mixLaw w P).E (clusterTarget π key Y true)
        - (mixLaw w P).E (clusterTarget π key Y false) := by
    unfold clusterDE
    rw [FiniteDesign.E_sub, E_clusterIPW c π key Y w P true hI hpos,
      E_clusterIPW c π key Y w P false hI hpos]
  simp_rw [sampleMean_sub]
  rw [← hE]
  exact fin_clt _ _ X hindep hident hlaw hZ

/-- The [indirect-effect statistic](goal) `Ŷ^k(A_{i*} = a; α) − Ŷ^k(A_{i*} = a; α')` for
[two allocations](hyp:π,π'). -/
noncomputable def clusterIE (π' : ∀ s, Alloc (Sfull (N := N) (M := M) s)) (a : Bool)
    (o : ZObs Ωc N) : ℝ :=
  clusterIPW c π key Y (knownProp c P) a o - clusterIPW c π' key Y (knownProp c P) a o

/-- **§5.2, consistency of the indirect-effect estimator** (eq. (14)): [`Ŷ_K(a; α) − Ŷ_K(a; α')`
converges almost surely to `E[Ȳ^k(a, α)] − E[Ȳ^k(a, α')]`](goal) under [Assumptions
1–2](hyp:hI,hpos) and [iid sampling](hyp:hindep,hident,hlaw). -/
theorem ae_tendsto_clusterIPW_IE (π' : ∀ s, Alloc (Sfull (N := N) (M := M) s)) (a : Bool)
    (X : ℕ → Ω' → ZObs Ωc N) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (hlaw : μ.map (X 0) = (mixLaw w P).toMeasure)
    (hI : ∀ s, w.p s ≠ 0 → Ignorable (P s) (c s))
    (hpos : ∀ s, w.p s ≠ 0 → Positivity (P s) (c s)) :
    ∀ᵐ ω ∂μ, Tendsto (fun K => sampleMean (clusterIPW c π key Y (knownProp c P) a) X K ω
        - sampleMean (clusterIPW c π' key Y (knownProp c P) a) X K ω) atTop
      (𝓝 ((mixLaw w P).E (clusterTarget π key Y a)
        - (mixLaw w P).E (clusterTarget π' key Y a))) := by
  filter_upwards [ae_tendsto_clusterIPW c π key Y w P a X hindep hident hlaw hI hpos,
    ae_tendsto_clusterIPW c π' key Y w P a X hindep hident hlaw hI hpos] with ω h1 h0
  exact h1.sub h0

/-- **§5.2, asymptotic normality of the indirect-effect estimator** (eq. (14)): [for
`Z ~ N(0, Var(Ŷ^k(a; α) − Ŷ^k(a; α')))`](hyp:hZ), [`√K (ÎE_K − IE^{a*}(α, α')) → Z` in
distribution](goal) under [Assumptions 1–2](hyp:hI,hpos) and [iid
sampling](hyp:hindep,hident,hlaw). -/
theorem clusterIPW_IE_asymp_normal {Ω'' : Type*} [MeasurableSpace Ω''] {P' : Measure Ω''}
    [IsProbabilityMeasure P'] {Z : Ω'' → ℝ} (π' : ∀ s, Alloc (Sfull (N := N) (M := M) s))
    (a : Bool) (X : ℕ → Ω' → ZObs Ωc N)
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hlaw : μ.map (X 0) = (mixLaw w P).toMeasure)
    (hI : ∀ s, w.p s ≠ 0 → Ignorable (P s) (c s))
    (hpos : ∀ s, w.p s ≠ 0 → Positivity (P s) (c s))
    (hZ : HasLaw Z (gaussianReal 0 ((mixLaw w P).Var (clusterIE c π key Y P π' a)).toNNReal) P') :
    TendstoInDistribution (fun (K : ℕ) ω => Real.sqrt K *
        ((sampleMean (clusterIPW c π key Y (knownProp c P) a) X K ω
          - sampleMean (clusterIPW c π' key Y (knownProp c P) a) X K ω)
          - ((mixLaw w P).E (clusterTarget π key Y a)
            - (mixLaw w P).E (clusterTarget π' key Y a)))) atTop Z (fun _ => μ) P' := by
  have hE : (mixLaw w P).E (clusterIE c π key Y P π' a)
      = (mixLaw w P).E (clusterTarget π key Y a)
        - (mixLaw w P).E (clusterTarget π' key Y a) := by
    unfold clusterIE
    rw [FiniteDesign.E_sub, E_clusterIPW c π key Y w P a hI hpos,
      E_clusterIPW c π' key Y w P a hI hpos]
  simp_rw [sampleMean_sub]
  rw [← hE]
  exact fin_clt _ _ X hindep hident hlaw hZ

end IPTW

/-! ### Overlap for the cluster statistic, any cluster types -/

section ClusterOverlap

variable {Sz : Type*} {Ωc : Sz → Type*} {N M C : Sz → Type*} [∀ s, Fintype (N s)]
  [∀ s, Fintype (M s)]
  (c : ∀ s, Ωc s → C s) (π : ∀ s, Alloc (Sfull (N := N) (M := M) s))
  (key : ∀ s, (j : M s) → ↥(Sfull (N := N) (M := M) s j))
  (Y : ∀ s, Ωc s → (j : M s) → PSIM.Loc (Sfull (N := N) (M := M) s) j → ℝ)
  (e : ∀ s, C s → (N s → Bool) → ℝ)

/-- **Overlap bounds eq. (15).** With [allocations bounded by one](hyp:hπ), [outcomes
`|Y| ≤ B`](hyp:hB,hY) and [a propensity model at least `ρ > 0`](hyp:hρ,he), [`|Ŷ^k| ≤ B/ρ` for
every cluster observation](goal), whatever the size classes and cluster types. -/
lemma abs_clusterIPW_le {B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ)
    (hπ : ∀ s j i b t, |π s j i b t| ≤ 1) (hY : ∀ s ω j v, |Y s ω j v| ≤ B)
    (he : ∀ s x z, ρ ≤ e s x z) (a : Bool) (o : ZObs Ωc N) :
    |clusterIPW c π key Y e a o| ≤ B / ρ := by
  have hBρ : 0 ≤ B / ρ := div_nonneg hB hρ.le
  have hepos : 0 < e o.1 (c o.1 o.2.1) o.2.2 := hρ.trans_le (he _ _ _)
  have hterm : ∀ j, |gKey (π o.1) (key o.1) a j (PSIM.res (Sfull o.1) j o.2.2)
      * Y o.1 o.2.1 j (PSIM.res (Sfull o.1) j o.2.2) / e o.1 (c o.1 o.2.1) o.2.2| ≤ B / ρ := by
    intro j
    have hg : |gKey (π o.1) (key o.1) a j (PSIM.res (Sfull o.1) j o.2.2)| ≤ 1 := by
      unfold gKey gAt
      split_ifs
      · exact hπ _ _ _ _ _
      · simp
    rw [abs_div, abs_mul, abs_of_pos hepos]
    have hnum : |gKey (π o.1) (key o.1) a j (PSIM.res (Sfull o.1) j o.2.2)|
        * |Y o.1 o.2.1 j (PSIM.res (Sfull o.1) j o.2.2)| ≤ B := by
      simpa using mul_le_mul hg (hY _ _ _ _) (abs_nonneg _) zero_le_one
    calc _ ≤ B / e o.1 (c o.1 o.2.1) o.2.2 := div_le_div_of_nonneg_right hnum hepos.le
      _ ≤ B / ρ := div_le_div_of_nonneg_left hB hρ (he _ _ _)
  unfold clusterIPW
  rcases Nat.eq_zero_or_pos (Fintype.card (M o.1)) with h0 | hpos
  · simp [h0, hBρ]
  have hm : (0 : ℝ) < Fintype.card (M o.1) := by exact_mod_cast hpos
  rw [abs_div, abs_of_pos hm, div_le_iff₀ hm]
  calc _ ≤ ∑ j, |gKey (π o.1) (key o.1) a j (PSIM.res (Sfull o.1) j o.2.2)
        * Y o.1 o.2.1 j (PSIM.res (Sfull o.1) j o.2.2) / e o.1 (c o.1 o.2.1) o.2.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : M o.1, B / ρ := Finset.sum_le_sum fun j _ => hterm j
    _ = B / ρ * Fintype.card (M o.1) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

omit [∀ s, Fintype (N s)] [∀ s, Fintype (M s)] in
/-- Every statistic of a cluster observation is measurable (the discrete σ-algebra). -/
lemma measurable_of_zobs (h : ZObs Ωc N → ℝ) : Measurable h :=
  fun _ _ => MeasurableSpace.measurableSet_top

variable {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]

/-- [Eq. (15) of the first cluster is in `L²`](goal) under [overlap and bounded
outcomes](hyp:hB,hρ,hπ,hY,he). -/
lemma memLp_clusterIPW {B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ)
    (hπ : ∀ s j i b t, |π s j i b t| ≤ 1) (hY : ∀ s ω j v, |Y s ω j v| ≤ B)
    (he : ∀ s x z, ρ ≤ e s x z) (a : Bool) {X : Ω' → ZObs Ωc N} (hX : AEMeasurable X μ) :
    MemLp (fun ω => clusterIPW c π key Y e a (X ω)) 2 μ :=
  MemLp.of_bound
    ((measurable_of_zobs (clusterIPW c π key Y e a)).comp_aemeasurable hX).aestronglyMeasurable
    (B / ρ)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact abs_clusterIPW_le c π key Y e hB hρ hπ hY he a (X ω))

/-- **§5.2 with the overlap floor, any cluster types: consistency.** For [iid cluster
observations](hyp:hindep,hident) with any size classes and possibly infinite cluster types (discrete
σ-algebra, so only discrete laws),
[allocations bounded by one](hyp:hπ), [outcomes `|Y| ≤ B`](hyp:hB,hY) and [a propensity model at
least `ρ > 0`](hyp:hρ,he) (the cited super-population positivity), [eq. (16) with
that propensity converges almost surely to `E Ŷ^k`](goal). The propensity model need not be the
true one, and the centre is not identified here; see `GeneralSuper.consistent`. -/
theorem clusterIPW_consistent_of_overlap {B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ)
    (hπ : ∀ s j i b t, |π s j i b t| ≤ 1) (hY : ∀ s ω j v, |Y s ω j v| ≤ B)
    (he : ∀ s x z, ρ ≤ e s x z) (a : Bool) (X : ℕ → Ω' → ZObs Ωc N)
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun K => sampleMean (clusterIPW c π key Y e a) X K ω) atTop
      (𝓝 (∫ ω, clusterIPW c π key Y e a (X 0 ω) ∂μ)) :=
  sampleMean_ae_tendsto _ (measurable_of_zobs _) X hindep hident
    ((memLp_clusterIPW c π key Y e hB hρ hπ hY he a (hident 0).aemeasurable_fst).integrable
      one_le_two)

/-- **§5.2 with the overlap floor, any cluster types: asymptotic normality.** Under the
hypotheses of `clusterIPW_consistent_of_overlap` and for [`Z ~ N(0, Var Ŷ^k)`](hyp:hZ),
[`√K (Ŷ_K − E Ŷ^k) → Z` in distribution](goal). This is the overlap repair of finding 2 wired to
eq. (15); identification of the centre is not proved here; see
`GeneralSuper.asymp_normal`. -/
theorem clusterIPW_clt_of_overlap {Ω'' : Type*} [MeasurableSpace Ω''] {P' : Measure Ω''}
    [IsProbabilityMeasure P'] {Z : Ω'' → ℝ} {B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ)
    (hπ : ∀ s j i b t, |π s j i b t| ≤ 1) (hY : ∀ s ω j v, |Y s ω j v| ≤ B)
    (he : ∀ s x z, ρ ≤ e s x z) (a : Bool) (X : ℕ → Ω' → ZObs Ωc N)
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hZ : HasLaw Z (gaussianReal 0
      (Var[fun ω => clusterIPW c π key Y e a (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (K : ℕ) ω => Real.sqrt K *
        (sampleMean (clusterIPW c π key Y e a) X K ω
          - ∫ ω, clusterIPW c π key Y e a (X 0 ω) ∂μ)) atTop Z (fun _ => μ) P' :=
  sampleMean_clt _ (measurable_of_zobs _) X hindep hident
    (memLp_clusterIPW c π key Y e hB hρ hπ hY he a (hident 0).aemeasurable_fst) hZ

end ClusterOverlap

/-! ### Positivity alone does not give a finite variance -/

namespace Counterexample

/-- The covariate law and the propensity, `q(n) = 2^{-(n+1)}`. -/
noncomputable def q (n : ℕ) : ℝ≥0∞ := 2⁻¹ ^ (n + 1)

/-- The [joint law of the covariate `X ∈ ℕ` and the treatment `A`](goal):
`Pr(X = n) = q(n)` and `Pr(A = 1 | X = n) = q(n)`, so `Pr(X = n, A = a)` is `q(n)²` or
`q(n)(1 − q(n))`. -/
noncomputable def ν : Measure (ℕ × Bool) :=
  Measure.sum fun n => (q n * (1 - q n)) • Measure.dirac (n, false)
    + (q n * q n) • Measure.dirac (n, true)

/-- The [IPW statistic](goal) `A Y/e(X)` with `Y ≡ 1` and `e(n) = q(n)`: `2^{n+1}` if treated,
else `0`. -/
noncomputable def ipw (o : ℕ × Bool) : ℝ := if o.2 then (2 : ℝ) ^ (o.1 + 1) else 0

lemma q_le_one (n : ℕ) : q n ≤ 1 :=
  pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two)

lemma q_pos (n : ℕ) : 0 < q n :=
  ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _

lemma q_mul_two_pow (n : ℕ) : q n * 2 ^ (n + 1) = 1 := by
  unfold q
  rw [← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]

lemma q_lt_one (n : ℕ) : q n < 1 :=
  (pow_le_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) (Nat.succ_ne_zero n)).trans_lt
    (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)

lemma tsum_q : ∑' n, q n = 1 := by
  unfold q
  simp_rw [pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- [`ν` is a probability measure](goal). -/
instance : IsProbabilityMeasure ν := ⟨by
  rw [ν, Measure.sum_apply _ MeasurableSet.univ]
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  have h : ∀ n, q n * (1 - q n) + q n * q n = q n := fun n => by
    rw [← mul_add, tsub_add_cancel_of_le (q_le_one n), mul_one]
  simp_rw [h]
  exact tsum_q⟩

/-- **The law has the claimed form, and Assumption 1 holds.** [`Pr(X = n, A = 1) = q(n)²` and
`Pr(X = n, A = 0) = q(n)(1 − q(n))`, so `Pr(X = n) = q(n)`, and for every covariate value both
`Pr(A = 1 | X = n) = q(n)` and `Pr(A = 0 | X = n) = 1 − q(n)` are positive](goal).

This is a standalone one-unit law illustrating the printed Assumption 1 on an unbounded covariate
space; it is not an instance of `clusterIPW`, whose cluster types are finite in the §5.2 theorems
above. -/
theorem ν_singleton (n : ℕ) :
    ν {(n, true)} = q n * q n ∧ ν {(n, false)} = q n * (1 - q n) ∧
      ∀ m, 0 < q m ∧ 0 < 1 - q m := by
  refine ⟨?_, ?_, fun m => ⟨q_pos m, tsub_pos_iff_lt.2 (q_lt_one m)⟩⟩
  · rw [ν, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single n]
    · simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
    · intro m hm
      simp [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator, hm]
  · rw [ν, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single n]
    · simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
    · intro m hm
      simp [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator, hm]

lemma ipw_nonneg (o : ℕ × Bool) : 0 ≤ ipw o := by
  unfold ipw; split_ifs <;> positivity

lemma lintegral_ofReal (f : ℕ × Bool → ℝ) :
    ∫⁻ o, ENNReal.ofReal (f o) ∂ν
      = ∑' n, (q n * (1 - q n) * ENNReal.ofReal (f (n, false))
        + q n * q n * ENNReal.ofReal (f (n, true))) := by
  rw [ν, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_dirac, smul_eq_mul, smul_eq_mul]

/-- **IPW identifies here.** [`E[A Y/e(X)] = 1 = E[Y(1)]`, and the statistic is
integrable](goal), so the strong law (consistency) applies. -/
theorem integral_ipw : Integrable ipw ν ∧ ∫ o, ipw o ∂ν = 1 := by
  have hl : ∫⁻ o, ENNReal.ofReal (ipw o) ∂ν = 1 := by
    rw [lintegral_ofReal]
    have h : ∀ n, q n * (1 - q n) * ENNReal.ofReal (ipw (n, false))
        + q n * q n * ENNReal.ofReal (ipw (n, true)) = q n := fun n => by
      simp only [ipw, Bool.false_eq_true, ite_false, ite_true, ENNReal.ofReal_zero, mul_zero,
        zero_add]
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, mul_assoc, q_mul_two_pow,
        mul_one]
    simp_rw [h]
    exact tsum_q
  have hnn : 0 ≤ᵐ[ν] ipw := ae_of_all _ ipw_nonneg
  have hint : Integrable ipw ν :=
    ⟨Measurable.of_discrete.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).2 (by rw [hl]; exact ENNReal.one_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn Measurable.of_discrete.aestronglyMeasurable, hl]
  simp

/-- [The second moment of the IPW statistic is infinite](goal):
`E[(A Y/e(X))²] = ∑_n q(n)² 4^{n+1} = ∑_n 1 = ∞`. -/
theorem lintegral_ipw_sq : ∫⁻ o, ENNReal.ofReal (ipw o ^ 2) ∂ν = ⊤ := by
  rw [lintegral_ofReal (fun o => ipw o ^ 2)]
  have h : ∀ n, q n * (1 - q n) * ENNReal.ofReal (ipw (n, false) ^ 2)
      + q n * q n * ENNReal.ofReal (ipw (n, true) ^ 2) = 1 := fun n => by
    simp only [ipw, Bool.false_eq_true, ite_false, ite_true, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, ENNReal.ofReal_zero, mul_zero, zero_add]
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, show q n * q n * ((2 : ℝ≥0∞) ^ (n + 1)) ^ 2
        = (q n * 2 ^ (n + 1)) * (q n * 2 ^ (n + 1)) by ring, q_mul_two_pow, mul_one]
  simp_rw [h]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- **Counterexample: the printed Assumption 1 does not give a finite variance.** Under [the law
`ν`, which satisfies positivity `Pr(A = 1 | X = n) > 0` for every `n` and ignorability (`Y ≡ 1`)
](hyp:ν), [the IPW statistic is not in `L²`](goal), so `Var Ŷ^k = ∞` and the √K normal limit with
finite variance does not apply. A positive lower bound `ρ` on the propensity, which
the super-population assumption cited at l. 321 includes, restores it (`memLp_ipw_of_overlap`). -/
theorem not_memLp_ipw : ¬ MemLp ipw 2 ν := by
  intro h
  have hsq := h.integrable_sq
  have hfin := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun o => sq_nonneg (ipw o))).1
    hsq.hasFiniteIntegral
  rw [lintegral_ipw_sq] at hfin
  exact lt_irrefl _ hfin

end Counterexample

end ZP
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.ZP

@[deprecated (since := "2026-12-13")] alias sec_5_2_consistent := ae_tendsto_clusterIPW
@[deprecated (since := "2026-12-13")] alias sec_5_2_asymp_normal := clusterIPW_asymp_normal
@[deprecated (since := "2026-12-13")] alias sec_5_2_DE_consistent := ae_tendsto_clusterIPW_DE
@[deprecated (since := "2026-12-13")] alias sec_5_2_DE_asymp_normal := clusterIPW_DE_asymp_normal
@[deprecated (since := "2026-12-13")] alias sec_5_2_IE_consistent := ae_tendsto_clusterIPW_IE
@[deprecated (since := "2026-12-13")] alias sec_5_2_IE_asymp_normal := clusterIPW_IE_asymp_normal

end ExperimentLib.ZP
