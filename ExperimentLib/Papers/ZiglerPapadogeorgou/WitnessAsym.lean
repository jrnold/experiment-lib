/-
Non-vacuity witnesses for the asymptotic results of Zigler & Papadogeorgou (arXiv:1807.08660v1,
§5.2): `Superpopulation.lean` and `DesignCLT.lean`.

Both witnesses use clusters of two sizes: a cluster of size class `s : Bool` has
`|P^k| = |M^k| = 1 + s` (one or two power plants and zip codes), every zip code is affected by
every plant of its cluster (`T_j = P^k`) and the key plant of zip code `j` is plant `j`. The
allocation is §6's Bernoulli(1/2).

`Super`: iid clusters. The size class is a fair coin, the cluster type `ω : Bool` is a fair coin
and is the covariate, and the treatment vector is Bernoulli(1/3) or Bernoulli(2/3) by covariate.
Ignorability and positivity hold in both size classes (`assumptions`), an iid sequence with this
law exists (the infinite product measure, `iid`), so eq. (16) is consistent and asymptotically
normal (`consistent`, `asymp_normal`), and with `Y ≡ 1` the variance of eq. (15) is positive
(`var_pos`).

`Design`: two fixed clusters, one of each size, with Bernoulli(1/2) and Bernoulli(1/3) designs.
Every cluster propensity is at least some `ρ > 0` (`prop_floor`), and with `Y ≡ 1` the variance of
eq. (16) is positive (`var_pos`), so the Kolmogorov bound holds with a positive variance
(`kolmogorov`).
-/
module

public import ExperimentLib.Papers.ZiglerPapadogeorgou.Superpopulation
public import ExperimentLib.Papers.ZiglerPapadogeorgou.DesignCLT
public import ExperimentLib.Papers.ZiglerPapadogeorgou.Witness
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open scoped BigOperators Topology
open Finset Filter MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace ZP
namespace Asym

open PSIM (Loc res pi1 cb bern)

/-- Units of a cluster of size class `s`: `1 + s` of them. -/
abbrev U (s : Bool) : Type := Fin (s.toNat + 1)

/-- The key plant of zip code `j` is plant `j`. -/
def key (s : Bool) : (j : U s) → ↥(Sfull (N := U) (M := U) s j) := fun j => ⟨j, mem_univ j⟩

/-- §6's Bernoulli(1/2) allocation. -/
noncomputable def π (s : Bool) : Alloc (Sfull (N := U) (M := U) s) := bernAlloc (1 / 2)

/-- Unit outcomes. -/
def Y1 (s : Bool) : Bool → (j : U s) → Loc (Sfull (N := U) (M := U) s) j → ℝ := fun _ _ _ => 1

lemma π_pos (s : Bool) (j : U s) (i) (a : Bool) (t) : 0 < π s j i a t := by
  unfold π bernAlloc
  exact Finset.prod_pos fun k _ => PSIM.cb_pos (p := 1 / 2) (by norm_num) (by norm_num) _

lemma π_le_one (s : Bool) (j : U s) (i) (a : Bool) (t) : π s j i a t ≤ 1 := by
  unfold π bernAlloc
  exact Finset.prod_le_one₀ (fun _ _ => (PSIM.cb_pos (p := 1 / 2) (by norm_num) (by norm_num) _).le)
    (fun _ _ => (PSIM.cb_lt_one (p := 1 / 2) (by norm_num) (by norm_num) _).le)

lemma gKey_pos (s : Bool) (j : U s) (v : Loc (Sfull (N := U) (M := U) s) j) (a : Bool)
    (hv : v (key s j) = a) : 0 < gKey (π s) (key s) a j v := by
  simp only [gKey, gAt, hv, ite_true]
  exact π_pos s j _ a _

lemma gKey_zero (s : Bool) (j : U s) (v : Loc (Sfull (N := U) (M := U) s) j) (a : Bool)
    (hv : v (key s j) ≠ a) : gKey (π s) (key s) a j v = 0 := by
  simp only [gKey, gAt, hv, ite_false]

/-! ### Super-population clusters -/

namespace Super

/-- The size class: a fair coin. -/
noncomputable def w : FiniteDesign Bool := coinDesign (1 / 2) (by norm_num) (by norm_num)

/-- The covariate-dependent propensity: Bernoulli(1/3) if `x`, else Bernoulli(2/3). -/
noncomputable def e (s : Bool) (x : Bool) : FiniteDesign (U s → Bool) :=
  if x then bern (1 / 3) (by norm_num) (by norm_num) else bern (2 / 3) (by norm_num) (by norm_num)

lemma e_pos (s x : Bool) (z : U s → Bool) : 0 < (e s x).p z := by
  refine lt_of_le_of_ne ((e s x).p_nonneg z) (Ne.symm ?_)
  cases x
  · exact bern_p_ne_zero (p := 2 / 3) (by norm_num) (by norm_num) z
  · exact bern_p_ne_zero (p := 1 / 3) (by norm_num) (by norm_num) z

/-- The joint law of type and treatment in size class `s`; the covariate is the type. -/
noncomputable def P (s : Bool) : FiniteDesign (Bool × (U s → Bool)) := jointOf id Obs.μ (e s)

/-- **Assumptions 1–2 hold in both size classes**, and the known propensity is the kernel. -/
theorem assumptions (s : Bool) : Ignorable (P s) id ∧ Positivity (P s) id ∧
    ∀ x z, prop (P s) id x z = (e s x).p z := by
  refine ⟨jointOf_ignorable Obs.μ (e s), jointOf_positivity Obs.μ (e s)
    (fun x z => (e_pos s x z).ne'), fun x z => prop_jointOf Obs.μ (e s) x z ?_⟩
  rw [pC_jointOf]
  cases x <;> norm_num [Obs.μ, coinDesign]

/-- The law of one cluster observation. -/
noncomputable def law : FiniteDesign (ZObs (fun _ : Bool => Bool) U) := mixLaw w P

/-- The [iid sample](goal): coordinates of the infinite product of the cluster law. -/
noncomputable abbrev μ : Measure (ℕ → ZObs (fun _ : Bool => Bool) U) :=
  Measure.infinitePi fun _ => law.toMeasure

/-- The `k`-th cluster. -/
def X (k : ℕ) (ω : ℕ → ZObs (fun _ : Bool => Bool) U) : ZObs (fun _ : Bool => Bool) U := ω k

/-- [The clusters are iid with law `mixLaw w P`](goal). -/
theorem iid : iIndepFun X μ ∧ (∀ k, IdentDistrib (X k) (X 0) μ μ) ∧
    μ.map (X 0) = law.toMeasure := by
  have hmap : ∀ k, μ.map (X k) = law.toMeasure := fun k =>
    Measure.infinitePi_map_eval (fun _ => law.toMeasure) k
  refine ⟨iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id), fun k => ?_,
    hmap 0⟩
  exact ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable,
    by rw [hmap, hmap]⟩

/-- **Eq. (16) is consistent here**, for any potential outcomes. -/
theorem consistent (Y : ∀ s, Bool → (j : U s) → Loc (Sfull (N := U) (M := U) s) j → ℝ)
    (a : Bool) :
    ∀ᵐ ω ∂μ, Tendsto (fun K => sampleMean (clusterIPW (fun _ => id) π key Y
      (knownProp (fun _ => id) P) a) X K ω) atTop
      (𝓝 (law.E (clusterTarget π key Y a))) :=
  ae_tendsto_clusterIPW (fun _ => id) π key Y w P a X iid.1 iid.2.1 iid.2.2
    (fun s _ => (assumptions s).1) (fun s _ => (assumptions s).2.1)

/-- **Eq. (16) is asymptotically normal here**, for any potential outcomes. -/
theorem asymp_normal (Y : ∀ s, Bool → (j : U s) → Loc (Sfull (N := U) (M := U) s) j → ℝ)
    (a : Bool) :
    TendstoInDistribution (fun (K : ℕ) ω => Real.sqrt K *
        (sampleMean (clusterIPW (fun _ => id) π key Y (knownProp (fun _ => id) P) a) X K ω
          - law.E (clusterTarget π key Y a))) atTop id (fun _ => μ)
      (gaussianReal 0
        (law.Var (clusterIPW (fun _ => id) π key Y (knownProp (fun _ => id) P) a)).toNNReal) :=
  clusterIPW_asymp_normal (fun _ => id) π key Y w P a X iid.1 iid.2.1 iid.2.2
    (fun s _ => (assumptions s).1) (fun s _ => (assumptions s).2.1) HasLaw.id

/-- **The limit is not degenerate.** With `Y ≡ 1` and `a = 1`, [the variance of eq. (15) is
positive](goal): a two-unit cluster with no treated unit has estimate `0`, one with both treated
has a positive estimate, and both have positive probability. -/
theorem var_pos :
    0 < law.Var (clusterIPW (fun _ => id) π key Y1 (knownProp (fun _ => id) P) true) := by
  let o₀ : ZObs (fun _ : Bool => Bool) U := ⟨true, true, fun _ => false⟩
  let o₁ : ZObs (fun _ : Bool => Bool) U := ⟨true, true, fun _ => true⟩
  have hp : ∀ z, 0 < law.p ⟨true, true, z⟩ := fun z => by
    simp only [law, mixLaw, P, jointOf, w, Obs.μ, coinDesign, id, Bool.cond_true]
    have := e_pos true true z
    positivity
  have hprop : ∀ z, prop (P true) id true z = (e true true).p z := fun z =>
    (assumptions true).2.2 true z
  refine Var_pos_of_ne law _ (hp (fun _ => false)) (hp (fun _ => true)) ?_
  have h0 : clusterIPW (fun _ => id) π key Y1 (knownProp (fun _ => id) P) true o₀ = 0 := by
    simp only [clusterIPW, o₀]
    rw [Finset.sum_eq_zero fun j _ => by
      rw [gKey_zero true j _ true (by simp [res])]; simp, zero_div]
  have h1 : 0 < clusterIPW (fun _ => id) π key Y1 (knownProp (fun _ => id) P) true o₁ := by
    simp only [clusterIPW, o₁, knownProp, id, hprop]
    refine div_pos (Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty) (by positivity)
    have := gKey_pos true j (res (Sfull true) j fun _ => true) true (by simp [res])
    have := e_pos true true (fun _ => true)
    simp only [Y1, mul_one]
    positivity
  rw [h0]
  exact h1.ne

end Super

/-! ### A fixed population of two clusters -/

namespace Design

/-- The cluster designs: Bernoulli(1/2) for the one-plant cluster, Bernoulli(1/3) for the
two-plant cluster. -/
noncomputable def D (k : Bool) : FiniteDesign (U k → Bool) :=
  if k then bern (1 / 3) (by norm_num) (by norm_num) else bern (1 / 2) (by norm_num) (by norm_num)

lemma D_pos (k : Bool) (z : U k → Bool) : 0 < (D k).p z := by
  refine lt_of_le_of_ne ((D k).p_nonneg z) (Ne.symm ?_)
  cases k
  · exact bern_p_ne_zero (p := 1 / 2) (by norm_num) (by norm_num) z
  · exact bern_p_ne_zero (p := 1 / 3) (by norm_num) (by norm_num) z

lemma pi1_pos (k : Bool) (j : U k) (v : Loc (Sfull (N := U) (M := U) k) j) :
    0 < pi1 (D k) (Sfull k) j v := by
  rw [PSIM.pi1_eq_Pr]
  refine lt_of_lt_of_le (D_pos k (PSIM.ext (Sfull k) j v)) ?_
  unfold FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
  have := Finset.single_le_sum (f := fun z => (D k).p z *
      (if res (Sfull k) j z = v then (1 : ℝ) else 0))
    (fun z _ => mul_nonneg ((D k).p_nonneg z) (by split_ifs <;> norm_num))
    (Finset.mem_univ (PSIM.ext (Sfull k) j v))
  have hres : res (Sfull k) j (PSIM.ext (Sfull k) j v) = v := by
    funext x; simp [res, PSIM.ext, x.2]
  simpa [hres] using this

/-- **The propensity floor holds**: [some `ρ > 0` bounds every cluster propensity below](goal). -/
theorem prop_floor : ∃ ρ > 0, ∀ k (j : U k) v, ρ ≤ pi1 (D k) (Sfull k) j v := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min
    (fun i : (k : Bool) × (j : U k) × Loc (Sfull (N := U) (M := U) k) j =>
      pi1 (D i.1) (Sfull i.1) i.2.1 i.2.2)
  exact ⟨_, pi1_pos _ _ _, fun k j v => hi₀ ⟨k, j, v⟩⟩

/-- The estimator of eq. (16) with `Y ≡ 1` and `a = 1`. -/
noncomputable abbrev est := ipwAvg D (fun k => Sfull (N := U) (M := U) k)
  (fun k => gKey (π k) (key k) true) (fun k => Y1 k true)

/-- **The variance is positive.** [`Var Ŷ > 0`](goal): the one-plant cluster's estimate is `0`
when its plant is untreated and positive when it is treated. -/
theorem var_pos : 0 < (prodDesign D).Var est := by
  unfold est ipwAvg
  rw [Var_clusterAvg]
  refine div_pos ?_ (by norm_num)
  have hnn : ∀ k, 0 ≤ (D k).Var (ipwk D (fun k => Sfull k) (fun k => gKey (π k) (key k) true)
      (fun k => Y1 k true) k) := fun k => (D k).E_nonneg fun _ => sq_nonneg _
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ false))
  refine Var_pos_of_ne (D false) _ (D_pos false fun _ => false) (D_pos false fun _ => true) ?_
  have h0 : ipwk D (fun k => Sfull k) (fun k => gKey (π k) (key k) true) (fun k => Y1 k true)
      false (fun _ => false) = 0 := by
    simp only [ipwk, PSIM.hatY, PSIM.wt]
    rw [Finset.sum_eq_zero fun j _ => by
      rw [gKey_zero false j _ true (by simp [res])]; simp, zero_div]
  have h1 : 0 < ipwk D (fun k => Sfull k) (fun k => gKey (π k) (key k) true)
      (fun k => Y1 k true) false (fun _ => true) := by
    simp only [ipwk, PSIM.hatY, PSIM.wt]
    refine div_pos (Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty) (by positivity)
    have := gKey_pos false j (res (Sfull false) j fun _ => true) true (by simp [res])
    have := pi1_pos false j (res (Sfull false) j fun _ => true)
    simp only [Y1, mul_one]
    positivity
  rw [h0]
  exact h1.ne

/-- **The design-based Kolmogorov bound is not vacuous.** For this population, [`Var Ŷ > 0`, and
with `ρ` the propensity floor and `c = K Var Ŷ` the bound of `ipwAvg_kolmogorov_le` holds](goal). -/
theorem kolmogorov : 0 < (prodDesign D).Var est ∧ ∃ ρ > 0, ∀ s,
    |(prodDesign D).Pr (fun w => (est w
        - (∑ k, (∑ j, Yi (Y1 k true) (π k) j (key k j) true) / (Fintype.card (U k) : ℝ))
          / (Fintype.card Bool : ℝ)) / Real.sqrt ((prodDesign D).Var est) ≤ s)
        - stdNormalCdf s|
      ≤ Probability.rinottErr 1 (Fintype.card Bool) (2 * (1 * 1 / ρ) /
          Real.sqrt ((Fintype.card Bool : ℝ) * (prodDesign D).Var est * Fintype.card Bool)) := by
  obtain ⟨ρ, hρ, hfl⟩ := prop_floor
  refine ⟨var_pos, ρ, hρ, fun s => ?_⟩
  exact ipwAvg_kolmogorov_le D (fun k => Sfull k) π
    (fun k j i a t => by
      rw [abs_of_pos (π_pos k j i a t)]
      exact π_le_one k j i a t)
    key (fun k => Y1 k true) true zero_le_one hρ (fun _ _ _ => by simp [Y1]) hfl _
    (by have := var_pos; positivity) le_rfl s

end Design

end Asym
end ZP
end ExperimentLib
