/-
M16a: exposure mappings, the observed-outcome Horvitz–Thompson estimator, and the bridge from
this project's exposure models to Causalean's.

Paper-independent. Causalean already formalizes the framework of Aronow & Samii (2017,
arXiv:1305.6156, §§3–5): an exposure mapping `f : Ω → Θ → Δ` into any exposure set `Δ`, the
generalized exposure probabilities `prop` (`πᵢ(d)`), the joint probabilities `propPairSame`
(`πᵢⱼ(d)`) and `propPairCross` (`πᵢⱼ(d_k, d_l)`), the HT estimators `htTotal`, `htMean`,
`htEffect`, their unbiasedness (`E_htTotal`, `E_htEffect`) and exact variances (`Var_htTotal`,
`Cov_htTotal`), and the conservative variance estimators of §5. This file does not repeat any of
that. It adds:

* `htTotalObs`, `htEffectObs`: the HT estimators computed from *observed* outcomes
  `Yᵢ = yʳᵢ(Z)`, with no assumption that the exposure mapping is properly specified. Causalean's
  `htTotal` is the case `yʳᵢ(z) = yᵢ(f(z, θᵢ))` (`htTotalObs_Yobs`), and agreement on the exposure
  event is enough (`htTotalObs_eq_htTotal`).
* `E_htTotalObs`, `E_htEffectObs`: the expectation of the estimator under an arbitrary (possibly
  misspecified) mapping, A&S Proposition 8.1 and its corollary.
* `condExpo`: the exposure mapping `Ω → U → Option Bool` induced by two disjoint exposure
  conditions `σ¹`, `σ⁰` (`Exposure.lean`). `prop`, `propPairSame` and `propPairCross` are then
  `expProb` and `jointProb` (`prop_condExpo_*`, `propPair*_condExpo_*`), `hatY` is Causalean's
  `htMean` (`hatY_eq_htMean_*`), and the exposure-model HT estimator `htExp` is `htEffectObs`
  (`htExp_eq_htEffectObs`), or `htEffect` under proper specification (`htExp_eq_htEffect`). So
  Ugander et al.'s estimator (`fullExp`, `threshExp`, …; `fullExp_disjoint`,
  `threshExp_disjoint`) is an instance of Aronow & Samii's.
* `leungExpo`: Leung's neighborhood exposure (every watched cluster treated, or every watched
  cluster in control) as an exposure mapping on cluster assignments. `expHat_eq_htEffectObs`:
  Leung's `expHat` is the A&S contrast estimator when every unit watches at least one cluster.
-/
module

public import ExperimentLib.Core.Exposure.Exposure
public import ExperimentLib.Core.Exposure.ClusterIndicators
public import Causalean.Experimentation.DesignBased.HT.Unbiased
public import Causalean.Experimentation.DesignBased.HT.Variance

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

/-! ### The HT estimator from observed outcomes -/

section Obs

variable {Ω : Type*} [Fintype Ω] {ι Θ Δ : Type*} [Fintype ι] [DecidableEq Δ]

/-- The [Horvitz–Thompson estimator of the exposure-`d` total from observed
outcomes](goal) `ŷᵀ(d) = ∑ᵢ 1(Dᵢ = d) Yᵢ/πᵢ(d)` (A&S eq. (1)), for [a design](hyp:D), [an
exposure mapping](hyp:f), [unit traits](hyp:θ), [randomization potential outcomes](hyp:yr)
`Yᵢ = yʳᵢ(Z)` and [an exposure](hyp:d). Nothing is assumed about how `yʳ` relates to the
exposures. -/
noncomputable def htTotalObs (D : FiniteDesign Ω) (f : Ω → Θ → Δ) (θ : ι → Θ)
    (yr : ι → Ω → ℝ) (d : Δ) (ω : Ω) : ℝ :=
  ∑ i, expoInd f θ i d ω * yr i ω / prop D f θ i d

/-- The [HT contrast estimator from observed outcomes](goal)
`τ̂(d_k, d_l) = (ŷᵀ(d_k) − ŷᵀ(d_l))/N` (A&S eq. (3)), for [a design](hyp:D), [an exposure
mapping](hyp:f), [unit traits](hyp:θ), [randomization potential outcomes](hyp:yr) and [two
exposures](hyp:dk,dl). -/
noncomputable def htEffectObs (D : FiniteDesign Ω) (f : Ω → Θ → Δ) (θ : ι → Θ)
    (yr : ι → Ω → ℝ) (dk dl : Δ) (ω : Ω) : ℝ :=
  (htTotalObs D f θ yr dk ω - htTotalObs D f θ yr dl ω) / (Fintype.card ι : ℝ)

/-- Under a properly specified mapping (`Yᵢ = yᵢ(Dᵢ)`) the observed-outcome estimator is
Causalean's `htTotal`. -/
theorem htTotalObs_Yobs (D : FiniteDesign Ω) (f : Ω → Θ → Δ) (θ : ι → Θ) (y : ι → Δ → ℝ)
    (d : Δ) : htTotalObs D f θ (Yobs y f θ) d = htTotal D y f θ d := rfl

/-- If [the observed outcome is `yᵢ(d)` whenever unit `i` has exposure `d`](hyp:h), then [the
observed-outcome estimator is Causalean's `htTotal`](goal). Only the event `Dᵢ = d` matters. -/
theorem htTotalObs_eq_htTotal (D : FiniteDesign Ω) (f : Ω → Θ → Δ) (θ : ι → Θ)
    (yr : ι → Ω → ℝ) (y : ι → Δ → ℝ) (d : Δ)
    (h : ∀ i ω, expo f θ i ω = d → yr i ω = y i d) :
    htTotalObs D f θ yr d = htTotal D y f θ d := by
  funext ω
  rw [htTotal_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold expoInd FiniteDesign.ind
  by_cases hω : expo f θ i ω = d
  · rw [if_pos hω, h i ω hω]
  · simp [hω]

/-- Under a properly specified mapping the observed-outcome contrast is Causalean's
`htEffect`. -/
theorem htEffectObs_eq_htEffect (D : FiniteDesign Ω) (f : Ω → Θ → Δ) (θ : ι → Θ)
    (yr : ι → Ω → ℝ) (y : ι → Δ → ℝ) (dk dl : Δ)
    (hk : ∀ i ω, expo f θ i ω = dk → yr i ω = y i dk)
    (hl : ∀ i ω, expo f θ i ω = dl → yr i ω = y i dl) :
    htEffectObs D f θ yr dk dl = htEffect D y f θ dk dl := by
  funext ω
  unfold htEffectObs htEffect htMean
  rw [htTotalObs_eq_htTotal D f θ yr y dk hk, htTotalObs_eq_htTotal D f θ yr y dl hl, sub_div]

/-- **Aronow & Samii, Proposition 8.1 (misspecification).** For [any randomization potential
outcomes](hyp:yr), properly specified or not, [the expectation of `ŷᵀ(d)`](goal) is
`∑ᵢ ∑_{z : f(z, θᵢ) = d} w_{i,z} yʳᵢ(z)` with `w_{i,z} = p_z/πᵢ(d)` (eq. (16)). No positivity
is needed for the identity; if `πᵢ(d) = 0` unit `i` contributes `0` on both sides. -/
theorem E_htTotalObs (D : FiniteDesign Ω) (f : Ω → Θ → Δ) (θ : ι → Θ) (yr : ι → Ω → ℝ)
    (d : Δ) :
    D.E (htTotalObs D f θ yr d)
      = ∑ i, ∑ ω ∈ Finset.univ.filter (fun ω => expo f θ i ω = d),
          D.p ω / prop D f θ i d * yr i ω := by
  unfold htTotalObs
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold FiniteDesign.E
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  unfold expoInd FiniteDesign.ind
  by_cases h : expo f θ i ω = d
  · simp only [h, if_true]; ring
  · simp [h]

omit [Fintype ι] in
/-- The weights of Proposition 8.1 sum to one for each unit with [positive exposure
probability](hyp:hπ): [`∑_{z : f(z, θᵢ) = d} p_z/πᵢ(d) = 1`](goal), so the target is a weighted
average of unit `i`'s randomization potential outcomes over the assignments giving it exposure
`d` (Hudgens & Halloran's "individual average potential outcome"). -/
theorem sum_misspecWeight (D : FiniteDesign Ω) (f : Ω → Θ → Δ) (θ : ι → Θ) (i : ι) (d : Δ)
    (hπ : prop D f θ i d ≠ 0) :
    ∑ ω ∈ Finset.univ.filter (fun ω => expo f θ i ω = d), D.p ω / prop D f θ i d = 1 := by
  rw [← Finset.sum_div, div_eq_one_iff_eq hπ]
  unfold prop FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp

/-- **Aronow & Samii, corollary to Proposition 8.1.** Under [any randomization potential
outcomes](hyp:yr), [`E τ̂(d_k, d_l)`](goal) is `(1/N) ∑ᵢ [∑_{z : f = d_k} w_{i,z} yʳᵢ(z) −
∑_{z' : f = d_l} w_{i,z'} yʳᵢ(z')]`. -/
theorem E_htEffectObs (D : FiniteDesign Ω) (f : Ω → Θ → Δ) (θ : ι → Θ) (yr : ι → Ω → ℝ)
    (dk dl : Δ) :
    D.E (htEffectObs D f θ yr dk dl)
      = (1 / (Fintype.card ι : ℝ)) * ∑ i,
          (∑ ω ∈ Finset.univ.filter (fun ω => expo f θ i ω = dk),
              D.p ω / prop D f θ i dk * yr i ω
            - ∑ ω ∈ Finset.univ.filter (fun ω => expo f θ i ω = dl),
              D.p ω / prop D f θ i dl * yr i ω) := by
  unfold htEffectObs
  simp only [div_eq_mul_inv (htTotalObs D f θ yr dk _ - _)]
  rw [FiniteDesign.E_mul_const, FiniteDesign.E_sub, E_htTotalObs, E_htTotalObs,
    ← Finset.sum_sub_distrib]
  ring

end Obs

/-! ### Two exposure conditions as an exposure mapping -/

section Cond

variable {U : Type*} [Fintype U] [DecidableEq U] {Ω : Type*} [Fintype Ω]
  (a : Ω → U → Bool) (σ1 σ0 : U → (U → Bool) → Prop)
  [∀ i, DecidablePred (σ1 i)] [∀ i, DecidablePred (σ0 i)]

/-- The [exposure mapping](goal) induced by [the unit-level assignment](hyp:a) and [two exposure
conditions](hyp:σ1,σ0): `some true` on `σ¹ᵢ`, `some false` on `σ⁰ᵢ` (outside `σ¹ᵢ`) and `none`
otherwise. Units are their own traits (`θ = id`). -/
def condExpo : Ω → U → Option Bool := fun ω i =>
  if σ1 i (a ω) then some true else if σ0 i (a ω) then some false else none

omit [Fintype U] [DecidableEq U] [Fintype Ω] in
lemma expo_condExpo_true (i : U) (ω : Ω) :
    expo (condExpo a σ1 σ0) id i ω = some true ↔ σ1 i (a ω) := by
  unfold expo condExpo
  by_cases h1 : σ1 i (a ω) <;> by_cases h0 : σ0 i (a ω) <;> simp [h1, h0]

omit [Fintype U] [DecidableEq U] [Fintype Ω] in
lemma expo_condExpo_false (hdisj : ∀ i z, ¬ (σ1 i z ∧ σ0 i z)) (i : U) (ω : Ω) :
    expo (condExpo a σ1 σ0) id i ω = some false ↔ σ0 i (a ω) := by
  unfold expo condExpo
  by_cases h1 : σ1 i (a ω) <;> by_cases h0 : σ0 i (a ω) <;> simp [h1, h0]
  exact hdisj i _ ⟨h1, h0⟩

omit [Fintype U] [DecidableEq U] [Fintype Ω] in
lemma expoInd_condExpo_true (i : U) :
    expoInd (condExpo a σ1 σ0) id i (some true) = expInd a σ1 i := by
  funext ω
  unfold expoInd expInd FiniteDesign.ind
  simp only [expo_condExpo_true]

omit [Fintype U] [DecidableEq U] [Fintype Ω] in
lemma expoInd_condExpo_false (hdisj : ∀ i z, ¬ (σ1 i z ∧ σ0 i z)) (i : U) :
    expoInd (condExpo a σ1 σ0) id i (some false) = expInd a σ0 i := by
  funext ω
  unfold expoInd expInd FiniteDesign.ind
  simp only [expo_condExpo_false a σ1 σ0 hdisj]

omit [Fintype U] [DecidableEq U] in
/-- `πᵢ(some true) = Pr(Z ∈ σ¹ᵢ)`. -/
theorem prop_condExpo_true (D : FiniteDesign Ω) (i : U) :
    prop D (condExpo a σ1 σ0) id i (some true) = expProb D a σ1 i :=
  D.Pr_congr _ _ fun ω => expo_condExpo_true a σ1 σ0 i ω

omit [Fintype U] [DecidableEq U] in
/-- `πᵢ(some false) = Pr(Z ∈ σ⁰ᵢ)` for disjoint conditions. -/
theorem prop_condExpo_false (D : FiniteDesign Ω) (hdisj : ∀ i z, ¬ (σ1 i z ∧ σ0 i z)) (i : U) :
    prop D (condExpo a σ1 σ0) id i (some false) = expProb D a σ0 i :=
  D.Pr_congr _ _ fun ω => expo_condExpo_false a σ1 σ0 hdisj i ω

omit [Fintype U] [DecidableEq U] in
/-- `πᵢⱼ(some true) = Pr(Z ∈ σ¹ᵢ ∩ σ¹ⱼ)`. -/
theorem propPairSame_condExpo_true (D : FiniteDesign Ω) (i j : U) :
    propPairSame D (condExpo a σ1 σ0) id i j (some true) = jointProb D a σ1 σ1 i j := by
  unfold propPairSame
  rw [expoInd_condExpo_true, expoInd_condExpo_true]
  exact D.E_congr fun ω => expInd_mul_expInd a σ1 σ1 i j ω

omit [Fintype U] [DecidableEq U] in
/-- `πᵢⱼ(some false) = Pr(Z ∈ σ⁰ᵢ ∩ σ⁰ⱼ)` for disjoint conditions. -/
theorem propPairSame_condExpo_false (D : FiniteDesign Ω) (hdisj : ∀ i z, ¬ (σ1 i z ∧ σ0 i z))
    (i j : U) :
    propPairSame D (condExpo a σ1 σ0) id i j (some false) = jointProb D a σ0 σ0 i j := by
  unfold propPairSame
  rw [expoInd_condExpo_false a σ1 σ0 hdisj, expoInd_condExpo_false a σ1 σ0 hdisj]
  exact D.E_congr fun ω => expInd_mul_expInd a σ0 σ0 i j ω

omit [Fintype U] [DecidableEq U] in
/-- `πᵢⱼ(some true, some false) = Pr(Z ∈ σ¹ᵢ ∩ σ⁰ⱼ)` for disjoint conditions. -/
theorem propPairCross_condExpo (D : FiniteDesign Ω) (hdisj : ∀ i z, ¬ (σ1 i z ∧ σ0 i z))
    (i j : U) :
    propPairCross D (condExpo a σ1 σ0) id i j (some true) (some false)
      = jointProb D a σ1 σ0 i j := by
  unfold propPairCross
  rw [expoInd_condExpo_true, expoInd_condExpo_false a σ1 σ0 hdisj]
  exact D.E_congr fun ω => expInd_mul_expInd a σ1 σ0 i j ω

omit [DecidableEq U] in
/-- Ugander et al.'s `Ŷ¹` (`hatY` on `σ¹`) is Causalean's HT mean `μ̂(some true)` for [fixed
outcomes](hyp:y) ([the identity](goal)); so eq. (4) of Ugander et al. is A&S's Lemma 4.1. -/
theorem hatY_eq_htMean_true (D : FiniteDesign Ω) (y : U → ℝ) :
    hatY D a σ1 y = htMean D (fun i _ => y i) (condExpo a σ1 σ0) id (some true) := by
  funext ω
  unfold hatY htMean htTotal Yobs
  rw [one_div_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expoInd_condExpo_true, prop_condExpo_true]
  ring

omit [DecidableEq U] in
/-- The same for `Ŷ⁰` (`hatY` on `σ⁰`), for disjoint conditions. -/
theorem hatY_eq_htMean_false (D : FiniteDesign Ω) (hdisj : ∀ i z, ¬ (σ1 i z ∧ σ0 i z))
    (y : U → ℝ) :
    hatY D a σ0 y = htMean D (fun i _ => y i) (condExpo a σ1 σ0) id (some false) := by
  funext ω
  unfold hatY htMean htTotal Yobs
  rw [one_div_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expoInd_condExpo_false a σ1 σ0 hdisj, prop_condExpo_false a σ1 σ0 D hdisj]
  ring

omit [DecidableEq U] in
/-- **The exposure-condition estimator is A&S's contrast estimator.** For [disjoint exposure
conditions](hyp:hdisj) and [any potential outcomes](hyp:μ), [`htExp` is `τ̂(some true,
some false)` computed from the observed outcomes `Yᵢ = μᵢ(a(Z))`](goal). No specification
assumption is needed. -/
theorem htExp_eq_htEffectObs (D : FiniteDesign Ω) (hdisj : ∀ i z, ¬ (σ1 i z ∧ σ0 i z))
    (μ : U → (U → Bool) → ℝ) :
    htExp D a σ1 σ0 μ
      = htEffectObs D (condExpo a σ1 σ0) id (fun i ω => μ i (a ω)) (some true) (some false) := by
  funext ω
  unfold htExp htEffectObs htTotalObs
  rw [← Finset.sum_sub_distrib, one_div_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expoInd_condExpo_true, expoInd_condExpo_false a σ1 σ0 hdisj, prop_condExpo_true,
    prop_condExpo_false a σ1 σ0 D hdisj]
  ring

/-- The [exposure-indexed potential outcomes](goal) of [outcomes on full assignments](hyp:μ)
under the two-condition mapping: `yᵢ(some b) = μᵢ(b, …, b)`; `none` is never contrasted. -/
def specOutcome (μ : U → (U → Bool) → ℝ) : U → Option Bool → ℝ
  | i, some b => μ i (fun _ => b)
  | _, none => 0

omit [DecidableEq U] in
/-- Under [proper specification](hyp:hspec) of [disjoint conditions](hyp:hdisj), [`htExp` is
Causalean's `htEffect`](goal) for the outcomes `specOutcome μ`, so A&S's Lemma 4.1 and
Proposition 4.2 (Causalean's `E_htEffect`, `Var_htTotal`, `Cov_htTotal`) and the §5
variance estimators apply to Ugander et al.'s estimator directly. -/
theorem htExp_eq_htEffect (D : FiniteDesign Ω) (hdisj : ∀ i z, ¬ (σ1 i z ∧ σ0 i z))
    (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec σ1 σ0 μ) :
    htExp D a σ1 σ0 μ
      = htEffect D (specOutcome μ) (condExpo a σ1 σ0) id (some true) (some false) := by
  rw [htExp_eq_htEffectObs a σ1 σ0 D hdisj]
  refine htEffectObs_eq_htEffect D _ id _ _ _ _ (fun i ω h => ?_) (fun i ω h => ?_)
  · exact (hspec i (a ω)).1 ((expo_condExpo_true a σ1 σ0 i ω).mp h)
  · exact (hspec i (a ω)).2 ((expo_condExpo_false a σ1 σ0 hdisj i ω).mp h)

omit [DecidableEq U] in
/-- The global effect is A&S's `τ(some true, some false)` for `specOutcome`. -/
theorem gate_eq_tauTrue (μ : U → (U → Bool) → ℝ) :
    gate μ = tauTrue (specOutcome μ) (some true) (some false) := by
  unfold gate tauTrue muTrue specOutcome
  rw [← sub_div, ← Finset.sum_sub_distrib, one_div_mul_eq_div]

omit [DecidableEq U] in
/-- `E_htExp` recovered from Causalean's A&S Proposition 4.2 (`E_htEffect`) through the bridge:
under [proper specification](hyp:hspec) of [disjoint conditions](hyp:hdisj) with [nonzero
exposure probabilities](hyp:h1,h0), [`E τ̂` is the global effect](goal). -/
theorem E_htExp_of_AS (D : FiniteDesign Ω) (hdisj : ∀ i z, ¬ (σ1 i z ∧ σ0 i z))
    (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec σ1 σ0 μ)
    (h1 : ∀ i, expProb D a σ1 i ≠ 0) (h0 : ∀ i, expProb D a σ0 i ≠ 0) :
    D.E (htExp D a σ1 σ0 μ) = gate μ := by
  rw [htExp_eq_htEffect a σ1 σ0 D hdisj μ hspec, gate_eq_tauTrue]
  exact E_htEffect D _ _ id _ _
    (fun i => by rw [prop_condExpo_true]; exact h1 i)
    (fun i => by rw [prop_condExpo_false a σ1 σ0 D hdisj]; exact h0 i)

end Cond

/-- Threshold exposure to treatment and to control are disjoint (the unit's own assignment
differs). -/
theorem threshExp_disjoint {U : Type*} [DecidableEq U] (G : Graph U) (t t' : U → ℝ) (i : U)
    (z : U → Bool) : ¬ (threshExp G t true i z ∧ threshExp G t' false i z) := by
  rintro ⟨h1, h0⟩
  have := h1.1.symm.trans h0.1
  exact Bool.noConfusion this

/-- Full neighborhood exposure to treatment and to control are disjoint. -/
theorem fullExp_disjoint {U : Type*} [DecidableEq U] (G : Graph U) (i : U) (z : U → Bool) :
    ¬ (fullExp G true i z ∧ fullExp G false i z) := by
  rintro ⟨h1, h0⟩
  have := (h1 i (G.mem_cnbhd_self i)).symm.trans (h0 i (G.mem_cnbhd_self i))
  exact Bool.noConfusion this

/-! ### Leung's neighborhood exposure -/

section Leung

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- Leung's [neighborhood exposure mapping](goal) on cluster assignments, for [the clusters each
unit watches](hyp:Γ): `some true` if every watched cluster is treated, `some false` if every one
is in control (and not all treated), `none` otherwise. -/
def leungExpo (Γ : U → Finset C) : (C → Bool) → U → Option Bool := fun z i =>
  if ∀ c ∈ Γ i, z c = true then some true
  else if ∀ c ∈ Γ i, z c = false then some false else none

omit [Fintype U] [DecidableEq U] in
lemma T1_eq_expoInd_leung (Γ : U → Finset C) (i : U) (z : C → Bool) :
    T1 (Γ i) z = expoInd (leungExpo Γ) id i (some true) z := by
  unfold expoInd FiniteDesign.ind expo leungExpo
  rcases T1_eq_one_or_zero (Γ i) z with ⟨h1, h⟩ | h0
  · rw [h1]; simp only [id, if_pos h]; simp
  · rw [h0]
    have : ¬ ∀ c ∈ Γ i, z c = true := fun h => by
      rw [T1, Finset.prod_eq_one fun c hc => by simp [h c hc]] at h0; exact one_ne_zero h0
    simp only [id, this, if_false]
    split_ifs <;> simp_all

omit [Fintype U] [DecidableEq U] in
lemma T0_eq_expoInd_leung (Γ : U → Finset C) (i : U) (hΓ : (Γ i).Nonempty) (z : C → Bool) :
    T0 (Γ i) z = expoInd (leungExpo Γ) id i (some false) z := by
  unfold expoInd FiniteDesign.ind expo leungExpo
  obtain ⟨c0, hc0⟩ := hΓ
  rcases T0_eq_one_or_zero (Γ i) z with ⟨h1, h⟩ | h0
  · rw [h1]
    have : ¬ ∀ c ∈ Γ i, z c = true := fun h' => by
      have := (h' c0 hc0).symm.trans (h c0 hc0); exact Bool.noConfusion this
    simp only [id, if_neg this, if_pos h]; simp
  · rw [h0]
    have : ¬ ∀ c ∈ Γ i, z c = false := fun h => by
      rw [T0, Finset.prod_eq_one fun c hc => by simp [h c hc]] at h0; exact one_ne_zero h0
    simp only [id, this, if_false]
    split_ifs <;> simp_all

omit [DecidableEq U] in
/-- **Leung's estimator is an instance of Aronow & Samii's.** If [every unit watches at least
one cluster](hyp:hΓ) and [`p ∈ [0, 1]`](hyp:hp0,hp1), then [`expHat` is the A&S contrast
`τ̂(some true, some false)` for the mapping `leungExpo Γ` under the cluster design, computed
from the observed outcomes `μᵢ(lift clus z)`](goal). (If `Γ i = ∅` the unit is exposed to both
conditions at once, which no exposure mapping allows; `expHat` then gives it weight `0`.) -/
theorem expHat_eq_htEffectObs (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (clus : U → C)
    (Γ : U → Finset C) (hΓ : ∀ i, (Γ i).Nonempty) (μ : U → (U → Bool) → ℝ) :
    expHat p clus Γ μ
      = htEffectObs (design (C := C) p hp0 hp1) (leungExpo Γ) id
          (fun i z => μ i (lift clus z)) (some true) (some false) := by
  funext z
  unfold expHat htEffectObs htTotalObs
  rw [← Finset.sum_sub_distrib, one_div_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hπ1 : prop (design (C := C) p hp0 hp1) (leungExpo Γ) id i (some true) = p ^ (Γ i).card := by
    rw [← E_T1 p hp0 hp1 (Γ i)]
    show (design (C := C) p hp0 hp1).E (expoInd (leungExpo Γ) id i (some true)) = _
    exact (design (C := C) p hp0 hp1).E_congr fun z => (T1_eq_expoInd_leung Γ i z).symm
  have hπ0 : prop (design (C := C) p hp0 hp1) (leungExpo Γ) id i (some false)
      = (1 - p) ^ (Γ i).card := by
    rw [← E_T0 p hp0 hp1 (Γ i)]
    show (design (C := C) p hp0 hp1).E (expoInd (leungExpo Γ) id i (some false)) = _
    exact (design (C := C) p hp0 hp1).E_congr fun z => (T0_eq_expoInd_leung Γ i (hΓ i) z).symm
  rw [hπ1, hπ0, T1_eq_expoInd_leung Γ i z, T0_eq_expoInd_leung Γ i (hΓ i) z]
  ring

end Leung

end ExperimentLib
