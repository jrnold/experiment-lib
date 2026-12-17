/-
Non-vacuity witnesses for the estimated-propensity results of Zigler & Papadogeorgou
(arXiv:1807.08660v1, §5.2, l. 321): `EstimatedPropensity.lean` and `EstimatedSaturated.lean`.

Clusters have one power plant (`N = Fin 1`) and one or two zip codes (size class `s : Bool`, the
`Asym.U` sizes), every zip code is affected by the plant and the plant is its key unit. The size
class and the cluster type `ω : Bool` are fair coins; the type is the covariate and sets the
outcomes (`Y = 2` or `1`).

* `Wit`: the plant is treated with probability `1/3` whatever the covariate, so the
  intercept-only model is correctly specified at `β₀ = logit(1/3)` (`pbar_eq`, `spec`).
  Assumptions 1–2 hold (`assumptions`), the coordinates of the infinite product measure are an
  iid sample (`S`), and eq. (16) with the estimated propensity is consistent and asymptotically
  normal around the super-population estimand (`consistent`, `asymp_normal`), with a variance
  strictly below the known-propensity one: `Ḡ = −1` (`Gj_eq`) and the gap is `9/2` (`var_lt`).
* `SatWit`: the propensity depends on the covariate, Bernoulli(1/3) or Bernoulli(2/3) as in
  `Asym.Super`, and the saturated model is used. Ignorability holds (`hI`), both treatments are
  possible at every covariate value (`hprop`), and eq. (16) with the estimated propensity is
  consistent and asymptotically normal with a variance at most the known-propensity one
  (`consistent`, `asymp_normal`).
-/module

public import ExperimentLib.Papers.ZiglerPapadogeorgou.EstimatedSaturated
public import ExperimentLib.Papers.ZiglerPapadogeorgou.WitnessAsym

@[expose] public section

open scoped BigOperators Topology
open Finset Filter MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased Causalean.Stat

namespace ExperimentLib
namespace ZP
namespace Estimated
namespace Wit

/-- One interventional unit per cluster. -/
abbrev N1 : Bool → Type := fun _ => Fin 1

/-- The cluster observations. -/
abbrev Ob := ZObs (fun _ : Bool => Bool) N1

/-- The plant is the key unit of every zip code. -/
def key (s : Bool) : (j : Asym.U s) → ↥(Sfull (N := N1) (M := Asym.U) s j) :=
  fun _ => ⟨0, mem_univ _⟩

/-- §6's Bernoulli(1/2) allocation (trivial with one plant). -/
noncomputable def π (s : Bool) : Alloc (Sfull (N := N1) (M := Asym.U) s) := bernAlloc (1 / 2)

/-- Outcomes: `2` in clusters of type `true`, `1` otherwise. -/
def Y (s : Bool) : Bool → (j : Asym.U s) → PSIM.Loc (Sfull (N := N1) (M := Asym.U) s) j → ℝ :=
  fun ω _ _ => if ω then 2 else 1

/-- The treatment law: the plant is treated with probability `1/3`. -/
noncomputable def tz : FiniteDesign (Fin 1 → Bool) where
  p z := if z 0 then 1 / 3 else 2 / 3
  p_nonneg z := by split_ifs <;> norm_num
  p_sum := by rw [Sat.sum_fin1]; norm_num

/-- The size class: a fair coin. -/
noncomputable def w : FiniteDesign Bool := coinDesign (1 / 2) (by norm_num) (by norm_num)

/-- The joint law of type and treatment in each size class. -/
noncomputable def P (_s : Bool) : FiniteDesign (Bool × (Fin 1 → Bool)) :=
  jointOf id Obs.μ (fun _ => tz)

/-- The law of one cluster observation. -/
noncomputable def law : FiniteDesign Ob := mixLaw w P

lemma pC_ne (s x : Bool) : pC (P s) id x ≠ 0 := by
  unfold P
  rw [pC_jointOf]
  cases x <;> norm_num [Obs.μ, coinDesign]

/-- **Assumptions 1–2 hold** in both size classes. -/
theorem assumptions (s : Bool) : Ignorable (P s) id ∧ Positivity (P s) id :=
  ⟨jointOf_ignorable Obs.μ (fun _ => tz),
    jointOf_positivity Obs.μ (fun _ => tz) fun _ z => by
      unfold tz; dsimp only; split_ifs <;> norm_num⟩

/-- [The treated fraction is `1/3`](goal). -/
theorem pbar_eq : pbar ztr law = 1 / 3 := by
  have h : ∀ s, (P s).E (fun q => treated ztr (⟨s, q⟩ : Ob)) = 1 / 3 := fun s => by
    unfold FiniteDesign.E
    rw [Fintype.sum_prod_type]
    have : ∀ x : Bool, ∑ z : Fin 1 → Bool, (P s).p (x, z) * treated ztr (⟨s, (x, z)⟩ : Ob)
        = Obs.μ.p x * (1 / 3) := fun x => by
      rw [Sat.sum_fin1]; simp [P, jointOf, tz, treated, ztr]
    rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.sum_mul, Obs.μ.p_sum, one_mul]
  unfold pbar law
  rw [E_mixLaw]
  simp only [h, ← Finset.sum_mul, w.p_sum, one_mul]

/-- **The model is correctly specified at `β₀`**: [the true propensity is `e_{β₀}`](goal). -/
theorem spec (o : Ob) :
    knownProp (fun _ => id) P o.1 o.2.1 o.2.2
      = eModel (C := fun _ : Bool => Bool) (β₀ ztr law) o.1 o.2.1 o.2.2 := by
  have hs : sig (β₀ ztr law) = 1 / 3 := by
    unfold β₀; rw [sig_logit (by rw [pbar_eq]; norm_num) (by rw [pbar_eq]; norm_num), pbar_eq]
  unfold knownProp
  rw [show P o.1 = jointOf id Obs.μ (fun _ => tz) from rfl,
    prop_jointOf Obs.μ (fun _ => tz) _ _ (pC_ne o.1 _)]
  unfold eModel tz
  dsimp only
  rw [hs]
  split_ifs <;> norm_num

/-- The infinite product of the cluster law. -/
noncomputable abbrev μ : Measure (ℕ → Ob) := Measure.infinitePi fun _ => law.toMeasure

/-- [The coordinates of the product measure are an iid sample of clusters](goal). -/
noncomputable def S : IIDSample (ℕ → Ob) Ob μ law.toMeasure where
  Z k ω := ω k
  meas k := measurable_pi_apply k
  indep := iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  identDist k := ⟨(measurable_pi_apply 0).aemeasurable, (measurable_pi_apply k).aemeasurable, by
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  law := Measure.infinitePi_map_eval (fun _ => law.toMeasure) 0

lemma hp0 : 0 < pbar ztr law := by rw [pbar_eq]; norm_num

lemma hp1 : pbar ztr law < 1 := by rw [pbar_eq]; norm_num

/-- **Eq. (16) with the estimated propensity is consistent here** for the super-population
estimand with `a = 1`. -/
theorem consistent :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < |p1 (θhat ztr (znum (fun _ => id) π key Y true) S n ω)
      - law.E (clusterTarget π key Y true)|}) atTop (𝓝 0) :=
  estimated_consistent (fun _ => id) π key Y true w P S hp0 hp1
    (fun s _ => (assumptions s).1) (fun s _ => (assumptions s).2) (fun o _ => spec o)

lemma gAt1 (α : ℝ) (s : Bool) (j : Asym.U s)
    (v : PSIM.Loc (Sfull (N := N1) (M := Asym.U) s) j) :
    gAt (bernAlloc α) true j ⟨0, Finset.mem_univ _⟩ v
      = if v ⟨0, Finset.mem_univ _⟩ then 1 else 0 := by
  unfold gAt bernAlloc
  have : ∀ t : Oth (Sfull (N := N1) (M := Asym.U) s) j ⟨0, Finset.mem_univ _⟩ → Bool,
      ∏ k, PSIM.cb α (t k) = 1 := fun t => by
    apply Finset.prod_eq_one
    intro k _
    exact absurd (Subtype.ext (Subsingleton.elim _ _)) k.2
  simp [this]

/-- [The numerator of eq. (15) here](goal): `A · Y(1)`, with `Y(1) = 2` or `1` by type. -/
lemma znum_eq (o : Ob) :
    znum (fun _ => id) π key Y true o = if o.2.2 0 then (if o.2.1 then 2 else 1) else 0 := by
  obtain ⟨s, x, z⟩ := o
  unfold znum clusterIPW
  simp only [gKey, π, key, Y, gAt1]
  have : ((s.toNat : ℝ) + 1) ≠ 0 := by positivity
  by_cases hz : z 0 <;> cases x <;> simp [PSIM.res, hz, this]

/-- [The sensitivity of eq. (15) to the propensity parameter is `Ḡ = −1`](goal). -/
lemma Gj_eq : Gj ztr (znum (fun _ => id) π key Y true) law = -1 := by
  unfold Gj g'
  rw [β₀, exp_neg_logit hp0 hp1, exp_logit hp0 hp1, pbar_eq]
  unfold law
  rw [E_mixLaw]
  have hz : ∀ s x z, znum (fun _ => id) π key Y true (⟨s, (x, z)⟩ : Ob)
      = if z 0 then (if x then 2 else 1) else 0 := fun s x z => znum_eq ⟨s, (x, z)⟩
  simp [FiniteDesign.E, P, jointOf, Fintype.sum_prod_type, Sat.sum_fin1, Obs.μ, coinDesign, tz, w,
    hz, treated, ztr]
  norm_num

/-- [The estimated-propensity variance is the known one minus `9/2`](goal). -/
lemma var_lt : law.E (fun o => (gβ ztr (znum (fun _ => id) π key Y true) (β₀ ztr law) o
      - τ₀ ztr (znum (fun _ => id) π key Y true) law
      + Gj ztr (znum (fun _ => id) π key Y true) law / (1 - pbar ztr law)
        * sc ztr (β₀ ztr law) o) ^ 2)
    < law.Var (gβ ztr (znum (fun _ => id) π key Y true) (β₀ ztr law)) := by
  rw [logit_variance_reduction (znum (fun _ => id) π key Y true) hp0 hp1, Gj_eq, pbar_eq]
  norm_num

/-- **Eq. (16) with the estimated propensity is asymptotically normal here**, [with a limiting
variance strictly below the known-propensity variance](goal): by `Ḡ²/(p̄(1 − p̄)) = 9/2`. -/
theorem asymp_normal : ∃ σ2 : ℝ,
    σ2 < law.Var (gβ ztr (znum (fun _ => id) π key Y true) (β₀ ztr law)) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (p1 (θhat ztr (znum (fun _ => id) π key Y true) S n ω)
        - law.E (clusterTarget π key Y true))) atTop id (fun _ => μ)
      (gaussianReal 0 σ2.toNNReal) :=
  ⟨_, var_lt,
    estimated_asymp_normal (fun _ => id) π key Y true w P S hp0 hp1
      (fun s _ => (assumptions s).1) (fun s _ => (assumptions s).2) (fun o _ => spec o)⟩

end Wit

/-! ### The saturated model with a covariate-dependent propensity -/

namespace SatWit

open Sat Wit

/-- A Bernoulli(`q`) treatment of the plant. -/
noncomputable def tzq (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : FiniteDesign (Fin 1 → Bool) where
  p z := if z 0 then q else 1 - q
  p_nonneg z := by split_ifs <;> linarith
  p_sum := by rw [sum_fin1]; simp

/-- The propensity depends on the covariate, as in `Asym.Super`: Bernoulli(1/3) for type `true`,
Bernoulli(2/3) for type `false`. -/
noncomputable def kern (x : Bool) : FiniteDesign (Fin 1 → Bool) :=
  if x then tzq (1 / 3) (by norm_num) (by norm_num) else tzq (2 / 3) (by norm_num) (by norm_num)

/-- The joint law of type and treatment in each size class. -/
noncomputable def P (_s : Bool) : FiniteDesign (Bool × (Fin 1 → Bool)) := jointOf id Obs.μ kern

/-- The law of one cluster observation. -/
noncomputable def law : FiniteDesign Ob := mixLaw w P

lemma hw (s : Bool) : 0 < w.p s := by cases s <;> norm_num [w, coinDesign]

/-- [Both treatments are possible at every covariate value](goal), with probabilities depending
on the covariate. -/
lemma hprop (s x : Bool) : 0 < pCZ (P s) id x (fun _ => true)
    ∧ pCZ (P s) id x (fun _ => true) < pC (P s) id x := by
  unfold P
  rw [pCZ_jointOf, pC_jointOf]
  cases x <;> norm_num [Obs.μ, coinDesign, kern, tzq, Fintype.sum_bool]

lemma hI (s : Bool) : Ignorable (P s) id := jointOf_ignorable Obs.μ kern

/-- The infinite product of the cluster law. -/
noncomputable abbrev μ : Measure (ℕ → Ob) := Measure.infinitePi fun _ => law.toMeasure

/-- [The coordinates of the product measure are an iid sample of clusters](goal). -/
noncomputable def S : IIDSample (ℕ → Ob) Ob μ law.toMeasure where
  Z k ω := ω k
  meas k := measurable_pi_apply k
  indep := iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  identDist k := ⟨(measurable_pi_apply 0).aemeasurable, (measurable_pi_apply k).aemeasurable, by
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  law := Measure.infinitePi_map_eval (fun _ => law.toMeasure) 0

/-- **Eq. (16) with the estimated saturated propensity is consistent here**, [for the
super-population estimand](goal), with a propensity that depends on the covariate. -/
theorem consistent :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < |bt (θhatS ztr (znum (fun _ => id) π key Y true)
      (zcell (fun _ => id)) S n ω) - law.E (clusterTarget π key Y true)|}) atTop (𝓝 0) :=
  sat_estimated_consistent π key Y true hw hprop S hI

/-- **Eq. (16) with the estimated saturated propensity is asymptotically normal here**, [with a
limiting variance at most the known-propensity variance](goal). -/
theorem asymp_normal : ∃ σ2 : ℝ,
    σ2 ≤ law.Var (g0 ztr (znum (fun _ => id) π key Y true) (zcell (fun _ => id)) law) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (bt (θhatS ztr (znum (fun _ => id) π key Y true)
        (zcell (fun _ => id)) S n ω) - law.E (clusterTarget π key Y true))) atTop id
      (fun _ => μ) (gaussianReal 0 σ2.toNNReal) :=
  ⟨_, sat_estimated_variance_le π key Y true hw hprop,
    sat_estimated_asymp_normal π key Y true hw hprop S hI⟩

end SatWit
end Estimated
end ZP
end ExperimentLib
