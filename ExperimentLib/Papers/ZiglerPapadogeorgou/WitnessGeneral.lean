/-
Non-vacuity witness for the general-covariate asymptotics of Zigler & Papadogeorgou
(arXiv:1807.08660v1, §5.2, l. 321): `SuperpopulationGeneral.lean`.

Clusters have one or two power plants and zip codes (the `Asym.U` sizes, a fair coin). The
covariate `x` is uniform on `[0, 1]`, so no covariate value has positive mass, and each plant is
treated with probability `(1 + x)/3`, independently given `x`. The propensity of a treatment
vector is at least `1/9`. The clusters are the coordinates of an infinite product measure.
-/
module

public import ExperimentLib.Papers.ZiglerPapadogeorgou.SuperpopulationGeneral
public import ExperimentLib.Papers.ZiglerPapadogeorgou.WitnessAsym
public import Mathlib.MeasureTheory.Constructions.UnitInterval

@[expose] public section

open scoped BigOperators Topology ENNReal unitInterval
open Finset Filter MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace ZP
namespace GeneralSuper
namespace Wit

open Asym (U key π π_pos π_le_one)
open PSIM (cb)

/-- [Each plant's treatment probability](goal) `(1 + x)/3` at covariate value `x`. -/
noncomputable def p (x : I) : ℝ := (1 + (x : ℝ)) / 3

lemma p_mem (x : I) : 1 / 3 ≤ p x ∧ p x ≤ 2 / 3 := by
  unfold p
  constructor <;> linarith [x.2.1, x.2.2]

/-- The [propensity of a treatment vector](goal): plants are independent given `x`. -/
noncomputable def e (s : Bool) (x : I) (z : U s → Bool) : ℝ := ∏ i, cb (p x) (z i)

/-- The [type law](goal) of each size class: half of the uniform law on `[0, 1]`. -/
noncomputable def R (_ : Bool) : Measure I := (2⁻¹ : ℝ≥0∞) • volume

/-- The [law of a cluster](goal). -/
noncomputable def law : Measure (GObs (fun _ : Bool => I) U) :=
  genLaw R (fun _ => id) e

lemma floor (s : Bool) (x : I) (z : U s → Bool) : 1 / 9 ≤ e s x z := by
  have h : ∀ i, 1 / 3 ≤ cb (p x) (z i) := fun i => by
    cases z i <;> simp only [cb] <;> norm_num <;> linarith [(p_mem x).1, (p_mem x).2]
  calc (1 / 9 : ℝ) ≤ ∏ _i : U s, (1 / 3 : ℝ) := by cases s <;> norm_num
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => h i

lemma measurable_e (s : Bool) (z : U s → Bool) : Measurable fun x : I => e s x z := by
  have hp : Measurable p := by unfold p; fun_prop
  unfold e
  refine Finset.measurable_prod _ fun i _ => ?_
  cases z i
  · have : Measurable fun x => 1 - p x := measurable_const.sub hp
    simpa [cb] using this
  · simpa [cb] using hp

lemma sum_e (s : Bool) (x : I) : ∑ z, e s x z = 1 := sum_prod_cb (p x)

instance : IsProbabilityMeasure law :=
  isProbabilityMeasure_genLaw (c := fun _ : Bool => (id : I → I))
    (by simp [R, tsum_fintype, ENNReal.mul_inv_cancel]) measurable_e
    (fun s x z => le_trans (by norm_num) (floor s x z)) sum_e

/-- [No covariate value has positive mass](goal), so no law on finitely many types gives this
one. -/
lemma R_singleton (s : Bool) (x : I) : R s {x} = 0 := by simp [R]

/-- The [iid sample](goal): coordinates of the infinite product of the cluster law. -/
noncomputable abbrev μ : Measure (ℕ → GObs (fun _ : Bool => I) U) :=
  Measure.infinitePi fun _ => law

/-- The `k`-th cluster. -/
def X (k : ℕ) (ω : ℕ → GObs (fun _ : Bool => I) U) : GObs (fun _ : Bool => I) U := ω k

/-- [The clusters are iid, with ignorability and the known propensity](goal). -/
theorem iid : iIndepFun X μ ∧ (∀ k, IdentDistrib (X k) (X 0) μ μ) ∧
    KnownPropensity (μ.map (X 0)) R (fun _ => id) e := by
  have hmap : ∀ k, μ.map (X k) = law := fun k => Measure.infinitePi_map_eval (fun _ => law) k
  refine ⟨iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id), fun k => ?_, ?_⟩
  · exact ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [hmap, hmap]⟩
  · rw [hmap 0]
    exact genLaw_knownPropensity R _ e

lemma abs_π_le (s : Bool) (j : U s) (i) (b : Bool) (t) : |π s j i b t| ≤ 1 := by
  rw [abs_of_pos (π_pos s j i b t)]
  exact π_le_one s j i b t

variable (Y : ∀ s, I → (j : U s) → PSIM.Loc (Sfull (N := U) (M := U) s) j → ℝ)
  (hY : ∀ s ω j v, |Y s ω j v| ≤ 1) (hYm : ∀ s j v, Measurable fun ω => Y s ω j v)
include hY hYm

/-- **Eq. (16) is consistent here**, for [measurable outcomes bounded by one](hyp:hY,hYm). -/
theorem consistent (a : Bool) :
    ∀ᵐ ω ∂μ, Tendsto (fun K => sampleMean (gIPW (fun _ => id) e π key Y a) X K ω) atTop
      (𝓝 (∫ ω, gTarget π key Y a (X 0 ω) ∂μ)) :=
  GeneralSuper.consistent π key Y zero_le_one (by norm_num) floor abs_π_le hY measurable_e hYm
    sum_e a X iid.1 iid.2.1 iid.2.2

/-- **Eq. (16) is `√K`-asymptotically normal here**, for [measurable outcomes bounded by
one](hyp:hY,hYm). -/
theorem asymp_normal (a : Bool) :
    TendstoInDistribution (fun (K : ℕ) ω => Real.sqrt K *
        (sampleMean (gIPW (fun _ => id) e π key Y a) X K ω
          - ∫ ω, gTarget π key Y a (X 0 ω) ∂μ)) atTop id
      (fun _ => μ) (gaussianReal 0
        (Var[fun ω => gIPW (fun _ => id) e π key Y a (X 0 ω); μ]).toNNReal) :=
  GeneralSuper.asymp_normal π key Y zero_le_one (by norm_num) floor abs_π_le hY measurable_e hYm
    sum_e a X iid.1 iid.2.1 iid.2.2 HasLaw.id

/-- **The direct-effect estimator (13) is `√K`-asymptotically normal here.** -/
theorem DE_asymp_normal :
    TendstoInDistribution (fun (K : ℕ) ω => Real.sqrt K *
        ((sampleMean (gIPW (fun _ => id) e π key Y true) X K ω
            - sampleMean (gIPW (fun _ => id) e π key Y false) X K ω)
          - (∫ ω, gTarget π key Y true (X 0 ω) ∂μ - ∫ ω, gTarget π key Y false (X 0 ω) ∂μ)))
      atTop id (fun _ => μ) (gaussianReal 0
        (Var[fun ω => gIPW (fun _ => id) e π key Y true (X 0 ω)
          - gIPW (fun _ => id) e π key Y false (X 0 ω); μ]).toNNReal) :=
  GeneralSuper.contrast_asymp_normal π key Y zero_le_one (by norm_num) floor abs_π_le hY
    measurable_e hYm sum_e true false π abs_π_le X iid.1 iid.2.1 iid.2.2 HasLaw.id

end Wit
end GeneralSuper
end ZP
end ExperimentLib
