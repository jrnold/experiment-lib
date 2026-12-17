module

public import ExperimentLib.Statistics.DesignBased.Designs
public import ExperimentLib.Core.Model.DirectIndirectBernoulli
public import ExperimentLib.Core.Exposure.ExposureHajek

/-!
# Anonymous interference under Bernoulli assignment: the setting

Anonymous interference: unit `i`'s outcome is `Yᵢ = fᵢ(Wᵢ, Rᵢ)`, a function of its own treatment
and of an exposure share `Rᵢ`, here the treated share of its neighbors in a graph
(`share`, with denominator `dᵢ = max 1 |N i|`). Treatment is Bernoulli(`π`) (`bern`). This is the
setting of [liwager2022] and [parkwager2026].

## Main definitions

* `bern`: Bernoulli(`π`) assignment, the library's `bernUniform`.
* `share`: the treated share `Rᵢ` of a unit's neighbors.
* `anonOutcome`: the potential outcomes `fᵢ(zᵢ, Rᵢ(z))`.
* `htPW`, `hajekPW`: the Horvitz–Thompson and Hájek estimators of the average direct effect.
* `adePW`: the average direct effect `τ̄ = (1/n) ∑ᵢ E[fᵢ(1, Rᵢ) − fᵢ(0, Rᵢ)]`.
* `OwnFree`: the exposure share ignores the unit's own treatment.

## Main results

* `htPW_eq`: the Horvitz–Thompson estimator in the displayed form
  `(1/n) ∑ᵢ (Wᵢ/π − (1 − Wᵢ)/(1 − π)) fᵢ(Wᵢ, Rᵢ)`.
* `hajekPW_eq_hajekMeanObs`: the Hájek estimator is the difference of the library's Hájek means.
* `adePW_eq_ade`: `τ̄` is Hu, Li and Wager's average direct effect whenever the share ignores the
  unit's own treatment.
* `htPW_unbiased`: the Horvitz–Thompson estimator is exactly unbiased on a simple graph.

## Implementation notes

Moved from `Papers/ParkWager/Setting.lean` (JRN-755) so that the Li and Wager formalization can
use it without importing another paper's folder. The `PW` suffixes are the original names.

## References

* [liwager2022]
* [parkwager2026]
-/

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Statistics.DesignBased.AnonymousInterference

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Anonymous interference, the estimators and the estimand -/

/-- [Bernoulli assignment](goal) on [the units](hyp:U): each unit is treated independently with
[the same probability](hyp:π). -/
noncomputable abbrev bern (U : Type*) [Fintype U] [DecidableEq U] (π : ℝ) (hπ0 : 0 ≤ π)
    (hπ1 : π ≤ 1) : FiniteDesign (U → Bool) :=
  Statistics.DesignBased.bernUniform U π hπ0 hπ1

/-- For [a graph](hyp:G), [an assignment](hyp:z) and [a unit](hyp:i), the [share of treated
neighbors](goal) `Rᵢ = ∑_{j ∼ i} Wⱼ / dᵢ`, with `dᵢ = max 1 deg i`. -/
noncomputable def share (G : Graph U) (z : U → Bool) (i : U) : ℝ :=
  (∑ j ∈ G.N i, treatInd j z) / G.degC i

/-- [Anonymous-interference potential outcomes](goal) `Yᵢ(z) = fᵢ(zᵢ, Rᵢ(z))` for [an exposure
share](hyp:R) and [outcome functions](hyp:f). -/
def anonOutcome (R : (U → Bool) → U → ℝ) (f : U → Bool → ℝ → ℝ) : U → (U → Bool) → ℝ :=
  fun i z => f i (z i) (R z i)

/-- The [Horvitz–Thompson estimator](goal) of the average direct effect with [treatment
probability](hyp:π), [exposure share](hyp:R) and [outcome functions](hyp:f): Causalean's `htEst`
at constant `π`. -/
noncomputable def htPW (π : ℝ) (R : (U → Bool) → U → ℝ) (f : U → Bool → ℝ → ℝ)
    (z : U → Bool) : ℝ :=
  Causalean.Experimentation.UnknownInterference.htEst (fun _ => π) (anonOutcome R f) z

/-- The [Hájek estimator](goal) `∑ Wᵢ Yᵢ / ∑ Wᵢ − ∑ (1 − Wᵢ) Yᵢ / ∑ (1 − Wᵢ)` for [an exposure
share](hyp:R) and [outcome functions](hyp:f) (an empty arm contributes `0`). -/
noncomputable def hajekPW (R : (U → Bool) → U → ℝ) (f : U → Bool → ℝ → ℝ) (z : U → Bool) : ℝ :=
  (∑ i, treatInd i z * anonOutcome R f i z) / (∑ i, treatInd i z)
    - (∑ i, (1 - treatInd i z) * anonOutcome R f i z) / (∑ i, (1 - treatInd i z))

/-- Under [Bernoulli assignment with probability `π ∈ (0, 1)`](hyp:π,hπ0,hπ1), [`hajekPW` is
the difference of the library's Hájek means of the observed outcomes](goal) for the
own-treatment exposure: the equal inclusion probabilities cancel. -/
theorem hajekPW_eq_hajekMeanObs (R : (U → Bool) → U → ℝ) (f : U → Bool → ℝ → ℝ) (π : ℝ)
    (hπ0 : 0 < π) (hπ1 : π < 1) (z : U → Bool) :
    hajekPW R f z =
      hajekMeanObs (bern U π hπ0.le hπ1.le) (fun z i => z i) id (anonOutcome R f) true z -
        hajekMeanObs (bern U π hπ0.le hπ1.le) (fun z i => z i) id (anonOutcome R f) false z := by
  have h1 : ∀ i (w : U → Bool), expoInd (fun z i => z i) id i true w = treatInd i w :=
    fun i w => by
      simp only [expoInd, expo, FiniteDesign.ind, treatInd, id]
      split_ifs <;> simp_all
  have h0 : ∀ i (w : U → Bool), expoInd (fun z i => z i) id i false w = 1 - treatInd i w :=
    fun i w => by
      simp only [expoInd, expo, FiniteDesign.ind, treatInd, id]
      split_ifs <;> simp_all
  have hT : ∀ i, prop (bern U π hπ0.le hπ1.le) (fun z i => z i) id i true = π := fun i =>
    (Statistics.DesignBased.bernUniform_E_eval (U := U) π hπ0.le hπ1.le i
      (fun c => if c = true then (1 : ℝ) else 0)).trans (by norm_num)
  have hF : ∀ i, prop (bern U π hπ0.le hπ1.le) (fun z i => z i) id i false = 1 - π := fun i =>
    (Statistics.DesignBased.bernUniform_E_eval (U := U) π hπ0.le hπ1.le i
      (fun c => if c = false then (1 : ℝ) else 0)).trans (by norm_num)
  rw [hajekMeanObs_eq_of_prop_eq _ _ _ _ _ hπ0.ne' hT,
    hajekMeanObs_eq_of_prop_eq _ _ _ _ _ (sub_ne_zero.mpr hπ1.ne') hF]
  simp only [h1, h0, hajekPW]

/-- The [average direct effect](goal) `τ̄ = (1/n) ∑ᵢ E[fᵢ(1, Rᵢ) − fᵢ(0, Rᵢ)]` under [a
design](hyp:D), [an exposure share](hyp:R) and [outcome functions](hyp:f). -/
noncomputable def adePW (D : FiniteDesign (U → Bool)) (R : (U → Bool) → U → ℝ)
    (f : U → Bool → ℝ → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, D.E (fun z => f i true (R z i) - f i false (R z i))

omit [DecidableEq U] in
/-- The paper's display of the HT estimator,
`(1/n) ∑ᵢ (Wᵢ/π − (1 − Wᵢ)/(1 − π)) fᵢ(Wᵢ, Rᵢ)`. -/
theorem htPW_eq (π : ℝ) (R : (U → Bool) → U → ℝ) (f : U → Bool → ℝ → ℝ) (z : U → Bool) :
    htPW π R f z = (1 / (Fintype.card U : ℝ)) *
      ∑ i, (treatInd i z / π - (1 - treatInd i z) / (1 - π)) * f i (z i) (R z i) := by
  unfold htPW Causalean.Experimentation.UnknownInterference.htEst
    Causalean.Experimentation.UnknownInterference.htSummand anonOutcome
  rw [div_eq_inv_mul, one_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold treatInd
  cases z i <;> simp <;> ring

/-- [The exposure share ignores each unit's own treatment](goal): `Rᵢ(z)` does not change when
`zᵢ` does. -/
def OwnFree (R : (U → Bool) → U → ℝ) : Prop :=
  ∀ z i b, R (Function.update z i b) i = R z i

omit [Fintype U] in
/-- On a simple graph (no self-loops) the treated share ignores the unit's own treatment. -/
theorem share_ownFree (G : Graph U) : OwnFree (share G) := by
  intro z i b
  unfold share
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := fun h => G.irrefl i (h ▸ hj)
  simp [treatInd, Function.update_of_ne hji]

/-- When the share ignores the unit's own treatment, `τ̄` is Hu–Li–Wager's ADE of the
anonymous-interference outcomes, in every design. -/
theorem adePW_eq_ade (D : FiniteDesign (U → Bool)) (R : (U → Bool) → U → ℝ) (hR : OwnFree R)
    (f : U → Bool → ℝ → ℝ) : adePW D R f = ade D (anonOutcome R f) := by
  unfold adePW ade
  congr 1
  refine Finset.sum_congr rfl fun i _ => D.E_congr fun z => ?_
  simp only [pairEffect, anonOutcome, Function.update_self, hR z i true, hR z i false]

/-- For every share, `E[τ̂_HT]` is Hu–Li–Wager's ADE of the outcomes `fᵢ(zᵢ, Rᵢ(z))`, under
Bernoulli(`π`) with `π ∈ (0, 1)` (Causalean's `htEst_unbiased`). -/
theorem E_htPW (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (R : (U → Bool) → U → ℝ)
    (f : U → Bool → ℝ → ℝ) :
    (bern U π hπ0.le hπ1.le).E (htPW π R f) = ade (bern U π hπ0.le hπ1.le) (anonOutcome R f) :=
  hlw_ht_ade_unbiased (anonOutcome R f) (fun _ => π) (fun _ => hπ0.le) (fun _ => hπ1.le)
    (fun _ => hπ0.ne') (fun _ => (sub_pos.mpr hπ1).ne')

/-- **HT is exactly unbiased** for `τ̄` under Bernoulli(`π`), `π ∈ (0, 1)`, whenever the share
ignores the unit's own treatment. -/
theorem htPW_unbiased_of_ownFree (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (R : (U → Bool) → U → ℝ)
    (hR : OwnFree R) (f : U → Bool → ℝ → ℝ) :
    (bern U π hπ0.le hπ1.le).E (htPW π R f) = adePW (bern U π hπ0.le hπ1.le) R f := by
  rw [adePW_eq_ade _ R hR, E_htPW π hπ0 hπ1]

/-- **HT is exactly unbiased on a simple graph** (the paper's implicit finite fact): under
Bernoulli(`π`) with `π ∈ (0, 1)`, `E[τ̂_HT] = τ̄` for every graph and outcome functions. -/
theorem htPW_unbiased (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (G : Graph U)
    (f : U → Bool → ℝ → ℝ) :
    (bern U π hπ0.le hπ1.le).E (htPW π (share G) f) = adePW (bern U π hπ0.le hπ1.le) (share G) f :=
  htPW_unbiased_of_ownFree π hπ0 hπ1 (share G) (share_ownFree G) f

end ExperimentLib.Statistics.DesignBased.AnonymousInterference
