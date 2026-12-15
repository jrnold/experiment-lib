module

public import ExperimentLib.Papers.SaintJacquesVarshneySimpsonXu.Setting
public import Causalean.Experimentation.DesignBased.Estimators.DifferenceInMeans

/-!
# The two-sample comparison between egos (§2)

[saintjacques2019egoclusters], §2: "The final analysis is simply a two-sample t-test [...]
between egos", an A/B test between "all of my neighbors have been treated with A" and "all of my
neighbors have been treated with B".

With egos always treated (Algorithm 1), every ego with zero loss, neighborhood interference,
and the cluster coins completely randomized (`n₁` of the egos' clusters treated, that is, the
paper's ego-level Bernoulli coins conditional on the number treated), the difference between
the mean outcomes of the two groups of egos is the classical difference in means for the
potential outcomes `Y_i(1, 1)` and `Y_i(1, 0)` (`egoDiffInMeans_eq`). Causalean's
`E_diffInMeans_eq_sate` then makes it unbiased for the average pure network effect over the
egos (`E_egoDiffInMeans`).

## Main definitions

* `EgoClustering.coinOf S`: the cluster coins treating the clusters of the egos in `S`.
* `EgoClustering.egoDiffInMeans`: the treated-group mean minus the control-group mean of the
  egos' observed outcomes.

## Main results

* `EgoClustering.egoDiffInMeans_eq`, `EgoClustering.E_egoDiffInMeans`.

## References

* [saintjacques2019egoclusters]
-/

@[expose] public section

open scoped BigOperators
open Finset ExperimentLib Causalean.Experimentation.DesignBased

namespace SaintJacquesVarshneySimpsonXu

namespace EgoClustering

variable {U : Type*} [DecidableEq U] {ι : Type*} [Fintype ι] [DecidableEq ι] {g : InNbhd U}
  (C : EgoClustering ι g)

/-- The [cluster coins](goal) that treat the alters of the egos in [`S`](hyp:S). -/
def coinOf (S : Finset ι) : ι → Bool := fun k => decide (k ∈ S)

/-- The [difference in mean observed outcomes](goal) between the egos whose clusters are in
[the treated set `S`](hyp:S) and the other egos, under Algorithm 1 with [potential outcomes
`μ`](hyp:μ) and [the assignment `rest` of units outside the clusters](hyp:rest). -/
noncomputable def egoDiffInMeans (μ : U → (U → Bool) → ℝ) (rest : U → Bool) (n₁ : ℕ)
    (S : {S : Finset ι // S.card = n₁}) : ℝ :=
  (∑ k, if k ∈ S.val then μ (C.ego k) (C.algorithm1 (coinOf S.val) rest) else 0) / (n₁ : ℝ)
    - (∑ k, if k ∈ S.val then 0 else μ (C.ego k) (C.algorithm1 (coinOf S.val) rest))
      / ((Fintype.card ι - n₁ : ℕ) : ℝ)

/-- Under neighborhood interference and zero loss, the ego comparison is the classical
difference in means for `Y_i(1, 1)` (alters treated) and `Y_i(1, 0)` (alters in control). -/
theorem egoDiffInMeans_eq {μ : U → (U → Bool) → ℝ} (hμ : NIA g μ) (hk : ∀ k, C.ZeroLoss k)
    (rest : U → Bool) (n₁ : ℕ) (S : {S : Finset ι // S.card = n₁}) :
    C.egoDiffInMeans μ rest n₁ S
      = diffInMeans n₁ (fun k => μ (C.ego k) (allNbrs (C.ego k) true true))
          (fun k => μ (C.ego k) (allNbrs (C.ego k) true false)) S := by
  unfold egoDiffInMeans diffInMeans treatedMean controlMean
  congr 2
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rw [algorithm1, C.egoOutcome_eq hμ _ _ _ k (hk k)]
      simp [coinOf, h]
    · rfl
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rfl
    · rw [algorithm1, C.egoOutcome_eq hμ _ _ _ k (hk k)]
      simp [coinOf, h]

/-- **The ego-level comparison is unbiased for the average pure network effect (§2).** Under
neighborhood interference, zero loss for every ego, and complete randomization of `n₁` of the
clusters with `0 < n₁ < n`, the expected difference in mean ego outcomes is
`(1/n) ∑_k (Y_k(1, 1) - Y_k(1, 0))`. -/
theorem E_egoDiffInMeans {μ : U → (U → Bool) → ℝ} (hμ : NIA g μ) (hk : ∀ k, C.ZeroLoss k)
    (rest : U → Bool) (n₁ : ℕ) (hn1 : 0 < n₁) (hn0 : n₁ < Fintype.card ι) :
    (completeRandomization n₁ (Nat.le_of_lt hn0)).E (C.egoDiffInMeans μ rest n₁)
      = (∑ k, pureEffect μ (C.ego k)) / (Fintype.card ι : ℝ) := by
  rw [FiniteDesign.E_congr _ (C.egoDiffInMeans_eq hμ hk rest n₁),
    E_diffInMeans_eq_sate n₁ hn1 hn0, sateEstimand]
  rfl

end EgoClustering

end SaintJacquesVarshneySimpsonXu
