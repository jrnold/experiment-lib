/-
Direct, indirect and overall effects under Bernoulli designs: the infinitesimal policy effect and
the Horvitz–Thompson estimators of the ADE and AIE (paper-independent; first formalized for Hu, Li
& Wager 2022, `Papers/HuLiWager`, and used by Li & Wager, Park & Wager, Wang & Jetsupphasuk,
differences-in-neighbors and the dyadic files).

* `meanOutcome` (`Ȳ`), `infEffect` (`τ_INF(π) = ∑ₖ ∂/∂πₖ E_π[Ȳ]`); `infEffect_eq_sum_margEffect`
  (any real `π`); `infEffect_eq_aoe` (`τ_AOE(π) = τ_INF(π)` in every Bernoulli design); the
  constant-`π` forms `deriv_bernPoly_const_eq_aoe` and `infEffect_const`.
* `hlw_ht_ade_unbiased`: the HT estimator of the ADE is unbiased (Causalean's `htEst_unbiased`,
  through `ade_eq_EATE`).
* `RespectsGraph` (unit `i` affects `j ≠ i` only along an edge `i → j`), `htAIE` (the HT
  estimator of the AIE on a graph), `E_htAIE_eq_aie_of_respectsGraph` (unbiased when the outcomes
  respect the graph) and `E_htAIE_eq_aie_complete` (the complete graph).
-/
module

public import ExperimentLib.Core.Model.DirectIndirect
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### The infinitesimal policy effect -/

/-- The [average outcome](goal) `Ȳ = (1/n) ∑ᵢ Yᵢ(z)` under [an assignment](hyp:z). -/
noncomputable def meanOutcome (y : U → (U → Bool) → ℝ) (z : U → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, y i z

/-- The [infinitesimal policy effect](goal) `τ_INF(π) = ∑ₖ ∂/∂πₖ E_π[Ȳ]` (Definition 4) at
[treatment probabilities](hyp:π), with `E_π` the Bernoulli expectation as a polynomial in `π`. -/
noncomputable def infEffect (π : U → ℝ) (y : U → (U → Bool) → ℝ) : ℝ :=
  ∑ k, deriv (fun t => bernPoly (Function.update π k t) (meanOutcome y)) (π k)

variable (y : U → (U → Bool) → ℝ)

/-- `τ_INF(π)` is the sum of the switch effects `margEffect`, at every real `π`. -/
theorem infEffect_eq_sum_margEffect (π : U → ℝ) :
    infEffect π y = ∑ k, margEffect π (meanOutcome y) k := by
  unfold infEffect
  exact Finset.sum_congr rfl fun k _ => (hasDerivAt_bernPoly_update π k _ (π k)).deriv

/-- The switch effect of unit `k` on `Ȳ` is the average of `k`'s pair effects. -/
theorem margEffect_meanOutcome (π : U → ℝ) (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1) (k : U) :
    margEffect π (meanOutcome y) k
      = (1 / (Fintype.card U : ℝ)) * ∑ j, (bernoulliDesign π hp0 hp1).E (pairEffect y k j) := by
  rw [margEffect_eq_E π hp0 hp1]
  have h : ∀ z, meanOutcome y (Function.update z k true) - meanOutcome y (Function.update z k false)
      = (1 / (Fintype.card U : ℝ)) * ∑ j, pairEffect y k j z := by
    intro z
    unfold meanOutcome pairEffect
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [FiniteDesign.E_congr _ h, FiniteDesign.E_const_mul, FiniteDesign.E_sum]

/-- **Theorem 1.** In every Bernoulli design (probabilities in `[0, 1]`), the average overall
effect is the infinitesimal policy effect: `τ_AOE(π) = τ_INF(π)`. -/
theorem infEffect_eq_aoe (π : U → ℝ) (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1) :
    infEffect π y = aoe (bernoulliDesign π hp0 hp1) y := by
  rw [infEffect_eq_sum_margEffect]
  simp only [margEffect_meanOutcome y π hp0 hp1]
  rw [aoe, Finset.mul_sum]

/-- **Theorem 1, constant probabilities.** With `πᵢ = t` for all `i`, the AOE is the derivative
of `t ↦ E_t[Ȳ]`. -/
theorem deriv_bernPoly_const_eq_aoe (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    deriv (fun s => bernPoly (fun _ : U => s) (meanOutcome y)) t
      = aoe (bernoulliDesign (fun _ : U => t) (fun _ => ht0) (fun _ => ht1)) y := by
  rw [(hasDerivAt_bernPoly_const (meanOutcome y) t).deriv]
  simp only [margEffect_meanOutcome y (fun _ : U => t) (fun _ => ht0) (fun _ => ht1)]
  rw [aoe, Finset.mul_sum]

/-- The paper's remark after Theorem 1: with constant probabilities, `τ_INF(π) = d/dπ₀ E_{π₀}[Ȳ]`
(the sum of the partial derivatives is the derivative along the diagonal), at every real `t`. -/
theorem infEffect_const (t : ℝ) :
    infEffect (fun _ : U => t) y
      = deriv (fun s => bernPoly (fun _ : U => s) (meanOutcome y)) t := by
  rw [infEffect_eq_sum_margEffect, (hasDerivAt_bernPoly_const (meanOutcome y) t).deriv]

/-! ### Horvitz–Thompson estimators of the ADE and AIE -/

/-- The HT estimator of the ADE (Sävje et al.) is unbiased under every Bernoulli design with
probabilities in `(0, 1)` (Causalean's `htEst_unbiased`, through `ade_eq_EATE`). -/
theorem hlw_ht_ade_unbiased (π : U → ℝ) (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1)
    (hp0' : ∀ i, π i ≠ 0) (hp1' : ∀ i, (1 : ℝ) - π i ≠ 0) :
    (bernoulliDesign π hp0 hp1).E (Causalean.Experimentation.UnknownInterference.htEst π y)
      = ade (bernoulliDesign π hp0 hp1) y := by
  rw [ade_eq_EATE]
  exact Causalean.Experimentation.UnknownInterference.htEst_unbiased π hp0 hp1 hp0' hp1' y

/-- The network condition (A.2): [unit `j`'s outcome does not respond to unit `i`'s
treatment](goal) unless [the analyst's graph](hyp:Eg) has the edge `i → j`. Only pairs
`i ≠ j` are constrained, so direct effects are unrestricted. -/
def RespectsGraph (Eg : U → U → Prop) (y : U → (U → Bool) → ℝ) : Prop :=
  ∀ i j, i ≠ j → ¬ Eg i j → ∀ z, pairEffect y i j z = 0

/-- The [Horvitz–Thompson estimator of the AIE](goal) (eq. (A.3)) on [a graph](hyp:Eg):
`(1/n) ∑ᵢ ∑_{j ≠ i, E_ij = 1} (Wᵢ Yⱼ/πᵢ − (1 − Wᵢ) Yⱼ/(1 − πᵢ))`. -/
noncomputable def htAIE (π : U → ℝ) (Eg : U → U → Prop) [DecidableRel Eg]
    (y : U → (U → Bool) → ℝ) (z : U → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, ∑ j ∈ (univ.erase i).filter (Eg i), htPair π y i j z

/-- **Theorem 2.** Under the network condition (A.2) and a Bernoulli design with probabilities
in `(0, 1)`, the HT estimator of the AIE is unbiased. -/
theorem E_htAIE_eq_aie_of_respectsGraph (π : U → ℝ) (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1)
    (hp0' : ∀ i, π i ≠ 0) (hp1' : ∀ i, (1 : ℝ) - π i ≠ 0) (Eg : U → U → Prop) [DecidableRel Eg]
    (hy : RespectsGraph Eg y) :
    (bernoulliDesign π hp0 hp1).E (htAIE π Eg y) = aie (bernoulliDesign π hp0 hp1) y := by
  set D := bernoulliDesign π hp0 hp1
  unfold htAIE aie
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FiniteDesign.E_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  split_ifs with h
  · exact E_htPair y π hp0 hp1 hp0' hp1' i j
  · rw [FiniteDesign.E_congr _ (hy i j (Finset.ne_of_mem_erase hj).symm h),
      FiniteDesign.E_const]

/-- With the complete graph, condition (A.2) is vacuous and the HT estimator is unbiased for
every outcome schedule. -/
theorem E_htAIE_eq_aie_complete (π : U → ℝ) (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1)
    (hp0' : ∀ i, π i ≠ 0) (hp1' : ∀ i, (1 : ℝ) - π i ≠ 0) :
    (bernoulliDesign π hp0 hp1).E (htAIE π (fun _ _ => True) y)
      = aie (bernoulliDesign π hp0 hp1) y :=
  E_htAIE_eq_aie_of_respectsGraph y π hp0 hp1 hp0' hp1' _ fun _ _ _ h => absurd trivial h

end ExperimentLib
