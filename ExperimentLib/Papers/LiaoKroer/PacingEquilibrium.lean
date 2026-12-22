module

public import ExperimentLib.Economics.Market.EisenbergGale

/-!
# Liao and Kroer (2023): the budget-split design in the proportional market

The finite, non-asymptotic results of Liao and Kroer, "Statistical Inference and A/B Testing for
First-Price Pacing Equilibria" (ICML 2023, PMLR 202), for the observed FPPE of a finite market,
live in `ExperimentLib.Economics.Market.EisenbergGale` (equilibrium quantities, eq. (1) and (2),
Fact 1, Lemma 2 FPPE ⇒ EG and uniqueness, the first display of Lemma 5, SCS, eq. (6), and the
gradient and Hessian of `H` without ties). They moved there in JRN-663; `Deprecated.lean` keeps
the old `ExperimentLib.LiaoKroer` names. `ObservedFPPE.lean` has Definition 3 with the supply
separate and both displays of Lemma 5; `Counterexample.lean` has the counterexamples.

This file has the §4 budget-split design in a proportional market: a finite market in which each
arm holds every item at an exact share of its supply. Nothing is random. The estimator printed in
the paper, `REV₁ − REV₀`, does not recover the effect; dividing each arm by its share does.

## Main results

* `budgetSplit_estimator_eq`, `budgetSplit_estimator_eq_global`: the rescaled estimator
  `REV₁/π − REV₀/(1 − π)` equals the effect in the proportional market.
* `budgetSplit_printed_estimator_eq`: the printed estimator equals
  `π REV(b, v₁) − (1 − π) REV(b, v₀)`.

What is not formalized is listed in `Paper.lean`.
-/

open Finset

@[expose] public section

namespace ExperimentLib.LiaoKroer

open ExperimentLib.Economics

variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J]

variable {b : ι → ℝ}

/-- **Budget split in the proportional market (§4).** Arm 1 gets share [`π ∈ (0, 1)`](hyp:hπ0,hπ1)
of every item's supply, so its values are `π v₁`, and share `π` of every budget; arm 0 gets the
rest, with values `(1 − π) v₀` and budgets `(1 − π) b`. Given [an FPPE of each
arm](hyp:h₁,h₀), [each arm's `(β, x)` is an FPPE of the full market `(b, v_w)`, and the
rescaled estimator `REV₁/π − REV₀/(1 − π)` equals `REV(b, v₁) − REV(b, v₀)`](goal).

This is a deterministic identity for a finite market: each arm's supply is an exact proportional
copy of the whole market. The paper prints the estimator without the divisions, and its arms are
random item samples; the sampling error of the arm revenues is not treated here. -/
theorem budgetSplit_estimator_eq {v₁ v₀ : ι → J → ℝ} {β₁ β₀ : ι → ℝ} {x₁ x₀ : ι → J → ℝ}
    {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (h₁ : IsFPPE (fun i j => π * v₁ i j) (fun i => π * b i) β₁ x₁)
    (h₀ : IsFPPE (fun i j => (1 - π) * v₀ i j) (fun i => (1 - π) * b i) β₀ x₀) :
    IsFPPE v₁ b β₁ x₁ ∧ IsFPPE v₀ b β₀ x₀ ∧
      auctionRevenue (fun i j => π * v₁ i j) β₁ / π -
          auctionRevenue (fun i j => (1 - π) * v₀ i j) β₀ / (1 - π) =
        auctionRevenue v₁ β₁ - auctionRevenue v₀ β₀ := by
  have hπ0' : 0 < 1 - π := sub_pos.mpr hπ1
  refine ⟨(isFPPE_scale_iff hπ0).mp h₁, (isFPPE_scale_iff hπ0').mp h₀, ?_⟩
  rw [auctionRevenue_scale hπ0.le, auctionRevenue_scale hπ0'.le,
    mul_div_cancel_left₀ _ hπ0.ne', mul_div_cancel_left₀ _ hπ0'.ne']

/-- **The rescaled estimator recovers the effect (proportional market).** Under the hypotheses of
`budgetSplit_estimator_eq`, with [nonnegative values](hyp:hv₁,hv₀), [positive budgets](hyp:hb)
and [an FPPE of each full market](hyp:g₁,g₀), [each arm runs at the global multipliers and the
rescaled estimator `REV₁/π − REV₀/(1 − π)` equals `REV(b, v₁) − REV(b, v₀)`](goal). -/
theorem budgetSplit_estimator_eq_global {v₁ v₀ : ι → J → ℝ} {β₁ β₀ γ₁ γ₀ : ι → ℝ}
    {x₁ x₀ y₁ y₀ : ι → J → ℝ} {π : ℝ} (hv₁ : ∀ i j, 0 ≤ v₁ i j) (hv₀ : ∀ i j, 0 ≤ v₀ i j)
    (hb : ∀ i, 0 < b i) (hπ0 : 0 < π) (hπ1 : π < 1)
    (h₁ : IsFPPE (fun i j => π * v₁ i j) (fun i => π * b i) β₁ x₁)
    (h₀ : IsFPPE (fun i j => (1 - π) * v₀ i j) (fun i => (1 - π) * b i) β₀ x₀)
    (g₁ : IsFPPE v₁ b γ₁ y₁) (g₀ : IsFPPE v₀ b γ₀ y₀) :
    β₁ = γ₁ ∧ β₀ = γ₀ ∧
      auctionRevenue (fun i j => π * v₁ i j) β₁ / π -
          auctionRevenue (fun i j => (1 - π) * v₀ i j) β₀ / (1 - π) =
        auctionRevenue v₁ γ₁ - auctionRevenue v₀ γ₀ := by
  obtain ⟨f₁, f₀, he⟩ := budgetSplit_estimator_eq hπ0 hπ1 h₁ h₀
  have e₁ := beta_unique hv₁ hb f₁ g₁
  have e₀ := beta_unique hv₀ hb f₀ g₀
  exact ⟨e₁, e₀, by rw [he, e₁, e₀]⟩

/-- **What the printed estimator equals (proportional market).** Under the hypotheses of
`budgetSplit_estimator_eq_global`, [the printed estimator `REV₁ − REV₀` equals
`π REV(b, v₁) − (1 − π) REV(b, v₀)`](goal), not the effect. -/
theorem budgetSplit_printed_estimator_eq {v₁ v₀ : ι → J → ℝ} {β₁ β₀ γ₁ γ₀ : ι → ℝ}
    {x₁ x₀ y₁ y₀ : ι → J → ℝ} {π : ℝ} (hv₁ : ∀ i j, 0 ≤ v₁ i j) (hv₀ : ∀ i j, 0 ≤ v₀ i j)
    (hb : ∀ i, 0 < b i) (hπ0 : 0 < π) (hπ1 : π < 1)
    (h₁ : IsFPPE (fun i j => π * v₁ i j) (fun i => π * b i) β₁ x₁)
    (h₀ : IsFPPE (fun i j => (1 - π) * v₀ i j) (fun i => (1 - π) * b i) β₀ x₀)
    (g₁ : IsFPPE v₁ b γ₁ y₁) (g₀ : IsFPPE v₀ b γ₀ y₀) :
    auctionRevenue (fun i j => π * v₁ i j) β₁ -
        auctionRevenue (fun i j => (1 - π) * v₀ i j) β₀ =
      π * auctionRevenue v₁ γ₁ - (1 - π) * auctionRevenue v₀ γ₀ := by
  obtain ⟨e₁, e₀, -⟩ := budgetSplit_estimator_eq_global hv₁ hv₀ hb hπ0 hπ1 h₁ h₀ g₁ g₀
  rw [auctionRevenue_scale hπ0.le, auctionRevenue_scale (sub_pos.mpr hπ1).le, e₁, e₀]

end ExperimentLib.LiaoKroer
