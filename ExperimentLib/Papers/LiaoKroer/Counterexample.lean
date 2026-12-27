module

public import ExperimentLib.Economics.Market.BudgetSplit
public import Mathlib.Tactic.NormNum

/-!
# Liao and Kroer (2023): the counterexample to Lemma 5

The printed second display of Lemma 5 keeps the price when values are scaled up and the supply is
scaled down. One buyer and one item show that the price must scale. The counterexamples to the
Section 4 revenue estimator are in `ExperimentLib/Economics/Market/BudgetSplit.lean`, because the
long version of the paper uses the same design.

## Main results

* `lemma5_printed_price_fails`: the printed second display of Lemma 5 fails for one item.

## References

* [liao2023statistical] Liao and Kroer, "Statistical Inference and A/B Testing for First-Price
  Pacing Equilibria" (ICML 2023).
-/

open Finset

@[expose] public section

namespace ExperimentLib.LiaoKroer

open ExperimentLib.Economics

/-- **The printed second display of Lemma 5 fails.** One buyer with budget `2` values one item of
supply `1` at `1`: [`β = 1`, `p = 1`, `x = 1` is an observed FPPE, but after doubling the value and
halving the supply it is not one at the printed price `1`, while it is at price `2`](goal). -/
theorem lemma5_printed_price_fails :
    IsObservedFPPE (fun _ : Unit => 2) (fun _ (_ : Fin 1) => 1) 1 (fun _ => 1) (fun _ => 1)
        (fun _ _ => 1) ∧
      ¬ IsObservedFPPE (fun _ : Unit => 2) (fun _ (_ : Fin 1) => 2 * 1) (1 / 2 * 1) (fun _ => 1)
        (fun _ => 1) (fun _ _ => 1) ∧
      IsObservedFPPE (fun _ : Unit => 2) (fun _ (_ : Fin 1) => 2 * 1) (1 / 2 * 1) (fun _ => 1)
        (fun _ => 2 * 1) (fun _ _ => 1) := by
  have h : IsObservedFPPE (fun _ : Unit => 2) (fun _ (_ : Fin 1) => 1) 1 (fun _ => 1)
      (fun _ => 1) (fun _ _ => 1) :=
    { beta_nonneg := fun _ => zero_le_one
      beta_le_one := fun _ => le_refl _
      x_nonneg := fun _ _ => zero_le_one
      x_le_one := fun _ _ => le_refl _
      price_eq := fun j => by rw [oneBuyer_auctionPrice, one_mul]
      win_bid := fun _ j _ => by rw [oneBuyer_auctionPrice]
      spend_le := fun _ => by norm_num
      x_sum_le := fun _ => by simp
      beta_eq_one := fun _ _ => rfl
      x_sum_eq := fun _ _ => by simp }
  exact ⟨h, not_isObservedFPPE_scale_value_supply_printed two_pos (by norm_num) h (j := 0)
    one_ne_zero, isObservedFPPE_scale_value_supply two_pos h⟩

end ExperimentLib.LiaoKroer
