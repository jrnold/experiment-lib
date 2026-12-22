module

/-
Vacuity checks for `ExperimentLib.Papers.LiaoKroer.PacingEquilibrium`: a two-buyer,
two-item FPPE with one paced and one unpaced buyer and no ties, to which each main result applies
with every hypothesis discharged.

Values `v = [[2, 0], [1/2, 1]]` (buyer × item), budgets `b = (1, 2)`, multipliers
`β = (1/2, 1)`, allocation `x = [[1, 0], [0, 1]]`. Bids on item 0 are `1` and `1/2`, on item 1
`0` and `1`, so both prices are `1`, buyer 0 wins item 0 and spends its whole budget (paced),
and buyer 1 wins item 1 with `1` left over (unpaced, SCS holds).
-/
public import ExperimentLib.Papers.LiaoKroer.Counterexample
public import ExperimentLib.Papers.LiaoKroer.PacingEquilibrium
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

open Finset

@[expose] public section

namespace ExperimentLib.LiaoKroer.Witness

open ExperimentLib.Economics

/-- Values, buyer × item. -/
noncomputable def wv : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![1 / 2, 1]]
/-- Budgets. -/
noncomputable def wb : Fin 2 → ℝ := ![1, 2]
/-- Multipliers: buyer 0 paced, buyer 1 unpaced. -/
noncomputable def wβ : Fin 2 → ℝ := ![1 / 2, 1]
/-- Winner-take-all allocation. -/
noncomputable def wx : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

theorem wv_nonneg : ∀ i j, 0 ≤ wv i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [wv]

theorem wb_pos : ∀ i, 0 < wb i := by
  intro i; fin_cases i <;> norm_num [wb]

theorem price_eq : ∀ j, auctionPrice wv wβ j = 1 := by
  intro j
  refine le_antisymm (sup'_le _ _ fun i _ => ?_) ?_
  · fin_cases i <;> fin_cases j <;> norm_num [wv, wβ]
  · fin_cases j
    · have := le_auctionPrice wv wβ 0 0
      norm_num [wv, wβ] at this
      exact this
    · have := le_auctionPrice wv wβ 1 1
      norm_num [wv, wβ] at this
      exact this

theorem spend_eq : ∀ i, auctionSpend wv wβ wx i = 1 := by
  intro i
  simp only [auctionSpend, price_eq, mul_one, Fin.sum_univ_two]
  fin_cases i <;> norm_num [wx]

/-- **The instance is an FPPE.** -/
theorem witness_isFPPE : IsFPPE wv wb wβ wx where
  pos i := by fin_cases i <;> norm_num [wβ]
  le_one i := by fin_cases i <;> norm_num [wβ]
  x_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [wx]
  x_sum_le j := by fin_cases j <;> norm_num [wx, Fin.sum_univ_two]
  win_bid i j hx := by
    rw [price_eq]
    revert hx
    fin_cases i <;> fin_cases j <;> norm_num [wx, wv, wβ]
  x_sum_eq j _ := by fin_cases j <;> norm_num [wx, Fin.sum_univ_two]
  spend_le i := by rw [spend_eq]; fin_cases i <;> norm_num [wb]
  spend_eq i hi := by
    rw [spend_eq]
    fin_cases i
    · norm_num [wb]
    · norm_num [wβ] at hi

/-- **Eq. (2) applies:** `u = b/β = (2, 2)`, and `(βᵢ − 1) δᵢ = 0`. -/
theorem witness_utility :
    utility wv wb wβ wx 0 = 2 ∧ utility wv wb wβ wx 1 = 2 ∧
      ∀ i, (wβ i - 1) * leftover wv wb wβ wx i = 0 := by
  refine ⟨?_, ?_, sub_one_mul_leftover witness_isFPPE⟩
  · rw [utility_eq_div witness_isFPPE]; norm_num [wb, wβ]
  · rw [utility_eq_div witness_isFPPE]; norm_num [wb, wβ]

/-- **Revenue applies:** `REV = ∑ b − ∑ δ = 3 − 1 = 2 = ∑ βᵢ µ̄ᵢ`. -/
theorem witness_revenue :
    auctionRevenue wv wβ = ∑ i, wb i - ∑ i, leftover wv wb wβ wx i ∧
      auctionRevenue wv wβ = ∑ i, wβ i * itemUtility wv wx i ∧ auctionRevenue wv wβ = 2 :=
  ⟨revenue_eq_sum_budget_sub_leftover wv_nonneg witness_isFPPE,
    revenue_eq_sum_mul_itemUtility wv_nonneg witness_isFPPE.toIsPacedAllocation,
    by simp only [auctionRevenue, price_eq, Fin.sum_univ_two]; norm_num⟩

/-- **Fact 1 applies:** buyer 0's allocation beats every affordable bundle. -/
theorem witness_bundleUtility_le (y : Fin 2 → ℝ) (hy : ∀ j, 0 ≤ y j)
    (hyb : ∑ j, y j * auctionPrice wv wβ j ≤ wb 0) :
    bundleUtility wv wb (auctionPrice wv wβ) 0 y ≤
      bundleUtility wv wb (auctionPrice wv wβ) 0 (wx 0) :=
  (buyer_satisfaction witness_isFPPE 0).2.2.2 y hy hyb

/-- **Lemma 2 applies:** `β` minimizes `H` on `(0, 1]²`, and every FPPE of this market has
multipliers `β`. -/
theorem witness_egObjective_min :
    (∀ β' : Fin 2 → ℝ, (∀ i, 0 < β' i) → (∀ i, β' i ≤ 1) →
      egObjective wv wb wβ ≤ egObjective wv wb β') ∧
      ∀ β' x', IsFPPE wv wb β' x' → β' = wβ :=
  ⟨fun _ h0 h1 => egObjective_le wv_nonneg (fun i => (wb_pos i).le) witness_isFPPE h0 h1,
    fun _ _ h' => (beta_unique wv_nonneg wb_pos witness_isFPPE h').symm⟩

/-- **The budget-split identity applies:** with a one-third / two-thirds split of supply and
budgets and the same values in both arms, the rescaled estimator is `0`. The proof applies
`isFPPE_scale` and `budgetSplit_estimator_eq_global`. -/
theorem witness_budgetSplit :
    auctionRevenue (fun i j => (1 / 3 : ℝ) * wv i j) wβ / (1 / 3) -
        auctionRevenue (fun i j => (1 - 1 / 3 : ℝ) * wv i j) wβ / (1 - 1 / 3) = 0 := by
  have h₁ := isFPPE_scale (c := 1 / 3) (by norm_num) witness_isFPPE
  have h₀ := isFPPE_scale (c := 1 - 1 / 3) (by norm_num) witness_isFPPE
  obtain ⟨-, -, he⟩ := budgetSplit_estimator_eq_global wv_nonneg wv_nonneg wb_pos
    (by norm_num) (by norm_num) h₁ h₀ witness_isFPPE witness_isFPPE
  rw [he, sub_self]

/-- One buyer with budget `1/2` who values one item at `a` has the FPPE `β`, `x = 1` when
`β a ≤ 1/2`, with equality if `β < 1`. -/
theorem oneBuyer_isFPPE {a β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hle : β * a ≤ 1 / 2)
    (heq : β < 1 → β * a = 1 / 2) :
    IsFPPE (fun (_ : Unit) (_ : Fin 1) => a) (fun _ => 1 / 2) (fun _ => β) (fun _ _ => 1) where
  pos _ := hβ0
  le_one _ := hβ1
  x_nonneg _ _ := zero_le_one
  x_sum_le _ := by simp
  win_bid _ j _ := by rw [oneBuyer_auctionPrice]
  x_sum_eq _ _ := by simp
  spend_le _ := by simpa [auctionSpend, oneBuyer_auctionPrice] using hle
  spend_eq _ h := by simpa [auctionSpend, oneBuyer_auctionPrice] using heq h

/-- **The budget-split identities apply with a nonzero effect.** One buyer with budget `1/2` values
one item at `1` if treated and `1/4` if not, so the effect is `1/2 − 1/4 = 1/4`. With `π = 1/3` the
rescaled estimator is `1/4` and the printed one is `0`. -/
theorem witness_budgetSplit_effect :
    auctionRevenue (fun (_ : Unit) (_ : Fin 1) => (1 / 3 : ℝ) * 1) (fun _ => 1 / 2) / (1 / 3) -
        auctionRevenue (fun (_ : Unit) (_ : Fin 1) => (1 - 1 / 3 : ℝ) * (1 / 4)) (fun _ => 1) /
          (1 - 1 / 3) = 1 / 4 ∧
      auctionRevenue (fun (_ : Unit) (_ : Fin 1) => (1 / 3 : ℝ) * 1) (fun _ => 1 / 2) -
        auctionRevenue (fun (_ : Unit) (_ : Fin 1) => (1 - 1 / 3 : ℝ) * (1 / 4)) (fun _ => 1) =
          0 := by
  have g₁ := oneBuyer_isFPPE (a := 1) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num)
  have g₀ := oneBuyer_isFPPE (a := 1 / 4) (β := 1) (by norm_num) le_rfl (by norm_num)
    (fun h => absurd h (lt_irrefl _))
  have h₁ := isFPPE_scale (c := 1 / 3) (by norm_num) g₁
  have h₀ := isFPPE_scale (c := 1 - 1 / 3) (by norm_num) g₀
  have r₁ : auctionRevenue (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) (fun _ => 1 / 2) = 1 / 2 := by
    simp [auctionRevenue, oneBuyer_auctionPrice]
  have r₀ : auctionRevenue (fun (_ : Unit) (_ : Fin 1) => (1 / 4 : ℝ)) (fun _ => 1) = 1 / 4 := by
    simp [auctionRevenue, oneBuyer_auctionPrice]
  have hb : ∀ _ : Unit, (0 : ℝ) < 1 / 2 := fun _ => by norm_num
  constructor
  · rw [(budgetSplit_estimator_eq_global (fun _ _ => by norm_num) (fun _ _ => by norm_num) hb
      (by norm_num) (by norm_num) h₁ h₀ g₁ g₀).2.2, r₁, r₀]
    norm_num
  · rw [budgetSplit_printed_estimator_eq (fun _ _ => by norm_num) (fun _ _ => by norm_num) hb
      (by norm_num) (by norm_num) h₁ h₀ g₁ g₀, r₁, r₀]
    norm_num

/-- **Definition 3 and both displays of Lemma 5 apply** to the two-buyer market with supply `1` per
item: it is an observed FPPE at prices `(1, 1)`, and scaling by `α = 2` gives prices `(2, 2)` in
both displays. -/
theorem witness_observedFPPE :
    IsObservedFPPE wb wv 1 wβ (fun _ => 1) wx ∧
      IsObservedFPPE (fun i => 2 * wb i) (fun i j => 2 * wv i j) 1 wβ (fun _ => 2 * 1) wx ∧
      IsObservedFPPE wb (fun i j => 2 * wv i j) (1 / 2 * 1) wβ (fun _ => 2 * 1) wx := by
  have h : IsObservedFPPE wb wv 1 wβ (fun _ => 1) wx := by
    refine (isObservedFPPE_iff one_pos wb_pos).mpr ⟨?_, fun j => (price_eq j).symm⟩
    simpa only [one_mul] using witness_isFPPE
  exact ⟨h, isObservedFPPE_scale_budget_value two_pos h,
    isObservedFPPE_scale_value_supply two_pos h⟩

theorem witness_noTies : NoTies wv wβ := by
  intro j _ i i' hii' hi
  rw [price_eq] at hi ⊢
  revert hi hii'
  fin_cases j <;> fin_cases i <;> fin_cases i' <;> norm_num [wv, wβ]

theorem witness_scs : SCS wv wb wβ wx := by
  intro i hi
  rw [leftover, spend_eq]
  fin_cases i
  · norm_num [wβ] at hi
  · norm_num [wb]

/-- **The gradient formula applies:** `∂H/∂β₀ = −δ₀ = 0` and `∂H/∂β₁ = −δ₁ = −1`; the Hessian
diagonal entry for buyer 0 is `b₀/β₀² = 4` and the off-diagonal entry is `0`. -/
theorem witness_gradient :
    partialDeriv (egObjective wv wb) 0 wβ = 0 ∧ partialDeriv (egObjective wv wb) 1 wβ = -1 ∧
      HasDerivAt (fun s => partialDeriv (egObjective wv wb) 0 (Function.update wβ 0 s)) 4
        (wβ 0) ∧
      HasDerivAt (fun s => partialDeriv (egObjective wv wb) 0 (Function.update wβ 1 s)) 0
        (wβ 1) := by
  have hδ : ∀ i, leftover wv wb wβ wx i = wb i - 1 := fun i => by rw [leftover, spend_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(partialDeriv_egObjective wv_nonneg witness_isFPPE witness_noTies 0).2.2, hδ]
    norm_num [wb]
  · rw [(partialDeriv_egObjective wv_nonneg witness_isFPPE witness_noTies 1).2.2, hδ]
    norm_num [wb]
  · have := hasDerivAt_partialDeriv_egObjective (b := wb) wv_nonneg
      witness_isFPPE.toIsPacedAllocation witness_noTies 0 0
    rw [ite_eq_left rfl] at this
    convert this using 1
    norm_num [wb, wβ]
  · have := hasDerivAt_partialDeriv_egObjective (b := wb) wv_nonneg
      witness_isFPPE.toIsPacedAllocation witness_noTies 0 1
    rwa [ite_eq_right (by decide)] at this

end ExperimentLib.LiaoKroer.Witness

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LiaoKroer.Witness

@[deprecated (since := "2026-12-13")] alias witness_eq2 := witness_utility
@[deprecated (since := "2026-12-13")] alias witness_fact1 := witness_bundleUtility_le
@[deprecated (since := "2026-12-13")] alias witness_lemma2 := witness_egObjective_min

end ExperimentLib.LiaoKroer.Witness
