module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The highest bid, the bid gap, and subgradients of the highest bid

One item is worth `w i ≥ 0` to buyer `i`, who bids `β i * w i`. The highest bid
`topBid β w = max_i β i * w i` is a convex function of the multipliers `β`. This file bounds how it
and its subgradients change with `β`. The gap between the two highest bids controls the
subgradients: while no multiplier moves by more than `bidGap β w / (2 V)`, for values at most `V`,
the winner stays the same and the subgradient does not move.

## Main definitions

* `topBid`, `secondBid`, `bidGap`: the highest bid, the runner-up, and their difference.
* `IsTopBidSubgradient`: subgradients of `β ↦ topBid β w`.
* `topBidGrad`: the gradient `w i e_i` when buyer `i` is the only winner, and `0` at a tie.

## Main results

* `abs_topBid_sub_le`: the highest bid is `V`-Lipschitz in the supremum norm.
* `bid_lt_of_dist_lt`: a winner stays the only winner within `bidGap / (2 V)`.
* `IsTopBidSubgradient.eq_topBidGrad`: with a positive gap the subgradient is unique, also at
  every point within `bidGap / (2 V)`.
* `isTopBidSubgradient_of_allocation`: splitting an item among its highest bidders gives a
  subgradient.
* `IsTopBidSubgradient.sum_abs_sub_le`: subgradients move by at most `4 V² / bidGap` times the
  distance.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Lemma EC.1.
-/

open Finset

@[expose] public section

namespace ExperimentLib.Economics

variable {ι : Type*}

/-- The [second-highest bid](goal), counted with multiplicity: the largest value of the smaller of
two different buyers' bids. It is `0` when there is one buyer. -/
noncomputable def secondBid (β w : ι → ℝ) : ℝ :=
  ⨆ p : {p : ι × ι // p.1 ≠ p.2}, min (β p.1.1 * w p.1.1) (β p.1.2 * w p.1.2)

/-- [The gradient of the highest bid](goal): `w i` in coordinate `i` when buyer `i` outbids
everybody else, and `0` otherwise. At a tie it is `0`. -/
noncomputable def topBidGrad (β w : ι → ℝ) (i : ι) : ℝ :=
  open Classical in if ∀ k, k ≠ i → β k * w k < β i * w i then w i else 0

variable {β β' w g g' : ι → ℝ} {V : ℝ}

theorem secondBid_le {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ i k, i ≠ k → min (β i * w i) (β k * w k) ≤ s) : secondBid β w ≤ s :=
  Real.iSup_le (fun p => h _ _ p.2) hs

theorem secondBid_nonneg (hβ : ∀ i, 0 ≤ β i) (hw : ∀ i, 0 ≤ w i) : 0 ≤ secondBid β w :=
  Real.iSup_nonneg fun _ => le_min (mul_nonneg (hβ _) (hw _)) (mul_nonneg (hβ _) (hw _))

theorem topBidGrad_nonneg (hw : ∀ i, 0 ≤ w i) (i : ι) : 0 ≤ topBidGrad β w i := by
  rw [topBidGrad]; split_ifs
  exacts [hw i, le_rfl]

variable [Fintype ι]

/-- The [highest bid](goal) `max_i β i * w i` on an item with [values `w`](hyp:w) at
[multipliers `β`](hyp:β). -/
noncomputable def topBid [Nonempty ι] (β w : ι → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun i => β i * w i

/-- The [bid gap](goal): the highest bid minus the second-highest. -/
noncomputable def bidGap [Nonempty ι] (β w : ι → ℝ) : ℝ := topBid β w - secondBid β w

theorem min_bid_le_secondBid (β w : ι → ℝ) {i k : ι} (h : i ≠ k) :
    min (β i * w i) (β k * w k) ≤ secondBid β w :=
  le_ciSup (f := fun p : {p : ι × ι // p.1 ≠ p.2} => min (β p.1.1 * w p.1.1) (β p.1.2 * w p.1.2))
    (Set.finite_range _).bddAbove ⟨(i, k), h⟩

section TopBid

variable [Nonempty ι]

theorem le_topBid (β w : ι → ℝ) (i : ι) : β i * w i ≤ topBid β w :=
  le_sup' (fun i => β i * w i) (mem_univ i)

theorem topBid_le {c : ℝ} (h : ∀ i, β i * w i ≤ c) : topBid β w ≤ c :=
  sup'_le _ _ fun i _ => h i

theorem exists_topBid_eq (β w : ι → ℝ) : ∃ i, β i * w i = topBid β w := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty fun i => β i * w i
  exact ⟨i, hi.symm⟩

theorem topBid_nonneg (hβ : ∀ i, 0 ≤ β i) (hw : ∀ i, 0 ≤ w i) : 0 ≤ topBid β w :=
  let ⟨i⟩ := ‹Nonempty ι›
  (mul_nonneg (hβ i) (hw i)).trans (le_topBid β w i)

/-- [The highest bid scales with the multipliers](goal) by a factor [`c ≥ 0`](hyp:hc). -/
theorem topBid_smul {c : ℝ} (hc : 0 ≤ c) (β w : ι → ℝ) : topBid (c • β) w = c * topBid β w := by
  refine le_antisymm (topBid_le fun i => ?_) ?_
  · rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_topBid β w i) hc
  · obtain ⟨i, hi⟩ := exists_topBid_eq β w
    rw [← hi, ← mul_assoc]
    exact le_topBid (c • β) w i

/-- With [positive multipliers](hyp:hβ) and [nonnegative values](hyp:hw), [a highest bid of zero
means that nobody wants the item](goal). -/
theorem eq_zero_of_topBid_nonpos (hβ : ∀ i, 0 < β i) (hw : ∀ i, 0 ≤ w i)
    (h : topBid β w ≤ 0) : w = 0 := by
  funext i
  refine le_antisymm (not_lt.mp fun hi => ?_) (hw i)
  exact absurd ((le_topBid β w i).trans h) (not_le.mpr (mul_pos (hβ i) hi))

@[simp] theorem topBid_zero_right (β : ι → ℝ) : topBid β 0 = 0 := by
  simp [topBid]

omit [Nonempty ι] in
private theorem bid_sub_le (hw : ∀ i, 0 ≤ w i) (hV : ∀ i, w i ≤ V) (β β' : ι → ℝ) (i : ι) :
    β' i * w i ≤ β i * w i + ‖β' - β‖ * V := by
  have h1 : β' i - β i ≤ ‖β' - β‖ := (le_abs_self _).trans (norm_le_pi_norm (β' - β) i)
  nlinarith [mul_le_mul h1 (hV i) (hw i) (norm_nonneg _)]

/-- **The highest bid is Lipschitz.** For [values in `[0, V]`](hyp:hw,hV),
[`|topBid β' w − topBid β w| ≤ V ‖β' − β‖_∞`](goal). -/
theorem abs_topBid_sub_le (hw : ∀ i, 0 ≤ w i) (hV : ∀ i, w i ≤ V) (β β' : ι → ℝ) :
    |topBid β' w - topBid β w| ≤ V * ‖β' - β‖ := by
  have key : ∀ γ γ' : ι → ℝ, topBid γ' w ≤ topBid γ w + ‖γ' - γ‖ * V := fun γ γ' =>
    topBid_le fun i => (bid_sub_le hw hV γ γ' i).trans (by gcongr; exact le_topBid γ w i)
  have h1 := key β β'
  have h2 := key β' β
  rw [norm_sub_rev] at h2
  rw [abs_le]
  constructor <;> linarith

/-- [A winner's bid is at least the gap above every other bid](goal). -/
theorem bid_add_bidGap_le {j k : ι} (hj : β j * w j = topBid β w) (hk : k ≠ j) :
    β k * w k + bidGap β w ≤ β j * w j := by
  have h := min_bid_le_secondBid β w hk
  rw [min_eq_left (hj ▸ le_topBid β w k)] at h
  rw [bidGap, hj]
  linarith

/-- If [every other bid is at least `c` below buyer `j`'s](hyp:h) and [`c` is at most that
bid](hyp:hc), [the gap is at least `c`](goal). -/
theorem le_bidGap {j : ι} {c : ℝ} (hc : c ≤ β j * w j)
    (h : ∀ k, k ≠ j → β k * w k + c ≤ β j * w j) : c ≤ bidGap β w := by
  have h1 := le_topBid β w j
  have h2 : secondBid β w ≤ β j * w j - c := by
    refine secondBid_le (by linarith) fun i k hik => ?_
    by_cases hi : i = j
    · exact (min_le_right _ _).trans (by linarith [h k (fun hk => hik (hi.trans hk.symm))])
    · exact (min_le_left _ _).trans (by linarith [h i hi])
  rw [bidGap]
  linarith

theorem bidGap_nonneg (hβ : ∀ i, 0 ≤ β i) (hw : ∀ i, 0 ≤ w i) : 0 ≤ bidGap β w := by
  obtain ⟨j, hj⟩ := exists_topBid_eq β w
  refine le_bidGap (j := j) (mul_nonneg (hβ j) (hw j)) fun k _ => ?_
  rw [add_zero, hj]
  exact le_topBid β w k

theorem bidGap_le_topBid (hβ : ∀ i, 0 ≤ β i) (hw : ∀ i, 0 ≤ w i) : bidGap β w ≤ topBid β w :=
  sub_le_self _ (secondBid_nonneg hβ hw)

/-- For [nonnegative multipliers](hyp:hβ) and [values](hyp:hw), [the gap is positive exactly when
the highest bid is positive and no two buyers make it](goal). -/
theorem bidGap_pos_iff (hβ : ∀ i, 0 ≤ β i) (hw : ∀ i, 0 ≤ w i) :
    0 < bidGap β w ↔ 0 < topBid β w ∧
      ∀ i k, i ≠ k → ¬ (β i * w i = topBid β w ∧ β k * w k = topBid β w) := by
  constructor
  · intro h
    refine ⟨h.trans_le (bidGap_le_topBid hβ hw), fun i k hik ⟨hi, hk⟩ => ?_⟩
    have := bid_add_bidGap_le hi hik.symm
    rw [hi, hk] at this
    linarith
  · rintro ⟨h0, h⟩
    obtain ⟨j, hj⟩ := exists_topBid_eq β w
    have hlt : secondBid β w < topBid β w := by
      rcases isEmpty_or_nonempty {p : ι × ι // p.1 ≠ p.2} with he | he
      · rwa [secondBid, Real.iSup_of_isEmpty]
      · obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite
          (f := fun p : {p : ι × ι // p.1 ≠ p.2} =>
            min (β p.1.1 * w p.1.1) (β p.1.2 * w p.1.2))
        rw [secondBid, ← hp]
        by_contra hge
        rw [not_lt, le_min_iff] at hge
        exact h _ _ p.2 ⟨le_antisymm (le_topBid β w _) hge.1, le_antisymm (le_topBid β w _) hge.2⟩
    rw [bidGap]
    linarith

/-- **Winners persist (Liao and Kroer 2024, Lemma EC.1, first bullet, corrected).** For [values in
`[0, V]`](hyp:hw,hV) and [a highest bidder `j` at `β`](hyp:hj), if
[`‖β' − β‖_∞ < bidGap β w / (2 V)`](hyp:h), then [`j` is the only highest bidder at `β'`](goal). The
paper prints `bidGap / V`. -/
theorem bid_lt_of_dist_lt (hw : ∀ i, 0 ≤ w i) (hV : ∀ i, w i ≤ V) {j : ι}
    (hj : β j * w j = topBid β w) (h : 2 * V * ‖β' - β‖ < bidGap β w) {k : ι} (hk : k ≠ j) :
    β' k * w k < β' j * w j := by
  have h1 := bid_sub_le hw hV β β' k
  have h2 := bid_sub_le hw hV β' β j
  rw [norm_sub_rev] at h2
  have h3 := bid_add_bidGap_le hj hk
  linarith

theorem topBid_eq_of_forall_lt {j : ι} (h : ∀ k, k ≠ j → β k * w k < β j * w j) :
    topBid β w = β j * w j := by
  refine le_antisymm (topBid_le fun k => ?_) (le_topBid β w j)
  by_cases hk : k = j
  · rw [hk]
  · exact (h k hk).le

/-! ### Subgradients -/

/-- [`g` is a subgradient of `β ↦ topBid β w` at `β`](goal). -/
def IsTopBidSubgradient (β w g : ι → ℝ) : Prop :=
  ∀ β' : ι → ℝ, topBid β w + ∑ i, g i * (β' i - β i) ≤ topBid β' w

/-- [Subgradients are monotone](goal): `⟨g' − g, β' − β⟩ ≥ 0`. -/
theorem IsTopBidSubgradient.monotone (h : IsTopBidSubgradient β w g)
    (h' : IsTopBidSubgradient β' w g') : 0 ≤ ∑ i, (g' i - g i) * (β' i - β i) := by
  have h1 := h β'
  have h2 := h' β
  have e : ∑ i, (g' i - g i) * (β' i - β i) =
      -(∑ i, g i * (β' i - β i)) - ∑ i, g' i * (β i - β' i) := by
    rw [← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith

/-- **An allocation to highest bidders is a subgradient.** For [positive multipliers](hyp:hβ) and
[nonnegative values](hyp:hw), let [shares `x ≥ 0` of total at most `1`](hyp:hx,hx1) go [only to
highest bidders](hyp:hwin), and [use up every item with a positive price](hyp:hsum). Then
[`i ↦ x i * w i` is a subgradient of the highest bid at `β`](goal). -/
theorem isTopBidSubgradient_of_allocation {x : ι → ℝ} (hβ : ∀ i, 0 < β i) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) (hwin : ∀ i, 0 < x i → β i * w i = topBid β w)
    (hsum : 0 < topBid β w → ∑ i, x i = 1) :
    IsTopBidSubgradient β w fun i => x i * w i := by
  intro β'
  rcases (topBid_nonneg (fun i => (hβ i).le) hw).eq_or_lt with h0 | h0
  · have : w = 0 := eq_zero_of_topBid_nonpos hβ hw h0.symm.le
    subst this
    simp
  · have h1 : ∑ i, x i * w i * β i = topBid β w := by
      rw [← one_mul (topBid β w), ← hsum h0, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rcases (hx i).eq_or_lt with hi | hi
      · rw [← hi]; ring
      · rw [← hwin i hi]; ring
    have h2 : ∑ i, x i * w i * β' i ≤ topBid β' w := by
      rw [← one_mul (topBid β' w), ← hsum h0, sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [mul_assoc, mul_comm (w i)]
      exact mul_le_mul_of_nonneg_left (le_topBid β' w i) (hx i)
    simp only [mul_sub, sum_sub_distrib]
    linarith

/-- For [values in `[0, V]`](hyp:hw,hV), [a subgradient of the highest bid](hyp:h) [has
nonnegative coordinates whose sum is at most `V`](goal). -/
theorem IsTopBidSubgradient.nonneg_and_sum_le (hw : ∀ i, 0 ≤ w i) (hV : ∀ i, w i ≤ V)
    (h : IsTopBidSubgradient β w g) : (∀ i, 0 ≤ g i) ∧ ∑ i, g i ≤ V := by
  classical
  constructor
  · intro i
    have h1 := h (Function.update β i (β i - 1))
    have h2 : topBid (Function.update β i (β i - 1)) w ≤ topBid β w := topBid_le fun k => by
      refine le_trans ?_ (le_topBid β w k)
      by_cases hk : k = i
      · subst hk; simp only [Function.update_self]; nlinarith [hw k]
      · rw [Function.update_of_ne hk]
    have h3 : ∑ k, g k * (Function.update β i (β i - 1) k - β k) = -g i := by
      rw [sum_eq_single i (fun k _ hk => by rw [Function.update_of_ne hk]; ring) (by simp)]
      simp
    linarith
  · have h1 := h fun i => β i + 1
    have h2 : topBid (fun i => β i + 1) w ≤ topBid β w + V := topBid_le fun k => by
      have := le_topBid β w k
      have := hV k
      linarith [add_mul (β k) 1 (w k)]
    simp only [add_sub_cancel_left, mul_one] at h1
    linarith

theorem IsTopBidSubgradient.le (hw : ∀ i, 0 ≤ w i) (hV : ∀ i, w i ≤ V)
    (h : IsTopBidSubgradient β w g) (i : ι) : g i ≤ V :=
  (single_le_sum (fun k _ => (h.nonneg_and_sum_le hw hV).1 k) (mem_univ i)).trans
    (h.nonneg_and_sum_le hw hV).2

omit [Fintype ι] [Nonempty ι] in
/-- [With a single highest bidder `j`, the gradient is `w j e_j`](goal). -/
theorem topBidGrad_eq_single [DecidableEq ι] {j : ι} (h : ∀ k, k ≠ j → β k * w k < β j * w j) :
    topBidGrad β w = Pi.single j (w j) := by
  funext i
  by_cases hi : i = j
  · subst hi
    rw [Pi.single_eq_same, topBidGrad, ite_eq_left h]
  · rw [Pi.single_eq_of_ne hi, topBidGrad, ite_eq_right]
    exact fun h' => lt_asymm (h i hi) (h' j (Ne.symm hi))

omit [Nonempty ι] in
theorem sum_topBidGrad_le (hV0 : 0 ≤ V) (hV : ∀ i, w i ≤ V) :
    ∑ i, topBidGrad β w i ≤ V := by
  classical
  by_cases h : ∃ j, ∀ k, k ≠ j → β k * w k < β j * w j
  · obtain ⟨j, hj⟩ := h
    rw [topBidGrad_eq_single hj, sum_pi_single' j]
    simpa using hV j
  · push Not at h
    refine (sum_eq_zero fun i _ => ?_).trans_le hV0
    rw [topBidGrad, ite_eq_right]
    obtain ⟨k, hk, hk'⟩ := h i
    exact fun h' => (h' k hk).not_ge hk'

/-- **The subgradient is unique near a point with a gap.** For [values in `[0, V]`](hyp:hw,hV) and
[a subgradient `g` at `β'`](hyp:hg) with [`2 V ‖β' − β‖_∞ < bidGap β w`](hyp:h), [`g` is the
gradient at `β`](goal). -/
theorem IsTopBidSubgradient.eq_topBidGrad (hw : ∀ i, 0 ≤ w i) (hV : ∀ i, w i ≤ V)
    (hg : IsTopBidSubgradient β' w g) (h : 2 * V * ‖β' - β‖ < bidGap β w) :
    g = topBidGrad β w := by
  classical
  obtain ⟨j, hj⟩ := exists_topBid_eq β w
  have hV0 : 0 ≤ V := (hw j).trans (hV j)
  have h0 : ∀ k, k ≠ j → β k * w k < β j * w j := fun k hk =>
    bid_lt_of_dist_lt hw hV hj (by
      rw [sub_self, norm_zero, mul_zero]
      exact (by positivity : (0 : ℝ) ≤ 2 * V * ‖β' - β‖).trans_lt h) hk
  have h' : ∀ k, k ≠ j → β' k * w k < β' j * w j := fun k hk => bid_lt_of_dist_lt hw hV hj h hk
  rw [topBidGrad_eq_single h0]
  -- a step `s` that keeps `j` the winner in both directions
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, 0 < s ∧ 2 * V * (‖β' - β‖ + s) < bidGap β w := by
    refine ⟨(bidGap β w - 2 * V * ‖β' - β‖) / (2 * (2 * V + 1)), by
      apply div_pos <;> linarith, ?_⟩
    have hd : 0 < bidGap β w - 2 * V * ‖β' - β‖ := by linarith
    have : 2 * V * ((bidGap β w - 2 * V * ‖β' - β‖) / (2 * (2 * V + 1))) <
        bidGap β w - 2 * V * ‖β' - β‖ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have key : ∀ (i : ι) (r : ℝ), |r| ≤ s → g i * r ≤ (if i = j then w j else 0) * r := by
    intro i r hr
    have hn : ‖Function.update β' i (β' i + r) - β‖ ≤ ‖β' - β‖ + s := by
      have e : Function.update β' i (β' i + r) - β = (β' - β) + Pi.single i r := by
        funext k
        by_cases hk : k = i
        · subst hk; simp; ring
        · simp [hk]
      rw [e]
      refine (norm_add_le _ _).trans (by gcongr; rw [Pi.norm_single]; exact hr)
    have hw' : ∀ k, k ≠ j → Function.update β' i (β' i + r) k * w k <
        Function.update β' i (β' i + r) j * w j := fun k hk =>
      bid_lt_of_dist_lt hw hV hj (by
        refine lt_of_le_of_lt ?_ hs'
        gcongr) hk
    have h1 := hg (Function.update β' i (β' i + r))
    rw [topBid_eq_of_forall_lt hw', topBid_eq_of_forall_lt h',
      sum_eq_single i (fun k _ hk => by rw [Function.update_of_ne hk]; ring) (by simp)] at h1
    simp only [Function.update_self, add_sub_cancel_left] at h1
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self, ite_true] at h1 ⊢
      linarith
    · rw [Function.update_of_ne (Ne.symm hi)] at h1
      simp only [hi, ite_false]
      linarith
  funext i
  have h1 := key i s (abs_of_pos hs).le
  have h2 := key i (-s) (by rw [abs_neg, abs_of_pos hs])
  have h3 : (Pi.single j (w j) : ι → ℝ) i = if i = j then w j else 0 := by
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  rw [h3]
  refine le_antisymm (le_of_mul_le_mul_right h1 hs) (le_of_mul_le_mul_right ?_ hs)
  linarith

/-- With [a positive gap](hyp:h), [the gradient is a subgradient](goal). -/
theorem isTopBidSubgradient_topBidGrad (hβ : ∀ i, 0 < β i) (hw : ∀ i, 0 ≤ w i)
    (h : 0 < bidGap β w) : IsTopBidSubgradient β w (topBidGrad β w) := by
  classical
  obtain ⟨j, hj⟩ := exists_topBid_eq β w
  have h0 : ∀ k, k ≠ j → β k * w k < β j * w j := fun k hk => by
    linarith [bid_add_bidGap_le hj hk]
  have := isTopBidSubgradient_of_allocation (x := Pi.single j 1) hβ hw
    (fun i => by by_cases hi : i = j <;> simp [hi])
    (fun i hi => by
      by_cases hij : i = j
      · rw [hij, hj]
      · simp [hij] at hi)
    (fun _ => by simp)
  convert this using 1
  rw [topBidGrad_eq_single h0]
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi]

omit [Nonempty ι] in
/-- Two vectors with nonnegative coordinates and sums at most `V` differ by at most `2 V` in the
`ℓ¹` norm. -/
theorem sum_abs_sub_le_two_mul (h : ∀ i, 0 ≤ g i) (h1 : ∑ i, g i ≤ V) (h' : ∀ i, 0 ≤ g' i)
    (h1' : ∑ i, g' i ≤ V) : ∑ i, |g' i - g i| ≤ 2 * V := by
  calc ∑ i, |g' i - g i| ≤ ∑ i, (g' i + g i) := sum_le_sum fun i _ => by
        rw [abs_le]; constructor <;> linarith [h i, h' i]
    _ ≤ 2 * V := by rw [sum_add_distrib]; linarith

/-- **Selection bound.** For [values in `[0, V]`](hyp:hw,hV) and [any subgradient `g` at
`β'`](hyp:hg), [the `ℓ¹` distance from `g` to the gradient at `β` is at most `2 V` if the gap at `β`
is at most `2 V ‖β' − β‖_∞`, and `0` otherwise](goal). Ties at `β'` are allowed. -/
theorem IsTopBidSubgradient.sum_abs_sub_topBidGrad_le (hw : ∀ i, 0 ≤ w i) (hV : ∀ i, w i ≤ V)
    (hg : IsTopBidSubgradient β' w g) :
    ∑ i, |g i - topBidGrad β w i| ≤
      if bidGap β w ≤ 2 * V * ‖β' - β‖ then 2 * V else 0 := by
  split_ifs with h
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact sum_abs_sub_le_two_mul (topBidGrad_nonneg hw)
      (sum_topBidGrad_le ((hw i).trans (hV i)) hV)
      (hg.nonneg_and_sum_le hw hV).1 (hg.nonneg_and_sum_le hw hV).2
  · rw [hg.eq_topBidGrad hw hV (not_le.mp h)]
    simp

/-- **Subgradients are Lipschitz with constant of order `1 / bidGap` (Liao and Kroer 2024,
Lemma EC.1, second bullet).** For [values in `[0, V]`](hyp:hw,hV), [a positive gap at
`β`](hyp:h0), and [subgradients at `β` and `β'`](hyp:hg,hg'), [the `ℓ¹` distance of the subgradients
is at most `(4 V² / bidGap β w) ‖β' − β‖_∞`](goal). -/
theorem IsTopBidSubgradient.sum_abs_sub_le (hw : ∀ i, 0 ≤ w i) (hV : ∀ i, w i ≤ V)
    (h0 : 0 < bidGap β w) (hg : IsTopBidSubgradient β w g)
    (hg' : IsTopBidSubgradient β' w g') :
    ∑ i, |g' i - g i| ≤ 4 * V ^ 2 / bidGap β w * ‖β' - β‖ := by
  have hb := hg'.sum_abs_sub_topBidGrad_le (β := β) hw hV
  rw [← hg.eq_topBidGrad hw hV (β := β) (by simpa using h0)] at hb
  refine hb.trans ?_
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hV0 : 0 ≤ V := (hw i).trans (hV i)
  split_ifs with h
  · rw [div_mul_eq_mul_div, le_div_iff₀ h0]
    nlinarith
  · positivity

/-- **Lemma EC.1, second bullet, in the norms the paper uses.** Under the hypotheses of
`IsTopBidSubgradient.sum_abs_sub_le`, [`‖g' − g‖₂ ≤ (6 V² / bidGap β w) ‖β' − β‖₂`](goal). -/
theorem IsTopBidSubgradient.norm_sub_le (hw : ∀ i, 0 ≤ w i) (hV : ∀ i, w i ≤ V)
    (h0 : 0 < bidGap β w) (hg : IsTopBidSubgradient β w g)
    (hg' : IsTopBidSubgradient β' w g') :
    √(∑ i, (g' i - g i) ^ 2) ≤ 6 * V ^ 2 * (1 / bidGap β w) * √(∑ i, (β' i - β i) ^ 2) := by
  have h1 : √(∑ i, (g' i - g i) ^ 2) ≤ ∑ i, |g' i - g i| := by
    refine Real.sqrt_le_iff.mpr ⟨sum_nonneg fun i _ => abs_nonneg _, ?_⟩
    calc ∑ i, (g' i - g i) ^ 2 = ∑ i, |g' i - g i| ^ 2 := by simp only [sq_abs]
      _ ≤ (∑ i, |g' i - g i|) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
  have h2 : ‖β' - β‖ ≤ √(∑ i, (β' i - β i) ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => (β' i - β i) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
  refine h1.trans ((hg.sum_abs_sub_le hw hV h0 hg').trans ?_)
  have h3 : 4 * V ^ 2 / bidGap β w ≤ 6 * V ^ 2 * (1 / bidGap β w) := by
    rw [mul_one_div]; gcongr; norm_num
  gcongr

end TopBid

end ExperimentLib.Economics
