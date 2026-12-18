module

public import ExperimentLib.Economics.Market.EisenbergGale
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Smoothness of first-price revenue and ties

In a finite first-price pacing market the revenue `f(β) = ∑_j max_i βᵢ v_ij` is a convex,
piecewise-linear function of the multipliers. Near `β` it is linear exactly when no
positive-price item has two highest bidders, and a tie makes it non-differentiable at `β`. So a
smoothness condition such as "`f` is twice continuously differentiable near `β`" (the SMO
condition of Liao and Kroer) implies `NoTies v β`.

## Main results

* `auctionPrice_weight`: folding a nonnegative supply weight into the values scales the price.
* `auctionPrice_eventually_eq_of_lt`, `hasDerivAt_auctionPrice_line`: with a unique highest
  bidder `w`, the price of an item is `β'_w v_wj` near `β`, so its partial derivative in
  coordinate `i` is `v_wj` if `i = w` and `0` otherwise.
* `noTies_of_differentiableAt`: if `f` is differentiable at `β > 0` (values nonnegative), there
  are no ties at `β`.

## References

* [liao2023statistical] Liao and Kroer, "Statistical Inference and A/B Testing for First-Price
  Pacing Equilibria" (ICML 2023).
-/

open Finset Filter Topology

@[expose] public section

namespace ExperimentLib.Economics

variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J]
variable {v : ι → J → ℝ} {β : ι → ℝ}

omit [Fintype J] in
/-- [Folding a weight `w_j ≥ 0` into the values scales the price by `w_j`](goal)
([`w_j ≥ 0`](hyp:hw)). -/
theorem auctionPrice_weight (w : J → ℝ) {j : J} (hw : 0 ≤ w j) :
    auctionPrice (fun i j => v i j * w j) β j = w j * auctionPrice v β j := by
  rw [auctionPrice, auctionPrice, mul₀_sup' hw]
  congr 1
  funext i
  ring

/-- [Folding nonnegative weights into the values gives revenue `∑_j w_j max_i βᵢ v_ij`](goal)
([`w ≥ 0`](hyp:hw)). -/
theorem auctionRevenue_weight (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    auctionRevenue (fun i j => v i j * w j) β = ∑ j, w j * auctionPrice v β j :=
  sum_congr rfl fun j _ => auctionPrice_weight w (hw j)

omit [Fintype J] in
/-- **Local winner formula.** If [bidder `w` attains the price of item `j`](hyp:hw) and
[every other bid is strictly lower](hyp:hlt), then [near `β` the price is `β'_w v_wj`](goal). -/
theorem auctionPrice_eventually_eq_of_lt {j : J} {w : ι}
    (hw : β w * v w j = auctionPrice v β j)
    (hlt : ∀ k, k ≠ w → β k * v k j < auctionPrice v β j) :
    ∀ᶠ β' in 𝓝 β, auctionPrice v β' j = β' w * v w j := by
  have hev : ∀ᶠ β' in 𝓝 β, ∀ k, k ≠ w → β' k * v k j < β' w * v w j := by
    rw [eventually_all]
    intro k
    by_cases hk : k = w
    · exact Eventually.of_forall fun _ h' => absurd hk h'
    · have hl : β k * v k j < β w * v w j := by rw [hw]; exact hlt k hk
      have c1 : ContinuousAt (fun β' : ι → ℝ => β' k * v k j) β :=
        ((continuous_apply k).mul continuous_const).continuousAt
      have c2 : ContinuousAt (fun β' : ι → ℝ => β' w * v w j) β :=
        ((continuous_apply w).mul continuous_const).continuousAt
      exact (c1.eventually_lt c2 hl).mono fun _ h' _ => h'
  refine hev.mono fun β' hβ' => le_antisymm (sup'_le _ _ fun k _ => ?_) (le_auctionPrice v β' w j)
  by_cases hk : k = w
  · rw [hk]
  · exact (hβ' k hk).le

omit [Fintype J] in
/-- **The gradient of the highest bid.** If bidder `w` is the unique highest bidder on item `j`
at `β`, the map `β' ↦ max_i β'ᵢ vᵢⱼ` is differentiable at `β`, with derivative
`β' ↦ v_wj β'_w`: its gradient is `v_wj e_w`. -/
theorem hasFDerivAt_auctionPrice {j : J} {w : ι}
    (hw : β w * v w j = auctionPrice v β j)
    (hlt : ∀ k, k ≠ w → β k * v k j < auctionPrice v β j) :
    HasFDerivAt (fun β' => auctionPrice v β' j)
      (v w j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) w) β := by
  have hl : HasFDerivAt (fun β' : ι → ℝ => β' w * v w j)
      (v w j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) w) β := by
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) w).hasFDerivAt (x := β)
    convert this.const_smul (v w j) using 1
    funext β'
    simp [mul_comm]
  exact hl.congr_of_eventuallyEq (auctionPrice_eventually_eq_of_lt hw hlt)

variable [DecidableEq ι]

omit [Fintype J] in
/-- **Gradient of a price with a unique winner.** Under the hypotheses of
`auctionPrice_eventually_eq_of_lt`, [the derivative of `t ↦ p_j(β with βᵢ := t)` at `βᵢ` is
`v_wj` if `i = w` and `0` otherwise](goal): `∇_β max_k β_k v_kj = v_wj e_w`. -/
theorem hasDerivAt_auctionPrice_line {j : J} {w : ι}
    (hw : β w * v w j = auctionPrice v β j)
    (hlt : ∀ k, k ≠ w → β k * v k j < auctionPrice v β j) (i : ι) :
    HasDerivAt (fun t => auctionPrice v (Function.update β i t) j)
      (if i = w then v w j else 0) (β i) := by
  have hE := (tendsto_update β i).eventually (auctionPrice_eventually_eq_of_lt hw hlt)
  refine HasDerivAt.congr_of_eventuallyEq ?_ hE
  by_cases hiw : i = w
  · subst hiw
    simp only [Function.update_self, ite_true]
    simpa using (hasDerivAt_id (β i)).mul_const (v i j)
  · simp only [Function.update_of_ne (Ne.symm hiw), hiw, ite_false]
    exact hasDerivAt_const _ _

omit [Fintype J] in
/-- [A price whose values are all zero has zero partial derivatives](goal)
([all values of item `j` zero](hyp:h0)). -/
theorem hasDerivAt_auctionPrice_line_of_forall_eq_zero {j : J} (h0 : ∀ k, v k j = 0) (i : ι) :
    HasDerivAt (fun t => auctionPrice v (Function.update β i t) j) 0 (β i) := by
  have hc : (fun t => auctionPrice v (Function.update β i t) j) = fun _ => 0 := by
    funext t
    simp [auctionPrice, h0]
  rw [hc]
  exact hasDerivAt_const _ _

omit [DecidableEq ι] in
/-- **Differentiable revenue rules out ties.** For [nonnegative values](hyp:hv) and [positive
multipliers](hyp:hβ), if [the revenue `f(β) = ∑_j max_i βᵢ v_ij` is differentiable at
`β`](hyp:hd), then [no positive-price item has two highest bidders](goal). A tie between `i` and
`i'` on item `j` gives `f(β + t eᵢ) − f(β) − c t ≥ v_ij max(t, 0)` for a constant `c`, which has
a kink at `t = 0`. -/
theorem noTies_of_differentiableAt (hv : ∀ i j, 0 ≤ v i j) (hβ : ∀ i, 0 < β i)
    (hd : DifferentiableAt ℝ (auctionRevenue v) β) : NoTies v β := by
  classical
  intro j hp i i' hii' hi
  by_contra hcon
  have hi' : β i' * v i' j = auctionPrice v β j :=
    le_antisymm (le_auctionPrice v β i' j) (not_lt.mp hcon)
  -- a highest bidder `l j'` for every item, with `l j = i'`
  have hex : ∀ j', ∃ l, β l * v l j' = auctionPrice v β j' := fun j' => by
    obtain ⟨l, -, hl⟩ := exists_mem_eq_sup' (s := (univ : Finset ι)) univ_nonempty
      (fun k => β k * v k j')
    exact ⟨l, hl.symm⟩
  let l : J → ι := fun j' => if j' = j then i' else (hex j').choose
  have hl : ∀ j', β (l j') * v (l j') j' = auctionPrice v β j' := fun j' => by
    by_cases h : j' = j
    · subst h; simp only [l, ite_true]; exact hi'
    · simp only [l, h, ite_false]; exact (hex j').choose_spec
  set c : ℝ := ∑ j', if l j' = i then v i j' else 0 with hc
  let γ : ℝ → ι → ℝ := fun t => Function.update β i (β i + t)
  let g : ℝ → ℝ := fun t => auctionRevenue v (γ t)
  have hγ0 : γ 0 = β := by simp [γ]
  -- lower bound on each price along the line
  have hlow : ∀ t j', auctionPrice v β j' + t * (if l j' = i then v i j' else 0) ≤
      auctionPrice v (γ t) j' := fun t j' => by
    refine le_trans (le_of_eq ?_) (le_auctionPrice v (γ t) (l j') j')
    by_cases h : l j' = i
    · rw [← hl j', h]; simp [γ]; ring
    · simp [γ, h]; exact (hl j').symm
  have hlowj : ∀ t, auctionPrice v β j + max t 0 * v i j ≤ auctionPrice v (γ t) j := fun t => by
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht, zero_mul, add_zero]
      have := le_auctionPrice v (γ t) i' j
      simpa [γ, Function.update_of_ne (Ne.symm hii'), hi'] using this
    · rw [max_eq_left ht]
      have := le_auctionPrice v (γ t) i j
      simp only [γ, Function.update_self] at this
      nlinarith [hi]
  have hlj : l j = i' := by simp [l]
  have hbound : ∀ t, g 0 + t * c + max t 0 * v i j ≤ g t := fun t => by
    simp only [g, hγ0, auctionRevenue, hc, mul_sum]
    rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add _ _ (mem_univ j),
      ← sum_erase_add _ _ (mem_univ j)]
    have h1 : ∑ x ∈ univ.erase j, auctionPrice v β x +
        ∑ x ∈ univ.erase j, t * (if l x = i then v i x else 0) ≤
        ∑ x ∈ univ.erase j, auctionPrice v (γ t) x := by
      rw [← sum_add_distrib]; exact sum_le_sum fun x _ => hlow t x
    have h2 := hlowj t
    have h3 : (if l j = i then v i j else 0) = 0 := by simp [hlj, Ne.symm hii']
    rw [h3, mul_zero, add_zero]
    linarith
  -- `ψ t = g t − g 0 − t c` is differentiable at 0
  have hgd : DifferentiableAt ℝ g 0 := by
    have hline : HasDerivAt γ (Pi.single i 1) 0 := by
      rw [hasDerivAt_pi]
      intro k
      by_cases hk : k = i
      · subst hk; simpa [γ] using (hasDerivAt_id (0 : ℝ)).const_add (β k)
      · simpa [γ, Function.update_of_ne hk, hk] using hasDerivAt_const (0 : ℝ) (β k)
    have := hd
    rw [← hγ0] at this
    exact this.comp (0 : ℝ) hline.differentiableAt
  set ψ : ℝ → ℝ := fun t => g t - g 0 - t * c with hψ
  obtain ⟨d, hdψ⟩ : ∃ d, HasDerivAt ψ d 0 :=
    ⟨_, ((hgd.hasDerivAt.sub_const (g 0)).sub ((hasDerivAt_id 0).mul_const c))⟩
  have hψ0 : ψ 0 = 0 := by simp [hψ]
  have hψnn : ∀ t, 0 ≤ ψ t := fun t => by
    have := hbound t
    have : 0 ≤ max t 0 * v i j := mul_nonneg (le_max_right _ _) (hv i j)
    simp only [hψ]; linarith
  have hmin : IsLocalMin ψ 0 := Eventually.of_forall fun t => by rw [hψ0]; exact hψnn t
  have hd0 : d = 0 := hmin.hasDerivAt_eq_zero hdψ
  have hκ : 0 < v i j := by
    rw [← hi] at hp
    exact pos_of_mul_pos_right hp (hβ i).le
  -- the right slopes of `ψ` stay above `v_ij > 0`
  have hslope := hdψ.tendsto_slope_zero_right
  have hge : ∀ᶠ t in 𝓝[>] (0 : ℝ), v i j ≤ t⁻¹ • (ψ (0 + t) - ψ 0) :=
    eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => by
      rw [zero_add, hψ0, sub_zero, smul_eq_mul, le_inv_mul_iff₀ ht]
      have := hbound t
      rw [max_eq_left ht.le] at this
      simp only [hψ]; linarith
  have := ge_of_tendsto hslope hge
  rw [hd0] at this
  linarith

end ExperimentLib.Economics
