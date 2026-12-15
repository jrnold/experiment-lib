module

/-
Liu, Mao and Kang, "Trustworthy Online Marketplace Experimentation with Budget-split Design"
(arXiv 2012.08724), for one campaign `j`.

Members are a `Fintype U` with `N = card U`. `Y w i` is member `i`'s outcome when the whole
market gets treatment `w` (all treated or all control), and the estimand is
`τ = ∑ᵢ (Y true i − Y false i)` (eq. 2.2/3.3).

* `tauStar_nonpos` (Example 1): if the campaign already spends its whole budget under control
  and revenue is capped by the budget (eq. 2.1), the revenue effect is at most zero.
* `expNaive_sub_tauC` (Example 2): under a member-level completely randomized design
  (Definition 1) with `N₁` treated, the naive estimator (2.3) has bias
  `∑ᵢ [(Y_i(1, N₁ − 1) − Y_i(1, N − 1)) + (Y_i(0, 0) − Y_i(0, N₁))]`, where `Y_i(w, k)` is the
  outcome with own treatment `w` and `k` other members treated.
  `tauC_lt_expNaive` and `tauC_lt_expNaive_of_chain`: under diminishing returns the bias is
  positive (the cannibalization bias).
* `expBS_eq_tau` (Theorem 1, general): under Assumption 3 at `K = N₁` and `K = N − N₁`, the
  budget-split estimator (3.4) is unbiased for **any** bucket size `0 < N₁ < N` and **any** `p`.
  `expBS_eq_tau_half` is the paper's statement (`N₀ = N₁ = N/2`, `p = 1/2`).

Discrepancies with the paper.

* Theorem 1's conditions `N⁽⁰⁾ = N⁽¹⁾ = N/2` and `p = 1/2` are unnecessary. Each bucket's
  scaled sum is unbiased for its arm's total on its own (Assumption 3 at that bucket's size; the
  complement of a uniform `N₁`-subset is a uniform `(N − N₁)`-subset), so the estimator's mean
  is `p·τ + (1 − p)·τ = τ` for every real `p`. The equal split only lets Assumption 3 be used at
  one size `K = N/2` instead of two.
* Example 2's display (2.5) writes `|W₋ᵢ| = N₁ − 1` for control members too; a control member
  sees `N₁` treated others, and that is what is formalized.
* In chain (2.4) only two links matter: `Y_i(1, N − 1) ≤ Y_i(1, N₁ − 1)` and
  `Y_i(0, N₁) ≤ Y_i(0, 0)`, with one of them strict for some member. The middle link
  `Y_i(0, 0) < Y_i(1, N − 1)` (the treatment helps) plays no role in the sign of the bias, and
  weak monotonicity suffices once one inequality is strict (`tauC_lt_expNaive`).

Modelling choices. Expectations are finite averages: over `Finset.powersetCard K univ` for a
uniform `K`-subset, and `p·f(1) + (1 − p)·f(0)` for `W̃₁ ~ Bernoulli(p)` (independent of the
split). Restricted-campaign outcomes are `Yr w S i` (Definition 2 with Assumption 2): the
outcome of member `i` when the campaign is restricted to members `S` with budget `|S|B/N` and
every member of `S` gets `w`.
-/
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

open Finset

@[expose] public section

namespace ExperimentLib.LiuMaoKang

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Uniform random subsets -/

/-- For [a size `K`](hyp:K) and [a function of a member set](hyp:f), the [mean of `f` over a
uniformly random `K`-subset of the members](goal): the sum over `powersetCard K univ` divided
by `N choose K`. -/
noncomputable def avgSub (K : ℕ) (f : Finset U → ℝ) : ℝ :=
  (∑ S ∈ (univ : Finset U).powersetCard K, f S) / ((Fintype.card U).choose K : ℝ)

omit [DecidableEq U] in
/-- For [a size](hyp:K) and [two functions](hyp:f,g), [the subset mean is additive](goal). -/
theorem avgSub_add (K : ℕ) (f g : Finset U → ℝ) :
    avgSub K (fun S => f S + g S) = avgSub K f + avgSub K g := by
  unfold avgSub; rw [sum_add_distrib, add_div]

omit [DecidableEq U] in
/-- For [a size](hyp:K) and [two functions](hyp:f,g), [the subset mean commutes with
subtraction](goal). -/
theorem avgSub_sub (K : ℕ) (f g : Finset U → ℝ) :
    avgSub K (fun S => f S - g S) = avgSub K f - avgSub K g := by
  unfold avgSub; rw [sum_sub_distrib, sub_div]

omit [DecidableEq U] in
/-- For [a size](hyp:K), [a constant](hyp:c) and [a function](hyp:f), [the subset mean commutes
with scaling by `c`](goal). -/
theorem avgSub_const_mul (K : ℕ) (c : ℝ) (f : Finset U → ℝ) :
    avgSub K (fun S => c * f S) = c * avgSub K f := by
  unfold avgSub; rw [← mul_sum, mul_div_assoc]

omit [DecidableEq U] in
/-- For [a size](hyp:K) and [two functions](hyp:f,g) that [agree on every `K`-subset](hyp:h),
[their subset means agree](goal). -/
theorem avgSub_congr {K : ℕ} {f g : Finset U → ℝ}
    (h : ∀ S : Finset U, S.card = K → f S = g S) : avgSub K f = avgSub K g := by
  unfold avgSub
  congr 1
  exact sum_congr rfl fun S hS => h S (mem_powersetCard.mp hS).2

/-- **The complement of a uniform `K`-subset is a uniform `(N − K)`-subset.** For [a size
`K ≤ N`](hyp:hK) and [any function](hyp:f), [the mean of `f Sᶜ` over `K`-subsets is the mean
of `f` over `(N − K)`-subsets](goal). -/
theorem avgSub_compl {K : ℕ} (hK : K ≤ Fintype.card U) (f : Finset U → ℝ) :
    avgSub K (fun S => f Sᶜ) = avgSub (Fintype.card U - K) f := by
  unfold avgSub
  rw [Nat.choose_symm hK]
  congr 1
  refine sum_nbij' (fun S => Sᶜ) (fun T => Tᶜ) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_powersetCard] at hS ⊢
    exact ⟨subset_univ _, by rw [card_compl, hS.2]⟩
  · intro T hT
    simp only [mem_powersetCard] at hT ⊢
    refine ⟨subset_univ _, ?_⟩
    rw [card_compl, hT.2]
    omega
  · intro S _; simp
  · intro T _; simp
  · intro S _; rfl

/-- **Each member is in a `K/N` share of the `K`-subsets.** For [a size
`1 ≤ K ≤ N`](hyp:hK1,hKN) and [member values `g`](hyp:g), [the mean over uniform `K`-subsets
of `∑_{i∈S} g i` is `(K/N) ∑ᵢ g i`](goal). -/
theorem avgSub_sum_mem {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ Fintype.card U) (g : U → ℝ) :
    avgSub K (fun S => ∑ i ∈ S, g i) = (K / Fintype.card U) * ∑ i, g i := by
  set N := Fintype.card U with hNdef
  have hcount : ∀ i : U,
      (((univ : Finset U).powersetCard K).filter (fun S => i ∈ S)).card =
        (N - 1).choose (K - 1) := by
    intro i
    have h := card_filter_powersetCard_subset {i} (univ : Finset U) K (subset_univ _)
      (by simpa using hK1)
    simp only [singleton_subset_iff, card_singleton, card_univ] at h
    exact h
  have hswap : ∑ S ∈ (univ : Finset U).powersetCard K, ∑ i ∈ S, g i =
      ∑ i, g i * ((N - 1).choose (K - 1) : ℝ) := by
    calc ∑ S ∈ (univ : Finset U).powersetCard K, ∑ i ∈ S, g i
        = ∑ S ∈ (univ : Finset U).powersetCard K, ∑ i, if i ∈ S then g i else 0 := by
          refine sum_congr rfl fun S _ => ?_
          rw [sum_ite_mem, univ_inter]
      _ = ∑ i, ∑ S ∈ (univ : Finset U).powersetCard K, if i ∈ S then g i else 0 := sum_comm
      _ = ∑ i, g i * ((N - 1).choose (K - 1) : ℝ) := by
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_filter, sum_const, hcount i, nsmul_eq_mul, mul_comm]
  have hN : 1 ≤ N := le_trans hK1 hKN
  have hid : (N : ℝ) * ((N - 1).choose (K - 1) : ℝ) = (N.choose K : ℝ) * K := by
    have h := Nat.add_one_mul_choose_eq (N - 1) (K - 1)
    rw [Nat.sub_add_cancel hN, Nat.sub_add_cancel hK1] at h
    exact_mod_cast h
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hCpos : (0 : ℝ) < (N.choose K : ℝ) := by exact_mod_cast Nat.choose_pos hKN
  unfold avgSub
  rw [hswap, ← sum_mul, ← hNdef]
  field_simp
  linear_combination (∑ i, g i) * hid

/-! ### Example 1: full budget utilization -/

omit [DecidableEq U] in
/-- **Example 1 (full budget utilization).** For [revenue under each full-market
assignment](hyp:Ystar) and [a budget](hyp:B), if [treated revenue is capped by the
budget](hyp:hcap) (eq. 2.1) and [control revenue already spends it](hyp:hfull), then [the
revenue effect `τ* = ∑ᵢ (Y*_i(1) − Y*_i(0))` is at most zero](goal). -/
theorem tauStar_nonpos (Ystar : Bool → U → ℝ) (B : ℝ) (hcap : ∑ i, Ystar true i ≤ B)
    (hfull : ∑ i, Ystar false i = B) : ∑ i, (Ystar true i - Ystar false i) ≤ 0 := by
  rw [sum_sub_distrib]; linarith

/-! ### Example 2: cannibalization bias of the naive estimator -/

/-- For [outcomes `Yc w k i`](hyp:Yc) (member `i` with own treatment `w` and `k` other members
treated), the [global effect](goal) `∑ᵢ (Y_i(1, N − 1) − Y_i(0, 0))`: all treated against
none treated (eq. 2.2). -/
noncomputable def tauC (Yc : Bool → ℕ → U → ℝ) : ℝ :=
  ∑ i, (Yc true (Fintype.card U - 1) i - Yc false 0 i)

/-- For [outcomes `Yc`](hyp:Yc) and [the treated set `T`](hyp:T), the [naive member-level
estimator](goal) (2.3): `∑_{i∈T} Y_i/(N₁/N) − ∑_{i∉T} Y_i/(N₀/N)`, with `N₁ = |T|`. A treated
member sees `|T| − 1` treated others and a control member sees `|T|`. -/
noncomputable def naiveEst (Yc : Bool → ℕ → U → ℝ) (T : Finset U) : ℝ :=
  (∑ i ∈ T, Yc true (T.card - 1) i) / ((T.card : ℝ) / Fintype.card U)
    - (∑ i ∈ Tᶜ, Yc false T.card i) / ((Tᶜ.card : ℝ) / Fintype.card U)

/-- For [outcomes `Yc`](hyp:Yc) and [a number treated `N₁`](hyp:N1), the [mean of the naive
estimator under the completely randomized design with `N₁` treated](goal) (Definition 1): the
treated set is a uniform `N₁`-subset. -/
noncomputable def expNaive (Yc : Bool → ℕ → U → ℝ) (N1 : ℕ) : ℝ :=
  avgSub N1 (naiveEst Yc)

/-- For [a size `1 ≤ K ≤ N`](hyp:hK1,hKN) and [member values `g`](hyp:g), [the scaled sum
`∑_{i∈S} g i / (K/N)` over a uniform `K`-subset has mean `∑ᵢ g i`](goal). -/
theorem avgSub_scaled {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ Fintype.card U) (g : U → ℝ) :
    avgSub K (fun S => (∑ i ∈ S, g i) / ((K : ℝ) / Fintype.card U)) = ∑ i, g i := by
  have hK : (K : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    linarith
  have hN : (Fintype.card U : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast le_trans hK1 hKN
    linarith
  have hfun : (fun S : Finset U => (∑ i ∈ S, g i) / ((K : ℝ) / Fintype.card U)) =
      fun S => ((Fintype.card U : ℝ) / K) * ∑ i ∈ S, g i := by
    funext S; rw [div_div_eq_mul_div]; ring
  rw [hfun, avgSub_const_mul, avgSub_sum_mem hK1 hKN g]
  field_simp

/-- **Example 2, bias of the naive estimator.** For [outcomes `Yc`](hyp:Yc) and [a number
treated `1 ≤ N₁ ≤ N − 1`](hyp:hN1,hN1N), [the naive estimator's mean minus the global effect
is `∑ᵢ [(Y_i(1, N₁ − 1) − Y_i(1, N − 1)) + (Y_i(0, 0) − Y_i(0, N₁))]`](goal) (eq. 2.5, with
the control members' count of treated others corrected to `N₁`). -/
theorem expNaive_sub_tauC (Yc : Bool → ℕ → U → ℝ) {N1 : ℕ} (hN1 : 1 ≤ N1)
    (hN1N : N1 < Fintype.card U) :
    expNaive Yc N1 - tauC Yc = ∑ i, ((Yc true (N1 - 1) i - Yc true (Fintype.card U - 1) i)
      + (Yc false 0 i - Yc false N1 i)) := by
  set N := Fintype.card U with hNdef
  have hfirst : avgSub N1 (fun T => (∑ i ∈ T, Yc true (T.card - 1) i) / ((T.card : ℝ) / N))
      = ∑ i, Yc true (N1 - 1) i := by
    rw [avgSub_congr (g := fun T => (∑ i ∈ T, Yc true (N1 - 1) i) / ((N1 : ℝ) / N))
      (fun T hT => by rw [hT])]
    exact avgSub_scaled hN1 hN1N.le _
  have hsecond : avgSub N1 (fun T => (∑ i ∈ Tᶜ, Yc false T.card i) / ((Tᶜ.card : ℝ) / N))
      = ∑ i, Yc false N1 i := by
    rw [avgSub_congr (g := fun T => (fun S : Finset U =>
        (∑ i ∈ S, Yc false N1 i) / (((N - N1 : ℕ) : ℝ) / N)) Tᶜ)
      (fun T hT => by simp only; rw [hT, card_compl, hT])]
    exact (avgSub_compl hN1N.le _).trans (avgSub_scaled (by omega) (Nat.sub_le _ _) _)
  unfold expNaive naiveEst tauC
  rw [avgSub_sub, hfirst, hsecond, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- **Example 2 (cannibalization bias), weakest form.** For [outcomes `Yc`](hyp:Yc) and [a
number treated `1 ≤ N₁ ≤ N − 1`](hyp:hN1,hN1N), if [the treated outcome with all others
treated is at most the one with `N₁ − 1` others treated](hyp:hT), [the control outcome with
`N₁` others treated is at most the one with none](hyp:hC), and [one of these is strict for some
member](hyp:hstrict), then [the naive estimator overestimates the global effect](goal). -/
theorem tauC_lt_expNaive (Yc : Bool → ℕ → U → ℝ) {N1 : ℕ} (hN1 : 1 ≤ N1)
    (hN1N : N1 < Fintype.card U)
    (hT : ∀ i, Yc true (Fintype.card U - 1) i ≤ Yc true (N1 - 1) i)
    (hC : ∀ i, Yc false N1 i ≤ Yc false 0 i)
    (hstrict : ∃ i, Yc true (Fintype.card U - 1) i < Yc true (N1 - 1) i ∨
      Yc false N1 i < Yc false 0 i) :
    tauC Yc < expNaive Yc N1 := by
  have h := expNaive_sub_tauC Yc hN1 hN1N
  obtain ⟨j, hj⟩ := hstrict
  have hpos : 0 < ∑ i, ((Yc true (N1 - 1) i - Yc true (Fintype.card U - 1) i)
      + (Yc false 0 i - Yc false N1 i)) := by
    refine sum_pos' (fun i _ => ?_) ⟨j, mem_univ _, ?_⟩
    · linarith [hT i, hC i]
    · rcases hj with hj | hj <;> linarith [hT j, hC j]
  linarith

/-- **Example 2 (cannibalization bias), the paper's chain (2.4).** For [outcomes
`Yc`](hyp:Yc) and [a number treated `1 ≤ N₁ ≤ N − 1`](hyp:hN1,hN1N), if [each member's treated
outcome strictly decreases in the number of treated others](hyp:hT) and [so does its control
outcome](hyp:hC), on `0, …, N − 1`, then [the naive estimator has positive bias](goal). The
link `Y_i(0, 0) < Y_i(1, N − 1)` of (2.4) is not needed. -/
theorem tauC_lt_expNaive_of_chain (Yc : Bool → ℕ → U → ℝ) {N1 : ℕ} (hN1 : 1 ≤ N1)
    (hN1N : N1 < Fintype.card U)
    (hT : ∀ i, StrictAntiOn (fun k => Yc true k i) (Set.Iic (Fintype.card U - 1)))
    (hC : ∀ i, StrictAntiOn (fun k => Yc false k i) (Set.Iic (Fintype.card U - 1))) :
    tauC Yc < expNaive Yc N1 := by
  have hne : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  have hT' : ∀ i, Yc true (Fintype.card U - 1) i < Yc true (N1 - 1) i := fun i =>
    hT i (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr le_rfl) (by omega)
  have hC' : ∀ i, Yc false N1 i < Yc false 0 i := fun i =>
    hC i (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr (by omega)) (by omega)
  obtain ⟨j⟩ := hne
  exact tauC_lt_expNaive Yc hN1 hN1N (fun i => (hT' i).le) (fun i => (hC' i).le)
    ⟨j, Or.inl (hT' j)⟩

/-! ### Theorem 1: the budget-split estimator is unbiased -/

/-- For [full-market outcomes `Y`](hyp:Y), the [global effect](goal)
`τ = ∑ᵢ (Y_i(1) − Y_i(0))` (eq. 3.3). -/
noncomputable def tau (Y : Bool → U → ℝ) : ℝ :=
  ∑ i, (Y true i - Y false i)

/-- **Assumption 3 (stable system) at size `K`.** For [full-market outcomes `Y`](hyp:Y),
[restricted-campaign outcomes `Yr`](hyp:Yr) and [a size `K`](hyp:K), [for both arms the mean
per-member outcome of the campaign restricted to a uniform `K`-subset equals the full market's
mean per-member outcome](goal) (eq. 3.5).

`Yr w S i` is member `i`'s outcome when the campaign is proportionally restricted to the
members `S` with budget `|S|B/N` (Definition 2) and every member of `S` gets `w`. That it
depends only on `w` and `S`, not on the treatments outside `S`, is Assumption 2 (limited
interference). -/
def StableSystem (Y : Bool → U → ℝ) (Yr : Bool → Finset U → U → ℝ) (K : ℕ) : Prop :=
  ∀ w : Bool, (1 / (K : ℝ)) * avgSub K (fun S => ∑ i ∈ S, Yr w S i) =
    (1 / (Fintype.card U : ℝ)) * ∑ i, Y w i

/-- For [restricted-campaign outcomes `Yr`](hyp:Yr), [an arm `w`](hyp:w) and [a bucket
`S`](hyp:S), the [bucket's scaled total](goal) `∑_{i∈S} Yr w S i / (|S|/N)`. -/
noncomputable def bucketScaled (Yr : Bool → Finset U → U → ℝ) (w : Bool) (S : Finset U) : ℝ :=
  (∑ i ∈ S, Yr w S i) / ((S.card : ℝ) / Fintype.card U)

/-- The [real indicator](goal) of [a Boolean](hyp:b). -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- For [restricted-campaign outcomes `Yr`](hyp:Yr), [bucket 1's member set `S`](hyp:S) (bucket
0 is `Sᶜ`) and [bucket 1's treatment `W̃₁`](hyp:w1) (`W̃₀ = 1 − W̃₁`), the [budget-split
estimator](goal) (3.4): `∑_l [W̃_l · Ŷ_l(1) − (1 − W̃_l) · Ŷ_l(0)]` with `Ŷ_l(w)` bucket `l`'s
scaled total. -/
noncomputable def estBS (Yr : Bool → Finset U → U → ℝ) (S : Finset U) (w1 : Bool) : ℝ :=
  (bit w1 * bucketScaled Yr true S - (1 - bit w1) * bucketScaled Yr false S)
    + (bit (!w1) * bucketScaled Yr true Sᶜ - (1 - bit (!w1)) * bucketScaled Yr false Sᶜ)

/-- For [restricted-campaign outcomes `Yr`](hyp:Yr), [bucket 1's size `N₁`](hyp:N1) and [the
treatment probability `p`](hyp:p), the [mean of the budget-split estimator](goal) when bucket
1 is a uniform `N₁`-subset and `W̃₁ ~ Bernoulli(p)` independently. -/
noncomputable def expBS (Yr : Bool → Finset U → U → ℝ) (N1 : ℕ) (p : ℝ) : ℝ :=
  p * avgSub N1 (fun S => estBS Yr S true) + (1 - p) * avgSub N1 (fun S => estBS Yr S false)

omit [DecidableEq U] in
/-- For [outcomes](hyp:Y,Yr) satisfying [Assumption 3 at size `K`](hyp:h) in [a nonempty
market](hyp:hN), [a uniform `K`-bucket's scaled total has mean `∑ᵢ Y_i(w)`](goal). -/
theorem avgSub_bucketScaled {Y : Bool → U → ℝ} {Yr : Bool → Finset U → U → ℝ} {K : ℕ}
    (hN : (Fintype.card U : ℝ) ≠ 0) (h : StableSystem Y Yr K) (w : Bool) :
    avgSub K (bucketScaled Yr w) = ∑ i, Y w i := by
  rw [avgSub_congr (g := fun S => ((Fintype.card U : ℝ) / K) * ∑ i ∈ S, Yr w S i)
    (fun S hS => by unfold bucketScaled; rw [hS, div_div_eq_mul_div]; ring),
    avgSub_const_mul]
  calc (Fintype.card U : ℝ) / K * avgSub K (fun S => ∑ i ∈ S, Yr w S i)
      = (Fintype.card U : ℝ) * ((1 / (K : ℝ)) * avgSub K (fun S => ∑ i ∈ S, Yr w S i)) := by
        ring
    _ = ∑ i, Y w i := by rw [h w]; field_simp

/-- **Theorem 1, general form.** For [full-market outcomes `Y`](hyp:Y) and [restricted-campaign
outcomes `Yr`](hyp:Yr), with [bucket 1 of any size `0 < N₁ < N`](hyp:hN1,hN1N) and [any
treatment probability `p`](hyp:p), if [Assumption 3 holds at `K = N₁`](hyp:h1) and [at
`K = N − N₁`](hyp:h0), then [the budget-split estimator is unbiased: `E[τ̂] = τ`](goal). The
paper's `N⁽⁰⁾ = N⁽¹⁾ = N/2` and `p = 1/2` are not needed. -/
theorem expBS_eq_tau (Y : Bool → U → ℝ) (Yr : Bool → Finset U → U → ℝ) {N1 : ℕ}
    (hN1 : 0 < N1) (hN1N : N1 < Fintype.card U) (h1 : StableSystem Y Yr N1)
    (h0 : StableSystem Y Yr (Fintype.card U - N1)) (p : ℝ) :
    expBS Yr N1 p = tau Y := by
  have hN : (Fintype.card U : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast (show 1 ≤ Fintype.card U by omega)
    linarith
  have hc : ∀ w, avgSub N1 (fun S => bucketScaled Yr w Sᶜ) = ∑ i, Y w i := fun w => by
    rw [avgSub_compl hN1N.le (bucketScaled Yr w)]
    exact avgSub_bucketScaled hN h0 w
  have ht : avgSub N1 (fun S => estBS Yr S true) =
      avgSub N1 (fun S => bucketScaled Yr true S - bucketScaled Yr false Sᶜ) := by
    congr 1; funext S
    simp only [estBS, bit, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; ring
  have hf : avgSub N1 (fun S => estBS Yr S false) =
      avgSub N1 (fun S => bucketScaled Yr true Sᶜ - bucketScaled Yr false S) := by
    congr 1; funext S
    simp only [estBS, bit, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; ring
  unfold expBS tau
  rw [ht, hf, avgSub_sub, avgSub_sub, hc, hc, avgSub_bucketScaled hN h1,
    avgSub_bucketScaled hN h1, sum_sub_distrib]
  ring

/-- **Theorem 1 (as stated in the paper).** For [full-market outcomes `Y`](hyp:Y) and
[restricted-campaign outcomes `Yr`](hyp:Yr), with [equal buckets `N = 2N₁`](hyp:hN),
[`N₁ > 0`](hyp:hN1) and [Assumption 3 at `K = N/2`](hyp:h), [the budget-split estimator with
`p = 1/2` is unbiased](goal). -/
theorem expBS_eq_tau_half (Y : Bool → U → ℝ) (Yr : Bool → Finset U → U → ℝ) {N1 : ℕ}
    (hN : Fintype.card U = 2 * N1) (hN1 : 0 < N1) (h : StableSystem Y Yr N1) :
    expBS Yr N1 (1 / 2) = tau Y := by
  have hsub : Fintype.card U - N1 = N1 := by omega
  exact expBS_eq_tau Y Yr hN1 (by omega) h (by rw [hsub]; exact h) (1 / 2)

end ExperimentLib.LiuMaoKang
