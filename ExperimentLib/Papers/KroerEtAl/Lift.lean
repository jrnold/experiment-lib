module

public import ExperimentLib.Papers.KroerEtAl.Counterexamples

/-!
# Representative markets and their lifts (Section 5.2)

Buyers `ι` are clustered by `r : ι → K` and items `J` by `c : J → L`. The representative market has
the summed budgets and supplies. Its allocation is lifted to the original items in proportion to
supply (`itemLift`) and to the original buyers in proportion to budget (`propSplit`), or by solving
a local market in each cluster (`IsRRME`).

## Main results

* `lift_isWalrasian`: the proportional lift of an equilibrium without supply caps is an equilibrium
  of the market with the values `ṽ_{r(i) c(j)}`; `lift_bounds` applies Theorem 3 to it.
* `lift_counterexample`: with supply caps in the demand this fails.
* `rrme_improves`: Theorem 6.
* `isMax_budgetNsw_iff_rrme`: among local lifts, the maximizers of budget-weighted Nash welfare are
  the equilibria without supply caps of the local markets. `rrme_not_nsw_max` and
  `rrme_program_counterexample` show that the weights matter, and
  `rrme_supplyAware_not_nsw_max` that the caps do.

## References

* [kroer2021computing]
-/

open Finset ExperimentLib.Economics.Fisher

@[expose] public section

namespace ExperimentLib.KroerEtAl

variable {ι J K L : Type*} [Fintype ι] [Fintype J] [Fintype K] [Fintype L] [DecidableEq K]
  [DecidableEq L]

/-! ### Definitions -/

/-- [The total of `f` over the members of cluster `k`](goal). -/
def clusterSum (r : ι → K) (f : ι → ℝ) (k : K) : ℝ := ∑ i with r i = k, f i

/-- [The allocation of original items to representative buyers](goal): `x'_kj = s_j / s̃ · x̃_k`. -/
noncomputable def itemLift (c : J → L) (s : J → ℝ) (xt : K → L → ℝ) : K → J → ℝ := fun k j =>
  s j / clusterSum c s (c j) * xt k (c j)

/-- [The budget-proportional split of each representative's bundle among its buyers](goal). -/
noncomputable def propSplit (r : ι → K) (B : ι → ℝ) (xR : K → J → ℝ) : ι → J → ℝ := fun i j =>
  B i / clusterSum r B (r i) * xR (r i) j

/-- [Local lifts](goal) (Definition 5): the buyers of a cluster share at most the bundle of their
representative. -/
structure IsLocalLift (r : ι → K) (xR : K → J → ℝ) (x : ι → J → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ x i j
  sum_le : ∀ k j, ∑ i with r i = k, x i j ≤ xR k j

/-- [The restriction of buyer data to cluster `k`](goal). -/
def restrict {α : Type*} (r : ι → K) (f : ι → α) (k : K) : {i // r i = k} → α := fun i => f i

/-- [Recursive representative market equilibrium](goal): in every cluster the lift is a market
equilibrium of the local market, with the original budgets and with the representative's bundle as
the supply. -/
def IsRRME (v : ι → J → ℝ) (B : ι → ℝ) (r : ι → K) (xR : K → J → ℝ) (x : ι → J → ℝ) : Prop :=
  ∀ k, ∃ p, IsEquilibrium (restrict r v k) (restrict r B k) (xR k) p (restrict r x k)

/-- [The Pareto gap](goal): the largest gain in total utility over feasible allocations that leave
no buyer worse off. -/
noncomputable def paretoGap (v : ι → J → ℝ) (s : J → ℝ) (x : ι → J → ℝ) : ℝ :=
  sSup ((fun y : ι → J → ℝ => ∑ i, (value v i (y i) - value v i (x i))) ''
    {y | IsFeasible s y ∧ ∀ i, value v i (x i) ≤ value v i (y i)})

variable {v : ι → J → ℝ} {B : ι → ℝ} {s : J → ℝ} {r : ι → K} {c : J → L} {xR : K → J → ℝ}
  {x : ι → J → ℝ}

/-! ### Sums over clusters -/

omit [Fintype K] in
theorem sum_restrict (r : ι → K) (f : ι → ℝ) (k : K) :
    ∑ i, restrict r f k i = clusterSum r f k :=
  (sum_subtype _ (fun i => by simp) f).symm

theorem sum_clusterSum (r : ι → K) (f : ι → ℝ) : ∑ k, clusterSum r f k = ∑ i, f i :=
  sum_fiberwise _ _ _

omit [Fintype K] in
theorem clusterSum_mul (r : ι → K) (f : ι → ℝ) (g : K → ℝ) (k : K) :
    clusterSum r (fun i => f i * g (r i)) k = clusterSum r f k * g k := by
  rw [clusterSum, clusterSum, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

omit [Fintype K] in
theorem clusterSum_pos (hr : Function.Surjective r) (hB : ∀ i, 0 < B i) (k : K) :
    0 < clusterSum r B k := by
  obtain ⟨i, hi⟩ := hr k
  exact sum_pos (fun i _ => hB i) ⟨i, by simp [hi]⟩

theorem sum_comp_mul (c : J → L) (g : L → ℝ) (z : J → ℝ) :
    ∑ j, g (c j) * z j = ∑ l, g l * clusterSum c z l := by
  rw [← sum_clusterSum c]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_comm (g l), ← clusterSum_mul]
  simp only [mul_comm]

omit [Fintype K] [Fintype L] [DecidableEq K] in
theorem clusterSum_itemLift (hc : Function.Surjective c) (hs : ∀ j, 0 < s j) (xt : K → L → ℝ)
    (k : K) (l : L) : clusterSum c (itemLift c s xt k) l = xt k l := by
  have h := clusterSum_mul c s (fun l => xt k l / clusterSum c s l) l
  rw [mul_div_cancel₀ _ (clusterSum_pos hc hs l).ne'] at h
  rw [← h]
  congr 1; funext j; rw [itemLift]; ring

/-! ### The proportional lift -/

omit [Fintype L] in
/-- **The proportional lift is a full allocation** when [the representative allocation is](hyp:hx),
[clusters are nonempty](hyp:hr), and [budgets](hyp:hB) and [supplies](hyp:hs) are positive. -/
theorem lift_full (hr : Function.Surjective r) (hc : Function.Surjective c) (hB : ∀ i, 0 < B i)
    (hs : ∀ j, 0 < s j) {xt : K → L → ℝ} (hx : ∀ l, ∑ k, xt k l = clusterSum c s l) (j : J) :
    ∑ i, propSplit r B (itemLift c s xt) i j = s j := by
  rw [← sum_clusterSum r]
  have h : ∀ k, clusterSum r (fun i => propSplit r B (itemLift c s xt) i j) k =
      itemLift c s xt k j := fun k => by
    have h := clusterSum_mul r B (fun k => itemLift c s xt k j / clusterSum r B k) k
    rw [mul_div_cancel₀ _ (clusterSum_pos hr hB k).ne'] at h
    rw [← h]
    congr 1; funext i; rw [propSplit]; ring
  simp only [h, itemLift, ← mul_sum, hx]
  exact div_mul_cancel₀ _ (clusterSum_pos hc hs _).ne'

omit [Fintype J] [Fintype K] in
/-- [The budget-proportional split is a local lift](goal). -/
theorem propSplit_isLocalLift (hB : ∀ i, 0 < B i) (hx : ∀ k j, 0 ≤ xR k j) :
    IsLocalLift r xR (propSplit r B xR) := by
  have h0 : ∀ k, 0 ≤ clusterSum r B k := fun k => sum_nonneg fun i _ => (hB i).le
  refine ⟨fun i j => mul_nonneg (div_nonneg (hB i).le (h0 _)) (hx _ j), fun k j => ?_⟩
  have h := clusterSum_mul r B (fun k => xR k j / clusterSum r B k) k
  have e : ∑ i with r i = k, propSplit r B xR i j = clusterSum r B k * (xR k j / clusterSum r B k)
      := by
    rw [← h, clusterSum]
    exact sum_congr rfl fun i _ => by rw [propSplit]; ring
  rw [e]
  rcases (h0 k).eq_or_lt with h1 | h1
  · rw [← h1, zero_mul]; exact hx k j
  · rw [mul_div_cancel₀ _ h1.ne']

/-- **The proportional lift is an equilibrium of the approximate market** `v̂ᵢⱼ = ṽ_{r(i) c(j)}`
[at the lifted prices](goal), if [the representative equilibrium has no supply caps in the
demand](hyp:h), as the Eisenberg–Gale program computes it. -/
theorem lift_isWalrasian (hr : Function.Surjective r) (hc : Function.Surjective c)
    (hB : ∀ i, 0 < B i) (hs : ∀ j, 0 < s j) {vt : K → L → ℝ} {pt : L → ℝ} {xt : K → L → ℝ}
    (h : IsWalrasian vt (clusterSum r B) (clusterSum c s) pt xt) :
    IsWalrasian (fun i j => vt (r i) (c j)) B s (fun j => pt (c j))
      (propSplit r B (itemLift c s xt)) := by
  have hBt := clusterSum_pos hr hB
  have hst := clusterSum_pos hc hs
  have hval : ∀ i z, value (fun i j => vt (r i) (c j)) i z = value vt (r i) (clusterSum c z) :=
    fun i z => sum_comp_mul c (vt (r i)) z
  have hcost : ∀ z, cost (fun j => pt (c j)) z = cost pt (clusterSum c z) :=
    fun z => sum_comp_mul c pt z
  have hagg : ∀ k, clusterSum c (itemLift c s xt k) = xt k := fun k =>
    funext fun l => clusterSum_itemLift hc hs xt k l
  have hsplit : ∀ i, propSplit r B (itemLift c s xt) i =
      fun j => B i / clusterSum r B (r i) * itemLift c s xt (r i) j := fun i => rfl
  refine ⟨fun j => h.price_nonneg _, fun i j => ?_, fun i => ?_, fun i z hz hcz => ?_,
    lift_full hr hc hB hs h.full⟩
  · exact mul_nonneg (div_pos (hB i) (hBt _)).le
      (mul_nonneg (div_pos (hs j) (hst _)).le (h.nonneg _ _))
  · rw [hsplit, cost_smul, hcost, hagg]
    calc B i / clusterSum r B (r i) * cost pt (xt (r i))
        ≤ B i / clusterSum r B (r i) * clusterSum r B (r i) :=
          mul_le_mul_of_nonneg_left (h.cost_le _) (div_pos (hB i) (hBt _)).le
      _ = B i := div_mul_cancel₀ _ (hBt _).ne'
  · rw [hsplit, value_smul, hval, hval, hagg]
    have hq : 0 < clusterSum r B (r i) / B i := div_pos (hBt _) (hB i)
    have h1 := h.opt (r i) (fun l => clusterSum r B (r i) / B i * clusterSum c z l)
      (fun l => mul_nonneg hq.le (sum_nonneg fun j _ => hz j)) (by
        rw [cost_smul, ← hcost]
        calc clusterSum r B (r i) / B i * cost (fun j => pt (c j)) z
            ≤ clusterSum r B (r i) / B i * B i := mul_le_mul_of_nonneg_left hcz hq.le
          _ = _ := div_mul_cancel₀ _ (hB i).ne')
    rw [value_smul] at h1
    calc value vt (r i) (clusterSum c z)
        = B i / clusterSum r B (r i) *
            (clusterSum r B (r i) / B i * value vt (r i) (clusterSum c z)) := by
          have := (hB i).ne'; have := (hBt (r i)).ne'; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (div_pos (hB i) (hBt _)).le

/-- **The bounds of Theorem 3 for the proportional lift**, with unit supplies: at [the lift of a
representative equilibrium without supply caps](hyp:h), [regret and strong Pareto improvements are
at most the distance between `v` and the representatives' values, and so are envy and the MMS gap
when budgets are equal](goal). -/
theorem lift_bounds [Nonempty ι] (hr : Function.Surjective r) (hc : Function.Surjective c)
    (hB : ∀ i, 0 < B i) {vt : K → L → ℝ} {pt : L → ℝ} {xt : K → L → ℝ}
    (h : IsWalrasian vt (clusterSum r B) (clusterSum c 1) pt xt) (v : ι → J → ℝ) :
    let p := fun j => pt (c j)
    let x := propSplit r B (itemLift c 1 xt)
    let err := normError v fun i j => vt (r i) (c j)
    (∀ i, regret v B 1 p 0 x i ≤ err) ∧
    ((∀ i k, B i = B k) → ∀ i, envy v B p 0 x i ≤ err ∧ mmsGap v B 1 p 0 x i ≤ err) ∧
    ∀ y, IsFeasible 1 y → weakestGain v B p 0 x y ≤ err :=
  metric_bounds_linear (lift_isWalrasian hr hc hB (fun _ => one_pos) h).isEquilibrium
    fun i => (hB i).le

/-- **With supply caps the proportional lift need not be an equilibrium.** Two buyers with values
`(2, 1)` form one cluster. [Prices `(1, 1)` are an equilibrium of Definition 2 for the
representative, but at the lift buyer 1 has positive regret, although the approximation is
exact](goal). -/
theorem lift_counterexample : ∃ (vt : Fin 1 → Fin 2 → ℝ) (xt : Fin 1 → Fin 2 → ℝ)
    (r : Fin 2 → Fin 1), IsEquilibrium vt (clusterSum r 1) (clusterSum id 1) 1 xt ∧
      0 < regret (fun i j => vt (r i) j) 1 1 1 0 (propSplit r 1 (itemLift id 1 xt)) 0 := by
  have hB : ∀ k, clusterSum (fun _ : Fin 2 => (0 : Fin 1)) 1 k = 2 := fun k => by
    rw [Subsingleton.elim k 0]; simp [clusterSum]
  have hs : ∀ l : Fin 2, clusterSum id (1 : Fin 2 → ℝ) l = 1 := fun l => by
    simp [clusterSum, filter_eq']
  refine ⟨fun _ => ![2, 1], fun _ _ => 1, fun _ => 0, ⟨fun _ => zero_le_one, fun k =>
    ⟨⟨fun _ => zero_le_one, ?_, fun l => (hs l).ge⟩, fun z hz => ?_⟩, fun l => ?_⟩, ?_⟩
  · rw [hB]; norm_num [cost, Fin.sum_univ_two]
  · have a := hz.2.2 0
    have b := hz.2.2 1
    rw [hs] at a b
    simp [value, Fin.sum_univ_two]; linarith
  · rw [hs]; simp
  · rw [← not_le, regret_le_iff (s := (1 : Fin 2 → ℝ)) (B := 1) (i := 0) (fun _ => zero_le_one)
      (by simp)]
    intro h
    have := h ![1, 0] ⟨fun j => by fin_cases j <;> simp, by simp [cost, Fin.sum_univ_two],
      fun j => by fin_cases j <;> simp⟩
    simp only [util_zero] at this
    norm_num [value, propSplit, itemLift, hB, hs, Fin.sum_univ_two] at this

/-! ### Theorem 6 -/

omit [Fintype K] in
/-- In [an RRME](hyp:h), [every buyer is at least as well off as with the budget-proportional
split](goal). -/
theorem rrme_value_ge (hB : ∀ i, 0 < B i) (hxR : ∀ k j, 0 ≤ xR k j) (h : IsRRME v B r xR x)
    (i : ι) : value v i (propSplit r B xR i) ≤ value v i (x i) := by
  obtain ⟨p, hp⟩ := h (r i)
  have h1 := hp.share_le (fun k => (hB k).le) (hxR (r i)) ⟨i, rfl⟩
  rw [sum_restrict] at h1
  have h2 : 0 < clusterSum r B (r i) := sum_pos (fun i _ => hB i) ⟨i, by simp⟩
  have e : value v i (propSplit r B xR i) =
      B i / clusterSum r B (r i) * value v i (xR (r i)) := value_smul i _ _
  rw [e, div_mul_eq_mul_div, div_le_iff₀ h2, mul_comm (value v i (x i))]
  exact h1

omit [Fintype J] in
theorem IsLocalLift.isFeasible (h : IsLocalLift r xR x) (hs : ∀ j, ∑ k, xR k j ≤ s j) :
    IsFeasible s x := by
  refine ⟨h.nonneg, fun j => ?_⟩
  rw [← sum_clusterSum r]
  exact (sum_le_sum fun k _ => h.sum_le k j).trans (hs j)

omit [Fintype J] [Fintype K] in
theorem isLocalLift_iff : IsLocalLift r xR x ↔ ∀ k, IsFeasible (xR k) (restrict r x k) := by
  have e : ∀ k j, ∑ i, restrict r x k i j = ∑ i with r i = k, x i j := fun k j =>
    sum_restrict r (fun i => x i j) k
  constructor
  · exact fun h k => ⟨fun i => h.nonneg i, fun j => by rw [e]; exact h.sum_le k j⟩
  · exact fun h => ⟨fun i j => (h (r i)).nonneg ⟨i, rfl⟩ j, fun k j => by
      rw [← e]; exact (h k).sum_le j⟩

omit [Fintype K] in
theorem IsRRME.isLocalLift (h : IsRRME v B r xR x) : IsLocalLift r xR x :=
  isLocalLift_iff.mpr fun k => (h k).choose_spec.isFeasible

theorem bddAbove_paretoGap (hv : ∀ i j, 0 ≤ v i j) (s : J → ℝ) (x : ι → J → ℝ) :
    BddAbove ((fun y : ι → J → ℝ => ∑ i, (value v i (y i) - value v i (x i))) ''
      {y | IsFeasible s y ∧ ∀ i, value v i (x i) ≤ value v i (y i)}) := by
  refine ⟨∑ i, (value v i s - value v i (x i)), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact sum_le_sum fun i _ => sub_le_sub_right (value_mono hv i (hy.1.le i)) _

/-- **Theorem 6.** Replacing the budget-proportional split by [an RRME](hyp:h), at the same prices
`p`, [weakly lowers every buyer's regret and MMS gap and the Pareto gap, and weakly raises Nash
welfare](goal). [Budgets are positive](hyp:hB) and otherwise arbitrary, and `xR` is any
[nonnegative](hyp:hxR), [supply-feasible](hyp:hs) allocation to the representatives. -/
theorem rrme_improves [Nonempty ι] (hv : ∀ i j, 0 ≤ v i j) (hB : ∀ i, 0 < B i)
    (hxR : ∀ k j, 0 ≤ xR k j) (hs : ∀ j, ∑ k, xR k j ≤ s j) (h : IsRRME v B r xR x) (p : J → ℝ) :
    (∀ i, regret v B s p 0 x i ≤ regret v B s p 0 (propSplit r B xR) i) ∧
    (∀ i, mmsGap v B s p 0 x i ≤ mmsGap v B s p 0 (propSplit r B xR) i) ∧
    paretoGap v s x ≤ paretoGap v s (propSplit r B xR) ∧
    nsw v (propSplit r B xR) ≤ nsw v x := by
  have hge := rrme_value_ge hB hxR h
  have hfe : IsFeasible s x := h.isLocalLift.isFeasible hs
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · simp only [regret, util_zero]
    exact sub_le_sub_left (hge i) _
  · simp only [mmsGap, util_zero]
    exact max_le_max le_rfl (sub_le_sub_left (hge i) _)
  · refine csSup_le ⟨_, x, ⟨hfe, fun i => le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨y, ⟨hy, hyx⟩, rfl⟩
    refine le_trans (sum_le_sum fun i _ => sub_le_sub_left (hge i) _)
      (le_csSup (bddAbove_paretoGap hv s _) ⟨y, ⟨hy, fun i => (hge i).trans (hyx i)⟩, rfl⟩)
  · exact prod_le_prod₀ (fun i _ => value_nonneg hv i
      ((propSplit_isLocalLift hB hxR).nonneg i)) fun i _ => hge i

/-! ### The program of Section 5.2 and Nash welfare -/

/-- **The printed program ignores budgets.** One item, budgets 2 and 1: [`(1/2, 1/2)` solves
`max ∑ log(vᵢ xᵢ)`, but it is not an equilibrium allocation at any price, and buyer 1 gets less than
under the budget-proportional split](goal), so Theorem 6 would fail for it too. -/
theorem rrme_program_counterexample : ∃ (v : Fin 2 → Fin 1 → ℝ) (B : Fin 2 → ℝ)
    (x : Fin 2 → Fin 1 → ℝ), (∀ i, 0 < B i) ∧ IsEGOptimal v 1 1 x ∧
      (¬ ∃ p, IsEquilibrium v B 1 p x) ∧
      value v 0 (x 0) < value v 0 (propSplit (fun _ => (0 : Fin 1)) B (fun _ => 1) 0) := by
  refine ⟨fun _ _ => 1, ![2, 1], fun _ _ => 1 / 2, fun i => by fin_cases i <;> norm_num, ?_, ?_, ?_⟩
  · refine IsWalrasian.isEGOptimal (p := fun _ => 2) ⟨fun _ => by norm_num, fun _ _ => by norm_num,
      fun _ => by norm_num [cost], fun i z hz hc => ?_, fun j => by norm_num [Fin.sum_univ_two]⟩
      (fun _ _ => zero_le_one) (fun _ => one_pos) fun _ => ⟨0, one_pos⟩
    simp [cost, value] at hc ⊢; linarith
  · rintro ⟨p, h⟩
    have h1 := (h.mem_demand 1).1.2.1
    have h0 := (h.mem_demand 0).2 (fun _ => 1 / 2 + 1 / 4)
      ⟨fun _ => by norm_num, by simp [cost] at h1 ⊢; linarith, fun _ => by norm_num⟩
    norm_num [value] at h0
  · norm_num [value, propSplit, clusterSum, Fin.sum_univ_two]

/-- **An RRME need not maximize Nash welfare among local lifts** when budgets differ: [one cluster,
one item, budgets 2 and 1, where the RRME `(2/3, 1/3)` has Nash welfare `2/9` and the local lift
`(1/2, 1/2)` has `1/4`](goal). -/
theorem rrme_not_nsw_max : ∃ (v : Fin 2 → Fin 1 → ℝ) (B : Fin 2 → ℝ) (r : Fin 2 → Fin 1)
    (xR : Fin 1 → Fin 1 → ℝ) (x y : Fin 2 → Fin 1 → ℝ), (∀ i, 0 < B i) ∧ IsRRME v B r xR x ∧
      IsLocalLift r xR y ∧ nsw v x < nsw v y := by
  have hsum : ∀ f : Fin 2 → ℝ, ∀ k : Fin 1,
      ∑ i, restrict (fun _ : Fin 2 => (0 : Fin 1)) f k i = f 0 + f 1 := fun f k => by
    rw [sum_restrict, Subsingleton.elim k 0]; simp [clusterSum, Fin.sum_univ_two]
  refine ⟨fun _ _ => 1, ![2, 1], fun _ => 0, fun _ _ => 1, ![fun _ => 2 / 3, fun _ => 1 / 3],
    fun _ _ => 1 / 2, fun i => by fin_cases i <;> norm_num, fun k => ⟨fun _ => 3,
      ⟨fun _ => by norm_num, fun ⟨i, hi⟩ => ⟨⟨fun j => ?_, ?_, fun j => ?_⟩, fun z hz => ?_⟩,
        fun j => ?_⟩⟩, ⟨fun _ _ => by norm_num, fun k j => ?_⟩, ?_⟩
  · fin_cases i <;> norm_num [restrict]
  · fin_cases i <;> norm_num [restrict, cost]
  · fin_cases i <;> norm_num [restrict]
  · have h1 := hz.2.1
    fin_cases i <;> simp [restrict, value, cost] at h1 ⊢ <;> linarith
  · refine (hsum (fun i => (![fun _ => 2 / 3, fun _ => 1 / 3] : Fin 2 → Fin 1 → ℝ) i j) k).trans ?_
    norm_num
  · rw [Subsingleton.elim k 0]; norm_num [Fin.sum_univ_two]
  · norm_num [nsw, value, Fin.prod_univ_two]

/-- **An RRME need not maximize Nash welfare even with equal budgets**, if demand in the local
market is capped by the supply: [one cluster holds both items, and the equilibrium of
`isEquilibrium_xWaste` is an RRME with lower Nash welfare than another local lift](goal). -/
theorem rrme_supplyAware_not_nsw_max : ∃ (v : Fin 2 → Fin 2 → ℝ) (r : Fin 2 → Fin 1)
    (xR : Fin 1 → Fin 2 → ℝ) (x y : Fin 2 → Fin 2 → ℝ), IsRRME v 1 r xR x ∧
      IsLocalLift r xR y ∧ nsw v x < nsw v y := by
  refine ⟨vId, fun _ => 0, fun _ => 1, xWaste, vId, fun k => ⟨![0, 2], ?_⟩,
    ⟨isWalrasian_vId.nonneg, fun k j => ?_⟩, ?_⟩
  · have h := isEquilibrium_xWaste
    refine ⟨h.price_nonneg, fun i => h.mem_demand i.1, fun j => ?_⟩
    refine (sum_restrict (fun _ : Fin 2 => (0 : Fin 1)) (fun i => xWaste i j) k).trans ?_
    rw [clusterSum, filter_true_of_mem fun i _ => Subsingleton.elim _ _]
    exact h.full j
  · rw [filter_true_of_mem fun i _ => Subsingleton.elim _ _]
    exact (isWalrasian_vId.full j).le
  · norm_num [nsw, value, vId, xWaste, Fin.sum_univ_two, Fin.prod_univ_two]

omit [Fintype J] [Fintype K] [DecidableEq K] in
theorem log_prod_rpow {u : ι → ℝ} (hu : ∀ i, 0 < u i) (B : ι → ℝ) :
    Real.log (∏ i, u i ^ B i) = ∑ i, B i * Real.log (u i) := by
  rw [Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hu i) _).ne']
  exact sum_congr rfl fun i _ => Real.log_rpow (hu i) (B i)

/-- **Local lifts that maximize budget-weighted Nash welfare** are, for [nonnegative
values](hyp:hv), [positive budgets](hyp:hB), and [buyers who each value something their
representative received](hyp:hw), [the lifts that solve the budget-weighted Eisenberg–Gale program
in every cluster](goal). -/
theorem isMax_budgetNsw_iff (hv : ∀ i j, 0 ≤ v i j) (hB : ∀ i, 0 < B i)
    (hxR : ∀ k j, 0 ≤ xR k j) (hw : ∀ i, ∃ j, 0 < v i j ∧ 0 < xR (r i) j) :
    (IsLocalLift r xR x ∧ ∀ y, IsLocalLift r xR y →
      ∏ i, value v i (y i) ^ B i ≤ ∏ i, value v i (x i) ^ B i) ↔
    ∀ k, IsEGOptimal (restrict r v k) (restrict r B k) (xR k) (restrict r x k) := by
  have hsplit : ∀ y : ι → J → ℝ, ∑ i, B i * Real.log (value v i (y i)) =
      ∑ k, ∑ i, restrict r B k i * Real.log (value (restrict r v k) i (restrict r y k i)) :=
    fun y => by
      rw [← sum_clusterSum r]
      exact sum_congr rfl fun k _ => (sum_restrict r _ k).symm
  constructor
  · rintro ⟨hx, hmax⟩ k
    -- the maximizer has positive utilities, since the budget-proportional split does
    have hsp : ∀ i, 0 < value v i (propSplit r B xR i) := fun i => by
      obtain ⟨j, hj, hj'⟩ := hw i
      have h2 : 0 < clusterSum r B (r i) := sum_pos (fun i _ => hB i) ⟨i, by simp⟩
      have e : value v i (propSplit r B xR i) =
          B i / clusterSum r B (r i) * value v i (xR (r i)) := value_smul i _ _
      rw [e]
      exact mul_pos (div_pos (hB i) h2) ((mul_pos hj hj').trans_le
        (single_le_sum (f := fun j => v i j * xR (r i) j)
          (fun j _ => mul_nonneg (hv i j) (hxR _ j)) (mem_univ j)))
    have hprod := (prod_pos fun i _ => Real.rpow_pos_of_pos (hsp i) (B i)).trans_le
      (hmax _ (propSplit_isLocalLift hB hxR))
    have hpos : ∀ i, 0 < value v i (x i) := fun i =>
      lt_of_le_of_ne (value_nonneg hv i (hx.nonneg i)) fun h0 => hprod.ne'
        (prod_eq_zero (mem_univ i) (by rw [← h0, Real.zero_rpow (hB i).ne']))
    refine ⟨isLocalLift_iff.mp hx k, fun i => hpos i, fun y hy hypos => ?_⟩
    -- replace the bundles of cluster `k` by `y`
    set y' : ι → J → ℝ := fun i => if h : r i = k then y ⟨i, h⟩ else x i with hy'
    have hin : restrict r y' k = y := by
      funext i; simp [restrict, hy', i.2]
    have hout : ∀ k' ≠ k, restrict r y' k' = restrict r x k' := fun k' hk' => by
      funext i
      have : ¬ r i = k := by rw [i.2]; exact hk'
      simp [restrict, hy', this]
    have hloc : IsLocalLift r xR y' := isLocalLift_iff.mpr fun k' => by
      by_cases hk' : k' = k
      · subst hk'; rw [hin]; exact hy
      · rw [hout k' hk']; exact isLocalLift_iff.mp hx k'
    have hpos' : ∀ i, 0 < value v i (y' i) := fun i => by
      by_cases hi : r i = k
      · simp only [hy', hi, ↓reduceDIte]; exact hypos ⟨i, hi⟩
      · simp only [hy', hi, ↓reduceDIte]; exact hpos i
    have h1 := Real.log_le_log
      (prod_pos fun i _ => Real.rpow_pos_of_pos (hpos' i) (B i)) (hmax y' hloc)
    rw [log_prod_rpow hpos', log_prod_rpow hpos, hsplit, hsplit] at h1
    by_contra hlt
    push Not at hlt
    refine absurd h1 (not_le.mpr (sum_lt_sum (fun k' _ => ?_) ⟨k, mem_univ k, ?_⟩))
    · by_cases hk' : k' = k
      · subst hk'; rw [hin]; exact hlt.le
      · rw [hout k' hk']
    · rw [hin]; exact hlt
  · intro h
    have hpos : ∀ i, 0 < value v i (x i) := fun i => (h (r i)).pos ⟨i, rfl⟩
    refine ⟨isLocalLift_iff.mpr fun k => (h k).toIsFeasible, fun y hy => ?_⟩
    by_cases hy0 : ∀ i, 0 < value v i (y i)
    · refine (Real.log_le_log_iff (prod_pos fun i _ => Real.rpow_pos_of_pos (hy0 i) _)
        (prod_pos fun i _ => Real.rpow_pos_of_pos (hpos i) _)).mp ?_
      rw [log_prod_rpow hy0, log_prod_rpow hpos, hsplit, hsplit]
      exact sum_le_sum fun k _ => (h k).max _ (isLocalLift_iff.mp hy k) fun i => hy0 i
    · push Not at hy0
      obtain ⟨i, hi⟩ := hy0
      rw [prod_eq_zero (mem_univ i) (by
        rw [le_antisymm hi (value_nonneg hv i (hy.nonneg i)), Real.zero_rpow (hB i).ne'])]
      exact prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hpos i) _).le

omit [Fintype K] in
/-- **The budget-weighted program yields a local equilibrium**, for [nonnegative
values](hyp:hv), [positive budgets](hyp:hB), [nonempty clusters](hyp:hr), and [representatives who
receive only items that one of their buyers values](hyp:hz). With equal budgets in a cluster the
printed program has the same solutions (`isEGOptimal_const_iff`). -/
theorem exists_isWalrasian_of_program (hv : ∀ i j, 0 ≤ v i j) (hB : ∀ i, 0 < B i)
    (hxR : ∀ k j, 0 ≤ xR k j) (hr : Function.Surjective r)
    (hz : ∀ k j, (∃ i, r i = k ∧ 0 < v i j) ∨ xR k j = 0)
    (h : ∀ k, IsEGOptimal (restrict r v k) (restrict r B k) (xR k) (restrict r x k)) (k : K) :
    ∃ p, IsWalrasian (restrict r v k) (restrict r B k) (xR k) p (restrict r x k) := by
  obtain ⟨i, hi⟩ := hr k
  have : Nonempty {i // r i = k} := ⟨⟨i, hi⟩⟩
  exact ⟨_, (h k).isWalrasian (fun i => hv i) (fun i => hB i)
    (fun j => (hz k j).imp (fun ⟨i, hi, hij⟩ => ⟨⟨i, hi⟩, hij⟩) id) (hxR k)⟩

/-- [With a common budget `b > 0`](hyp:hb) [the printed program, without budgets, has the solutions
of the Eisenberg–Gale program](goal). -/
theorem isEGOptimal_const_iff {b : ℝ} (hb : 0 < b) :
    IsEGOptimal v (fun _ => b) s x ↔ IsEGOptimal v 1 s x := by
  have e : ∀ y : ι → J → ℝ, ∑ i, (1 : ι → ℝ) i * Real.log (value v i (y i)) =
      ∑ i, Real.log (value v i (y i)) := fun y => by simp
  constructor
  · intro h
    refine ⟨h.toIsFeasible, h.pos, fun y hy hy0 => ?_⟩
    have := h.max y hy hy0
    rw [← mul_sum, ← mul_sum] at this
    rw [e, e]; exact le_of_mul_le_mul_left this hb
  · intro h
    refine ⟨h.toIsFeasible, h.pos, fun y hy hy0 => ?_⟩
    have := h.max y hy hy0
    rw [e, e] at this
    rw [← mul_sum, ← mul_sum]; exact mul_le_mul_of_nonneg_left this hb.le

/-- **RRME and Nash welfare, corrected.** Under the conditions of `isMax_budgetNsw_iff` and
`exists_isWalrasian_of_program`, [a local lift maximizes the budget-weighted Nash welfare
`∏ᵢ uᵢ^Bᵢ` among local lifts iff it is an equilibrium, without supply caps, of every local
market](goal). -/
theorem isMax_budgetNsw_iff_rrme (hv : ∀ i j, 0 ≤ v i j) (hB : ∀ i, 0 < B i)
    (hxR : ∀ k j, 0 ≤ xR k j) (hr : Function.Surjective r)
    (hw : ∀ i, ∃ j, 0 < v i j ∧ 0 < xR (r i) j)
    (hz : ∀ k j, (∃ i, r i = k ∧ 0 < v i j) ∨ xR k j = 0) :
    (IsLocalLift r xR x ∧ ∀ y, IsLocalLift r xR y →
      ∏ i, value v i (y i) ^ B i ≤ ∏ i, value v i (x i) ^ B i) ↔
    ∀ k, ∃ p, IsWalrasian (restrict r v k) (restrict r B k) (xR k) p (restrict r x k) := by
  rw [isMax_budgetNsw_iff hv hB hxR hw]
  refine ⟨exists_isWalrasian_of_program hv hB hxR hr hz, fun h k => ?_⟩
  obtain ⟨p, hp⟩ := h k
  exact hp.isEGOptimal (fun i => hv i) (fun i => hB i) fun i =>
    let ⟨j, hj, _⟩ := hw i; ⟨j, hj⟩

end ExperimentLib.KroerEtAl
