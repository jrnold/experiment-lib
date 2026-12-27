module

public import ExperimentLib.Economics.Market.Continuum.Existence

/-!
# Quasilinear markets on a measure space of items

A quasilinear buyer values an allocation at `⟨v i - p, x i⟩`, so unspent money is worth keeping. The
Eisenberg–Gale program gains a slack `δ i ≥ 0`, the unspent budget, and its dual the constraint
`β i ≤ 1`. The results parallel the linear case. Values need not have positive integral.

## Main definitions

* `qlDemand`, `IsQLEquilibrium`: demand and equilibrium.
* `qlPrimalObj`, `IsQLPrimalOptimal`, `IsQLDualOptimal`: the two programs.
* `IsQLKKT`: the optimality conditions.

## Main results

* `isQLOptimal_iff_isQLKKT`: optimal pairs are the KKT points.
* `isQLEquilibrium_iff_isQLOptimal`: equilibria are the optimal pairs.
* `exists_isQLPrimalOptimal`, `exists_isQLPrimalOptimal_pure`, `exists_qlDual_unique`: solutions.
* `IsQLKKT.multiplier_bounds`: bounds on multipliers.

## References

* Gao and Kroer, "Infinite-Dimensional Fisher Markets and Tractable Fair Division" (2021)
  [gao2021infinite].
-/

open MeasureTheory Finset Filter Topology

@[expose] public section

namespace ExperimentLib.Economics.Continuum

variable {Θ ι : Type*} [MeasurableSpace Θ] {μ : Measure Θ}

/-! ### Definitions -/

/-- [The demand of a quasilinear buyer with values `w` and budget `b` at prices `p`](goal): the
affordable bundles that maximize `⟨w - p, y⟩`. -/
def qlDemand (μ : Measure Θ) (w p : Θ → ℝ) (b : ℝ) : Set (Θ → ℝ) :=
  {y | IsBundle μ y ∧ pair μ p y ≤ b ∧ ∀ z, IsBundle μ z → pair μ p z ≤ b →
    pair μ (fun θ => w θ - p θ) z ≤ pair μ (fun θ => w θ - p θ) y}

variable [Fintype ι] {v x y : ι → Θ → ℝ} {B β δ δ' : ι → ℝ} {p : Θ → ℝ}

/-- [Quasilinear market equilibrium](goal): integrable nonnegative prices and a feasible allocation
of demanded bundles, with unsold items free. -/
structure IsQLEquilibrium (μ : Measure Θ) (v : ι → Θ → ℝ) (B : ι → ℝ) (x : ι → Θ → ℝ)
    (p : Θ → ℝ) : Prop where
  price_int : Integrable p μ
  price_nonneg : ∀ᵐ θ ∂μ, 0 ≤ p θ
  feasible : IsFeasible μ x
  mem_demand : ∀ i, x i ∈ qlDemand μ (v i) p (B i)
  clears : ∫ θ, p θ * (1 - ∑ i, x i θ) ∂μ = 0

/-- [The primal objective](goal) `∑ i, (B i log (⟨v i, x i⟩ + δ i) - δ i)`. The program has a
variable `u i ≤ ⟨v i, x i⟩ + δ i` in the logarithm; here it takes its best value. -/
noncomputable def qlPrimalObj (μ : Measure Θ) (v : ι → Θ → ℝ) (B : ι → ℝ) (x : ι → Θ → ℝ)
    (δ : ι → ℝ) : ℝ :=
  ∑ i, (B i * Real.log (pair μ (v i) (x i) + δ i) - δ i)

/-- [A solution of the quasilinear Eisenberg–Gale program](goal). Only points with positive
arguments of the logarithm compete: the objective of the others is `-∞`. -/
structure IsQLPrimalOptimal (μ : Measure Θ) (v : ι → Θ → ℝ) (B : ι → ℝ) (x : ι → Θ → ℝ)
    (δ : ι → ℝ) : Prop where
  feasible : IsFeasible μ x
  slack_nonneg : ∀ i, 0 ≤ δ i
  pos : ∀ i, 0 < pair μ (v i) (x i) + δ i
  max : ∀ y δ', IsFeasible μ y → (∀ i, 0 ≤ δ' i) → (∀ i, 0 < pair μ (v i) (y i) + δ' i) →
    qlPrimalObj μ v B y δ' ≤ qlPrimalObj μ v B x δ

/-- [A solution of the quasilinear dual](goal): the dual of the linear market with the extra
constraint `β i ≤ 1`. -/
structure IsQLDualOptimal (μ : Measure Θ) (v : ι → Θ → ℝ) (B : ι → ℝ) (p : Θ → ℝ) (β : ι → ℝ) :
    Prop where
  feasible : IsDualFeasible μ v p β
  le_one : ∀ i, β i ≤ 1
  pos : ∀ i, 0 < β i
  min : ∀ p' β', IsDualFeasible μ v p' β' → (∀ i, β' i ≤ 1) → (∀ i, 0 < β' i) →
    dualObj μ B p β ≤ dualObj μ B p' β'

/-- [The quasilinear KKT conditions](goal). The second one is an equation, not a definition of a
utility. -/
structure IsQLKKT (μ : Measure Θ) (v : ι → Θ → ℝ) (B : ι → ℝ) (x : ι → Θ → ℝ) (δ : ι → ℝ)
    (p : Θ → ℝ) (β : ι → ℝ) : Prop where
  clears : pair μ p (fun θ => 1 - ∑ i, x i θ) = 0
  utility : ∀ i, pair μ (v i) (x i) + δ i = B i / β i
  unspent : ∀ i, δ i * (1 - β i) = 0
  slack : ∀ i, pair μ (fun θ => p θ - β i * v i θ) (x i) = 0

/-! ### Weak duality and the KKT conditions -/

/-- **Weak duality.** [The primal value plus the constant is at most the dual value](goal). -/
theorem ql_weak_duality (hv : ∀ i, Integrable (v i) μ) (hB : ∀ i, 0 < B i) (hx : IsFeasible μ x)
    (hδ : ∀ i, 0 ≤ δ i) (hu : ∀ i, 0 < pair μ (v i) (x i) + δ i) (hd : IsDualFeasible μ v p β)
    (hβ1 : ∀ i, β i ≤ 1) (hβ : ∀ i, 0 < β i) :
    egConst B + qlPrimalObj μ v B x δ ≤ dualObj μ B p β := by
  have := gap_eq hv hd.price_int hx hB hβ hu
  have h1 := pair_nonneg hd.price_nonneg hx.isBundle_leftover.nonneg
  have h2 := sum_nonneg fun i (_ : i ∈ univ) => hd.slack_nonneg hx i
  have h3 := sum_nonneg fun i (_ : i ∈ univ) =>
    sub_sub_mul_log_nonneg (hB i) (mul_pos (hβ i) (hu i))
  have h4 := sum_nonneg fun i (_ : i ∈ univ) => mul_nonneg (hδ i) (sub_nonneg.2 (hβ1 i))
  rw [qlPrimalObj]
  linarith

/-- [Weak duality holds with equality exactly when the KKT conditions hold](goal). -/
theorem isQLKKT_iff_eq (hv : ∀ i, Integrable (v i) μ) (hB : ∀ i, 0 < B i) (hx : IsFeasible μ x)
    (hδ : ∀ i, 0 ≤ δ i) (hu : ∀ i, 0 < pair μ (v i) (x i) + δ i) (hd : IsDualFeasible μ v p β)
    (hβ1 : ∀ i, β i ≤ 1) (hβ : ∀ i, 0 < β i) :
    IsQLKKT μ v B x δ p β ↔ egConst B + qlPrimalObj μ v B x δ = dualObj μ B p β := by
  have := gap_eq hv hd.price_int hx hB hβ hu
  have h1 := pair_nonneg hd.price_nonneg hx.isBundle_leftover.nonneg
  have h2 := fun i => hd.slack_nonneg hx i
  have h3 := fun i => sub_sub_mul_log_nonneg (hB i) (mul_pos (hβ i) (hu i))
  have h4 := fun i => mul_nonneg (hδ i) (sub_nonneg.2 (hβ1 i))
  have h2' := sum_nonneg fun i (_ : i ∈ univ) => h2 i
  have h3' := sum_nonneg fun i (_ : i ∈ univ) => h3 i
  have h4' := sum_nonneg fun i (_ : i ∈ univ) => h4 i
  rw [qlPrimalObj]
  constructor
  · intro h
    have h0 : ∑ i, (β i * (pair μ (v i) (x i) + δ i) - B i -
        B i * Real.log (β i * (pair μ (v i) (x i) + δ i) / B i)) = 0 := sum_eq_zero fun i _ => by
      rw [sub_sub_mul_log_eq_zero_iff (hB i) (mul_pos (hβ i) (hu i)), h.utility i,
        mul_div_cancel₀ _ (hβ i).ne']
    rw [h.clears, sum_eq_zero fun i _ => h.slack i, sum_eq_zero fun i _ => h.unspent i, h0] at this
    linarith
  · intro h
    refine ⟨by linarith, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · have h0 := (sum_eq_zero_iff_of_nonneg fun i _ => h3 i).1 (by linarith) i (mem_univ i)
      rw [sub_sub_mul_log_eq_zero_iff (hB i) (mul_pos (hβ i) (hu i))] at h0
      rw [eq_div_iff (hβ i).ne', mul_comm, h0]
    · exact (sum_eq_zero_iff_of_nonneg fun i _ => h4 i).1 (by linarith) i (mem_univ i)
    · exact (sum_eq_zero_iff_of_nonneg fun i _ => h2 i).1 (by linarith) i (mem_univ i)

/-- [The KKT conditions make both points optimal](goal). -/
theorem IsQLKKT.isOptimal (h : IsQLKKT μ v B x δ p β) (hv : ∀ i, Integrable (v i) μ)
    (hB : ∀ i, 0 < B i) (hx : IsFeasible μ x) (hδ : ∀ i, 0 ≤ δ i) (hd : IsDualFeasible μ v p β)
    (hβ1 : ∀ i, β i ≤ 1) (hβ : ∀ i, 0 < β i) :
    IsQLPrimalOptimal μ v B x δ ∧ IsQLDualOptimal μ v B p β := by
  have hu (i) : 0 < pair μ (v i) (x i) + δ i := h.utility i ▸ div_pos (hB i) (hβ i)
  have e := (isQLKKT_iff_eq hv hB hx hδ hu hd hβ1 hβ).1 h
  refine ⟨⟨hx, hδ, hu, fun y δ' hy hδ' hy' => ?_⟩, hd, hβ1, hβ, fun p' β' hd' hβ1' hβ' => ?_⟩
  · linarith [ql_weak_duality hv hB hy hδ' hy' hd hβ1 hβ]
  · linarith [ql_weak_duality hv hB hx hδ hu hd' hβ1' hβ']

/-! ### Strong duality -/

/-- The multipliers `B i / (⟨v i, x i⟩ + δ i)`. -/
noncomputable def qlMultiplier (μ : Measure Θ) (v : ι → Θ → ℝ) (B : ι → ℝ) (x : ι → Θ → ℝ)
    (δ : ι → ℝ) (i : ι) : ℝ := B i / (pair μ (v i) (x i) + δ i)

/-- The first-order condition at [a solution `(x, δ)`](hyp:h), against any
[feasible `(y, δ')`](hyp:hy,hδ'). -/
theorem IsQLPrimalOptimal.first_order (h : IsQLPrimalOptimal μ v B x δ)
    (hv : ∀ i, Integrable (v i) μ) (hv0 : ∀ i, ∀ᵐ θ ∂μ, 0 ≤ v i θ) (hB : ∀ i, 0 < B i)
    (hy : IsFeasible μ y) (hδ' : ∀ i, 0 ≤ δ' i) :
    ∑ i, qlMultiplier μ v B x δ i * (pair μ (v i) (y i) + δ' i) - ∑ i, δ' i ≤
      ∑ i, B i - ∑ i, δ i := by
  set u : ι → ℝ := fun i => pair μ (v i) (x i) + δ i with hu
  set w : ι → ℝ := fun i => pair μ (v i) (y i) + δ' i with hw
  have hw0 (i) : 0 ≤ w i := add_nonneg (pair_nonneg (hv0 i) (hy.nonneg i)) (hδ' i)
  have hu0 : ∀ i, 0 < u i := h.pos
  have := sum_mul_le_of_log_le (fun i => (hB i).le) (r := fun i => w i / u i - 1)
    (s := ∑ i, δ' i - ∑ i, δ i) (fun i => by linarith [div_nonneg (hw0 i) (hu0 i).le])
    fun t ht => ?_
  · simp only [mul_sub, mul_one, sum_sub_distrib] at this
    have e (i) : qlMultiplier μ v B x δ i * w i = B i * (w i / u i) := by
      rw [qlMultiplier]; ring
    change ∑ i, qlMultiplier μ v B x δ i * w i - _ ≤ _
    simp only [e]
    linarith
  · have hpos (i) : 0 < 1 + t * (w i / u i - 1) := by
      nlinarith [ht.1, ht.2, div_nonneg (hw0 i) (hu0 i).le]
    have hz (i) : pair μ (v i) (fun θ => (1 - t) * x i θ + t * y i θ) +
        ((1 - t) * δ i + t * δ' i) = u i * (1 + t * (w i / u i - 1)) := by
      rw [pair_segment (hv i) (h.feasible.isBundle i) (hy.isBundle i) ht.1.le ht.2.le]
      have := (hu0 i).ne'
      have e : u i * (1 + t * (w i / u i - 1)) = (1 - t) * u i + t * w i := by
        field_simp
        ring
      rw [e]
      simp only [hu, hw]
      ring
    have hm := h.max _ (fun i => (1 - t) * δ i + t * δ' i)
      (h.feasible.segment hy ht.1.le ht.2.le)
      (fun i => add_nonneg (mul_nonneg (sub_nonneg.2 ht.2.le) (h.slack_nonneg i))
        (mul_nonneg ht.1.le (hδ' i))) fun i => by rw [hz]; exact mul_pos (hu0 i) (hpos i)
    have hl (i) : B i * Real.log (u i * (1 + t * (w i / u i - 1))) =
        B i * Real.log (u i) + B i * Real.log (1 + t * (w i / u i - 1)) := by
      rw [Real.log_mul (hu0 i).ne' (hpos i).ne', mul_add]
    simp only [qlPrimalObj, hz, hl, sum_sub_distrib, sum_add_distrib, ← mul_sum] at hm
    change _ ≤ ∑ i, B i * Real.log (u i) - ∑ i, δ i at hm
    linarith

/-- **Strong duality.** [A solution of the quasilinear program](hyp:h) [satisfies the KKT
conditions with the multipliers `β i = B i / (⟨v i, x i⟩ + δ i) ≤ 1` and the prices
`max_i β i v i`](goal). -/
theorem IsQLPrimalOptimal.isQLKKT [Nonempty ι] (h : IsQLPrimalOptimal μ v B x δ)
    (hv : ∀ i, Integrable (v i) μ) (hv0 : ∀ i, ∀ᵐ θ ∂μ, 0 ≤ v i θ) (hB : ∀ i, 0 < B i) :
    IsQLKKT μ v B x δ (maxPrice v (qlMultiplier μ v B x δ)) (qlMultiplier μ v B x δ) ∧
      ∀ i, qlMultiplier μ v B x δ i ≤ 1 := by
  classical
  set β := qlMultiplier μ v B x δ with hβ
  have hβ0 (i) : 0 < β i := div_pos (hB i) (h.pos i)
  have hBe (i) : β i * (pair μ (v i) (x i) + δ i) = B i := div_mul_cancel₀ _ (h.pos i).ne'
  have hfo {y : ι → Θ → ℝ} {δ' : ι → ℝ} (hy : IsFeasible μ y) (hδ' : ∀ i, 0 ≤ δ' i) :=
    h.first_order hv hv0 hB hy hδ'
  -- moving one slack `δ i` to `s ≥ 0`
  have hone (i) {s : ℝ} (hs : 0 ≤ s) : β i * (s - δ i) ≤ s - δ i := by
    have := hfo h.feasible (δ' := Function.update δ i s) fun j => by
      by_cases hj : j = i
      · subst hj; simpa using hs
      · simpa [Function.update_of_ne hj] using h.slack_nonneg j
    rw [← hβ, ← sum_congr rfl fun i _ => hBe i] at this
    have e1 : ∑ j, (β j * (pair μ (v j) (x j) + Function.update δ i s j) -
        β j * (pair μ (v j) (x j) + δ j)) = β i * (s - δ i) := by
      rw [sum_eq_single i]
      · rw [Function.update_self]; ring
      · intro j _ hj; rw [Function.update_of_ne hj]; ring
      · simp
    have e2 : ∑ j, Function.update δ i s j - ∑ j, δ j = s - δ i := by
      rw [← sum_sub_distrib, sum_eq_single i]
      · rw [Function.update_self]
      · intro j _ hj; rw [Function.update_of_ne hj]; ring
      · simp
    rw [sum_sub_distrib] at e1
    linarith
  have hβ1 (i) : β i ≤ 1 := by
    have := hone i (add_nonneg (h.slack_nonneg i) zero_le_one)
    linarith
  have hun (i) : δ i * (1 - β i) = 0 := by
    have := hone i le_rfl
    refine le_antisymm (by linarith) (mul_nonneg (h.slack_nonneg i) (sub_nonneg.2 (hβ1 i)))
  obtain ⟨h1, h2⟩ := slack_of_forall_le hv hv0 (fun i => (hβ0 i).le) h.feasible fun y hy => by
    have := hfo hy h.slack_nonneg
    rw [← hβ, ← sum_congr rfl fun i _ => hBe i] at this
    simp only [mul_add, sum_add_distrib] at this
    linarith
  exact ⟨⟨h1, fun i => by rw [hβ, qlMultiplier, div_div_cancel₀ (hB i).ne'], hun, h2⟩, hβ1⟩

theorem IsQLPrimalOptimal.isQLDualOptimal [Nonempty ι] (h : IsQLPrimalOptimal μ v B x δ)
    (hv : ∀ i, Integrable (v i) μ) (hv0 : ∀ i, ∀ᵐ θ ∂μ, 0 ≤ v i θ) (hB : ∀ i, 0 < B i) :
    IsQLDualOptimal μ v B (maxPrice v (qlMultiplier μ v B x δ)) (qlMultiplier μ v B x δ) := by
  have hβ0 (i) : 0 < qlMultiplier μ v B x δ i := div_pos (hB i) (h.pos i)
  obtain ⟨hk, h1⟩ := h.isQLKKT hv hv0 hB
  exact (hk.isOptimal hv hB h.feasible h.slack_nonneg
    (isDualFeasible_maxPrice hv hv0 fun i => (hβ0 i).le) h1 hβ0).2

theorem IsQLPrimalOptimal.isQLKKT_of_isQLDualOptimal [Nonempty ι]
    (h : IsQLPrimalOptimal μ v B x δ) (hd : IsQLDualOptimal μ v B p β)
    (hv : ∀ i, Integrable (v i) μ) (hv0 : ∀ i, ∀ᵐ θ ∂μ, 0 ≤ v i θ) (hB : ∀ i, 0 < B i) :
    IsQLKKT μ v B x δ p β := by
  have hd' := h.isQLDualOptimal hv hv0 hB
  have e := (isQLKKT_iff_eq hv hB h.feasible h.slack_nonneg h.pos hd'.feasible hd'.le_one
    hd'.pos).1 (h.isQLKKT hv hv0 hB).1
  refine (isQLKKT_iff_eq hv hB h.feasible h.slack_nonneg h.pos hd.feasible hd.le_one hd.pos).2
    (le_antisymm (ql_weak_duality hv hB h.feasible h.slack_nonneg h.pos hd.feasible hd.le_one
      hd.pos) ?_)
  rw [e]
  exact hd.min _ _ hd'.feasible hd'.le_one hd'.pos

/-- **Optimal pairs are the KKT points**, for [feasible](hyp:hx,hδ,hd,hβ1) points with
[`β > 0`](hyp:hβ). The utility condition is `⟨v i, x i⟩ + δ i = B i / β i`. -/
theorem isQLOptimal_iff_isQLKKT [Nonempty ι] (hv : ∀ i, Integrable (v i) μ)
    (hv0 : ∀ i, ∀ᵐ θ ∂μ, 0 ≤ v i θ) (hB : ∀ i, 0 < B i) (hx : IsFeasible μ x)
    (hδ : ∀ i, 0 ≤ δ i) (hd : IsDualFeasible μ v p β) (hβ1 : ∀ i, β i ≤ 1) (hβ : ∀ i, 0 < β i) :
    IsQLPrimalOptimal μ v B x δ ∧ IsQLDualOptimal μ v B p β ↔ IsQLKKT μ v B x δ p β :=
  ⟨fun h => h.1.isQLKKT_of_isQLDualOptimal h.2 hv hv0 hB,
    fun h => h.isOptimal hv hB hx hδ hd hβ1 hβ⟩

/-- [Every dual solution has the multipliers and prices of the primal solution `(x, δ)`](goal). -/
theorem IsQLPrimalOptimal.dual_unique [Nonempty ι] (h : IsQLPrimalOptimal μ v B x δ)
    (hd : IsQLDualOptimal μ v B p β) (hv : ∀ i, Integrable (v i) μ)
    (hv0 : ∀ i, ∀ᵐ θ ∂μ, 0 ≤ v i θ) (hB : ∀ i, 0 < B i) :
    β = qlMultiplier μ v B x δ ∧ p =ᵐ[μ] maxPrice v β := by
  have hk := h.isQLKKT_of_isQLDualOptimal hd hv hv0 hB
  have hβ : β = qlMultiplier μ v B x δ := funext fun i => by
    rw [qlMultiplier, hk.utility i, div_div_cancel₀ (hB i).ne']
  refine ⟨hβ, ?_⟩
  have hm := isDualFeasible_maxPrice hv hv0 fun i => (hd.pos i).le
  have hle : maxPrice v β ≤ᵐ[μ] p := by
    filter_upwards [ae_all_iff.2 hd.feasible.le] with θ hθ using maxPrice_le hθ
  refine ((integral_eq_iff_of_ae_le hm.price_int hd.feasible.price_int hle).1
    (le_antisymm (integral_mono_ae hm.price_int hd.feasible.price_int hle) ?_)).symm
  have := hd.min _ _ hm hd.le_one hd.pos
  simpa [dualObj] using this

/-! ### Equilibria -/

theorem pair_sub_left {w z : Θ → ℝ} (hw : Integrable w μ) (hp : Integrable p μ)
    (hz : IsBundle μ z) : pair μ (fun θ => w θ - p θ) z = pair μ w z - pair μ p z := by
  simp only [pair, sub_mul]
  exact integral_sub (hz.integrable_mul hw) (hz.integrable_mul hp)

/-- [An equilibrium](hyp:h) [satisfies the KKT conditions with `δ i` the unspent budget](goal). -/
theorem IsQLEquilibrium.exists_isQLKKT (h : IsQLEquilibrium μ v B x p)
    (hv : ∀ i, Integrable (v i) μ) (hB : ∀ i, 0 < B i) :
    ∃ δ β : ι → ℝ, (∀ i, 0 ≤ δ i) ∧ IsDualFeasible μ v p β ∧ (∀ i, β i ≤ 1) ∧ (∀ i, 0 < β i) ∧
      IsQLKKT μ v B x δ p β := by
  set g : ι → ℝ := fun i => pair μ (v i) (x i) - pair μ p (x i) with hg
  have hopt (i) {z : Θ → ℝ} (hz : IsBundle μ z) (hc : pair μ p z ≤ B i) :
      pair μ (v i) z - pair μ p z ≤ g i := by
    have := (h.mem_demand i).2.2 z hz hc
    rwa [pair_sub_left (hv i) h.price_int hz,
      pair_sub_left (hv i) h.price_int (h.feasible.isBundle i)] at this
  have hg0 (i) : 0 ≤ g i := by
    have := hopt i (isBundle_const le_rfl) (by rw [pair_const, zero_mul]; exact (hB i).le)
    simpa [pair_const] using this
  have hq (i) : pair μ p (x i) ≤ B i := (h.mem_demand i).2.1
  -- the value of a bundle is at most its cost times `1 + g / B`
  have hval (i) {z : Θ → ℝ} (hz : IsBundle μ z) :
      B i * pair μ (v i) z ≤ (B i + g i) * pair μ p z := by
    rcases (pair_nonneg h.price_nonneg hz.nonneg).eq_or_lt with h0 | h0
    · have hle : pair μ (v i) z ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have := hopt i (hz.const_mul (c := (g i + 1) / pair μ (v i) z)
          (div_nonneg (by linarith [hg0 i]) hpos.le))
          (by rw [pair_const_mul, ← h0, mul_zero]; exact (hB i).le)
        rw [pair_const_mul, pair_const_mul, ← h0, div_mul_cancel₀ _ hpos.ne'] at this
        linarith
      rw [← h0, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hB i).le hle
    · have := hopt i (hz.const_mul (c := B i / pair μ p z) (div_nonneg (hB i).le h0.le))
        (by rw [pair_const_mul, div_mul_cancel₀ _ h0.ne'])
      rw [pair_const_mul, pair_const_mul, div_mul_cancel₀ _ h0.ne', div_mul_eq_mul_div,
        sub_le_iff_le_add, div_le_iff₀ h0] at this
      linarith
  have hS (i) : 0 < B i + g i := add_pos_of_pos_of_nonneg (hB i) (hg0 i)
  refine ⟨fun i => B i - pair μ p (x i), fun i => B i / (B i + g i),
    fun i => sub_nonneg.2 (hq i), ⟨h.price_int, h.price_nonneg,
      fun i => (div_pos (hB i) (hS i)).le, fun i => ?_⟩,
    fun i => (div_le_one (hS i)).2 (by linarith [hg0 i]), fun i => div_pos (hB i) (hS i),
    h.clears, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have h0 : 0 ≤ᵐ[μ] fun θ => (B i + g i) * p θ - B i * v i θ := by
      refine ae_nonneg_of_forall_setIntegral_nonneg
        ((h.price_int.const_mul _).sub ((hv i).const_mul _)) fun s hs _ => ?_
      have := hval i (isBundle_indicator hs.nullMeasurableSet)
      rw [pair_indicator hs.nullMeasurableSet, pair_indicator hs.nullMeasurableSet] at this
      rw [integral_sub (h.price_int.const_mul _).integrableOn ((hv i).const_mul _).integrableOn,
        integral_const_mul, integral_const_mul]
      exact sub_nonneg.2 this
    filter_upwards [h0] with θ h1
    have h2 : 0 ≤ (B i + g i) * p θ - B i * v i θ := h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (hS i)]
    linarith
  · rw [div_div_cancel₀ (hB i).ne']
    simp only [hg]
    ring
  all_goals
    have hgap : (B i - pair μ p (x i)) * g i = 0 := by
      rcases (pair_nonneg h.price_nonneg (h.feasible.nonneg i)).eq_or_lt with h0 | h0
      · have := hval i (h.feasible.isBundle i)
        rw [← h0, mul_zero] at this
        have h1 : pair μ (v i) (x i) ≤ 0 := by nlinarith [hB i]
        have h2 : g i = 0 := le_antisymm (by simp only [hg]; linarith) (hg0 i)
        rw [h2, mul_zero]
      · have := hval i (h.feasible.isBundle i)
        have e : pair μ (v i) (x i) = g i + pair μ p (x i) := by simp only [hg]; ring
        rw [e] at this
        exact le_antisymm (by linarith) (mul_nonneg (sub_nonneg.2 (hq i)) (hg0 i))
  · have := (hS i).ne'
    rw [show 1 - B i / (B i + g i) = g i / (B i + g i) by field_simp; ring, ← mul_div_assoc,
      hgap, zero_div]
  · refine (pair_sub_mul hv h.price_int h.feasible (fun i => B i / (B i + g i)) i).trans ?_
    rw [div_mul_eq_mul_div, sub_eq_zero, eq_div_iff (hS i).ne']
    have e : pair μ (v i) (x i) = g i + pair μ p (x i) := by simp only [hg]; ring
    rw [e]
    linarith

/-- [KKT points are equilibria](goal). -/
theorem IsQLKKT.isQLEquilibrium (h : IsQLKKT μ v B x δ p β) (hv : ∀ i, Integrable (v i) μ)
    (hx : IsFeasible μ x) (hδ : ∀ i, 0 ≤ δ i) (hd : IsDualFeasible μ v p β)
    (hβ1 : ∀ i, β i ≤ 1) (hβ : ∀ i, 0 < β i) : IsQLEquilibrium μ v B x p := by
  refine ⟨hd.price_int, hd.price_nonneg, hx, fun i => ?_, h.clears⟩
  have h1 := h.slack i
  rw [pair_sub_mul hv hd.price_int hx] at h1
  have h2 : β i * (pair μ (v i) (x i) + δ i) = B i := by
    rw [h.utility i, mul_div_cancel₀ _ (hβ i).ne']
  have h3 := h.unspent i
  have hcost : pair μ p (x i) = B i - δ i := by linarith
  refine ⟨hx.isBundle i, by linarith [hδ i], fun z hz hc => ?_⟩
  rw [pair_sub_left (hv i) hd.price_int hz, pair_sub_left (hv i) hd.price_int (hx.isBundle i)]
  have h4 := pair_mono_left hz ((hv i).const_mul (β i)) hd.price_int (hd.le i)
  rw [pair_const_mul_left] at h4
  refine le_of_mul_le_mul_left ?_ (hβ i)
  have h5 := mul_le_mul_of_nonneg_right hc (sub_nonneg.2 (hβ1 i))
  rw [hcost]
  linarith

/-- **Quasilinear equilibria are the optimal solutions.** [`(x, p)` is an equilibrium exactly when,
for some `δ` and `β`, `(x, δ)` solves the primal and `(p, β)` the dual](goal). -/
theorem isQLEquilibrium_iff_isQLOptimal [Nonempty ι] (hv : ∀ i, Integrable (v i) μ)
    (hv0 : ∀ i, ∀ᵐ θ ∂μ, 0 ≤ v i θ) (hB : ∀ i, 0 < B i) :
    IsQLEquilibrium μ v B x p ↔
      ∃ δ β, IsQLPrimalOptimal μ v B x δ ∧ IsQLDualOptimal μ v B p β := by
  constructor
  · intro h
    obtain ⟨δ, β, hδ, hd, hβ1, hβ, hk⟩ := h.exists_isQLKKT hv hB
    exact ⟨δ, β, hk.isOptimal hv hB h.feasible hδ hd hβ1 hβ⟩
  · rintro ⟨δ, β, h, hd⟩
    exact (h.isQLKKT_of_isQLDualOptimal hd hv hv0 hB).isQLEquilibrium hv h.feasible
      h.slack_nonneg hd.feasible hd.le_one hd.pos

/-! ### Existence -/

/-- For fixed value `a`, the best slack is `max 0 (b - a)`: [no `s ≥ 0` does better](goal). -/
theorem mul_log_sub_le {a b s : ℝ} (hb : 0 < b) (hs : 0 ≤ s) (h : 0 < a + s) :
    b * Real.log (a + s) - s ≤ b * Real.log (max a b) - (max a b - a) := by
  have hm : 0 < max a b := lt_max_of_lt_right hb
  have h1 : Real.log (a + s) - Real.log (max a b) ≤ (a + s) / max a b - 1 := by
    rw [← Real.log_div h.ne' hm.ne']
    exact Real.log_le_sub_one_of_pos (div_pos h hm)
  have h2 : b * ((a + s) / max a b - 1) ≤ a + s - max a b := by
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab, mul_sub, mul_div_cancel₀ _ hb.ne', mul_one]
    · have ha' : 0 < a := hb.trans_le hab
      rw [max_eq_left hab, show b * ((a + s) / a - 1) = b * s / a by field_simp; ring,
        div_le_iff₀ ha']
      nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hb.le]

/-- **The quasilinear program has a solution**, for any finite measure. The slack of a buyer is what
is missing from the value `⟨v i, x i⟩` to the budget. -/
theorem exists_isQLPrimalOptimal [IsFiniteMeasure μ] (hv : ∀ i, Integrable (v i) μ)
    (hB : ∀ i, 0 < B i) : ∃ x δ, IsQLPrimalOptimal μ v B x δ := by
  have hm (u : ι → ℝ) (i) : 0 < max (u i) (B i) := lt_max_of_lt_right (hB i)
  have hcont : Continuous fun u : ι → ℝ =>
      ∑ i, (B i * Real.log (max (u i) (B i)) - (max (u i) (B i) - u i)) := by
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : Continuous fun u : ι → ℝ => max (u i) (B i) := by fun_prop
    exact ((h1.log fun u => (hm u i).ne').const_mul _).sub (h1.sub (continuous_apply i))
  have h0 : IsFeasible μ fun (_ : ι) (_ : Θ) => (0 : ℝ) :=
    isFeasible_const (c := fun _ => 0) (fun _ => le_rfl) (by simp)
  obtain ⟨u, ⟨x, hx, hu⟩, hmax⟩ := (isCompact_utilitySet hv).exists_isMaxOn
    ⟨_, _, h0, fun i => rfl⟩ hcont.continuousOn
  obtain rfl : u = fun i => pair μ (v i) (x i) := funext hu
  refine ⟨x, fun i => max (pair μ (v i) (x i)) (B i) - pair μ (v i) (x i), hx,
    fun i => sub_nonneg.2 (le_max_left _ _), fun i => ?_, fun y δ' hy hδ' hpos => ?_⟩
  · rw [add_sub_cancel]
    exact hm (fun i => pair μ (v i) (x i)) i
  · refine le_trans ?_ ((hmax ⟨y, hy, fun i => rfl⟩).trans (le_of_eq ?_))
    · exact sum_le_sum fun i _ => mul_log_sub_le (hB i) (hδ' i) (hpos i)
    · simp only [qlPrimalObj, add_sub_cancel]

/-- **Theorem 10(a) in general form.** On an atomless finite measure space [the quasilinear program
has a pure solution](goal). -/
theorem exists_isQLPrimalOptimal_pure [IsFiniteMeasure μ] [IsAtomless μ]
    (hv : ∀ i, Integrable (v i) μ) (hB : ∀ i, 0 < B i) :
    ∃ x δ, IsQLPrimalOptimal μ v B x δ ∧ IsPure μ x := by
  obtain ⟨x, δ, hx⟩ := exists_isQLPrimalOptimal hv hB
  have hu : (fun i => pair μ (v i) (x i)) ∈ pureUtilitySet μ v :=
    pureUtilitySet_eq hv ▸ ⟨x, hx.feasible, fun i => rfl⟩
  obtain ⟨A, hA, hd, he⟩ := hu
  have he' (i) : pair μ (v i) (pureAlloc A i) = pair μ (v i) (x i) := by
    rw [pair_pureAlloc hA]; exact (he i).symm
  refine ⟨pureAlloc A, δ, ⟨(isPure_pureAlloc hA hd).isFeasible, hx.slack_nonneg,
    fun i => he' i ▸ hx.pos i, fun y δ' hy hδ' hpos => (hx.max y δ' hy hδ' hpos).trans
      (le_of_eq ?_)⟩, isPure_pureAlloc hA hd⟩
  simp only [qlPrimalObj, he']

/-- [The quasilinear dual has a solution, with unique multipliers and almost everywhere unique
prices `max_i β i v i`](goal). -/
theorem exists_qlDual_unique [Nonempty ι] [IsFiniteMeasure μ] (hv : ∀ i, Integrable (v i) μ)
    (hv0 : ∀ i, ∀ᵐ θ ∂μ, 0 ≤ v i θ) (hB : ∀ i, 0 < B i) :
    ∃ β : ι → ℝ, IsQLDualOptimal μ v B (maxPrice v β) β ∧
      ∀ p' β', IsQLDualOptimal μ v B p' β' → β' = β ∧ p' =ᵐ[μ] maxPrice v β := by
  obtain ⟨x, δ, hx⟩ := exists_isQLPrimalOptimal hv hB
  refine ⟨_, hx.isQLDualOptimal hv hv0 hB, fun p' β' h => ?_⟩
  obtain ⟨rfl, hp⟩ := hx.dual_unique h hv hv0 hB
  exact ⟨rfl, hp⟩

/-- **Bounds.** At [a KKT point](hyp:h), [`B i / β i ≤ v i (Θ) + B i`, so
`B i / (v i (Θ) + B i) ≤ β i`](goal). -/
theorem IsQLKKT.multiplier_bounds (h : IsQLKKT μ v B x δ p β) (hv : ∀ i, Integrable (v i) μ)
    (hv0 : ∀ i, ∀ᵐ θ ∂μ, 0 ≤ v i θ) (hB : ∀ i, 0 < B i) (hx : IsFeasible μ x)
    (hβ : ∀ i, 0 < β i) (i : ι) :
    B i / β i ≤ ∫ θ, v i θ ∂μ + B i ∧ B i / (∫ θ, v i θ ∂μ + B i) ≤ β i := by
  have hV : 0 ≤ ∫ θ, v i θ ∂μ := integral_nonneg_of_ae (hv0 i)
  have h1 : pair μ (v i) (x i) ≤ ∫ θ, v i θ ∂μ := by
    have := pair_mono_right (hx.isBundle i) (isBundle_const zero_le_one) (hv i) (hv0 i)
      (hx.le_one i)
    rwa [pair_const, one_mul] at this
  have h2 : δ i ≤ B i := by
    rcases mul_eq_zero.1 (h.unspent i) with h0 | h0
    · rw [h0]; exact (hB i).le
    · have h3 := h.utility i
      rw [show β i = 1 by linarith, div_one] at h3
      linarith [pair_nonneg (hv0 i) (hx.nonneg i)]
  have h3 : B i / β i ≤ ∫ θ, v i θ ∂μ + B i := by rw [← h.utility i]; linarith
  refine ⟨h3, ?_⟩
  rw [div_le_iff₀ (by linarith [hB i])]
  rw [div_le_iff₀ (hβ i)] at h3
  linarith

end ExperimentLib.Economics.Continuum
