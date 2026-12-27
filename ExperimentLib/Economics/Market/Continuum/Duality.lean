module

public import ExperimentLib.Economics.Market.Continuum.Basic
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Eisenberg–Gale duality on a measure space of items

For budgets `B i > 0`, the Eisenberg–Gale program maximizes `∑ B i log ⟨v i, x i⟩` over feasible
allocations, and its dual minimizes `∫ p - ∑ B i log β i` over prices and multipliers with
`p ≥ β i v i`. Both are attained exactly at market equilibria. Nothing here needs compactness: a
solution of the primal is a hypothesis where one is needed, and
`ExperimentLib.Economics.Market.Continuum.Existence` supplies it.

The gap identity `gap_eq` carries a slack `δ i`, zero for linear utilities, so that the quasilinear
program of `ExperimentLib.Economics.Market.Continuum.Quasilinear` uses it too.

## Main definitions

* `primalObj`, `IsPrimalOptimal`: the Eisenberg–Gale program.
* `dualObj`, `IsDualFeasible`, `IsDualOptimal`: its dual. `egConst`: the constant between them.
* `IsKKT`: the optimality conditions. `maxPrice`: the price `max_i β i v i`.

## Main results

* `weak_duality`, `isKKT_iff_eq`: weak duality, with equality exactly under the KKT conditions.
* `IsEquilibrium.isKKT`, `IsKKT.isEquilibrium`: equilibria are the KKT points.
* `IsPrimalOptimal.exists_isKKT`: strong duality.
* `isEquilibrium_iff_isOptimal`: equilibria are the pairs of optimal solutions.

## References

* Gao and Kroer, "Infinite-Dimensional Fisher Markets and Tractable Fair Division" (2021)
  [gao2021infinite].
-/

open MeasureTheory Finset Filter Topology

@[expose] public section

namespace ExperimentLib.Economics.Continuum

variable {Θ ι : Type*} [MeasurableSpace Θ] {μ : Measure Θ}

/-! ### Demand -/

section Demand

variable {w p y : Θ → ℝ} {b : ℝ}

/-- [A demanded bundle `y`](hyp:hy) has the best value per unit of money:
[`b w ≤ ⟨w, y⟩ p` almost everywhere](goal). The budget may be zero. -/
theorem mul_le_of_mem_demand (hw : Integrable w μ) (hp : Integrable p μ)
    (hp0 : ∀ᵐ θ ∂μ, 0 ≤ p θ) (hb : 0 ≤ b) (hy : y ∈ demand μ w p b) :
    ∀ᵐ θ ∂μ, b * w θ ≤ pair μ w y * p θ := by
  have key : ∀ z, IsBundle μ z → b * pair μ w z ≤ pair μ w y * pair μ p z := by
    intro z hz
    rcases (pair_nonneg hp0 hz.nonneg).eq_or_lt with h | h
    · have hle : pair μ w z ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have := hy.2.2 _ (hz.const_mul (c := (|pair μ w y| + 1) / pair μ w z) (by positivity))
          (by rw [pair_const_mul, ← h]; simpa using hb)
        rw [pair_const_mul, div_mul_cancel₀ _ hpos.ne'] at this
        linarith [le_abs_self (pair μ w y)]
      rw [← h, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hb hle
    · have := hy.2.2 _ (hz.const_mul (c := b / pair μ p z) (by positivity))
        (by rw [pair_const_mul, div_mul_cancel₀ _ h.ne'])
      rwa [pair_const_mul, div_mul_eq_mul_div, div_le_iff₀ h] at this
  have h0 : 0 ≤ᵐ[μ] fun θ => pair μ w y * p θ - b * w θ := by
    refine ae_nonneg_of_forall_setIntegral_nonneg ((hp.const_mul _).sub (hw.const_mul _))
      fun s hs _ => ?_
    have := key _ (isBundle_indicator hs.nullMeasurableSet)
    rw [pair_indicator hs.nullMeasurableSet, pair_indicator hs.nullMeasurableSet] at this
    rw [integral_sub (hp.const_mul _).integrableOn (hw.const_mul _).integrableOn,
      integral_const_mul, integral_const_mul]
    exact sub_nonneg.2 this
  filter_upwards [h0] with θ h using sub_nonneg.1 h

/-- [A buyer with some demand](hyp:hy) [does not value free items](goal). -/
theorem pair_eq_zero_of_mem_demand (hw0 : ∀ᵐ θ ∂μ, 0 ≤ w θ) (hb : 0 ≤ b)
    (hy : y ∈ demand μ w p b) {z : Θ → ℝ} (hz : IsBundle μ z) (h : pair μ p z = 0) :
    pair μ w z = 0 := by
  refine le_antisymm ?_ (pair_nonneg hw0 hz.nonneg)
  by_contra hpos
  push Not at hpos
  have := hy.2.2 _ (hz.const_mul (c := (|pair μ w y| + 1) / pair μ w z) (by positivity))
    (by rw [pair_const_mul, h]; simpa using hb)
  rw [pair_const_mul, div_mul_cancel₀ _ hpos.ne'] at this
  linarith [le_abs_self (pair μ w y)]

/-- [A buyer with a positive budget and some value gets positive utility](goal). -/
theorem pair_pos_of_mem_demand (hw : 0 < ∫ θ, w θ ∂μ) (hp0 : ∀ᵐ θ ∂μ, 0 ≤ p θ) (hb : 0 < b)
    (hy : y ∈ demand μ w p b) : 0 < pair μ w y := by
  have hP : 0 ≤ ∫ θ, p θ ∂μ := integral_nonneg_of_ae hp0
  have hc : 0 < b / (∫ θ, p θ ∂μ + 1) := by positivity
  have := hy.2.2 _ (isBundle_const hc.le) (by
    rw [pair_const, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith)
  rw [pair_const] at this
  exact (mul_pos hc hw).trans_le this

/-- [A buyer with positive utility spends the whole budget](goal). -/
theorem cost_eq_of_mem_demand (hw : Integrable w μ) (hp : Integrable p μ)
    (hp0 : ∀ᵐ θ ∂μ, 0 ≤ p θ) (hb : 0 ≤ b) (hy : y ∈ demand μ w p b) (hu : 0 < pair μ w y) :
    pair μ p y = b := by
  refine le_antisymm hy.2.1 ?_
  have := pair_mono_left hy.1 (hw.const_mul b) (hp.const_mul (pair μ w y))
    (mul_le_of_mem_demand hw hp hp0 hb hy)
  rw [pair_const_mul_left, pair_const_mul_left] at this
  nlinarith

/-- [A buyer with positive utility](hyp:hu) [holds only items with the best value per unit of
money](goal). -/
theorem ae_eq_of_mem_demand (hw : Integrable w μ) (hp : Integrable p μ)
    (hp0 : ∀ᵐ θ ∂μ, 0 ≤ p θ) (hb : 0 ≤ b) (hy : y ∈ demand μ w p b) (hu : 0 < pair μ w y) :
    ∀ᵐ θ ∂μ, y θ ≠ 0 → pair μ w y * p θ = b * w θ := by
  have hle := mul_le_of_mem_demand hw hp hp0 hb hy
  have hi1 := hy.1.integrable_mul (hp.const_mul (pair μ w y))
  have hi2 := hy.1.integrable_mul (hw.const_mul b)
  have h0 := (integral_eq_zero_iff_of_nonneg_ae
    (f := fun θ => pair μ w y * p θ * y θ - b * w θ * y θ)
    (by filter_upwards [hle, hy.1.nonneg] with θ h h' using
      sub_nonneg.2 (mul_le_mul_of_nonneg_right h h')) (hi1.sub hi2)).1 (by
      rw [integral_sub hi1 hi2]
      change pair μ (fun θ => pair μ w y * p θ) y - pair μ (fun θ => b * w θ) y = 0
      rw [pair_const_mul_left, pair_const_mul_left, cost_eq_of_mem_demand hw hp hp0 hb hy hu]
      ring)
  filter_upwards [h0] with θ h hne
  rw [← sub_mul] at h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hne)

end Demand

/-! ### The programs -/

variable [Fintype ι] {v x y : ι → Θ → ℝ} {B β β' : ι → ℝ} {p p' : Θ → ℝ}

/-- [The Eisenberg–Gale objective](goal) `∑ i, B i log ⟨v i, x i⟩`. -/
noncomputable def primalObj (μ : Measure Θ) (v : ι → Θ → ℝ) (B : ι → ℝ) (x : ι → Θ → ℝ) : ℝ :=
  ∑ i, B i * Real.log (pair μ (v i) (x i))

/-- [A solution of the Eisenberg–Gale program](goal). Lean's logarithm is `0` at `0`, so positive
utilities are a separate condition, and only allocations with positive utilities compete: the
objective of the others is `-∞`. -/
structure IsPrimalOptimal (μ : Measure Θ) (v : ι → Θ → ℝ) (B : ι → ℝ) (x : ι → Θ → ℝ) :
    Prop where
  feasible : IsFeasible μ x
  pos : ∀ i, 0 < pair μ (v i) (x i)
  max : ∀ y, IsFeasible μ y → (∀ i, 0 < pair μ (v i) (y i)) →
    primalObj μ v B y ≤ primalObj μ v B x

/-- [The dual objective](goal) `∫ p - ∑ i, B i log β i`. -/
noncomputable def dualObj (μ : Measure Θ) (B : ι → ℝ) (p : Θ → ℝ) (β : ι → ℝ) : ℝ :=
  ∫ θ, p θ ∂μ - ∑ i, B i * Real.log (β i)

/-- [Feasible points of the dual](goal): integrable prices `p ≥ 0` and multipliers `β ≥ 0` with
`p ≥ β i v i` almost everywhere. -/
structure IsDualFeasible (μ : Measure Θ) (v : ι → Θ → ℝ) (p : Θ → ℝ) (β : ι → ℝ) : Prop where
  price_int : Integrable p μ
  price_nonneg : ∀ᵐ θ ∂μ, 0 ≤ p θ
  nonneg : ∀ i, 0 ≤ β i
  le : ∀ i, ∀ᵐ θ ∂μ, β i * v i θ ≤ p θ

/-- [A solution of the dual](goal). The objective is `+∞` when some `β i` is zero, so only
positive multipliers compete. -/
structure IsDualOptimal (μ : Measure Θ) (v : ι → Θ → ℝ) (B : ι → ℝ) (p : Θ → ℝ) (β : ι → ℝ) :
    Prop where
  feasible : IsDualFeasible μ v p β
  pos : ∀ i, 0 < β i
  min : ∀ p' β', IsDualFeasible μ v p' β' → (∀ i, 0 < β' i) →
    dualObj μ B p β ≤ dualObj μ B p' β'

/-- [The constant](goal) `∑ i, B i - ∑ i, B i log (B i)` between the two programs. -/
noncomputable def egConst (B : ι → ℝ) : ℝ := ∑ i, B i - ∑ i, B i * Real.log (B i)

/-- [The KKT conditions](goal): unsold items are free, utilities are `B i / β i`, and buyers hold
only items at which `p = β i v i`. -/
structure IsKKT (μ : Measure Θ) (v : ι → Θ → ℝ) (B : ι → ℝ) (x : ι → Θ → ℝ) (p : Θ → ℝ)
    (β : ι → ℝ) : Prop where
  clears : pair μ p (fun θ => 1 - ∑ i, x i θ) = 0
  utility : ∀ i, pair μ (v i) (x i) = B i / β i
  slack : ∀ i, pair μ (fun θ => p θ - β i * v i θ) (x i) = 0

/-- [The price](goal) `max_i β i v i`. -/
noncomputable def maxPrice (v : ι → Θ → ℝ) (β : ι → ℝ) (θ : Θ) : ℝ := ⨆ i, β i * v i θ

/-! ### The gap identity -/

theorem pair_sub_mul (hv : ∀ i, Integrable (v i) μ) (hp : Integrable p μ) (hx : IsFeasible μ x)
    (β : ι → ℝ) (i : ι) : pair μ (fun θ => p θ - β i * v i θ) (x i) =
      pair μ p (x i) - β i * pair μ (v i) (x i) := by
  rw [← pair_const_mul_left]
  simp only [pair, sub_mul]
  exact integral_sub ((hx.isBundle i).integrable_mul hp)
    ((hx.isBundle i).integrable_mul ((hv i).const_mul (β i)))

theorem pair_leftover (hp : Integrable p μ) (hx : IsFeasible μ x) :
    pair μ p (fun θ => 1 - ∑ i, x i θ) = ∫ θ, p θ ∂μ - ∑ i, pair μ p (x i) := by
  simp only [pair, mul_sub, mul_one, mul_sum]
  rw [integral_sub hp (integrable_finsetSum _ fun i _ => (hx.isBundle i).integrable_mul hp),
    integral_finsetSum _ fun i _ => (hx.isBundle i).integrable_mul hp]

/-- The cost of a positive number `t` differing from `b`: [`t - b - b log (t / b) ≥ 0`](goal). -/
theorem sub_sub_mul_log_nonneg {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    0 ≤ t - b - b * Real.log (t / b) := by
  have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ht hb)) hb.le
  rw [mul_sub, mul_div_cancel₀ _ hb.ne'] at this
  linarith

theorem sub_sub_mul_log_eq_zero_iff {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    t - b - b * Real.log (t / b) = 0 ↔ t = b := by
  refine ⟨fun h => ?_, fun h => by simp [h, hb.ne']⟩
  by_contra hne
  have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos ht hb)
    fun h => hne ((div_eq_one_iff_eq hb.ne').1 h)) hb
  rw [mul_sub, mul_div_cancel₀ _ hb.ne'] at this
  linarith

/-- **The duality gap.** For [a feasible allocation](hyp:hx), slacks `δ`, and multipliers `β`,
[the dual value minus the primal value minus the constant is a sum of four terms, one for each
optimality condition](goal). -/
theorem gap_eq (hv : ∀ i, Integrable (v i) μ) (hp : Integrable p μ) (hx : IsFeasible μ x)
    (hB : ∀ i, 0 < B i) (hβ : ∀ i, 0 < β i) {δ : ι → ℝ}
    (hu : ∀ i, 0 < pair μ (v i) (x i) + δ i) :
    dualObj μ B p β - ∑ i, (B i * Real.log (pair μ (v i) (x i) + δ i) - δ i) - egConst B =
      pair μ p (fun θ => 1 - ∑ i, x i θ) + ∑ i, pair μ (fun θ => p θ - β i * v i θ) (x i) +
        ∑ i, δ i * (1 - β i) +
        ∑ i, (β i * (pair μ (v i) (x i) + δ i) - B i -
          B i * Real.log (β i * (pair μ (v i) (x i) + δ i) / B i)) := by
  have h (i) : Real.log (β i * (pair μ (v i) (x i) + δ i) / B i) =
      Real.log (β i) + Real.log (pair μ (v i) (x i) + δ i) - Real.log (B i) := by
    rw [Real.log_div (mul_pos (hβ i) (hu i)).ne' (hB i).ne', Real.log_mul (hβ i).ne' (hu i).ne']
  simp only [pair_leftover hp hx, pair_sub_mul hv hp hx, h, dualObj, egConst]
  rw [← sub_eq_zero]
  have e : ∑ i, (pair μ p (x i) - (pair μ p (x i) - β i * pair μ (v i) (x i)) - δ i * (1 - β i) -
      (β i * (pair μ (v i) (x i) + δ i) - B i - B i * (Real.log (β i) +
        Real.log (pair μ (v i) (x i) + δ i) - Real.log (B i))) - B i * Real.log (β i) -
      (B i * Real.log (pair μ (v i) (x i) + δ i) - δ i) - (B i - B i * Real.log (B i))) = 0 :=
    sum_eq_zero fun i _ => by ring
  simp only [sum_sub_distrib] at e ⊢
  linarith

/-! ### Weak duality and the KKT conditions -/

theorem IsDualFeasible.slack_nonneg (hd : IsDualFeasible μ v p β) (hx : IsFeasible μ x) (i : ι) :
    0 ≤ pair μ (fun θ => p θ - β i * v i θ) (x i) :=
  pair_nonneg (by filter_upwards [hd.le i] with θ h using sub_nonneg.2 h) (hx.nonneg i)

/-- **Weak duality.** For [a feasible allocation](hyp:hx) with [positive utilities](hyp:hu) and
[a dual feasible point](hyp:hd) with [positive multipliers](hyp:hβ), [the primal value plus the
constant is at most the dual value](goal). -/
theorem weak_duality (hv : ∀ i, Integrable (v i) μ) (hB : ∀ i, 0 < B i) (hx : IsFeasible μ x)
    (hu : ∀ i, 0 < pair μ (v i) (x i)) (hd : IsDualFeasible μ v p β) (hβ : ∀ i, 0 < β i) :
    egConst B + primalObj μ v B x ≤ dualObj μ B p β := by
  have := gap_eq hv hd.price_int hx hB hβ (δ := 0) (by simpa using hu)
  simp only [Pi.zero_apply, add_zero, sub_zero, zero_mul, sum_const_zero] at this
  have h1 := pair_nonneg hd.price_nonneg hx.isBundle_leftover.nonneg
  have h2 := sum_nonneg fun i (_ : i ∈ univ) => hd.slack_nonneg hx i
  have h3 := sum_nonneg fun i (_ : i ∈ univ) =>
    sub_sub_mul_log_nonneg (hB i) (mul_pos (hβ i) (hu i))
  rw [primalObj]
  linarith

/-- **KKT conditions.** [Weak duality holds with equality exactly when the KKT conditions
hold](goal). -/
theorem isKKT_iff_eq (hv : ∀ i, Integrable (v i) μ) (hB : ∀ i, 0 < B i) (hx : IsFeasible μ x)
    (hu : ∀ i, 0 < pair μ (v i) (x i)) (hd : IsDualFeasible μ v p β) (hβ : ∀ i, 0 < β i) :
    IsKKT μ v B x p β ↔ egConst B + primalObj μ v B x = dualObj μ B p β := by
  have := gap_eq hv hd.price_int hx hB hβ (δ := 0) (by simpa using hu)
  simp only [Pi.zero_apply, add_zero, sub_zero, zero_mul, sum_const_zero] at this
  have h1 := pair_nonneg hd.price_nonneg hx.isBundle_leftover.nonneg
  have h2 := fun i => hd.slack_nonneg hx i
  have h3 := fun i => sub_sub_mul_log_nonneg (hB i) (mul_pos (hβ i) (hu i))
  have h2' := sum_nonneg fun i (_ : i ∈ univ) => h2 i
  have h3' := sum_nonneg fun i (_ : i ∈ univ) => h3 i
  rw [primalObj]
  constructor
  · intro h
    have h0 : ∑ i, (β i * pair μ (v i) (x i) - B i -
        B i * Real.log (β i * pair μ (v i) (x i) / B i)) = 0 := sum_eq_zero fun i _ => by
      rw [sub_sub_mul_log_eq_zero_iff (hB i) (mul_pos (hβ i) (hu i)), h.utility i,
        mul_div_cancel₀ _ (hβ i).ne']
    rw [h.clears, sum_eq_zero fun i _ => h.slack i, h0] at this
    linarith
  · intro h
    refine ⟨by linarith, fun i => ?_, fun i => ?_⟩
    · have h0 := (sum_eq_zero_iff_of_nonneg fun i _ => h3 i).1 (by linarith) i (mem_univ i)
      rw [sub_sub_mul_log_eq_zero_iff (hB i) (mul_pos (hβ i) (hu i))] at h0
      rw [eq_div_iff (hβ i).ne', mul_comm, h0]
    · exact (sum_eq_zero_iff_of_nonneg fun i _ => h2 i).1 (by linarith) i (mem_univ i)

theorem IsKKT.pos (h : IsKKT μ v B x p β) (hB : ∀ i, 0 < B i) (hβ : ∀ i, 0 < β i) (i : ι) :
    0 < pair μ (v i) (x i) := h.utility i ▸ div_pos (hB i) (hβ i)

/-- [The KKT conditions make both points optimal](goal). -/
theorem IsKKT.isOptimal (h : IsKKT μ v B x p β) (hv : ∀ i, Integrable (v i) μ)
    (hB : ∀ i, 0 < B i) (hx : IsFeasible μ x) (hd : IsDualFeasible μ v p β)
    (hβ : ∀ i, 0 < β i) : IsPrimalOptimal μ v B x ∧ IsDualOptimal μ v B p β := by
  have hu := h.pos hB hβ
  have e := (isKKT_iff_eq hv hB hx hu hd hβ).1 h
  refine ⟨⟨hx, hu, fun y hy hy' => ?_⟩, hd, hβ, fun p' β' hd' hβ' => ?_⟩
  · linarith [weak_duality hv hB hy hy' hd hβ]
  · linarith [weak_duality hv hB hx hu hd' hβ']

/-! ### Equilibria and the KKT conditions -/

/-- The multipliers `B i / ⟨v i, x i⟩` of an allocation. -/
noncomputable def multiplier (μ : Measure Θ) (v : ι → Θ → ℝ) (B : ι → ℝ) (x : ι → Θ → ℝ)
    (i : ι) : ℝ := B i / pair μ (v i) (x i)

theorem IsEquilibrium.pos (h : IsEquilibrium μ v B x p) (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) (i : ι) : 0 < pair μ (v i) (x i) :=
  pair_pos_of_mem_demand (hv.pos i) h.price_nonneg (hB i) (h.mem_demand i)

/-- [At an equilibrium](hyp:h) [every buyer spends the whole budget](goal). -/
theorem IsEquilibrium.cost_eq (h : IsEquilibrium μ v B x p) (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) (i : ι) : pair μ p (x i) = B i :=
  cost_eq_of_mem_demand (hv.integrable i) h.price_int h.price_nonneg (hB i).le (h.mem_demand i)
    (h.pos hv hB i)

theorem IsEquilibrium.isDualFeasible (h : IsEquilibrium μ v B x p) (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) : IsDualFeasible μ v p (multiplier μ v B x) := by
  refine ⟨h.price_int, h.price_nonneg, fun i => (div_pos (hB i) (h.pos hv hB i)).le, fun i => ?_⟩
  filter_upwards [mul_le_of_mem_demand (hv.integrable i) h.price_int h.price_nonneg (hB i).le
    (h.mem_demand i)] with θ hθ
  rw [multiplier, div_mul_eq_mul_div, div_le_iff₀ (h.pos hv hB i)]
  linarith

/-- **Equilibria satisfy the KKT conditions**, [with the multipliers `B i / ⟨v i, x i⟩`](goal). -/
theorem IsEquilibrium.isKKT (h : IsEquilibrium μ v B x p) (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) : IsKKT μ v B x p (multiplier μ v B x) := by
  have hu := h.pos hv hB
  refine ⟨h.clears, fun i => ?_, fun i => ?_⟩
  · rw [multiplier, div_div_cancel₀ (hB i).ne']
  · rw [pair_sub_mul hv.integrable h.price_int h.feasible, h.cost_eq hv hB, multiplier,
      div_mul_cancel₀ _ (hu i).ne', sub_self]

/-- **KKT points are equilibria.** -/
theorem IsKKT.isEquilibrium (h : IsKKT μ v B x p β) (hv : ∀ i, Integrable (v i) μ)
    (hx : IsFeasible μ x) (hd : IsDualFeasible μ v p β) (hβ : ∀ i, 0 < β i) :
    IsEquilibrium μ v B x p := by
  refine ⟨hd.price_int, hd.price_nonneg, hx, fun i => ⟨hx.isBundle i, ?_, fun z hz hc => ?_⟩,
    h.clears⟩
  · have := h.slack i
    rw [pair_sub_mul hv hd.price_int hx, h.utility i, mul_div_cancel₀ _ (hβ i).ne'] at this
    linarith
  · have := pair_mono_left hz ((hv i).const_mul (β i)) hd.price_int (hd.le i)
    rw [pair_const_mul_left] at this
    rw [h.utility i, le_div_iff₀ (hβ i)]
    linarith

/-- Buyers hold only items they win: [`p = β i v i` almost everywhere on `{x i ≠ 0}`](goal). -/
theorem IsKKT.ae_eq (h : IsKKT μ v B x p β) (hv : ∀ i, Integrable (v i) μ)
    (hx : IsFeasible μ x) (hd : IsDualFeasible μ v p β) (i : ι) :
    ∀ᵐ θ ∂μ, x i θ ≠ 0 → p θ = β i * v i θ := by
  have h0 := (integral_eq_zero_iff_of_nonneg_ae
    (by filter_upwards [hd.le i, hx.nonneg i] with θ h h' using mul_nonneg (sub_nonneg.2 h) h')
    ((hx.isBundle i).integrable_mul (hd.price_int.sub ((hv i).const_mul (β i))))).1 (h.slack i)
  filter_upwards [h0] with θ h hne
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hne)

/-- [Items with a nonzero price are sold in full](goal). -/
theorem IsKKT.ae_sum_eq (h : IsKKT μ v B x p β) (hx : IsFeasible μ x)
    (hd : IsDualFeasible μ v p β) : ∀ᵐ θ ∂μ, p θ ≠ 0 → ∑ i, x i θ = 1 := by
  have h0 := (integral_eq_zero_iff_of_nonneg_ae
    (by filter_upwards [hd.price_nonneg, hx.sum_le] with θ h h' using
      mul_nonneg h (sub_nonneg.2 h'))
    (hx.isBundle_leftover.integrable_mul hd.price_int)).1 h.clears
  filter_upwards [h0] with θ h1 hp
  linarith [(mul_eq_zero.1 h1).resolve_left hp]

/-- [Prices are what the holders of each item would pay](goal). -/
theorem IsKKT.price_eq_sum (h : IsKKT μ v B x p β) (hv : ∀ i, Integrable (v i) μ)
    (hx : IsFeasible μ x) (hd : IsDualFeasible μ v p β) :
    ∀ᵐ θ ∂μ, p θ = ∑ i, β i * (v i θ * x i θ) := by
  filter_upwards [h.ae_sum_eq hx hd, ae_all_iff.2 fun i => h.ae_eq hv hx hd i] with θ h1 h2
  have h3 : p θ = ∑ i, p θ * x i θ := by
    rw [← mul_sum]
    by_cases hp : p θ = 0
    · simp [hp]
    · rw [h1 hp, mul_one]
  rw [h3]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : x i θ = 0
  · simp [hi]
  · rw [h2 i hi]; ring

/-! ### The price `max_i β i v i` -/

omit [MeasurableSpace Θ] in
theorem le_maxPrice (v : ι → Θ → ℝ) (β : ι → ℝ) (i : ι) (θ : Θ) :
    β i * v i θ ≤ maxPrice v β θ :=
  le_ciSup (f := fun i => β i * v i θ) (Set.finite_range _).bddAbove i

omit [MeasurableSpace Θ] in
theorem exists_maxPrice_eq [Nonempty ι] (v : ι → Θ → ℝ) (β : ι → ℝ) (θ : Θ) :
    ∃ i, β i * v i θ = maxPrice v β θ :=
  exists_eq_ciSup_of_finite (f := fun i => β i * v i θ)

omit [MeasurableSpace Θ] [Fintype ι] in
theorem maxPrice_le [Nonempty ι] {c : ℝ} {θ : Θ} (h : ∀ i, β i * v i θ ≤ c) :
    maxPrice v β θ ≤ c := ciSup_le h

theorem integrable_maxPrice [Nonempty ι] (hv : ∀ i, Integrable (v i) μ) :
    Integrable (maxPrice v β) μ := by
  refine Integrable.mono' (g := fun θ => ∑ i, ‖β i * v i θ‖)
    (integrable_finsetSum _ fun i _ => ((hv i).const_mul _).norm)
    (AEMeasurable.iSup fun i => ((hv i).const_mul (β i)).aemeasurable).aestronglyMeasurable
    (.of_forall fun θ => ?_)
  obtain ⟨i, hi⟩ := exists_maxPrice_eq v β θ
  rw [← hi]
  exact single_le_sum (f := fun i => ‖β i * v i θ‖) (fun j _ => norm_nonneg _) (mem_univ i)

theorem isDualFeasible_maxPrice [Nonempty ι] (hv : ∀ i, Integrable (v i) μ)
    (hv0 : ∀ i, ∀ᵐ θ ∂μ, 0 ≤ v i θ) (hβ : ∀ i, 0 ≤ β i) :
    IsDualFeasible μ v (maxPrice v β) β := by
  refine ⟨integrable_maxPrice hv, ?_, hβ, fun i => .of_forall (le_maxPrice v β i)⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  filter_upwards [hv0 i] with θ h
  exact (mul_nonneg (hβ i) h).trans (le_maxPrice v β i θ)

/-- Some feasible allocation [gives every item to the buyers with the largest `β i v i`](goal). It
splits ties equally, which avoids choosing an order of the buyers. -/
theorem exists_isFeasible_maxPrice [Nonempty ι] (hv : ∀ i, Integrable (v i) μ) (β : ι → ℝ) :
    ∃ y, IsFeasible μ y ∧ ∑ i, β i * pair μ (v i) (y i) = ∫ θ, maxPrice v β θ ∂μ := by
  classical
  set W : ι → Set Θ := fun i => {θ | β i * v i θ = maxPrice v β θ} with hW
  have hWm (i) : NullMeasurableSet (W i) μ := nullMeasurableSet_eq_fun
    ((hv i).const_mul (β i)).aemeasurable (integrable_maxPrice hv).aemeasurable
  set c : ι → Θ → ℝ := fun i => (W i).indicator 1 with hc
  have hc0 (i θ) : 0 ≤ c i θ := Set.indicator_nonneg (fun _ _ => zero_le_one) θ
  have hS (θ) : 0 < ∑ i, c i θ := by
    obtain ⟨i, hi⟩ := exists_maxPrice_eq v β θ
    refine sum_pos' (fun j _ => hc0 j θ) ⟨i, mem_univ i, ?_⟩
    simp only [hc, Set.indicator_of_mem (show θ ∈ W i from hi), Pi.one_apply, zero_lt_one]
  have hy : IsFeasible μ fun i θ => c i θ / ∑ j, c j θ := by
    refine ⟨fun i => ?_, fun i => .of_forall fun θ => div_nonneg (hc0 i θ) (hS θ).le,
      .of_forall fun θ => by rw [← sum_div, div_self (hS θ).ne']⟩
    have hm (i) : AEMeasurable (c i) μ := (isBundle_indicator (hWm i)).aesm.aemeasurable
    exact ((hm i).div (Finset.aemeasurable_fun_sum _ fun j _ => hm j)).aestronglyMeasurable
  refine ⟨_, hy, ?_⟩
  simp only [← pair_const_mul_left]
  simp only [pair]
  rw [← integral_finsetSum _ fun i _ =>
    (hy.isBundle i).integrable_mul ((hv i).const_mul (β i))]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  have h (i) : β i * v i θ * (c i θ / ∑ j, c j θ) =
      maxPrice v β θ * (c i θ / ∑ j, c j θ) := by
    by_cases hi : θ ∈ W i
    · rw [show β i * v i θ = _ from hi]
    · simp [hc, hi]
  simp only [h]
  rw [← mul_sum, ← sum_div, div_self (hS θ).ne', mul_one]

/-- **Weighted welfare gives the conditions on prices.** If [`x` maximizes `∑ β i ⟨v i, x i⟩` over
feasible allocations](hyp:hmax), then with prices `max_i β i v i` [unsold items are free and buyers
hold only items they win](goal). -/
theorem slack_of_forall_le [Nonempty ι] (hv : ∀ i, Integrable (v i) μ)
    (hv0 : ∀ i, ∀ᵐ θ ∂μ, 0 ≤ v i θ) (hβ : ∀ i, 0 ≤ β i) (hx : IsFeasible μ x)
    (hmax : ∀ y, IsFeasible μ y →
      ∑ i, β i * pair μ (v i) (y i) ≤ ∑ i, β i * pair μ (v i) (x i)) :
    pair μ (maxPrice v β) (fun θ => 1 - ∑ i, x i θ) = 0 ∧
      ∀ i, pair μ (fun θ => maxPrice v β θ - β i * v i θ) (x i) = 0 := by
  have hd := isDualFeasible_maxPrice hv hv0 hβ
  obtain ⟨y, hy, he⟩ := exists_isFeasible_maxPrice hv β
  have h1 := pair_nonneg hd.price_nonneg hx.isBundle_leftover.nonneg
  have h2 := fun i => hd.slack_nonneg hx i
  have h2' := sum_nonneg fun i (_ : i ∈ univ) => h2 i
  have h3 : pair μ (maxPrice v β) (fun θ => 1 - ∑ i, x i θ) +
      ∑ i, pair μ (fun θ => maxPrice v β θ - β i * v i θ) (x i) =
      ∫ θ, maxPrice v β θ ∂μ - ∑ i, β i * pair μ (v i) (x i) := by
    simp only [pair_leftover hd.price_int hx, pair_sub_mul hv hd.price_int hx, sum_sub_distrib]
    ring
  have := hmax y hy
  exact ⟨by linarith, fun i =>
    (sum_eq_zero_iff_of_nonneg fun i _ => h2 i).1 (by linarith) i (mem_univ i)⟩

/-! ### Strong duality -/

/-- The first-order condition of a logarithmic program: if [`∑ B i log (1 + t r i) ≤ t s` for small
steps `t`](hyp:h), then [`∑ B i r i ≤ s`](goal). -/
theorem sum_mul_le_of_log_le (hB : ∀ i, 0 ≤ B i) {r : ι → ℝ} (hr : ∀ i, -1 ≤ r i) {s : ℝ}
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∑ i, B i * Real.log (1 + t * r i) ≤ t * s) :
    ∑ i, B i * r i ≤ s := by
  have key : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∑ i, B i * (r i / (1 + t * r i)) ≤ s := by
    intro t ht
    have hw (i) : 0 < 1 + t * r i := by nlinarith [ht.1, ht.2, hr i]
    have h2 : t * ∑ i, B i * (r i / (1 + t * r i)) ≤ t * s := by
      rw [mul_sum]
      refine (sum_le_sum fun i _ => ?_).trans (h t ht)
      have e : t * (B i * (r i / (1 + t * r i))) = B i * (1 - (1 + t * r i)⁻¹) := by
        have := (hw i).ne'
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (hw i)) (hB i)
    exact le_of_mul_le_mul_left h2 ht.1
  have hlim : Tendsto (fun t : ℝ => ∑ i, B i * (r i / (1 + t * r i))) (𝓝[>] 0)
      (𝓝 (∑ i, B i * (r i / (1 + 0 * r i)))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (tendsto_finsetSum _ fun i _ => ?_)
    exact (tendsto_const_nhds.div (tendsto_const_nhds.add
      (tendsto_id.mul tendsto_const_nhds)) (by simp)).const_mul _
  have := le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using key t ht)
  simpa using this

/-- **Variational inequality.** [A solution of the Eisenberg–Gale program](hyp:h) [maximizes
welfare with the weights `B i / ⟨v i, x i⟩`](goal). -/
theorem IsPrimalOptimal.sum_multiplier_le (h : IsPrimalOptimal μ v B x) (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) (hy : IsFeasible μ y) :
    ∑ i, multiplier μ v B x i * pair μ (v i) (y i) ≤
      ∑ i, multiplier μ v B x i * pair μ (v i) (x i) := by
  have hy0 (i) : 0 ≤ pair μ (v i) (y i) := pair_nonneg (hv.nonneg i) (hy.nonneg i)
  have := sum_mul_le_of_log_le (fun i => (hB i).le)
    (r := fun i => pair μ (v i) (y i) / pair μ (v i) (x i) - 1) (s := 0)
    (fun i => by linarith [div_nonneg (hy0 i) (h.pos i).le]) fun t ht => ?_
  · simp only [mul_sub, mul_one, sum_sub_distrib] at this
    have e (i) : multiplier μ v B x i * pair μ (v i) (x i) = B i :=
      div_mul_cancel₀ _ (h.pos i).ne'
    simp only [e]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (sub_nonpos.1 this)
    rw [multiplier]
    ring
  · have hz (i) : pair μ (v i) (fun θ => (1 - t) * x i θ + t * y i θ) =
        pair μ (v i) (x i) * (1 + t * (pair μ (v i) (y i) / pair μ (v i) (x i) - 1)) := by
      rw [pair_segment (hv.integrable i) (h.feasible.isBundle i) (hy.isBundle i) ht.1.le ht.2.le]
      have := (h.pos i).ne'
      field_simp
      ring
    have hw (i) : 0 < 1 + t * (pair μ (v i) (y i) / pair μ (v i) (x i) - 1) := by
      nlinarith [ht.1, ht.2, div_nonneg (hy0 i) (h.pos i).le]
    have := h.max _ (h.feasible.segment hy ht.1.le ht.2.le) fun i => by
      rw [hz]; exact mul_pos (h.pos i) (hw i)
    have hl (i) : B i * Real.log (pair μ (v i) (x i) *
        (1 + t * (pair μ (v i) (y i) / pair μ (v i) (x i) - 1))) =
        B i * Real.log (pair μ (v i) (x i)) +
          B i * Real.log (1 + t * (pair μ (v i) (y i) / pair μ (v i) (x i) - 1)) := by
      rw [Real.log_mul (h.pos i).ne' (hw i).ne', mul_add]
    simp only [primalObj, hz, hl, sum_add_distrib] at this
    linarith

/-- **Strong duality.** [A solution of the Eisenberg–Gale program](hyp:h) [satisfies the KKT
conditions with the multipliers `β i = B i / ⟨v i, x i⟩` and the prices `max_i β i v i`](goal). -/
theorem IsPrimalOptimal.isKKT [Nonempty ι] (h : IsPrimalOptimal μ v B x) (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) :
    IsKKT μ v B x (maxPrice v (multiplier μ v B x)) (multiplier μ v B x) := by
  obtain ⟨h1, h2⟩ := slack_of_forall_le hv.integrable hv.nonneg
    (fun i => (div_pos (hB i) (h.pos i)).le) h.feasible fun y hy => h.sum_multiplier_le hv hB hy
  exact ⟨h1, fun i => by rw [multiplier, div_div_cancel₀ (hB i).ne'], h2⟩

theorem IsPrimalOptimal.isDualOptimal [Nonempty ι] (h : IsPrimalOptimal μ v B x)
    (hv : IsValuations μ v) (hB : ∀ i, 0 < B i) :
    IsDualOptimal μ v B (maxPrice v (multiplier μ v B x)) (multiplier μ v B x) :=
  ((h.isKKT hv hB).isOptimal hv.integrable hB h.feasible
    (isDualFeasible_maxPrice hv.integrable hv.nonneg fun i => (div_pos (hB i) (h.pos i)).le)
    fun i => div_pos (hB i) (h.pos i)).2

/-- [Optimal solutions of the two programs](hyp:h,hd) [satisfy the KKT conditions](goal). -/
theorem IsPrimalOptimal.isKKT_of_isDualOptimal [Nonempty ι] (h : IsPrimalOptimal μ v B x)
    (hd : IsDualOptimal μ v B p β) (hv : IsValuations μ v) (hB : ∀ i, 0 < B i) :
    IsKKT μ v B x p β := by
  have hd' := h.isDualOptimal hv hB
  have e := (isKKT_iff_eq hv.integrable hB h.feasible h.pos hd'.feasible hd'.pos).1 (h.isKKT hv hB)
  refine (isKKT_iff_eq hv.integrable hB h.feasible h.pos hd.feasible hd.pos).2
    (le_antisymm (weak_duality hv.integrable hB h.feasible h.pos hd.feasible hd.pos) ?_)
  rw [e]
  exact hd.min _ _ hd'.feasible hd'.pos

/-- [Feasible points are both optimal exactly when the KKT conditions hold](goal). -/
theorem isOptimal_iff_isKKT [Nonempty ι] (hv : IsValuations μ v) (hB : ∀ i, 0 < B i)
    (hx : IsFeasible μ x) (hd : IsDualFeasible μ v p β) (hβ : ∀ i, 0 < β i) :
    IsPrimalOptimal μ v B x ∧ IsDualOptimal μ v B p β ↔ IsKKT μ v B x p β :=
  ⟨fun h => h.1.isKKT_of_isDualOptimal h.2 hv hB,
    fun h => h.isOptimal hv.integrable hB hx hd hβ⟩

/-- **Equilibria are the optimal solutions.** [`(x, p)` is a market equilibrium exactly when `x`
solves the Eisenberg–Gale program and `(p, β)` solves its dual for some `β`](goal). -/
theorem isEquilibrium_iff_isOptimal [Nonempty ι] (hv : IsValuations μ v) (hB : ∀ i, 0 < B i) :
    IsEquilibrium μ v B x p ↔ IsPrimalOptimal μ v B x ∧ ∃ β, IsDualOptimal μ v B p β := by
  constructor
  · intro h
    have := (h.isKKT hv hB).isOptimal hv.integrable hB h.feasible (h.isDualFeasible hv hB)
      fun i => div_pos (hB i) (h.pos hv hB i)
    exact ⟨this.1, _, this.2⟩
  · rintro ⟨h, β, hd⟩
    exact (h.isKKT_of_isDualOptimal hd hv hB).isEquilibrium hv.integrable h.feasible hd.feasible
      hd.pos

/-- [Optimal solutions `x` and `(p, β)`](hyp:h,hd) [form an equilibrium in which budgets are spent
and buyer `i` has utility `B i / β i`](goal). -/
theorem IsPrimalOptimal.isEquilibrium [Nonempty ι] (h : IsPrimalOptimal μ v B x)
    (hd : IsDualOptimal μ v B p β) (hv : IsValuations μ v) (hB : ∀ i, 0 < B i) :
    IsEquilibrium μ v B x p ∧ ∀ i, pair μ p (x i) = B i ∧ pair μ (v i) (x i) = B i / β i := by
  have he := (isEquilibrium_iff_isOptimal hv hB).2 ⟨h, β, hd⟩
  exact ⟨he, fun i => ⟨he.cost_eq hv hB i, (h.isKKT_of_isDualOptimal hd hv hB).utility i⟩⟩

/-- [At an equilibrium](hyp:h) [the allocation solves the primal, and the prices with
`β i = B i / ⟨v i, x i⟩` the dual](goal). -/
theorem IsEquilibrium.isOptimal (h : IsEquilibrium μ v B x p) (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) : IsPrimalOptimal μ v B x ∧ IsDualOptimal μ v B p (multiplier μ v B x) :=
  (h.isKKT hv hB).isOptimal hv.integrable hB h.feasible (h.isDualFeasible hv hB)
    fun i => div_pos (hB i) (h.pos hv hB i)

/-- **Unique multipliers and prices.** When the primal has [a solution `x`](hyp:h), [every dual
solution has the multipliers `B i / ⟨v i, x i⟩` and the prices `max_i β i v i`](goal). -/
theorem IsPrimalOptimal.dual_unique [Nonempty ι] (h : IsPrimalOptimal μ v B x)
    (hd : IsDualOptimal μ v B p β) (hv : IsValuations μ v) (hB : ∀ i, 0 < B i) :
    β = multiplier μ v B x ∧ p =ᵐ[μ] maxPrice v β := by
  have hk := h.isKKT_of_isDualOptimal hd hv hB
  have hβ : β = multiplier μ v B x := funext fun i => by
    rw [multiplier, hk.utility i, div_div_cancel₀ (hB i).ne']
  refine ⟨hβ, ?_⟩
  have hm := isDualFeasible_maxPrice hv.integrable hv.nonneg fun i => (hd.pos i).le
  have hle : maxPrice v β ≤ᵐ[μ] p := by
    filter_upwards [ae_all_iff.2 hd.feasible.le] with θ hθ using maxPrice_le hθ
  refine ((integral_eq_iff_of_ae_le hm.price_int hd.feasible.price_int hle).1
    (le_antisymm (integral_mono_ae hm.price_int hd.feasible.price_int hle) ?_)).symm
  have := hd.min _ _ hm hd.pos
  simpa [dualObj] using this

/-- [Equilibrium prices](hyp:h) [are `max_i β i v i` for the multipliers
`β i = B i / ⟨v i, x i⟩`](goal). -/
theorem IsEquilibrium.price_eq [Nonempty ι] (h : IsEquilibrium μ v B x p) (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) : p =ᵐ[μ] maxPrice v (multiplier μ v B x) := by
  obtain ⟨hP, β, hd⟩ := (isEquilibrium_iff_isOptimal hv hB).1 h
  obtain ⟨rfl, hp⟩ := hP.dual_unique hd hv hB
  exact hp

end ExperimentLib.Economics.Continuum
