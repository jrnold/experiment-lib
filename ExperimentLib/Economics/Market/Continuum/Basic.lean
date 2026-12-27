module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Linear Fisher markets with a measure space of items

Buyers `ι` with budgets `B` share the items of a measure space `(Θ, μ)`. Buyer `i` values items by
an integrable function `v i`, an allocation is a family of functions `x i ≥ 0` with
`∑ i, x i ≤ 1`, and prices are an integrable function `p ≥ 0`. With `μ` a finite sum of point
masses this is the finite market of `ExperimentLib.Economics.Market.Fisher`. Nothing in this file
needs `μ` to be atomless.

Functions are not identified when they agree almost everywhere; every condition is stated almost
everywhere instead.

## Main definitions

* `pair`: the pairing `⟨w, y⟩ = ∫ w y dμ` of an integrable and a bounded function.
* `IsBundle`: a nonnegative essentially bounded function, an element of `L^∞_+`.
* `IsValuations`: integrable nonnegative values with positive total.
* `IsFeasible`, `IsPure`: supply-feasible and pure allocations.
* `demand`, `IsEquilibrium`: demand and market equilibrium.
* `utilitySet`: the utility vectors of feasible allocations.

## References

* Gao and Kroer, "Infinite-Dimensional Fisher Markets and Tractable Fair Division" (2021)
  [gao2021infinite].
-/

open MeasureTheory Finset Filter

@[expose] public section

namespace ExperimentLib.Economics.Continuum

variable {Θ ι : Type*} [MeasurableSpace Θ]

/-! ### Definitions -/

/-- The [pairing](goal) `⟨w, y⟩ = ∫ w y dμ`: the value of [bundle `y`](hyp:y) at
[item values `w`](hyp:w), or its cost when `w` is a price. -/
noncomputable def pair (μ : Measure Θ) (w y : Θ → ℝ) : ℝ := ∫ θ, w θ * y θ ∂μ

/-- [A bundle](goal): a nonnegative, essentially bounded function, an element of `L^∞_+`. -/
structure IsBundle (μ : Measure Θ) (y : Θ → ℝ) : Prop where
  aesm : AEStronglyMeasurable y μ
  nonneg : ∀ᵐ θ ∂μ, 0 ≤ y θ
  bdd : ∃ C : ℝ, ∀ᵐ θ ∂μ, y θ ≤ C

/-- [Valuations](goal): nonnegative integrable functions with positive integral. -/
structure IsValuations (μ : Measure Θ) (v : ι → Θ → ℝ) : Prop where
  integrable : ∀ i, Integrable (v i) μ
  nonneg : ∀ i, ∀ᵐ θ ∂μ, 0 ≤ v i θ
  pos : ∀ i, 0 < ∫ θ, v i θ ∂μ

/-- [A supply-feasible allocation](goal): `x i ≥ 0` and `∑ i, x i ≤ 1` almost everywhere. -/
structure IsFeasible [Fintype ι] (μ : Measure Θ) (x : ι → Θ → ℝ) : Prop where
  aesm : ∀ i, AEStronglyMeasurable (x i) μ
  nonneg : ∀ i, ∀ᵐ θ ∂μ, 0 ≤ x i θ
  sum_le : ∀ᵐ θ ∂μ, ∑ i, x i θ ≤ 1

/-- [A pure allocation](goal): `x i` is the indicator of `A i`, for measurable sets `A i` that are
disjoint up to null sets. Leftover items are allowed. -/
def IsPure (μ : Measure Θ) (x : ι → Θ → ℝ) : Prop :=
  ∃ A : ι → Set Θ, (∀ i, MeasurableSet (A i)) ∧ Pairwise (Function.onFun (AEDisjoint μ) A) ∧
    ∀ i, x i =ᵐ[μ] (A i).indicator 1

/-- [The demand of a buyer with values `w` and budget `b` at prices `p`](goal): the affordable
bundles of highest value. The supply does not enter. -/
def demand (μ : Measure Θ) (w p : Θ → ℝ) (b : ℝ) : Set (Θ → ℝ) :=
  {y | IsBundle μ y ∧ pair μ p y ≤ b ∧
    ∀ z, IsBundle μ z → pair μ p z ≤ b → pair μ w z ≤ pair μ w y}

/-- [Market equilibrium](goal): integrable nonnegative prices and a feasible allocation of demanded
bundles, with unsold items free. -/
structure IsEquilibrium [Fintype ι] (μ : Measure Θ) (v : ι → Θ → ℝ) (B : ι → ℝ)
    (x : ι → Θ → ℝ) (p : Θ → ℝ) : Prop where
  price_int : Integrable p μ
  price_nonneg : ∀ᵐ θ ∂μ, 0 ≤ p θ
  feasible : IsFeasible μ x
  mem_demand : ∀ i, x i ∈ demand μ (v i) p (B i)
  clears : ∫ θ, p θ * (1 - ∑ i, x i θ) ∂μ = 0

/-- [The utility vectors of feasible allocations](goal). -/
def utilitySet [Fintype ι] (μ : Measure Θ) (v : ι → Θ → ℝ) : Set (ι → ℝ) :=
  {u | ∃ x, IsFeasible μ x ∧ ∀ i, u i = pair μ (v i) (x i)}

/-! ### Bundles and the pairing -/

variable {μ : Measure Θ} {w w' y y' p : Θ → ℝ} {v x x' : ι → Θ → ℝ} {B : ι → ℝ}

theorem IsBundle.integrable_mul (hy : IsBundle μ y) (hw : Integrable w μ) :
    Integrable (fun θ => w θ * y θ) μ := by
  obtain ⟨C, hC⟩ := hy.bdd
  refine (hw.norm.mul_const C).mono' (hw.aestronglyMeasurable.mul hy.aesm) ?_
  filter_upwards [hy.nonneg, hC] with θ h0 h1
  rw [norm_mul, Real.norm_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

theorem pair_nonneg (hw : ∀ᵐ θ ∂μ, 0 ≤ w θ) (hy : ∀ᵐ θ ∂μ, 0 ≤ y θ) : 0 ≤ pair μ w y :=
  integral_nonneg_of_ae (by filter_upwards [hw, hy] with θ h h' using mul_nonneg h h')

theorem pair_congr (h : y =ᵐ[μ] y') : pair μ w y = pair μ w y' :=
  integral_congr_ae (by filter_upwards [h] with θ h; simp [h])

theorem pair_mono_left (hy : IsBundle μ y) (hw : Integrable w μ) (hw' : Integrable w' μ)
    (h : ∀ᵐ θ ∂μ, w θ ≤ w' θ) : pair μ w y ≤ pair μ w' y :=
  integral_mono_ae (hy.integrable_mul hw) (hy.integrable_mul hw')
    (by filter_upwards [h, hy.nonneg] with θ h h' using mul_le_mul_of_nonneg_right h h')

theorem pair_mono_right (hy : IsBundle μ y) (hy' : IsBundle μ y') (hw : Integrable w μ)
    (hw0 : ∀ᵐ θ ∂μ, 0 ≤ w θ) (h : ∀ᵐ θ ∂μ, y θ ≤ y' θ) : pair μ w y ≤ pair μ w y' :=
  integral_mono_ae (hy.integrable_mul hw) (hy'.integrable_mul hw)
    (by filter_upwards [h, hw0] with θ h h' using mul_le_mul_of_nonneg_left h h')

theorem pair_const_mul (c : ℝ) : pair μ w (fun θ => c * y θ) = c * pair μ w y := by
  simp only [pair, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun θ => by ring)

theorem pair_const_mul_left (c : ℝ) : pair μ (fun θ => c * w θ) y = c * pair μ w y := by
  simp only [pair, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun θ => by ring)

theorem pair_const (c : ℝ) : pair μ w (fun _ => c) = c * ∫ θ, w θ ∂μ := by
  rw [pair, integral_mul_const, mul_comm]

theorem pair_add (hw : Integrable w μ) (hy : IsBundle μ y) (hy' : IsBundle μ y') :
    pair μ w (fun θ => y θ + y' θ) = pair μ w y + pair μ w y' := by
  simp only [pair, mul_add]
  exact integral_add (hy.integrable_mul hw) (hy'.integrable_mul hw)

theorem isBundle_const {c : ℝ} (hc : 0 ≤ c) : IsBundle μ (fun _ => c) :=
  ⟨aestronglyMeasurable_const, .of_forall fun _ => hc, c, .of_forall fun _ => le_rfl⟩

theorem IsBundle.const_mul (hy : IsBundle μ y) {c : ℝ} (hc : 0 ≤ c) :
    IsBundle μ (fun θ => c * y θ) := by
  obtain ⟨C, hC⟩ := hy.bdd
  exact ⟨hy.aesm.const_mul c, by filter_upwards [hy.nonneg] with θ h using mul_nonneg hc h,
    c * C, by filter_upwards [hC] with θ h using mul_le_mul_of_nonneg_left h hc⟩

theorem isBundle_indicator {A : Set Θ} (hA : NullMeasurableSet A μ) :
    IsBundle μ (A.indicator 1) :=
  ⟨aestronglyMeasurable_const.indicator₀ hA,
    .of_forall fun θ => Set.indicator_nonneg (fun _ _ => zero_le_one) θ,
    1, .of_forall fun θ => Set.indicator_le_self' (fun _ _ => zero_le_one) θ⟩

theorem pair_indicator {A : Set Θ} (hA : NullMeasurableSet A μ) :
    pair μ w (A.indicator 1) = ∫ θ in A, w θ ∂μ := by
  rw [pair, ← integral_indicator₀ hA]
  exact integral_congr_ae (.of_forall fun θ => by by_cases h : θ ∈ A <;> simp [h])

/-! ### Feasible allocations -/

variable [Fintype ι]

theorem IsFeasible.le_one (hx : IsFeasible μ x) (i : ι) : ∀ᵐ θ ∂μ, x i θ ≤ 1 := by
  filter_upwards [hx.sum_le, ae_all_iff.2 hx.nonneg] with θ h h'
  exact (single_le_sum (fun j _ => h' j) (mem_univ i)).trans h

theorem IsFeasible.isBundle (hx : IsFeasible μ x) (i : ι) : IsBundle μ (x i) :=
  ⟨hx.aesm i, hx.nonneg i, 1, hx.le_one i⟩

theorem IsFeasible.isBundle_leftover (hx : IsFeasible μ x) :
    IsBundle μ (fun θ => 1 - ∑ i, x i θ) := by
  refine ⟨aestronglyMeasurable_const.sub
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ => hx.aesm i), ?_, 1, ?_⟩
  · filter_upwards [hx.sum_le] with θ h using sub_nonneg.2 h
  · filter_upwards [ae_all_iff.2 hx.nonneg] with θ h
    exact sub_le_self _ (sum_nonneg fun i _ => h i)

theorem IsFeasible.congr (hx : IsFeasible μ x) (h : ∀ i, x i =ᵐ[μ] x' i) : IsFeasible μ x' := by
  refine ⟨fun i => (hx.aesm i).congr (h i), fun i => ?_, ?_⟩
  · filter_upwards [hx.nonneg i, h i] with θ h0 h1 using h1 ▸ h0
  · filter_upwards [hx.sum_le, ae_all_iff.2 h] with θ h0 h1
    simpa only [← h1] using h0

/-- Convex combinations of feasible allocations are feasible. -/
theorem IsFeasible.segment (hx : IsFeasible μ x) (hy : IsFeasible μ x') {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : IsFeasible μ (fun i θ => (1 - t) * x i θ + t * x' i θ) := by
  have h1' := sub_nonneg.2 h1
  refine ⟨fun i => ((hx.aesm i).const_mul _).add ((hy.aesm i).const_mul _), fun i => ?_, ?_⟩
  · filter_upwards [hx.nonneg i, hy.nonneg i] with θ h h'
    exact add_nonneg (mul_nonneg h1' h) (mul_nonneg h0 h')
  · filter_upwards [hx.sum_le, hy.sum_le] with θ h h'
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    nlinarith

theorem pair_segment (hw : Integrable w μ) (hy : IsBundle μ y) (hy' : IsBundle μ y') {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    pair μ w (fun θ => (1 - t) * y θ + t * y' θ) = (1 - t) * pair μ w y + t * pair μ w y' := by
  rw [pair_add hw (hy.const_mul (sub_nonneg.2 h1)) (hy'.const_mul h0), pair_const_mul,
    pair_const_mul]

/-- The utility set is convex. -/
theorem convex_utilitySet (hv : ∀ i, Integrable (v i) μ) : Convex ℝ (utilitySet μ v) := by
  rintro _ ⟨x, hx, hu⟩ _ ⟨y, hy, hu'⟩ a b _ hb hab
  obtain rfl : a = 1 - b := by linarith
  refine ⟨_, hx.segment hy hb (by linarith), fun i => ?_⟩
  rw [pair_segment (hv i) (hx.isBundle i) (hy.isBundle i) hb (by linarith)]
  simp [hu, hu']

/-- Pure allocations are feasible. -/
theorem IsPure.isFeasible (hx : IsPure μ x) : IsFeasible μ x := by
  obtain ⟨A, hA, hd, hx⟩ := hx
  refine IsFeasible.congr (x := fun i => (A i).indicator 1)
    ⟨fun i => (isBundle_indicator (hA i).nullMeasurableSet).aesm,
      fun i => (isBundle_indicator (hA i).nullMeasurableSet).nonneg, ?_⟩ fun i => (hx i).symm
  have : ∀ᵐ θ ∂μ, ∀ i j, i ≠ j → ¬(θ ∈ A i ∧ θ ∈ A j) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hd hij)] with θ h _ using h
  filter_upwards [this] with θ h
  by_cases hi : ∃ i, θ ∈ A i
  · obtain ⟨i, hi⟩ := hi
    rw [sum_eq_single i (fun j _ hj => Set.indicator_of_notMem (fun hj' => h j i hj ⟨hj', hi⟩) _)
      (by simp)]
    simp [hi]
  · push Not at hi
    simp [Set.indicator_of_notMem (hi _)]

/-- Free disposal: any smaller nonnegative utility vector is attained too. -/
theorem mem_utilitySet_of_le (hx : IsFeasible μ x) {u : ι → ℝ} (hu0 : ∀ i, 0 ≤ u i)
    (hu : ∀ i, u i ≤ pair μ (v i) (x i)) : u ∈ utilitySet μ v := by
  have hc (i : ι) : ∃ c, 0 ≤ c ∧ c ≤ 1 ∧ u i = c * pair μ (v i) (x i) := by
    rcases (hu0 i).eq_or_lt with h | h
    · exact ⟨0, le_rfl, zero_le_one, by simp [← h]⟩
    · have h' := h.trans_le (hu i)
      exact ⟨u i / pair μ (v i) (x i), by positivity, (div_le_one h').2 (hu i), by field_simp⟩
  choose c hc0 hc1 hcu using hc
  refine ⟨fun i θ => c i * x i θ, ⟨fun i => (hx.aesm i).const_mul _, fun i => ?_, ?_⟩, fun i => ?_⟩
  · filter_upwards [hx.nonneg i] with θ h using mul_nonneg (hc0 i) h
  · filter_upwards [hx.sum_le, ae_all_iff.2 hx.nonneg] with θ h h'
    exact (sum_le_sum fun i _ => mul_le_of_le_one_left (h' i) (hc1 i)).trans h
  · rw [pair_const_mul, hcu]

theorem utilitySet_nonneg (hv : ∀ i, ∀ᵐ θ ∂μ, 0 ≤ v i θ) {u : ι → ℝ} (hu : u ∈ utilitySet μ v)
    (i : ι) : 0 ≤ u i := by
  obtain ⟨x, hx, h⟩ := hu
  exact h i ▸ pair_nonneg (hv i) (hx.nonneg i)

/-- Giving every buyer a constant share `c i`, with `∑ c i ≤ 1`, is feasible. -/
theorem isFeasible_const {c : ι → ℝ} (h0 : ∀ i, 0 ≤ c i) (h1 : ∑ i, c i ≤ 1) :
    IsFeasible μ (fun i _ => c i) :=
  ⟨fun _ => aestronglyMeasurable_const, fun i => .of_forall fun _ => h0 i, .of_forall fun _ => h1⟩

end ExperimentLib.Economics.Continuum
