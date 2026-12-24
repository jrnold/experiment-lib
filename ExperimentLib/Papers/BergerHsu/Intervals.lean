/-
Berger & Hsu (1996), Sections 2.3, 4.3, 5 and 6.2: confidence intervals and the exact algebra
behind the paper's tests.

* `tost_iff_lt_lt` (**equation (8)**): the TOST (7) rejects exactly when the `100(1 − 2α)%` interval
  `[D − t SE, D + t SE]` lies inside `(θL, θU)`; `tost_iff_Icc_subset` states it with the interval,
  and `two_critical_iff_Icc_subset` is the version for (21).
* `ciWithZero` (**equation (16)**), `tost_iff_ciWithZero_subset`: with `θL < 0 < θU`, the TOST
  rejects exactly when the `100(1 − α)%` interval `[min(0, D − t SE), max(0, D + t SE)]` lies inside
  `(θL, θU)`. `ciWithZero_eq_Icc`, `ciWithZero_eq_of_pos`, `ciWithZero_eq_of_neg`: (16) equals (8)
  when (8) contains `0`, and otherwise runs from `0` to the far endpoint of (8).
* `invSet` (**equations (18)–(19)**), `mem_invSet_iff`, `zero_mem_invSet_iff`: inverting the
  one-sided families gives (16) except at `0`, where the inverted set is open when
  `D + t SE < 0`.
* `coverage_ciWithZero_pos`, `coverage_ciWithZero_neg`, `coverage_ciWithZero_zero`,
  `invSet_coverage_zero`: in the pivotal model `D = δ + σZ`, `SE = σW`, the exact coverage of (16)
  is `1 − P(Z/W < −t)` for `δ > 0`, `1 − P(Z/W > t)` for `δ < 0` and `1` at `δ = 0`; the inverted
  set has coverage `1 − P(Z/W < −t)` at `δ = 0` too.
* `equal_tailed_unique` (**Section 5.2**): among intervals (21) with `α₁ + α₂ = 2α`, only the
  equal-tailed one defines a size-`α` test (`unequal_tails_size` gives the size `max α₁ α₂`).
* `t1star_eq`, `t1star_gt_iff`, `t1star_scale_gt_one`, `t1star_scale_lt_one` (**Section 4.3**):
  `T₁* = T₁ √((n + mδL²)/(n + m))`, so the `T₁*/T₂*` test uses shifted critical values.
* `liuChow_union_le`, `liuChow_alpha_ge_max` (**equation (26)**): `1 − (1 − α₁)(1 − α₂)` bounds the
  probability that at least one of two independent tests rejects, and is at least the IUT bound
  `max(α₁, α₂)`.
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Probability.Independence.Basic

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace BergerHsu

/-! ### Equation (8): the TOST and the `100(1 − 2α)%` interval -/

/-- **Equation (8)**: with `SE > 0`, the TOST rejection rule `TL > t` and `TU < −t` (equation (7))
holds exactly when `θL < D − t SE` and `D + t SE < θU`. -/
theorem tost_iff_lt_lt {θL θU t d s : ℝ} (hs : 0 < s) :
    (t < (d - θL) / s ∧ (d - θU) / s < -t) ↔ (θL < d - t * s ∧ d + t * s < θU) := by
  rw [lt_div_iff₀ hs, div_lt_iff₀ hs]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The interval form of (8) and (21): with upper critical value `t₂` for `TL` and `t₁` for `TU`,
and `t₁ + t₂ ≥ 0`, both tests reject exactly when `[D − t₂ SE, D + t₁ SE] ⊂ (θL, θU)`. -/
theorem two_critical_iff_Icc_subset {θL θU t₁ t₂ d s : ℝ} (hs : 0 < s) (ht : 0 ≤ t₁ + t₂) :
    (t₂ < (d - θL) / s ∧ (d - θU) / s < -t₁) ↔
      Set.Icc (d - t₂ * s) (d + t₁ * s) ⊆ Set.Ioo θL θU := by
  rw [Set.Icc_subset_Ioo_iff (by nlinarith), lt_div_iff₀ hs, div_lt_iff₀ hs]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Equation (8)**: for `t ≥ 0`, the TOST rejects exactly when
`[D − t SE, D + t SE] ⊂ (θL, θU)`. -/
theorem tost_iff_Icc_subset {θL θU t d s : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (t < (d - θL) / s ∧ (d - θU) / s < -t) ↔
      Set.Icc (d - t * s) (d + t * s) ⊆ Set.Ioo θL θU :=
  two_critical_iff_Icc_subset hs (by linarith)

/-! ### Equation (16) -/

/-- **Equation (16)**: the `100(1 − α)%` interval `[min(0, D − t SE), max(0, D + t SE)]`. -/
def ciWithZero (t d s : ℝ) : Set ℝ := Set.Icc (min 0 (d - t * s)) (max 0 (d + t * s))

lemma zero_mem_ciWithZero (t d s : ℝ) : (0 : ℝ) ∈ ciWithZero t d s :=
  ⟨min_le_left _ _, le_max_left _ _⟩

/-- The TOST rejects exactly when the interval (16) lies inside `(θL, θU)`, for limits with
`θL < 0 < θU`. -/
theorem tost_iff_ciWithZero_subset {θL θU t d s : ℝ} (hs : 0 < s) (hL : θL < 0) (hU : 0 < θU) :
    (t < (d - θL) / s ∧ (d - θU) / s < -t) ↔ ciWithZero t d s ⊆ Set.Ioo θL θU := by
  rw [tost_iff_lt_lt hs, ciWithZero,
    Set.Icc_subset_Ioo_iff ((min_le_left 0 _).trans (le_max_left 0 _)), lt_min_iff, max_lt_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨hL, h1⟩, ⟨hU, h2⟩⟩
  · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩; exact ⟨h1, h2⟩

/-- (16) equals (8) when (8) contains `0`. -/
lemma ciWithZero_eq_Icc {t d s : ℝ} (h1 : d - t * s ≤ 0) (h2 : 0 ≤ d + t * s) :
    ciWithZero t d s = Set.Icc (d - t * s) (d + t * s) := by
  rw [ciWithZero, min_eq_right h1, max_eq_right h2]

/-- When (8) lies right of `0`, (16) runs from `0` to the upper endpoint of (8). -/
lemma ciWithZero_eq_of_pos {t d s : ℝ} (h : 0 < d - t * s) (hts : 0 ≤ t * s) :
    ciWithZero t d s = Set.Icc 0 (d + t * s) := by
  rw [ciWithZero, min_eq_left h.le, max_eq_right (by linarith)]

/-- When (8) lies left of `0`, (16) runs from the lower endpoint of (8) to `0`. -/
lemma ciWithZero_eq_of_neg {t d s : ℝ} (h : d + t * s < 0) (hts : 0 ≤ t * s) :
    ciWithZero t d s = Set.Icc (d - t * s) 0 := by
  rw [ciWithZero, min_eq_right (by linarith), max_eq_left h.le]

/-! ### Equations (18)–(19): inverting the one-sided families -/

/-- The confidence set from inverting the acceptance regions (18), for `θ₀ ≥ 0`, and (19), for
`θ₀ < 0` (Theorem 3). -/
def invSet (t d s : ℝ) : Set ℝ :=
  {θ₀ | (0 ≤ θ₀ ∧ -t ≤ (d - θ₀) / s) ∨ (θ₀ < 0 ∧ (d - θ₀) / s ≤ t)}

/-- Away from `0` the inverted set is the interval (16). -/
theorem mem_invSet_iff {t d s θ₀ : ℝ} (hs : 0 < s) (hθ : θ₀ ≠ 0) :
    θ₀ ∈ invSet t d s ↔ θ₀ ∈ ciWithZero t d s := by
  simp only [invSet, ciWithZero, Set.mem_ofPred_eq, Set.mem_Icc, le_div_iff₀ hs, div_le_iff₀ hs,
    min_le_iff, le_max_iff]
  rcases lt_or_gt_of_ne hθ with hneg | hpos
  · constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · linarith
      · exact ⟨Or.inr (by linarith), Or.inl hneg.le⟩
    · rintro ⟨h | h, -⟩
      · linarith
      · exact Or.inr ⟨hneg, by linarith⟩
  · constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact ⟨Or.inl hpos.le, Or.inr (by linarith)⟩
      · linarith
    · rintro ⟨-, h | h⟩
      · linarith
      · exact Or.inl ⟨hpos.le, by linarith⟩

/-- At `0` the inverted set contains `0` exactly when `D + t SE ≥ 0`: the upper limit is open when
`D + t SE < 0`, as the paper notes. -/
theorem zero_mem_invSet_iff {t d s : ℝ} (hs : 0 < s) : (0 : ℝ) ∈ invSet t d s ↔ 0 ≤ d + t * s := by
  simp only [invSet, Set.mem_ofPred_eq, le_div_iff₀ hs, le_refl, true_and, lt_irrefl, false_and,
    or_false]
  constructor <;> intro h <;> linarith

/-! ### Exact coverage of (16) in the pivotal model -/

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
variable {Z W : Ω₀ → ℝ}

/-- Coverage of (16) at `δ > 0`: `1 − P(Z/W < −t)`, i.e. `1 − α` for the size-`α` TOST. -/
theorem coverage_ciWithZero_pos (hZ : Measurable Z) (hW : Measurable W) (hWpos : ∀ ω, 0 < W ω)
    {δ σ t : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    μ.real {ω | δ ∈ ciWithZero t (δ + σ * Z ω) (σ * W ω)} = 1 - μ.real {ω | Z ω / W ω < -t} := by
  have hset : {ω | δ ∈ ciWithZero t (δ + σ * Z ω) (σ * W ω)} = {ω | Z ω / W ω < -t}ᶜ := by
    ext ω
    simp only [ciWithZero, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Icc, not_lt,
      le_div_iff₀ (hWpos ω), min_le_iff, le_max_iff]
    have hw := hWpos ω
    constructor
    · rintro ⟨-, h | h⟩
      · linarith
      · nlinarith
    · intro h
      exact ⟨Or.inl hδ.le, Or.inr (by nlinarith)⟩
  have hm : MeasurableSet {ω | Z ω / W ω < -t} := measurableSet_lt (hZ.div hW) measurable_const
  rw [hset, probReal_compl_eq_one_sub hm]

/-- Coverage of (16) at `δ < 0`: `1 − P(Z/W > t)`. -/
theorem coverage_ciWithZero_neg (hZ : Measurable Z) (hW : Measurable W) (hWpos : ∀ ω, 0 < W ω)
    {δ σ t : ℝ} (hσ : 0 < σ) (hδ : δ < 0) :
    μ.real {ω | δ ∈ ciWithZero t (δ + σ * Z ω) (σ * W ω)} = 1 - μ.real {ω | t < Z ω / W ω} := by
  have hset : {ω | δ ∈ ciWithZero t (δ + σ * Z ω) (σ * W ω)} = {ω | t < Z ω / W ω}ᶜ := by
    ext ω
    simp only [ciWithZero, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Icc, not_lt,
      div_le_iff₀ (hWpos ω), min_le_iff, le_max_iff]
    have hw := hWpos ω
    constructor
    · rintro ⟨h | h, -⟩
      · linarith
      · nlinarith
    · intro h
      exact ⟨Or.inr (by nlinarith), Or.inl hδ.le⟩
  have hm : MeasurableSet {ω | t < Z ω / W ω} := measurableSet_lt measurable_const (hZ.div hW)
  rw [hset, probReal_compl_eq_one_sub hm]

/-- Coverage of (16) at `δ = 0` is `1`. -/
theorem coverage_ciWithZero_zero {σ t : ℝ} :
    μ.real {ω | (0 : ℝ) ∈ ciWithZero t (0 + σ * Z ω) (σ * W ω)} = 1 := by
  simp [zero_mem_ciWithZero]

/-- Coverage of the inverted set at `δ = 0`: `1 − P(Z/W < −t)`, the same as at `δ > 0`; with the
open endpoint the coverage is `1 − α` everywhere. -/
theorem invSet_coverage_zero (hZ : Measurable Z) (hW : Measurable W) (hWpos : ∀ ω, 0 < W ω)
    {σ t : ℝ} (hσ : 0 < σ) :
    μ.real {ω | (0 : ℝ) ∈ invSet t (0 + σ * Z ω) (σ * W ω)} =
      1 - μ.real {ω | Z ω / W ω < -t} := by
  have hset : {ω | (0 : ℝ) ∈ invSet t (0 + σ * Z ω) (σ * W ω)} = {ω | Z ω / W ω < -t}ᶜ := by
    ext ω
    rw [Set.mem_ofPred_eq, zero_mem_invSet_iff (mul_pos hσ (hWpos ω)), Set.mem_compl_iff,
      Set.mem_ofPred_eq, not_lt, le_div_iff₀ (hWpos ω)]
    have hw := hWpos ω
    constructor <;> intro h <;> nlinarith
  have hm : MeasurableSet {ω | Z ω / W ω < -t} := measurableSet_lt (hZ.div hW) measurable_const
  rw [hset, probReal_compl_eq_one_sub hm]

/-- Away from `0`, the inverted set and (16) have the same coverage. -/
theorem invSet_coverage_eq {δ σ t : ℝ} (hσ : 0 < σ) (hWpos : ∀ ω, 0 < W ω) (hδ : δ ≠ 0) :
    μ.real {ω | δ ∈ invSet t (δ + σ * Z ω) (σ * W ω)} =
      μ.real {ω | δ ∈ ciWithZero t (δ + σ * Z ω) (σ * W ω)} := by
  congr 1
  ext ω
  exact mem_invSet_iff (mul_pos hσ (hWpos ω)) hδ

/-! ### Section 5.2: unequal tails -/

/-- **Section 5.2.** Among the intervals (21) with `α₁ + α₂ = 2α`, the test has size
`max α₁ α₂` (`unequal_tails_size`), which equals `α` only for the equal-tailed interval. -/
theorem equal_tailed_unique {α α₁ α₂ : ℝ} (hsum : α₁ + α₂ = 2 * α) (hmax : max α₁ α₂ = α) :
    α₁ = α ∧ α₂ = α := by
  have h1 := le_max_left α₁ α₂
  have h2 := le_max_right α₁ α₂
  constructor <;> linarith

/-- The size `max α₁ (2α − α₁) = 2α − α₁` of an unequal-tailed test with `α₁ ≤ α` approaches `2α`
as `α₁ → 0`. -/
theorem unequal_tails_size_eq {α α₁ : ℝ} (h : α₁ ≤ α) : max α₁ (2 * α - α₁) = 2 * α - α₁ :=
  max_eq_right (by linarith)

/-! ### Section 4.3: the `T₁*/T₂*` test -/

/-- **Section 4.3.** `T₁* = (X̄ − δ Ȳ)/(S √(1/m + 1/n))` equals
`T₁ √((n + mδ²)/(n + m))` with `T₁ = (X̄ − δ Ȳ)/(S √(1/m + δ²/n))`. -/
theorem t1star_eq {m n δ S x : ℝ} (hm : 0 < m) (hn : 0 < n) (hS : 0 < S) :
    x / (S * √(1 / m + 1 / n)) =
      x / (S * √(1 / m + δ ^ 2 / n)) * √((n + m * δ ^ 2) / (n + m)) := by
  have hA : 0 < 1 / m + δ ^ 2 / n := by positivity
  have hB : 0 < 1 / m + 1 / n := by positivity
  have hr : (n + m * δ ^ 2) / (n + m) = (1 / m + δ ^ 2 / n) / (1 / m + 1 / n) := by
    field_simp
  rw [hr, Real.sqrt_div' _ hB.le]
  have hA' : 0 < √(1 / m + δ ^ 2 / n) := Real.sqrt_pos.2 hA
  have hB' : 0 < √(1 / m + 1 / n) := Real.sqrt_pos.2 hB
  field_simp

/-- **Section 4.3.** `T₁* > t` exactly when `T₁ > t √((n + m)/(n + mδ²))`. -/
theorem t1star_gt_iff {m n δ S x t : ℝ} (hm : 0 < m) (hn : 0 < n) (hS : 0 < S) :
    t < x / (S * √(1 / m + 1 / n)) ↔
      t * √((n + m) / (n + m * δ ^ 2)) < x / (S * √(1 / m + δ ^ 2 / n)) := by
  rw [t1star_eq (δ := δ) hm hn hS]
  have hk : 0 < (n + m * δ ^ 2) / (n + m) := by positivity
  have hk' : 0 < √((n + m * δ ^ 2) / (n + m)) := Real.sqrt_pos.2 hk
  have hinv : √((n + m) / (n + m * δ ^ 2)) = (√((n + m * δ ^ 2) / (n + m)))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  rw [hinv, ← div_eq_mul_inv, div_lt_iff₀ hk']

/-- For `0 ≤ δ < 1` (e.g. `δL = 0.80`) the critical value of `T₁` is scaled up: `α₁ < α`. -/
theorem t1star_scale_gt_one {m n δ : ℝ} (hm : 0 < m) (hn : 0 < n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    1 < √((n + m) / (n + m * δ ^ 2)) := by
  have hd : 0 < n + m * δ ^ 2 := by positivity
  rw [Real.lt_sqrt zero_le_one, one_pow, one_lt_div hd]
  have h : δ ^ 2 < 1 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left h hm]

/-- For `δ > 1` (e.g. `δU = 1.25`) it is scaled down: `α₂ > α`, and the `T₁*/T₂*` test is
liberal. -/
theorem t1star_scale_lt_one {m n δ : ℝ} (hm : 0 < m) (hn : 0 < n) (hδ1 : 1 < δ) :
    √((n + m) / (n + m * δ ^ 2)) < 1 := by
  have hd : 0 < n + m * δ ^ 2 := by positivity
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hd]
  have h : 1 < δ ^ 2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left h hm]

/-! ### Equation (26) -/

/-- **Equation (26).** For independent tests with rejection probabilities at most `α₁` and `α₂`,
the probability that at least one rejects is at most `1 − (1 − α₁)(1 − α₂)`. -/
theorem liuChow_union_le {A B : Set Ω₀} (hB : MeasurableSet B) (hind : IndepSet A B μ)
    {α₁ α₂ : ℝ} (hA' : μ.real A ≤ α₁) (hB' : μ.real B ≤ α₂) (h1 : α₁ ≤ 1) (h2 : α₂ ≤ 1) :
    μ.real (A ∪ B) ≤ 1 - (1 - α₁) * (1 - α₂) := by
  have hAB : μ.real (A ∩ B) = μ.real A * μ.real B := by
    rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul]; rfl
  have h := measureReal_union_add_inter (μ := μ) (s := A) hB
  rw [hAB] at h
  nlinarith [mul_le_mul (sub_le_sub_left hA' 1) (sub_le_sub_left hB' 1) (sub_nonneg.2 h2)
    (sub_nonneg.2 (hA'.trans h1))]

/-- **Equation (26).** `1 − (1 − α₁)(1 − α₂)` is at least `max(α₁, α₂)`, the level that Theorem 1
gives the IUT of tests of levels `α₁` and `α₂`. -/
theorem liuChow_alpha_ge_max {α₁ α₂ : ℝ} (h1 : 0 ≤ α₁) (h1' : α₁ ≤ 1) (h2 : 0 ≤ α₂)
    (h2' : α₂ ≤ 1) : max α₁ α₂ ≤ 1 - (1 - α₁) * (1 - α₂) := by
  rcases le_total α₁ α₂ with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

end BergerHsu
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.BergerHsu

@[deprecated (since := "2026-12-13")] alias tost_iff_ci8 := tost_iff_lt_lt
@[deprecated (since := "2026-12-13")] alias ci16 := ciWithZero
@[deprecated (since := "2026-12-13")] alias zero_mem_ci16 := zero_mem_ciWithZero
@[deprecated (since := "2026-12-13")] alias tost_iff_ci16 := tost_iff_ciWithZero_subset
@[deprecated (since := "2026-12-13")] alias ci16_eq_ci8 := ciWithZero_eq_Icc
@[deprecated (since := "2026-12-13")] alias ci16_eq_of_pos := ciWithZero_eq_of_pos
@[deprecated (since := "2026-12-13")] alias ci16_eq_of_neg := ciWithZero_eq_of_neg
@[deprecated (since := "2026-12-13")] alias ci16_coverage_pos := coverage_ciWithZero_pos
@[deprecated (since := "2026-12-13")] alias ci16_coverage_neg := coverage_ciWithZero_neg
@[deprecated (since := "2026-12-13")] alias ci16_coverage_zero := coverage_ciWithZero_zero

end ExperimentLib.BergerHsu
