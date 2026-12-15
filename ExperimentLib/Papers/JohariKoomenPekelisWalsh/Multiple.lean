/-
Multiple testing with always valid p-values (Johari, Pekelis & Walsh, arXiv:1512.04922v3, §7 and
Appendix C).

* `bonferroni_fwer`, `bonferroni_fwer_le` (**Proposition 7**): Bonferroni applied to always valid
  p-values at any stopping time controls the FWER:
  `P(T < ∞, some true null has p_T ≤ α/m) ≤ m₀α/m ≤ α`.
* `sum_sub_div_eq_abel`, `sum_sub_div_le_harmonic`, `sum_linear_sub_div_eq_harmonic` (**Lemma 4**,
  in the discrete form its proof uses): if `F 0 = 0` and `F k ≤ βk` for `1 ≤ k ≤ m`, then
  `∑_{k=1}^m (F k − F (k−1))/k ≤ β ∑_{k=1}^m 1/k`, with equality at `F k = βk`.

Proposition 8 (BH-G) is in `BHG.lean`, Theorem 5 (BH-I) in `BHI.lean`, and Theorems 4 and 6
(false coverage rate) in `FCR.lean`.
-/
module

public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.AlwaysValid

@[expose] public section

open MeasureTheory Finset
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace JohariKoomenPekelisWalsh

open Statistics.Sequential

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}

/-! ### Proposition 7: Bonferroni -/

/-- **Proposition 7.** If the p-values of the true nulls `N₀` are always valid, Bonferroni at any
stopping time `T` controls the FWER: `P(T < ∞, ∃ i ∈ N₀, p^i_T ≤ α/m) ≤ |N₀| α/m`. -/
theorem bonferroni_fwer {m : ℕ} (p : Fin m → ℕ → Ω → ℝ) (N₀ : Finset (Fin m))
    (hp : ∀ i ∈ N₀, IsAlwaysValidPValue 𝒢 μ (p i)) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime 𝒢 T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    μ {ω | ∃ n : ℕ, T ω = n ∧ ∃ i ∈ N₀, p i n ω ≤ α / m} ≤ N₀.card * ENNReal.ofReal (α / m) := by
  have hs0 : 0 ≤ α / m := by positivity
  have hs1 : α / m ≤ 1 := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hm]
    · exact (div_le_self hα0 (by exact_mod_cast hm)).trans hα1
  have hsub : {ω | ∃ n : ℕ, T ω = n ∧ ∃ i ∈ N₀, p i n ω ≤ α / m} ⊆
      ⋃ i ∈ N₀, {ω | ∃ n : ℕ, T ω = n ∧ p i n ω ≤ α / m} := by
    rintro ω ⟨n, hn, i, hi, h⟩
    exact Set.mem_biUnion hi ⟨n, hn, h⟩
  calc _ ≤ μ (⋃ i ∈ N₀, {ω | ∃ n : ℕ, T ω = n ∧ p i n ω ≤ α / m}) := measure_mono hsub
    _ ≤ ∑ i ∈ N₀, μ {ω | ∃ n : ℕ, T ω = n ∧ p i n ω ≤ α / m} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ N₀, ENNReal.ofReal (α / m) :=
        sum_le_sum fun i hi => (hp i hi).valid T hT _ hs0 hs1
    _ = N₀.card * ENNReal.ofReal (α / m) := by rw [sum_const, nsmul_eq_mul]

/-- Proposition 7 in its final form: FWER `≤ α`. -/
theorem bonferroni_fwer_le {m : ℕ} (p : Fin m → ℕ → Ω → ℝ) (N₀ : Finset (Fin m))
    (hp : ∀ i ∈ N₀, IsAlwaysValidPValue 𝒢 μ (p i)) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime 𝒢 T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    μ {ω | ∃ n : ℕ, T ω = n ∧ ∃ i ∈ N₀, p i n ω ≤ α / m} ≤ ENNReal.ofReal α := by
  refine (bonferroni_fwer p N₀ hp T hT hα0 hα1).trans ?_
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have hcard : (N₀.card : ℝ) ≤ m := by
    exact_mod_cast (card_le_univ N₀).trans_eq (Fintype.card_fin m)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  calc (N₀.card : ℝ) * (α / m) ≤ m * (α / m) := by gcongr
    _ = α := by field_simp

/-! ### Lemma 4 -/

/-- Abel summation behind Lemma 4: with `F 0 = 0`,
`∑_{j<m} (F(j+1) − F j)/(j+1) = ∑_{j<m} F(j+1)/((j+1)(j+2)) + F m/(m+1)`. -/
theorem sum_sub_div_eq_abel (F : ℕ → ℝ) (hF0 : F 0 = 0) (m : ℕ) :
    ∑ j ∈ range m, (F (j + 1) - F j) / (j + 1) =
      ∑ j ∈ range m, F (j + 1) / ((j + 1) * (j + 2)) + F m / (m + 1) := by
  induction m with
  | zero => simp [hF0]
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    push_cast
    field_simp
    ring

/-- `∑_{j<m} β(j+1)/((j+1)(j+2)) + βm/(m+1) = β ∑_{j<m} 1/(j+1)`. -/
lemma sum_linear_div_eq_harmonic (β : ℝ) (m : ℕ) :
    ∑ j ∈ range m, β * ((j : ℝ) + 1) / ((j + 1) * (j + 2)) + β * m / (m + 1) =
      β * ∑ j ∈ range m, 1 / ((j : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : ∑ j ∈ range m, β * ((j : ℝ) + 1) / ((j + 1) * (j + 2)) =
        β * ∑ j ∈ range m, 1 / ((j : ℝ) + 1) - β * m / (m + 1) := by linarith
    rw [sum_range_succ, sum_range_succ, h]
    push_cast
    field_simp
    ring

/-- **Lemma 4 (discrete form).** If `F 0 = 0` and `F k ≤ βk` for `1 ≤ k ≤ m` (with `β ≥ 0`), then
`∑_{k=1}^m (F k − F(k−1))/k ≤ β ∑_{k=1}^m 1/k`. With `F k = F(kα/m)` for a distribution
function `F(x) ≤ x` and `β = α/m` this is the paper's bound `(α/m) ∑ 1/k`. -/
theorem sum_sub_div_le_harmonic (F : ℕ → ℝ) (hF0 : F 0 = 0) {β : ℝ} (m : ℕ)
    (hF : ∀ j ∈ range m, F (j + 1) ≤ β * (j + 1)) :
    ∑ j ∈ range m, (F (j + 1) - F j) / (j + 1) ≤ β * ∑ j ∈ range m, 1 / ((j : ℝ) + 1) := by
  rw [sum_sub_div_eq_abel F hF0 m]
  have hFm : F m / (m + 1) ≤ β * m / (m + 1) := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp [hF0]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have := hF k (mem_range.2 (Nat.lt_succ_self k))
      push_cast
      exact div_le_div_of_nonneg_right this (by positivity)
  have hsum : ∑ j ∈ range m, F (j + 1) / ((j + 1) * (j + 2)) ≤
      ∑ j ∈ range m, β * (j + 1) / ((j + 1) * (j + 2)) :=
    sum_le_sum fun j hj => div_le_div_of_nonneg_right (hF j hj) (by positivity)
  have hid := sum_linear_div_eq_harmonic β m
  linarith

/-- **Lemma 4, equality.** The bound is attained at `F k = βk`, the uniform distribution. -/
theorem sum_linear_sub_div_eq_harmonic (β : ℝ) (m : ℕ) :
    ∑ j ∈ range m, (β * ((j : ℝ) + 1) - β * j) / (j + 1) =
      β * ∑ j ∈ range m, 1 / ((j : ℝ) + 1) := by
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

end JohariKoomenPekelisWalsh
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.JohariKoomenPekelisWalsh

@[deprecated (since := "2026-12-13")] alias lemma4_abel := sum_sub_div_eq_abel
@[deprecated (since := "2026-12-13")] alias lemma4_harmonic := sum_linear_div_eq_harmonic
@[deprecated (since := "2026-12-13")] alias lemma4_bound := sum_sub_div_le_harmonic
@[deprecated (since := "2026-12-13")] alias lemma4_attained := sum_linear_sub_div_eq_harmonic

end ExperimentLib.JohariKoomenPekelisWalsh
