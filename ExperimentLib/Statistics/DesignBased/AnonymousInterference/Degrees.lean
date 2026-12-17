module

public import ExperimentLib.Core.Graph
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Degree facts for graphs under anonymous interference

Common neighbors and degree moments, used to bound the remainder of the linearized
Horvitz–Thompson estimator ([liwager2022], [parkwager2026]).

## Main definitions

* `gamma`: the number of common neighbors `γᵢⱼ` of two units.

## Main results

* `sum_gamma_eq`: on a simple graph `∑ᵢⱼ γᵢⱼ = ∑ₖ degₖ²`; `sum_gamma_le` with clamped degrees.
* `sum_sq_le_of_sum_pow_four_le`, `sum_le_of_sum_pow_four_le`: if `∑ dᵢ⁴ ≤ C′ n⁵ ρ⁴` then
  `∑ dᵢ² ≤ √C′ n³ ρ²` and `∑ dᵢ ≤ C′^{1/4} n² ρ` (Park and Wager's Lemma 10, (c) ⇒ (d), (e));
  `sum_degC_le_of_sum_pow_four_le` for a graph's clamped degrees.

## Implementation notes

Moved from `Papers/ParkWager/Degrees.lean` (JRN-755). The last three results were
`sum_sq_le_of_sum_pow_four_le`, `sum_le_of_sum_pow_four_le` and `sum_degC_le_of_sum_pow_four_le`.

## References

* [liwager2022]
* [parkwager2026]
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib.Statistics.DesignBased.AnonymousInterference

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Common neighbors -/

/-- The [number of common neighbors](goal) `γᵢⱼ = |{k ∉ {i, j} : k ∼ i, k ∼ j}|` of [two
units](hyp:i,j) in [a graph](hyp:G). -/
def gamma (G : Graph U) (i j : U) : ℕ :=
  (univ.filter (fun k => k ≠ i ∧ k ≠ j ∧ k ∈ G.N i ∧ k ∈ G.N j)).card

omit [Fintype U] in
lemma ne_of_mem_N (G : Graph U) {i k : U} (h : k ∈ G.N i) : k ≠ i := fun hk => G.irrefl i (hk ▸ h)

/-- On a simple graph the restriction `k ∉ {i, j}` is automatic: `γᵢⱼ = |N i ∩ N j|`. -/
lemma gamma_eq_inter (G : Graph U) (i j : U) : gamma G i j = (G.N i ∩ G.N j).card := by
  unfold gamma
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
  exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨ne_of_mem_N G h.1, ne_of_mem_N G h.2, h.1, h.2⟩⟩

/-- **Eq. (`useful`), sharpened.** On a simple graph, `∑ᵢⱼ γᵢⱼ = ∑ₖ degₖ²` (the paper's first
inequality is an equality). -/
theorem sum_gamma_eq (G : Graph U) : ∑ i, ∑ j, gamma G i j = ∑ k, (G.N k).card ^ 2 := by
  have hγ : ∀ i j, gamma G i j
      = ∑ k, (if i ∈ G.N k then 1 else 0) * (if j ∈ G.N k then 1 else 0) := by
    intro i j
    have hf : gamma G i j = (univ.filter (fun k => i ∈ G.N k ∧ j ∈ G.N k)).card := by
      unfold gamma
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨-, -, h1, h2⟩
        exact ⟨(G.symm i k).mp h1, (G.symm j k).mp h2⟩
      · rintro ⟨h1, h2⟩
        have h1' := (G.symm i k).mpr h1
        have h2' := (G.symm j k).mpr h2
        exact ⟨ne_of_mem_N G h1', ne_of_mem_N G h2', h1', h2'⟩
    rw [hf, Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : i ∈ G.N k <;> by_cases h2 : j ∈ G.N k <;> simp [h1, h2]
  have hc : ∀ k, (G.N k).card = ∑ i, (if i ∈ G.N k then 1 else 0) := by
    intro k
    rw [Finset.sum_boole]
    simp
  symm
  calc ∑ k, (G.N k).card ^ 2
      = ∑ k, ∑ i, ∑ j, (if i ∈ G.N k then 1 else 0) * (if j ∈ G.N k then 1 else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hc k, sq, Finset.sum_mul_sum]
    _ = ∑ i, ∑ k, ∑ j, (if i ∈ G.N k then 1 else 0) * (if j ∈ G.N k then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, (if i ∈ G.N k then 1 else 0) * (if j ∈ G.N k then 1 else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, gamma G i j := by simp only [hγ]

/-- **Eq. (`useful`).** `∑ᵢⱼ γᵢⱼ ≤ ∑ₖ dₖ²` with `dₖ = max 1 degₖ`. -/
theorem sum_gamma_le (G : Graph U) :
    ((∑ i, ∑ j, gamma G i j : ℕ) : ℝ) ≤ ∑ k, G.degC k ^ 2 := by
  rw [sum_gamma_eq]
  push_cast
  exact Finset.sum_le_sum fun k _ =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) 2

/-! ### Degree moments: the Cauchy–Schwarz chain -/

/-- **Lemma 10 (c) ⇒ (d).** If `∑ dᵢ⁴ ≤ C′ n⁵ ρ⁴` then `∑ dᵢ² ≤ √C′ n³ ρ²` (`n` the number of
terms; any real `dᵢ`, `ρ`). -/
theorem sum_sq_le_of_sum_pow_four_le {ι : Type*} [Fintype ι] (d : ι → ℝ) (C' ρ : ℝ) (hC' : 0 ≤ C')
    (h4 : ∑ i, d i ^ 4 ≤ C' * (Fintype.card ι : ℝ) ^ 5 * ρ ^ 4) :
    ∑ i, d i ^ 2 ≤ Real.sqrt C' * (Fintype.card ι : ℝ) ^ 3 * ρ ^ 2 := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hCS : (∑ i, d i ^ 2) ^ 2 ≤ n * ∑ i, d i ^ 4 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun i => d i ^ 2)
    simp only [Finset.card_univ, ← pow_mul] at h
    exact h
  have hrhs : 0 ≤ Real.sqrt C' * n ^ 3 * ρ ^ 2 := by positivity
  have hlhs : 0 ≤ ∑ i, d i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [← pow_le_pow_iff_left₀ hlhs hrhs two_ne_zero]
  calc (∑ i, d i ^ 2) ^ 2 ≤ n * ∑ i, d i ^ 4 := hCS
    _ ≤ n * (C' * n ^ 5 * ρ ^ 4) := mul_le_mul_of_nonneg_left h4 hn
    _ = (Real.sqrt C' * n ^ 3 * ρ ^ 2) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC']; ring

/-- **Lemma 10 (c) ⇒ (e).** If `∑ dᵢ⁴ ≤ C′ n⁵ ρ⁴` and `ρ ≥ 0` then `∑ dᵢ ≤ C′^{1/4} n² ρ`, with
`C′^{1/4} = √√C′`. -/
theorem sum_le_of_sum_pow_four_le {ι : Type*} [Fintype ι] (d : ι → ℝ) (C' ρ : ℝ) (hC' : 0 ≤ C')
    (hρ : 0 ≤ ρ)
    (h4 : ∑ i, d i ^ 4 ≤ C' * (Fintype.card ι : ℝ) ^ 5 * ρ ^ 4) :
    ∑ i, d i ≤ Real.sqrt (Real.sqrt C') * (Fintype.card ι : ℝ) ^ 2 * ρ := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have h2 := sum_sq_le_of_sum_pow_four_le d C' ρ hC' h4
  have hCS : (∑ i, d i) ^ 2 ≤ n * ∑ i, d i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := d)
    simpa only [Finset.card_univ] using h
  have hrhs : 0 ≤ Real.sqrt (Real.sqrt C') * n ^ 2 * ρ := by positivity
  refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq ?_ hrhs)
  calc (∑ i, d i) ^ 2 ≤ n * ∑ i, d i ^ 2 := hCS
    _ ≤ n * (Real.sqrt C' * n ^ 3 * ρ ^ 2) := mul_le_mul_of_nonneg_left h2 hn
    _ = (Real.sqrt (Real.sqrt C') * n ^ 2 * ρ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg C')]; ring

/-- `√√C′ = C′^{1/4}`. -/
theorem sqrt_sqrt_eq_rpow (C' : ℝ) (hC' : 0 ≤ C') :
    Real.sqrt (Real.sqrt C') = C' ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hC']
  norm_num

/-- **Lemma 10 (c) ⇒ (d), (e) for a graph's clamped degrees** `dᵢ = max 1 degᵢ`. -/
theorem sum_degC_le_of_sum_pow_four_le (G : Graph U) (C' ρ : ℝ) (hC' : 0 ≤ C') (hρ : 0 ≤ ρ)
    (h4 : ∑ i, G.degC i ^ 4 ≤ C' * (Fintype.card U : ℝ) ^ 5 * ρ ^ 4) :
    ∑ i, G.degC i ^ 2 ≤ Real.sqrt C' * (Fintype.card U : ℝ) ^ 3 * ρ ^ 2
      ∧ ∑ i, G.degC i ≤ C' ^ (1 / 4 : ℝ) * (Fintype.card U : ℝ) ^ 2 * ρ :=
  ⟨sum_sq_le_of_sum_pow_four_le _ C' ρ hC' h4,
    sqrt_sqrt_eq_rpow C' hC' ▸ sum_le_of_sum_pow_four_le _ C' ρ hC' hρ h4⟩

end ExperimentLib.Statistics.DesignBased.AnonymousInterference
