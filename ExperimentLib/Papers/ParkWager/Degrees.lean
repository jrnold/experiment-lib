/-
Park & Wager (arXiv:2603.25032v2), Appendix B and the proof of Lemma `move`: degree facts.

* Eq. (`useful`): `sum_gamma_eq` (`∑ᵢⱼ γᵢⱼ = ∑ₖ degₖ²` on a simple graph), `sum_gamma_le`;
  relabeling invariance `minDeg_relabel`, `sum_gamma_relabel`, `lwRemainder_relabel`;
  `lwRemainder_le`.
* Lemma 10 (`interpret`) (c) ⇒ (d), (e): `interpret_d`, `interpret_e`, `interpret_de`.
-/
module

public import ExperimentLib.Papers.ParkWager.Relabel
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

namespace ParkWager

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-! ### Eq. (`useful`): common neighbors and the minimum degree -/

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

/-- [The minimum degree](goal) `δ = minᵢ degᵢ` of [a graph](hyp:G) on a nonempty set of units. -/
def minDeg (G : Graph U) [Nonempty U] : ℕ := univ.inf' univ_nonempty fun i => (G.N i).card

/-- The minimum degree is invariant under relabeling. -/
theorem minDeg_relabel [Nonempty U] [Nonempty V] (G : Graph U) (e : V ≃ U) :
    minDeg (relabel G e) = minDeg G := by
  unfold minDeg
  simp only [card_relabel]
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun u _ => ?_
    exact (Finset.inf'_le (fun i => (G.N (e i)).card) (Finset.mem_univ (e.symm u))).trans_eq
      (by simp)
  · exact Finset.le_inf' _ _ fun v _ => Finset.inf'_le _ (Finset.mem_univ _)

/-- `∑ᵢⱼ γᵢⱼ` is invariant under relabeling. -/
theorem sum_gamma_relabel (G : Graph U) (e : V ≃ U) :
    ∑ i, ∑ j, gamma (relabel G e) i j = ∑ i, ∑ j, gamma G i j := by
  rw [sum_gamma_eq, sum_gamma_eq, ← e.sum_comp]
  simp [card_relabel]

/-- [Li & Wager's linearization remainder](goal)
`R(A) = C (1/√(n δ) + √(∑ γᵢⱼ)/(n δ^{3/2}))` for [a constant](hyp:C) and [a graph](hyp:G). -/
noncomputable def lwRemainder (C : ℝ) (G : Graph U) [Nonempty U] : ℝ :=
  C * (1 / Real.sqrt ((Fintype.card U : ℝ) * minDeg G)
    + Real.sqrt ((∑ i, ∑ j, gamma G i j : ℕ) : ℝ)
      / ((Fintype.card U : ℝ) * ((minDeg G : ℝ) * Real.sqrt (minDeg G))))

/-- `R(A)` is invariant under relabeling (the claim in the proof of Lemma `move`). -/
theorem lwRemainder_relabel [Nonempty U] [Nonempty V] (C : ℝ) (G : Graph U) (e : V ≃ U) :
    lwRemainder C (relabel G e) = lwRemainder C G := by
  unfold lwRemainder
  rw [minDeg_relabel, sum_gamma_relabel, Fintype.card_congr e]

/-- The bound `R(A) ≤ C (1/√(n δ) + √(∑ₖ dₖ²)/(n δ^{3/2}))` used for `R(Gₙ)` and `R(Lₙ)`,
from Eq. (`useful`). -/
theorem lwRemainder_le [Nonempty U] (C : ℝ) (hC : 0 ≤ C) (G : Graph U) :
    lwRemainder C G ≤ C * (1 / Real.sqrt ((Fintype.card U : ℝ) * minDeg G)
      + Real.sqrt (∑ k, G.degC k ^ 2)
        / ((Fintype.card U : ℝ) * ((minDeg G : ℝ) * Real.sqrt (minDeg G)))) := by
  unfold lwRemainder
  gcongr
  exact sum_gamma_le G

/-! ### Lemma 10 (`interpret`): the Cauchy–Schwarz chain -/

/-- **Lemma 10 (c) ⇒ (d).** If `∑ dᵢ⁴ ≤ C′ n⁵ ρ⁴` then `∑ dᵢ² ≤ √C′ n³ ρ²` (`n` the number of
terms; any real `dᵢ`, `ρ`). -/
theorem interpret_d {ι : Type*} [Fintype ι] (d : ι → ℝ) (C' ρ : ℝ) (hC' : 0 ≤ C')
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
theorem interpret_e {ι : Type*} [Fintype ι] (d : ι → ℝ) (C' ρ : ℝ) (hC' : 0 ≤ C') (hρ : 0 ≤ ρ)
    (h4 : ∑ i, d i ^ 4 ≤ C' * (Fintype.card ι : ℝ) ^ 5 * ρ ^ 4) :
    ∑ i, d i ≤ Real.sqrt (Real.sqrt C') * (Fintype.card ι : ℝ) ^ 2 * ρ := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have h2 := interpret_d d C' ρ hC' h4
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
theorem interpret_de (G : Graph U) (C' ρ : ℝ) (hC' : 0 ≤ C') (hρ : 0 ≤ ρ)
    (h4 : ∑ i, G.degC i ^ 4 ≤ C' * (Fintype.card U : ℝ) ^ 5 * ρ ^ 4) :
    ∑ i, G.degC i ^ 2 ≤ Real.sqrt C' * (Fintype.card U : ℝ) ^ 3 * ρ ^ 2
      ∧ ∑ i, G.degC i ≤ C' ^ (1 / 4 : ℝ) * (Fintype.card U : ℝ) ^ 2 * ρ :=
  ⟨interpret_d _ C' ρ hC' h4, sqrt_sqrt_eq_rpow C' hC' ▸ interpret_e _ C' ρ hC' hρ h4⟩

end ParkWager

end ExperimentLib
