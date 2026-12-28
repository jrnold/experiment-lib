/-
Park & Wager (arXiv:2603.25032v2), Definition 2 and Lemma 4 (`perturb`) for matrices.

`cutNorm` is the cut norm of a step function on the `n × n` grid, as a maximum over sets of units.
`le_cutNorm` bounds each block by it, and `abs_bilinear_le_cutNorm` shows that weights in `[0, 1]`
do no better. `Kernel.lean` has the paper's cut norm of an integrable function, proves that it
equals `cutNorm` on step functions (`kernelCutNorm_stepFn`), and states Lemma 4 for a general limit.
Also here: `cutNorm_le_l1`, `l1_adj_sub`, `perturb_finite`, `perturb_tendsto`, and the step used for
`M₂` (`sum_abs_le_two_cutNorm`).
-/
module

public import ExperimentLib.Papers.ParkWager.Setting
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased.AnonymousInterference

namespace ExperimentLib

namespace ParkWager

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-! ### Lemma 4 (`perturb`): the cut norm -/

/-- The [cut norm](goal) of [a step function on the `n × n` grid](hyp:M) (cell values
`M i j`): `maxₛ,ₜ |∑_{i ∈ S, j ∈ T} M i j| / n²`, over sets of units. `kernelCutNorm_stepFn`
(`Kernel.lean`) proves that this is the paper's `sup` over measurable `S, T ⊆ [0, 1]`. -/
noncomputable def cutNorm (M : U → U → ℝ) : ℝ :=
  (univ : Finset (Finset U × Finset U)).sup' univ_nonempty
      (fun ST => |∑ i ∈ ST.1, ∑ j ∈ ST.2, M i j|) / (Fintype.card U : ℝ) ^ 2

omit [DecidableEq U] in
/-- The paper's display after Definition 2: every rectangle's normalized edge-mass discrepancy is
at most the cut norm. -/
theorem le_cutNorm (M : U → U → ℝ) (S T : Finset U) :
    |∑ i ∈ S, ∑ j ∈ T, M i j| / (Fintype.card U : ℝ) ^ 2 ≤ cutNorm M :=
  div_le_div_of_nonneg_right
    (Finset.le_sup' (fun ST : Finset U × Finset U => |∑ i ∈ ST.1, ∑ j ∈ ST.2, M i j|)
      (Finset.mem_univ (S, T))) (by positivity)

omit [DecidableEq U] in
lemma cutNorm_le_of (M : U → U → ℝ) (c : ℝ)
    (h : ∀ S T : Finset U, |∑ i ∈ S, ∑ j ∈ T, M i j| / (Fintype.card U : ℝ) ^ 2 ≤ c) :
    cutNorm M ≤ c := by
  obtain ⟨ST, -, hST⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := Finset U × Finset U))
    (fun ST : Finset U × Finset U => |∑ i ∈ ST.1, ∑ j ∈ ST.2, M i j|)
  unfold cutNorm
  rw [hST]
  exact h ST.1 ST.2

omit [DecidableEq U] in
lemma cutNorm_nonneg (M : U → U → ℝ) : 0 ≤ cutNorm M :=
  le_trans (by simp) (le_cutNorm M ∅ ∅)

omit [DecidableEq U] in
lemma abs_le_cutNorm (M : U → U → ℝ) (S T : Finset U) :
    |∑ i ∈ S, ∑ j ∈ T, M i j| ≤ (Fintype.card U : ℝ) ^ 2 * cutNorm M := by
  rcases Nat.eq_zero_or_pos (Fintype.card U) with h0 | hpos
  · have : IsEmpty U := Fintype.card_eq_zero_iff.mp h0
    simp [Finset.eq_empty_of_isEmpty S]
  · have hn : (0 : ℝ) < (Fintype.card U : ℝ) ^ 2 := by positivity
    rw [← div_le_iff₀' hn]
    exact le_cutNorm M S T

omit [DecidableEq U] in
/-- The cut norm satisfies the triangle inequality. -/
theorem cutNorm_add_le (M M' : U → U → ℝ) :
    cutNorm (fun i j => M i j + M' i j) ≤ cutNorm M + cutNorm M' :=
  cutNorm_le_of _ _ fun S T => by
    simp only [Finset.sum_add_distrib]
    calc |(∑ i ∈ S, ∑ j ∈ T, M i j) + ∑ i ∈ S, ∑ j ∈ T, M' i j| / (Fintype.card U : ℝ) ^ 2
        ≤ (|∑ i ∈ S, ∑ j ∈ T, M i j| + |∑ i ∈ S, ∑ j ∈ T, M' i j|)
            / (Fintype.card U : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)
      _ = _ := add_div _ _ _
      _ ≤ cutNorm M + cutNorm M' := add_le_add (le_cutNorm M S T) (le_cutNorm M' S T)

omit [DecidableEq U] in
/-- `‖c M‖_□ ≤ |c| ‖M‖_□`. -/
theorem cutNorm_smul_le (c : ℝ) (M : U → U → ℝ) :
    cutNorm (fun i j => c * M i j) ≤ |c| * cutNorm M :=
  cutNorm_le_of _ _ fun S T => by
    simp only [← Finset.mul_sum]
    rw [abs_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_cutNorm M S T) (abs_nonneg c)

omit [DecidableEq U] in
/-- `‖M‖_□ ≤ ‖M‖₁ = (1/n²) ∑ᵢⱼ |Mᵢⱼ|`. -/
theorem cutNorm_le_l1 (M : U → U → ℝ) :
    cutNorm M ≤ (∑ i, ∑ j, |M i j|) / (Fintype.card U : ℝ) ^ 2 :=
  cutNorm_le_of _ _ fun S T => by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc |∑ i ∈ S, ∑ j ∈ T, M i j| ≤ ∑ i ∈ S, |∑ j ∈ T, M i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S, ∑ j ∈ T, |M i j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S, ∑ j, |M i j| := Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ => abs_nonneg _
      _ ≤ ∑ i, ∑ j, |M i j| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => Finset.sum_nonneg fun j _ => abs_nonneg _

omit [DecidableEq U] in
/-- A weighted sum with [weights in `[0, 1]`](hyp:ht) is no larger in absolute value than [the sum
over some set](goal) (the positive or the negative part). -/
lemma exists_abs_sum_mul_le (c t : U → ℝ) (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1) :
    ∃ T : Finset U, |∑ j, t j * c j| ≤ |∑ j ∈ T, c j| := by
  have hup : ∑ j, t j * c j ≤ ∑ j ∈ univ.filter (fun j => 0 < c j), c j := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    have := ht j
    split_ifs with h
    · nlinarith
    · nlinarith
  have hlo : ∑ j ∈ univ.filter (fun j => c j < 0), c j ≤ ∑ j, t j * c j := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    have := ht j
    split_ifs with h
    · nlinarith
    · nlinarith
  have hP : 0 ≤ ∑ j ∈ univ.filter (fun j => 0 < c j), c j :=
    Finset.sum_nonneg fun j hj => (Finset.mem_filter.mp hj).2.le
  have hN : ∑ j ∈ univ.filter (fun j => c j < 0), c j ≤ 0 :=
    Finset.sum_nonpos fun j hj => (Finset.mem_filter.mp hj).2.le
  by_cases hs : 0 ≤ ∑ j, t j * c j
  · exact ⟨_, by rw [abs_of_nonneg hs, abs_of_nonneg hP]; exact hup⟩
  · exact ⟨_, by rw [abs_of_neg (not_le.mp hs), abs_of_nonpos hN]; linarith⟩

omit [DecidableEq U] in
/-- **Fractional sets do no better.** For [weights `s, t ∈ [0, 1]ⁿ`](hyp:hs,ht) (the shares of
the grid cells that measurable sets `S, T ⊆ [0, 1]` cover),
[`|(1/n²) ∑ᵢⱼ sᵢ tⱼ Mᵢⱼ| ≤ ‖M‖_□`](goal). `kernelCutNorm_stepFn` uses this to reduce measurable
sets to unions of cells. -/
theorem abs_bilinear_le_cutNorm (M : U → U → ℝ) (s t : U → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1) :
    |∑ i, ∑ j, s i * t j * M i j| / (Fintype.card U : ℝ) ^ 2 ≤ cutNorm M := by
  obtain ⟨T, hT⟩ := exists_abs_sum_mul_le (fun j => ∑ i, s i * M i j) t ht
  obtain ⟨S, hS⟩ := exists_abs_sum_mul_le (fun i => ∑ j ∈ T, M i j) s hs
  have e1 : ∑ i, ∑ j, s i * t j * M i j = ∑ j, t j * ∑ i, s i * M i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ j ∈ T, ∑ i, s i * M i j = ∑ i, s i * ∑ j ∈ T, M i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  calc |∑ i, ∑ j, s i * t j * M i j| / (Fintype.card U : ℝ) ^ 2
      = |∑ j, t j * ∑ i, s i * M i j| / (Fintype.card U : ℝ) ^ 2 := by rw [e1]
    _ ≤ |∑ j ∈ T, ∑ i, s i * M i j| / (Fintype.card U : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hT (by positivity)
    _ = |∑ i, s i * ∑ j ∈ T, M i j| / (Fintype.card U : ℝ) ^ 2 := by rw [e2]
    _ ≤ |∑ i ∈ S, ∑ j ∈ T, M i j| / (Fintype.card U : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hS (by positivity)
    _ ≤ cutNorm M := le_cutNorm M S T

omit [DecidableEq U] in
/-- **The step in `M₂ = o(1)`**: for every [row set](hyp:S),
`∑ⱼ |∑_{i ∈ S} Mᵢⱼ| ≤ 2 n² ‖M‖_□` (split the columns by the sign of the inner sum). -/
theorem sum_abs_le_two_cutNorm (M : U → U → ℝ) (S : Finset U) :
    ∑ j, |∑ i ∈ S, M i j| ≤ 2 * (Fintype.card U : ℝ) ^ 2 * cutNorm M := by
  set c : U → ℝ := fun j => ∑ i ∈ S, M i j
  have hb : ∀ T : Finset U, |∑ j ∈ T, c j| ≤ (Fintype.card U : ℝ) ^ 2 * cutNorm M := by
    intro T
    have h := abs_le_cutNorm M S T
    rwa [Finset.sum_comm] at h
  have hsplit : ∑ j, |c j| = ∑ j ∈ univ.filter (fun j => 0 ≤ c j), c j
      - ∑ j ∈ univ.filter (fun j => ¬ 0 ≤ c j), c j := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => 0 ≤ c j), sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => abs_of_nonneg (Finset.mem_filter.mp hj).2
    · exact Finset.sum_congr rfl fun j hj =>
        abs_of_neg (not_le.mp (Finset.mem_filter.mp hj).2)
  calc ∑ j, |∑ i ∈ S, M i j| = ∑ j, |c j| := rfl
    _ = _ := hsplit
    _ ≤ |∑ j ∈ univ.filter (fun j => 0 ≤ c j), c j|
          + |∑ j ∈ univ.filter (fun j => ¬ 0 ≤ c j), c j| := by
        rw [sub_eq_add_neg]
        exact add_le_add (le_abs_self _) (neg_le_abs _)
    _ ≤ _ := by
        have h1 := hb (univ.filter (fun j => 0 ≤ c j))
        have h2 := hb (univ.filter (fun j => ¬ 0 ≤ c j))
        linarith

/-- The [graph of unordered pairs](goal) on which [two graphs](hyp:A,B) differ. -/
def diffGraph (A B : Graph U) : SimpleGraph U where
  Adj i j := i ≠ j ∧ ¬ (j ∈ A.N i ↔ j ∈ B.N i)
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [← A.symm i j, ← B.symm i j]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance (A B : Graph U) : DecidableRel (diffGraph A B).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ (j ∈ A.N i ↔ j ∈ B.N i)))

/-- The [number of unordered pairs](goal) `{i, j}` on which [two graphs](hyp:A,B) differ. -/
noncomputable def numDiff (A B : Graph U) : ℕ := (diffGraph A B).edgeFinset.card

/-- `∑ᵢⱼ |Aᵢⱼ − Bᵢⱼ| = 2 · #(pairs where `A`, `B` differ)` (so `‖A − B‖₁ = 2 k/n²`, the last
step of the proof of Lemma 4). -/
theorem l1_adj_sub (A B : Graph U) :
    ∑ i, ∑ j, |adj A i j - adj B i j| = 2 * (numDiff A B : ℝ) := by
  have hpt : ∀ i j, |adj A i j - adj B i j| = if (diffGraph A B).Adj i j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [adj, A.irrefl, B.irrefl, diffGraph]
    · by_cases ha : j ∈ A.N i <;> by_cases hb : j ∈ B.N i <;> simp [adj, diffGraph, ha, hb, hij]
  have hrow : ∀ i, ∑ j, (if (diffGraph A B).Adj i j then (1 : ℝ) else 0)
      = ((diffGraph A B).degree i : ℝ) := by
    intro i
    rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
  simp only [hpt, hrow]
  rw [← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  push_cast
  rfl

/-- `‖A − B‖_□ ≤ ‖A − B‖₁ = 2 k/n²` for graphs differing on `k` pairs. -/
theorem cutNorm_adj_sub_le (A B : Graph U) :
    cutNorm (fun i j => adj A i j - adj B i j)
      ≤ 2 * (numDiff A B : ℝ) / (Fintype.card U : ℝ) ^ 2 := by
  have h := cutNorm_le_l1 (fun i j => adj A i j - adj B i j)
  rwa [l1_adj_sub] at h

/-- **Lemma 4 (`perturb`), finite form.** If [graphs `A` and `B`](hyp:A,B) differ on `k` pairs
and [`ρ > 0`](hyp:hρ), then for every [step kernel `L` on the grid](hyp:L),
[`‖ρ⁻¹B − L‖_□ ≤ ‖ρ⁻¹A − L‖_□ + 2k/(n²ρ)`](goal). -/
theorem perturb_finite (A B : Graph U) (L : U → U → ℝ) (ρ : ℝ) (hρ : 0 < ρ) :
    cutNorm (fun i j => ρ⁻¹ * adj B i j - L i j)
      ≤ cutNorm (fun i j => ρ⁻¹ * adj A i j - L i j)
        + 2 * (numDiff A B : ℝ) / ((Fintype.card U : ℝ) ^ 2 * ρ) := by
  have hsplit : (fun i j => ρ⁻¹ * adj B i j - L i j)
      = fun i j => (ρ⁻¹ * adj A i j - L i j) + ρ⁻¹ * (adj B i j - adj A i j) := by
    funext i j; ring
  have h : cutNorm (fun i j => adj B i j - adj A i j)
      ≤ 2 * (numDiff A B : ℝ) / (Fintype.card U : ℝ) ^ 2 := by
    refine (cutNorm_le_l1 _).trans (le_of_eq ?_)
    have hc : ∑ i, ∑ j, |adj B i j - adj A i j| = ∑ i, ∑ j, |adj A i j - adj B i j| :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
    rw [hc, l1_adj_sub]
  rw [hsplit]
  refine (cutNorm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (cutNorm_smul_le _ _).trans ?_
  rw [abs_of_pos (inv_pos.mpr hρ)]
  calc ρ⁻¹ * cutNorm (fun i j => adj B i j - adj A i j)
      ≤ ρ⁻¹ * (2 * (numDiff A B : ℝ) / (Fintype.card U : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hρ.le)
    _ = 2 * (numDiff A B : ℝ) / ((Fintype.card U : ℝ) ^ 2 * ρ) := by
        rw [inv_mul_eq_div, div_div]

/-- **Lemma 4 (`perturb`), with matrices in place of the limit.** Along [a sequence of
populations](hyp:A) with [step kernels `Lₙ`](hyp:L) and [scale factors
`ρₙ > 0`](hyp:hρ), if [`‖ρₙ⁻¹Aₙ − Lₙ‖_□ → 0`](hyp:hA) and [`Bₙ` differs from `Aₙ` on `o(n²ρₙ)`
pairs](hyp:hk), then [`‖ρₙ⁻¹Bₙ − Lₙ‖_□ → 0`](goal). -/
theorem perturb_tendsto {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (A B : ∀ n, Graph (ι n)) (L : ∀ n, ι n → ι n → ℝ) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hA : Tendsto (fun n => cutNorm (fun i j => (ρ n)⁻¹ * adj (A n) i j - L n i j)) atTop (𝓝 0))
    (hk : Tendsto (fun n => (numDiff (A n) (B n) : ℝ) / ((Fintype.card (ι n) : ℝ) ^ 2 * ρ n))
      atTop (𝓝 0)) :
    Tendsto (fun n => cutNorm (fun i j => (ρ n)⁻¹ * adj (B n) i j - L n i j)) atTop (𝓝 0) := by
  have hsum := hA.add (hk.const_mul 2)
  simp only [mul_zero, add_zero] at hsum
  refine squeeze_zero (fun n => cutNorm_nonneg _) (fun n => ?_) hsum
  have h := perturb_finite (A n) (B n) (L n) (ρ n) (hρ n)
  rwa [mul_div_assoc] at h

end ParkWager

end ExperimentLib
