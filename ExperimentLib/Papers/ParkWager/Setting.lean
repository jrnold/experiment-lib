/-
Park & Wager, "Treatment effect estimation under convergent network interference"
(arXiv:2603.25032v2), §2.1: self-loops. See
`docs/notes/park-wager-convergent-interference-proof-check.md`.

The setting itself (anonymous interference, `share`, `bern`, the estimators `htPW`, `hajekPW` and
the estimand `adePW`, and exact unbiasedness `htPW_unbiased`) is in
`Statistics/DesignBased/AnonymousInterference/Setting.lean`. This file keeps the paper's Lemma 2
construction: `graphonMatrix` copies the graphon's diagonal (`graphonMatrix_diag`), and with every
loop present `E[τ̂] − τ̄ = 1/n` (`loop_ht_bias`).
-/
module

public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.Setting

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased.AnonymousInterference

namespace ExperimentLib

namespace ParkWager

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Self-loops: Lemma 2's construction -/

/-- [Lemma 2's construction](goal) `Gₙ(i, j) = L(i/n, j/n)` from [a graphon](hyp:L), with units
`1, …, n` stored as `0, …, n − 1`. -/
noncomputable def graphonMatrix (L : ℝ → ℝ → ℝ) (n : ℕ) : Fin n → Fin n → ℝ :=
  fun i j => L ((((i : ℕ) + 1 : ℕ) : ℝ) / n) ((((j : ℕ) + 1 : ℕ) : ℝ) / n)

/-- Lemma 2's construction copies [the graphon's diagonal](hyp:hL) onto the diagonal: a
`{0, 1}`-valued graphon with `L(u, u) = 1` (for example the constant `1`) gives [a loop at every
unit](goal), so `Gₙ` is not a simple graph. -/
theorem graphonMatrix_diag (L : ℝ → ℝ → ℝ) (hL : ∀ u, L u u = 1) (n : ℕ) (i : Fin n) :
    graphonMatrix L n i i = 1 :=
  hL _

/-- The [treated share](goal) of [an adjacency matrix](hyp:A) (loops allowed),
`∑ⱼ Aᵢⱼ Wⱼ / max 1 (∑ⱼ Aᵢⱼ)`. -/
noncomputable def matShare (A : U → U → ℝ) (z : U → Bool) (i : U) : ℝ :=
  (∑ j, A i j * treatInd j z) / max 1 (∑ j, A i j)

/-- The [adjacency matrix](goal) of [a graph](hyp:G). -/
def adj (G : Graph U) : U → U → ℝ := fun i j => if j ∈ G.N i then 1 else 0

/-- On a graph's adjacency matrix the matrix share is the graph share. -/
theorem matShare_adj (G : Graph U) : matShare (adj G) = share G := by
  funext z i
  unfold matShare share adj Graph.degC
  simp [ite_mul, Finset.sum_ite_mem]

lemma sum_treatInd_update_sub (z : U → Bool) (i : U) :
    ∑ j, treatInd j (Function.update z i true) - ∑ j, treatInd j (Function.update z i false)
      = 1 := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp [treatInd]
  · intro j _ hj
    simp [treatInd, Function.update_of_ne hj]
  · simp

/-- **With self-loops HT is biased.** If every unit is linked to every unit, itself included (the
matrix that Lemma 2's construction produces from the constant graphon `1`), and `fᵢ(w, x) = x`,
then `τ̄ = 0` but `E[τ̂_HT] = 1/n`, for every `π ∈ (0, 1)`. Here `τ̄` is the paper's displayed
estimand, which holds the share `Rᵢ` fixed while `w` switches; toggling `Wᵢ` inside `Rᵢ` as well
would give `1/n`. -/
theorem loop_ht_bias [Nonempty U] (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) :
    (bern U π hπ0.le hπ1.le).E
        (htPW π (matShare (fun _ _ : U => (1 : ℝ))) (fun _ _ x => x))
      = 1 / (Fintype.card U : ℝ)
    ∧ adePW (bern U π hπ0.le hπ1.le) (matShare (fun _ _ : U => (1 : ℝ))) (fun _ _ x => x) = 0 := by
  have hn : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast Fintype.card_pos
  refine ⟨?_, by simp [adePW]⟩
  rw [E_htPW π hπ0 hπ1]
  have hPairEq : ∀ i z,
      pairEffect (anonOutcome (matShare (fun _ _ : U => (1 : ℝ))) (fun _ _ x => x)) i i z
        = 1 / (Fintype.card U : ℝ) := by
    intro i z
    simp only [pairEffect, anonOutcome, matShare, one_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, max_eq_right hn]
    rw [← sub_div, sum_treatInd_update_sub]
  unfold ade
  simp only [fun i => FiniteDesign.E_congr (bern U π hπ0.le hπ1.le) (hPairEq i),
    FiniteDesign.E_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end ParkWager

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.ParkWager

@[deprecated (since := "2026-12-13")] alias lemma2Matrix := graphonMatrix
@[deprecated (since := "2026-12-13")] alias lemma2Matrix_diag := graphonMatrix_diag

end ExperimentLib.ParkWager
