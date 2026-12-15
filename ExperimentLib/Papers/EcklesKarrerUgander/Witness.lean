/-
Vacuity sweep (M12, M12d): the hypotheses of `balanced_random_eq_indep` (a random clustering with
the right co-membership probability) and of `abs_bias_dim_balanced_le_iff` (equal cluster sizes,
`0 < n₁ < K`, `0 < n₁' < N`) have a model. See `docs/notes/vacuity-sweep.md`.

* `balanced_random_eq_indep_witness`: four units, a uniformly random pairing into two clusters of
  two (`pairing`, three equally likely pairings). Each pair of distinct units shares a cluster in
  exactly one pairing, so the co-membership probability is `1/3 = (N/K − 1)/(N − 1)` with `N = 4`,
  `K = 2` (`pr_pairing`).
* `abs_bias_dim_balanced_le_iff_witness`: four units in the clusters `{0,1}`, `{2,3}` (`m = 2`),
  one of two clusters treated, against two of four units.
-/
module

public import ExperimentLib.Statistics.DesignBased.Designs
public import ExperimentLib.Results.DiffInMeans
public import ExperimentLib.Papers.EcklesKarrerUgander.BalancedBias
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (condE)

namespace ExperimentLib.Witness.BiasReduction

/-- The [uniform design on the three pairings](goal). -/
noncomputable abbrev unif3 : FiniteDesign (Fin 3) := Statistics.DesignBased.uniformDesign (Fin 3)

/-- The [three pairings of four units into two clusters of two](goal):
`{0,1}{2,3}`, `{0,2}{1,3}` and `{0,3}{1,2}`. -/
def pairing : Fin 3 → Fin 4 → Fin 2 := ![![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0]]

/-- Two distinct units share a cluster with probability `1/3`. -/
lemma pr_pairing (i j : Fin 4) (hij : i ≠ j) :
    unif3.Pr (fun ω => pairing ω i = pairing ω j)
      = ((Fintype.card (Fin 4) : ℝ) / Fintype.card (Fin 2) - 1)
          / ((Fintype.card (Fin 4) : ℝ) - 1) := by
  simp only [FiniteDesign.Pr, FiniteDesign.E, FiniteDesign.ind, unif3,
    Statistics.DesignBased.uniformDesign_p, Fin.sum_univ_three, Fintype.card_fin, Nat.cast_ofNat]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp [pairing]; norm_num)

/-- **`balanced_random_eq_indep` is not vacuous.** A uniformly random pairing of four units
satisfies its co-membership hypothesis, for any [baselines](hyp:a) and [interference
matrix](hyp:B), with one of the two clusters treated, against two of the four units. -/
theorem balanced_random_eq_indep_witness (a : Fin 4 → ℝ) (B : Fin 4 → Fin 4 → ℝ) :
    unif3.E (fun ω => (balancedDesign (C := Fin 2) 1 (by simp)).E
        (tauHat ((1 : ℕ) / (Fintype.card (Fin 2) : ℝ)) (pairing ω) (linB a B)))
      = (balancedDesign (C := Fin 4) 2 (by simp)).E
          (tauHat ((2 : ℕ) / (Fintype.card (Fin 4) : ℝ)) id (linB a B)) :=
  balanced_random_eq_indep unif3 pairing a B 1 (by simp) (by norm_num) (by simp) 2 (by simp)
    (by norm_num) (by simp) pr_pairing

/-- The [clustering `{0,1}`, `{2,3}`](goal). -/
def halves : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- **`abs_bias_dim_balanced_le_iff` is not vacuous** (four units, equal clusters of size two,
one of two clusters treated, against two of four units), for any [baselines](hyp:a) and
[interference matrix](hyp:B). -/
theorem abs_bias_dim_balanced_le_iff_witness (a : Fin 4 → ℝ) (B : Fin 4 → Fin 4 → ℝ) :
    |condE (balancedDesign (C := Fin 2) 1 (by simp)) (BothArms halves) (dim halves (linB a B))
        - gate (linB a B)|
      ≤ |condE (balancedDesign (C := Fin 4) 2 (by simp)) (BothArms id) (dim id (linB a B))
          - gate (linB a B)|
      ↔ (Fintype.card (Fin 2) : ℝ) / ((Fintype.card (Fin 2) : ℝ) - 1) * |cutMass B halves|
          ≤ (Fintype.card (Fin 4) : ℝ) / ((Fintype.card (Fin 4) : ℝ) - 1) * |cutMass B id| :=
  abs_bias_dim_balanced_le_iff halves a B 2 1 (by decide) (by norm_num) (by simp) (by norm_num)
    (by simp) 2 (by simp) (by norm_num) (by simp)

end ExperimentLib.Witness.BiasReduction
