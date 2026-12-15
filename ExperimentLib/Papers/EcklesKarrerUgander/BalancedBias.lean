/-
M12b: balanced cluster randomization (Eckles, Karrer & Ugander 2017, appendix "Bias
reduction from design: balanced linear case").

Exactly `n₁` of the `K` clusters are treated (complete randomization of clusters). For a
fixed clustering the Horvitz–Thompson expectation is EKU's formula, with cross-cluster
pairs weighted `−1/(K−1)`, for every `n₁` (EKU take `n₁ = K/2`). That formula shows a
fixed clustering can *increase* bias, and averaging over a clustering drawn
independently of `B` gives exactly the bias of balanced independent assignment. EKU's
proof reaches the opposite conclusion only through a wrong co-membership probability.
See `docs/notes/eku-holtz-proof-check.md`.
-/
module

public import ExperimentLib.Papers.EcklesKarrerUgander.BiasReduction

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- **A fixed clustering can increase bias under the balanced design** (as EKU note).
On four units with spillovers only between the pairs {0,2} and {1,3}, clustering
{0,1},{2,3} and treating one of the two clusters gives absolute bias 2, while balanced
independent assignment (two of four units) gives 4/3. -/
theorem balanced_fixed_counterexample :
    let B : Fin 4 → Fin 4 → ℝ := ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]]
    let clus : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    (balancedDesign (C := Fin 2) 1 (by simp)).E
        (tauHat ((1 : ℕ) / (Fintype.card (Fin 2) : ℝ)) clus (linB 0 B)) - gate (linB 0 B) = -2 ∧
    (balancedDesign (C := Fin 4) 2 (by simp)).E
        (tauHat ((2 : ℕ) / (Fintype.card (Fin 4) : ℝ)) id (linB 0 B)) - gate (linB 0 B)
      = -4 / 3 := by
  intro B clus
  rw [bias_balanced clus 0 B 1 (by simp) (by norm_num) (by simp),
    bias_balanced id 0 B 2 (by simp) (by norm_num) (by simp)]
  simp only [cutMass, Fin.sum_univ_four, B, clus]
  simp [Fin.ext_iff]
  norm_num

/-- **A clustering that ignores `B` reduces no bias under the balanced design.** Let
[a random clustering](hyp:M,clusω) into `K` clusters put [every pair of distinct units
in the same cluster with probability `(N/K − 1)/(N − 1)`](hyp:hq), which is what a
uniformly random clustering into equal-size clusters does. Then its expected
Horvitz–Thompson estimate under balanced cluster randomization equals that of balanced
independent assignment ([any number](hyp:h0',h1') of treated units). EKU's appendix
uses `(N/K − 1)/N` instead and concludes that clustering reduces bias; with the correct
probability the reduction is exactly zero. -/
theorem balanced_random_eq_indep {Ω : Type*} [Fintype Ω] (M : FiniteDesign Ω)
    (clusω : Ω → U → C) (a : U → ℝ) (B : U → U → ℝ) (n₁ : ℕ) (hn : n₁ ≤ Fintype.card C)
    (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C)
    (n₁' : ℕ) (hn' : n₁' ≤ Fintype.card U) (h0' : 0 < n₁') (h1' : n₁' < Fintype.card U)
    (hq : ∀ i j, i ≠ j → M.Pr (fun ω => clusω ω i = clusω ω j)
      = ((Fintype.card U : ℝ) / Fintype.card C - 1) / ((Fintype.card U : ℝ) - 1)) :
    M.E (fun ω => (balancedDesign (C := C) n₁ hn).E
        (tauHat ((n₁ : ℝ) / Fintype.card C) (clusω ω) (linB a B)))
      = (balancedDesign (C := U) n₁' hn').E
          (tauHat ((n₁' : ℝ) / Fintype.card U) id (linB a B)) := by
  have hK2 : (2 : ℝ) ≤ (Fintype.card C : ℝ) := by
    exact_mod_cast (show 2 ≤ Fintype.card C by omega)
  have hN2 : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by
    exact_mod_cast (show 2 ≤ Fintype.card U by omega)
  have hK1 : (Fintype.card C : ℝ) - 1 ≠ 0 := by linarith
  have hK0 : (Fintype.card C : ℝ) ≠ 0 := by linarith
  have hN1 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  simp only [E_tauHat_balanced _ a B n₁ hn h0 h1, E_tauHat_balanced id a B n₁' hn' h0' h1']
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hq' := hq i j hij
    have hsplit : ∀ ω, (if clusω ω i = clusω ω j then B i j
          else -(B i j) / ((Fintype.card C : ℝ) - 1))
        = -(B i j) / ((Fintype.card C : ℝ) - 1)
          + (B i j * (Fintype.card C : ℝ) / ((Fintype.card C : ℝ) - 1))
            * FiniteDesign.ind (fun ω => clusω ω i = clusω ω j) ω :=
      fun ω => by
        simp only [FiniteDesign.ind]
        split_ifs
        · field_simp; ring
        · ring
    rw [M.E_congr hsplit, FiniteDesign.E_add, FiniteDesign.E_const, FiniteDesign.E_const_mul,
      FiniteDesign.E_ind, hq']
    simp only [id, hij, if_false]
    field_simp
    ring

end ExperimentLib
