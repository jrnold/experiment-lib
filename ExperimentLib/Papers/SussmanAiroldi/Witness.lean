/-
Vacuity sweep (M20): the hypotheses of Theorem 6.2 (`sania_isMIV`) have a model. See
`docs/notes/vacuity-sweep.md`.

Theorem 6.2 assumes a prior on SANIA parameters that is uncorrelated across units (`hunc`) and has
positive cell second moments (`hσ`), and that every unit is treated and in control at a common
treated degree with positive probability (`hex`). The zero prior satisfies `hunc` but not `hσ`,
so the two are checked together here.

The model has `n ≥ 1` units with no interference edges (`InNbhd.empty`, every treated degree is
`0`) and fair coins (`design (C := Fin n) (1/2)`). The prior is the fair-coin law over sign
vectors `s`, with baselines `αₛ(i) = ±1/√n` (Rademacher, `radX`) and `β = Γ = 0`: distinct
units' baselines are uncorrelated, each has second moment `1/n > 0`, and each cell
`(zᵢ = t, dᵢ = 0)` has probability `1/2`.
-/
module

public import ExperimentLib.Papers.SussmanAiroldi.SussmanAiroldiSANIA
public import ExperimentLib.Core.Probability.Witness
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Witness.Deps (fair radX E_radX radX_sq cov_radX pr_coord)

namespace ExperimentLib.Witness.SussmanAiroldi

/-- The prior's [baselines](goal): `αₛ(i) = radX n i s`. -/
noncomputable abbrev αw (n : ℕ) : (Fin n → Bool) → Fin n → ℝ := fun s i => radX n i s

lemma tdeg_empty (n : ℕ) (z : Fin n → Bool) (i : Fin n) :
    (InNbhd.empty : InNbhd (Fin n)).tdeg z i = 0 := by
  simp [InNbhd.tdeg, InNbhd.empty]

lemma draw_eq (n : ℕ) (s : Fin n → Bool) (i : Fin n) (z : Fin n → Bool) :
    saniaDraw InNbhd.empty (αw n) (fun _ _ => 0) (fun _ _ _ => 0) s i z = radX n i s := by
  simp [saniaDraw, saniaOut]

lemma hunc_w (n : ℕ) (z : Fin n → Bool) (i j : Fin n) (hij : i ≠ j) :
    ∑ s, (fair n).p s * saniaDraw InNbhd.empty (αw n) (fun _ _ => 0) (fun _ _ _ => 0) s i z
      * saniaDraw InNbhd.empty (αw n) (fun _ _ => 0) (fun _ _ _ => 0) s j z = 0 := by
  simp only [draw_eq]
  have hc := cov_radX n i j
  rw [if_neg hij, FiniteDesign.Cov_eq, E_radX, E_radX, mul_zero, sub_zero] at hc
  rw [← hc]
  unfold FiniteDesign.E
  exact Finset.sum_congr rfl fun s _ => by ring

lemma hσ_w (n : ℕ) (hn : 1 ≤ n) (i : Fin n) (t : Bool) (d : ℕ) :
    0 < cellVar (fair n).p (αw n) (fun _ _ => 0) (fun _ _ _ => 0) i t d := by
  have e : cellVar (fair n).p (αw n) (fun _ _ => 0) (fun _ _ _ => 0) i t d
      = (fair n).E (fun s => radX n i s ^ 2) := by
    unfold cellVar FiniteDesign.E
    exact Finset.sum_congr rfl fun s _ => by simp
  rw [e, (fair n).E_congr (Y := fun _ => (1 : ℝ) / n) (radX_sq n i), FiniteDesign.E_const]
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

lemma hex_w (n : ℕ) (i : Fin n) :
    ∃ d, 0 < cellPr InNbhd.empty (fair n) id i true d
      ∧ 0 < cellPr InNbhd.empty (fair n) id i false d := by
  refine ⟨0, ?_, ?_⟩ <;>
  · have e : ∀ t, cellPr InNbhd.empty (fair n) id i t 0 = (fair n).Pr (fun z => z i = t) := by
      intro t
      unfold cellPr prop FiniteDesign.Pr
      refine (fair n).E_congr fun z => ?_
      unfold FiniteDesign.ind expo degExpo
      simp [tdeg_empty]
    rw [e, pr_coord]
    norm_num

/-- **`sania_isMIV` is not vacuous.** Its hypotheses hold on `n ≥ 1` units with no interference
edges, fair coins, and the Rademacher-baseline prior. -/
theorem sania_isMIV_witness (n : ℕ) (hn : 1 ≤ n) :
    IsLUE (fair n) id (SANIA InNbhd.empty) dirEffect
        (mivSania InNbhd.empty (fair n) id (fair n).p (αw n) (fun _ _ => 0) (fun _ _ _ => 0)) ∧
      ∀ w, IsLUE (fair n) id (SANIA InNbhd.empty) dirEffect w →
        ivar (fair n) id (fair n).p
            (saniaDraw InNbhd.empty (αw n) (fun _ _ => 0) (fun _ _ _ => 0)) dirEffect
            (mivSania InNbhd.empty (fair n) id (fair n).p (αw n) (fun _ _ => 0)
              (fun _ _ _ => 0))
          ≤ ivar (fair n) id (fair n).p
            (saniaDraw InNbhd.empty (αw n) (fun _ _ => 0) (fun _ _ _ => 0)) dirEffect w :=
  sania_isMIV (g := InNbhd.empty) (D := fair n) (a := id) (q := (fair n).p) (αs := αw n)
    (βs := fun _ _ => 0) (Γs := fun _ _ _ => 0)
    (fair n).p_nonneg (fun _ _ => rfl) (hunc_w n) (hσ_w n hn) (hex_w n)

end ExperimentLib.Witness.SussmanAiroldi
