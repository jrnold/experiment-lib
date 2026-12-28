/-
Vacuity check (`DecayingInterference.lean`): the hypotheses hold in concrete models, and the
neighbor-only worst case is strictly larger than `φ · b_n`.

* `decay_sorted_witness`: three units on a line, each its own cluster, `g` a step at one.
* `ballDecay_witness`: Leung's form with `ψ r = (max r 1)⁻³` on the same line.
* `oneHop_star_value`, `oneHop_star_bn`: a star whose center has four leaves, one of them in
  another cluster, at `p = 1/2` and `φ = 1`. The worst case is `2/5` and `b_n` is `1/4`.
-/
module

public import ExperimentLib.Results.DecayingInterference
@[expose] public section

open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Witness.DecayingInterference

/-- Distance on a line of three units. -/
noncomputable def lineDist (i j : Fin 3) : ℝ := |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|

/-- A step that is one up to distance one and zero beyond. -/
noncomputable def step (s : ℝ) : ℝ := if s ≤ 1 then 1 else 0

lemma step_nonneg (s : ℝ) : 0 ≤ step s := by unfold step; split_ifs <;> norm_num

lemma step_antitone : Antitone step := fun s t h => by
  unfold step
  split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; linarith)

/-- Every hypothesis of `isGreatest_abs_bias_decay_sorted` holds for some ordering. -/
theorem decay_sorted_witness :
    ∃ (m : Fin 3 → ℕ) (e : ∀ i, Fin (m i) ≃ {c : Fin 3 // c ≠ id i}),
      (∀ i, Monotone fun k => clusterDist lineDist (id : Fin 3 → Fin 3) i (e i k)) ∧
      IsGreatest {x | ∃ μ : Fin 3 → (Fin 3 → Bool) → ℝ, DecayClass lineDist step μ ∧
          x = |(design (C := Fin 3) (1 / 2) (by norm_num) (by norm_num)).E
            (tauHat (1 / 2) id μ) - gate μ|}
        ((1 / (Fintype.card (Fin 3) : ℝ)) * ∑ i, ∑ k : Fin (m i),
          step (clusterDist lineDist (id : Fin 3 → Fin 3) i (e i k)) *
            ((1 - 1 / 2) * (1 / 2) ^ (k : ℕ) + 1 / 2 * (1 - 1 / 2) ^ (k : ℕ))) := by
  choose e he using fun i : Fin 3 => exists_sorted_clusters lineDist (id : Fin 3 → Fin 3) i
  exact ⟨_, e, he, isGreatest_abs_bias_decay_sorted lineDist step id (1 / 2) (by norm_num)
    (by norm_num) Function.surjective_id step_nonneg step_antitone _ e he⟩

/-- The polynomial decay `(max r 1)⁻³`, which equals `min(r⁻³, 1)` for `r > 0`. -/
noncomputable def cubicDecay (r : ℝ) : ℝ := (max r 1 ^ 3)⁻¹

lemma cubicDecay_continuous : Continuous cubicDecay := by
  unfold cubicDecay
  refine ((continuous_id.max continuous_const).pow 3).inv₀ fun r => ?_
  have : (0 : ℝ) < max r 1 := lt_max_of_lt_right one_pos
  exact (pow_pos this 3).ne'

lemma cubicDecay_antitone : Antitone cubicDecay := fun r s h => by
  unfold cubicDecay
  have : (0 : ℝ) < max r 1 := lt_max_of_lt_right one_pos
  exact inv_anti₀ (pow_pos this 3) (pow_le_pow_left₀ this.le (max_le_max_right 1 h) 3)

/-- Every hypothesis of `decayClass_iff_ballDecayClass` holds for a polynomial decay. -/
theorem ballDecay_witness (μ : Fin 3 → (Fin 3 → Bool) → ℝ) :
    DecayClass lineDist cubicDecay μ ↔ BallDecayClass lineDist cubicDecay μ := by
  refine decayClass_iff_ballDecayClass lineDist cubicDecay μ (fun i => by simp [lineDist])
    (fun i j h => ?_) cubicDecay_continuous cubicDecay_antitone
  unfold lineDist
  refine abs_pos.mpr (sub_ne_zero.mpr fun e => h (Fin.ext ?_))
  exact_mod_cast e.symm

/-- A star: unit `0` is linked to units `1` to `4`. -/
def star : Graph (Fin 5) where
  N i := if i = 0 then {1, 2, 3, 4} else {0}
  symm := by decide
  irrefl := by decide

/-- Leaf `4` is in its own cluster; the other units share one. -/
def starClus (i : Fin 5) : Bool := decide (i = 4)

theorem oneHop_star_value :
    (1 / (Fintype.card (Fin 5) : ℝ)) * ∑ i, (1 : ℝ) *
      (2 - (1 / 2) ^ (otherClusters star starClus i).card
        - (1 - 1 / 2) ^ (otherClusters star starClus i).card) = 2 / 5 := by
  have h : ∀ i, (otherClusters star starClus i).card = if i = 0 ∨ i = 4 then 1 else 0 := by
    decide
  simp only [h, Fin.sum_univ_five, Fintype.card_fin]
  norm_num [Fin.ext_iff]

theorem oneHop_star_bn : star.bn starClus = 1 / 4 := by
  have hc : ∀ i, star.cut starClus i = if i = 0 ∨ i = 4 then 1 else 0 := by decide
  have hd : ∀ i, (star.N i).card = if i = 0 then 4 else 1 := by decide
  unfold Graph.bn Graph.degC
  simp only [hc, hd, Fin.sum_univ_five, Fintype.card_fin]
  norm_num [Fin.ext_iff]

/-- The neighbor-only worst case can strictly exceed `φ · b_n`. -/
theorem oneHop_star_gt_bn :
    ∃ x, IsGreatest {x | ∃ μ : Fin 5 → (Fin 5 → Bool) → ℝ, OneHopClass star 1 μ ∧
        x = |(design (C := Bool) (1 / 2) (by norm_num) (by norm_num)).E
          (tauHat (1 / 2) starClus μ) - gate μ|} x ∧ 1 * star.bn starClus < x := by
  refine ⟨2 / 5, ?_, by rw [oneHop_star_bn]; norm_num⟩
  have h := isGreatest_abs_bias_oneHop star starClus (1 / 2) (by norm_num) (by norm_num) 1
    (by norm_num)
  rwa [oneHop_star_value] at h

end ExperimentLib.Witness.DecayingInterference
