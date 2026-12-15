/-
Vacuity sweep (M16): the hypotheses of `htEffect_consistent_of_bounded_dep` (a sequence of
experiments) and of `E_htCovEst_eq_iff` (positive off-diagonal cross probabilities) have a model.
See `docs/notes/vacuity-sweep.md`.

The model has `n` units with independent fair coins (`design (C := Fin n) (1/2)`), each unit's
exposure its own coin, and outcomes `yᵢ(d) = 1[d]`. Every exposure probability is `1/2`, distinct
units are exposed independently (`gᵢⱼ = 0` for `i ≠ j`), so `∑ᵢ ∑ⱼ gᵢⱼ ≤ n = o(n²)`, and every
off-diagonal cross probability is `1/4`.

* `htEffect_consistent_coinExp`: Proposition 6.1 along this sequence, with `d_k = true`,
  `d_l = false`, `c₁ = 1`, `c₂ = 2`.
* `E_htCovEst_eq_iff_witness`: the sharpened Proposition 5.4 for `n` coin units.
-/
module

public import ExperimentLib.Papers.AronowSamii.AronowSamii
public import ExperimentLib.Core.Probability.Witness
@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.ExposureMappingInterference
open ExperimentLib.Witness.Deps (fair pr_coord pr_pair)

namespace ExperimentLib.Witness.AronowSamii

/-- The [coin experiment](goal) on [`n` units](hyp:n): fair coins, each unit's exposure its own
coin, outcomes `yᵢ(d) = 1[d]`. -/
noncomputable abbrev coinExp (n : ℕ) : Experiment where
  Ω := Fin n → Bool
  ι := Fin n
  Θ := Fin n
  Δ := Bool
  D := fair n
  y _ d := if d then 1 else 0
  f z t := z t
  θ := id

lemma prop_fair (n : ℕ) (i : Fin n) (d : Bool) :
    prop (fair n) (fun z t => z t) id i d = 1 / 2 :=
  pr_coord n i d

lemma prop_coin (n : ℕ) (i : Fin n) (d : Bool) :
    prop (coinExp n).D (coinExp n).f (coinExp n).θ i d = 1 / 2 :=
  pr_coord n i d

lemma gAS_coin_off (n : ℕ) {i j : Fin n} (hij : i ≠ j) : gAS (coinExp n) i j = 0 := by
  unfold gAS
  rw [if_pos]
  intro a b
  exact pr_pair n hij a b

lemma gAS_le_one (E : Experiment) (i j : E.ι) : gAS E i j ≤ 1 := by
  unfold gAS; split_ifs <;> norm_num

lemma N_coin (n : ℕ) : (coinExp n).N = n := by
  unfold Experiment.N; exact Fintype.card_fin n

lemma sum_gAS_le (n : ℕ) : ∑ i, ∑ j, gAS (coinExp n) i j ≤ n := by
  calc ∑ i, ∑ j, gAS (coinExp n) i j = ∑ i : Fin n, gAS (coinExp n) i i :=
        Finset.sum_congr rfl fun i _ => Finset.sum_eq_single i
          (fun j _ hji => gAS_coin_off n (Ne.symm hji)) (fun h => absurd (Finset.mem_univ i) h)
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => gAS_le_one (coinExp n) i i
    _ = n := by simp

/-- Condition 4 for the coin experiments: `∑ᵢ ∑ⱼ gᵢⱼ / N² ≤ 1/n → 0`. -/
lemma hdep_coin : Tendsto (fun n => (∑ i, ∑ j, gAS (coinExp n) i j) / ((coinExp n).N : ℝ) ^ 2)
    atTop (𝓝 0) := by
  refine squeeze_zero (fun n => div_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => gAS_nonneg _ i j) (sq_nonneg _)) (fun n => ?_)
    tendsto_one_div_atTop_nhds_zero_nat
  rw [N_coin]
  refine (div_le_div_of_nonneg_right (sum_gAS_le n) (sq_nonneg _)).trans (le_of_eq ?_)
  rcases eq_or_ne (n : ℝ) 0 with h | h
  · simp [h]
  · field_simp

/-- **`htEffect_consistent_of_bounded_dep` is not vacuous.** Its hypotheses hold along the coin
experiments (`n` units, fair coins, `yᵢ(d) = 1[d]`), so the contrast estimator is consistent there.
-/
theorem htEffect_consistent_coinExp {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (coinExp n).D.Pr (fun z =>
        ε ≤ |htEffect (coinExp n).D (coinExp n).y (coinExp n).f (coinExp n).θ true false z
          - tauTrue (coinExp n).y true false|)) atTop (𝓝 0) :=
  htEffect_consistent_of_bounded_dep coinExp (fun _ => true) (fun _ => false)
    (fun n i => by rw [prop_coin]; norm_num) (fun n i => by rw [prop_coin]; norm_num)
    (c1 := 1) (c2 := 2) zero_le_one zero_le_two
    (fun n i d => by cases d <;> simp)
    (fun n i => by rw [prop_coin]; norm_num) (fun n i => by rw [prop_coin]; norm_num)
    (by simp only [N_coin]; exact tendsto_id) hdep_coin hε

/-- **`E_htCovEst_eq_iff` is not vacuous.** For `n` coin units and any outcomes `y`, its
hypotheses (`d_k ≠ d_l`, positive exposure probabilities, positive off-diagonal cross
probabilities) hold with `d_k = true`, `d_l = false`. -/
theorem E_htCovEst_eq_iff_witness (n : ℕ) (y : Fin n → Bool → ℝ) :
    (fair n).E (htCovEst (fair n) y (fun z t => z t) id true false)
        = (fair n).Cov (htTotal (fair n) y (fun z t => z t) id true)
          (htTotal (fair n) y (fun z t => z t) id false)
      ↔ ∀ i, y i true = y i false :=
  E_htCovEst_eq_iff (fair n) y (fun z t => z t) id true false (by decide)
    (fun i => by rw [prop_fair]; norm_num) (fun i => by rw [prop_fair]; norm_num)
    (fun i j hij => by
      have e : propPairCross (fair n) (fun z t => z t) id i j true false
          = (fair n).Pr (fun z => z i = true ∧ z j = false) := by
        unfold propPairCross FiniteDesign.Pr
        refine (fair n).E_congr fun z => ?_
        unfold expoInd FiniteDesign.ind expo
        by_cases h1 : z i = true <;> by_cases h2 : z j = false <;> simp [h1, h2]
      rw [e, pr_pair n hij, pr_coord, pr_coord]
      norm_num)

end ExperimentLib.Witness.AronowSamii

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Witness.AronowSamii

@[deprecated (since := "2026-12-13")]
alias aronow_samii_prop_6_1_witness := htEffect_consistent_coinExp
@[deprecated (since := "2026-12-13")] alias pr_coord := ExperimentLib.Witness.Deps.pr_coord
@[deprecated (since := "2026-12-13")] alias pr_pair := ExperimentLib.Witness.Deps.pr_pair

end ExperimentLib.Witness.AronowSamii
