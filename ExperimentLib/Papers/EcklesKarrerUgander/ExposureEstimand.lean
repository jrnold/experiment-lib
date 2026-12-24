/-
The estimands of Eckles, Karrer & Ugander (§2.4) and the difference in sample means (§2.4.3).

`tauExposure D clus μ G` is the paper's `τ^d_g(1, 0)`: the difference of the average conditional
means `E^d[Y_i ∣ g_i(Z) = g_i(z)]` at the two global treatments. With the own-treatment exposure
`ownArm` it is `τ^d_ITR(1, 0)`.

* `E_tauHat_eq_tauITR`: the Horvitz–Thompson estimator with the design's own treatment
  probability is unbiased for `τ^d_ITR`, for any outcomes and any design that treats every unit
  with probability `p`. So the bias theorems for `E[τ̂_HT]` are about the paper's estimand.
* `dim_unbiased_counterexample_indep`, `dim_unbiased_counterexample_cluster`: §2.4.3 says the
  difference in sample means is unbiased for `τ^d_ITR` under independent or graph clustered
  assignment. It is not, because the arm sizes are random.
* `condE_dim_eq_tauITR_balanced`, `abs_condE_dim_sub_tauITR_le`, `tendsto_condE_dim_sub_tauITR`:
  it is unbiased when the arm sizes are fixed, and under Bernoulli cluster randomization the gap
  is bounded by `gapBound` and vanishes as `∑ₖ nₖ²/n² → 0`.

See `docs/notes/eku-holtz-proof-check.md`.
-/
module

public import ExperimentLib.Papers.EcklesKarrerUgander.HajekGap
public import ExperimentLib.Results.DiffInMeans

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (condE condE_eq_of_on)

namespace ExperimentLib
namespace EcklesKarrerUgander

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- Eckles et al.'s [mean outcome `μ^d_g(z)`](goal) at the global treatment `z = (b, …, b)`: the
average over units of `E^d[Y_i ∣ G i b]`, where [`G i b`](hyp:G) is the event
`g_i(Z) = g_i(b, …, b)` that unit `i` is in the effective treatment `b`, under [a
design](hyp:D) on [clusters](hyp:clus) with [potential outcomes](hyp:μ). -/
noncomputable def muExposure (D : FiniteDesign (C → Bool)) (clus : U → C)
    (μ : U → (U → Bool) → ℝ) (G : U → Bool → (C → Bool) → Prop)
    [∀ i b, DecidablePred (G i b)] (b : Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, condE D (G i b) fun z => μ i (lift clus z)

/-- Eckles et al.'s [estimand `τ^d_g(1, 0) = μ^d_g(1) − μ^d_g(0)`](goal) for [the effective
treatments `G`](hyp:G). -/
noncomputable def tauExposure (D : FiniteDesign (C → Bool)) (clus : U → C)
    (μ : U → (U → Bool) → ℝ) (G : U → Bool → (C → Bool) → Prop)
    [∀ i b, DecidablePred (G i b)] : ℝ :=
  muExposure D clus μ G true - muExposure D clus μ G false

/-- The [individualistic treatment response (ITR) exposure](goal): unit `i`'s own assignment,
that of [its cluster](hyp:clus), is `b`. -/
def ownArm (clus : U → C) (i : U) (b : Bool) (z : C → Bool) : Prop := z (clus i) = b

instance (clus : U → C) (i : U) (b : Bool) : DecidablePred (ownArm clus i b) := fun _ => by
  unfold ownArm; infer_instance

/-! ### Horvitz–Thompson is unbiased for the ITR estimand -/

omit [DecidableEq U] in
/-- **Horvitz–Thompson is unbiased for `τ^d_ITR`.** For [any design that treats every unit with
probability `p`](hyp:hD), and any potential outcomes, [`E^d[τ̂_HT] = τ^d_ITR(1, 0)`](goal). (At
`p = 0` or `p = 1` both sides use `x/0 = 0` for the arm that is never observed.) -/
theorem E_tauHat_eq_tauITR (D : FiniteDesign (C → Bool)) (clus : U → C)
    (μ : U → (U → Bool) → ℝ) (p : ℝ)
    (hD : ∀ i, D.E (unitTreatInd clus i) = p) :
    D.E (tauHat p clus μ) = tauExposure D clus μ (ownArm clus) := by
  have ht : ∀ i z, FiniteDesign.ind (ownArm clus i true) z = unitTreatInd clus i z := by
    intro i z
    by_cases h : z (clus i) = true <;> simp [FiniteDesign.ind, ownArm, unitTreatInd, treatInd, h]
  have hc : ∀ i z, FiniteDesign.ind (ownArm clus i false) z = 1 - unitTreatInd clus i z := by
    intro i z
    by_cases h : z (clus i) = true <;> simp [FiniteDesign.ind, ownArm, unitTreatInd, treatInd, h]
  unfold tauHat tauExposure muExposure
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hPt : D.Pr (ownArm clus i true) = p := by
    rw [FiniteDesign.Pr, D.E_congr (ht i), hD i]
  have hPc : D.Pr (ownArm clus i false) = 1 - p := by
    rw [FiniteDesign.Pr, D.E_congr (hc i), FiniteDesign.E_sub, FiniteDesign.E_const, hD i]
  rw [condE, condE, hPt, hPc, div_eq_inv_mul, div_eq_inv_mul, ← FiniteDesign.E_const_mul,
    ← FiniteDesign.E_const_mul, ← FiniteDesign.E_sub]
  refine D.E_congr fun z => ?_
  rw [ht, hc]
  ring

omit [DecidableEq U] in
/-- Under [Bernoulli(`p`) cluster randomization](hyp:hp0,hp1), independent assignment included,
[`E[τ̂_HT] = τ^d_ITR(1, 0)`](goal) for any potential outcomes. -/
theorem E_tauHat_eq_tauITR_bernoulli (clus : U → C) (μ : U → (U → Bool) → ℝ) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (design (C := C) p hp0.le hp1.le).E (tauHat p clus μ)
      = tauExposure (design (C := C) p hp0.le hp1.le) clus μ (ownArm clus) :=
  E_tauHat_eq_tauITR _ clus μ p (E_unitTreatInd_design clus p hp0 hp1)

omit [DecidableEq U] in
/-- Under balanced cluster randomization with [`n₁` of the `K` clusters treated](hyp:hn),
[`E[τ̂_HT] = τ^d_ITR(1, 0)`](goal) at `p = n₁/K`, for any potential outcomes. -/
theorem E_tauHat_eq_tauITR_balanced (clus : U → C) (μ : U → (U → Bool) → ℝ) (n₁ : ℕ)
    (hn : n₁ ≤ Fintype.card C) :
    (balancedDesign (C := C) n₁ hn).E (tauHat ((n₁ : ℝ) / Fintype.card C) clus μ)
      = tauExposure (balancedDesign (C := C) n₁ hn) clus μ (ownArm clus) :=
  E_tauHat_eq_tauITR _ clus μ _ (E_unitTreatInd_balanced clus n₁ hn)

/-! ### The difference in sample means is biased for the ITR estimand -/

/-- **§2.4.3 fails under independent assignment.** Two units with `Y₁ = Z₂` and `Y₂ = Z₁`, each
treated independently with [probability `p` strictly between zero and one](hyp:hp0,hp1):
[`τ^ind_ITR(1, 0) = 0`, but whenever both arms are nonempty the difference in sample means is
`−1`](goal), so its expectation given nonempty arms is `−1`. -/
theorem dim_unbiased_counterexample_indep (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    let D := design (C := Fin 2) p hp0.le hp1.le
    let μ : Fin 2 → (Fin 2 → Bool) → ℝ := linB 0 ![![0, 1], ![1, 0]]
    tauExposure D id μ (ownArm id) = 0 ∧
      (∀ z, BothArms id z → dim id μ z = -1) ∧ condE D (BothArms id) (dim id μ) = -1 := by
  intro D μ
  have hdim : ∀ z, BothArms id z → dim id μ z = -1 := by
    intro z hz
    have hz' := hz
    rw [dim, ite_eq_left hz]
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hz'
    fin_cases i <;> fin_cases j <;> simp at hi hj <;>
      first
      | exact absurd (hi.symm.trans hj) (by decide)
      | (simp [treatedMean, controlMean, unitTreatInd, treatInd, lift, μ, linB,
          Fin.sum_univ_two, hi, hj, -Finset.sum_boole]
         norm_num)
  refine ⟨?_, hdim, condE_eq_of_on D _ _ _ hdim ?_⟩
  · rw [← E_tauHat_eq_tauITR_bernoulli id μ p hp0 hp1, E_tauHat_linB id 0 _ p hp0 hp1]
    simp [Fin.sum_univ_two]
  · have hle : D.p ![true, false] * 1 ≤ D.Pr (BothArms (id : Fin 2 → Fin 2)) := by
      have hmem : BothArms (id : Fin 2 → Fin 2) ![true, false] := ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
      have h := Finset.single_le_sum (f := fun z => D.p z * FiniteDesign.ind (BothArms id) z)
        (fun z _ => mul_nonneg (D.p_nonneg z) (FiniteDesign.ind_nonneg _ z))
        (Finset.mem_univ (![true, false] : Fin 2 → Bool))
      simpa [FiniteDesign.ind, hmem, FiniteDesign.Pr, FiniteDesign.E] using h
    have hpos : 0 < D.p ![true, false] := by
      simp only [D, design, clusterDesign, bernoulliDesign, prodDesign_p, Fin.prod_univ_two]
      simpa [coinDesign] using mul_pos hp0 (sub_pos.mpr hp1)
    linarith

/-- The clusters `{1}` and `{2, 3}` of three units. -/
def splitClus : Fin 3 → Fin 2 := ![0, 1, 1]

/-- **§2.4.3 fails under graph clustered assignment, even with no interference.** Three units in
the clusters `{1}`, `{2, 3}`, with `Y₁ = Z₁` and the other outcomes zero, at `p = 1/2`:
[`τ^gcr_ITR(1, 0) = 1/3`, but the difference in sample means has expectation `1/2` given nonempty
arms](goal). -/
theorem dim_unbiased_counterexample_cluster :
    let D := design (C := Fin 2) (1 / 2) (by norm_num) (by norm_num)
    let μ : Fin 3 → (Fin 3 → Bool) → ℝ := linB 0 ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
    tauExposure D splitClus μ (ownArm splitClus) = 1 / 3 ∧
      condE D (BothArms splitClus) (dim splitClus μ) = 1 / 2 := by
  intro D μ
  constructor
  · rw [← E_tauHat_eq_tauITR_bernoulli splitClus μ (1 / 2) (by norm_num) (by norm_num),
      E_tauHat_linB splitClus 0 _ (1 / 2) (by norm_num) (by norm_num)]
    simp [Fin.sum_univ_three, splitClus]
  · rw [condE_dim]
    have hE : D.E (dim splitClus μ) = 1 / 4 := by
      simp only [D, FiniteDesign.E, design, clusterDesign, bernoulliDesign, prodDesign_p]
      rw [sum_fun_fin_succ, sum_fun_fin_succ, sum_fun_fin_zero]
      simp [Fin.prod_univ_two, coinDesign, dim, BothArms, treatedMean, controlMean, unitTreatInd,
        treatInd, lift, μ, linB, Fin.sum_univ_three, Fin.exists_fin_succ, splitClus,
        -Finset.sum_boole]
      norm_num
    have hP : D.Pr (BothArms splitClus) = 1 / 2 := by
      simp only [D, FiniteDesign.Pr, FiniteDesign.E, design, clusterDesign, bernoulliDesign,
        prodDesign_p]
      rw [sum_fun_fin_succ, sum_fun_fin_succ, sum_fun_fin_zero]
      simp [Fin.prod_univ_two, coinDesign, FiniteDesign.ind, BothArms, Fin.exists_fin_succ,
        splitClus]
      norm_num
    rw [hE, hP]
    norm_num

/-! ### When the difference in sample means is unbiased, exactly or in the limit -/

omit [DecidableEq U] in
/-- **Fixed arm sizes.** With [every cluster of the same positive size](hyp:hsize,hm) and
[exactly `0 < n₁ < K` clusters treated](hyp:h0,h1), [the difference in sample means is unbiased
for `τ^d_ITR(1, 0)`](goal), for any potential outcomes. -/
theorem condE_dim_eq_tauITR_balanced (clus : U → C) (μ : U → (U → Bool) → ℝ) (m n₁ : ℕ)
    (hsize : ∀ c, (univ.filter fun i => clus i = c).card = m) (hm : 0 < m)
    (hn : n₁ ≤ Fintype.card C) (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C) :
    condE (balancedDesign (C := C) n₁ hn) (BothArms clus) (dim clus μ)
      = tauExposure (balancedDesign (C := C) n₁ hn) clus μ (ownArm clus) := by
  rw [condE_dim_balanced clus μ m n₁ hsize hm hn h0 h1,
    E_tauHat_eq_tauITR_balanced clus μ n₁ hn]

omit [DecidableEq U] in
/-- **The bias under Bernoulli cluster randomization.** For [outcomes bounded by `Y`](hyp:hY), [a
nonempty population](hyp:hU) and [`q = (1 − p)^{K'} + p^{K'} < 1`](hyp:hq), `K'` the number of
nonempty clusters, [the bias of the difference in sample means for `τ^d_ITR(1, 0)` is at most
`gapBound p Y H K'`](goal), with `H = ∑ₖ nₖ²/n²`. -/
theorem abs_condE_dim_sub_tauITR_le (clus : U → C) (μ : U → (U → Bool) → ℝ) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ i d, |μ i d| ≤ Y)
    (hU : 0 < Fintype.card U)
    (hq : (1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card < 1) :
    |condE (design (C := C) p hp0.le hp1.le) (BothArms clus) (dim clus μ)
        - tauExposure (design (C := C) p hp0.le hp1.le) clus μ (ownArm clus)|
      ≤ gapBound p Y (shareH clus) (univ.image clus).card := by
  rw [← E_tauHat_eq_tauITR_bernoulli clus μ p hp0 hp1]
  exact abs_dim_sub_ht_le clus μ p hp0 hp1 Y hY0 hY hU hq

/-- **The bias vanishes when no cluster dominates.** Along [a sequence of Bernoulli(`p`)
cluster-randomized experiments](hyp:clus) with [nonempty populations](hyp:hU), [outcomes bounded
by a common `Y`](hyp:hY) and [`H = ∑ₖ nₖ²/n² → 0`](hyp:hH), [the bias of the difference in
sample means for `τ^d_ITR(1, 0)` tends to zero](goal). -/
theorem tendsto_condE_dim_sub_tauITR {U C : ℕ → Type*} [∀ k, Fintype (U k)]
    [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (clus : ∀ k, U k → C k) (μ : ∀ k, U k → (U k → Bool) → ℝ) (Y : ℝ)
    (hY : ∀ k i d, |μ k i d| ≤ Y) (hU : ∀ k, 0 < Fintype.card (U k))
    (hH : Tendsto (fun k => shareH (clus k)) atTop (𝓝 0)) :
    Tendsto (fun k => condE (design (C := C k) p hp0.le hp1.le) (BothArms (clus k))
        (dim (clus k) (μ k))
      - tauExposure (design (C := C k) p hp0.le hp1.le) (clus k) (μ k) (ownArm (clus k)))
      atTop (𝓝 0) := by
  refine (tendsto_dim_sub_ht p hp0 hp1 clus μ Y hY hU hH).congr fun k => ?_
  rw [dimHtGap, E_tauHat_eq_tauITR_bernoulli (clus k) (μ k) p hp0 hp1]

/-- **The hypotheses of `tendsto_condE_dim_sub_tauITR` are satisfiable:** [independent
assignment](hyp:hp0,hp1) of `k + 1` units with [any outcomes bounded by `Y`](hyp:hY), with any
interference. [The bias tends to zero](goal). -/
theorem tendsto_condE_dim_sub_tauITR_singletons (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (μ : ∀ k, Fin (k + 1) → (Fin (k + 1) → Bool) → ℝ) (Y : ℝ) (hY : ∀ k i d, |μ k i d| ≤ Y) :
    Tendsto (fun k => condE (design (C := Fin (k + 1)) p hp0.le hp1.le) (BothArms id)
        (dim id (μ k))
      - tauExposure (design (C := Fin (k + 1)) p hp0.le hp1.le) id (μ k) (ownArm id))
      atTop (𝓝 0) :=
  tendsto_condE_dim_sub_tauITR (U := fun k => Fin (k + 1)) (C := fun k => Fin (k + 1)) p hp0 hp1
    (fun _ => id) μ Y hY (fun k => by simp)
    (by simpa only [shareH_singletons] using tendsto_one_div_add_atTop_nhds_zero_nat)

end EcklesKarrerUgander
end ExperimentLib
