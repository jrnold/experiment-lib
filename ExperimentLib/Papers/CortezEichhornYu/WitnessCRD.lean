/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4): witnesses for the CRD variance results, Lemma
`crazy_bound` and the realized-count estimator.

* `crazy`: `k = 4`, `n = 6`, `a = 1`, `b = 2`; the ratio is `3/4` and the bound `1/2`.
* `κ3`: three units with counts `(0, 1, 2)`. The cross-stage moment
  `E[z^1_0 z^2_1] = 1/6` and covariance `−1/18` (`cross_moment`, `cross_cov`); the bound gives
  `1/3`.
* `M1`: two units, `Y_0(z) = z_0`, `Y_1(z) = 0` (degree 1, `N i = {i}`), under the CRD counts
  `(0, 1)` of `Witness`. Corollary 1 (CRD) gives the exact variance `1/4` (`linear_crd_exact`), and
  Theorem 2 gives `Var ≤ 64` (`variance_crd`), plus the paper's form with Gaussian noise. With
  `T = 1` and one nonzero unit, only same-stage covariances occur.
* `M3`: three units, `Y_0 = z_0`, `Y_1 = z_1`, `Y_2 = 0`, under `κ3` (`T = 2`). The variance
  (exactly `2/9`) has cross-stage covariances between different units, and Theorem 2 gives
  `Var ≤ 1944` (`variance_crd_two_stage`).
* `E_estHat'`, `bias_tight`: under `Witness.P` (`p = (0, 1/2)`, two units, TTE 1),
  `E[TTÊ_PI(k̂/n)] = 3/4`. The bias `−1/4` is nonzero, and the bound `|TTE| T (1 − Δ)^n = 1/4`
  is attained. With `T = 1` the union bound over ties is exact; for `T ≥ 2` the bound need not
  be attained.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.Witness
public import ExperimentLib.Papers.CortezEichhornYu.CRDLinear
public import ExperimentLib.Papers.CortezEichhornYu.RealizedCounts

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

namespace CortezEichhornYu

namespace WitnessCRD

/-- The ratio in Lemma `crazy_bound` at `k = 4`, `n = 6`, `a = 1`, `b = 2` is `3/4`. -/
theorem crazy_value : q (4 - 1) (6 - 1) 2 / q 4 6 2 = 3 / 4 := by
  norm_num [q, Nat.choose]

/-- Lemma `crazy_bound` at `k = 4`, `n = 6`, `a = 1`, `b = 2`: `|3/4 − 1| ≤ 1/2`. -/
theorem crazy : |q (4 - 1) (6 - 1) 2 / q 4 6 2 - 1| ≤ 1 / 2 :=
  (crazy_bound (k := 4) (n := 6) (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).trans_eq (by norm_num)

/-- The counts `k = (0, 1, 2)` for three units. -/
def κ3 : Counts 2 where
  k t := min t 2
  k_mono a b h := by simp only; omega

lemma κ3_le : κ3.k 2 ≤ Fintype.card (Fin 3) := by simp [κ3]

/-- **Cross-stage moment.** `E[z^1_0 z^2_1] = [1/3]^1 [(2 − 1)/(3 − 1)]^1 = 1/6`. -/
theorem cross_moment :
    (κ3.design (Fin 3) κ3_le).E (fun s => mono {0} (treat 1 s) * mono {1} (treat 2 s)) = 1 / 6 := by
  rw [κ3.E_mono_pair_q κ3_le (S := {0}) (S' := {1}) (by decide) (by norm_num) le_rfl]
  norm_num [q, κ3, Nat.choose]

/-- **Cross-stage covariance.** `Cov(z^1_0, z^2_1) = (1/3)(1/2 − 2/3) = −1/18`. -/
theorem cross_cov :
    (κ3.design (Fin 3) κ3_le).Cov (fun s => mono {0} (treat 1 s)) (fun s => mono {1} (treat 2 s))
      = -1 / 18 := by
  rw [κ3.cov_mono_pair κ3_le (S := {0}) (S' := {1}) (by decide) (by norm_num) le_rfl]
  norm_num [q, κ3, Nat.choose]

/-- **Covariance bound.** `|Cov(z^1_0, z^2_1)| ≤ 1 · 1/3 = 1/3`. -/
theorem cross_cov_le :
    |(κ3.design (Fin 3) κ3_le).Cov (fun s => mono {0} (treat 1 s))
        (fun s => mono {1} (treat 2 s))| ≤ 1 / 3 :=
  (κ3.abs_cov_mono_pair_le κ3_le (S := {0}) (S' := {1}) (by decide) (by norm_num) le_rfl).trans_eq
    (by norm_num)

/-- The model `Y_0(z) = z_0`, `Y_1(z) = 0` on two units. -/
def M1 : Model (Fin 2) where
  c i S := if i = 0 ∧ S = {0} then 1 else 0

lemma M1_degree : M1.HasDegree 1 := by
  intro i S h
  simp only [M1]
  split_ifs with hS
  · obtain ⟨_, rfl⟩ := hS; simp at h
  · rfl

lemma M1_supported : M1.Supported Witness.N := by
  intro i S h
  simp only [M1] at h
  split_ifs at h with hS
  · obtain ⟨rfl, rfl⟩ := hS; simp [Witness.N]
  · exact absurd rfl h

lemma M1_absSum_le : ∀ i, M1.absSum i ≤ 1 := by
  intro i
  fin_cases i <;> simp [Model.absSum, M1, apply_ite, Finset.sum_ite_eq']

lemma M1_direct0 : M1.direct 0 = 1 := by
  simp [Model.direct, M1]

lemma M1_direct1 : M1.direct 1 = 0 := by
  simp [Model.direct, M1]

lemma M1_influence_le : ∀ j, M1.influence j ≤ 1 := by
  intro j
  calc M1.influence j ≤ ∑ i, M1.absSum i := by
        unfold Model.influence Model.absSum
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun S _ => by
          split_ifs <;> simp
    _ = 1 := by
        have h0 : M1.absSum 0 = 1 := by
          simp [Model.absSum, M1, apply_ite, Finset.sum_ite_eq']
        have h1 : M1.absSum 1 = 0 := by
          simp [Model.absSum, M1]
        rw [Fin.sum_univ_two, h0, h1, add_zero]

lemma gap : ∀ t < 1, (Witness.κ.k t : ℝ) + 1 ≤ Witness.κ.k (t + 1) := by
  intro t ht
  obtain rfl : t = 0 := by omega
  simp [Witness.κ]

/-- **Corollary `cor:lin_bounds` (CRD), exact value.** Under CRD(0, 1) on two units,
`Var[TTÊ_PI] = (2 − 1)/(1 · 4 · 1) · (2 · 1 − 1) = 1/4`. -/
theorem linear_crd_exact :
    (Witness.κ.design (Fin 2) Witness.κ_le).Var (fun s => est M1
        (fun t => (Witness.κ.k t : ℝ) / Fintype.card (Fin 2)) 1 (fun t => treat t s)) = 1 / 4 := by
  rw [Counts.var_linear_crd_eq Witness.κ_le (by simp) (by simp [Witness.κ])
    (by simp [Witness.κ]) M1 M1_degree]
  simp only [Fin.sum_univ_two, M1_direct0, M1_direct1, Fintype.card_fin]
  norm_num [Witness.κ]

/-- **Corollary `cor:lin_bounds` (CRD), bound.** `Var ≤ (2 − 1)/((2 − 1) · 1) · 1² = 1`. -/
theorem linear_crd_le :
    (Witness.κ.design (Fin 2) Witness.κ_le).Var (fun s => est M1
        (fun t => (Witness.κ.k t : ℝ) / Fintype.card (Fin 2)) 1 (fun t => treat t s)) ≤ 1 :=
  (Counts.var_linear_crd_le Witness.κ_le (by simp) (by simp [Witness.κ]) (by simp [Witness.κ])
    M1 M1_degree M1_influence_le).trans_eq (by norm_num [Witness.κ])

/-- **Theorem `thm:ga_cr_var`, variance.** `Var ≤ 4 · 2² · 1 · (1/2 + 1/2) · 2² = 64`. -/
theorem variance_crd :
    (Witness.κ.design (Fin 2) Witness.κ_le).Var (fun s => est M1
        (fun t => (Witness.κ.k t : ℝ) / Fintype.card (Fin 2)) 1 (fun t => treat t s)) ≤ 64 :=
  (var_crd_le Witness.κ Witness.κ_le (Δ := 1) one_pos gap M1 M1_supported Witness.indeg
    Witness.outdeg M1_absSum_le M1_degree).trans_eq (by norm_num)

/-- The model `Y_0(z) = z_0`, `Y_1(z) = z_1`, `Y_2(z) = 0` on three units. If every unit had
`Y_i = z_i`, the estimator would be constant under CRD, since `Σ_i z^t_i = k_t`. -/
def M3 : Model (Fin 3) where
  c i S := if i ≠ 2 ∧ S = {i} then 1 else 0

/-- The network `N i = {i}` on three units. -/
def N3 : Fin 3 → Finset (Fin 3) := fun i => {i}

lemma M3_degree : M3.HasDegree 1 := by
  intro i S h
  simp only [M3]
  split_ifs with hS
  · obtain ⟨_, rfl⟩ := hS; simp at h
  · rfl

lemma M3_supported : M3.Supported N3 := by
  intro i S h
  simp only [M3] at h
  split_ifs at h with hS
  · obtain ⟨_, rfl⟩ := hS; exact le_rfl
  · exact absurd rfl h

lemma N3_indeg : ∀ i, (N3 i).card ≤ 1 := by intro i; simp [N3]

lemma N3_outdeg : ∀ j, (univ.filter fun i => j ∈ N3 i).card ≤ 1 := by decide

lemma M3_absSum_le : ∀ i, M3.absSum i ≤ 1 := by
  intro i
  fin_cases i <;> simp [Model.absSum, M3, apply_ite, Finset.sum_ite_eq']

lemma gap3 : ∀ t < 2, (κ3.k t : ℝ) + 1 ≤ κ3.k (t + 1) := by
  intro t ht
  interval_cases t <;> norm_num [κ3]

/-- **Theorem `thm:ga_cr_var`, variance, with two stages.** Under the counts `(0, 1, 2)` on three
units with `Y_0 = z_0`, `Y_1 = z_1`, `Y_2 = 0`, the weights are `(0, −3, 3)`, so the variance
(exactly `2/9`) contains the cross-stage covariance `Cov(z^1_0, z^2_1) = −1/18` (`cross_cov`),
which the bound controls through `abs_cov_mono_disjoint_le` with `t ≠ t'`.
`Var ≤ 4 · 3² · 1 · (1/3 + 1/3) · 3⁴ = 1944`. -/
theorem variance_crd_two_stage :
    (κ3.design (Fin 3) κ3_le).Var (fun s => est M3
        (fun t => (κ3.k t : ℝ) / Fintype.card (Fin 3)) 2 (fun t => treat t s)) ≤ 1944 :=
  (var_crd_le κ3 κ3_le (Δ := 1) one_pos gap3 M3 M3_supported N3_indeg N3_outdeg M3_absSum_le
    M3_degree).trans_eq (by norm_num)

/-- **Theorem `thm:ga_cr_var`, the paper's form, with standard Gaussian noise.**
`Var ≤ 4 · 2² · 1 · (1/2 + 1) · 2² + 4 · 2 · 1 · 2²/2 = 112`. -/
theorem variance_crd_paper :
    Var[fun p => estObs M1 (fun t => (Witness.κ.k t : ℝ) / Fintype.card (Fin 2)) 1
        (fun t => treat t p.1) (fun k => Witness.ν.ε k p.2);
        joint (Witness.κ.design (Fin 2) Witness.κ_le) Witness.ν] ≤ 112 := by
  refine (var_crd_obs_le_paper Witness.ν Witness.κ Witness.κ_le (Δ := 1) one_pos gap M1
    M1_supported Witness.indeg Witness.outdeg M1_absSum_le M1_degree le_rfl
    (by simp [Witness.κ])).trans_eq ?_
  rw [Witness.ν_σ2]
  norm_num [Witness.κ]

/-- **Corollary `cor:lin_bounds` (CRD) with standard Gaussian noise.** The bound is
`(2 − 1)/((2 − 1) · 1) · 1² + 2 · 1 · 2/1² = 5`. -/
theorem linear_crd_obs :
    Var[fun p => estObs M1 (fun t => (Witness.κ.k t : ℝ) / Fintype.card (Fin 2)) 1
        (fun t => treat t p.1) (fun k => Witness.ν.ε k p.2);
        joint (Witness.κ.design (Fin 2) Witness.κ_le) Witness.ν] ≤ 5 := by
  refine (Counts.var_linear_crd_obs_le Witness.κ_le Witness.ν (by simp) (by simp [Witness.κ])
    (by simp [Witness.κ]) M1 M1_degree M1_influence_le).trans_eq ?_
  rw [Witness.ν_σ2]
  norm_num [Witness.κ]

/-- **Theorem `thm:ga_varred`, bias, exact value.** Under `p = (0, 1/2)` on two units with TTE 1,
`E[TTÊ_PI(k̂/n)] = 1 · (1 − (1 − 1/2)²) = 3/4`. -/
theorem E_estHat' : (Witness.P.design (Fin 2)).E (estHat Witness.M 1) = 3 / 4 := by
  rw [E_estHat Witness.P Witness.M Witness.degree le_rfl, Witness.tte_eq, one_mul]
  have hpt : ∀ s : Fin 2 → Fin (1 + 2),
      (if Incr 1 (fun t => Counts.cnt t s) then (1 : ℝ) else 0)
        = 1 - (if Counts.cnt (0 + 1) s ≤ Counts.cnt 0 s then (1 : ℝ) else 0) := by
    intro s
    have : Incr 1 (fun t => Counts.cnt t s) ↔ ¬ Counts.cnt (0 + 1) s ≤ Counts.cnt 0 s := by
      unfold Incr
      constructor
      · intro h; have := h 0 one_pos; dsimp only at this; omega
      · intro h t ht; obtain rfl : t = 0 := by omega
        dsimp only; omega
    by_cases h : Incr 1 (fun t => Counts.cnt t s)
    · rw [ite_eq_left h, ite_eq_right (this.mp h)]; ring
    · rw [ite_eq_right h, ite_eq_left (by by_contra h'; exact h (this.mpr h'))]; ring
  rw [(Witness.P.design (Fin 2)).E_congr hpt, FiniteDesign.E_sub, FiniteDesign.E_const,
    Witness.P.prob_tie (by norm_num : 0 < 1), Witness.P_p0, Witness.P_p1]
  norm_num

/-- **Theorem `thm:ga_varred`, the bias bound is attained at `T = 1`.** `|E − TTE| ≤ |1| · 1 ·
(1 − 1/2)² = 1/4`, and `E − TTE = −1/4`. With one gap the union bound over ties is exact. -/
theorem bias_tight :
    (Witness.P.design (Fin 2)).E (estHat Witness.M 1) - Witness.M.tte = -(1 / 4) ∧
      |(Witness.P.design (Fin 2)).E (estHat Witness.M 1) - Witness.M.tte| ≤ 1 / 4 := by
  refine ⟨by rw [E_estHat', Witness.tte_eq]; norm_num, ?_⟩
  refine (abs_bias_estHat_le Witness.P (Δ := 1 / 2) Witness.gap Witness.M
    Witness.degree le_rfl).trans_eq ?_
  rw [Witness.tte_eq]
  norm_num

/-- **Theorem `thm:ga_varred`, bias, with standard Gaussian noise:** the same mean `3/4`. -/
theorem E_estHatObs' :
    ∫ p, estHatObs Witness.M 1 p.1 (fun k => Witness.ν.ε k p.2)
      ∂(joint (Witness.P.design (Fin 2)) Witness.ν) = 3 / 4 := by
  rw [E_estHatObs Witness.P Witness.M Witness.ν, E_estHat']

/-- The noisy exponential bias bound applies: `|bias| ≤ 1 · 1 · e^{−1}`. -/
theorem bias_obs_le :
    |∫ p, estHatObs Witness.M 1 p.1 (fun k => Witness.ν.ε k p.2)
      ∂(joint (Witness.P.design (Fin 2)) Witness.ν) - Witness.M.tte| ≤ Real.exp (-1) := by
  refine (abs_bias_estHatObs_le_exp Witness.P Witness.ν (Δ := 1 / 2) (by norm_num) Witness.gap
    Witness.M Witness.degree le_rfl).trans_eq ?_
  rw [Witness.tte_eq]
  norm_num

end WitnessCRD

end CortezEichhornYu
