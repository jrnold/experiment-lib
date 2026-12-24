/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4): Corollary `cor:lin_bounds`, completely randomized
part. The paper takes this from Yu, Airoldi, Borgs & Chayes (2022, p. 32).

* `Counts.E_ind`, `Counts.E_ind_pair`: under the staggered CRD, `P(z^t_j = 1) = k_t/n` and
  `P(z^t_j = z^t_{j'} = 1) = k_t(k_t − 1)/(n(n − 1))` for `j ≠ j'`.
* `Counts.var_ind`, `Counts.cov_ind` (**the pair covariance**): `Var(z^t_j) = k(n − k)/n²` and
  `Cov(z^t_j, z^t_{j'}) = −k(n − k)/(n²(n − 1))` for `j ≠ j'`, with `k = k_t`. The second needs two
  distinct units, so `n ≥ 2`.
* `Counts.var_sum_ind`: `Var(Σ_j d_j z^t_j) = k(n − k)/(n²(n − 1)) · (n Σ_j d_j² − (Σ_j d_j)²)`.
* `Counts.var_linear_crd_eq` (**exact**): for a linear model under CRD(0, k) with `0 < k ≤ n`
  and `n ≥ 2`, `Var[TTÊ_PI(k/n)] = (n − k)/(k n² (n − 1)) · (n Σ_j L̃_j² − (Σ_j L̃_j)²)`, where
  `L̃_j = Σ_i c_{ij}`.
* `Counts.var_linear_crd_le`, `Counts.var_linear_crd_obs_le` (**Corollary `cor:lin_bounds`,
  CRD**): `Var ≤ (n − k)/((n − 1)k) L_max²`, plus `2σ²n/k²` with noise.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.CRDVariance
public import ExperimentLib.Papers.CortezEichhornYu.Linear
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace CortezEichhornYu

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- [Variances agree](goal) when [the statistics agree wherever the design puts positive
probability](hyp:h). -/
theorem Var_congr_support {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) {F G : Ω → ℝ}
    (h : ∀ ω, D.p ω ≠ 0 → F ω = G ω) : D.Var F = D.Var G := by
  unfold FiniteDesign.Var
  rw [E_congr_support D h]
  exact E_congr_support D fun ω hω => by rw [h ω hω]

omit [Fintype U] [DecidableEq U] in
lemma mono_singleton_treat {T : ℕ} (j : U) (t : ℕ) (s : U → Fin (T + 2)) :
    mono {j} (treat t s) = ind t (s j) := by
  rw [mono_treat, Finset.prod_singleton]

omit [Fintype U] in
lemma mono_pair_treat {T : ℕ} {j j' : U} (h : j ≠ j') (t : ℕ) (s : U → Fin (T + 2)) :
    mono {j, j'} (treat t s) = ind t (s j) * ind t (s j') := by
  rw [mono_treat, Finset.prod_pair h]

lemma two_le_card {j j' : U} (h : j ≠ j') : 2 ≤ Fintype.card U := by
  have := Finset.card_le_univ ({j, j'} : Finset U)
  rwa [Finset.card_pair h] at this

namespace Counts

variable {T : ℕ} (κ : Counts T) (hκ : κ.k T ≤ Fintype.card U)

/-- [`P(z^t_j = 1) = k_t/n`](goal) under the staggered CRD, for [a stage `t ≤ T`](hyp:ht). -/
theorem E_ind (j : U) {t : ℕ} (ht : t ≤ T) :
    (κ.design U hκ).E (fun s => ind t (s j)) = (κ.k t : ℝ) / Fintype.card U := by
  have h := κ.E_mono_q hκ {j} ht
  simp only [mono_singleton_treat, Finset.card_singleton] at h
  rw [h]
  simp [q]

/-- [`P(z^t_j = z^t_{j'} = 1) = k_t(k_t − 1)/(n(n − 1))`](goal) for [distinct units](hyp:h) and
[a stage `t ≤ T`](hyp:ht). -/
theorem E_ind_pair {j j' : U} (h : j ≠ j') {t : ℕ} (ht : t ≤ T) :
    (κ.design U hκ).E (fun s => ind t (s j) * ind t (s j'))
      = (κ.k t : ℝ) * ((κ.k t : ℝ) - 1) / ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1)) := by
  have hE := κ.E_mono_q hκ {j, j'} ht
  simp only [mono_pair_treat h, Finset.card_pair h] at hE
  rw [hE]
  unfold q
  rw [Nat.cast_choose_two ℝ, Nat.cast_choose_two ℝ]
  have hn : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast two_le_card h
  have h1 : (Fintype.card U : ℝ) ≠ 0 := by linarith
  have h2 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- [`Var(z^t_j) = k(n − k)/n²`](goal) with `k = k_t`, for [a stage `t ≤ T`](hyp:ht). -/
theorem var_ind (j : U) {t : ℕ} (ht : t ≤ T) :
    (κ.design U hκ).Var (fun s => ind t (s j))
      = (κ.k t : ℝ) * ((Fintype.card U : ℝ) - κ.k t) / (Fintype.card U : ℝ) ^ 2 := by
  rw [FiniteDesign.Var_eq]
  have hsq : ∀ s : U → Fin (T + 2), ind t (s j) ^ 2 = ind t (s j) := by
    intro s; unfold ind; split_ifs <;> norm_num
  simp only [hsq]
  rw [κ.E_ind hκ j ht]
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
  field_simp

/-- **The CRD pair covariance.** [`Cov(z^t_j, z^t_{j'}) = −k(n − k)/(n²(n − 1))`](goal) with `k =
k_t`, for [distinct units](hyp:h) and [a stage `t ≤ T`](hyp:ht). -/
theorem cov_ind {j j' : U} (h : j ≠ j') {t : ℕ} (ht : t ≤ T) :
    (κ.design U hκ).Cov (fun s => ind t (s j)) (fun s => ind t (s j'))
      = -((κ.k t : ℝ) * ((Fintype.card U : ℝ) - κ.k t)
          / ((Fintype.card U : ℝ) ^ 2 * ((Fintype.card U : ℝ) - 1))) := by
  rw [FiniteDesign.Cov_eq, κ.E_ind_pair hκ h ht, κ.E_ind hκ j ht, κ.E_ind hκ j' ht]
  have hn : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast two_le_card h
  have h1 : (Fintype.card U : ℝ) ≠ 0 := by linarith
  have h2 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **Variance of a linear form under complete randomization.** With [at least two
units](hyp:hn) and [a stage `t ≤ T`](hyp:ht), [`Var(Σ_j d_j z^t_j) = k(n − k)/(n²(n − 1)) ·
(n Σ_j d_j² − (Σ_j d_j)²)`](goal), `k = k_t`. -/
theorem var_sum_ind (hn : 2 ≤ Fintype.card U) (d : U → ℝ) {t : ℕ} (ht : t ≤ T) :
    (κ.design U hκ).Var (fun s => ∑ j, d j * ind t (s j))
      = (κ.k t : ℝ) * ((Fintype.card U : ℝ) - κ.k t)
          / ((Fintype.card U : ℝ) ^ 2 * ((Fintype.card U : ℝ) - 1))
        * ((Fintype.card U : ℝ) * ∑ j, d j ^ 2 - (∑ j, d j) ^ 2) := by
  set K := (κ.k t : ℝ) * ((Fintype.card U : ℝ) - κ.k t)
    / ((Fintype.card U : ℝ) ^ 2 * ((Fintype.card U : ℝ) - 1)) with hK
  have hn' : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hn
  have hU : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  have hcov : ∀ j j' : U, (κ.design U hκ).Cov (fun s => ind t (s j)) (fun s => ind t (s j'))
      = (if j = j' then (Fintype.card U : ℝ) * K else 0) - K := by
    intro j j'
    by_cases h : j = j'
    · subst h
      rw [FiniteDesign.Cov_self, κ.var_ind hκ j ht, ite_eq_left rfl, hK]
      have h1 : (Fintype.card U : ℝ) ≠ 0 := by linarith
      have h2 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    · rw [κ.cov_ind hκ h ht, ite_eq_right h, hK]
      ring
  rw [FiniteDesign.Var_linear_comb (κ.design U hκ) univ d (fun j s => ind t (s j))]
  simp only [hcov, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  have e1 : ∑ j, d j * d j * ((Fintype.card U : ℝ) * K)
      = (Fintype.card U : ℝ) * K * ∑ j, d j ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  have e2 : ∑ i, ∑ j, d i * d j * K = K * (∑ j, d j) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e1, e2]
  ring

variable {κ' : Counts 1} (hκ' : κ'.k 1 ≤ Fintype.card U)

/-- On the support of CRD(0, k), the stage-0 assignment is empty. -/
lemma ind_zero_of_support (hk0 : κ'.k 0 = 0) {s : U → Fin (1 + 2)}
    (hs : (κ'.design U hκ').p s ≠ 0) (j : U) : ind 0 (s j) = 0 := by
  have hm := κ'.mem_support_of_p hκ' hs
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  have h0 : count (fun v : Fin (1 + 2) => (v : ℕ) ≤ 0) s = 0 := by
    have := hm ⟨0, by omega⟩
    rw [hk0] at this
    exact this
  unfold count at h0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  have := h0 (Finset.mem_univ j)
  simp only [ind, this, ↓reduceIte]

/-- Under CRD(0, k), a linear model's estimator is `Σ_j (L̃_j/k) z^1_j` on the support. -/
lemma est_linear_crd [Nonempty U] (hk0 : κ'.k 0 = 0) (hk : 0 < κ'.k 1) (M : Model U)
    (hM : M.HasDegree 1) {s : U → Fin (1 + 2)} (hs : (κ'.design U hκ').p s ≠ 0) :
    est M (fun t => (κ'.k t : ℝ) / Fintype.card U) 1 (fun t => treat t s)
      = ∑ j, M.direct j / κ'.k 1 * ind 1 (s j) := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hk' : (0 : ℝ) < κ'.k 1 := by exact_mod_cast hk
  have hne : (κ'.k 0 : ℝ) / Fintype.card U ≠ (κ'.k 1 : ℝ) / Fintype.card U := by
    rw [hk0]; simp only [Nat.cast_zero, zero_div]; positivity
  obtain ⟨w0, w1⟩ := wt_two_nodes (x := fun t => (κ'.k t : ℝ) / Fintype.card U) hne
  rw [est_eq_estW, Schedule.estW_linear (T := 1) M hM _ s]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, w0, w1,
    ind_zero_of_support hκ' hk0 hs, hk0, Nat.cast_zero, zero_div, sub_zero, mul_zero]
  have e : 1 / ((κ'.k 1 : ℝ) / Fintype.card U) = Fintype.card U / κ'.k 1 := by
    field_simp
  rw [e, neg_add_cancel, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

/-- **Corollary `cor:lin_bounds` (CRD), exact.** For [a linear model](hyp:hM) under [CRD(0, k)
with `0 < k ≤ n`](hyp:hk0,hk,hκ') and [`n ≥ 2`](hyp:hn), [`Var[TTÊ_PI(k/n)] = (n − k)/(k n² (n − 1))
· (n Σ_j L̃_j² − (Σ_j L̃_j)²)`](goal) with `L̃_j = Σ_i c_{ij}`. -/
theorem var_linear_crd_eq (hn : 2 ≤ Fintype.card U) (hk0 : κ'.k 0 = 0) (hk : 0 < κ'.k 1)
    (M : Model U) (hM : M.HasDegree 1) :
    (κ'.design U hκ').Var
        (fun s => est M (fun t => (κ'.k t : ℝ) / Fintype.card U) 1 (fun t => treat t s))
      = ((Fintype.card U : ℝ) - κ'.k 1)
          / (κ'.k 1 * (Fintype.card U : ℝ) ^ 2 * ((Fintype.card U : ℝ) - 1))
        * ((Fintype.card U : ℝ) * ∑ j, M.direct j ^ 2 - (∑ j, M.direct j) ^ 2) := by
  have hU : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  rw [Var_congr_support _ fun s hs => est_linear_crd hκ' hk0 hk M hM hs,
    κ'.var_sum_ind hκ' hn _ (le_refl 1)]
  have hn' : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hn
  have hk' : (0 : ℝ) < κ'.k 1 := by exact_mod_cast hk
  have h1 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  have e1 : ∑ j, (M.direct j / κ'.k 1) ^ 2 = (∑ j, M.direct j ^ 2) / (κ'.k 1 : ℝ) ^ 2 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  have e2 : ∑ j, M.direct j / κ'.k 1 = (∑ j, M.direct j) / κ'.k 1 := by
    rw [Finset.sum_div]
  rw [e1, e2]
  field_simp

/-- **Corollary `cor:lin_bounds` (CRD), bound.** If moreover [every influence is at most
`L_max`](hyp:hL), [`Var[TTÊ_PI(k/n)] ≤ (n − k)/((n − 1)k) L_max²`](goal). -/
theorem var_linear_crd_le (hn : 2 ≤ Fintype.card U) (hk0 : κ'.k 0 = 0) (hk : 0 < κ'.k 1)
    (M : Model U) (hM : M.HasDegree 1) {L : ℝ} (hL : ∀ j, M.influence j ≤ L) :
    (κ'.design U hκ').Var
        (fun s => est M (fun t => (κ'.k t : ℝ) / Fintype.card U) 1 (fun t => treat t s))
      ≤ ((Fintype.card U : ℝ) - κ'.k 1) / (((Fintype.card U : ℝ) - 1) * κ'.k 1) * L ^ 2 := by
  rw [var_linear_crd_eq hκ' hn hk0 hk M hM]
  have hn' : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hn
  have hk' : (0 : ℝ) < κ'.k 1 := by exact_mod_cast hk
  have hkn : (κ'.k 1 : ℝ) ≤ Fintype.card U := by exact_mod_cast hκ'
  have hsum : ∑ j, M.direct j ^ 2 ≤ (Fintype.card U : ℝ) * L ^ 2 := by
    calc ∑ j, M.direct j ^ 2 ≤ ∑ _j : U, L ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((M.abs_direct_le_influence j).trans (hL j)) 2
      _ = (Fintype.card U : ℝ) * L ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : 0 ≤ ((Fintype.card U : ℝ) - κ'.k 1)
      / (κ'.k 1 * (Fintype.card U : ℝ) ^ 2 * ((Fintype.card U : ℝ) - 1)) := by
    apply div_nonneg (by linarith)
    have : (0 : ℝ) < (Fintype.card U : ℝ) - 1 := by linarith
    positivity
  calc ((Fintype.card U : ℝ) - κ'.k 1)
          / (κ'.k 1 * (Fintype.card U : ℝ) ^ 2 * ((Fintype.card U : ℝ) - 1))
        * ((Fintype.card U : ℝ) * ∑ j, M.direct j ^ 2 - (∑ j, M.direct j) ^ 2)
      ≤ ((Fintype.card U : ℝ) - κ'.k 1)
          / (κ'.k 1 * (Fintype.card U : ℝ) ^ 2 * ((Fintype.card U : ℝ) - 1))
        * ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) * L ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hc
        nlinarith [sq_nonneg (∑ j, M.direct j)]
    _ = ((Fintype.card U : ℝ) - κ'.k 1) / (((Fintype.card U : ℝ) - 1) * κ'.k 1) * L ^ 2 := by
        have h1 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
        have h2 : (Fintype.card U : ℝ) ≠ 0 := by linarith
        field_simp

/-- **Corollary `cor:lin_bounds` (CRD), with noise.** [`Var ≤ (n − k)/((n − 1)k) L_max² +
2σ²n/k²`](goal) with [independent noise of variance `σ²`](hyp:ν). -/
theorem var_linear_crd_obs_le {E : Type*} [MeasurableSpace E] (ν : Noise (U × Fin (1 + 1)) E)
    (hn : 2 ≤ Fintype.card U) (hk0 : κ'.k 0 = 0) (hk : 0 < κ'.k 1) (M : Model U)
    (hM : M.HasDegree 1) {L : ℝ} (hL : ∀ j, M.influence j ≤ L) :
    Var[fun p => estObs M (fun t => (κ'.k t : ℝ) / Fintype.card U) 1 (fun t => treat t p.1)
        (fun k => ν.ε k p.2); joint (κ'.design U hκ') ν]
      ≤ ((Fintype.card U : ℝ) - κ'.k 1) / (((Fintype.card U : ℝ) - 1) * κ'.k 1) * L ^ 2
        + 2 * ν.σ2 * Fintype.card U / (κ'.k 1 : ℝ) ^ 2 := by
  rw [var_estObs (κ'.design U hκ') (fun t s => treat t s) M _ 1 ν]
  refine add_le_add (var_linear_crd_le hκ' hn hk0 hk M hM hL) (le_of_eq ?_)
  have hn' : (0 : ℝ) < Fintype.card U := by exact_mod_cast (by omega : 0 < Fintype.card U)
  have hk' : (0 : ℝ) < κ'.k 1 := by exact_mod_cast hk
  have hne : (κ'.k 0 : ℝ) / Fintype.card U ≠ (κ'.k 1 : ℝ) / Fintype.card U := by
    rw [hk0]; simp only [Nat.cast_zero, zero_div]; positivity
  obtain ⟨w0, w1⟩ := wt_two_nodes (x := fun t => (κ'.k t : ℝ) / Fintype.card U) hne
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, w0, w1, hk0,
    Nat.cast_zero, zero_div, sub_zero]
  field_simp
  ring

end Counts

end CortezEichhornYu
