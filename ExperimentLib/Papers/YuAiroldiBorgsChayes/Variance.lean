/-
Yu, Airoldi, Borgs & Chayes, "Estimating Total Treatment Effect in Randomized Experiments with
Unknown Network Structure" (PNAS 119(44), 2022; arXiv:2205.12803v2), §7 (reduction to estimating a
population mean) and §8 (variance of the proposed estimator under CRD, cluster RD and saturation
RD).

§7, the simple estimator and the influence terms.
* `simpleEst D θ`: `TTE^_{−α} = (1/n) Σ_i (Y_i(z) − α_i)/E[z_i]`; `simpleEst_eq_adjEst`: it is
  `adjEst w w` with `w_i = 1/(n E[z_i])`.
* `infl D θ i`: the influence `L_i = β_i + Σ_k E[z_i] γ_{ik}/E[z_k]` (`γ_{ik}` = `θ.γ i k`, the
  effect of `i` on `k`).
* `simpleEst_eq_infl`: `TTE^_{−α}(z) = (1/n) Σ_i L_i z_i/E[z_i]` (all `E[z_i] ≠ 0`).
* `E_simpleEst`: `E[TTE^_{−α}] = (1/n) Σ_i L_i`; `bias_simpleEst`: the paper's bias formula
  `E[TTE^_{−α}] − TTE = (1/n) Σ_{i,k} (E[z_i]/E[z_k] − 1) γ_{ik}`.
* `tte_eq_mean_infl`, `simpleEst_unbiased`: if `E[z_i] = E[z_k]` on every edge, `TTE = (1/n) Σ L_i`
  and the estimator is unbiased.

§8, variance.
* `var_simpleEst`: `Var = Σ_{i,j} L_i L_j Cov(z_i, z_j)/(n² E[z_i] E[z_j])`, any design.
* `cov_crd`: under CRD `Cov(z_i, z_i) = p(1 − p)`, `Cov(z_i, z_j) = −p(1 − p)/(n − 1)`.
* `var_crd_lin`: under CRD on any finite type,
  `Var(Σ_j c_j z_j) = p(1−p)/(N−1)(N Σ c_j² − (Σ c_j)²)`.
* `popVar f = (1/N) Σ f² − ((1/N) Σ f)²`, the population variance.
* `infl_crd`, `var_simpleEst_crd` (§8.0.1): `Var = (1 − p)/(p(n − 1)) · popVar L`.
* `popVar_le_sq`, `abs_infl_crd_le`, `popVar_infl_crd_le`, `var_simpleEst_crd_le`: with
  `|β_i|, |γ_{ik}| ≤ B` and out-degree `≤ d`, `popVar L ≤ B²(d + 1)²` and
  `Var ≤ (1 − p)/(p(n − 1)) · B²(d + 1)²`.
* `popVar_bound_paper_false`: the paper's bound `popVar L ≤ B² d_max²` is false (`d_max = 0`, two
  units with `β = ±B`: `popVar L = B² > 0`).
* `clusterRD`, `pr_clusterRD`, `clusterInfl`, `var_simpleEst_clusterRD` (§8.0.2):
  `Var = (1 − p)/(p(T − 1)) · popVar L'` with `L'_τ = (T/n) Σ_{π i = τ} L_i`.
* `crdIn`, `satRD`, `satP`, `pr_satRD`, `var_simpleEst_satRD`, `var_simpleEst_satRD_uniform`,
  `simpleEst_satRD_unbiased` (§8.0.3).
* Helpers: `var_map`, `var_prod_apply`, `E_prod_mul_ne`, `var_prod_sum`.

Deviations from the paper.
* The paper's bound `popVar L ≤ B² d_max²` (§8.0.1) is false; we prove `B²(d + 1)²` (the `+1`
  is the direct effect) and give a counterexample to the paper's form. The bound on `popVar L'` in
  §8.0.2 has the same slip; `VarianceBounds.lean` repairs it and shows that both fail at every
  out-degree. `DesignComparison.lean` refutes the comparison of the two designs in §8.0.2.
* Cluster RD: the paper assumes equal cluster sizes `n/T`. The variance formula with
  `L'_τ = (T/n) Σ_{π i = τ} L_i` holds for any cluster sizes, so we drop the assumption (with
  equal sizes `L'_τ` is the cluster mean of `L`).
* Saturation RD: cluster `τ` has `n_τ = card {i // π i = τ} ≥ 2` units of which `k_τ > 0` are
  treated, `p_τ = k_τ/n_τ`; the paper's budget constraint `Σ n_τ p_τ = np` is not needed. The
  design is the product over clusters of within-cluster CRDs (`prodDesign`), pushed forward to
  `U → Bool`. `V_τ` is `popVar` of `L` restricted to the cluster. The influence `L_i` uses the
  design marginals, so with unequal `p_τ`, `L_i = β_i + Σ_k p_{π i} γ_{ik}/p_{π k}`.
-/
module

public import ExperimentLib.Papers.YuAiroldiBorgsChayes.Designs
public import Causalean.Stat.FiniteDesign.Product
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace YuAiroldiBorgsChayes

/-! ### Generic facts about finite designs -/

section Generic

/-- [The variance under a pushforward design](goal) is the variance of the composite. -/
lemma var_map {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (D : FiniteDesign Ω) (f : Ω → Ω')
    (g : Ω' → ℝ) : (D.map f).Var g = D.Var (fun z => g (f z)) := by
  unfold FiniteDesign.Var
  rw [FiniteDesign.E_map, FiniteDesign.E_map]

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- Under [a product of independent designs](hyp:D), [the variance of a function of one
coordinate](goal) is its variance under that coordinate's design. -/
lemma var_prod_apply (D : ι → FiniteDesign Ω) (τ : ι) (g : Ω → ℝ) :
    (prodDesign (α := fun _ => Ω) D).Var (fun W => g (W τ)) = (D τ).Var g := by
  unfold FiniteDesign.Var
  have h1 : (prodDesign (α := fun _ => Ω) D).E (fun W => g (W τ)) = (D τ).E g :=
    FiniteDesign.E_prod_apply (α := fun _ => Ω) D τ g
  rw [h1]
  exact FiniteDesign.E_prod_apply (α := fun _ => Ω) D τ (fun v => (g v - (D τ).E g) ^ 2)

/-- Under [a product of independent designs](hyp:D), [the expectation of a product of functions
of two distinct coordinates](goal) factors. -/
lemma E_prod_mul_ne (D : ι → FiniteDesign Ω) {σ τ : ι} (h : σ ≠ τ) (f g : Ω → ℝ) :
    (prodDesign (α := fun _ => Ω) D).E (fun W => f (W σ) * g (W τ)) = (D σ).E f * (D τ).E g := by
  have key := FiniteDesign.E_prod_prod (α := fun _ => Ω) D
    (fun i v => if i = σ then f v else if i = τ then g v else 1)
  have hl : ∀ W : ι → Ω,
      (∏ i, (fun i v => if i = σ then f v else if i = τ then g v else 1) i (W i)) =
        f (W σ) * g (W τ) := by
    intro W
    rw [Finset.prod_eq_mul σ τ h (fun c _ hc => by simp [hc.1, hc.2])
      (fun hn => absurd (mem_univ _) hn) (fun hn => absurd (mem_univ _) hn)]
    simp [Ne.symm h]
  have hr : (∏ i, (D i).E ((fun i v => if i = σ then f v else if i = τ then g v else 1) i)) =
      (D σ).E f * (D τ).E g := by
    rw [Finset.prod_eq_mul σ τ h (fun c _ hc => by simp [hc.1, hc.2])
      (fun hn => absurd (mem_univ _) hn) (fun hn => absurd (mem_univ _) hn)]
    simp [Ne.symm h]
  rw [← hr, ← key]
  exact FiniteDesign.E_congr _ fun W => (hl W).symm

/-- Under [a product of independent designs](hyp:D), [the variance of a sum of functions of
distinct coordinates](goal) is the sum of the coordinate variances. -/
lemma var_prod_sum (D : ι → FiniteDesign Ω) (X : ι → Ω → ℝ) :
    (prodDesign (α := fun _ => Ω) D).Var (fun W => ∑ τ, X τ (W τ)) = ∑ τ, (D τ).Var (X τ) := by
  set P := prodDesign (α := fun _ => Ω) D
  have h1 := P.Var_linear_comb univ (fun _ => 1) (fun τ W => X τ (W τ))
  simp only [one_mul] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_eq_single τ]
  · rw [FiniteDesign.Cov_self]; exact var_prod_apply D τ (X τ)
  · intro σ _ hστ
    rw [FiniteDesign.Cov_eq, E_prod_mul_ne D (Ne.symm hστ) (X τ) (X σ)]
    have ha : P.E (fun W => X τ (W τ)) = (D τ).E (X τ) :=
      FiniteDesign.E_prod_apply (α := fun _ => Ω) D τ (X τ)
    have hb : P.E (fun W => X σ (W σ)) = (D σ).E (X σ) :=
      FiniteDesign.E_prod_apply (α := fun _ => Ω) D σ (X σ)
    rw [ha, hb]; ring
  · intro h; exact absurd (mem_univ τ) h

end Generic

/-- The [population variance](goal) `(1/N) Σ_j f_j² − ((1/N) Σ_j f_j)²` of [the values
`f`](hyp:f) over a finite population of size `N`. -/
noncomputable def popVar {V : Type*} [Fintype V] (f : V → ℝ) : ℝ :=
  (1 / nU V) * ∑ j, f j ^ 2 - ((1 / nU V) * ∑ j, f j) ^ 2

/-- If [every value is bounded by `M` in absolute value](hyp:hM), [the population variance is at
most `M²`](goal). -/
lemma popVar_le_sq {V : Type*} [Fintype V] (f : V → ℝ) {M : ℝ} (hM : ∀ j, |f j| ≤ M) :
    popVar f ≤ M ^ 2 := by
  unfold popVar nU
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp only [h0, Nat.cast_zero, div_zero, zero_mul]
    nlinarith [sq_nonneg M]
  · have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast hpos
    have hs : ∑ j, f j ^ 2 ≤ ∑ _j : V, M ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM j) 2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    have h1 : 1 / (Fintype.card V : ℝ) * ∑ j, f j ^ 2 ≤ M ^ 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hN]; linarith
    nlinarith [sq_nonneg (1 / (Fintype.card V : ℝ) * ∑ j, f j)]

/-! ### Completely randomized design: covariances and linear combinations -/

section CRD

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under complete randomization with [`k` of `N ≥ 2` units treated](hyp:hk,hN), `p = k/N`,
[`Cov(z_i, z_j)` is `p(1 − p)` if `i = j` and `−p(1 − p)/(N − 1)` otherwise](goal) (§8.0.1). -/
theorem cov_crd (k : ℕ) (hk : k ≤ Fintype.card V) (hN : 2 ≤ Fintype.card V) (i j : V) :
    (crd k hk).Cov (fun z => zr z i) (fun z => zr z j) =
      if i = j then
        (k : ℝ) / Fintype.card V * (1 - (k : ℝ) / Fintype.card V)
      else
        -((k : ℝ) / Fintype.card V * (1 - (k : ℝ) / Fintype.card V)) /
          ((Fintype.card V : ℝ) - 1) := by
  have hN' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  have h0 : (Fintype.card V : ℝ) ≠ 0 := by linarith
  have h1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  rw [FiniteDesign.Cov_eq]
  change mm (crd k hk) i j - pr (crd k hk) i * pr (crd k hk) j = _
  split_ifs with hij
  · subst hij
    rw [mm_self, pr_crd]; ring
  · rw [mm_crd k hk hij, pr_crd, pr_crd]
    field_simp
    ring

/-- Under complete randomization with [`k` of `N ≥ 2` units treated](hyp:hk,hN), `p = k/N`, [the
variance of a linear combination `Σ_j c_j z_j`](goal) is
`p(1 − p)/(N − 1) · (N Σ_j c_j² − (Σ_j c_j)²)`. -/
theorem var_crd_lin (k : ℕ) (hk : k ≤ Fintype.card V) (hN : 2 ≤ Fintype.card V) (c : V → ℝ) :
    (crd k hk).Var (fun z => ∑ j, c j * zr z j) =
      (k : ℝ) / Fintype.card V * (1 - (k : ℝ) / Fintype.card V) / ((Fintype.card V : ℝ) - 1) *
        ((Fintype.card V : ℝ) * ∑ j, c j ^ 2 - (∑ j, c j) ^ 2) := by
  have h : ∀ z : V → Bool, ∑ j, c j * zr z j = ∑ j, c j * (if z j = true then (1 : ℝ) else 0) :=
    fun z => by simp [zr]
  rw [(crd k hk).Var_congr h]
  exact ExperimentLib.Statistics.DesignBased.Var_crdOn_linear' k hk hN c

end CRD

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### §7: the simple estimator and the influence terms -/

/-- The [simple estimator](goal) `TTE^_{−α} = (1/n) Σ_i (Y_i(z) − α_i)/E[z_i]` of §7, under [a
design](hyp:D) and [model parameters](hyp:θ), at [an assignment](hyp:z). -/
noncomputable def simpleEst (D : FiniteDesign (U → Bool)) (θ : Params U) (z : U → Bool) : ℝ :=
  (1 / nU U) * ∑ i, (θ.Y i z - θ.α i) / pr D i

/-- [The simple estimator is the baseline-adjusted estimator](goal) `est_{−α}(w, w)` with
`w_i = 1/(n E[z_i])` (Corollary of §4; restated in §7). -/
theorem simpleEst_eq_adjEst (D : FiniteDesign (U → Bool)) (θ : Params U) :
    simpleEst D θ =
      adjEst (fun i => 1 / (nU U * pr D i)) (fun i => 1 / (nU U * pr D i)) θ := by
  funext z
  unfold simpleEst adjEst
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The [influence](goal) `L_i = β_i + Σ_k E[z_i] γ_{ik}/E[z_k]` of [unit `i`](hyp:i) under [a
design](hyp:D) (§7), where `γ_{ik}` = `θ.γ i k` is the effect of `i` on `k`. -/
noncomputable def infl (D : FiniteDesign (U → Bool)) (θ : Params U) (i : U) : ℝ :=
  θ.β i + ∑ k, pr D i * θ.γ i k / pr D k

/-- If [every marginal treatment probability is nonzero](hyp:hp), [the simple estimator is the
inverse-propensity-weighted sum of influences](goal) `(1/n) Σ_i L_i z_i/E[z_i]` (§7). -/
theorem simpleEst_eq_infl (D : FiniteDesign (U → Bool)) (θ : Params U) (hp : ∀ i, pr D i ≠ 0)
    (z : U → Bool) :
    simpleEst D θ z = (1 / nU U) * ∑ i, infl D θ i * zr z i / pr D i := by
  unfold simpleEst
  congr 1
  have hY : ∀ i, (θ.Y i z - θ.α i) / pr D i =
      θ.β i * zr z i / pr D i + ∑ k, θ.γ k i * zr z k / pr D i := by
    intro i; unfold Params.Y; rw [← Finset.sum_div]; ring
  have hL : ∀ i, infl D θ i * zr z i / pr D i =
      θ.β i * zr z i / pr D i + ∑ k, θ.γ i k * zr z i / pr D k := by
    intro i; unfold infl
    rw [add_mul, add_div, Finset.sum_mul, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [hp i, hp k]
  simp only [hY, hL, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

/-- If [every marginal treatment probability is nonzero](hyp:hp), [`E[TTE^_{−α}]` is the mean
influence](goal) `(1/n) Σ_i L_i` (§7). -/
theorem E_simpleEst (D : FiniteDesign (U → Bool)) (θ : Params U) (hp : ∀ i, pr D i ≠ 0) :
    D.E (simpleEst D θ) = (1 / nU U) * ∑ i, infl D θ i := by
  rw [D.E_congr (simpleEst_eq_infl D θ hp), D.E_const_mul, D.E_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun z => infl D θ i * zr z i / pr D i) = fun z => (infl D θ i / pr D i) * zr z i :=
    funext fun z => by ring
  rw [this, D.E_const_mul]
  exact div_mul_cancel₀ _ (hp i)

/-- **Bias** (§7). If [every marginal is nonzero](hyp:hp), [the bias of the simple
estimator](goal) is `E[TTE^_{−α}] − TTE = (1/n) Σ_{i,k} (E[z_i]/E[z_k] − 1) γ_{ik}`. -/
theorem bias_simpleEst (D : FiniteDesign (U → Bool)) (θ : Params U) (hp : ∀ i, pr D i ≠ 0) :
    D.E (simpleEst D θ) - tte θ =
      (1 / nU U) * ∑ i, ∑ k, (pr D i / pr D k - 1) * θ.γ i k := by
  rw [E_simpleEst D θ hp, tte_eq]
  unfold infl
  rw [Finset.sum_add_distrib, ← mul_sub]
  congr 1
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- If [all marginals are nonzero](hyp:hp) and [equal across every edge](hyp:heq), [TTE is the
mean influence](goal) `(1/n) Σ_i L_i` (§7). -/
theorem tte_eq_mean_infl (D : FiniteDesign (U → Bool)) (θ : Params U) (hp : ∀ i, pr D i ≠ 0)
    (heq : ∀ i k, θ.γ i k ≠ 0 → pr D i = pr D k) :
    tte θ = (1 / nU U) * ∑ i, infl D θ i := by
  rw [tte_eq]
  congr 1
  unfold infl
  rw [Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases h : θ.γ i k = 0
  · simp [h]
  · rw [heq i k h]; exact (mul_div_cancel_left₀ _ (hp k)).symm

/-- If [all marginals are nonzero](hyp:hp) and [equal across every edge](hyp:heq), [the simple
estimator is unbiased for TTE](goal) (§7). -/
theorem simpleEst_unbiased (D : FiniteDesign (U → Bool)) (θ : Params U) (hp : ∀ i, pr D i ≠ 0)
    (heq : ∀ i k, θ.γ i k ≠ 0 → pr D i = pr D k) :
    D.E (simpleEst D θ) = tte θ := by
  rw [E_simpleEst D θ hp, tte_eq_mean_infl D θ hp heq]

/-! ### §8: variance -/

/-- **Variance under any design** (§8). If [every marginal is nonzero](hyp:hp), [the variance of
the simple estimator](goal) is `Σ_{i,j} L_i L_j Cov(z_i, z_j)/(n² E[z_i] E[z_j])`. -/
theorem var_simpleEst (D : FiniteDesign (U → Bool)) (θ : Params U) (hp : ∀ i, pr D i ≠ 0) :
    D.Var (simpleEst D θ) =
      ∑ i, ∑ j, infl D θ i * infl D θ j * D.Cov (fun z => zr z i) (fun z => zr z j) /
        (nU U ^ 2 * pr D i * pr D j) := by
  have h : ∀ z, simpleEst D θ z = ∑ i, (infl D θ i / (nU U * pr D i)) * zr z i := by
    intro z
    rw [simpleEst_eq_infl D θ hp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [D.Var_congr h, D.Var_linear_comb univ _ (fun i z => zr z i)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Under CRD with [at least one treated unit](hyp:hk0), [the influence is
`L_i = β_i + Σ_k γ_{ik}`](goal): all marginals equal `k/n`. -/
theorem infl_crd (k : ℕ) (hk : k ≤ Fintype.card U) (hk0 : 0 < k) (θ : Params U) (i : U) :
    infl (crd k hk) θ i = θ.β i + ∑ j, θ.γ i j := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast lt_of_lt_of_le hk0 hk
  have hp : (k : ℝ) / Fintype.card U ≠ 0 := by positivity
  unfold infl
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pr_crd, pr_crd]
  exact mul_div_cancel_left₀ _ hp

/-- **CRD variance** (§8.0.1). Under complete randomization with [`0 < k ≤ n` treated and
`n ≥ 2`](hyp:hk,hk0,hn), `p = k/n`, [the variance of the simple estimator](goal) is
`(1 − p)/(p(n − 1)) · ((1/n) Σ L_i² − ((1/n) Σ L_i)²)`. -/
theorem var_simpleEst_crd (k : ℕ) (hk : k ≤ Fintype.card U) (hk0 : 0 < k)
    (hn : 2 ≤ Fintype.card U) (θ : Params U) :
    (crd k hk).Var (simpleEst (crd k hk) θ) =
      (1 - (k : ℝ) / Fintype.card U) / ((k : ℝ) / Fintype.card U * (nU U - 1)) *
        popVar (infl (crd k hk) θ) := by
  have hn' : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hn0 : (Fintype.card U : ℝ) ≠ 0 := by linarith
  have hn1 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  have hk0' : (k : ℝ) ≠ 0 := hk'.ne'
  have hp : ∀ i, pr (crd k hk) i ≠ 0 := fun i => by rw [pr_crd]; positivity
  set L := infl (crd k hk) θ
  set κ : ℝ := 1 / (nU U * ((k : ℝ) / Fintype.card U)) with hκ
  have h : ∀ z, simpleEst (crd k hk) θ z = ∑ i, (κ * L i) * zr z i := by
    intro z
    rw [simpleEst_eq_infl _ θ hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pr_crd]; ring
  rw [(crd k hk).Var_congr h, var_crd_lin k hk hn]
  have h2 : ∑ j, (κ * L j) ^ 2 = κ ^ 2 * ∑ j, L j ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, ← Finset.mul_sum, hκ]
  unfold popVar nU
  field_simp

omit [DecidableEq U] in
/-- **Population-variance bound.** If [`|β_i| ≤ B`](hyp:hβ), [`|γ_{ik}| ≤ B`](hyp:hγ) and [each
unit has at most `d` out-neighbours](hyp:hd), then [`|β_i + Σ_k γ_{ik}| ≤ B(d + 1)`](goal). -/
theorem abs_infl_crd_le (θ : Params U) {B : ℝ} {d : ℕ} (hβ : ∀ i, |θ.β i| ≤ B)
    (hγ : ∀ i k, |θ.γ i k| ≤ B) (hd : ∀ i, (univ.filter fun k => θ.γ i k ≠ 0).card ≤ d)
    (i : U) : |θ.β i + ∑ k, θ.γ i k| ≤ B * (d + 1) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hβ i)
  have hs : |∑ k, θ.γ i k| ≤ d * B := by
    rw [← Finset.sum_filter_ne_zero]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun k _ => hγ i k) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd i) hB
  calc |θ.β i + ∑ k, θ.γ i k| ≤ |θ.β i| + |∑ k, θ.γ i k| := abs_add_le _ _
    _ ≤ B + d * B := add_le_add (hβ i) hs
    _ = B * (d + 1) := by ring

/-- Under CRD with [at least one treated unit](hyp:hk0) and [the bounds of
`abs_infl_crd_le`](hyp:hβ,hγ,hd), [`popVar L ≤ B²(d + 1)²`](goal) (corrected §8.0.1 bound). -/
theorem popVar_infl_crd_le (k : ℕ) (hk : k ≤ Fintype.card U) (hk0 : 0 < k) (θ : Params U)
    {B : ℝ} {d : ℕ} (hβ : ∀ i, |θ.β i| ≤ B) (hγ : ∀ i k, |θ.γ i k| ≤ B)
    (hd : ∀ i, (univ.filter fun k => θ.γ i k ≠ 0).card ≤ d) :
    popVar (infl (crd k hk) θ) ≤ B ^ 2 * ((d : ℝ) + 1) ^ 2 := by
  rw [← mul_pow]
  refine popVar_le_sq _ fun i => ?_
  rw [infl_crd k hk hk0]
  exact abs_infl_crd_le θ hβ hγ hd i

/-- **CRD variance bound** (§8.0.1, corrected). Under complete randomization with [`0 < k ≤ n`
treated and `n ≥ 2`](hyp:hk,hk0,hn) and [the bounds of `abs_infl_crd_le`](hyp:hβ,hγ,hd),
[`Var ≤ (1 − p)/(p(n − 1)) · B²(d + 1)²`](goal). -/
theorem var_simpleEst_crd_le (k : ℕ) (hk : k ≤ Fintype.card U) (hk0 : 0 < k)
    (hn : 2 ≤ Fintype.card U) (θ : Params U) {B : ℝ} {d : ℕ} (hβ : ∀ i, |θ.β i| ≤ B)
    (hγ : ∀ i k, |θ.γ i k| ≤ B) (hd : ∀ i, (univ.filter fun k => θ.γ i k ≠ 0).card ≤ d) :
    (crd k hk).Var (simpleEst (crd k hk) θ) ≤
      (1 - (k : ℝ) / Fintype.card U) / ((k : ℝ) / Fintype.card U * (nU U - 1)) *
        (B ^ 2 * ((d : ℝ) + 1) ^ 2) := by
  rw [var_simpleEst_crd k hk hk0 hn θ]
  have hn' : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkn : (k : ℝ) ≤ Fintype.card U := by exact_mod_cast hk
  have hc : 0 ≤ (1 - (k : ℝ) / Fintype.card U) / ((k : ℝ) / Fintype.card U * (nU U - 1)) := by
    unfold nU
    have h1 : (k : ℝ) / Fintype.card U ≤ 1 := (div_le_one (by linarith)).mpr hkn
    have h2 : 0 < (k : ℝ) / Fintype.card U * ((Fintype.card U : ℝ) - 1) := by
      have : (0 : ℝ) < (Fintype.card U : ℝ) - 1 := by linarith
      positivity
    exact div_nonneg (by linarith) h2.le
  exact mul_le_mul_of_nonneg_left (popVar_infl_crd_le k hk hk0 θ hβ hγ hd) hc

/-- **The paper's bound is false** (§8.0.1 claims `popVar L ≤ B² d_max²`). For [any
`B > 0`](hyp:hB) there are parameters on two units with [`|β_i|, |γ_{ik}| ≤ B` and out-degree
`0`](goal) whose influences under any design have `popVar L = B² > B² · 0²`. -/
theorem popVar_bound_paper_false (B : ℝ) (hB : 0 < B) :
    ∃ θ : Params (Fin 2), (∀ i, |θ.β i| ≤ B) ∧ (∀ i k, |θ.γ i k| ≤ B) ∧
      (∀ i, (univ.filter fun k => θ.γ i k ≠ 0).card ≤ 0) ∧
      ∀ D : FiniteDesign (Fin 2 → Bool),
        popVar (infl D θ) = B ^ 2 ∧ B ^ 2 * ((0 : ℕ) : ℝ) ^ 2 < popVar (infl D θ) := by
  refine ⟨⟨fun _ => 0, ![B, -B], fun _ _ => 0⟩, ?_, ?_, ?_, ?_⟩
  · exact Fin.forall_fin_two.mpr ⟨by simp [abs_of_pos hB], by simp [abs_of_pos hB]⟩
  · intro i k; simp [hB.le]
  · intro i; simp
  · intro D
    have hL : infl D ⟨fun _ => 0, ![B, -B], fun _ _ => 0⟩ = ![B, -B] := by
      funext i; simp [infl]
    have hv : popVar (infl D ⟨fun _ => 0, ![B, -B], fun _ _ => 0⟩) = B ^ 2 := by
      rw [hL]; simp [popVar, nU, Fin.sum_univ_two]; ring
    refine ⟨hv, ?_⟩
    rw [hv]; simp; positivity

/-! ### §8.0.2: cluster randomized design -/

section Cluster

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The [cluster randomized design](goal): complete randomization treating [`k` of the `T`
clusters](hyp:k), pushed forward to units by `z_i = z'_{π i}` for [a clustering `π`](hyp:π). -/
noncomputable def clusterRD (π : U → C) (k : ℕ) (hk : k ≤ Fintype.card C) :
    FiniteDesign (U → Bool) :=
  (crd (U := C) k hk).map (fun z' i => z' (π i))

/-- Under cluster RD [every unit is treated with probability `k/T`](goal). -/
theorem pr_clusterRD (π : U → C) (k : ℕ) (hk : k ≤ Fintype.card C) (i : U) :
    pr (clusterRD π k hk) i = (k : ℝ) / Fintype.card C := by
  unfold pr clusterRD
  rw [FiniteDesign.E_map]
  exact pr_crd (U := C) k hk (π i)

/-- The [cluster influence](goal) `L'_τ = (T/n) Σ_{π i = τ} L_i` of [cluster `τ`](hyp:τ) (§8.0.2);
with clusters of equal size `n/T` it is the mean influence in the cluster. -/
noncomputable def clusterInfl (D : FiniteDesign (U → Bool)) (θ : Params U) (π : U → C)
    (τ : C) : ℝ :=
  ((Fintype.card C : ℝ) / nU U) * ∑ i : {i // π i = τ}, infl D θ i

/-- **Cluster RD variance** (§8.0.2). Under cluster RD with [`0 < k` of `T ≥ 2` clusters
treated](hyp:hk,hk0,hT), `p = k/T`, [the variance of the simple estimator](goal) is
`(1 − p)/(p(T − 1)) · ((1/T) Σ_τ L'_τ² − ((1/T) Σ_τ L'_τ)²)`. Cluster sizes are arbitrary. -/
theorem var_simpleEst_clusterRD (π : U → C) (k : ℕ) (hk : k ≤ Fintype.card C) (hk0 : 0 < k)
    (hT : 2 ≤ Fintype.card C) (θ : Params U) :
    (clusterRD π k hk).Var (simpleEst (clusterRD π k hk) θ) =
      (1 - (k : ℝ) / Fintype.card C) / ((k : ℝ) / Fintype.card C * (nU C - 1)) *
        popVar (clusterInfl (clusterRD π k hk) θ π) := by
  have hT' : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast hT
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hT0 : (Fintype.card C : ℝ) ≠ 0 := by linarith
  have hT1 : (Fintype.card C : ℝ) - 1 ≠ 0 := by linarith
  have hk0' : (k : ℝ) ≠ 0 := hk'.ne'
  set D := clusterRD π k hk
  have hp : ∀ i, pr D i ≠ 0 := fun i => by rw [pr_clusterRD]; positivity
  set L := infl D θ
  set L' := clusterInfl D θ π
  set κ : ℝ := 1 / ((Fintype.card C : ℝ) * ((k : ℝ) / Fintype.card C)) with hκ
  have h : ∀ z' : C → Bool, simpleEst D θ (fun i => z' (π i)) = ∑ τ, (κ * L' τ) * zr z' τ := by
    intro z'
    rw [simpleEst_eq_infl D θ hp, Finset.mul_sum, ← Fintype.sum_fiberwise π]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hτ : ∀ i : {i // π i = τ},
        1 / nU U * (L i * zr (fun i => z' (π i)) i / pr D i) =
          (κ * ((Fintype.card C : ℝ) / nU U)) * L i * zr z' τ := by
      intro i
      have hz : zr (fun i => z' (π i)) i = zr z' τ := by simp only [zr, i.2]
      rw [hz, pr_clusterRD, hκ]
      field_simp
    rw [Finset.sum_congr rfl fun i _ => hτ i, ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [L', clusterInfl]
    ring
  unfold D clusterRD
  rw [var_map]
  change (crd (U := C) k hk).Var (fun z' => simpleEst D θ (fun i => z' (π i))) = _
  rw [(crd (U := C) k hk).Var_congr h, var_crd_lin k hk hT]
  have h2 : ∑ τ, (κ * L' τ) ^ 2 = κ ^ 2 * ∑ τ, L' τ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
  rw [h2, ← Finset.mul_sum, hκ]
  unfold popVar nU
  field_simp

end Cluster

/-! ### §8.0.3: saturation randomized design -/

section Saturation

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- [Complete randomization within cluster `τ`](goal): [`k` of the cluster's
units](hyp:k) treated uniformly at random, every unit outside the cluster untreated. -/
noncomputable def crdIn (π : U → C) (τ : C) (k : ℕ) (hk : k ≤ Fintype.card {i // π i = τ}) :
    FiniteDesign (U → Bool) :=
  (crd (U := {i // π i = τ}) k hk).map (fun s i => if h : π i = τ then s ⟨i, h⟩ else false)

/-- The [saturation randomized design](goal): independent complete randomizations within the
clusters of [`π`](hyp:π), [`k_τ` treated in cluster `τ`](hyp:k), combined as a product design and
read off at each unit's own cluster. -/
noncomputable def satRD (π : U → C) (k : C → ℕ) (hk : ∀ τ, k τ ≤ Fintype.card {i // π i = τ}) :
    FiniteDesign (U → Bool) :=
  (prodDesign (α := fun _ => U → Bool) fun τ => crdIn π τ (k τ) (hk τ)).map
    (fun W i => W (π i) i)

/-- The [saturation](goal) `p_τ = k_τ/n_τ` of [cluster `τ`](hyp:τ). -/
noncomputable def satP (π : U → C) (k : C → ℕ) (τ : C) : ℝ :=
  (k τ : ℝ) / Fintype.card {i // π i = τ}

/-- Under saturation RD [unit `i` is treated with probability `p_{π i}`](goal). -/
theorem pr_satRD (π : U → C) (k : C → ℕ) (hk : ∀ τ, k τ ≤ Fintype.card {i // π i = τ})
    (i : U) : pr (satRD π k hk) i = satP π k (π i) := by
  unfold pr satRD
  rw [FiniteDesign.E_map]
  refine (FiniteDesign.E_prod_apply (α := fun _ => U → Bool)
    (fun τ => crdIn π τ (k τ) (hk τ)) (π i) (fun v => zr v i)).trans ?_
  unfold crdIn
  rw [FiniteDesign.E_map]
  have : (crd (U := {j // π j = π i}) (k (π i)) (hk (π i))).E
      (fun s => zr (fun j => if h : π j = π i then s ⟨j, h⟩ else false) i) =
      pr (crd (U := {j // π j = π i}) (k (π i)) (hk (π i))) ⟨i, rfl⟩ :=
    FiniteDesign.E_congr _ fun s => by simp [zr]
  rw [this, pr_crd]
  rfl

/-- **Saturation RD variance** (§8.0.3). Under saturation RD with [`0 < k_τ` treated of
`n_τ ≥ 2` units in every cluster](hyp:hk,hk0,hn2), [the variance of the simple
estimator](goal) is `Σ_τ (1 − p_τ) n_τ²/(p_τ n² (n_τ − 1)) · V_τ`, where `V_τ` is the population
variance of the influences in cluster `τ`. -/
theorem var_simpleEst_satRD (π : U → C) (k : C → ℕ)
    (hk : ∀ τ, k τ ≤ Fintype.card {i // π i = τ}) (hk0 : ∀ τ, 0 < k τ)
    (hn2 : ∀ τ, 2 ≤ Fintype.card {i // π i = τ}) (θ : Params U) :
    (satRD π k hk).Var (simpleEst (satRD π k hk) θ) =
      ∑ τ, (1 - satP π k τ) * (Fintype.card {i // π i = τ} : ℝ) ^ 2 /
        (satP π k τ * nU U ^ 2 * ((Fintype.card {i // π i = τ} : ℝ) - 1)) *
        popVar (fun i : {i // π i = τ} => infl (satRD π k hk) θ i) := by
  set D := satRD π k hk
  have hP : ∀ τ, 0 < satP π k τ := fun τ => by
    unfold satP
    have : (0 : ℝ) < k τ := by exact_mod_cast hk0 τ
    have : (0 : ℝ) < Fintype.card {i // π i = τ} := by
      exact_mod_cast lt_of_lt_of_le (by norm_num) (hn2 τ)
    positivity
  have hp : ∀ i, pr D i ≠ 0 := fun i => by rw [pr_satRD]; exact (hP _).ne'
  set L := infl D θ
  -- the within-cluster linear statistic
  set X : C → (U → Bool) → ℝ := fun τ v =>
    ∑ j : {i // π i = τ}, (L j / (nU U * satP π k τ)) * zr v j with hX
  have h : ∀ W : C → U → Bool, simpleEst D θ (fun i => W (π i) i) = ∑ τ, X τ (W τ) := by
    intro W
    rw [simpleEst_eq_infl D θ hp, Finset.mul_sum, ← Fintype.sum_fiberwise π]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j _ => ?_
    have hz : zr (fun i => W (π i) i) j = zr (W τ) j := by simp only [zr, j.2]
    rw [hz, pr_satRD, j.2]
    ring
  unfold D satRD
  rw [var_map]
  change (prodDesign (α := fun _ => U → Bool) fun τ => crdIn π τ (k τ) (hk τ)).Var
    (fun W => simpleEst D θ (fun i => W (π i) i)) = _
  rw [FiniteDesign.Var_congr _ h, var_prod_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  -- variance within cluster τ
  have hN : (2 : ℝ) ≤ Fintype.card {i // π i = τ} := by exact_mod_cast hn2 τ
  have hN0 : (Fintype.card {i // π i = τ} : ℝ) ≠ 0 := by linarith
  have hN1 : (Fintype.card {i // π i = τ} : ℝ) - 1 ≠ 0 := by linarith
  have hkτ : (k τ : ℝ) ≠ 0 := by exact_mod_cast (hk0 τ).ne'
  have hne : Nonempty {i // π i = τ} :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hn2 τ))
  have hn0 : nU U ≠ 0 := by
    obtain ⟨j⟩ := hne
    unfold nU
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨j.1⟩).ne'
  set κ : ℝ := 1 / (nU U * satP π k τ) with hκ
  have hX' : ∀ s : {i // π i = τ} → Bool,
      X τ (fun i => if h : π i = τ then s ⟨i, h⟩ else false) =
        ∑ j : {i // π i = τ}, (κ * L j) * zr s j := by
    intro s
    simp only [hX]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hz : zr (fun i => if h : π i = τ then s ⟨i, h⟩ else false) j = zr s j := by
      simp [zr, j.2]
    rw [hz, hκ]; ring
  unfold crdIn
  rw [var_map, FiniteDesign.Var_congr _ hX', var_crd_lin _ _ (hn2 τ)]
  have h2 : ∑ j : {i // π i = τ}, (κ * L j) ^ 2 = κ ^ 2 * ∑ j : {i // π i = τ}, L j ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, ← Finset.mul_sum, hκ]
  unfold popVar satP
  unfold nU at hn0 ⊢
  field_simp

/-- **Uniform saturation** (§8.0.3). If [every cluster has saturation `p`](hyp:hunif), [the
variance](goal) is `(1 − p)/(p n) · Σ_τ n_τ²/(n(n_τ − 1)) · V_τ`. -/
theorem var_simpleEst_satRD_uniform (π : U → C) (k : C → ℕ)
    (hk : ∀ τ, k τ ≤ Fintype.card {i // π i = τ}) (hk0 : ∀ τ, 0 < k τ)
    (hn2 : ∀ τ, 2 ≤ Fintype.card {i // π i = τ}) (θ : Params U) {p : ℝ}
    (hunif : ∀ τ, satP π k τ = p) :
    (satRD π k hk).Var (simpleEst (satRD π k hk) θ) =
      (1 - p) / (p * nU U) *
        ∑ τ, (Fintype.card {i // π i = τ} : ℝ) ^ 2 /
          (nU U * ((Fintype.card {i // π i = τ} : ℝ) - 1)) *
          popVar (fun i : {i // π i = τ} => infl (satRD π k hk) θ i) := by
  rw [var_simpleEst_satRD π k hk hk0 hn2 θ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [hunif τ, ← mul_assoc, div_mul_div_comm]
  congr 2
  ring

/-- **Uniform saturation is unbiased** (§8.0.3). If [every cluster has saturation
`p`](hyp:hunif) and [`k_τ > 0`](hyp:hk0), [the simple estimator is unbiased for TTE](goal). -/
theorem simpleEst_satRD_unbiased (π : U → C) (k : C → ℕ)
    (hk : ∀ τ, k τ ≤ Fintype.card {i // π i = τ}) (hk0 : ∀ τ, 0 < k τ) (θ : Params U) {p : ℝ}
    (hunif : ∀ τ, satP π k τ = p) :
    (satRD π k hk).E (simpleEst (satRD π k hk) θ) = tte θ := by
  have hP : ∀ τ, satP π k τ ≠ 0 := fun τ => by
    unfold satP
    have : (0 : ℝ) < k τ := by exact_mod_cast hk0 τ
    have : (0 : ℝ) < Fintype.card {i // π i = τ} := by exact_mod_cast lt_of_lt_of_le (hk0 τ) (hk τ)
    positivity
  refine simpleEst_unbiased _ θ (fun i => by rw [pr_satRD]; exact hP _) fun i j _ => ?_
  rw [pr_satRD, pr_satRD, hunif, hunif]

end Saturation

end YuAiroldiBorgsChayes
