/-
Stratification on a finite design (Deng, Xu, Kohavi & Walker 2013, §3.1.1, eq. (2), and
Appendix A). `Paper.lean` tags the Appendix A results from this file; for §3.1.1 and eq. (2) it
tags the versions for any probability space, in `PopulationStrata.lean`.

- `Var_total`: the between/within decomposition `var Y = ∑ₖ wₖσₖ² + ∑ₖ wₖ(μₖ − μ)²` behind the
  §3.1.1 display, on any finite distribution.
- `stratDesign`, `yStrat`, `E_yStrat`, `Var_yStrat`, `Var_yStrat_prop`: eq. (2) under stratified
  sampling with fixed `nₖ` draws from each stratum. It is unbiased, its variance is
  `∑ₖ wₖ² σₖ²/nₖ`, and under proportional allocation `nₖ = n wₖ` it is `∑ₖ wₖ σₖ²/n`.
- `strat_display`: the §3.1.1 display, `var(Ȳ) = ∑ₖ (wₖ/n)σₖ² + ∑ₖ (wₖ/n)(μₖ − μ)² ≥ var(Ŷstrat)`.
- `appA_cv_eq_strat`, `appA_normal_eqs`, `appA_binary_theta`: Appendix A. With strata indicators
  as control variates and coefficients `θₖ = Ȳₖ − Ȳ₀`, `Ŷcv = Ŷstrat` exactly; those
  coefficients solve the least-squares normal equations; and for a binary covariate
  `ĉov(Y, X)/v̂ar(X) = Ȳ₁ − Ȳ₀`. Moments are taken under any finite distribution, in particular
  the empirical distribution of a sample (Foundations `uniformDesign`).
-/
module

public import ExperimentLib.Papers.DengXuKohaviWalker.Sampling
public import ExperimentLib.Statistics.DesignBased.Conditional
public import ExperimentLib.Statistics.DesignBased.Reweight

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased
open ExperimentLib.Statistics.Regression (thetaStar)

namespace ExperimentLib
namespace DengXuKohaviWalker

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)
variable {K : Type*} [Fintype K] [DecidableEq K] (Y : Ω → ℝ) (S : Ω → K)

/-- The stratum weight `wₖ = P(S = k)`. -/
noncomputable def wt (k : K) : ℝ := ∑ z ∈ univ.filter (fun z => S z = k), D.p z

/-- The within-stratum second moment `wₖσₖ² = E[(Y − μₖ)² 1{S = k}]`. -/
noncomputable def within (k : K) : ℝ :=
  ∑ z ∈ univ.filter (fun z => S z = k), D.p z * (Y z - condMean D Y S k) ^ 2

omit [Fintype K] in
lemma wt_nonneg (k : K) : 0 ≤ wt D S k := Finset.sum_nonneg fun z _ => D.p_nonneg z

lemma sum_wt : ∑ k, wt D S k = 1 := by
  unfold wt; rw [Finset.sum_fiberwise, D.p_sum]

/-- Expectations split over strata. -/
lemma E_fiber (F : Ω → ℝ) :
    D.E F = ∑ k, ∑ z ∈ univ.filter (fun z => S z = k), D.p z * F z := by
  unfold FiniteDesign.E; rw [Finset.sum_fiberwise]

/-- `μ = ∑ₖ wₖ μₖ`. -/
lemma E_eq_sum_wt_condMean : D.E Y = ∑ k, wt D S k * condMean D Y S k := by
  rw [E_fiber D S]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := fiber_resid D Y S k
  unfold wt; linarith

/-- **§3.1.1, the decomposition.** `var Y = ∑ₖ wₖσₖ² + ∑ₖ wₖ(μₖ − μ)²`. -/
theorem Var_total :
    D.Var Y = ∑ k, within D Y S k + ∑ k, wt D S k * (condMean D Y S k - D.E Y) ^ 2 := by
  have h := Var_sub_fun D Y S (fun _ => 0)
  simp only [sub_zero] at h
  have hE : D.E (fun z => condMean D Y S (S z)) = D.E Y := by
    have := E_resid D Y S; rw [D.E_sub] at this; linarith
  have h1 : D.Var (fun z => Y z - condMean D Y S (S z)) = ∑ k, within D Y S k := by
    unfold FiniteDesign.Var; rw [E_resid, E_fiber D S]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z hz => ?_
    simp only [(Finset.mem_filter.1 hz).2, sub_zero]
  have h2 : D.Var (fun z => condMean D Y S (S z)) =
      ∑ k, wt D S k * (condMean D Y S k - D.E Y) ^ 2 := by
    unfold FiniteDesign.Var; rw [hE, E_fiber D S]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold wt; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [(Finset.mem_filter.1 hz).2]
  rw [h, h1, h2]

/-! ### Stratified sampling, eq. (2) -/

omit [Fintype K] in
/-- `P(S = k) = wₖ`. -/
lemma Pr_eq_wt (k : K) : D.Pr (fun z => S z = k) = wt D S k := by
  unfold FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind wt
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]

omit [Fintype K] in
/-- A stratum with nonzero weight has positive probability. -/
lemma wt_pos (k : K) (hk : wt D S k ≠ 0) : 0 < D.Pr (fun z => S z = k) := by
  rw [Pr_eq_wt]; exact lt_of_le_of_ne (wt_nonneg D S k) (Ne.symm hk)

/-- The conditional distribution of `D` given `S = k`: `condOnDesign` on the event `S = k`. -/
noncomputable def condDesign (k : K) (hk : wt D S k ≠ 0) : FiniteDesign Ω :=
  condOnDesign D (fun z => S z = k) (wt_pos D S k hk)

omit [Fintype K] in
lemma E_condDesign (k : K) (hk : wt D S k ≠ 0) (F : Ω → ℝ) :
    (condDesign D S k hk).E F =
      (∑ z ∈ univ.filter (fun z => S z = k), D.p z * F z) / wt D S k := by
  rw [condDesign, E_condOnDesign, Pr_eq_wt]
  congr 1
  unfold FiniteDesign.E FiniteDesign.ind
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]

omit [Fintype K] in
/-- `E(Y | S = k) = μₖ`. -/
lemma E_cond (k : K) (hk : wt D S k ≠ 0) : (condDesign D S k hk).E Y = condMean D Y S k := by
  rw [E_condDesign]; rfl

omit [Fintype K] in
/-- `var(Y | S = k) = σₖ²`, with `wₖσₖ² = within k`. -/
lemma Var_cond (k : K) (hk : wt D S k ≠ 0) :
    (condDesign D S k hk).Var Y = within D Y S k / wt D S k := by
  unfold FiniteDesign.Var; rw [E_cond, E_condDesign]; rfl

/-- Stratified sampling: `nₖ` independent draws from each stratum `k`. -/
noncomputable def stratDesign (hw : ∀ k, wt D S k ≠ 0) (nk : K → ℕ) :
    FiniteDesign ((i : Σ k, Fin (nk k)) → Ω) :=
  prodDesign (α := fun _ => Ω) (fun i : Σ k, Fin (nk k) => condDesign D S i.1 (hw i.1))

/-- **Eq. (2).** `Ŷstrat = ∑ₖ wₖ Ȳₖ`, with `Ȳₖ` the mean of the `nₖ` draws from stratum `k`. -/
noncomputable def yStrat {nk : K → ℕ} (w : (i : Σ k, Fin (nk k)) → Ω) : ℝ :=
  ∑ k, wt D S k * ((1 / (nk k : ℝ)) * ∑ j, Y (w ⟨k, j⟩))

lemma yStrat_eq_lin {nk : K → ℕ} (w : (i : Σ k, Fin (nk k)) → Ω) :
    yStrat D Y S w = ∑ i : Σ k, Fin (nk k), (wt D S i.1 / (nk i.1 : ℝ)) * Y (w i) := by
  unfold yStrat
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Eq. (2)** is unbiased: `E Ŷstrat = ∑ₖ wₖμₖ = E Y`. -/
theorem E_yStrat (hw : ∀ k, wt D S k ≠ 0) {nk : K → ℕ} (hn : ∀ k, 0 < nk k) :
    (stratDesign D S hw nk).E (yStrat D Y S) = D.E Y := by
  rw [E_eq_sum_wt_condMean D Y S]
  unfold yStrat stratDesign
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [FiniteDesign.E_prod_apply (α := fun _ => Ω)
    (fun i : Σ k, Fin (nk k) => condDesign D S i.1 (hw i.1)) _ Y, E_cond,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (nk k : ℝ) ≠ 0 := by exact_mod_cast (hn k).ne'
  field_simp

/-- `var Ŷstrat = ∑ₖ wₖ² σₖ²/nₖ` (written `∑ₖ nₖ (wₖ/nₖ)² σₖ²`). -/
theorem Var_yStrat (hw : ∀ k, wt D S k ≠ 0) (nk : K → ℕ) :
    (stratDesign D S hw nk).Var (yStrat D Y S) =
      ∑ k, (nk k : ℝ) * (wt D S k / nk k) ^ 2 * (within D Y S k / wt D S k) := by
  rw [FiniteDesign.Var_congr _ (yStrat_eq_lin D Y S)]
  unfold stratDesign
  rw [FiniteDesign.Var_prod_linear_comb (α := fun _ => Ω)
    (fun i : Σ k, Fin (nk k) => condDesign D S i.1 (hw i.1))
    (fun i => wt D S i.1 / (nk i.1 : ℝ)) (fun _ => Y), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Var_cond, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **§3.1.1, proportional allocation.** With `nₖ = n wₖ`, `var Ŷstrat = ∑ₖ wₖσₖ²/n`. -/
theorem Var_yStrat_prop (hw : ∀ k, wt D S k ≠ 0) (nk : K → ℕ) (n : ℕ) (hn : 0 < n)
    (hprop : ∀ k, (nk k : ℝ) = n * wt D S k) :
    (stratDesign D S hw nk).Var (yStrat D Y S) = (∑ k, within D Y S k) / n := by
  rw [Var_yStrat, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hprop k]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have := hw k
  field_simp

/-- **§3.1.1, the display.** For `n` independent draws, `var(Ȳ) = ∑ₖ (wₖ/n)σₖ² +
∑ₖ (wₖ/n)(μₖ − μ)²`, which is at least `∑ₖ (wₖ/n)σₖ² = var(Ŷstrat)` under proportional
allocation. -/
theorem strat_display (hw : ∀ k, wt D S k ≠ 0) (nk : K → ℕ) (n : ℕ) (hn : 0 < n)
    (hprop : ∀ k, (nk k : ℝ) = n * wt D S k) :
    (iidDesign D n).Var (sampleMean Y) =
        ∑ k, within D Y S k / n + ∑ k, wt D S k / n * (condMean D Y S k - D.E Y) ^ 2 ∧
      (stratDesign D S hw nk).Var (yStrat D Y S) ≤ (iidDesign D n).Var (sampleMean Y) := by
  have hV : (iidDesign D n).Var (sampleMean Y) =
      ∑ k, within D Y S k / n + ∑ k, wt D S k / n * (condMean D Y S k - D.E Y) ^ 2 := by
    rw [Var_sampleMean, Var_total D Y S, add_div, Finset.sum_div, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨hV, ?_⟩
  rw [hV, Var_yStrat_prop D Y S hw nk n hn hprop, Finset.sum_div]
  have : 0 ≤ ∑ k, wt D S k / n * (condMean D Y S k - D.E Y) ^ 2 :=
    Finset.sum_nonneg fun k _ =>
      mul_nonneg (div_nonneg (wt_nonneg D S k) (Nat.cast_nonneg n)) (sq_nonneg _)
  linarith

/-! ### Appendix A: control variates with stratum indicators -/

/-- The post-stratified mean `∑ₖ wₖ Ȳₖ` for given stratum weights `w`. -/
noncomputable def yStratHat (w : K → ℝ) : ℝ := ∑ k, w k * condMean D Y S k

/-- The control-variate mean with the stratum indicators `1{S = k}` as control variates, their
known means `wₖ`, and coefficients `θₖ`: `Ȳ − ∑ₖ θₖ (p̂ₖ − wₖ)`. -/
noncomputable def yCVHat (w θ : K → ℝ) : ℝ := D.E Y - ∑ k, θ k * (wt D S k - w k)

/-- **Appendix A.** With `θₖ = Ȳₖ − Ȳ_{k₀}` (zero for the base stratum `k₀`, so only `K − 1`
indicators enter), the control-variate mean equals the post-stratified mean, for any weights
summing to one. -/
theorem appA_cv_eq_strat (w : K → ℝ) (hw : ∑ k, w k = 1) (k₀ : K) :
    yCVHat D Y S w (fun k => condMean D Y S k - condMean D Y S k₀) = yStratHat D Y S w := by
  unfold yCVHat yStratHat
  have key : ∀ k, wt D S k * condMean D Y S k -
      (condMean D Y S k - condMean D Y S k₀) * (wt D S k - w k) =
        w k * condMean D Y S k + condMean D Y S k₀ * (wt D S k - w k) := fun k => by ring
  rw [E_eq_sum_wt_condMean D Y S, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun k _ => key k, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, sum_wt, hw, sub_self, mul_zero, add_zero]

/-- **Appendix A, the coefficients are least squares.** The intercept `Ȳ_{k₀}` and
`θₖ = Ȳₖ − Ȳ_{k₀}` give fitted values `Ȳ_{S i}`, and the residuals are orthogonal to the
constant and to every indicator `1{S = k}`: these are the normal equations of the regression
of `Y` on the indicators. -/
theorem appA_normal_eqs (k₀ : K) :
    (∀ z, condMean D Y S k₀ +
        ∑ k, (condMean D Y S k - condMean D Y S k₀) * (if S z = k then 1 else 0) =
          condMean D Y S (S z)) ∧
      D.E (fun z => Y z - condMean D Y S (S z)) = 0 ∧
      ∀ k, D.E (fun z => (Y z - condMean D Y S (S z)) * (if S z = k then 1 else 0)) = 0 := by
  refine ⟨fun z => ?_, E_resid D Y S, fun k => ?_⟩
  · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  · exact E_resid_mul D Y S (fun v => if v = k then 1 else 0)

/-- **Appendix A, binary covariate.** For `X = 1{S = true}` with both strata of positive weight,
`θ̂ = ĉov(Y, X)/v̂ar(X) = Ȳ₁ − Ȳ₀`. -/
theorem appA_binary_theta (S : Ω → Bool) (h1 : wt D S true ≠ 0) (h0 : wt D S false ≠ 0) :
    thetaStar D Y (fun z => if S z = true then 1 else 0) =
      condMean D Y S true - condMean D Y S false := by
  set X : Ω → ℝ := fun z => if S z = true then 1 else 0 with hXdef
  have hsum : wt D S true + wt D S false = 1 := by
    have := sum_wt D S; rwa [Fintype.sum_bool] at this
  have hEY : D.E Y = wt D S true * condMean D Y S true + wt D S false * condMean D Y S false := by
    rw [E_eq_sum_wt_condMean D Y S, Fintype.sum_bool]
  have hEX : D.E X = wt D S true := by
    unfold FiniteDesign.E wt; rw [hXdef]
    simp only [mul_ite, mul_one, mul_zero]; rw [← Finset.sum_filter]
  have hEX2 : D.E (fun z => X z ^ 2) = wt D S true := by
    rw [← hEX]; exact D.E_congr fun z => by rw [hXdef]; beta_reduce; split_ifs <;> norm_num
  have hEYX : D.E (fun z => Y z * X z) = wt D S true * condMean D Y S true := by
    have := fiber_resid D Y S true
    unfold FiniteDesign.E; rw [hXdef]
    simp only [mul_ite, mul_one, mul_zero]; rw [← Finset.sum_filter]
    unfold wt at *; linarith
  unfold thetaStar
  rw [D.Cov_eq, D.Var_eq, hEYX, hEY, hEX, hEX2]
  have hf : wt D S false = 1 - wt D S true := by linarith
  rw [hf] at h0 ⊢
  have h0' : (1 : ℝ) - wt D S true ≠ 0 := h0
  have hden : wt D S true - wt D S true ^ 2 ≠ 0 := by
    have : wt D S true - wt D S true ^ 2 = wt D S true * (1 - wt D S true) := by ring
    rw [this]; exact mul_ne_zero h1 h0'
  field_simp
  ring

end DengXuKohaviWalker
end ExperimentLib
