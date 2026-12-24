module

public import ExperimentLib.Statistics.DesignBased.IIDSampling
public import ExperimentLib.Statistics.Regression.ControlVariate
public import Causalean.Experimentation.TwoStageInterference.Variance

/-!
# Control variates (CUPED) under independent sampling

The CUPED estimators of [deng2013] for users drawn independently from a finite superpopulation
`D` carrying potential outcomes `Y₁, Y₀` and a covariate with potential values `X₁, X₀`
(`X₁ = X₀` for a pre-experiment covariate).

## Main definitions

* `yCV`: the one-sample control-variate mean `Ȳ − θX̄ + θμ_X`.
* `deltaCV`: the two-arm control-variate delta `(Ȳ⁽ᵗ⁾ − θX̄⁽ᵗ⁾) − (Ȳ⁽ᶜ⁾ − θX̄⁽ᶜ⁾)` with a
  common `θ`; `deltaX` is the covariate delta.

## Main results

* `E_yCV`, `Var_yCV`, `Var_yCV_opt`: `yCV` is unbiased, `Var = Var(Y − θX)/n`, and at `θ*` it
  is `Var(Ȳ)(1 − ρ²)`.
* `E_deltaCV`, `deltaCV_unbiased`: `E Δcv = δ − θ (E X₁ − E X₀)`, unbiased when the covariate
  is unaffected by treatment.
* `Var_deltaCV`: `Var Δcv = Var(Y₁ − θX₁)/nt + Var(Y₀ − θX₀)/nc`.
* `deltaCV_opt`, `thetaStar_delta_eq`: the best common `θ` and its value from per-arm moments.
* `deltaCV_opt_equal`: with equal second moments across arms, the per-user optimum is the best
  common `θ` and `Var Δcv = Var Δ (1 − ρ²)`.

## Implementation notes

Moved from `Papers/DengXuKohaviWalker/Sampling.lean`; DengYuanTriggering uses these results too.
`ControlVariatePopulation.lean` has the versions for any probability space.

## References

* [deng2013]
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.Statistics.Regression

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

/-! ### One sample -/

/-- **Eq. (3).** The control-variate mean `Ŷcv = Ȳ − θX̄ + θμ_X`, for a fixed `θ` and the known
`μ_X = E X`. -/
noncomputable def yCV {n : ℕ} (Y X : Ω → ℝ) (θ μX : ℝ) (w : Fin n → Ω) : ℝ :=
  sampleMean Y w - θ * sampleMean X w + θ * μX

/-- §3.2.1: `Ŷcv` is unbiased for `E Y` for every fixed `θ`. -/
theorem E_yCV {n : ℕ} (hn : 0 < n) (Y X : Ω → ℝ) (θ : ℝ) :
    (iidDesign D n).E (yCV Y X θ (D.E X)) = D.E Y := by
  unfold yCV
  rw [FiniteDesign.E_add, FiniteDesign.E_sub, FiniteDesign.E_const_mul, FiniteDesign.E_const,
    E_sampleMean D hn, E_sampleMean D hn]
  ring

/-- §3.2.1: `var(Ŷcv) = var(Ȳ − θX̄) = var(Y − θX)/n`. -/
theorem Var_yCV {n : ℕ} (Y X : Ω → ℝ) (θ μX : ℝ) :
    (iidDesign D n).Var (yCV Y X θ μX) = D.Var (fun u => Y u - θ * X u) / n := by
  have h : ∀ w : Fin n → Ω, yCV Y X θ μX w = sampleMean (fun u => Y u - θ * X u) w + θ * μX :=
    fun w => by unfold yCV; rw [sampleMean_cv]
  rw [FiniteDesign.Var_congr _ h,
    Causalean.Experimentation.TwoStageInterference.FiniteDesign.Var_add_const,
    Var_sampleMean]

/-- **Eqs. (4)–(5).** At `θ* = cov(Y,X)/var X`, `var(Ŷcv) = var(Ȳ)(1 − ρ²)`, and no other
`θ` does better. -/
theorem Var_yCV_opt {n : ℕ} (Y X : Ω → ℝ) (μX : ℝ) (hY : 0 < D.Var Y) (hX : 0 < D.Var X) :
    (iidDesign D n).Var (yCV Y X (thetaStar D Y X) μX) =
        (iidDesign D n).Var (sampleMean Y) * (1 - corr D Y X ^ 2) ∧
      ∀ θ, (iidDesign D n).Var (yCV Y X (thetaStar D Y X) μX) ≤
        (iidDesign D n).Var (yCV Y X θ μX) := by
  refine ⟨?_, fun θ => ?_⟩
  · rw [Var_yCV, Var_sampleMean, Var_thetaStar_corr D Y X hY hX]; ring
  · rw [Var_yCV, Var_yCV]
    exact div_le_div_of_nonneg_right (thetaStar_optimal D Y X hX θ) (Nat.cast_nonneg n)

/-! ### Two arms -/

/-- **Eq. (7).** `Δcv = Ŷcv⁽ᵗ⁾ − Ŷcv⁽ᶜ⁾ = (Ȳ⁽ᵗ⁾ − θX̄⁽ᵗ⁾) − (Ȳ⁽ᶜ⁾ − θX̄⁽ᶜ⁾)` with a common `θ`
(the `θ E X` terms cancel). At `θ = 0` it is the plain delta `Δ`. -/
noncomputable def deltaCV {nt nc : ℕ} (Y₁ Y₀ X₁ X₀ : Ω → ℝ) (θ : ℝ)
    (w : Fin nt ⊕ Fin nc → Ω) : ℝ :=
  (meanT Y₁ w - θ * meanT X₁ w) - (meanC Y₀ w - θ * meanC X₀ w)

variable {nt nc : ℕ}

/-- **Eq. (7), §4.3, §5.3.** `E Δcv = (E Y₁ − E Y₀) − θ (E X₁ − E X₀)` for every fixed `θ`. -/
theorem E_deltaCV (hnt : 0 < nt) (hnc : 0 < nc) (Y₁ Y₀ X₁ X₀ : Ω → ℝ) (θ : ℝ) :
    (expDesign D nt nc).E (deltaCV Y₁ Y₀ X₁ X₀ θ) =
      (D.E Y₁ - D.E Y₀) - θ * (D.E X₁ - D.E X₀) := by
  unfold deltaCV
  rw [FiniteDesign.E_sub, FiniteDesign.E_sub, FiniteDesign.E_sub, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul, E_meanT D hnt, E_meanT D hnt, E_meanC D hnc, E_meanC D hnc]
  ring

/-- **Eq. (7).** With a covariate unaffected by treatment, `Δcv` is unbiased for
`δ = E Y₁ − E Y₀` for every fixed `θ`. -/
theorem deltaCV_unbiased (hnt : 0 < nt) (hnc : 0 < nc) (Y₁ Y₀ X : Ω → ℝ) (θ : ℝ) :
    (expDesign D nt nc).E (deltaCV Y₁ Y₀ X X θ) = D.E Y₁ - D.E Y₀ := by
  rw [E_deltaCV D hnt hnc]; ring

omit [Fintype Ω] in
/-- `Δcv` as a linear combination of single-draw functions. -/
lemma deltaCV_eq_lin (Y₁ Y₀ X₁ X₀ : Ω → ℝ) (θ : ℝ) (w : Fin nt ⊕ Fin nc → Ω) :
    deltaCV Y₁ Y₀ X₁ X₀ θ w =
      ∑ i, (Sum.elim (fun _ => 1 / (nt : ℝ)) (fun _ => -(1 / (nc : ℝ))) i) *
        (Sum.elim (fun _ u => Y₁ u - θ * X₁ u) (fun _ u => Y₀ u - θ * X₀ u) i) (w i) := by
  unfold deltaCV
  rw [← meanT_cv, ← meanC_cv, Fintype.sum_sum_type]
  unfold meanT meanC
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
  ring

/-- **§2.1, §3.2.2.** `var Δcv = var(Y₁ − θX₁)/nt + var(Y₀ − θX₀)/nc`. -/
theorem Var_deltaCV (Y₁ Y₀ X₁ X₀ : Ω → ℝ) (θ : ℝ) :
    (expDesign D nt nc).Var (deltaCV Y₁ Y₀ X₁ X₀ θ) =
      D.Var (fun u => Y₁ u - θ * X₁ u) / nt + D.Var (fun u => Y₀ u - θ * X₀ u) / nc := by
  rw [FiniteDesign.Var_congr _ (deltaCV_eq_lin Y₁ Y₀ X₁ X₀ θ)]
  unfold expDesign
  rw [FiniteDesign.Var_prod_linear_comb, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, neg_sq]
  rcases Nat.eq_zero_or_pos nt with h0 | ht <;> rcases Nat.eq_zero_or_pos nc with h1 | hc
  · subst h0; subst h1; simp
  · subst h0
    have : (nc : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    simp; field_simp
  · subst h1
    have : (nt : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    simp; field_simp
  · have : (nt : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    have : (nc : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp

/-- The covariate delta `X̄₁⁽ᵗ⁾ − X̄₀⁽ᶜ⁾`. -/
noncomputable def deltaX {nt nc : ℕ} (X₁ X₀ : Ω → ℝ) (w : Fin nt ⊕ Fin nc → Ω) : ℝ :=
  meanT X₁ w - meanC X₀ w

omit [Fintype Ω] in
lemma deltaCV_eq_sub (Y₁ Y₀ X₁ X₀ : Ω → ℝ) (θ : ℝ) (w : Fin nt ⊕ Fin nc → Ω) :
    deltaCV Y₁ Y₀ X₁ X₀ θ w = deltaCV Y₁ Y₀ X₁ X₀ 0 w - θ * deltaX X₁ X₀ w := by
  unfold deltaCV deltaX; ring

/-- **§3.2.2, exact form.** With a common `θ`, the best choice is `θ* = cov(Δ, Δ_X)/var Δ_X`,
and it gives `var Δcv = var Δ (1 − ρ_Δ²)` where `ρ_Δ = cor(Δ, Δ_X)` is the correlation of the
two deltas. -/
theorem deltaCV_opt (Y₁ Y₀ X₁ X₀ : Ω → ℝ)
    (hA : 0 < (expDesign D nt nc).Var (deltaCV Y₁ Y₀ X₁ X₀ 0))
    (hB : 0 < (expDesign D nt nc).Var (deltaX X₁ X₀)) :
    let E := expDesign D nt nc
    let A := deltaCV Y₁ Y₀ X₁ X₀ 0
    let B := deltaX (nt := nt) (nc := nc) X₁ X₀
    E.Var (deltaCV Y₁ Y₀ X₁ X₀ (thetaStar E A B)) = E.Var A * (1 - corr E A B ^ 2) ∧
      ∀ θ, E.Var (deltaCV Y₁ Y₀ X₁ X₀ (thetaStar E A B)) ≤ E.Var (deltaCV Y₁ Y₀ X₁ X₀ θ) := by
  intro E A B
  have h : ∀ θ, E.Var (deltaCV Y₁ Y₀ X₁ X₀ θ) = E.Var (fun w => A w - θ * B w) :=
    fun θ => E.Var_congr fun w => deltaCV_eq_sub Y₁ Y₀ X₁ X₀ θ w
  refine ⟨?_, fun θ => ?_⟩
  · rw [h]; exact Var_thetaStar_corr E A B hA hB
  · rw [h, h]; exact thetaStar_optimal E A B hB θ

/-- The best common `θ` from per-arm moments:
`θ* = (cov(Y₁,X₁)/nt + cov(Y₀,X₀)/nc) / (var X₁/nt + var X₀/nc)`. -/
theorem thetaStar_delta_eq (Y₁ Y₀ X₁ X₀ : Ω → ℝ) :
    thetaStar (expDesign D nt nc) (deltaCV Y₁ Y₀ X₁ X₀ 0) (deltaX X₁ X₀) =
      (D.Cov Y₁ X₁ / nt + D.Cov Y₀ X₀ / nc) / (D.Var X₁ / nt + D.Var X₀ / nc) := by
  set E := expDesign D nt nc
  have hV : ∀ θ, E.Var (fun w => deltaCV Y₁ Y₀ X₁ X₀ 0 w - θ * deltaX X₁ X₀ w) =
      D.Var (fun u => Y₁ u - θ * X₁ u) / nt + D.Var (fun u => Y₀ u - θ * X₀ u) / nc := by
    intro θ
    rw [← Var_deltaCV]
    exact E.Var_congr fun w => (deltaCV_eq_sub Y₁ Y₀ X₁ X₀ θ w).symm
  have h0 := hV 0
  have h1 := hV 1
  have h2 := hV (-1)
  rw [Var_cv, Var_cv D Y₁, Var_cv D Y₀] at h0 h1 h2
  have hcov : E.Cov (deltaCV Y₁ Y₀ X₁ X₀ 0) (deltaX X₁ X₀) =
      D.Cov Y₁ X₁ / nt + D.Cov Y₀ X₀ / nc := by
    linear_combination (h2 - h1) / 4
  have hvar : E.Var (deltaX X₁ X₀) = D.Var X₁ / nt + D.Var X₀ / nc := by
    linear_combination (h1 + h2 - 2 * h0) / 2
  unfold thetaStar
  rw [hcov, hvar]

/-- **§3.2.2, equal second moments.** If treatment leaves `var Y` and `cov(Y, X)` unchanged and
the covariate is pre-experiment, the per-user optimum `θ* = cov(Y₀,X)/var X` is also the best
common `θ`, and `var Δcv = var Δ (1 − ρ²)` with `ρ = cor(Y₀, X) = cor(Y₁, X)`. -/
theorem deltaCV_opt_equal (hnt : 0 < nt) (hnc : 0 < nc) (Y₁ Y₀ X : Ω → ℝ)
    (hV : D.Var Y₁ = D.Var Y₀) (hC : D.Cov Y₁ X = D.Cov Y₀ X)
    (hY : 0 < D.Var Y₀) (hX : 0 < D.Var X) :
    (expDesign D nt nc).Var (deltaCV Y₁ Y₀ X X (thetaStar D Y₀ X)) =
        (expDesign D nt nc).Var (deltaCV Y₁ Y₀ X X 0) * (1 - corr D Y₀ X ^ 2) ∧
      ∀ θ, (expDesign D nt nc).Var (deltaCV Y₁ Y₀ X X (thetaStar D Y₀ X)) ≤
        (expDesign D nt nc).Var (deltaCV Y₁ Y₀ X X θ) := by
  have hsame : ∀ θ, D.Var (fun u => Y₁ u - θ * X u) = D.Var (fun u => Y₀ u - θ * X u) := by
    intro θ; rw [Var_cv, Var_cv, hV, hC]
  have hform : ∀ θ, (expDesign D nt nc).Var (deltaCV Y₁ Y₀ X X θ) =
      (1 / nt + 1 / nc) * D.Var (fun u => Y₀ u - θ * X u) := by
    intro θ; rw [Var_deltaCV, hsame]; ring
  have hpos : 0 ≤ (1 / (nt : ℝ) + 1 / nc) := by positivity
  refine ⟨?_, fun θ => ?_⟩
  · rw [hform, hform, Var_thetaStar_corr D Y₀ X hY hX]
    have : D.Var (fun u => Y₀ u - 0 * X u) = D.Var Y₀ := D.Var_congr fun u => by ring
    rw [this]; ring
  · rw [hform, hform]
    exact mul_le_mul_of_nonneg_left (thetaStar_optimal D Y₀ X hX θ) hpos

end ExperimentLib.Statistics.Regression
