/-
C3: an unbiased variance estimator for covariate-adjusted ERL (CUPED-ERL).

For a pre-assignment covariate `f` and a coefficient `λ`, CA-ERL is ERL applied to the
residualized outcome `Y − λ f` (`erl_resid`). Under the linear exposure-response model that
outcome is again linear (`αᵢ − λ fᵢ + βᵢ xᵢ`), so Harshaw et al.'s variance estimator (Thm 5.1,
`varHat_unbiased`) applies to it unchanged:
- `varHat_resid_unbiased`: `E[V̂(Y − λf)] = V[τ̂ − λ τ̂_f]` for every fixed `λ`.
- `covHat_polar_unbiased`: `Ĉov = (V̂(Y+f) − V̂(Y−f))/4` is unbiased for `Cov(τ̂, τ̂_f)`, which
  gives a plug-in `λ̂` (the code uses `Ĉov / V̂(f)`) for the optimal
  `λ* = Cov(τ̂, τ̂_f)/V[τ̂_f]` that does not assume the sharp null.
- `Var_tauF_eq`: `V[τ̂_f] = (1/n²) ∑ᵢⱼ fᵢ fⱼ Cov(ψᵢ, ψⱼ)` is known exactly (no estimation).
- `cupedVar_unbiased`: the variant `V̂(Y) − 2λĈov + λ² V[τ̂_f]` (exact `V[τ̂_f]`) is also
  unbiased for `V[τ̂ − λ τ̂_f]`. The code (`bipex.estimators.cuped_erl` in `bipartite-experiments`)
  uses `V̂(Y − λf)` instead (`varHat_resid_unbiased`), which is exactly zero when `Y = λf`.
All results assume the normal equations are solvable for every pair (Thm 5.1's setting); with
degenerate pairs the Prop 5.2 fallback makes each `V̂` conservative instead (B5).
-/
module

public import ExperimentLib.Core.Model.BipartiteCAERL
public import ExperimentLib.Statistics.Regression.ControlVariate

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace Bipartite

open ExperimentLib.Statistics.Regression (Var_cv)

variable {Ω O : Type*} [Fintype Ω] [Fintype O]
variable (P : FiniteDesign Ω) (X : O → Ω → ℝ) (α β f : O → ℝ)

/-- ERL on residualized outcomes is CA-ERL: `τ̂(Y − λf) = τ̂(Y) − λ τ̂_f`. -/
lemma erl_resid (lam : ℝ) (z : Ω) :
    erl P X (linY X (fun i => α i - lam * f i) β) z =
      erl P X (linY X α β) z - lam * tauF P X f z := by
  rw [← caerl_eq]
  unfold erl caerl linY
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tauI_eq_mul_psi]
  ring

variable (a b c : O → O → ℝ) (hS : ∀ i j, Solves P X i j (a i j) (b i j) (c i j))
  (hV : ∀ i, P.Var (X i) ≠ 0)
include hS hV

/-- For every fixed `λ`, Harshaw's estimator on `Y − λf` is unbiased for `V[τ̂ − λ τ̂_f]`. -/
theorem varHat_resid_unbiased (lam : ℝ) :
    P.E (varHat P X (linY X (fun i => α i - lam * f i) β) a b c) =
      P.Var (fun z => erl P X (linY X α β) z - lam * tauF P X f z) := by
  rw [varHat_unbiased P X _ β a b c hS hV]
  exact P.Var_congr fun z => erl_resid P X α β f lam z

/-- **Polarization.** `(V̂(Y+f) − V̂(Y−f))/4` is unbiased for `Cov(τ̂, τ̂_f)`. -/
theorem covHat_polar_unbiased :
    P.E (fun z => (varHat P X (linY X (fun i => α i - (-1) * f i) β) a b c z
        - varHat P X (linY X (fun i => α i - 1 * f i) β) a b c z) / 4) =
      P.Cov (erl P X (linY X α β)) (tauF P X f) := by
  have h1 := varHat_resid_unbiased P X α β f a b c hS hV (-1)
  have h2 := varHat_resid_unbiased P X α β f a b c hS hV 1
  simp_rw [div_eq_mul_inv]
  rw [P.E_mul_const, P.E_sub, h1, h2, Var_cv, Var_cv]
  ring

omit hS hV in
/-- `V[τ̂_f]` is a known design quantity: `(1/n²) ∑ᵢⱼ fᵢ fⱼ Cov(ψᵢ, ψⱼ)`. -/
theorem Var_tauF_eq :
    P.Var (tauF P X f) = (1 / (Fintype.card O : ℝ)) ^ 2 *
      ∑ i, ∑ j, f i * f j * P.Cov (psi P X i) (psi P X j) := by
  have h : tauF P X f = fun z => (1 / (Fintype.card O : ℝ)) * ∑ i, f i * psi P X i z := by
    funext z
    unfold tauF erl
    congr 1
    exact Finset.sum_congr rfl fun i _ => tauI_eq_mul_psi P X _ i z
  rw [h, P.Var_const_mul, P.Var_linear_comb]

/-- **The exact-`V_f` variant.** For every fixed `λ`,
`V̂(Y) − 2λ Ĉov + λ² V[τ̂_f]` is unbiased for `V[τ̂ − λ τ̂_f]`. -/
theorem cupedVar_unbiased (lam : ℝ) :
    P.E (fun z => varHat P X (linY X α β) a b c z
        - 2 * lam * ((varHat P X (linY X (fun i => α i - (-1) * f i) β) a b c z
            - varHat P X (linY X (fun i => α i - 1 * f i) β) a b c z) / 4)
        + lam ^ 2 * P.Var (tauF P X f)) =
      P.Var (fun z => erl P X (linY X α β) z - lam * tauF P X f z) := by
  have h0 := varHat_unbiased P X α β a b c hS hV
  have hc := covHat_polar_unbiased P X α β f a b c hS hV
  rw [P.E_add, P.E_sub, P.E_const_mul, hc, h0, P.E_const, Var_cv]

end Bipartite
