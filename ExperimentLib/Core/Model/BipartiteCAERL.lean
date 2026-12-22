module

public import ExperimentLib.Core.Model.BipartiteVarianceEst

/-!
# Covariate-adjusted ERL

The normalized exposure `ψᵢ = (xᵢ − E xᵢ)/Var xᵢ` writes the ERL term as `τ̂ᵢ = Yᵢ ψᵢ`. For a
covariate `f` fixed before assignment and a fixed coefficient `λ`, the covariate-adjusted ERL
estimator (CA-ERL) is `τ̂(λ) = (1/n) ∑ᵢ (Yᵢ − λ fᵢ) ψᵢ = τ̂ − λ τ̂_f`: the control-variate
(CUPED) adjustment of [deng2013] applied to ERL.

## Main definitions

* `psi`: the normalized exposure.
* `caerl`, `tauF`: the CA-ERL estimator and the covariate estimator `τ̂_f`.

## Main results

* `caerl_eq`: `τ̂(λ) = τ̂ − λ τ̂_f`.
* `E_tauF`, `caerl_unbiased`: `E[τ̂_f] = 0`, so CA-ERL is unbiased for the mean slope under
  the linear exposure-response model.

## Implementation notes

`Results/Bipartite/CupedVar.lean` gives an unbiased variance estimator for CA-ERL. The namespace
is `Bipartite`.
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace Bipartite

variable {Ω O : Type*} [Fintype Ω] [Fintype O]

section General

variable (P : FiniteDesign Ω)

/-- Covariance with a constant is zero. -/
lemma Cov_const_right (X : Ω → ℝ) (c : ℝ) : P.Cov X (fun _ => c) = 0 := by
  unfold FiniteDesign.Cov
  rw [P.E_const]
  simp

variable (X : O → Ω → ℝ)

/-- The [normalized exposure](goal) `ψᵢ = (xᵢ − E xᵢ)/Var xᵢ`. -/
noncomputable def psi (i : O) (z : Ω) : ℝ := (X i z - P.E (X i)) / P.Var (X i)

omit [Fintype O] in
lemma tauI_eq_mul_psi (Y : O → Ω → ℝ) (i : O) (z : Ω) :
    tauI P X Y i z = Y i z * psi P X i z := by
  unfold tauI psi; ring

/-- The [CA-ERL estimator](goal) `τ̂(λ) = (1/n) ∑ᵢ (Yᵢ − λ fᵢ) ψᵢ` for [a fixed
covariate `f`](hyp:f) and [a fixed coefficient `lam`](hyp:lam). -/
noncomputable def caerl (Y : O → Ω → ℝ) (f : O → ℝ) (lam : ℝ) (z : Ω) : ℝ :=
  (1 / (Fintype.card O : ℝ)) * ∑ i, (Y i z - lam * f i) * psi P X i z

/-- The [covariate estimator](goal) `τ̂_f = (1/n) ∑ᵢ fᵢ ψᵢ`: ERL applied to `f`. -/
noncomputable def tauF (f : O → ℝ) : Ω → ℝ := erl P X (fun i _ => f i)

/-- CA-ERL is `τ̂ERL − λ τ̂_f`. -/
lemma caerl_eq (Y : O → Ω → ℝ) (f : O → ℝ) (lam : ℝ) (z : Ω) :
    caerl P X Y f lam z = erl P X Y z - lam * tauF P X f z := by
  unfold caerl tauF erl
  simp_rw [tauI_eq_mul_psi, sub_mul, Finset.sum_sub_distrib, mul_assoc lam, ← Finset.mul_sum]
  ring

/-- For a covariate fixed before assignment, `E[τ̂_f] = 0`. -/
theorem E_tauF (f : O → ℝ) : P.E (tauF P X f) = 0 := by
  unfold tauF erl
  rw [P.E_const_mul, P.E_sum]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
  have h : tauI P X (fun i _ => f i) i =
      fun z => (f i * (X i z - P.E (X i))) * (P.Var (X i))⁻¹ :=
    funext fun _ => div_eq_mul_inv _ _
  rw [h, P.E_mul_const, E_mul_centered P (X i) fun _ => f i, Cov_const_right, zero_mul]

/-- With `λ` and `f` fixed, CA-ERL is unbiased for the mean slope (the ATTE)
under the linear exposure-response model and positive exposure variances. -/
theorem caerl_unbiased (α β : O → ℝ) (f : O → ℝ) (lam : ℝ) (hV : ∀ i, P.Var (X i) ≠ 0) :
    P.E (caerl P X (linY X α β) f lam) = (1 / (Fintype.card O : ℝ)) * ∑ i, β i := by
  have h : caerl P X (linY X α β) f lam =
      fun z => erl P X (linY X α β) z - lam * tauF P X f z := by
    funext z; exact caerl_eq P X _ f lam z
  rw [h, P.E_sub, P.E_const_mul, E_tauF, mul_zero, sub_zero]
  exact E_erl_linear P X α β hV

end General

end Bipartite
