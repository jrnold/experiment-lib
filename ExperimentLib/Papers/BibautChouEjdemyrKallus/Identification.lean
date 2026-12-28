/-
Identification results of Bibaut, Chou, Ejdemyr & Kallus (arXiv:2402.17637v2), Section 3: what
the OLS and TLS parameters of the scatterplot of true ATEs equal under linear structural models.
All statements are deterministic: they concern the `K` true ATE vectors, not their estimates.

* `covK`: the empirical covariance over the `K` experiments (divisor `K`), as in `Λ_K`.
* `theta1_eq_of_linear` (§3.1): with no direct effects (`τ_Y(t) = τ_S(t)ᵀβ`), `θ₁(Λ_K) = β`.
* `lam_kernel_iff`, `theta2_eq_of_linear` (§3.1): then `Λ_K γ = 0` exactly when
  `γ_S = −γ_Y β`, so every TLS eigenvector at `κ = 0` gives `θ₂,Ψ(Λ_K) = β`, for every `Ψ`.
* `theta1_eq_add` (§3.2): with direct effects `π_Y`, `θ₁(Λ_K) = β + Λ_SS⁻¹ Cov_K(Π_S, π_Y)`, so
  `θ₁ = β` iff the direct effects are uncorrelated with the first stage (`theta1_eq_iff`).
* `inside_counterexample` (§3.2): the paper's INSIDE condition `π_Yᵀ Π_S = 0` (uncentred
  orthogonality) does not give `θ₁ = β`: `K = 3`, `Π_S = (1, 2, 3)`, `π_Y = (2, −1, 0)`,
  `θ₁ = β − 1`.
* `lam_inside` (§3.2): under centred INSIDE the printed block form of `Λ_K` holds.
* `proxy_no_direct`, `proxy_mediated` (§3.1–3.2): the substitution of `θ = β` in the effects of a
  new experiment. `surrogate_index` and `mediated_ate` (`Structural.lean`) prove the paper's
  claims from the structural model.
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators
open Finset Matrix

namespace ExperimentLib
namespace BibautChouEjdemyrKallus

variable {K k : ℕ}

/-- [The empirical covariance over the `K` experiments](goal), with divisor `K` as in `Λ_K`. -/
noncomputable def covK (f g : Fin K → ℝ) : ℝ :=
  (1 / K) * ∑ t, f t * g t - ((1 / K) * ∑ t, f t) * ((1 / K) * ∑ t, g t)

lemma covK_comm (f g : Fin K → ℝ) : covK f g = covK g f := by
  unfold covK; simp only [mul_comm (f _)]; ring

lemma covK_add_right (f g h : Fin K → ℝ) :
    covK f (fun t => g t + h t) = covK f g + covK f h := by
  unfold covK; simp only [mul_add, Finset.sum_add_distrib]; ring

/-- `Cov_K(f, g) = K⁻¹ ∑ₜ (f(t) − f̄) g(t)`. -/
lemma covK_eq (f g : Fin K → ℝ) :
    covK f g = (1 / K) * ∑ t, (f t - (1 / K) * ∑ s, f s) * g t := by
  unfold covK
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

lemma covK_sum_right (f : Fin K → ℝ) (g : Fin K → Fin k → ℝ) (β : Fin k → ℝ) :
    covK f (fun t => ∑ i, g t i * β i) = ∑ i, covK f (fun t => g t i) * β i := by
  simp only [covK_eq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_; ring

lemma covK_add_add (g π : Fin K → ℝ) :
    covK (fun t => g t + π t) (fun t => g t + π t)
      = covK g g + 2 * covK g π + covK π π := by
  rw [covK_add_right, covK_comm _ g, covK_comm _ π, covK_add_right, covK_add_right,
    covK_comm π g]
  ring

/-- `Λ_SS,K`: the covariance matrix of the true ATEs on the secondary metrics. -/
noncomputable def lamSS (τS : Fin K → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => covK (fun t => τS t i) (fun t => τS t j)

/-- `Λ_SY,K`: the covariances of the true ATEs on the secondary metrics with the ATE on `Y`. -/
noncomputable def lamSY (τS : Fin K → Fin k → ℝ) (τY : Fin K → ℝ) : Fin k → ℝ :=
  fun i => covK (fun t => τS t i) τY

/-- `Λ_YY,K`. -/
noncomputable def lamYY (τY : Fin K → ℝ) : ℝ := covK τY τY

/-- [The OLS parameter](goal) `θ₁(Λ_K) = Λ_SS,K⁻¹ Λ_SY,K`. -/
noncomputable def theta1 (τS : Fin K → Fin k → ℝ) (τY : Fin K → ℝ) : Fin k → ℝ :=
  (lamSS τS)⁻¹ *ᵥ lamSY τS τY

/-- `Cov_K(Sβ, Sβ) = βᵀ Λ_SS,K β`. -/
lemma covK_quad (τS : Fin K → Fin k → ℝ) (β : Fin k → ℝ) :
    covK (fun t => ∑ i, τS t i * β i) (fun t => ∑ i, τS t i * β i)
      = β ⬝ᵥ (lamSS τS *ᵥ β) := by
  rw [covK_sum_right]
  simp only [dotProduct, mulVec, lamSS]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covK_comm, covK_sum_right, mul_comm]

lemma lamSY_linear (τS : Fin K → Fin k → ℝ) (β : Fin k → ℝ) (π : Fin K → ℝ) :
    lamSY τS (fun t => ∑ i, τS t i * β i + π t)
      = lamSS τS *ᵥ β + lamSY τS π := by
  funext i
  simp only [lamSY, covK_add_right, covK_sum_right, Pi.add_apply, mulVec, dotProduct, lamSS]

/-- **§3.2, with direct effects.** If [`τ_Y(t) = τ_S(t)ᵀβ + π_Y(t)`](hyp:hY) and
[`Λ_SS,K` is invertible](hyp:hdet), then [`θ₁(Λ_K) = β + Λ_SS,K⁻¹ Cov_K(Π_S, π_Y)`](goal). -/
theorem theta1_eq_add (τS : Fin K → Fin k → ℝ) (τY : Fin K → ℝ) (β : Fin k → ℝ)
    (πY : Fin K → ℝ) (hY : ∀ t, τY t = ∑ i, τS t i * β i + πY t)
    (hdet : IsUnit (lamSS τS).det) :
    theta1 τS τY = β + (lamSS τS)⁻¹ *ᵥ lamSY τS πY := by
  have : τY = fun t => ∑ i, τS t i * β i + πY t := funext hY
  subst this
  rw [theta1, lamSY_linear, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

/-- **§3.2.** Under the linear model with direct effects, [`θ₁(Λ_K) = β` exactly when
`Cov_K(Π_S, π_Y) = 0`](goal): the direct effects must be uncorrelated (centred) with the first
stage. -/
theorem theta1_eq_iff (τS : Fin K → Fin k → ℝ) (τY : Fin K → ℝ) (β : Fin k → ℝ)
    (πY : Fin K → ℝ) (hY : ∀ t, τY t = ∑ i, τS t i * β i + πY t)
    (hdet : IsUnit (lamSS τS).det) :
    theta1 τS τY = β ↔ lamSY τS πY = 0 := by
  rw [theta1_eq_add τS τY β πY hY hdet]
  constructor
  · intro h
    have h0 : (lamSS τS)⁻¹ *ᵥ lamSY τS πY = 0 := by
      have := congrArg (· - β) h; simpa using this
    have := congrArg (lamSS τS *ᵥ ·) h0
    simpa [mulVec_mulVec, mul_nonsing_inv _ hdet] using this
  · intro h; simp [h]

/-- **§3.1, OLS.** With [no direct effects](hyp:hY), `τ_Y(t) = τ_S(t)ᵀβ`, and [`Λ_SS,K`
invertible](hyp:hdet), [`θ₁(Λ_K) = β`](goal). -/
theorem theta1_eq_of_linear (τS : Fin K → Fin k → ℝ) (τY : Fin K → ℝ) (β : Fin k → ℝ)
    (hY : ∀ t, τY t = ∑ i, τS t i * β i) (hdet : IsUnit (lamSS τS).det) :
    theta1 τS τY = β := by
  rw [theta1_eq_iff τS τY β 0 (by simpa using hY) hdet]
  funext i; simp [lamSY, covK]

/-- `Λ_K γ = 0`, written in the blocks `(Y, S)` with `γ = (γ_Y, γ_S)`. -/
def LamKernel (τS : Fin K → Fin k → ℝ) (τY : Fin K → ℝ) (γY : ℝ) (γS : Fin k → ℝ) : Prop :=
  lamYY τY * γY + lamSY τS τY ⬝ᵥ γS = 0 ∧ γY • lamSY τS τY + lamSS τS *ᵥ γS = 0

/-- **§3.1, the kernel of `Λ_K`.** With [no direct effects](hyp:hY) and [`Λ_SS,K`
invertible](hyp:hdet), [`Λ_K (γ_Y, γ_S) = 0` iff `γ_S = −γ_Y β`](goal). -/
theorem lam_kernel_iff (τS : Fin K → Fin k → ℝ) (τY : Fin K → ℝ) (β : Fin k → ℝ)
    (hY : ∀ t, τY t = ∑ i, τS t i * β i) (hdet : IsUnit (lamSS τS).det) (γY : ℝ)
    (γS : Fin k → ℝ) :
    LamKernel τS τY γY γS ↔ γS = -(γY • β) := by
  have hτ : τY = fun t => ∑ i, τS t i * β i := funext hY
  have hSY : lamSY τS τY = lamSS τS *ᵥ β := by
    have := lamSY_linear τS β 0; simp only [Pi.zero_apply, add_zero] at this
    rw [hτ, this]; funext i; simp [lamSY, covK]
  have hYY : lamYY τY = β ⬝ᵥ lamSY τS τY := by
    rw [lamYY, dotProduct]; conv_lhs => rw [hτ]
    rw [covK_comm, covK_sum_right]; simp only [lamSY, ← hτ]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [covK_comm]; ring
  -- the symmetric matrix identity `vᵀ (A w) = wᵀ (A v)` for `A = Λ_SS`
  have hsymm : ∀ v w : Fin k → ℝ, v ⬝ᵥ (lamSS τS *ᵥ w) = w ⬝ᵥ (lamSS τS *ᵥ v) := by
    intro v w
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [lamSS]; rw [covK_comm]; ring
  constructor
  · rintro ⟨_, h2⟩
    rw [hSY, ← mulVec_smul, ← mulVec_add] at h2
    have h3 := congrArg ((lamSS τS)⁻¹ *ᵥ ·) h2
    simp only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_zero] at h3
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h3
  · intro h
    subst h
    refine ⟨?_, ?_⟩
    · rw [hYY, hSY, dotProduct_neg, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (lamSS τS *ᵥ β) β]; ring
    · rw [mulVec_neg, mulVec_smul, ← hSY]; simp

/-- **§3.1, TLS.** With [no direct effects](hyp:hY) and [`Λ_SS,K` invertible](hyp:hdet), every
[nonzero vector in the kernel of `Λ_K`](hyp:hker,hne) has [`γ_Y ≠ 0` and `−γ_S/γ_Y = β`](goal).
The definition of `θ₂,Ψ` takes the smallest `κ ≥ 0` with a solution of `(Λ_K − κΨ)γ = 0`; `κ = 0`
has one, so it is that value for any `Ψ`. `isTheta2_iff` (`Structural.lean`) states this for
`θ₂,Ψ`. -/
theorem theta2_eq_of_linear (τS : Fin K → Fin k → ℝ) (τY : Fin K → ℝ) (β : Fin k → ℝ)
    (hY : ∀ t, τY t = ∑ i, τS t i * β i) (hdet : IsUnit (lamSS τS).det) (γY : ℝ)
    (γS : Fin k → ℝ) (hker : LamKernel τS τY γY γS) (hne : γY ≠ 0 ∨ γS ≠ 0) :
    γY ≠ 0 ∧ ∀ i, -γS i / γY = β i := by
  have h := (lam_kernel_iff τS τY β hY hdet γY γS).1 hker
  have hY0 : γY ≠ 0 := by
    rintro rfl; rcases hne with h' | h'
    · exact h' rfl
    · exact h' (by simp [h])
  refine ⟨hY0, fun i => ?_⟩
  rw [h]; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_neg]; field_simp

/-- The kernel is not trivial: [`(1, −β)` lies in it](goal). -/
theorem lam_kernel_witness (τS : Fin K → Fin k → ℝ) (τY : Fin K → ℝ) (β : Fin k → ℝ)
    (hY : ∀ t, τY t = ∑ i, τS t i * β i) (hdet : IsUnit (lamSS τS).det) :
    LamKernel τS τY 1 (-β) :=
  (lam_kernel_iff τS τY β hY hdet 1 (-β)).2 (by simp)

/-- **§3.2, the block form of `Λ_K`.** Under [direct effects](hyp:hY) that are
[uncorrelated with the first stage](hyp:hins) (centred INSIDE),
[`Λ_YY,K = βᵀΛ_SS,K β + Var_K(π_Y)` and `Λ_SY,K = Λ_SS,K β`](goal). -/
theorem lam_inside (τS : Fin K → Fin k → ℝ) (τY : Fin K → ℝ) (β : Fin k → ℝ)
    (πY : Fin K → ℝ) (hY : ∀ t, τY t = ∑ i, τS t i * β i + πY t)
    (hins : lamSY τS πY = 0) :
    lamYY τY = β ⬝ᵥ (lamSS τS *ᵥ β) + covK πY πY ∧ lamSY τS τY = lamSS τS *ᵥ β := by
  have hτ : τY = fun t => ∑ i, τS t i * β i + πY t := funext hY
  have hSY : lamSY τS τY = lamSS τS *ᵥ β := by rw [hτ, lamSY_linear, hins, add_zero]
  refine ⟨?_, hSY⟩
  -- `Cov(Sβ, π) = βᵀ Cov(S, π) = 0`
  have hSπ : covK (fun t => ∑ i, τS t i * β i) πY = 0 := by
    rw [covK_comm, covK_sum_right]
    simp only [covK_comm πY]
    have : ∀ i, covK (fun t => τS t i) πY = 0 := fun i => congrFun hins i
    simp [this]
  rw [lamYY, hτ, covK_add_add, hSπ, covK_quad]; ring

/-- **§3.2, the printed INSIDE condition is not enough.** With `K = 3`, one secondary metric,
`τ_S = (1, 2, 3)` and direct effects `π_Y = (2, −1, 0)`, [the paper's condition
`π_Yᵀ Π_S = 0` holds but `Cov_K(Π_S, π_Y) = −2/3 ≠ 0`, so `θ₁(Λ_K) ≠ β`](goal); in fact
`θ₁ = β − 1` (`inside_counterexample_value`). -/
theorem inside_counterexample (β : Fin 1 → ℝ) :
    let τS : Fin 3 → Fin 1 → ℝ := fun t _ => (t : ℝ) + 1
    let πY : Fin 3 → ℝ := ![2, -1, 0]
    let τY : Fin 3 → ℝ := fun t => τS t 0 * β 0 + πY t
    (∑ t, πY t * τS t 0 = 0) ∧ lamSY τS πY 0 = -2 / 3 ∧ theta1 τS τY ≠ β := by
  intro τS πY τY
  have hSY : lamSY τS πY 0 = -2 / 3 := by
    simp [lamSY, covK, Fin.sum_univ_three, τS, πY]; norm_num
  have hdet : IsUnit (lamSS τS).det := by
    rw [det_unique]; simp [lamSS, covK, Fin.sum_univ_three, τS]; norm_num
  refine ⟨by simp [Fin.sum_univ_three, τS, πY]; norm_num, hSY, ?_⟩
  rw [Ne, theta1_eq_iff τS τY β πY (fun t => by simp [τY]) hdet]
  intro h; have := congrFun h 0; rw [hSY] at this; norm_num at this

/-- The OLS parameter with one secondary metric: [`θ₁ = Λ_SY / Λ_SS`](goal). -/
lemma theta1_fin_one (τS : Fin K → Fin 1 → ℝ) (τY : Fin K → ℝ) :
    theta1 τS τY 0 = lamSY τS τY 0 / lamSS τS 0 0 := by
  simp [theta1, mulVec, dotProduct, div_eq_inv_mul,
    Ring.inverse_eq_inv']

/-- The value in `inside_counterexample`: [`θ₁(Λ_K) = β − 1`](goal). -/
theorem inside_counterexample_value (b : ℝ) :
    let τS : Fin 3 → Fin 1 → ℝ := fun t _ => (t : ℝ) + 1
    let πY : Fin 3 → ℝ := ![2, -1, 0]
    theta1 τS (fun t => τS t 0 * b + πY t) 0 = b - 1 := by
  intro τS πY
  rw [theta1_fin_one]
  simp [lamSY, lamSS, covK, Fin.sum_univ_three, τS, πY]
  field_simp; ring

/-- The substitution behind §3.1's surrogate index: for vectors with [`θ = β`](hyp:hθ) and
[`τ_Y = τ_Sᵀβ`](hyp:hnew), [`τ_Sᵀθ = τ_Y`](goal). The paper's claim is `surrogate_index`. -/
theorem proxy_no_direct (θ β τSnew : Fin k → ℝ) (τYnew : ℝ) (hθ : θ = β)
    (hnew : τYnew = τSnew ⬝ᵥ β) : τSnew ⬝ᵥ θ = τYnew := by
  rw [hθ, hnew]

/-- The substitution behind §3.2's `S`-mediated ATE: for vectors with [`θ = β`](hyp:hθ) and
[`τ_Y = τ_Sᵀβ + π`](hyp:hnew), [`τ_Sᵀθ = τ_Y − π`](goal). The paper's claim is `mediated_ate`. -/
theorem proxy_mediated (θ β τSnew : Fin k → ℝ) (τYnew π : ℝ) (hθ : θ = β)
    (hnew : τYnew = τSnew ⬝ᵥ β + π) : τSnew ⬝ᵥ θ = τYnew - π := by
  rw [hθ, hnew]; ring

end BibautChouEjdemyrKallus
end ExperimentLib
