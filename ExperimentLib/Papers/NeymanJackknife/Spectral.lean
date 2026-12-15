/-
Park & Wager (arXiv:2604.24017v2), Definition 4 and Lemma 2: the spectral gap.

The paper defines the spectral gap of a reversible kernel `P` as `1 − θ₂`, one minus its second
largest eigenvalue (Definition 4), and quotes the Poincaré inequality `Var f ≤ (2λ)⁻¹ E(f(W) −
f(W'))²` (Lemma 2; Levin–Peres Lemma 13.7). The library works with the variational gap
`poincareGap` (the best constant in that inequality, `FibreExpectation.lean`), which is what
Theorems 1, 5 and 11 use.

* `dirichlet_eigen`: for an eigenfunction `Pφ = θφ`, `½ E(φ(W) − φ(W'))² = (1 − θ) E φ²`.
* `poincareGap_eq_of_eigen`: given an orthonormal eigenbasis of `L²(π)` that contains the
  constant `1`, the variational gap is `1 − θ₂` with `θ₂` the largest eigenvalue of a
  non-constant basis function. So Definition 4 and `poincareGap` agree whenever such a basis
  exists (always, for reversible `P`, by the spectral theorem, which is not formalized here), and
  `poincare_of_eigen` is Lemma 2.
-/
module

public import ExperimentLib.Core.Probability.FibreExpectation

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace NeymanJackknife

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (P : Ω → Ω → ℝ)

/-- **The Dirichlet form of an eigenfunction.** For [a reversible](hyp:hrev) kernel [whose rows sum
to one on the support](hyp:hsto) and [an eigenfunction `Pφ = θφ` on the support](hyp:heig),
[`½ E(φ(W) − φ(W'))² = (1 − θ) E φ²`](goal). -/
theorem dirichlet_eigen (hrev : IsReversible D P) (hsto : IsStochasticOn D P) (φ : Ω → ℝ)
    (θ : ℝ) (heig : ∀ w, D.p w ≠ 0 → ∑ w', P w w' * φ w' = θ * φ w) :
    dirichlet D P φ = (1 - θ) * D.E (fun w => φ w ^ 2) := by
  rw [dirichlet_eq D P hrev hsto]
  have h : D.E (fun w => φ w * ∑ w', P w w' * φ w') = θ * D.E (fun w => φ w ^ 2) := by
    rw [← D.E_const_mul]
    unfold FiniteDesign.E
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : D.p w = 0
    · rw [hw, zero_mul, zero_mul]
    · show D.p w * (φ w * ∑ w', P w w' * φ w') = D.p w * (θ * φ w ^ 2)
      rw [heig w hw]; ring
  rw [h]; ring

/-- **Definition 4 agrees with the variational gap.** Let [the kernel be reversible](hyp:hrev)
with [rows summing to one on the support](hyp:hsto) and [`π(w) P(w, w') ≥ 0`](hyp:hP), and let
`φ_k` be [eigenfunctions](hyp:heig) that are [orthonormal in `L²(π)`](hyp:horth) and [expand every
statistic on the support](hyp:hexp), with [`φ_{k₀} = 1`](hyp:hφ0). If [`θ_{k₁}` is the largest
eigenvalue among `k ≠ k₀`](hyp:hmax) (the second largest eigenvalue, counted with multiplicity),
then [the best Poincaré constant is `1 − θ_{k₁}`](goal). -/
theorem poincareGap_eq_of_eigen {K : Type*} [Fintype K] [DecidableEq K]
    (hrev : IsReversible D P) (hsto : IsStochasticOn D P) (hP : ∀ w w', 0 ≤ D.p w * P w w')
    (φ : K → Ω → ℝ) (θ : K → ℝ) (k₀ : K) (hφ0 : ∀ w, φ k₀ w = 1)
    (heig : ∀ k w, D.p w ≠ 0 → ∑ w', P w w' * φ k w' = θ k * φ k w)
    (hexp : ∀ (f : Ω → ℝ) w, D.p w ≠ 0 → f w = ∑ k, D.E (fun v => f v * φ k v) * φ k w)
    (horth : ∀ k l, D.E (fun w => φ k w * φ l w) = if k = l then 1 else 0)
    (k₁ : K) (hk₁ : k₁ ≠ k₀) (hmax : ∀ k, k ≠ k₀ → θ k ≤ θ k₁) :
    poincareGap D P = 1 - θ k₁ := by
  have hpc : IsPoincareConst D P (1 - θ k₁) :=
    poincare_of_eigen D P hrev hsto φ θ k₀ hφ0 heig hexp (1 - θ k₁)
      (fun k hk => by linarith [hmax k hk])
  -- `φ_{k₁}` has mean `0` and second moment `1`
  have hmean : D.E (φ k₁) = 0 := by
    have := horth k₁ k₀
    simp only [hk₁, ↓reduceIte] at this
    rw [← this]
    exact D.E_congr fun w => by rw [hφ0, mul_one]
  have hsq : D.E (fun w => φ k₁ w ^ 2) = 1 := by
    have := horth k₁ k₁
    simp only [↓reduceIte] at this
    rw [← this]
    exact D.E_congr fun w => by ring
  have hvar : D.Var (φ k₁) = 1 := by
    rw [FiniteDesign.Var_eq, hsq, hmean]; ring
  have hdir : dirichlet D P (φ k₁) = 1 - θ k₁ := by
    rw [dirichlet_eigen D P hrev hsto (φ k₁) (θ k₁) (heig k₁), hsq, mul_one]
  apply le_antisymm
  · have := isPoincareConst_poincareGap D P hP (φ k₁)
    rwa [hvar, mul_one, hdir] at this
  · exact le_poincareGap D P hpc (f := φ k₁) (by rw [hvar]; norm_num)

end NeymanJackknife
end ExperimentLib
