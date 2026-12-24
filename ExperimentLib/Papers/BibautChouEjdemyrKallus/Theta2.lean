/-
The rule "smallest `κ ≥ 0`" in the definition of `θ₂,Ψ` (Bibaut, Chou, Ejdemyr & Kallus,
arXiv:2402.17637v2, Section 2.3), applied to a matrix that is not positive semidefinite, as an
estimate of `Λ_K` may be.

* `nearSingular u`: the matrix `[[1 − (u − 1/u), 1], [1, 1]]`, which at `u = 1` is `Λ_K` for a model
  with no direct effects, `β = 1`, and `Λ_SS = 1`.
* `isTheta2_nearSingular`: with `Ψ = I`, `θ₂ = 1/u` for `u ≤ 1` and `θ₂ = −u` for `u > 1`, so `θ₂`
  jumps from 1 to −1 at that `Λ_K`.
-/
module

public import ExperimentLib.Papers.BibautChouEjdemyrKallus.Structural

@[expose] public section

open Finset Matrix

namespace ExperimentLib
namespace BibautChouEjdemyrKallus

/-- [The matrix `[[1 − (u − 1/u), 1], [1, 1]]`](goal) in blocks `(Y, S)`. Its eigenvalues are
`1 − u` and `1 + 1/u`, so it is indefinite for `u > 1`. -/
noncomputable def nearSingular (u : ℝ) : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ :=
  fromBlocks (of fun _ _ => 1 - (u - 1 / u)) (of fun _ _ => 1) (of fun _ _ => 1)
    (of fun _ _ => 1)

lemma nearSingular_eig {u : ℝ} (hu : 0 < u) (κ : ℝ) (γ : Unit ⊕ Fin 1 → ℝ) :
    (γ ≠ 0 ∧ nearSingular u *ᵥ γ = κ • ((1 : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ) *ᵥ γ)) ↔
      γ (Sum.inl ()) = (κ - 1) * γ (Sum.inr 0) ∧ γ (Sum.inr 0) ≠ 0 ∧
        (κ = 1 - u ∨ κ = 1 + 1 / u) := by
  have hu0 := hu.ne'
  have hsys : nearSingular u *ᵥ γ = κ • ((1 : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ) *ᵥ γ) ↔
      (1 - (u - 1 / u)) * γ (Sum.inl ()) + γ (Sum.inr 0) = κ * γ (Sum.inl ()) ∧
        γ (Sum.inl ()) + γ (Sum.inr 0) = κ * γ (Sum.inr 0) := by
    rw [one_mulVec, nearSingular, fromBlocks_mulVec]
    constructor
    · intro h
      have h1 := congrFun h (Sum.inl ())
      have h2 := congrFun h (Sum.inr 0)
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec,
        dotProduct, of_apply, Function.comp_apply, Finset.univ_unique, Finset.sum_singleton,
        one_mul] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      funext x
      rcases x with x | i
      · simpa [mulVec, dotProduct] using h1
      · fin_cases i
        simpa [mulVec, dotProduct] using h2
  have hfac : (κ - 1) * (κ - 1 + (u - 1 / u)) - 1 = (κ - (1 - u)) * (κ - (1 + 1 / u)) := by
    field_simp; ring
  rw [hsys]
  constructor
  · rintro ⟨hne, h1, h2⟩
    have ha : γ (Sum.inl ()) = (κ - 1) * γ (Sum.inr 0) := by linarith
    have hb : γ (Sum.inr 0) ≠ 0 := by
      intro hb
      apply hne; funext x
      rcases x with x | i
      · simpa [hb] using ha
      · fin_cases i; exact hb
    refine ⟨ha, hb, ?_⟩
    have h3 : ((κ - (1 - u)) * (κ - (1 + 1 / u))) * γ (Sum.inr 0) = 0 := by
      rw [← hfac]; rw [ha] at h1; linarith
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hb) with h | h
    · left; linarith
    · right; linarith
  · rintro ⟨ha, hb, hκ⟩
    have h3 : (κ - (1 - u)) * (κ - (1 + 1 / u)) = 0 := by
      rcases hκ with h | h <;> rw [h] <;> ring
    refine ⟨fun h => hb (congrFun h _), ?_, by rw [ha]; ring⟩
    rw [ha]
    have h4 : ((κ - 1) * (κ - 1 + (u - 1 / u)) - 1) * γ (Sum.inr 0) = 0 := by
      rw [hfac, h3, zero_mul]
    linarith

/-- **§2.3, `θ₂` on an indefinite matrix.** For `Λ̂(u) = [[1 − (u − 1/u), 1], [1, 1]]` and `Ψ = I`,
[`θ₂(Λ̂(u)) = 1/u` when `u ≤ 1` and `θ₂(Λ̂(u)) = −u` when `u > 1`](goal). At `u = 1` this is the
matrix of a model with `β = 1` and no direct effects, so the smallest-`κ ≥ 0` rule makes `θ₂`
jump from `1` to `−1` there. -/
theorem isTheta2_nearSingular {u : ℝ} (hu : 0 < u) (θ : Fin 1 → ℝ) :
    (u ≤ 1 → (IsTheta2 1 (nearSingular u) θ ↔ θ 0 = 1 / u)) ∧
      (1 < u → (IsTheta2 1 (nearSingular u) θ ↔ θ 0 = -u)) := by
  have hu0 := hu.ne'
  have hinv : 0 < 1 / u := by positivity
  -- an eigenvector for `κ` with `γ_S = 1`
  let g : ℝ → Unit ⊕ Fin 1 → ℝ := fun κ => Sum.elim (fun _ => κ - 1) fun _ => 1
  have hg : ∀ κ, (κ = 1 - u ∨ κ = 1 + 1 / u) → g κ ≠ 0 ∧
      nearSingular u *ᵥ g κ = κ • ((1 : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ) *ᵥ g κ) :=
    fun κ hκ => (nearSingular_eig hu κ (g κ)).2 ⟨by simp [g], by simp [g], hκ⟩
  -- if `κ₀` is the smallest admissible value, then `θ₂ = −1/(κ₀ − 1)`
  have main : ∀ κ₀, 0 ≤ κ₀ → (κ₀ = 1 - u ∨ κ₀ = 1 + 1 / u) → κ₀ - 1 ≠ 0 →
      (∀ κ, 0 ≤ κ → (κ = 1 - u ∨ κ = 1 + 1 / u) → κ₀ ≤ κ) →
      (IsTheta2 1 (nearSingular u) θ ↔ θ 0 = -1 / (κ₀ - 1)) := by
    intro κ₀ h0 hκ₀ hne hmin
    constructor
    · rintro ⟨κ, γ, ⟨hκ, hγ, he, hm⟩, -, hθ⟩
      obtain ⟨ha, hb, hκ'⟩ := (nearSingular_eig hu κ γ).1 ⟨hγ, he⟩
      have : κ = κ₀ := le_antisymm (hm κ₀ (g κ₀) h0 (hg κ₀ hκ₀).1 (hg κ₀ hκ₀).2) (hmin κ hκ hκ')
      subst this
      rw [hθ 0, ha]; field_simp
    · intro hθ
      refine ⟨κ₀, g κ₀, ⟨h0, (hg κ₀ hκ₀).1, (hg κ₀ hκ₀).2, fun κ γ hκ hγ he =>
        hmin κ hκ ((nearSingular_eig hu κ γ).1 ⟨hγ, he⟩).2.2⟩, by simpa [g] using hne, ?_⟩
      intro i; fin_cases i; simpa [g] using hθ
  constructor
  · intro h1
    have h := main (1 - u) (by linarith) (Or.inl rfl) (by simpa using hu0) (by
      rintro κ - (h | h) <;> rw [h]; linarith)
    rw [h, show -1 / (1 - u - 1) = 1 / u by
      rw [show 1 - u - 1 = -u by ring, neg_div_neg_eq]]
  · intro h1
    have h := main (1 + 1 / u) (by positivity) (Or.inr rfl) (by simpa using hu0) (by
      rintro κ h0 (h | h)
      · exfalso; linarith
      · exact h.ge)
    rw [h, show -1 / (1 + 1 / u - 1) = -u by rw [add_sub_cancel_left]; field_simp]

end BibautChouEjdemyrKallus
end ExperimentLib
