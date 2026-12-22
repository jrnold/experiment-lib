/-
Bohle, Marynych & Meiners (arXiv:2006.05786v1), §3: the chi-squared statistic and the exact
algebra behind Theorem 3.1, Corollary 3.7 and Example 3.8. Everything here is about real numbers:
no random variable, law or limit is formalized.

* `chiSq` (**Eq. (3.1)**): Pearson's statistic for the 2 × 2 table. `chiSq_eq`: it equals
  `n (L₀N₁ − L₁N₀)²/(N₀N₁L(n − L))`.
* `chiInf_eq` (**proof of Theorem 3.1**): the expression printed as the limit in Corollary 3.7
  equals `W²/(p(1 − p)p_θ(1 − p_θ))` with `W = p(d₂ + G₂) − (1 − p)(d₃ + G₃) − p_θ G₁`.
* `V1`, `var_W` (**proof of Theorem 3.1**): `wᵀ V₁ w = p(1 − p)p_θ(1 − p_θ)` for
  `w = (−p_θ, p, −(1 − p))`; `mean_W`: `p d₂ − (1 − p) d₃ = d_∞ p(1 − p)(p₀ − p₁)/m^η`; `drift_eq`:
  dividing the second by the square root of the first gives
  `a = d_∞(p₀ − p₁)√(p(1 − p))/(m^η √(p_θ(1 − p_θ)))`; `drift_zero`: the numerator of `a` is zero
  when `p₀ = p₁`. By hand, these identify the limit as `(𝒩 + a)²`.
* `power_event_iff` (**Example 3.8**): with `p = 1/2`, eq. (3.7) and
  `−2p_θG₁ + d₂ + G₂ − d₃ − G₃ > 0` hold together iff `A > ½√(p_θ(1 − p_θ)q)`, for one real `A`.
  By hand, `A` is Gaussian and the power is `1 − Φ(z_{1−α/2} + a)`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ExperimentLib
namespace BohleMarynychMeiners

/-- **Eq. (3.1).** [Pearson's chi-squared statistic](goal) of the 2 × 2 table with group sizes
`N₀, N₁`, purchases `L₀, L₁`, `n = N₀ + N₁` and `L = L₀ + L₁`. -/
noncomputable def chiSq (N₀ N₁ L₀ L₁ : ℝ) : ℝ :=
  let n := N₀ + N₁
  let L := L₀ + L₁
  (L₀ - L * N₀ / n) ^ 2 / (L * N₀ / n) + (L₁ - L * N₁ / n) ^ 2 / (L * N₁ / n)
    + (N₀ - L₀ - (n - L) * N₀ / n) ^ 2 / ((n - L) * N₀ / n)
    + (N₁ - L₁ - (n - L) * N₁ / n) ^ 2 / ((n - L) * N₁ / n)

/-- **Eq. (3.1)**: `χ² = n (L₀N₁ − L₁N₀)²/(N₀N₁L(n − L))` when all margins are positive. -/
theorem chiSq_eq {N₀ N₁ L₀ L₁ : ℝ} (h0 : 0 < N₀) (h1 : 0 < N₁) (hL : 0 < L₀ + L₁)
    (hM : 0 < N₀ + N₁ - (L₀ + L₁)) :
    chiSq N₀ N₁ L₀ L₁ = (N₀ + N₁) * (L₀ * N₁ - L₁ * N₀) ^ 2
      / (N₀ * N₁ * (L₀ + L₁) * (N₀ + N₁ - (L₀ + L₁))) := by
  have hn : 0 < N₀ + N₁ := by linarith
  unfold chiSq
  simp only
  field_simp
  ring

/-- The [expression printed as the limit of `χ²` in Corollary 3.7](goal), a function of
`(G₁, G₂, G₃)` and the drifts. -/
noncomputable def chiInf (p pθ d₂ d₃ G₁ G₂ G₃ : ℝ) : ℝ :=
  (d₂ + G₂ - pθ * G₁ - (1 - p) * (d₂ + d₃ + G₂ + G₃)) ^ 2 / ((1 - pθ) * pθ * (1 - p))
    + (d₃ + G₃ + pθ * G₁ - p * (d₂ + d₃ + G₂ + G₃)) ^ 2 / ((1 - pθ) * pθ * p)

/-- **Proof of Theorem 3.1**: `chiInf = W²/(p(1 − p)p_θ(1 − p_θ))`,
`W = p(d₂ + G₂) − (1 − p)(d₃ + G₃) − p_θ G₁`. -/
theorem chiInf_eq {p pθ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hθ : 0 < pθ) (hθ1 : pθ < 1)
    (d₂ d₃ G₁ G₂ G₃ : ℝ) :
    chiInf p pθ d₂ d₃ G₁ G₂ G₃
      = (p * (d₂ + G₂) - (1 - p) * (d₃ + G₃) - pθ * G₁) ^ 2
          / (p * (1 - p) * pθ * (1 - pθ)) := by
  have a : 1 - p ≠ 0 := by linarith
  have b : 1 - pθ ≠ 0 := by linarith
  unfold chiInf
  field_simp
  ring

/-- **Eq. (3.4).** The [matrix `V₁`](goal), the paper's covariance of `(G₁, G₂, G₃)`. -/
def V1 (p pθ : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![p * (1 - p), p * (1 - p) * pθ, -(p * (1 - p) * pθ)],
    ![p * (1 - p) * pθ, pθ * (1 - p) * (1 - pθ * (1 - p)), -(p * (1 - p) * pθ ^ 2)],
    ![-(p * (1 - p) * pθ), -(p * (1 - p) * pθ ^ 2), p * pθ * (1 - p * pθ)]]

/-- The quadratic form `wᵀ V₁ w`. -/
def quad (V : Fin 3 → Fin 3 → ℝ) (w : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, w i * V i j * w j

/-- **Proof of Theorem 3.1**: `wᵀ V₁ w = p(1 − p)p_θ(1 − p_θ)` for `w = (−p_θ, p, −(1 − p))`, the
coefficients of `p G₂ − (1 − p) G₃ − p_θ G₁`. -/
theorem var_W (p pθ : ℝ) :
    quad (V1 p pθ) ![-pθ, p, -(1 - p)] = p * (1 - p) * pθ * (1 - pθ) := by
  simp only [quad, V1, Fin.sum_univ_three]
  simp
  ring

/-- **Proof of Theorem 3.1**: with `d₂ = d_∞(1 − p)(p₀ − p_θ)/m^η` and `d₃ = d_∞ p(p₁ − p_θ)/m^η`
(Theorem 3.5), `p d₂ − (1 − p) d₃ = d_∞ p(1 − p)(p₀ − p₁)/m^η`. -/
theorem mean_W (p pθ p₀ p₁ mη d : ℝ) :
    p * (d * (1 - p) * (p₀ - pθ) / mη) - (1 - p) * (d * p * (p₁ - pθ) / mη)
      = d * p * (1 - p) * (p₀ - p₁) / mη := by
  ring

/-- **Theorem 3.1**, the drift: `(p d₂ − (1 − p)d₃)/√(p(1 − p)p_θ(1 − p_θ))
= d_∞(p₀ − p₁)√(p(1 − p))/(m^η √(p_θ(1 − p_θ)))`. -/
theorem drift_eq {p pθ p₀ p₁ mη d : ℝ} (hp : 0 < p) (hp1 : p < 1) (hθ : 0 < pθ) (hθ1 : pθ < 1)
    (hm : 0 < mη) :
    (d * p * (1 - p) * (p₀ - p₁) / mη) / Real.sqrt (p * (1 - p) * pθ * (1 - pθ))
      = d * (p₀ - p₁) * Real.sqrt (p * (1 - p)) / (mη * Real.sqrt (pθ * (1 - pθ))) := by
  have hA : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have hB : 0 < pθ * (1 - pθ) := mul_pos hθ (by linarith)
  have e : p * (1 - p) * pθ * (1 - pθ) = (p * (1 - p)) * (pθ * (1 - pθ)) := by ring
  rw [e, Real.sqrt_mul hA.le]
  have hsA : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 hA
  have hsB : 0 < Real.sqrt (pθ * (1 - pθ)) := Real.sqrt_pos.2 hB
  have hsq : Real.sqrt (p * (1 - p)) * Real.sqrt (p * (1 - p)) = p * (1 - p) :=
    Real.mul_self_sqrt hA.le
  rw [show d * p * (1 - p) * (p₀ - p₁) = d * (p * (1 - p)) * (p₀ - p₁) by ring]
  generalize Real.sqrt (p * (1 - p)) = s at hsA hsq ⊢
  generalize Real.sqrt (pθ * (1 - pθ)) = t at hsB ⊢
  rw [← hsq]
  field_simp

/-- **Theorem 3.1**: the numerator of the drift is zero at `p₀ = p₁`. -/
theorem drift_zero (p p₁ mη d : ℝ) :
    d * p * (1 - p) * (p₁ - p₁) / mη = 0 := by ring

/-- **Example 3.8.** With `p = 1/2`, set `A = d₂ + G₂ − p_θG₁ − ½(d₂ + d₃ + G₂ + G₃)`. Eq. (3.7)
together with `−2p_θG₁ + d₂ + G₂ − d₃ − G₃ > 0` (the paper's limit form of `C⁽⁰⁾ > C⁽¹⁾`) holds
iff `A > ½√((1 − p_θ)p_θ q)`, for all real `d₂, d₃, G₁, G₂, G₃`. -/
theorem power_event_iff {pθ q d₂ d₃ G₁ G₂ G₃ : ℝ} (hθ : 0 < pθ) (hθ1 : pθ < 1) (hq : 0 ≤ q) :
    ((d₂ + G₂ - pθ * G₁ - 1 / 2 * (d₂ + d₃ + G₂ + G₃)) ^ 2
        + (d₃ + G₃ + pθ * G₁ - 1 / 2 * (d₂ + d₃ + G₂ + G₃)) ^ 2
        > 1 / 2 * (1 - pθ) * pθ * q
      ∧ -2 * pθ * G₁ + d₂ + G₂ - d₃ - G₃ > 0)
    ↔ d₂ + G₂ - pθ * G₁ - 1 / 2 * (d₂ + d₃ + G₂ + G₃)
        > 1 / 2 * Real.sqrt ((1 - pθ) * pθ * q) := by
  set A := d₂ + G₂ - pθ * G₁ - 1 / 2 * (d₂ + d₃ + G₂ + G₃) with hA
  have hB : d₃ + G₃ + pθ * G₁ - 1 / 2 * (d₂ + d₃ + G₂ + G₃) = -A := by rw [hA]; ring
  have hC : -2 * pθ * G₁ + d₂ + G₂ - d₃ - G₃ = 2 * A := by rw [hA]; ring
  rw [hB, hC]
  have hc : 0 ≤ (1 - pθ) * pθ * q := mul_nonneg (mul_nonneg (by linarith) hθ.le) hq
  set c := (1 - pθ) * pθ * q
  have hs : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc
  have hs0 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  constructor
  · rintro ⟨h1, h2⟩
    have hApos : 0 < A := by linarith
    by_contra hle
    have hle := not_lt.mp hle
    have : A * A ≤ (1 / 2 * Real.sqrt c) * (1 / 2 * Real.sqrt c) :=
      mul_self_le_mul_self hApos.le hle
    nlinarith
  · intro h
    have hApos : 0 < A := lt_of_le_of_lt (by positivity) h
    refine ⟨?_, by linarith⟩
    have : (1 / 2 * Real.sqrt c) * (1 / 2 * Real.sqrt c) < A * A :=
      mul_self_lt_mul_self (by positivity) h
    nlinarith

end BohleMarynychMeiners
end ExperimentLib
