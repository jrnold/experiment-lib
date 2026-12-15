/-
The Dirichlet–multinomial Bayes factor of Lindon & Malek, "Anytime-Valid Inference for
Multinomial Count Data" (arXiv:2011.03567v2, §2 and Appendices A.4–A.5), in closed form.

Categories are a finite type `ι`; a count vector is `s : ι → ℕ` and a Dirichlet parameter is
`α : ι → ℝ` with `α i > 0`.

* `poch a k = a (a+1) ⋯ (a+k−1)`, the rising factorial. `Gamma_add_nat`: `Γ(a + k) = a^{(k)} Γ(a)`.
* `mvBeta v = ∏ Γ(vᵢ) / Γ(∑ vᵢ)`, the multivariate Beta function (the Dirichlet normalizing
  constant), and `dirRatio α s = B(α + s)/B(α)`.
* `dirRatio_eq_poch`: `B(α + s)/B(α) = ∏ᵢ αᵢ^{(sᵢ)} / |α|^{(|s|)}` (ratio of Pochhammer products).
* `bayesFactor α θ₀ s = B(α + s)/B(α) · 1/θ₀^s`, **eq. (3)**.
* `pred α s j = (αⱼ + sⱼ)/(|α| + |s|)`, the Dirichlet–multinomial predictive probability; the
  one-step ratio `B(α + eⱼ)/B(α) = αⱼ/|α|` is `mvBeta_add_single`, and `pred_sum`: the
  predictive probabilities sum to one.
* `dirRatio_add`: `B(α + s + t)/B(α) = B(α + s)/B(α) · B(α + s + t)/B(α + s)`, so the posterior
  parameter after counts `s` is `α + s` (**eqs. (4) and (29)**, the conjugate update), and
  `bayesFactor_add` is the update rule (4) for a block `t` of new counts.
* `bayesFactor_succ`: one observation in category `j` multiplies the Bayes factor by
  `pred α s j / θ₀ⱼ`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

open Finset Real

namespace ExperimentLib
namespace LindonMalek

/-! ### Rising factorials and the Gamma function -/

/-- The rising factorial (Pochhammer symbol) `a^{(k)} = a (a+1) ⋯ (a+k−1)`. -/
noncomputable def poch (a : ℝ) (k : ℕ) : ℝ := ∏ i ∈ range k, (a + i)

@[simp] lemma poch_zero (a : ℝ) : poch a 0 = 1 := by simp [poch]

lemma poch_succ (a : ℝ) (k : ℕ) : poch a (k + 1) = poch a k * (a + k) := by
  simp [poch, prod_range_succ]

lemma poch_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < poch a k :=
  prod_pos fun i _ => by positivity

lemma poch_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ poch a k :=
  prod_nonneg fun i _ => by positivity

/-- `Γ(a + k) = a^{(k)} Γ(a)` for `a > 0`. -/
theorem Gamma_add_nat {a : ℝ} (ha : 0 < a) (k : ℕ) : Gamma (a + k) = poch a k * Gamma a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : a + (k : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one hne, ih, poch_succ]
    ring

/-! ### The multivariate Beta function -/

variable {ι : Type*} [Fintype ι]

/-- The multivariate Beta function `B(v) = ∏ᵢ Γ(vᵢ) / Γ(∑ᵢ vᵢ)`: the normalizing constant of the
Dirichlet distribution. -/
noncomputable def mvBeta (v : ι → ℝ) : ℝ := (∏ i, Gamma (v i)) / Gamma (∑ i, v i)

lemma mvBeta_pos {v : ι → ℝ} (hv : ∀ i, 0 < v i) [Nonempty ι] : 0 < mvBeta v := by
  have hs : 0 < ∑ i, v i := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  exact div_pos (prod_pos fun i _ => Gamma_pos_of_pos (hv i)) (Gamma_pos_of_pos hs)

/-- `B(α + s)/B(α)`: the ratio of Dirichlet normalizing constants after the counts `s`. -/
noncomputable def dirRatio (α : ι → ℝ) (s : ι → ℕ) : ℝ := mvBeta (fun i => α i + s i) / mvBeta α

/-- **Pochhammer form of the closed form.**
`B(α + s)/B(α) = ∏ᵢ αᵢ^{(sᵢ)} / |α|^{(|s|)}`. -/
theorem dirRatio_eq_poch [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (s : ι → ℕ) :
    dirRatio α s = (∏ i, poch (α i) (s i)) / poch (∑ i, α i) (∑ i, s i) := by
  have hA : 0 < ∑ i, α i := Finset.sum_pos (fun i _ => hα i) Finset.univ_nonempty
  have hsum : ∑ i, (α i + (s i : ℝ)) = ∑ i, α i + ((∑ i, s i : ℕ) : ℝ) := by
    rw [sum_add_distrib, Nat.cast_sum]
  have hGs : ∏ i, Gamma (α i + s i) = (∏ i, poch (α i) (s i)) * ∏ i, Gamma (α i) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => Gamma_add_nat (hα i) (s i)
  have hGpos : 0 < ∏ i, Gamma (α i) := prod_pos fun i _ => Gamma_pos_of_pos (hα i)
  have hGA : 0 < Gamma (∑ i, α i) := Gamma_pos_of_pos hA
  have hpA : 0 < poch (∑ i, α i) (∑ i, s i) := poch_pos hA _
  unfold dirRatio mvBeta
  rw [hsum, hGs, Gamma_add_nat hA]
  field_simp

lemma dirRatio_pos [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (s : ι → ℕ) :
    0 < dirRatio α s := by
  rw [dirRatio_eq_poch hα]
  have hA : 0 < ∑ i, α i := Finset.sum_pos (fun i _ => hα i) Finset.univ_nonempty
  exact div_pos (prod_pos fun i _ => poch_pos (hα i) _) (poch_pos hA _)

@[simp] lemma dirRatio_zero [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    dirRatio α 0 = 1 := by
  rw [dirRatio_eq_poch hα]
  simp

/-- **The conjugate update** (eqs. (4) and (29)): after counts `s` the Dirichlet parameter is
`α + s`, and a block `t` of further counts multiplies `B(·)/B(α)` by `B(α + s + t)/B(α + s)`. -/
theorem dirRatio_add [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (s t : ι → ℕ) :
    dirRatio α (s + t) = dirRatio α s * dirRatio (fun i => α i + s i) t := by
  have hpos : 0 < mvBeta fun i => α i + s i := mvBeta_pos fun i => by
    have := hα i; positivity
  unfold dirRatio
  have h : (fun i => α i + ((s + t) i : ℕ)) = fun i => (α i + s i) + t i := by
    funext i; simp only [Pi.add_apply, Nat.cast_add]; ring
  rw [h]
  field_simp

/-- The Dirichlet–multinomial predictive probability of category `j` after the counts `s`:
`(αⱼ + sⱼ)/(|α| + |s|)`, the posterior mean of `θⱼ` (eq. (25) for one observation). -/
noncomputable def pred (α : ι → ℝ) (s : ι → ℕ) (j : ι) : ℝ :=
  (α j + s j) / (∑ i, α i + ∑ i, (s i : ℝ))

lemma pred_nonneg {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (s : ι → ℕ) (j : ι) : 0 ≤ pred α s j := by
  unfold pred
  have := hα j
  have : 0 ≤ ∑ i, α i := sum_nonneg fun i _ => hα i
  have : 0 ≤ ∑ i, (s i : ℝ) := sum_nonneg fun i _ => Nat.cast_nonneg _
  positivity

/-- The predictive probabilities sum to one. -/
lemma pred_sum [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (s : ι → ℕ) :
    ∑ j, pred α s j = 1 := by
  have hA : 0 < ∑ i, α i := Finset.sum_pos (fun i _ => hα i) Finset.univ_nonempty
  have hS : 0 ≤ ∑ i, (s i : ℝ) := sum_nonneg fun i _ => Nat.cast_nonneg _
  unfold pred
  rw [← sum_div, sum_add_distrib, div_self (by positivity)]

/-! ### The Bayes factor, eq. (3) -/

/-- **Eq. (3)**: the Bayes factor of the Dirichlet–multinomial model `M₁` against the point null
`M₀ : θ = θ₀` after the counts `s`, `BF₁₀ = B(α₀ + s)/B(α₀) · 1/θ₀^s`. (Lean's `x / 0 = 0` makes
it `0` where `θ₀ⱼ = 0 < sⱼ`; under the null that event has probability zero.) -/
noncomputable def bayesFactor (α θ₀ : ι → ℝ) (s : ι → ℕ) : ℝ :=
  dirRatio α s / ∏ i, θ₀ i ^ s i

lemma bayesFactor_nonneg [Nonempty ι] {α θ₀ : ι → ℝ} (hα : ∀ i, 0 < α i) (hθ : ∀ i, 0 ≤ θ₀ i)
    (s : ι → ℕ) : 0 ≤ bayesFactor α θ₀ s :=
  div_nonneg (dirRatio_pos hα s).le (prod_nonneg fun i _ => pow_nonneg (hθ i) _)

lemma bayesFactor_pos [Nonempty ι] {α θ₀ : ι → ℝ} (hα : ∀ i, 0 < α i) (hθ : ∀ i, 0 < θ₀ i)
    (s : ι → ℕ) : 0 < bayesFactor α θ₀ s :=
  div_pos (dirRatio_pos hα s) (prod_pos fun i _ => pow_pos (hθ i) _)

@[simp] lemma bayesFactor_zero [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (θ₀ : ι → ℝ) :
    bayesFactor α θ₀ 0 = 1 := by
  simp [bayesFactor, dirRatio_zero hα]

/-- **Eq. (3) in Pochhammer form**:
`BF₁₀ = ∏ᵢ α₀ᵢ^{(sᵢ)} / (|α₀|^{(|s|)} ∏ᵢ θ₀ᵢ^{sᵢ})`. -/
theorem bayesFactor_eq_poch [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (θ₀ : ι → ℝ)
    (s : ι → ℕ) :
    bayesFactor α θ₀ s =
      (∏ i, poch (α i) (s i)) / (poch (∑ i, α i) (∑ i, s i) * ∏ i, θ₀ i ^ s i) := by
  rw [bayesFactor, dirRatio_eq_poch hα, div_div]

/-- **The update rule, eq. (4)**, for a block `t` of new counts: the posterior odds after `s + t`
are the posterior odds after `s` times `B(α + s + t)/B(α + s) · 1/θ₀^t`. -/
theorem bayesFactor_add [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (θ₀ : ι → ℝ)
    (s t : ι → ℕ) :
    bayesFactor α θ₀ (s + t) =
      bayesFactor α θ₀ s * bayesFactor (fun i => α i + s i) θ₀ t := by
  unfold bayesFactor
  rw [dirRatio_add hα]
  have hpow : ∏ i, θ₀ i ^ (s + t) i = (∏ i, θ₀ i ^ s i) * ∏ i, θ₀ i ^ t i := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by simp [pow_add]
  rw [hpow, mul_div_mul_comm]

/-! ### One observation -/

section Single

variable [DecidableEq ι]

/-- **The one-step ratio of normalizing constants**: `B(α + eⱼ)/B(α) = αⱼ/|α|`. -/
theorem mvBeta_add_single [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (j : ι) :
    dirRatio α (Pi.single j 1) = α j / ∑ i, α i := by
  rw [dirRatio_eq_poch hα]
  have hprod : ∏ i, poch (α i) ((Pi.single j 1 : ι → ℕ) i) = α j := by
    rw [prod_eq_single j]
    · simp [poch]
    · intro b _ hb; simp [hb]
    · simp
  have hsum : ∑ i, (Pi.single j 1 : ι → ℕ) i = 1 := by simp
  rw [hprod, hsum]
  simp [poch]

/-- **One observation.** A further observation in category `j` multiplies `B(α + s)/B(α)` by the
predictive probability `(αⱼ + sⱼ)/(|α| + |s|)`. -/
theorem dirRatio_succ [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (s : ι → ℕ) (j : ι) :
    dirRatio α (s + Pi.single j 1) = dirRatio α s * pred α s j := by
  rw [dirRatio_add hα]
  congr 1
  have hα' : ∀ i, 0 < α i + s i := fun i => by have := hα i; positivity
  rw [mvBeta_add_single hα' j, pred, sum_add_distrib]

/-- **The update rule, eq. (4), for one observation**: an observation in category `j` multiplies
the Bayes factor by `pred α s j / θ₀ⱼ = (αⱼ + sⱼ)/((|α| + |s|) θ₀ⱼ)`. -/
theorem bayesFactor_succ [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (θ₀ : ι → ℝ)
    (s : ι → ℕ) (j : ι) :
    bayesFactor α θ₀ (s + Pi.single j 1) = bayesFactor α θ₀ s * (pred α s j / θ₀ j) := by
  unfold bayesFactor
  rw [dirRatio_succ hα]
  have hpow : ∏ i, θ₀ i ^ (s + Pi.single j 1 : ι → ℕ) i = (∏ i, θ₀ i ^ s i) * θ₀ j := by
    have : ∏ i, θ₀ i ^ (Pi.single j (1 : ℕ) i) = θ₀ j := by
      rw [prod_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [← this, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]
  rw [hpow, mul_div_mul_comm]

end Single

end LindonMalek
end ExperimentLib
