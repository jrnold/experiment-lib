/-
M13c: Theorem 1 (variance) of Leung (2022), as an explicit finite-sample inequality.

Units sit in a metric space via `pos`; clusters have diameter `< D`; every unit's exposure
watches exactly the clusters of the units within `κ` of it. Pairs of units closer than
`2κ + D` get the crude covariance bound `2(W·Ymax)²`. Farther pairs are conditioned on the
clusters within `a = (ρ − D)/2 ≥ κ` of each unit; those two sets of clusters are disjoint, so
Lemma B.1 (`abs_Cov_expZ_le`) bounds the covariance by a constant times `ψ(a)`. Hence

  `Var(θ̂) ≤ (1/n²) ∑ᵢ [ #near(i) · 2W²Y² + K ∑_{far j} ψ((ρᵢⱼ − D)/2) ]`   (`var_expHat_le`).

With the packing bounds (`Deps/Packing.lean`), `#near(i) ≲ r²` and the far sum is bounded by
`∑ s ψ(s) < ∞`, giving `Var(θ̂) ≲ r²/n ≍ 1/mₙ`. This replaces the contour sums in Leung's
proof, which give the sharper `(n mₙ)^{-1/2}` for the far part.
-/
module

public import ExperimentLib.Papers.Leung2022.Leung
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C X : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
  [PseudoMetricSpace X]

/-- The units within [distance `a`](hyp:a) of [unit `i`](hyp:i). -/
noncomputable def ballU (pos : U → X) (i : U) (a : ℝ) : Finset U :=
  Finset.univ.filter fun j => dist (pos i) (pos j) ≤ a

/-- The [clusters of the units within `a` of `i`](goal): Leung's conditioning set `Fᵢ(a)`. -/
noncomputable def ballC (clus : U → C) (pos : U → X) (i : U) (a : ℝ) : Finset C :=
  (ballU pos i a).image clus

omit [DecidableEq U] [Fintype C] in
/-- The conditioning sets of two units at distance `ρ ≥ 2a + D` are disjoint when clusters have
[diameter `< D`](hyp:hD). -/
theorem disjoint_ballC (clus : U → C) (pos : U → X) (D : ℝ)
    (hD : ∀ j k, clus j = clus k → dist (pos j) (pos k) < D) (i j : U) (a : ℝ)
    (h : 2 * a + D ≤ dist (pos i) (pos j)) :
    Disjoint (ballC clus pos i a) (ballC clus pos j a) := by
  rw [Finset.disjoint_left]
  intro c hci hcj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hci
  obtain ⟨v, hv, hvc⟩ := Finset.mem_image.mp hcj
  have hu' := (Finset.mem_filter.mp hu).2
  have hv' := (Finset.mem_filter.mp hv).2
  have huv := hD v u hvc
  have := dist_triangle4 (pos i) (pos u) (pos v) (pos j)
  rw [dist_comm (pos u) (pos v), dist_comm (pos v) (pos j)] at this
  linarith

/-- Exposure weights with at most four watched clusters are at most
`W₄ = 1/p⁴ + 1/(1−p)⁴`. -/
lemma weight_le_four (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (hk : k ≤ 4) :
    1 / p ^ k + 1 / (1 - p) ^ k ≤ 1 / p ^ 4 + 1 / (1 - p) ^ 4 := by
  have h1p : 0 < 1 - p := by linarith
  exact add_le_add
    (one_div_le_one_div_of_le (pow_pos hp0 4) (pow_le_pow_of_le_one hp0.le hp1.le hk))
    (one_div_le_one_div_of_le (pow_pos h1p 4) (pow_le_pow_of_le_one h1p.le (by linarith) hk))

omit [DecidableEq U] in
/-- `Var(θ̂) ≤ (1/n²) ∑ᵢ ∑ⱼ |Cov(Zᵢ, Zⱼ)|`. -/
lemma var_expHat_le_sum_abs_cov (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C)
    (Γ : U → Finset C) (μ : U → (U → Bool) → ℝ) :
    (design (C := C) p hp0.le hp1.le).Var (expHat p clus Γ μ)
      ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, ∑ j,
          |(design (C := C) p hp0.le hp1.le).Cov (expZ p clus Γ μ i) (expZ p clus Γ μ j)| := by
  set D := design (C := C) p hp0.le hp1.le
  have hsum : expHat p clus Γ μ
      = fun z => ∑ i, (1 / (Fintype.card U : ℝ)) * expZ p clus Γ μ i z := by
    funext z; unfold expHat expZ; rw [Finset.mul_sum]
  rw [hsum, FiniteDesign.Var_linear_comb]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [sq, mul_assoc]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card U : ℝ))]
  ring_nf; rfl

/-- Crude covariance bound: `|Cov(f, g)| ≤ 2ab` when `|f| ≤ a` and `|g| ≤ b`. -/
lemma abs_Cov_le_of_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f g : (C → Bool) → ℝ)
    (a b : ℝ) (ha : ∀ z, |f z| ≤ a) (hb : ∀ z, |g z| ≤ b) :
    |(design (C := C) p hp0 hp1).Cov f g| ≤ 2 * a * b := by
  have h := abs_Cov_le_of_approx (C := C) p hp0 hp1 f g f (fun _ => 0) Finset.univ ∅
    (Finset.disjoint_empty_right _) (fun z z' h => by
      congr 1; funext c; exact h c (Finset.mem_univ c)) (fun _ _ _ => rfl)
    a 0 0 b ha (fun _ => by simp) (fun z => by simp) (fun z => by simpa using hb z)
  exact h.trans (le_of_eq (by ring))

omit [DecidableEq U] [Fintype C] in
lemma ballC_mono (clus : U → C) (pos : U → X) (i : U) {a b : ℝ} (h : a ≤ b) :
    ballC clus pos i a ⊆ ballC clus pos i b := by
  intro c hc
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
  exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ((Finset.mem_filter.mp hu).2).trans h⟩, rfl⟩

omit [DecidableEq U] in
/-- **Pairwise covariance bounds.** Under the hypotheses of `var_expHat_le`,
`∑ᵢ ∑ⱼ |Cov(Zᵢ, Zⱼ)| ≤ ∑ᵢ ∑ⱼ bᵢⱼ`, where `bᵢⱼ = 2(W₄Y)²` for `ρᵢⱼ < 2κ + D` and
`bᵢⱼ = 2W₄²(2Y + Ψ₀) ψ((ρᵢⱼ − D)/2)` otherwise. -/
theorem sum_abs_Cov_expZ_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (pos : U → X)
    (κ D : ℝ) (Γ : U → Finset C) (hΓ : ∀ i, Γ i ⊆ ballC clus pos i κ)
    (hΓ4 : ∀ i, (Γ i).card ≤ 4)
    (hD : ∀ j k, clus j = clus k → dist (pos j) (pos k) < D)
    (μ : U → (U → Bool) → ℝ) (Ymax : ℝ) (hY0 : 0 ≤ Ymax) (hY : ∀ k d, |μ k d| ≤ Ymax)
    (ψ : ℝ → ℝ) (Ψ₀ : ℝ) (hψ0 : ∀ s, 0 ≤ ψ s) (hψmax : ∀ s, ψ s ≤ Ψ₀)
    (hψ : ∀ i (s : ℝ) (d d' : U → Bool), (∀ j ∈ ballU pos i s, d j = d' j) →
      |μ i d - μ i d'| ≤ ψ s) :
    let W := 1 / p ^ 4 + 1 / (1 - p) ^ 4
    ∑ i, ∑ j, |(design (C := C) p hp0.le hp1.le).Cov (expZ p clus Γ μ i) (expZ p clus Γ μ j)|
      ≤ ∑ i, ∑ j,
          (if dist (pos i) (pos j) < 2 * κ + D then 2 * (W * Ymax) ^ 2
           else 2 * W ^ 2 * (2 * Ymax + Ψ₀) * ψ ((dist (pos i) (pos j) - D) / 2)) := by
  intro W
  have hwpos : ∀ k : ℕ, 0 ≤ 1 / p ^ k + 1 / (1 - p) ^ k := fun k => by
    have : (0 : ℝ) < p ^ k := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ k := pow_pos (by linarith) _
    positivity
  have hWle : ∀ i, 1 / p ^ (Γ i).card + 1 / (1 - p) ^ (Γ i).card ≤ W :=
    fun i => weight_le_four p hp0 hp1 _ (hΓ4 i)
  have hW0 : 0 ≤ W := hwpos 4
  have hZ : ∀ i z, |expZ p clus Γ μ i z| ≤ W * Ymax := fun i z => by
    unfold expZ
    rw [abs_mul]
    exact mul_le_mul ((abs_weight_le p hp0 hp1 _ z).trans (hWle i)) (hY i _) (abs_nonneg _) hW0
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs with hnear
  · have := abs_Cov_le_of_bound (C := C) p hp0.le hp1.le _ _ _ _ (hZ i) (hZ j)
    linarith [show 2 * (W * Ymax) * (W * Ymax) = 2 * (W * Ymax) ^ 2 by ring]
  · set a := (dist (pos i) (pos j) - D) / 2 with ha
    have hκa : κ ≤ a := by rw [ha]; push Not at hnear; linarith
    have h := abs_Cov_expZ_le p hp0 hp1 clus Γ μ i j (ballC clus pos i a) (ballC clus pos j a)
      (disjoint_ballC clus pos D hD i j a (by rw [ha]; linarith))
      ((hΓ i).trans (ballC_mono clus pos i hκa)) ((hΓ j).trans (ballC_mono clus pos j hκa))
      (ballU pos i a) (ballU pos j a)
      (fun k hk => Finset.mem_image_of_mem clus hk) (fun k hk => Finset.mem_image_of_mem clus hk)
      (ψ a) (ψ a) (hψ i a) (hψ j a) Ymax hY
    dsimp only at h
    refine h.trans ?_
    have hwi := hWle i; have hwj := hWle j
    have hwi0 := hwpos (Γ i).card; have hwj0 := hwpos (Γ j).card
    have hψa := hψ0 a; have hψm := hψmax a
    calc 2 * ((1 / p ^ (Γ i).card + 1 / (1 - p) ^ (Γ i).card) * Ymax *
            ((1 / p ^ (Γ j).card + 1 / (1 - p) ^ (Γ j).card) * ψ a) +
          (1 / p ^ (Γ i).card + 1 / (1 - p) ^ (Γ i).card) * ψ a *
            ((1 / p ^ (Γ j).card + 1 / (1 - p) ^ (Γ j).card) * Ymax) +
          (1 / p ^ (Γ i).card + 1 / (1 - p) ^ (Γ i).card) * ψ a *
            ((1 / p ^ (Γ j).card + 1 / (1 - p) ^ (Γ j).card) * ψ a))
        ≤ 2 * (W * Ymax * (W * ψ a) + W * ψ a * (W * Ymax) + W * ψ a * (W * Ψ₀)) := by
          gcongr
      _ = 2 * W ^ 2 * (2 * Ymax + Ψ₀) * ψ a := by ring


omit [DecidableEq U] in
/-- **Theorem 1 (variance), finite-sample form.** Suppose [Leung's estimator watches at most four
clusters per unit, all within `κ`](hyp:hΓ,hΓ4), [clusters have diameter `< D`](hyp:hD),
[outcomes are bounded by `Ymax`](hyp:hY), and [Assumption 3 holds with a nonnegative
nonincreasing `ψ ≤ Ψ₀`](hyp:hψ,hψ0,hψmax). Then
`Var(θ̂) ≤ (1/n²) ∑ᵢ ∑ⱼ bᵢⱼ`, where `bᵢⱼ = 2(W₄Y)²` for `ρᵢⱼ < 2κ + D` and
`bᵢⱼ = 2W₄²(2Y + Ψ₀) ψ((ρᵢⱼ − D)/2)` otherwise, with `W₄ = 1/p⁴ + 1/(1−p)⁴`. -/
theorem var_expHat_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (pos : U → X)
    (κ D : ℝ) (Γ : U → Finset C) (hΓ : ∀ i, Γ i ⊆ ballC clus pos i κ)
    (hΓ4 : ∀ i, (Γ i).card ≤ 4)
    (hD : ∀ j k, clus j = clus k → dist (pos j) (pos k) < D)
    (μ : U → (U → Bool) → ℝ) (Ymax : ℝ) (hY0 : 0 ≤ Ymax) (hY : ∀ k d, |μ k d| ≤ Ymax)
    (ψ : ℝ → ℝ) (Ψ₀ : ℝ) (hψ0 : ∀ s, 0 ≤ ψ s) (hψmax : ∀ s, ψ s ≤ Ψ₀)
    (hψ : ∀ i (s : ℝ) (d d' : U → Bool), (∀ j ∈ ballU pos i s, d j = d' j) →
      |μ i d - μ i d'| ≤ ψ s) :
    let W := 1 / p ^ 4 + 1 / (1 - p) ^ 4
    (design (C := C) p hp0.le hp1.le).Var (expHat p clus Γ μ)
      ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, ∑ j,
          (if dist (pos i) (pos j) < 2 * κ + D then 2 * (W * Ymax) ^ 2
           else 2 * W ^ 2 * (2 * Ymax + Ψ₀) * ψ ((dist (pos i) (pos j) - D) / 2)) :=
  (var_expHat_le_sum_abs_cov p hp0 hp1 clus Γ μ).trans (mul_le_mul_of_nonneg_left
    (sum_abs_Cov_expZ_le p hp0 hp1 clus pos κ D Γ hΓ hΓ4 hD μ Ymax hY0 hY ψ Ψ₀ hψ0 hψmax hψ)
    (by positivity))

omit [DecidableEq U] in
/-- **Theorem 1 (variance) with neighbor counts.** If every unit has [at most `N` units within
`2κ + D`](hyp:hN) and [its far-pair interference sum `∑_{ρᵢⱼ ≥ 2κ+D} ψ((ρᵢⱼ − D)/2)` is at most
`T`](hyp:hT), then `Var(θ̂) ≤ (2(W₄Y)² N + 2W₄²(2Y + Ψ₀) T)/n`. -/
theorem var_expHat_le_count (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (pos : U → X)
    (κ D : ℝ) (Γ : U → Finset C) (hΓ : ∀ i, Γ i ⊆ ballC clus pos i κ)
    (hΓ4 : ∀ i, (Γ i).card ≤ 4)
    (hD : ∀ j k, clus j = clus k → dist (pos j) (pos k) < D)
    (μ : U → (U → Bool) → ℝ) (Ymax : ℝ) (hY0 : 0 ≤ Ymax) (hY : ∀ k d, |μ k d| ≤ Ymax)
    (ψ : ℝ → ℝ) (Ψ₀ : ℝ) (hψ0 : ∀ s, 0 ≤ ψ s) (hψmax : ∀ s, ψ s ≤ Ψ₀)
    (hψ : ∀ i (s : ℝ) (d d' : U → Bool), (∀ j ∈ ballU pos i s, d j = d' j) →
      |μ i d - μ i d'| ≤ ψ s)
    (N T : ℝ)
    (hN : ∀ i, ((Finset.univ.filter fun j => dist (pos i) (pos j) < 2 * κ + D).card : ℝ) ≤ N)
    (hT : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => ¬ dist (pos i) (pos j) < 2 * κ + D),
      ψ ((dist (pos i) (pos j) - D) / 2) ≤ T) :
    let W := 1 / p ^ 4 + 1 / (1 - p) ^ 4
    (design (C := C) p hp0.le hp1.le).Var (expHat p clus Γ μ)
      ≤ (1 / (Fintype.card U : ℝ)) * (2 * (W * Ymax) ^ 2 * N + 2 * W ^ 2 * (2 * Ymax + Ψ₀)
      * T) := by
  intro W
  have hΨ : 0 ≤ Ψ₀ := (hψ0 0).trans (hψmax 0)
  have hK : 0 ≤ 2 * W ^ 2 * (2 * Ymax + Ψ₀) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
  refine (var_expHat_le p hp0 hp1 clus pos κ D Γ hΓ hΓ4 hD μ Ymax hY0 hY ψ Ψ₀ hψ0 hψmax hψ).trans ?_
  have hrow : ∀ i, (∑ j, (if dist (pos i) (pos j) < 2 * κ + D then 2 * (W * Ymax) ^ 2
      else 2 * W ^ 2 * (2 * Ymax + Ψ₀) * ψ ((dist (pos i) (pos j) - D) / 2)))
      ≤ 2 * (W * Ymax) ^ 2 * N + 2 * W ^ 2 * (2 * Ymax + Ψ₀) * T := by
    intro i
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h0 : 0 ≤ 2 * (W * Ymax) ^ 2 := by positivity
    exact add_le_add (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hN i) h0)
      (mul_le_mul_of_nonneg_left (hT i) hK)
  calc (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, ∑ j, _
      ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ _i : U,
          (2 * (W * Ymax) ^ 2 * N + 2 * W ^ 2 * (2 * Ymax + Ψ₀) * T) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrow i) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos (Fintype.card U) with h | h
        · simp [h]
        · field_simp

end ExperimentLib
