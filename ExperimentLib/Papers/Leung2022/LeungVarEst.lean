/-
M13e: Theorem 4 of Leung (2022): the variance estimator.

  `σ̂² = (m/n²) ∑ᵢ ∑ⱼ (Zᵢ − Z̄)(Zⱼ − Z̄) Aᵢⱼ`,   `Aᵢⱼ = 1[Γᵢ ∩ Γⱼ ≠ ∅]`,
  `Rₙ = (m/n²) ∑ᵢ ∑ⱼ (E Zᵢ − E Z̄)(E Zⱼ − E Z̄) Aᵢⱼ`.

Theorem 4 says `(σ̂² − Rₙ)/σₙ² → 1` in probability. The proof (supplement, Steps 1–3) rests on
the exact decomposition (`sigmaHat_decomp`)

  `σ̂² − Rₙ − σ̃² = G + E + 2F + 2H − 2δP + δ²Q`,

where `σ̃² = (m/n²) ∑∑ Cov(Xᵢ, Xⱼ) Aᵢⱼ` is the variance of the conditional-expectation part,
`δ = θ̂ − E θ̂`, and with `xᵢ = Xᵢ − E Xᵢ`, `aᵢ = Zᵢ − E Zᵢ`, `eᵢ = E Zᵢ − E Z̄`,
`sᵢ = ∑ⱼ Aᵢⱼ`:

* `G = (m/n²) ∑∑ Aᵢⱼ (xᵢxⱼ − Cov(Xᵢ, Xⱼ))`  (mean zero; Leung's `[G]`),
* `E = (m/n²) ∑∑ Aᵢⱼ RᵢRⱼ`, `F = (m/n²) ∑∑ Aᵢⱼ xᵢRⱼ`  (small: `|R| ≤ Wψ(κ)`),
* `H = (m/n²) ∑ᵢ aᵢ ∑ⱼ Aᵢⱼ eⱼ`  (mean zero; Step 2),
* `P = (m/n²) ∑ᵢ (aᵢ + eᵢ) sᵢ`, `Q = (m/n²) ∑ᵢ sᵢ`  (bounded; Step 1).
-/
module

public import ExperimentLib.Papers.Leung2022.LeungCLT
public import Causalean.Experimentation.DesignBased.InProb

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- The [dependency indicator](goal) `Aᵢⱼ = 1[Γᵢ ∩ Γⱼ ≠ ∅]`. -/
noncomputable def depA (Γ : U → Finset C) (i j : U) : ℝ := if Disjoint (Γ i) (Γ j) then 0 else 1

omit [Fintype U] [DecidableEq U] [Fintype C] in
lemma depA_symm (Γ : U → Finset C) (i j : U) : depA Γ i j = depA Γ j i := by
  unfold depA; simp only [disjoint_comm]

omit [Fintype U] [DecidableEq U] [Fintype C] in
lemma depA_nonneg (Γ : U → Finset C) (i j : U) : 0 ≤ depA Γ i j := by
  unfold depA; split_ifs <;> norm_num

omit [Fintype U] [DecidableEq U] [Fintype C] in
lemma depA_le_one (Γ : U → Finset C) (i j : U) : depA Γ i j ≤ 1 := by
  unfold depA; split_ifs <;> norm_num

omit [DecidableEq U] [Fintype C] in
/-- For any symmetric weights, `∑ᵢ∑ⱼ Aᵢⱼ (f i j + f j i) = 2 ∑ᵢ∑ⱼ Aᵢⱼ f i j`. -/
lemma sum_symm_two (Aw : U → U → ℝ) (hA : ∀ i j, Aw i j = Aw j i) (f : U → U → ℝ) :
    ∑ i, ∑ j, Aw i j * (f i j + f j i) = 2 * ∑ i, ∑ j, Aw i j * f i j := by
  have h : ∑ i, ∑ j, Aw i j * f j i = ∑ i, ∑ j, Aw i j * f i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hA]
  simp only [mul_add, Finset.sum_add_distrib, h]
  ring

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- **The decomposition, pointwise algebra.** For reals `Z, X, EZ` indexed by units, with
`R = Z − X`, `x = X − EZ`, `a = Z − EZ`, `e = EZ − mean EZ`, `δ = mean Z − mean EZ` and any
symmetric weights `A`, the centered cross-product sum splits as
`∑∑ A (Zᵢ − Z̄)(Zⱼ − Z̄) − ∑∑ A eᵢeⱼ − ∑∑ A cᵢⱼ
  = ∑∑ A (xᵢxⱼ − cᵢⱼ) + ∑∑ A RᵢRⱼ + 2∑∑ A xᵢRⱼ + 2∑ᵢ aᵢ ∑ⱼ Aᵢⱼ eⱼ
    − 2δ ∑ᵢ (aᵢ + eᵢ) sᵢ + δ² ∑ᵢ sᵢ`. -/
lemma cross_sum_decomp (Aw : U → U → ℝ) (hA : ∀ i j, Aw i j = Aw j i)
    (Z X EZ : U → ℝ) (Zbar EZbar : ℝ) (c : U → U → ℝ) :
    let R := fun i => Z i - X i
    let x := fun i => X i - EZ i
    let a := fun i => Z i - EZ i
    let e := fun i => EZ i - EZbar
    let δ := Zbar - EZbar
    ∑ i, ∑ j, Aw i j * ((Z i - Zbar) * (Z j - Zbar)) - ∑ i, ∑ j, Aw i j * (e i * e j)
        - ∑ i, ∑ j, Aw i j * c i j
      = ∑ i, ∑ j, Aw i j * (x i * x j - c i j) + ∑ i, ∑ j, Aw i j * (R i * R j)
        + 2 * ∑ i, ∑ j, Aw i j * (x i * R j) + 2 * ∑ i, a i * ∑ j, Aw i j * e j
        - 2 * δ * ∑ i, (a i + e i) * ∑ j, Aw i j + δ ^ 2 * ∑ i, ∑ j, Aw i j := by
  intro R x a e δ
  -- pointwise: (Zᵢ − Z̄)(Zⱼ − Z̄) = (aᵢ + eᵢ − δ)(aⱼ + eⱼ − δ)
  have hpt : ∀ i j, (Z i - Zbar) * (Z j - Zbar)
      = (x i * x j + R i * R j + (x i * R j + x j * R i)) + (a i * e j + a j * e i)
        + e i * e j - δ * ((a i + e i) + (a j + e j)) + δ ^ 2 := by
    intro i j; simp only [R, x, a, e, δ]; ring
  have h1 := sum_symm_two Aw hA (fun i j => x i * R j)
  have h2 := sum_symm_two Aw hA (fun i j => a i * e j)
  have h3 := sum_symm_two Aw hA (fun i j => a i + e i)

  have e2 : ∑ i, ∑ j, Aw i j * (a i * e j) = ∑ i, a i * ∑ j, Aw i j * e j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ i, ∑ j, Aw i j * (a i + e i) = ∑ i, (a i + e i) * ∑ j, Aw i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have expand : ∑ i, ∑ j, Aw i j * ((Z i - Zbar) * (Z j - Zbar))
      = ∑ i, ∑ j, Aw i j * (x i * x j) + ∑ i, ∑ j, Aw i j * (R i * R j)
        + ∑ i, ∑ j, Aw i j * (x i * R j + x j * R i)
        + ∑ i, ∑ j, Aw i j * (a i * e j + a j * e i) + ∑ i, ∑ j, Aw i j * (e i * e j)
        - δ * ∑ i, ∑ j, Aw i j * ((a i + e i) + (a j + e j))
        + δ ^ 2 * ∑ i, ∑ j, Aw i j := by
    simp only [hpt, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [expand, h1, h2, h3, e2, e3]
  have hc : ∑ i, ∑ j, Aw i j * (x i * x j - c i j)
      = ∑ i, ∑ j, Aw i j * (x i * x j) - ∑ i, ∑ j, Aw i j * c i j := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hc]
  ring

/-! ### Variance bounds for the random pieces -/

omit [Fintype U] [DecidableEq U] in
/-- Functions of `Γᵢ ∪ Γⱼ` and of `Γₖ ∪ Γₗ` are uncorrelated unless one of `k, l` depends on
`i` or `j`: `|Cov(yᵢⱼ, yₖₗ)| ≤ 2b⁴ (Aᵢₖ + Aⱼₖ + Aᵢₗ + Aⱼₗ)` for `yᵢⱼ = xᵢxⱼ`, `|x| ≤ b`. -/
lemma abs_cov_prod_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (Γ : U → Finset C)
    (x : U → (C → Bool) → ℝ)
    (hx : ∀ i (z z' : C → Bool), (∀ c ∈ Γ i, z c = z' c) → x i z = x i z')
    (b : ℝ) (hb : ∀ i z, |x i z| ≤ b) (i j k l : U) :
    |(design (C := C) p hp0.le hp1.le).Cov (fun z => x i z * x j z) (fun z => x k z * x l z)|
      ≤ 2 * b ^ 4 * (depA Γ i k + depA Γ j k + depA Γ i l + depA Γ j l) := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb i (fun _ => false))
  have hprod : ∀ u v z, |x u z * x v z| ≤ b ^ 2 := fun u v z => by
    rw [abs_mul, sq]; exact mul_le_mul (hb u z) (hb v z) (abs_nonneg _) hb0
  by_cases h : Disjoint (Γ i) (Γ k) ∧ Disjoint (Γ j) (Γ k) ∧ Disjoint (Γ i) (Γ l) ∧
      Disjoint (Γ j) (Γ l)
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hdisj : Disjoint (Γ i ∪ Γ j) (Γ k ∪ Γ l) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨h1, h3⟩, h2, h4⟩
    have : (design (C := C) p hp0.le hp1.le).Cov (fun z => x i z * x j z)
        (fun z => x k z * x l z) = 0 := by
      unfold design clusterDesign bernoulliDesign
      exact FiniteDesign.Cov_prod_disjoint_zero _ _ _ hdisj _ _
        (fun w w' hw => by
          rw [hx i w w' fun c hc => hw c (Finset.mem_union_left _ hc),
            hx j w w' fun c hc => hw c (Finset.mem_union_right _ hc)])
        (fun w w' hw => by
          rw [hx k w w' fun c hc => hw c (Finset.mem_union_left _ hc),
            hx l w w' fun c hc => hw c (Finset.mem_union_right _ hc)])
    rw [this, abs_zero]
    have := depA_nonneg Γ i k; have := depA_nonneg Γ j k
    have := depA_nonneg Γ i l; have := depA_nonneg Γ j l
    positivity
  · have hone : 1 ≤ depA Γ i k + depA Γ j k + depA Γ i l + depA Γ j l := by
      have := depA_nonneg Γ i k; have := depA_nonneg Γ j k
      have := depA_nonneg Γ i l; have := depA_nonneg Γ j l
      simp only [not_and_or] at h
      rcases h with h | h | h | h
      · have : depA Γ i k = 1 := by simp [depA, h]
        linarith
      · have : depA Γ j k = 1 := by simp [depA, h]
        linarith
      · have : depA Γ i l = 1 := by simp [depA, h]
        linarith
      · have : depA Γ j l = 1 := by simp [depA, h]
        linarith
    have hc := abs_Cov_le_of_bound (C := C) p hp0.le hp1.le _ _ (b ^ 2) (b ^ 2)
      (hprod i j) (hprod k l)
    calc _ ≤ 2 * b ^ 2 * b ^ 2 := hc
      _ = 2 * b ^ 4 * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hone (by positivity)

omit [DecidableEq U] in
/-- **Leung's `[G]` term, (S.4)–(S.5).** If [each `xᵢ` depends only on `Γᵢ`](hyp:hx) and is
[bounded by `b`](hyp:hb), and [every unit depends on at most `Δ` others](hyp:hΔ), then
`Var(∑ᵢ∑ⱼ Aᵢⱼ xᵢ xⱼ) ≤ 8 b⁴ n Δ³`. -/
theorem var_G_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (Γ : U → Finset C)
    (x : U → (C → Bool) → ℝ)
    (hx : ∀ i (z z' : C → Bool), (∀ c ∈ Γ i, z c = z' c) → x i z = x i z')
    (b : ℝ) (hb : ∀ i z, |x i z| ≤ b) (Δ : ℝ) (hΔ : ∀ i, ∑ j, depA Γ i j ≤ Δ) :
    (design (C := C) p hp0.le hp1.le).Var (fun z => ∑ i, ∑ j, depA Γ i j * (x i z * x j z))
      ≤ 8 * b ^ 4 * (Fintype.card U : ℝ) * Δ ^ 3 := by
  set D := design (C := C) p hp0.le hp1.le
  rcases isEmpty_or_nonempty U with hU | hU
  · have h0 : (fun z => ∑ i, ∑ j, depA Γ i j * (x i z * x j z)) = fun _ => (0 : ℝ) := by
      funext z; simp
    rw [h0]
    unfold FiniteDesign.Var
    simp
  obtain ⟨u⟩ := hU
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb u (fun _ => false))
  have hΔ0 : 0 ≤ Δ := (Finset.sum_nonneg fun j _ => depA_nonneg Γ u j).trans (hΔ u)
  have hcol : ∀ l, ∑ k, depA Γ k l ≤ Δ := fun l => by
    simpa only [depA_symm Γ _ l] using hΔ l
  set cq : U × U → ℝ := fun q => depA Γ q.1 q.2
  set Xq : U × U → (C → Bool) → ℝ := fun q z => x q.1 z * x q.2 z
  have hsum : (fun z => ∑ i, ∑ j, depA Γ i j * (x i z * x j z))
      = fun z => ∑ q ∈ (Finset.univ : Finset (U × U)), cq q * Xq q z := by
    funext z; rw [← Fintype.sum_prod_type']
  rw [hsum, FiniteDesign.Var_linear_comb D Finset.univ cq Xq]
  -- bound every covariance by the dependency indicators
  have hterm : ∀ q q' : U × U,
      depA Γ q.1 q.2 * depA Γ q'.1 q'.2 *
          D.Cov (fun z => x q.1 z * x q.2 z) (fun z => x q'.1 z * x q'.2 z)
        ≤ depA Γ q.1 q.2 * (depA Γ q'.1 q'.2 * (2 * b ^ 4 * (depA Γ q.1 q'.1 + depA Γ q.2 q'.1
            + depA Γ q.1 q'.2 + depA Γ q.2 q'.2))) := by
    intro q q'
    have hA := mul_nonneg (depA_nonneg Γ q.1 q.2) (depA_nonneg Γ q'.1 q'.2)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (abs_cov_prod_le p hp0 hp1 Γ x hx b hb q.1 q.2 q'.1 q'.2)) hA
  refine (Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun q' _ => hterm q q').trans ?_
  -- the inner sum over (k, l) is at most 8 b⁴ Δ²
  have hinner : ∀ i j : U, ∑ q' : U × U, depA Γ q'.1 q'.2 * (2 * b ^ 4 *
      (depA Γ i q'.1 + depA Γ j q'.1 + depA Γ i q'.2 + depA Γ j q'.2)) ≤ 8 * b ^ 4 * Δ ^ 2 := by
    intro i j
    rw [Fintype.sum_prod_type]
    -- ∑ₖ∑ₗ Aₖₗ Aₐₖ ≤ Δ² and ∑ₖ∑ₗ Aₖₗ Aₐₗ ≤ Δ²
    have hk : ∀ a : U, ∑ k, ∑ l, depA Γ k l * depA Γ a k ≤ Δ ^ 2 := fun a => by
      calc ∑ k, ∑ l, depA Γ k l * depA Γ a k = ∑ k, depA Γ a k * ∑ l, depA Γ k l := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
        _ ≤ ∑ k, depA Γ a k * Δ :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hΔ k) (depA_nonneg Γ a k)
        _ = (∑ k, depA Γ a k) * Δ := by rw [Finset.sum_mul]
        _ ≤ Δ * Δ := mul_le_mul_of_nonneg_right (hΔ a) hΔ0
        _ = Δ ^ 2 := by ring
    have hl : ∀ a : U, ∑ k, ∑ l, depA Γ k l * depA Γ a l ≤ Δ ^ 2 := fun a => by
      rw [Finset.sum_comm]
      calc ∑ l, ∑ k, depA Γ k l * depA Γ a l = ∑ l, depA Γ a l * ∑ k, depA Γ k l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ l, depA Γ a l * Δ :=
            Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hcol l) (depA_nonneg Γ a l)
        _ = (∑ l, depA Γ a l) * Δ := by rw [Finset.sum_mul]
        _ ≤ Δ * Δ := mul_le_mul_of_nonneg_right (hΔ a) hΔ0
        _ = Δ ^ 2 := by ring
    have hsplit : ∑ k, ∑ l, depA Γ k l * (2 * b ^ 4 *
        (depA Γ i k + depA Γ j k + depA Γ i l + depA Γ j l))
        = 2 * b ^ 4 * (∑ k, ∑ l, depA Γ k l * depA Γ i k + ∑ k, ∑ l, depA Γ k l * depA Γ j k
          + ∑ k, ∑ l, depA Γ k l * depA Γ i l + ∑ k, ∑ l, depA Γ k l * depA Γ j l) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hsplit]
    have := hk i; have := hk j; have := hl i; have := hl j
    have hb4 : 0 ≤ 2 * b ^ 4 := by positivity
    nlinarith
  calc ∑ q : U × U, ∑ q' : U × U, depA Γ q.1 q.2 * (depA Γ q'.1 q'.2 * (2 * b ^ 4 *
          (depA Γ q.1 q'.1 + depA Γ q.2 q'.1 + depA Γ q.1 q'.2 + depA Γ q.2 q'.2)))
      = ∑ q : U × U, depA Γ q.1 q.2 * ∑ q' : U × U, depA Γ q'.1 q'.2 * (2 * b ^ 4 *
          (depA Γ q.1 q'.1 + depA Γ q.2 q'.1 + depA Γ q.1 q'.2 + depA Γ q.2 q'.2)) := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ q : U × U, depA Γ q.1 q.2 * (8 * b ^ 4 * Δ ^ 2) :=
        Finset.sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_left (hinner q.1 q.2) (depA_nonneg Γ q.1 q.2)
    _ = (∑ i, ∑ j, depA Γ i j) * (8 * b ^ 4 * Δ ^ 2) := by
        rw [← Finset.sum_mul, Fintype.sum_prod_type]
    _ ≤ ((Fintype.card U : ℝ) * Δ) * (8 * b ^ 4 * Δ ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc ∑ i, ∑ j, depA Γ i j ≤ ∑ _i : U, Δ := Finset.sum_le_sum fun i _ => hΔ i
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by ring

/-! ### Probability helpers -/

section Helpers

open Filter Topology

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]

/-- Chebyshev for mean-zero statistics with vanishing variance. -/
lemma pr_tendsto_zero_of_var (D : ∀ n, FiniteDesign (Ω n)) (X : ∀ n, Ω n → ℝ)
    (hE : ∀ n, (D n).E (X n) = 0) (hV : Tendsto (fun n => (D n).Var (X n)) atTop (𝓝 0))
    (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n => (D n).Pr (fun z => t ≤ |X n z|)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (D n).Pr_nonneg _) (fun n => ?_)
    (by simpa using hV.div_const (t ^ 2))
  have := (D n).chebyshev (X n) ht
  simp only [hE n, sub_zero] at this
  exact this

/-- If `|Y| ≤ K₁|G| + K₂|H| + K₃|δ| + dₙ` eventually, with `G, H, δ → 0` in probability and
`dₙ → 0`, then `Y → 0` in probability. -/
lemma pr_tendsto_zero_of_le (D : ∀ n, FiniteDesign (Ω n)) (Y G H δ : ∀ n, Ω n → ℝ)
    (d : ℕ → ℝ) (K₁ K₂ K₃ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    (hle : ∀ᶠ n in atTop, ∀ z, |Y n z| ≤ K₁ * |G n z| + K₂ * |H n z| + K₃ * |δ n z| + d n)
    (hG : ∀ t, 0 < t → Tendsto (fun n => (D n).Pr (fun z => t ≤ |G n z|)) atTop (𝓝 0))
    (hH : ∀ t, 0 < t → Tendsto (fun n => (D n).Pr (fun z => t ≤ |H n z|)) atTop (𝓝 0))
    (hδ : ∀ t, 0 < t → Tendsto (fun n => (D n).Pr (fun z => t ≤ |δ n z|)) atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 0)) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => (D n).Pr (fun z => η ≤ |Y n z|)) atTop (𝓝 0) := by
  classical
  have hd' : ∀ᶠ n in atTop, d n < η / 4 := hd.eventually (gt_mem_nhds (by linarith))
  set t₁ := η / (4 * (K₁ + 1)); set t₂ := η / (4 * (K₂ + 1)); set t₃ := η / (4 * (K₃ + 1))
  have ht₁ : 0 < t₁ := by positivity
  have ht₂ : 0 < t₂ := by positivity
  have ht₃ : 0 < t₃ := by positivity
  have hsum := ((hG t₁ ht₁).add (hH t₂ ht₂)).add (hδ t₃ ht₃)
  simp only [add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall fun n => (D n).Pr_nonneg _) ?_ hsum
  filter_upwards [hle, hd'] with n hn hdn
  -- the event is covered by the three events
  have hcover : ∀ z, η ≤ |Y n z| → (t₁ ≤ |G n z| ∨ t₂ ≤ |H n z|) ∨ t₃ ≤ |δ n z| := by
    intro z hz
    by_contra hc
    push Not at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have e1 : K₁ * |G n z| < η / 4 := by
      calc K₁ * |G n z| ≤ (K₁ + 1) * |G n z| := by nlinarith [abs_nonneg (G n z)]
        _ < (K₁ + 1) * t₁ := mul_lt_mul_of_pos_left h1 (by linarith)
        _ = η / 4 := by simp only [t₁]; field_simp
    have e2 : K₂ * |H n z| < η / 4 := by
      calc K₂ * |H n z| ≤ (K₂ + 1) * |H n z| := by nlinarith [abs_nonneg (H n z)]
        _ < (K₂ + 1) * t₂ := mul_lt_mul_of_pos_left h2 (by linarith)
        _ = η / 4 := by simp only [t₂]; field_simp
    have e3 : K₃ * |δ n z| < η / 4 := by
      calc K₃ * |δ n z| ≤ (K₃ + 1) * |δ n z| := by nlinarith [abs_nonneg (δ n z)]
        _ < (K₃ + 1) * t₃ := mul_lt_mul_of_pos_left h3 (by linarith)
        _ = η / 4 := by simp only [t₃]; field_simp
    have := hn z
    linarith
  calc (D n).Pr (fun z => η ≤ |Y n z|)
      ≤ (D n).Pr (fun z => (t₁ ≤ |G n z| ∨ t₂ ≤ |H n z|) ∨ t₃ ≤ |δ n z|) :=
        (D n).Pr_mono _ _ hcover
    _ ≤ (D n).Pr (fun z => t₁ ≤ |G n z| ∨ t₂ ≤ |H n z|) + (D n).Pr (fun z => t₃ ≤ |δ n z|) :=
        FiniteDesign.Pr_or_le (D n) _ _
    _ ≤ _ := by
        have := FiniteDesign.Pr_or_le (D n) (fun z => t₁ ≤ |G n z|) (fun z => t₂ ≤ |H n z|)
        linarith

end Helpers

omit [DecidableEq U] in
/-- The variance of the conditional-expectation sum only involves dependent pairs:
`Var(∑ Xᵢ) = ∑ᵢ∑ⱼ Aᵢⱼ Cov(Xᵢ, Xⱼ)` when each `Xᵢ` depends only on `Γᵢ`. -/
lemma var_sum_dep (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (Γ : U → Finset C)
    (X : U → (C → Bool) → ℝ)
    (hX : ∀ i (z z' : C → Bool), (∀ c ∈ Γ i, z c = z' c) → X i z = X i z') :
    (design (C := C) p hp0.le hp1.le).Var (fun z => ∑ i, X i z)
      = ∑ i, ∑ j, depA Γ i j * (design (C := C) p hp0.le hp1.le).Cov (X i) (X j) := by
  have : (fun z => ∑ i, X i z) = fun z => ∑ i ∈ Finset.univ, (1 : ℝ) * X i z := by simp
  rw [this, FiniteDesign.Var_linear_comb]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold depA
  split_ifs with h
  · rw [zero_mul]
    have : (design (C := C) p hp0.le hp1.le).Cov (X i) (X j) = 0 := by
      unfold design clusterDesign bernoulliDesign
      exact FiniteDesign.Cov_prod_disjoint_zero _ _ _ h _ _ (hX i) (hX j)
    rw [this, mul_zero]
  · ring

/-! ### Theorem 4, fixed `n` -/

section Fixed

variable (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (Γ : U → Finset C)
  (μ : U → (U → Bool) → ℝ) (M : ℝ)

/-- Leung's [variance estimator](goal)
`σ̂² = (m/n²) ∑ᵢ∑ⱼ (Zᵢ − Z̄)(Zⱼ − Z̄) Aᵢⱼ`, with `m` the number of clusters. -/
noncomputable def sigmaHat (z : C → Bool) : ℝ :=
  M / (Fintype.card U : ℝ) ^ 2 * ∑ i, ∑ j, depA Γ i j *
    ((expZ p clus Γ μ i z - expHat p clus Γ μ z) * (expZ p clus Γ μ j z - expHat p clus Γ μ z))

/-- The [bias term](goal) `Rₙ = (m/n²) ∑ᵢ∑ⱼ (E Zᵢ − E Z̄)(E Zⱼ − E Z̄) Aᵢⱼ` of Theorem 4. -/
noncomputable def biasR : ℝ :=
  M / (Fintype.card U : ℝ) ^ 2 * ∑ i, ∑ j, depA Γ i j *
    (((design (C := C) p hp0.le hp1.le).E (expZ p clus Γ μ i)
        - (design (C := C) p hp0.le hp1.le).E (expHat p clus Γ μ))
      * ((design (C := C) p hp0.le hp1.le).E (expZ p clus Γ μ j)
        - (design (C := C) p hp0.le hp1.le).E (expHat p clus Γ μ)))

end Fixed

omit [DecidableEq U] [Fintype C] in
/-- `|∑ᵢ∑ⱼ Aᵢⱼ fᵢⱼ| ≤ n Δ B` when `|f| ≤ B` and every row of `A` sums to at most `Δ`. -/
lemma abs_sumA_le (Γ : U → Finset C) (Δ : ℝ) (hΔ : ∀ i, ∑ j, depA Γ i j ≤ Δ)
    (f : U → U → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ i j, |f i j| ≤ B) :
    |∑ i, ∑ j, depA Γ i j * f i j| ≤ (Fintype.card U : ℝ) * Δ * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |∑ j, depA Γ i j * f i j| ≤ ∑ i, ∑ j, depA Γ i j * B := by
        refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_of_nonneg (depA_nonneg Γ i j)]
        exact mul_le_mul_of_nonneg_left (hf i j) (depA_nonneg Γ i j)
    _ = ∑ i, (∑ j, depA Γ i j) * B := by simp only [Finset.sum_mul]
    _ ≤ ∑ _i : U, Δ * B := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hΔ i) hB
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

set_option maxHeartbeats 1000000 in
omit [DecidableEq U] in
/-- **Theorem 4, finite-sample core.** With [row sums of `A` at most `c n/m`](hyp:hdeg),
[outcomes bounded by `Y`](hyp:hY), [at most four watched clusters](hyp:hΓ4) and [remainders
bounded by `ε`](hyp:hR), for every assignment `z`,
`|σ̂² − Rₙ − σ̃²| ≤ |G| + 2|H| + 10 W₄ Y c |δ| + (c ε² + 4 W₄ Y c ε)`, where
`σ̃² = (m/n²) ∑∑ Aᵢⱼ Cov(Xᵢ, Xⱼ)`, `G = (m/n²) ∑∑ Aᵢⱼ (xᵢxⱼ − Cov(Xᵢ, Xⱼ))`,
`H = (m/n²) ∑ᵢ (Zᵢ − E Zᵢ) ∑ⱼ Aᵢⱼ (E Zⱼ − E Z̄)` and `δ = θ̂ − E θ̂`. -/
theorem sigmaHat_bound (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (Γ : U → Finset C)
    (μ : U → (U → Bool) → ℝ) (M : ℝ) (hM : 0 < M) (hN : 0 < Fintype.card U)
    (c : ℝ) (hc : 0 ≤ c) (hdeg : ∀ i, ∑ j, depA Γ i j ≤ c * (Fintype.card U : ℝ) / M)
    (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ k d, |μ k d| ≤ Y) (hΓ4 : ∀ i, (Γ i).card ≤ 4)
    (ε : ℝ) (hε : 0 ≤ ε) (hR : ∀ i z, |remZ p hp0 hp1 clus Γ μ i z| ≤ ε) (z : C → Bool) :
    let D := design (C := C) p hp0.le hp1.le
    let N : ℝ := Fintype.card U
    let W := 1 / p ^ 4 + 1 / (1 - p) ^ 4
    let X := condZ p hp0 hp1 clus Γ μ
    let EZ := fun i => D.E (expZ p clus Γ μ i)
    |sigmaHat p clus Γ μ M z - biasR p hp0 hp1 clus Γ μ M
        - M / N ^ 2 * ∑ i, ∑ j, depA Γ i j * D.Cov (X i) (X j)|
      ≤ |M / N ^ 2 * ∑ i, ∑ j, depA Γ i j * ((X i z - EZ i) * (X j z - EZ j) - D.Cov (X i) (X j))|
        + 2 * |M / N ^ 2 * ∑ i, (expZ p clus Γ μ i z - EZ i) *
            ∑ j, depA Γ i j * (EZ j - D.E (expHat p clus Γ μ))|
        + 10 * W * Y * c * |expHat p clus Γ μ z - D.E (expHat p clus Γ μ)|
        + (c * ε ^ 2 + 4 * W * Y * c * ε) := by
  intro D N W X EZ
  have hN0 : (0 : ℝ) < N := by show (0 : ℝ) < (Fintype.card U : ℝ); exact_mod_cast hN
  have hW0 : 0 ≤ W := by
    have : (0 : ℝ) < p ^ 4 := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ 4 := pow_pos (by linarith) _
    positivity
  set Δ := c * N / M
  have hΔ0 : 0 ≤ Δ := by positivity
  have hfac : M / N ^ 2 * (N * Δ) = c := by simp only [Δ]; field_simp
  have hMN : 0 ≤ M / N ^ 2 := by positivity
  -- basic bounds
  have hZb : ∀ i z, |expZ p clus Γ μ i z| ≤ W * Y := fun i z => by
    unfold expZ; rw [abs_mul]
    exact mul_le_mul ((abs_weight_le p hp0 hp1 _ z).trans (weight_le_four p hp0 hp1 _ (hΓ4 i)))
      (hY i _) (abs_nonneg _) hW0
  have hXb : ∀ i z, |X i z| ≤ W * Y := fun i z =>
    abs_condAvg_le p hp0.le hp1.le _ _ _ (hZb i) z
  have hEZb : ∀ i, |EZ i| ≤ W * Y := fun i => FiniteDesign.abs_E_le _ (hZb i)
  have hθb : ∀ z, |expHat p clus Γ μ z| ≤ W * Y := fun z => by
    unfold expHat
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / N)]
    calc 1 / N * |∑ i, _| ≤ 1 / N * ∑ _i : U, W * Y := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => ?_)) (by positivity)
          exact hZb i z
      _ = W * Y := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp only [N]; field_simp
  have hEθb : |D.E (expHat p clus Γ μ)| ≤ W * Y := FiniteDesign.abs_E_le _ hθb
  have hEX : ∀ i, D.E (X i) = EZ i := fun i => E_condAvg p hp0.le hp1.le _ _
  -- the mean identities
  have hθ : expHat p clus Γ μ z = (∑ i, expZ p clus Γ μ i z) / N := by
    unfold expHat expZ; simp only [N]; ring
  have hEθ : D.E (expHat p clus Γ μ) = (∑ i, EZ i) / N := by
    have : expHat p clus Γ μ = fun z => (1 / N) * ∑ i, expZ p clus Γ μ i z := by
      funext z; unfold expHat expZ; rfl
    rw [this, FiniteDesign.E_const_mul, FiniteDesign.E_sum]; ring
  -- the decomposition
  have hdec := cross_sum_decomp (depA Γ) (depA_symm Γ) (fun i => expZ p clus Γ μ i z)
    (fun i => X i z) EZ (expHat p clus Γ μ z) (D.E (expHat p clus Γ μ))
    (fun i j => D.Cov (X i) (X j))
  simp only at hdec
  have hlhs : sigmaHat p clus Γ μ M z - biasR p hp0 hp1 clus Γ μ M
      - M / N ^ 2 * ∑ i, ∑ j, depA Γ i j * D.Cov (X i) (X j)
      = M / N ^ 2 * (∑ i, ∑ j, depA Γ i j * ((expZ p clus Γ μ i z - expHat p clus Γ μ z)
            * (expZ p clus Γ μ j z - expHat p clus Γ μ z))
          - ∑ i, ∑ j, depA Γ i j * ((EZ i - D.E (expHat p clus Γ μ))
            * (EZ j - D.E (expHat p clus Γ μ)))
          - ∑ i, ∑ j, depA Γ i j * D.Cov (X i) (X j)) := by
    unfold sigmaHat biasR; ring
  rw [hlhs, hdec]
  -- remainders are `Z − X`
  have hRdef : ∀ i, expZ p clus Γ μ i z - X i z = remZ p hp0 hp1 clus Γ μ i z := fun i => rfl
  simp only [hRdef]
  set δ := expHat p clus Γ μ z - D.E (expHat p clus Γ μ)
  have hδb : |δ| ≤ 2 * (W * Y) := (abs_sub _ _).trans (by linarith [hθb z])
  -- bound each piece
  have hRR : |∑ i, ∑ j, depA Γ i j * (remZ p hp0 hp1 clus Γ μ i z * remZ p hp0 hp1 clus Γ μ j z)|
      ≤ N * Δ * ε ^ 2 := abs_sumA_le Γ Δ hdeg _ _ (sq_nonneg ε) fun i j => by
        rw [abs_mul, sq]; exact mul_le_mul (hR i z) (hR j z) (abs_nonneg _) hε
  have hxR : |∑ i, ∑ j, depA Γ i j * ((X i z - EZ i) * remZ p hp0 hp1 clus Γ μ j z)|
      ≤ N * Δ * (2 * (W * Y) * ε) := abs_sumA_le Γ Δ hdeg _ _ (by positivity) fun i j => by
        rw [abs_mul]
        exact mul_le_mul ((abs_sub _ _).trans (by linarith [hXb i z, hEZb i])) (hR j z)
          (abs_nonneg _) (by positivity)
  have hP : |∑ i, (expZ p clus Γ μ i z - EZ i + (EZ i - D.E (expHat p clus Γ μ)))
      * ∑ j, depA Γ i j| ≤ N * Δ * (4 * (W * Y)) := by
    have : ∑ i, (expZ p clus Γ μ i z - EZ i + (EZ i - D.E (expHat p clus Γ μ)))
        * ∑ j, depA Γ i j = ∑ i, ∑ j, depA Γ i j *
          (expZ p clus Γ μ i z - EZ i + (EZ i - D.E (expHat p clus Γ μ))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    exact abs_sumA_le Γ Δ hdeg _ _ (by positivity) fun i j => by
      have := hZb i z; have := hEθb
      calc _ ≤ |expZ p clus Γ μ i z - EZ i| + |EZ i - D.E (expHat p clus Γ μ)| := abs_add_le _ _
        _ ≤ (W * Y + W * Y) + (W * Y + W * Y) := add_le_add
            ((abs_sub _ _).trans (by linarith [hEZb i]))
            ((abs_sub _ _).trans (by linarith [hEZb i]))
        _ = _ := by ring
  have hQ : |∑ i, ∑ j, depA Γ i j| ≤ N * Δ * 1 :=
    by simpa using abs_sumA_le Γ Δ hdeg (fun _ _ => 1) 1 zero_le_one fun _ _ => by simp
  -- assemble
  set Gs := ∑ i, ∑ j, depA Γ i j * ((X i z - EZ i) * (X j z - EZ j) - D.Cov (X i) (X j))
  set Hs := ∑ i, (expZ p clus Γ μ i z - EZ i) * ∑ j, depA Γ i j * (EZ j - D.E (expHat p clus Γ μ))
  set RR := ∑ i, ∑ j, depA Γ i j * (remZ p hp0 hp1 clus Γ μ i z * remZ p hp0 hp1 clus Γ μ j z)
  set xR := ∑ i, ∑ j, depA Γ i j * ((X i z - EZ i) * remZ p hp0 hp1 clus Γ μ j z)
  set Ps := ∑ i, (expZ p clus Γ μ i z - EZ i + (EZ i - D.E (expHat p clus Γ μ))) * ∑ j, depA Γ i j
  set Qs := ∑ i, ∑ j, depA Γ i j
  have hGabs : |M / N ^ 2 * Gs| = M / N ^ 2 * |Gs| := by rw [abs_mul, abs_of_nonneg hMN]
  have hHabs : |M / N ^ 2 * Hs| = M / N ^ 2 * |Hs| := by rw [abs_mul, abs_of_nonneg hMN]
  rw [hGabs, hHabs, abs_mul, abs_of_nonneg hMN]
  have htri : |Gs + RR + 2 * xR + 2 * Hs - 2 * δ * Ps + δ ^ 2 * Qs|
      ≤ |Gs| + |RR| + 2 * |xR| + 2 * |Hs| + 2 * |δ| * |Ps| + |δ| ^ 2 * |Qs| := by
    have a1 := le_abs_self Gs; have a2 := neg_abs_le Gs
    have a3 := le_abs_self RR; have a4 := neg_abs_le RR
    have a5 := le_abs_self xR; have a6 := neg_abs_le xR
    have a7 := le_abs_self Hs; have a8 := neg_abs_le Hs
    have b1 : δ * Ps ≤ |δ| * |Ps| := by rw [← abs_mul]; exact le_abs_self _
    have b2 : -(|δ| * |Ps|) ≤ δ * Ps := by rw [← abs_mul]; exact neg_abs_le _
    have c1 : δ ^ 2 * Qs ≤ |δ| ^ 2 * |Qs| := by rw [← abs_pow, ← abs_mul]; exact le_abs_self _
    have c2 : -(|δ| ^ 2 * |Qs|) ≤ δ ^ 2 * Qs := by
      rw [← abs_pow, ← abs_mul]; exact neg_abs_le _
    rw [abs_le]; constructor <;> linarith
  have hk : M / N ^ 2 * (N * Δ) = c := hfac
  have hδ2 : |δ| ^ 2 ≤ 2 * (W * Y) * |δ| := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hδb (abs_nonneg _)
  calc M / N ^ 2 * |Gs + RR + 2 * xR + 2 * Hs - 2 * δ * Ps + δ ^ 2 * Qs|
      ≤ M / N ^ 2 * (|Gs| + |RR| + 2 * |xR| + 2 * |Hs| + 2 * |δ| * |Ps| + |δ| ^ 2 * |Qs|) :=
        mul_le_mul_of_nonneg_left htri hMN
    _ ≤ M / N ^ 2 * (|Gs| + N * Δ * ε ^ 2 + 2 * (N * Δ * (2 * (W * Y) * ε)) + 2 * |Hs|
          + 2 * |δ| * (N * Δ * (4 * (W * Y))) + 2 * (W * Y) * |δ| * (N * Δ * 1)) := by
        gcongr
    _ = M / N ^ 2 * |Gs| + 2 * (M / N ^ 2 * |Hs|)
          + 10 * W * Y * (M / N ^ 2 * (N * Δ)) * |δ|
          + ((M / N ^ 2 * (N * Δ)) * ε ^ 2 + 4 * W * Y * (M / N ^ 2 * (N * Δ)) * ε) := by ring
    _ = _ := by rw [hk]

/-! ### Theorem 4 -/

section Asymptotic

open Filter Topology

omit [DecidableEq U] in
/-- Variance of a weighted sum of summands: `Var(∑ wᵢ Zᵢ) ≤ (max |w|)² ∑∑ |Cov(Zᵢ, Zⱼ)|`. -/
lemma var_weighted_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (Zf : U → (C → Bool) → ℝ)
    (w : U → ℝ) (B : ℝ) (hw : ∀ i, |w i| ≤ B) :
    (design (C := C) p hp0.le hp1.le).Var (fun z => ∑ i, w i * Zf i z)
      ≤ B ^ 2 * ∑ i, ∑ j, |(design (C := C) p hp0.le hp1.le).Cov (Zf i) (Zf j)| := by
  rw [FiniteDesign.Var_linear_comb, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, sq]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hw i)
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hw i) (hw j) (abs_nonneg _) hB0) (abs_nonneg _)

/-- **Theorem 4 (consistency of the variance estimator).** Under the hypotheses of
`expHat_clt`, suppose also [the remainders are uniformly small, `|Rᵢ| ≤ εₙ → 0`](hyp:hε,hR)
(on the grid, `εₙ = W₄ ψ(rₙ/2)`) and [the summands' covariances satisfy
`∑∑ |Cov(Zᵢ, Zⱼ)| ≤ V n²/Mₙ`](hyp:hV) (Theorem 1's variance bound). Then
`(σ̂² − Rₙ)/σₙ² → 1` in probability, where `σₙ² = Var(√Mₙ θ̂)`. -/
theorem sigmaHat_consistent {U C : ℕ → Type*} [∀ n, Fintype (U n)]
    [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (clus : ∀ n, U n → C n) (Γ : ∀ n, U n → Finset (C n)) (μ : ∀ n, U n → (U n → Bool) → ℝ)
    (hcard : ∀ n, Fintype.card (U n) = n) (hΓ4 : ∀ n i, (Γ n i).card ≤ 4)
    (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ n k d, |μ n k d| ≤ Y)
    (M : ℕ → ℝ) (hM : Tendsto M atTop atTop) (hMpos : ∀ n, 0 < M n)
    (c : ℝ) (hc : 0 ≤ c) (hdeg : ∀ n i, ∑ j, depA (Γ n) i j ≤ c * n / M n)
    (σmin : ℝ) (hσmin : 0 < σmin)
    (hσ : ∀ᶠ n in atTop, σmin ≤ Real.sqrt ((design (C := C n) p hp0.le hp1.le).Var
      (fun z => Real.sqrt (M n) / n * ∑ i, condZ p hp0 hp1 (clus n) (Γ n) (μ n) i z)))
    (hstep1 : Tendsto (fun n => (design (C := C n) p hp0.le hp1.le).Var
      (fun z => Real.sqrt (M n) / n * ∑ i, remZ p hp0 hp1 (clus n) (Γ n) (μ n) i z))
      atTop (𝓝 0))
    (ε : ℕ → ℝ) (hε0 : ∀ n, 0 ≤ ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hR : ∀ n i z, |remZ p hp0 hp1 (clus n) (Γ n) (μ n) i z| ≤ ε n)
    (V : ℝ) (hV0 : 0 ≤ V) (hV : ∀ n, ∑ i, ∑ j, |(design (C := C n) p hp0.le hp1.le).Cov
      (expZ p (clus n) (Γ n) (μ n) i) (expZ p (clus n) (Γ n) (μ n) j)| ≤ V * n ^ 2 / M n)
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => (design (C := C n) p hp0.le hp1.le).Pr (fun z =>
      η ≤ |(sigmaHat p (clus n) (Γ n) (μ n) (M n) z - biasR p hp0 hp1 (clus n) (Γ n) (μ n) (M n))
          / (design (C := C n) p hp0.le hp1.le).Var
              (fun z => Real.sqrt (M n) * expHat p (clus n) (Γ n) (μ n) z) - 1|))
      atTop (𝓝 0) := by
  classical
  set Dn := fun n => design (C := C n) p hp0.le hp1.le
  set W := 1 / p ^ 4 + 1 / (1 - p) ^ 4
  have hW0 : 0 ≤ W := by
    have : (0 : ℝ) < p ^ 4 := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ 4 := pow_pos (by linarith) _
    positivity
  set b := 2 * (W * Y)
  have hb0 : 0 ≤ b := by positivity
  -- uniform bounds
  have hZb : ∀ n i z, |expZ p (clus n) (Γ n) (μ n) i z| ≤ W * Y := fun n i z => by
    unfold expZ; rw [abs_mul]
    exact mul_le_mul ((abs_weight_le p hp0 hp1 _ z).trans
      (weight_le_four p hp0 hp1 _ (hΓ4 n i))) (hY n i _) (abs_nonneg _) hW0
  have hXb : ∀ n i z, |condZ p hp0 hp1 (clus n) (Γ n) (μ n) i z| ≤ W * Y := fun n i z =>
    abs_condAvg_le p hp0.le hp1.le _ _ _ (hZb n i) z
  have hEZb : ∀ n i, |(Dn n).E (expZ p (clus n) (Γ n) (μ n) i)| ≤ W * Y := fun n i =>
    FiniteDesign.abs_E_le _ (hZb n i)
  have hθb : ∀ n z, |expHat p (clus n) (Γ n) (μ n) z| ≤ W * Y := fun n z => by
    unfold expHat
    rcases Nat.eq_zero_or_pos (Fintype.card (U n)) with h0 | h0
    · simp [h0]; positivity
    · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (Fintype.card (U n) : ℝ))]
      calc 1 / (Fintype.card (U n) : ℝ) * |∑ i, _| ≤ 1 / (Fintype.card (U n) : ℝ) * ∑ _i : U n,
             W * Y :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => hZb n i z)) (by positivity)
        _ = W * Y := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have : (0 : ℝ) < Fintype.card (U n) := by exact_mod_cast h0
            field_simp
  have hEθb : ∀ n, |(Dn n).E (expHat p (clus n) (Γ n) (μ n))| ≤ W * Y := fun n =>
    FiniteDesign.abs_E_le _ (hθb n)
  have hEX : ∀ n i, (Dn n).E (condZ p hp0 hp1 (clus n) (Γ n) (μ n) i)
      = (Dn n).E (expZ p (clus n) (Γ n) (μ n) i) := fun n i => E_condAvg p hp0.le hp1.le _ _
  have hinvM : Tendsto (fun n => 1 / M n) atTop (𝓝 0) :=
    (hM.inv_tendsto_atTop).congr fun n => by simp [one_div]
  -- Step A: the `[G]` term
  set G : ∀ n, (C n → Bool) → ℝ := fun n z => M n / (Fintype.card (U n) : ℝ) ^ 2 *
    ∑ i, ∑ j, depA (Γ n) i j * ((condZ p hp0 hp1 (clus n) (Γ n) (μ n) i z
        - (Dn n).E (expZ p (clus n) (Γ n) (μ n) i))
      * (condZ p hp0 hp1 (clus n) (Γ n) (μ n) j z - (Dn n).E (expZ p (clus n) (Γ n) (μ n) j))
      - (Dn n).Cov (condZ p hp0 hp1 (clus n) (Γ n) (μ n) i)
          (condZ p hp0 hp1 (clus n) (Γ n) (μ n) j))
  have hGE : ∀ n, (Dn n).E (G n) = 0 := fun n => by
    simp only [G]
    rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
    rw [Finset.sum_eq_zero fun i _ => ?_, mul_zero]
    rw [FiniteDesign.E_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [FiniteDesign.E_const_mul, FiniteDesign.E_sub, FiniteDesign.E_const]
    unfold FiniteDesign.Cov
    rw [hEX n i, hEX n j, sub_self, mul_zero]
  have hGV : ∀ n, (Dn n).Var (G n) ≤ 8 * b ^ 4 * c ^ 3 * (1 / M n) := fun n => by
    set Nn : ℝ := ((Fintype.card (U n) : ℕ) : ℝ)
    set x : U n → (C n → Bool) → ℝ := fun i z => condZ p hp0 hp1 (clus n) (Γ n) (μ n) i z
      - (Dn n).E (expZ p (clus n) (Γ n) (μ n) i)
    set k0 := ∑ i, ∑ j, depA (Γ n) i j * (Dn n).Cov (condZ p hp0 hp1 (clus n) (Γ n) (μ n) i)
      (condZ p hp0 hp1 (clus n) (Γ n) (μ n) j)
    have hGform : G n = fun z => M n / Nn ^ 2 * (∑ i, ∑ j, depA (Γ n) i j * (x i z * x j z))
        + (-(M n / Nn ^ 2 * k0)) := by
      funext z
      simp only [G, x, k0, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hGform, Causalean.Experimentation.TwoStageInterference.FiniteDesign.Var_add_const,
      FiniteDesign.Var_const_mul]
    have hx : ∀ i (z z' : C n → Bool), (∀ c ∈ Γ n i, z c = z' c) → x i z = x i z' :=
      fun i z z' h => by
        simp only [x, condZ]; rw [condAvg_dep p hp0.le hp1.le _ _ z z' h]
    have hxb : ∀ i z, |x i z| ≤ b := fun i z =>
      (abs_sub _ _).trans (by linarith [hXb n i z, hEZb n i])
    have hvG := var_G_le p hp0 hp1 (Γ n) x hx b hxb (c * Nn / M n) (fun i => by
      simpa [Nn, hcard n] using hdeg n i)
    rcases Nat.eq_zero_or_pos (Fintype.card (U n)) with h0 | h0
    · have : Nn = 0 := by simp [Nn, h0]
      rw [this]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero, zero_pow, zero_mul]
      have := hMpos n; positivity
    · have hN : (0 : ℝ) < Nn := by simp only [Nn]; exact_mod_cast h0
      have hMn := hMpos n
      calc (M n / Nn ^ 2) ^ 2 * (Dn n).Var (fun z => ∑ i, ∑ j, depA (Γ n) i j * (x i z * x j z))
          ≤ (M n / Nn ^ 2) ^ 2 * (8 * b ^ 4 * Nn * (c * Nn / M n) ^ 3) :=
            mul_le_mul_of_nonneg_left hvG (by positivity)
        _ = 8 * b ^ 4 * c ^ 3 * (1 / M n) := by field_simp
  have hGp : ∀ t, 0 < t → Tendsto (fun n => (Dn n).Pr (fun z => t ≤ |G n z|)) atTop (𝓝 0) :=
    pr_tendsto_zero_of_var Dn G hGE (squeeze_zero (fun n => (Dn n).E_nonneg fun _ => sq_nonneg _)
      hGV (by simpa using hinvM.const_mul (8 * b ^ 4 * c ^ 3)))
  -- Step B: the `H` term
  set w : ∀ n, U n → ℝ := fun n i => ∑ j, depA (Γ n) i j *
    ((Dn n).E (expZ p (clus n) (Γ n) (μ n) j) - (Dn n).E (expHat p (clus n) (Γ n) (μ n)))
  set H : ∀ n, (C n → Bool) → ℝ := fun n z => M n / (Fintype.card (U n) : ℝ) ^ 2 *
    ∑ i, (expZ p (clus n) (Γ n) (μ n) i z - (Dn n).E (expZ p (clus n) (Γ n) (μ n) i)) * w n i
  have hHE : ∀ n, (Dn n).E (H n) = 0 := fun n => by
    simp only [H]
    rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
    rw [Finset.sum_eq_zero fun i _ => ?_, mul_zero]
    rw [FiniteDesign.E_mul_const, FiniteDesign.E_sub, FiniteDesign.E_const, sub_self, zero_mul]
  have hwb : ∀ n i, |w n i| ≤ c * n / M n * b := fun n i => by
    have := abs_sumA_le (Γ n) (c * n / M n) (fun i => hdeg n i)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |depA (Γ n) i j * _| ≤ ∑ j, depA (Γ n) i j * b := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (depA_nonneg _ i j)]
          exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hEZb n j, hEθb n]))
            (depA_nonneg _ i j)
      _ = (∑ j, depA (Γ n) i j) * b := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hdeg n i) hb0
  have hHV : ∀ n, (Dn n).Var (H n) ≤ c ^ 2 * b ^ 2 * V * (1 / M n) := fun n => by
    set Nn : ℝ := ((Fintype.card (U n) : ℕ) : ℝ)
    have hHform : H n = fun z => M n / Nn ^ 2 * (∑ i, w n i * expZ p (clus n) (Γ n) (μ n) i z)
        + (-(M n / Nn ^ 2 * ∑ i, w n i * (Dn n).E (expZ p (clus n) (Γ n) (μ n) i))) := by
      funext z
      simp only [H, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hHform, Causalean.Experimentation.TwoStageInterference.FiniteDesign.Var_add_const,
      FiniteDesign.Var_const_mul]
    have hvw := var_weighted_le p hp0 hp1 (expZ p (clus n) (Γ n) (μ n)) (w n) _ (hwb n)
    rcases Nat.eq_zero_or_pos (Fintype.card (U n)) with h0 | h0
    · have : Nn = 0 := by simp [Nn, h0]
      rw [this]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero, zero_pow, zero_mul]
      have := hMpos n
      positivity
    · have hN : (0 : ℝ) < Nn := by simp only [Nn]; exact_mod_cast h0
      have hMn := hMpos n
      have hNn : Nn = n := by simp [Nn, hcard n]
      calc (M n / Nn ^ 2) ^ 2 * (Dn n).Var (fun z => ∑ i, w n i * expZ p (clus n) (Γ n) (μ n) i z)
          ≤ (M n / Nn ^ 2) ^ 2 * ((c * n / M n * b) ^ 2 * (V * n ^ 2 / M n)) :=
            mul_le_mul_of_nonneg_left (hvw.trans (mul_le_mul_of_nonneg_left (hV n)
              (sq_nonneg _))) (by positivity)
        _ = c ^ 2 * b ^ 2 * V * (1 / M n) := by
            rw [hNn] at hN ⊢; field_simp [hN.ne']
  have hHp : ∀ t, 0 < t → Tendsto (fun n => (Dn n).Pr (fun z => t ≤ |H n z|)) atTop (𝓝 0) :=
    pr_tendsto_zero_of_var Dn H hHE (squeeze_zero (fun n => (Dn n).E_nonneg fun _ => sq_nonneg _)
      hHV (by simpa using hinvM.const_mul (c ^ 2 * b ^ 2 * V)))
  -- Step C: δ = θ̂ − E θ̂
  have hVθ : ∀ n, (Dn n).Var (expHat p (clus n) (Γ n) (μ n)) ≤ V * (1 / M n) := fun n => by
    refine (var_expHat_le_sum_abs_cov p hp0 hp1 (clus n) (Γ n) (μ n)).trans ?_
    rw [hcard n]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp only [Nat.cast_zero, div_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul]
      have := hMpos 0; positivity
    · have hn : (0 : ℝ) < n := by exact_mod_cast h0
      calc (1 / (n : ℝ)) ^ 2 * _ ≤ (1 / (n : ℝ)) ^ 2 * (V * n ^ 2 / M n) :=
            mul_le_mul_of_nonneg_left (hV n) (by positivity)
        _ = V * (1 / M n) := by field_simp
  set δ : ∀ n, (C n → Bool) → ℝ := fun n z =>
    expHat p (clus n) (Γ n) (μ n) z - (Dn n).E (expHat p (clus n) (Γ n) (μ n))
  have hδp : ∀ t, 0 < t → Tendsto (fun n => (Dn n).Pr (fun z => t ≤ |δ n z|)) atTop (𝓝 0) := by
    refine pr_tendsto_zero_of_var Dn δ (fun n => by
      simp only [δ]; rw [FiniteDesign.E_sub, FiniteDesign.E_const, sub_self]) ?_
    refine squeeze_zero (fun n => (Dn n).E_nonneg fun _ => sq_nonneg _) (fun n => ?_)
      (by simpa using hinvM.const_mul V)
    have : δ n = fun z => expHat p (clus n) (Γ n) (μ n) z
        + (-(Dn n).E (expHat p (clus n) (Γ n) (μ n))) := by
      funext z; simp only [δ]; ring
    rw [this, Causalean.Experimentation.TwoStageInterference.FiniteDesign.Var_add_const]
    simpa [one_div] using hVθ n
  -- Step D: σ̂² − Rₙ − σ̃² → 0 in probability
  set σ2t : ℕ → ℝ := fun n => M n / (Fintype.card (U n) : ℝ) ^ 2 * ∑ i, ∑ j, depA (Γ n) i j *
    (Dn n).Cov (condZ p hp0 hp1 (clus n) (Γ n) (μ n) i) (condZ p hp0 hp1 (clus n) (Γ n) (μ n) j)
  set Y1 : ∀ n, (C n → Bool) → ℝ := fun n z => sigmaHat p (clus n) (Γ n) (μ n) (M n) z
    - biasR p hp0 hp1 (clus n) (Γ n) (μ n) (M n) - σ2t n
  have hY1 : ∀ t, 0 < t → Tendsto (fun n => (Dn n).Pr (fun z => t ≤ |Y1 n z|)) atTop (𝓝 0) := by
    intro t ht
    refine pr_tendsto_zero_of_le Dn Y1 G H δ (fun n => c * ε n ^ 2 + 4 * W * Y * c * ε n)
      1 2 (10 * W * Y * c) zero_le_one zero_le_two (by positivity) ?_ hGp hHp hδp ?_ t ht
    · refine Filter.eventually_atTop.mpr ⟨1, fun n hn z => ?_⟩
      have hNpos : 0 < Fintype.card (U n) := by rw [hcard n]; omega
      have hb := sigmaHat_bound p hp0 hp1 (clus n) (Γ n) (μ n) (M n) (hMpos n) hNpos c hc
        (fun i => by simpa [hcard n] using hdeg n i) Y hY0 (hY n) (hΓ4 n) (ε n) (hε0 n)
        (hR n) z
      simpa only [one_mul] using hb
    · have := ((hε.pow 2).const_mul c).add ((hε.const_mul (4 * W * Y * c)))
      simpa using this
  -- Step E: the ratio
  set k : ℕ → ℝ := fun n => Real.sqrt (M n) / n
  set A : ∀ n, (C n → Bool) → ℝ := fun n z => ∑ i, condZ p hp0 hp1 (clus n) (Γ n) (μ n) i z
  set B : ∀ n, (C n → Bool) → ℝ := fun n z => ∑ i, remZ p hp0 hp1 (clus n) (Γ n) (μ n) i z
  set S : ℕ → ℝ := fun n => (Dn n).Var (fun z => Real.sqrt (M n) * expHat p (clus n) (Γ n) (μ n) z)
  set e : ℕ → ℝ := fun n => (Dn n).Var (fun z => k n * B n z)
  have he0 : ∀ n, 0 ≤ e n := fun n => (Dn n).E_nonneg fun _ => sq_nonneg _
  -- σ̃² is the variance of the conditional-expectation part
  have hσ2t : ∀ n, σ2t n = (Dn n).Var (fun z => k n * A n z) := fun n => by
    have h1 : (Dn n).Var (fun z => k n * A n z) = k n ^ 2 * (Dn n).Var (A n) :=
      FiniteDesign.Var_const_mul _ _ _
    rw [h1, var_sum_dep p hp0 hp1 (Γ n) _ (fun i z z' h => by
      simp only [condZ]; exact condAvg_dep p hp0.le hp1.le _ _ z z' h)]
    simp only [σ2t, k, hcard n, div_pow, Real.sq_sqrt (hMpos n).le]
    ring
  -- S is the variance of the full statistic
  have hS : ∀ n, S n = (Dn n).Var (fun z => k n * (A n z + B n z)) := fun n => by
    simp only [S]
    congr 1
    funext z
    have hAB : A n z + B n z = ∑ i, expZ p (clus n) (Γ n) (μ n) i z := by
      simp only [A, B, remZ, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hAB]; simp only [k, expHat, expZ, hcard n]; ring
  have hS0 : ∀ n, 0 ≤ S n := fun n => (Dn n).E_nonneg fun _ => sq_nonneg _
  have hSV : ∀ n, S n ≤ V := fun n => by
    have h1 : S n = M n * (Dn n).Var (expHat p (clus n) (Γ n) (μ n)) := by
      simp only [S]
      rw [FiniteDesign.Var_const_mul, Real.sq_sqrt (hMpos n).le]
    rw [h1]
    calc M n * _ ≤ M n * (V * (1 / M n)) := mul_le_mul_of_nonneg_left (hVθ n) (hMpos n).le
      _ = V := by field_simp [(hMpos n).ne']
  -- |σ − σ'| ≤ √e
  have hgap : ∀ n, |Real.sqrt (S n) - Real.sqrt (σ2t n)| ≤ Real.sqrt (e n) := fun n => by
    rw [hS n, hσ2t n]
    have t1 := sqrt_var_add_le (Dn n) (fun z => k n * A n z) (fun z => k n * B n z)
    have hAB : (fun z => k n * A n z + k n * B n z) = fun z => k n * (A n z + B n z) := by
      funext z; ring
    rw [hAB] at t1
    have t2 := sqrt_var_add_le (Dn n) (fun z => k n * (A n z + B n z)) (fun z => -(k n * B n z))
    have hneg : (Dn n).Var (fun z => -(k n * B n z)) = e n := by
      have := FiniteDesign.Var_const_mul (Dn n) (-1) (fun z => k n * B n z)
      simpa using this
    have hAB' : (fun z => k n * (A n z + B n z) + -(k n * B n z)) = fun z => k n * A n z := by
      funext z; ring
    rw [hAB', hneg] at t2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsq_e : Tendsto (fun n => Real.sqrt (e n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hstep1
    rw [Real.sqrt_zero] at this; exact this
  -- σ̃² − S → 0
  have hdiff : ∀ n, |σ2t n - S n| ≤ Real.sqrt (e n) * (2 * Real.sqrt V + Real.sqrt (e n)) :=
    fun n => by
      have hσ2t0 : 0 ≤ σ2t n := by rw [hσ2t n]; exact (Dn n).E_nonneg fun _ => sq_nonneg _
      have e1 : σ2t n - S n = (Real.sqrt (σ2t n) - Real.sqrt (S n))
          * (Real.sqrt (σ2t n) + Real.sqrt (S n)) := by
        linear_combination (-1 : ℝ) * Real.sq_sqrt hσ2t0 + Real.sq_sqrt (hS0 n)
      rw [e1, abs_mul]
      have hg := hgap n
      rw [abs_sub_comm] at hg
      have hsS : Real.sqrt (S n) ≤ Real.sqrt V := Real.sqrt_le_sqrt (hSV n)
      have h2 : |Real.sqrt (σ2t n) + Real.sqrt (S n)| ≤ 2 * Real.sqrt V + Real.sqrt (e n) := by
        rw [abs_of_nonneg (by positivity)]
        have := abs_sub_le_iff.mp (hgap n)
        linarith
      exact mul_le_mul hg h2 (abs_nonneg _) (Real.sqrt_nonneg _)
  have hdiff0 : Tendsto (fun n => |σ2t n - S n|) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => abs_nonneg _) hdiff ?_
    have := hsq_e.mul (hsq_e.const_add (2 * Real.sqrt V))
    simpa using this
  -- eventually S ≥ σmin²/4
  have hSlow : ∀ᶠ n in atTop, σmin ^ 2 / 4 ≤ S n := by
    filter_upwards [hsq_e.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < σmin / 2)), hσ]
      with n hn hσn
    have hσ' : σmin ≤ Real.sqrt (σ2t n) := by rw [hσ2t n]; exact hσn
    have := abs_sub_le_iff.mp (hgap n)
    have hsqS : σmin / 2 ≤ Real.sqrt (S n) := by linarith [this.2]
    have := pow_le_pow_left₀ (by linarith) hsqS 2
    rw [Real.sq_sqrt (hS0 n)] at this
    linarith
  -- conclude with the union-bound lemma
  have hzero : ∀ t, 0 < t → Tendsto (fun n => (Dn n).Pr (fun _ : C n → Bool => t ≤ |(0 : ℝ)|))
      atTop (𝓝 0) := fun t ht => by
    have : ∀ n, (Dn n).Pr (fun _ : C n → Bool => t ≤ |(0 : ℝ)|) = 0 := fun n => by
      unfold FiniteDesign.Pr FiniteDesign.ind FiniteDesign.E
      simp [not_le.mpr ht]
    exact tendsto_const_nhds.congr fun n => (this n).symm
  refine pr_tendsto_zero_of_le Dn
    (fun n z => (sigmaHat p (clus n) (Γ n) (μ n) (M n) z
      - biasR p hp0 hp1 (clus n) (Γ n) (μ n) (M n)) / S n - 1)
    Y1 (fun _ _ => 0) (fun _ _ => 0) (fun n => 4 / σmin ^ 2 * |σ2t n - S n|)
    (4 / σmin ^ 2) 0 0 (by positivity) le_rfl le_rfl ?_ hY1 hzero hzero
    (by simpa using hdiff0.const_mul (4 / σmin ^ 2)) η hη
  filter_upwards [hSlow] with n hn z
  have hSpos : 0 < S n := lt_of_lt_of_le (by positivity) hn
  simp only [abs_zero, mul_zero, add_zero]
  rw [div_sub_one hSpos.ne', abs_div, abs_of_pos hSpos, div_le_iff₀ hSpos]
  have h1 : |sigmaHat p (clus n) (Γ n) (μ n) (M n) z - biasR p hp0 hp1 (clus n) (Γ n) (μ n) (M n)
      - S n| ≤ |Y1 n z| + |σ2t n - S n| := by
    have : sigmaHat p (clus n) (Γ n) (μ n) (M n) z - biasR p hp0 hp1 (clus n) (Γ n) (μ n) (M n)
        - S n = Y1 n z + (σ2t n - S n) := by simp only [Y1]; ring
    rw [this]; exact abs_add_le _ _
  have h4 : 1 ≤ 4 / σmin ^ 2 * S n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hY1n := abs_nonneg (Y1 n z)
  have hdn := abs_nonneg (σ2t n - S n)
  nlinarith

end Asymptotic

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias leung_theorem4 := sigmaHat_consistent

end ExperimentLib
