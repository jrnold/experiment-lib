module

public import ExperimentLib.Papers.AtheyEcklesImbens.Pairs
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.UniformOn

/-!
# Athey, Eckles, and Imbens (2015): the pair counts under independent assignment

Appendix A of arXiv:1506.02084 first treats every unit independently with probability `1 / 2`.

## Main results

* `tendstoInDistribution_counts`: the joint limit of the three pair counts, as printed.
* `tendstoInDistribution_counts₂`: the joint limit of `√n (M₁₁ / n - 1 / 4)` and
  `√n (2 M₁₁ / n + M₀₁ / n - 1)`. The second variance is `8 / 16`; the printed one is `12 / 16`, and
  the printed centering omits the `1`.
* `not_tendstoInDistribution_printed`: the printed limit is wrong.
* `exists_indepAssign`: independent fair assignment exists.

## References

* [athey2018exact]
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace ExperimentLib.AtheyEcklesImbens

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Independent assignment: the treatments `Q k` of the two units of pair `k` are independent across
pairs and uniform on the four possibilities. -/
structure IndepAssign (P : Measure Ω) (Q : ℕ → Ω → Bool × Bool) : Prop where
  meas : ∀ k, Measurable (Q k)
  indep : iIndepFun Q P
  prob : ∀ k q, P.real (Q k ⁻¹' {q}) = 1 / 4

lemma IndepAssign.integral_comp {Q : ℕ → Ω → Bool × Bool} (h : IndepAssign P Q) (k : ℕ)
    (f : Bool × Bool → ℝ) : ∫ ω, f (Q k ω) ∂P = 1 / 4 * ∑ q, f q := by
  rw [← integral_map (φ := Q k) (h.meas k).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable, integral_fintype (.of_finite), mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [map_measureReal_apply (h.meas k) (measurableSet_singleton q), h.prob, smul_eq_mul]

/-- The central limit theorem for sums of a vector-valued function of the pairs. -/
theorem IndepAssign.clt {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ℕ → Ω → Bool × Bool}
    (h : IndepAssign P Q) (v : Bool × Bool → EuclideanSpace ℝ ι) {m : EuclideanSpace ℝ ι}
    (hm : ∀ i, m i = 1 / 4 * ∑ q, v q i) {V : Matrix ι ι ℝ}
    (hV : ∀ i j, V i j = 1 / 4 * ∑ q, (v q i - m i) * (v q j - m j)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • (∑ k ∈ range n, v (Q k ω) - (n : ℝ) • m)) atTop
      (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ ↦ P) (multivariateGaussian 0 V) := by
  have hvm : Measurable v := measurable_of_finite v
  have hX : ∀ k, Measurable fun ω ↦ v (Q k ω) := fun k ↦ hvm.comp (h.meas k)
  obtain ⟨C, hC⟩ : ∃ C, ∀ q, ‖v q‖ ≤ C := ⟨∑ q, ‖v q‖, fun q ↦
    single_le_sum (f := fun q ↦ ‖v q‖) (fun _ _ ↦ norm_nonneg _) (mem_univ q)⟩
  have hLp : MemLp (fun ω ↦ v (Q 0 ω)) 2 P :=
    MemLp.of_bound (hX 0).aestronglyMeasurable C (ae_of_all _ fun ω ↦ hC _)
  have hint : Integrable (fun ω ↦ v (Q 0 ω)) P := hLp.integrable (by norm_num)
  have hmean : ∫ ω, v (Q 0 ω) ∂P = m := by
    ext i
    rw [hm i, ← h.integral_comp 0 fun q ↦ v q i]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm
  have hcov : TauCeti.covMatrix (P.map fun ω ↦ v (Q 0 ω)) = V := by
    ext i j
    rw [covMatrix_map_apply hLp i j, covariance, hV i j]
    have e : ∀ i, ∫ ω, v (Q 0 ω) i ∂P = m i := fun i ↦ by
      rw [hm i, ← h.integral_comp 0 fun q ↦ v q i]
    simp only [e]
    exact h.integral_comp 0 fun q ↦ (v q i - m i) * (v q j - m j)
  have hident : ∀ k, IdentDistrib (fun ω ↦ v (Q k ω)) (fun ω ↦ v (Q 0 ω)) P P := by
    intro k
    refine IdentDistrib.comp (u := v) ⟨(h.meas k).aemeasurable, (h.meas 0).aemeasurable, ?_⟩ hvm
    refine Measure.ext_of_singleton fun q ↦ ?_
    rw [← measureReal_eq_measureReal_iff,
      map_measureReal_apply (h.meas k) (measurableSet_singleton q),
      map_measureReal_apply (h.meas 0) (measurableSet_singleton q), h.prob, h.prob]
  have hZ : HasLaw (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (multivariateGaussian 0 (TauCeti.covMatrix (P.map fun ω ↦ v (Q 0 ω))))
      (multivariateGaussian 0 V) := by
    rw [hcov]
    exact HasLaw.id
  have := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (X := fun k ω ↦ v (Q k ω)) (h.indep.comp (fun _ ↦ v) fun _ ↦ hvm) hident hLp hZ
  simpa only [hmean] using this

/-- `M₀₀`, the number of the first `n` pairs without treated units. -/
noncomputable def count₀₀ (Q : ℕ → Ω → Bool × Bool) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, if Q k ω = (false, false) then 1 else 0

/-- `M₀₁`, the number of the first `n` pairs with one treated unit. -/
noncomputable def count₀₁ (Q : ℕ → Ω → Bool × Bool) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, if (Q k ω).1 ≠ (Q k ω).2 then 1 else 0

/-- `M₁₁`, the number of the first `n` pairs with two treated units. -/
noncomputable def count₁₁ (Q : ℕ → Ω → Bool × Bool) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, if Q k ω = (true, true) then 1 else 0

lemma inv_sqrt_mul_sub (n : ℕ) (x m : ℝ) :
    (√(n : ℝ))⁻¹ * (x - n * m) = √(n : ℝ) * (x / n - m) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h : (0 : ℝ) < n := by exact_mod_cast hn
    have h' : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 h).ne'
    have e : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt h.le).symm
    field_simp
    rw [← e]

/-- **Appendix A**: the joint limit of the pair counts under independent assignment. -/
theorem tendstoInDistribution_counts {Q : ℕ → Ω → Bool × Bool} (h : IndepAssign P Q) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ !₂[√(n : ℝ) * (count₀₀ Q n ω / n - 1 / 4),
        √(n : ℝ) * (count₀₁ Q n ω / n - 1 / 2), √(n : ℝ) * (count₁₁ Q n ω / n - 1 / 4)]) atTop
      (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (fun _ ↦ P)
      (multivariateGaussian 0 ((1 / 16 : ℝ) • !![3, -2, -1; -2, 4, -2; -1, -2, 3])) := by
  have := h.clt (fun q ↦ !₂[if q = (false, false) then (1 : ℝ) else 0,
    if q.1 ≠ q.2 then (1 : ℝ) else 0, if q = (true, true) then (1 : ℝ) else 0])
    (m := !₂[1 / 4, 1 / 2, 1 / 4])
    (V := (1 / 16 : ℝ) • !![3, -2, -1; -2, 4, -2; -1, -2, 3])
    (by intro i; fin_cases i <;> norm_num [Fintype.sum_prod_type])
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [Fintype.sum_prod_type])
  convert this using 3 with n ω
  ext i
  fin_cases i <;> simp [← inv_sqrt_mul_sub, count₀₀, count₀₁, count₁₁]

/-- The limiting covariance matrix of the second display, corrected. -/
noncomputable def covPair : Matrix (Fin 2) (Fin 2) ℝ := (1 / 16 : ℝ) • !![3, 4; 4, 8]

/-- **Appendix A**, corrected: the joint limit of `√n (M₁₁ / n - 1 / 4)` and of
`√n (2 M₁₁ / n + M₀₁ / n - 1)`. -/
theorem tendstoInDistribution_counts₂ {Q : ℕ → Ω → Bool × Bool} (h : IndepAssign P Q) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ !₂[√(n : ℝ) * (count₁₁ Q n ω / n - 1 / 4),
        √(n : ℝ) * (2 * count₁₁ Q n ω / n + count₀₁ Q n ω / n - 1)]) atTop
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P)
      (multivariateGaussian 0 covPair) := by
  have := h.clt (fun q ↦ !₂[if q = (true, true) then (1 : ℝ) else 0,
    2 * (if q = (true, true) then (1 : ℝ) else 0) + if q.1 ≠ q.2 then (1 : ℝ) else 0])
    (m := !₂[1 / 4, 1]) (V := covPair)
    (by intro i; fin_cases i <;> norm_num [Fintype.sum_prod_type])
    (by intro i j; fin_cases i <;> fin_cases j <;>
          norm_num [covPair, Fintype.sum_prod_type])
  convert this using 3 with n ω
  rw [← add_div]
  ext i
  fin_cases i
  · simp [← inv_sqrt_mul_sub, count₁₁]
  · simp only [← inv_sqrt_mul_sub, count₀₁, count₁₁, mul_sum, ← sum_add_distrib]
    simp

lemma posSemidef_two {a b c : ℝ} (ha : 0 < a) (h : b ^ 2 ≤ a * c) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have e : a * (x 0 * (a * x 0 + b * x 1) + x 1 * (b * x 0 + c * x 1)) =
        (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * x 1 ^ 2 := by ring
    have : 0 ≤ a * (x 0 * (a * x 0 + b * x 1) + x 1 * (b * x 0 + c * x 1)) := by
      rw [e]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right this ha

/-- The printed covariance matrix, with `12 / 16` as the second variance, is not the limit, even
with the centering corrected. -/
theorem not_tendstoInDistribution_printed {Q : ℕ → Ω → Bool × Bool} (h : IndepAssign P Q) :
    ¬TendstoInDistribution
      (fun (n : ℕ) ω ↦ !₂[√(n : ℝ) * (count₁₁ Q n ω / n - 1 / 4),
        √(n : ℝ) * (2 * count₁₁ Q n ω / n + count₀₁ Q n ω / n - 1)]) atTop
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P)
      (multivariateGaussian 0 ((1 / 16 : ℝ) • !![3, 4; 4, 12])) := by
  intro h'
  have h1 := tendsto_nhds_unique (tendstoInDistribution_counts₂ h).tendsto h'.tendsto
  have h2 := congrArg (fun μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) ↦
    Var[fun x ↦ x 1; (μ : Measure (EuclideanSpace ℝ (Fin 2)))]) h1
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at h2
  have e : ∀ c : ℝ, (1 / 16 : ℝ) • !![3, 4; 4, c] = !![3 / 16, 4 / 16; 4 / 16, c / 16] := by
    intro c
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [covPair, e, e,
    variance_eval_multivariateGaussian (posSemidef_two (by norm_num) (by norm_num)),
    variance_eval_multivariateGaussian (posSemidef_two (by norm_num) (by norm_num))] at h2
  norm_num at h2

/-- Independent fair assignment exists. -/
theorem exists_indepAssign : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (Q : ℕ → Ω → Bool × Bool), IndepAssign P Q := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Bool × Bool))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  obtain ⟨Ω, m, P, Q, hm, hl, hi, hP⟩ := exists_iid ℕ (uniformOn (Set.univ : Set (Bool × Bool)))
  refine ⟨Ω, m, P, hP, Q, hm, hi, fun k q ↦ ?_⟩
  rw [← map_measureReal_apply (hm k) (measurableSet_singleton q), (hl k).map_eq, Measure.real,
    uniformOn_univ]
  norm_num [Fintype.card_prod]

end ExperimentLib.AtheyEcklesImbens
