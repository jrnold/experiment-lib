module

public import ExperimentLib.Papers.KroerEtAl.Counterexamples
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TauCeti.Analysis.Matrix.EckartYoung

/-!
# Norm bounds of Section 5 and the appendix

## Main results

* `frobenius_bound`: `‖ΔV‖_{1,∞} ≤ √m max ‖Δvᵢ‖₂ ≤ √m ‖ΔV‖_F`.
* `lowRank_error`, `lowRank_printed_index_counterexample`: the Frobenius error of the best rank `k`
  approximation is a sum over the singular values after the first `k`.
* `linear_property_bound`, `linear_property_bound_nonneg`, `equitability_counterexample`:
  Appendix A.1.
* `price_mul_supply_le`, `norm_K`, `diameter_x`, `diameter_p`: constants of Appendix A.4.
* `gradient_lipschitz`, `gradient_counterexample`: the Lipschitz constant of Appendix A.4.

## References

* [kroer2021computing]
-/

open Finset ExperimentLib.Economics.Fisher

@[expose] public section

namespace ExperimentLib.KroerEtAl

variable {ι J : Type*} [Fintype ι] [Fintype J] {v v' : ι → J → ℝ} {B : ι → ℝ} {s p : J → ℝ}
  {x : ι → J → ℝ}

/-! ### Section 5 -/

/-- **The Frobenius bound of Section 5**:
[`‖ΔV‖_{1,∞} ≤ √m maxᵢ ‖Δvᵢ‖₂` and `√m maxᵢ ‖Δvᵢ‖₂ ≤ √m ‖ΔV‖_F`](goal). -/
theorem frobenius_bound [Nonempty ι] (v v' : ι → J → ℝ) :
    normError v v' ≤
      √(Fintype.card J) * maxOver (fun i => √(∑ j, (v i j - v' i j) ^ 2)) ∧
    √(Fintype.card J) * maxOver (fun i => √(∑ j, (v i j - v' i j) ^ 2)) ≤
      √(Fintype.card J) * √(∑ i, ∑ j, (v i j - v' i j) ^ 2) := by
  constructor
  · refine sup'_le _ _ fun i _ => ?_
    have h1 : rowError v v' i ≤ √(Fintype.card J) * √(∑ j, (v i j - v' i j) ^ 2) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      refine Real.le_sqrt_of_sq_le ?_
      have := sum_mul_sq_le_sq_mul_sq (univ : Finset J) (fun _ => (1 : ℝ))
        fun j => |v i j - v' i j|
      simpa [rowError] using this
    exact h1.trans (mul_le_mul_of_nonneg_left
      (le_sup' (fun i => √(∑ j, (v i j - v' i j) ^ 2)) (mem_univ i)) (Real.sqrt_nonneg _))
  · refine mul_le_mul_of_nonneg_left (sup'_le _ _ fun i _ => ?_) (Real.sqrt_nonneg _)
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => ∑ j, (v i j - v' i j) ^ 2)
      (fun i _ => sum_nonneg fun j _ => sq_nonneg _) (mem_univ i))

section LowRank

open scoped Matrix.Norms.Frobenius

variable [DecidableEq J]

/-- **The error of the best rank `k` approximation.** If [`W` has rank at most `k`](hyp:hW) and [is
at least as close to `V` in Frobenius norm as every other such matrix](hyp:hmin), then [its error is
`(∑_{i > k} σᵢ²)^{1/2}`, with singular values counted from one](goal). (Mathlib counts them from
zero, so the sum starts at index `k`.) -/
theorem lowRank_error (V W : Matrix ι J ℝ) (k : ℕ) (hW : W.rank ≤ k)
    (hmin : ∀ U : Matrix ι J ℝ, U.rank ≤ k → ‖V - W‖ ≤ ‖V - U‖) :
    ‖V - W‖ = √(∑ i ∈ Ico k (Fintype.card J), (Matrix.toEuclideanLin V).singularValues i ^ 2) := by
  have h := Matrix.isLeast_rankApproximation_frobenius_sq V k
  rw [← Matrix.tailSq_def]
  suffices hsq : ‖V - W‖ ^ 2 = Matrix.tailSq V k by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  refine le_antisymm ?_ (h.2 ⟨W, hW, rfl⟩)
  rw [← Matrix.frobenius_norm_sub_truncSVD_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hmin _ (Matrix.rank_truncSVD_le V k)) 2

/-- **The printed sum starts one term too early.** [For the matrix `(1)` and `k = 1` the best
approximation is exact, but the sum of the squared singular values from the first on is not
zero](goal). -/
theorem lowRank_printed_index_counterexample :
    ∃ V : Matrix (Fin 1) (Fin 1) ℝ, V.rank ≤ 1 ∧ ‖V - V‖ = 0 ∧
      √(∑ i ∈ Ico (1 - 1) (Fintype.card (Fin 1)),
        (Matrix.toEuclideanLin V).singularValues i ^ 2) ≠ 0 := by
  refine ⟨1, (Matrix.rank_le_width _), by simp, fun h => ?_⟩
  rw [← Matrix.tailSq_def, ← Matrix.frobenius_norm_sub_truncSVD_sq, Real.sqrt_sq (norm_nonneg _),
    Matrix.truncSVD_zero, sub_zero, norm_eq_zero] at h
  exact one_ne_zero h

end LowRank

/-! ### Appendix A.1: linear properties -/

/-- **Linear properties, corrected.** If [the constraint `∑ A_ik uᵢ(x_k) ≥ c` holds under
`v'`](hyp:h) at [a feasible allocation](hyp:hx), then [under `v` it holds up to
`(∑ |A_ik|) ‖ΔV‖_{1,∞}`](goal). -/
theorem linear_property_bound [Nonempty ι] (A : ι → ι → ℝ) {c : ℝ} (hx : IsFeasible 1 x)
    (h : c ≤ ∑ i, ∑ k, A i k * value v' i (x k)) :
    c - (∑ i, ∑ k, |A i k|) * normError v v' ≤ ∑ i, ∑ k, A i k * value v i (x k) := by
  have hterm : ∀ i k, A i k * value v' i (x k) - |A i k| * normError v v' ≤
      A i k * value v i (x k) := fun i k => by
    have h1 : |value v i (x k) - value v' i (x k)| ≤ normError v v' := by
      rw [abs_le]
      have a := value_le_add_rowError (v := v) (v' := v') (i := i) (hx.mem_unit k)
      have b := value_le_add_rowError (v := v') (v' := v) (i := i) (hx.mem_unit k)
      rw [← rowError_comm] at b
      constructor <;> linarith [rowError_le v v' i]
    have h2 := neg_abs_le (A i k * (value v i (x k) - value v' i (x k)))
    rw [abs_mul] at h2
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (A i k))]
  have := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun k (_ : k ∈ univ) => hterm i k
  simp only [sum_sub_distrib, ← sum_mul] at this
  linarith

/-- **Linear properties with nonnegative coefficients** [that sum to at most one](hyp:hA) are
[preserved up to `‖ΔV‖_{1,∞}`](goal), as printed. -/
theorem linear_property_bound_nonneg [Nonempty ι] {A : ι → ι → ℝ} (hA0 : ∀ i k, 0 ≤ A i k)
    (hA : ∑ i, ∑ k, A i k ≤ 1) {c : ℝ} (hx : IsFeasible 1 x)
    (h : c ≤ ∑ i, ∑ k, A i k * value v' i (x k)) :
    c - normError v v' ≤ ∑ i, ∑ k, A i k * value v i (x k) := by
  have h1 := linear_property_bound (v := v) A hx h
  simp only [abs_of_nonneg (hA0 _ _)] at h1
  have h2 : 0 ≤ normError v v' :=
    (rowError_nonneg v v' (Classical.arbitrary ι)).trans (rowError_le v v' _)
  linarith [mul_le_mul_of_nonneg_right hA h2]

/-- **Equitability moves by twice the error.** For [`0 < ε ≤ 1`](hyp:hε,hε') there are [values, an
allocation, and coefficients with sum zero, for which `u₁(x₁) − u₂(x₂) ≥ 0` holds under `V̂` and is
violated by `2 ‖ΔV‖_{1,∞}` under `V`](goal). The statement asserts only that the coefficients sum
to at most one; the proof uses the matrix `diag(1, -1)`. -/
theorem equitability_counterexample {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ (v v' x : Fin 2 → Fin 2 → ℝ) (A : Fin 2 → Fin 2 → ℝ),
      (∀ i j, 0 ≤ v i j ∧ 0 ≤ v' i j) ∧ IsFeasible 1 x ∧ ∑ i, ∑ k, A i k ≤ 1 ∧
      normError v v' = ε ∧ 0 ≤ ∑ i, ∑ k, A i k * value v' i (x k) ∧
      ∑ i, ∑ k, A i k * value v i (x k) = -(2 * ε) := by
  refine ⟨![![1 - ε, 0], ![0, 1 + ε]], vId, vId, ![![1, 0], ![0, -1]], fun i j => ?_,
    isWalrasian_vId.isFeasible, ?_, le_antisymm (sup'_le _ _ fun i _ => ?_) ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [vId] <;> linarith
  · simp [Fin.sum_univ_two]
  · fin_cases i <;> simp [rowError, vId, Fin.sum_univ_two, abs_of_pos hε]
  · refine le_trans (le_of_eq ?_) (rowError_le _ _ 1)
    simp [rowError, vId, Fin.sum_univ_two, abs_of_pos hε]
  · simp [value, vId, Fin.sum_univ_two]
  · simp [value, vId, Fin.sum_univ_two]; ring

/-! ### Appendix A.4: constants of the primal-dual method -/

/-- **Bounds on prices and bundles** in [equilibrium](hyp:h): [`p_j s_j ≤ ∑ B` and
`xᵢ ≤ s`](goal). -/
theorem price_mul_supply_le (h : IsEquilibrium v B s p x) (hs : ∀ j, 0 ≤ s j) :
    (∀ j, p j * s j ≤ ∑ i, B i) ∧ ∀ i j, x i j ≤ s j :=
  ⟨fun j => (single_le_sum (f := fun j => p j * s j)
    (fun j _ => mul_nonneg (h.price_nonneg j) (hs j)) (mem_univ j)).trans
      (isEquilibrium_iff_on.mp h).cost_supply_le, h.isFeasible.le⟩

/-- **The norm of `K` is `√n`**: [the largest value of `∑ᵢ p · xᵢ` over the unit balls](goal). -/
theorem norm_K [Nonempty ι] [Nonempty J] :
    IsGreatest {t : ℝ | ∃ (x : ι → J → ℝ) (p : J → ℝ), ∑ i, ∑ j, x i j ^ 2 ≤ 1 ∧
      ∑ j, p j ^ 2 ≤ 1 ∧ t = ∑ i, cost p (x i)} (√(Fintype.card ι)) := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · obtain ⟨j₀⟩ := ‹Nonempty J›
    refine ⟨fun _ j => if j = j₀ then (√(Fintype.card ι))⁻¹ else 0,
      fun j => if j = j₀ then 1 else 0, ?_, ?_, ?_⟩
    · simp [ite_pow, inv_pow, Real.sq_sqrt hn.le, hn.ne']
    · simp [ite_pow]
    · simp only [cost, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, sum_const,
        card_univ, nsmul_eq_mul]
      rw [← div_eq_mul_inv, Real.div_sqrt]
  · rintro _ ⟨x, p, hx, hp, rfl⟩
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × J)) (fun q => p q.2) fun q => x q.1 q.2
    simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul] at h1
    refine h1.trans ?_
    have h2 : 0 ≤ ∑ i, ∑ j, x i j ^ 2 := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
    calc (Fintype.card ι : ℝ) * (∑ j, p j ^ 2) * ∑ i, ∑ j, x i j ^ 2
        ≤ Fintype.card ι * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp hn.le) hx h2 (by linarith)
      _ = _ := by ring

/-- **`D_x`**: [the largest squared norm of an allocation with `0 ≤ xᵢ ≤ s` is `n ‖s‖₂²`](goal). -/
theorem diameter_x (hs : ∀ j, 0 ≤ s j) :
    IsGreatest ((fun x : ι → J → ℝ => ∑ i, ∑ j, x i j ^ 2) ''
      {x | ∀ i j, 0 ≤ x i j ∧ x i j ≤ s j}) (Fintype.card ι * ∑ j, s j ^ 2) := by
  constructor
  · exact ⟨fun _ => s, fun _ j => ⟨hs j, le_rfl⟩, by simp⟩
  · rintro _ ⟨x, hx, rfl⟩
    calc ∑ i, ∑ j, x i j ^ 2 ≤ ∑ _i : ι, ∑ j, s j ^ 2 :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => pow_le_pow_left₀ (hx i j).1 (hx i j).2 2
      _ = _ := by simp

/-- **`D_p`**: [the largest squared norm of a price vector with `0 ≤ p_j ≤ b/s_j` is
`∑ (b/s_j)²`](goal). -/
theorem diameter_p {b : ℝ} (hb : 0 ≤ b) (hs : ∀ j, 0 ≤ s j) :
    IsGreatest ((fun p : J → ℝ => ∑ j, p j ^ 2) '' {p | ∀ j, 0 ≤ p j ∧ p j ≤ b / s j})
      (∑ j, (b / s j) ^ 2) := by
  constructor
  · exact ⟨fun j => b / s j, fun j => ⟨div_nonneg hb (hs j), le_rfl⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact sum_le_sum fun j _ => pow_le_pow_left₀ (hp j).1 (hp j).2 2

/-- **The constants of Appendix A.4** for the primal-dual method, together: [equilibrium prices and
bundles satisfy the added bounds, `‖K‖ = √n`, `D_x = n ‖s‖₂²`, and `D_p = ∑ (‖B‖₁/s_j)²`](goal). -/
theorem primalDual_constants [Nonempty ι] [Nonempty J] (hB : ∀ i, 0 ≤ B i) (hs : ∀ j, 0 < s j) :
    (∀ v p x, IsEquilibrium v B s p x →
      (∀ j, p j ≤ (∑ i, B i) / s j) ∧ ∀ (i : ι) (j : J), x i j ≤ s j) ∧
    IsGreatest {t : ℝ | ∃ (x : ι → J → ℝ) (p : J → ℝ), ∑ i, ∑ j, x i j ^ 2 ≤ 1 ∧
      ∑ j, p j ^ 2 ≤ 1 ∧ t = ∑ i, cost p (x i)} (√(Fintype.card ι)) ∧
    IsGreatest ((fun x : ι → J → ℝ => ∑ i, ∑ j, x i j ^ 2) ''
      {x | ∀ i j, 0 ≤ x i j ∧ x i j ≤ s j}) (Fintype.card ι * ∑ j, s j ^ 2) ∧
    IsGreatest ((fun p : J → ℝ => ∑ j, p j ^ 2) ''
      {p | ∀ j, 0 ≤ p j ∧ p j ≤ (∑ i, B i) / s j}) (∑ j, ((∑ i, B i) / s j) ^ 2) :=
  ⟨fun _ _ _ h => ⟨fun j =>
    (le_div_iff₀ (hs j)).mpr ((price_mul_supply_le h fun j => (hs j).le).1 j),
    (price_mul_supply_le h fun j => (hs j).le).2⟩, norm_K, diameter_x fun j => (hs j).le,
    diameter_p (sum_nonneg fun i _ => hB i) fun j => (hs j).le⟩

/-- [The gradient of `−∑ᵢ Bᵢ log(vᵢ · xᵢ)`](goal) in the entry `(i, j)`. -/
noncomputable def gradEG (v : ι → J → ℝ) (B : ι → ℝ) (x : ι → J → ℝ) (i : ι) (j : J) : ℝ :=
  -(B i * v i j / value v i (x i))

/-- `gradEG` is the gradient: [the derivative in direction `d`](goal) at [an allocation with
positive utilities](hyp:hx). -/
theorem hasDerivAt_gradEG (hx : ∀ i, 0 < value v i (x i)) (d : ι → J → ℝ) :
    HasDerivAt (fun t : ℝ => -∑ i, B i * Real.log (value v i fun j => x i j + t * d i j))
      (∑ i, ∑ j, gradEG v B x i j * d i j) 0 := by
  have h1 : ∀ i, HasDerivAt (fun t : ℝ => B i * Real.log (value v i fun j => x i j + t * d i j))
      (B i * (value v i (d i) / value v i (x i))) 0 := fun i => by
    have e : (fun t : ℝ => value v i fun j => x i j + t * d i j) =
        fun t => value v i (x i) + t * value v i (d i) := by
      funext t
      simp only [value, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    have h2 : HasDerivAt (fun t : ℝ => value v i fun j => x i j + t * d i j)
        (value v i (d i)) 0 := by
      rw [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (value v i (d i))).const_add (value v i (x i))
    have h3 := h2.log (by simpa using (hx i).ne')
    simpa using h3.const_mul (B i)
  have h4 := (HasDerivAt.fun_sum fun i (_ : i ∈ univ) => h1 i).neg
  refine h4.congr_deriv ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [value, sum_div, mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [gradEG]; ring

/-- **The Lipschitz constant of the gradient, corrected.** On [allocations with utilities at least
`μᵢ > 0`](hyp:hμ,hx,hy), [the gradient is Lipschitz with any constant](goal) [`L ≥ Bᵢ ‖vᵢ‖₂²/μᵢ²`
for all `i`](hyp:hL). -/
theorem gradient_lipschitz {μ : ι → ℝ} (hμ : ∀ i, 0 < μ i) (hB : ∀ i, 0 ≤ B i) {L : ℝ}
    (hL : ∀ i, B i * (∑ j, v i j ^ 2) / μ i ^ 2 ≤ L) (hL0 : 0 ≤ L) {y : ι → J → ℝ}
    (hx : ∀ i, μ i ≤ value v i (x i)) (hy : ∀ i, μ i ≤ value v i (y i)) :
    √(∑ i, ∑ j, (gradEG v B x i j - gradEG v B y i j) ^ 2) ≤
      L * √(∑ i, ∑ j, (x i j - y i j) ^ 2) := by
  rw [← Real.sqrt_sq hL0, ← Real.sqrt_mul (sq_nonneg L), mul_sum]
  refine Real.sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
  set a := value v i (x i) with ha
  set b := value v i (y i) with hb
  set S := ∑ j, v i j ^ 2 with hS
  set T := ∑ j, (x i j - y i j) ^ 2 with hT
  have ha0 : 0 < a := (hμ i).trans_le (hx i)
  have hb0 : 0 < b := (hμ i).trans_le (hy i)
  have hS0 : 0 ≤ S := sum_nonneg fun j _ => sq_nonneg _
  have hT0 : 0 ≤ T := sum_nonneg fun j _ => sq_nonneg _
  have hcs : (a - b) ^ 2 ≤ S * T := by
    have e : a - b = ∑ j, v i j * (x i j - y i j) := by
      simp only [ha, hb, value, mul_sub, sum_sub_distrib]
    rw [e]; exact sum_mul_sq_le_sq_mul_sq _ _ _
  have e : ∑ j, (gradEG v B x i j - gradEG v B y i j) ^ 2 =
      B i ^ 2 * S * ((a - b) ^ 2 / (a * b) ^ 2) := by
    rw [hS, mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [gradEG, gradEG, ← ha, ← hb]
    field_simp; ring
  have hab : μ i ^ 2 ≤ a * b := by
    rw [sq]; exact mul_le_mul (hx i) (hy i) (hμ i).le ha0.le
  have hμ2 : 0 < μ i ^ 2 := pow_pos (hμ i) 2
  rw [e]
  calc B i ^ 2 * S * ((a - b) ^ 2 / (a * b) ^ 2)
      ≤ B i ^ 2 * S * (S * T / (μ i ^ 2) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) hS0)
        exact div_le_div₀ (mul_nonneg hS0 hT0) hcs (pow_pos hμ2 2)
          (pow_le_pow_left₀ hμ2.le hab 2)
    _ = (B i * S / μ i ^ 2) ^ 2 * T := by field_simp
    _ ≤ L ^ 2 * T := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg (mul_nonneg (hB i) hS0) hμ2.le) (hL i) 2) hT0

/-- **The printed constant is too small.** Two buyers with unit budgets and one item worth one to
both: [`MMSᵢ = 1/2`, so `max v_ij Bᵢ/MMSᵢ = 2`, but between two points of the paper's domain,
bundles `0 ≤ xᵢ ≤ 1` with utilities at least `MMSᵢ`, the gradient moves by more than twice the
distance](goal). -/
theorem gradient_counterexample : ∃ (v : Fin 2 → Fin 1 → ℝ) (x y : Fin 2 → Fin 1 → ℝ),
    (∀ i, mms v 1 1 0 0 i = 1 / 2) ∧
    (∀ i j, v i j * (1 : Fin 2 → ℝ) i / mms v 1 1 0 0 i = 2) ∧
    (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i j, 0 ≤ y i j ∧ y i j ≤ 1) ∧
    (∀ i, mms v 1 1 0 0 i ≤ value v i (x i)) ∧ (∀ i, mms v 1 1 0 0 i ≤ value v i (y i)) ∧
    2 * √(∑ i, ∑ j, (x i j - y i j) ^ 2) <
      √(∑ i, ∑ j, (gradEG v 1 x i j - gradEG v 1 y i j) ^ 2) := by
  have hmms : ∀ i, mms (fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ)) 1 1 0 0 i = 1 / 2 := fun i => by
    rw [mms_eq_proportional fun _ _ => zero_le_one]; simp [value]
  refine ⟨fun _ _ => 1, ![fun _ => 1 / 2, fun _ => 1 / 2], ![fun _ => 3 / 4, fun _ => 1 / 2],
    hmms, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · rw [hmms]; norm_num
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num
  · rw [hmms]; fin_cases i <;> norm_num [value]
  · rw [hmms]; fin_cases i <;> norm_num [value]
  · have e1 : ∑ i : Fin 2, ∑ j : Fin 1, ((![fun _ => 1 / 2, fun _ => 1 / 2] :
        Fin 2 → Fin 1 → ℝ) i j - (![fun _ => 3 / 4, fun _ => 1 / 2] : Fin 2 → Fin 1 → ℝ) i j) ^ 2 =
        (1 / 4) ^ 2 := by norm_num [Fin.sum_univ_two]
    have e2 : ∑ i : Fin 2, ∑ j : Fin 1, (gradEG (fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ)) 1
        ![fun _ => 1 / 2, fun _ => 1 / 2] i j - gradEG (fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ)) 1
          ![fun _ => 3 / 4, fun _ => 1 / 2] i j) ^ 2 = (2 / 3) ^ 2 := by
      norm_num [Fin.sum_univ_two, gradEG, value]
    rw [e1, e2, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num

end ExperimentLib.KroerEtAl
