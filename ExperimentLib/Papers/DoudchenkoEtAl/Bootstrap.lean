module

public import ExperimentLib.Statistics.Regression.OLSCovariance

/-!
# Theorem 5: the covariance of OLS under network-correlated errors

[doudchenko2020], Section 5, model (5): `Y = Φ β + W γ + ε` given `(E, W)`, with
`Cov(γ) = σ_γ² I`, `Cov(ε) = σ_ε² I`, and `γ`, `ε` uncorrelated, so the error `u = W γ + ε` has
covariance `σ_ε² I + σ_γ² W Wᵀ`. Theorem 5's first display is the exact identity

`Var(√N (β̂ - β)) = σ_ε² Q_Φ⁻¹ + σ_γ² Q_Φ⁻¹ Q_{ΦW} Q_Φ⁻¹`,

with `Q_Φ = N⁻¹ ΦᵀΦ` and `Q_{ΦW} = N⁻¹ Φᵀ W Wᵀ Φ`, here proved at each `N` (probabilities are
conditional on `(E, W)`, so `Φ` and `W` are fixed matrices). In the Lean statements the
parameters `σγ` and `σε` are the variances `σ_γ²` and `σ_ε²`, not standard deviations. The second claim of Theorem 5, about
the naive bootstrap, is not formalized (see the proof-check note).

## Main results

* `cov_error`: `Cov(u) = σ_ε² I + σ_γ² W Wᵀ`.
* `thm_5_cov`: the first display of Theorem 5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix ExperimentLib.Statistics.Regression

namespace ExperimentLib.DoudchenkoEtAl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : ℕ} {p m : Type*} [Fintype p] [DecidableEq p] [Fintype m] [DecidableEq m]

/-- **The error covariance.** If `u = W γ + ε` with `Cov(γ) = σ_γ² I`, `Cov(ε) = σ_ε² I`, and
`γ`, `ε` uncorrelated, then `Cov(u_i, u_k) = σ_ε² 1{i = k} + σ_γ² (W Wᵀ)_{ik}`. -/
theorem cov_error (Wm : Matrix (Fin N) m ℝ) (γ : Ω → m → ℝ) (ε : Ω → Fin N → ℝ)
    {σγ σε : ℝ} (hγ : ∀ j, MemLp (fun ω ↦ γ ω j) 2 μ) (hε : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ)
    (hγcov : ∀ j l, cov[fun ω ↦ γ ω j, fun ω ↦ γ ω l; μ] = if j = l then σγ else 0)
    (hεcov : ∀ i k, cov[fun ω ↦ ε ω i, fun ω ↦ ε ω k; μ] = if i = k then σε else 0)
    (hγε : ∀ j i, cov[fun ω ↦ γ ω j, fun ω ↦ ε ω i; μ] = 0) (i k : Fin N) :
    cov[fun ω ↦ (Wm *ᵥ γ ω) i + ε ω i, fun ω ↦ (Wm *ᵥ γ ω) k + ε ω k; μ] =
      (σε • (1 : Matrix (Fin N) (Fin N) ℝ) + σγ • (Wm * Wmᵀ)) i k := by
  have hWγ : ∀ i, (fun ω ↦ (Wm *ᵥ γ ω) i) = fun ω ↦ ∑ j, Wm i j * γ ω j := fun i ↦ by
    funext ω; simp [Matrix.mulVec, dotProduct]
  have hterm : ∀ i j, MemLp (fun ω ↦ Wm i j * γ ω j) 2 μ := fun i j ↦ (hγ j).const_mul _
  have hWγL2 : ∀ i, MemLp (fun ω ↦ (Wm *ᵥ γ ω) i) 2 μ := fun i ↦ by
    rw [hWγ i]; exact memLp_finsetSum _ fun j _ ↦ hterm i j
  show cov[(fun ω ↦ (Wm *ᵥ γ ω) i) + (fun ω ↦ ε ω i),
    (fun ω ↦ (Wm *ᵥ γ ω) k) + (fun ω ↦ ε ω k); μ] = _
  rw [covariance_add_left (hWγL2 i) (hε i) ((hWγL2 k).add (hε k)),
    covariance_add_right (hWγL2 i) (hWγL2 k) (hε k),
    covariance_add_right (hε i) (hWγL2 k) (hε k), hWγ i, hWγ k,
    covariance_fun_sum_fun_sum (fun j ↦ hterm i j) (fun l ↦ hterm k l),
    covariance_fun_sum_left (fun j ↦ hterm i j) (hε k),
    covariance_fun_sum_right (fun l ↦ hterm k l) (hε i), hεcov]
  have h1 : ∀ j l, cov[fun ω ↦ Wm i j * γ ω j, fun ω ↦ Wm k l * γ ω l; μ] =
      Wm i j * Wm k l * (if j = l then σγ else 0) := fun j l ↦ by
    rw [covariance_const_mul_left, covariance_const_mul_right, hγcov]; ring
  have h2 : ∀ j, cov[fun ω ↦ Wm i j * γ ω j, fun ω ↦ ε ω k; μ] = 0 := fun j ↦ by
    rw [covariance_const_mul_left, hγε]; ring
  have h3 : ∀ l, cov[fun ω ↦ ε ω i, fun ω ↦ Wm k l * γ ω l; μ] = 0 := fun l ↦ by
    rw [covariance_const_mul_right, covariance_comm, hγε]; ring
  simp only [h1, h2, h3, Finset.sum_const_zero, add_zero, zero_add, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, Finset.mul_sum,
    mul_comm, add_comm]

/-- **Theorem 5**, first display, at each `N`: with `Q_Φ = N⁻¹ ΦᵀΦ` and
`Q_{ΦW} = N⁻¹ Φᵀ W Wᵀ Φ`,
`Cov(√N (β̂ - β)) = σ_ε² Q_Φ⁻¹ + σ_γ² Q_Φ⁻¹ Q_{ΦW} Q_Φ⁻¹`. -/
theorem thm_5_cov (hN : 0 < N) (Φ : Matrix (Fin N) p ℝ) (Wm : Matrix (Fin N) m ℝ) (β : p → ℝ)
    (γ : Ω → m → ℝ) (ε : Ω → Fin N → ℝ) (Y : Ω → Fin N → ℝ)
    (hY : ∀ ω i, Y ω i = (Φ *ᵥ β) i + ((Wm *ᵥ γ ω) i + ε ω i))
    {σγ σε : ℝ} (hγ : ∀ j, MemLp (fun ω ↦ γ ω j) 2 μ) (hε : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ)
    (hγcov : ∀ j l, cov[fun ω ↦ γ ω j, fun ω ↦ γ ω l; μ] = if j = l then σγ else 0)
    (hεcov : ∀ i k, cov[fun ω ↦ ε ω i, fun ω ↦ ε ω k; μ] = if i = k then σε else 0)
    (hγε : ∀ j i, cov[fun ω ↦ γ ω j, fun ω ↦ ε ω i; μ] = 0)
    (hG : IsUnit (gramMatrix Φ).det) (a b : p) :
    cov[fun ω ↦ Real.sqrt N * (multipleOlsEstimate Φ (Y ω) a - β a),
        fun ω ↦ Real.sqrt N * (multipleOlsEstimate Φ (Y ω) b - β b); μ] =
      (σε • ((N : ℝ)⁻¹ • gramMatrix Φ)⁻¹ +
        σγ • (((N : ℝ)⁻¹ • gramMatrix Φ)⁻¹ * ((N : ℝ)⁻¹ • (Φᵀ * Wm * Wmᵀ * Φ)) *
          ((N : ℝ)⁻¹ • gramMatrix Φ)⁻¹)) a b := by
  set S : Matrix (Fin N) (Fin N) ℝ := σε • 1 + σγ • (Wm * Wmᵀ)
  have huL2 : ∀ i, MemLp (fun ω ↦ (Wm *ᵥ γ ω) i + ε ω i) 2 μ := fun i ↦ by
    have hW : MemLp (fun ω ↦ (Wm *ᵥ γ ω) i) 2 μ := by
      have : (fun ω ↦ (Wm *ᵥ γ ω) i) = fun ω ↦ ∑ j, Wm i j * γ ω j := by
        funext ω; simp [Matrix.mulVec, dotProduct]
      rw [this]
      exact memLp_finsetSum _ fun j _ ↦ (hγ j).const_mul _
    exact hW.add (hε i)
  have hcovβ := cov_multipleOlsEstimate Φ β S Y (fun ω i ↦ (Wm *ᵥ γ ω) i + ε ω i) hY huL2
    (cov_error Wm γ ε hγ hε hγcov hεcov hγε) a b
  -- integrability of the estimator's coordinates
  have hβL2 : ∀ r, Integrable (fun ω ↦ multipleOlsEstimate Φ (Y ω) r) μ := fun r ↦ by
    have hY2 : ∀ i, MemLp (fun ω ↦ Y ω i) 2 μ := fun i ↦ by
      have : (fun ω ↦ Y ω i) = fun ω ↦ (Φ *ᵥ β) i + ((Wm *ᵥ γ ω) i + ε ω i) := funext (hY · i)
      rw [this]; exact (memLp_const _).add (huL2 i)
    have : (fun ω ↦ multipleOlsEstimate Φ (Y ω) r) =
        fun ω ↦ ∑ i, olsMap Φ r i * Y ω i := by
      funext ω; rw [multipleOlsEstimate_eq_olsMap_mulVec]; simp [Matrix.mulVec, dotProduct]
    rw [this]
    exact (memLp_finsetSum _ fun i _ ↦ (hY2 i).const_mul _).integrable one_le_two
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_sub_const_left (hβL2 a), covariance_sub_const_right (hβL2 b), hcovβ]
  -- matrix algebra
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsymm : (gramMatrix Φ)ᵀ = gramMatrix Φ := by
    rw [gramMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hAt : (olsMap Φ)ᵀ = Φ * (gramMatrix Φ)⁻¹ := by
    rw [olsMap, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
      hsymm]
  have hQinv : ((N : ℝ)⁻¹ • gramMatrix Φ)⁻¹ = (N : ℝ) • (gramMatrix Φ)⁻¹ := by
    have : Invertible ((N : ℝ)⁻¹) := invertibleOfNonzero (inv_ne_zero hNr.ne')
    rw [Matrix.inv_smul (gramMatrix Φ) ((N : ℝ)⁻¹) hG, invOf_eq_inv, inv_inv]
  have hASA : olsMap Φ * S * (olsMap Φ)ᵀ =
      σε • (gramMatrix Φ)⁻¹ + σγ • ((gramMatrix Φ)⁻¹ * (Φᵀ * Wm * Wmᵀ * Φ) * (gramMatrix Φ)⁻¹) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      olsMap_mul_transpose Φ hG, Matrix.mul_smul, Matrix.smul_mul, hAt, olsMap]
    simp only [Matrix.mul_assoc]
  rw [hASA, hQinv]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    smul_eq_mul]
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNr.le
  have hNN : (N : ℝ)⁻¹ * N = 1 := inv_mul_cancel₀ hNr.ne'
  rw [← mul_assoc, hsq, hNN]
  ring

end ExperimentLib.DoudchenkoEtAl
