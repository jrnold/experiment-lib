module

public import ExperimentLib.Papers.Lin2013.Asymptotics
public import ExperimentLib.Papers.Lin2013.Centered
public import ExperimentLib.ForMathlib.Probability.CramerWold

/-!
# Lin (2013): the joint limit law of the adjusted arm means

Lemma 6 of the supplement: `√n (β̂_adj - β)` is asymptotically bivariate normal.

## Main results

* `Conditions.clt_betaAdj`: Lemma 6.

## References

* [lin2013]
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti
open scoped Matrix Topology Matrix.Norms.Elementwise

namespace ExperimentLib.Lin2013

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Populations κ} {p : ℝ}

/-- The covariance matrix `V` of Lemma 6. -/
noncomputable def Populations.jointCov (S : Populations κ) (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 - p) / p * limVar (fun n ↦ resid (S.a n) (S.z n) (S.Q p)),
      -limCov (fun n ↦ resid (S.a n) (S.z n) (S.Q p)) (fun n ↦ resid (S.b n) (S.z n) (S.Q p));
    -limCov (fun n ↦ resid (S.a n) (S.z n) (S.Q p)) (fun n ↦ resid (S.b n) (S.z n) (S.Q p)),
      p / (1 - p) * limVar (fun n ↦ resid (S.b n) (S.z n) (S.Q p))]

/-- The mean potential outcomes `β = (ā, b̄)`. -/
noncomputable def Populations.beta (S : Populations κ) (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![fpMean (S.a n), fpMean (S.b n)]

/-- **Lemma 6**: `√n (β̂_adj - β)` converges in distribution to `N(0, V)`. -/
theorem Conditions.clt_betaAdj (h : Conditions S p) :
    (S.jointCov p).PosSemidef ∧
    TendstoInDistribution (fun (n : ℕ) T ↦ √(n : ℝ) • (betaAdj T (S.Y n T) (S.z n) - S.beta n))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) S.law
      (multivariateGaussian 0 (S.jointCov p)) := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  have hquad : ∀ t : Fin 2 → ℝ, t ⬝ᵥ (S.jointCov p *ᵥ t) =
      (1 - p) / p * (t 0 ^ 2 * limVar fun n ↦ resid (S.a n) (S.z n) (S.Q p)) +
      p / (1 - p) * (t 1 ^ 2 * limVar fun n ↦ resid (S.b n) (S.z n) (S.Q p)) -
      2 * (t 0 * t 1) * limCov (fun n ↦ resid (S.a n) (S.z n) (S.Q p))
        fun n ↦ resid (S.b n) (S.z n) (S.Q p) := fun t ↦ by
    simp only [Populations.jointCov, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
    ring
  have hmain := fun t : Fin 2 → ℝ ↦ h.tendsto_adjMeans hl
    (r := fun _ n T ↦ slopeAdj T (S.Y n T) (S.z n)) (q := fun _ ↦ S.Q p)
    (fun _ ↦ h.tendsto_slopeAdj) (t 0) (t 1)
    (R := fun n T ↦ t 0 * (adjMean T (S.Y n T) (S.z n) true (slopeAdj T (S.Y n T) (S.z n)) -
      fpMean (S.a n)) + t 1 * (adjMean T (S.Y n T) (S.z n) false (slopeAdj T (S.Y n T) (S.z n)) -
      fpMean (S.b n))) (by simp) (hquad t)
  have hpsd : (S.jointCov p).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t ↦ ?_
    · refine Matrix.isHermitian_iff_isSymm.mpr ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Populations.jointCov]
    · rw [star_trivial]
      exact (hmain t).1
  refine ⟨hpsd, TendstoInDistribution.multivariateGaussian_of_linear hpsd
    (fun n ↦ (measurable_of_finite _).aemeasurable) fun t ↦ ?_⟩
  refine cast ?_ (hmain t).2
  congr 1
  ext n T
  have hβ : ∀ g : Fin 2, (betaAdj T (S.Y n T) (S.z n)) g =
      ![adjMean T (S.Y n T) (S.z n) true (slopeAdj T (S.Y n T) (S.z n)),
        adjMean T (S.Y n T) (S.z n) false (slopeAdj T (S.Y n T) (S.z n))] g := fun g ↦ by
    rw [betaAdj_eq]
    simp only [coef_centered_inr]
    rfl
  simp only [Fin.sum_univ_two, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hβ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Populations.beta]
  ring

end ExperimentLib.Lin2013
