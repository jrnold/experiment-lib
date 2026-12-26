module

public import ExperimentLib.Papers.AtheyEcklesImbens.Hypotheses
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Athey, Eckles, and Imbens (2015): the test statistics for no spillovers

Sections 5.1.2 and 5.3 of arXiv:1506.02084. `F` is the set of focal units, `y` the vector of
observed outcomes, and `w` the observed assignment. In a network of dyads `ℓ i` is the neighbor of
unit `i`.

## Main definitions

* `mean s y`, `cov s x y`: the mean and the covariance over a finite set of units.
* `armMean F w y b`: the mean outcome of the focal units with treatment `b`.
* `resid F w y`: outcomes minus the mean of the focal units with the same treatment.
* `scoreDyad`, `elcDyad`: the two statistics for dyads. `elc`, `score`: the statistics for a
  general network.

## Main results

* `hasDerivAt_logLikelihood`: the score of the additive model.
* `elcDyad_eq`: the edge-level contrast for dyads is `N₁ N₀ / N_F²` times the difference in means,
  not `N₁ / N₀` times it (`elcDyad_ne`).
* `elc_dyad`: the general edge-level contrast is the difference in means itself.
* `score_dyad`: the general score statistic is the dyad statistic.

## References

* [athey2018exact]
-/

@[expose] public section

open Finset Real

namespace ExperimentLib.AtheyEcklesImbens

variable {ι : Type*} [DecidableEq ι]

/-- `1` if treated, `0` if not. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

omit [DecidableEq ι] in
@[simp] lemma ind_true : ind true = 1 := rfl
omit [DecidableEq ι] in
@[simp] lemma ind_false : ind false = 0 := rfl

/-- The mean over a finite set of units. -/
noncomputable def mean (s : Finset ι) (y : ι → ℝ) : ℝ := (∑ i ∈ s, y i) / #s

/-- The covariance over a finite set of units, with divisor the number of units. -/
noncomputable def cov (s : Finset ι) (x y : ι → ℝ) : ℝ :=
  mean s fun i ↦ (x i - mean s x) * (y i - mean s y)

/-- The mean outcome of the focal units with treatment `b`. -/
noncomputable def armMean (F : Finset ι) (w : ι → Bool) (y : ι → ℝ) (b : Bool) : ℝ :=
  mean {i ∈ F | w i = b} y

/-- The residual `Y_i - Ȳ_{F,0} - W_i (Ȳ_{F,1} - Ȳ_{F,0})`. -/
noncomputable def resid (F : Finset ι) (w : ι → Bool) (y : ι → ℝ) (i : ι) : ℝ :=
  y i - armMean F w y false - ind (w i) * (armMean F w y true - armMean F w y false)

/-- The score statistic for dyads. -/
noncomputable def scoreDyad (F : Finset ι) (ℓ : ι → ι) (w : ι → Bool) (y : ι → ℝ) : ℝ :=
  1 / #F * ∑ i ∈ F, resid F w y i * ind (w (ℓ i))

/-- The edge-level contrast for dyads, by its first expression. -/
noncomputable def elcDyad (F : Finset ι) (ℓ : ι → ι) (w : ι → Bool) (y : ι → ℝ) : ℝ :=
  1 / #F * ∑ i ∈ F, ind (w (ℓ i)) * (y i - mean F y)

/-- The edge-level contrast for a general network: the mean outcome over the edges from a focal
unit to a treated auxiliary unit minus that over the edges to a control auxiliary unit. -/
noncomputable def elc (G : Graph ι) (F : Finset ι) (w : ι → Bool) (y : ι → ℝ) : ℝ :=
  (∑ i ∈ F, ∑ j ∈ G.N i \ F, ind (w j) * y i) / (∑ i ∈ F, ∑ j ∈ G.N i \ F, ind (w j)) -
    (∑ i ∈ F, ∑ j ∈ G.N i \ F, (1 - ind (w j)) * y i) /
      (∑ i ∈ F, ∑ j ∈ G.N i \ F, (1 - ind (w j)))

/-- The fraction of treated neighbors, `0` for a unit without neighbors. -/
noncomputable def treatedFrac (G : Graph ι) (w : ι → Bool) (i : ι) : ℝ :=
  (∑ j ∈ G.N i, ind (w j)) / #(G.N i)

/-- The score statistic for a general network. -/
noncomputable def score (G : Graph ι) (F : Finset ι) (w : ι → Bool) (y : ι → ℝ) : ℝ :=
  cov {i ∈ F | (G.N i).Nonempty} (resid F w y) (treatedFrac G w)

/-- The sample standard deviation, with divisor `n`. -/
noncomputable def stdDev (s : Finset ι) (x : ι → ℝ) : ℝ := √(cov s x x)

/-- The has-treated-neighbor statistic: the correlation, over the focal units, of the outcome with
the indicator of a treated auxiliary neighbor. -/
noncomputable def htn (G : Graph ι) (F : Finset ι) (w : ι → Bool) (y : ι → ℝ) : ℝ :=
  1 / (stdDev F y * stdDev F fun i ↦ if ∃ j ∈ G.N i \ F, w j = true then 1 else 0) *
    (1 / #F * ∑ i ∈ F, (y i - mean F y) * if ∃ j ∈ G.N i \ F, w j = true then 1 else 0)

/-! ### The score of the additive model -/

/-- The log-likelihood of the focal units in the additive model. -/
noncomputable def logLikelihood (F : Finset ι) (ℓ : ι → ι) (w : ι → Bool) (y : ι → ℝ)
    (v α τd τs : ℝ) : ℝ :=
  log (∏ i ∈ F, 1 / √(2 * π * v) *
    exp (-(1 / (2 * v)) * (y i - α - ind (w i) * τd - ind (w (ℓ i)) * τs) ^ 2))

omit [DecidableEq ι] in
/-- The score for `τ_spill` at `τ_spill = 0`, a sum over the focal units. -/
theorem hasDerivAt_logLikelihood (F : Finset ι) (ℓ : ι → ι) (w : ι → Bool) (y : ι → ℝ)
    {v : ℝ} (hv : 0 < v) (α τd : ℝ) :
    HasDerivAt (logLikelihood F ℓ w y v α τd)
      (1 / v * ∑ i ∈ F, ind (w (ℓ i)) * (y i - α - τd * ind (w i))) 0 := by
  have h : logLikelihood F ℓ w y v α τd = fun τs ↦ ∑ i ∈ F, (log (1 / √(2 * π * v)) +
      -(1 / (2 * v)) * (y i - α - ind (w i) * τd - ind (w (ℓ i)) * τs) ^ 2) := by
    funext τs
    have hs : 1 / √(2 * π * v) ≠ 0 := by positivity
    rw [logLikelihood, log_prod fun i _ ↦ mul_ne_zero hs (exp_ne_zero _)]
    exact sum_congr rfl fun i _ ↦ by rw [log_mul hs (exp_ne_zero _), log_exp]
  rw [h, mul_sum]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have h1 : HasDerivAt (fun τs : ℝ ↦ y i - α - ind (w i) * τd - ind (w (ℓ i)) * τs)
      (-ind (w (ℓ i))) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (ind (w (ℓ i)))).const_sub
      (y i - α - ind (w i) * τd)
  refine (((h1.fun_pow 2).const_mul (-(1 / (2 * v)))).const_add _).congr_deriv ?_
  field_simp
  ring

/-! ### Residuals -/

omit [DecidableEq ι] in
lemma card_mul_mean (s : Finset ι) (y : ι → ℝ) : #s * mean s y = ∑ i ∈ s, y i := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact mul_div_cancel₀ _ (by exact_mod_cast hs.card_pos.ne')

omit [DecidableEq ι] in
/-- The residuals sum to zero over the focal units with each treatment. -/
lemma sum_resid_arm (F : Finset ι) (w : ι → Bool) (y : ι → ℝ) (b : Bool) :
    ∑ i ∈ F with w i = b, resid F w y i = 0 := by
  have h : ∑ i ∈ F with w i = b, resid F w y i =
      ∑ i ∈ F with w i = b, (y i - armMean F w y b) := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [resid, (mem_filter.1 hi).2]
    cases b <;> simp
  rw [h, sum_sub_distrib, sum_const, nsmul_eq_mul, armMean, card_mul_mean, sub_self]

omit [DecidableEq ι] in
/-- The residuals sum to zero over the focal units. -/
theorem sum_resid (F : Finset ι) (w : ι → Bool) (y : ι → ℝ) : ∑ i ∈ F, resid F w y i = 0 := by
  rw [← sum_filter_add_sum_filter_not F fun i ↦ w i = true, sum_resid_arm]
  simpa using sum_resid_arm F w y false

omit [DecidableEq ι] in
/-- A covariance with a variable of mean zero. -/
lemma cov_eq_of_sum_eq_zero {s : Finset ι} {x : ι → ℝ} (hx : ∑ i ∈ s, x i = 0) (z : ι → ℝ) :
    cov s x z = mean s fun i ↦ x i * z i := by
  have h : mean s x = 0 := by rw [mean, hx, zero_div]
  rw [cov, h]
  simp only [sub_zero, mean, mul_sub, sum_sub_distrib, ← sum_mul, hx, zero_mul]

/-! ### Dyads -/

omit [DecidableEq ι] in
/-- The edge-level contrast for dyads: the factor is `N₁ N₀ / N_F²`. -/
theorem elcDyad_eq (F : Finset ι) (ℓ : ι → ι) (w : ι → Bool) (y : ι → ℝ)
    (h1 : 0 < #{i ∈ F | w (ℓ i) = true}) (h0 : 0 < #{i ∈ F | w (ℓ i) = false}) :
    elcDyad F ℓ w y = (#{i ∈ F | w (ℓ i) = true} * #{i ∈ F | w (ℓ i) = false} : ℝ) / #F ^ 2 *
      (mean {i ∈ F | w (ℓ i) = true} y - mean {i ∈ F | w (ℓ i) = false} y) := by
  have hc : #{i ∈ F | w (ℓ i) = true} + #{i ∈ F | w (ℓ i) = false} = #F := by
    simpa using card_filter_add_card_filter_not (s := F) fun i ↦ w (ℓ i) = true
  have hs : ∑ i ∈ F with w (ℓ i) = true, y i + ∑ i ∈ F with w (ℓ i) = false, y i =
      ∑ i ∈ F, y i := by
    simpa using sum_filter_add_sum_filter_not F (fun i ↦ w (ℓ i) = true) y
  have hsum : ∑ i ∈ F, ind (w (ℓ i)) * (y i - mean F y) =
      ∑ i ∈ F with w (ℓ i) = true, y i - #{i ∈ F | w (ℓ i) = true} * mean F y := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, sum_filter]
    exact sum_congr rfl fun i _ ↦ by cases w (ℓ i) <;> simp
  rw [elcDyad, hsum]
  simp only [mean]
  rw [← hs, ← hc]
  have h1' : (0 : ℝ) < #{i ∈ F | w (ℓ i) = true} := by exact_mod_cast h1
  have h0' : (0 : ℝ) < #{i ∈ F | w (ℓ i) = false} := by exact_mod_cast h0
  push_cast
  field_simp
  ring

/-- A network of dyads with one focal unit in each: the neighbor of `i` is `ℓ i`, and exactly one
of `i` and `ℓ i` is focal. -/
structure IsDyads (G : Graph ι) (F : Finset ι) (ℓ : ι → ι) : Prop where
  /-- Unit `i` has the one neighbor `ℓ i`. -/
  nbr : ∀ i, G.N i = {ℓ i}
  /-- One unit in each dyad is focal. -/
  focal : ∀ i, i ∈ F ↔ ℓ i ∉ F

/-- The printed factor `N₁ / N₀` is wrong: four units in two dyads, one focal unit in each. -/
theorem elcDyad_ne : ∃ (G : Graph (Fin 4)) (F : Finset (Fin 4)) (ℓ : Fin 4 → Fin 4)
    (w : Fin 4 → Bool) (y : Fin 4 → ℝ), IsDyads G F ℓ ∧
      0 < #{i ∈ F | w (ℓ i) = true} ∧ 0 < #{i ∈ F | w (ℓ i) = false} ∧
      elcDyad F ℓ w y ≠ (#{i ∈ F | w (ℓ i) = true} : ℝ) / #{i ∈ F | w (ℓ i) = false} *
        (mean {i ∈ F | w (ℓ i) = true} y - mean {i ∈ F | w (ℓ i) = false} y) := by
  refine ⟨⟨![{2}, {3}, {0}, {1}], by decide, by decide⟩, {0, 1}, ![2, 3, 0, 1],
    ![false, true, true, false], ![1, 0, 0, 0], ⟨by decide, by decide⟩, by decide, by decide, ?_⟩
  rw [elcDyad_eq _ _ _ _ (by decide) (by decide)]
  have e1 : ({i ∈ ({0, 1} : Finset (Fin 4)) | (![false, true, true, false] : Fin 4 → Bool)
      ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) = true}) = {0} := by decide
  have e0 : ({i ∈ ({0, 1} : Finset (Fin 4)) | (![false, true, true, false] : Fin 4 → Bool)
      ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) = false}) = {1} := by decide
  rw [e1, e0]
  norm_num [mean]

/-- With dyads the general edge-level contrast is the difference in means, without the factor. -/
theorem elc_dyad {G : Graph ι} {F : Finset ι} {ℓ : ι → ι} (h : IsDyads G F ℓ) (w : ι → Bool)
    (y : ι → ℝ) :
    elc G F w y = mean {i ∈ F | w (ℓ i) = true} y - mean {i ∈ F | w (ℓ i) = false} y := by
  have hN : ∀ i ∈ F, G.N i \ F = {ℓ i} := fun i hi ↦ by
    rw [h.nbr i, Finset.sdiff_eq_self_iff_disjoint, disjoint_singleton_left]
    exact (h.focal i).1 hi
  have e : ∀ f : ι → ι → ℝ, ∑ i ∈ F, ∑ j ∈ G.N i \ F, f i j = ∑ i ∈ F, f i (ℓ i) := fun f ↦
    sum_congr rfl fun i hi ↦ by rw [hN i hi, sum_singleton]
  rw [elc, e, e, e, e]
  simp only [mean, card_eq_sum_ones, sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  congr 2 <;> refine sum_congr rfl fun i _ ↦ ?_ <;> cases w (ℓ i) <;> simp

/-- With dyads the general edge-level contrast is `N_F² / (N₁ N₀)` times the dyad statistic. -/
theorem elcDyad_eq_mul_elc {G : Graph ι} {F : Finset ι} {ℓ : ι → ι} (h : IsDyads G F ℓ)
    (w : ι → Bool) (y : ι → ℝ) (h1 : 0 < #{i ∈ F | w (ℓ i) = true})
    (h0 : 0 < #{i ∈ F | w (ℓ i) = false}) :
    elcDyad F ℓ w y = (#{i ∈ F | w (ℓ i) = true} * #{i ∈ F | w (ℓ i) = false} : ℝ) / #F ^ 2 *
      elc G F w y := by
  rw [elc_dyad h, elcDyad_eq F ℓ w y h1 h0]

/-- **Remark 1**: with dyads the general score statistic is the dyad statistic. -/
theorem score_dyad {G : Graph ι} {F : Finset ι} {ℓ : ι → ι} (h : IsDyads G F ℓ) (w : ι → Bool)
    (y : ι → ℝ) : score G F w y = scoreDyad F ℓ w y := by
  have hF : {i ∈ F | (G.N i).Nonempty} = F :=
    filter_true_of_mem fun i _ ↦ by rw [h.nbr i]; exact singleton_nonempty _
  rw [score, hF, cov_eq_of_sum_eq_zero (sum_resid F w y), scoreDyad, mean, div_eq_inv_mul,
    one_div]
  simp [treatedFrac, h.nbr]

end ExperimentLib.AtheyEcklesImbens
