/-
Corollary 4.4 of Lindon, Ham, Tingley & Bojinov (arXiv:2210.08589v5) as printed is not a test
martingale.

The printed statistic for one contrast `e'δ = 0` keeps the design `Z̃† = (I - P_X) Z e` and the
residual variance `s²` of the full regression. Its numerator `⟪Z̃†, Y⟫` still depends on the
nuisance part of `δ`, so for a true null with a large nuisance coefficient the statistic is close
to its supremum `bfSup`.

* `bayesFactor_lt_bfSup`, `tendsto_bayesFactor_bfSup`: eq. (9) (`d = 1`) stays below
  `bfSup φ m ν = (φ/(φ+m))^{-ν/2}` and tends to it as the `t` statistic grows. `bfSup` exceeds one
  and increases with `m` and `ν`.
* `tendsto_integral_printedBF`: along the null `δ = v δ₀`, `e'δ₀ = 0`, the mean of the printed
  statistic tends to `bfSup` as `v → ∞`.
* `printed_not_supermartingale`: so for some `δ` in the null the printed statistic has mean above
  one, and its mean increases from `n` to `n + 1`: it is not a supermartingale for any filtration.
* `printed_counterexample`: an instance with an intercept and two columns, `n = 4`.
-/
module

public import ExperimentLib.Papers.LindonHamTingley.TestMartingale
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace ExperimentLib
namespace LindonHamTingley

/-! ### The supremum of eq. (9) -/

/-- The supremum of eq. (9) (`d = 1`) over the `t` statistic. -/
noncomputable def bfSup (φ m ν : ℝ) : ℝ := (φ / (φ + m)) ^ (-(ν / 2))

/-- Eq. (9) as a power of a ratio that decreases to `φ/(φ+m)`. -/
lemma bayesFactor_eq_ratio {φ m ν : ℝ} (hφ : 0 < φ) (hm : 0 < m) (hν : 0 < ν) (ξ : ℝ) :
    bayesFactor φ m ν ξ = √(φ / (φ + m)) *
      (φ / (φ + m) + m / (φ + m) * (ν / (ν + ξ ^ 2 * m))) ^ (-((ν + 1) / 2)) := by
  have hk := shrink_pos hφ hm
  have h1 : 0 < 1 + ξ ^ 2 * (m - m * m / (φ + m)) / ν := by positivity
  have h2 : 0 < 1 + ξ ^ 2 * m / ν := by positivity
  rw [bayesFactor, mul_div_assoc, ← Real.div_rpow h1.le h2.le]
  congr 2
  · have h3 : (0 : ℝ) < ν + ξ ^ 2 * m := by positivity
    field_simp
    ring
  · ring

lemma bfSup_eq {φ m ν : ℝ} (hφ : 0 < φ) (hm : 0 < m) :
    bfSup φ m ν = √(φ / (φ + m)) * (φ / (φ + m)) ^ (-((ν + 1) / 2)) := by
  rw [bfSup, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
  congr 1
  ring

/-- Eq. (9) stays below `bfSup`. -/
theorem bayesFactor_lt_bfSup {φ m ν : ℝ} (hφ : 0 < φ) (hm : 0 < m) (hν : 0 < ν) (ξ : ℝ) :
    bayesFactor φ m ν ξ < bfSup φ m ν := by
  rw [bayesFactor_eq_ratio hφ hm hν, bfSup_eq hφ hm]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  refine Real.rpow_lt_rpow_of_neg (by positivity) ?_ (by linarith)
  have : 0 < m / (φ + m) * (ν / (ν + ξ ^ 2 * m)) := by positivity
  linarith

lemma norm_bayesFactor_le {φ m ν : ℝ} (hφ : 0 < φ) (hm : 0 < m) (hν : 0 < ν) (ξ : ℝ) :
    ‖bayesFactor φ m ν ξ‖ ≤ bfSup φ m ν := by
  rw [Real.norm_of_nonneg (bayesFactor_pos hφ hm hν ξ).le]
  exact (bayesFactor_lt_bfSup hφ hm hν ξ).le

/-- Eq. (9) tends to `bfSup` as the `t` statistic grows. -/
theorem tendsto_bayesFactor_bfSup {φ m ν : ℝ} (hφ : 0 < φ) (hm : 0 < m) (hν : 0 < ν)
    {l : Filter ℝ} {ξ : ℝ → ℝ} (hξ : Tendsto (fun v => ξ v ^ 2) l atTop) :
    Tendsto (fun v => bayesFactor φ m ν (ξ v)) l (𝓝 (bfSup φ m ν)) := by
  simp_rw [bayesFactor_eq_ratio hφ hm hν]
  rw [bfSup_eq hφ hm]
  refine Tendsto.const_mul _ (Tendsto.rpow_const ?_ (Or.inl (by positivity)))
  have h1 : Tendsto (fun v => ν + ξ v ^ 2 * m) l atTop :=
    tendsto_atTop_add_const_left _ _ (hξ.atTop_mul_const hm)
  simpa using ((h1.const_div_atTop ν).const_mul (m / (φ + m))).const_add (φ / (φ + m))

lemma one_lt_bfSup {φ m ν : ℝ} (hφ : 0 < φ) (hm : 0 < m) (hν : 0 < ν) : 1 < bfSup φ m ν := by
  refine Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by positivity) ?_ (by linarith)
  rw [div_lt_one (by positivity)]
  linarith

lemma bfSup_lt {φ m m' ν ν' : ℝ} (hφ : 0 < φ) (hm : 0 < m) (hmm : m ≤ m') (hν : 0 < ν)
    (hνν : ν < ν') : bfSup φ m ν < bfSup φ m' ν' := by
  have hm' : 0 < m' := hm.trans_le hmm
  calc bfSup φ m ν ≤ bfSup φ m' ν := by
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
        gcongr
    _ < bfSup φ m' ν' := by
        refine Real.rpow_lt_rpow_of_exponent_gt (by positivity) ?_ (by linarith)
        rw [div_lt_one (by positivity)]
        linarith

/-! ### The printed statistic -/

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- The printed statistic of Corollary 4.4 at time `n` for one contrast `e`: eq. (9) with the
design `Z̃† = (I - P_X) Z e`, the estimate `⟪Z̃†, Y⟫/‖Z̃†‖²`, the residual variance `s²` of the full
regression on `[X, Z]`, and `ν = n - p - d`. -/
noncomputable def printedBF (φ : ℝ) (x : ι → ℕ → ℝ) (Z : Fin d → ℕ → ℝ) (e : Fin d → ℝ) (n : ℕ)
    (y : ℕ → ℝ) : ℝ :=
  bayesFactor φ (‖resid x n (comb Z e)‖ ^ 2) ((n : ℝ) - Fintype.card ι - d)
    (⟪resid x n (comb Z e), resid x n y⟫_ℝ / ‖resid x n (comb Z e)‖ ^ 2 /
      √(‖resid (Sum.elim x Z) n y‖ ^ 2 / ((n : ℝ) - Fintype.card ι - d)))

lemma measurable_printedBF (φ : ℝ) (x : ι → ℕ → ℝ) (Z : Fin d → ℕ → ℝ) (e : Fin d → ℝ) (n : ℕ) :
    Measurable (printedBF φ x Z e n) := by
  unfold printedBF bayesFactor
  fun_prop

/-- The full regression absorbs the tested columns. -/
lemma resid_full_comb (x : ι → ℕ → ℝ) (Z : Fin d → ℕ → ℝ) (n : ℕ) (a : Fin d → ℝ) :
    resid (Sum.elim x Z) n (comb Z a) = 0 := by
  have := resid_nuis (Sum.elim x Z) n (Sum.elim 0 a)
  simpa [comb, Fintype.sum_sum_type] using this

lemma resid_full_nuis (x : ι → ℕ → ℝ) (Z : Fin d → ℕ → ℝ) (n : ℕ) (b : ι → ℝ) :
    resid (Sum.elim x Z) n (∑ j, b j • x j) = 0 := by
  have := resid_nuis (Sum.elim x Z) n (Sum.elim b 0)
  simpa [Fintype.sum_sum_type] using this

/-- Under full rank a nonzero contrast has a nonzero residual. -/
lemma resid_comb_ne_zero {x : ι → ℕ → ℝ} {Z : Fin d → ℕ → ℝ} {n : ℕ}
    (hli : LinearIndependent ℝ fun j => firstRows n (Sum.elim x Z j)) {e : Fin d → ℝ}
    (he : e ≠ 0) : resid x n (comb Z e) ≠ 0 := by
  refine FullRank.resid_ne_zero ⟨hli.comp Sum.inl Sum.inl_injective, fun hmem => he ?_⟩
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  have h0 := Fintype.linearIndependent_iff.1 hli (Sum.elim b (-e)) (by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hb, comb, map_sum, map_smul, Pi.neg_apply, neg_smul,
      Finset.sum_neg_distrib, add_neg_cancel])
  funext i
  simpa using h0 (Sum.inr i)

/-- The noise has a nonzero residual in the full regression, almost surely. -/
lemma ae_resid_full_ne_zero {x : ι → ℕ → ℝ} {Z : Fin d → ℕ → ℝ} {n : ℕ}
    (hli : LinearIndependent ℝ fun j => firstRows n (Sum.elim x Z j))
    (hn : Fintype.card ι + d < n) : ∀ᵐ ε ∂noiseLaw, resid (Sum.elim x Z) n ε ≠ 0 := by
  have hfin := (nuisSpace (Sum.elim x Z) n).finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin, nuisSpace, finrank_span_eq_card hli, Fintype.card_sum,
    Fintype.card_fin] at hfin
  have : Nontrivial (nuisSpace (Sum.elim x Z) n)ᗮ := by
    refine Module.nontrivial_of_finrank_pos (R := ℝ) ?_
    change 0 < Module.finrank ℝ (Submodule.span ℝ _)ᗮ
    omega
  have h0 : ∀ᵐ u ∂stdGaussian (nuisSpace (Sum.elim x Z) n)ᗮ, u ≠ 0 := by
    have hv : ∀ᵐ u : (nuisSpace (Sum.elim x Z) n)ᗮ ∂volume, u ≠ 0 := by
      rw [ae_iff]
      simp
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm]
    exact (withDensity_absolutelyContinuous _ _).ae_le hv
  rw [← noiseLaw_map_resid] at h0
  exact ae_of_ae_map (measurable_resid _ _).aemeasurable h0

/-- **The mean of the printed statistic under a large nuisance coefficient.** Let `e'δ₀ = 0` but
`⟪(I - P_X) Z e, (I - P_X) Z δ₀⟫ ≠ 0`. Along the null values `δ = v δ₀` the mean of the printed
statistic tends to `bfSup`. -/
theorem tendsto_integral_printedBF {φ : ℝ} (hφ : 0 < φ) {x : ι → ℕ → ℝ} {Z : Fin d → ℕ → ℝ} {n : ℕ}
    (hli : LinearIndependent ℝ fun j => firstRows n (Sum.elim x Z j))
    (hn : Fintype.card ι + d < n) {e δ₀ : Fin d → ℝ}
    (hne : ⟪resid x n (comb Z e), resid x n (comb Z δ₀)⟫_ℝ ≠ 0) (b : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun v => (lmLaw x (comb Z δ₀) b v σ)[printedBF φ x Z e n]) atTop
      (𝓝 (bfSup φ (‖resid x n (comb Z e)‖ ^ 2) ((n : ℝ) - Fintype.card ι - d))) := by
  have hr : resid x n (comb Z e) ≠ 0 := fun h => hne (by rw [h, inner_zero_left])
  have hm : 0 < ‖resid x n (comb Z e)‖ ^ 2 := by
    have := norm_pos_iff.2 hr
    positivity
  have hν : (0 : ℝ) < (n : ℝ) - Fintype.card ι - d := by
    have : ((Fintype.card ι + d : ℕ) : ℝ) < n := by exact_mod_cast hn
    push_cast at this
    linarith
  have hint : ∀ v, (lmLaw x (comb Z δ₀) b v σ)[printedBF φ x Z e n] =
      ∫ ε, printedBF φ x Z e n (lmOutcome x (comb Z δ₀) b v σ ε) ∂noiseLaw := fun v =>
    integral_map (measurable_lmOutcome _ _ _ _ _).aemeasurable
      (measurable_printedBF φ x Z e n).aestronglyMeasurable
  simp_rw [hint]
  have hconst : ∫ _, bfSup φ (‖resid x n (comb Z e)‖ ^ 2) ((n : ℝ) - Fintype.card ι - d) ∂noiseLaw =
      bfSup φ (‖resid x n (comb Z e)‖ ^ 2) ((n : ℝ) - Fintype.card ι - d) := by simp
  rw [← hconst]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => bfSup φ (‖resid x n (comb Z e)‖ ^ 2) ((n : ℝ) - Fintype.card ι - d))
    (Eventually.of_forall fun v => ((measurable_printedBF φ x Z e n).comp
      (measurable_lmOutcome _ _ _ _ _)).aestronglyMeasurable)
    (Eventually.of_forall fun v => Eventually.of_forall fun ε => ?_) (integrable_const _) ?_
  · exact norm_bayesFactor_le hφ hm hν _
  · filter_upwards [ae_resid_full_ne_zero hli hn] with ε hε
    refine tendsto_bayesFactor_bfSup hφ hm hν ?_
    have hfull : ∀ v, resid (Sum.elim x Z) n (lmOutcome x (comb Z δ₀) b v σ ε) =
        σ • resid (Sum.elim x Z) n ε := by
      intro v
      rw [lmOutcome, resid_add, resid_add, resid_full_nuis, resid_smul, resid_full_comb, smul_zero,
        zero_add, zero_add, resid_smul]
    simp_rw [hfull, resid_lmOutcome, inner_add_right, real_inner_smul_right]
    set A := ⟪resid x n (comb Z e), resid x n (comb Z δ₀)⟫_ℝ
    set B := σ * ⟪resid x n (comb Z e), resid x n ε⟫_ℝ
    set m := ‖resid x n (comb Z e)‖ ^ 2
    have hq : 0 < ‖σ • resid (Sum.elim x Z) n ε‖ ^ 2 / ((n : ℝ) - Fintype.card ι - d) := by
      have := norm_pos_iff.2 (smul_ne_zero hσ.ne' hε)
      positivity
    set q := ‖σ • resid (Sum.elim x Z) n ε‖ ^ 2 / ((n : ℝ) - Fintype.card ι - d)
    have hform : ∀ v : ℝ, ((v * A + B) / m / √q) ^ 2 = (v * A + B) ^ 2 * (1 / (m ^ 2 * q)) := by
      intro v
      rw [div_pow, div_pow, Real.sq_sqrt hq.le]
      field_simp
    simp_rw [hform]
    refine Tendsto.atTop_mul_const (by positivity) ?_
    have habs : Tendsto (fun v : ℝ => |v * A + B|) atTop atTop := by
      rcases lt_or_gt_of_ne hne with hA | hA
      · exact tendsto_abs_atBot_atTop.comp
          (tendsto_atBot_add_const_right _ _ (tendsto_id.atTop_mul_const_of_neg hA))
      · exact tendsto_abs_atTop_atTop.comp
          (tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const hA))
    refine ((tendsto_pow_atTop (two_ne_zero)).comp habs).congr fun v => ?_
    exact sq_abs _

/-! ### More rows do not shrink the residual -/

lemma norm_dropRows_le {n₀ n : ℕ} (h : n₀ ≤ n) (v : EuclideanSpace ℝ (Fin n)) :
    ‖dropRows h v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  change ∑ i, v (Fin.castLE h i) ^ 2 ≤ _
  refine (Finset.sum_map Finset.univ (Fin.castLEEmb h) fun i => v i ^ 2).symm.trans_le ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

omit [Fintype ι] in
lemma norm_resid_mono {n₀ n : ℕ} (h : n₀ ≤ n) (x : ι → ℕ → ℝ) (y : ℕ → ℝ) :
    ‖resid x n₀ y‖ ≤ ‖resid x n y‖ := by
  set w := firstRows n y - (resid x n y : EuclideanSpace ℝ (Fin n)) with hw
  have hmem : w ∈ nuisSpace x n := by
    have h1 := Submodule.sub_starProjection_mem_orthogonal (K := (nuisSpace x n)ᗮ)
      (firstRows n y)
    rwa [Submodule.orthogonal_orthogonal, ← Submodule.coe_orthogonalProjectionOnto_apply] at h1
  have h2 : resid x n₀ y = (nuisSpace x n₀)ᗮ.orthogonalProjectionOnto
      (dropRows h (resid x n y : EuclideanSpace ℝ (Fin n))) := by
    have h3 : (resid x n y : EuclideanSpace ℝ (Fin n)) = firstRows n y - w := by
      rw [hw, sub_sub_cancel]
    rw [h3, map_sub, map_sub, dropRows_firstRows,
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (dropRows_mem h x hmem), sub_zero]
    rfl
  rw [h2]
  exact ((nuisSpace x n₀)ᗮ.norm_orthogonalProjectionOnto_apply_le _).trans (norm_dropRows_le h _)

/-- **Corollary 4.4 as printed is false.** Let the design have full rank at `n > p + d`, let
`e ≠ 0`, and let `δ₀` satisfy `e'δ₀ = 0` with `⟪(I - P_X) Z e, (I - P_X) Z δ₀⟫ ≠ 0` at time
`n + 1`. Then for every `(β, σ)` some `δ = v δ₀`, which satisfies the null, gives the printed
statistic a mean above one at time `n + 1` that is larger than its mean at time `n`. So it is not
a supermartingale for any filtration, and not an e-variable. -/
theorem printed_not_supermartingale {φ : ℝ} (hφ : 0 < φ) {x : ι → ℕ → ℝ} {Z : Fin d → ℕ → ℝ} {n : ℕ}
    (hli : LinearIndependent ℝ fun j => firstRows n (Sum.elim x Z j))
    (hn : Fintype.card ι + d < n) {e δ₀ : Fin d → ℝ} (he : e ≠ 0) (hδ₀ : δ₀ ⬝ᵥ e = 0)
    (hne : ⟪resid x (n + 1) (comb Z e), resid x (n + 1) (comb Z δ₀)⟫_ℝ ≠ 0) (b : ι → ℝ) {σ : ℝ}
    (hσ : 0 < σ) :
    ∃ v : ℝ, (v • δ₀) ⬝ᵥ e = 0 ∧
      1 < (lmLaw x (comb Z δ₀) b v σ)[printedBF φ x Z e (n + 1)] ∧
      (lmLaw x (comb Z δ₀) b v σ)[printedBF φ x Z e n] <
        (lmLaw x (comb Z δ₀) b v σ)[printedBF φ x Z e (n + 1)] ∧
      ∀ 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)),
        ¬ Supermartingale (fun k => printedBF φ x Z e (n + k)) 𝒢 (lmLaw x (comb Z δ₀) b v σ) := by
  have hli' : LinearIndependent ℝ fun j => firstRows (n + 1) (Sum.elim x Z j) :=
    LinearIndependent.of_comp (dropRows (Nat.le_succ n)) hli
  have hr := norm_pos_iff.2 (resid_comb_ne_zero hli he)
  have hmono := norm_resid_mono (Nat.le_succ n) x (comb Z e)
  have hν : (0 : ℝ) < (n : ℝ) - Fintype.card ι - d := by
    have : ((Fintype.card ι + d : ℕ) : ℝ) < n := by exact_mod_cast hn
    push_cast at this
    linarith
  have hm : 0 < ‖resid x n (comb Z e)‖ ^ 2 := by positivity
  have hlt : bfSup φ (‖resid x n (comb Z e)‖ ^ 2) ((n : ℝ) - Fintype.card ι - d) <
      bfSup φ (‖resid x (n + 1) (comb Z e)‖ ^ 2) (((n + 1 : ℕ) : ℝ) - Fintype.card ι - d) := by
    refine bfSup_lt hφ hm (by gcongr) hν ?_
    push_cast
    linarith
  have hlim := tendsto_integral_printedBF hφ hli' (hn.trans (Nat.lt_succ_self n)) hne b hσ
  obtain ⟨v, hv⟩ := (hlim.eventually (lt_mem_nhds hlt)).exists
  have hle : (lmLaw x (comb Z δ₀) b v σ)[printedBF φ x Z e n] ≤
      bfSup φ (‖resid x n (comb Z e)‖ ^ 2) ((n : ℝ) - Fintype.card ι - d) := by
    have hbd : ∀ y, ‖printedBF φ x Z e n y‖ ≤
        bfSup φ (‖resid x n (comb Z e)‖ ^ 2) ((n : ℝ) - Fintype.card ι - d) := fun y =>
      norm_bayesFactor_le hφ hm hν _
    have := norm_integral_le_of_norm_le_const (μ := lmLaw x (comb Z δ₀) b v σ)
      (Eventually.of_forall hbd)
    rw [probReal_univ, mul_one] at this
    exact (Real.le_norm_self _).trans this
  have h12 := hle.trans_lt hv
  refine ⟨v, by rw [smul_dotProduct, hδ₀, smul_zero], (one_lt_bfSup hφ hm hν).trans hv, h12,
    fun 𝒢 hs => ?_⟩
  have := hs.setIntegral_le (Nat.zero_le 1) (MeasurableSet.univ (α := ℕ → ℝ))
  rw [setIntegral_univ, setIntegral_univ] at this
  exact absurd this (not_le.2 h12)

/-! ### An instance -/

/-- The intercept. -/
def exX : Unit → ℕ → ℝ := fun _ _ => 1

/-- Two tested columns: `(1, -1, 0, 0, …)` and `(1, 0, -1, 0, …)`. -/
def exZ : Fin 2 → ℕ → ℝ :=
  ![fun i => if i = 0 then 1 else if i = 1 then -1 else 0,
    fun i => if i = 0 then 1 else if i = 2 then -1 else 0]

lemma exZ_li : LinearIndependent ℝ fun j => firstRows 4 (Sum.elim exX exZ j) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h : ∀ i : Fin 4,
      g (Sum.inl ()) + (g (Sum.inr 0) * exZ 0 i + g (Sum.inr 1) * exZ 1 i) = 0 := by
    intro i
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) hg
    simpa [Fintype.sum_sum_type, exX, Fin.sum_univ_two] using this
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp [exZ] at h1 h2 h3
  have h4 : g (Sum.inr 0) = 0 := by linarith
  have h5 : g (Sum.inr 1) = 0 := by linarith
  rintro (⟨⟩ | j)
  · exact h3
  · fin_cases j
    · exact h4
    · exact h5

lemma exZ_resid (a : Fin 2 → ℝ) : ((resid exX 5 (comb exZ a) : (nuisSpace exX 5)ᗮ) :
    EuclideanSpace ℝ (Fin 5)) = firstRows 5 (comb exZ a) := by
  refine Submodule.starProjection_eq_self_iff.2 ?_
  rw [nuisSpace, Submodule.mem_orthogonal]
  intro u hu
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hu
  rw [Fintype.sum_unique, real_inner_smul_left]
  simp [exX, exZ, comb, PiLp.inner_apply, Fin.sum_univ_succ]
  right
  ring

/-- **An explicit failure of Corollary 4.4.** With an intercept, the columns `(1, -1, 0, 0, …)` and
`(1, 0, -1, 0, …)`, the contrast `δ₁ = 0`, `β = 0`, and `σ = 1`, some `δ = (0, v)` gives the
printed statistic a mean above one at `n = 5`, larger than its mean at `n = 4`. -/
theorem printed_counterexample {φ : ℝ} (hφ : 0 < φ) :
    ∃ v : ℝ, 1 < (lmLaw exX (comb exZ ![0, 1]) 0 v 1)[printedBF φ exX exZ ![1, 0] 5] ∧
      (lmLaw exX (comb exZ ![0, 1]) 0 v 1)[printedBF φ exX exZ ![1, 0] 4] <
        (lmLaw exX (comb exZ ![0, 1]) 0 v 1)[printedBF φ exX exZ ![1, 0] 5] := by
  have hne :
      ⟪resid exX (4 + 1) (comb exZ ![1, 0]), resid exX (4 + 1) (comb exZ ![0, 1])⟫_ℝ ≠ 0 := by
    rw [Submodule.coe_inner, exZ_resid, exZ_resid]
    simp [exZ, comb, PiLp.inner_apply, Fin.sum_univ_succ]
  obtain ⟨v, -, h1, h2, -⟩ := printed_not_supermartingale hφ exZ_li (by simp)
    (e := ![1, 0]) (δ₀ := ![0, 1]) (fun h => by simpa using congrFun h 0) (by simp) hne 0 one_pos
  exact ⟨v, h1, h2⟩

end LindonHamTingley
end ExperimentLib
