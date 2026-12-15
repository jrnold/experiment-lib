/-
The Delta method for a ratio of sample means, Deng, Knoblich & Lu (arXiv:1803.06336v4),
Sections 2.2 and 3.2, proved from Mathlib's central limit theorem, strong law and Slutsky theorem.

Setting: pairs `(Xₖ, Yₖ)` iid across `k` (the paper's control and treatment observations, with any
covariance `σxy` between the two; independent groups are the case `σxy = 0`; or, in Section 3,
cluster sizes `Nᵢ` and cluster sums `Sᵢ`).

* `ratio_ae_tendsto`: `Ȳₙ/X̄ₙ → μy/μx` almost surely.
* `ratio_clt`: `√n (Ȳₙ/X̄ₙ − μy/μx) → N(0, (σy² − 2R σxy + R² σx²)/μx²)` in distribution
  (eqs. (3)–(4)).
* `pct_change_clt`: the same limit for the percent change `(Ȳₙ − X̄ₙ)/X̄ₙ` (eq. (4)).
* `cluster_clt`: eq. (6), the unit-of-analysis argument: a page-level mean over user-randomized
  data is a ratio `S̄/N̄` of user-level means, so `√K (Ȳ − μS/μN)` has the Delta-method limit.

The proof avoids a multivariate Taylor expansion: `ȳ/x̄ − R = (μx/x̄) W(x̄, ȳ)` exactly
(`ratio_sub_eq`), `√n W̄ₙ` obeys the CLT, and `μx/X̄ₙ → 1` almost surely.
-/
module

public import ExperimentLib.Papers.DengKnoblichLu.Variance
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

open scoped Topology
open MeasureTheory ProbabilityTheory Finset Filter

namespace ExperimentLib
namespace DengKnoblichLu

/-- The sample mean `X̄ₙ = n⁻¹ ∑_{k<n} Xₖ`. -/
noncomputable def smean {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ range n, X k ω) / n

/-- `(√n)⁻¹ (S − n m) = √n (S/n − m)`. -/
lemma inv_sqrt_mul_sub' (n : ℕ) (S m : ℝ) :
    (Real.sqrt n)⁻¹ * (S - n * m) = Real.sqrt n * (S / n - m) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · simp [h0]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set r := Real.sqrt n
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  have hnr : (n : ℝ) = r * r := (Real.mul_self_sqrt hn'.le).symm
  rw [hnr]
  field_simp

section Helper

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}

/-- If `Tₙ ⇒ Z` and, almost surely, `Sₙ = Tₙ` for all large `n`, then `Sₙ ⇒ Z`. -/
lemma tendstoInDistribution_of_ae_eventually_eq {S T : ℕ → Ω → ℝ}
    (hT : TendstoInDistribution T atTop Z (fun _ => P) P')
    (hS : ∀ n, AEStronglyMeasurable (S n) P) (hT' : ∀ n, AEStronglyMeasurable (T n) P)
    (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, S n ω = T n ω) :
    TendstoInDistribution S atTop Z (fun _ => P) P' := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub (X := T) S Z hT ?_
    (fun n => (hS n).aemeasurable)
  refine tendstoInMeasure_of_tendsto_ae (fun n => (hS n).sub (hT' n)) ?_
  filter_upwards [h] with ω hω
  refine tendsto_const_nhds.congr' (hω.mono fun n hn => ?_)
  simp [hn]

end Helper

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : ℕ → Ω → ℝ} (hXm : ∀ k, Measurable (X k)) (hYm : ∀ k, Measurable (Y k))
  (hX0 : MemLp (X 0) 2 P) (hY0 : MemLp (Y 0) 2 P)
  (hindep : iIndepFun (fun k ω => (X k ω, Y k ω)) P)
  (hident : ∀ k, IdentDistrib (fun ω => (X k ω, Y k ω)) (fun ω => (X 0 ω, Y 0 ω)) P P)

include hX0 hindep hident in
/-- The strong law for the denominator: `X̄ₙ → μx` almost surely. -/
lemma smean_X_ae_tendsto :
    ∀ᵐ ω ∂P, Tendsto (fun n => smean X n ω) atTop (𝓝 (∫ ω, X 0 ω ∂P)) := by
  have hind : iIndepFun X P := hindep.comp (fun _ p => p.1) (fun _ => measurable_fst)
  exact strong_law_ae_real X (hX0.integrable one_le_two) (fun i j hij => hind.indepFun hij)
    (fun k => (hident k).comp measurable_fst)

include hY0 hindep hident in
/-- The strong law for the numerator: `Ȳₙ → μy` almost surely. -/
lemma smean_Y_ae_tendsto :
    ∀ᵐ ω ∂P, Tendsto (fun n => smean Y n ω) atTop (𝓝 (∫ ω, Y 0 ω ∂P)) := by
  have hind : iIndepFun Y P := hindep.comp (fun _ p => p.2) (fun _ => measurable_snd)
  exact strong_law_ae_real Y (hY0.integrable one_le_two) (fun i j hij => hind.indepFun hij)
    (fun k => (hident k).comp measurable_snd)

include hX0 hY0 hindep hident in
/-- **Consistency of the ratio metric**: `Ȳₙ/X̄ₙ → μy/μx` almost surely when `μx ≠ 0`. -/
theorem ratio_ae_tendsto (hμ : ∫ ω, X 0 ω ∂P ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => smean Y n ω / smean X n ω) atTop
      (𝓝 ((∫ ω, Y 0 ω ∂P) / ∫ ω, X 0 ω ∂P)) := by
  filter_upwards [smean_X_ae_tendsto hX0 hindep hident, smean_Y_ae_tendsto hY0 hindep hident]
    with ω hx hy
  exact hy.div hx hμ

include hXm hYm hX0 hY0 hindep hident in
/-- **The Delta method for a ratio metric** (eqs. (3)–(4)): for iid pairs with
`μx = E X₀ ≠ 0`, `√n (Ȳₙ/X̄ₙ − μy/μx)` converges in distribution to `N(0, σ²_W)` with
`σ²_W = (σy² − 2R σxy + R² σx²)/μx²` and `R = μy/μx`. -/
theorem ratio_clt {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hμ : ∫ ω, X 0 ω ∂P ≠ 0)
    (hZ : HasLaw Z (gaussianReal 0 ((Var[Y 0; P]
      - 2 * ((∫ ω, Y 0 ω ∂P) / ∫ ω, X 0 ω ∂P) * cov[X 0, Y 0; P]
      + ((∫ ω, Y 0 ω ∂P) / ∫ ω, X 0 ω ∂P) ^ 2 * Var[X 0; P]) /
        (∫ ω, X 0 ω ∂P) ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (smean Y n ω / smean X n ω -
        (∫ ω, Y 0 ω ∂P) / ∫ ω, X 0 ω ∂P)) atTop Z (fun _ => P) P' := by
  set μx := ∫ ω, X 0 ω ∂P with hμx
  set μy := ∫ ω, Y 0 ω ∂P with hμy
  -- the linearized ratios `Wₖ`
  set W : ℕ → Ω → ℝ := fun k ω => ratioW μx μy (X k ω) (Y k ω) with hWdef
  have hg : Measurable (fun p : ℝ × ℝ => ratioW μx μy p.1 p.2) := by unfold ratioW; fun_prop
  have hindW : iIndepFun W P := hindep.comp (fun _ p => ratioW μx μy p.1 p.2) (fun _ => hg)
  have hidW : ∀ k, IdentDistrib (W k) (W 0) P P := fun k => (hident k).comp hg
  have hW0 : MemLp (W 0) 2 P := by
    have : W 0 = (fun ω => μx⁻¹ * Y 0 ω) - (fun ω => μy / μx / μx * X 0 ω) := by
      funext ω; simp only [hWdef, Pi.sub_apply]; exact ratioW_eq_lin _ _ _ _ hμ
    rw [this]; exact (hY0.const_mul _).sub (hX0.const_mul _)
  have hEW : ∫ ω, W 0 ω ∂P = 0 :=
    integral_ratioW_eq_zero (hX0.integrable one_le_two) (hY0.integrable one_le_two) hμ
  have hVarW : Var[W 0; P] = (Var[Y 0; P] - 2 * (μy / μx) * cov[X 0, Y 0; P]
      + (μy / μx) ^ 2 * Var[X 0; P]) / μx ^ 2 := variance_ratioW hX0 hY0 μx μy hμ
  rw [← hVarW] at hZ
  -- CLT for `Tₙ = (√n)⁻¹ ∑ Wₖ`
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := W) hZ hW0 hindW hidW
  simp only [hEW, mul_zero, sub_zero] at hclt
  -- `Vₙ = μx/X̄ₙ → 1` almost surely
  set V : ℕ → Ω → ℝ := fun n ω => μx / smean X n ω with hVdef
  have hsmeanX : ∀ n, Measurable (smean X n) := by
    intro n; unfold smean
    exact (Finset.measurable_fun_sum _ fun k _ => hXm k).div_const _
  have hsmeanY : ∀ n, Measurable (smean Y n) := by
    intro n; unfold smean
    exact (Finset.measurable_fun_sum _ fun k _ => hYm k).div_const _
  have hVm : ∀ n, Measurable (V n) := fun n => (hsmeanX n).const_div _
  have hXae := smean_X_ae_tendsto hX0 hindep hident
  have hV : TendstoInMeasure P V atTop (fun _ => (1 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => (hVm n).aestronglyMeasurable) ?_
    filter_upwards [hXae] with ω hω
    have h2 : Tendsto (fun n => μx / smean X n ω) atTop (𝓝 (μx / μx)) :=
      tendsto_const_nhds.div hω hμ
    rw [div_self hμ] at h2
    exact h2
  -- Slutsky: `Vₙ Tₙ ⇒ Z`
  have hS := hclt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.2 * p.1) (by fun_prop) hV (fun n => (hVm n).aemeasurable)
  simp only [one_mul] at hS
  -- the ratio statistic agrees with `Vₙ Tₙ` once `X̄ₙ ≠ 0`
  have hWm : ∀ k, Measurable (W k) := fun k => hg.comp ((hXm k).prodMk (hYm k))
  refine tendstoInDistribution_of_ae_eventually_eq hS
    (fun n => (((hsmeanY n).div (hsmeanX n)).sub_const _).const_mul _ |>.aestronglyMeasurable)
    (fun n => ((hVm n).mul ((Finset.measurable_fun_sum _ fun k _ => hWm k).const_mul _))
      |>.aestronglyMeasurable) ?_
  filter_upwards [hXae] with ω hω
  have hne : ∀ᶠ n in atTop, smean X n ω ≠ 0 := hω.eventually_ne hμ
  filter_upwards [hne] with n hn
  rw [ratio_sub_eq μx μy _ _ hμ hn]
  have hmean := ratioW_mean μx μy (range n) (fun k => X k ω) (fun k => Y k ω)
  simp only [card_range] at hmean
  simp only [smean, hVdef, hWdef]
  rw [hmean]
  have := inv_sqrt_mul_sub' n (∑ k ∈ range n, ratioW μx μy (X k ω) (Y k ω)) 0
  simp only [mul_zero, sub_zero] at this
  rw [this]
  ring

include hXm hYm hX0 hY0 hindep hident in
/-- **The Delta method for a percent change** (eq. (4)): `√n ((Ȳₙ − X̄ₙ)/X̄ₙ − Δ%)` has the same
normal limit as the ratio, where `Δ% = (μy − μx)/μx`. -/
theorem pct_change_clt {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hμ : ∫ ω, X 0 ω ∂P ≠ 0)
    (hZ : HasLaw Z (gaussianReal 0 ((Var[Y 0; P]
      - 2 * ((∫ ω, Y 0 ω ∂P) / ∫ ω, X 0 ω ∂P) * cov[X 0, Y 0; P]
      + ((∫ ω, Y 0 ω ∂P) / ∫ ω, X 0 ω ∂P) ^ 2 * Var[X 0; P]) /
        (∫ ω, X 0 ω ∂P) ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * ((smean Y n ω - smean X n ω) / smean X n ω -
        ((∫ ω, Y 0 ω ∂P) - ∫ ω, X 0 ω ∂P) / ∫ ω, X 0 ω ∂P)) atTop Z (fun _ => P) P' := by
  have hsmeanX : ∀ n, Measurable (smean X n) := by
    intro n; unfold smean
    exact (Finset.measurable_fun_sum _ fun k _ => hXm k).div_const _
  have hsmeanY : ∀ n, Measurable (smean Y n) := by
    intro n; unfold smean
    exact (Finset.measurable_fun_sum _ fun k _ => hYm k).div_const _
  refine tendstoInDistribution_of_ae_eventually_eq
    (ratio_clt hXm hYm hX0 hY0 hindep hident hμ hZ)
    (fun n => ((((hsmeanY n).sub (hsmeanX n)).div (hsmeanX n)).sub_const _).const_mul _
      |>.aestronglyMeasurable)
    (fun n => (((hsmeanY n).div (hsmeanX n)).sub_const _).const_mul _ |>.aestronglyMeasurable) ?_
  filter_upwards [smean_X_ae_tendsto hX0 hindep hident] with ω hω
  filter_upwards [hω.eventually_ne hμ] with n hn
  rw [pct_change_sub _ _ _ _ hμ hn]

include hXm hYm hX0 hY0 hindep hident in
/-- **Eq. (6), the unit-of-analysis argument.** With iid clusters, cluster sizes `Nᵢ = X i` and
cluster sums `Sᵢ = Y i`, the analysis-unit mean `Ȳ = ∑ Sᵢ/∑ Nᵢ = S̄/N̄` satisfies
`√K (Ȳ − μS/μN) ⇒ N(0, (σS² − 2(μS/μN) σSN + (μS/μN)² σN²)/μN²)`, the variance of eq. (6). This
is `ratio_clt` with the cluster, not the analysis unit, as the iid unit. -/
theorem cluster_clt {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hμ : ∫ ω, X 0 ω ∂P ≠ 0)
    (hZ : HasLaw Z (gaussianReal 0 ((Var[Y 0; P]
      - 2 * ((∫ ω, Y 0 ω ∂P) / ∫ ω, X 0 ω ∂P) * cov[X 0, Y 0; P]
      + ((∫ ω, Y 0 ω ∂P) / ∫ ω, X 0 ω ∂P) ^ 2 * Var[X 0; P]) /
        (∫ ω, X 0 ω ∂P) ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun (K : ℕ) ω => Real.sqrt K * ((∑ i ∈ range K, Y i ω) / (∑ i ∈ range K, X i ω) -
        (∫ ω, Y 0 ω ∂P) / ∫ ω, X 0 ω ∂P)) atTop Z (fun _ => P) P' := by
  have h := ratio_clt hXm hYm hX0 hY0 hindep hident hμ hZ
  convert h using 3 with K ω
  unfold smean
  rcases Nat.eq_zero_or_pos K with h0 | hK
  · simp [h0]
  · have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    rw [div_div_div_cancel_right₀ this]

end DengKnoblichLu
end ExperimentLib
