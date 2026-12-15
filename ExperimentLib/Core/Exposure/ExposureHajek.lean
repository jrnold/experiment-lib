/-
M16c: the Hájek (ratio) estimator and the difference estimator under an exposure mapping.

Paper-independent exact facts behind Aronow & Samii (2017, arXiv:1305.6156) §7, in Causalean's
exposure-mapping framework (`htTotal`, `prop`, …). All results are finite-sample identities or
inequalities; the paper's linearized variance estimators and the regression estimator with
estimated coefficients are asymptotic and are not formalized.

* `htWeight` (`Ŵ(d) = ∑ᵢ 1(Dᵢ = d)/πᵢ(d)`), `E_htWeight` (`E Ŵ = N`, §7.2).
* `hajekMean` (eq. (15)), `hajekEffect`. `htTotal_eq_hajekMean_mul` (`ŷᵀ = μ̂_H · Ŵ` pointwise,
  also when no unit has exposure `d`); `hajekMean_bias` (the exact bias
  `E μ̂_H − μ = −Cov(μ̂_H, Ŵ/N)`); `abs_hajekMean_bias_le` (the Hartley–Ross bound of §7.2);
  `hajekEffect_bias`.
* `hajekMean_eq_div` (`μ̂_H` as a ratio of HT means) and `abs_hajekMean_le` (bounded by the
  outcomes), moved from `Papers/AronowSamii/AronowSamiiAsymptotic.lean`.
* `hajekMeanObs`, the Hájek mean of realized outcomes, with `hajekMean_eq_hajekMeanObs` and
  `hajekMeanObs_eq_of_prop_eq` (equal exposure probabilities cancel, leaving the plain mean over
  units with that exposure). The other Hájek notations in the library are bridged to these:
  `hajekY_eq_hajekMean` (UganderYin), `nmrHajek_eq_hajekMean` (WeinsteinNevo),
  `treatedMean_eq_hajekMeanObs` (Results/DiffInMeans) and `hajekPW_eq_hajekMeanObs`
  (ParkWager).
* `hajekMean_add_const` (location invariance) versus `htMean_add_const` (HT shifts by `c Ŵ/N`,
  not `c`); `hajekMean_wls` (the Hájek mean minimizes the `1/πᵢ`-weighted sum of squares, §7.2's
  "computed using weighted least squares").
* `diffTotal` (eq. (12)) with fixed predictions `g`: `diffTotal_eq_resid` (eq. (13)),
  `E_diffTotal` (unbiased), `Var_diffTotal` (the variance is the HT variance of the residuals
  `y − g`), `E_resid_varEst_ge` / `E_resid_effectVarEst_ge` (so the §5 estimators applied to the
  residuals are conservative for the difference estimator), `diffTotal_shift` (shifting `y`
  and `g` by `c` shifts the estimate by `N c`).
-/
module

public import ExperimentLib.Core.Exposure.ExposureMapping
public import Causalean.Experimentation.ExposureMappingInterference.Variance.Conservative
public import Causalean.Stat.FiniteDesign.MeasureBridge

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.ExposureMappingInterference

namespace ExperimentLib

variable {Ω : Type*} [Fintype Ω] {ι Θ Δ : Type*} [Fintype ι] [DecidableEq Δ]
  (D : FiniteDesign Ω) (y : ι → Δ → ℝ) (f : Ω → Θ → Δ) (θ : ι → Θ)

/-! ### The Hájek estimator -/

/-- The [HT estimator of the population size](goal) `Ŵ(d) = ∑ᵢ 1(Dᵢ = d)/πᵢ(d)`, the
denominator of the Hájek estimator, for [a design](hyp:D), [an exposure mapping](hyp:f), [unit
traits](hyp:θ) and [an exposure](hyp:d). -/
noncomputable def htWeight (d : Δ) (ω : Ω) : ℝ :=
  ∑ i, expoInd f θ i d ω / prop D f θ i d

/-- The [Hájek estimator](goal) `μ̂_H(d) = ŷᵀ(d)/Ŵ(d)` (A&S eq. (15)) for [a design](hyp:D),
[potential outcomes](hyp:y), [an exposure mapping](hyp:f), [unit traits](hyp:θ) and [an
exposure](hyp:d). When no unit has exposure `d` it is `0/0 = 0` (any value would do: every
identity below multiplies it by `Ŵ(d) = 0` there). -/
noncomputable def hajekMean (d : Δ) (ω : Ω) : ℝ :=
  htTotal D y f θ d ω / htWeight D f θ d ω

/-- The [Hájek contrast](goal) `μ̂_H(d_k) − μ̂_H(d_l)`. -/
noncomputable def hajekEffect (dk dl : Δ) (ω : Ω) : ℝ :=
  hajekMean D y f θ dk ω - hajekMean D y f θ dl ω

/-- `Ŵ(d)` is the HT total of the constant outcome `1`. -/
theorem htWeight_eq_htTotal_one (d : Δ) :
    htWeight D f θ d = htTotal D (fun _ _ => 1) f θ d := by
  funext ω; unfold htWeight htTotal Yobs; simp

/-- **`E Ŵ = N`** (§7.2): for [nonzero exposure probabilities](hyp:hpos), [the expected
weight total is the population size](goal). -/
theorem E_htWeight (d : Δ) (hpos : ∀ i, prop D f θ i d ≠ 0) :
    D.E (htWeight D f θ d) = Fintype.card ι := by
  rw [htWeight_eq_htTotal_one, E_htTotal D _ f θ d hpos]; simp

omit [Fintype ι] in
lemma weight_nonneg (i : ι) (d : Δ) (ω : Ω) :
    0 ≤ expoInd f θ i d ω / prop D f θ i d :=
  div_nonneg (FiniteDesign.ind_nonneg _ ω) (D.Pr_nonneg _)

/-- **The ratio identity.** For [positive exposure probabilities](hyp:hpos), [`ŷᵀ(d) = μ̂_H(d) ·
Ŵ(d)` at every assignment](goal), including those where no unit has exposure `d` (then both
sides are `0`). -/
theorem htTotal_eq_hajekMean_mul (d : Δ) (hpos : ∀ i, 0 < prop D f θ i d) (ω : Ω) :
    htTotal D y f θ d ω = hajekMean D y f θ d ω * htWeight D f θ d ω := by
  unfold hajekMean
  by_cases hW : htWeight D f θ d ω = 0
  · rw [hW, mul_zero, htTotal_eq]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => weight_nonneg D f θ i d ω).mp hW
    refine Finset.sum_eq_zero fun i hi => ?_
    have := hz i hi
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · rw [h]; ring
    · exact absurd h (hpos i).ne'
  · rw [div_mul_cancel₀ _ hW]

/-- **Exact bias of the Hájek estimator.** For [positive exposure probabilities](hyp:hpos) and
[a nonempty population](hyp:hN), [`E μ̂_H(d) − μ(d) = −Cov(μ̂_H(d), Ŵ(d)/N)`](goal). -/
theorem hajekMean_bias [Nonempty ι] (d : Δ) (hpos : ∀ i, 0 < prop D f θ i d) :
    D.E (hajekMean D y f θ d) - muTrue y d
      = -D.Cov (hajekMean D y f θ d) (fun ω => htWeight D f θ d ω / Fintype.card ι) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hne : ∀ i, prop D f θ i d ≠ 0 := fun i => (hpos i).ne'
  have hmu : muTrue y d = D.E (fun ω => hajekMean D y f θ d ω * (htWeight D f θ d ω
      / Fintype.card ι)) := by
    rw [muTrue, ← E_htTotal D y f θ d hne,
      D.E_congr (X := fun ω => hajekMean D y f θ d ω * (htWeight D f θ d ω / Fintype.card ι))
        (Y := fun ω => htTotal D y f θ d ω * (Fintype.card ι : ℝ)⁻¹) fun ω => by
          rw [htTotal_eq_hajekMean_mul D y f θ d hpos ω]; ring,
      D.E_mul_const, div_eq_mul_inv]
  have hW : D.E (fun ω => htWeight D f θ d ω / Fintype.card ι) = 1 := by
    simp only [div_eq_mul_inv]
    rw [D.E_mul_const, E_htWeight D f θ d hne, mul_inv_cancel₀ hN]
  rw [hmu, FiniteDesign.Cov_eq, hW]
  ring

/-- **The Hartley–Ross bound (§7.2).** For [positive exposure probabilities](hyp:hpos) and [a
nonempty population](hyp:hN), [`|E μ̂_H(d) − μ(d)| ≤ √(Var(Ŵ(d)/N) · Var(μ̂_H(d)))`](goal),
exactly as displayed in the paper. -/
theorem abs_hajekMean_bias_le [Nonempty ι] (d : Δ) (hpos : ∀ i, 0 < prop D f θ i d) :
    |D.E (hajekMean D y f θ d) - muTrue y d|
      ≤ Real.sqrt (D.Var (fun ω => htWeight D f θ d ω / Fintype.card ι)
          * D.Var (hajekMean D y f θ d)) := by
  rw [hajekMean_bias D y f θ d hpos, abs_neg,
    Real.sqrt_mul (show 0 ≤ D.Var _ from D.E_nonneg fun _ => sq_nonneg _), mul_comm]
  let : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  exact D.abs_Cov_le _ _

/-- **Bias of the Hájek contrast**: the difference of the two exposures' biases. -/
theorem hajekEffect_bias [Nonempty ι] (dk dl : Δ) (hk : ∀ i, 0 < prop D f θ i dk)
    (hl : ∀ i, 0 < prop D f θ i dl) :
    D.E (hajekEffect D y f θ dk dl) - tauTrue y dk dl
      = -D.Cov (hajekMean D y f θ dk) (fun ω => htWeight D f θ dk ω / Fintype.card ι)
        + D.Cov (hajekMean D y f θ dl) (fun ω => htWeight D f θ dl ω / Fintype.card ι) := by
  have := hajekMean_bias D y f θ dk hk
  have := hajekMean_bias D y f θ dl hl
  unfold hajekEffect tauTrue
  rw [D.E_sub]
  linarith

/-- **Location invariance of the Hájek estimator.** Adding [a constant `c`](hyp:c) to every
potential outcome adds `c` to [the Hájek estimate](goal) at any assignment where [some unit has
exposure `d`](hyp:hW). -/
theorem hajekMean_add_const (d : Δ) (c : ℝ) (ω : Ω) (hW : htWeight D f θ d ω ≠ 0) :
    hajekMean D (fun i e => y i e + c) f θ d ω = hajekMean D y f θ d ω + c := by
  unfold hajekMean
  rw [eq_comm, div_add' _ _ _ hW]
  congr 1
  unfold htTotal htWeight Yobs
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The HT mean is not location invariant.** Adding [a constant `c`](hyp:c) to every potential
outcome adds [`c Ŵ(d)/N`](goal) to `μ̂_HT(d)`, which is `c` only when `Ŵ(d) = N`. -/
theorem htMean_add_const (d : Δ) (c : ℝ) (ω : Ω) :
    htMean D (fun i e => y i e + c) f θ d ω
      = htMean D y f θ d ω + c * htWeight D f θ d ω / Fintype.card ι := by
  unfold htMean htTotal htWeight Yobs
  rw [← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The Hájek estimator is weighted least squares** (§7.2). At an assignment where [some unit
has exposure `d`](hyp:hW), [`μ̂_H(d)` minimizes `m ↦ ∑ᵢ 1(Dᵢ = d)(Yᵢ − m)²/πᵢ(d)`](goal): the
sum at `m` exceeds the minimum by `(μ̂_H − m)² Ŵ(d)`. -/
theorem hajekMean_wls (d : Δ) (ω : Ω) (hW : htWeight D f θ d ω ≠ 0) (m : ℝ) :
    ∑ i, expoInd f θ i d ω / prop D f θ i d * (Yobs y f θ i ω - m) ^ 2
      = ∑ i, expoInd f θ i d ω / prop D f θ i d * (Yobs y f θ i ω - hajekMean D y f θ d ω) ^ 2
        + (hajekMean D y f θ d ω - m) ^ 2 * htWeight D f θ d ω := by
  set h := hajekMean D y f θ d ω
  set w := fun i => expoInd f θ i d ω / prop D f θ i d
  have hT : ∑ i, w i * Yobs y f θ i ω = h * htWeight D f θ d ω := by
    simp only [h, hajekMean, div_mul_cancel₀ _ hW]
    unfold htTotal
    exact Finset.sum_congr rfl fun i _ => by simp only [w]; ring
  have hWdef : htWeight D f θ d ω = ∑ i, w i := rfl
  have expand : ∀ c : ℝ, ∑ i, w i * (Yobs y f θ i ω - c) ^ 2
      = ∑ i, w i * Yobs y f θ i ω ^ 2 - 2 * c * ∑ i, w i * Yobs y f θ i ω
        + c ^ 2 * ∑ i, w i := by
    intro c
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  show ∑ i, w i * (Yobs y f θ i ω - m) ^ 2 = ∑ i, w i * (Yobs y f θ i ω - h) ^ 2
    + (h - m) ^ 2 * htWeight D f θ d ω
  rw [expand, expand, hT, hWdef]
  ring

/-- Hence [`μ̂_H(d)` attains the minimum](goal) of the weighted sum of squares. -/
theorem hajekMean_wls_le (d : Δ) (ω : Ω) (hW : htWeight D f θ d ω ≠ 0) (m : ℝ) :
    ∑ i, expoInd f θ i d ω / prop D f θ i d * (Yobs y f θ i ω - hajekMean D y f θ d ω) ^ 2
      ≤ ∑ i, expoInd f θ i d ω / prop D f θ i d * (Yobs y f θ i ω - m) ^ 2 := by
  rw [hajekMean_wls D y f θ d ω hW m]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun i _ => weight_nonneg D f θ i d ω))

/-! ### The difference estimator (§7.1) -/

/-- The [difference estimator](goal) of the exposure-`d` total (A&S eq. (12)),
`ŷᵀ_G(d) = ∑ᵢ 1(Dᵢ = d) Yᵢ/πᵢ(d) − ∑ᵢ 1(Dᵢ = d) gᵢ(d)/πᵢ(d) + ∑ᵢ gᵢ(d)`, for [fixed
predictions](hyp:g) `gᵢ(d) = g(xᵢ, ξᵢ(d))`. -/
noncomputable def diffTotal (g : ι → Δ → ℝ) (d : Δ) (ω : Ω) : ℝ :=
  htTotal D y f θ d ω - htTotal D g f θ d ω + ∑ i, g i d

/-- **A&S eq. (13).** The difference estimator is [the HT total of the residuals `εᵢ = yᵢ − gᵢ` plus
the prediction total](goal). -/
theorem diffTotal_eq_resid (g : ι → Δ → ℝ) (d : Δ) :
    diffTotal D y f θ g d
      = fun ω => htTotal D (fun i e => y i e - g i e) f θ d ω + ∑ i, g i d := by
  funext ω
  unfold diffTotal htTotal Yobs
  rw [← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Unbiasedness (§7.1).** For [fixed predictions](hyp:g) and [nonzero exposure
probabilities](hyp:hpos), [`E ŷᵀ_G(d) = yᵀ(d)`](goal). -/
theorem E_diffTotal (g : ι → Δ → ℝ) (d : Δ) (hpos : ∀ i, prop D f θ i d ≠ 0) :
    D.E (diffTotal D y f θ g d) = ∑ i, y i d := by
  rw [diffTotal_eq_resid, D.E_add, E_htTotal D _ f θ d hpos, D.E_const,
    Finset.sum_sub_distrib]
  ring

/-- **Variance (§7.1).** [The variance of the difference estimator is the HT variance of the
residuals](goal) `yᵢ − gᵢ`: "variance estimation proceeds as in Section 5, using `εᵢ(d_k)` in
place of `yᵢ(d_k)`". -/
theorem Var_diffTotal (g : ι → Δ → ℝ) (d : Δ) :
    D.Var (diffTotal D y f θ g d) = D.Var (htTotal D (fun i e => y i e - g i e) f θ d) := by
  rw [diffTotal_eq_resid]
  unfold FiniteDesign.Var
  rw [D.E_add, D.E_const]
  exact D.E_congr fun ω => by ring

/-- **The §5 estimator on residuals is conservative for the difference estimator.** For [fixed
predictions](hyp:g) and [nonzero exposure probabilities](hyp:hpos), [`E[V̂(ε) + Â₂(ε)] ≥
Var ŷᵀ_G(d)`](goal), where `V̂(ε)`, `Â₂(ε)` are computed from the observed residuals
`Yᵢ − gᵢ(Dᵢ)`. -/
theorem E_resid_varEst_ge [DecidableEq ι] (g : ι → Δ → ℝ) (d : Δ)
    (hpos : ∀ i, prop D f θ i d ≠ 0) :
    D.Var (diffTotal D y f θ g d)
      ≤ D.E (fun z => htVarEst D (fun i e => y i e - g i e) f θ d z
          + htA2 D (fun i e => y i e - g i e) f θ d z) := by
  rw [Var_diffTotal]
  exact E_htVarEst_add_htA2_ge D _ f θ d hpos

/-- The [difference-estimator contrast](goal) `(ŷᵀ_G(d_k) − ŷᵀ_G(d_l))/N`. -/
noncomputable def diffEffect (g : ι → Δ → ℝ) (dk dl : Δ) (ω : Ω) : ℝ :=
  (diffTotal D y f θ g dk ω - diffTotal D y f θ g dl ω) / Fintype.card ι

/-- The difference-estimator contrast is unbiased for `τ(d_k, d_l)`. -/
theorem E_diffEffect (g : ι → Δ → ℝ) (dk dl : Δ) (hk : ∀ i, prop D f θ i dk ≠ 0)
    (hl : ∀ i, prop D f θ i dl ≠ 0) :
    D.E (diffEffect D y f θ g dk dl) = tauTrue y dk dl := by
  unfold diffEffect tauTrue muTrue
  simp only [div_eq_mul_inv]
  rw [D.E_mul_const, D.E_sub, E_diffTotal D y f θ g dk hk, E_diffTotal D y f θ g dl hl]
  ring

/-- **The effect-variance estimator (eq. (11)) on residuals is conservative** for [the
difference-estimator contrast](goal), for [distinct exposures](hyp:hne) with [nonzero exposure
probabilities](hyp:hk,hl). -/
theorem E_resid_effectVarEst_ge [DecidableEq ι] (g : ι → Δ → ℝ) (dk dl : Δ) (hne : dk ≠ dl)
    (hk : ∀ i, prop D f θ i dk ≠ 0) (hl : ∀ i, prop D f θ i dl ≠ 0) :
    D.Var (diffEffect D y f θ g dk dl)
      ≤ D.E (htEffectVarEstA D (fun i e => y i e - g i e) f θ dk dl) := by
  have : D.Var (diffEffect D y f θ g dk dl)
      = D.Var (htEffect D (fun i e => y i e - g i e) f θ dk dl) := by
    unfold FiniteDesign.Var
    have hsh : ∀ ω, diffEffect D y f θ g dk dl ω
        = htEffect D (fun i e => y i e - g i e) f θ dk dl ω
          + (∑ i, g i dk - ∑ i, g i dl) / Fintype.card ι := fun ω => by
      unfold diffEffect htEffect htMean
      rw [diffTotal_eq_resid, diffTotal_eq_resid]
      ring
    rw [D.E_congr hsh, D.E_add, D.E_const]
    exact D.E_congr fun ω => by rw [hsh]; ring
  rw [this]
  exact E_htEffectVarEstA_ge D _ f θ dk dl hne hk hl

/-- **Location invariance of the difference estimator.** Shifting [the outcomes and the
predictions by the same constant `c`](hyp:c) shifts [`ŷᵀ_G(d)` by `N c`](goal). -/
theorem diffTotal_shift (g : ι → Δ → ℝ) (d : Δ) (c : ℝ) (ω : Ω) :
    diffTotal D (fun i e => y i e + c) f θ (fun i e => g i e + c) d ω
      = diffTotal D y f θ g d ω + Fintype.card ι * c := by
  rw [diffTotal_eq_resid, diffTotal_eq_resid]
  simp only [add_sub_add_right_eq_sub, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-! ### Two identities for the Hájek mean -/

/-- **The Hájek estimator is a ratio of HT means.** For [a design and exposure model](hyp:D,y,f,θ)
and [an exposure](hyp:d), [`μ̂_H(d) = (ŷᵀ(d)/N)/(Ŵ(d)/N)` at every assignment](goal), with `Ŵ/N`
the HT mean of the constant outcome `1`. -/
lemma hajekMean_eq_div (D : FiniteDesign Ω) (y : ι → Δ → ℝ) (f : Ω → Θ → Δ) (θ : ι → Θ)
    (d : Δ) (z : Ω) :
    hajekMean D y f θ d z = htMean D y f θ d z / htMean D (fun _ _ => (1 : ℝ)) f θ d z := by
  unfold hajekMean htMean
  rw [htWeight_eq_htTotal_one]
  rcases eq_or_ne (Fintype.card ι : ℝ) 0 with h | h
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by exact_mod_cast h)
    simp [htTotal]
  · rw [div_div_div_cancel_right₀ h]

/-- **The Hájek estimator is bounded by the outcomes.** For [outcomes bounded by `c`](hyp:c,hc,hy)
at [exposure `d`](hyp:d), [`|μ̂_H(d)| ≤ c` at every assignment](goal): it is a weighted average
with nonnegative weights `1(Dᵢ = d)/πᵢ(d)` (and `0` when no unit has exposure `d`). -/
lemma abs_hajekMean_le (D : FiniteDesign Ω) (y : ι → Δ → ℝ) (f : Ω → Θ → Δ) (θ : ι → Θ)
    (d : Δ) {c : ℝ} (hc : 0 ≤ c) (hy : ∀ i, |y i d| ≤ c) (z : Ω) :
    |hajekMean D y f θ d z| ≤ c := by
  unfold hajekMean
  have hW : 0 ≤ htWeight D f θ d z := Finset.sum_nonneg fun i _ => weight_nonneg D f θ i d z
  have hT : |htTotal D y f θ d z| ≤ c * htWeight D f θ d z := by
    rw [htTotal_eq]
    unfold htWeight
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hw := weight_nonneg D f θ i d z
    calc |expoInd f θ i d z * y i d / prop D f θ i d|
        = expoInd f θ i d z / prop D f θ i d * |y i d| := by
          rw [mul_div_right_comm, abs_mul, abs_of_nonneg hw]
      _ ≤ expoInd f θ i d z / prop D f θ i d * c := mul_le_mul_of_nonneg_left (hy i) hw
      _ = c * (expoInd f θ i d z / prop D f θ i d) := mul_comm _ _
  rcases eq_or_lt_of_le hW with h0 | hp
  · rw [← h0, div_zero, abs_zero]; exact hc
  · rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]; exact hT

/-! ### The Hájek mean of observed outcomes -/

/-- The [Hájek mean of observed outcomes](goal) `ŷᵀ(d)/Ŵ(d)`, with the HT total taken over
[realized outcomes](hyp:yr) (which may depend on the whole assignment), for [a design](hyp:D),
[an exposure mapping](hyp:f), [unit traits](hyp:θ) and [an exposure](hyp:d). -/
noncomputable def hajekMeanObs (yr : ι → Ω → ℝ) (d : Δ) (ω : Ω) : ℝ :=
  htTotalObs D f θ yr d ω / htWeight D f θ d ω

/-- [The Hájek mean is the Hájek mean of the observed outcomes](goal) `Yobs`. -/
theorem hajekMean_eq_hajekMeanObs (d : Δ) :
    hajekMean D y f θ d = hajekMeanObs D f θ (fun i ω => Yobs y f θ i ω) d := rfl

/-- **Equal exposure probabilities cancel.** If [every unit has exposure `d` with the same
nonzero probability `π`](hyp:hπ,hprop), [the Hájek mean is the plain mean of the realized
outcomes over the units with exposure `d`](goal) (`0` when there are none). -/
theorem hajekMeanObs_eq_of_prop_eq (yr : ι → Ω → ℝ) (d : Δ) {π : ℝ} (hπ : π ≠ 0)
    (hprop : ∀ i, prop D f θ i d = π) (ω : Ω) :
    hajekMeanObs D f θ yr d ω =
      (∑ i, expoInd f θ i d ω * yr i ω) / ∑ i, expoInd f θ i d ω := by
  unfold hajekMeanObs htTotalObs htWeight
  simp only [hprop, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ hπ]

end ExperimentLib
