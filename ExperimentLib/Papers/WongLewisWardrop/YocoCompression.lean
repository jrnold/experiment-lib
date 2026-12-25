/-
Wong, Forsell, Lewis, Mao & Wardrop, "You Only Compress Once: Optimal Data Compression for
Estimating Linear Models" (arXiv:2102.11297v3), Sections 3–5 and 7: OLS, its homoskedastic and
EHW covariances, weighted least squares and logistic regression from conditionally sufficient
statistics.

The setting is `n` observations `ι` with features `M : Matrix ι κ ℝ` and outcomes `y : ι → ℝ`.
A compression is a map `grp : ι → γ` to groups and a compressed feature matrix `Mt : Matrix γ κ ℝ`
with `M i = Mt (grp i)` (`IsCompression`): observations in one group share their feature vector.
The paper groups by distinct feature vectors; nothing here needs the groups to be distinct, so
any coarser grouping that keeps features constant within groups also works. Per-group sums are
`gsum grp a g = ∑_{grp i = g} a i`, so `gsum grp 1`, `gsum grp y` and `gsum grp (y²)` are the
paper's `ñ`, `ỹ'` and `ỹ''`.

* `sum_mul_comp`: `∑ᵢ aᵢ φ(grp i) = ∑_g gsum a g · φ g`, the one fact behind every identity here.
* `gram_compress`: `Mᵀ diag(a) M = M̃ᵀ diag(ã) M̃` for any per-observation weights `a`; with
  `a = 1` this is the bread `MᵀM = M̃ᵀ diag(ñ) M̃` (§5).
* `normalEq_iff_wNormalEq` (§4, Eq. (1)): `β` solves the full normal equations iff it solves the
  weighted normal equations of the regression of group means `ỹ'/ñ` on `M̃` with weights `ñ`;
  `olsCoef_eq_wlsCoef`: the coefficient formulas agree, with no invertibility hypothesis.
* `rss_compress`, `wss_compress` (§5.1, §7.2): `RSS = ∑_g (ŷ_g² ñ_g − 2ŷ_g ỹ'_g + ỹ''_g)` for any
  `β`, and the weighted version; `card_eq_sum_count`, `covHomo_compress`.
* `meatEHW_compress`, `covEHW_compress` (§5.2): `Mᵀ diag(e²) M = M̃ᵀ diag(RSS_g) M̃`;
  `meatEHWw_compress` (§7.2) with weights, using `w²`-weighted statistics. `meatEHW_replicate`:
  with frequency weights the meat is `Mᵀ diag(w e²) M`, with `w` and not `w²`;
  `freq_weight_counterexample`: two records with weight `2` each.
* `wGram_compress`, `wlsCoef_compress` (§7.2): WLS with observation weights from `w̃`, `ỹ'(w)`.
* `logLikelihood_compress`, `logitInfo_compress` (§7.3): the logistic log-likelihood and Fisher
  information from `(ỹ', ñ)`. `logit_printed_counterexample`: the printed covariance
  `M̃ᵀ W M̃` is the information, not its inverse.
-/
module

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

open scoped BigOperators
open Finset Matrix

namespace ExperimentLib
namespace WongLewisWardrop

noncomputable section

set_option linter.unusedSectionVars false

variable {ι γ κ : Type*} [Fintype ι] [Fintype γ] [Fintype κ] [DecidableEq ι] [DecidableEq γ]
  [DecidableEq κ]

/-! ### Compression and per-group sums -/

/-- Features are constant within groups: row `i` of `M` is row `grp i` of `Mt`. -/
def IsCompression (M : Matrix ι κ ℝ) (grp : ι → γ) (Mt : Matrix γ κ ℝ) : Prop :=
  ∀ i, M i = Mt (grp i)

/-- The per-group sum `∑_{i : grp i = g} a i`. With `a = 1`, `y`, `y²` these are the paper's
conditionally sufficient statistics `ñ_g`, `ỹ'_g`, `ỹ''_g`. -/
def gsum (grp : ι → γ) (a : ι → ℝ) (g : γ) : ℝ :=
  ∑ i with grp i = g, a i

/-- Group counts `ñ`. -/
def gcount (grp : ι → γ) : γ → ℝ := gsum grp fun _ => 1

/-- Summing a function of the group, weighted by `a`, is a sum over groups weighted by the
per-group sums of `a`. -/
theorem sum_mul_comp (grp : ι → γ) (a : ι → ℝ) (φ : γ → ℝ) :
    ∑ i, a i * φ (grp i) = ∑ g, gsum grp a g * φ g := by
  rw [← Finset.sum_fiberwise Finset.univ grp (fun i => a i * φ (grp i))]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [gsum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

/-- An empty group has all its per-group sums zero. -/
theorem gsum_eq_zero_of_gcount (grp : ι → γ) (a : ι → ℝ) {g : γ} (h : gcount grp g = 0) :
    gsum grp a g = 0 := by
  have h' : ∑ i with grp i = g, (1 : ℝ) = 0 := h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le_one)).1 h'
  exact Finset.sum_eq_zero fun i hi => absurd (hz i hi) one_ne_zero

/-- `ñ_g · (ỹ'_g / ñ_g) = ỹ'_g`, also for empty groups (where both sides are `0`). -/
theorem gcount_mul_mean (grp : ι → γ) (a : ι → ℝ) (g : γ) :
    gcount grp g * (gsum grp a g / gcount grp g) = gsum grp a g := by
  by_cases h : gcount grp g = 0
  · simp [h, gsum_eq_zero_of_gcount grp a h]
  · field_simp

/-- The sample size is the total of the group counts: `n = ∑_g ñ_g`. -/
theorem card_eq_sum_count (grp : ι → γ) :
    (Fintype.card ι : ℝ) = ∑ g, gcount grp g := by
  have := sum_mul_comp grp (fun _ => 1) (fun _ => 1)
  simp only [mul_one] at this
  simpa [gcount] using this

/-! ### §5: the bread, and §4: coefficients -/

/-- `Mᵀ diag(a) M = M̃ᵀ diag(ã) M̃` for any per-observation weights `a`, where `ã_g` sums `a`
over group `g`. -/
theorem gram_compress {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) (a : ι → ℝ) :
    Mᵀ * diagonal a * M = Mtᵀ * diagonal (gsum grp a) * Mt := by
  refine Matrix.ext fun j k => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]
  have := sum_mul_comp grp a (fun g => Mt g j * Mt g k)
  calc ∑ i, M i j * a i * M i k = ∑ i, a i * (Mt (grp i) j * Mt (grp i) k) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h i]; ring
    _ = ∑ g, gsum grp a g * (Mt g j * Mt g k) := this
    _ = _ := Finset.sum_congr rfl fun g _ => by ring

/-- §5: the bread, `MᵀM = M̃ᵀ diag(ñ) M̃`. -/
theorem bread_compress {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) :
    Mᵀ * M = Mtᵀ * diagonal (gcount grp) * Mt := by
  have := gram_compress h (fun _ => 1)
  rwa [show (diagonal fun _ : ι => (1 : ℝ)) = 1 from rfl, Matrix.mul_one] at this

/-- `Mᵀ a = M̃ᵀ ã` for any per-observation vector `a`. -/
theorem moment_compress {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) (a : ι → ℝ) :
    Mᵀ *ᵥ a = Mtᵀ *ᵥ gsum grp a := by
  funext j
  simp only [mulVec, dotProduct, transpose_apply]
  calc ∑ i, M i j * a i = ∑ i, a i * Mt (grp i) j :=
        Finset.sum_congr rfl fun i _ => by rw [h i]; ring
    _ = ∑ g, gsum grp a g * Mt g j := sum_mul_comp grp a (fun g => Mt g j)
    _ = _ := Finset.sum_congr rfl fun g _ => by ring

/-- `β` solves the OLS normal equations `MᵀM β = Mᵀy`. -/
def NormalEq (M : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : Prop :=
  (Mᵀ * M) *ᵥ β = Mᵀ *ᵥ y

/-- `β` solves the weighted normal equations `Xᵀ diag(w) X β = Xᵀ diag(w) z`. -/
def WNormalEq (X : Matrix γ κ ℝ) (w z : γ → ℝ) (β : κ → ℝ) : Prop :=
  (Xᵀ * diagonal w * X) *ᵥ β = Xᵀ *ᵥ (fun g => w g * z g)

/-- The group means `ỹ'/ñ` (zero for an empty group). -/
def gmean (grp : ι → γ) (y : ι → ℝ) (g : γ) : ℝ := gsum grp y g / gcount grp g

/-- **§4, Eq. (1).** OLS on the full data and WLS of the group means `ỹ'/ñ` on `M̃` with weights
`ñ` have the same normal equations, so the same solutions. -/
theorem normalEq_iff_wNormalEq {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) (y : ι → ℝ) (β : κ → ℝ) :
    NormalEq M y β ↔ WNormalEq Mt (gcount grp) (gmean grp y) β := by
  unfold NormalEq WNormalEq
  rw [bread_compress h, moment_compress h]
  have : (fun g => gcount grp g * gmean grp y g) = gsum grp y :=
    funext fun g => gcount_mul_mean grp y g
  rw [this]

/-- The OLS coefficient formula `(MᵀM)⁻¹ Mᵀy` (Mathlib's inverse is total; it is the OLS
estimate when `MᵀM` is invertible): PaperLib's `multipleOlsEstimate`. -/
abbrev olsCoef (M : Matrix ι κ ℝ) (y : ι → ℝ) : κ → ℝ := ProbabilityTheory.multipleOlsEstimate M y

/-- The WLS coefficient formula `(Xᵀ diag(w) X)⁻¹ Xᵀ diag(w) z`. -/
def wlsCoef (X : Matrix γ κ ℝ) (w z : γ → ℝ) : κ → ℝ :=
  (Xᵀ * diagonal w * X)⁻¹ *ᵥ (Xᵀ *ᵥ fun g => w g * z g)

/-- **§4.** The WLS coefficients of the compressed regression equal the OLS coefficients, as
formulas: no rank condition is needed for the equality. -/
theorem olsCoef_eq_wlsCoef {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) (y : ι → ℝ) :
    olsCoef M y = wlsCoef Mt (gcount grp) (gmean grp y) := by
  unfold olsCoef ProbabilityTheory.multipleOlsEstimate ProbabilityTheory.gramMatrix wlsCoef
  rw [bread_compress h, moment_compress h]
  have : (fun g => gcount grp g * gmean grp y g) = gsum grp y :=
    funext fun g => gcount_mul_mean grp y g
  rw [this]

/-- When `MᵀM` is invertible, `olsCoef` solves the normal equations. -/
theorem normalEq_olsCoef (M : Matrix ι κ ℝ) (y : ι → ℝ) (hM : IsUnit (Mᵀ * M).det) :
    NormalEq M y (olsCoef M y) := by
  unfold NormalEq olsCoef ProbabilityTheory.multipleOlsEstimate ProbabilityTheory.gramMatrix
  rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]

/-! ### §5.1 and §7.2: residual sums of squares -/

/-- Fitted values `Mβ`. -/
def fitted (M : Matrix ι κ ℝ) (β : κ → ℝ) : ι → ℝ := M *ᵥ β

/-- Residuals `e = y − Mβ`. -/
def resid (M : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : ι → ℝ := fun i => y i - (M *ᵥ β) i

/-- The fitted value of an observation is the fitted value of its group. -/
theorem fitted_comp {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) (β : κ → ℝ) (i : ι) :
    (M *ᵥ β) i = (Mt *ᵥ β) (grp i) := by
  simp only [mulVec, h i]

/-- The weighted residual sum of squares of group `g` from its sufficient statistics:
`ŷ_g² ∑w − 2ŷ_g ∑wy + ∑wy²`. -/
def groupWSS (grp : ι → γ) (w y : ι → ℝ) (fit : γ → ℝ) (g : γ) : ℝ :=
  fit g ^ 2 * gsum grp w g - 2 * fit g * gsum grp (fun i => w i * y i) g
    + gsum grp (fun i => w i * y i ^ 2) g

/-- Within one group, `∑_{i∈g} wᵢ(yᵢ − ŷ_g)² = ŷ_g² ∑w − 2ŷ_g ∑wy + ∑wy²`. -/
theorem gsum_wsq_resid (grp : ι → γ) (w y : ι → ℝ) (fit : γ → ℝ) (g : γ) :
    gsum grp (fun i => w i * (y i - fit (grp i)) ^ 2) g = groupWSS grp w y fit g := by
  unfold groupWSS gsum
  have : ∀ i ∈ Finset.univ.filter (fun i => grp i = g),
      w i * (y i - fit (grp i)) ^ 2
        = fit g ^ 2 * w i - 2 * fit g * (w i * y i) + w i * y i ^ 2 := by
    intro i hi
    rw [(Finset.mem_filter.1 hi).2]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]

/-- The residual sum of squares. -/
def rss (M : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : ℝ := ∑ i, resid M y β i ^ 2

/-- The weighted residual sum of squares `∑ wᵢ eᵢ²`. -/
def wss (M : Matrix ι κ ℝ) (w y : ι → ℝ) (β : κ → ℝ) : ℝ := ∑ i, w i * resid M y β i ^ 2

/-- **§7.2.** `WSS = ∑_g (ŷ_g² w̃_g − 2ŷ_g ỹ'_g(w) + ỹ''_g(w))`, for any `β`. -/
theorem wss_compress {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) (w y : ι → ℝ) (β : κ → ℝ) :
    wss M w y β = ∑ g, groupWSS grp w y (Mt *ᵥ β) g := by
  unfold wss
  rw [← Finset.sum_fiberwise Finset.univ grp (fun i => w i * resid M y β i ^ 2)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← gsum_wsq_resid grp w y (Mt *ᵥ β) g, gsum]
  exact Finset.sum_congr rfl fun i _ => by simp only [resid, fitted_comp h]

/-- **§5.1.** `RSS = ∑_g (ŷ_g² ñ_g − 2ŷ_g ỹ'_g + ỹ''_g)`, for any `β`. -/
theorem rss_compress {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) (y : ι → ℝ) (β : κ → ℝ) :
    rss M y β = ∑ g, ((Mt *ᵥ β) g ^ 2 * gcount grp g - 2 * (Mt *ᵥ β) g * gsum grp y g
      + gsum grp (fun i => y i ^ 2) g) := by
  rw [show rss M y β = wss M (fun _ => 1) y β by simp [rss, wss], wss_compress h]
  simp only [groupWSS, gcount, one_mul]

/-- The homoskedastic covariance estimate `RSS/(n − p) · (MᵀM)⁻¹`. -/
def covHomo (M : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : Matrix κ κ ℝ :=
  (rss M y β / ((Fintype.card ι : ℝ) - Fintype.card κ)) • (Mᵀ * M)⁻¹

/-- **§5.1.** The homoskedastic covariance from the sufficient statistics alone:
`σ̂² = RSS/(∑ñ − p)` with the compressed RSS, times `(M̃ᵀ diag(ñ) M̃)⁻¹`. -/
theorem covHomo_compress {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) (y : ι → ℝ) (β : κ → ℝ) :
    covHomo M y β =
      ((∑ g, ((Mt *ᵥ β) g ^ 2 * gcount grp g - 2 * (Mt *ᵥ β) g * gsum grp y g
        + gsum grp (fun i => y i ^ 2) g)) / ((∑ g, gcount grp g) - Fintype.card κ)) •
        (Mtᵀ * diagonal (gcount grp) * Mt)⁻¹ := by
  unfold covHomo
  rw [rss_compress h, card_eq_sum_count grp, bread_compress h]

/-! ### §5.2 and §7.2: heteroskedasticity-consistent (EHW) covariances -/

/-- The EHW meat `Mᵀ diag(e²) M`. -/
def meatEHW (M : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : Matrix κ κ ℝ :=
  Mᵀ * diagonal (fun i => resid M y β i ^ 2) * M

/-- Per-group residual sums of squares `RSS_g = ŷ_g² ñ_g − 2ŷ_g ỹ'_g + ỹ''_g` (the paper's
`ẽ''`). -/
def groupRSS (grp : ι → γ) (y : ι → ℝ) (fit : γ → ℝ) : γ → ℝ := groupWSS grp (fun _ => 1) y fit

/-- **§5.2.** `Mᵀ diag(e²) M = M̃ᵀ diag(ẽ'') M̃`, for any `β`. -/
theorem meatEHW_compress {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) (y : ι → ℝ) (β : κ → ℝ) :
    meatEHW M y β = Mtᵀ * diagonal (groupRSS grp y (Mt *ᵥ β)) * Mt := by
  have hd : gsum grp (fun i => resid M y β i ^ 2) = groupRSS grp y (Mt *ᵥ β) := by
    funext g
    rw [groupRSS, ← gsum_wsq_resid]
    unfold gsum
    exact Finset.sum_congr rfl fun i _ => by simp only [resid, fitted_comp h, one_mul]
  unfold meatEHW
  rw [gram_compress h, hd]

/-- The EHW sandwich `(MᵀM)⁻¹ Mᵀ diag(e²) M (MᵀM)⁻¹`. -/
def covEHW (M : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : Matrix κ κ ℝ :=
  (Mᵀ * M)⁻¹ * meatEHW M y β * (Mᵀ * M)⁻¹

/-- **§5.2.** The EHW covariance from the sufficient statistics. -/
theorem covEHW_compress {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) (y : ι → ℝ) (β : κ → ℝ) :
    covEHW M y β = (Mtᵀ * diagonal (gcount grp) * Mt)⁻¹ *
      (Mtᵀ * diagonal (groupRSS grp y (Mt *ᵥ β)) * Mt) * (Mtᵀ * diagonal (gcount grp) * Mt)⁻¹ := by
  unfold covEHW
  rw [meatEHW_compress h, bread_compress h]

/-- §7.2: the weighted EHW meat `∑ wᵢ² eᵢ² mᵢmᵢᵀ = Mᵀ diag(w²e²) M`. -/
def meatEHWw (M : Matrix ι κ ℝ) (w y : ι → ℝ) (β : κ → ℝ) : Matrix κ κ ℝ :=
  Mᵀ * diagonal (fun i => w i ^ 2 * resid M y β i ^ 2) * M

/-- **§7.2.** The weighted EHW meat is `M̃ᵀ diag(WSS̃) M̃`, where `WSS̃_g` uses the
`w²`-weighted statistics `w̃(w²)`, `ỹ'(w²)`, `ỹ''(w²)`. -/
theorem meatEHWw_compress {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) (w y : ι → ℝ) (β : κ → ℝ) :
    meatEHWw M w y β = Mtᵀ * diagonal (groupWSS grp (fun i => w i ^ 2) y (Mt *ᵥ β)) * Mt := by
  have hd : gsum grp (fun i => w i ^ 2 * resid M y β i ^ 2)
      = groupWSS grp (fun i => w i ^ 2) y (Mt *ᵥ β) := by
    funext g
    rw [← gsum_wsq_resid]
    unfold gsum
    exact Finset.sum_congr rfl fun i _ => by simp only [resid, fitted_comp h]
  unfold meatEHWw
  rw [gram_compress h, hd]

/-- **§7.2, frequency weights.** If the data repeat record `i` of `(M, y)` `w i` times (`rec`
maps each observation to its record, so `w = gcount rec`), the EHW meat of the full data is
`Mᵀ diag(w e²) M`, where `meatEHWw` has `w²`. -/
theorem meatEHW_replicate {ν : Type*} [Fintype ν] [DecidableEq ν] (rec : ν → ι)
    (M : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    meatEHW (Matrix.of fun a => M (rec a)) (fun a => y (rec a)) β
      = Mᵀ * diagonal (fun i => gcount rec i * resid M y β i ^ 2) * M := by
  have h : IsCompression (Matrix.of fun a => M (rec a)) rec M := fun _ => rfl
  have hd : gsum rec (fun a => resid (Matrix.of fun a => M (rec a)) (fun a => y (rec a)) β a ^ 2)
      = fun i => gcount rec i * resid M y β i ^ 2 := by
    funext i
    unfold gcount gsum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [resid, fitted_comp h, (Finset.mem_filter.1 ha).2, one_mul]
  unfold meatEHW
  rw [gram_compress h, hd]

/-- **§7.2 with frequency weights, counterexample.** Intercept only, records `y = 0, 2`, each
standing for two observations. The coefficient is `1` either way. The sandwich with the `w²` meat
has variance `1/2`, and the EHW variance of the four observations is `1/4`. -/
theorem freq_weight_counterexample :
    let M : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ => 1
    let y : Fin 2 → ℝ := ![0, 2]
    let w : Fin 2 → ℝ := gcount (Prod.fst : Fin 2 × Fin 2 → Fin 2)
    let M' : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ := Matrix.of fun a => M a.1
    let y' : Fin 2 × Fin 2 → ℝ := fun a => y a.1
    w = ![2, 2] ∧
      ((Mᵀ * diagonal w * M)⁻¹ * meatEHWw M w y (fun _ => 1) * (Mᵀ * diagonal w * M)⁻¹) 0 0
        = 1 / 2 ∧
      covEHW M' y' (fun _ => 1) 0 0 = 1 / 4 ∧
      NormalEq M' y' (fun _ => 1) := by
  intro M y w M' y'
  have hw : w = ![2, 2] := by
    funext i
    simp only [w, gcount, gsum, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases i <;> norm_num
  have hc : IsCompression M' Prod.fst M := fun _ => rfl
  have hb : Mᵀ * diagonal w * M = Matrix.of fun _ _ => (4 : ℝ) := by
    ext a b
    simp [hw, M, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
    norm_num
  have hi : (Mᵀ * diagonal w * M)⁻¹ = Matrix.of fun _ _ => (1 / 4 : ℝ) := by
    rw [hb]
    apply Matrix.inv_eq_right_inv
    ext a b
    fin_cases a; fin_cases b
    simp [Matrix.mul_apply]
  refine ⟨hw, ?_, ?_, ?_⟩
  · rw [hi]
    simp [meatEHWw, hw, M, y, resid, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      mulVec, dotProduct]
    norm_num
  · have hm : meatEHW M' y' (fun _ => 1)
        = Mᵀ * diagonal (fun i => w i * resid M y (fun _ => 1) i ^ 2) * M :=
      meatEHW_replicate Prod.fst M y _
    have hbr : M'ᵀ * M' = Mᵀ * diagonal w * M := bread_compress hc
    rw [covEHW, hm, hbr, hi]
    simp [hw, M, y, resid, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      mulVec, dotProduct]
    norm_num
  · unfold NormalEq
    funext a
    simp only [M', M, y', y, mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.univ_unique,
      Finset.sum_singleton]
    norm_num

/-! ### §7.2: weighted least squares -/

/-- **§7.2.** The WLS Gram matrix `Mᵀ diag(w) M = M̃ᵀ diag(w̃) M̃` and the WLS moment
`Mᵀ diag(w) y = M̃ᵀ ỹ'(w)`. -/
theorem wGram_compress {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) (w y : ι → ℝ) :
    Mᵀ * diagonal w * M = Mtᵀ * diagonal (gsum grp w) * Mt ∧
      Mᵀ *ᵥ (fun i => w i * y i) = Mtᵀ *ᵥ gsum grp (fun i => w i * y i) :=
  ⟨gram_compress h w, moment_compress h _⟩

/-- WLS coefficients with observation weights, `(Mᵀ diag(w) M)⁻¹ Mᵀ diag(w) y`. -/
def wlsObsCoef (M : Matrix ι κ ℝ) (w y : ι → ℝ) : κ → ℝ :=
  (Mᵀ * diagonal w * M)⁻¹ *ᵥ (Mᵀ *ᵥ fun i => w i * y i)

/-- **§7.2.** `β̂ = (M̃ᵀ diag(w̃) M̃)⁻¹ M̃ᵀ ỹ'(w)`. -/
theorem wlsCoef_compress {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) (w y : ι → ℝ) :
    wlsObsCoef M w y =
      (Mtᵀ * diagonal (gsum grp w) * Mt)⁻¹ *ᵥ (Mtᵀ *ᵥ gsum grp fun i => w i * y i) := by
  unfold wlsObsCoef
  rw [(wGram_compress h w y).1, (wGram_compress h w y).2]

/-! ### §7.3: logistic regression -/

/-- The logistic function `s(z) = 1/(1 + e^{−z})`. -/
def sigmoid (z : ℝ) : ℝ := 1 / (1 + Real.exp (-z))

/-- The logistic log-likelihood `∑ yᵢ log s(mᵢᵀβ) + (1 − yᵢ) log(1 − s(mᵢᵀβ))`. -/
def logLikelihood (M : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : ℝ :=
  ∑ i, (y i * Real.log (sigmoid ((M *ᵥ β) i)) + (1 - y i) * Real.log (1 - sigmoid ((M *ᵥ β) i)))

/-- **§7.3.** The log-likelihood from `(ỹ', ñ)`:
`∑_g ỹ'_g log s(m̃_gᵀβ) + (ñ_g − ỹ'_g) log(1 − s(m̃_gᵀβ))`. It holds for any real `y`. -/
theorem logLikelihood_compress {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) (y : ι → ℝ) (β : κ → ℝ) :
    logLikelihood M y β = ∑ g, (gsum grp y g * Real.log (sigmoid ((Mt *ᵥ β) g))
      + (gcount grp g - gsum grp y g) * Real.log (1 - sigmoid ((Mt *ᵥ β) g))) := by
  unfold logLikelihood
  simp only [fitted_comp h, Finset.sum_add_distrib]
  rw [sum_mul_comp grp y (fun g => Real.log (sigmoid ((Mt *ᵥ β) g))),
    sum_mul_comp grp (fun i => 1 - y i) (fun g => Real.log (1 - sigmoid ((Mt *ᵥ β) g)))]
  have h1 : gsum grp (fun i => 1 - y i) = fun g => gcount grp g - gsum grp y g := by
    funext g; simp [gsum, gcount, Finset.sum_sub_distrib]
  rw [h1]

/-- The logistic Fisher information `∑ sᵢ(1 − sᵢ) mᵢmᵢᵀ = Mᵀ diag(s(1 − s)) M`. -/
def logitInfo (M : Matrix ι κ ℝ) (β : κ → ℝ) : Matrix κ κ ℝ :=
  Mᵀ * diagonal (fun i => sigmoid ((M *ᵥ β) i) * (1 - sigmoid ((M *ᵥ β) i))) * M

/-- **§7.3, corrected.** The information is `M̃ᵀ diag(ñ_g s̃_g(1 − s̃_g)) M̃`, so the usual
covariance estimate, its inverse, is recoverable from the compressed records. -/
theorem logitInfo_compress {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) (β : κ → ℝ) :
    logitInfo M β = Mtᵀ * diagonal (fun g => sigmoid ((Mt *ᵥ β) g)
      * (1 - sigmoid ((Mt *ᵥ β) g)) * gcount grp g) * Mt := by
  have hd : gsum grp (fun i => sigmoid ((M *ᵥ β) i) * (1 - sigmoid ((M *ᵥ β) i)))
      = fun g => sigmoid ((Mt *ᵥ β) g) * (1 - sigmoid ((Mt *ᵥ β) g)) * gcount grp g := by
    funext g
    unfold gcount gsum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [fitted_comp h, (Finset.mem_filter.1 hi).2, mul_one]
  unfold logitInfo
  rw [gram_compress h, hd]

/-- The covariance §7.3 prints, `M̃ᵀ W M̃` with `W_gg = s̃_g(1 − s̃_g) ñ_g`, reading the printed
`s⁻¹` as `s`. -/
def logitPrintedCov (Mt : Matrix γ κ ℝ) (n : γ → ℝ) (β : κ → ℝ) : Matrix κ κ ℝ :=
  Mtᵀ * diagonal (fun g => sigmoid ((Mt *ᵥ β) g) * (1 - sigmoid ((Mt *ᵥ β) g)) * n g) * Mt

/-- **§7.3 counterexample.** Intercept only, one group of `8` observations, `β = 0`: the printed
matrix is `2`, while the inverse information (the covariance estimate) is `1/2`. -/
theorem logit_printed_counterexample :
    logitPrintedCov (Matrix.of fun _ _ => 1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 8) (fun _ => 0)
        = (Matrix.of fun _ _ => (2 : ℝ)) ∧
      (logitPrintedCov (Matrix.of fun _ _ => 1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 8)
        (fun _ => 0))⁻¹ = (Matrix.of fun _ _ => (1 / 2 : ℝ)) := by
  have hs : sigmoid 0 = 1 / 2 := by norm_num [sigmoid]
  have hP : logitPrintedCov (Matrix.of fun _ _ => 1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 8)
      (fun _ => 0) = (Matrix.of fun _ _ => (2 : ℝ)) := by
    ext a b
    fin_cases a; fin_cases b
    simp [logitPrintedCov, Matrix.mul_apply, mulVec, dotProduct, hs]
    norm_num
  refine ⟨hP, ?_⟩
  rw [hP]
  apply inv_eq_right_inv
  ext a b
  fin_cases a; fin_cases b
  simp [Matrix.mul_apply]

end

end WongLewisWardrop
end ExperimentLib
