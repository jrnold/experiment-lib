/-
Theorem A.1 of Lindon, Ham, Tingley & Bojinov (arXiv:2210.08589v5): the classical `F`-test as a
likelihood-ratio test.

* `profile_le`, `supLikelihood_eq`: for mean vectors in a subspace `K` with residual `r` of `Y`, the
  maximized Gaussian likelihood is `(n/(2π‖r‖²))^{n/2} e^{-n/2}`.
* `lrStat_eq`: the likelihood ratio of eq. (27) is `Λ = (‖r₀‖²/‖r₁‖²)^{n/2}`, the display
  before eq. (36) in the proof.
* `lrStat_eq_one_add_fStat_pow`: `Λ = (1 + (d/ν) f)^{n/2}`, equivalently `Λ^{2/n} = 1 + (d/ν) f`,
  with `f` the `F` statistic of eq. (29) and `ν = n - p - d`.
* `printed_lrStat_counterexample`: the printed identity `Λ = 1 + (d/ν) f` (eq. (28)) fails: for
  `n = 4`, `X = e₀`, `Z = e₁`, `Y = e₁ + e₂` in `ℝ⁴` the ratio is `4` but `1 + (d/ν) f = 2`.
  The proof's last step drops the exponent `n/2`; the monotone equivalence `Λ > c ⟺ f > f_α`
  survives.
-/
module

public import ExperimentLib.Papers.LindonHamTingley.FWL
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Real
open scoped InnerProductSpace

namespace ExperimentLib
namespace LindonHamTingley

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Gaussian likelihood `(2πt)^{-n/2} exp(-‖Y - μ‖²/(2t))` of mean `μ` and variance `t`. -/
noncomputable def gaussLikelihood (n : ℝ) (Y μ : V) (t : ℝ) : ℝ :=
  (2 * π * t) ^ (-n / 2) * exp (-‖Y - μ‖ ^ 2 / (2 * t))

/-- The likelihood maximized over means in `K` and variances `t > 0`. -/
noncomputable def supLikelihood (n : ℝ) (Y : V) (K : Submodule ℝ V) : ℝ :=
  sSup {L | ∃ μ ∈ K, ∃ t > 0, L = gaussLikelihood n Y μ t}

/-- The likelihood-ratio statistic of eq. (27). -/
noncomputable def lrStat (n : ℝ) (Y : V) (K₀ K₁ : Submodule ℝ V) : ℝ :=
  supLikelihood n Y K₁ / supLikelihood n Y K₀

/-- **Profiling out the variance**: `(2πt)^{-n/2} e^{-S/(2t)} ≤ (n/(2πS))^{n/2} e^{-n/2}`. -/
lemma profile_le {n S t : ℝ} (hn : 0 < n) (hS : 0 < S) (ht : 0 < t) :
    (2 * π * t) ^ (-n / 2) * exp (-S / (2 * t)) ≤ (n / (2 * π * S)) ^ (n / 2) * exp (-n / 2) := by
  have h2π : 0 < 2 * π := by positivity
  rw [rpow_def_of_pos (by positivity), rpow_def_of_pos (by positivity), ← exp_add, ← exp_add,
    exp_le_exp, log_mul h2π.ne' ht.ne', log_div hn.ne' (by positivity), log_mul h2π.ne' hS.ne']
  have hv : log (S / (n * t)) ≤ S / (n * t) - 1 := log_le_sub_one_of_pos (by positivity)
  rw [log_div hS.ne' (by positivity), log_mul hn.ne' ht.ne'] at hv
  have hm : n / 2 * (log S - (log n + log t)) ≤ n / 2 * (S / (n * t) - 1) :=
    mul_le_mul_of_nonneg_left hv (by positivity)
  have e1 : n / 2 * (S / (n * t) - 1) = S / (2 * t) - n / 2 := by field_simp
  have e2 : -S / (2 * t) = -(S / (2 * t)) := by ring
  rw [e2]
  nlinarith [hm, e1]

lemma profile_eq {n S : ℝ} (hn : 0 < n) (hS : 0 < S) :
    (2 * π * (S / n)) ^ (-n / 2) * exp (-S / (2 * (S / n))) =
      (n / (2 * π * S)) ^ (n / 2) * exp (-n / 2) := by
  have h1 : -S / (2 * (S / n)) = -n / 2 := by field_simp
  have h2 : (2 * π * (S / n)) ^ (-n / 2) = (n / (2 * π * S)) ^ (n / 2) := by
    rw [show -n / 2 = -(n / 2) by ring, rpow_neg (by positivity), ← inv_rpow (by positivity)]
    congr 1
    field_simp
  rw [h1, h2]

/-- Pythagoras for a residual: `‖Y - μ‖² = ‖(Y - r) - μ‖² + ‖r‖²` for `μ ∈ K`. -/
lemma norm_sq_of_residual {K : Submodule ℝ V} {Y r μ : V} (h : IsResidual K Y r) (hμ : μ ∈ K) :
    ‖Y - μ‖ ^ 2 = ‖(Y - r) - μ‖ ^ 2 + ‖r‖ ^ 2 := by
  have hsplit : Y - μ = ((Y - r) - μ) + r := by abel
  have hmem : (Y - r) - μ ∈ K := K.sub_mem h.1 hμ
  rw [hsplit, norm_add_sq_real, real_inner_comm, h.2 _ hmem]
  ring

/-- **The maximized likelihood** over means in `K`. -/
theorem supLikelihood_eq {n : ℝ} (hn : 0 < n) {K : Submodule ℝ V} {Y r : V} (h : IsResidual K Y r)
    (hr : r ≠ 0) : supLikelihood n Y K = (n / (2 * π * ‖r‖ ^ 2)) ^ (n / 2) * exp (-n / 2) := by
  have hS : 0 < ‖r‖ ^ 2 := by
    have := norm_pos_iff.2 hr
    positivity
  refine IsGreatest.csSup_eq ⟨⟨Y - r, h.1, ‖r‖ ^ 2 / n, by positivity, ?_⟩, ?_⟩
  · rw [gaussLikelihood, sub_sub_cancel, profile_eq hn hS]
  · rintro L ⟨μ, hμ, t, ht, rfl⟩
    refine le_trans ?_ (profile_le hn hS ht)
    unfold gaussLikelihood
    refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (by positivity) _)
    rw [exp_le_exp, norm_sq_of_residual h hμ]
    have : 0 ≤ ‖(Y - r) - μ‖ ^ 2 := by positivity
    rw [div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **The likelihood ratio** of eq. (27) is `(‖r₀‖²/‖r₁‖²)^{n/2}`. -/
theorem lrStat_eq {n : ℝ} (hn : 0 < n) {K₀ K₁ : Submodule ℝ V} {Y r₀ r₁ : V}
    (h₀ : IsResidual K₀ Y r₀) (h₁ : IsResidual K₁ Y r₁) (hr₀ : r₀ ≠ 0) (hr₁ : r₁ ≠ 0) :
    lrStat n Y K₀ K₁ = (‖r₀‖ ^ 2 / ‖r₁‖ ^ 2) ^ (n / 2) := by
  have hS₀ : 0 < ‖r₀‖ ^ 2 := by
    have := norm_pos_iff.2 hr₀
    positivity
  have hS₁ : 0 < ‖r₁‖ ^ 2 := by
    have := norm_pos_iff.2 hr₁
    positivity
  rw [lrStat, supLikelihood_eq hn h₁ hr₁, supLikelihood_eq hn h₀ hr₀,
    mul_div_mul_right _ _ (exp_pos _).ne', ← div_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

/-- The residual sum of squares splits: `‖r₀‖² = ‖r₀ - r₁‖² + ‖r₁‖²` when `K₀ ≤ K₁`
(eq. (36)). -/
lemma rss_split {K₀ K₁ : Submodule ℝ V} (hK : K₀ ≤ K₁) {Y r₀ r₁ : V} (h₀ : IsResidual K₀ Y r₀)
    (h₁ : IsResidual K₁ Y r₁) : ‖r₀‖ ^ 2 = ‖r₀ - r₁‖ ^ 2 + ‖r₁‖ ^ 2 := by
  have hmem : r₀ - r₁ ∈ K₁ := by
    have : r₀ - r₁ = (Y - r₁) - (Y - r₀) := by abel
    rw [this]
    exact K₁.sub_mem h₁.1 (hK h₀.1)
  have hsplit : r₀ = (r₀ - r₁) + r₁ := by abel
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, real_inner_comm, h₁.2 _ hmem]
  ring

/-- The `F` statistic of eq. (29): `(‖(P_W - P_X)Y‖²/d)/(‖(I - P_W)Y‖²/ν)`. -/
noncomputable def fStat (d ν : ℝ) (r₀ r₁ : V) : ℝ := (‖r₀ - r₁‖ ^ 2 / d) / (‖r₁‖ ^ 2 / ν)

/-- **Theorem A.1, corrected.** `Λ = (1 + (d/ν) f)^{n/2}`. -/
theorem lrStat_eq_one_add_fStat_pow {n d ν : ℝ} (hn : 0 < n) (hd : 0 < d) (hν : 0 < ν)
    {K₀ K₁ : Submodule ℝ V} (hK : K₀ ≤ K₁) {Y r₀ r₁ : V} (h₀ : IsResidual K₀ Y r₀)
    (h₁ : IsResidual K₁ Y r₁) (hr₀ : r₀ ≠ 0) (hr₁ : r₁ ≠ 0) :
    lrStat n Y K₀ K₁ = (1 + d / ν * fStat d ν r₀ r₁) ^ (n / 2) := by
  have hS₁ : 0 < ‖r₁‖ ^ 2 := by
    have := norm_pos_iff.2 hr₁
    positivity
  rw [lrStat_eq hn h₀ h₁ hr₀ hr₁, rss_split hK h₀ h₁, fStat]
  congr 1
  field_simp
  ring

/-- **Theorem A.1 is false as printed.** In `ℝ⁴` with `X = e₀` (`p = 1`), `Z = e₁` (`d = 1`),
`n = 4` (so `ν = 2`) and `Y = e₁ + e₂`, the likelihood ratio is `4` while `1 + (d/ν) f = 2`. -/
theorem printed_lrStat_counterexample :
    let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i => EuclideanSpace.single i 1
    let K₀ := Submodule.span ℝ {e 0}
    let K₁ := K₀ ⊔ Submodule.span ℝ {e 1}
    lrStat 4 (e 1 + e 2) K₀ K₁ = 4 ∧ 1 + 1 / 2 * fStat 1 2 (e 1 + e 2) (e 2) = 2 := by
  intro e K₀ K₁
  have hin : ∀ i j : Fin 4, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.1 (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4))
  have hn1 : ‖e 1‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hin]; simp
  have hn2 : ‖e 2‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hin]; simp
  have hn12 : ‖e 1 + e 2‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, hn1, hn2, hin]
    norm_num
  have h₀ : IsResidual K₀ (e 1 + e 2) (e 1 + e 2) := by
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [real_inner_smul_right, inner_add_left, hin, hin]
    norm_num
  have h₁ : IsResidual K₁ (e 1 + e 2) (e 2) := by
    refine ⟨?_, fun x hx => ?_⟩
    · rw [add_sub_cancel_right]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · obtain ⟨k, hk, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hk
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hin, hin]
      norm_num
  have hr₀ : e 1 + e 2 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn12
    norm_num at hn12
  have hr₁ : e 2 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn2
    norm_num at hn2
  have hsub : e 1 + e 2 - e 2 = e 1 := add_sub_cancel_right _ _
  refine ⟨?_, ?_⟩
  · rw [lrStat_eq (by norm_num) h₀ h₁ hr₀ hr₁, hn12, hn2]
    norm_num
  · rw [fStat, hsub, hn1, hn2]
    norm_num

end LindonHamTingley
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonHamTingley

@[deprecated (since := "2026-12-13")] alias thm_A_1_corrected := lrStat_eq_one_add_fStat_pow
@[deprecated (since := "2026-12-13")] alias thm_A_1_counterexample := printed_lrStat_counterexample

end ExperimentLib.LindonHamTingley
