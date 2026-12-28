module

public import ExperimentLib.Papers.HamBojinovLindon.Supermartingale
public import ExperimentLib.Probability.Martingale.SublinearGrowth

/-!
# Relative consistency of the variance estimate (repair of Theorem 4.1, Step 3)

Ham, Lindon, Tingley and Bojinov (arXiv:2210.08639v4), Theorem 4.1, Step 3 (Appendix E), replace
the true cumulative variance bound `S̃_t = ∑_{j ≤ t} σ²_j` by the estimate `S_t = ∑_{j ≤ t} σ̂²_j`.
The coupling needs the relative error `(S_t − S̃_t)/S̃_t` to vanish; the printed Kronecker argument
gives only the absolute error `(S_t − S̃_t)/t → 0`, which is weaker when `S̃_t` grows sublinearly
(Assumption 4.1 asks only `S̃_t → ∞`). This file proves the relative version.

The increments `d_j = σ̂²_j − σ²_j` are martingale differences (Theorem 2.1, `condExp_sigmaHatSq`).
Under `Bounded m` and positivity `ε ≤ p`, `d_j = σ_j e_j` with `σ_j = √σ²_j` predictable and
`|e_j| ≤ √(2(m²/ε + m²))` (`sq_eNorm_le`). The Lai–Wei growth estimate
(`IsMartingaleDifference.ae_isBigO_sum_inner_rpow`) then gives
`S_t − S̃_t = O((1 + S̃_t)^{3/4})` almost surely, which is `o(S̃_t)` on `{S̃_t → ∞}`.

## Main definitions

* `SeqDesign.Stilde`: `S̃_n = ∑_{j<n} σ²_j`.
* `SeqDesign.eNorm`: the normalized increment `(σ̂²_n − σ²_n)/σ_n`.

## Main results

* `SeqDesign.isMartingaleDifference_eNorm`: `e` is a bounded martingale-difference sequence.
* `SeqDesign.ae_isBigO_S_sub_Stilde`: `S_n − S̃_n = O((1 + S̃_n)^{3/4})` almost surely.
* `SeqDesign.ae_tendsto_S_sub_Stilde_div`: on `{S̃_n → ∞}`, `(S_n − S̃_n)/S̃_n → 0` almost surely.

## References

* [Ham, Lindon, Tingley and Bojinov 2022, arXiv:2210.08639]
* [Lai and Wei 1982], via `ExperimentLib/Probability/Martingale/SublinearGrowth.lean`, which was
  copied from PaperLib v4.36.0.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology Asymptotics
open scoped InnerProductSpace

namespace ExperimentLib
namespace HamBojinovLindon
namespace SeqDesign

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  (D : SeqDesign μ 𝒢)

/-- `S̃_n = ∑_{j<n} σ²_j`, the cumulative variance bound (the paper's `t σ̄²_t`). -/
noncomputable def Stilde (n : ℕ) (ω : Ω) : ℝ := ∑ j ∈ range n, D.sigmaSq j ω

/-- The normalized increment `(σ̂²_n − σ²_n)/σ_n` (`0` where `σ_n = 0`). -/
noncomputable def eNorm (n : ℕ) (ω : Ω) : ℝ :=
  (D.sigmaHatSq n ω - D.sigmaSq n ω) / √(D.sigmaSq n ω)

lemma sigmaSq_nonneg (n : ℕ) (ω : Ω) : 0 ≤ D.sigmaSq n ω := by
  have hp := D.p_pos n ω
  have hq := D.one_sub_p_pos n ω
  unfold sigmaSq; positivity

lemma Stilde_nonneg (n : ℕ) (ω : Ω) : 0 ≤ D.Stilde n ω :=
  Finset.sum_nonneg fun j _ => D.sigmaSq_nonneg j ω

/-- At `σ² = 0` both potential outcomes vanish, so `σ̂² = 0`. -/
lemma sigmaHatSq_eq_zero_of_sigmaSq_eq_zero {n : ℕ} {ω : Ω} (h : D.sigmaSq n ω = 0) :
    D.sigmaHatSq n ω = 0 := by
  have hp := D.p_pos n ω
  have hq := D.one_sub_p_pos n ω
  have h1 : 0 ≤ D.a n ω ^ 2 / D.p n ω := by positivity
  have h2 : 0 ≤ D.b n ω ^ 2 / (1 - D.p n ω) := by positivity
  unfold sigmaSq at h
  have ha : D.a n ω ^ 2 / D.p n ω = 0 := by linarith
  have hb : D.b n ω ^ 2 / (1 - D.p n ω) = 0 := by linarith
  rw [div_eq_zero_iff] at ha hb
  have ha' : D.a n ω = 0 := by
    rcases ha with ha | ha
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ha
    · exact absurd ha hp.ne'
  have hb' : D.b n ω = 0 := by
    rcases hb with hb | hb
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hb
    · exact absurd hb hq.ne'
  unfold sigmaHatSq; split_ifs <;> simp [ha', hb']

/-- `σ_n e_n = σ̂²_n − σ²_n`. -/
lemma sqrt_mul_eNorm (n : ℕ) (ω : Ω) :
    √(D.sigmaSq n ω) * D.eNorm n ω = D.sigmaHatSq n ω - D.sigmaSq n ω := by
  unfold eNorm
  rcases (D.sigmaSq_nonneg n ω).lt_or_eq with hpos | hzero
  · exact mul_div_cancel₀ _ (Real.sqrt_pos.2 hpos).ne'
  · rw [← hzero, D.sigmaHatSq_eq_zero_of_sigmaSq_eq_zero hzero.symm]; simp

variable {D}

lemma sq_le_of_abs_le_mul {x m q : ℝ} (h : |x| ≤ m * q) : x ^ 2 ≤ m ^ 2 * q ^ 2 := by
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- Under `Bounded m`, `σ²_n ≤ m²`. -/
lemma sigmaSq_le {m : ℝ} (hb : D.Bounded m) (n : ℕ) (ω : Ω) : D.sigmaSq n ω ≤ m ^ 2 := by
  have hp := D.p_pos n ω
  have hq := D.one_sub_p_pos n ω
  have ha := sq_le_of_abs_le_mul (hb n ω).1
  have hb' := sq_le_of_abs_le_mul (hb n ω).2
  have e1 : D.a n ω ^ 2 / D.p n ω ≤ m ^ 2 * D.p n ω := by
    rw [div_le_iff₀ hp]; nlinarith
  have e2 : D.b n ω ^ 2 / (1 - D.p n ω) ≤ m ^ 2 * (1 - D.p n ω) := by
    rw [div_le_iff₀ hq]; nlinarith
  unfold sigmaSq; nlinarith

/-- Under `Bounded m`, `σ̂²_n ≤ m²`. -/
lemma sigmaHatSq_le {m : ℝ} (hb : D.Bounded m) (n : ℕ) (ω : Ω) : D.sigmaHatSq n ω ≤ m ^ 2 := by
  rw [sigmaHatSq_eq_sq, ← sq_abs]
  have h := abs_tauHat_le_of_bounded hb n ω
  have h0 : 0 ≤ m := (abs_nonneg _).trans h
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- Under `Bounded m`, `(σ̂²_n)² ≤ (m²/ε) σ²_n`: the estimate is small where the bound is. -/
lemma sigmaHatSq_sq_le {m : ℝ} (hb : D.Bounded m) (n : ℕ) (ω : Ω) :
    D.sigmaHatSq n ω ^ 2 ≤ m ^ 2 / D.ε * D.sigmaSq n ω := by
  have hp := D.p_pos n ω
  have hq := D.one_sub_p_pos n ω
  have hε := D.ε_pos
  have hm2 : 0 ≤ m ^ 2 / D.ε := by positivity
  have h1 : 0 ≤ D.a n ω ^ 2 / D.p n ω := by positivity
  have h2 : 0 ≤ D.b n ω ^ 2 / (1 - D.p n ω) := by positivity
  unfold sigmaHatSq sigmaSq
  split_ifs
  · -- `a⁴/p⁴ = (a²/p)(a²/p³)` and `a²/p³ ≤ m²/p ≤ m²/ε`.
    have ha := sq_le_of_abs_le_mul (hb n ω).1
    have hk : D.a n ω ^ 2 / D.p n ω ^ 3 ≤ m ^ 2 / D.ε := by
      calc D.a n ω ^ 2 / D.p n ω ^ 3 ≤ m ^ 2 * D.p n ω ^ 2 / D.p n ω ^ 3 :=
            div_le_div_of_nonneg_right ha (by positivity)
        _ = m ^ 2 / D.p n ω := by field_simp
        _ ≤ m ^ 2 / D.ε := div_le_div_of_nonneg_left (sq_nonneg _) hε (D.p_ge n ω)
    have he : (D.a n ω ^ 2 / D.p n ω ^ 2) ^ 2 =
        (D.a n ω ^ 2 / D.p n ω) * (D.a n ω ^ 2 / D.p n ω ^ 3) := by
      field_simp
    rw [he]
    calc (D.a n ω ^ 2 / D.p n ω) * (D.a n ω ^ 2 / D.p n ω ^ 3)
        ≤ (D.a n ω ^ 2 / D.p n ω) * (m ^ 2 / D.ε) := mul_le_mul_of_nonneg_left hk h1
      _ ≤ m ^ 2 / D.ε * (D.a n ω ^ 2 / D.p n ω + D.b n ω ^ 2 / (1 - D.p n ω)) := by
        nlinarith
  · have hb' := sq_le_of_abs_le_mul (hb n ω).2
    have hq' := D.one_sub_p_ge n ω
    have hk : D.b n ω ^ 2 / (1 - D.p n ω) ^ 3 ≤ m ^ 2 / D.ε := by
      calc D.b n ω ^ 2 / (1 - D.p n ω) ^ 3
          ≤ m ^ 2 * (1 - D.p n ω) ^ 2 / (1 - D.p n ω) ^ 3 :=
            div_le_div_of_nonneg_right hb' (by positivity)
        _ = m ^ 2 / (1 - D.p n ω) := by field_simp
        _ ≤ m ^ 2 / D.ε := div_le_div_of_nonneg_left (sq_nonneg _) hε hq'
    have he : (D.b n ω ^ 2 / (1 - D.p n ω) ^ 2) ^ 2 =
        (D.b n ω ^ 2 / (1 - D.p n ω)) * (D.b n ω ^ 2 / (1 - D.p n ω) ^ 3) := by
      field_simp
    rw [he]
    calc (D.b n ω ^ 2 / (1 - D.p n ω)) * (D.b n ω ^ 2 / (1 - D.p n ω) ^ 3)
        ≤ (D.b n ω ^ 2 / (1 - D.p n ω)) * (m ^ 2 / D.ε) := mul_le_mul_of_nonneg_left hk h2
      _ ≤ m ^ 2 / D.ε * (D.a n ω ^ 2 / D.p n ω + D.b n ω ^ 2 / (1 - D.p n ω)) := by
        nlinarith

/-- The normalized increment is bounded: `e_n² ≤ 2(m²/ε + m²)`. -/
lemma sq_eNorm_le {m : ℝ} (hb : D.Bounded m) (n : ℕ) (ω : Ω) :
    D.eNorm n ω ^ 2 ≤ 2 * (m ^ 2 / D.ε + m ^ 2) := by
  have hε := D.ε_pos
  have hK : 0 ≤ 2 * (m ^ 2 / D.ε + m ^ 2) := by positivity
  unfold eNorm
  rcases (D.sigmaSq_nonneg n ω).lt_or_eq with hpos | hzero
  · rw [div_pow, Real.sq_sqrt hpos.le, div_le_iff₀ hpos]
    have h1 := sigmaHatSq_sq_le hb n ω
    have h2 := sigmaSq_le hb n ω
    have h3 : D.sigmaSq n ω ^ 2 ≤ m ^ 2 * D.sigmaSq n ω := by nlinarith
    nlinarith [sq_nonneg (D.sigmaHatSq n ω + D.sigmaSq n ω)]
  · rw [← hzero]; simpa using hK

lemma abs_eNorm_le {m : ℝ} (hb : D.Bounded m) (n : ℕ) (ω : Ω) :
    |D.eNorm n ω| ≤ √(2 * (m ^ 2 / D.ε + m ^ 2)) :=
  Real.abs_le_sqrt (sq_eNorm_le hb n ω)

variable (D)

lemma stronglyMeasurable_sigmaSq (n : ℕ) : StronglyMeasurable[𝒢 n] (D.sigmaSq n) :=
  (((D.a_meas n).pow 2).div (D.p_meas n)).add
    (((D.b_meas n).pow 2).div ((stronglyMeasurable_const).sub (D.p_meas n)))

lemma stronglyMeasurable_sqrt_sigmaSq (n : ℕ) :
    StronglyMeasurable[𝒢 n] fun ω => √(D.sigmaSq n ω) :=
  (D.stronglyMeasurable_sigmaSq n).measurable.sqrt.stronglyMeasurable

lemma stronglyMeasurable_eNorm (n : ℕ) : StronglyMeasurable[𝒢 (n + 1)] (D.eNorm n) :=
  ((D.stronglyMeasurable_sigmaHatSq n).sub
    ((D.stronglyMeasurable_sigmaSq n).mono (𝒢.mono (Nat.le_succ n)))).div
    ((D.stronglyMeasurable_sqrt_sigmaSq n).mono (𝒢.mono (Nat.le_succ n)))

variable {D}

/-- `e_n = (σ̂²_n − σ²_n)/σ_n` is a martingale-difference sequence (Theorem 2.1). -/
theorem isMartingaleDifference_eNorm [IsFiniteMeasure μ] {m : ℝ} (hb : D.Bounded m) :
    IsMartingaleDifference D.eNorm 𝒢 μ := by
  have hint_e : ∀ n, Integrable (D.eNorm n) μ := fun n =>
    Integrable.of_bound ((D.stronglyMeasurable_eNorm n).mono (𝒢.le _)).aestronglyMeasurable _
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_eNorm_le hb n ω)
  refine isMartingaleDifference_iff.2 ⟨D.stronglyMeasurable_eNorm, hint_e, fun n => ?_⟩
  have hd_meas : StronglyMeasurable (fun ω => D.sigmaHatSq n ω - D.sigmaSq n ω) :=
    ((D.stronglyMeasurable_sigmaHatSq n).mono (𝒢.le _)).sub
      ((D.stronglyMeasurable_sigmaSq n).mono (𝒢.le _))
  have hint_hat : Integrable (D.sigmaHatSq n) μ :=
    Integrable.of_bound ((D.stronglyMeasurable_sigmaHatSq n).mono (𝒢.le _)).aestronglyMeasurable
      (m ^ 2) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (D.sigmaHatSq_nonneg n ω)]
        exact sigmaHatSq_le hb n ω)
  have hint_sq : Integrable (D.sigmaSq n) μ :=
    Integrable.of_bound ((D.stronglyMeasurable_sigmaSq n).mono (𝒢.le _)).aestronglyMeasurable
      (m ^ 2) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (D.sigmaSq_nonneg n ω)]
        exact sigmaSq_le hb n ω)
  have hint_d : Integrable (fun ω => D.sigmaHatSq n ω - D.sigmaSq n ω) μ :=
    hint_hat.sub hint_sq
  -- `E[σ̂² − σ² | 𝒢 n] = 0`.
  have hcd : μ[fun ω => D.sigmaHatSq n ω - D.sigmaSq n ω | 𝒢 n] =ᵐ[μ] 0 := by
    have h1 := condExp_sub hint_hat hint_sq (𝒢 n)
    have h2 : μ[D.sigmaSq n | 𝒢 n] = D.sigmaSq n :=
      condExp_of_stronglyMeasurable (𝒢.le n) (D.stronglyMeasurable_sigmaSq n) hint_sq
    filter_upwards [h1, D.condExp_sigmaHatSq n] with ω h1ω h2ω
    have : (fun ω => D.sigmaHatSq n ω - D.sigmaSq n ω) = D.sigmaHatSq n - D.sigmaSq n := rfl
    rw [this, h1ω, Pi.sub_apply, h2ω, h2, sub_self, Pi.zero_apply]
  -- Pull out the `𝒢 n`-measurable factor `1/σ_n`.
  have hf : StronglyMeasurable[𝒢 n] fun ω => (√(D.sigmaSq n ω))⁻¹ :=
    (D.stronglyMeasurable_sqrt_sigmaSq n).measurable.inv.stronglyMeasurable
  have heq : D.eNorm n =
      (fun ω => (√(D.sigmaSq n ω))⁻¹) * fun ω => D.sigmaHatSq n ω - D.sigmaSq n ω := by
    funext ω; simp only [eNorm, Pi.mul_apply]; rw [div_eq_inv_mul]
  have hpull := condExp_mul_of_stronglyMeasurable_left hf (heq ▸ hint_e n) hint_d
  rw [heq]
  filter_upwards [hpull, hcd] with ω h1 h2
  rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]

/-- `S_n − S̃_n = ∑_{j<n} σ_j e_j`. -/
lemma S_sub_Stilde_eq (n : ℕ) (ω : Ω) :
    D.S n ω - D.Stilde n ω = ∑ k ∈ range n, ⟪√(D.sigmaSq k ω), D.eNorm k ω⟫_ℝ := by
  simp only [S, Stilde, ← Finset.sum_sub_distrib, RCLike.inner_apply', conj_trivial,
    D.sqrt_mul_eNorm]

/-- **Growth of the variance-estimate error.** Under `Bounded m`,
`S_n − S̃_n = O((1 + S̃_n)^{3/4})` almost surely (Lai–Wei growth estimate from PaperLib). -/
theorem ae_isBigO_S_sub_Stilde [IsProbabilityMeasure μ] {m : ℝ} (hb : D.Bounded m) :
    ∀ᵐ ω ∂μ, (fun n => D.S n ω - D.Stilde n ω) =O[atTop]
      fun n => (1 + D.Stilde n ω) ^ ((1 : ℝ) / 2 + 1 / 4) := by
  have he := isMartingaleDifference_eNorm (μ := μ) hb
  have hX_bdd : ∀ k, ∃ B : ℝ, ∀ ω, ‖√(D.sigmaSq k ω)‖ ≤ B := fun k => ⟨|m|, fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sigmaSq_le hb k ω)⟩
  have h := he.ae_isBigO_sum_inner_rpow
    ⟨√(2 * (m ^ 2 / D.ε + m ^ 2)), fun k ω => by
      rw [Real.norm_eq_abs]; exact abs_eNorm_le hb k ω⟩
    (X := fun k ω => √(D.sigmaSq k ω)) D.stronglyMeasurable_sqrt_sigmaSq hX_bdd
    (δ := 1 / 4) (by norm_num) (by norm_num)
  filter_upwards [h] with ω hω
  have hS : ∀ n, ∑ k ∈ range n, ‖√(D.sigmaSq k ω)‖ ^ 2 = D.Stilde n ω := fun n => by
    unfold Stilde
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (D.sigmaSq_nonneg k ω)]
  simp only [hS] at hω
  simpa only [S_sub_Stilde_eq] using hω

/-- `(1 + x)^{3/4}/x → 0` as `x → ∞`. -/
lemma tendsto_one_add_rpow_div_atTop :
    Tendsto (fun x : ℝ => (1 + x) ^ ((1 : ℝ) / 2 + 1 / 4) / x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (1 + x) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 : Tendsto (fun x : ℝ => x⁻¹ + 1) atTop (𝓝 (0 + 1)) :=
    tendsto_inv_atTop_zero.add tendsto_const_nhds
  have h3 := h2.mul h1
  rw [zero_add, one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hx1 : 0 < 1 + x := by linarith
  have hsplit : (1 + x) ^ ((1 : ℝ) / 2 + 1 / 4) = (1 + x) ^ (1 : ℝ) * (1 + x) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hx1]; norm_num
  rw [hsplit, Real.rpow_one]
  field_simp

/-- **Relative consistency (repair of Theorem 4.1, Step 3).** Under `Bounded m`, almost surely,
if `S̃_n → ∞` (Assumption 4.1) then `(S_n − S̃_n)/S̃_n → 0`. -/
theorem ae_tendsto_S_sub_Stilde_div [IsProbabilityMeasure μ] {m : ℝ} (hb : D.Bounded m) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => D.Stilde n ω) atTop atTop →
      Tendsto (fun n => (D.S n ω - D.Stilde n ω) / D.Stilde n ω) atTop (𝓝 0) := by
  filter_upwards [ae_isBigO_S_sub_Stilde (μ := μ) hb] with ω hO hS
  have hlo : (fun n => (1 + D.Stilde n ω) ^ ((1 : ℝ) / 2 + 1 / 4)) =o[atTop]
      fun n => D.Stilde n ω := by
    refine (isLittleO_iff_tendsto' ?_).2 (tendsto_one_add_rpow_div_atTop.comp hS)
    filter_upwards [hS.eventually_gt_atTop 0] with n hn h0
    exact absurd h0 hn.ne'
  exact (hO.trans_isLittleO hlo).tendsto_div_nhds_zero

end SeqDesign
end HamBojinovLindon
end ExperimentLib
