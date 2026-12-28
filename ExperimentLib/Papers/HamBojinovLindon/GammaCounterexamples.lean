/-
Two counterexamples to Theorem 3.2 of Ham, Lindon, Tingley and Bojinov (arXiv:2210.08639v4) under
its intended reading, both with `δ = 1` and `m = M/p_min = 1/(1/2) = 2`.

* **The printed limits.** Theorem 3.2 sets `L_t = inf{τ : V_t(τ) ≥ 2/α}` and
  `U_t = 1 − inf{1 − τ : V_t(1 − τ) ≥ 2/α}`. Since `V_t` is antitone (`VFun_antitone`), the set
  `{c : V_t(c) ≥ 2/α}` is a down-set; in the design `Y(1) ≡ 1`, `Y(0) ≡ −1`, `p ≡ 1/2` it is
  unbounded below, so the literal `L_t` is `−∞` (and `U_t = 1 − L_t = +∞`): the whole line, which
  covers trivially. `Kummer.lean` proves this for every design (`not_bddBelow_VFun_ge`). Under
  the evident intent, `L'_t = inf{c : V_t(c) < 2/α}`, the mirrored upper limit `U'_t = 1 − L'_t`
  is at most `3/2`, below the true running mean `τ̄_t = 2` on every assignment path
  (`mirrorDesign_upper_limit_fails`; the proof takes `t = ⌈500/α⌉`). The substitution
  `τ ↦ 1 − τ` is the `[0, 1]`-valued mirror of Waudby-Smith and Ramdas; here the right
  mirror negates `τ̂` (`measure_exists_VFun_ge_or_neg_le` in `GammaMixture`).
* **The `limsup` bound.** With `Y_1(1) = 0`, `Y_1(0) = 64/α` and all later outcomes `0`
  (Assumption 2.2 holds with `M = 1`), on `{W_1 = 1}` the mixture at the truth is
  `V_1(τ̄_1) ≥ e^{16/α}/8 ≥ 2/α`, so even the corrected sequence misses with probability
  at least `1/2 > α` for `α < 1/2` (`gammaMixture_limsup_counterexample`).

Estimates used: for `δ = 1` the density is `e^{λ−1}/γ(1, 1) ≥ e^{λ−1} ≥ λ`; on
`[2/5, 1/2]`, `log(1 − λ) ≥ −2λ`, so the exponent `t((9/4)λ + log(1 − λ)) ≥ t/10`.
-/
module

public import ExperimentLib.Papers.HamBojinovLindon.GammaMixture
public import ExperimentLib.Papers.HamBojinovLindon.Witness

@[expose] public section

open MeasureTheory Set Real Finset Filter

namespace ExperimentLib
namespace HamBojinovLindon

open Probability

lemma gammaLower_one_le : gammaLower 1 ≤ 1 := by
  unfold gammaLower
  have h : ∫ v in (0 : ℝ)..1, Real.exp (-v) * v ^ ((1 : ℝ) - 1) ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_gammaKernel one_pos 0 1) intervalIntegrable_const fun v hv => ?_
    rw [sub_self, Real.rpow_zero, mul_one]
    exact Real.exp_le_one_iff.2 (by linarith [hv.1])
  simpa using h

/-- For `δ = 1`, `f(λ) = e^{λ − 1}/γ(1, 1) ≥ e^{λ − 1}`. -/
lemma gammaDensity_one_ge {l : ℝ} : Real.exp (l - 1) ≤ gammaDensity 1 l := by
  have hγ := gammaLower_pos one_pos
  have h1 : gammaDensity 1 l = Real.exp (l - 1) / gammaLower 1 := by
    simp only [gammaDensity, Real.one_rpow, sub_self, Real.rpow_zero, one_mul, mul_one, neg_sub]
  rw [h1]
  exact le_div_self (Real.exp_pos _).le hγ gammaLower_one_le

lemma gammaDensity_one_ge_self (l : ℝ) : l ≤ gammaDensity 1 l := by
  have h1 := gammaDensity_one_ge (l := l)
  have h2 := Real.add_one_le_exp (l - 1)
  linarith

/-- `V_t` in the design `Y(1) ≡ 1`, `Y(0) ≡ −1`, `p ≡ 1/2`: `δ = 1`, `m = 2`, `∑ τ̂ = 2t`,
`S_t = 4t`. -/
noncomputable def Vmir (t : ℕ) (c : ℝ) : ℝ := VFun 1 2 (2 * t) (4 * t) t c

lemma Vmir_antitone (t : ℕ) : Antitone (Vmir t) :=
  VFun_antitone one_pos two_pos (by positivity) t

lemma Vmir_ge (t : ℕ) : Real.exp (t / 10) / 25 ≤ Vmir t (-1 / 2) := by
  have hsub : Icc (2 / 5 : ℝ) (1 / 2) ⊆ Ioo 0 1 := fun l hl =>
    ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have hint := integrableOn_VFun (δ := 1) (m := 2) (sumHat := 2 * t) (S := 4 * t) one_pos
    two_pos (by positivity) t (-1 / 2)
  have hpt : ∀ l ∈ Icc (2 / 5 : ℝ) (1 / 2), 2 / 5 * Real.exp (t / 10) ≤
      gammaDensity 1 l *
        Real.exp (l * (2 * t - t * (-1 / 2)) / 2 + fanPsi l * (4 * t) / 2 ^ 2) := by
    intro l hl
    have hl0 : 0 < l := by linarith [hl.1]
    have hx : 0 < 1 - l := by linarith [hl.2]
    have hf : 2 / 5 ≤ gammaDensity 1 l := le_trans hl.1 (gammaDensity_one_ge_self l)
    have hlog : -(2 * l) ≤ Real.log (1 - l) := by
      have h1 := Real.one_sub_inv_le_log_of_pos hx
      have h2 : (1 - l)⁻¹ ≤ 1 + 2 * l := by
        rw [inv_eq_one_div, div_le_iff₀ hx]
        nlinarith [mul_nonneg hl0.le (by linarith [hl.2] : (0 : ℝ) ≤ 1 - 2 * l)]
      linarith
    have hE : (t : ℝ) / 10 ≤ l * (2 * t - t * (-1 / 2)) / 2 + fanPsi l * (4 * t) / 2 ^ 2 := by
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have e : l * (2 * t - t * (-1 / 2)) / 2 + fanPsi l * (4 * t) / 2 ^ 2 =
          t * (9 / 4 * l + Real.log (1 - l)) := by
        unfold fanPsi; ring
      rw [e]
      have h3 : 1 / 10 ≤ 9 / 4 * l + Real.log (1 - l) := by linarith [hl.1]
      nlinarith
    exact mul_le_mul hf (Real.exp_le_exp.2 hE) (Real.exp_pos _).le (by linarith)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun l => gammaDensity 1 l *
      Real.exp (l * (2 * t - t * (-1 / 2)) / 2 + fanPsi l * (4 * t) / 2 ^ 2) :=
    (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun l hl =>
      mul_nonneg (gammaDensity_pos one_pos hl.2).le (Real.exp_pos _).le)
  calc Real.exp (t / 10) / 25 = ∫ _ in Icc (2 / 5 : ℝ) (1 / 2), 2 / 5 * Real.exp (t / 10) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
        ring
    _ ≤ ∫ l in Icc (2 / 5 : ℝ) (1 / 2), gammaDensity 1 l *
          Real.exp (l * (2 * t - t * (-1 / 2)) / 2 + fanPsi l * (4 * t) / 2 ^ 2) :=
        setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) (hint.mono_set hsub)
          measurableSet_Icc hpt
    _ ≤ ∫ l in Ioo (0 : ℝ) 1, gammaDensity 1 l *
          Real.exp (l * (2 * t - t * (-1 / 2)) / 2 + fanPsi l * (4 * t) / 2 ^ 2) :=
        setIntegral_mono_set hint hnn (Eventually.of_forall fun x hx => hsub hx)
    _ = Vmir t (-1 / 2) := by
        simp only [Vmir, VFun]

lemma Vmir_two_le (t : ℕ) : Vmir t 2 ≤ 1 := by
  unfold Vmir VFun
  calc _ ≤ ∫ l in Ioo (0 : ℝ) 1, gammaDensity 1 l := by
        refine setIntegral_mono_on (integrableOn_VFun one_pos two_pos (by positivity) t 2)
          (integrableOn_gammaDensity one_pos) measurableSet_Ioo fun l hl => ?_
        have hE : l * (2 * t - t * 2) / 2 + fanPsi l * (4 * t) / 2 ^ 2 ≤ 0 := by
          have e : l * (2 * t - t * 2) / 2 + fanPsi l * (4 * t) / 2 ^ 2 = t * fanPsi l := by
            ring
          rw [e]
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg t) (fanPsi_nonpos hl.2)
        calc gammaDensity 1 l * Real.exp (l * (2 * t - t * 2) / 2 + fanPsi l * (4 * t) / 2 ^ 2)
            ≤ gammaDensity 1 l * 1 :=
              mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 hE)
                (gammaDensity_pos one_pos hl.2).le
          _ = gammaDensity 1 l := mul_one _
    _ = 1 := integral_gammaDensity one_pos

/-- The deterministic core of the mirror counterexample. For some `t ≥ 1` (the proof takes
`t = ⌈500/α⌉`): every `c ≤ −1/2` has
`V_t(c) ≥ 2/α`, so `{c : V_t(c) ≥ 2/α}` is unbounded below (the literal `L_t` is `−∞`); the true
mean `2` has `V_t(2) < 2/α`; and the mirrored limit `1 − inf{c : V_t(c) < 2/α}` is below `2`. -/
theorem Vmir_counterexample {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ t : ℕ, 0 < t ∧
      (∀ c ≤ -1 / 2, 2 / α ≤ Vmir t c) ∧
      ¬ BddBelow {c | 2 / α ≤ Vmir t c} ∧
      Vmir t 2 < 2 / α ∧
      1 - sInf {c | Vmir t c < 2 / α} < 2 := by
  set t := ⌈500 / α⌉₊ with ht_def
  have ht : 500 / α ≤ (t : ℝ) := Nat.le_ceil _
  have htpos : 0 < t := Nat.ceil_pos.2 (by positivity)
  have hbig : 2 / α ≤ Vmir t (-1 / 2) := by
    refine le_trans ?_ (Vmir_ge t)
    have h1 : 50 / α ≤ (t : ℝ) / 10 := by
      have e : 50 / α = 500 / α / 10 := by ring
      rw [e]
      exact div_le_div_of_nonneg_right ht (by norm_num)
    have h2 := Real.add_one_le_exp ((t : ℝ) / 10)
    have h3 : 50 / α ≤ Real.exp (t / 10) := by linarith
    calc 2 / α = 50 / α / 25 := by ring
      _ ≤ Real.exp (t / 10) / 25 := div_le_div_of_nonneg_right h3 (by norm_num)
  have hlow : ∀ c ≤ -1 / 2, 2 / α ≤ Vmir t c := fun c hc => hbig.trans (Vmir_antitone t hc)
  have htwo : Vmir t 2 < 2 / α := by
    have h1 := Vmir_two_le t
    have h2 : 1 < 2 / α := by rw [lt_div_iff₀ hα0]; linarith
    linarith
  refine ⟨t, htpos, hlow, ?_, htwo, ?_⟩
  · rintro ⟨b, hb⟩
    have hmem : min b (-1 / 2) - 1 ∈ {c | 2 / α ≤ Vmir t c} :=
      hlow _ (by linarith [min_le_right b (-1 / 2)])
    have := hb hmem
    linarith [min_le_left b (-1 / 2)]
  · have hne : ({c | Vmir t c < 2 / α} : Set ℝ).Nonempty := ⟨2, htwo⟩
    have hge : -1 / 2 ≤ sInf {c | Vmir t c < 2 / α} := by
      refine le_csInf hne fun c hc => ?_
      by_contra h
      exact absurd (hlow c (not_le.1 h).le) (not_le.2 hc)
    linarith

/-- The design `Y(1) ≡ 1`, `Y(0) ≡ −1`, `p ≡ 1/2` (so `M = 1`, `p_min = 1/2`, `m = 2`). -/
noncomputable def mirrorDesign : SeqDesign coinP coinFilt :=
  coinDesign (fun _ => 1) (fun _ => -1)

lemma mirrorDesign_bounded : mirrorDesign.Bounded 2 :=
  coinDesign_bounded (fun _ => by norm_num) (fun _ => by norm_num)

lemma mirrorDesign_tauHat (n : ℕ) (ω : ℕ → Bool) : mirrorDesign.tauHat n ω = 2 := by
  simp only [mirrorDesign, coinDesign, SeqDesign.tauHat]
  split_ifs <;> norm_num

lemma mirrorDesign_tau (n : ℕ) (ω : ℕ → Bool) : mirrorDesign.tau n ω = 2 := by
  simp only [mirrorDesign, coinDesign, SeqDesign.tau]
  norm_num

lemma mirrorDesign_sigmaHatSq (n : ℕ) (ω : ℕ → Bool) : mirrorDesign.sigmaHatSq n ω = 4 := by
  simp only [mirrorDesign, coinDesign, SeqDesign.sigmaHatSq]
  split_ifs <;> norm_num

/-- **Theorem 3.2 fails under its intended reading.** In `mirrorDesign` (every hypothesis holds,
with `δ = 1`, `m = 2`), at some `t ≥ 1` and on every assignment path: the set
`{c : V_t(c) ≥ 2/α}` whose infimum the paper calls `L_t` is unbounded below, and the mirrored
upper limit `1 − inf{c : V_t(c) < 2/α}` is below the true running mean `τ̄_t`. So the literal
interval is the whole line (`L_t = −∞`), and with `L_t` read as `inf{c : V_t(c) < 2/α}` the
printed mirror `1 − L_t` misses on every path. -/
theorem mirrorDesign_upper_limit_fails {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    mirrorDesign.Bounded 2 ∧ ∃ t : ℕ, 0 < t ∧ ∀ ω : ℕ → Bool,
      ¬ BddBelow {c | 2 / α ≤
        VFun 1 2 (∑ j ∈ range t, mirrorDesign.tauHat j ω) (mirrorDesign.S t ω) t c} ∧
      1 - sInf {c | VFun 1 2 (∑ j ∈ range t, mirrorDesign.tauHat j ω) (mirrorDesign.S t ω) t c
          < 2 / α} < (∑ j ∈ range t, mirrorDesign.tau j ω) / t := by
  obtain ⟨t, htpos, -, hbdd, -, hU⟩ := Vmir_counterexample hα0 hα1
  refine ⟨mirrorDesign_bounded, t, htpos, fun ω => ?_⟩
  have ht : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 htpos.ne'
  have h1 : ∑ j ∈ range t, mirrorDesign.tauHat j ω = 2 * t := by
    simp [mirrorDesign_tauHat, mul_comm]
  have h2 : mirrorDesign.S t ω = 4 * t := by
    simp [SeqDesign.S, mirrorDesign_sigmaHatSq, mul_comm]
  have h3 : (∑ j ∈ range t, mirrorDesign.tau j ω) / t = 2 := by
    simp only [mirrorDesign_tau, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [h1, h2, h3]
  exact ⟨hbdd, hU⟩

/-- The design of the second counterexample: `Y_1(1) = 0`, `Y_1(0) = 64/α`, then all zero. -/
noncomputable def limsupDesignGamma (α : ℝ) : SeqDesign coinP coinFilt :=
  coinDesign (fun _ => 0) (fun n => if n = 0 then 64 / α else 0)

lemma VFun_limsup_ge {B : ℝ} (hB : 0 ≤ B) :
    Real.exp (B / 4) / 8 ≤ VFun 1 2 0 0 1 (-B) := by
  have hsub : Icc (1 / 2 : ℝ) (3 / 4) ⊆ Ioo 0 1 := fun l hl =>
    ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have hint := integrableOn_VFun (δ := 1) (m := 2) (sumHat := 0) (S := 0) one_pos two_pos le_rfl
    1 (-B)
  have hpt : ∀ l ∈ Icc (1 / 2 : ℝ) (3 / 4), 1 / 2 * Real.exp (B / 4) ≤
      gammaDensity 1 l * Real.exp (l * (0 - ((1 : ℕ) : ℝ) * (-B)) / 2 + fanPsi l * 0 / 2 ^ 2) := by
    intro l hl
    have hf : 1 / 2 ≤ gammaDensity 1 l := le_trans hl.1 (gammaDensity_one_ge_self l)
    have hE : B / 4 ≤ l * (0 - ((1 : ℕ) : ℝ) * (-B)) / 2 + fanPsi l * 0 / 2 ^ 2 := by
      have e : l * (0 - ((1 : ℕ) : ℝ) * (-B)) / 2 + fanPsi l * 0 / 2 ^ 2 = l * B / 2 := by
        push_cast; ring
      rw [e]
      nlinarith [hl.1]
    exact mul_le_mul hf (Real.exp_le_exp.2 hE) (Real.exp_pos _).le (by linarith)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun l => gammaDensity 1 l *
      Real.exp (l * (0 - ((1 : ℕ) : ℝ) * (-B)) / 2 + fanPsi l * 0 / 2 ^ 2) :=
    (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun l hl =>
      mul_nonneg (gammaDensity_pos one_pos hl.2).le (Real.exp_pos _).le)
  calc Real.exp (B / 4) / 8 = ∫ _ in Icc (1 / 2 : ℝ) (3 / 4), 1 / 2 * Real.exp (B / 4) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
        ring
    _ ≤ ∫ l in Icc (1 / 2 : ℝ) (3 / 4), gammaDensity 1 l *
          Real.exp (l * (0 - ((1 : ℕ) : ℝ) * (-B)) / 2 + fanPsi l * 0 / 2 ^ 2) :=
        setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) (hint.mono_set hsub)
          measurableSet_Icc hpt
    _ ≤ ∫ l in Ioo (0 : ℝ) 1, gammaDensity 1 l *
          Real.exp (l * (0 - ((1 : ℕ) : ℝ) * (-B)) / 2 + fanPsi l * 0 / 2 ^ 2) :=
        setIntegral_mono_set hint hnn (Eventually.of_forall fun x hx => hsub hx)
    _ = VFun 1 2 0 0 1 (-B) := rfl

/-- **Theorem 3.2 fails under Assumption 2.2 as printed (`limsup` bound), even read as
corrected.** The outcomes are bounded by `M = 1` from the second draw on, the propensity is
`1/2` (`m = 2`), and with `δ = 1` the true running mean is rejected at `t = 1`,
`V_1(τ̄_1) ≥ 2/α`, with probability at least `1/2`; the statement gives `> α`. -/
theorem gammaMixture_limsup_counterexample {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    (∀ n, 1 ≤ n → ∀ ω, |(limsupDesignGamma α).a n ω| ≤ 1 ∧ |(limsupDesignGamma α).b n ω| ≤ 1) ∧
    (∀ n ω, (limsupDesignGamma α).p n ω = 1 / 2) ∧
    ENNReal.ofReal α < coinP {ω | ∃ n : ℕ, 0 < n ∧
      2 / α ≤ VFun 1 2 (∑ j ∈ range n, (limsupDesignGamma α).tauHat j ω)
        ((limsupDesignGamma α).S n ω) n ((∑ j ∈ range n, (limsupDesignGamma α).tau j ω) / n)} := by
  refine ⟨fun n hn ω => ?_, fun _ _ => rfl, ?_⟩
  · have : n ≠ 0 := by omega
    show |(0 : ℝ)| ≤ 1 ∧ |(if n = 0 then 64 / α else 0 : ℝ)| ≤ 1
    simp [this]
  have hsub : {ω : ℕ → Bool | ω 0 = true} ⊆ {ω | ∃ n : ℕ, 0 < n ∧
      2 / α ≤ VFun 1 2 (∑ j ∈ range n, (limsupDesignGamma α).tauHat j ω)
        ((limsupDesignGamma α).S n ω) n ((∑ j ∈ range n, (limsupDesignGamma α).tau j ω) / n)} := by
    intro ω hω
    refine ⟨1, one_pos, ?_⟩
    have hω' : ω 0 = true := hω
    have hS : (limsupDesignGamma α).S 1 ω = 0 := by
      simp [SeqDesign.S, SeqDesign.sigmaHatSq, limsupDesignGamma, coinDesign, hω']
    have hth : (∑ j ∈ range 1, (limsupDesignGamma α).tauHat j ω) = 0 := by
      simp [SeqDesign.tauHat, limsupDesignGamma, coinDesign, hω']
    have ht : (∑ j ∈ range 1, (limsupDesignGamma α).tau j ω) / ((1 : ℕ) : ℝ) = -(64 / α) := by
      simp [SeqDesign.tau, limsupDesignGamma, coinDesign]
    rw [hS, hth, ht]
    refine le_trans ?_ (VFun_limsup_ge (by positivity))
    have h2 := Real.add_one_le_exp (64 / α / 4)
    have e : 64 / α / 4 = 8 * (2 / α) := by ring
    rw [e] at h2 ⊢
    have h3 : 0 < 2 / α := by positivity
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    linarith
  calc ENNReal.ofReal α < ENNReal.ofReal (1 / 2) :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hα1
    _ = coinP {ω : ℕ → Bool | ω 0 = true} := by
        rw [coin_prob_true, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    _ ≤ _ := measure_mono hsub

end HamBojinovLindon
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.HamBojinovLindon

@[deprecated (since := "2026-12-13")] alias thm_3_2_mirror_fails := mirrorDesign_upper_limit_fails
@[deprecated (since := "2026-12-13")] alias limsupDesign32 := limsupDesignGamma
@[deprecated (since := "2026-12-13")]
alias thm_3_2_limsup_counterexample := gammaMixture_limsup_counterexample

end ExperimentLib.HamBojinovLindon
