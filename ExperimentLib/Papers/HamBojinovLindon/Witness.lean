/-
A concrete probability space for the sequential designs of Ham, Lindon, Tingley and Bojinov
(arXiv:2210.08639v4): i.i.d. fair coins `ω : ℕ → Bool` under `Measure.infinitePi`, with the
filtration `𝒢 n = σ(ω 0, …, ω (n − 1))` and `W n ω = ω n`.

* `coin_condExp`: `P(ω n = true | 𝒢 n) = 1/2` (independence of the coordinates).
* `coinDesign a b`: the Bernoulli(1/2) design with deterministic potential outcomes `a n`, `b n`;
  `coinDesign_bounded` gives `Bounded 2` (`m = M/p_min = 1/(1/2)`) when `|a|, |b| ≤ 1`, so
  every hypothesis of `measure_fanWidth_le_abs_devSum_le`, `measure_fanWidth_div_le_abs_mean_le` and
  `measure_exists_VFun_ge_or_neg_le` is satisfiable (`coinDesign_fanWidth_bound`).
* `fanWidth_limsup_counterexample`: Assumption 2.2 bounds the outcomes only in `limsup`. With
  `M = 1` and `p ≡ 1/2` (so `m = 2`), take `Y_1(1) = 0`, `Y_1(0) = 12/α` and all later outcomes
  `0`. On `{W_1 = 1}` (probability `1/2`), `τ̂_1 = 0`, `τ_1 = −12/α`, `S_1 = 0`, and Theorem C.1's
  half-width at `t = 1` is `6 log(2/α) < 12/α`: the sequence misses with probability at least
  `1/2 > α` whenever `α < 1/2`. The theorems need the bound at every time (`Bounded`).
* `fanProc_limsup_counterexample`: under the same `limsup` bound eq. (13) fails too. For every
  `λ ∈ (0, 1)`, with `Y_1(0) = 4/λ` and all other outcomes `0`, the process of eq. (13) has
  `E M_1 ≥ e²/2 > 1 = M_0`, so it is not a supermartingale.
-/
module

public import ExperimentLib.Probability.FairCoin
public import ExperimentLib.Papers.HamBojinovLindon.Supermartingale
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ConditionalExpectation

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Finset

namespace ExperimentLib
namespace HamBojinovLindon

open Probability

/-- I.i.d. fair coins. -/
noncomputable def coinP : Measure (ℕ → Bool) := Measure.infinitePi fun _ => fairCoin

instance : IsProbabilityMeasure coinP := by
  unfold coinP
  infer_instance

/-- The σ-algebra of the `i`-th coin. -/
abbrev coinσ (i : ℕ) : MeasurableSpace (ℕ → Bool) :=
  MeasurableSpace.comap (fun ω : ℕ → Bool => ω i) inferInstance

lemma coinσ_le (i : ℕ) : coinσ i ≤ MeasurableSpace.pi := (measurable_pi_apply i).comap_le

/-- `𝒢 n = σ(ω 0, …, ω (n − 1))`. -/
def coinFilt : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) where
  seq n := ⨆ i ∈ Set.Iio n, coinσ i
  mono' := fun _ _ h => biSup_mono fun _ hi => lt_of_lt_of_le hi h
  le' _ := iSup₂_le fun i _ => coinσ_le i

lemma coinσ_le_filt {i n : ℕ} (h : i < n) : coinσ i ≤ coinFilt n :=
  le_iSup₂ (f := fun j (_ : j ∈ Set.Iio n) => coinσ j) i h

lemma coin_iIndep : iIndep coinσ coinP := by
  have h := iIndepFun_infinitePi (P := fun _ : ℕ => fairCoin) (X := fun _ (b : Bool) => b)
    (fun _ => measurable_id)
  rw [iIndepFun_iff_iIndep] at h
  exact h

lemma coin_indep (n : ℕ) : Indep (coinσ n) (coinFilt n) coinP := by
  have h := indep_iSup_of_disjoint coinσ_le coin_iIndep (S := {n}) (T := Set.Iio n)
    (Set.disjoint_singleton_left.2 (lt_irrefl n))
  rw [_root_.iSup_singleton] at h
  exact h

lemma coin_integral (n : ℕ) :
    ∫ ω : ℕ → Bool, (if ω n then (1 : ℝ) else 0) ∂coinP = 1 / 2 := by
  have hmap : coinP.map (fun ω : ℕ → Bool => ω n) = fairCoin :=
    Measure.infinitePi_map_eval (fun _ => fairCoin) n
  have h := integral_map (μ := coinP) (measurable_pi_apply n).aemeasurable
    (f := fun b : Bool => if b then (1 : ℝ) else 0)
    (measurable_of_countable _).aestronglyMeasurable
  rw [← h, hmap, integral_fairCoin]
  norm_num

/-- `P(W_n = 1 | 𝒢 n) = 1/2`. -/
lemma coin_condExp (n : ℕ) :
    coinP[fun ω : ℕ → Bool => if ω n then (1 : ℝ) else 0 | coinFilt n] =ᵐ[coinP]
      fun _ => (1 / 2 : ℝ) := by
  have hm : Measurable[coinσ n] (fun ω : ℕ → Bool => ω n) := comap_measurable _
  have hf : StronglyMeasurable[coinσ n] (fun ω : ℕ → Bool => if ω n then (1 : ℝ) else 0) :=
    ((measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else 0)).comp
      hm).stronglyMeasurable
  refine (condExp_indep_eq (coinσ_le n) (coinFilt.le n) hf (coin_indep n)).trans ?_
  exact Eventually.of_forall fun _ => coin_integral n

lemma coin_prob_true (n : ℕ) : coinP {ω | ω n = true} = 2⁻¹ := by
  have hmap : coinP.map (fun ω : ℕ → Bool => ω n) = fairCoin :=
    Measure.infinitePi_map_eval (fun _ => fairCoin) n
  have : {ω : ℕ → Bool | ω n = true} = (fun ω : ℕ → Bool => ω n) ⁻¹' {true} := rfl
  rw [this, ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton true), hmap,
    fairCoin_singleton true]

/-- The Bernoulli(1/2) design with deterministic potential outcomes `a n` (treatment) and
`b n` (control). -/
noncomputable def coinDesign (a b : ℕ → ℝ) : SeqDesign coinP coinFilt where
  W n ω := ω n
  p _ _ := 1 / 2
  a n _ := a n
  b n _ := b n
  ε := 1 / 2
  ε_pos := by norm_num
  p_ge _ _ := le_rfl
  p_le _ _ := by norm_num
  C n := |a n| + |b n|
  a_le n _ := le_add_of_nonneg_right (abs_nonneg _)
  b_le n _ := le_add_of_nonneg_left (abs_nonneg _)
  W_meas n := (comap_measurable (fun ω : ℕ → Bool => ω n)).mono
    (coinσ_le_filt (Nat.lt_succ_self n)) le_rfl
  p_meas _ := stronglyMeasurable_const
  a_meas _ := stronglyMeasurable_const
  b_meas _ := stronglyMeasurable_const
  prop n := coin_condExp n

lemma coinDesign_bounded {a b : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1) (hb : ∀ n, |b n| ≤ 1) :
    (coinDesign a b).Bounded 2 := by
  intro n ω
  show |a n| ≤ 2 * (1 / 2) ∧ |b n| ≤ 2 * (1 - 1 / 2)
  norm_num
  exact ⟨ha n, hb n⟩

/-- Non-vacuity of Theorem C.1 (and of Theorem 3.2): the design with `Y(1) ≡ 1`, `Y(0) ≡ 0`,
`p ≡ 1/2` satisfies every hypothesis with `m = 2`, and the conclusion holds. -/
theorem coinDesign_fanWidth_bound {α : ℝ} (hα : 0 < α) :
    (coinDesign (fun _ => 1) (fun _ => 0)).Bounded 2 ∧
    coinP {ω | ∃ n : ℕ, 0 < n ∧ fanWidth 2 α ((coinDesign (fun _ => 1) (fun _ => 0)).S n ω) / n ≤
      |(∑ j ∈ range n, (coinDesign (fun _ => 1) (fun _ => 0)).tauHat j ω) / n -
        (∑ j ∈ range n, (coinDesign (fun _ => 1) (fun _ => 0)).tau j ω) / n|} ≤
      ENNReal.ofReal α := by
  have hb : (coinDesign (fun _ => 1) (fun _ => 0)).Bounded 2 :=
    coinDesign_bounded (fun _ => by norm_num) (fun _ => by norm_num)
  exact ⟨hb, SeqDesign.measure_fanWidth_div_le_abs_mean_le (by norm_num) hb hα⟩

/-- The design of the `limsup` counterexample: `Y_1(1) = 0`, `Y_1(0) = 12/α`, then all zero. -/
noncomputable def limsupDesign (α : ℝ) : SeqDesign coinP coinFilt :=
  coinDesign (fun _ => 0) (fun n => if n = 0 then 12 / α else 0)

/-- **Theorem C.1 fails under Assumption 2.2 as printed (`limsup` bound).** The outcomes are
bounded by `M = 1` from the second draw on (so `limsup |Y| ≤ 1`), the propensity is `1/2`
(`p_min = 1/2`, `m = M/p_min = 2`), yet the sequence misses at `t = 1` with probability at
least `1/2`, which exceeds `α` for `α < 1/2`; the statement gives `> α`. -/
theorem fanWidth_limsup_counterexample {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    (∀ n, 1 ≤ n → ∀ ω, |(limsupDesign α).a n ω| ≤ 1 ∧ |(limsupDesign α).b n ω| ≤ 1) ∧
    (∀ n ω, (limsupDesign α).p n ω = 1 / 2) ∧
    ENNReal.ofReal α < coinP {ω | ∃ n : ℕ, 0 < n ∧
      fanWidth 2 α ((limsupDesign α).S n ω) / n ≤
        |(∑ j ∈ range n, (limsupDesign α).tauHat j ω) / n -
          (∑ j ∈ range n, (limsupDesign α).tau j ω) / n|} := by
  refine ⟨fun n hn ω => ?_, fun _ _ => rfl, ?_⟩
  · have : n ≠ 0 := by omega
    show |(0 : ℝ)| ≤ 1 ∧ |(if n = 0 then 12 / α else 0 : ℝ)| ≤ 1
    simp [this]
  have hsub : {ω : ℕ → Bool | ω 0 = true} ⊆ {ω | ∃ n : ℕ, 0 < n ∧
      fanWidth 2 α ((limsupDesign α).S n ω) / n ≤
        |(∑ j ∈ range n, (limsupDesign α).tauHat j ω) / n -
          (∑ j ∈ range n, (limsupDesign α).tau j ω) / n|} := by
    intro ω hω
    refine ⟨1, one_pos, ?_⟩
    have hω' : ω 0 = true := hω
    have hS : (limsupDesign α).S 1 ω = 0 := by
      simp [SeqDesign.S, SeqDesign.sigmaHatSq, limsupDesign, coinDesign, hω']
    have hth : (∑ j ∈ range 1, (limsupDesign α).tauHat j ω) = 0 := by
      simp [SeqDesign.tauHat, limsupDesign, coinDesign, hω']
    have ht : (∑ j ∈ range 1, (limsupDesign α).tau j ω) = -(12 / α) := by
      simp [SeqDesign.tau, limsupDesign, coinDesign]
    rw [hS, hth, ht]
    have hlog : Real.log (2 / α) ≤ 2 / α := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 / α)
      linarith
    have hpos : 0 < 12 / α := by positivity
    simp only [fanWidth, Nat.cast_one, div_one, zero_mul, add_zero, zero_sub, abs_neg,
      abs_of_pos hpos]
    have : 12 / α = 6 * (2 / α) := by ring
    rw [this]
    norm_num
    linarith
  calc ENNReal.ofReal α < ENNReal.ofReal (1 / 2) :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hα1
    _ = coinP {ω : ℕ → Bool | ω 0 = true} := by
        rw [coin_prob_true, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    _ ≤ _ := measure_mono hsub

/-- The design of eq. (13)'s counterexample: `Y_1(1) = 0`, `Y_1(0) = 4/λ`, then all zero. -/
noncomputable def limsupDesignFan (l : ℝ) : SeqDesign coinP coinFilt :=
  coinDesign (fun _ => 0) (fun n => if n = 0 then 4 / l else 0)

/-- **Eq. (13) fails under Assumption 2.2 as printed (`limsup` bound).** For every `λ ∈ (0, 1)`
the outcomes of `limsupDesignFan λ` are bounded by `M = 1` from the second draw on and `p ≡ 1/2`
(so `m = 2`), yet eq. (13)'s process is not a supermartingale: its mean at `t = 1` is at least
`e²/2 > 1`, its value at `t = 0`. -/
theorem fanProc_limsup_counterexample {l : ℝ} (hl0 : 0 < l) (_hl1 : l < 1) :
    (∀ n, 1 ≤ n → ∀ ω, |(limsupDesignFan l).a n ω| ≤ 1 ∧ |(limsupDesignFan l).b n ω| ≤ 1) ∧
    (∀ n ω, (limsupDesignFan l).p n ω = 1 / 2) ∧
    ¬ Supermartingale ((limsupDesignFan l).fanProc 2 l) coinFilt coinP := by
  refine ⟨fun n hn ω => ?_, fun _ _ => rfl, fun h => ?_⟩
  · have : n ≠ 0 := by omega
    show |(0 : ℝ)| ≤ 1 ∧ |(if n = 0 then 4 / l else 0 : ℝ)| ≤ 1
    simp [this]
  have hmean := h.setIntegral_le (Nat.zero_le 1) (s := Set.univ) MeasurableSet.univ
  have h0 : ∀ ω, (limsupDesignFan l).fanProc 2 l 0 ω = 1 := fun ω => by
    simp [SeqDesign.fanProc, SeqDesign.devSum, SeqDesign.S]
  simp only [h0, integral_const, Measure.restrict_univ, probReal_univ,
    smul_eq_mul, mul_one] at hmean
  have hA : MeasurableSet {ω : ℕ → Bool | ω 0 = true} :=
    (measurable_pi_apply (X := fun _ : ℕ => Bool) 0) (measurableSet_singleton true)
  have h1 : ∀ ω ∈ {ω : ℕ → Bool | ω 0 = true},
      (limsupDesignFan l).fanProc 2 l 1 ω = Real.exp 2 := fun ω hω => by
    have hω' : ω 0 = true := hω
    have hS : (limsupDesignFan l).S 1 ω = 0 := by
      simp [SeqDesign.S, SeqDesign.sigmaHatSq, limsupDesignFan, coinDesign, hω']
    have hd : (limsupDesignFan l).devSum 1 ω = 4 / l := by
      simp [SeqDesign.devSum, SeqDesign.tauHat, SeqDesign.tau, limsupDesignFan, coinDesign, hω']
    rw [SeqDesign.fanProc, hS, hd]
    congr 1
    field_simp
    norm_num
  have h2 : Real.exp 2 / 2 ≤ ∫ ω, (limsupDesignFan l).fanProc 2 l 1 ω ∂coinP := by
    calc Real.exp 2 / 2 = ∫ _ in {ω : ℕ → Bool | ω 0 = true}, Real.exp 2 ∂coinP := by
          rw [setIntegral_const, measureReal_def, coin_prob_true]
          simp
          ring
      _ = ∫ ω in {ω : ℕ → Bool | ω 0 = true}, (limsupDesignFan l).fanProc 2 l 1 ω ∂coinP :=
          (setIntegral_congr_fun hA h1).symm
      _ ≤ ∫ ω, (limsupDesignFan l).fanProc 2 l 1 ω ∂coinP :=
          setIntegral_le_integral (h.integrable 1)
            (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have h3 := Real.add_one_le_exp 2
  linarith

end HamBojinovLindon
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.HamBojinovLindon

@[deprecated (since := "2026-12-13")] alias coinDesign_C1 := coinDesign_fanWidth_bound
@[deprecated (since := "2026-12-13")]
alias thm_C1_limsup_counterexample := fanWidth_limsup_counterexample

end ExperimentLib.HamBojinovLindon
