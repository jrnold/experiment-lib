/-
The Fan supermartingale and Theorem C.1 of Ham, Lindon, Tingley and Bojinov
(arXiv:2210.08639v4, Appendix C).

* `SeqDesign.Bounded m`: `|Y(1)| ≤ m p` and `|Y(0)| ≤ m(1 − p)` at every draw, i.e. both values
  of `τ̂` lie in `[−m, m]`. It follows from the paper's `|Y| ≤ M` and `p_min ≤ p ≤ 1 − p_min`
  with `m = M/p_min` (`bounded_of_paper`), when the bound holds at every time (a supremum), not
  only in the limit as Assumption 2.2 states.
* `fanProc m l n = exp(l ∑_{j<n}(τ̂_j − τ_j)/m + ψ(l) S_n/m²)` with `S_n = ∑_{j<n} σ̂²_j`, and
  `fanProc_supermartingale`: for `l ∈ [0, 1)` it is a nonnegative supermartingale with initial
  value `1`, from Theorem 2.1, `σ̂² = τ̂²` and `fan_two_point`.
* Theorem C.1: `measure_fanWidth_le_devSum_le` (one side, level `α/2`, Ville's inequality from the
  library), `measure_fanWidth_le_abs_devSum_le` (two sides, level `α`) and
  `measure_fanWidth_div_le_abs_mean_le` (the printed form: the running mean of `τ̂` plus or minus
  `(m(m+1)/t) log(2/α) + (S_t/t) c_m` covers the running mean `τ̄_t` of the CTE for all `t ≥ 1`
  simultaneously with probability at least `1 − α`).
-/
module

public import ExperimentLib.Probability.FanGramaLiu
public import ExperimentLib.Papers.HamBojinovLindon.Setting
public import ExperimentLib.Probability.Martingale.Ville

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter

namespace ExperimentLib
namespace HamBojinovLindon

open Probability

open Probability.Martingale

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}

/-- `c_m = ((m + 1)/m) log(1 + 1/m) − 1/m`, the coefficient of `S_t/t` in Theorem C.1. -/
noncomputable def cm (m : ℝ) : ℝ := (m + 1) / m * Real.log (1 + 1 / m) - 1 / m

/-- Theorem C.1's half-width times `t`: `m(m + 1) log(2/α) + S_t c_m`. -/
noncomputable def fanWidth (m α S : ℝ) : ℝ := m * (m + 1) * Real.log (2 / α) + S * cm m

/-- `ψ(1/(m + 1)) = 1/(m + 1) − log(1 + 1/m)`. -/
lemma fanPsi_inv_succ {m : ℝ} (hm : 0 < m) :
    fanPsi (1 / (m + 1)) = 1 / (m + 1) - Real.log (1 + 1 / m) := by
  have h : 1 - 1 / (m + 1) = (1 + 1 / m)⁻¹ := by field_simp; ring
  rw [fanPsi, h, Real.log_inv]
  ring

namespace SeqDesign

variable (D : SeqDesign μ 𝒢)

/-- `∑_{j<n} (τ̂_j − τ_j)`. -/
noncomputable def devSum (n : ℕ) (ω : Ω) : ℝ := ∑ j ∈ range n, (D.tauHat j ω - D.tau j ω)

/-- `S_n = ∑_{j<n} σ̂²_j`, the paper's `S_{t|t−1}` at `t = n`. -/
noncomputable def S (n : ℕ) (ω : Ω) : ℝ := ∑ j ∈ range n, D.sigmaHatSq j ω

/-- Both values of `τ̂` lie in `[−m, m]`. -/
def Bounded (m : ℝ) : Prop := ∀ n ω, |D.a n ω| ≤ m * D.p n ω ∧ |D.b n ω| ≤ m * (1 - D.p n ω)

/-- The paper's hypotheses, with the bound `M` holding at every time: `m = M/p_min`. -/
lemma bounded_of_paper {M pmin : ℝ} (hpmin : 0 < pmin)
    (hY : ∀ n ω, |D.a n ω| ≤ M ∧ |D.b n ω| ≤ M)
    (hp : ∀ n ω, pmin ≤ D.p n ω ∧ pmin ≤ 1 - D.p n ω) : D.Bounded (M / pmin) := by
  intro n ω
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hY n ω).1
  have hMp : 0 ≤ M / pmin := div_nonneg hM hpmin.le
  have key : ∀ q, pmin ≤ q → M ≤ M / pmin * q := fun q hq => by
    calc M = M / pmin * pmin := by field_simp
      _ ≤ M / pmin * q := mul_le_mul_of_nonneg_left hq hMp
  exact ⟨(hY n ω).1.trans (key _ (hp n ω).1), (hY n ω).2.trans (key _ (hp n ω).2)⟩

@[simp] lemma neg_devSum (n : ℕ) (ω : Ω) : D.neg.devSum n ω = -D.devSum n ω := by
  simp only [devSum, neg_tauHat, neg_tau, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

@[simp] lemma neg_S (n : ℕ) (ω : Ω) : D.neg.S n ω = D.S n ω := by
  simp only [S, neg_sigmaHatSq]

lemma neg_bounded {m : ℝ} (hb : D.Bounded m) : D.neg.Bounded m := fun n ω => by
  have := hb n ω
  exact ⟨by simpa [neg] using this.1, by simpa [neg] using this.2⟩

variable {D}

lemma abs_tauHat_le_of_bounded {m : ℝ} (hb : D.Bounded m) (n : ℕ) (ω : Ω) :
    |D.tauHat n ω| ≤ m := by
  have hp := D.p_pos n ω
  have hq := D.one_sub_p_pos n ω
  unfold tauHat
  split_ifs
  · rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]; exact (hb n ω).1
  · rw [abs_neg, abs_div, abs_of_pos hq, div_le_iff₀ hq]; exact (hb n ω).2

lemma abs_tau_le_of_bounded {m : ℝ} (hb : D.Bounded m) (n : ℕ) (ω : Ω) : |D.tau n ω| ≤ m := by
  unfold tau
  calc |D.a n ω - D.b n ω| ≤ |D.a n ω| + |D.b n ω| := abs_sub _ _
    _ ≤ m * D.p n ω + m * (1 - D.p n ω) := add_le_add (hb n ω).1 (hb n ω).2
    _ = m := by ring

lemma abs_devSum_le {m : ℝ} (hb : D.Bounded m) (n : ℕ) (ω : Ω) :
    |D.devSum n ω| ≤ 2 * m * n := by
  unfold devSum
  calc |∑ j ∈ range n, (D.tauHat j ω - D.tau j ω)|
      ≤ ∑ j ∈ range n, |D.tauHat j ω - D.tau j ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range n, 2 * m := Finset.sum_le_sum fun j _ => by
        have h1 := abs_tauHat_le_of_bounded hb j ω
        have h2 := abs_tau_le_of_bounded hb j ω
        exact (abs_sub _ _).trans (by linarith)
    _ = 2 * m * n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

lemma S_nonneg (n : ℕ) (ω : Ω) : 0 ≤ D.S n ω :=
  Finset.sum_nonneg fun j _ => D.sigmaHatSq_nonneg j ω

variable (D)

lemma measurable_devSum (n : ℕ) : Measurable[𝒢 n] (D.devSum n) := by
  unfold devSum
  refine Finset.measurable_sum (range n) fun j hj => ?_
  have hj' : j + 1 ≤ n := Finset.mem_range.1 hj
  exact ((D.stronglyMeasurable_tauHat j).mono (𝒢.mono hj')).measurable.sub
    ((D.stronglyMeasurable_tau j).mono (𝒢.mono (by omega))).measurable

lemma measurable_S (n : ℕ) : Measurable[𝒢 n] (D.S n) := by
  unfold S
  refine Finset.measurable_sum (range n) fun j hj => ?_
  exact ((D.stronglyMeasurable_sigmaHatSq j).mono (𝒢.mono (Finset.mem_range.1 hj))).measurable

/-- The Fan process `exp(l ∑_{j<n}(τ̂_j − τ_j)/m + ψ(l) S_n/m²)`. -/
noncomputable def fanProc (m l : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (l * D.devSum n ω / m + fanPsi l * D.S n ω / m ^ 2)

lemma measurable_fanProc (m l : ℝ) (n : ℕ) : Measurable[𝒢 n] (D.fanProc m l n) :=
  ((((measurable_const.mul (D.measurable_devSum n)).div_const m).add
    ((measurable_const.mul (D.measurable_S n)).div_const _))).exp

variable {D}

lemma fanProc_le {m l : ℝ} (hm : 0 < m) (hb : D.Bounded m) (hl0 : 0 ≤ l) (hl1 : l < 1)
    (n : ℕ) (ω : Ω) : D.fanProc m l n ω ≤ Real.exp (2 * n) := by
  unfold fanProc
  apply Real.exp_le_exp.2
  have h1 : l * D.devSum n ω / m ≤ 2 * n := by
    rw [div_le_iff₀ hm]
    have := abs_devSum_le hb n ω
    have h2 : D.devSum n ω ≤ 2 * m * n := (le_abs_self _).trans this
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hmn : 0 ≤ 2 * n * m := by positivity
    rcases le_total 0 (D.devSum n ω) with hd | hd
    · calc l * D.devSum n ω ≤ 1 * D.devSum n ω := mul_le_mul_of_nonneg_right hl1.le hd
        _ ≤ 2 * n * m := by linarith
    · exact (mul_nonpos_of_nonneg_of_nonpos hl0 hd).trans hmn
  have h2 : fanPsi l * D.S n ω / m ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (fanPsi_nonpos hl1)
      (S_nonneg n ω)) (sq_nonneg m)
  linarith

lemma fanProc_pos (m l : ℝ) (n : ℕ) (ω : Ω) : 0 < D.fanProc m l n ω := Real.exp_pos _

/-- The one-step factor `exp(l(τ̂_n − τ_n)/m + ψ σ̂²_n/m²)`. -/
lemma fanProc_succ (m l : ℝ) (n : ℕ) (ω : Ω) :
    D.fanProc m l (n + 1) ω = D.fanProc m l n ω *
      (if D.W n ω then Real.exp (l * (D.a n ω / D.p n ω - D.tau n ω) / m +
          fanPsi l * (D.a n ω / D.p n ω) ^ 2 / m ^ 2)
        else Real.exp (l * (-(D.b n ω / (1 - D.p n ω)) - D.tau n ω) / m +
          fanPsi l * (-(D.b n ω / (1 - D.p n ω))) ^ 2 / m ^ 2)) := by
  have hstep : D.fanProc m l (n + 1) ω = D.fanProc m l n ω *
      Real.exp (l * (D.tauHat n ω - D.tau n ω) / m + fanPsi l * D.tauHat n ω ^ 2 / m ^ 2) := by
    simp only [fanProc, devSum, S, Finset.sum_range_succ, D.sigmaHatSq_eq_sq, ← Real.exp_add]
    congr 1
    ring
  rw [hstep]
  congr 1
  unfold tauHat
  split_ifs <;> rfl

/-- **The Fan supermartingale** (proof of Theorem C.1). For `l ∈ [0, 1)`,
`exp(l ∑(τ̂_j − τ_j)/m + ψ(l) S_n/m²)` is a supermartingale. -/
theorem fanProc_supermartingale [IsFiniteMeasure μ] {m l : ℝ} (hm : 0 < m) (hb : D.Bounded m)
    (hl0 : 0 ≤ l) (hl1 : l < 1) : Supermartingale (D.fanProc m l) 𝒢 μ := by
  have hint : ∀ n, Integrable (D.fanProc m l n) μ := fun n =>
    Integrable.of_bound ((D.measurable_fanProc m l n).mono (𝒢.le n) le_rfl).aestronglyMeasurable
      (Real.exp (2 * n)) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (fanProc_pos m l n ω)]
        exact fanProc_le hm hb hl0 hl1 n ω)
  refine supermartingale_nat (fun n => (D.measurable_fanProc m l n).stronglyMeasurable) hint
    fun n => ?_
  -- the two branches of the factor
  set g1 : Ω → ℝ := fun ω => Real.exp (l * (D.a n ω / D.p n ω - D.tau n ω) / m +
    fanPsi l * (D.a n ω / D.p n ω) ^ 2 / m ^ 2) with hg1
  set g0 : Ω → ℝ := fun ω => Real.exp (l * (-(D.b n ω / (1 - D.p n ω)) - D.tau n ω) / m +
    fanPsi l * (-(D.b n ω / (1 - D.p n ω))) ^ 2 / m ^ 2) with hg0
  have hexp_le : ∀ x y : ℝ, |x| ≤ m → |y| ≤ m →
      |Real.exp (l * (x - y) / m + fanPsi l * x ^ 2 / m ^ 2)| ≤ Real.exp 2 := by
    intro x y hx hy
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have h1 : l * (x - y) / m ≤ 2 := by
      rw [div_le_iff₀ hm]
      have : x - y ≤ 2 * m := by linarith [le_abs_self x, neg_abs_le y]
      nlinarith
    have h2 : fanPsi l * x ^ 2 / m ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (fanPsi_nonpos hl1)
        (sq_nonneg x)) (sq_nonneg m)
    linarith
  have hx1 : ∀ ω, |D.a n ω / D.p n ω| ≤ m := fun ω => by
    have := abs_tauHat_le_of_bounded hb n ω
    by_cases hW : D.W n ω
    · simpa [tauHat, hW] using this
    · have hp := D.p_pos n ω
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]; exact (hb n ω).1
  have hx0 : ∀ ω, |-(D.b n ω / (1 - D.p n ω))| ≤ m := fun ω => by
    have hq := D.one_sub_p_pos n ω
    rw [abs_neg, abs_div, abs_of_pos hq, div_le_iff₀ hq]; exact (hb n ω).2
  have hg1m : StronglyMeasurable[𝒢 n] g1 :=
    ((((measurable_const.mul ((D.stronglyMeasurable_branch1 n).measurable.sub
      (D.stronglyMeasurable_tau n).measurable)).div_const m).add
      ((measurable_const.mul ((D.stronglyMeasurable_branch1 n).measurable.pow_const 2)).div_const
        _)).exp).stronglyMeasurable
  have hg0m : StronglyMeasurable[𝒢 n] g0 :=
    ((((measurable_const.mul ((D.stronglyMeasurable_branch0 n).measurable.sub
      (D.stronglyMeasurable_tau n).measurable)).div_const m).add
      ((measurable_const.mul ((D.stronglyMeasurable_branch0 n).measurable.pow_const 2)).div_const
        _)).exp).stronglyMeasurable
  have hτ := abs_tau_le_of_bounded hb n
  have hfac := D.condExp_ite n hg1m hg0m (fun ω => hexp_le _ _ (hx1 ω) (hτ ω))
    (fun ω => hexp_le _ _ (hx0 ω) (hτ ω))
  -- integrability of the factor
  have hfacm : StronglyMeasurable fun ω => if D.W n ω then g1 ω else g0 ω :=
    (D.stronglyMeasurable_ite_W n hg1m hg0m).mono (𝒢.le (n + 1))
  have hfac_int : Integrable (fun ω => if D.W n ω then g1 ω else g0 ω) μ :=
    Integrable.of_bound hfacm.aestronglyMeasurable (Real.exp 2)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        split_ifs
        · exact hexp_le _ _ (hx1 ω) (hτ ω)
        · exact hexp_le _ _ (hx0 ω) (hτ ω))
  have hsucc : D.fanProc m l (n + 1) =
      D.fanProc m l n * fun ω => if D.W n ω then g1 ω else g0 ω := by
    funext ω
    rw [fanProc_succ]
    rfl
  rw [hsucc]
  have hpull := condExp_stronglyMeasurable_mul_of_bound (𝒢.le n)
    (D.measurable_fanProc m l n).stronglyMeasurable hfac_int (Real.exp (2 * n))
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (fanProc_pos m l n ω)]
      exact fanProc_le hm hb hl0 hl1 n ω)
  filter_upwards [hpull, hfac] with ω h1 h2
  rw [h1, Pi.mul_apply, h2]
  have hp := D.p_pos n ω
  have hq := D.one_sub_p_pos n ω
  have hτω : D.tau n ω = D.p n ω * (D.a n ω / D.p n ω) +
      (1 - D.p n ω) * (-(D.b n ω / (1 - D.p n ω))) := by
    unfold tau; field_simp; ring
  have hfan : D.p n ω * g1 ω + (1 - D.p n ω) * g0 ω ≤ 1 := by
    simp only [hg1, hg0]
    rw [hτω]
    have hy1 := neg_abs_le (D.a n ω / D.p n ω)
    have hy0 := neg_abs_le (-(D.b n ω / (1 - D.p n ω)))
    have hz1 := hx1 ω
    have hz0 := hx0 ω
    exact fan_two_point hp.le (by linarith) hm (by linarith) (by linarith) hl0 hl1
  calc D.fanProc m l n ω * (D.p n ω * g1 ω + (1 - D.p n ω) * g0 ω)
      ≤ D.fanProc m l n ω * 1 := mul_le_mul_of_nonneg_left hfan (Real.exp_pos _).le
    _ = D.fanProc m l n ω := mul_one _

lemma fanProc_zero (m l : ℝ) (ω : Ω) : D.fanProc m l 0 ω = 1 := by
  simp [fanProc, devSum, S]

/-- Ville's inequality (Lemma 3.1, from the library) for the Fan supermartingale. -/
theorem fanProc_ville [IsProbabilityMeasure μ] {m l : ℝ} (hm : 0 < m) (hb : D.Bounded m)
    (hl0 : 0 ≤ l) (hl1 : l < 1) {c : ℝ} (hc : 0 < c) :
    μ {ω | ∃ n, c ≤ D.fanProc m l n ω} ≤ ENNReal.ofReal (1 / c) := by
  refine ville_prob (fanProc_supermartingale hm hb hl0 hl1)
    (fun n ω => (Real.exp_pos _).le) ?_ hc
  have : D.fanProc m l 0 = fun _ => 1 := funext (fanProc_zero m l)
  rw [this, integral_const, smul_eq_mul, mul_one, probReal_univ]

/-! ### Theorem C.1 -/

/-- `t = n` observations: at `l = 1/(m + 1)`, the Fan process reaches `2/α` iff the
deviation sum reaches `m(m + 1) log(2/α) + S_n c_m`. One direction is what Ville needs. -/
lemma two_div_le_fanProc {m α : ℝ} (hm : 0 < m) (hα : 0 < α) {n : ℕ} {ω : Ω}
    (h : fanWidth m α (D.S n ω) ≤ D.devSum n ω) :
    2 / α ≤ D.fanProc m (1 / (m + 1)) n ω := by
  have h2α : 0 < 2 / α := by positivity
  rw [← Real.exp_log h2α, fanProc]
  apply Real.exp_le_exp.2
  rw [fanPsi_inv_succ hm]
  have hm1 : 0 < m + 1 := by linarith
  have hkey : 1 / (m + 1) * fanWidth m α (D.S n ω) / m +
      (1 / (m + 1) - Real.log (1 + 1 / m)) * D.S n ω / m ^ 2 = Real.log (2 / α) := by
    unfold fanWidth cm
    field_simp
    ring
  have hmono : 1 / (m + 1) * fanWidth m α (D.S n ω) / m ≤ 1 / (m + 1) * D.devSum n ω / m := by
    apply div_le_div_of_nonneg_right _ hm.le
    exact mul_le_mul_of_nonneg_left h (by positivity)
  linarith

/-- **Theorem C.1, one side.** `P(∃ t, ∑_{j≤t}(τ̂_j − τ_j) ≥ m(m+1) log(2/α) + S_t c_m) ≤ α/2`. -/
theorem measure_fanWidth_le_devSum_le [IsProbabilityMeasure μ] {m : ℝ} (hm : 0 < m)
    (hb : D.Bounded m) {α : ℝ} (hα : 0 < α) :
    μ {ω | ∃ n, fanWidth m α (D.S n ω) ≤ D.devSum n ω} ≤ ENNReal.ofReal (α / 2) := by
  have hm1 : 0 < m + 1 := by linarith
  have hsub : {ω | ∃ n, fanWidth m α (D.S n ω) ≤ D.devSum n ω} ⊆
      {ω | ∃ n, 2 / α ≤ D.fanProc m (1 / (m + 1)) n ω} := fun ω ⟨n, hn⟩ =>
    ⟨n, two_div_le_fanProc hm hα hn⟩
  refine (measure_mono hsub).trans ?_
  have := fanProc_ville (μ := μ) hm hb (l := 1 / (m + 1)) (by positivity)
    (by rw [div_lt_one hm1]; linarith) (c := 2 / α) (by positivity)
  rwa [one_div_div] at this

/-- **Theorem C.1, two sides.**
`P(∃ t, |∑_{j≤t}(τ̂_j − τ_j)| ≥ m(m+1) log(2/α) + S_t c_m) ≤ α`. -/
theorem measure_fanWidth_le_abs_devSum_le [IsProbabilityMeasure μ] {m : ℝ} (hm : 0 < m)
    (hb : D.Bounded m) {α : ℝ} (hα : 0 < α) :
    μ {ω | ∃ n, fanWidth m α (D.S n ω) ≤ |D.devSum n ω|} ≤ ENNReal.ofReal α := by
  have hsub : {ω | ∃ n, fanWidth m α (D.S n ω) ≤ |D.devSum n ω|} ⊆
      {ω | ∃ n, fanWidth m α (D.S n ω) ≤ D.devSum n ω} ∪
        {ω | ∃ n, fanWidth m α (D.neg.S n ω) ≤ D.neg.devSum n ω} := by
    rintro ω ⟨n, hn⟩
    rcases le_abs.1 hn with h | h
    · left; exact ⟨n, h⟩
    · right; exact ⟨n, by simpa using h⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have h1 := measure_fanWidth_le_devSum_le (D := D) (μ := μ) hm hb hα
  have h2 := measure_fanWidth_le_devSum_le (D := D.neg) (μ := μ) hm (D.neg_bounded hb) hα
  calc μ {ω | ∃ n, fanWidth m α (D.S n ω) ≤ D.devSum n ω} +
        μ {ω | ∃ n, fanWidth m α (D.neg.S n ω) ≤ D.neg.devSum n ω}
      ≤ ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal α := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- **Theorem C.1** in the printed form: for every `t ≥ 1` simultaneously, the interval
`(1/t)∑ τ̂_j ± [(m(m+1)/t) log(2/α) + (S_t/t) c_m]` covers the running mean `τ̄_t` of the CTE,
except on an event of probability at most `α`. Here `m` must bound `|τ̂|` at every time
(`D.Bounded m`); see `bounded_of_paper`. -/
theorem measure_fanWidth_div_le_abs_mean_le [IsProbabilityMeasure μ] {m : ℝ} (hm : 0 < m)
    (hb : D.Bounded m) {α : ℝ} (hα : 0 < α) :
    μ {ω | ∃ n : ℕ, 0 < n ∧ fanWidth m α (D.S n ω) / n ≤
      |(∑ j ∈ range n, D.tauHat j ω) / n - (∑ j ∈ range n, D.tau j ω) / n|} ≤
      ENNReal.ofReal α := by
  refine (measure_mono ?_).trans (measure_fanWidth_le_abs_devSum_le hm hb hα)
  rintro ω ⟨n, hn, h⟩
  refine ⟨n, ?_⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn'] at h
  exact (div_le_div_iff_of_pos_right hn').1 h

end SeqDesign

end HamBojinovLindon
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.HamBojinovLindon

@[deprecated (since := "2026-12-13")] alias widthC1 := fanWidth

end ExperimentLib.HamBojinovLindon

namespace ExperimentLib.HamBojinovLindon.SeqDesign

@[deprecated (since := "2026-12-13")] alias thm_C1_upper := measure_fanWidth_le_devSum_le
@[deprecated (since := "2026-12-13")] alias thm_C1 := measure_fanWidth_le_abs_devSum_le
@[deprecated (since := "2026-12-13")] alias thm_C1_mean := measure_fanWidth_div_le_abs_mean_le

end ExperimentLib.HamBojinovLindon.SeqDesign
