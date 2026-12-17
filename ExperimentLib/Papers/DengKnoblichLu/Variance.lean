/-
Exact variances and covariances of the linearized ratio of Deng, Knoblich & Lu
(arXiv:1803.06336v4), Sections 2 and 5.

* `cov_ratioW`, `variance_ratioW`: for any two square-integrable pairs,
  `Cov(W, W')` is the bilinear form in the covariance matrix that Section 5 uses, and
  `Var W = (σy² − 2R σxy + R² σx²)/μx²`, the variance in eqs. (4) and (6).
* `integral_ratioW`: `E W = 0` when `(μx, μy)` are the means.
* `cov_mean_mean`: the covariance of two sample means of uncorrelated-across-index pairs is the
  within-pair covariance over `n`; `cov_mean_mean_iid` derives its hypotheses from iid pairs.
* `variance_mean_ratioW`: for iid pairs, `Var W̄ₙ = (σy² − 2R σxy + R² σx²)/(n μx²)`, the exact
  variance of the Delta-method linearization (eq. (4)).
* `E_second_order_term`: the mean of the second-order term `−W̄ (x̄ − μx)/μx` of
  `ratio_sub_second_order` is `(R σx² − σxy)/(n μx²)`, Algorithm 1's bias correction.
* `variance_sub_eq`: `Var(Ȳ − X̄) = Var Ȳ + Var X̄ − 2 Cov(X̄, Ȳ)` (Sections 2.1 and 5.1).
-/
module

public import ExperimentLib.Papers.DengKnoblichLu.Ratio
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace ExperimentLib
namespace DengKnoblichLu

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `W(x, y)` as a linear combination `a⁻¹ y − (b/a/a) x`. -/
lemma ratioW_eq_lin (a b x y : ℝ) (ha : a ≠ 0) :
    ratioW a b x y = a⁻¹ * y - b / a / a * x := by
  unfold ratioW
  field_simp

/-- The covariance of two linearized ratios `W = W_{a,b}(I, X)` and `W' = W_{a',b'}(I', X')`:
`(Cov(X,X') − (b'/a') Cov(X,I') − (b/a) Cov(I,X') + (b/a)(b'/a') Cov(I,I'))/(a a')`.
Section 5 computes `Cov(X̄ₜ, X̄ₜ')` this way from the covariance matrix of `(Īₜ, X̄ₜ, Īₜ', X̄ₜ')`.
-/ theorem cov_ratioW {I X I' X' : Ω → ℝ} (hI : MemLp I 2 P) (hX : MemLp X 2 P)
    (hI' : MemLp I' 2 P) (hX' : MemLp X' 2 P) (a b a' b' : ℝ) (ha : a ≠ 0) (ha' : a' ≠ 0) :
    cov[fun ω => ratioW a b (I ω) (X ω), fun ω => ratioW a' b' (I' ω) (X' ω); P] =
      (cov[X, X'; P] - b' / a' * cov[X, I'; P] - b / a * cov[I, X'; P]
        + b / a * (b' / a') * cov[I, I'; P]) / (a * a') := by
  have e1 : (fun ω => ratioW a b (I ω) (X ω)) =
      (fun ω => a⁻¹ * X ω) - (fun ω => b / a / a * I ω) := by
    funext ω; simp only [Pi.sub_apply]; exact ratioW_eq_lin a b _ _ ha
  have e2 : (fun ω => ratioW a' b' (I' ω) (X' ω)) =
      (fun ω => a'⁻¹ * X' ω) - (fun ω => b' / a' / a' * I' ω) := by
    funext ω; simp only [Pi.sub_apply]; exact ratioW_eq_lin a' b' _ _ ha'
  rw [e1, e2, covariance_sub_left (hX.const_mul _) (hI.const_mul _)
    ((hX'.const_mul _).sub (hI'.const_mul _)),
    covariance_sub_right (hX.const_mul _) (hX'.const_mul _) (hI'.const_mul _),
    covariance_sub_right (hI.const_mul _) (hX'.const_mul _) (hI'.const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right]
  field_simp
  ring

/-- **The variance of the linearized ratio** (eqs. (4) and (6)):
`Var W = (σy² − 2R σxy + R² σx²)/μx²` with `R = μy/μx`. -/
theorem variance_ratioW {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (μx μy : ℝ)
    (hμ : μx ≠ 0) :
    Var[fun ω => ratioW μx μy (X ω) (Y ω); P] =
      (Var[Y; P] - 2 * (μy / μx) * cov[X, Y; P] + (μy / μx) ^ 2 * Var[X; P]) / μx ^ 2 := by
  have hW : MemLp (fun ω => ratioW μx μy (X ω) (Y ω)) 2 P := by
    have : (fun ω => ratioW μx μy (X ω) (Y ω)) =
        (fun ω => μx⁻¹ * Y ω) - (fun ω => μy / μx / μx * X ω) := by
      funext ω; simp only [Pi.sub_apply]; exact ratioW_eq_lin _ _ _ _ hμ
    rw [this]; exact (hY.const_mul _).sub (hX.const_mul _)
  rw [← covariance_self hW.aemeasurable.aestronglyMeasurable.aemeasurable,
    cov_ratioW hX hY hX hY μx μy μx μy hμ hμ, covariance_self hY.aemeasurable,
    covariance_self hX.aemeasurable, covariance_comm Y X]
  ring

omit [IsProbabilityMeasure P] in
/-- `E W = (E Y − (μy/μx) E X)/μx`, which is `0` when `(μx, μy) = (E X, E Y)`. -/
theorem integral_ratioW {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) (μx μy : ℝ) :
    ∫ ω, ratioW μx μy (X ω) (Y ω) ∂P = (∫ ω, Y ω ∂P - μy / μx * ∫ ω, X ω ∂P) / μx := by
  unfold ratioW
  rw [integral_div, integral_sub hY (hX.const_mul _), integral_const_mul]

omit [IsProbabilityMeasure P] in
/-- The mean of `W` at the true means is `0`. -/
theorem integral_ratioW_eq_zero {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hμ : ∫ ω, X ω ∂P ≠ 0) :
    ∫ ω, ratioW (∫ ω, X ω ∂P) (∫ ω, Y ω ∂P) (X ω) (Y ω) ∂P = 0 := by
  rw [integral_ratioW hX hY]
  field_simp
  ring

/-- **Covariance of two sample means.** If `Cov(Aᵢ, Bⱼ) = 0` for `i ≠ j` and
`Cov(Aₖ, Bₖ) = c` for every `k`, then `Cov(Āₙ, B̄ₙ) = c/n`. -/
theorem cov_mean_mean {A B : ℕ → Ω → ℝ} (hA : ∀ k, MemLp (A k) 2 P) (hB : ∀ k, MemLp (B k) 2 P)
    (c : ℝ) (hcross : ∀ i j, i ≠ j → cov[A i, B j; P] = 0) (hdiag : ∀ k, cov[A k, B k; P] = c)
    (n : ℕ) :
    cov[fun ω => (∑ k ∈ range n, A k ω) / n, fun ω => (∑ k ∈ range n, B k ω) / n; P] =
      c / n := by
  rw [covariance_fun_div_left, covariance_fun_div_right,
    covariance_fun_sum_fun_sum' (fun i _ => hA i) (fun j _ => hB j)]
  have hrow : ∀ i ∈ range n, ∑ j ∈ range n, cov[A i, B j; P] = c := by
    intro i hi
    rw [Finset.sum_eq_single i (fun j _ hji => hcross i j (Ne.symm hji))
      (fun h => absurd hi h), hdiag]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, card_range, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · simp [h0]
  · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp

/-- For iid pairs `(Aₖ, Bₖ)`, the covariance hypotheses of `cov_mean_mean` hold with
`c = Cov(A₀, B₀)`. -/
theorem cov_mean_mean_iid {A B : ℕ → Ω → ℝ} (hA : ∀ k, MemLp (A k) 2 P)
    (hB : ∀ k, MemLp (B k) 2 P)
    (hindep : iIndepFun (fun k ω => (A k ω, B k ω)) P)
    (hident : ∀ k, IdentDistrib (fun ω => (A k ω, B k ω)) (fun ω => (A 0 ω, B 0 ω)) P P)
    (n : ℕ) :
    cov[fun ω => (∑ k ∈ range n, A k ω) / n, fun ω => (∑ k ∈ range n, B k ω) / n; P] =
      cov[A 0, B 0; P] / n := by
  refine cov_mean_mean hA hB _ (fun i j hij => ?_) (fun k => ?_) n
  · have h := (hindep.indepFun hij).comp measurable_fst measurable_snd
    exact h.covariance_eq_zero (hA i) (hB j)
  · have hA' : ∫ ω, A k ω ∂P = ∫ ω, A 0 ω ∂P :=
      ((hident k).comp measurable_fst).integral_eq
    have hB' : ∫ ω, B k ω ∂P = ∫ ω, B 0 ω ∂P :=
      ((hident k).comp measurable_snd).integral_eq
    unfold covariance
    rw [hA', hB']
    have hg : Measurable (fun p : ℝ × ℝ => (p.1 - ∫ ω, A 0 ω ∂P) * (p.2 - ∫ ω, B 0 ω ∂P)) := by
      fun_prop
    exact ((hident k).comp hg).integral_eq

section IID

variable {X Y : ℕ → Ω → ℝ} (hX : ∀ k, MemLp (X k) 2 P) (hY : ∀ k, MemLp (Y k) 2 P)
  (hindep : iIndepFun (fun k ω => (X k ω, Y k ω)) P)
  (hident : ∀ k, IdentDistrib (fun ω => (X k ω, Y k ω)) (fun ω => (X 0 ω, Y 0 ω)) P P)
include hX hY hindep hident

omit [IsProbabilityMeasure P] hindep hident in
/-- Each `Wₖ` is square-integrable. -/
lemma memLp_ratioW (μx μy : ℝ) (hμ : μx ≠ 0) (k : ℕ) :
    MemLp (fun ω => ratioW μx μy (X k ω) (Y k ω)) 2 P := by
  have : (fun ω => ratioW μx μy (X k ω) (Y k ω)) =
      (fun ω => μx⁻¹ * Y k ω) - (fun ω => μy / μx / μx * X k ω) := by
    funext ω; simp only [Pi.sub_apply]; exact ratioW_eq_lin _ _ _ _ hμ
  rw [this]; exact ((hY k).const_mul _).sub ((hX k).const_mul _)

/-- **The exact variance of the Delta-method linearization** (eq. (4)): for iid pairs,
`Var W̄ₙ = (σy² − 2R σxy + R² σx²)/(n μx²)`, where `W̄ₙ = W(X̄ₙ, Ȳₙ)`. -/
theorem variance_mean_ratioW (μx μy : ℝ) (hμ : μx ≠ 0) (n : ℕ) :
    Var[fun ω => ratioW μx μy ((∑ k ∈ range n, X k ω) / n) ((∑ k ∈ range n, Y k ω) / n); P] =
      (Var[Y 0; P] - 2 * (μy / μx) * cov[X 0, Y 0; P] + (μy / μx) ^ 2 * Var[X 0; P]) /
        (n * μx ^ 2) := by
  have hmean : (fun ω => ratioW μx μy ((∑ k ∈ range n, X k ω) / n)
      ((∑ k ∈ range n, Y k ω) / n)) =
      fun ω => (∑ k ∈ range n, ratioW μx μy (X k ω) (Y k ω)) / n := by
    funext ω
    have := ratioW_mean μx μy (range n) (fun k => X k ω) (fun k => Y k ω)
    simpa [card_range] using this
  have hWm : ∀ k, MemLp (fun ω => ratioW μx μy (X k ω) (Y k ω)) 2 P :=
    memLp_ratioW hX hY μx μy hμ
  have hg : Measurable (fun p : ℝ × ℝ => ratioW μx μy p.1 p.2) := by
    unfold ratioW; fun_prop
  have hindW : iIndepFun (fun k ω => (ratioW μx μy (X k ω) (Y k ω),
      ratioW μx μy (X k ω) (Y k ω))) P :=
    hindep.comp (fun _ p => (ratioW μx μy p.1 p.2, ratioW μx μy p.1 p.2))
      (fun _ => hg.prodMk hg)
  have hidW : ∀ k, IdentDistrib (fun ω => (ratioW μx μy (X k ω) (Y k ω),
      ratioW μx μy (X k ω) (Y k ω)))
      (fun ω => (ratioW μx μy (X 0 ω) (Y 0 ω), ratioW μx μy (X 0 ω) (Y 0 ω))) P P :=
    fun k => (hident k).comp (hg.prodMk hg)
  rw [hmean]
  have hmeas : AEMeasurable (fun ω => (∑ k ∈ range n, ratioW μx μy (X k ω) (Y k ω)) / n) P := by
    have : ∀ k, AEMeasurable (fun ω => ratioW μx μy (X k ω) (Y k ω)) P :=
      fun k => (hWm k).aestronglyMeasurable.aemeasurable
    exact (Finset.aemeasurable_fun_sum _ fun k _ => this k).div_const _
  rw [← covariance_self hmeas, cov_mean_mean_iid hWm hWm hindW hidW n,
    covariance_self (hWm 0).aestronglyMeasurable.aemeasurable,
      variance_ratioW (hX 0) (hY 0) μx μy hμ]
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · simp [h0]
  · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp

omit hindep hident in
/-- `Cov(W₀, X₀) = (σxy − R σx²)/μx`. -/
lemma cov_ratioW_X (μx μy : ℝ) (hμ : μx ≠ 0) :
    cov[fun ω => ratioW μx μy (X 0 ω) (Y 0 ω), X 0; P] =
      (cov[Y 0, X 0; P] - μy / μx * Var[X 0; P]) / μx := by
  have : (fun ω => ratioW μx μy (X 0 ω) (Y 0 ω)) =
      (fun ω => μx⁻¹ * Y 0 ω) - (fun ω => μy / μx / μx * X 0 ω) := by
    funext ω; simp only [Pi.sub_apply]; exact ratioW_eq_lin _ _ _ _ hμ
  rw [this, covariance_sub_left ((hY 0).const_mul _) ((hX 0).const_mul _) (hX 0),
    covariance_const_mul_left, covariance_const_mul_left,
    covariance_self (hX 0).aestronglyMeasurable.aemeasurable]
  field_simp

/-- **The bias correction** (Section 2.2 and Algorithm 1). With `(μx, μy)` the true means,
`E W̄ₙ = 0`, so the mean of the second-order term `−W̄ₙ (X̄ₙ − μx)/μx` of
`ratio_sub_second_order` is `−Cov(W̄ₙ, X̄ₙ)/μx = (R σx² − σxy)/(n μx²)`. -/
theorem E_second_order_term (n : ℕ) (hμ : ∫ ω, X 0 ω ∂P ≠ 0) :
    ∫ ω, -(ratioW (∫ ω, X 0 ω ∂P) (∫ ω, Y 0 ω ∂P) ((∑ k ∈ range n, X k ω) / n)
        ((∑ k ∈ range n, Y k ω) / n) * ((∑ k ∈ range n, X k ω) / n - ∫ ω, X 0 ω ∂P)
        / ∫ ω, X 0 ω ∂P) ∂P =
      ((∫ ω, Y 0 ω ∂P) / (∫ ω, X 0 ω ∂P) * Var[X 0; P] - cov[X 0, Y 0; P]) /
        (n * (∫ ω, X 0 ω ∂P) ^ 2) := by
  set μx := ∫ ω, X 0 ω ∂P with hμx
  set μy := ∫ ω, Y 0 ω ∂P with hμy
  have hint : ∀ k, Integrable (X k) P := fun k => (hX k).integrable one_le_two
  have hintY : ∀ k, Integrable (Y k) P := fun k => (hY k).integrable one_le_two
  have hEX : ∀ k, ∫ ω, X k ω ∂P = μx := fun k => ((hident k).comp measurable_fst).integral_eq
  have hEY : ∀ k, ∫ ω, Y k ω ∂P = μy := fun k => ((hident k).comp measurable_snd).integral_eq
  have hWm : ∀ k, MemLp (fun ω => ratioW μx μy (X k ω) (Y k ω)) 2 P :=
    memLp_ratioW hX hY μx μy hμ
  have hEW : ∀ k, ∫ ω, ratioW μx μy (X k ω) (Y k ω) ∂P = 0 := by
    intro k
    rw [integral_ratioW (hint k) (hintY k), hEX, hEY]
    field_simp
    ring
  have hmean : (fun ω => ratioW μx μy ((∑ k ∈ range n, X k ω) / n)
      ((∑ k ∈ range n, Y k ω) / n)) =
      fun ω => (∑ k ∈ range n, ratioW μx μy (X k ω) (Y k ω)) / n := by
    funext ω
    have := ratioW_mean μx μy (range n) (fun k => X k ω) (fun k => Y k ω)
    simpa [card_range] using this
  have hEWbar : ∫ ω, (∑ k ∈ range n, ratioW μx μy (X k ω) (Y k ω)) / n ∂P = 0 := by
    rw [integral_div, integral_finsetSum _ (fun k _ => (hWm k).integrable one_le_two)]
    simp [hEW]
  have hEXbar : ∫ ω, (∑ k ∈ range n, X k ω) / n ∂P = μx * (if n = 0 then 0 else 1) := by
    rw [integral_div, integral_finsetSum _ (fun k _ => hint k)]
    simp only [hEX, sum_const, card_range, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · simp [h0]
    · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      simp [hn.ne']
  -- the covariance of the two sample means
  have hcov := cov_mean_mean_iid hWm hX
    (hindep.comp (fun _ p => (ratioW μx μy p.1 p.2, p.1))
      (fun _ => (by unfold ratioW; fun_prop : Measurable fun p : ℝ × ℝ =>
      ratioW μx μy p.1 p.2).prodMk
        measurable_fst))
    (fun k => (hident k).comp
      ((by unfold ratioW; fun_prop : Measurable fun p : ℝ × ℝ => ratioW μx μy p.1 p.2).prodMk
        measurable_fst)) n
  rw [cov_ratioW_X hX hY μx μy hμ] at hcov
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp [ratioW]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [hn.ne', ite_false, mul_one] at hEXbar
  -- `∫ W̄ (X̄ − μx) = Cov(W̄, X̄)` because `E W̄ = 0` and `E X̄ = μx`
  have hkey : ∫ ω, (∑ k ∈ range n, ratioW μx μy (X k ω) (Y k ω)) / n *
      ((∑ k ∈ range n, X k ω) / n - μx) ∂P =
      cov[fun ω => (∑ k ∈ range n, ratioW μx μy (X k ω) (Y k ω)) / n,
        fun ω => (∑ k ∈ range n, X k ω) / n; P] := by
    unfold covariance
    rw [hEWbar, hEXbar]
    simp
  have hfun : (fun ω => -(ratioW μx μy ((∑ k ∈ range n, X k ω) / n)
      ((∑ k ∈ range n, Y k ω) / n) * ((∑ k ∈ range n, X k ω) / n - μx) / μx)) =
      fun ω => -(μx⁻¹) * ((∑ k ∈ range n, ratioW μx μy (X k ω) (Y k ω)) / n *
        ((∑ k ∈ range n, X k ω) / n - μx)) := by
    funext ω
    rw [congrFun hmean ω]
    field_simp
  rw [hfun, integral_const_mul, hkey, hcov, covariance_comm (Y 0)]
  field_simp
  ring

end IID

/-- `Var(Ȳ − X̄) = Var Ȳ + Var X̄ − 2 Cov(X̄, Ȳ)` (Section 2.1's `Var Δ̂` and Section 5.1's
week-over-week change). -/
theorem variance_sub_eq {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Var[Y - X; P] = Var[Y; P] + Var[X; P] - 2 * cov[X, Y; P] := by
  rw [variance_sub hY hX, covariance_comm]
  ring

end DengKnoblichLu
end ExperimentLib
