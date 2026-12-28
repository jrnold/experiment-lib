/-
Section 3 of Lindon & Malek (arXiv:2011.03567v2): inhomogeneous Bernoulli processes.

Arm `i` is assigned with probability `ρᵢ` and succeeds with probability `p_i(t) = e^{μ(t)} e^{δᵢ}`.
Only successes are recorded; the arm of each success is the categorical observation.

* `softmaxρ ρ δ` is `σ_ρ(δ)`, the right side of eq. (12). `arm_prob_eq_softmaxρ` and
  `first_success_arm_prob_eq` are the algebra of eq. (12) for one unit and for the first success
  among units at times `t_0, t_1, …`. The statements about random arms and outcomes are in
  `SuccessArms.lean`.
* Identifiability (text after eq. (12)): `softmaxρ_add_const`, `softmaxρ_eq_iff` (`σ_ρ(δ)`
  determines `δ` up to an additive constant), `contrast_eq_of_softmaxρ_eq` (contrasts are
  identified), `contrast_eq_log`, `softmaxρ_eq_self_iff` (equal success probabilities iff
  `σ_ρ(δ) = ρ`).
* `contrastSet`, `contrastSet_coverage`: **Theorem 3.1**, `K_n(u) = σ_ρ⁻¹(C_n(u))` covers `δ` at all
  times with probability `≥ 1 − u`.
* `lUpper`, `lLower`, `contrast_interval_coverage`: **Corollary 3.2**, simultaneous confidence
  sequences for all contrasts, with the bounds in `EReal` (they can be infinite). `lUpper_eq_top`:
  for `∑ aᵢ ≠ 0` the upper bound is `⊤`, so only contrasts give finite bounds.
* `composite_test`: rejecting `H` once `H ∩ K_n(u) = ∅` has size at most `u`.

Programs (14) and (15) are in `Programs.lean`.
-/
module

public import ExperimentLib.Papers.LindonMalek.Test
public import Mathlib.Data.EReal.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal

namespace ExperimentLib
namespace LindonMalek

variable {ι : Type*} [Fintype ι]

/-! ### Eq. (12) -/

/-- `σ_ρ(δ)ᵢ = ρᵢ e^{δᵢ} / ∑ⱼ ρⱼ e^{δⱼ}`, the right side of eq. (12). -/
noncomputable def softmaxρ (ρ δ : ι → ℝ) (i : ι) : ℝ :=
  ρ i * exp (δ i) / ∑ j, ρ j * exp (δ j)

/-- **Eq. (12).** With `p_i(t) = e^{μ(t)} e^{δᵢ}`, the probability that a success at time `t`
comes from arm `i`, `ρᵢ pᵢ(t) / ∑ⱼ ρⱼ pⱼ(t)`, is `σ_ρ(δ)ᵢ`, whatever `μ(t)`. -/
theorem arm_prob_eq_softmaxρ (ρ δ : ι → ℝ) (μt : ℝ) (i : ι) :
    ρ i * (exp μt * exp (δ i)) / ∑ j, ρ j * (exp μt * exp (δ j)) = softmaxρ ρ δ i := by
  have h : ∀ j, ρ j * (exp μt * exp (δ j)) = exp μt * (ρ j * exp (δ j)) := fun j => by ring
  simp_rw [h, ← mul_sum]
  rw [mul_div_mul_left _ _ (exp_pos μt).ne', softmaxρ]

/-- The probability that none of the first `k` units succeeds, `∏_{l<k} (1 − q_l)`. -/
noncomputable def noSucc (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ l ∈ range k, (1 - q l)

/-- `∑_{k<m} P(units before k fail) q_k = 1 − P(all m fail)`. -/
lemma sum_noSucc_mul (q : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ range m, noSucc q k * q k = 1 - noSucc q m := by
  induction m with
  | zero => simp [noSucc]
  | succ m ih =>
    rw [sum_range_succ, ih, noSucc, noSucc, prod_range_succ]
    ring

/-- **Eq. (12) for the next success.** Units `k = 0, 1, …, m − 1` arrive at times with effects
`μ_k`; each is assigned arm `j` with probability `ρⱼ` and then succeeds with probability
`e^{μ_k} e^{δⱼ}`, independently of the other units. The first success is at unit `k` with arm `i`
with probability `noSucc q k · ρᵢ e^{μ_k} e^{δᵢ}`, where `q_k = ∑ⱼ ρⱼ e^{μ_k} e^{δⱼ}`. Summed
over `k`, the arm of the first success has law `σ_ρ(δ)` given that there is one:
`P(first success has arm i) = σ_ρ(δ)ᵢ · P(some success)`, whatever the `μ_k`. -/
theorem first_success_arm_prob_eq (ρ δ : ι → ℝ) (hZ : ∑ j, ρ j * exp (δ j) ≠ 0) (μk : ℕ → ℝ)
    (m : ℕ) (i : ι) :
    ∑ k ∈ range m, noSucc (fun l => ∑ j, ρ j * (exp (μk l) * exp (δ j))) k *
        (ρ i * (exp (μk k) * exp (δ i))) =
      softmaxρ ρ δ i * (1 - noSucc (fun l => ∑ j, ρ j * (exp (μk l) * exp (δ j))) m) := by
  set q : ℕ → ℝ := fun l => ∑ j, ρ j * (exp (μk l) * exp (δ j)) with hq
  have hqk : ∀ k, q k = exp (μk k) * ∑ j, ρ j * exp (δ j) := fun k => by
    rw [hq, mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [← sum_noSucc_mul q m, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [hqk k, softmaxρ]
  field_simp

/-- `∑ ρⱼ e^{δⱼ} > 0` for a probability vector `ρ`, zero entries allowed. -/
lemma sum_rho_exp_pos_of_sum_eq_one {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hρ1 : ∑ i, ρ i = 1)
    (δ : ι → ℝ) : 0 < ∑ j, ρ j * exp (δ j) := by
  have h0 : ∀ j ∈ univ, 0 ≤ ρ j * exp (δ j) := fun j _ => mul_nonneg (hρ j) (exp_pos _).le
  refine lt_of_le_of_ne (sum_nonneg h0) fun h => ?_
  have hz := (sum_eq_zero_iff_of_nonneg h0).1 h.symm
  have : ∑ i, ρ i = 0 := sum_eq_zero fun j hj =>
    (mul_eq_zero.1 (hz j hj)).resolve_right (exp_pos _).ne'
  rw [hρ1] at this
  exact one_ne_zero this

/-! ### Identifiability -/

/-- Adding a constant to every `δᵢ` leaves `σ_ρ(δ)` unchanged: the `δᵢ` are not identified. -/
theorem softmaxρ_add_const (ρ δ : ι → ℝ) (c : ℝ) :
    softmaxρ ρ (fun i => δ i + c) = softmaxρ ρ δ := by
  funext i
  simp only [softmaxρ, exp_add]
  have h : ∀ j, ρ j * (exp (δ j) * exp c) = exp c * (ρ j * exp (δ j)) := fun j => by ring
  simp_rw [h, ← mul_sum]
  rw [mul_div_mul_left _ _ (exp_pos c).ne']

section Pos

variable [Nonempty ι] {ρ : ι → ℝ}

lemma sum_rho_exp_pos (hρ : ∀ i, 0 < ρ i) (δ : ι → ℝ) : 0 < ∑ j, ρ j * exp (δ j) :=
  sum_pos (fun j _ => mul_pos (hρ j) (exp_pos _)) univ_nonempty

lemma softmaxρ_pos (hρ : ∀ i, 0 < ρ i) (δ : ι → ℝ) (i : ι) : 0 < softmaxρ ρ δ i :=
  div_pos (mul_pos (hρ i) (exp_pos _)) (sum_rho_exp_pos hρ δ)

lemma sum_softmaxρ (hρ : ∀ i, 0 < ρ i) (δ : ι → ℝ) : ∑ i, softmaxρ ρ δ i = 1 := by
  simp only [softmaxρ, ← sum_div]
  exact div_self (sum_rho_exp_pos hρ δ).ne'

/-- `log σ_ρ(δ)ᵢ = δᵢ + log ρᵢ − log ∑ⱼ ρⱼ e^{δⱼ}`, the summand of programs (14) and (15). -/
lemma log_softmaxρ (hρ : ∀ i, 0 < ρ i) (δ : ι → ℝ) (i : ι) :
    log (softmaxρ ρ δ i) = δ i + log (ρ i) - log (∑ j, ρ j * exp (δ j)) := by
  rw [softmaxρ, log_div (mul_pos (hρ i) (exp_pos _)).ne' (sum_rho_exp_pos hρ δ).ne',
    log_mul (hρ i).ne' (exp_pos _).ne', log_exp]
  ring

/-- **Identifiability.** `σ_ρ(δ) = σ_ρ(δ')` iff `δ' − δ` is constant. -/
theorem softmaxρ_eq_iff (hρ : ∀ i, 0 < ρ i) {δ δ' : ι → ℝ} :
    softmaxρ ρ δ = softmaxρ ρ δ' ↔ ∃ c, ∀ i, δ' i = δ i + c := by
  constructor
  · intro h
    refine ⟨log (∑ j, ρ j * exp (δ' j)) - log (∑ j, ρ j * exp (δ j)), fun i => ?_⟩
    have := congrArg log (congrFun h i)
    rw [log_softmaxρ hρ, log_softmaxρ hρ] at this
    linarith
  · rintro ⟨c, hc⟩
    rw [show δ' = fun i => δ i + c from funext hc, softmaxρ_add_const]

/-- **Contrasts are identified**: if `∑ aᵢ = 0`, `∑ aᵢ δᵢ` is a function of `σ_ρ(δ)`. -/
theorem contrast_eq_of_softmaxρ_eq (hρ : ∀ i, 0 < ρ i) {δ δ' : ι → ℝ}
    (h : softmaxρ ρ δ = softmaxρ ρ δ') {a : ι → ℝ} (ha : ∑ i, a i = 0) :
    ∑ i, a i * δ i = ∑ i, a i * δ' i := by
  obtain ⟨c, hc⟩ := (softmaxρ_eq_iff hρ).1 h
  simp_rw [hc, mul_add, sum_add_distrib, ← sum_mul, ha, zero_mul, add_zero]

/-- A contrast in terms of `θ = σ_ρ(δ)`: `∑ aᵢ δᵢ = ∑ aᵢ (log θᵢ − log ρᵢ)` when `∑ aᵢ = 0`. -/
theorem contrast_eq_log (hρ : ∀ i, 0 < ρ i) (δ : ι → ℝ) {a : ι → ℝ} (ha : ∑ i, a i = 0) :
    ∑ i, a i * δ i = ∑ i, a i * (log (softmaxρ ρ δ i) - log (ρ i)) := by
  simp_rw [log_softmaxρ hρ]
  have h : ∀ i, a i * (δ i + log (ρ i) - log (∑ j, ρ j * exp (δ j)) - log (ρ i)) =
      a i * δ i - a i * log (∑ j, ρ j * exp (δ j)) := fun i => by ring
  simp_rw [h, sum_sub_distrib, ← sum_mul, ha, zero_mul, sub_zero]

/-- Equal success probabilities (`δ` constant) iff `σ_ρ(δ) = ρ`: equality of the arms is the
simple null `θ₀ = ρ`. -/
theorem softmaxρ_eq_self_iff (hρ : ∀ i, 0 < ρ i) (hρ1 : ∑ i, ρ i = 1) {δ : ι → ℝ} :
    softmaxρ ρ δ = ρ ↔ ∃ c, ∀ i, δ i = c := by
  have h0 : softmaxρ ρ (fun _ => (0 : ℝ)) = ρ := by
    funext i; simp [softmaxρ, hρ1]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (softmaxρ_eq_iff hρ).1 (h0.trans h.symm)
    exact ⟨c, fun i => by simpa using hc i⟩
  · rintro ⟨c, hc⟩
    have hc' := softmaxρ_add_const ρ (fun _ => (0 : ℝ)) c
    simp only [zero_add] at hc'
    rw [show δ = fun _ => c from funext hc, hc', h0]

end Pos

/-! ### Theorem 3.1 and Corollary 3.2 -/

/-- `K_n(u) = σ_ρ⁻¹(C_n(u))`. -/
noncomputable def contrastSet (ρ α : ι → ℝ) (u : ℝ) (s : ι → ℕ) : Set (ι → ℝ) :=
  softmaxρ ρ ⁻¹' confSet α u s

/-- `K_n(u₁) ⊆ K_n(u₂)` for `u₁ ≥ u₂`. -/
theorem contrastSet_anti [Nonempty ι] (ρ : ι → ℝ) {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u v : ℝ}
    (huv : u ≤ v) (s : ι → ℕ) : contrastSet ρ α v s ⊆ contrastSet ρ α u s :=
  Set.preimage_mono (confSet_anti hα huv s)

/-- `K_n(u)` is invariant under adding a constant to `δ`. -/
lemma add_const_mem_contrastSet {ρ α : ι → ℝ} {u : ℝ} {s : ι → ℕ} {δ : ι → ℝ}
    (h : δ ∈ contrastSet ρ α u s) (c : ℝ) : (fun i => δ i + c) ∈ contrastSet ρ α u s := by
  simpa [contrastSet, softmaxρ_add_const] using h

/-- `l⁺_{n,a}(u) = sup {∑ aᵢ δᵢ : δ ∈ K_n(u)}`, in the extended reals. -/
noncomputable def lUpper (ρ α : ι → ℝ) (u : ℝ) (s : ι → ℕ) (a : ι → ℝ) : EReal :=
  sSup ((fun δ : ι → ℝ => ((∑ i, a i * δ i : ℝ) : EReal)) '' contrastSet ρ α u s)

/-- `l⁻_{n,a}(u) = inf {∑ aᵢ δᵢ : δ ∈ K_n(u)}`, in the extended reals. -/
noncomputable def lLower (ρ α : ι → ℝ) (u : ℝ) (s : ι → ℕ) (a : ι → ℝ) : EReal :=
  sInf ((fun δ : ι → ℝ => ((∑ i, a i * δ i : ℝ) : EReal)) '' contrastSet ρ α u s)

/-- For `∑ aᵢ ≠ 0` and nonempty `K_n(u)`, `l⁺_{n,a}(u) = ⊤`: only contrasts can have finite
bounds. -/
theorem lUpper_eq_top {ρ α : ι → ℝ} {u : ℝ} {s : ι → ℕ} {δ : ι → ℝ}
    (hδ : δ ∈ contrastSet ρ α u s) {a : ι → ℝ} (ha : ∑ i, a i ≠ 0) : lUpper ρ α u s a = ⊤ := by
  refine sSup_eq_top.2 fun b hb => ?_
  set A := ∑ i, a i
  set v := ∑ i, a i * δ i
  have hshift : ∀ c : ℝ, ∑ i, a i * (δ i + c) = v + c * A := fun c => by
    rw [show v + c * A = ∑ i, a i * δ i + c * ∑ i, a i from rfl, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  induction b using EReal.rec with
  | bot =>
    exact ⟨(v : EReal), ⟨δ, hδ, rfl⟩, EReal.bot_lt_coe v⟩
  | top => exact absurd hb (lt_irrefl _)
  | coe r =>
    refine ⟨((v + ((r + 1 - v) / A) * A : ℝ) : EReal),
      ⟨fun i => δ i + (r + 1 - v) / A, add_const_mem_contrastSet hδ _, ?_⟩, ?_⟩
    · show ((∑ i, a i * (δ i + (r + 1 - v) / A) : ℝ) : EReal) = _
      rw [hshift]
    rw [div_mul_cancel₀ _ ha, EReal.coe_lt_coe_iff]
    linarith

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι]

/-- **Theorem 3.1.** If the arms of successive successes are independent with law `σ_ρ(δ)`
(eq. (12)), then `P(δ ∈ K_n(u) for all n) ≥ 1 − u`, `K_n(u) = σ_ρ⁻¹(C_n(u))`. -/
theorem contrastSet_coverage [IsProbabilityMeasure μ] {X : ℕ → Ω → ι} {ρ δ : ι → ℝ}
    (h : IsIIDCat μ X (softmaxρ ρ δ)) {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u : ℝ} (hu : 0 ≤ u) :
    1 - u ≤ μ.real {ω | ∀ n, δ ∈ contrastSet ρ α u (counts X n ω)} :=
  confSet_coverage_of_nonneg h hα hu

/-- **Corollary 3.2.** Simultaneously for all contrasts `a` (`∑ aᵢ = 0`) and all `n`,
`∑ aᵢ δᵢ ∈ [l⁻_{n,a}(u), l⁺_{n,a}(u)]`, with probability at least `1 − u`. -/
theorem contrast_interval_coverage [IsProbabilityMeasure μ] {X : ℕ → Ω → ι} {ρ δ : ι → ℝ}
    (h : IsIIDCat μ X (softmaxρ ρ δ)) {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u : ℝ} (hu : 0 ≤ u) :
    1 - u ≤ μ.real {ω | ∀ a : ι → ℝ, ∑ i, a i = 0 → ∀ n,
      lLower ρ α u (counts X n ω) a ≤ ((∑ i, a i * δ i : ℝ) : EReal) ∧
        ((∑ i, a i * δ i : ℝ) : EReal) ≤ lUpper ρ α u (counts X n ω) a} := by
  refine le_trans (contrastSet_coverage h hα hu) (measureReal_mono fun ω hω a _ n => ?_)
  exact ⟨sInf_le ⟨δ, hω n, rfl⟩, le_sSup ⟨δ, hω n, rfl⟩⟩

/-- **Testing a composite hypothesis (§3).** Rejecting `H ⊆ ℝ^d` as soon as `H ∩ K_n(u) = ∅`
has type I error at most `u` when `δ ∈ H`. -/
theorem composite_test [IsProbabilityMeasure μ] {X : ℕ → Ω → ι} {ρ δ : ι → ℝ}
    (h : IsIIDCat μ X (softmaxρ ρ δ)) {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u : ℝ} (hu : 0 < u)
    {H : Set (ι → ℝ)} (hδ : δ ∈ H) :
    μ {ω | ∃ n, H ∩ contrastSet ρ α u (counts X n ω) = ∅} ≤ ENNReal.ofReal u := by
  refine le_trans (measure_mono fun ω hω => ?_) (measure_exists_notMem_confSet_le h hα hu)
  obtain ⟨n, hn⟩ := hω
  exact ⟨n, fun hmem => (Set.eq_empty_iff_forall_notMem.1 hn) δ ⟨hδ, hmem⟩⟩

end LindonMalek
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonMalek

@[deprecated (since := "2026-12-13")] alias eq_12 := arm_prob_eq_softmaxρ
@[deprecated (since := "2026-12-13")] alias eq_12_first_success := first_success_arm_prob_eq
@[deprecated (since := "2026-12-13")] alias thm_3_1 := contrastSet_coverage
@[deprecated (since := "2026-12-13")] alias cor_3_2 := contrast_interval_coverage

end ExperimentLib.LindonMalek
