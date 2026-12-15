/-
Yu, Airoldi, Borgs & Chayes (arXiv:2205.12803v2), §§5–7: unbiasedness of individually weighted
linear estimators for the total treatment effect.

Shared machinery.
* `LF a b c θ`: a linear form `Σ a_i α_i + Σ b_i β_i + Σ_{k,i} c_{ki} γ_{ki}` in the parameters.
  `LF_eq_iff` is coefficient matching over the model class `Params.Supp E`: two forms agree on
  every `θ` supported on `E` iff their `α`, `β` coefficients agree everywhere and their `γ`
  coefficients agree on the edges of `E` (test parameters `αParam`, `βParam`, `γParam`).
* `E_quad`, `mm_nonneg`, `mm_le_pr_left`, `mm_le_pr_right`, `pr_sub_mm_le`: moment facts.
* `Pr_eq_one_iff`: `Pr A = 1` iff `A` holds on the support of the design.
* `Pr_zeq`, `Pr_zeq_eq_one_iff`: `Pr(z_k = z_i) = 1 − E z_k − E z_i + 2 E[z_k z_i]`, and it is `1`
  iff `E[z_i z_k] = E z_i = E z_k`.
* `aonDesign q`: the all-or-nothing design (everyone treated w.p. `q`, nobody otherwise).

Results.
* `UnbiasedTTE`, `unbiasedTTE_iff_coef`: unbiasedness of `est(w, v)` for TTE over `Supp E` and the
  `2n + |E|` coefficient equations of the proof of thm:TTE (both directions).
* `thm_TTE` (thm:TTE), as an iff: unbiased iff `0 < E z_i < 1`, `w`, `v` are the Horvitz–Thompson
  weights, and `Pr(z_k = z_i) = 1` on every edge.
* `thm_TTE_last_sentence_false`, `aon_unbiasedTTE`: **the last sentence of thm:TTE is false.** On
  the complete graph the all-or-nothing design with the HT weights is unbiased.
  `thm_TTE_connected` is the repair: when `E` connects all units, an unbiased estimator exists
  iff the design is all-or-nothing almost surely and `0 < E z_i < 1`.
* `bias_HT` (display after thm:TTE): the bias of the HT-weighted estimator is
  `(1/n) Σ_{k,i} (Cov(z_i, z_k)/Var(z_i) − 1) γ_{ki}`, for every `θ` (the sum runs over all pairs).
* `UnbiasedTTEAdj`, `thm_TTE_2_iff`: unbiasedness of `est_{−α}(w, v)` iff `w_i E z_i = 1/n` and
  the `γ` coefficient is `1/n` on every edge.
* `thm_TTE_2` (thm:TTE_2). **Sign error in the paper:** the printed estimator has
  `− (1 − z_i) ρ_i / E[1 − z_i]`; the unbiased one has `+`. The ratio condition is stated
  multiplied out, `E[z_i(1 − z_k)] (1 − E z_i) = ρ_i E z_i E[(1 − z_i) z_k]`, with `0 < E z_i < 1`
  (the paper leaves the positivity implicit). `thm_TTE_2_printed_biased` shows the printed sign is
  biased: two units, complete randomization treating one, the edge `0 → 1`, `ρ = 1`.
* `thm_TTE_corr` (thm:TTE_corr): equal marginals across edges and `E z_i > 0` (implicit in the
  paper; `E z_i < 1` is not needed) make `(1/n) Σ (Y_i − α_i)/E z_i` unbiased.
  `thm_TTE_corr_const`: with `E z_i = p` the estimator equals `(1/p)((1/n)ΣY_i − (1/n)Σα_i)`.
* `bias_simple` (§7): for arbitrary marginals `E z_i > 0` the simple estimator has bias
  `(1/n) Σ_{k,i} (E z_k / E z_i − 1) γ_{ki}` (the paper's display, with indices renamed).
-/
module

public import ExperimentLib.Papers.YuAiroldiBorgsChayes.Designs
public import Causalean.Experimentation.DesignBased.Designs.Coin
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace YuAiroldiBorgsChayes

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Coefficient matching -/

/-- The [linear form](goal) `Σ_i a_i α_i + Σ_i b_i β_i + Σ_{k,i} c_{ki} γ_{ki}` in the
parameters, with [coefficients `a`, `b`, `c`](hyp:a,b,c). -/
noncomputable def LF (a b : U → ℝ) (c : U → U → ℝ) (θ : Params U) : ℝ :=
  ∑ i, a i * θ.α i + ∑ i, b i * θ.β i + ∑ k, ∑ i, c k i * θ.γ k i

/-- Test parameter: `α = 1_{j}`, everything else zero. -/
def αParam (j : U) : Params U := ⟨fun i => if i = j then 1 else 0, fun _ => 0, fun _ _ => 0⟩

/-- Test parameter: `β = 1_{j}`, everything else zero. -/
def βParam (j : U) : Params U := ⟨fun _ => 0, fun i => if i = j then 1 else 0, fun _ _ => 0⟩

/-- Test parameter: `γ = 1_{(k₀, i₀)}`, everything else zero. -/
def γParam (k₀ i₀ : U) : Params U :=
  ⟨fun _ => 0, fun _ => 0, fun k i => if k = k₀ ∧ i = i₀ then 1 else 0⟩

lemma LF_αParam (a b : U → ℝ) (c : U → U → ℝ) (j : U) : LF a b c (αParam j) = a j := by
  simp [LF, αParam]

lemma LF_βParam (a b : U → ℝ) (c : U → U → ℝ) (j : U) : LF a b c (βParam j) = b j := by
  simp [LF, βParam]

lemma LF_γParam (a b : U → ℝ) (c : U → U → ℝ) (k₀ i₀ : U) :
    LF a b c (γParam k₀ i₀) = c k₀ i₀ := by
  simp only [LF, γParam, mul_zero, sum_const_zero, zero_add, mul_ite, mul_one, ite_and]
  rw [Finset.sum_eq_single k₀ (fun k _ hk => by simp [hk]) (by simp)]
  simp

omit [Fintype U] in
lemma supp_αParam (E : U → U → Prop) (j : U) : (αParam j).Supp E :=
  fun _ _ h => absurd rfl h

omit [Fintype U] in
lemma supp_βParam (E : U → U → Prop) (j : U) : (βParam j).Supp E :=
  fun _ _ h => absurd rfl h

omit [Fintype U] in
lemma supp_γParam (E : U → U → Prop) {k₀ i₀ : U} (h : E k₀ i₀) : (γParam k₀ i₀).Supp E := by
  intro k i hk
  simp only [γParam, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hk
  obtain ⟨rfl, rfl⟩ := hk
  exact h

/-- **Coefficient matching over the model class.** Two linear forms agree on [every parameter
supported on `E`](hyp:E) iff [their `α` and `β` coefficients agree and their `γ` coefficients
agree on the edges of `E`](goal). -/
theorem LF_eq_iff (E : U → U → Prop) (a b a' b' : U → ℝ) (c c' : U → U → ℝ) :
    (∀ θ : Params U, θ.Supp E → LF a b c θ = LF a' b' c' θ) ↔
      (∀ i, a i = a' i) ∧ (∀ i, b i = b' i) ∧ (∀ k i, E k i → c k i = c' k i) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_, fun k i hE => ?_⟩
    · simpa [LF_αParam] using h (αParam i) (supp_αParam E i)
    · simpa [LF_βParam] using h (βParam i) (supp_βParam E i)
    · simpa [LF_γParam] using h (γParam k i) (supp_γParam E hE)
  · rintro ⟨ha, hb, hc⟩ θ hθ
    unfold LF
    congr 1
    · congr 1
      · exact sum_congr rfl fun i _ => by rw [ha]
      · exact sum_congr rfl fun i _ => by rw [hb]
    · refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
      by_cases h0 : θ.γ k i = 0
      · simp [h0]
      · rw [hc k i (hθ k i h0)]

section Moments

variable (D : FiniteDesign (U → Bool))

lemma E_linEst_LF (w v : U → ℝ) (θ : Params U) :
    D.E (linEst w v θ) =
      LF (fun i => w i * pr D i + v i * (1 - pr D i)) (fun i => w i * pr D i) (gcoef D w v) θ :=
  E_linEst D w v θ

lemma E_adjEst_LF (w v : U → ℝ) (θ : Params U) :
    D.E (adjEst w v θ) = LF 0 (fun i => w i * pr D i) (gcoef D w v) θ := by
  rw [E_adjEst]; simp [LF]

omit [DecidableEq U] in
lemma tte_LF (θ : Params U) :
    tte θ = LF 0 (fun _ => 1 / nU U) (fun _ _ => 1 / nU U) θ := by
  rw [tte_eq, LF]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_add, ← Finset.mul_sum]
  ring

omit [DecidableEq U] in
lemma nU_pos (i : U) : 0 < nU U := by
  unfold nU; exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩

/-- `E[a + b z_i + c z_k + d z_i z_k] = a + b E z_i + c E z_k + d E[z_i z_k]`. -/
lemma E_quad (i k : U) (a b c d : ℝ) :
    D.E (fun z => a + b * zr z i + c * zr z k + d * (zr z i * zr z k)) =
      a + b * pr D i + c * pr D k + d * mm D i k := by
  rw [D.E_add, D.E_add, D.E_add, D.E_const, D.E_const_mul, D.E_const_mul, D.E_const_mul]; rfl

lemma mm_nonneg (i k : U) : 0 ≤ mm D i k :=
  D.E_nonneg fun z => mul_nonneg (zr_nonneg z i) (zr_nonneg z k)

lemma mm_le_pr_left (i k : U) : mm D i k ≤ pr D i := by
  have h := D.E_nonneg (X := fun z => 0 + 1 * zr z i + 0 * zr z k + (-1) * (zr z i * zr z k))
    (fun z => by unfold zr; split_ifs <;> norm_num)
  rw [E_quad] at h; linarith

lemma mm_le_pr_right (i k : U) : mm D i k ≤ pr D k := by
  have h := D.E_nonneg (X := fun z => 0 + 0 * zr z i + 1 * zr z k + (-1) * (zr z i * zr z k))
    (fun z => by unfold zr; split_ifs <;> norm_num)
  rw [E_quad] at h; linarith

/-- `E[(1 − z_i) z_k] ≤ E[1 − z_i]`. -/
lemma pr_sub_mm_le (i k : U) : pr D k - mm D i k ≤ 1 - pr D i := by
  have h := D.E_nonneg (X := fun z => 1 + (-1) * zr z i + (-1) * zr z k + 1 * (zr z i * zr z k))
    (fun z => by unfold zr; split_ifs <;> norm_num)
  rw [E_quad] at h; linarith

/-- `Pr(z_k = z_i) = 1 − E z_k − E z_i + 2 E[z_k z_i]`. -/
lemma Pr_zeq (k i : U) :
    D.Pr (fun z => z k = z i) = 1 - pr D k - pr D i + 2 * mm D k i := by
  rw [show 1 - pr D k - pr D i + 2 * mm D k i =
    1 + (-1) * pr D k + (-1) * pr D i + 2 * mm D k i by ring, ← E_quad]
  unfold FiniteDesign.Pr FiniteDesign.ind
  refine D.E_congr fun z => ?_
  unfold zr
  by_cases hk : z k <;> by_cases hi : z i <;> norm_num [hk, hi]

/-- [`Pr(z_k = z_i) = 1`](goal) iff `E[z_i z_k] = E z_i` and `E[z_i z_k] = E z_k`. -/
lemma Pr_zeq_eq_one_iff (k i : U) :
    D.Pr (fun z => z k = z i) = 1 ↔ mm D i k = pr D i ∧ mm D i k = pr D k := by
  rw [Pr_zeq, mm_comm D k i]
  have h1 := mm_le_pr_left D i k
  have h2 := mm_le_pr_right D i k
  constructor
  · intro h; constructor <;> linarith
  · rintro ⟨h3, h4⟩; linarith

/-- [`Pr A = 1`](goal) iff `A` holds at every assignment of positive probability. -/
lemma Pr_eq_one_iff (A : (U → Bool) → Prop) [DecidablePred A] :
    D.Pr A = 1 ↔ ∀ z, D.p z ≠ 0 → A z := by
  have hsum : D.Pr A = 1 - ∑ z, D.p z * (1 - FiniteDesign.ind A z) := by
    unfold FiniteDesign.Pr FiniteDesign.E
    simp only [mul_sub, mul_one, sum_sub_distrib, D.p_sum]; ring
  have hnn : ∀ z ∈ (univ : Finset (U → Bool)), 0 ≤ D.p z * (1 - FiniteDesign.ind A z) :=
    fun z _ => mul_nonneg (D.p_nonneg z) (by unfold FiniteDesign.ind; split_ifs <;> norm_num)
  rw [hsum]
  constructor
  · intro h z hz
    have h0 : ∑ z, D.p z * (1 - FiniteDesign.ind A z) = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 z (mem_univ z)
    by_contra hA
    simp [FiniteDesign.ind, hA, hz] at this
  · intro h
    have : ∑ z, D.p z * (1 - FiniteDesign.ind A z) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : D.p z = 0
      · simp [hz]
      · simp [FiniteDesign.ind, h z hz]
    rw [this]; ring

/-- `Cov(z_i, z_k) = E[z_i z_k] − E z_i E z_k`. -/
lemma Cov_zr (i k : U) :
    D.Cov (fun z => zr z i) (fun z => zr z k) = mm D i k - pr D i * pr D k := by
  rw [FiniteDesign.Cov_eq]; rfl

/-- `Var(z_i) = E z_i (1 − E z_i)`. -/
lemma Var_zr (i : U) : D.Var (fun z => zr z i) = pr D i * (1 - pr D i) := by
  rw [FiniteDesign.Var_eq]
  have : D.E (fun z => zr z i ^ 2) = pr D i := D.E_congr fun z => by rw [pow_two, zr_sq]
  rw [this]; change pr D i - pr D i ^ 2 = _; ring

end Moments

/-! ### The all-or-nothing design -/

/-- The [all-or-nothing design](goal): every unit is treated with probability [`q`](hyp:q),
and no unit otherwise. -/
noncomputable def aonDesign (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : FiniteDesign (U → Bool) :=
  (coinDesign q hq0 hq1).map (fun b _ => b)

lemma pr_aon (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : U) :
    pr (aonDesign (U := U) q hq0 hq1) i = q := by
  unfold pr aonDesign
  rw [FiniteDesign.E_map, coinDesign_E]; simp [zr]

lemma mm_aon (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i k : U) :
    mm (aonDesign (U := U) q hq0 hq1) i k = q := by
  unfold mm aonDesign
  rw [FiniteDesign.E_map, coinDesign_E]; simp [zr]

/-! ### Theorem 1 (thm:TTE) -/

section TTE

variable (D : FiniteDesign (U → Bool)) (E : U → U → Prop)

/-- `est(w, v)` is [unbiased for the total treatment effect](goal) under [design `D`](hyp:D)
for [every parameter supported on the network `E`](hyp:E). -/
def UnbiasedTTE (w v : U → ℝ) : Prop :=
  ∀ θ : Params U, θ.Supp E → D.E (linEst w v θ) = tte θ

/-- `est_{−α}(w, v)` is [unbiased for the total treatment effect](goal) under [design
`D`](hyp:D) for [every parameter supported on `E`](hyp:E). -/
def UnbiasedTTEAdj (w v : U → ℝ) : Prop :=
  ∀ θ : Params U, θ.Supp E → D.E (adjEst w v θ) = tte θ

/-- The `2n + |E|` coefficient equations of the proof of thm:TTE: [unbiasedness](goal) iff
`w_i E z_i + v_i E[1 − z_i] = 0`, `w_i E z_i = 1/n`, and the `γ_{ki}` coefficient is `1/n` on
[every edge](hyp:E). -/
theorem unbiasedTTE_iff_coef (w v : U → ℝ) :
    UnbiasedTTE D E w v ↔
      (∀ i, w i * pr D i + v i * (1 - pr D i) = 0) ∧ (∀ i, w i * pr D i = 1 / nU U) ∧
        (∀ k i, E k i → gcoef D w v k i = 1 / nU U) := by
  have : UnbiasedTTE D E w v ↔ ∀ θ : Params U, θ.Supp E →
      LF (fun i => w i * pr D i + v i * (1 - pr D i)) (fun i => w i * pr D i) (gcoef D w v) θ =
        LF 0 (fun _ => 1 / nU U) (fun _ _ => 1 / nU U) θ := by
    unfold UnbiasedTTE; simp only [E_linEst_LF, tte_LF]
  rw [this, LF_eq_iff]
  simp only [Pi.zero_apply]

/-- The `α` and `β` equations force the Horvitz–Thompson weights. -/
lemma weights_of_coef {w v : U → ℝ} {i : U} (hα : w i * pr D i + v i * (1 - pr D i) = 0)
    (hβ : w i * pr D i = 1 / nU U) :
    0 < pr D i ∧ pr D i < 1 ∧ w i = 1 / (nU U * pr D i) ∧
      v i = -1 / (nU U * (1 - pr D i)) := by
  have hn := nU_pos i
  have hp0 : pr D i ≠ 0 := by
    intro h; rw [h, mul_zero] at hβ; exact (one_div_pos.mpr hn).ne' hβ.symm
  have hp1 : 1 - pr D i ≠ 0 := by
    intro h; rw [h, mul_zero, add_zero, hβ] at hα; exact (one_div_pos.mpr hn).ne' hα
  refine ⟨lt_of_le_of_ne (pr_nonneg D i) (Ne.symm hp0),
    lt_of_le_of_ne (pr_le_one D i) (fun h => hp1 (by rw [h]; ring)), ?_, ?_⟩
  · rw [eq_div_iff (mul_ne_zero hn.ne' hp0)]
    calc w i * (nU U * pr D i) = nU U * (w i * pr D i) := by ring
      _ = 1 := by rw [hβ]; field_simp
  · rw [eq_div_iff (mul_ne_zero hn.ne' hp1)]
    have : v i * (1 - pr D i) = -(1 / nU U) := by linarith
    calc v i * (nU U * (1 - pr D i)) = nU U * (v i * (1 - pr D i)) := by ring
      _ = -1 := by rw [this]; field_simp

/-- Conversely the Horvitz–Thompson weights satisfy the `α` and `β` equations. -/
lemma coef_of_weights {i : U} (hp0 : 0 < pr D i) (hp1 : pr D i < 1) :
    (1 / (nU U * pr D i)) * pr D i + (-1 / (nU U * (1 - pr D i))) * (1 - pr D i) = 0 ∧
      (1 / (nU U * pr D i)) * pr D i = 1 / nU U := by
  have hn := (nU_pos i).ne'
  have h1 : 1 - pr D i ≠ 0 := by linarith
  exact ⟨by field_simp; ring, by field_simp⟩

/-- **thm:TTE**, as an iff. [`est(w, v)` is unbiased for TTE over the model class on
`E`](goal) iff [`0 < E z_i < 1`, `w_i = 1/(n E z_i)`, `v_i = −1/(n E[1 − z_i])` for every unit,
and `Pr(z_k = z_i) = 1` on every edge](goal). -/
theorem thm_TTE (w v : U → ℝ) :
    UnbiasedTTE D E w v ↔
      (∀ i, 0 < pr D i ∧ pr D i < 1 ∧ w i = 1 / (nU U * pr D i) ∧
          v i = -1 / (nU U * (1 - pr D i))) ∧
        (∀ k i, E k i → D.Pr (fun z => z k = z i) = 1) := by
  rw [unbiasedTTE_iff_coef]
  constructor
  · rintro ⟨hα, hβ, hγ⟩
    have hw := fun i => weights_of_coef D (hα i) (hβ i)
    refine ⟨hw, fun k i hE => ?_⟩
    obtain ⟨hp0, hp1, hwi, hvi⟩ := hw i
    have hn := (nU_pos i).ne'
    have h := hγ k i hE
    unfold gcoef at h
    rw [hwi, hvi] at h
    have h1p : 1 - pr D i ≠ 0 := by linarith
    have key : (pr D i - mm D i k) * (1 - pr D i) + pr D i * (pr D k - mm D i k) = 0 := by
      field_simp at h; linear_combination (-1 : ℝ) * h
    have t1 : 0 ≤ (pr D i - mm D i k) * (1 - pr D i) :=
      mul_nonneg (by linarith [mm_le_pr_left D i k]) (by linarith)
    have t2 : 0 ≤ pr D i * (pr D k - mm D i k) :=
      mul_nonneg hp0.le (by linarith [mm_le_pr_right D i k])
    have e1 : (pr D i - mm D i k) * (1 - pr D i) = 0 := by linarith
    have e2 : pr D i * (pr D k - mm D i k) = 0 := by linarith
    rcases mul_eq_zero.mp e1 with e1 | e1
    · rcases mul_eq_zero.mp e2 with e2 | e2
      · exact absurd e2 hp0.ne'
      · exact (Pr_zeq_eq_one_iff D k i).mpr ⟨by linarith, by linarith⟩
    · exact absurd e1 h1p
  · rintro ⟨hw, hE⟩
    refine ⟨fun i => ?_, fun i => ?_, fun k i he => ?_⟩
    · obtain ⟨hp0, hp1, hwi, hvi⟩ := hw i
      rw [hwi, hvi]; exact (coef_of_weights D hp0 hp1).1
    · obtain ⟨hp0, hp1, hwi, hvi⟩ := hw i
      rw [hwi]; exact (coef_of_weights D hp0 hp1).2
    · obtain ⟨hp0, hp1, hwi, hvi⟩ := hw i
      obtain ⟨h1, h2⟩ := (Pr_zeq_eq_one_iff D k i).mp (hE k i he)
      unfold gcoef
      rw [hwi, h1, ← h2, h1, sub_self, mul_zero, add_zero]
      exact (coef_of_weights D hp0 hp1).2

/-- **The last sentence of thm:TTE is false.** Under the all-or-nothing design with [`0 < q <
1`](hyp:hq0,hq1) the Horvitz–Thompson weights give [an unbiased estimator of TTE](goal) on [any
network](hyp:E), the complete graph included. -/
theorem aon_unbiasedTTE (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    UnbiasedTTE (aonDesign q hq0.le hq1.le) E (fun _ => 1 / (nU U * q))
      (fun _ => -1 / (nU U * (1 - q))) := by
  rw [thm_TTE]
  refine ⟨fun i => ?_, fun k i _ => ?_⟩
  · rw [pr_aon]; exact ⟨hq0, hq1, rfl, rfl⟩
  · rw [Pr_zeq_eq_one_iff, pr_aon, pr_aon, mm_aon]; exact ⟨rfl, rfl⟩

/-- The paper's claim "no unbiased individually weighted linear estimator exists if the network
is fully connected" [fails](goal) already for two units joined in both directions (the
complete graph without self-loops). -/
theorem thm_TTE_last_sentence_false :
    ¬ ∀ D : FiniteDesign (Fin 2 → Bool),
        ¬ ∃ w v, UnbiasedTTE D (fun k i => k ≠ i) w v := by
  intro h
  exact h _ ⟨_, _, aon_unbiasedTTE (fun k i => k ≠ i) (1 / 2) (by norm_num) (by norm_num)⟩

/-- **Repaired last sentence of thm:TTE.** If [the network connects every pair of
units](hyp:hconn) (in its symmetric-transitive closure), [an unbiased individually weighted linear
estimator for TTE exists](goal) iff the design is all-or-nothing almost surely and
`0 < E z_i < 1`. -/
theorem thm_TTE_connected (hconn : ∀ i j, Relation.EqvGen E i j) :
    (∃ w v, UnbiasedTTE D E w v) ↔
      (∀ i j, D.Pr (fun z => z i = z j) = 1) ∧ (∀ i, 0 < pr D i ∧ pr D i < 1) := by
  constructor
  · rintro ⟨w, v, h⟩
    obtain ⟨hw, hE⟩ := (thm_TTE D E w v).mp h
    refine ⟨fun i j => ?_, fun i => ⟨(hw i).1, (hw i).2.1⟩⟩
    induction hconn i j with
    | rel x y hxy => exact hE x y hxy
    | refl x => exact (Pr_eq_one_iff D _).mpr fun z _ => rfl
    | symm x y _ ih =>
      exact (Pr_eq_one_iff D _).mpr fun z hz => ((Pr_eq_one_iff D _).mp ih z hz).symm
    | trans x y t _ _ ih1 ih2 =>
      exact (Pr_eq_one_iff D _).mpr fun z hz =>
        ((Pr_eq_one_iff D _).mp ih1 z hz).trans ((Pr_eq_one_iff D _).mp ih2 z hz)
  · rintro ⟨hall, hp⟩
    refine ⟨fun i => 1 / (nU U * pr D i), fun i => -1 / (nU U * (1 - pr D i)), ?_⟩
    rw [thm_TTE]
    exact ⟨fun i => ⟨(hp i).1, (hp i).2, rfl, rfl⟩, fun k i _ => hall k i⟩

/-- **Bias of the HT-weighted estimator** (display after thm:TTE). With [`0 < E z_i <
1`](hyp:hp), for [every parameter](hyp:θ),
[`E[est] − TTE = (1/n) Σ_{k,i} (Cov(z_i, z_k)/Var(z_i) − 1) γ_{ki}`](goal). -/
theorem bias_HT (hp : ∀ i, 0 < pr D i ∧ pr D i < 1) (θ : Params U) :
    D.E (linEst (fun i => 1 / (nU U * pr D i)) (fun i => -1 / (nU U * (1 - pr D i))) θ) - tte θ =
      (1 / nU U) * ∑ k, ∑ i,
        (D.Cov (fun z => zr z i) (fun z => zr z k) / D.Var (fun z => zr z i) - 1) * θ.γ k i := by
  rw [E_linEst_LF, tte_LF]
  unfold LF
  have hA : ∑ i, ((1 / (nU U * pr D i)) * pr D i +
      (-1 / (nU U * (1 - pr D i))) * (1 - pr D i)) * θ.α i = 0 :=
    sum_eq_zero fun i _ => by rw [(coef_of_weights D (hp i).1 (hp i).2).1, zero_mul]
  have hB : ∑ i, (1 / (nU U * pr D i)) * pr D i * θ.β i = ∑ i, 1 / nU U * θ.β i :=
    sum_congr rfl fun i _ => by rw [(coef_of_weights D (hp i).1 (hp i).2).2]
  rw [hA, hB]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_add]
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Cov_zr, Var_zr]
  have hn := (nU_pos i).ne'
  have h0 := (hp i).1.ne'
  have h1 : 1 - pr D i ≠ 0 := by linarith [(hp i).2]
  unfold gcoef
  field_simp
  ring

end TTE

/-! ### Theorem 2 (thm:TTE_2), Corollary (thm:TTE_corr) and §7 -/

section TTE2

variable (D : FiniteDesign (U → Bool)) (E : U → U → Prop)

/-- Coefficient matching for `est_{−α}` (proof of thm:TTE_2): [unbiasedness for
TTE](goal) iff `w_i E z_i = 1/n` for every unit and the `γ_{ki}` coefficient is `1/n` on
[every edge](hyp:E). -/
theorem thm_TTE_2_iff (w v : U → ℝ) :
    UnbiasedTTEAdj D E w v ↔
      (∀ i, w i * pr D i = 1 / nU U) ∧ (∀ k i, E k i → gcoef D w v k i = 1 / nU U) := by
  have : UnbiasedTTEAdj D E w v ↔ ∀ θ : Params U, θ.Supp E →
      LF 0 (fun i => w i * pr D i) (gcoef D w v) θ =
        LF 0 (fun _ => 1 / nU U) (fun _ _ => 1 / nU U) θ := by
    unfold UnbiasedTTEAdj; simp only [E_adjEst_LF, tte_LF]
  rw [this, LF_eq_iff]
  simp

/-- **thm:TTE_2, corrected sign.** If [`0 < E z_i < 1`](hyp:hp) and on [every edge](hyp:hcond)
`E[z_i(1 − z_k)] (1 − E z_i) = ρ_i E z_i E[(1 − z_i) z_k]` (the paper's ratio condition
multiplied out), then [`(1/n) Σ (z_i/E z_i + (1 − z_i) ρ_i/E[1 − z_i]) (Y_i − α_i)` is unbiased
for TTE](goal). The paper prints `−` in front of the control term; see
`thm_TTE_2_printed_biased`. -/
theorem thm_TTE_2 (ρ : U → ℝ) (hp : ∀ i, 0 < pr D i ∧ pr D i < 1)
    (hcond : ∀ k i, E k i →
      (pr D i - mm D i k) * (1 - pr D i) = ρ i * pr D i * (pr D k - mm D i k)) :
    UnbiasedTTEAdj D E (fun i => 1 / (nU U * pr D i)) (fun i => ρ i / (nU U * (1 - pr D i))) := by
  rw [thm_TTE_2_iff]
  refine ⟨fun i => (coef_of_weights D (hp i).1 (hp i).2).2, fun k i hE => ?_⟩
  have hn := (nU_pos i).ne'
  have h0 := (hp i).1.ne'
  have h1 : 1 - pr D i ≠ 0 := by linarith [(hp i).2]
  have h := hcond k i hE
  unfold gcoef
  field_simp
  linear_combination (-1 : ℝ) * h

/-- **The printed thm:TTE_2 estimator is biased.** Two units, complete randomization treating
one of them, the single edge `0 → 1`, `ρ ≡ 1`: [the paper's ratio condition holds, yet the
estimator with `− (1 − z_i) ρ_i / E[1 − z_i]` is not unbiased](goal). -/
theorem thm_TTE_2_printed_biased :
    let D := crd (U := Fin 2) 1 (by simp)
    let E : Fin 2 → Fin 2 → Prop := fun k i => k = 0 ∧ i = 1
    (∀ k i, E k i →
      (pr D i - mm D i k) * (1 - pr D i) = 1 * pr D i * (pr D k - mm D i k)) ∧
    ¬ UnbiasedTTEAdj D E (fun i => 1 / (nU (Fin 2) * pr D i))
        (fun i => -1 / (nU (Fin 2) * (1 - pr D i))) := by
  intro D E
  have hp : ∀ i, pr D i = 1 / 2 := fun i => by
    simp only [D, pr_crd, Fintype.card_fin]; norm_num
  have hm : mm D 1 0 = 0 := by
    simp only [D]; rw [mm_crd 1 _ (by decide)]; simp
  have hn : nU (Fin 2) = 2 := by simp [nU]
  refine ⟨?_, ?_⟩
  · rintro k i ⟨rfl, rfl⟩
    rw [hp, hp, hm]; ring
  · rw [thm_TTE_2_iff]
    rintro ⟨_, hγ⟩
    have h := hγ 0 1 ⟨rfl, rfl⟩
    unfold gcoef at h
    simp only [hp, hm, hn] at h
    norm_num at h

/-- **thm:TTE_corr.** If [`E z_i > 0` for every unit](hyp:hp) and [the marginals agree across
every edge](hyp:heq), then [the simple estimator `(1/n) Σ (Y_i − α_i)/E z_i` is unbiased for
TTE](goal). (`E z_i < 1` is not needed.) -/
theorem thm_TTE_corr (hp : ∀ i, 0 < pr D i) (heq : ∀ k i, E k i → pr D k = pr D i) :
    UnbiasedTTEAdj D E (fun i => 1 / (nU U * pr D i)) (fun i => 1 / (nU U * pr D i)) := by
  rw [thm_TTE_2_iff]
  refine ⟨fun i => ?_, fun k i hE => ?_⟩
  · have hn := (nU_pos i).ne'; have := (hp i).ne'; field_simp
  · have hn := (nU_pos i).ne'; have := (hp i).ne'
    unfold gcoef
    rw [heq k i hE]
    field_simp; ring

/-- **thm:TTE_corr, second part.** If [every marginal is `p`](hyp:hp), then [the simple
estimator equals `(1/p)((1/n) Σ Y_i − (1/n) Σ α_i)` at every assignment](goal). -/
theorem thm_TTE_corr_const (p : ℝ) (hp : ∀ i, pr D i = p) (θ : Params U) (z : U → Bool) :
    adjEst (fun i => 1 / (nU U * pr D i)) (fun i => 1 / (nU U * pr D i)) θ z =
      (1 / p) * ((1 / nU U) * ∑ i, θ.Y i z - (1 / nU U) * ∑ i, θ.α i) := by
  unfold adjEst
  simp only [hp]
  have : ∀ i, (1 / (nU U * p) * zr z i + 1 / (nU U * p) * (1 - zr z i)) * (θ.Y i z - θ.α i) =
      1 / (nU U * p) * (θ.Y i z - θ.α i) := fun i => by ring
  simp only [this, ← mul_sum, sum_sub_distrib]
  ring

/-- **Bias of the simple estimator** (§7). For [positive marginals](hyp:hp) and [every
parameter](hyp:θ), [`E[est] − TTE = (1/n) Σ_{k,i} (E z_k/E z_i − 1) γ_{ki}`](goal). -/
theorem bias_simple (hp : ∀ i, pr D i ≠ 0) (θ : Params U) :
    D.E (adjEst (fun i => 1 / (nU U * pr D i)) (fun i => 1 / (nU U * pr D i)) θ) - tte θ =
      (1 / nU U) * ∑ k, ∑ i, (pr D k / pr D i - 1) * θ.γ k i := by
  rw [E_adjEst_LF, tte_LF]
  unfold LF
  have hB : ∑ i, (1 / (nU U * pr D i)) * pr D i * θ.β i = ∑ i, 1 / nU U * θ.β i :=
    sum_congr rfl fun i _ => by
      have hn := (nU_pos i).ne'; have := hp i; congr 1; field_simp
  rw [hB]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_add]
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hn := (nU_pos i).ne'
  have h0 := hp i
  unfold gcoef
  field_simp
  ring

end TTE2

end YuAiroldiBorgsChayes
