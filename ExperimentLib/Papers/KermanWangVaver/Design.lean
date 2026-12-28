module

public import ExperimentLib.Papers.KermanWangVaver.Asymptotics
public import ExperimentLib.Statistics.GeoExperiments.Basic

/-!
# Kerman, Wang, and Vaver (2017): the design process

Section 4 of [kerman2017] predicts the CI half-width of a planned geo experiment. Step 1 pairs
geos sorted by volume and treats one of each pair at random; step 3 cuts `T` circular pseudo
data sets of `N_exp` days from a historical series of `T` days. Section 4.2 argues that scaling
the ad spend by `f` scales the half-width by `1/f`, Section 4.3 works an example, and Section 9.6
shows how the scale (8) responds to rescaling the control and treatment series.

## Main results

* `card_pair_choices_mem`: in the paired assignment each geo is treated in half the
  assignments.
* `window_injective`, `window_T_sub_one`, `window_image_eq_univ`: the circular data sets.
* `section42_event`, `section42_measure`, `section42_halfWidth`, `section42_scale`: the `1/f`
  scaling.
* `section43_*`: the arithmetic of the worked example.
* `section96_control`, `section96_treatment`: the scale (8) is invariant under rescaling `x`,
  and scales with `y`.
* `section96_treatment_lt`, `section96_treatment_cost`: a larger treatment group raises the scale
  at fixed cost, and leaves it unchanged when the cost grows in proportion.

## References

* [kerman2017], Sections 4.1 to 4.3 and 9.6.
-/

@[expose] public section

open Finset Matrix MeasureTheory ExperimentLib.Statistics.Regression
  ExperimentLib.Statistics.GeoExperiments

namespace ExperimentLib.KermanWangVaver

/-! ### Section 4.1, step 1: the paired assignment -/

/-- **Section 4.1, step 1.** Geos `(k, r)`, `r < 2`, form the `k`-th adjacent pair in the
ranking by pretest volume. Choosing one geo of every pair for treatment, each geo is treated in
exactly half of the `2^K` assignments, so with uniform choices it is treated with
probability `1/2`. -/
theorem card_pair_choices_mem {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) (r : Fin 2) :
    #{c : κ → Fin 2 | (k, r) ∈ rankGroupTreated c} * 2 = 2 ^ Fintype.card κ := by
  rw [card_rankGroup_choices_mem k r]
  simp

/-! ### Section 4.1, step 3: circular pseudo data sets -/

/-- **Section 4.1, step 3.** Day `k < N_exp` of data set `i`, with the `T` historical days
indexed `0, …, T - 1` (the paper's days `1, …, T`): `(i + k) mod T`. -/
def window (T N : ℕ) [NeZero T] (i : Fin T) (k : Fin N) : Fin T :=
  ⟨(i + k) % T, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne T))⟩

/-- The `T` data sets are distinct as sequences of days when `N_exp ≥ 1`: they start on
different days. -/
theorem window_injective (T N : ℕ) [NeZero T] (hN : 0 < N) :
    Function.Injective (window T N) := by
  intro i j hij
  have h := congrFun hij ⟨0, hN⟩
  simp only [window, Fin.mk.injEq, add_zero, Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt] at h
  exact Fin.ext h

/-- **The paper's example.** In the paper's 1-based days, data set `D_{T-1}` (here the data set
starting at index `T - 2`) is `{T - 1, T, 1, 2, …, N_exp - 2}`: day `k` of it is `T - 1` for
`k = 0`, `T` for `k = 1`, and `k - 1` for `2 ≤ k < T + 2`. -/
theorem window_T_sub_one (T N : ℕ) [NeZero T] (hT : 2 ≤ T) (k : Fin N) (hk : (k : ℕ) < T + 2) :
    (window T N ⟨T - 2, by omega⟩ k : ℕ) + 1 =
      if (k : ℕ) = 0 then T - 1 else if (k : ℕ) = 1 then T else k - 1 := by
  simp only [window]
  split_ifs with h0 h1
  · rw [h0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
  · have : T - 2 + k = (k - 2) + T := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- As sets of days, the data sets all coincide once `N_exp ≥ T`: each contains every day. -/
theorem window_image_eq_univ (T N : ℕ) [NeZero T] (hN : T ≤ N) (i : Fin T) :
    univ.image (window T N i) = univ := by
  refine eq_univ_of_forall fun j ↦ mem_image.mpr ?_
  by_cases hij : (i : ℕ) ≤ j
  · refine ⟨⟨j - i, by omega⟩, mem_univ _, Fin.ext ?_⟩
    simp only [window]
    rw [show (i : ℕ) + (j - i) = j by omega, Nat.mod_eq_of_lt j.isLt]
  · refine ⟨⟨j + T - i, by omega⟩, mem_univ _, Fin.ext ?_⟩
    simp only [window]
    rw [show (i : ℕ) + (j + T - i) = j + T by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt j.isLt]

/-! ### Section 4.2: scaling the ad spend -/

/-- **Section 4.2.** For `f > 0`, the event `Δ_resp/(f Δ_cost) < u/f` is the event
`Δ_resp/Δ_cost < u`. -/
theorem section42_event {Ω : Type*} (R C : Ω → ℝ) (u f : ℝ) (hf : 0 < f) :
    {ω | R ω / (f * C ω) < u / f} = {ω | R ω / C ω < u} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [show R ω / (f * C ω) = R ω / C ω / f by rw [div_div, mul_comm],
    div_lt_div_iff_of_pos_right hf]

/-- **Section 4.2.** Hence `Pr(Δ_resp/(f Δ_cost) < u/f | y) = Pr(Δ_resp/Δ_cost < u | y)`: the
`α`-quantile of iROAS is divided by `f`. -/
theorem section42_measure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (R C : Ω → ℝ)
    (u f : ℝ) (hf : 0 < f) :
    μ {ω | R ω / (f * C ω) < u / f} = μ {ω | R ω / C ω < u} := by
  rw [section42_event R C u f hf]

/-- **Section 4.2.** The half-width `(q_hi - q_lo)/2` of an interval between two quantiles is
multiplied by `1/f` when both quantiles are. -/
theorem section42_halfWidth (qlo qhi f : ℝ) :
    (qhi / f - qlo / f) / 2 = 1 / f * ((qhi - qlo) / 2) := by
  ring

/-- **Section 4.2, through Equation (8).** Multiplying the cost intensity `c̄` by `f` divides the
scale (8) by `f`. The half-width is this scale times a t quantile, whatever the location of the
posterior, so this does not need `Δ_resp` to stay the same when the spend changes. -/
theorem section42_scale (V : Matrix (Fin 2) (Fin 2) ℝ) (s f cbar T a : ℝ) :
    scaleIROAS V s (f * cbar) T a = scaleIROAS V s cbar T a / f := by
  rw [scaleIROAS, scaleIROAS]
  ring

/-! ### Section 4.3: the worked example -/

/-- **Section 4.3.** The rescaled half-width `0.5 · 22,000/20,000 = 0.55`. -/
theorem section43_rescaled : (0.5 : ℝ) * 22000 / 20000 = 0.55 := by norm_num

/-- **Section 4.3.** The predicted cost of a unit half-width, `20,000 · 0.55 = 11,000`. -/
theorem section43_predicted : (20000 : ℝ) * 0.55 = 11000 := by norm_num

/-- **Section 4.3.** The actual cost of a unit half-width, `18,273 · 0.62 = 11,329.26`
(printed `11,329`). -/
theorem section43_actual : (18273 : ℝ) * 0.62 = 11329.26 := by norm_num

/-- **Section 4.3.** The two differ by about 3%: the ratio is between `1.029` and `1.03`. -/
theorem section43_three_percent :
    (1.029 : ℝ) < 18273 * 0.62 / (20000 * 0.55) ∧ 18273 * 0.62 / (20000 * 0.55) < (1.03 : ℝ) := by
  norm_num

/-! ### Section 9.6: rescaling the control and treatment series -/

variable {ι : Type*} [Fintype ι]

/-- The classical residual standard deviation `s = (Σ_i r_i² / (n - 2))^{1/2}`. -/
noncomputable def residSD (X : Matrix ι (Fin 2) ℝ) (y : ι → ℝ) : ℝ :=
  Real.sqrt ((∑ i, olsResid X y i ^ 2) / (Fintype.card ι - 2))

/-- The scale (8) of the posterior of iROAS from the pretest series `x` and `y`, the cost
intensity `c̄`, the test length `T`, and the test-period mean `x̄_T = a`. -/
noncomputable def tbrScale (x y : ι → ℝ) (cbar T a : ℝ) : ℝ :=
  scaleIROAS (pretestV x) (residSD (simpleDesign x) y) cbar T a

omit [Fintype ι] in
theorem diag_ne_zero {κ : ℝ} (hκ : κ ≠ 0) : ∀ i, (![1, κ] : Fin 2 → ℝ) i ≠ 0 := by
  intro i; fin_cases i <;> simp [hκ]

/-- **Section 9.6.** Under `x ↦ κ x`, `v_α` is unchanged. -/
theorem section96_v_alpha (x : ι → ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    pretestV (κ • x) 0 0 = pretestV x 0 0 := by
  rw [pretestV, simpleDesign_smul, inv_gram_mul_diagonal _ _ (diag_ne_zero hκ)]
  simp

/-- **Section 9.6.** Under `x ↦ κ x`, `v_{αβ}` is scaled by `1/κ`. -/
theorem section96_v_alpha_beta (x : ι → ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    pretestV (κ • x) 0 1 = pretestV x 0 1 / κ := by
  rw [pretestV, simpleDesign_smul, inv_gram_mul_diagonal _ _ (diag_ne_zero hκ)]
  simp

/-- **Section 9.6.** Under `x ↦ κ x`, `v_β` is scaled by `1/κ²`. -/
theorem section96_v_beta (x : ι → ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    pretestV (κ • x) 1 1 = pretestV x 1 1 / κ ^ 2 := by
  rw [pretestV, simpleDesign_smul, inv_gram_mul_diagonal _ _ (diag_ne_zero hκ)]
  simp [sq]

/-- **Section 9.6.** The terms under the square root of (8) do not change when `x_t`, and hence
`x̄_T`, are multiplied by `κ`. -/
theorem section96_quad (x : ι → ℝ) {κ : ℝ} (hκ : κ ≠ 0) (a : ℝ) :
    tbrQuad (pretestV (κ • x)) (κ * a) = tbrQuad (pretestV x) a := by
  rw [tbrQuad, tbrQuad, section96_v_alpha x hκ, section96_v_alpha_beta x hκ,
    section96_v_beta x hκ]
  field_simp

/-- **Section 9.6.** "Residuals do not change": the least-squares residuals are the same after
`x ↦ κ x`. -/
theorem section96_resid (x y : ι → ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    olsResid (simpleDesign (κ • x)) y = olsResid (simpleDesign x) y := by
  rw [simpleDesign_smul]
  refine olsResid_mul_of_isUnit _ _ ?_ y
  simp [det_diagonal, Fin.prod_univ_two, hκ]

/-- **Section 9.6, control group volume.** Multiplying `x_t` (pretest and test) by `κ ≠ 0`
leaves the scale (8) unchanged. -/
theorem section96_control (x y : ι → ℝ) {κ : ℝ} (hκ : κ ≠ 0) (cbar T a : ℝ) :
    tbrScale (κ • x) y cbar T (κ * a) = tbrScale x y cbar T a := by
  rw [tbrScale, tbrScale, scaleIROAS, scaleIROAS, residSD, residSD, section96_resid x y hκ,
    section96_quad x hκ a]

/-- **Section 9.6.** Multiplying `y_t` by `κ ≥ 0` multiplies `s` by `κ`. -/
theorem section96_residSD_smul (X : Matrix ι (Fin 2) ℝ) (y : ι → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    residSD X (κ • y) = κ * residSD X y := by
  rw [residSD, residSD, olsResid_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, mul_div_assoc]
  rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ]

/-- **Section 9.6, treatment group volume.** Multiplying `y_t` by `κ ≥ 0`, with the cost
fixed, multiplies the scale (8) by `κ`; so halving the treatment volume halves it
(Section 4.2). -/
theorem section96_treatment (x y : ι → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (cbar T a : ℝ) :
    tbrScale x (κ • y) cbar T a = κ * tbrScale x y cbar T a := by
  rw [tbrScale, tbrScale, scaleIROAS, scaleIROAS, section96_residSD_smul _ _ hκ]
  ring

/-- **Section 9.6, a larger treatment group at fixed cost.** If the scale (8) is positive,
multiplying `y_t` by `κ > 1` with the cost fixed strictly increases it, so it does not "lower
uncertainty". -/
theorem section96_treatment_lt (x y : ι → ℝ) {κ : ℝ} (hκ : 1 < κ) {cbar T a : ℝ}
    (hpos : 0 < tbrScale x y cbar T a) :
    tbrScale x y cbar T a < tbrScale x (κ • y) cbar T a := by
  rw [section96_treatment x y (by linarith) cbar T a]
  exact lt_mul_of_one_lt_left hpos hκ

/-- **Section 9.6, a larger treatment group with proportional cost.** If `y_t` and the cost
intensity `c̄` are both multiplied by `κ > 0`, the scale (8) does not change. -/
theorem section96_treatment_cost (x y : ι → ℝ) {κ : ℝ} (hκ : 0 < κ) (cbar T a : ℝ) :
    tbrScale x (κ • y) (κ * cbar) T a = tbrScale x y cbar T a := by
  rw [section96_treatment x y hκ.le, tbrScale, tbrScale, section42_scale]
  exact mul_div_cancel₀ _ hκ.ne'

end ExperimentLib.KermanWangVaver
