/-
The p-values of the band tests themselves (Lindon, Sanden & Shirikian, arXiv:2205.14762v2,
Theorem 3.4, Corollary 3.5, §3.2.6, eqs. (11)–(14), (24) and (25)), and the failures of eq. (12)
and of Appendix B's nonemptiness claim on actual samples.

`PValue.lean` evaluates the p-value of a threshold family "reject at `α` iff
`ε_{n_a}(α/2) + ε_{n_b}(α/2) < D`" for a number `D`. Here `D` is `‖d^+‖∞`, `‖d^-‖∞` or `‖d‖∞` of two
empirical distribution functions and the family is the paper's test.

* `pLE`, `pGE`, `pEQ`: the p-values (eq. (24)) of the tests of `A ≼ B`, `A ≽ B`, `A =ᵈ B`.
* `pLE_eq_root`, `pGE_eq_root` (**eqs. (11), (14), (25)**): the p-value is `min(1, root)`.
* `dkwEps_add_closedRoot`, `pLE_eq_closedRoot`: for any sample sizes the root is
  `4 exp(−2D²/(n_a^{−1/2} + n_b^{−1/2})²)`, so no numerical root finding is needed.
* `pLE_equal_eq` (**eq. (12), corrected**), `pLE_sandwich` (**eq. (13)**).
* `pEQ_eq_min`, `pEQ_equal_eq`, `pEQ_sandwich` (**§3.2.6**).
* `printedPValue_lt_pLE`, `printedPValue_false_rejection` (**eq. (12) as printed is false**): the
  printed value is below the p-value whenever it is below `1`; with eight observations equal to
  `1` in arm A and eight equal to `0` in arm B it is below `0.05` while the level-`0.05` test does
  not reject.
* `appendixB_nonempty_false` (**Appendix B**): with one observation per arm, `d_{n_a,n_b}(x) > 0`
  at some `x` and no level in `(0, 1]` rejects.
* `measure_tolerance_le` (**§3.2.7**).
-/
module

public import ExperimentLib.Papers.LindonSandenShirikian.Witness
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open MeasureTheory Set

namespace ExperimentLib
namespace LindonSandenShirikian

variable {X : Type*}

/-! ### Rejection in terms of `‖d^+‖∞` and `‖d^-‖∞` -/

/-- For `s ≥ 0`, `s < ‖f^+‖∞` iff `s < f x` for some `x`, where `f^+ = max(f, 0)`. -/
lemma lt_supNorm_posPart_iff [Nonempty X] {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) {s : ℝ}
    (hs : 0 ≤ s) : s < supNorm (fun x => max (f x) 0) ↔ ∃ x, s < f x := by
  have hb : BddAbove (range fun x => |max (f x) 0|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    show |max (f x) 0| ≤ 1
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hf x)) zero_le_one
  unfold supNorm
  rw [lt_ciSup_iff hb]
  refine exists_congr fun x => ?_
  rw [abs_of_nonneg (le_max_right _ _), lt_max_iff]
  exact ⟨fun h => h.resolve_right (not_lt.2 hs), Or.inl⟩

lemma supNorm_nonneg (f : X → ℝ) : 0 ≤ supNorm f := Real.iSup_nonneg fun _ => abs_nonneg _

variable {Ga Gb : X → ℝ}

/-- **Theorem 3.4.** Some `d^l(x) > 0` iff `‖d^+‖∞ > ε_a + ε_b`, with `d^+ = max(F_{n_b} − F_{n_a},
0)`. -/
theorem exists_diffL_pos_iff_posNorm [Nonempty X] {εa εb : ℝ} (hGa : UnitValued Ga)
    (hGb : UnitValued Gb) (hεa : 0 < εa) (hεb : 0 < εb) :
    (∃ x, 0 < diffL Ga Gb εa εb x) ↔ εa + εb < supNorm (fun x => max (Gb x - Ga x) 0) := by
  rw [lt_supNorm_posPart_iff (abs_diff_le_one hGa hGb) (by positivity)]
  exact exists_congr fun x => diffL_pos_iff hGa hGb hεa hεb x

/-- **Corollary 3.5.** Some `d^u(x) < 0` iff `‖d^-‖∞ > ε_a + ε_b`, with
`d^- = max(−(F_{n_b} − F_{n_a}), 0)`. -/
theorem exists_diffU_neg_iff_negNorm [Nonempty X] {εa εb : ℝ} (hGa : UnitValued Ga)
    (hGb : UnitValued Gb) (hεa : 0 < εa) (hεb : 0 < εb) :
    (∃ x, diffU Ga Gb εa εb x < 0) ↔ εa + εb < supNorm (fun x => max (-(Gb x - Ga x)) 0) := by
  rw [lt_supNorm_posPart_iff (fun x => by rw [abs_neg]; exact abs_diff_le_one hGa hGb x)
    (by positivity)]
  refine exists_congr fun x => ?_
  rw [diffU_neg_iff hGa hGb hεa hεb x, neg_sub]

/-! ### The p-values of the three tests -/

/-- The p-value (eq. (24)) of the test of `A ≼ B` that rejects at level `α` when some
`d^l(α, x) > 0`. -/
noncomputable def pLE (Ga Gb : X → ℝ) (na nb : ℝ) : ℝ :=
  pValueOf fun α => ∃ x, 0 < diffL Ga Gb (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x

/-- The p-value of the test of `A ≽ B` that rejects at level `α` when some `d^u(α, x) < 0`. -/
noncomputable def pGE (Ga Gb : X → ℝ) (na nb : ℝ) : ℝ :=
  pValueOf fun α => ∃ x, diffU Ga Gb (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x < 0

/-- The p-value of the test of `A =ᵈ B` that rejects at level `α` when some `d^l(α, x) > 0` or some
`d^u(α, x) < 0`. -/
noncomputable def pEQ (Ga Gb : X → ℝ) (na nb : ℝ) : ℝ :=
  pValueOf fun α => ∃ x, 0 < diffL Ga Gb (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x ∨
    diffU Ga Gb (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x < 0

/-- The p-value depends only on which levels in `(0, 1)` reject. -/
lemma pValueOf_congr {rej₁ rej₂ : ℝ → Prop} (h : ∀ α, 0 < α → α < 1 → (rej₁ α ↔ rej₂ α)) :
    pValueOf rej₁ = pValueOf rej₂ :=
  le_antisymm (pValueOf_anti fun α h0 h1 => (h α h0 h1).2)
    (pValueOf_anti fun α h0 h1 => (h α h0 h1).1)

section PValues

variable [Nonempty X] {na nb n : ℝ}

/-- `p^≼` is the p-value of the threshold family at `‖d^+‖∞`. -/
lemma pLE_eq_threshold (hGa : UnitValued Ga) (hGb : UnitValued Gb) (ha : 0 < na) (hb : 0 < nb) :
    pLE Ga Gb na nb = pValueOf fun α =>
      dkwEps na (α / 2) + dkwEps nb (α / 2) < supNorm (fun x => max (Gb x - Ga x) 0) :=
  pValueOf_congr fun _ h0 _ => exists_diffL_pos_iff_posNorm hGa hGb
    (dkwEps_pos ha (half_pos h0) (by linarith)) (dkwEps_pos hb (half_pos h0) (by linarith))

/-- `p^≽` is the p-value of the threshold family at `‖d^-‖∞`. -/
lemma pGE_eq_threshold (hGa : UnitValued Ga) (hGb : UnitValued Gb) (ha : 0 < na) (hb : 0 < nb) :
    pGE Ga Gb na nb = pValueOf fun α =>
      dkwEps na (α / 2) + dkwEps nb (α / 2) < supNorm (fun x => max (-(Gb x - Ga x)) 0) :=
  pValueOf_congr fun _ h0 _ => exists_diffU_neg_iff_negNorm hGa hGb
    (dkwEps_pos ha (half_pos h0) (by linarith)) (dkwEps_pos hb (half_pos h0) (by linarith))

/-- The p-value of the test of `A =ᵈ B` is that of the threshold family at `‖d‖∞`. -/
lemma pEQ_eq_threshold (hGa : UnitValued Ga) (hGb : UnitValued Gb) (ha : 0 < na) (hb : 0 < nb) :
    pEQ Ga Gb na nb = pValueOf fun α =>
      dkwEps na (α / 2) + dkwEps nb (α / 2) < supNorm (fun x => Gb x - Ga x) :=
  pValueOf_congr fun _ h0 _ => exists_reject_two_iff hGa hGb
    (dkwEps_pos ha (half_pos h0) (by linarith)) (dkwEps_pos hb (half_pos h0) (by linarith))

/-- **Theorem 3.4, eqs. (11) and (25).** If `α* > 0` is a root of
`‖d^+‖∞ = ε_{n_a}(α/2) + ε_{n_b}(α/2)`, the p-value of the test of `A ≼ B` is `min(1, α*)`. -/
theorem pLE_eq_root (hGa : UnitValued Ga) (hGb : UnitValued Gb) (ha : 0 < na) (hb : 0 < nb)
    {αs : ℝ} (h0 : 0 < αs)
    (hroot : dkwEps na (αs / 2) + dkwEps nb (αs / 2) = supNorm (fun x => max (Gb x - Ga x) 0)) :
    pLE Ga Gb na nb = min 1 αs := by
  rw [pLE_eq_threshold hGa hGb ha hb]
  exact pValueOf_root ha hb h0 hroot

/-- **Corollary 3.5, eq. (14).** If `α* > 0` is a root of
`‖d^-‖∞ = ε_{n_a}(α/2) + ε_{n_b}(α/2)`, the p-value of the test of `A ≽ B` is `min(1, α*)`. -/
theorem pGE_eq_root (hGa : UnitValued Ga) (hGb : UnitValued Gb) (ha : 0 < na) (hb : 0 < nb)
    {αs : ℝ} (h0 : 0 < αs)
    (hroot : dkwEps na (αs / 2) + dkwEps nb (αs / 2) =
      supNorm (fun x => max (-(Gb x - Ga x)) 0)) :
    pGE Ga Gb na nb = min 1 αs := by
  rw [pGE_eq_threshold hGa hGb ha hb]
  exact pValueOf_root ha hb h0 hroot

/-- The closed form of the root of eq. (11) for any sample sizes,
`4 exp(−2D²/(n_a^{−1/2} + n_b^{−1/2})²)`. -/
noncomputable def closedRoot (na nb D : ℝ) : ℝ :=
  4 * Real.exp (-(2 * D ^ 2 / (1 / √na + 1 / √nb) ^ 2))

omit [Nonempty X] in
/-- `closedRoot` solves eq. (11): `ε_{n_a}(α*/2) + ε_{n_b}(α*/2) = D`. In particular a root exists
for every `D ≥ 0`. -/
theorem dkwEps_add_closedRoot (ha : 0 < na) (hb : 0 < nb) {D : ℝ} (hD : 0 ≤ D) :
    dkwEps na (closedRoot na nb D / 2) + dkwEps nb (closedRoot na nb D / 2) = D := by
  have hsa : 0 < √na := Real.sqrt_pos.2 ha
  have hsb : 0 < √nb := Real.sqrt_pos.2 hb
  set s := 1 / √na + 1 / √nb with hs
  have hs0 : 0 < s := by positivity
  have key : ∀ m : ℝ, 0 < m → dkwEps m (closedRoot na nb D / 2) = D / s * (1 / √m) := by
    intro m hm
    have hsm : 0 < √m := Real.sqrt_pos.2 hm
    have e1 : 2 / (closedRoot na nb D / 2) = Real.exp (2 * D ^ 2 / s ^ 2) := by
      unfold closedRoot
      rw [← hs, Real.exp_neg]
      have := (Real.exp_pos (2 * D ^ 2 / s ^ 2)).ne'
      field_simp
      norm_num
    unfold dkwEps
    rw [e1, Real.log_exp]
    have e2 : 2 * D ^ 2 / s ^ 2 / (2 * m) = (D / s * (1 / √m)) ^ 2 := by
      have hm' : √m ^ 2 = m := Real.sq_sqrt hm.le
      rw [mul_pow, div_pow, div_pow, hm']
      field_simp
    rw [e2, Real.sqrt_sq (by positivity)]
  rw [key na ha, key nb hb, ← mul_add, ← hs]
  field_simp

/-- **The p-value of the test of `A ≼ B` in closed form for any sample sizes**,
`min(1, 4 exp(−2‖d^+‖∞²/(n_a^{−1/2} + n_b^{−1/2})²))`. The paper says that for `n_a ≠ n_b` the root
must be found numerically. -/
theorem pLE_eq_closedRoot (hGa : UnitValued Ga) (hGb : UnitValued Gb) (ha : 0 < na)
    (hb : 0 < nb) :
    pLE Ga Gb na nb = min 1 (closedRoot na nb (supNorm fun x => max (Gb x - Ga x) 0)) :=
  pLE_eq_root hGa hGb ha hb (by unfold closedRoot; positivity)
    (dkwEps_add_closedRoot ha hb (supNorm_nonneg _))

/-- **Eq. (12), corrected.** With `n_a = n_b = n` the p-value of the test of `A ≼ B` is
`min(1, 4 exp(−n‖d^+‖∞²/2))`. -/
theorem pLE_equal_eq (hGa : UnitValued Ga) (hGb : UnitValued Gb) (hn : 0 < n) :
    pLE Ga Gb n n =
      min 1 (4 * Real.exp (-(n * supNorm (fun x => max (Gb x - Ga x) 0) ^ 2 / 2))) := by
  rw [pLE_eq_threshold hGa hGb hn hn, ← pValueOf_dkw_eq hn (supNorm_nonneg _)]
  simp only [two_mul]

/-- **Eq. (13).** The p-value of the test of `A ≼ B` lies between `p_{max(n_a,n_b)}(‖d^+‖∞)` and
`p_{min(n_a,n_b)}(‖d^+‖∞)`, where `p_n(D) = min(1, 4 exp(−nD²/2))`. -/
theorem pLE_sandwich (hGa : UnitValued Ga) (hGb : UnitValued Gb) (ha : 0 < na) (hb : 0 < nb) :
    min 1 (4 * Real.exp (-(max na nb * supNorm (fun x => max (Gb x - Ga x) 0) ^ 2 / 2))) ≤
        pLE Ga Gb na nb ∧
      pLE Ga Gb na nb ≤
        min 1 (4 * Real.exp (-(min na nb * supNorm (fun x => max (Gb x - Ga x) 0) ^ 2 / 2))) := by
  rw [pLE_eq_threshold hGa hGb ha hb]
  exact pValueOf_sandwich_dkw ha hb (supNorm_nonneg _)

omit [Nonempty X] in
/-- **§3.2.6.** The p-value of the test of `A =ᵈ B` is `min(p^≼, p^≽)`. -/
theorem pEQ_eq_min (Ga Gb : X → ℝ) (na nb : ℝ) :
    pEQ Ga Gb na nb = min (pLE Ga Gb na nb) (pGE Ga Gb na nb) := by
  unfold pEQ pLE pGE
  rw [← pValueOf_or]
  congr 1
  funext α
  exact propext exists_or

/-- **§3.2.6.** With `n_a = n_b = n` the p-value of the test of `A =ᵈ B` is
`min(1, 4 exp(−n‖d‖∞²/2))`. -/
theorem pEQ_equal_eq (hGa : UnitValued Ga) (hGb : UnitValued Gb) (hn : 0 < n) :
    pEQ Ga Gb n n =
      min 1 (4 * Real.exp (-(n * supNorm (fun x => Gb x - Ga x) ^ 2 / 2))) := by
  rw [pEQ_eq_threshold hGa hGb hn hn, ← pValueOf_dkw_eq hn (supNorm_nonneg _)]
  simp only [two_mul]

/-- **§3.2.6.** For any sample sizes the p-value of the test of `A =ᵈ B` lies between
`p_{max(n_a,n_b)}(‖d‖∞)` and `p_{min(n_a,n_b)}(‖d‖∞)`. -/
theorem pEQ_sandwich (hGa : UnitValued Ga) (hGb : UnitValued Gb) (ha : 0 < na) (hb : 0 < nb) :
    min 1 (4 * Real.exp (-(max na nb * supNorm (fun x => Gb x - Ga x) ^ 2 / 2))) ≤
        pEQ Ga Gb na nb ∧
      pEQ Ga Gb na nb ≤
        min 1 (4 * Real.exp (-(min na nb * supNorm (fun x => Gb x - Ga x) ^ 2 / 2))) := by
  rw [pEQ_eq_threshold hGa hGb ha hb]
  exact pValueOf_sandwich_dkw ha hb (supNorm_nonneg _)

/-! ### Eq. (12) as printed, and Appendix B's nonemptiness claim, fail -/

/-- **Eq. (12) as printed is false.** Whenever the printed value `2 exp(−n‖d^+‖∞²/2)` is below `1`
it is strictly below the p-value. -/
theorem printedPValue_lt_pLE (hGa : UnitValued Ga) (hGb : UnitValued Gb) (hn : 0 < n)
    (h1 : printedPValue n (supNorm fun x => max (Gb x - Ga x) 0) < 1) :
    printedPValue n (supNorm fun x => max (Gb x - Ga x) 0) < pLE Ga Gb n n := by
  rw [pLE_equal_eq hGa hGb hn, ← printedPValue_mul_two]
  have hp : 0 < printedPValue n (supNorm fun x => max (Gb x - Ga x) 0) := by
    unfold printedPValue; positivity
  exact lt_min h1 (by linarith)

end PValues

/-- With every observation of arm A equal to `1` and every observation of arm B equal to `0`,
`‖d^+‖∞ = 1`. -/
lemma supNorm_separated :
    supNorm (fun x => max (pointCDF 0 x - pointCDF 1 x) 0) = 1 := by
  have hle : ∀ x : ℝ, |max (pointCDF 0 x - pointCDF 1 x) 0| ≤ 1 := by
    intro x
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (diff_le_one (pointCDF_unitValued 1) (pointCDF_unitValued 0) x) zero_le_one
  refine le_antisymm (ciSup_le hle) ?_
  have h0 : |max (pointCDF 0 0 - pointCDF 1 0) 0| = 1 := by norm_num [pointCDF]
  exact h0.symm.le.trans
    (le_ciSup (f := fun x : ℝ => |max (pointCDF 0 x - pointCDF 1 x) 0|)
      ⟨1, by rintro _ ⟨x, rfl⟩; exact hle x⟩ 0)

/-- **Eq. (12) as printed is false, on eight observations per arm.** Arm A observes `1` eight times
and arm B observes `0` eight times. The printed p-value `2e^{−4}` is below `0.05`, but the
level-`0.05` test of Theorem 3.4 does not reject and its p-value (`4e^{−4}`) is above `0.05`. -/
theorem printedPValue_false_rejection :
    printedPValue 8 (supNorm fun x =>
        max (ecdf (fun _ => 0) 8 x - ecdf (fun _ => 1) 8 x) 0) < 1 / 20 ∧
      (¬ ∃ x, 0 < diffL (ecdf (fun _ => 1) 8) (ecdf (fun _ => 0) 8) (dkwEps 8 (1 / 20 / 2))
        (dkwEps 8 (1 / 20 / 2)) x) ∧
      1 / 20 < pLE (ecdf (fun _ => 1) 8) (ecdf (fun _ => 0) 8) 8 8 := by
  have hA := pointCDF_unitValued 1
  have hB := pointCDF_unitValued 0
  rw [ecdf_const 0 (by norm_num : 1 ≤ 8), ecdf_const 1 (by norm_num : 1 ≤ 8), supNorm_separated]
  have he : Real.exp (-(8 * (1 : ℝ) ^ 2 / 2)) = (Real.exp 1 ^ 4)⁻¹ := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg]
    norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have hlo : (40 : ℝ) < Real.exp 1 ^ 4 :=
    lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith) 4)
  have hhi : Real.exp 1 ^ 4 < 80 :=
    lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith : Real.exp 1 ≤ 2.8) 4)
      (by norm_num)
  have hpos : 0 < Real.exp 1 ^ 4 := by positivity
  have hroot : (1 / 20 : ℝ) < 4 * Real.exp (-(8 * (1 : ℝ) ^ 2 / 2)) := by
    rw [he, ← div_eq_mul_inv, lt_div_iff₀ hpos]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold printedPValue
    rw [he, ← div_eq_mul_inv, div_lt_iff₀ hpos]
    linarith
  · have hε : 0 < dkwEps 8 (1 / 20 / 2) := dkwEps_pos (by norm_num) (by norm_num) (by norm_num)
    rw [exists_diffL_pos_iff_posNorm hA hB hε hε, supNorm_separated, ← two_mul,
      two_dkwEps_half_lt_iff (by norm_num) (by norm_num) (by norm_num) zero_le_one]
    exact not_lt.2 hroot.le
  · rw [pLE_equal_eq hA hB (by norm_num), supNorm_separated]
    exact lt_min (by norm_num) hroot

/-- **Appendix B, eq. (25): "this set is not empty" is false.** Arm A has the single observation
`1` and arm B the single observation `0`. Then `d_{n_a,n_b}(x) > 0` for some `x`, but the test of
Theorem 3.4 rejects at no level in `(0, 1]`. -/
theorem appendixB_nonempty_false :
    (∃ x, 0 < ecdf (fun _ => 0) 1 x - ecdf (fun _ => 1) 1 x) ∧
      ¬ ∃ α, 0 < α ∧ α ≤ 1 ∧ ∃ x, 0 < diffL (ecdf (fun _ => 1) 1) (ecdf (fun _ => 0) 1)
        (dkwEps 1 (α / 2)) (dkwEps 1 (α / 2)) x := by
  rw [ecdf_const 0 le_rfl, ecdf_const 1 le_rfl]
  refine ⟨⟨0, by norm_num [pointCDF]⟩, ?_⟩
  rintro ⟨α, h0, h1, hrej⟩
  have hε : 0 < dkwEps 1 (α / 2) := dkwEps_pos one_pos (half_pos h0) (by linarith)
  rw [exists_diffL_pos_iff_posNorm (pointCDF_unitValued 1) (pointCDF_unitValued 0) hε hε,
    supNorm_separated, ← two_mul,
    two_dkwEps_half_lt_iff one_pos h0 (by linarith) zero_le_one] at hrej
  have h2 := Real.add_one_le_exp (-(1 * (1 : ℝ) ^ 2 / 2))
  linarith

/-! ### §3.2.7: the tolerance statement -/

/-- **§3.2.7.** If the radius `r = ε_{n_a}(α/2) + ε_{n_b}(α/2)` is at most `τ/2`, then with
confidence `1 − α` a band on `d` that contains `0` everywhere means `‖F_b − F_a‖∞ ≤ τ`: the
probability that the band contains `0` at every `x` while `‖F_b − F_a‖∞ > τ` is at most `α`. -/
theorem measure_tolerance_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Nonempty X]
    {Fan Fbn : ℕ → Ω → X → ℝ} {Fa Fb : X → ℝ} (ha : DKW μ Fan Fa) (hb : DKW μ Fbn Fb)
    (hFa : UnitValued Fa) (hFb : UnitValued Fb) {na nb : ℕ} (hna : 1 ≤ na) (hnb : 1 ≤ nb)
    {α τ : ℝ} (hα0 : 0 < α) (hα4 : α < 4)
    (hr : dkwEps na (α / 2) + dkwEps nb (α / 2) ≤ τ / 2) :
    μ {ω | (∀ x, diffL (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x ≤ 0 ∧
        0 ≤ diffU (Fan na ω) (Fbn nb ω) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x) ∧
      τ < supNorm (fun x => Fb x - Fa x)} ≤ ENNReal.ofReal α := by
  refine le_trans (measure_mono ?_) (two_band_fail_le ha hb hna hnb hα0 hα4)
  rintro ω ⟨h0, hτ⟩ hω
  have h1 := supNorm_le_normUp hω.1 hω.2 hFa hFb
  have h2 := normUp_le_of_width (τ := τ) h0 fun x =>
    (diffU_sub_diffL_le _ _ _ _ x).trans (by linarith)
  linarith

end LindonSandenShirikian
end ExperimentLib
