/-
# Scalable protocols for field experiments: comparing variances

Nickerson (2005) compares four ways of running a field experiment in which only a fraction `A` of
the subjects assigned to treatment can be treated, and only a fraction `P` of the protocol is
carried out. Each protocol gives the estimated effect on the treated a variance of the form
`σ² / (A² N T (1 - T))`, with the shortfall `P` entering in a different place. This file states
those variances and proves the paper's comparisons.

## Main definitions

* `varTOT`: equation (5), `σ² / (A² N T (1 - T))`.
* `varS`, `varR`, `varM`, `varC`: equations (6) to (9), the standard, rolling, matched, and
  placebo-controlled protocols.

## Main results

* `variance_diffMeans_div`: equation (5) for two independent samples with a common variance and a
  known application rate.
* `varTOT_add_subjects_lt_iff`, `varTOT_shift_subjects_lt_iff`: Propositions 1 and 2.
* `varR_lt_varS`, `varM_lt_varS`, `varR_lt_varM`: Propositions 3 and 4.
* `varC_lt_varS_iff`, `varC_lt_varM_iff`, `varC_lt_varR_iff`: Proposition 6, with converses.
* `exists_threshold_varC_lt`: Proposition 5.
* `varR_lt_full_of_half_lt`: the rolling protocol's variance can fall as `P` falls.

## References

* [nickerson2005scalable] Nickerson, "Scalable Protocols Offer Efficient Design for Field
  Experiments", Political Analysis 13(3), 2005.
-/
module

public import ExperimentLib.ForMathlib.Probability.Moments.VarianceSum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ExperimentLib.Nickerson2005

/-! ### The variance formulas -/

/-- Equation (5): the variance `σ² / (A² N T (1 - T))` of the estimated effect on the treated, for
outcome variance `σ2`, application rate `A`, `N` subjects, and share `T` assigned to treatment. -/
noncomputable def varTOT (σ2 A N T : ℝ) : ℝ := σ2 / (A ^ 2 * N * T * (1 - T))

/-- Equation (6), the standard protocol: `σ² / (P² A² N T (1 - T))`. -/
noncomputable def varS (σ2 P A N T : ℝ) : ℝ := σ2 / (P ^ 2 * A ^ 2 * N * T * (1 - T))

/-- Equation (7), the rolling protocol: `σ² / (A² N P T (1 - P T))`. -/
noncomputable def varR (σ2 P A N T : ℝ) : ℝ := σ2 / (A ^ 2 * N * (P * T) * (1 - P * T))

/-- Equation (8), the matched protocol: `σ² / (A² P N T (1 - T))`. -/
noncomputable def varM (σ2 P A N T : ℝ) : ℝ := σ2 / (A ^ 2 * (P * N) * T * (1 - T))

/-- Equation (9), the placebo-controlled protocol with `Nc` subjects: `σ² / (P Nc T (1 - T))`. -/
noncomputable def varC (σ2 P Nc T : ℝ) : ℝ := σ2 / (P * Nc * T * (1 - T))

/-- The standard protocol's shortfall lowers the application rate to `P A`. -/
theorem varS_eq_varTOT (σ2 P A N T : ℝ) : varS σ2 P A N T = varTOT σ2 (P * A) N T := by
  simp only [varS, varTOT, mul_pow]

/-- The rolling protocol's shortfall lowers the treatment share to `P T`. -/
theorem varR_eq_varTOT (σ2 P A N T : ℝ) : varR σ2 P A N T = varTOT σ2 A N (P * T) := rfl

/-- The matched protocol's shortfall lowers the number of subjects to `P N`. -/
theorem varM_eq_varTOT (σ2 P A N T : ℝ) : varM σ2 P A N T = varTOT σ2 A (P * N) T := rfl

/-- The placebo-controlled protocol has application rate 1 and `P Nc` subjects. -/
theorem varC_eq_varTOT (σ2 P Nc T : ℝ) : varC σ2 P Nc T = varTOT σ2 1 (P * Nc) T := by
  simp [varC, varTOT]

/-- **Equation (5).** For independent outcomes with common variance `σ2`, `n₁` in the treatment
group and `n₀` in the control group, the difference of the two means divided by a known
application rate `A` has variance `σ² / (A² N T (1 - T))`, where `N = n₁ + n₀` and `T = n₁/N`. -/
theorem variance_diffMeans_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n₁ n₀ : ℕ} (hn₁ : 0 < n₁) (hn₀ : 0 < n₀) {σ2 : ℝ} (A : ℝ)
    (Y : Fin n₁ ⊕ Fin n₀ → Ω → ℝ) (hY : ∀ i, MemLp (Y i) 2 μ)
    (hind : Pairwise fun i j ↦ IndepFun (Y i) (Y j) μ) (hvar : ∀ i, variance (Y i) μ = σ2) :
    variance (fun ω ↦ ((∑ i, Y (.inl i) ω) / n₁ - (∑ j, Y (.inr j) ω) / n₀) / A) μ =
      varTOT σ2 A (n₁ + n₀) (n₁ / (n₁ + n₀)) := by
  have h1 : (0 : ℝ) < n₁ := by exact_mod_cast hn₁
  have h0 : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  let c : Fin n₁ ⊕ Fin n₀ → ℝ := Sum.elim (fun _ ↦ 1 / (n₁ * A)) (fun _ ↦ -(1 / (n₀ * A)))
  have hfun : (fun ω ↦ ((∑ i, Y (.inl i) ω) / n₁ - (∑ j, Y (.inr j) ω) / n₀) / A) =
      fun ω ↦ ∑ i, c i * Y i ω := by
    ext ω
    simp only [c, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
    ring
  rw [hfun, IndepFun.variance_sum_mul c (fun i _ ↦ hY i) (fun i _ j _ hij ↦ hind hij)]
  simp only [hvar, c, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, varTOT]
  have e : (1 : ℝ) - n₁ / (n₁ + n₀) = n₀ / (n₁ + n₀) := by field_simp; ring
  rw [e]
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · field_simp; ring

/-! ### What moves the variance -/

section

variable {σ2 A N T P : ℝ}

/-- Every comparison below is one of denominators. -/
private lemma div_lt_div_iff_denom {a b : ℝ} (hσ : 0 < σ2) (ha : 0 < a) (hb : 0 < b) :
    σ2 / a < σ2 / b ↔ b < a := div_lt_div_iff_of_pos_left hσ ha hb

/-- Section 2: fewer subjects, more variance. -/
theorem varTOT_lt_of_subjects_lt {N' : ℝ} (hσ : 0 < σ2) (hA : 0 < A) (hN : 0 < N)
    (hT0 : 0 < T) (hT1 : T < 1) (h : N < N') : varTOT σ2 A N' T < varTOT σ2 A N T := by
  have h1T : 0 < 1 - T := by linarith
  have hN' : 0 < N' := hN.trans h
  unfold varTOT
  rw [div_lt_div_iff_denom hσ (by positivity) (by positivity)]
  gcongr

/-- Section 2: a lower application rate, more variance. -/
theorem varTOT_lt_of_rate_lt {A' : ℝ} (hσ : 0 < σ2) (hA : 0 < A) (hN : 0 < N)
    (hT0 : 0 < T) (hT1 : T < 1) (h : A < A') : varTOT σ2 A' N T < varTOT σ2 A N T := by
  have h1T : 0 < 1 - T := by linarith
  have hA' : 0 < A' := hA.trans h
  unfold varTOT
  rw [div_lt_div_iff_denom hσ (by positivity) (by positivity)]
  gcongr

/-- Section 2: the further the treatment share is from one half, the more variance. -/
theorem varTOT_lt_of_share {T' : ℝ} (hσ : 0 < σ2) (hA : 0 < A) (hN : 0 < N)
    (hT0' : 0 < T') (hT1' : T' < 1) (h : |T - 1 / 2| < |T' - 1 / 2|) :
    varTOT σ2 A N T < varTOT σ2 A N T' := by
  have hsq : (T - 1 / 2) ^ 2 < (T' - 1 / 2) ^ 2 := sq_lt_sq.mpr h
  have hlt : T' * (1 - T') < T * (1 - T) := by nlinarith
  have hp : 0 < T' * (1 - T') := mul_pos hT0' (by linarith)
  have hAN : 0 < A ^ 2 * N := by positivity
  unfold varTOT
  rw [mul_assoc (A ^ 2 * N), mul_assoc (A ^ 2 * N),
    div_lt_div_iff_denom hσ (mul_pos hAN (hp.trans hlt)) (mul_pos hAN hp)]
  exact mul_lt_mul_of_pos_left hlt hAN

/-- Equation (5) in terms of the two group sizes: `(σ²/A²) (1/t + 1/c)`. -/
theorem varTOT_groups {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    varTOT σ2 A (t + c) (t / (t + c)) = σ2 / A ^ 2 * (1 / t + 1 / c) := by
  have e : 1 - t / (t + c) = c / (t + c) := by field_simp; ring
  rw [varTOT, e]
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · field_simp; ring

/-- Footnote 11: adding `m` subjects to the treatment group lowers the variance, whatever this
does to the balance between the groups. -/
theorem varTOT_add_treated_lt {t c m : ℝ} (hσ : 0 < σ2) (hA : 0 < A) (ht : 0 < t) (hc : 0 < c)
    (hm : 0 < m) :
    varTOT σ2 A (t + m + c) ((t + m) / (t + m + c)) < varTOT σ2 A (t + c) (t / (t + c)) := by
  rw [varTOT_groups (by linarith) hc, varTOT_groups ht hc]
  have : 1 / (t + m) < 1 / t := one_div_lt_one_div_of_lt ht (by linarith)
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- Footnote 11: adding `m` subjects to the control group lowers the variance. -/
theorem varTOT_add_control_lt {t c m : ℝ} (hσ : 0 < σ2) (hA : 0 < A) (ht : 0 < t) (hc : 0 < c)
    (hm : 0 < m) :
    varTOT σ2 A (t + (c + m)) (t / (t + (c + m))) < varTOT σ2 A (t + c) (t / (t + c)) := by
  rw [varTOT_groups ht (by linarith), varTOT_groups ht hc]
  have : 1 / (c + m) < 1 / c := one_div_lt_one_div_of_lt hc (by linarith)
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-! ### Propositions 1 and 2 -/

/-- **Proposition 1.** Adding `n` subjects while the application rate falls from `A` to `A X`
lowers the variance exactly when `X > √(N/(N+n))`. -/
theorem varTOT_add_subjects_lt_iff {n X : ℝ} (hσ : 0 < σ2) (hA : 0 < A) (hN : 0 < N)
    (hn : 0 ≤ n) (hT0 : 0 < T) (hT1 : T < 1) (hX : 0 < X) :
    varTOT σ2 (A * X) (N + n) T < varTOT σ2 A N T ↔ √(N / (N + n)) < X := by
  have h1T : 0 < 1 - T := by linarith
  have hNn : 0 < N + n := by linarith
  have hk : 0 < A ^ 2 * T * (1 - T) := by positivity
  unfold varTOT
  rw [div_lt_div_iff_denom hσ (by positivity) (by positivity), Real.sqrt_lt' hX,
    div_lt_iff₀ hNn,
    show A ^ 2 * N * T * (1 - T) = A ^ 2 * T * (1 - T) * N by ring,
    show (A * X) ^ 2 * (N + n) * T * (1 - T) = A ^ 2 * T * (1 - T) * (X ^ 2 * (N + n)) by ring,
    mul_lt_mul_iff_right₀ hk]

/-- Read literally, Proposition 1 says that power improves only when the *drop* in the application
rate is at most `√(N/(N+n))`. That fails: going from 100 to 1000 subjects while the rate halves is
a drop of `1/2`, more than `√(1/10) ≈ 0.32`, and yet the variance falls. -/
theorem prop1_literal_counterexample :
    √(100 / (100 + 900)) < 1 - (1 / 2 : ℝ) ∧
      varTOT 1 (1 * (1 / 2)) (100 + 900) (1 / 2) < varTOT 1 1 100 (1 / 2) := by
  constructor
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · norm_num [varTOT]

/-- Equation (A2): the variance after `n` of `N` subjects move from the control group to the
treatment group of size `t`, with application rate `A X`. -/
noncomputable def varShift (σ2 A X N t n : ℝ) : ℝ :=
  σ2 / ((A * X) ^ 2 * (t + n) * (1 - (t + n) / N))

/-- Equation (A2) is equation (5) with treatment share `(t + n)/N`. -/
theorem varShift_eq_varTOT {X t n : ℝ} (hN : N ≠ 0) :
    varShift σ2 A X N t n = varTOT σ2 (A * X) N ((t + n) / N) := by
  have e : (A * X) ^ 2 * N * ((t + n) / N) = (A * X) ^ 2 * (t + n) := by field_simp
  rw [varShift, varTOT, e]

/-- **Proposition 2.** Moving `n` subjects from control to treatment while the application rate
falls from `A` to `A X` lowers the variance exactly when
`X > √(t (N - t) / ((t + n) (N - t - n)))`. -/
theorem varTOT_shift_subjects_lt_iff {X t n : ℝ} (hσ : 0 < σ2) (hA : 0 < A) (ht : 0 < t)
    (htN : t < N) (htn : 0 < t + n) (htnN : t + n < N) (hX : 0 < X) :
    varShift σ2 A X N t n < varTOT σ2 A N (t / N) ↔
      √(t * (N - t) / ((t + n) * (N - t - n))) < X := by
  have hN : 0 < N := ht.trans htN
  have h1 : 0 < N - t := by linarith
  have h2 : 0 < N - t - n := by linarith
  have hk : 0 < A ^ 2 / N := by positivity
  have e1 : A ^ 2 * N * (t / N) * (1 - t / N) = A ^ 2 / N * (t * (N - t)) := by field_simp
  have e2 : (A * X) ^ 2 * (t + n) * (1 - (t + n) / N) =
      A ^ 2 / N * (X ^ 2 * ((t + n) * (N - t - n))) := by field_simp; ring
  unfold varShift varTOT
  rw [e1, e2, div_lt_div_iff_denom hσ (by positivity) (by positivity), Real.sqrt_lt' hX,
    div_lt_iff₀ (by positivity), mul_lt_mul_iff_right₀ hk]

/-- Proposition 2 read literally fails in the same way. Moving 45 of 100 subjects into a treatment
group of 5 while the rate halves is a drop of `1/2`, more than the threshold `√0.19 ≈ 0.44`, and
yet the variance falls. -/
theorem prop2_literal_counterexample :
    √(5 * (100 - 5) / ((5 + 45) * (100 - 5 - 45))) < 1 - (1 / 2 : ℝ) ∧
      varShift 1 1 (1 / 2) 100 5 45 < varTOT 1 1 100 (5 / 100) := by
  constructor
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · norm_num [varTOT, varShift]

/-! ### Shortfalls: the remarks after equations (6) to (8) -/

/-- After equation (6): the standard protocol's variance rises as `P` falls. -/
theorem varS_lt_of_lt {P' : ℝ} (hσ : 0 < σ2) (hP : 0 < P) (hA : 0 < A) (hN : 0 < N)
    (hT0 : 0 < T) (hT1 : T < 1) (h : P < P') : varS σ2 P' A N T < varS σ2 P A N T := by
  rw [varS_eq_varTOT, varS_eq_varTOT]
  exact varTOT_lt_of_rate_lt hσ (by positivity) hN hT0 hT1 (by gcongr)

/-- After equation (8): the matched protocol's variance rises as `P` falls. -/
theorem varM_lt_of_lt {P' : ℝ} (hσ : 0 < σ2) (hP : 0 < P) (hA : 0 < A) (hN : 0 < N)
    (hT0 : 0 < T) (hT1 : T < 1) (h : P < P') : varM σ2 P' A N T < varM σ2 P A N T := by
  rw [varM_eq_varTOT, varM_eq_varTOT]
  exact varTOT_lt_of_subjects_lt hσ hA (by positivity) hT0 hT1 (by gcongr)

/-- After equation (7), as printed, the rolling protocol's variance rises as `P` falls. This
fails whenever more than half the subjects are assigned to treatment: stopping at `P = 1/(2T)`
leaves two equal groups and a smaller variance than finishing. -/
theorem varR_lt_full_of_half_lt (hσ : 0 < σ2) (hA : 0 < A) (hN : 0 < N) (hT : 1 / 2 < T)
    (hT1 : T < 1) :
    0 < 1 / (2 * T) ∧ 1 / (2 * T) < 1 ∧ varR σ2 (1 / (2 * T)) A N T < varR σ2 1 A N T := by
  have hT0 : 0 < T := by linarith
  refine ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith, ?_⟩
  have e : 1 / (2 * T) * T = 1 / 2 := by field_simp
  rw [varR_eq_varTOT, varR_eq_varTOT, e, one_mul]
  refine varTOT_lt_of_share hσ hA hN hT0 hT1 ?_
  rw [sub_self, abs_zero]
  exact abs_pos.mpr (by linarith)

/-- After equation (7), repaired: the rolling protocol's variance rises as `P` falls as long as
treatment has been attempted for at most half the subjects (`P' T ≤ 1/2`). -/
theorem varR_lt_of_lt {P' : ℝ} (hσ : 0 < σ2) (hP : 0 < P) (hA : 0 < A) (hN : 0 < N)
    (hT0 : 0 < T) (hP' : P' * T ≤ 1 / 2) (h : P < P') :
    varR σ2 P' A N T < varR σ2 P A N T := by
  have hlt : P * T < P' * T := by gcongr
  have hpos : 0 < P * T := by positivity
  rw [varR_eq_varTOT, varR_eq_varTOT]
  refine varTOT_lt_of_share hσ hA hN hpos (by linarith) ?_
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  linarith

/-! ### Propositions 3 and 4 -/

/-- **Proposition 4, first half.** For `0 < P < 1` the matched protocol has less variance than the
standard protocol. -/
theorem varM_lt_varS (hσ : 0 < σ2) (hP0 : 0 < P) (hP1 : P < 1) (hA : 0 < A) (hN : 0 < N)
    (hT0 : 0 < T) (hT1 : T < 1) : varM σ2 P A N T < varS σ2 P A N T := by
  have h1T : 0 < 1 - T := by linarith
  have hk : 0 < P * (A ^ 2 * N * T * (1 - T)) := by positivity
  unfold varM varS
  rw [div_lt_div_iff_denom hσ (by positivity) (by positivity)]
  nlinarith [mul_pos hk (sub_pos.mpr hP1)]

/-- **Proposition 4, second half.** For `0 < P < 1` the rolling protocol has less variance than
the matched protocol. -/
theorem varR_lt_varM (hσ : 0 < σ2) (hP0 : 0 < P) (hP1 : P < 1) (hA : 0 < A) (hN : 0 < N)
    (hT0 : 0 < T) (hT1 : T < 1) : varR σ2 P A N T < varM σ2 P A N T := by
  have h1T : 0 < 1 - T := by linarith
  have hPT : P * T < T := by nlinarith
  have h1PT : 0 < 1 - P * T := by linarith
  have hk : 0 < A ^ 2 * N * (P * T) := by positivity
  unfold varR varM
  rw [div_lt_div_iff_denom hσ (by positivity) (by positivity)]
  nlinarith [mul_pos hk (sub_pos.mpr hPT)]

/-- **Proposition 3.** For `0 < P < 1` the rolling protocol has less variance than the standard
protocol. -/
theorem varR_lt_varS (hσ : 0 < σ2) (hP0 : 0 < P) (hP1 : P < 1) (hA : 0 < A) (hN : 0 < N)
    (hT0 : 0 < T) (hT1 : T < 1) : varR σ2 P A N T < varS σ2 P A N T :=
  (varR_lt_varM hσ hP0 hP1 hA hN hT0 hT1).trans (varM_lt_varS hσ hP0 hP1 hA hN hT0 hT1)

/-! ### Propositions 5 and 6: the placebo-controlled protocol

The designs are compared at an equal number of contacts. The other protocols contact `A N T`
subjects when fully carried out; the placebo-controlled protocol contacts all `Nc` of its
subjects, some with the treatment and some with the placebo. So `Nc = A N T`. -/

/-- **Proposition 6(1).** At equal contacts, the placebo-controlled protocol has less variance
than the standard protocol exactly when `T > P A`. -/
theorem varC_lt_varS_iff (hσ : 0 < σ2) (hP : 0 < P) (hA : 0 < A) (hN : 0 < N) (hT0 : 0 < T)
    (hT1 : T < 1) : varC σ2 P (A * N * T) T < varS σ2 P A N T ↔ P * A < T := by
  have h1T : 0 < 1 - T := by linarith
  have hk : 0 < P * A * N * T * (1 - T) := by positivity
  unfold varC varS
  rw [div_lt_div_iff_denom hσ (by positivity) (by positivity),
    show P ^ 2 * A ^ 2 * N * T * (1 - T) = P * A * N * T * (1 - T) * (P * A) by ring,
    show P * (A * N * T) * T * (1 - T) = P * A * N * T * (1 - T) * T by ring,
    mul_lt_mul_iff_right₀ hk]

/-- **Proposition 6(2).** At equal contacts, the placebo-controlled protocol has less variance
than the matched protocol exactly when `T > A`. -/
theorem varC_lt_varM_iff (hσ : 0 < σ2) (hP : 0 < P) (hA : 0 < A) (hN : 0 < N) (hT0 : 0 < T)
    (hT1 : T < 1) : varC σ2 P (A * N * T) T < varM σ2 P A N T ↔ A < T := by
  have h1T : 0 < 1 - T := by linarith
  have hk : 0 < P * A * N * T * (1 - T) := by positivity
  unfold varC varM
  rw [div_lt_div_iff_denom hσ (by positivity) (by positivity),
    show A ^ 2 * (P * N) * T * (1 - T) = P * A * N * T * (1 - T) * A by ring,
    show P * (A * N * T) * T * (1 - T) = P * A * N * T * (1 - T) * T by ring,
    mul_lt_mul_iff_right₀ hk]

/-- **Proposition 6(3).** At equal contacts, the placebo-controlled protocol has less variance
than the rolling protocol exactly when `A (1 - P T) < T (1 - T)`. -/
theorem varC_lt_varR_iff (hσ : 0 < σ2) (hP0 : 0 < P) (hP1 : P ≤ 1) (hA : 0 < A) (hN : 0 < N)
    (hT0 : 0 < T) (hT1 : T < 1) :
    varC σ2 P (A * N * T) T < varR σ2 P A N T ↔ A * (1 - P * T) < T * (1 - T) := by
  have h1T : 0 < 1 - T := by linarith
  have h1PT : 0 < 1 - P * T := by nlinarith
  have hk : 0 < P * A * N * T := by positivity
  unfold varC varR
  rw [div_lt_div_iff_denom hσ (by positivity) (by positivity),
    show A ^ 2 * N * (P * T) * (1 - P * T) = P * A * N * T * (A * (1 - P * T)) by ring,
    show P * (A * N * T) * T * (1 - T) = P * A * N * T * (T * (1 - T)) by ring,
    mul_lt_mul_iff_right₀ hk]

/-- **Proposition 5.** At equal contacts there is a threshold below which every application rate
makes the placebo-controlled protocol's variance smaller than those of the standard, matched,
and rolling protocols. -/
theorem exists_threshold_varC_lt (hσ : 0 < σ2) (hP0 : 0 < P) (hP1 : P ≤ 1) (hN : 0 < N)
    (hT0 : 0 < T) (hT1 : T < 1) :
    ∃ a₀ > 0, ∀ A, 0 < A → A < a₀ →
      varC σ2 P (A * N * T) T < varS σ2 P A N T ∧ varC σ2 P (A * N * T) T < varM σ2 P A N T ∧
        varC σ2 P (A * N * T) T < varR σ2 P A N T := by
  have h1T : 0 < 1 - T := by linarith
  refine ⟨T * (1 - T), by positivity, fun A hA h ↦ ?_⟩
  have hAT : A < T := by nlinarith
  rw [varC_lt_varS_iff hσ hP0 hA hN hT0 hT1, varC_lt_varM_iff hσ hP0 hA hN hT0 hT1,
    varC_lt_varR_iff hσ hP0 hP1 hA hN hT0 hT1]
  refine ⟨by nlinarith, hAT, ?_⟩
  nlinarith [mul_pos hA (mul_pos hP0 hT0)]

/-- Proposition 5 as its proof states it: with the protocol fully carried out (`P = 1`), the
placebo-controlled protocol beats all three others when `A < T`. -/
theorem varC_lt_of_rate_lt_share (hσ : 0 < σ2) (hA : 0 < A) (hN : 0 < N) (hT0 : 0 < T)
    (hT1 : T < 1) (h : A < T) :
    varC σ2 1 (A * N * T) T < varS σ2 1 A N T ∧ varC σ2 1 (A * N * T) T < varM σ2 1 A N T ∧
      varC σ2 1 (A * N * T) T < varR σ2 1 A N T := by
  rw [varC_lt_varS_iff hσ one_pos hA hN hT0 hT1, varC_lt_varM_iff hσ one_pos hA hN hT0 hT1,
    varC_lt_varR_iff hσ one_pos le_rfl hA hN hT0 hT1]
  exact ⟨by linarith, h, by nlinarith⟩

/-- `A < T` can fail to be enough against the rolling protocol when `P < 1`: with `T = 1/2`,
`A = 2/5`, and `P = 3/10`, the rolling protocol has less variance. -/
theorem rate_lt_share_not_enough :
    (2 / 5 : ℝ) < 1 / 2 ∧
      varR 1 (3 / 10) (2 / 5) 1000 (1 / 2) < varC 1 (3 / 10) (2 / 5 * 1000 * (1 / 2)) (1 / 2) := by
  norm_num [varR, varC]

/-- Section 6, on Figure 2: with the protocol fully carried out and equal contacts, the
placebo-controlled and standard protocols have the same variance exactly when `T = A`. -/
theorem varC_eq_varTOT_iff (hσ : 0 < σ2) (hA : 0 < A) (hN : 0 < N) (hT0 : 0 < T) (hT1 : T < 1) :
    varC σ2 1 (A * N * T) T = varTOT σ2 A N T ↔ T = A := by
  have h1T : 1 - T ≠ 0 := by linarith
  have hσ' := hσ.ne'
  have hA' := hA.ne'
  have hN' := hN.ne'
  have hT' := hT0.ne'
  unfold varC varTOT
  constructor
  · intro h
    field_simp at h
    linarith
  · rintro rfl
    congr 1; ring

/-- If "treated" excluded placebo contacts, so that the two designs shared the number `A N T`
receiving the *treatment* (`Nc = A N`), the placebo-controlled protocol would win at every
application rate below 1, with no condition on `T`. Stated for a protocol carried out in full
(`P = 1`). -/
theorem varC_lt_varTOT_of_equal_treatment (hσ : 0 < σ2) (hA : 0 < A) (hA1 : A < 1) (hN : 0 < N)
    (hT0 : 0 < T) (hT1 : T < 1) : varC σ2 1 (A * N) T < varTOT σ2 A N T := by
  have h1T : 0 < 1 - T := by linarith
  have hk : 0 < A * N * T * (1 - T) := by positivity
  unfold varC varTOT
  rw [div_lt_div_iff_denom hσ (by positivity) (by positivity)]
  nlinarith [mul_pos hk (sub_pos.mpr hA1)]

end

end ExperimentLib.Nickerson2005
