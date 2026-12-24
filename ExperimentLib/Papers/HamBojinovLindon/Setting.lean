/-
The design-based setting of Ham, Lindon, Tingley and Bojinov (arXiv:2210.08639v4, Section 2), and
Theorem 2.1.

One unit is observed at draws `n = 0, 1, 2, …` (the paper's time `t = n + 1`). The only randomness
is the assignment: `W n` is `𝒢 (n + 1)`-measurable and, given `𝒢 n`, is treatment with
probability `p n` (the propensity `p_{t|t−1}(1)`), which is `𝒢 n`-measurable and lies in
`[ε, 1 − ε]` (Assumption 2.1, with non-strict inequalities, so slightly more general). The
potential outcomes at the observed past, `a n = Y_t(w^obs_{1:(t−1)}, 1)` and
`b n = Y_t(w^obs_{1:(t−1)}, 0)`, are `𝒢 n`-measurable: they are fixed functions of the past
assignments. Each is bounded at each draw (there are finitely many past paths).

* `SeqDesign`, `tau` (Definition 2.1), `Yobs`, `tauHat` (eq. (4)), `sigmaHatSq` (eq. (5)),
  `sigmaSq` (eq. (7)).
* `condExp_ite`: `E[1{W}g + 1{¬W}h | 𝒢 n] = p g + (1 − p) h` for bounded `𝒢 n`-measurable `g`, `h`.
* Theorem 2.1: `condExp_tauHat` (`E[τ̂ | 𝒢 n] = τ`), `avg_condExp_tauHat` (the printed average
  form, with the running mean `τ̄_T` on the right), `condExp_sigmaHatSq` (`E[σ̂² | 𝒢 n] = σ²`),
  `condVar_tauHat` (`E[(τ̂ − τ)² | 𝒢 n] = (a(1 − p) + bp)²/(p(1 − p))`), and
  `condVar_tauHat_le` (`≤ σ²`), from `condVar_add_tau_sq` (`Var + τ² = σ²`).
* `appB_amgm_slip`: Appendix B's AM–GM step, with `a = p₀Y(1)` and `b = p₁Y(0)`, gives the bound
  `2p₀Y(1)²/p₁ + 2p₁Y(0)²/p₀`, which at `p₁ = 1/10`, `Y = (1, 0)` is `18 > σ² = 10`
  (the variance is `9`). The right choice is `a = Y(1)`, `b = Y(0)`.
* `SeqDesign.neg` (outcomes negated) and `SeqDesign.shift` (a predictable proxy subtracted from
  both potential outcomes, eqs. (9)–(10) of Section 5): same assignment, effect `−τ` and `τ`.
-/
module

public import Mathlib.Probability.Martingale.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter

namespace ExperimentLib
namespace HamBojinovLindon

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- A sequential (possibly adaptive) Bernoulli experiment on one unit. -/
structure SeqDesign (μ : Measure Ω) (𝒢 : Filtration ℕ m0) where
  /-- Assignment at draw `n` (`true` = treatment). -/
  W : ℕ → Ω → Bool
  /-- Propensity `p_{t|t−1}(1)`. -/
  p : ℕ → Ω → ℝ
  /-- Potential outcome under treatment at the observed past. -/
  a : ℕ → Ω → ℝ
  /-- Potential outcome under control at the observed past. -/
  b : ℕ → Ω → ℝ
  /-- Positivity margin (Assumption 2.1). -/
  ε : ℝ
  ε_pos : 0 < ε
  p_ge : ∀ n ω, ε ≤ p n ω
  p_le : ∀ n ω, p n ω ≤ 1 - ε
  /-- A bound on the potential outcomes at draw `n`. -/
  C : ℕ → ℝ
  a_le : ∀ n ω, |a n ω| ≤ C n
  b_le : ∀ n ω, |b n ω| ≤ C n
  W_meas : ∀ n, Measurable[𝒢 (n + 1)] (W n)
  p_meas : ∀ n, StronglyMeasurable[𝒢 n] (p n)
  a_meas : ∀ n, StronglyMeasurable[𝒢 n] (a n)
  b_meas : ∀ n, StronglyMeasurable[𝒢 n] (b n)
  /-- `P(W_t = 1 | 𝒢_{t−1}) = p_{t|t−1}(1)`. -/
  prop : ∀ n, μ[fun ω => if W n ω then (1 : ℝ) else 0 | 𝒢 n] =ᵐ[μ] p n

namespace SeqDesign

variable {μ : Measure Ω} {𝒢 : Filtration ℕ m0} (D : SeqDesign μ 𝒢)

/-- The contemporaneous treatment effect `τ_t = Y_t(w^obs, 1) − Y_t(w^obs, 0)` (Definition 2.1). -/
def tau (n : ℕ) (ω : Ω) : ℝ := D.a n ω - D.b n ω

/-- The observed outcome `Y_t`. -/
def Yobs (n : ℕ) (ω : Ω) : ℝ := if D.W n ω then D.a n ω else D.b n ω

/-- The inverse propensity score estimator, eq. (4). -/
noncomputable def tauHat (n : ℕ) (ω : Ω) : ℝ :=
  if D.W n ω then D.a n ω / D.p n ω else -(D.b n ω / (1 - D.p n ω))

/-- The variance estimate, eq. (5). -/
noncomputable def sigmaHatSq (n : ℕ) (ω : Ω) : ℝ :=
  if D.W n ω then D.a n ω ^ 2 / D.p n ω ^ 2 else D.b n ω ^ 2 / (1 - D.p n ω) ^ 2

/-- The variance bound `σ² = Y(1)²/p + Y(0)²/(1 − p)`, eq. (7). -/
noncomputable def sigmaSq (n : ℕ) (ω : Ω) : ℝ :=
  D.a n ω ^ 2 / D.p n ω + D.b n ω ^ 2 / (1 - D.p n ω)

lemma p_pos (n : ℕ) (ω : Ω) : 0 < D.p n ω := lt_of_lt_of_le D.ε_pos (D.p_ge n ω)

lemma one_sub_p_pos (n : ℕ) (ω : Ω) : 0 < 1 - D.p n ω := by
  linarith [D.p_le n ω, D.ε_pos]

lemma C_nonneg (n : ℕ) (ω : Ω) : 0 ≤ D.C n := le_trans (abs_nonneg _) (D.a_le n ω)

/-- Eq. (4) as printed: `1{W = 1}Y/p − 1{W = 0}Y/(1 − p)`. -/
lemma tauHat_eq_paper (n : ℕ) (ω : Ω) :
    D.tauHat n ω = (if D.W n ω then 1 else 0) * D.Yobs n ω / D.p n ω -
      (if D.W n ω then 0 else 1) * D.Yobs n ω / (1 - D.p n ω) := by
  unfold tauHat Yobs
  split_ifs <;> ring

/-- Eq. (5) as printed: `1{W = 1}Y²/p² + 1{W = 0}Y²/(1 − p)²`. -/
lemma sigmaHatSq_eq_paper (n : ℕ) (ω : Ω) :
    D.sigmaHatSq n ω = (if D.W n ω then 1 else 0) * D.Yobs n ω ^ 2 / D.p n ω ^ 2 +
      (if D.W n ω then 0 else 1) * D.Yobs n ω ^ 2 / (1 - D.p n ω) ^ 2 := by
  unfold sigmaHatSq Yobs
  split_ifs <;> ring

/-- `σ̂² = τ̂²`, used in the proof of Theorem C.1. -/
lemma sigmaHatSq_eq_sq (n : ℕ) (ω : Ω) : D.sigmaHatSq n ω = D.tauHat n ω ^ 2 := by
  unfold sigmaHatSq tauHat
  split_ifs <;> simp [div_pow]

lemma sigmaHatSq_nonneg (n : ℕ) (ω : Ω) : 0 ≤ D.sigmaHatSq n ω := by
  rw [sigmaHatSq_eq_sq]; positivity

/-! ### Measurability and bounds -/

lemma measurableSet_W (n : ℕ) : MeasurableSet[𝒢 (n + 1)] {ω | D.W n ω = true} :=
  D.W_meas n (measurableSet_singleton true)

lemma abs_div_le {x q c e : ℝ} (hx : |x| ≤ c) (he : 0 < e) (hq : e ≤ q) : |x / q| ≤ c / e := by
  have hq0 : 0 < q := lt_of_lt_of_le he hq
  rw [abs_div, abs_of_pos hq0]
  exact div_le_div₀ (le_trans (abs_nonneg _) hx) hx he hq

lemma one_sub_p_ge (n : ℕ) (ω : Ω) : D.ε ≤ 1 - D.p n ω := by linarith [D.p_le n ω]

/-- `|τ̂_n| ≤ C_n/ε`. -/
lemma abs_tauHat_le (n : ℕ) (ω : Ω) : |D.tauHat n ω| ≤ D.C n / D.ε := by
  unfold tauHat
  split_ifs
  · exact abs_div_le (D.a_le n ω) D.ε_pos (D.p_ge n ω)
  · rw [abs_neg]; exact abs_div_le (D.b_le n ω) D.ε_pos (D.one_sub_p_ge n ω)

/-- The two branches of `τ̂` are `𝒢 n`-measurable. -/
lemma stronglyMeasurable_branch1 (n : ℕ) :
    StronglyMeasurable[𝒢 n] fun ω => D.a n ω / D.p n ω :=
  (D.a_meas n).div (D.p_meas n)

lemma stronglyMeasurable_branch0 (n : ℕ) :
    StronglyMeasurable[𝒢 n] fun ω => -(D.b n ω / (1 - D.p n ω)) :=
  ((D.b_meas n).div ((stronglyMeasurable_const).sub (D.p_meas n))).neg

lemma stronglyMeasurable_ite_W (n : ℕ) {g h : Ω → ℝ} (hg : StronglyMeasurable[𝒢 n] g)
    (hh : StronglyMeasurable[𝒢 n] h) :
    StronglyMeasurable[𝒢 (n + 1)] fun ω => if D.W n ω then g ω else h ω :=
  StronglyMeasurable.ite (D.measurableSet_W n) (hg.mono (𝒢.mono (Nat.le_succ n)))
    (hh.mono (𝒢.mono (Nat.le_succ n)))

lemma stronglyMeasurable_tauHat (n : ℕ) : StronglyMeasurable[𝒢 (n + 1)] (D.tauHat n) :=
  D.stronglyMeasurable_ite_W n (D.stronglyMeasurable_branch1 n) (D.stronglyMeasurable_branch0 n)

lemma stronglyMeasurable_sigmaHatSq (n : ℕ) :
    StronglyMeasurable[𝒢 (n + 1)] (D.sigmaHatSq n) :=
  D.stronglyMeasurable_ite_W n (((D.a_meas n).pow 2).div ((D.p_meas n).pow 2))
    (((D.b_meas n).pow 2).div (((stronglyMeasurable_const).sub (D.p_meas n)).pow 2))

lemma stronglyMeasurable_tau (n : ℕ) : StronglyMeasurable[𝒢 n] (D.tau n) :=
  (D.a_meas n).sub (D.b_meas n)

/-! ### The two-point conditional expectation -/

/-- `E[1{W_n}g + 1{¬W_n}h | 𝒢 n] = p g + (1 − p) h` for bounded `𝒢 n`-measurable `g` and `h`. -/
theorem condExp_ite [IsFiniteMeasure μ] (n : ℕ) {g h : Ω → ℝ}
    (hg : StronglyMeasurable[𝒢 n] g) (hh : StronglyMeasurable[𝒢 n] h) {c : ℝ}
    (hgc : ∀ ω, |g ω| ≤ c) (hhc : ∀ ω, |h ω| ≤ c) :
    μ[fun ω => if D.W n ω then g ω else h ω | 𝒢 n] =ᵐ[μ]
      fun ω => D.p n ω * g ω + (1 - D.p n ω) * h ω := by
  have hprop := D.prop n
  have hsplit : (fun ω => if D.W n ω then g ω else h ω) =
      h + (g - h) * fun ω => if D.W n ω then (1 : ℝ) else 0 := by
    funext ω
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    split_ifs <;> ring
  have hindm : StronglyMeasurable fun ω => if D.W n ω then (1 : ℝ) else 0 :=
    StronglyMeasurable.ite (𝒢.le (n + 1) _ (D.measurableSet_W n)) stronglyMeasurable_const
      stronglyMeasurable_const
  have hint_h : Integrable h μ :=
    Integrable.of_bound (hh.mono (𝒢.le n)).aestronglyMeasurable c
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hhc ω)
  have hint_ind : Integrable (fun ω => if D.W n ω then (1 : ℝ) else 0) μ :=
    Integrable.of_bound hindm.aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by split_ifs <;> simp)
  have hbd : ∀ ω, ‖(g - h) ω‖ ≤ 2 * c := fun ω => by
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    calc |g ω - h ω| ≤ |g ω| + |h ω| := abs_sub _ _
      _ ≤ 2 * c := by linarith [hgc ω, hhc ω]
  have hint_prod : Integrable ((g - h) * fun ω => if D.W n ω then (1 : ℝ) else 0) μ :=
    hint_ind.bdd_mul ((hg.sub hh).mono (𝒢.le n)).aestronglyMeasurable
      (Eventually.of_forall hbd)
  rw [hsplit]
  have h1 := condExp_add hint_h hint_prod (𝒢 n)
  have h2 : μ[h | 𝒢 n] = h := condExp_of_stronglyMeasurable (𝒢.le n) hh hint_h
  have h3 := condExp_stronglyMeasurable_mul_of_bound (𝒢.le n) (hg.sub hh) hint_ind (2 * c)
    (Eventually.of_forall hbd)
  filter_upwards [h1, h3, hprop] with ω h1ω h3ω hpω
  rw [h1ω, Pi.add_apply, h2, h3ω, Pi.mul_apply, hpω]
  simp only [Pi.sub_apply]
  ring

/-! ### Theorem 2.1 -/

/-- **Theorem 2.1, mean.** `E[τ̂_t | 𝒢_{t−1}] = τ_t`. -/
theorem condExp_tauHat [IsFiniteMeasure μ] (n : ℕ) : μ[D.tauHat n | 𝒢 n] =ᵐ[μ] D.tau n := by
  have h := D.condExp_ite n (g := fun ω => D.a n ω / D.p n ω)
    (h := fun ω => -(D.b n ω / (1 - D.p n ω)))
    (D.stronglyMeasurable_branch1 n) (D.stronglyMeasurable_branch0 n)
    (c := max (D.C n / D.ε) (D.C n / D.ε))
    (fun ω => le_max_of_le_left (abs_div_le (D.a_le n ω) D.ε_pos (D.p_ge n ω)))
    (fun ω => le_max_of_le_left (by
      rw [abs_neg]; exact abs_div_le (D.b_le n ω) D.ε_pos (D.one_sub_p_ge n ω)))
  refine h.trans (Eventually.of_forall fun ω => ?_)
  have hp := D.p_pos n ω
  have hq := D.one_sub_p_pos n ω
  simp only [tau]
  field_simp
  ring

/-- **Theorem 2.1, mean, as printed** with the running mean on the right:
`(1/T) ∑_{t ≤ T} E[τ̂_t | 𝒢_{t−1}] = τ̄_T`. (The printed right side is `τ_t`, with `t` free.) -/
theorem avg_condExp_tauHat [IsFiniteMeasure μ] (T : ℕ) :
    (fun ω => (∑ j ∈ range T, μ[D.tauHat j | 𝒢 j] ω) / T) =ᵐ[μ]
      fun ω => (∑ j ∈ range T, D.tau j ω) / T := by
  have hall : ∀ᵐ ω ∂μ, ∀ j, μ[D.tauHat j | 𝒢 j] ω = D.tau j ω :=
    ae_all_iff.2 fun j => D.condExp_tauHat j
  filter_upwards [hall] with ω hω
  simp only [hω]

/-- **Theorem 2.1, variance estimate.** `E[σ̂²_t | 𝒢_{t−1}] = σ²_t`. -/
theorem condExp_sigmaHatSq [IsFiniteMeasure μ] (n : ℕ) :
    μ[D.sigmaHatSq n | 𝒢 n] =ᵐ[μ] D.sigmaSq n := by
  have hb1 : ∀ ω, |D.a n ω ^ 2 / D.p n ω ^ 2| ≤ D.C n ^ 2 / D.ε ^ 2 := fun ω => by
    rw [← div_pow, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_div_le (D.a_le n ω) D.ε_pos (D.p_ge n ω)) 2
      |>.trans_eq (div_pow _ _ _)
  have hb0 : ∀ ω, |D.b n ω ^ 2 / (1 - D.p n ω) ^ 2| ≤ D.C n ^ 2 / D.ε ^ 2 := fun ω => by
    rw [← div_pow, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_div_le (D.b_le n ω) D.ε_pos (D.one_sub_p_ge n ω)) 2 |>.trans_eq (div_pow _ _ _)
  have h := D.condExp_ite n (g := fun ω => D.a n ω ^ 2 / D.p n ω ^ 2)
    (h := fun ω => D.b n ω ^ 2 / (1 - D.p n ω) ^ 2)
    (((D.a_meas n).pow 2).div ((D.p_meas n).pow 2))
    (((D.b_meas n).pow 2).div (((stronglyMeasurable_const).sub (D.p_meas n)).pow 2)) hb1 hb0
  refine h.trans (Eventually.of_forall fun ω => ?_)
  have hp := D.p_pos n ω
  have hq := D.one_sub_p_pos n ω
  simp only [sigmaSq]
  field_simp

/-- **Theorem 2.1, exact conditional variance.**
`E[(τ̂_t − τ_t)² | 𝒢_{t−1}] = (Y(1)(1 − p) + Y(0)p)²/(p(1 − p))` (Appendix B, last display). -/
theorem condVar_tauHat [IsFiniteMeasure μ] (n : ℕ) :
    μ[fun ω => (D.tauHat n ω - D.tau n ω) ^ 2 | 𝒢 n] =ᵐ[μ]
      fun ω => (D.a n ω * (1 - D.p n ω) + D.b n ω * D.p n ω) ^ 2 /
        (D.p n ω * (1 - D.p n ω)) := by
  set B := D.C n / D.ε + 2 * D.C n with hB
  have hτ : ∀ ω, |D.tau n ω| ≤ 2 * D.C n := fun ω => by
    simp only [tau]
    calc |D.a n ω - D.b n ω| ≤ |D.a n ω| + |D.b n ω| := abs_sub _ _
      _ ≤ 2 * D.C n := by linarith [D.a_le n ω, D.b_le n ω]
  have hsq : ∀ x y : ℝ, |x| ≤ D.C n / D.ε → |y| ≤ 2 * D.C n → |(x - y) ^ 2| ≤ B ^ 2 :=
    fun x y hx hy => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by rw [hB]; linarith)) 2
  have hfun : (fun ω => (D.tauHat n ω - D.tau n ω) ^ 2) = fun ω =>
      if D.W n ω then (D.a n ω / D.p n ω - D.tau n ω) ^ 2
      else (-(D.b n ω / (1 - D.p n ω)) - D.tau n ω) ^ 2 := by
    funext ω; unfold tauHat; split_ifs <;> rfl
  rw [hfun]
  have hb1 : ∀ ω, |(D.a n ω / D.p n ω - D.tau n ω) ^ 2| ≤ B ^ 2 := fun ω =>
    hsq _ _ (abs_div_le (D.a_le n ω) D.ε_pos (D.p_ge n ω)) (hτ ω)
  have hb0 : ∀ ω, |(-(D.b n ω / (1 - D.p n ω)) - D.tau n ω) ^ 2| ≤ B ^ 2 := by
    intro ω
    have hx : |-(D.b n ω / (1 - D.p n ω))| ≤ D.C n / D.ε := by
      rw [abs_neg]
      exact abs_div_le (D.b_le n ω) D.ε_pos (D.one_sub_p_ge n ω)
    exact hsq _ _ hx (hτ ω)
  have h := D.condExp_ite n (g := fun ω => (D.a n ω / D.p n ω - D.tau n ω) ^ 2)
    (h := fun ω => (-(D.b n ω / (1 - D.p n ω)) - D.tau n ω) ^ 2)
    (((D.stronglyMeasurable_branch1 n).sub (D.stronglyMeasurable_tau n)).pow 2)
    (((D.stronglyMeasurable_branch0 n).sub (D.stronglyMeasurable_tau n)).pow 2) hb1 hb0
  refine h.trans (Eventually.of_forall fun ω => ?_)
  have hp := D.p_pos n ω
  have hq := D.one_sub_p_pos n ω
  simp only [tau]
  field_simp
  ring

/-- `Var(τ̂ | 𝒢) + τ² = σ²`: the exact variance plus the squared effect is the bound (7). -/
lemma condVar_add_tau_sq (n : ℕ) (ω : Ω) :
    (D.a n ω * (1 - D.p n ω) + D.b n ω * D.p n ω) ^ 2 / (D.p n ω * (1 - D.p n ω)) +
      D.tau n ω ^ 2 = D.sigmaSq n ω := by
  have hp := D.p_pos n ω
  have hq := D.one_sub_p_pos n ω
  simp only [tau, sigmaSq]
  field_simp
  ring

/-- **Theorem 2.1, variance bound.** `Var(τ̂_t | 𝒢_{t−1}) ≤ σ²_t = E[σ̂²_t | 𝒢_{t−1}]`. -/
theorem condVar_tauHat_le [IsFiniteMeasure μ] (n : ℕ) :
    μ[fun ω => (D.tauHat n ω - D.tau n ω) ^ 2 | 𝒢 n] ≤ᵐ[μ] μ[D.sigmaHatSq n | 𝒢 n] := by
  filter_upwards [D.condVar_tauHat n, D.condExp_sigmaHatSq n] with ω h1 h2
  rw [h1, h2, ← D.condVar_add_tau_sq n ω]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-! ### Appendix B's AM–GM step -/

/-- **Appendix B, the AM–GM step.** With `a = p₀Y(1)` and `b = p₁Y(0)`, `2ab ≤ a² + b²` bounds the
variance by `2p₀Y(1)²/p₁ + 2p₁Y(0)²/p₀`. At `p₁ = 1/10`, `Y(1) = 1`, `Y(0) = 0` this is `18`, while
the claimed bound `σ² = Y(1)²/p₁ + Y(0)²/p₀` is `10` and the variance is `9`: the printed step
does not give the claim. The claim holds (`condVar_tauHat_le`) with `a = Y(1)`, `b = Y(0)`. -/
theorem appB_amgm_slip :
    let p1 : ℝ := 1 / 10
    let p0 : ℝ := 1 - p1
    let y1 : ℝ := 1
    let y0 : ℝ := 0
    2 * (p0 ^ 2 * y1 ^ 2 + p1 ^ 2 * y0 ^ 2) / (p1 * p0) = 18 ∧
      y1 ^ 2 / p1 + y0 ^ 2 / p0 = 10 ∧
      (p0 * y1 + p1 * y0) ^ 2 / (p1 * p0) = 9 := by
  norm_num

/-- `(p₀Y(1) + p₁Y(0))²/(p₁p₀) + (Y(1) − Y(0))² = Y(1)²/p₁ + Y(0)²/p₀` for `p₁ ∈ (0, 1)`,
`p₀ = 1 − p₁`. Dropping the square gives the variance bound that Appendix B's AM–GM step is
after. -/
lemma amgm_correct {p y1 y0 : ℝ} (hp : 0 < p) (hq : p < 1) :
    ((1 - p) * y1 + p * y0) ^ 2 / (p * (1 - p)) + (y1 - y0) ^ 2 =
      y1 ^ 2 / p + y0 ^ 2 / (1 - p) := by
  have hq' : 0 < 1 - p := by linarith
  field_simp
  ring

/-! ### Negated and residualized outcomes -/

/-- The design with both potential outcomes negated: same assignments, effect `−τ`. -/
def neg : SeqDesign μ 𝒢 where
  W := D.W
  p := D.p
  a n ω := -D.a n ω
  b n ω := -D.b n ω
  ε := D.ε
  ε_pos := D.ε_pos
  p_ge := D.p_ge
  p_le := D.p_le
  C := D.C
  a_le n ω := by rw [abs_neg]; exact D.a_le n ω
  b_le n ω := by rw [abs_neg]; exact D.b_le n ω
  W_meas := D.W_meas
  p_meas := D.p_meas
  a_meas n := (D.a_meas n).neg
  b_meas n := (D.b_meas n).neg
  prop := D.prop

@[simp] lemma neg_tauHat (n : ℕ) (ω : Ω) : D.neg.tauHat n ω = -D.tauHat n ω := by
  show (if D.W n ω then -D.a n ω / D.p n ω else -(-D.b n ω / (1 - D.p n ω))) = _
  unfold tauHat
  split_ifs <;> ring

@[simp] lemma neg_tau (n : ℕ) (ω : Ω) : D.neg.tau n ω = -D.tau n ω := by
  simp only [tau, neg]; ring

@[simp] lemma neg_sigmaHatSq (n : ℕ) (ω : Ω) : D.neg.sigmaHatSq n ω = D.sigmaHatSq n ω := by
  show (if D.W n ω then (-D.a n ω) ^ 2 / D.p n ω ^ 2 else (-D.b n ω) ^ 2 / (1 - D.p n ω) ^ 2) = _
  unfold sigmaHatSq
  split_ifs <;> ring

/-- **Proxy outcomes (Section 5.1).** Subtracting a bounded predictable proxy `Ŷ_{t|t−1}` from
both potential outcomes gives a design with the same assignments; its `τ̂` is the proxy estimator
(9) and its `σ̂²` is `γ̂²` (10). -/
def shift (h : ℕ → Ω → ℝ) (K : ℕ → ℝ) (hK : ∀ n ω, |h n ω| ≤ K n)
    (hm : ∀ n, StronglyMeasurable[𝒢 n] (h n)) : SeqDesign μ 𝒢 where
  W := D.W
  p := D.p
  a n ω := D.a n ω - h n ω
  b n ω := D.b n ω - h n ω
  ε := D.ε
  ε_pos := D.ε_pos
  p_ge := D.p_ge
  p_le := D.p_le
  C n := D.C n + K n
  a_le n ω := (abs_sub _ _).trans (add_le_add (D.a_le n ω) (hK n ω))
  b_le n ω := (abs_sub _ _).trans (add_le_add (D.b_le n ω) (hK n ω))
  W_meas := D.W_meas
  p_meas := D.p_meas
  a_meas n := (D.a_meas n).sub (hm n)
  b_meas n := (D.b_meas n).sub (hm n)
  prop := D.prop

/-- The proxy design has the same effect: `{Y(1) − Ŷ} − {Y(0) − Ŷ} = τ`. -/
@[simp] lemma shift_tau (h : ℕ → Ω → ℝ) (K : ℕ → ℝ) (hK : ∀ n ω, |h n ω| ≤ K n)
    (hm : ∀ n, StronglyMeasurable[𝒢 n] (h n)) (n : ℕ) (ω : Ω) :
    (D.shift h K hK hm).tau n ω = D.tau n ω := by
  simp only [tau, shift]; ring

/-- The proxy estimator (9): `1{W = 1}(Y − Ŷ)/p − 1{W = 0}(Y − Ŷ)/(1 − p)`. -/
lemma shift_tauHat (h : ℕ → Ω → ℝ) (K : ℕ → ℝ) (hK : ∀ n ω, |h n ω| ≤ K n)
    (hm : ∀ n, StronglyMeasurable[𝒢 n] (h n)) (n : ℕ) (ω : Ω) :
    (D.shift h K hK hm).tauHat n ω =
      (if D.W n ω then 1 else 0) * (D.Yobs n ω - h n ω) / D.p n ω -
        (if D.W n ω then 0 else 1) * (D.Yobs n ω - h n ω) / (1 - D.p n ω) := by
  show (if D.W n ω then (D.a n ω - h n ω) / D.p n ω
    else -((D.b n ω - h n ω) / (1 - D.p n ω))) = _
  unfold Yobs
  split_ifs <;> ring

/-- **Section 5.1.** The proxy estimator is conditionally unbiased for the same `τ_t`. -/
theorem condExp_proxy [IsFiniteMeasure μ] (h : ℕ → Ω → ℝ) (K : ℕ → ℝ)
    (hK : ∀ n ω, |h n ω| ≤ K n) (hm : ∀ n, StronglyMeasurable[𝒢 n] (h n)) (n : ℕ) :
    μ[(D.shift h K hK hm).tauHat n | 𝒢 n] =ᵐ[μ] D.tau n := by
  refine ((D.shift h K hK hm).condExp_tauHat n).trans (Eventually.of_forall fun ω => ?_)
  exact D.shift_tau h K hK hm n ω

/-- The proxy variance estimate (10): `1{W = 1}(Y − Ŷ)²/p² + 1{W = 0}(Y − Ŷ)²/(1 − p)²`. -/
lemma shift_sigmaHatSq (h : ℕ → Ω → ℝ) (K : ℕ → ℝ) (hK : ∀ n ω, |h n ω| ≤ K n)
    (hm : ∀ n, StronglyMeasurable[𝒢 n] (h n)) (n : ℕ) (ω : Ω) :
    (D.shift h K hK hm).sigmaHatSq n ω =
      (if D.W n ω then 1 else 0) * (D.Yobs n ω - h n ω) ^ 2 / D.p n ω ^ 2 +
        (if D.W n ω then 0 else 1) * (D.Yobs n ω - h n ω) ^ 2 / (1 - D.p n ω) ^ 2 := by
  show (if D.W n ω then (D.a n ω - h n ω) ^ 2 / D.p n ω ^ 2
    else (D.b n ω - h n ω) ^ 2 / (1 - D.p n ω) ^ 2) = _
  unfold Yobs
  split_ifs <;> ring

/-- **Eq. (12).** Theorem 2.1 for the shifted outcomes: `Var(τ̂^X ∣ F) ≤ γ²` with
`γ² = (Y(1) − Ŷ)²/p + (Y(0) − Ŷ)²/(1 − p)`. -/
theorem condVar_proxy_le [IsFiniteMeasure μ] (h : ℕ → Ω → ℝ) (K : ℕ → ℝ)
    (hK : ∀ n ω, |h n ω| ≤ K n) (hm : ∀ n, StronglyMeasurable[𝒢 n] (h n)) (n : ℕ) :
    μ[fun ω => ((D.shift h K hK hm).tauHat n ω - D.tau n ω) ^ 2 | 𝒢 n] ≤ᵐ[μ]
      fun ω => (D.a n ω - h n ω) ^ 2 / D.p n ω + (D.b n ω - h n ω) ^ 2 / (1 - D.p n ω) := by
  have h1 := (D.shift h K hK hm).condVar_tauHat_le n
  simp only [shift_tau] at h1
  filter_upwards [h1, (D.shift h K hK hm).condExp_sigmaHatSq n] with ω h1 h2
  rw [h2] at h1
  exact h1

end SeqDesign

end HamBojinovLindon
end ExperimentLib
