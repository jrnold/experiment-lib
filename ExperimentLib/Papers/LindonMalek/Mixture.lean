/-
Mixture forms of the sequential multinomial test of Lindon & Malek (arXiv:2011.03567v2).

This file extends the paper; nothing in it is a numbered result there. The paper's Bayes factor
`O_n(θ₀)` uses one Dirichlet prior. With several priors `α c`, weighted by `w c ≥ 0` with
`∑ w c = 1`, there are two natural statistics:

* `mixProc`, the **prior mixture** `∑ c, w c * O_n^c`: the Bayes factor of the mixture prior;
* `stepProc`, the **step mixture** `∏_{j < J} ∑ c, w c * O_{τ(j+1)}^c / O_{τ(j)}^c`: at each look
  `τ 1 < τ 2 < …` the evidence of the new batch is averaged with the prior weights.

Main results, for independent observations with the design law `θ₀`:

* `supermartingale_mixProc`, `mixProc_isAlwaysValid`: the prior mixture is a nonnegative
  supermartingale started at one, and `p_n = 1 / max(1, max_{k ≤ n} mixProc k)` is an always valid
  p-value. `martingale_mixProc`: it is a martingale when `θ₀ > 0`.
* `martingale_stepProc`, `stepProc_isAlwaysValid`: the same for the step mixture over looks, for
  any increasing schedule fixed in advance, when `θ₀ > 0`.
* `measure_exists_le_mixProc_le`, `measure_exists_le_stepProc_le`: the chance that either ever
  reaches `1 / u` is at most `u`.
* `spikeSlab_isAlwaysValid`, `spikeSlab_step_isAlwaysValid`: the sample ratio mismatch test with
  a spike `Dirichlet(k θ₀)` of weight `1 - w` and a flat slab `Dirichlet(1, …, 1)` of weight `w`.
* `mixProc_eq_of_counts_eq`: the prior mixture depends on the data only through the counts.
  `stepProc_one`: with a single look the two statistics agree. `mul_bfProc_le_mixProc`: the prior
  mixture is at least `w c` times each component.

The step mixture is handled by writing it as the likelihood ratio (`predLR`) of one forecast per
observation. Between looks that forecast is the Bayesian mixture forecast, whose weights are reset
to `w` at the last look (`resetForecast`); `predLR_martingale` then applies unchanged.
-/
module

public import ExperimentLib.Papers.LindonMalek.Test
public import ExperimentLib.Papers.LindonMalek.Witness

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace ExperimentLib
namespace LindonMalek

open Statistics.Sequential Probability.Martingale

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ]

/-! ### The prior mixture -/

/-- The prior mixture `∑ c, w c * O_n^c`: the weighted average of the components' Bayes factors. -/
noncomputable def mixProc (w : κ → ℝ) (α : κ → ι → ℝ) (θ₀ : ι → ℝ) (X : ℕ → Ω → ι) (n : ℕ)
    (ω : Ω) : ℝ :=
  ∑ c, w c * bfProc (α c) θ₀ X n ω

section Mix

variable {w : κ → ℝ} {α : κ → ι → ℝ} {θ₀ : ι → ℝ} {X : ℕ → Ω → ι}

/-- The prior mixture depends on the observations only through the counts, so it doesn't depend on
how they are grouped into looks, or on their order. -/
theorem mixProc_eq_of_counts_eq {Y : ℕ → Ω → ι} {n m : ℕ} {ω ω' : Ω}
    (h : counts X n ω = counts Y m ω') : mixProc w α θ₀ X n ω = mixProc w α θ₀ Y m ω' := by
  simp only [mixProc, bfProc, h]

lemma mixProc_zero [Nonempty ι] (hα : ∀ c i, 0 < α c i) (hw1 : ∑ c, w c = 1) (ω : Ω) :
    mixProc w α θ₀ X 0 ω = 1 := by
  simp [mixProc, bfProc_zero (hα _), hw1]

lemma mixProc_nonneg [Nonempty ι] (hα : ∀ c i, 0 < α c i) (hw : ∀ c, 0 ≤ w c)
    (hθ : ∀ i, 0 ≤ θ₀ i) (n : ℕ) (ω : Ω) : 0 ≤ mixProc w α θ₀ X n ω :=
  sum_nonneg fun c _ => mul_nonneg (hw c) (bfProc_nonneg (hα c) hθ X n ω)

/-- The prior mixture is at least `w c` times component `c`, at every sample size. -/
theorem mul_bfProc_le_mixProc [Nonempty ι] (hα : ∀ c i, 0 < α c i) (hw : ∀ c, 0 ≤ w c)
    (hθ : ∀ i, 0 ≤ θ₀ i) (c : κ) (n : ℕ) (ω : Ω) :
    w c * bfProc (α c) θ₀ X n ω ≤ mixProc w α θ₀ X n ω :=
  single_le_sum (f := fun c => w c * bfProc (α c) θ₀ X n ω)
    (fun c _ => mul_nonneg (hw c) (bfProc_nonneg (hα c) hθ X n ω)) (mem_univ c)

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] [Nonempty ι]

/-- **The prior mixture is a supermartingale** under any null in the closed simplex: it is a
nonnegative combination of the components' Bayes factors. -/
theorem supermartingale_mixProc (h : IsIIDCat μ X θ₀) (hα : ∀ c i, 0 < α c i)
    (hw : ∀ c, 0 ≤ w c) :
    Supermartingale (mixProc w α θ₀ X) (catFiltration X h.meas) μ := by
  classical
  have key : ∀ s : Finset κ, Supermartingale (fun n ω => ∑ c ∈ s, w c * bfProc (α c) θ₀ X n ω)
      (catFiltration X h.meas) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      exact (martingale_zero (E := ℝ) _ _).supermartingale
    | insert a t ha ih =>
      simp only [sum_insert ha]
      exact ((supermartingale_bfProc h (hα a)).smul_nonneg (hw a)).add ih
  exact key univ

/-- **The prior mixture is a martingale** when every design probability is positive. -/
theorem martingale_mixProc (h : IsIIDCat μ X θ₀) (hθ : ∀ i, 0 < θ₀ i) (hα : ∀ c i, 0 < α c i) :
    Martingale (mixProc w α θ₀ X) (catFiltration X h.meas) μ := by
  classical
  have key : ∀ s : Finset κ, Martingale (fun n ω => ∑ c ∈ s, w c * bfProc (α c) θ₀ X n ω)
      (catFiltration X h.meas) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      exact martingale_zero ℝ (catFiltration X h.meas) μ
    | insert c s hc ih =>
      simp_rw [sum_insert hc]
      exact ((martingale_bfProc h hθ (hα c)).smul (w c)).add ih
  exact key univ

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma integral_mixProc_zero (hα : ∀ c i, 0 < α c i) (hw1 : ∑ c, w c = 1) :
    μ[mixProc w α θ₀ X 0] = 1 := by
  rw [show mixProc w α θ₀ X 0 = fun _ => (1 : ℝ) from funext (mixProc_zero hα hw1)]
  simp

/-- **The prior-mixture p-value is always valid**: `p_n = 1 / max(1, max_{k ≤ n} ∑ c, w c O_k^c)`
is adapted, lies in `[0, 1]`, and satisfies `P(T < ∞, p_T ≤ s) ≤ s` at every stopping time. -/
theorem mixProc_isAlwaysValid (h : IsIIDCat μ X θ₀) (hα : ∀ c i, 0 < α c i) (hw : ∀ c, 0 ≤ w c)
    (hw1 : ∑ c, w c = 1) :
    IsAlwaysValidPValue (catFiltration X h.meas) μ (mPValue (mixProc w α θ₀ X)) :=
  mPValue_isAlwaysValid (supermartingale_mixProc h hα hw)
    (fun n ω => mixProc_nonneg hα hw h.nonneg n ω) (integral_mixProc_zero hα hw1).le

/-- **Anytime validity of the prior-mixture p-value**: `P(∃ n, p_n ≤ s) ≤ s`. -/
theorem mixProc_isAnytimeValid (h : IsIIDCat μ X θ₀) (hα : ∀ c i, 0 < α c i)
    (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1) :
    IsAnytimeValid μ (mPValue (mixProc w α θ₀ X)) :=
  (isAlwaysValidPValue_iff.1 (mixProc_isAlwaysValid h hα hw hw1)).2.2

/-- The chance that the prior mixture ever reaches `1 / u` under the null is at most `u`. -/
theorem measure_exists_le_mixProc_le (h : IsIIDCat μ X θ₀) (hα : ∀ c i, 0 < α c i)
    (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | ∃ n, 1 / u ≤ mixProc w α θ₀ X n ω} ≤ u := by
  simpa using ville_maximal_of_const (supermartingale_mixProc h hα hw)
    (fun n ω => mixProc_nonneg hα hw h.nonneg n ω) (mixProc_zero hα hw1) (one_div_pos.2 hu)

end Mix

/-! ### The step mixture -/

/-- The step mixture after `J` looks at the times `τ 1 < τ 2 < …` (with `τ 0 = 0`):
`∏_{j < J} ∑ c, w c * O_{τ(j+1)}^c / O_{τ(j)}^c`. -/
noncomputable def stepProc (w : κ → ℝ) (α : κ → ι → ℝ) (θ₀ : ι → ℝ) (X : ℕ → Ω → ι) (τ : ℕ → ℕ)
    (J : ℕ) (ω : Ω) : ℝ :=
  ∏ j ∈ range J, ∑ c, w c * (bfProc (α c) θ₀ X (τ (j + 1)) ω / bfProc (α c) θ₀ X (τ j) ω)

/-- The number of looks taken by time `k`: the last `j` with `τ j ≤ k`. -/
def looksBy (τ : ℕ → ℕ) (k : ℕ) : ℕ := Nat.findGreatest (fun j => τ j ≤ k) k

section Looks

variable {τ : ℕ → ℕ}

lemma looksBy_spec (h0 : τ 0 = 0) (k : ℕ) : τ (looksBy τ k) ≤ k :=
  Nat.findGreatest_spec (P := fun j => τ j ≤ k) (Nat.zero_le k) (by simp [h0])

lemma looksBy_look (hτ : StrictMono τ) (J : ℕ) : looksBy τ (τ J) = J := by
  refine le_antisymm ?_ (Nat.le_findGreatest hτ.le_apply le_rfl)
  exact hτ.le_iff_le.1 (Nat.findGreatest_spec (P := fun j => τ j ≤ τ J) hτ.le_apply le_rfl)

lemma lt_look_succ (hτ : StrictMono τ) (k : ℕ) : k < τ (looksBy τ k + 1) := by
  by_contra hle
  have hle := not_lt.1 hle
  exact absurd (Nat.le_findGreatest (P := fun j => τ j ≤ k) (hτ.le_apply.trans hle) hle)
    (Nat.not_succ_le_self _)

/-- One more observation either stays inside the current batch or completes it. -/
lemma looksBy_succ (hτ : StrictMono τ) (h0 : τ 0 = 0) (k : ℕ) :
    looksBy τ (k + 1) = looksBy τ k ∨
      looksBy τ (k + 1) = looksBy τ k + 1 ∧ τ (looksBy τ k + 1) = k + 1 := by
  rcases (Nat.succ_le_of_lt (lt_look_succ hτ k)).eq_or_lt with he | hlt
  · right
    refine ⟨?_, he.symm⟩
    have := looksBy_look hτ (looksBy τ k + 1)
    rwa [← he] at this
  · left
    refine le_antisymm ?_ ?_
    · have h1 : τ (looksBy τ (k + 1)) < τ (looksBy τ k + 1) :=
        (looksBy_spec h0 (k + 1)).trans_lt hlt
      exact Nat.lt_succ_iff.1 (hτ.lt_iff_lt.1 h1)
    · have h2 := (looksBy_spec h0 k).trans (Nat.le_succ k)
      exact Nat.le_findGreatest (hτ.le_apply.trans h2) h2

end Looks

section Step

variable {w : κ → ℝ} {α : κ → ι → ℝ} {θ₀ : ι → ℝ} {X : ℕ → Ω → ι} {τ : ℕ → ℕ}

/-- The evidence gathered since time `b`, averaged with the prior weights. -/
noncomputable def sinceProc (w : κ → ℝ) (α : κ → ι → ℝ) (θ₀ : ι → ℝ) (X : ℕ → Ω → ι) (b n : ℕ)
    (ω : Ω) : ℝ :=
  ∑ c, w c * (bfProc (α c) θ₀ X n ω / bfProc (α c) θ₀ X b ω)

/-- The forecast of the next observation behind the step mixture: the Bayesian mixture of the
components' predictive probabilities, with weights `w c * O_k^c / O_b^c` (normalized) that restart
from `w` at the last look `b = τ (looksBy τ k)`. -/
noncomputable def resetForecast (w : κ → ℝ) (α : κ → ι → ℝ) (θ₀ : ι → ℝ) (X : ℕ → Ω → ι)
    (τ : ℕ → ℕ) (k : ℕ) (ω : Ω) (j : ι) : ℝ :=
  (∑ c, w c * (bfProc (α c) θ₀ X k ω / bfProc (α c) θ₀ X (τ (looksBy τ k)) ω) *
    pred (α c) (counts X k ω) j) / sinceProc w α θ₀ X (τ (looksBy τ k)) k ω

variable [Nonempty ι]

lemma bfProc_pos {a : ι → ℝ} (ha : ∀ i, 0 < a i) (hθ : ∀ i, 0 < θ₀ i) (n : ℕ) (ω : Ω) :
    0 < bfProc a θ₀ X n ω := bayesFactor_pos ha hθ _

lemma sinceProc_pos (hα : ∀ c i, 0 < α c i) (hθ : ∀ i, 0 < θ₀ i) (hw : ∀ c, 0 ≤ w c)
    (hw1 : ∑ c, w c = 1) (b n : ℕ) (ω : Ω) : 0 < sinceProc w α θ₀ X b n ω := by
  have hr : ∀ c, 0 < bfProc (α c) θ₀ X n ω / bfProc (α c) θ₀ X b ω := fun c =>
    div_pos (bfProc_pos (hα c) hθ n ω) (bfProc_pos (hα c) hθ b ω)
  obtain ⟨c, -, hc⟩ : ∃ c ∈ (univ : Finset κ), w c ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [sum_eq_zero hall] at hw1
    exact zero_ne_one hw1
  exact sum_pos' (fun c _ => mul_nonneg (hw c) (hr c).le)
    ⟨c, mem_univ c, mul_pos ((hw c).lt_of_ne' hc) (hr c)⟩

lemma sinceProc_self (hα : ∀ c i, 0 < α c i) (hθ : ∀ i, 0 < θ₀ i) (hw1 : ∑ c, w c = 1) (b : ℕ)
    (ω : Ω) : sinceProc w α θ₀ X b b ω = 1 := by
  simp [sinceProc, div_self (bfProc_pos (hα _) hθ b ω).ne', hw1]

lemma bfProc_succ {a : ι → ℝ} (ha : ∀ i, 0 < a i) (n : ℕ) (ω : Ω) :
    bfProc a θ₀ X (n + 1) ω =
      bfProc a θ₀ X n ω * (pred a (counts X n ω) (X (n + 1) ω) / θ₀ (X (n + 1) ω)) := by
  rw [bfProc, counts_succ, bayesFactor_succ ha]
  rfl

/-- One observation multiplies the evidence since the last look by the reset forecast's
likelihood ratio. -/
lemma sinceProc_succ (hα : ∀ c i, 0 < α c i) (hθ : ∀ i, 0 < θ₀ i) (hw : ∀ c, 0 ≤ w c)
    (hw1 : ∑ c, w c = 1) (k : ℕ) (ω : Ω) :
    sinceProc w α θ₀ X (τ (looksBy τ k)) (k + 1) ω =
      sinceProc w α θ₀ X (τ (looksBy τ k)) k ω *
        (resetForecast w α θ₀ X τ k ω (X (k + 1) ω) / θ₀ (X (k + 1) ω)) := by
  have hD := (sinceProc_pos (X := X) hα hθ hw hw1 (τ (looksBy τ k)) k ω).ne'
  rw [resetForecast, div_right_comm, mul_div_cancel₀ _ hD, sinceProc, sum_div]
  refine sum_congr rfl fun c _ => ?_
  rw [bfProc_succ (hα c)]
  ring

/-- **The step mixture, observation by observation.** The likelihood ratio of the reset forecast at
time `k` is the step mixture at the last look times the evidence gathered since. -/
theorem predLR_resetForecast (hα : ∀ c i, 0 < α c i) (hθ : ∀ i, 0 < θ₀ i) (hw : ∀ c, 0 ≤ w c)
    (hw1 : ∑ c, w c = 1) (hτ : StrictMono τ) (h0 : τ 0 = 0) (k : ℕ) (ω : Ω) :
    predLR (resetForecast w α θ₀ X τ) θ₀ X k ω =
      stepProc w α θ₀ X τ (looksBy τ k) ω * sinceProc w α θ₀ X (τ (looksBy τ k)) k ω := by
  induction k with
  | zero =>
    have hz : looksBy τ 0 = 0 := by simp [looksBy]
    rw [hz, h0, sinceProc_self hα hθ hw1, predLR_zero]
    simp [stepProc]
  | succ k ih =>
    rw [predLR_succ, ih, mul_assoc, ← sinceProc_succ hα hθ hw hw1]
    rcases looksBy_succ hτ h0 k with h | ⟨h, ht⟩
    · rw [h]
    · rw [h, ht, sinceProc_self hα hθ hw1, mul_one, stepProc, stepProc, prod_range_succ, ht]
      rfl

/-- At the looks, the likelihood ratio of the reset forecast is the step mixture. -/
theorem stepProc_eq_predLR (hα : ∀ c i, 0 < α c i) (hθ : ∀ i, 0 < θ₀ i) (hw : ∀ c, 0 ≤ w c)
    (hw1 : ∑ c, w c = 1) (hτ : StrictMono τ) (h0 : τ 0 = 0) (J : ℕ) :
    stepProc w α θ₀ X τ J = predLR (resetForecast w α θ₀ X τ) θ₀ X (τ J) := by
  funext ω
  rw [predLR_resetForecast hα hθ hw hw1 hτ h0, looksBy_look hτ, sinceProc_self hα hθ hw1, mul_one]

omit [Nonempty ι] in
@[simp] lemma stepProc_zero (ω : Ω) : stepProc w α θ₀ X τ 0 ω = 1 := by simp [stepProc]

lemma stepProc_nonneg (hα : ∀ c i, 0 < α c i) (hθ : ∀ i, 0 ≤ θ₀ i) (hw : ∀ c, 0 ≤ w c) (J : ℕ)
    (ω : Ω) : 0 ≤ stepProc w α θ₀ X τ J ω :=
  prod_nonneg fun _ _ => sum_nonneg fun c _ => mul_nonneg (hw c)
    (div_nonneg (bfProc_nonneg (hα c) hθ X _ ω) (bfProc_nonneg (hα c) hθ X _ ω))

/-- **With one look the two mixtures agree.** -/
theorem stepProc_one (hα : ∀ c i, 0 < α c i) (h0 : τ 0 = 0) (ω : Ω) :
    stepProc w α θ₀ X τ 1 ω = mixProc w α θ₀ X (τ 1) ω := by
  simp [stepProc, mixProc, h0, bfProc_zero (hα _)]

/-! #### The reset forecast is a probability vector chosen from the past -/

lemma resetForecast_nonneg (hα : ∀ c i, 0 < α c i) (hθ : ∀ i, 0 < θ₀ i) (hw : ∀ c, 0 ≤ w c)
    (hw1 : ∑ c, w c = 1) (k : ℕ) (ω : Ω) (j : ι) : 0 ≤ resetForecast w α θ₀ X τ k ω j := by
  refine div_nonneg (sum_nonneg fun c _ => mul_nonneg (mul_nonneg (hw c) ?_) ?_)
    (sinceProc_pos hα hθ hw hw1 _ k ω).le
  · exact (div_pos (bfProc_pos (hα c) hθ k ω) (bfProc_pos (hα c) hθ _ ω)).le
  · exact pred_nonneg (fun i => (hα c i).le) _ j

lemma sum_resetForecast (hα : ∀ c i, 0 < α c i) (hθ : ∀ i, 0 < θ₀ i) (hw : ∀ c, 0 ≤ w c)
    (hw1 : ∑ c, w c = 1) (k : ℕ) (ω : Ω) : ∑ j, resetForecast w α θ₀ X τ k ω j = 1 := by
  simp only [resetForecast]
  rw [← sum_div, sum_comm]
  simp_rw [← mul_sum, pred_sum (hα _), mul_one]
  exact div_self (sinceProc_pos hα hθ hw hw1 _ k ω).ne'

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

lemma measurable_bfProc {hX : ∀ n, Measurable (X n)} {a : ι → ℝ} (ha : ∀ i, 0 < a i) (n : ℕ) :
    Measurable[catFiltration X hX n] (bfProc a θ₀ X n) := by
  rw [bfProc_eq_predLR ha]
  exact measurable_predLR (fun n => measurable_catFiltration le_rfl)
    (fun n j => measurable_pred a n j) n

lemma measurable_resetForecast {hX : ∀ n, Measurable (X n)} (hα : ∀ c i, 0 < α c i)
    (h0 : τ 0 = 0) (k : ℕ) (j : ι) :
    Measurable[catFiltration X hX k] fun ω => resetForecast w α θ₀ X τ k ω j := by
  have hr : ∀ c, Measurable[catFiltration X hX k] fun ω =>
      w c * (bfProc (α c) θ₀ X k ω / bfProc (α c) θ₀ X (τ (looksBy τ k)) ω) := fun c =>
    ((measurable_bfProc (hα c) k).div ((measurable_bfProc (hα c) _).mono
      ((catFiltration X hX).mono (looksBy_spec h0 k)) le_rfl)).const_mul _
  exact (Finset.measurable_sum _ fun c _ => (hr c).mul (measurable_pred (α c) k j)).div
    (Finset.measurable_sum _ fun c _ => hr c)

/-- The data filtration read at the looks: after look `J`, the observations up to `τ J`. -/
noncomputable def lookFiltration (X : ℕ → Ω → ι) (hX : ∀ n, Measurable (X n)) (hτ : StrictMono τ) :
    Filtration ℕ m0 where
  seq J := catFiltration X hX (τ J)
  mono' _ _ h := (catFiltration X hX).mono (hτ.monotone h)
  le' J := (catFiltration X hX).le (τ J)

variable [IsProbabilityMeasure μ]

/-- **The step mixture is a martingale over looks**, for any increasing schedule of looks fixed in
advance, when every design probability is positive. -/
theorem martingale_stepProc (h : IsIIDCat μ X θ₀) (hθ : ∀ i, 0 < θ₀ i) (hα : ∀ c i, 0 < α c i)
    (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1) (hτ : StrictMono τ) (h0 : τ 0 = 0) :
    Martingale (stepProc w α θ₀ X τ) (lookFiltration X h.meas hτ) μ := by
  have hM : Martingale (predLR (resetForecast w α θ₀ X τ) θ₀ X) (catFiltration X h.meas) μ :=
    predLR_martingale (fun n => measurable_catFiltration le_rfl) h.indep_succ
      (fun n j => h.law (n + 1) j) (fun n j => measurable_resetForecast hα h0 n j) hθ
      (resetForecast_nonneg hα hθ hw hw1) (sum_resetForecast hα hθ hw hw1)
  have he : stepProc w α θ₀ X τ = fun J => predLR (resetForecast w α θ₀ X τ) θ₀ X (τ J) :=
    funext (stepProc_eq_predLR hα hθ hw hw1 hτ h0)
  rw [he]
  exact ⟨fun J => hM.1 (τ J), fun hIJ => hM.2 (hτ.monotone hIJ)⟩

omit [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma integral_stepProc_zero : μ[stepProc w α θ₀ X τ 0] = 1 := by
  rw [show stepProc w α θ₀ X τ 0 = fun _ => (1 : ℝ) from funext stepProc_zero]
  simp

/-- **The step-mixture p-value is always valid** over looks, for `θ₀ > 0` and any increasing
schedule fixed in advance: `p_J = 1 / max(1, max_{I ≤ J} stepProc I)`. -/
theorem stepProc_isAlwaysValid (h : IsIIDCat μ X θ₀) (hθ : ∀ i, 0 < θ₀ i)
    (hα : ∀ c i, 0 < α c i) (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1) (hτ : StrictMono τ)
    (h0 : τ 0 = 0) :
    IsAlwaysValidPValue (lookFiltration X h.meas hτ) μ (mPValue (stepProc w α θ₀ X τ)) :=
  mPValue_isAlwaysValid (martingale_stepProc h hθ hα hw hw1 hτ h0).supermartingale
    (fun J ω => stepProc_nonneg hα h.nonneg hw J ω) integral_stepProc_zero.le

/-- **Anytime validity of the step-mixture p-value** for `θ₀ > 0` and any increasing schedule
fixed in advance: `P(∃ J, p_J ≤ s) ≤ s`. -/
theorem stepProc_isAnytimeValid (h : IsIIDCat μ X θ₀) (hθ : ∀ i, 0 < θ₀ i)
    (hα : ∀ c i, 0 < α c i) (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1) (hτ : StrictMono τ)
    (h0 : τ 0 = 0) : IsAnytimeValid μ (mPValue (stepProc w α θ₀ X τ)) :=
  (isAlwaysValidPValue_iff.1 (stepProc_isAlwaysValid h hθ hα hw hw1 hτ h0)).2.2

/-- The chance that the step mixture reaches `1 / u` at any look under the null is at most `u`,
for `θ₀ > 0` and any increasing schedule fixed in advance. -/
theorem measure_exists_le_stepProc_le (h : IsIIDCat μ X θ₀) (hθ : ∀ i, 0 < θ₀ i)
    (hα : ∀ c i, 0 < α c i) (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1) (hτ : StrictMono τ)
    (h0 : τ 0 = 0) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | ∃ J, 1 / u ≤ stepProc w α θ₀ X τ J ω} ≤ u := by
  simpa using ville_maximal_of_const (martingale_stepProc h hθ hα hw hw1 hτ h0).supermartingale
    (fun J ω => stepProc_nonneg hα h.nonneg hw J ω) stepProc_zero (one_div_pos.2 hu)

end Step

/-! ### The spike-and-slab test for sample ratio mismatch -/

section SpikeSlab

/-- Weights `1 - w` on the spike and `w` on the slab. -/
def spikeSlabWeight (w : ℝ) : Fin 2 → ℝ := ![1 - w, w]

/-- The spike `Dirichlet(k θ₀)`, centered on the design, and the slab `Dirichlet(1, …, 1)`. -/
def spikeSlabPrior (k : ℝ) (θ₀ : ι → ℝ) : Fin 2 → ι → ℝ := ![fun i => k * θ₀ i, fun _ => 1]

lemma spikeSlabWeight_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (c : Fin 2) :
    0 ≤ spikeSlabWeight w c := by
  fin_cases c
  · simpa [spikeSlabWeight] using h1
  · simpa [spikeSlabWeight] using h0

lemma sum_spikeSlabWeight (w : ℝ) : ∑ c, spikeSlabWeight w c = 1 := by
  simp [spikeSlabWeight, Fin.sum_univ_two]

omit [Fintype ι] [DecidableEq ι] in
lemma spikeSlabPrior_pos {k : ℝ} (hk : 0 < k) {θ₀ : ι → ℝ} (hθ : ∀ i, 0 < θ₀ i) (c : Fin 2)
    (i : ι) : 0 < spikeSlabPrior k θ₀ c i := by
  fin_cases c
  · simpa [spikeSlabPrior] using mul_pos hk (hθ i)
  · simp [spikeSlabPrior]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] [Nonempty ι]
  {X : ℕ → Ω → ι} {θ₀ : ι → ℝ} {k w : ℝ}

/-- **The spike-and-slab SRM test, mixed once, has an always valid p-value.** Users are assigned
independently with the design probabilities `θ₀ > 0`, over any number of arms. -/
theorem spikeSlab_isAlwaysValid (h : IsIIDCat μ X θ₀) (hθ : ∀ i, 0 < θ₀ i) (hk : 0 < k)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    IsAlwaysValidPValue (catFiltration X h.meas) μ
      (mPValue (mixProc (spikeSlabWeight w) (spikeSlabPrior k θ₀) θ₀ X)) :=
  mixProc_isAlwaysValid h (spikeSlabPrior_pos hk hθ) (spikeSlabWeight_nonneg hw0 hw1)
    (sum_spikeSlabWeight w)

/-- **The spike-and-slab SRM test, mixed at every look, has an always valid p-value** over the
looks of any increasing schedule fixed in advance. -/
theorem spikeSlab_step_isAlwaysValid (h : IsIIDCat μ X θ₀) (hθ : ∀ i, 0 < θ₀ i) (hk : 0 < k)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {τ : ℕ → ℕ} (hτ : StrictMono τ) (h0 : τ 0 = 0) :
    IsAlwaysValidPValue (lookFiltration X h.meas hτ) μ
      (mPValue (stepProc (spikeSlabWeight w) (spikeSlabPrior k θ₀) θ₀ X τ)) :=
  stepProc_isAlwaysValid h hθ (spikeSlabPrior_pos hk hθ) (spikeSlabWeight_nonneg hw0 hw1)
    (sum_spikeSlabWeight w) hτ h0

/-- The hypotheses can all hold: a 50/50 design, the spike `Dirichlet(5000, 5000)`, a slab weight
of 0.1, and a look after every 2,000 users. Both p-values are then always valid. -/
theorem witness_spikeSlab :
    ∃ (μ : Measure (ℕ → Fin 2)) (h : IsIIDCat μ (fun n ω => ω n) fun _ => 1 / 2)
      (hτ : StrictMono fun J : ℕ => 2000 * J),
      IsProbabilityMeasure μ ∧
      IsAlwaysValidPValue (catFiltration _ h.meas) μ
        (mPValue (mixProc (spikeSlabWeight 0.1) (spikeSlabPrior 10000 fun _ => 1 / 2)
          (fun _ => 1 / 2) fun n ω => ω n)) ∧
      IsAlwaysValidPValue (lookFiltration _ h.meas hτ) μ
        (mPValue (stepProc (spikeSlabWeight 0.1) (spikeSlabPrior 10000 fun _ => 1 / 2)
          (fun _ => 1 / 2) (fun n ω => ω n) fun J => 2000 * J)) := by
  obtain ⟨μ, hμ, h⟩ := exists_isIIDCat (ι := Fin 2) (θ := fun _ => 1 / 2)
    (fun _ => by norm_num) (by norm_num)
  have hτ : StrictMono fun J : ℕ => 2000 * J := fun a b hab => by
    change 2000 * a < 2000 * b
    omega
  exact ⟨μ, h, hτ, hμ,
    spikeSlab_isAlwaysValid h (fun _ => by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spikeSlab_step_isAlwaysValid h (fun _ => by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hτ rfl⟩

end SpikeSlab

end LindonMalek
end ExperimentLib
