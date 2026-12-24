/-
Hu & Wager, "Switchback Experiments under Geometric Mixing" (arXiv:2209.00197v5): the per-period
mixing step in the proof of Lemma 11 is attained at every position of the first block.

The proof bounds `|E[Y_{(i−1)l+t} | Z_i = 1, Z_{−i}] − E_{L_1} Y_{(i−1)l+t}| ≤ 2Λ e^{−(t−1)/t_mix}`
for `t = 1, …, l` (1-indexed); Lean's `abs_mAct_sub_mPure_block` proves it as `2Λρ^s` at the
0-indexed position `s = t − 1`. As a bound for every chain, neither the constant `2Λ` nor the
exponent `s` can be improved.

* `copyKernel ρ w`, `copyChain ρ`: state space `Bool`, `P^w(x, ·) = ρ δ_x + (1 − ρ) δ_w` (keep the
  state with probability `ρ`, else move to the current treatment) and `μ(s) = ±1`.
  `copyChain_contraction`: every kernel contracts total variation by exactly `ρ`, so Assumption 2
  holds with rate `ρ`.
* `copyChain_mean`: along a treated path, `E μ(S_s) = ρ^s E μ(S_0) + 1 − ρ^s`.
* `per_period_bound_attained`: block 0 treated after an always-control past. At every position
  `s < l` of block 0, `|m_act − m_pure| = 2ρ^s = 2Λρ^s` with `Λ = 1`.
-/
module

public import ExperimentLib.Papers.HuWager.Bias

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

namespace HuWager

variable {ρ : ℝ}

/-- The [copy kernel](goal) `P^w(x, ·) = ρ δ_x + (1 − ρ) δ_w` on `Bool`. -/
noncomputable def copyKernel (ρ : ℝ) (w : Bool) : Kernel Bool Bool :=
  Kernel.ofFunOfCountable fun x =>
    ENNReal.ofReal ρ • Measure.dirac x + ENNReal.ofReal (1 - ρ) • Measure.dirac w

lemma copyKernel_apply (ρ : ℝ) (w x : Bool) :
    copyKernel ρ w x
      = ENNReal.ofReal ρ • Measure.dirac x + ENNReal.ofReal (1 - ρ) • Measure.dirac w := rfl

lemma copyKernel_isMarkov (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (w : Bool) :
    IsMarkovKernel (copyKernel ρ w) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [copyKernel_apply]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hρ (by linarith)]
  simp

/-- The state's effect on the outcome: [`1` if the state is `true`, else `−1`](goal). -/
def copyOutcome (s : Bool) : ℝ := if s then 1 else -1

/-- The [copy chain](goal): with probability `ρ` the state is kept, otherwise it becomes the
current treatment; `μ(s) = 1` if `s` else `−1`. Needs [`0 ≤ ρ ≤ 1`](hyp:hρ,hρ1). -/
noncomputable def copyChain (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : Chain Bool where
  P _ w := copyKernel ρ w
  isMarkov _ w := copyKernel_isMarkov hρ hρ1 w
  μ _ s _ := copyOutcome s
  measurable_μ _ _ := measurable_of_countable _

/-- [One transition of the copy chain](goal): `f P^w = ρ f + (1 − ρ) δ_w`. -/
lemma copyKernel_comp (w : Bool) (f : Measure Bool) [IsProbabilityMeasure f] :
    copyKernel ρ w ∘ₘ f = ENNReal.ofReal ρ • f + ENNReal.ofReal (1 - ρ) • Measure.dirac w := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp only [copyKernel_apply, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ (measurable_of_countable _)]
  congr 2
  simp_rw [Measure.dirac_apply' _ hA]
  exact lintegral_indicator_one hA

lemma copyKernel_comp_real (hρ : 0 ≤ ρ) (w : Bool) (f : Measure Bool)
    [IsProbabilityMeasure f] (A : Set Bool) :
    (copyKernel ρ w ∘ₘ f).real A
      = ρ * f.real A + (ENNReal.ofReal (1 - ρ) • Measure.dirac w : Measure Bool).real A := by
  have : IsFiniteMeasure (ENNReal.ofReal (1 - ρ) • Measure.dirac w : Measure Bool) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal ρ • f) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [copyKernel_comp, measureReal_add_apply, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal hρ]

variable (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)

/-- [The copy chain satisfies Assumption 2 with rate `ρ`](goal), over every horizon. -/
theorem copyChain_contraction (T : ℕ) : (copyChain hρ hρ1).Contraction ρ T := by
  intro n _ v f g hf hg
  have := copyKernel_isMarkov hρ hρ1 v
  change tv (copyKernel ρ v ∘ₘ f) (copyKernel ρ v ∘ₘ g) ≤ ρ * tv f g
  unfold tv
  rw [tvDist_eq_iSup_finPartition_abs, tvDist_eq_iSup_finPartition_abs, ← mul_div_assoc,
    Real.mul_iSup_of_nonneg hρ]
  refine le_of_eq ?_
  congr 2
  funext Q
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [copyKernel_comp_real hρ, copyKernel_comp_real hρ, add_sub_add_right_eq_sub, ← mul_sub,
    abs_mul, abs_of_nonneg hρ]

theorem copyChain_bounded (t : ℕ) (s v : Bool) : |(copyChain hρ hρ1).μ t s v| ≤ 1 := by
  change |copyOutcome s| ≤ 1
  unfold copyOutcome
  cases s <;> norm_num

/-- [One transition moves the mean outcome by `m ↦ ρ m + (1 − ρ) μ(w)`](goal). -/
lemma integral_copyKernel_comp (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (w : Bool) (f : Measure Bool)
    [IsProbabilityMeasure f] :
    ∫ s, copyOutcome s ∂(copyKernel ρ w ∘ₘ f)
      = ρ * ∫ s, copyOutcome s ∂f + (1 - ρ) * copyOutcome w := by
  have hi : ∀ (c : ℝ) (g : Measure Bool) [IsProbabilityMeasure g],
      Integrable copyOutcome (ENNReal.ofReal c • g) := fun c g _ =>
    (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun s => by unfold copyOutcome; cases s <;> norm_num)).smul_measure
      ENNReal.ofReal_ne_top
  rw [copyKernel_comp, integral_add_measure (hi _ _) (hi _ _), integral_smul_measure,
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hρ,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]

/-- [Along a treated path the mean outcome is `ρ^s E μ(S_0) + 1 − ρ^s`](goal): the weight of the
initial state decays as `ρ^s` when [`w j = true` for `j ≤ s`](hyp:hw). -/
lemma copyChain_mean (D : Measure Bool) [IsProbabilityMeasure D] (w : ℕ → Bool) :
    ∀ s, (∀ j < s, w j = true) →
      (copyChain hρ hρ1).mean D w s = ρ ^ s * ∫ x, copyOutcome x ∂D + (1 - ρ ^ s)
  | 0, _ => by
      change ∫ x, copyOutcome x ∂D = _
      ring
  | s + 1, hw => by
      have ih : ∫ x, copyOutcome x ∂((copyChain hρ hρ1).law D w s)
          = ρ ^ s * ∫ x, copyOutcome x ∂D + (1 - ρ ^ s) :=
        copyChain_mean D w s fun j hj => hw j (by omega)
      change ∫ x, copyOutcome x ∂(copyKernel ρ (w s) ∘ₘ (copyChain hρ hρ1).law D w s) = _
      rw [integral_copyKernel_comp hρ hρ1, ih, hw s (by omega)]
      simp only [copyOutcome, ite_true]
      ring

/-- **The per-period bound in the proof of Lemma 11 is attained.** For [`0 ≤ ρ ≤ 1`](hyp:hρ,hρ1)
the copy chain [contracts with rate `ρ`](goal) and has [`|μ| ≤ 1`](goal). After an
always-control past, under any [assignment treating block 0](hyp:hz), at [every position
`s < l`](hyp:hs) of block 0 the experiment's mean is [exactly `2 · 1 · ρ^s` away from the
no-carryover mean](goal), which is `abs_mAct_sub_mPure_block`'s bound `2Λρ^s` with equality. -/
theorem per_period_bound_attained {k : ℕ} {l s : ℕ} (z : Fin k → Bool) (hk : 0 < k)
    (hz : z ⟨0, hk⟩ = true) (hs : s < l) :
    (copyChain hρ hρ1).Contraction ρ (k * l) ∧
      SwitchbackBounded (copyChain hρ hρ1) 1 (Measure.dirac false) (Measure.dirac true)
        (Measure.dirac false) k l ∧
      |mAct (copyChain hρ hρ1) (Measure.dirac false) l z s
          - mPure (copyChain hρ hρ1) (Measure.dirac true) (Measure.dirac false) l z s|
        = 2 * 1 * ρ ^ s := by
  refine ⟨copyChain_contraction hρ hρ1 _,
    SwitchbackBounded.of_forall (copyChain_bounded hρ hρ1) _ _ _ _ _, ?_⟩
  have hp : ∀ j < l, path l z j = true := by
    intro j hj
    unfold path zz
    simp [Nat.div_eq_of_lt hj, hk, hz]
  unfold mAct mPure Chain.mu1
  rw [hp s hs, ite_eq_left rfl, copyChain_mean hρ hρ1 _ _ s fun j hj => hp j (by omega),
    copyChain_mean hρ hρ1 _ _ s fun _ _ => rfl, integral_dirac, integral_dirac]
  have : 0 ≤ ρ ^ s := pow_nonneg hρ s
  rw [show ρ ^ s * copyOutcome false + (1 - ρ ^ s) - (ρ ^ s * copyOutcome true + (1 - ρ ^ s))
    = -(2 * 1 * ρ ^ s) by simp only [copyOutcome]; norm_num; ring, abs_neg,
    abs_of_nonneg (by positivity)]

end HuWager
