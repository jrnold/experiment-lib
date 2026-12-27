module

public import ExperimentLib.Papers.LiaoKroerInference.Basic

/-!
# Liao and Kroer (2024): the market with one buyer

With one buyer the highest bid is `β v`, so everything is explicit. The market serves as a
witness that the hypotheses of the paper's results can hold, and as a source of counterexamples.

## Main results

* `oneBuyer_isLimitLFM`: with budget `b`, the Fisher market multiplier is `b / E v`.
* `oneBuyer_isLimitFPPE`: with `E v < b`, the pacing multiplier is `1`.
* `oneBuyer_SMO`: the dual objective is smooth.
* `lemma_1_witness`, `claims_witness`: Lemma 1 and Claims EC.1 and EC.2 apply to such a market.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522).
-/

open Finset MeasureTheory

@[expose] public section

namespace ExperimentLib.LiaoKroerInference

open Economics Optimization

variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} {w : Θ → ℝ} {V B : ℝ}

@[simp] theorem oneBuyer_topBid (β w : Unit → ℝ) : topBid β w = β () * w () := by
  simp [topBid]

theorem oneBuyer_meanTopBid (β : Unit → ℝ) :
    meanTopBid μ (fun _ => w) β = β () * ∫ θ, w θ ∂μ := by
  simp only [meanTopBid, oneBuyer_topBid]
  exact integral_const_mul _ _

theorem oneBuyer_dualObjective (b β : Unit → ℝ) :
    dualObjective μ (fun _ => w) b β = β () * ∫ θ, w θ ∂μ - b () * Real.log (β ()) := by
  rw [dualObjective, oneBuyer_meanTopBid]
  simp

/-- [The mean highest bid is linear, so SMO holds](goal). -/
theorem oneBuyer_SMO (β : Unit → ℝ) : SMO μ (fun _ => w) β := by
  have : meanTopBid μ (fun _ : Unit => w) = fun β => β () * ∫ θ, w θ ∂μ :=
    funext fun β => oneBuyer_meanTopBid β
  rw [SMO, this]
  fun_prop

theorem oneBuyer_isPricedAllocation (β : Unit → ℝ) :
    IsPricedAllocation μ (fun _ => w) β (fun _ _ => 1) where
  aesm _ := aestronglyMeasurable_const
  x_nonneg _ := .of_forall fun _ => zero_le_one
  win_bid _ := .of_forall fun θ _ => by simp
  x_sum_le := .of_forall fun θ => by simp
  x_sum_eq := .of_forall fun θ _ => by simp

theorem oneBuyer_meanSpend (β : Unit → ℝ) (i : Unit) :
    meanSpend μ (fun _ => w) β (fun _ _ => 1) i = β () * ∫ θ, w θ ∂μ := by
  simp only [meanSpend, oneBuyer_topBid, one_mul]
  exact integral_const_mul _ _

/-- For [a positive mean value](hyp:hw) and [a positive budget](hyp:hB), [`β = B / E w` with the
whole supply sold to the buyer is the Fisher market equilibrium](goal). -/
theorem oneBuyer_isLimitLFM (hw : 0 < ∫ θ, w θ ∂μ) (hB : 0 < B) :
    IsLimitLFM μ (fun _ => w) (fun _ => B) (fun _ => B / ∫ θ, w θ ∂μ) (fun (_ : Unit) _ => 1) where
  toIsPricedAllocation := oneBuyer_isPricedAllocation _
  beta_pos _ := div_pos hB hw
  spend_eq _ := by rw [oneBuyer_meanSpend, div_mul_cancel₀ _ hw.ne']

/-- When [the buyer can afford everything](hyp:hB), [`β = 1` is the pacing equilibrium](goal). -/
theorem oneBuyer_isLimitFPPE (hB : ∫ θ, w θ ∂μ ≤ B) :
    IsLimitFPPE μ (fun _ => w) (fun _ => B) 1 (fun (_ : Unit) _ => 1) where
  toIsPricedAllocation := oneBuyer_isPricedAllocation _
  beta_nonneg _ := zero_le_one
  beta_le_one _ := le_rfl
  spend_le _ := by rw [oneBuyer_meanSpend]; simpa using hB
  beta_eq_one _ _ := rfl

/-- The value that is always `1` on a single item. -/
theorem unitValue_bounded : IsBoundedValuation (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) 1 :=
  ⟨fun _ => measurable_const, fun _ _ => zero_le_one, fun _ _ => le_rfl⟩

/-- **Lemma 1 applies** to one buyer with budget `2` and value `1`: [the gradient at `β = 1` is `-1`
and the Hessian is `2`](goal). -/
theorem lemma_1_witness :
    HasFDerivAt (dualObjective (Measure.dirac ()) (fun (_ : Unit) (_ : Unit) => 1) fun _ => 2)
        (dotCLM fun _ => -1) 1 ∧
      fderiv ℝ (fderiv ℝ (dualObjective (Measure.dirac ())
        (fun (_ : Unit) (_ : Unit) => 1) fun _ => 2)) 1 1 = dotCLM fun _ => 2 := by
  have h : IsLimitFPPE (Measure.dirac ()) (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) (fun _ => 2) 1
      (fun _ _ => 1) := oneBuyer_isLimitFPPE (by simp)
  have hl : ContDiffAt ℝ 2 (dualObjective (Measure.dirac ())
      (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) fun _ => 2) 1 := by
    have e : dualObjective (Measure.dirac ()) (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) (fun _ => 2) =
        fun β => β () * 1 - 2 * Real.log (β ()) := funext fun β => by
      rw [oneBuyer_dualObjective]; simp
    rw [e]
    have : ContDiffAt ℝ 2 (fun β : Unit → ℝ => Real.log (β ())) 1 :=
      (by fun_prop : ContDiffAt ℝ 2 (fun f : Unit → ℝ => f ()) 1).log (by simp)
    fun_prop
  obtain ⟨h1, -, h3⟩ := gradient_and_hessian unitValue_bounded (fun _ => two_pos) h hl
  have e1 : (fun i => -meanLeftover (Measure.dirac ()) (fun (_ : Unit) (_ : Unit) => (1 : ℝ))
      (fun _ => 2) 1 (fun _ _ => 1) i) = fun _ => -1 := by
    funext i
    rw [meanLeftover, oneBuyer_meanSpend]
    norm_num
  rw [e1] at h1
  exact ⟨h1, by simpa using h3⟩

/-- **Claims EC.1 and EC.2 apply** to one buyer with budget and value `1`, the sample equal to the
population, `X = {1}`, and `S` the part of `C` where `H ≤ H(1) + 2`: [their conclusions hold at `δ =
0` and `ε = 1`, for a net of mesh `0` on `{1}` and for `S`](goal). -/
theorem claims_witness :
    let H := dualObjective (Measure.dirac ()) (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) fun _ => 1
    approxMin H {1} 0 ⊆ approxMin H {1} 1 ∧
      approxMin H (lfmBox fun _ => 1) 0 ⊆
        approxMin H {y ∈ lfmBox fun _ => 1 | H y ≤ H 1 + 2} 0 := by
  intro H
  have h : IsLimitLFM (Measure.dirac ()) (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) (fun _ => 1) 1
      (fun _ _ => 1) := by
    simpa [Pi.one_def] using
      oneBuyer_isLimitLFM (μ := Measure.dirac ()) (w := fun _ : Unit => 1) (B := 1) (by simp)
        one_pos
  have h1 : (1 : Unit → ℝ) ∈ lfmBox fun _ => 1 := fun _ => by norm_num
  have hv := unitValue_bounded
  refine ⟨inclusion_of_net (ν := 0) hv hv (fun _ => one_pos) h subset_rfl
      (Set.singleton_subset_iff.mpr h1) (fun y hy => ⟨y, hy, by simp⟩) rfl ?_, ?_⟩
  · rw [mul_zero, add_zero, sub_zero]
    exact approxMin_mono zero_le_one
  · exact inclusion_of_sublevel (ε := 1) hv hv (fun _ => one_pos) h1 rfl le_rfl zero_le_one
      one_lt_two (approxMin_mono zero_le_one)

end ExperimentLib.LiaoKroerInference
