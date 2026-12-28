module

public import ExperimentLib.Economics.Market.MarketCovariance
public import ExperimentLib.Economics.Market.ObservedFisher
public import ExperimentLib.Economics.Market.OneBuyer
public import ExperimentLib.Papers.LiaoKroerBootstrap.HessianExample

/-!
# Setting of Liao and Kroer (2024) on the bootstrap

The markets, equilibria, and dual objectives come from `ExperimentLib.Economics.Market`. This file
names the paper's two assumptions and settles three of its side statements.

## Main definitions

* `StrictSlackness` (Assumption 1) and `SmoothDual` (Assumption 2).
* `IsCappedLFM`: the finite Fisher market as printed in Definition 6, with demands capped at the
  supply.
* `localError`: the remainder in Claim 3, with a general factor on the quadratic term.

## Main results

* `cappedLFM_counterexample`: Definition 6 has equilibria with different multipliers.
* `tendsto_localError_printed`: Claim 3 without the factor `1/2` fails for one buyer.
* `IsLimitFPPE.support_subset`, `support_counterexample`: the support of the limit in Section 4.1.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Matrix

namespace ExperimentLib.LiaoKroerBootstrap

open ExperimentLib.Economics

section Assumptions

variable {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]

/-- **Assumption 1.** [Every buyer with `β = 1` has budget left over](goal). -/
def StrictSlackness (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) (x : ι → Θ → ℝ) : Prop :=
  ∀ i, β i = 1 → 0 < meanLeftover μ v b β x i

/-- **Assumption 2.** [The population objective `H` is twice continuously differentiable near
`β`](goal). -/
def SmoothDual (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) : Prop :=
  ContDiffAt ℝ 2 (dualObjective μ v b) β

/-- At [positive multipliers](hyp:hβ), [the budget term is smooth, so Assumption 2 is smoothness of
the mean highest bid](goal). -/
theorem smoothDual_iff {μ : Measure Θ} {v : ι → Θ → ℝ} {b β : ι → ℝ} (hβ : ∀ i, 0 < β i) :
    SmoothDual μ v b β ↔ ContDiffAt ℝ 2 (meanTopBid μ v) β := by
  refine ⟨fun h => ?_, contDiffAt_dualObjective hβ⟩
  have h1 := h.add (contDiffAt_sum_mul_log (b := b) hβ)
  refine h1.congr_of_eventuallyEq (.of_forall fun y => ?_)
  simp only [dualObjective, sub_add_cancel]

end Assumptions

/-! ### Definition 6 -/

/-- **Definition 6, as printed.** [`(x, p)` is a finite Fisher market equilibrium when each buyer
compares only bundles with at most one unit of each item](goal). -/
structure IsCappedLFM {ι J : Type*} [Fintype ι] [Fintype J] (b : ι → ℝ) (v : ι → J → ℝ) (σ : ℝ)
    (x : ι → J → ℝ) (p : J → ℝ) : Prop where
  price_nonneg : ∀ j, 0 ≤ p j
  x_nonneg : ∀ i j, 0 ≤ x i j
  x_sum_le : ∀ j, ∑ i, x i j ≤ 1
  clears : ∑ j, p j * (1 - ∑ i, x i j) = 0
  spend_le : ∀ i, σ * ∑ j, x i j * p j ≤ b i
  opt : ∀ i (z : J → ℝ), (∀ j, 0 ≤ z j ∧ z j ≤ 1) → σ * ∑ j, z j * p j ≤ b i →
    ∑ j, z j * v i j ≤ ∑ j, x i j * v i j

/-- The [values `(1, 0)` and `(1, 1)`](goal) of two buyers for two items. -/
def capValue : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1, 1]]

/-- **Definition 6 does not determine the multipliers.** Two buyers with budgets `1/2` and values
`(1, 0)` and `(1, 1)` share two items with `σ = 1/t = 1/2`. [Two capped equilibria have prices `(1,
1)` and `(3/2, 1/2)`. With `β i = b i / u i` and `u i = σ ∑ x i v i`, their multipliers are `(1, 1)`
and `(3/2, 3/4)`. The second is not a minimizer of the sample dual objective, against Equation (4),
and is not an equilibrium when demands are not capped](goal). -/
theorem cappedLFM_counterexample :
    let b : Fin 2 → ℝ := fun _ => 1 / 2
    let x₁ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let x₂ : Fin 2 → Fin 2 → ℝ := ![![2 / 3, 0], ![1 / 3, 1]]
    IsCappedLFM b capValue (1 / 2) x₁ ![1, 1] ∧ IsCappedLFM b capValue (1 / 2) x₂ ![3 / 2, 1 / 2] ∧
      (fun i => b i / (1 / 2 * ∑ j, x₁ i j * capValue i j)) = ![1, 1] ∧
      (fun i => b i / (1 / 2 * ∑ j, x₂ i j * capValue i j)) = ![3 / 2, 3 / 4] ∧
      dualObjective (sampleSupply 2) capValue b ![1, 1] <
        dualObjective (sampleSupply 2) capValue b ![3 / 2, 3 / 4] ∧
      ¬IsObservedLFM b capValue (1 / 2) x₂ ![3 / 2, 1 / 2] := by
  intro b x₁ x₂
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun h => ?_⟩
  · simp [Fin.forall_fin_two]
  · simp [Fin.forall_fin_two, x₁]
  · simp [Fin.forall_fin_two, x₁]
  · simp [x₁]
  · simp [Fin.forall_fin_two, x₁, b]
  · simp only [Fin.forall_fin_two, x₁, b, capValue, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> intro z h0 h1 <;> linarith [h0.1.1, h0.2.1]
  · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  · simp only [Fin.forall_fin_two, x₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  · simp only [Fin.forall_fin_two, x₂, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  · simp only [x₂, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  · simp only [Fin.forall_fin_two, x₂, b, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · simp only [Fin.forall_fin_two, x₂, b, capValue, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> intro z h0 h1 <;> linarith [h0.1.1, h0.2.1, h0.2.2]
  · funext i; fin_cases i <;> simp [x₁, b, capValue]
  · funext i
    fin_cases i <;> simp [x₂, b, capValue] <;> norm_num
  · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 * (3 / 4) by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num)] at h1
    simp only [dualObjective, meanTopBid, integral_sampleSupply, topBid_fin_two,
      Fin.sum_univ_two, b, capValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.log_one]
    norm_num
    linarith
  · -- without the cap buyer 2 prefers two units of the cheap item
    have h1 := h.opt 1 ![0, 2] (by simp [Fin.forall_fin_two]) (by simp [b])
    simp only [x₂, capValue, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1
    norm_num at h1

/-! ### Claim 3 -/

section Claim3

variable {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]

/-- The [remainder `P_t (F(β + e h) - F(β) - e h ⬝ D* - q e² h ⬝ 𝓗 h)`](goal) of a second-order
expansion of the sample dual objective, with a factor `q` on the quadratic term. Claim 3 prints `q =
1`. The deterministic subgradient `D*` is the gradient of the highest bid less `b / β`. -/
noncomputable def localError (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) (q : ℝ) {t : ℕ}
    (s : Fin t → Θ) (e : ℝ) (h : ι → ℝ) : ℝ :=
  dualObjective (sampleSupply t) (sampleValue v s) b (β + e • h) -
    dualObjective (sampleSupply t) (sampleValue v s) b β -
    e * ∑ i, h i * (avgGrad v β s i - b i / β i) - q * e ^ 2 * dualHessian μ v b β h h

end Claim3

/-- The [value `1` of a single buyer](goal). -/
def oneValue : Unit → ℝ → ℝ := fun _ _ => 1

/-- **Claim 3 fails without the factor `1/2`.** One buyer has budget `1` and value `1` for every
item of `[0, 1]` with Lebesgue supply, so [the supply has no atoms, the mean value and the total
budget are one, and `β = 1` is both the pacing and the Fisher equilibrium, with a smooth
objective](goal). Let [`e → 0` through positive values](hyp:he,he0) with [`e √t → ∞`](hyp:het). For
any items `s`, [the printed remainder at `h = 1`, divided by `e / √t + e²`, converges to `-1/2`, not
to zero](goal). -/
theorem tendsto_localError_printed {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (he0 : ∀ t, 0 < e t) (het : Tendsto (fun t : ℕ => √(t : ℝ) * e t) atTop atTop) (s : ℕ → ℝ) :
    (NullSingletonClass unitSupply ∧ ∫ u, oneValue () u ∂unitSupply = 1 ∧
      IsLimitFPPE unitSupply oneValue (fun _ => 1) 1 (fun _ _ => 1) ∧
      IsLimitLFM unitSupply oneValue (fun _ => 1) 1 (fun _ _ => 1) ∧
      SmoothDual unitSupply oneValue (fun _ => 1) 1) ∧
    Tendsto (fun t : ℕ => localError unitSupply oneValue (fun _ => 1) 1 1 (firstItems s t) (e t) 1 /
      (e t / √(t : ℝ) + e t ^ 2)) atTop (𝓝 (-(1 / 2))) := by
  have hint : ∫ u, oneValue () u ∂unitSupply = 1 := by
    rw [integral_unitSupply]; simp [oneValue]
  have hsm : ContDiffAt ℝ 2 (meanTopBid unitSupply oneValue) 1 := by
    have : meanTopBid unitSupply oneValue = fun β => β () * ∫ u, oneValue () u ∂unitSupply :=
      funext fun β => oneBuyer_meanTopBid β
    rw [this]; fun_prop
  have hF : IsLimitFPPE unitSupply oneValue (fun _ => 1) 1 (fun _ _ => 1) :=
    oneBuyer_isLimitFPPE hint.le
  have hL : IsLimitLFM unitSupply oneValue (fun _ => 1) 1 (fun _ _ => 1) := by
    have := oneBuyer_isLimitLFM (μ := unitSupply) (w := oneValue ()) (B := 1) (by rw [hint]; simp)
      one_pos
    rw [hint, div_one] at this
    exact this
  refine ⟨⟨by unfold unitSupply; infer_instance, hint, hF, hL,
    (smoothDual_iff fun _ => one_pos).mpr hsm⟩, ?_⟩
  have hH : dualHessian unitSupply oneValue (fun _ => 1) 1 1 1 = 1 := by
    rw [dualHessian_apply (β := (1 : Unit → ℝ)) (fun _ => one_pos) hsm]
    have : meanTopBid unitSupply oneValue = fun β => β () := funext fun β => by
      rw [show oneValue = fun _ => oneValue () from rfl, oneBuyer_meanTopBid, hint, mul_one]
    have h1 : fderiv ℝ (fun β : Unit → ℝ => β ()) = fun _ =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) () := funext fun y =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ()).hasFDerivAt.fderiv
    rw [this, h1, fderiv_const_apply]
    simp
  have key : ∀ t : ℕ, t ≠ 0 → localError unitSupply oneValue (fun _ => 1) 1 1 (firstItems s t) (e t)
      1 = e t - Real.log (1 + e t) - e t ^ 2 := fun t ht => by
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
    have hd : ∀ y, dualObjective (sampleSupply t) (sampleValue oneValue (firstItems s t))
        (fun _ => 1) y = y () - Real.log (y ()) := fun y => by
      rw [show sampleValue oneValue (firstItems s t) = fun _ _ => 1 from rfl,
        oneBuyer_dualObjective, integral_sampleSupply]
      simp [ht0]
    have hg : avgGrad oneValue 1 (firstItems s t) () = 1 := by
      simp [avgGrad, topBidGrad, oneValue, ht0]
    rw [localError, hd, hd, hH]
    simp [hg]
    ring
  -- the logarithm to second order
  have hlog : Tendsto (fun t => (e t - Real.log (1 + e t)) / e t ^ 2) atTop (𝓝 (1 / 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun t => 2 * e t) atTop (𝓝 0) := by simpa using he.const_mul 2
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [he.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    have h3 := Real.abs_log_sub_add_sum_range_le (x := -e t)
      (by rw [abs_neg, abs_of_pos (he0 t)]; linarith) 2
    rw [abs_neg, abs_of_pos (he0 t)] at h3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add] at h3
    norm_num at h3
    have h4 : (e t - Real.log (1 + e t)) / e t ^ 2 - 1 / 2 =
        -(-e t + e t ^ 2 / 2 + Real.log (1 + e t)) / e t ^ 2 := by
      have := (he0 t).ne'
      field_simp; ring
    rw [h4, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (pow_pos (he0 t) 2),
      div_le_iff₀ (pow_pos (he0 t) 2)]
    refine h3.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_pos (he0 t) 3]
  have hrat : Tendsto (fun t : ℕ => (√(t : ℝ) * e t)⁻¹ + 1) atTop (𝓝 1) := by
    simpa using het.inv_tendsto_atTop.add_const 1
  have h5 := (hlog.sub_const 1).div hrat one_ne_zero
  norm_num at h5
  refine h5.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with t ht
  have h6 := (he0 t).ne'
  have h7 : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht))).ne'
  rw [key t ht, Pi.div_apply]
  field_simp

/-! ### The support of the limit -/

section Support

variable {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] {μ : Measure Θ}
  {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ} {x : ι → Θ → ℝ}

/-- A buyer who [spends nothing](hyp:hi) in [a pacing equilibrium](hyp:h) [is almost nowhere the
only highest bidder](goal). -/
theorem IsLimitFPPE.topBidGrad_eq_zero [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) {i : ι} (hi : meanSpend μ v β x i = 0) :
    ∀ᵐ ξ ∂μ, topBidGrad β (v · ξ) i = 0 := by
  have hβ := h.beta_pos hb
  have h1 : (fun ξ => x i ξ * topBid β (v · ξ)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae ((h.x_nonneg i).mono fun ξ hξ => mul_nonneg hξ
      (topBid_nonneg (fun k => (hβ k).le) fun k => hv.nonneg k ξ))
      (h.integrable_mul_topBid hv i)).mp hi
  filter_upwards [h1, ae_all_iff.mpr h.win_bid, ae_all_iff.mpr h.x_nonneg, h.x_sum_eq]
    with ξ h2 h3 h4 h5
  rw [topBidGrad]
  split_ifs with hw
  · by_contra hne
    have hpos : 0 < β i * v i ξ := mul_pos (hβ i) (lt_of_le_of_ne (hv.nonneg i ξ) (Ne.symm hne))
    have htop : 0 < topBid β (v · ξ) := hpos.trans_le (le_topBid β (v · ξ) i)
    have h6 : ∀ k, k ≠ i → x k ξ = 0 := fun k hk => by
      by_contra hx
      have h7 := h3 k (lt_of_le_of_ne (h4 k) (Ne.symm hx))
      exact absurd (le_topBid β (v · ξ) i) (not_le.mpr (h7 ▸ hw k hk))
    have h7 : x i ξ = 1 := by
      rw [← h5 htop, Finset.sum_eq_single i (fun k _ hk => h6 k hk) (by simp)]
    have h8 : x i ξ * topBid β (v · ξ) = 0 := h2
    rw [h7, one_mul] at h8
    exact htop.ne' h8
  · rfl

omit [Nonempty ι] in
/-- [The covariance of the gradient of the highest bid is positive semidefinite](goal). -/
theorem posSemidef_limitWinCov [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (β : ι → ℝ) :
    (limitWinCov μ v β).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    ext i k; simp only [limitWinCov, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact integral_congr_ae (.of_forall fun ξ => mul_comm _ _)) fun z => ?_
  have h1 := integral_dotProduct_mul_dotProduct (ν := μ)
    (fun i k => integrable_centered_mul (β := β) hv i k) z z
  have h2 : star z ⬝ᵥ limitWinCov μ v β *ᵥ z = bilin (limitWinCov μ v β) z z := by
    simp only [bilin, dotProduct, Matrix.mulVec, mul_sum, star_trivial]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have h3 : bilin (limitWinCov μ v β) z z = _ := h1.symm
  rw [h2, h3]
  exact integral_nonneg fun ξ => mul_self_nonneg _

/-- **Section 4.1, support of the limit (the inclusion).** In [a pacing equilibrium](hyp:h), [the
support of the normal law with the covariance of the gradient lies in the set of `g` with `g i = 0`
for every buyer `i` who wins nothing](goal). -/
theorem IsLimitFPPE.support_subset [DecidableEq ι] [IsFiniteMeasure μ]
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) :
    (multivariateGaussian 0 (limitWinCov μ v β)).support ⊆
      {g | ∀ i, meanSpend μ v β x i = 0 → g i = 0} := by
  refine Measure.support_subset_of_isClosed ?_ ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  · refine (ae_all_iff.mpr fun i => ?_ :
      ∀ᵐ g ∂multivariateGaussian 0 (limitWinCov μ v β), ∀ i, meanSpend μ v β x i = 0 → g i = 0)
    by_cases hi : meanSpend μ v β x i = 0
    · have h0 := topBidGrad_eq_zero hv hb h hi
      have h1 : limitWinCov μ v β i i = 0 := by
        rw [limitWinCov, Matrix.of_apply, integral_congr_ae h0]
        refine (integral_congr_ae (h0.mono fun ξ hξ => ?_)).trans (integral_zero _ _)
        simp only [hξ, integral_zero, sub_zero, mul_zero]
      have h2 := measurePreserving_eval_multivariateGaussian (μ := 0)
        (posSemidef_limitWinCov (μ := μ) hv β) (i := i)
      rw [h1, Real.toNNReal_zero, gaussianReal_zero_var] at h2
      have h3 : ∀ᵐ y ∂(Measure.dirac (0 : ℝ)), y = 0 := by simp
      exact (h2.quasiMeasurePreserving.ae h3).mono fun g hg _ => hg
    · exact .of_forall fun g hi' => absurd hi' hi

end Support

/-- The [values `2` on one half of `[0, 1]`, and `0` on the other](goal), of two buyers. -/
noncomputable def splitValue : Fin 2 → ℝ → ℝ :=
  ![(Set.Iio (1 / 2)).indicator fun _ => 2, (Set.Ici (1 / 2)).indicator fun _ => 2]

/-- The [half of the items won by each buyer](goal). -/
noncomputable def splitAllocation : Fin 2 → ℝ → ℝ :=
  ![(Set.Iio (1 / 2)).indicator fun _ => 1, (Set.Ici (1 / 2)).indicator fun _ => 1]

theorem splitValue_cases (u : ℝ) :
    ((splitValue 0 u = 2 ∧ splitValue 1 u = 0) ∧ splitAllocation 0 u = 1 ∧
      splitAllocation 1 u = 0) ∨
    ((splitValue 0 u = 0 ∧ splitValue 1 u = 2) ∧ splitAllocation 0 u = 0 ∧
      splitAllocation 1 u = 1) := by
  by_cases hu : u < 1 / 2
  · have h2 : ¬1 / 2 ≤ u := not_le.mpr hu
    exact Or.inl (by simp [splitValue, splitAllocation, Set.indicator, hu, h2, -one_div])
  · have h2 : 1 / 2 ≤ u := not_lt.mp hu
    exact Or.inr (by simp [splitValue, splitAllocation, Set.indicator, hu, h2, -one_div])

theorem isBoundedValuation_splitValue : IsBoundedValuation splitValue 2 where
  measurable i := by
    fin_cases i
    · exact measurable_const.indicator measurableSet_Iio
    · exact measurable_const.indicator measurableSet_Ici
  nonneg i u := by
    rcases splitValue_cases u with ⟨⟨h0, h1⟩, -⟩ | ⟨⟨h0, h1⟩, -⟩ <;> fin_cases i <;> simp [h0, h1]
  le i u := by
    rcases splitValue_cases u with ⟨⟨h0, h1⟩, -⟩ | ⟨⟨h0, h1⟩, -⟩ <;> fin_cases i <;> simp [h0, h1]

theorem integral_splitValue (i : Fin 2) : ∫ u, splitValue i u ∂unitSupply = 1 := by
  have h0 : ∫ u, splitValue 0 u ∂unitSupply = 1 := by
    change ∫ u, (Set.Iio (1 / 2 : ℝ)).indicator (fun _ => (2 : ℝ)) u ∂unitSupply = 1
    rw [integral_indicator_const _ measurableSet_Iio, unitSupply, measureReal_restrict_apply
      measurableSet_Iio, show Set.Iio (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Ico 0 (1 / 2) by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩]
    norm_num
  have h1 : ∫ u, splitValue 1 u ∂unitSupply = 1 := by
    have h2 : ∀ u, splitValue 1 u = 2 - splitValue 0 u := fun u => by
      rcases splitValue_cases u with ⟨⟨h0, h1⟩, -⟩ | ⟨⟨h0, h1⟩, -⟩ <;> rw [h0, h1] <;> norm_num
    have hi : Integrable (splitValue 0) unitSupply :=
      .of_bound (isBoundedValuation_splitValue.measurable 0).aestronglyMeasurable 2
        (.of_forall fun u => by
          rw [Real.norm_of_nonneg (isBoundedValuation_splitValue.nonneg 0 u)]
          exact isBoundedValuation_splitValue.le 0 u)
    simp only [h2]
    rw [integral_sub (integrable_const _) hi, h0]
    norm_num
  fin_cases i
  · exact h0
  · exact h1

/-- **Section 4.1: the support of the limit can be smaller.** On the items `[0, 1]` with Lebesgue
supply, buyer 1 values the items below `1/2` at `2` and buyer 2 the others at `2`. [The supply has
no atoms, the mean values are one, the budgets `(1/2, 1/2)` sum to one, `β = (1/2, 1/2)` is the
pacing equilibrium, both assumptions hold, and both buyers win items. The printed support is then
the whole plane, but the covariance of the gradient is `[[1, -1], [-1, 1]]`, and the support of the
normal law lies in the line `g₁ + g₂ = 0`](goal). -/
theorem support_counterexample :
    let β : Fin 2 → ℝ := fun _ => 1 / 2
    let G := multivariateGaussian 0 (limitWinCov unitSupply splitValue β)
    (NullSingletonClass unitSupply ∧ (∀ i, ∫ u, splitValue i u ∂unitSupply = 1) ∧
      ∑ _i : Fin 2, (1 / 2 : ℝ) = 1 ∧
      IsLimitFPPE unitSupply splitValue (fun _ => 1 / 2) β splitAllocation ∧
      StrictSlackness unitSupply splitValue (fun _ => 1 / 2) β splitAllocation ∧
      SmoothDual unitSupply splitValue (fun _ => 1 / 2) β) ∧
    (∀ i, meanSpend unitSupply splitValue β splitAllocation i ≠ 0) ∧
    limitWinCov unitSupply splitValue β = !![1, -1; -1, 1] ∧
    G.support ⊆ {g | g 0 + g 1 = 0} ∧
    G.support ≠ {g | ∀ i, meanSpend unitSupply splitValue β splitAllocation i = 0 → g i = 0} := by
  intro β G
  have hv := isBoundedValuation_splitValue
  have htop : ∀ y : Fin 2 → ℝ, (∀ i, 0 ≤ y i) → ∀ u,
      topBid y (splitValue · u) = y 0 * splitValue 0 u + y 1 * splitValue 1 u := fun y hy u => by
    rw [topBid_fin_two]
    rcases splitValue_cases u with ⟨⟨h0, h1⟩, -⟩ | ⟨⟨h0, h1⟩, -⟩
    · rw [h0, h1, mul_zero, add_zero, max_eq_left (by have := hy 0; positivity)]
    · rw [h0, h1, mul_zero, zero_add, max_eq_right (by have := hy 1; positivity)]
  have hi : ∀ i, Integrable (splitValue i) unitSupply := fun i =>
    .of_bound (hv.measurable i).aestronglyMeasurable 2 (.of_forall fun u => by
      rw [Real.norm_of_nonneg (hv.nonneg i u)]; exact hv.le i u)
  have hβ0 : ∀ i, 0 ≤ β i := fun i => by norm_num [β]
  have hspend : ∀ i, meanSpend unitSupply splitValue β splitAllocation i = 1 / 2 := fun i => by
    have h1 : ∀ u, splitAllocation i u * topBid β (splitValue · u) = 1 / 2 * splitValue i u :=
      fun u => by
        rw [htop β hβ0]
        rcases splitValue_cases u with ⟨⟨h0, h1⟩, h2, h3⟩ | ⟨⟨h0, h1⟩, h2, h3⟩ <;>
          fin_cases i <;> simp [h0, h1, h2, h3, β]
    simp only [meanSpend, h1]
    rw [integral_const_mul, integral_splitValue, mul_one]
  have hF : IsLimitFPPE unitSupply splitValue (fun _ => 1 / 2) β splitAllocation :=
    { aesm := fun i => by
        fin_cases i
        · exact (measurable_const.indicator measurableSet_Iio).aestronglyMeasurable
        · exact (measurable_const.indicator measurableSet_Ici).aestronglyMeasurable
      x_nonneg := fun i => .of_forall fun u => by
        rcases splitValue_cases u with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ <;> fin_cases i <;> simp [h2, h3]
      win_bid := fun i => .of_forall fun u hx => by
        rw [htop β hβ0]
        rcases splitValue_cases u with ⟨⟨h0, h1⟩, h2, h3⟩ | ⟨⟨h0, h1⟩, h2, h3⟩ <;>
          fin_cases i <;> simp_all
      x_sum_le := .of_forall fun u => by
        rw [Fin.sum_univ_two]
        rcases splitValue_cases u with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ <;> simp [h2, h3]
      x_sum_eq := .of_forall fun u _ => by
        rw [Fin.sum_univ_two]
        rcases splitValue_cases u with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ <;> simp [h2, h3]
      beta_nonneg := hβ0
      beta_le_one := fun i => by norm_num [β]
      spend_le := fun i => (hspend i).le
      beta_eq_one := fun i hlt => absurd (hspend i) hlt.ne }
  have hsm : ContDiffAt ℝ 2 (meanTopBid unitSupply splitValue) β := by
    have h1 : ∀ᶠ y : Fin 2 → ℝ in 𝓝 β, meanTopBid unitSupply splitValue y = y 0 + y 1 := by
      have h2 : ∀ᶠ y : Fin 2 → ℝ in 𝓝 β, ∀ i, 0 < y i := eventually_all.mpr fun i =>
        (continuous_apply i).continuousAt.eventually_const_lt (by norm_num [β])
      filter_upwards [h2] with y hy
      simp only [meanTopBid, htop y fun i => (hy i).le]
      rw [integral_add ((hi 0).const_mul _) ((hi 1).const_mul _), integral_const_mul,
        integral_const_mul, integral_splitValue, integral_splitValue, mul_one, mul_one]
    exact ContDiffAt.congr_of_eventuallyEq (by fun_prop) h1
  have hgrad : ∀ i u, topBidGrad β (splitValue · u) i = splitValue i u := fun i u => by
    rw [topBidGrad]
    split_ifs with h
    · rfl
    · by_contra hne
      refine h fun k hk => ?_
      rcases splitValue_cases u with ⟨⟨h0, h1⟩, -⟩ | ⟨⟨h0, h1⟩, -⟩ <;> fin_cases i <;>
        fin_cases k <;> simp_all [β]
  have hcov : limitWinCov unitSupply splitValue β = !![1, -1; -1, 1] := by
    have h1 : ∀ i k, limitWinCov unitSupply splitValue β i k =
        ∫ u, (splitValue i u - 1) * (splitValue k u - 1) ∂unitSupply := fun i k => by
      simp only [limitWinCov, Matrix.of_apply, hgrad, integral_splitValue]
    have h2 : ∀ u, splitValue 0 u - 1 = 1 ∧ splitValue 1 u - 1 = -1 ∨
        splitValue 0 u - 1 = -1 ∧ splitValue 1 u - 1 = 1 := fun u => by
      rcases splitValue_cases u with ⟨⟨h0, h1⟩, -⟩ | ⟨⟨h0, h1⟩, -⟩ <;> rw [h0, h1] <;> norm_num
    have h3 : ∀ i k, ∀ u, (splitValue i u - 1) * (splitValue k u - 1) =
        (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) i k := fun i k u => by
      rcases h2 u with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> fin_cases i <;> fin_cases k <;> simp [h4, h5]
    ext i k
    rw [h1]
    simp only [h3, integral_const, probReal_univ, one_smul]
  have hline : G.support ⊆ {g | g 0 + g 1 = 0} := by
    refine Measure.support_subset_of_isClosed (isClosed_eq (by fun_prop) continuous_const) ?_
    have h2 := measurePreserving_inner_multivariateGaussian (μ := 0)
      (posSemidef_limitWinCov (μ := unitSupply) hv β) (WithLp.toLp 2 fun _ => 1)
    have h3 : ((WithLp.toLp 2 fun _ => 1 : EuclideanSpace ℝ (Fin 2)) ⬝ᵥ
        limitWinCov unitSupply splitValue β *ᵥ (WithLp.toLp 2 fun _ => 1 :
          EuclideanSpace ℝ (Fin 2))) = 0 := by
      rw [hcov]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [h3, Real.toNNReal_zero, gaussianReal_zero_var, inner_zero_right] at h2
    have h4 : ∀ᵐ y ∂(Measure.dirac (0 : ℝ)), y = 0 := by simp
    refine (h2.quasiMeasurePreserving.ae h4).mono fun g hg => ?_
    simpa [PiLp.inner_apply, Fin.sum_univ_two] using hg
  refine ⟨⟨by unfold unitSupply; infer_instance, integral_splitValue, by norm_num, hF,
    fun i hi1 => by norm_num [β] at hi1, (smoothDual_iff fun i => by norm_num [β]).mpr hsm⟩,
    fun i => by rw [hspend]; norm_num, hcov, hline, fun heq => ?_⟩
  have h1 : (WithLp.toLp 2 fun _ => 1 : EuclideanSpace ℝ (Fin 2)) ∈ G.support := by
    rw [heq]
    intro i hi0
    rw [hspend] at hi0
    norm_num at hi0
  have h2 := hline h1
  simp only [Set.mem_ofPred_eq] at h2
  norm_num at h2

end ExperimentLib.LiaoKroerBootstrap
