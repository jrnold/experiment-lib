module

public import ExperimentLib.Papers.LiaoKroerBootstrap.HessianTheorem
public import ExperimentLib.Papers.LiaoKroerBootstrap.Proximal
public import ExperimentLib.Statistics.Resampling.ExchangeableWeights

/-!
# The proximal bootstrap of Liao and Kroer in markets with one buyer

One buyer has value `2 u` for the item `u`, uniform on `[0, 1]`. With budget `1` the buyer is
degenerate, and `J_FPPE` is the law of `min(Z, 0)`, the case in which the multinomial bootstrap
fails. With budget `1/2` the buyer is paced, and `J_FPPE` is normal. The bootstrap uses multinomial
weights, the numerical Hessian, and exact solutions of the proximal program.

## Main results

* `oneBuyer_proximal_exhausted_witness`, `oneBuyer_proximal_reduced_witness`,
  `oneBuyer_proximal_fisher_witness`: Theorems 3.2, 4, and 8 apply, with nondegenerate limits.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Theorems 3.2, 4, and 8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Matrix

namespace ExperimentLib.LiaoKroerBootstrap

open ExperimentLib.Economics ExperimentLib.Optimization ExperimentLib.Statistics.Asymptotics
  ExperimentLib.Statistics.Resampling

/-! ### Programs in one dimension -/

/-- With [a positive Hessian](hyp:hm), [the point of the feasible set closest to `β' - e G / M`
solves the proximal program](goal) of one buyer. -/
theorem isApproxMinOn_of_closest {M : Matrix Unit Unit ℝ} (hm : 0 < M () ()) (G β' : Unit → ℝ)
    (e : ℝ) {C : Set (Unit → ℝ)} {q : ℝ} (hq : (fun _ => q) ∈ C)
    (h : ∀ y ∈ C, |q - (β' () - e * G () / M () ())| ≤ |y () - (β' () - e * G () / M () ())|) :
    IsApproxMinOn (proxObjective M G e β') C 0 fun _ => q := by
  refine ⟨hq, fun y hy => ?_⟩
  have key : ∀ y : Unit → ℝ, proxObjective M G e β' y =
      2⁻¹ * M () () * (y () - (β' () - e * G () / M () ())) ^ 2 -
        2⁻¹ * (e * G ()) ^ 2 / M () () := fun y => by
    simp only [proxObjective, dotProduct, Matrix.mulVec, univ_unique, PUnit.default_eq_unit,
      sum_singleton, Pi.sub_apply]
    field_simp
    ring
  have h1 := sq_le_sq.mpr (h y hy)
  rw [key, key, add_zero]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2⁻¹ * M () () by positivity)
  linarith

/-- The [point of `[lo, 1]` closest to `z`](goal). -/
noncomputable def clamp (lo z : ℝ) : ℝ := max lo (min 1 z)

theorem clamp_closest {lo z y : ℝ} (h1 : lo ≤ y) (h2 : y ≤ 1) : |clamp lo z - z| ≤ |y - z| := by
  unfold clamp
  rcases le_total z lo with h | h
  · rw [min_eq_right (h.trans (h1.trans h2)), max_eq_left h, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rcases le_total z 1 with h3 | h3
    · rw [min_eq_right h3, max_eq_right h, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left h3, max_eq_right (h1.trans h2), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith

/-- [The Hessian of the dual objective of one buyer is `b / β²`](goal). -/
theorem oneBuyer_hessianMatrix {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (w : Unit → Θ → ℝ)
    (B : ℝ) {β : Unit → ℝ} (hβ : 0 < β ()) :
    hessianMatrix μ w (fun _ => B) β () () = B / β () ^ 2 := by
  have h1 : fderiv ℝ (meanTopBid μ w) = fun _ => (∫ u, w () u ∂μ) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) () := funext fun y => by
    have h2 : meanTopBid μ w = fun β => (∫ u, w () u ∂μ) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ()) β := funext fun β => by
      rw [show w = fun _ => w () from rfl, oneBuyer_meanTopBid]
      simp [mul_comm]
    rw [h2]
    exact ((∫ u, w () u ∂μ) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ()).hasFDerivAt.fderiv
  rw [hessianMatrix, Matrix.of_apply, dualHessian_apply (fun _ => hβ) (contDiffAt_oneBuyer _ _ 2),
    h1, fderiv_const_apply]
  simp

/-! ### The markets -/

theorem limitWinCov_rampValue_eq (β : Unit → ℝ) :
    limitWinCov unitSupply rampValue β () () = 1 / 3 := by
  rw [← limitWinCov_rampValue]
  simp [limitWinCov, topBidGrad]

/-- [The limit pacing market with budget `B ≤ 1` has the multiplier `B`](goal). -/
theorem rampMarket_isLimitLFM {B : ℝ} (hB : 0 < B) :
    IsLimitLFM unitSupply rampValue (fun _ => B) (fun _ => B) (fun _ _ => 1) := by
  have hmean : ∫ u, rampValue () u ∂unitSupply = 1 := stepMarket_normalized.1 1
  have := oneBuyer_isLimitLFM (μ := unitSupply) (w := rampValue ()) (B := B)
    (by rw [hmean]; exact one_pos) hB
  rwa [hmean, div_one] at this

/-- [A normal vector with one coordinate is a normal variable](goal). -/
theorem map_multivariateGaussian_unit {S : Matrix Unit Unit ℝ} (hS : S.PosSemidef)
    {f : (Unit → ℝ) → Unit → ℝ} (hf : Measurable f) :
    (multivariateGaussian 0 S).map (fun g : EuclideanSpace ℝ Unit => f (WithLp.ofLp g)) =
      (gaussianReal 0 (S () ()).toNNReal).map fun z => f fun _ => z := by
  have h1 := (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := ())).map_eq
  rw [show ((0 : EuclideanSpace ℝ Unit) ()) = 0 from rfl] at h1
  have h2 : Measurable fun z : ℝ => f fun _ => z :=
    hf.comp (Measurable.of_eval fun _ => measurable_id)
  rw [← h1, Measure.map_map h2 (by fun_prop)]
  congr 1

/-- [For budget `1` the limit `J_FPPE` is the law of `min(Z, 0)` with `Z ~ N(0, 1/3)`](goal). -/
theorem limitLawFPPE_degenerate :
    limitLawFPPE unitSupply rampValue (fun _ => 1) 1 (fun (_ : Unit) _ => 1) =
      (gaussianReal 0 (1 / 3 : ℝ).toNNReal).map fun z _ => min (-z) 0 := by
  have hv := isBoundedValuation_rampValue
  have hF := (rampMarket_isLimitLFM one_pos).isLimitFPPE fun _ => le_rfl
  have hH := matrixPosDef_hessianMatrix (μ := unitSupply) hv (b := fun _ => 1) (β := 1)
    (fun _ => one_pos) (fun _ => one_pos) (contDiffAt_oneBuyer _ _ 2)
  have hl : ∀ i, meanLeftover unitSupply rampValue (fun _ => 1) 1 (fun (_ : Unit) _ => 1) i = 0 :=
    fun i => sub_eq_zero.mpr ((rampMarket_isLimitLFM one_pos).spend_eq i).symm
  have hA : leftoverBuyers unitSupply rampValue (fun _ => 1) 1 (fun (_ : Unit) _ => 1) = ∅ :=
    Set.eq_empty_of_forall_notMem fun i hi => hi.2.ne' (hl i)
  have hB : degenerateBuyers unitSupply rampValue (fun _ => 1) 1 (fun (_ : Unit) _ => 1) =
      Set.univ := Set.eq_univ_of_forall fun i => ⟨rfl, hl i⟩
  rw [limitLawFPPE, hA, hB, map_multivariateGaussian_unit (posSemidef_limitWinCov hv 1)
    (continuous_coneArgmin hH _ _).measurable, limitWinCov_rampValue]
  congr 1
  funext z
  refine (IsConeArgmin.eq_coneArgmin hH ((isConeArgmin_iff hH).mpr ⟨⟨fun i hi => absurd hi
    (Set.notMem_empty i), fun _ _ => min_le_right _ _⟩, fun i _ hi => absurd (Set.mem_univ i) hi,
    fun i _ _ => ?_⟩)).symm
  have h1 : (fun _ : Unit => z) i + (hessianMatrix unitSupply rampValue (fun _ => 1) 1 *ᵥ
      fun _ : Unit => min (-z) 0) i = z + min (-z) 0 := by
    simp [Matrix.mulVec, dotProduct, oneBuyer_hessianMatrix unitSupply rampValue 1
      (β := 1) one_pos]
  rw [Pi.add_apply, h1]
  constructor
  · linarith [min_le_left (-z) 0]
  · intro h2
    rw [min_eq_left (not_lt.mp fun h3 => by rw [min_eq_right h3.le] at h2; exact lt_irrefl _ h2)]
    ring

/-- [For budget `B` the limit `J_LFM` is normal with variance `B² / 3`](goal). -/
theorem limitLawLFM_ramp {B : ℝ} (hB : 0 < B) :
    limitLawLFM unitSupply rampValue (fun _ => B) (fun _ => B) =
      (gaussianReal 0 (1 / 3 : ℝ).toNNReal).map fun z (_ : Unit) => -(B * z) := by
  have hv := isBoundedValuation_rampValue
  have hH := matrixPosDef_hessianMatrix (μ := unitSupply) hv (b := fun _ => B) (β := fun _ => B)
    (fun _ => hB) (fun _ => hB) (contDiffAt_oneBuyer _ _ 2)
  rw [limitLawLFM_eq hv (fun _ => hB) (fun _ => hB) (contDiffAt_oneBuyer _ _ 2),
    map_multivariateGaussian_unit (posSemidef_limitWinCov hv _)
      (continuous_coneArgmin hH _ _).measurable, limitWinCov_rampValue_eq]
  congr 1
  funext z
  refine (IsConeArgmin.eq_coneArgmin hH ((isConeArgmin_iff hH).mpr ⟨⟨fun i hi => absurd hi
    (Set.notMem_empty i), fun i hi => absurd hi (Set.notMem_empty i)⟩, fun i _ _ => ?_,
    fun i _ hi => absurd hi (Set.notMem_empty i)⟩)).symm
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, univ_unique, PUnit.default_eq_unit,
    sum_singleton, oneBuyer_hessianMatrix unitSupply rampValue B (β := fun _ => B) hB]
  field_simp
  ring

/-! ### The bootstrap -/

section Bootstrap

/-- The [bootstrap gradient](goal) with multinomial weights and the first-winner subgradient. -/
noncomputable def rampGrad (B : ℝ) (β' : ℕ → (ℕ → ℝ) → Unit → ℝ) (t : ℕ) (s : ℕ → ℝ)
    (W : Fin t → ℝ) : Unit → ℝ :=
  bootGrad (fun _ => B) (β' t s) (fun τ => firstWinnerGrad (β' t s) (rampValue · (s τ))) W

/-- The [numerical Hessian](goal) with the steps `t^(-1/5)`. -/
noncomputable def rampHessian (B : ℝ) (β' : ℕ → (ℕ → ℝ) → Unit → ℝ) (t : ℕ) (s : ℕ → ℝ) :
    Matrix Unit Unit ℝ :=
  hessianHat rampValue (fun _ => B) (firstItems s t) (β' t s) ((t : ℝ) ^ (-(1 / 5) : ℝ))

/-- The [unconstrained minimizer `β' - ε G^b / Ĥ`](goal), with steps `t^(-1/5)`. -/
noncomputable def rampCenter (B : ℝ) (β' : ℕ → (ℕ → ℝ) → Unit → ℝ) (t : ℕ) (s : ℕ → ℝ)
    (W : Fin t → ℝ) : ℝ :=
  β' t s () - (t : ℝ) ^ (-(1 / 5) : ℝ) * rampGrad B β' t s W () / rampHessian B β' t s () ()

theorem measurable_rampCenter (B : ℝ) (β' : ℕ → (ℕ → ℝ) → Unit → ℝ) (t : ℕ) (s : ℕ → ℝ) :
    Measurable (rampCenter B β' t s) :=
  ((((measurable_pi_apply ()).comp (measurable_bootGrad _ _ _)).const_mul _).div_const
    _).const_sub _

variable {B : ℝ} {β' : ℕ → (ℕ → ℝ) → Unit → ℝ}

/-- If [the closest feasible point is chosen](hyp:hq) and [the Hessian estimate is
consistent](hyp:hM), [the program is solved](goal). -/
theorem solvesProximal_ramp (hB : 0 < B)
    (hM : TendstoInMeasure unitItems (fun t s => rampHessian B β' t s () ()) atTop
      fun _ => hessianMatrix unitSupply rampValue (fun _ => B) (fun _ => B) () ())
    {C : ℕ → (ℕ → ℝ) → Set (Unit → ℝ)} {q : ∀ t : ℕ, (ℕ → ℝ) → (Fin t → ℝ) → ℝ}
    (hq : ∀ t s W, (fun _ => q t s W) ∈ C t s ∧ ∀ y ∈ C t s,
      |q t s W - rampCenter B β' t s W| ≤ |y () - rampCenter B β' t s W|) :
    SolvesProximal unitItems multinomialWeights (rampHessian B β') (rampGrad B β')
      (fun t => (t : ℝ) ^ (-(1 / 5) : ℝ)) β' C fun t s W _ => q t s W := by
  refine ⟨fun _ _ _ => 0, by simpa using MeasureTheory.tendstoInMeasure_const (l := atTop) _, ?_⟩
  have hH : 0 < hessianMatrix unitSupply rampValue (fun _ => B) (fun _ => B) () () := by
    rw [oneBuyer_hessianMatrix unitSupply rampValue B (β := fun _ => B) hB]
    positivity
  have h1 := tendstoInMeasure_iff_dist.mp hM _ hH
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun t => (measure_mono fun r hr => ?_).trans (jointLaw_fst_le (P := unitItems)
      (Q := multinomialWeights) {s | hessianMatrix unitSupply rampValue (fun _ => B)
        (fun _ => B) () () ≤ dist (rampHessian B β' t s () ())
          (hessianMatrix unitSupply rampValue (fun _ => B) (fun _ => B) () ())})
  rw [Set.mem_ofPred_eq] at hr ⊢
  rw [Set.mem_ofPred_eq]
  by_contra h2
  rw [not_le, Real.dist_eq] at h2
  have h3 : 0 < rampHessian B β' t r.1 () () := by linarith [(abs_lt.mp h2).1]
  exact hr (isApproxMinOn_of_closest h3 _ _ _ (hq t r.1 (r.2 t)).1 (hq t r.1 (r.2 t)).2)

end Bootstrap

/-- **Theorem 3.2 applies** to one buyer with budget `1`, value `2 u`, and uniform `u`. [The buyer
exhausts the budget and is degenerate, the sampled equilibria exist, and with multinomial weights,
the numerical Hessian, and exact solutions of the proximal program, the conditional laws of `ε⁻¹
(β^b - β^γ)` converge to the law of `min(-Z, 0)` with `Z ~ N(0, 1/3)`](goal). By symmetry this is
the limit of `√t (β^γ - β*)` in `oneBuyer_bootstrap_witness`, where the multinomial bootstrap fails.
-/
theorem oneBuyer_proximal_exhausted_witness : ∃ β' x',
    IsPacingSequence unitItems rampValue (fun _ => 1) (fun τ s => s τ) β' x' ∧
    CondLawTendsto unitItems multinomialWeights (fun (t : ℕ) s W => ((t : ℝ) ^ (-(1 / 5) : ℝ))⁻¹ •
        ((fun _ => clamp 0 (rampCenter 1 β' t s W)) - β' t s))
      ((gaussianReal 0 (1 / 3 : ℝ).toNNReal).map fun z (_ : Unit) => min (-z) 0) := by
  have hv := isBoundedValuation_rampValue
  have hb : ∀ _ : Unit, (0 : ℝ) < 1 := fun _ => one_pos
  have hθ := isIIDSample_infinitePi (μ := unitSupply)
  obtain ⟨hQ, hQp⟩ := isExchangeableWeights_multinomial
  have hF : IsLimitFPPE unitSupply rampValue (fun _ => 1) 1 (fun _ _ => 1) :=
    (rampMarket_isLimitLFM one_pos).isLimitFPPE fun _ => le_rfl
  obtain ⟨β', x', h'⟩ := exists_isPacingSequence_of hv hb unitItems fun τ s => s τ
  obtain ⟨h1, h2, h3, -⟩ := fifthStep_conditions
  have hc := contDiffAt_oneBuyer (μ := unitSupply) rampValue 1 2
  refine ⟨β', x', h', ?_⟩
  have key := proximal_exhausted_numerical (βb := fun t s W _ => clamp 0 (rampCenter 1 β' t s W))
    hθ hv hb hF hc h' (isSubgradientArray_firstWinnerGrad _ _ _ _)
    (aemeasurable_firstWinnerGrad hv hθ ((eventually_ne_atTop 0).mono fun t ht =>
      h'.aemeasurable hθ hv hb ht)) hQ hQp (by norm_num) h1 h3
    (.of_forall fun t => .of_forall fun s => (Measurable.of_eval fun _ => measurable_const.max
      (measurable_const.min (measurable_rampCenter 1 β' t s))).aemeasurable)
    (fun i => sub_eq_zero.mpr ((rampMarket_isLimitLFM one_pos).spend_eq i).symm) h1 h2 h3
    (solvesProximal_ramp one_pos (hF.tendstoInMeasure_hessianHat hθ hv hb hc h' h1 h2 h3 () ())
      fun t s W => ⟨fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
        fun y hy => clamp_closest (hy ()).1 (hy ()).2⟩)
  simpa only [one_smul, Measure.map_id', limitLawFPPE_degenerate] using key

/-- **Theorem 4 applies** to the same buyer with budget `1/2`, who is paced. [Assumption 1 holds,
the sampled equilibria exist, and with the threshold `w = t^(-1/5)`, multinomial weights, the
numerical Hessian, and exact solutions over the reduced set, the conditional laws of
`ε⁻¹ (β^b - β^γ)` converge to a normal law with variance `1/12`](goal). -/
theorem oneBuyer_proximal_reduced_witness : ∃ β' x',
    IsPacingSequence unitItems rampValue (fun _ => 1 / 2) (fun τ s => s τ) β' x' ∧
    StrictSlackness unitSupply rampValue (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ _ => 1) ∧
    CondLawTendsto unitItems multinomialWeights (fun (t : ℕ) s W => ((t : ℝ) ^ (-(1 / 5) : ℝ))⁻¹ •
        ((fun _ => clamp (if 1 - (t : ℝ) ^ (-(1 / 5) : ℝ) < β' t s () then 1 else 0)
          (rampCenter (1 / 2) β' t s W)) - β' t s))
      ((gaussianReal 0 (1 / 3 : ℝ).toNNReal).map fun z (_ : Unit) => -(1 / 2 * z)) := by
  have hv := isBoundedValuation_rampValue
  have hb : ∀ _ : Unit, (0 : ℝ) < 1 / 2 := fun _ => by norm_num
  have hθ := isIIDSample_infinitePi (μ := unitSupply)
  obtain ⟨hQ, hQp⟩ := isExchangeableWeights_multinomial
  have hF : IsLimitFPPE unitSupply rampValue (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ _ => 1) :=
    (rampMarket_isLimitLFM (hb ())).isLimitFPPE fun _ => by norm_num
  have hs : StrictSlackness unitSupply rampValue (fun _ => 1 / 2) (fun _ => 1 / 2)
      (fun _ _ => 1) := fun _ h => by norm_num at h
  obtain ⟨β', x', h'⟩ := exists_isPacingSequence_of hv hb unitItems fun τ s => s τ
  obtain ⟨h1, h2, h3, -⟩ := fifthStep_conditions
  have hc := contDiffAt_oneBuyer (μ := unitSupply) rampValue (fun _ => 1 / 2) 2
  refine ⟨β', x', h', hs, ?_⟩
  have h01 : ∀ (t : ℕ) s, (if 1 - (t : ℝ) ^ (-(1 / 5) : ℝ) < β' t s () then (1 : ℝ) else 0) ≤ 1 ∧
      0 ≤ if 1 - (t : ℝ) ^ (-(1 / 5) : ℝ) < β' t s () then (1 : ℝ) else 0 := fun t s => by
    split_ifs <;> norm_num
  have key := proximal_reduced_numerical (βb := fun t s W _ =>
      clamp (if 1 - (t : ℝ) ^ (-(1 / 5) : ℝ) < β' t s () then 1 else 0)
        (rampCenter (1 / 2) β' t s W))
    hθ hv hb hF hc h' (isSubgradientArray_firstWinnerGrad _ _ _ _)
    (aemeasurable_firstWinnerGrad hv hθ ((eventually_ne_atTop 0).mono fun t ht =>
      h'.aemeasurable hθ hv hb ht)) hQ hQp (by norm_num) h1 h3
    (.of_forall fun t => .of_forall fun s => (Measurable.of_eval fun _ => measurable_const.max
      (measurable_const.min (measurable_rampCenter (1 / 2) β' t s))).aemeasurable)
    hs h1 h2 h1 h2 h3
    (solvesProximal_ramp (hb ()) (hF.tendstoInMeasure_hessianHat hθ hv hb hc h' h1 h2 h3 () ())
      fun t s W => ⟨⟨fun _ => ⟨(h01 t s).2.trans (le_max_left _ _),
        max_le (h01 t s).1 (min_le_left _ _)⟩, fun _ hi => ?_⟩,
        fun y hy => clamp_closest ?_ (hy.1 ()).2⟩)
  · have h4 : limitLawFPPE unitSupply rampValue (fun _ => 1 / 2) (fun _ => 1 / 2)
        (fun (_ : Unit) _ => 1) = limitLawLFM unitSupply rampValue (fun _ => 1 / 2)
          fun _ => 1 / 2 := by
      rw [limitLawFPPE_eq hv hb hF hc hs, limitLawLFM]
      congr 3
      exact Set.eq_univ_of_forall fun _ => show (1 / 2 : ℝ) < 1 by norm_num
    simpa only [one_smul, Measure.map_id', h4, limitLawLFM_ramp (hb ())] using key
  · simp only [clamp, ite_eq_left hi]
    exact max_eq_left (min_le_left _ _)
  · split_ifs with hi
    · exact (hy.2 () hi).ge
    · exact (hy.1 ()).1

/-- **Theorem 8 applies** to the same buyer with budget `1` in the Fisher market. [Sampled
equilibria exist, and with multinomial weights, the numerical Hessian, and exact solutions over the
orthant, the conditional laws of `ε⁻¹ (β^b - β^γ)` converge to a normal law with variance
`1/3`](goal). -/
theorem oneBuyer_proximal_fisher_witness : ∃ β' x',
    IsFisherSequence unitItems rampValue (fun _ => 1) (fun τ s => s τ) β' x' ∧
    CondLawTendsto unitItems multinomialWeights (fun (t : ℕ) s W => ((t : ℝ) ^ (-(1 / 5) : ℝ))⁻¹ •
        ((fun _ => max 0 (rampCenter 1 β' t s W)) - β' t s))
      ((gaussianReal 0 (1 / 3 : ℝ).toNNReal).map fun z (_ : Unit) => -(1 * z)) := by
  have hv := isBoundedValuation_rampValue
  have hb : ∀ _ : Unit, (0 : ℝ) < 1 := fun _ => one_pos
  have hθ := isIIDSample_infinitePi (μ := unitSupply)
  obtain ⟨hQ, hQp⟩ := isExchangeableWeights_multinomial
  obtain ⟨-, h', -, -⟩ := oneBuyer_limit_witness
  set β' : ℕ → (ℕ → ℝ) → Unit → ℝ := fun t s _ =>
    1 / ∫ τ, sampleValue rampValue (firstItems s t) () τ ∂(sampleSupply t) with hβ'
  have hβm : ∀ t, Measurable (β' t) := fun t => Measurable.of_eval fun _ => by
    have h1 : ∀ τ : Fin t, Measurable fun s : ℕ → ℝ => rampValue () (s τ) := fun τ =>
      (hv.measurable ()).comp (measurable_pi_apply _)
    simp only [hβ', integral_sampleSupply]
    exact ((Finset.measurable_fun_sum _ fun τ _ => h1 τ).const_mul _).const_div _
  have hL := rampMarket_isLimitLFM one_pos
  obtain ⟨h1, h2, h3, -⟩ := fifthStep_conditions
  have hc := contDiffAt_oneBuyer (μ := unitSupply) rampValue (fun _ => 1) 2
  refine ⟨β', _, h', ?_⟩
  have key := proximal_fisher_numerical (βb := fun t s W _ => max 0 (rampCenter 1 β' t s W))
    hθ hv hb hL hc h' (.of_forall fun t => (hβm t).aemeasurable)
    (isSubgradientArray_firstWinnerGrad _ _ _ _)
    (aemeasurable_firstWinnerGrad hv hθ (.of_forall fun t => (hβm t).aemeasurable)) hQ hQp
    (by norm_num) h1 h3
    (.of_forall fun t => .of_forall fun s => (Measurable.of_eval fun _ => measurable_const.max
      (measurable_rampCenter 1 β' t s)).aemeasurable) h1 h2 h3
    (solvesProximal_ramp one_pos (tendstoInMeasure_hessianHat hθ hv hL.beta_pos hc
        (hL.boundedInProbability hθ hv hb h') h1 h2 h3 () ())
      fun t s W => ⟨fun _ => le_max_left _ _, fun y hy => ?_⟩)
  · simpa only [one_smul, Measure.map_id', limitLawLFM_ramp one_pos] using key
  · have hy0 : 0 ≤ y () := hy ()
    rcases le_total (rampCenter 1 β' t s W) 0 with h | h
    · rw [max_eq_left h, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_right h, sub_self, abs_zero]
      exact abs_nonneg _

end ExperimentLib.LiaoKroerBootstrap
