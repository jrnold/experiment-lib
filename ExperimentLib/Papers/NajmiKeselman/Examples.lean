module

public import ExperimentLib.Statistics.Regression.AdjustedEstimator
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Najmi and Keselman (2026): instances, witnesses, and counterexamples

Concrete instances for the results of [najmi2026]:

* an i.i.d. standard Gaussian sequence, which witnesses that the hypotheses of the definition
  of `VarDM`, Theorem 1, Theorem 2, and Corollary 2.1 can all hold;
* a two-arm experiment on the population `X ~ N(0, 1)`, `Y(1) = Y(0) = (1 + X, 1) ∈ ℝ²`, built
  on `Measure.infinitePi`, which witnesses Lemma 2, Theorem 3, and Theorem 4 and carries two
  counterexamples:
  - `penalty_counterexample`: the extra variance of a suboptimal scalar adjustment is
    `(1/λ₁ + 1/λ₀) Var(v_g g - F*)`, here `2`, not the printed `Var(v_g (g - g*))`, here `1`;
  - `constraint_16_counterexample`: for the paper's own failure-case `h` (log ratios,
    Section 5.4), the scalar `g = F* + 1` attains the minimum of Theorem 3 although no `g`
    satisfies constraint (16).

## References

* [najmi2026]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter ExperimentLib.Statistics.Asymptotics
  ExperimentLib.Statistics.Regression
open scoped Topology

namespace ExperimentLib
namespace NajmiKeselman

/-! ### An i.i.d. Gaussian sequence -/

/-- The law of an i.i.d. `N(0, 1)` sequence. -/
noncomputable def iidLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1

instance : IsProbabilityMeasure iidLaw := by unfold iidLaw; infer_instance

/-- The `k`-th coordinate. -/
def coord (k : ℕ) (ω : ℕ → ℝ) : ℝ := ω k

lemma iIndepFun_coord : iIndepFun coord iidLaw :=
  iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id

lemma identDistrib_coord_gaussian (k : ℕ) :
    IdentDistrib (coord k) id iidLaw (gaussianReal 0 1) where
  aemeasurable_fst := (measurable_pi_apply k).aemeasurable
  aemeasurable_snd := aemeasurable_id
  map_eq := by
    rw [Measure.map_id]
    exact Measure.infinitePi_map_eval _ k

lemma identDistrib_coord (k : ℕ) : IdentDistrib (coord k) (coord 0) iidLaw iidLaw :=
  (identDistrib_coord_gaussian k).trans (identDistrib_coord_gaussian 0).symm

lemma memLp_coord : MemLp (coord 0) 2 iidLaw :=
  (identDistrib_coord_gaussian 0).symm.memLp_snd (memLp_id_gaussianReal 2)

lemma variance_coord : Var[coord 0; iidLaw] = 1 := by
  rw [(identDistrib_coord_gaussian 0).variance_eq, variance_id_gaussianReal]
  rfl

/-- **Witness for Theorem 2**: the mean of `⌈2n⌉` i.i.d. `N(0, 1)` draws has asymptotic
variance `1/2`. -/
theorem theorem_2_witness :
    HasAsymptoticVariance iidLaw (fun n ↦ sampleMean coord ⌈(n : ℝ) * 2⌉₊) (1 / 2) := by
  have h := hasAsymptoticVariance_sampleMean_ceil coord memLp_coord iIndepFun_coord
    identDistrib_coord two_pos
  rwa [variance_coord] at h

/-- **Witness for Corollary 2.1**: the mean of `n` i.i.d. `N(0, 1)` draws has asymptotic
variance `1`. -/
theorem corollary_2_1_witness :
    HasAsymptoticVariance iidLaw (fun n ↦ sampleMean coord n) 1 := by
  have h := hasAsymptoticVariance_sampleMean coord memLp_coord iIndepFun_coord identDistrib_coord
  rwa [variance_coord] at h

/-- **Witness for the definition of `VarDM`**: the asymptotic variance of the sample mean of
`n` i.i.d. `N(0, 1)` draws is `1`, and it is unique. -/
theorem varDM_witness :
    asymptoticVariance iidLaw (fun n ↦ sampleMean coord n) = 1 ∧
      ∀ v, HasAsymptoticVariance iidLaw (fun n ↦ sampleMean coord n) v → v = 1 :=
  ⟨corollary_2_1_witness.asymptoticVariance_eq, fun _ hv ↦ hv.unique corollary_2_1_witness⟩

/-- **Witness for Theorem 1**: the delta method applies to `exp` of a sample mean of i.i.d.
`N(0, 1)` draws. -/
theorem theorem_1_witness : ∃ v, HasAsymptoticVariance iidLaw
    (fun n ω ↦ Real.exp (sampleMean coord ⌈(n : ℝ) * 1⌉₊ ω)) v :=
  ⟨_, ((hasAsymptoticLaw_sampleMean_ceil coord memLp_coord iIndepFun_coord identDistrib_coord
    one_pos).hasAsymptoticVariance_comp Real.measurable_exp
      (Real.hasDerivAt_exp _).hasFDerivAt).1⟩

/-! ### A two-arm Gaussian experiment -/

/-- The population law: `X ~ N(0, 1)` on `Ω₀ = ℝ`. -/
noncomputable abbrev popLaw : Measure ℝ := gaussianReal 0 1

/-- The response vector `(Y, Z) = (1 + X, 1)`, the same in both arms. -/
def resp (s : ℝ) : Fin 2 → ℝ := ![1 + s, 1]

lemma measurable_resp : Measurable resp := by
  refine Measurable.of_eval fun i ↦ ?_
  fin_cases i
  · simp only [resp, Fin.zero_eta, Matrix.cons_val_zero]; fun_prop
  · simp [resp]

lemma memLp_resp : MemLp resp 2 popLaw := by
  refine MemLp.of_eval fun i ↦ ?_
  fin_cases i
  · simp only [resp, Fin.zero_eta, Matrix.cons_val_zero]
    exact (memLp_const 1).add (memLp_id_gaussianReal 2)
  · simpa [resp] using memLp_const (1 : ℝ)

lemma integral_resp : popLaw[resp] = fun _ ↦ 1 := by
  have hint : ∀ i, Integrable (fun s ↦ resp s i) popLaw := fun i ↦
    (memLp_resp.eval i).integrable one_le_two
  funext i
  rw [eval_integral hint]
  fin_cases i
  · simp only [resp, Fin.zero_eta, Matrix.cons_val_zero]
    rw [integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ x) (integrable_const _)
      ((memLp_id_gaussianReal 1).integrable le_rfl)]
    simp [integral_id_gaussianReal]
  · simp [resp]

/-- The experiment: countably many independent copies of the population. -/
noncomputable abbrev expLaw : Measure (ℕ ⊕ ℕ → ℝ) := Measure.infinitePi fun _ ↦ popLaw

/-- Treated draws. -/
noncomputable abbrev treatDraws : ℕ → (ℕ ⊕ ℕ → ℝ) → ℝ × (Fin 2 → ℝ) :=
  twoArmDraws id resp Sum.inl

/-- Control draws. -/
noncomputable abbrev ctrlDraws : ℕ → (ℕ ⊕ ℕ → ℝ) → ℝ × (Fin 2 → ℝ) :=
  twoArmDraws id resp Sum.inr

lemma isTwoArmSample_exp : IsTwoArmSample expLaw popLaw id resp resp treatDraws ctrlDraws :=
  isTwoArmSample_infinitePi measurable_id measurable_resp measurable_resp

/-- **Witness for Lemma 2**: the difference of the covariate means of the two arms has
asymptotic variance `1 + 1`. -/
theorem lemma_2_witness : HasAsymptoticVariance expLaw
    (fun n ω ↦ 1 * sampleMean (fun k ω ↦ (treatDraws k ω).1) ⌈(n : ℝ) * 1⌉₊ ω +
      (-1) * sampleMean (fun k ω ↦ (ctrlDraws k ω).1) ⌈(n : ℝ) * 1⌉₊ ω)
    (1 ^ 2 * 1 + (-1) ^ 2 * 1) := by
  have hS := isTwoArmSample_exp
  have hT : ∀ k, IdentDistrib (fun ω ↦ (treatDraws k ω).1) id expLaw popLaw := fun k ↦
    (hS.identDistrib_treat k).comp measurable_fst
  have hC : ∀ k, IdentDistrib (fun ω ↦ (ctrlDraws k ω).1) id expLaw popLaw := fun k ↦
    (hS.identDistrib_ctrl k).comp measurable_fst
  have hA := hasAsymptoticVariance_sampleMean_ceil (fun k ω ↦ (treatDraws k ω).1)
    ((hT 0).symm.memLp_snd (memLp_id_gaussianReal 2))
    (hS.iIndepFun_treat.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst)
    (fun k ↦ (hT k).trans (hT 0).symm) one_pos
  have hB := hasAsymptoticVariance_sampleMean_ceil (fun k ω ↦ (ctrlDraws k ω).1)
    ((hC 0).symm.memLp_snd (memLp_id_gaussianReal 2))
    (hS.iIndepFun_ctrl.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst)
    (fun k ↦ (hC k).trans (hC 0).symm) one_pos
  rw [(hT 0).variance_eq, variance_id_gaussianReal] at hA
  rw [(hC 0).variance_eq, variance_id_gaussianReal] at hB
  simp only [NNReal.coe_one, div_one] at hA hB
  exact hA.add_of_indepFun hB
    (fun n ↦ hS.indepFun_sampleMean measurable_fst measurable_fst _ _) 1 (-1)

/-! ### The additive difference in means -/

/-- The difference in means of the first response, `f(a, b) = a₀ - b₀`. -/
def fAdd (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ := z.1 0 - z.2 0

/-- Its derivative. -/
noncomputable def lfAdd : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _) -
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)

lemma hasFDerivAt_fAdd (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : HasFDerivAt fAdd lfAdd z := by
  have : fAdd = lfAdd := by funext z; simp [fAdd, lfAdd]
  rw [this]
  exact lfAdd.hasFDerivAt

lemma measurable_fAdd : Measurable fAdd := by unfold fAdd; fun_prop

/-- `E[v_a Y(1) | X] = 1 + X` for the additive `f`. -/
def phiAdd₁ (x : ℝ) : ℝ := 1 + x

/-- `E[v_b Y(0) | X] = -(1 + X)` for the additive `f`. -/
def phiAdd₀ (x : ℝ) : ℝ := -(1 + x)

/-- With `m = σ(X) = σ(id)`, the conditional expectation of a function of `X` is itself. -/
lemma condExp_comap_id {u : ℝ → ℝ} (hu : Measurable u) (hi : Integrable u popLaw) :
    popLaw[u | (borel ℝ).comap id] = u := by
  rw [MeasurableSpace.comap_id]
  exact condExp_of_stronglyMeasurable le_rfl hu.stronglyMeasurable hi

lemma integrable_one_add : Integrable (fun s : ℝ ↦ 1 + s) popLaw :=
  (integrable_const _).add ((memLp_id_gaussianReal 1).integrable le_rfl)

lemma phiAdd₁_spec : (fun s ↦ phiAdd₁ (id s)) =ᵐ[popLaw]
    popLaw[fun s ↦ lfAdd.comp (ContinuousLinearMap.inl ℝ _ _) (resp s) | (borel ℝ).comap id] := by
  have : (fun s ↦ lfAdd.comp (ContinuousLinearMap.inl ℝ _ _) (resp s)) = fun s ↦ 1 + s := by
    funext s; simp [lfAdd, resp]
  rw [this, condExp_comap_id (by fun_prop) integrable_one_add]
  rfl

lemma phiAdd₀_spec : (fun s ↦ phiAdd₀ (id s)) =ᵐ[popLaw]
    popLaw[fun s ↦ lfAdd.comp (ContinuousLinearMap.inr ℝ _ _) (resp s) | (borel ℝ).comap id] := by
  have : (fun s ↦ lfAdd.comp (ContinuousLinearMap.inr ℝ _ _) (resp s)) = fun s ↦ -(1 + s) := by
    funext s; simp [lfAdd, resp]
  rw [this, condExp_comap_id (u := fun s ↦ -(1 + s)) (by fun_prop) integrable_one_add.neg]
  rfl

lemma optimalScalarAdjustment_add (x : ℝ) :
    optimalScalarAdjustment 1 1 phiAdd₁ phiAdd₀ x = 1 + x := by
  simp only [optimalScalarAdjustment, phiAdd₁, phiAdd₀]
  ring

lemma memLp_optimalAdd : MemLp (fun s ↦ optimalScalarAdjustment 1 1 phiAdd₁ phiAdd₀ (id s)) 2
    popLaw := by
  simp only [optimalScalarAdjustment_add, id]
  exact (memLp_const 1).add (memLp_id_gaussianReal 2)

lemma measurable_optimalAdd : Measurable (optimalScalarAdjustment 1 1 phiAdd₁ phiAdd₀) := by
  unfold optimalScalarAdjustment phiAdd₁ phiAdd₀; fun_prop

/-- **Witness for Theorem 3**: the unadjusted (`g = 0`) difference in means of the first
response has asymptotic variance `Var(Y(1)) + Var(Y(0))`. -/
theorem theorem_3_witness : HasAsymptoticVariance expLaw
    (adjustedEstimator (additiveAdjustment fAdd) (fun _ _ ↦ 0) 1 1 treatDraws ctrlDraws)
    (adjustedVariance popLaw 1 1 (lfAdd.comp (ContinuousLinearMap.inl ℝ _ _))
      (lfAdd.comp (ContinuousLinearMap.inr ℝ _ _)) resp resp
      (fun s ↦ partialD (additiveAdjustmentDeriv lfAdd) ((fun _ _ ↦ (0 : ℝ)) s))) :=
  hasAsymptoticVariance_adjustedEstimator isTwoArmSample_exp memLp_resp memLp_resp
    (isAdjustment_additive measurable_fAdd (hasFDerivAt_fAdd _) (F := fun _ ↦ 0)
      measurable_const (memLp_const 0)) (hasFDerivAt_fAdd _) one_pos one_pos

/-- **Witness for Theorem 4**: `exp` of the unadjusted difference in means. -/
theorem theorem_4_witness : HasAsymptoticVariance expLaw
    (fun n ω ↦ Real.exp
      (adjustedEstimator (additiveAdjustment fAdd) (fun _ _ ↦ 0) 1 1 treatDraws ctrlDraws n ω))
    (Real.exp (fAdd (popLaw[resp], popLaw[resp])) ^ 2 * asymptoticVariance expLaw
      (adjustedEstimator (additiveAdjustment fAdd) (fun _ _ ↦ 0) 1 1 treatDraws ctrlDraws)) :=
  hasAsymptoticVariance_comp_adjustedEstimator isTwoArmSample_exp memLp_resp memLp_resp
    (isAdjustment_additive measurable_fAdd (hasFDerivAt_fAdd _) (F := fun _ ↦ 0)
      measurable_const (memLp_const 0)) (hasFDerivAt_fAdd _) one_pos one_pos
    Real.measurable_exp (Real.hasDerivAt_exp _)

/-- **Counterexample to the penalty of Theorem 3**: with `λ₁ = λ₀ = 1`, the additive `h`, the
optimal scalar `g* = F* = 1 + X`, and the suboptimal `g = 0`, the asymptotic variance rises by
`2`, while the printed penalty `Var(v_g (g(X) - g*(X)))` is `1`. The increase is
`(1/λ₁ + 1/λ₀) Var(v_g (g - g*))`. -/
theorem penalty_counterexample :
    asymptoticVariance expLaw
        (adjustedEstimator (additiveAdjustment fAdd) (fun _ _ ↦ 0) 1 1 treatDraws ctrlDraws) -
      asymptoticVariance expLaw (adjustedEstimator (additiveAdjustment fAdd)
        (fun x _ ↦ optimalScalarAdjustment 1 1 phiAdd₁ phiAdd₀ x) 1 1 treatDraws ctrlDraws) = 2 ∧
    Var[fun s ↦ (0 : ℝ) - optimalScalarAdjustment 1 1 phiAdd₁ phiAdd₀ (id s); popLaw] = 1 := by
  have hvar : Var[fun s ↦ (0 : ℝ) - optimalScalarAdjustment 1 1 phiAdd₁ phiAdd₀ (id s);
      popLaw] = 1 := by
    have : (fun s ↦ (0 : ℝ) - optimalScalarAdjustment 1 1 phiAdd₁ phiAdd₀ (id s)) =
        fun s ↦ -1 + (-1) * id s := by
      funext s; rw [optimalScalarAdjustment_add]; simp only [id]; ring
    rw [this, variance_const_add (by fun_prop), variance_const_mul, variance_id_gaussianReal]
    norm_num
  refine ⟨?_, hvar⟩
  have hadj₀ := isAdjustment_additive (μ₀ := popLaw) (X := id) (Y₁ := resp) (Y₀ := resp)
    measurable_fAdd (hasFDerivAt_fAdd _) (F := fun _ ↦ 0) measurable_const (memLp_const 0)
  rw [asymptoticVariance_adjustedEstimator_eq_add isTwoArmSample_exp measurable_id memLp_resp
      memLp_resp hadj₀ (hasFDerivAt_fAdd _) one_pos one_pos phiAdd₁_spec phiAdd₀_spec,
    (hasAsymptoticVariance_additive_optimal isTwoArmSample_exp memLp_resp memLp_resp
      measurable_fAdd (hasFDerivAt_fAdd _) one_pos one_pos (by unfold phiAdd₁; fun_prop)
      (by unfold phiAdd₀; fun_prop) phiAdd₁_spec phiAdd₀_spec).asymptoticVariance_eq]
  have hD : partialD (additiveAdjustmentDeriv lfAdd) (fun (_ : Fin 1) ↦ (0 : ℝ)) = 0 := by
    simp [additiveAdjustmentDeriv, partialD, ← Prod.zero_eq_mk]
  rw [hD, hvar]
  norm_num

/-! ### The failure case of Section 5.4 -/

/-- The log ratio of two ratio metrics, `f(a, b) = (log a₀ - log a₁) - (log b₀ - log b₁)`. -/
noncomputable def fLog (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  Real.log (z.1 0) - Real.log (z.1 1) - (Real.log (z.2 0) - Real.log (z.2 1))

/-- The paper's failure-case adjustment,
`h(a, b, c, d) = (log a₀ - log a₁ - log c₀) - (log b₀ - log b₁ - log d₀)`. -/
noncomputable def hLog (z : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)) : ℝ :=
  Real.log (z.1 0) - Real.log (z.1 1) - Real.log (z.2.2.1 0) -
    (Real.log (z.2.1 0) - Real.log (z.2.1 1) - Real.log (z.2.2.2 0))

/-- The derivative of `fLog` at `((1, 1), (1, 1))`. -/
noncomputable def lfLog : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ _ _) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ _ _) -
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
        (ContinuousLinearMap.snd ℝ _ _) -
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
        (ContinuousLinearMap.snd ℝ _ _))

lemma hasFDerivAt_log_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : E →L[ℝ] ℝ)
    {x : E} (hx : ℓ x = 1) : HasFDerivAt (fun z ↦ Real.log (ℓ z)) ℓ x := by
  have h := (Real.hasDerivAt_log (by rw [hx]; exact one_ne_zero)).comp_hasFDerivAt x
    ℓ.hasFDerivAt
  rw [hx, inv_one, one_smul] at h
  exact h

lemma hasFDerivAt_fLog : HasFDerivAt fLog lfLog ((fun _ ↦ 1), (fun _ ↦ 1)) := by
  have h := ((hasFDerivAt_log_clm ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 ↦ ℝ) 0).comp (ContinuousLinearMap.fst ℝ _ (Fin 2 → ℝ)))
      (x := ((fun _ ↦ 1), (fun _ ↦ 1))) (by simp)).sub
    (hasFDerivAt_log_clm ((ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.fst ℝ _ _))
      (by simp))).sub
    ((hasFDerivAt_log_clm ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _))
      (by simp)).sub
    (hasFDerivAt_log_clm ((ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _))
      (by simp)))
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
  · ext z <;> simp [lfLog]
  · simp [fLog]

lemma measurable_fLog : Measurable fLog := by unfold fLog; fun_prop

/-- The failure-case covariate map, `g(x) = x + 1`, which is `F* + 1`. -/
def gFail (x : ℝ) : Fin 1 → ℝ := fun _ ↦ x + 1

lemma memLp_gFail : MemLp (fun s ↦ gFail (id s)) 2 popLaw :=
  (ContinuousLinearMap.pi (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)).comp_memLp'
    ((memLp_id_gaussianReal 2).add (memLp_const 1))

lemma integral_gFail : popLaw[fun s ↦ gFail (id s)] = fun _ ↦ 1 := by
  have hint : ∀ i, Integrable (fun s ↦ gFail (id s) i) popLaw := fun i ↦
    ((memLp_id_gaussianReal 1).add (memLp_const 1)).integrable le_rfl
  funext i
  rw [eval_integral hint]
  simp only [gFail, id]
  rw [integral_add (f := fun x ↦ x) (g := fun _ ↦ (1 : ℝ))
    ((memLp_id_gaussianReal 1).integrable le_rfl) (integrable_const _)]
  simp [integral_id_gaussianReal]

lemma adjustedCentre_fail :
    adjustedCentre popLaw id resp resp gFail = ((fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1),
      (fun _ ↦ 1)) := by
  have h : popLaw[fun s ↦ gFail s] = fun _ ↦ 1 := integral_gFail
  simp only [adjustedCentre, integral_resp, id_eq, h]

/-- The failure-case `h` has the derivative of the additive adjustment at the centre. -/
lemma isAdjustment_fail : IsAdjustment popLaw id resp resp fLog hLog gFail
    (additiveAdjustmentDeriv lfLog) where
  measurable_g := Measurable.of_eval fun _ ↦ by unfold gFail; fun_prop
  memLp_g := memLp_gFail
  measurable_h := by unfold hLog; fun_prop
  hasFDerivAt := by
    rw [adjustedCentre_fail]
    have ha0 := hasFDerivAt_log_clm ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 ↦ ℝ) 0).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ)
        ((Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ))))
      (x := ((fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1))) (by simp)
    have ha1 := hasFDerivAt_log_clm ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 ↦ ℝ) 1).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ)
        ((Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ))))
      (x := ((fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1))) (by simp)
    have hb0 := hasFDerivAt_log_clm ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 ↦ ℝ) 0).comp ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ)
        ((Fin 1 → ℝ) × (Fin 1 → ℝ))).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _)))
      (x := ((fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1))) (by simp)
    have hb1 := hasFDerivAt_log_clm ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 ↦ ℝ) 1).comp ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ)
        ((Fin 1 → ℝ) × (Fin 1 → ℝ))).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _)))
      (x := ((fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1))) (by simp)
    have hc0 := hasFDerivAt_log_clm ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 1 ↦ ℝ) 0).comp ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _).comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))))
      (x := ((fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1))) (by simp)
    have hd0 := hasFDerivAt_log_clm ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 1 ↦ ℝ) 0).comp ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _).comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))))
      (x := ((fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1))) (by simp)
    have h := ((ha0.sub ha1).sub hc0).sub ((hb0.sub hb1).sub hd0)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    · ext z <;> simp [additiveAdjustmentDeriv, lfLog]
    · simp [hLog]
  cancel a b c := by simp only [hLog, fLog]; ring

/-- `E[v_a Y(1) | X] = X` for the log-ratio `f`. -/
def phiLog₁ (x : ℝ) : ℝ := x

/-- `E[v_b Y(0) | X] = -X` for the log-ratio `f`. -/
def phiLog₀ (x : ℝ) : ℝ := -x

lemma phiLog₁_spec : (fun s ↦ phiLog₁ (id s)) =ᵐ[popLaw]
    popLaw[fun s ↦ lfLog.comp (ContinuousLinearMap.inl ℝ _ _) (resp s) | (borel ℝ).comap id] := by
  have : (fun s ↦ lfLog.comp (ContinuousLinearMap.inl ℝ _ _) (resp s)) = fun s ↦ s := by
    funext s; simp [lfLog, resp]
  rw [this, condExp_comap_id (u := fun s ↦ s) measurable_id
    ((memLp_id_gaussianReal 1).integrable le_rfl)]
  rfl

lemma phiLog₀_spec : (fun s ↦ phiLog₀ (id s)) =ᵐ[popLaw]
    popLaw[fun s ↦ lfLog.comp (ContinuousLinearMap.inr ℝ _ _) (resp s) | (borel ℝ).comap id] := by
  have : (fun s ↦ lfLog.comp (ContinuousLinearMap.inr ℝ _ _) (resp s)) = fun s ↦ -s := by
    funext s; simp [lfLog, resp]
  rw [this, condExp_comap_id (u := fun s ↦ -s) measurable_neg
    ((memLp_id_gaussianReal 1).integrable le_rfl).neg]
  rfl

/-- **Counterexample to constraint (16) of Section 4.1**: for the paper's own failure case of
Section 5.4 (log ratios, with `h` adjusting by `log Ḡ₁ - log Ḡ₀`), the scalar `g(x) = x + 1`
gives an estimator whose asymptotic variance exists (first conjunct) and is minimal over every
admissible adjustment of `f`, yet it violates (16): `v_g μ_g = 1`, while
`(1 - γ) v_a μ₁ - γ v_b μ₀ = 0`. The optimality condition holds only up to an additive constant,
`v_g g = F* + 1`, and (16), its expectation, is not necessary. -/
theorem constraint_16_counterexample :
    HasAsymptoticVariance expLaw (adjustedEstimator hLog gFail 1 1 treatDraws ctrlDraws)
      (adjustedVariance popLaw 1 1 (lfLog.comp (ContinuousLinearMap.inl ℝ _ _))
        (lfLog.comp (ContinuousLinearMap.inr ℝ _ _)) resp resp
        (fun s ↦ partialD (additiveAdjustmentDeriv lfLog) (gFail s))) ∧
    (∀ (q' : ℕ) (h' : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin q' → ℝ) × (Fin q' → ℝ) → ℝ)
        (g' : ℝ → Fin q' → ℝ)
        (L' : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin q' → ℝ) × (Fin q' → ℝ) →L[ℝ] ℝ),
        IsAdjustment popLaw id resp resp fLog h' g' L' →
        asymptoticVariance expLaw (adjustedEstimator hLog gFail 1 1 treatDraws ctrlDraws) ≤
          asymptoticVariance expLaw (adjustedEstimator h' g' 1 1 treatDraws ctrlDraws)) ∧
    partialD (additiveAdjustmentDeriv lfLog) (popLaw[fun s ↦ gFail (id s)]) = 1 ∧
    (1 - 1 / (1 + 1)) * lfLog.comp (ContinuousLinearMap.inl ℝ _ _) (popLaw[resp]) -
      1 / (1 + 1) * lfLog.comp (ContinuousLinearMap.inr ℝ _ _) (popLaw[resp]) = 0 := by
  have hf : HasFDerivAt fLog lfLog (popLaw[resp], popLaw[resp]) := by
    rw [integral_resp]; exact hasFDerivAt_fLog
  refine ⟨hasAsymptoticVariance_adjustedEstimator isTwoArmSample_exp memLp_resp memLp_resp
    isAdjustment_fail hf one_pos one_pos, fun q' h' g' L' hadj' ↦ ?_, ?_, ?_⟩
  · have hmin := (asymptoticVariance_adjustedEstimator_eq_min_iff isTwoArmSample_exp
      measurable_id memLp_resp memLp_resp isAdjustment_fail hf one_pos one_pos phiLog₁_spec
      phiLog₀_spec).mpr ⟨1, Filter.Eventually.of_forall fun s ↦ by
        simp [additiveAdjustmentDeriv, partialD, gFail, optimalScalarAdjustment, phiLog₁,
          phiLog₀, ← Prod.zero_eq_mk]
        ring⟩
    rw [hmin]
    exact asymptoticVariance_adjustedEstimator_ge isTwoArmSample_exp measurable_id memLp_resp
      memLp_resp hadj' hf one_pos one_pos phiLog₁_spec phiLog₀_spec
  · rw [integral_gFail]
    simp [additiveAdjustmentDeriv, partialD, ← Prod.zero_eq_mk]
  · rw [integral_resp]
    simp [lfLog]

end NajmiKeselman
end ExperimentLib
