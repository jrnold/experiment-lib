module

public import ExperimentLib.Papers.MorganRubin.Asymptotic
public import ExperimentLib.Papers.MorganRubin.Calipers
public import ExperimentLib.Papers.MorganRubin.Population
public import ExperimentLib.Papers.MorganRubin.Several
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Morgan and Rubin (2012): models of the hypotheses

Population `n` has `4 (n + 1)` units, one block of `n + 1` for each of the four pairs of signs, and
the two covariates are the signs. Half of the units are treated.

## Main results

* `signSequence`: the sequence satisfies `CovariateSequence`.
* `coin_accepted`, `coin_waiting`, `coin_final`: the results on the procedure for two units, one
  of them treated by the toss of a coin.
* `ellipsoidal_model`, `ellipsoidal_results`: the setting and the results of Section 4 with the
  Mahalanobis criterion.
* `normal_final`: `cov_final` for standard normal draws.
* `exists_normalModel`, `normal_reduction`: the setting of Theorem 3.2 and the theorem applied to
  it.
* `sign_cov`, `sign_reduction`: `tendsto_cov` and `tendsto_reduction` for this sequence.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Topology RealInnerProductSpace

namespace ExperimentLib.MorganRubin

/-- `1` or `-1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The two sign covariates. -/
def signX (n : ℕ) : Fin 2 → Fin (n + 1) × Bool × Bool → ℝ :=
  ![fun i ↦ sgn i.2.1, fun i ↦ sgn i.2.2]

lemma mean_signX (n : ℕ) (k : Fin 2) : fpMean (signX n k) = 0 := by
  rw [fpMean_def]
  fin_cases k <;> simp [-Finset.sum_boole, signX, sgn, Fintype.sum_prod_type]

lemma covX_signX (n : ℕ) :
    covX (signX n) = ((4 * ((n : ℝ) + 1)) / (4 * ((n : ℝ) + 1) - 1)) • (1 : Matrix _ _ ℝ) := by
  ext j k
  rw [covX_apply, fpCov_def, mean_signX, mean_signX, Matrix.smul_apply]
  fin_cases j <;> fin_cases k <;>
    simp [-Finset.sum_boole, signX, sgn, Fintype.sum_prod_type] <;> ring_nf

lemma signSequence :
    CovariateSequence (fun n ↦ 2 * (n + 1)) signX (1 : Matrix (Fin 2) (Fin 2) ℝ) where
  pos n := by positivity
  lt n := by simp; omega
  treated := by
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_id
    rw [id]
    omega
  control := by
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_id
    simp only [id, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  cov := by
    simp only [covX_signX]
    have h : Tendsto (fun n : ℕ ↦ (4 * ((n : ℝ) + 1)) / (4 * ((n : ℝ) + 1) - 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 + (1 / 3 : ℝ) * (1 / ((4 / 3 : ℝ) * n + 1))) atTop
          (𝓝 (1 + 1 / 3 * 0)) := by
        refine (Tendsto.const_mul _ ?_).const_add _
        refine tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ ?_)
        exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
      simp only [mul_zero, add_zero] at h1
      refine h1.congr fun n ↦ ?_
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      have h2 : (4 * ((n : ℝ) + 1) - 1) ≠ 0 := by linarith
      field_simp
      ring
    simpa using h.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
  posDef := PosDef.one
  lindeberg k := by
    have h1 : ∀ n, fpMaxSq (fun i ↦ signX n k i - fpMean (signX n k)) ≤ 1 := fun n ↦ by
      rw [fpMaxSq_le_iff zero_le_one]
      rintro ⟨i, b, c⟩
      rw [mean_signX, sub_zero]
      fin_cases k
      · cases b <;> simp [signX, sgn]
      · cases c <;> simp [signX, sgn]
    refine squeeze_zero (fun n ↦ div_nonneg (fpMaxSq_nonneg _) (Nat.cast_nonneg _))
      (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    refine div_le_div₀ zero_le_one (h1 n) (by positivity) ?_
    have : n + 1 ≤ min (2 * (n + 1)) (Fintype.card (Fin (n + 1) × Bool × Bool) - 2 * (n + 1)) := by
      simp; omega
    exact_mod_cast this

/-- `tendsto_cov` for the sign covariates: its hypotheses can all hold. -/
theorem sign_cov (u v : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n ↦ effSize (Fin (n + 1) × Bool × Bool) (2 * (n + 1)) *
        cov[fun w ↦ ⟪u, diffX (signX n) w⟫, fun w ↦ ⟪v, diffX (signX n) w⟫;
          (creSubsetMeasure (Fin (n + 1) × Bool × Bool) (2 * (n + 1)))[|
            {w | distance (2 * (n + 1)) (signX n) w ≤ 1}]]) atTop
      (𝓝 (varFactor 2 1 * (u ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v))) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using (tendsto_cov signSequence one_pos u v).2

/-- `tendsto_reduction` for the sign covariates: its hypotheses can all hold. -/
theorem sign_reduction {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    Tendsto (fun n ↦ 100 * (Var[fun w ↦ ⟪u, diffX (signX n) w⟫;
          creSubsetMeasure (Fin (n + 1) × Bool × Bool) (2 * (n + 1))] -
        Var[fun w ↦ ⟪u, diffX (signX n) w⟫;
          (creSubsetMeasure (Fin (n + 1) × Bool × Bool) (2 * (n + 1)))[|
            {w | distance (2 * (n + 1)) (signX n) w ≤ 1}]]) /
        Var[fun w ↦ ⟪u, diffX (signX n) w⟫;
          creSubsetMeasure (Fin (n + 1) × Bool × Bool) (2 * (n + 1))]) atTop
      (𝓝 (100 * (1 - varFactor 2 1))) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using tendsto_reduction signSequence one_pos hu

/-- The set of covariates for which an assignment is acceptable is measurable. -/
lemma measurableSet_criterion {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (a : ℝ)
    (w : ι → Bool) : MeasurableSet {x : ι → EuclideanSpace ℝ κ |
      mahalanobisForm (covX fun j i ↦ x i j) (diffX (fun j i ↦ x i j) w) ≤ a} := by
  have h1 : Measurable fun x : ι → EuclideanSpace ℝ κ ↦ diffX (fun j i ↦ x i j) w := by
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun k ↦ ?_)
    simp only [effectHat, armMean_def]
    fun_prop
  have h2 : Measurable fun x : ι → EuclideanSpace ℝ κ ↦
      fun j k : κ ↦ fpCov (fun i ↦ x i j) fun i ↦ x i k := by
    refine Measurable.of_eval fun j ↦ Measurable.of_eval fun k ↦ ?_
    simp only [fpCov_def, fpMean_def]
    fun_prop
  have h := measurable_mahalanobis.comp (h1.prodMk h2)
  simp only [Function.comp_def] at h
  exact h measurableSet_Iic

/-- The law of four independent standard normal rows with two covariates. -/
noncomputable abbrev rowLaw : Measure (Fin 4 → Plane) := Measure.pi fun _ ↦ stdGaussian Plane

/-- Units 1 and 2 are treated. -/
def rowAssign : Fin 4 → Bool := ![true, true, false, false]

/-- The Mahalanobis criterion for the four rows. -/
def rowCriterion (a : ℝ) (x : Fin 4 → Plane) (w : Fin 4 → Bool) : Prop :=
  mahalanobisForm (covX fun j i ↦ x i j) (diffX (fun j i ↦ x i j) w) ≤ a

/-- The setting of Section 4 with the Mahalanobis criterion: four standard normal rows, two of the
units treated. -/
theorem ellipsoidal_model (a : ℝ) : Ellipsoidal rowLaw (id : (Fin 4 → Plane) → _)
    (fun _ ↦ rowAssign) (rowCriterion a) 0 (LinearEquiv.refl ℝ Plane) id where
  measurable_rows := measurable_id
  measurable_assignment := measurable_const
  indep := indepFun_const_right _ _
  rotation := rotationInvariant_pi (fun _ ↦ isSphericallySymmetric_stdGaussian (E := Plane))
    measurable_id Measure.map_id
  moments i := (IsGaussian.memLp_two_id (μ := stdGaussian Plane)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin 4 ↦ stdGaussian Plane) i)
  arms := .of_forall fun _ b ↦ by
    cases b
    · exact ⟨2, mem_armSet.2 rfl⟩
    · exact ⟨0, mem_armSet.2 rfl⟩
  rows ω i := by simp
  invariant := mahalanobis_affineInvariant a
  measurable_criterion := measurableSet_criterion a

/-- For some threshold the acceptance probability is positive. -/
lemma exists_accept : ∃ a : ℝ, rowLaw {x | rowCriterion a (id x) rowAssign} ≠ 0 := by
  by_contra! h
  have h1 : (⋃ n : ℕ, {x : Fin 4 → Plane | rowCriterion n (id x) rowAssign}) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 <| by
      obtain ⟨n, hn⟩ := exists_nat_ge
        (mahalanobisForm (covX fun j i ↦ x i j) (diffX (fun j i ↦ x i j) rowAssign))
      exact ⟨n, hn⟩
  have h2 := measure_iUnion_null fun n : ℕ ↦ h n
  rw [h1, measure_univ] at h2
  exact one_ne_zero h2

/-- The first coordinate of the difference in means has no atoms. -/
lemma null_level (c : ℝ) : rowLaw {x | ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
    meanDiff x rowAssign⟫ = c} = 0 := by
  let v : Fin 4 → ℝ := ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)]
  let L : StrongDual ℝ Plane := EuclideanSpace.proj 0
  have hform : (fun x : Fin 4 → Plane ↦ ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      meanDiff x rowAssign⟫) = ∑ i, fun x : Fin 4 → Plane ↦ (v i • L) (x i) := by
    funext x
    have ht : armSet rowAssign true = {0, 1} := by rw [armSet_def]; decide
    have hf : armSet rowAssign false = {2, 3} := by rw [armSet_def]; decide
    rw [Finset.sum_apply, inner_single, meanDiff_eq_diffX, diffX_apply, effectHat, armMean_def,
      armMean_def, ht, hf]
    simp [Fin.sum_univ_four, v, L]
    ring
  have hg : HasGaussianLaw (fun x : Fin 4 → Plane ↦ ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      meanDiff x rowAssign⟫) rowLaw := by
    rw [hform]
    have h1 : iIndepFun (fun (i : Fin 4) (x : Fin 4 → Plane) ↦ (v i • L) (x i)) rowLaw :=
      iIndepFun_pi (X := fun i ↦ (v i • L : Plane → ℝ)) fun i ↦
        (v i • L).continuous.measurable.aemeasurable
    have h2 : ∀ i, HasGaussianLaw (fun x : Fin 4 → Plane ↦ (v i • L) (x i)) rowLaw := fun i ↦ by
      have h3 : HasLaw (fun x : Fin 4 → Plane ↦ x i) (stdGaussian Plane) rowLaw :=
        ⟨(measurable_pi_apply i).aemeasurable,
          (measurePreserving_eval (fun _ : Fin 4 ↦ stdGaussian Plane) i).map_eq⟩
      exact h3.hasGaussianLaw.map_fun (v i • L)
    exact (h1.hasGaussianLaw h2).sum
  have hL : 0 < Var[L; stdGaussian Plane] := by
    rw [variance_dual_stdGaussian]
    have : L ≠ 0 := fun h ↦ by
      have h1 := congrArg (fun f : StrongDual ℝ Plane ↦ f (EuclideanSpace.single 0 1)) h
      simp [L] at h1
    positivity
  have hvar : 0 < Var[fun x : Fin 4 → Plane ↦ ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      meanDiff x rowAssign⟫; rowLaw] := by
    rw [hform, variance_sum_pi fun i ↦ IsGaussian.memLp_dual _ (v i • L) 2 (by simp)]
    have h3 : ∀ i, Var[(v i • L : StrongDual ℝ Plane); stdGaussian Plane] =
        v i ^ 2 * Var[L; stdGaussian Plane] := fun i ↦ variance_smul (v i) _ _
    simp only [h3, Fin.sum_univ_four, v]
    simp
    linarith
  have hmap := hg.map_eq_gaussianReal
  have hm : AEMeasurable (fun x : Fin 4 → Plane ↦ ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      meanDiff x rowAssign⟫) rowLaw := hg.aemeasurable
  have := nullSingletonClass_gaussianReal (μ := ∫ x : Fin 4 → Plane,
    ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), meanDiff x rowAssign⟫ ∂rowLaw)
    (Real.toNNReal_pos.2 hvar).ne'
  have h5 := Measure.map_apply_of_aemeasurable hm (measurableSet_singleton c)
  rw [hmap, measure_singleton] at h5
  exact h5.symm

/-- **Section 4**: for the four normal rows there is a threshold with a positive acceptance
probability, and the conclusions of Theorem 4.1 and Corollaries 4.2 to 4.4 hold for it. -/
theorem ellipsoidal_results : ∃ a : ℝ, rowLaw {x | rowCriterion a (id x) rowAssign} ≠ 0 ∧
    (∀ u : Plane, ∫ x, ⟪u, meanDiff (id x) rowAssign⟫
      ∂rowLaw[|{x | rowCriterion a (id x) rowAssign}] = 0) ∧
    (∃ r ≥ 0, ∀ u v : Plane,
      cov[fun x ↦ ⟪u, meanDiff (id x) rowAssign⟫, fun x ↦ ⟪v, meanDiff (id x) rowAssign⟫;
          rowLaw[|{x | rowCriterion a (id x) rowAssign}]] =
        r * cov[fun x ↦ ⟪u, meanDiff (id x) rowAssign⟫, fun x ↦ ⟪v, meanDiff (id x) rowAssign⟫;
          rowLaw]) ∧
    (∀ v : Plane, corr rowLaw[|{x | rowCriterion a (id x) rowAssign}]
        (fun x ↦ ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), meanDiff (id x) rowAssign⟫)
        (fun x ↦ ⟪v, meanDiff (id x) rowAssign⟫) =
      corr rowLaw
        (fun x ↦ ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), meanDiff (id x) rowAssign⟫)
        fun x ↦ ⟪v, meanDiff (id x) rowAssign⟫) ∧
    ∃ s : ℝ, ∀ u : Plane, 0 < Var[fun x ↦ ⟪u, meanDiff (id x) rowAssign⟫; rowLaw] →
      100 * (Var[fun x ↦ ⟪u, meanDiff (id x) rowAssign⟫; rowLaw] -
        Var[fun x ↦ ⟪u, meanDiff (id x) rowAssign⟫;
          rowLaw[|{x | rowCriterion a (id x) rowAssign}]]) /
          Var[fun x ↦ ⟪u, meanDiff (id x) rowAssign⟫; rowLaw] = s := by
  obtain ⟨a, ha⟩ := exists_accept
  have h := ellipsoidal_model a
  refine ⟨a, ha, mean_affine h, cov_affine h ha, fun v ↦ corr_affine h ha ?_, percent_affine h ha⟩
  have hprob := cond_isProbabilityMeasure ha
  have hL : MemLp (fun x : Fin 4 → Plane ↦ ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      meanDiff (id x) rowAssign⟫) 2 rowLaw :=
    h.memLp_meanDiff.const_inner _
  have hLc := memLp_cond hL ha
  refine lt_of_le_of_ne (variance_nonneg _ _) fun h0 ↦ ?_
  have h1 := (ae_eq_integral_of_variance_eq_zero hLc h0.symm)
  have h2 : rowLaw[|{x | rowCriterion a (id x) rowAssign}]
      {x | ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), meanDiff (id x) rowAssign⟫ =
        ∫ x, ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), meanDiff (id x) rowAssign⟫
          ∂rowLaw[|{x | rowCriterion a (id x) rowAssign}]} = 0 :=
    cond_absolutelyContinuous (null_level _)
  have h3 := measure_mono_null (s := Set.univ) (fun x _ ↦ ?_) (measure_union_null h2 (ae_iff.1 h1))
  · exact one_ne_zero (measure_univ.symm.trans h3)
  · exact (em _).imp id id

/-- `cov_final` for independent standard normal draws and the threshold 1 at every step: the
procedure stops with probability one. -/
theorem normal_final (i j : Fin 2) :
    ∃ (P : Measure (ℕ → Plane)) (X : ℕ → (ℕ → Plane) → Plane),
      cov[fun x ↦ finalDraw (fun _ d ↦ mahalanobisForm (1 : Matrix (Fin 2) (Fin 2) ℝ) d ≤ 1) X x i,
          fun x ↦ finalDraw (fun _ d ↦ mahalanobisForm (1 : Matrix (Fin 2) (Fin 2) ℝ) d ≤ 1) X x j;
          P] =
        (∑' s, P.real {x | StopsAt
          (fun _ d ↦ mahalanobisForm (1 : Matrix (Fin 2) (Fin 2) ℝ) d ≤ 1) X s x} *
          varFactor (Fintype.card (Fin 2)) 1) * cov[fun x ↦ X 0 x i, fun x ↦ X 0 x j; P] := by
  let μ : Measure Plane := multivariateGaussian 0 1
  have hX : ∀ s, Measurable fun x : ℕ → Plane ↦ x s := fun s ↦ measurable_pi_apply s
  have hlaw : ∀ s, (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun x ↦ x s) = μ := fun s ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) s).map_eq
  have hind : iIndepFun (fun (s : ℕ) (x : ℕ → Plane) ↦ x s) (Measure.infinitePi fun _ ↦ μ) :=
    iIndepFun_infinitePi (X := fun _ d ↦ d) fun _ ↦ measurable_id
  have hacc : μ {d | mahalanobisForm (1 : Matrix (Fin 2) (Fin 2) ℝ) d ≤ 1} ≠ 0 :=
    accept_ne_zero (X := id) ⟨aemeasurable_id, Measure.map_id⟩ PosDef.one one_pos
  exact ⟨_, _, (cov_final PosDef.one hX hlaw hind (a := fun _ ↦ 1) (fun _ ↦ one_pos)
    (stops_ae hX hlaw hind (measurableSet_matrixQuadForm_le _ _) hacc) i j).2⟩

section Coin

open Causalean.Experimentation.DesignBased ExperimentLib.Statistics.DesignBased

/-- Independent tosses of a fair coin. -/
noncomputable def coins : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ (uniformDesign Bool).toMeasure

instance : IsProbabilityMeasure coins := by
  rw [coins]
  infer_instance

lemma coins_map (s : ℕ) : coins.map (fun x ↦ x s) = (uniformDesign Bool).toMeasure :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (uniformDesign Bool).toMeasure) s).map_eq

lemma coins_indep : iIndepFun (fun (s : ℕ) (x : ℕ → Bool) ↦ x s) coins :=
  iIndepFun_infinitePi (X := fun _ b ↦ b) fun _ ↦ measurable_id

lemma coin_prob : (uniformDesign Bool).Pr (fun b ↦ b = true) = 1 / 2 := by
  rw [FiniteDesign.Pr, FiniteDesign.E, Fintype.sum_bool]
  simp [uniformDesign, FiniteDesign.ind]

/-- `prob_accepted` for coin tosses with heads as the criterion. -/
theorem coin_accepted :
    coins.real {x | x (waiting (fun b ↦ b = true) (fun s x ↦ x s) x) = true} = 1 := by
  have h0 : 0 < (uniformDesign Bool).Pr (fun b ↦ b = true) := by rw [coin_prob]; norm_num
  have h := prob_accepted (P := coins) (W := fun s (x : ℕ → Bool) ↦ x s)
    (fun s ↦ measurable_pi_apply s) coins_map coins_indep (fun b ↦ b = true) h0 (fun b ↦ b = true)
  rw [h, FiniteDesign.Pr, rerandomized, E_condOnDesign, coin_prob, FiniteDesign.E, Fintype.sum_bool]
  simp [uniformDesign, FiniteDesign.ind]

/-- `map_waiting` for the same tosses: the number of tails before the first head. -/
theorem coin_waiting : ∃ p : unitInterval, (p : ℝ) = 1 / 2 ∧
    coins.map (waiting (fun b ↦ b = true) fun s x ↦ x s) = geometricMeasure p :=
  ⟨acceptProb (uniformDesign Bool) fun b ↦ b = true, coin_prob,
    map_waiting (W := fun s (x : ℕ → Bool) ↦ x s) (fun s ↦ measurable_pi_apply s) coins_map
      coins_indep _
      (by rw [coin_prob]; norm_num)⟩

/-- The coin decides which of two units is treated. -/
def coinAssign (b : Bool) : Fin 2 → Bool := ![b, !b]

/-- `expect_final` for two units, with a criterion that rejects the first draw and accepts the
second. -/
theorem coin_final (y1 y0 : Fin 2 → ℝ) :
    ∫ x, effectHat y1 y0 (coinAssign (finalDraw (fun t _ ↦ 1 ≤ t)
      (fun s (x : ℕ → Bool) ↦ x s) x)) ∂coins = ate y1 y0 := by
  refine expect_final (W := fun s (x : ℕ → Bool) ↦ x s)
    (fun s ↦ measurable_pi_apply s) coins_map coins_indep (fun t _ ↦ 1 ≤ t)
    (.of_forall fun x ↦ ⟨1, fun t ht ↦ by omega, le_rfl⟩) coinAssign
    (Function.Involutive.toPerm not Bool.not_not) (fun b ↦ ?_) (fun _ ↦ rfl) (fun b _ ↦ ?_)
    (fun _ _ ↦ Iff.rfl) y1 y0
  · funext i
    rw [creCompl_apply]
    fin_cases i <;> cases b <;> rfl
  · rw [EqualGroups, armSet_def, armSet_def]
    cases b <;> decide

end Coin

section Model

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {K : ℕ} {x : κ → ι → ℝ} {y : ι → ℝ}

/-- For every population whose covariates have a nonsingular covariance matrix there are a normal
difference in means and a normal estimator that satisfy `NormalModel`: the estimator is the effect
plus the covariate part plus an independent normal residual part. -/
theorem exists_normalModel (hK : 0 < K) (hKn : K < Fintype.card ι) (hx : (covX x).PosDef) (τ : ℝ) :
    ∃ (P : Measure (EuclideanSpace ℝ κ × ℝ)) (T : EuclideanSpace ℝ κ × ℝ → ℝ),
      NormalModel P K x y τ Prod.fst T := by
  obtain ⟨b', hb'⟩ := exists_projection x hx.det_pos.ne'.isUnit y
  let b : EuclideanSpace ℝ κ := WithLp.toLp 2 b'
  let e : ι → ℝ := fun i ↦ y i - comb b x i
  have hb : ∀ j, fpCov (x j) e = 0 := hb'
  have hN := effSize_pos hK hKn
  set S := (effSize ι K)⁻¹ • covX x with hS
  have hSp : S.PosDef := hx.smul (inv_pos.2 hN)
  set v : ℝ := fpVar e / effSize ι K with hv
  have hv0 : 0 ≤ v := by
    rw [hv, ← var_additive hK hKn e 0]
    exact variance_nonneg _ _
  set G : Measure (EuclideanSpace ℝ κ × ℝ) :=
    (multivariateGaussian 0 S).prod (gaussianReal τ v.toNNReal) with hG
  have hfst : HasLaw Prod.fst (multivariateGaussian 0 S) G :=
    ⟨measurable_fst.aemeasurable, by rw [hG, Measure.map_fst_prod]; simp⟩
  have hsnd : HasLaw Prod.snd (gaussianReal τ v.toNNReal) G :=
    ⟨measurable_snd.aemeasurable, by rw [hG, Measure.map_snd_prod]; simp⟩
  have hind : IndepFun Prod.fst Prod.snd G := indepFun_prod measurable_id measurable_id
  let T : EuclideanSpace ℝ κ × ℝ → ℝ := fun p ↦ ⟪b, p.1⟫ + p.2
  have hjoint : HasGaussianLaw (fun p : EuclideanSpace ℝ κ × ℝ ↦ (p.1, T p)) G :=
    (IsGaussian.hasGaussianLaw_id (μ := G)).map_fun
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ κ) ℝ).prod
        ((innerSL ℝ b).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ κ) ℝ) +
          ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ κ) ℝ))
  have hbX : MemLp (fun p : EuclideanSpace ℝ κ × ℝ ↦ ⟪b, p.1⟫) 2 G :=
    (hjoint.fst.map_fun (innerSL ℝ b)).memLp_two
  have hs : MemLp (Prod.snd : EuclideanSpace ℝ κ × ℝ → ℝ) 2 G := hsnd.hasGaussianLaw.memLp_two
  have hcy : ∀ q, fpCov q y = fpCov q e + fpCov q (comb b x) := fun q ↦ by
    have h6 := fpCov_add_left e (comb b x) q
    simp only [e, sub_add_cancel] at h6
    rw [fpCov_symm, h6, fpCov_symm q, fpCov_symm q]
  have hquad : b ⬝ᵥ S *ᵥ b = fpVar (comb b x) / effSize ι K := by
    rw [fpVar_def, fpCov_comb_left, dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fpCov_comb_right, mulVec, dotProduct, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hS, Matrix.smul_apply, covX_apply, smul_eq_mul]
    ring
  refine ⟨G, T, hjoint, ?_, ?_, fun j ↦ ?_, ?_⟩
  · simp only [cov_diffX hK hKn]
    exact hfst
  · rw [mean_additive hK hKn, integral_add (hbX.integrable one_le_two) (hs.integrable one_le_two)]
    have h0 : ∫ p : EuclideanSpace ℝ κ × ℝ, ⟪b, p.1⟫ ∂G = 0 := by
      have h1 := hfst.integral_comp (f := fun z ↦ ⟪b, z⟫) (by fun_prop)
      rw [Function.comp_def] at h1
      rw [h1]
      have h := (innerSL ℝ b).integral_comp_comm
        (IsGaussian.integrable_id (μ := multivariateGaussian 0 S))
      simp only [innerSL_apply_apply, id_eq, integral_id_multivariateGaussian,
        inner_zero_right] at h
      exact h
    rw [h0, zero_add, hsnd.integral_eq, integral_id_gaussianReal]
  · have hXj : MemLp (fun p : EuclideanSpace ℝ κ × ℝ ↦ p.1 j) 2 G :=
      (hjoint.fst.map_fun (EuclideanSpace.proj (𝕜 := ℝ) j)).memLp_two
    have h1 : cov[fun p : EuclideanSpace ℝ κ × ℝ ↦ p.1 j, Prod.snd; G] = 0 :=
      (hind.comp (φ := fun z : EuclideanSpace ℝ κ ↦ z j) (by fun_prop)
        measurable_id).covariance_eq_zero hXj hs
    have h2 := cov_linear_initial hfst hSp.posSemidef (EuclideanSpace.single j 1) b
    simp only [inner_single] at h2
    have h3 : cov[fun p : EuclideanSpace ℝ κ × ℝ ↦ p.1 j, T; G] =
        cov[fun p : EuclideanSpace ℝ κ × ℝ ↦ p.1 j, fun p ↦ ⟪b, p.1⟫; G] +
          cov[fun p : EuclideanSpace ℝ κ × ℝ ↦ p.1 j, Prod.snd; G] :=
      covariance_add_right hXj hbX hs
    have h4 := cov_additive hK hKn (x j) y τ
    rw [h3, h1, h2, add_zero]
    refine Eq.trans ?_ h4.symm
    rw [hcy, hb, zero_add, fpCov_comb_right]
    simp only [mulVec, dotProduct, PiLp.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hS, Matrix.smul_apply, covX_apply, smul_eq_mul]
    ring
  · have h1 : Var[T; G] = Var[fun p : EuclideanSpace ℝ κ × ℝ ↦ ⟪b, p.1⟫; G] + Var[Prod.snd; G] :=
      (hind.comp (φ := fun z : EuclideanSpace ℝ κ ↦ ⟪b, z⟫) (by fun_prop)
        measurable_id).variance_fun_add hbX hs
    have h2 := cov_linear_initial hfst hSp.posSemidef b b
    rw [covariance_self hbX.aemeasurable, hquad] at h2
    have h3 : fpVar y = fpVar e + fpVar (comb b x) := by
      have h5 : fpCov (comb b x) e = 0 := by
        rw [fpCov_comb_left]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hb, mul_zero]
      rw [fpVar_def, hcy, fpCov_symm y e, hcy, fpCov_symm y, hcy, fpCov_symm e (comb b x), h5]
      simp only [fpVar_def]
      ring
    have h4 : Var[Prod.snd; G] = v := by
      rw [hsnd.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hv0]
    rw [h1, h2, h4, var_additive hK hKn, h3, hv]
    ring

/-- Theorem 3.2 applied to the model of `exists_normalModel`. -/
theorem normal_reduction [Nonempty κ] (hK : 0 < K) (hKn : K < Fintype.card ι)
    (hx : (covX x).PosDef) (hy : 0 < fpVar y) (τ : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ (P : Measure (EuclideanSpace ℝ κ × ℝ)) (T : EuclideanSpace ℝ κ × ℝ → ℝ) (b : κ → ℝ),
      100 * (Var[T; P] - Var[T; P[|{p | mahalanobisForm ((effSize ι K)⁻¹ • covX x) p.1 ≤ a}]]) /
          Var[T; P] =
        100 * (1 - varFactor (Fintype.card κ) a) * populationR2 x y b := by
  obtain ⟨P, T, h⟩ := exists_normalModel (y := y) hK hKn hx τ
  obtain ⟨b, hb⟩ := exists_projection x hx.det_pos.ne'.isUnit y
  exact ⟨P, T, b, reduction_population h hK hKn hx (b := WithLp.toLp 2 b) hb ha hy⟩

end Model

end ExperimentLib.MorganRubin
