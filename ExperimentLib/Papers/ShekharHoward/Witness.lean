module

/-
Non-vacuity checks for `ExperimentLib.ShekharHoward`.

* Theorems 4.1 and 4.2(b) on `ℝ` with `P = (δ₀ + δ₁)/2` and `Q = δ₀`: `W1(P, Q) = 1/2`, the gap
  over 1-Lipschitz responses has largest value `1/2`, and `r = id` meets the bias bound
  `|τ_d − τ⋆| ≤ L G_d + E` with `L = 1`, `E = 0`.
* Theorem 4.2 in general (`Duality.lean`) on `ℝ` with `P = (δ₀ + δ₁)/2` and `Q = (δ₀ + δ₂)/2`,
  neither a Dirac mass.
* Proposition 4.3 on `D = [0, 1]` with the catalog `{0, 1}` (a `1/2`-net) and `R(d) = d`.
* Theorem 4.5 with two designs and two mechanisms: true geometry risks `1, 2` (design `false`) and
  `3, 4` (design `true`), each estimated `1/10` too high. The margin `2 > 2 ε_T = 1/5`, so the
  empirical minimizer `false` is robust-optimal. On the same instance `false` is the robust target
  of Definition 3 and is componentwise minimal (Lemma B.1).
* Eq. (4) with four units in two clusters of two: treating one whole cluster, and treating one unit
  per cluster, each chosen by a fair coin. Both expected scores are `1/2`.
-/
public import ExperimentLib.Papers.ShekharHoward.Duality
public import ExperimentLib.Papers.ShekharHoward.Geometry

open MeasureTheory Set ExperimentLib.ShekharHoward
open scoped ENNReal NNReal

@[expose] public section

namespace ExperimentLib.ShekharHoward.Witness

/-! ### Theorems 4.1 and 4.2 -/

/-- The design exposure `P = (δ₀ + δ₁)/2` on `ℝ`. -/
noncomputable def P : Measure ℝ := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

instance : IsProbabilityMeasure P :=
  ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩

lemma lintegral_edist_P : ∫⁻ x, edist x 0 ∂P = 2⁻¹ := by
  simp [P, edist_dist]

lemma hasFiniteFirstMoment_P : HasFiniteFirstMoment P :=
  ⟨0, by rw [lintegral_edist_P]; simp⟩

/-- [`W1(P, δ₀) = 1/2`](goal). -/
theorem witness_W1 : (W1 P (Measure.dirac (0 : ℝ))).toReal = 1 / 2 := by
  rw [W1_dirac_right, lintegral_edist_P]; simp

/-- **Theorem 4.2(b).** [The largest gap `∫ r dP − ∫ r dδ₀` over 1-Lipschitz `r` is
`1/2`](goal). -/
theorem witness_minimax : IsGreatest (lipGaps 1 P (Measure.dirac (0 : ℝ))) (1 / 2) := by
  have h := isGreatest_lipGaps_dirac_right hasFiniteFirstMoment_P 1 (0 : ℝ)
  rwa [witness_W1, NNReal.coe_one, one_mul] at h

/-- The second, non-Dirac measure `Q = (δ₀ + δ₂)/2` on `ℝ`. -/
noncomputable def Q : Measure ℝ := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 2)

instance : IsProbabilityMeasure Q :=
  ⟨by simp [Q, ENNReal.inv_two_add_inv_two]⟩

lemma hasFiniteFirstMoment_Q : HasFiniteFirstMoment Q :=
  ⟨0, by simp [Q, edist_dist, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

/-- **Theorem 4.2, general case.** For two non-Dirac measures on the Polish space `ℝ`,
[the largest `|∫ r dP − ∫ r dQ|` over 1-Lipschitz `r` is `W1(P, Q)`](goal). -/
theorem witness_minimax_general :
    IsGreatest (absLipGaps 1 P Q) ((1 : ℝ≥0) * (W1 P Q).toReal) :=
  isGreatest_absLipGaps hasFiniteFirstMoment_P hasFiniteFirstMoment_Q 1

/-- **Theorem 4.2(c).** [With `E = 1/4`, the worst-case `|∫ r dP − ∫ r dδ₀ − ΔE|` is
`3/4`](goal). -/
theorem witness_minimax_bias :
    IsGreatest (biasGaps 1 (1 / 4) P (Measure.dirac (0 : ℝ))) (3 / 4) := by
  have h := isGreatest_biasGaps_dirac_right hasFiniteFirstMoment_P 1 (E := 1 / 4)
    (by norm_num) (0 : ℝ)
  rw [witness_W1, NNReal.coe_one, one_mul] at h
  convert h using 1; norm_num

/-- **Theorem 4.1.** With `r = id` (1-Lipschitz), `τ_d = ∫ x dP`, `τ⋆ = ∫ x dδ₀` and `E = 0`,
[`|τ_d − τ⋆| ≤ 1/2`](goal). -/
theorem witness_bias :
    |∫ x, x ∂P - ∫ x, x ∂(Measure.dirac (0 : ℝ))| ≤ 1 / 2 := by
  have h := abs_bias_le hasFiniteFirstMoment_P (hasFiniteFirstMoment_dirac (0 : ℝ))
    LipschitzWith.id (τd := ∫ x, x ∂P) (τstar := ∫ x, x ∂(Measure.dirac (0 : ℝ))) (E := 0)
    rfl (by simp)
  rwa [witness_W1, NNReal.coe_one, one_mul, add_zero] at h

/-! ### Proposition 4.3 -/

/-- The catalog `{0, 1} ⊆ [0, 1]`. -/
noncomputable def cat : Finset (Icc (0 : ℝ) 1) :=
  {⟨0, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩}

lemma cat_nonempty : cat.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩

lemma cat_net : ∀ d : Icc (0 : ℝ) 1, ∃ d' ∈ cat, dist d d' ≤ 1 / 2 := by
  rintro ⟨d, h0, h1⟩
  by_cases h : d ≤ 1 / 2
  · refine ⟨⟨0, by norm_num, by norm_num⟩, Finset.mem_insert_self _ _, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg h0]; exact h
  · refine ⟨⟨1, by norm_num, by norm_num⟩, by simp [cat], ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith

/-- **Proposition 4.3.** For `R(d) = d` on `[0, 1]` and the `1/2`-net `{0, 1}`,
[`min_{cat} R ≤ inf R + 1/2`](goal). -/
theorem witness_catalog :
    cat.inf' cat_nonempty Subtype.val ≤ (⨅ d : Icc (0 : ℝ) 1, d.1) + (1 : ℝ≥0) * (1 / 2) :=
  finiteCatalog_le cat_nonempty cat_net (LipschitzWith.subtypeVal _)

/-! ### Theorem 4.5 -/

lemma sup'_bool (f : Bool → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f false) (f true) :=
  le_antisymm (Finset.sup'_le _ _ fun b _ => by cases b <;> simp)
    (max_le (Finset.le_sup' f (Finset.mem_univ _)) (Finset.le_sup' f (Finset.mem_univ _)))

lemma inf'_bool (f : Bool → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f false) (f true) :=
  le_antisymm (le_min (Finset.inf'_le f (Finset.mem_univ _)) (Finset.inf'_le f (Finset.mem_univ _)))
    (Finset.le_inf' _ _ fun b _ => by cases b <;> simp)

/-- Unit weights. -/
def w : Weights := ⟨1, 1, 1, 1, 1, 1⟩

/-- True geometry scores: design `false` has `1, 2`; design `true` has `3, 4`. -/
noncomputable def geo (d θ : Bool) : ℝ := (if d then 3 else 1) + (if θ then 1 else 0)

/-- True components: geometry only. -/
noncomputable def x (d θ : Bool) : Components := ⟨geo d θ, 0, 0, 0, 0, 0⟩

/-- Estimated components: geometry over-estimated by `1/10`. -/
noncomputable def xhat (d θ : Bool) : Components := ⟨geo d θ + 1 / 10, 0, 0, 0, 0, 0⟩

/-- Componentwise error bounds. -/
noncomputable def εc : Components := ⟨1 / 10, 0, 0, 0, 0, 0⟩

lemma risk_x (d θ : Bool) : risk w (x d θ) = geo d θ := by simp [risk, nonGeo, w, x]
lemma risk_xhat (d θ : Bool) : risk w (xhat d θ) = geo d θ + 1 / 10 := by
  simp [risk, nonGeo, w, xhat]
lemma risk_εc : risk w εc = 1 / 10 := by simp [risk, nonGeo, w, εc]

lemma robustRisk_x (d : Bool) :
    robustRisk (fun d θ => risk w (x d θ)) d = if d then 4 else 2 := by
  simp only [robustRisk, risk_x, sup'_bool, geo]; cases d <;> norm_num

lemma optRisk_x : optRisk (fun d θ => risk w (x d θ)) = 2 := by
  simp only [optRisk, inf'_bool, robustRisk_x]; norm_num

/-- **Theorem 4.5.** All hypotheses hold (nonnegative weights, componentwise errors `1/10`, the
empirical minimizer `false`, margin `2 > 2 ε_T`), and [the empirical minimizer is
robust-optimal, with every member of the `1/5`-shortlist within `2/5` of `Q⋆`](goal). -/
theorem witness_selector :
    robustRisk (fun d θ => risk w (x d θ)) false = optRisk (fun d θ => risk w (x d θ)) ∧
      ∀ d ∈ shortlist (fun d θ => risk w (xhat d θ)) (1 / 5),
        robustRisk (fun d θ => risk w (x d θ)) d - optRisk (fun d θ => risk w (x d θ)) ≤
          1 / 5 + 2 * (1 / 10) := by
  have hw : w.Nonneg := by simp [Weights.Nonneg, w]
  have herr : ∀ d θ, ErrLe (xhat d θ) (x d θ) εc := fun d θ => by
    simp [ErrLe, xhat, x, εc]
  have hRhat : ∀ d, robustRisk (fun d θ => risk w (xhat d θ)) d = (if d then 4 else 2) + 1 / 10 :=
    fun d => by simp only [robustRisk, risk_xhat, sup'_bool, geo]; cases d <;> norm_num
  have hdhat : ∀ d, robustRisk (fun d θ => risk w (xhat d θ)) false ≤
      robustRisk (fun d θ => risk w (xhat d θ)) d := fun d => by
    rw [hRhat, hRhat]; cases d <;> norm_num
  obtain ⟨-, -, hrec, hshort, -⟩ := robustSelector hw herr hdhat
  refine ⟨hrec fun d hd => ?_, fun d hd => ?_⟩
  · rw [robustRisk_x, optRisk_x, risk_εc] at *
    cases d
    · simp at hd
    · norm_num
  · have := hshort (1 / 5) d hd
    rwa [risk_εc] at this

/-- **Definition 3.** On the same instance [design `false` is the robust target](goal). -/
theorem witness_target : IsRobustTarget (fun d θ => risk w (x d θ)) univ univ false :=
  (isRobustTarget_univ_iff _ _).2 (by rw [robustRisk_x, optRisk_x]; simp)

/-- **Lemma B.1.** On the same instance design `false` is optimal for every nonnegative weight
vector, so [its geometry score is the smaller one](goal). -/
theorem witness_dominance (θ : Bool) : (x false θ).G ≤ (x true θ).G := by
  refine (componentwise_le_of_forall_weights x false (fun θ w hw d => ?_) true θ).1
  have h : geo false θ ≤ geo d θ := by cases d <;> simp [geo]
  simpa [risk, nonGeo, x] using mul_le_mul_of_nonneg_left h hw.1

/-! ### Eq. (4) -/

/-- A fair coin. -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

instance : IsProbabilityMeasure coin := ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- Treat one whole cluster `{(c, false), (c, true)}`, chosen by the coin. -/
def zCluster (ω : Bool) (i : Bool × Bool) : ℝ := if i.1 = ω then 1 else 0

/-- Treat one unit in each cluster, chosen by the coin. -/
def zWithin (ω : Bool) (i : Bool × Bool) : ℝ := if i.2 = ω then 1 else 0

lemma integral_coin (f : Bool → ℝ) : ∫ ω, f ω ∂coin = (f false + f true) / 2 := by
  rw [coin, integral_smul_measure, integral_add_measure .of_finite .of_finite, integral_dirac,
    integral_dirac]
  simp; ring

/-- **Eq. (4).** At the grid point `γ_g = 3/10`, `γ_b = 1/2`, `λ = 1/5`, with cluster shares, one
budget pool of all four units, and an unchanged lagged assignment,
[treating a whole cluster and treating one unit per cluster both have expected score
`1/2`](goal). -/
theorem witness_geometry :
    ∫ ω, empiricalGeometry (3 / 10) (1 / 2) (1 / 5) (groupWeights Prod.fst)
        (groupWeights fun _ : Bool × Bool => ()) (zCluster ω) (zCluster ω) ∂coin = 1 / 2 ∧
      ∫ ω, empiricalGeometry (3 / 10) (1 / 2) (1 / 5) (groupWeights Prod.fst)
        (groupWeights fun _ : Bool × Bool => ()) (zWithin ω) (zWithin ω) ∂coin = 1 / 2 := by
  have key : ∀ Z : Bool → Bool × Bool → ℝ, (∀ ω i, Z ω i ∈ Icc (0 : ℝ) 1) →
      (∀ i, Z false i + Z true i = 1) →
      ∫ ω, empiricalGeometry (3 / 10) (1 / 2) (1 / 5) (groupWeights Prod.fst)
        (groupWeights fun _ : Bool × Bool => ()) (Z ω) (Z ω) ∂coin = 1 / 2 := fun Z h01 hZ => by
    have hp : ∀ i, ∫ ω, Z ω i ∂coin = 1 / 2 := fun i => by rw [integral_coin, hZ]
    rw [integral_empiricalGeometry (p := 1 / 2) (by norm_num) (isShare_groupWeights _)
      (isShare_groupWeights _) (fun _ => measurable_from_top) h01 (fun _ => measurable_from_top) h01
      hp hp]
    norm_num
  constructor
  · refine key _ (fun ω i => ?_) fun i => ?_
    · unfold zCluster; split <;> simp
    · rcases i with ⟨_ | _, _⟩ <;> simp [zCluster]
  · refine key _ (fun ω i => ?_) fun i => ?_
    · unfold zWithin; split <;> simp
    · rcases i with ⟨_, _ | _⟩ <;> simp [zWithin]

end ExperimentLib.ShekharHoward.Witness
