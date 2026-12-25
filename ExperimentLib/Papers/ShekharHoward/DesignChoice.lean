module

/-
Shekhar & Howard, "Choosing Online Experiment Designs under Interference in Ads, Recommendations,
and Member-Experience Systems" (arXiv:2605.25290), Section 4.

* **Theorem 4.1** (transport bias bound). `W1 P Q` is the Wasserstein-1 distance, the infimum
  over couplings of `∫⁻ edist`. `enorm_integral_sub_le_coupling`: for an `L`-Lipschitz `r` and any
  coupling `π`, `‖∫ r dP − ∫ r dQ‖ₑ ≤ L ∫⁻ edist dπ`. `abs_integral_sub_le_W1`: with finite first
  moments, `|∫ r dP − ∫ r dQ| ≤ L W1(P, Q)`. `abs_bias_le`: `|B_d| ≤ L G_d + E_d`.
* **Theorem 4.2** (minimax). The general equality `sup_{F_L} |∫ r dP − ∫ r dQ| = L W1(P, Q)` is
  Kantorovich–Rubinstein duality; it is proved in `Duality.lean`, on Polish spaces. This file has
  the parts that need no duality theorem, on any pseudometric Borel space:
  `W1_mem_upperBounds_lipGaps` proves the `≤` direction for all `P`, `Q`.
  `isGreatest_lipGaps_dirac_right` / `_left` prove equality, with the supremum attained, when one
  measure is a Dirac mass, where `W1(P, δ_y) = ∫⁻ edist(·, y) dP` (`W1_dirac_right`). In the
  paper's application the launch exposure is the all-treated profile for every unit, so
  `P⋆ = δ_{1}` is a Dirac mass and this case is the one the paper uses. The "consequently" part
  (adversarial `ΔE`): `mem_upperBounds_biasGaps` (`≤`, general) and
  `isGreatest_biasGaps_dirac_right` / `_left` (equality, Dirac).
* **Proposition 4.3** (finite catalog). `finiteCatalog_le`: a finite `η`-net `Dcat` and an
  `L_D`-Lipschitz robust risk give `min_{Dcat} R ≤ inf_D R + L_D η`. `bddBelow_of_net` shows the
  infimum is a genuine one (the risk is bounded below automatically). `lipschitzWith_sup'`: a
  supremum over a finite `U` of uniformly `L_D`-Lipschitz risks is `L_D`-Lipschitz.
* **Proposition 4.4** (regime threshold). `surrogate_lt_iff`: for `g₂ < g₁` and `w_g > 0`, `d₂` has
  smaller surrogate risk iff `γ` exceeds the threshold, the equivalence that the appendix proof
  states. `risk_le_surrogate`: the surrogate bounds the risk when `Ḡ ≤ γ g`.
  `surrogate_order_ne_risk_order`: it need not order the risks themselves.
* **Lemma B.1**. `componentwise_le_of_forall_weights`: a design optimal for every nonnegative weight
  vector is componentwise minimal.
* **Definition 3** (robust design target). `IsRobustTarget`, over any feasible set and any ambiguity
  set, with the supremum in the extended reals; `isRobustTarget_univ_iff` is the finite form.
* **Theorem 4.5** (robust selector). `abs_risk_sub_le`: componentwise errors give
  `|R̂ − R| ≤ ε_T`, with `ε_T = risk w ε` (eq. 10). `abs_robustRisk_sub_le`: the same for the
  worst-case risks. `excess_le` (eq. 11), `robustRisk_eq_opt_of_sep` (exact recovery under the
  margin), `shortlist_regret_le` and `mem_shortlist_of_opt` (shortlist certificate), and
  `robustSelector` (all of it from componentwise errors).
-/
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Data.EReal.Basic

open MeasureTheory Set
open scoped ENNReal NNReal

@[expose] public section

namespace ExperimentLib.ShekharHoward

/-! ### Theorem 4.1: transport bias bound -/

section Transport

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- `π` is a coupling of `P` and `Q`: its marginals are `P` and `Q`. -/
def IsCoupling (P Q : Measure M) (π : Measure (M × M)) : Prop :=
  π.map Prod.fst = P ∧ π.map Prod.snd = Q

/-- The transport cost `∫⁻ edist(x, y) dπ(x, y)` of a coupling. -/
noncomputable def transportCost (π : Measure (M × M)) : ℝ≥0∞ := ∫⁻ z, edist z.1 z.2 ∂π

/-- The Wasserstein-1 distance `W1(P, Q)`, the infimum of the transport cost over couplings
(`⊤` if no coupling has finite cost). -/
noncomputable def W1 (P Q : Measure M) : ℝ≥0∞ :=
  ⨅ π : {π : Measure (M × M) // IsCoupling P Q π}, transportCost π.1

/-- `P` has a finite first moment: `∫⁻ edist(x, x₀) dP < ∞` for some `x₀`. -/
def HasFiniteFirstMoment (P : Measure M) : Prop := ∃ x₀ : M, ∫⁻ x, edist x x₀ ∂P < ∞

lemma measurable_edist_const (y : M) : Measurable fun x : M => edist x y :=
  (continuous_id.edist continuous_const).measurable

omit [BorelSpace M] in
/-- [A finite first moment about one point](hyp:hP) [is finite about every point](goal). -/
lemma HasFiniteFirstMoment.lintegral_lt_top {P : Measure M} [IsFiniteMeasure P]
    (hP : HasFiniteFirstMoment P) (y : M) : ∫⁻ x, edist x y ∂P < ∞ := by
  obtain ⟨x₀, hx₀⟩ := hP
  calc ∫⁻ x, edist x y ∂P ≤ ∫⁻ x, (edist x x₀ + edist x₀ y) ∂P :=
        lintegral_mono fun x => edist_triangle _ _ _
    _ = ∫⁻ x, edist x x₀ ∂P + edist x₀ y * P univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hx₀, ENNReal.mul_lt_top (edist_lt_top _ _) (measure_lt_top _ _)⟩

/-- [A Lipschitz function](hyp:hr) [is integrable](goal) under a finite measure with
[a finite first moment](hyp:hP). -/
lemma integrable_of_lipschitzWith {P : Measure M} [IsFiniteMeasure P] (hP : HasFiniteFirstMoment P)
    {r : M → ℝ} {L : ℝ≥0} (hr : LipschitzWith L r) : Integrable r P := by
  obtain ⟨x₀, hx₀⟩ := hP
  refine ⟨hr.continuous.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ x, ‖r x‖ₑ ∂P ≤ ∫⁻ x, (‖r x₀‖ₑ + L * edist x x₀) ∂P := by
        refine lintegral_mono fun x => ?_
        calc ‖r x‖ₑ = ‖r x₀ + (r x - r x₀)‖ₑ := by rw [add_sub_cancel]
          _ ≤ ‖r x₀‖ₑ + ‖r x - r x₀‖ₑ := eNorm_add_le _ _
          _ ≤ ‖r x₀‖ₑ + L * edist x x₀ := by
            gcongr
            rw [← eDist_eq_eNorm_sub]
            exact hr.edist_le_mul x x₀
    _ = ‖r x₀‖ₑ * P univ + L * ∫⁻ x, edist x x₀ ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top eNorm_lt_top (measure_lt_top _ _),
        ENNReal.mul_lt_top ENNReal.coe_lt_top hx₀⟩

variable {P Q : Measure M} {π : Measure (M × M)}

omit [PseudoMetricSpace M] [BorelSpace M] in
lemma IsCoupling.lintegral_fst (hπ : IsCoupling P Q π) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z.1 ∂π = ∫⁻ x, f x ∂P := by
  rw [← hπ.1, lintegral_map hf measurable_fst]

omit [PseudoMetricSpace M] [BorelSpace M] in
lemma IsCoupling.lintegral_snd (hπ : IsCoupling P Q π) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z.2 ∂π = ∫⁻ x, f x ∂Q := by
  rw [← hπ.2, lintegral_map hf measurable_snd]

lemma IsCoupling.integral_fst (hπ : IsCoupling P Q π) {r : M → ℝ} (hr : Continuous r) :
    ∫ z, r z.1 ∂π = ∫ x, r x ∂P := by
  rw [← hπ.1, integral_map measurable_fst.aemeasurable hr.aestronglyMeasurable]

lemma IsCoupling.integral_snd (hπ : IsCoupling P Q π) {r : M → ℝ} (hr : Continuous r) :
    ∫ z, r z.2 ∂π = ∫ x, r x ∂Q := by
  rw [← hπ.2, integral_map measurable_snd.aemeasurable hr.aestronglyMeasurable]

omit [PseudoMetricSpace M] [BorelSpace M] in
/-- The product measure [is a coupling](goal) of two probability measures. -/
lemma isCoupling_prod (P Q : Measure M) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsCoupling P Q (P.prod Q) :=
  ⟨by simp, by simp⟩

/-- **Theorem 4.1, coupling form.** For [an `L`-Lipschitz `r`](hyp:hr), [integrable under
`P`](hyp:hrP) and [`Q`](hyp:hrQ), and [any coupling `π`](hyp:hπ),
[`‖∫ r dP − ∫ r dQ‖ₑ ≤ L ∫⁻ edist dπ`](goal). -/
theorem enorm_integral_sub_le_coupling (hπ : IsCoupling P Q π) {r : M → ℝ} {L : ℝ≥0}
    (hr : LipschitzWith L r) (hrP : Integrable r P) (hrQ : Integrable r Q) :
    ‖∫ x, r x ∂P - ∫ x, r x ∂Q‖ₑ ≤ L * transportCost π := by
  have h1 : Integrable (fun z : M × M => r z.1) π :=
    (integrable_map_measure (μ := π) hr.continuous.aestronglyMeasurable
      measurable_fst.aemeasurable).1 (hπ.1 ▸ hrP)
  have h2 : Integrable (fun z : M × M => r z.2) π :=
    (integrable_map_measure (μ := π) hr.continuous.aestronglyMeasurable
      measurable_snd.aemeasurable).1 (hπ.2 ▸ hrQ)
  rw [← hπ.integral_fst hr.continuous, ← hπ.integral_snd hr.continuous, ← integral_sub h1 h2]
  calc ‖∫ z, (r z.1 - r z.2) ∂π‖ₑ ≤ ∫⁻ z, ‖r z.1 - r z.2‖ₑ ∂π :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ z, L * edist z.1 z.2 ∂π := lintegral_mono fun z => by
        rw [← eDist_eq_eNorm_sub]
        exact hr.edist_le_mul _ _
    _ = L * transportCost π := lintegral_const_mul' _ _ ENNReal.coe_ne_top

/-- **Theorem 4.1, `W1` form (extended reals).** For probability measures and
[an `L`-Lipschitz `r`](hyp:hr) [integrable under both](hyp:hrP),
[`‖∫ r dP − ∫ r dQ‖ₑ ≤ L W1(P, Q)`](goal). -/
theorem enorm_integral_sub_le_W1 [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {r : M → ℝ}
    {L : ℝ≥0} (hr : LipschitzWith L r) (hrP : Integrable r P) (hrQ : Integrable r Q) :
    ‖∫ x, r x ∂P - ∫ x, r x ∂Q‖ₑ ≤ L * W1 P Q := by
  have : Nonempty {π : Measure (M × M) // IsCoupling P Q π} := ⟨⟨_, isCoupling_prod P Q⟩⟩
  rw [W1, ENNReal.mul_iInf (fun h => absurd h ENNReal.coe_ne_top)]
  exact le_iInf fun π => enorm_integral_sub_le_coupling π.2 hr hrP hrQ

/-- [Finite first moments](hyp:hP) [make `W1(P, Q)` finite](goal). -/
theorem W1_lt_top [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : HasFiniteFirstMoment P)
    (hQ : HasFiniteFirstMoment Q) : W1 P Q < ∞ := by
  obtain ⟨x₀, hx₀⟩ := hP
  have hπ := isCoupling_prod P Q
  calc W1 P Q ≤ transportCost (P.prod Q) := iInf_le_of_le ⟨_, hπ⟩ le_rfl
    _ ≤ ∫⁻ z, (edist z.1 x₀ + edist z.2 x₀) ∂(P.prod Q) := lintegral_mono fun z => by
        rw [edist_comm z.2 x₀]; exact edist_triangle _ _ _
    _ = ∫⁻ x, edist x x₀ ∂P + ∫⁻ x, edist x x₀ ∂Q := by
        rw [lintegral_add_right _ (g := fun z : M × M => edist z.2 x₀)
            ((measurable_edist_const x₀).comp measurable_snd),
          hπ.lintegral_fst (measurable_edist_const x₀),
          hπ.lintegral_snd (measurable_edist_const x₀)]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hx₀, hQ.lintegral_lt_top x₀⟩

/-- **Theorem 4.1, `W1` form.** For probability measures with [finite](hyp:hP)
[first moments](hyp:hQ) and [an `L`-Lipschitz `r`](hyp:hr),
[`|∫ r dP − ∫ r dQ| ≤ L W1(P, Q)`](goal). -/
theorem abs_integral_sub_le_W1 [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : HasFiniteFirstMoment P) (hQ : HasFiniteFirstMoment Q) {r : M → ℝ} {L : ℝ≥0}
    (hr : LipschitzWith L r) :
    |∫ x, r x ∂P - ∫ x, r x ∂Q| ≤ L * (W1 P Q).toReal := by
  have h := enorm_integral_sub_le_W1 hr (integrable_of_lipschitzWith hP hr)
    (integrable_of_lipschitzWith hQ hr)
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (W1_lt_top hP hQ).ne)] at h
  simpa [ENNReal.toReal_mul] using h

/-- **Theorem 4.1** (`|B_d(θ)| ≤ L_θ G_d(θ) + E_d(θ)`). Let `P` (design exposure) and `Q` (launch
exposure) be probability measures with [finite](hyp:hP) [first moments](hyp:hQ),
[`r` `L`-Lipschitz](hyp:hr), [`τ_d = ∫ r dP`](hyp:hτd) (the paper's representation of the design
estimand as a mean response over all units' exposures) and [`|τ⋆ − ∫ r dQ| ≤ E`](hyp:hE). Then
[`|τ_d − τ⋆| ≤ L W1(P, Q) + E`](goal), with `G_d = W1(P, Q)` (eq. 3). -/
theorem abs_bias_le [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : HasFiniteFirstMoment P) (hQ : HasFiniteFirstMoment Q) {r : M → ℝ} {L : ℝ≥0}
    (hr : LipschitzWith L r) {τd τstar E : ℝ} (hτd : τd = ∫ x, r x ∂P)
    (hE : |τstar - ∫ x, r x ∂Q| ≤ E) :
    |τd - τstar| ≤ L * (W1 P Q).toReal + E := by
  have h := abs_integral_sub_le_W1 hP hQ hr
  rw [← hτd] at h
  calc |τd - τstar| ≤ |τd - ∫ x, r x ∂Q| + |∫ x, r x ∂Q - τstar| := abs_sub_le _ _ _
    _ ≤ L * (W1 P Q).toReal + E := by rw [abs_sub_comm (∫ x, r x ∂Q)]; linarith

/-! ### Theorem 4.2: the upper bound, and equality when one measure is a Dirac mass -/

/-- The gaps `∫ r dP − ∫ r dQ` over the class `F_L` of `L`-Lipschitz `r`. -/
def lipGaps (L : ℝ≥0) (P Q : Measure M) : Set ℝ :=
  {x | ∃ r : M → ℝ, LipschitzWith L r ∧ x = ∫ y, r y ∂P - ∫ y, r y ∂Q}

/-- The worst-case absolute bias `|∫ r dP − ∫ r dQ − ΔE|` over `r ∈ F_L` and `|ΔE| ≤ E`. -/
def biasGaps (L : ℝ≥0) (E : ℝ) (P Q : Measure M) : Set ℝ :=
  {x | ∃ r : M → ℝ, ∃ ΔE : ℝ, LipschitzWith L r ∧ |ΔE| ≤ E ∧
    x = |∫ y, r y ∂P - ∫ y, r y ∂Q - ΔE|}

/-- **Theorem 4.2 (6), `≤` direction.** For probability measures with [finite](hyp:hP)
[first moments](hyp:hQ), [`L W1(P, Q)` bounds every signed gap over `F_L`](goal). Equality on Polish
spaces is `isGreatest_lipGaps` in `Duality.lean`. -/
theorem W1_mem_upperBounds_lipGaps [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : HasFiniteFirstMoment P) (hQ : HasFiniteFirstMoment Q) (L : ℝ≥0) :
    (L : ℝ) * (W1 P Q).toReal ∈ upperBounds (lipGaps L P Q) := by
  rintro x ⟨r, hr, rfl⟩
  exact (le_abs_self _).trans (abs_integral_sub_le_W1 hP hQ hr)

/-- **Theorem 4.2, consequence, `≤` direction.** For probability measures with [finite](hyp:hP)
[first moments](hyp:hQ), [`L W1(P, Q) + E` bounds every `|∫ r dP − ∫ r dQ − ΔE|`](goal). -/
theorem mem_upperBounds_biasGaps [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : HasFiniteFirstMoment P) (hQ : HasFiniteFirstMoment Q) (L : ℝ≥0) (E : ℝ) :
    (L : ℝ) * (W1 P Q).toReal + E ∈ upperBounds (biasGaps L E P Q) := by
  rintro x ⟨r, ΔE, hr, hΔ, rfl⟩
  have h := abs_integral_sub_le_W1 hP hQ hr
  calc |∫ y, r y ∂P - ∫ y, r y ∂Q - ΔE| ≤ |∫ y, r y ∂P - ∫ y, r y ∂Q| + |ΔE| := abs_sub _ _
    _ ≤ _ := add_le_add h hΔ

/-- The Dirac mass [has a finite first moment](goal). -/
lemma hasFiniteFirstMoment_dirac (y : M) : HasFiniteFirstMoment (Measure.dirac y) :=
  ⟨y, by rw [lintegral_dirac' y (measurable_edist_const y)]; simp⟩

omit [BorelSpace M] in
/-- [`W1` is symmetric](goal). -/
theorem W1_comm (P Q : Measure M) : W1 P Q = W1 Q P := by
  have key : ∀ P Q : Measure M, W1 Q P ≤ W1 P Q := by
    intro P Q
    refine le_iInf fun π => ?_
    have hc : IsCoupling Q P (π.1.map Prod.swap) := by
      constructor
      · rw [Measure.map_map measurable_fst measurable_swap]; exact π.2.2
      · rw [Measure.map_map measurable_snd measurable_swap]; exact π.2.1
    refine iInf_le_of_le ⟨_, hc⟩ ?_
    refine (lintegral_map_le _ measurable_swap.aemeasurable).trans (le_of_eq ?_)
    simp only [transportCost, Prod.fst_swap, Prod.snd_swap]
    exact lintegral_congr fun z => edist_comm _ _
  exact le_antisymm (key Q P) (key P Q)

/-- **Dirac launch exposure.** [`W1(P, δ_y) = ∫⁻ edist(x, y) dP`](goal) for a probability `P`. -/
theorem W1_dirac_right [IsProbabilityMeasure P] (y : M) :
    W1 P (Measure.dirac y) = ∫⁻ x, edist x y ∂P := by
  have hg : Measurable fun x : M => (x, y) := measurable_id.prodMk measurable_const
  have hc : IsCoupling P (Measure.dirac y) (P.map fun x => (x, y)) := by
    constructor
    · rw [Measure.map_map measurable_fst hg]; exact Measure.map_id
    · rw [Measure.map_map measurable_snd hg]
      change P.map (fun _ => y) = _
      rw [Measure.map_const, measure_univ, one_smul]
  refine le_antisymm (iInf_le_of_le ⟨_, hc⟩ (lintegral_map_le _ hg.aemeasurable))
    (le_iInf fun π => ?_)
  have hπ := π.2
  calc ∫⁻ x, edist x y ∂P = ∫⁻ z, edist z.1 y ∂π.1 :=
        (hπ.lintegral_fst (measurable_edist_const y)).symm
    _ ≤ ∫⁻ z, (edist z.1 z.2 + edist z.2 y) ∂π.1 :=
        lintegral_mono fun z => edist_triangle _ _ _
    _ = transportCost π.1 + ∫⁻ x, edist x y ∂(Measure.dirac y) := by
        rw [lintegral_add_right _ (g := fun z : M × M => edist z.2 y)
            ((measurable_edist_const y).comp measurable_snd),
          hπ.lintegral_snd (measurable_edist_const y)]; rfl
    _ = transportCost π.1 := by rw [lintegral_dirac' y (measurable_edist_const y)]; simp

omit [MeasurableSpace M] [BorelSpace M] in
/-- `r = L dist(·, y)` [is `L`-Lipschitz](goal). -/
lemma lipschitzWith_mul_dist (L : ℝ≥0) (y : M) : LipschitzWith L fun x => (L : ℝ) * dist x y :=
  LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg L.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le a b y) L.coe_nonneg

/-- **Theorem 4.2 (6) with a Dirac launch exposure.** For a probability `P` with
[a finite first moment](hyp:hP), [`L W1(P, δ_y)` is the largest gap over `F_L`](goal), attained by
`r = L dist(·, y)`. -/
theorem isGreatest_lipGaps_dirac_right [IsProbabilityMeasure P] (hP : HasFiniteFirstMoment P)
    (L : ℝ≥0) (y : M) :
    IsGreatest (lipGaps L P (Measure.dirac y)) ((L : ℝ) * (W1 P (Measure.dirac y)).toReal) := by
  refine ⟨⟨_, lipschitzWith_mul_dist L y, ?_⟩,
    W1_mem_upperBounds_lipGaps hP (hasFiniteFirstMoment_dirac y) L⟩
  have hc : Continuous fun x : M => (L : ℝ) * dist x y := continuous_const.mul
    (continuous_id.dist continuous_const)
  have hd : Continuous fun x : M => dist x y := continuous_id.dist continuous_const
  rw [integral_dirac' _ y hc.stronglyMeasurable, integral_const_mul, W1_dirac_right, dist_self,
    mul_zero, sub_zero, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => dist_nonneg) hd.aestronglyMeasurable]
  simp [edist_dist]

omit [BorelSpace M] in
/-- Negating `r` swaps the roles of `P` and `Q`: [the gap sets agree up to swapping](goal). -/
lemma mem_lipGaps_comm {L : ℝ≥0} {x : ℝ} (h : x ∈ lipGaps L P Q) : x ∈ lipGaps L Q P := by
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨fun y => -r y, LipschitzWith.of_dist_le_mul fun a b => ?_, ?_⟩
  · rw [dist_neg_neg]; exact hr.dist_le_mul a b
  · rw [integral_neg, integral_neg]; ring

/-- **Theorem 4.2 (6) with a Dirac design exposure.** For a probability `Q` with
[a finite first moment](hyp:hQ), [`L W1(δ_x, Q)` is the largest gap over `F_L`](goal). -/
theorem isGreatest_lipGaps_dirac_left [IsProbabilityMeasure Q] (hQ : HasFiniteFirstMoment Q)
    (L : ℝ≥0) (x : M) :
    IsGreatest (lipGaps L (Measure.dirac x) Q) ((L : ℝ) * (W1 (Measure.dirac x) Q).toReal) := by
  have h := isGreatest_lipGaps_dirac_right hQ L x
  rw [W1_comm] at h
  exact ⟨mem_lipGaps_comm h.1,
    W1_mem_upperBounds_lipGaps (hasFiniteFirstMoment_dirac x) hQ L⟩

omit [BorelSpace M] in
/-- An attained nonnegative gap `v` and the adversarial residual `ΔE = −E` give
[`v + E` in the bias set](goal). -/
lemma add_mem_biasGaps {L : ℝ≥0} {E v : ℝ} (hE : 0 ≤ E) (hv : v ∈ lipGaps L P Q) (hv0 : 0 ≤ v) :
    v + E ∈ biasGaps L E P Q := by
  obtain ⟨r, hr, rfl⟩ := hv
  refine ⟨r, -E, hr, by rw [abs_neg, abs_of_nonneg hE], ?_⟩
  rw [sub_neg_eq_add, abs_of_nonneg (add_nonneg hv0 hE)]

/-- **Theorem 4.2, consequence, Dirac launch exposure.** For [`E ≥ 0`](hyp:hE) and a probability
`P` with [a finite first moment](hyp:hP), [`L W1(P, δ_y) + E` is the largest
`|∫ r dP − ∫ r dδ_y − ΔE|` over `r ∈ F_L`, `|ΔE| ≤ E`](goal). -/
theorem isGreatest_biasGaps_dirac_right [IsProbabilityMeasure P] (hP : HasFiniteFirstMoment P)
    (L : ℝ≥0) {E : ℝ} (hE : 0 ≤ E) (y : M) :
    IsGreatest (biasGaps L E P (Measure.dirac y))
      ((L : ℝ) * (W1 P (Measure.dirac y)).toReal + E) :=
  ⟨add_mem_biasGaps hE (isGreatest_lipGaps_dirac_right hP L y).1
      (mul_nonneg L.coe_nonneg ENNReal.toReal_nonneg),
    mem_upperBounds_biasGaps hP (hasFiniteFirstMoment_dirac y) L E⟩

/-- **Theorem 4.2, consequence, Dirac design exposure.** For [`E ≥ 0`](hyp:hE) and a probability
`Q` with [a finite first moment](hyp:hQ), [`L W1(δ_x, Q) + E` is the largest
`|∫ r dδ_x − ∫ r dQ − ΔE|`](goal). -/
theorem isGreatest_biasGaps_dirac_left [IsProbabilityMeasure Q] (hQ : HasFiniteFirstMoment Q)
    (L : ℝ≥0) {E : ℝ} (hE : 0 ≤ E) (x : M) :
    IsGreatest (biasGaps L E (Measure.dirac x) Q)
      ((L : ℝ) * (W1 (Measure.dirac x) Q).toReal + E) :=
  ⟨add_mem_biasGaps hE (isGreatest_lipGaps_dirac_left hQ L x).1
      (mul_nonneg L.coe_nonneg ENNReal.toReal_nonneg),
    mem_upperBounds_biasGaps (hasFiniteFirstMoment_dirac x) hQ L E⟩

end Transport

/-! ### Proposition 4.3: finite catalogs -/

section Catalog

variable {D : Type*} [PseudoMetricSpace D]

/-- A risk that is [`L_D`-Lipschitz](hyp:hR) on a space with a [finite](hyp:hne)
[`η`-net](hyp:hnet) [is bounded below](goal). -/
lemma bddBelow_of_net {Dcat : Finset D} (hne : Dcat.Nonempty) {η : ℝ}
    (hnet : ∀ d, ∃ d' ∈ Dcat, dist d d' ≤ η) {R : D → ℝ} {LD : ℝ≥0} (hR : LipschitzWith LD R) :
    BddBelow (range R) := by
  refine ⟨Dcat.inf' hne R - LD * η, ?_⟩
  rintro _ ⟨d, rfl⟩
  obtain ⟨d', hd', hdist⟩ := hnet d
  have h1 := Finset.inf'_le R hd'
  have h2 : R d' - R d ≤ LD * dist d' d :=
    (le_abs_self _).trans (by simpa [Real.dist_eq] using hR.dist_le_mul d' d)
  have h3 : (LD : ℝ) * dist d' d ≤ LD * η :=
    mul_le_mul_of_nonneg_left (by rwa [dist_comm]) LD.coe_nonneg
  linarith

/-- **Proposition 4.3.** If [`Dcat` is nonempty](hyp:hne) and [an `η`-net of `D`](hyp:hnet), and
[the robust risk is `L_D`-Lipschitz](hyp:hR), then
[`min_{Dcat} R ≤ inf_D R + L_D η`](goal). -/
theorem finiteCatalog_le {Dcat : Finset D} (hne : Dcat.Nonempty) {η : ℝ}
    (hnet : ∀ d, ∃ d' ∈ Dcat, dist d d' ≤ η) {R : D → ℝ} {LD : ℝ≥0} (hR : LipschitzWith LD R) :
    Dcat.inf' hne R ≤ (⨅ d, R d) + LD * η := by
  have : Nonempty D := ⟨hne.choose⟩
  have h : Dcat.inf' hne R - LD * η ≤ ⨅ d, R d := by
    refine le_ciInf fun d => ?_
    obtain ⟨d', hd', hdist⟩ := hnet d
    have h1 := Finset.inf'_le R hd'
    have h2 : R d' - R d ≤ LD * dist d' d :=
      (le_abs_self _).trans (by simpa [Real.dist_eq] using hR.dist_le_mul d' d)
    have h3 : (LD : ℝ) * dist d' d ≤ LD * η :=
      mul_le_mul_of_nonneg_left (by rwa [dist_comm]) LD.coe_nonneg
    linarith
  linarith

/-- From the appendix proof of Prop. 4.3, for a finite `U`:
[if each `R(·, θ)` is `L_D`-Lipschitz](hyp:hR), then
[the worst case over a finite nonempty `U` is `L_D`-Lipschitz](goal). -/
lemma lipschitzWith_sup' {Θ : Type*} (U : Finset Θ) (hU : U.Nonempty) {R : D → Θ → ℝ}
    {LD : ℝ≥0} (hR : ∀ θ ∈ U, LipschitzWith LD fun d => R d θ) :
    LipschitzWith LD fun d => U.sup' hU (R d) :=
  LipschitzWith.of_le_add_mul LD fun x y => by
    refine Finset.sup'_le hU _ fun θ hθ => ?_
    have h := (le_abs_self _).trans (by simpa [Real.dist_eq] using (hR θ hθ).dist_le_mul x y)
    have h2 := Finset.le_sup' (R y) hθ
    linarith

end Catalog

/-! ### Risk components (Definitions 2 and Eq. 7, 8, 10) -/

/-- The six component scores of a design under a mechanism: geometry `G`, variance `V`, MDE `Mde`,
contamination `C`, operational cost `O`, estimand mismatch `E`. -/
structure Components where
  G : ℝ
  V : ℝ
  Mde : ℝ
  C : ℝ
  O : ℝ
  E : ℝ

/-- The six nonnegative-by-hypothesis weights `w_g, w_v, w_m, w_c, w_o, w_e`. -/
structure Weights where
  g : ℝ
  v : ℝ
  m : ℝ
  c : ℝ
  o : ℝ
  e : ℝ

/-- All weights are nonnegative. -/
def Weights.Nonneg (w : Weights) : Prop :=
  0 ≤ w.g ∧ 0 ≤ w.v ∧ 0 ≤ w.m ∧ 0 ≤ w.c ∧ 0 ≤ w.o ∧ 0 ≤ w.e

/-- The non-geometry part of the planning risk. -/
def nonGeo (w : Weights) (x : Components) : ℝ :=
  w.v * x.V + w.m * x.Mde + w.c * x.C + w.o * x.O + w.e * x.E

/-- The geometry-aware planning risk (eq. 7 and 8). With the error vector `ε` in place of `x`,
`risk w ε` is `ε_T` (eq. 10). -/
def risk (w : Weights) (x : Components) : ℝ := w.g * x.G + nonGeo w x

/-! ### Proposition 4.4: regime threshold -/

/-- The surrogate `R̃ = w_g γ g_d + (non-geometry terms)`. -/
def surrogate (w : Weights) (γ g : ℝ) (x : Components) : ℝ := w.g * (γ * g) + nonGeo w x

/-- The surrogate is an upper bound: [`w_g ≥ 0`](hyp:hw) and [`Ḡ ≤ γ g`](hyp:hG) give
[`R ≤ R̃`](goal). -/
lemma risk_le_surrogate {w : Weights} (hw : 0 ≤ w.g) {γ g : ℝ} {x : Components}
    (hG : x.G ≤ γ * g) : risk w x ≤ surrogate w γ g x := by
  unfold risk surrogate
  have := mul_le_mul_of_nonneg_left hG hw
  linarith

/-- **Proposition 4.4.** With [`g₂ < g₁`](hyp:hg) and [`w_g > 0`](hyp:hw) (equivalently, a positive
denominator), [`d₂` has smaller surrogate risk than `d₁` iff `γ` exceeds
`(nonGeo₂ − nonGeo₁) / (w_g (g₁ − g₂))`](goal).
The proposition states "if"; its appendix proof states the equivalence. -/
theorem surrogate_lt_iff {w : Weights} (hw : 0 < w.g) {g₁ g₂ : ℝ} (hg : g₂ < g₁) (γ : ℝ)
    (x₁ x₂ : Components) :
    surrogate w γ g₂ x₂ < surrogate w γ g₁ x₁ ↔
      (nonGeo w x₂ - nonGeo w x₁) / (w.g * (g₁ - g₂)) < γ := by
  have hd : 0 < w.g * (g₁ - g₂) := mul_pos hw (sub_pos.2 hg)
  rw [div_lt_iff₀ hd]
  unfold surrogate
  constructor <;> intro h <;> nlinarith

/-- The surrogates [need not order the risks](goal). For every [`γ > 0`](hyp:hγ), with weights that
are zero except `w_g = 1`, geometry scores `Ḡ₁ = 0 ≤ γ · 1` and `Ḡ₂ = γ/2 ≤ γ · (1/2)`: the
surrogate prefers `d₂` and the risk prefers `d₁`. -/
theorem surrogate_order_ne_risk_order {γ : ℝ} (hγ : 0 < γ) :
    ∃ (w : Weights) (g₁ g₂ : ℝ) (x₁ x₂ : Components), w.Nonneg ∧ 0 < w.g ∧ g₂ < g₁ ∧
      0 ≤ x₁.G ∧ 0 ≤ x₂.G ∧ x₁.G ≤ γ * g₁ ∧ x₂.G ≤ γ * g₂ ∧
      surrogate w γ g₂ x₂ < surrogate w γ g₁ x₁ ∧ risk w x₁ < risk w x₂ := by
  refine ⟨⟨1, 0, 0, 0, 0, 0⟩, 1, 1 / 2, ⟨0, 0, 0, 0, 0, 0⟩, ⟨γ / 2, 0, 0, 0, 0, 0⟩, ?_⟩
  simp only [Weights.Nonneg, surrogate, risk, nonGeo]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### Lemma B.1: no uniformly best design without componentwise dominance -/

/-- **Lemma B.1.** If [`d₀` minimizes the weighted sum of the six scores for every mechanism and
every nonnegative weight vector](hyp:h), then [each of its scores is at most that of every other
design, under every mechanism](goal). The paper also assumes nonnegative scores, which is not
needed. -/
theorem componentwise_le_of_forall_weights {D Θ : Type*} (q : D → Θ → Components) (d₀ : D)
    (h : ∀ θ (w : Weights), w.Nonneg → ∀ d, risk w (q d₀ θ) ≤ risk w (q d θ)) (d : D) (θ : Θ) :
    (q d₀ θ).G ≤ (q d θ).G ∧ (q d₀ θ).V ≤ (q d θ).V ∧ (q d₀ θ).Mde ≤ (q d θ).Mde ∧
      (q d₀ θ).C ≤ (q d θ).C ∧ (q d₀ θ).O ≤ (q d θ).O ∧ (q d₀ θ).E ≤ (q d θ).E := by
  have hg := h θ ⟨1, 0, 0, 0, 0, 0⟩ (by simp [Weights.Nonneg]) d
  have hv := h θ ⟨0, 1, 0, 0, 0, 0⟩ (by simp [Weights.Nonneg]) d
  have hm := h θ ⟨0, 0, 1, 0, 0, 0⟩ (by simp [Weights.Nonneg]) d
  have hc := h θ ⟨0, 0, 0, 1, 0, 0⟩ (by simp [Weights.Nonneg]) d
  have ho := h θ ⟨0, 0, 0, 0, 1, 0⟩ (by simp [Weights.Nonneg]) d
  have he := h θ ⟨0, 0, 0, 0, 0, 1⟩ (by simp [Weights.Nonneg]) d
  simp only [risk, nonGeo, one_mul, zero_mul, add_zero, zero_add] at hg hv hm hc ho he
  exact ⟨hg, hv, hm, hc, ho, he⟩

/-! ### Definition 3: the robust design target -/

/-- The worst-case risk `sup_{θ ∈ U} R(d; θ)` in the extended reals, for any ambiguity set `U`. -/
noncomputable def worstRisk {D Θ : Type*} (R : D → Θ → ℝ) (U : Set Θ) (d : D) : EReal :=
  ⨆ θ ∈ U, (R d θ : EReal)

/-- **Definition 3.** `d` is a robust design target: it is feasible and minimizes
`sup_{θ ∈ U} R(·; θ)` over the feasible set, `d ∈ argmin_{feas} sup_U R`. Neither set need be
finite, and nothing says that a target exists. -/
def IsRobustTarget {D Θ : Type*} (R : D → Θ → ℝ) (feas : Set D) (U : Set Θ) (d : D) : Prop :=
  d ∈ feas ∧ ∀ d' ∈ feas, worstRisk R U d ≤ worstRisk R U d'

/-! ### Theorem 4.5: robust selector -/

/-- Componentwise errors: each component of `a` is within the matching entry of `ε` of `b`. -/
def ErrLe (a b ε : Components) : Prop :=
  |a.G - b.G| ≤ ε.G ∧ |a.V - b.V| ≤ ε.V ∧ |a.Mde - b.Mde| ≤ ε.Mde ∧ |a.C - b.C| ≤ ε.C ∧
    |a.O - b.O| ≤ ε.O ∧ |a.E - b.E| ≤ ε.E

lemma mul_sub_le_of_abs {w x y e : ℝ} (hw : 0 ≤ w) (h : |x - y| ≤ e) :
    -(w * e) ≤ w * x - w * y ∧ w * x - w * y ≤ w * e := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> nlinarith

/-- **The error bound with `ε_T` of eq. (10).** [Nonnegative weights](hyp:hw) and
[componentwise errors](hyp:h) give [`|R̂ − R| ≤ ε_T`](goal), with `ε_T = risk w ε`. -/
theorem abs_risk_sub_le {w : Weights} (hw : w.Nonneg) {a b ε : Components} (h : ErrLe a b ε) :
    |risk w a - risk w b| ≤ risk w ε := by
  obtain ⟨hg, hv, hm, hc, ho, he⟩ := hw
  obtain ⟨eg, ev, em, ec, eo, ee⟩ := h
  have := mul_sub_le_of_abs hg eg
  have := mul_sub_le_of_abs hv ev
  have := mul_sub_le_of_abs hm em
  have := mul_sub_le_of_abs hc ec
  have := mul_sub_le_of_abs ho eo
  have := mul_sub_le_of_abs he ee
  unfold risk nonGeo
  rw [abs_le]
  constructor <;> linarith

section Selector

variable {ι Θ : Type*} [Fintype ι] [Nonempty ι] [Fintype Θ] [Nonempty Θ]

/-- The worst-case risk `Q(d) = max_θ R(d; θ)` over a finite nonempty `U`. -/
def robustRisk (R : ι → Θ → ℝ) (d : ι) : ℝ := Finset.univ.sup' Finset.univ_nonempty (R d)

/-- The optimal robust risk `Q⋆ = min_d Q(d)` over a finite nonempty catalog. -/
def optRisk (R : ι → Θ → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty (robustRisk R)

/-- The empirical shortlist `Ŝ_κ = {d : Q̂(d) ≤ min Q̂ + κ}` (eq. 12). -/
noncomputable def shortlist (Rhat : ι → Θ → ℝ) (κ : ℝ) : Finset ι :=
  Finset.univ.filter fun d => robustRisk Rhat d ≤ optRisk Rhat + κ

lemma optRisk_le (R : ι → Θ → ℝ) (d : ι) : optRisk R ≤ robustRisk R d :=
  Finset.inf'_le _ (Finset.mem_univ d)

omit [Fintype ι] [Nonempty ι] in
/-- Over a finite nonempty `U` [the extended-real worst case is `robustRisk`](goal). -/
lemma worstRisk_univ (R : ι → Θ → ℝ) (d : ι) : worstRisk R univ d = (robustRisk R d : EReal) := by
  unfold worstRisk robustRisk
  simp only [mem_univ, iSup_pos]
  refine le_antisymm
    (iSup_le fun θ => EReal.coe_le_coe_iff.2 (Finset.le_sup' _ (Finset.mem_univ θ))) ?_
  obtain ⟨θ, -, hθ⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Θ)) (R d)
  rw [hθ]
  exact le_iSup (fun θ => (R d θ : EReal)) θ

/-- **Definition 3, finite form.** Over a finite nonempty catalog and a finite nonempty ambiguity
set, [`d` is a robust design target iff `Q(d) = Q⋆`](goal), the form Theorem 4.5 uses. -/
theorem isRobustTarget_univ_iff (R : ι → Θ → ℝ) (d : ι) :
    IsRobustTarget R univ univ d ↔ robustRisk R d = optRisk R := by
  simp only [IsRobustTarget, mem_univ, true_and, forall_const, worstRisk_univ,
    EReal.coe_le_coe_iff]
  exact ⟨fun h => le_antisymm (Finset.le_inf' _ _ fun d' _ => h d') (optRisk_le R d),
    fun h d' => h ▸ optRisk_le R d'⟩

omit [Fintype ι] [Nonempty ι] in
/-- [A uniform error `ε` on the risks](hyp:h) gives [`|Q̂(d) − Q(d)| ≤ ε`](goal). -/
theorem abs_robustRisk_sub_le {R Rhat : ι → Θ → ℝ} {ε : ℝ} (h : ∀ d θ, |Rhat d θ - R d θ| ≤ ε)
    (d : ι) : |robustRisk Rhat d - robustRisk R d| ≤ ε := by
  unfold robustRisk
  rw [abs_le]
  constructor
  · have : Finset.univ.sup' Finset.univ_nonempty (R d) ≤
        Finset.univ.sup' Finset.univ_nonempty (Rhat d) + ε :=
      Finset.sup'_le _ _ fun θ _ => by
        have h1 := (abs_le.1 (h d θ)).1
        have h2 := Finset.le_sup' (Rhat d) (Finset.mem_univ θ)
        linarith
    linarith
  · have : Finset.univ.sup' Finset.univ_nonempty (Rhat d) ≤
        Finset.univ.sup' Finset.univ_nonempty (R d) + ε :=
      Finset.sup'_le _ _ fun θ _ => by
        have h1 := (abs_le.1 (h d θ)).2
        have h2 := Finset.le_sup' (R d) (Finset.mem_univ θ)
        linarith
    linarith

variable {R Rhat : ι → Θ → ℝ} {ε : ℝ}

omit [Fintype ι] [Nonempty ι] in
/-- **Eq. (11).** With [a uniform risk error `ε`](hyp:h) and
[an empirical minimizer `d̂`](hyp:hdhat), [`Q(d̂) − Q(d) ≤ 2ε`](goal) for every `d`, in particular
for the robust minimizer `d⋆` (the paper's statement; minimality of `d⋆` is not needed). -/
theorem excess_le (h : ∀ d θ, |Rhat d θ - R d θ| ≤ ε) {dhat : ι}
    (hdhat : ∀ d, robustRisk Rhat dhat ≤ robustRisk Rhat d) (dstar : ι) :
    robustRisk R dhat - robustRisk R dstar ≤ 2 * ε := by
  have h1 := abs_le.1 (abs_robustRisk_sub_le h dhat)
  have h2 := abs_le.1 (abs_robustRisk_sub_le h dstar)
  have h3 := hdhat dstar
  linarith

/-- Eq. (11) against `Q⋆`: [`Q(d̂) ≤ Q⋆ + 2ε`](goal). -/
theorem robustRisk_le_opt (h : ∀ d θ, |Rhat d θ - R d θ| ≤ ε) {dhat : ι}
    (hdhat : ∀ d, robustRisk Rhat dhat ≤ robustRisk Rhat d) :
    robustRisk R dhat ≤ optRisk R + 2 * ε := by
  obtain ⟨dstar, -, hstar⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι))
    (robustRisk R)
  have := excess_le h hdhat dstar
  unfold optRisk
  linarith

/-- **Exact recovery.** If [every non-optimal design is more than `2ε` above `Q⋆`](hyp:hsep)
(the margin `Δ_sep > 2ε`; vacuous when every design is optimal), then
[the empirical minimizer is robust-optimal](goal). -/
theorem robustRisk_eq_opt_of_sep (h : ∀ d θ, |Rhat d θ - R d θ| ≤ ε) {dhat : ι}
    (hdhat : ∀ d, robustRisk Rhat dhat ≤ robustRisk Rhat d)
    (hsep : ∀ d, robustRisk R d ≠ optRisk R → 2 * ε < robustRisk R d - optRisk R) :
    robustRisk R dhat = optRisk R := by
  by_contra hne
  have := hsep dhat hne
  have := robustRisk_le_opt h hdhat
  linarith

/-- **Shortlist regret.** [Every member of `Ŝ_κ`](hyp:hd) [has `Q(d) − Q⋆ ≤ κ + 2ε`](goal). -/
theorem shortlist_regret_le (h : ∀ d θ, |Rhat d θ - R d θ| ≤ ε) {κ : ℝ} {d : ι}
    (hd : d ∈ shortlist Rhat κ) : robustRisk R d - optRisk R ≤ κ + 2 * ε := by
  have hd' := (Finset.mem_filter.1 hd).2
  obtain ⟨dstar, -, hstar⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι))
    (robustRisk R)
  have h1 := abs_le.1 (abs_robustRisk_sub_le h d)
  have h2 := abs_le.1 (abs_robustRisk_sub_le h dstar)
  have h3 := optRisk_le Rhat dstar
  have h4 : optRisk R = robustRisk R dstar := hstar
  linarith

/-- **Shortlist coverage.** [Every robust-optimal design](hyp:hd) [lies in `Ŝ_{2ε}`](goal). -/
theorem mem_shortlist_of_opt (h : ∀ d θ, |Rhat d θ - R d θ| ≤ ε) {d : ι}
    (hd : robustRisk R d = optRisk R) : d ∈ shortlist Rhat (2 * ε) := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ d, ?_⟩
  obtain ⟨dh, -, hh⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι))
    (robustRisk Rhat)
  have h1 := abs_le.1 (abs_robustRisk_sub_le h d)
  have h2 := abs_le.1 (abs_robustRisk_sub_le h dh)
  have h3 := optRisk_le R dh
  have h4 : optRisk Rhat = robustRisk Rhat dh := hh
  linarith

/-- [Some robust-optimal design lies in `Ŝ_{2ε}`](goal). -/
theorem exists_opt_mem_shortlist (h : ∀ d θ, |Rhat d θ - R d θ| ≤ ε) :
    ∃ d ∈ shortlist Rhat (2 * ε), robustRisk R d = optRisk R := by
  obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι)) (robustRisk R)
  exact ⟨d, mem_shortlist_of_opt h hd.symm, hd.symm⟩

/-- **Theorem 4.5.** For finite nonempty `Dcat` (`ι`) and `U` (`Θ`), [nonnegative
weights](hyp:hw) and [componentwise uniform errors `ε`](hyp:herr), with `ε_T = risk w ε`:
[`|R̂ − R| ≤ ε_T`; for an empirical minimizer `d̂`, `Q(d̂) ≤ Q⋆ + 2ε_T`; `d̂` is robust-optimal
under a margin above `2ε_T`; every `d ∈ Ŝ_κ` has `Q(d) − Q⋆ ≤ κ + 2ε_T`; and every robust-optimal
design lies in `Ŝ_{2ε_T}`](goal). -/
theorem robustSelector {w : Weights} (hw : w.Nonneg) {x xhat : ι → Θ → Components}
    {εc : Components} (herr : ∀ d θ, ErrLe (xhat d θ) (x d θ) εc) {dhat : ι}
    (hdhat : ∀ d, robustRisk (fun d θ => risk w (xhat d θ)) dhat ≤
      robustRisk (fun d θ => risk w (xhat d θ)) d) :
    (∀ d θ, |risk w (xhat d θ) - risk w (x d θ)| ≤ risk w εc) ∧
    robustRisk (fun d θ => risk w (x d θ)) dhat ≤
      optRisk (fun d θ => risk w (x d θ)) + 2 * risk w εc ∧
    ((∀ d, robustRisk (fun d θ => risk w (x d θ)) d ≠ optRisk (fun d θ => risk w (x d θ)) →
        2 * risk w εc < robustRisk (fun d θ => risk w (x d θ)) d -
          optRisk (fun d θ => risk w (x d θ))) →
      robustRisk (fun d θ => risk w (x d θ)) dhat = optRisk (fun d θ => risk w (x d θ))) ∧
    (∀ κ, ∀ d ∈ shortlist (fun d θ => risk w (xhat d θ)) κ,
      robustRisk (fun d θ => risk w (x d θ)) d - optRisk (fun d θ => risk w (x d θ)) ≤
        κ + 2 * risk w εc) ∧
    (∀ d, robustRisk (fun d θ => risk w (x d θ)) d = optRisk (fun d θ => risk w (x d θ)) →
      d ∈ shortlist (fun d θ => risk w (xhat d θ)) (2 * risk w εc)) := by
  have h : ∀ d θ, |risk w (xhat d θ) - risk w (x d θ)| ≤ risk w εc :=
    fun d θ => abs_risk_sub_le hw (herr d θ)
  exact ⟨h, robustRisk_le_opt h hdhat, robustRisk_eq_opt_of_sep h hdhat,
    fun _ _ hd => shortlist_regret_le h hd, fun _ hd => mem_shortlist_of_opt h hd⟩

end Selector

end ExperimentLib.ShekharHoward
