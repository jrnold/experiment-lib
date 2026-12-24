module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Process.Stopping

/-!
# Optional stopping for Bayes factors with general data

Deng, Lu & Chen (arXiv:1602.05549v1), Theorem 1 and equations (1), (2), and (5) to (8), for
arbitrary data and arbitrary, possibly unbounded, stopping times.

`P₀` and `P₁` are the laws of the whole data path under `H₀` and `H₁`, and `ℱ t` is the
information in the data `𝐗_t` seen by time `t`. The Bayes factor `B t` is any version of the
likelihood ratio of `P₁` to `P₀` on `ℱ t` (`IsBayesFactor`). It exists as soon as `P₁ ≪ P₀` on
each `ℱ t`, and it is `q_t(𝐗_t)/p_t(𝐗_t)` when the data have densities. The posterior is taken
under `jointLaw ρ P₀ P₁`, the law of the pair (which hypothesis holds, data path) when `H₁` has
prior probability `ρ`.

## Main definitions

* `IsBayesFactor`: a Bayes factor process along a filtration.
* `jointLaw`: the joint law of the hypothesis and the data.
* `postOddsAt`: the posterior odds `ρ/(1 − ρ) · BF_τ`.
* `firstTime`: the first time one of a sequence of events happens, `⊤` if none does.

## Main results

* `isBayesFactor_rnDeriv`, `isBayesFactor_density`: Bayes factors exist and are density ratios.
* `IsBayesFactor.change_of_measure`: `P₁(A, τ < ∞) = E₀[BF_τ; A, τ < ∞]` for `A ∈ ℱ_τ`.
* `IsBayesFactor.integral_stopped`: `E₁[f] = E₀[f BF_τ]` for `ℱ_τ`-measurable `f`.
* `IsBayesFactor.posterior_eq`: `P(H₁ | PostOdds_τ) = PostOdds_τ/(1 + PostOdds_τ)`.
* `IsBayesFactor.posterior_odds_eq`: equation (2), the ratio of the two posteriors.
* `IsBayesFactor.fdr_le`: rejecting when `PostOdds_τ ≥ K` has false discovery rate at most
  `1/(1 + K)`.
* `isStoppingTime_firstTime`: Example 1, optional stopping, with or without a horizon.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal

namespace ExperimentLib
namespace DengLuChen

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `B` is a [Bayes factor process](goal): `B t` is a function of the data seen by time `t`, and
it is the likelihood ratio of `P₁` to `P₀` on those data, `P₁(A) = E₀[1_A B t]` for `A ∈ ℱ t`. -/
structure IsBayesFactor (ℱ : Filtration ℕ mΩ) (P₀ P₁ : Measure Ω) (B : ℕ → Ω → ℝ) : Prop where
  /-- `B t` is a function of the data seen by time `t`. -/
  measurable : ∀ t, Measurable[ℱ t] (B t)
  /-- Likelihood ratios are nonnegative. -/
  nonneg : ∀ t ω, 0 ≤ B t ω
  /-- The likelihood ratio identity on the data seen by time `t`. -/
  measure_eq : ∀ t A, MeasurableSet[ℱ t] A → P₁ A = ∫⁻ ω in A, ENNReal.ofReal (B t ω) ∂P₀

/-- If `P₁ ≪ P₀` on the data seen by each time `t`, the Radon–Nikodym derivatives form a Bayes
factor process. -/
theorem isBayesFactor_rnDeriv {ℱ : Filtration ℕ mΩ} {P₀ P₁ : Measure Ω} [IsFiniteMeasure P₀]
    [IsFiniteMeasure P₁] (hac : ∀ t, P₁.trim (ℱ.le t) ≪ P₀.trim (ℱ.le t)) :
    IsBayesFactor ℱ P₀ P₁
      (fun t ω => ((P₁.trim (ℱ.le t)).rnDeriv (P₀.trim (ℱ.le t)) ω).toReal) where
  measurable t := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  nonneg _ _ := ENNReal.toReal_nonneg
  measure_eq t A hA := by
    have hm : Measurable[ℱ t] fun ω => ENNReal.ofReal
        ((P₁.trim (ℱ.le t)).rnDeriv (P₀.trim (ℱ.le t)) ω).toReal :=
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.ennreal_ofReal
    rw [← setLIntegral_trim (ℱ.le t) hm hA, ← trim_measurableSet_eq (ℱ.le t) hA,
      ← Measure.setLIntegral_rnDeriv (hac t)]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [Measure.rnDeriv_lt_top (P₁.trim (ℱ.le t)) (P₀.trim (ℱ.le t))] with ω hω
    rw [ENNReal.ofReal_toReal hω.ne]

/-- **The Bayes factor as printed**, `BF_t = P(𝐗_t | H₁)/P(𝐗_t | H₀)`. Suppose `ℱ t` is the
information in the data `D t`, which have densities `p t` under `H₀` and `q t` under `H₁` with
respect to a common measure, and `q t = 0` wherever `p t = 0`. Then `q t (D t)/p t (D t)` is a
Bayes factor process. -/
theorem isBayesFactor_density {ℱ : Filtration ℕ mΩ} {P₀ P₁ : Measure Ω} {E : ℕ → Type*}
    [∀ t, MeasurableSpace (E t)] {D : ∀ t, Ω → E t} (hD : ∀ t, Measurable (D t))
    (hℱ : ∀ t, ℱ t = MeasurableSpace.comap (D t) inferInstance) {ν : ∀ t, Measure (E t)}
    {p q : ∀ t, E t → ℝ} (hp : ∀ t, Measurable (p t)) (hq : ∀ t, Measurable (q t))
    (hp0 : ∀ t x, 0 ≤ p t x) (hq0 : ∀ t x, 0 ≤ q t x)
    (hac : ∀ t, ∀ᵐ x ∂ν t, p t x = 0 → q t x = 0)
    (hP₀ : ∀ t, P₀.map (D t) = (ν t).withDensity fun x => ENNReal.ofReal (p t x))
    (hP₁ : ∀ t, P₁.map (D t) = (ν t).withDensity fun x => ENNReal.ofReal (q t x)) :
    IsBayesFactor ℱ P₀ P₁ (fun t ω => q t (D t ω) / p t (D t ω)) where
  measurable t := by
    rw [hℱ t]
    exact ((hq t).div (hp t)).comp (comap_measurable (D t))
  nonneg t ω := div_nonneg (hq0 t _) (hp0 t _)
  measure_eq t A hA := by
    rw [hℱ t] at hA
    obtain ⟨S, hS, rfl⟩ := hA
    have hm : Measurable fun x => ENNReal.ofReal (q t x / p t x) :=
      ((hq t).div (hp t)).ennreal_ofReal
    rw [← Measure.map_apply (hD t) hS, hP₁ t, withDensity_apply _ hS,
      ← setLIntegral_map hS hm (hD t), hP₀ t,
      setLIntegral_withDensity_eq_setLIntegral_mul _ (hp t).ennreal_ofReal hm hS]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hac t] with x hx
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hp0 t x)]
    congr 1
    by_cases h0 : p t x = 0
    · simp [h0, hx h0]
    · field_simp

theorem integral_withDensity_ofReal {X : Type*} {m : MeasurableSpace X} {μ : Measure X}
    {L f : X → ℝ} (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) :
    ∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (L x)) = ∫ x, f x * L x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hL.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (h0 x), mul_comm]

namespace IsBayesFactor

variable {ℱ : Filtration ℕ mΩ} {P₀ P₁ : Measure Ω} {B : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}

/-- Where `τ = t`, a process stopped at `τ` takes its value at `t`. -/
theorem _root_.ExperimentLib.DengLuChen.stoppedValue_of_eq {B : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}
    {ω : Ω} {t : ℕ} (h : τ ω = t) : stoppedValue B τ ω = B t ω := by
  rw [stoppedValue, h]; rfl

/-- `BF_τ` is a function of the data seen at `τ`. -/
theorem measurable_stopped (h : IsBayesFactor ℱ P₀ P₁ B) (hτ : IsStoppingTime ℱ τ) :
    Measurable[hτ.measurableSpace] (stoppedValue B τ) :=
  measurable_stoppedValue (StronglyAdapted.isStronglyProgressive_of_discrete
    fun t => (h.measurable t).stronglyMeasurable) hτ

theorem stopped_nonneg (h : IsBayesFactor ℱ P₀ P₁ B) (ω : Ω) : 0 ≤ stoppedValue B τ ω :=
  h.nonneg _ _

/-- **Change of measure at a stopping time.** For every event `A` decided by the data seen at
`τ`, `P₁(A, τ < ∞) = E₀[BF_τ; A, τ < ∞]`. Nothing is assumed about `τ` being finite, and nothing
about how the observations depend on each other. -/
theorem change_of_measure (h : IsBayesFactor ℱ P₀ P₁ B) (hτ : IsStoppingTime ℱ τ) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    P₁ (A ∩ {ω | τ ω ≠ ⊤})
      = ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤}, ENNReal.ofReal (stoppedValue B τ ω) ∂P₀ := by
  set S : ℕ → Set Ω := fun t => A ∩ {ω | τ ω = t} with hS
  have hSt (t : ℕ) : MeasurableSet[ℱ t] (S t) :=
    (hτ.measurableSet_inter_eq_iff A t).mp (hA.inter (hτ.measurableSet_eq_of_countable' t))
  have hSm (t : ℕ) : MeasurableSet (S t) := ℱ.le t _ (hSt t)
  have hdisj : Pairwise (Disjoint on S) := fun _ _ hij =>
    Set.disjoint_left.2 fun _ hi hj => hij (WithTop.coe_injective (hi.2.symm.trans hj.2))
  have hU : A ∩ {ω | τ ω ≠ ⊤} = ⋃ t, S t := by
    ext ω
    simp only [hS, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hAω, hne⟩ => ?_, fun ⟨t, hAω, ht⟩ => ⟨hAω, by simp [ht]⟩⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
    exact ⟨t, hAω, ht.symm⟩
  rw [hU, measure_iUnion hdisj hSm, lintegral_iUnion hSm hdisj]
  refine tsum_congr fun t => ?_
  rw [h.measure_eq t _ (hSt t)]
  refine setLIntegral_congr_fun (hSm t) fun ω hω => ?_
  rw [stoppedValue_of_eq hω.2]

theorem measure_eq_stopped (h : IsBayesFactor ℱ P₀ P₁ B) (hτ : IsStoppingTime ℱ τ)
    (h₀ : ∀ᵐ ω ∂P₀, τ ω ≠ ⊤) (h₁ : ∀ᵐ ω ∂P₁, τ ω ≠ ⊤) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    P₁ A = ∫⁻ ω in A, ENNReal.ofReal (stoppedValue B τ ω) ∂P₀ := by
  have e₀ : (A ∩ {ω | τ ω ≠ ⊤} : Set Ω) =ᵐ[P₀] A := by
    filter_upwards [h₀] with ω hω
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hω⟩⟩
  have e₁ : (A ∩ {ω | τ ω ≠ ⊤} : Set Ω) =ᵐ[P₁] A := by
    filter_upwards [h₁] with ω hω
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hω⟩⟩
  rw [← measure_congr e₁, h.change_of_measure hτ hA, setLIntegral_congr e₀]

/-- **Theorem 1, likelihood-ratio form.** `BF_τ` is the likelihood ratio of `P₁` to `P₀` on the
data seen at `τ`: for every `ℱ_τ`-measurable `f`, `E₁[f] = E₀[f BF_τ]`. -/
theorem integral_stopped (h : IsBayesFactor ℱ P₀ P₁ B) (hτ : IsStoppingTime ℱ τ)
    (h₀ : ∀ᵐ ω ∂P₀, τ ω ≠ ⊤) (h₁ : ∀ᵐ ω ∂P₁, τ ω ≠ ⊤) {f : Ω → ℝ}
    (hf : Measurable[hτ.measurableSpace] f) :
    ∫ ω, f ω ∂P₁ = ∫ ω, f ω * stoppedValue B τ ω ∂P₀ := by
  have hle := hτ.measurableSpace_le
  have hB := h.measurable_stopped hτ
  have htrim : P₁.trim hle
      = (P₀.trim hle).withDensity fun ω => ENNReal.ofReal (stoppedValue B τ ω) := by
    refine @Measure.ext _ hτ.measurableSpace _ _ fun A hA => ?_
    rw [trim_measurableSet_eq hle hA, withDensity_apply _ hA,
      setLIntegral_trim hle hB.ennreal_ofReal hA]
    exact h.measure_eq_stopped hτ h₀ h₁ hA
  have hfB : Measurable[hτ.measurableSpace] fun ω => f ω * stoppedValue B τ ω := hf.mul hB
  rw [integral_trim hle hf.stronglyMeasurable, htrim, integral_trim hle hfB.stronglyMeasurable]
  exact @integral_withDensity_ofReal Ω hτ.measurableSpace _ _ _ hB fun ω => h.stopped_nonneg ω

theorem integrable_stopped [IsFiniteMeasure P₁] (h : IsBayesFactor ℱ P₀ P₁ B)
    (hτ : IsStoppingTime ℱ τ) (h₀ : ∀ᵐ ω ∂P₀, τ ω ≠ ⊤) (h₁ : ∀ᵐ ω ∂P₁, τ ω ≠ ⊤) :
    Integrable (stoppedValue B τ) P₀ := by
  refine ⟨((h.measurable_stopped hτ).mono hτ.measurableSpace_le le_rfl).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => h.stopped_nonneg ω),
    ← setLIntegral_univ, ← h.measure_eq_stopped hτ h₀ h₁ MeasurableSet.univ]
  exact measure_lt_top _ _

/-- If `BF_τ = K` on an event `A` decided by the data seen at `τ`, then
`P₁(A, τ < ∞) = K P₀(A, τ < ∞)`. -/
theorem measureReal_eq_mul (h : IsBayesFactor ℱ P₀ P₁ B) (hτ : IsStoppingTime ℱ τ) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) {K : ℝ}
    (hK : ∀ ω ∈ A ∩ {ω | τ ω ≠ ⊤}, stoppedValue B τ ω = K) :
    P₁.real (A ∩ {ω | τ ω ≠ ⊤}) = K * P₀.real (A ∩ {ω | τ ω ≠ ⊤}) := by
  rcases (A ∩ {ω | τ ω ≠ ⊤}).eq_empty_or_nonempty with he | ⟨ω₀, hω₀⟩
  · simp [he]
  have hK0 : 0 ≤ K := by rw [← hK ω₀ hω₀]; exact h.stopped_nonneg ω₀
  have hm : MeasurableSet (A ∩ {ω | τ ω ≠ ⊤}) :=
    (hτ.measurableSpace_le A hA).inter hτ.measurableSet_eq_top.compl
  rw [measureReal_def, h.change_of_measure hτ hA,
    setLIntegral_congr_fun hm fun ω hω => by rw [hK ω hω], setLIntegral_const,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0, measureReal_def]

/-- **Equation (5).** For a stopping time that is finite almost surely,
`P(BF_τ = K | H₁) = K P(BF_τ = K | H₀)` for every `K`; where the denominator is not zero this is
the printed ratio. -/
theorem atom_eq (h : IsBayesFactor ℱ P₀ P₁ B) (hτ : IsStoppingTime ℱ τ)
    (h₀ : ∀ᵐ ω ∂P₀, τ ω ≠ ⊤) (h₁ : ∀ᵐ ω ∂P₁, τ ω ≠ ⊤) (K : ℝ) :
    P₁.real {ω | stoppedValue B τ ω = K} = K * P₀.real {ω | stoppedValue B τ ω = K} ∧
    (P₀.real {ω | stoppedValue B τ ω = K} ≠ 0 →
      P₁.real {ω | stoppedValue B τ ω = K} / P₀.real {ω | stoppedValue B τ ω = K} = K) := by
  have hA : MeasurableSet[hτ.measurableSpace] {ω | stoppedValue B τ ω = K} :=
    h.measurable_stopped hτ (measurableSet_singleton K)
  have key := h.measureReal_eq_mul hτ hA (K := K) fun ω hω => hω.1
  have e {μ : Measure Ω} (hμ : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
      μ.real ({ω | stoppedValue B τ ω = K} ∩ {ω | τ ω ≠ ⊤})
        = μ.real {ω | stoppedValue B τ ω = K} :=
    measureReal_congr (by
      filter_upwards [hμ] with ω hω
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, hω⟩⟩)
  rw [e h₀, e h₁] at key
  exact ⟨key, fun hne => by rw [key, mul_div_cancel_right₀ _ hne]⟩

/-- **Equation (7).** For each `t`, `P₁(BF_t = K, τ = t) = K P₀(BF_t = K, τ = t)`. The stopping
time need not be finite. -/
theorem atom_time_eq (h : IsBayesFactor ℱ P₀ P₁ B) (hτ : IsStoppingTime ℱ τ) (t : ℕ) (K : ℝ) :
    P₁.real {ω | B t ω = K ∧ τ ω = t} = K * P₀.real {ω | B t ω = K ∧ τ ω = t} := by
  have hA : MeasurableSet[hτ.measurableSpace] ({ω | stoppedValue B τ ω = K} ∩ {ω | τ ω = t}) :=
    (h.measurable_stopped hτ (measurableSet_singleton K)).inter
      (hτ.measurableSet_eq_of_countable' t)
  have e : {ω | stoppedValue B τ ω = K} ∩ {ω | τ ω = t} ∩ {ω | τ ω ≠ ⊤}
      = {ω | B t ω = K ∧ τ ω = t} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hb, ht⟩, -⟩
      exact ⟨by rwa [stoppedValue_of_eq ht] at hb, ht⟩
    · rintro ⟨hb, ht⟩
      exact ⟨⟨by rwa [stoppedValue_of_eq ht], ht⟩, by simp [ht]⟩
  have key := h.measureReal_eq_mul hτ hA (K := K) fun ω hω => hω.1.1
  rwa [e] at key

/-- **Equation (8).** For each `t` with `P₀(BF_τ = K, τ = t) ≠ 0`,
`P₁(BF_τ = K, τ = t)/P₀(BF_τ = K, τ = t) = K`. -/
theorem atom_time_ratio (h : IsBayesFactor ℱ P₀ P₁ B) (hτ : IsStoppingTime ℱ τ) (t : ℕ) (K : ℝ)
    (hne : P₀.real {ω | stoppedValue B τ ω = K ∧ τ ω = t} ≠ 0) :
    P₁.real {ω | stoppedValue B τ ω = K ∧ τ ω = t}
      / P₀.real {ω | stoppedValue B τ ω = K ∧ τ ω = t} = K := by
  have e : {ω | stoppedValue B τ ω = K ∧ τ ω = t} = {ω | B t ω = K ∧ τ ω = t} := by
    ext ω
    simp only [mem_ofPred_eq]
    refine and_congr_left fun ht => ?_
    rw [stoppedValue_of_eq ht]
  rw [e] at hne ⊢
  rw [h.atom_time_eq hτ t K, mul_div_cancel_right₀ _ hne]

/-- **Equation (6), fixed horizon.** `P₁(BF_t = K) = K P₀(BF_t = K)` for every fixed `t`. -/
theorem atom_fixed_eq (h : IsBayesFactor ℱ P₀ P₁ B) (t : ℕ) (K : ℝ) :
    P₁.real {ω | B t ω = K} = K * P₀.real {ω | B t ω = K} := by
  have := h.atom_time_eq (isStoppingTime_const ℱ t) t K
  simpa using this

end IsBayesFactor

/-! ### The posterior -/

/-- The [joint law](goal) of the hypothesis (`true` for `H₁`) and the data path, when `H₁` has
prior probability `ρ`. -/
noncomputable def jointLaw (ρ : ℝ) (P₀ P₁ : Measure Ω) : Measure (Bool × Ω) :=
  ENNReal.ofReal ρ • P₁.map (Prod.mk true) + ENNReal.ofReal (1 - ρ) • P₀.map (Prod.mk false)

/-- The [posterior odds at `τ`](goal), `PostOdds_τ = ρ/(1 − ρ) · BF_τ`. -/
noncomputable def postOddsAt (ρ : ℝ) (B : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) (ω : Ω) : ℝ :=
  ρ / (1 - ρ) * stoppedValue B τ ω

/-- The indicator of [the hypothesis `b`](goal) (`true` for `H₁`, `false` for `H₀`). -/
noncomputable def hyp (b : Bool) : Bool × Ω → ℝ := {x : Bool × Ω | x.1 = b}.indicator 1

variable {P₀ P₁ : Measure Ω} {ρ : ℝ}

theorem jointLaw_apply {S : Set (Bool × Ω)} (hS : MeasurableSet S) :
    jointLaw ρ P₀ P₁ S = ENNReal.ofReal ρ * P₁ (Prod.mk true ⁻¹' S)
      + ENNReal.ofReal (1 - ρ) * P₀ (Prod.mk false ⁻¹' S) := by
  simp only [jointLaw, add_apply, smul_apply, smul_eq_mul]
  rw [Measure.map_apply measurable_prodMk_left hS, Measure.map_apply measurable_prodMk_left hS]

theorem isProbabilityMeasure_jointLaw [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) : IsProbabilityMeasure (jointLaw ρ P₀ P₁) := by
  constructor
  rw [jointLaw_apply MeasurableSet.univ]
  simp only [preimage_univ, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hρ₀ (by linarith)]
  simp

theorem integral_jointLaw (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {F : Bool × Ω → ℝ} (hF : Measurable F)
    (h₁ : Integrable (fun ω => F (true, ω)) P₁) (h₀ : Integrable (fun ω => F (false, ω)) P₀) :
    ∫ x, F x ∂jointLaw ρ P₀ P₁
      = ρ * ∫ ω, F (true, ω) ∂P₁ + (1 - ρ) * ∫ ω, F (false, ω) ∂P₀ := by
  have i₁ : Integrable F (P₁.map (Prod.mk true)) :=
    (integrable_map_measure hF.aestronglyMeasurable measurable_prodMk_left.aemeasurable).2 h₁
  have i₀ : Integrable F (P₀.map (Prod.mk false)) :=
    (integrable_map_measure hF.aestronglyMeasurable measurable_prodMk_left.aemeasurable).2 h₀
  rw [jointLaw, integral_add_measure (i₁.smul_measure ENNReal.ofReal_ne_top)
      (i₀.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_map measurable_prodMk_left.aemeasurable hF.aestronglyMeasurable,
    integral_map measurable_prodMk_left.aemeasurable hF.aestronglyMeasurable,
    ENNReal.toReal_ofReal hρ₀, ENNReal.toReal_ofReal (by linarith)]
  simp

theorem measurable_hyp (b : Bool) : Measurable (hyp (Ω := Ω) b) :=
  measurable_one.indicator (measurable_fst (measurableSet_singleton b))

namespace IsBayesFactor

variable {ℱ : Filtration ℕ mΩ} {B : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}

theorem postOddsAt_nonneg (h : IsBayesFactor ℱ P₀ P₁ B) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (ω : Ω) :
    0 ≤ postOddsAt ρ B τ ω :=
  mul_nonneg (div_nonneg hρ₀ (by linarith)) (h.stopped_nonneg ω)

theorem measurable_postOddsAt (h : IsBayesFactor ℱ P₀ P₁ B) (hτ : IsStoppingTime ℱ τ) :
    Measurable[hτ.measurableSpace] (postOddsAt ρ B τ) :=
  (h.measurable_stopped hτ).const_mul _

/-- The posterior probability of `H₁` given any information `G` that determines `PostOdds_τ` and
is itself determined by the data seen at `τ` is `PostOdds_τ/(1 + PostOdds_τ)`. -/
theorem posterior_of_le {Ω : Type*} {G mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P₀ P₁ : Measure Ω} {B : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {ρ : ℝ} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (h : IsBayesFactor ℱ P₀ P₁ B) (hτ : IsStoppingTime ℱ τ)
    (h₀ : ∀ᵐ ω ∂P₀, τ ω ≠ ⊤) (h₁ : ∀ᵐ ω ∂P₁, τ ω ≠ ⊤) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hG : G ≤ hτ.measurableSpace) (hO : Measurable[G] (postOddsAt ρ B τ)) :
    (jointLaw ρ P₀ P₁)[hyp true | G.comap Prod.snd] =ᵐ[jointLaw ρ P₀ P₁]
      fun x => postOddsAt ρ B τ x.2 / (1 + postOddsAt ρ B τ x.2) := by
  have hJ : IsProbabilityMeasure (jointLaw ρ P₀ P₁) := isProbabilityMeasure_jointLaw hρ₀ hρ₁.le
  set O := postOddsAt ρ B τ with hOdef
  have hO0 : ∀ ω, 0 ≤ O ω := h.postOddsAt_nonneg hρ₀ hρ₁
  set g : Ω → ℝ := fun ω => O ω / (1 + O ω) with hg
  have hgG : Measurable[G] g := hO.div (measurable_const.add hO)
  have hgτ : Measurable[hτ.measurableSpace] g := hgG.mono hG le_rfl
  have hGm : G ≤ mΩ := hG.trans hτ.measurableSpace_le
  have hgm : Measurable g := hgG.mono hGm le_rfl
  have hg01 : ∀ ω, ‖g ω‖ ≤ 1 := fun ω => by
    have : 0 < 1 + O ω := by linarith [hO0 ω]
    rw [Real.norm_of_nonneg (div_nonneg (hO0 ω) this.le), div_le_one this]
    linarith
  have hle : G.comap (Prod.snd : Bool × Ω → Ω) ≤ Prod.instMeasurableSpace := by
    rintro _ ⟨A, hA, rfl⟩
    exact measurable_snd (hGm A hA)
  have bdd {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
      (hb : ∀ ω, ‖f ω‖ ≤ 1) : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hind {A : Set Ω} {f : Ω → ℝ} (hb : ∀ ω, ‖f ω‖ ≤ 1) (ω : Ω) : ‖A.indicator f ω‖ ≤ 1 :=
    (norm_indicator_le_norm_self f ω).trans (hb ω)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hle ?_ (fun _ _ _ => ?_) ?_ ?_
  · refine Integrable.of_bound (measurable_hyp true).aestronglyMeasurable 1
      (ae_of_all _ fun x => ?_)
    exact (norm_indicator_le_norm_self _ x).trans (by simp)
  · exact (Integrable.of_bound (hgm.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun x => hg01 x.2)).integrableOn
  · rintro _ ⟨A, hA, rfl⟩ -
    have hAm : MeasurableSet A := hGm A hA
    have hAτ : MeasurableSet[hτ.measurableSpace] A := hG A hA
    have hSm : MeasurableSet (Prod.snd ⁻¹' A : Set (Bool × Ω)) := measurable_snd hAm
    have hgs : Measurable fun x : Bool × Ω => g x.2 := hgm.comp measurable_snd
    change ∫ x in _, g (Prod.snd x) ∂_ = _
    rw [← integral_indicator hSm, ← integral_indicator hSm]
    have e1 : ∀ (b : Bool) (ω : Ω),
        (Prod.snd ⁻¹' A : Set (Bool × Ω)).indicator (fun x => g x.2) (b, ω) = A.indicator g ω :=
      fun _ _ => rfl
    have e2 : ∀ (b : Bool) (ω : Ω),
        (Prod.snd ⁻¹' A : Set (Bool × Ω)).indicator (hyp true) (b, ω)
          = if b then A.indicator 1 ω else 0 :=
      fun b ω => by
        by_cases hω : ω ∈ A
        · have hm : (b, ω) ∈ (Prod.snd ⁻¹' A : Set (Bool × Ω)) := hω
          rw [indicator_of_mem hm, indicator_of_mem hω]
          cases b <;> simp [indicator, hyp]
        · have hm : (b, ω) ∉ (Prod.snd ⁻¹' A : Set (Bool × Ω)) := hω
          rw [indicator_of_notMem hm, indicator_of_notMem hω]
          cases b <;> rfl
    have hone : ∀ ω : Ω, ‖(1 : Ω → ℝ) ω‖ ≤ 1 := fun ω => by simp
    have hAg : Measurable (A.indicator g) := hgm.indicator hAm
    have hA1 : Measurable (A.indicator (1 : Ω → ℝ)) := measurable_one.indicator hAm
    rw [integral_jointLaw hρ₀ hρ₁.le (hgs.indicator hSm)
        (by simp only [e1]; exact bdd hAg (hind hg01))
        (by simp only [e1]; exact bdd hAg (hind hg01)),
      integral_jointLaw hρ₀ hρ₁.le ((measurable_hyp true).indicator hSm)
        (by simp only [e2, ite_true]; exact bdd hA1 (hind hone))
        (by simp [e2])]
    simp only [e1, e2, ite_true, Bool.false_eq_true, ite_false, integral_zero,
      mul_zero, add_zero]
    have h1τ : Measurable[hτ.measurableSpace] (1 : Ω → ℝ) :=
      @measurable_const ℝ Ω _ hτ.measurableSpace 1
    rw [h.integral_stopped hτ h₀ h₁ (hgτ.indicator hAτ),
      h.integral_stopped hτ h₀ h₁ (h1τ.indicator hAτ), ← integral_const_mul,
      ← integral_const_mul, ← integral_const_mul]
    have hB := h.integrable_stopped hτ h₀ h₁
    have i1 : Integrable (fun ω => ρ * (A.indicator g ω * stoppedValue B τ ω)) P₀ :=
      (hB.bdd_mul hAg.aestronglyMeasurable (ae_of_all _ (hind hg01))).const_mul ρ
    have i2 : Integrable (fun ω => (1 - ρ) * A.indicator g ω) P₀ :=
      (bdd hAg (hind hg01)).const_mul _
    rw [← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ A
    · simp only [indicator_of_mem hω, Pi.one_apply, one_mul]
      have hpos : 0 < 1 + O ω := by linarith [hO0 ω]
      have hr : (1 - ρ) * O ω = ρ * stoppedValue B τ ω := by
        have : (1 - ρ) ≠ 0 := by linarith
        simp only [hOdef, postOddsAt]
        field_simp
      have : g ω * (1 + O ω) = O ω := div_mul_cancel₀ _ hpos.ne'
      calc ρ * (g ω * stoppedValue B τ ω) + (1 - ρ) * g ω
          = g ω * (ρ * stoppedValue B τ ω) + (1 - ρ) * g ω := by ring
        _ = (1 - ρ) * (g ω * (1 + O ω)) := by rw [← hr]; ring
        _ = ρ * stoppedValue B τ ω := by rw [this, hr]
    · simp [indicator_of_notMem hω]
  · have : Measurable[G.comap Prod.snd] fun x : Bool × Ω => g x.2 :=
      hgG.comp (comap_measurable Prod.snd)
    exact this.stronglyMeasurable.aestronglyMeasurable

/-- The posterior probability of `H₀`, under the hypotheses of `posterior_of_le`, is
`1/(1 + PostOdds_τ)`. -/
theorem posterior_null_of_le {Ω : Type*} {G mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P₀ P₁ : Measure Ω} {B : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {ρ : ℝ} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (h : IsBayesFactor ℱ P₀ P₁ B) (hτ : IsStoppingTime ℱ τ)
    (h₀ : ∀ᵐ ω ∂P₀, τ ω ≠ ⊤) (h₁ : ∀ᵐ ω ∂P₁, τ ω ≠ ⊤) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hG : G ≤ hτ.measurableSpace) (hO : Measurable[G] (postOddsAt ρ B τ)) :
    (jointLaw ρ P₀ P₁)[hyp false | G.comap Prod.snd] =ᵐ[jointLaw ρ P₀ P₁]
      fun x => 1 / (1 + postOddsAt ρ B τ x.2) := by
  have hJ : IsProbabilityMeasure (jointLaw ρ P₀ P₁) := isProbabilityMeasure_jointLaw hρ₀ hρ₁.le
  have hle : G.comap (Prod.snd : Bool × Ω → Ω) ≤ Prod.instMeasurableSpace := by
    rintro _ ⟨A, hA, rfl⟩
    exact measurable_snd (hτ.measurableSpace_le _ (hG A hA))
  have e : (hyp false : Bool × Ω → ℝ) = (fun _ => (1 : ℝ)) - hyp true := by
    funext ⟨b, ω⟩
    cases b <;> simp [hyp, indicator]
  have hi : Integrable (hyp true : Bool × Ω → ℝ) (jointLaw ρ P₀ P₁) :=
    Integrable.of_bound (measurable_hyp true).aestronglyMeasurable 1 (ae_of_all _ fun x =>
      (norm_indicator_le_norm_self _ x).trans (by simp))
  rw [e]
  filter_upwards [condExp_sub (integrable_const (1 : ℝ)) hi (G.comap Prod.snd),
    h.posterior_of_le hτ h₀ h₁ hρ₀ hρ₁ hG hO] with x hx hx1
  rw [hx, Pi.sub_apply, hx1, condExp_const hle]
  have : 0 < 1 + postOddsAt ρ B τ x.2 := by linarith [h.postOddsAt_nonneg (τ := τ) hρ₀ hρ₁ x.2]
  field_simp
  ring

/-- **Theorem 1.** For a stopping time that is finite almost surely, the posterior probabilities
of `H₁` and `H₀` given the value of `PostOdds_τ` are `PostOdds_τ/(1 + PostOdds_τ)` and
`1/(1 + PostOdds_τ)`: the reported odds keep their interpretation under optional stopping. The
data may be continuous and dependent, and `τ` unbounded. -/
theorem posterior_eq [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h : IsBayesFactor ℱ P₀ P₁ B) (hτ : IsStoppingTime ℱ τ) (h₀ : ∀ᵐ ω ∂P₀, τ ω ≠ ⊤)
    (h₁ : ∀ᵐ ω ∂P₁, τ ω ≠ ⊤) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ((jointLaw ρ P₀ P₁)[hyp true |
        MeasurableSpace.comap (fun x : Bool × Ω => postOddsAt ρ B τ x.2) inferInstance]
      =ᵐ[jointLaw ρ P₀ P₁] fun x => postOddsAt ρ B τ x.2 / (1 + postOddsAt ρ B τ x.2)) ∧
    ((jointLaw ρ P₀ P₁)[hyp false |
        MeasurableSpace.comap (fun x : Bool × Ω => postOddsAt ρ B τ x.2) inferInstance]
      =ᵐ[jointLaw ρ P₀ P₁] fun x => 1 / (1 + postOddsAt ρ B τ x.2)) := by
  have hG := (h.measurable_postOddsAt (ρ := ρ) hτ).comap_le
  have e : MeasurableSpace.comap (fun x : Bool × Ω => postOddsAt ρ B τ x.2) inferInstance
      = (MeasurableSpace.comap (postOddsAt ρ B τ) inferInstance).comap Prod.snd := by
    rw [MeasurableSpace.comap_comp]; rfl
  rw [e]
  exact ⟨h.posterior_of_le hτ h₀ h₁ hρ₀ hρ₁ hG (comap_measurable _),
    h.posterior_null_of_le hτ h₀ h₁ hρ₀ hρ₁ hG (comap_measurable _)⟩

/-- **Equation (2).** `P(H₁ | PostOdds_τ)/P(H₀ | PostOdds_τ) = PostOdds_τ` almost surely. -/
theorem posterior_odds_eq [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h : IsBayesFactor ℱ P₀ P₁ B) (hτ : IsStoppingTime ℱ τ) (h₀ : ∀ᵐ ω ∂P₀, τ ω ≠ ⊤)
    (h₁ : ∀ᵐ ω ∂P₁, τ ω ≠ ⊤) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∀ᵐ x ∂jointLaw ρ P₀ P₁,
      (jointLaw ρ P₀ P₁)[hyp true |
          MeasurableSpace.comap (fun x : Bool × Ω => postOddsAt ρ B τ x.2) inferInstance] x
        / (jointLaw ρ P₀ P₁)[hyp false |
          MeasurableSpace.comap (fun x : Bool × Ω => postOddsAt ρ B τ x.2) inferInstance] x
        = postOddsAt ρ B τ x.2 := by
  obtain ⟨e1, e0⟩ := h.posterior_eq hτ h₀ h₁ hρ₀ hρ₁
  filter_upwards [e1, e0] with x hx1 hx0
  rw [hx1, hx0]
  have : 0 < 1 + postOddsAt ρ B τ x.2 := by linarith [h.postOddsAt_nonneg (τ := τ) hρ₀ hρ₁ x.2]
  field_simp

/-- **Equation (1), Bayes rule** at a fixed time `t`: given the data seen by time `t`, the
posterior odds are the prior odds times the Bayes factor. -/
theorem bayes_rule [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h : IsBayesFactor ℱ P₀ P₁ B) (t : ℕ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∀ᵐ x ∂jointLaw ρ P₀ P₁,
      (jointLaw ρ P₀ P₁)[hyp true | (ℱ t).comap Prod.snd] x
        / (jointLaw ρ P₀ P₁)[hyp false | (ℱ t).comap Prod.snd] x
        = ρ / (1 - ρ) * B t x.2 := by
  have hτ := isStoppingTime_const ℱ t
  have hG : ℱ t ≤ hτ.measurableSpace := (IsStoppingTime.measurableSpace_const ℱ t).ge
  have hO : Measurable[ℱ t] (postOddsAt ρ B fun _ => (t : WithTop ℕ)) :=
    (h.measurable t).const_mul _
  have fin {μ : Measure Ω} : ∀ᵐ _ω ∂μ, (t : WithTop ℕ) ≠ ⊤ := ae_of_all _ fun _ => by simp
  filter_upwards [h.posterior_of_le hτ fin fin hρ₀ hρ₁ hG hO,
    h.posterior_null_of_le hτ fin fin hρ₀ hρ₁ hG hO] with x hx1 hx0
  rw [hx1, hx0]
  have h0 := h.postOddsAt_nonneg (τ := fun _ => (t : WithTop ℕ)) hρ₀ hρ₁ x.2
  have : 0 < 1 + postOddsAt ρ B (fun _ => (t : WithTop ℕ)) x.2 := by linarith
  have e (o : ℝ) (ho : 0 < 1 + o) : o / (1 + o) / (1 / (1 + o)) = o := by field_simp
  exact e _ this

/-- **False discovery rate (Section 3.2).** Reject `H₀` when the experiment stops with
`PostOdds_τ ≥ K`. Under the joint law, `P(H₀, reject)/P(reject) ≤ 1/(1 + K)`, for every stopping
time, finite or not. -/
theorem fdr_le [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h : IsBayesFactor ℱ P₀ P₁ B) (hτ : IsStoppingTime ℱ τ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) {K : ℝ}
    (hK : 0 ≤ K) :
    (jointLaw ρ P₀ P₁).real {x | x.1 = false ∧ τ x.2 ≠ ⊤ ∧ K ≤ postOddsAt ρ B τ x.2}
      / (jointLaw ρ P₀ P₁).real {x | τ x.2 ≠ ⊤ ∧ K ≤ postOddsAt ρ B τ x.2} ≤ 1 / (1 + K) := by
  have hJ : IsProbabilityMeasure (jointLaw ρ P₀ P₁) := isProbabilityMeasure_jointLaw hρ₀ hρ₁.le
  set A : Set Ω := {ω | K ≤ postOddsAt ρ B τ ω} with hA
  have hAτ : MeasurableSet[hτ.measurableSpace] A := h.measurable_postOddsAt hτ measurableSet_Ici
  set R : Set Ω := A ∩ {ω | τ ω ≠ ⊤} with hR
  have hRm : MeasurableSet R :=
    (hτ.measurableSpace_le A hAτ).inter hτ.measurableSet_eq_top.compl
  have hRr : {x : Bool × Ω | τ x.2 ≠ ⊤ ∧ K ≤ postOddsAt ρ B τ x.2} = Prod.snd ⁻¹' R := by
    ext x; exact and_comm
  have hR0 : {x : Bool × Ω | x.1 = false ∧ τ x.2 ≠ ⊤ ∧ K ≤ postOddsAt ρ B τ x.2}
      = Prod.fst ⁻¹' {false} ∩ Prod.snd ⁻¹' R := by
    ext x; exact and_congr Iff.rfl and_comm
  -- `K (1 − ρ) P₀(R) ≤ ρ P₁(R)`, because `K ≤ PostOdds_τ` on `R`
  have key : ENNReal.ofReal (K * (1 - ρ)) * P₀ R ≤ ENNReal.ofReal ρ * P₁ R := by
    rw [hR, h.change_of_measure hτ hAτ, ← hR, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← setLIntegral_const]
    refine setLIntegral_mono' hRm fun ω hω => ?_
    rw [← ENNReal.ofReal_mul hρ₀]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 < 1 - ρ := by linarith
    have h2 : K ≤ ρ / (1 - ρ) * stoppedValue B τ ω := hω.1
    calc K * (1 - ρ) ≤ ρ / (1 - ρ) * stoppedValue B τ ω * (1 - ρ) :=
          mul_le_mul_of_nonneg_right h2 h1.le
      _ = ρ * stoppedValue B τ ω := by field_simp
  have keyR : K * ((1 - ρ) * P₀.real R) ≤ ρ * P₁.real R := by
    have := ENNReal.toReal_mono (by finiteness) key
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ₀,
      ENNReal.toReal_ofReal (mul_nonneg hK (by linarith))] at this
    simpa only [measureReal_def, mul_assoc] using this
  have m0 : (jointLaw ρ P₀ P₁).real (Prod.fst ⁻¹' {false} ∩ Prod.snd ⁻¹' R)
      = (1 - ρ) * P₀.real R := by
    rw [measureReal_def, jointLaw_apply ((measurable_fst (measurableSet_singleton _)).inter
      (measurable_snd hRm))]
    have a1 : Prod.mk true ⁻¹' (Prod.fst ⁻¹' {false} ∩ Prod.snd ⁻¹' R) = (∅ : Set Ω) := by
      ext ω; simp
    have a0 : Prod.mk false ⁻¹' (Prod.fst ⁻¹' {false} ∩ Prod.snd ⁻¹' R) = R := by
      ext ω; simp
    rw [a1, a0, measure_empty, mul_zero, zero_add, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), measureReal_def]
  have m : (jointLaw ρ P₀ P₁).real (Prod.snd ⁻¹' R) = ρ * P₁.real R + (1 - ρ) * P₀.real R := by
    rw [measureReal_def, jointLaw_apply (measurable_snd hRm)]
    have a (b : Bool) : Prod.mk b ⁻¹' (Prod.snd ⁻¹' R) = R := by ext ω; simp
    rw [a, a, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ₀, ENNReal.toReal_ofReal (by linarith),
      measureReal_def, measureReal_def]
  rw [hRr, hR0, m0, m]
  have hx : 0 ≤ (1 - ρ) * P₀.real R := mul_nonneg (by linarith) measureReal_nonneg
  have hy : 0 ≤ ρ * P₁.real R := mul_nonneg hρ₀ measureReal_nonneg
  refine div_le_of_le_mul₀ (by linarith) (by positivity) ?_
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]
  linarith

/-- An average of two Bayes factor processes is a Bayes factor process against the average of the
two alternatives. -/
theorem average {P₂ : Measure Ω} {C : ℕ → Ω → ℝ} (h : IsBayesFactor ℱ P₀ P₁ B)
    (h' : IsBayesFactor ℱ P₀ P₂ C) :
    IsBayesFactor ℱ P₀ (ENNReal.ofReal (1 / 2) • P₁ + ENNReal.ofReal (1 / 2) • P₂)
      (fun t ω => 1 / 2 * B t ω + 1 / 2 * C t ω) where
  measurable t := ((h.measurable t).const_mul _).add ((h'.measurable t).const_mul _)
  nonneg t ω := by have := h.nonneg t ω; have := h'.nonneg t ω; positivity
  measure_eq t A hA := by
    have hBm := ((h.measurable t).mono (ℱ.le t) le_rfl).ennreal_ofReal
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [h.measure_eq t A hA, h'.measure_eq t A hA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left (hBm.const_mul _)]
    refine lintegral_congr fun ω => ?_
    have h1 := h.nonneg t ω
    have h2 := h'.nonneg t ω
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]

end IsBayesFactor

/-! ### Optional stopping (Example 1) -/

/-- The [first time](goal) `t` at which the event `S t` happens, and `⊤` if none ever does. -/
noncomputable def firstTime (S : ℕ → Set Ω) (ω : Ω) : WithTop ℕ := by
  classical
  exact if h : ∃ t, ω ∈ S t then (Nat.find h : WithTop ℕ) else ⊤

theorem firstTime_le_iff {S : ℕ → Set Ω} {ω : Ω} {n : ℕ} :
    firstTime S ω ≤ n ↔ ∃ t ≤ n, ω ∈ S t := by
  classical
  unfold firstTime
  split_ifs with h
  · rw [Nat.cast_le]
    exact Nat.find_le_iff h n
  · simp only [top_le_iff, WithTop.natCast_ne_top, false_iff]
    rintro ⟨t, -, ht⟩
    exact h ⟨t, ht⟩

theorem firstTime_ne_top_iff {S : ℕ → Set Ω} {ω : Ω} : firstTime S ω ≠ ⊤ ↔ ∃ t, ω ∈ S t := by
  classical
  unfold firstTime
  split_ifs with h <;> simp [h]

/-- At a finite first time the event has happened. -/
theorem mem_of_firstTime_eq {S : ℕ → Set Ω} {ω : Ω} {t : ℕ} (h : firstTime S ω = t) :
    ω ∈ S t := by
  classical
  unfold firstTime at h
  split_ifs at h with hex
  · have : Nat.find hex = t := by exact_mod_cast h
    exact this ▸ Nat.find_spec hex
  · exact absurd h.symm (WithTop.natCast_ne_top t)

theorem firstTime_eq_iff {S : ℕ → Set Ω} {ω : Ω} {t : ℕ} :
    firstTime S ω = t ↔ ω ∈ S t ∧ ∀ s < t, ω ∉ S s := by
  classical
  constructor
  · refine fun h => ⟨mem_of_firstTime_eq h, fun s hs hmem => ?_⟩
    have h1 : firstTime S ω ≤ s := firstTime_le_iff.2 ⟨s, le_rfl, hmem⟩
    rw [h, Nat.cast_le] at h1
    exact absurd hs (not_lt.2 h1)
  · rintro ⟨h, hlt⟩
    have hex : ∃ t, ω ∈ S t := ⟨t, h⟩
    unfold firstTime
    rw [dite_eq_left hex, (Nat.find_eq_iff hex).2 ⟨h, hlt⟩]

/-- **Example 1, optional stopping.** If each event `S t` is observed by time `t`, the first time
one of them happens is a stopping time, and so is that time capped at a horizon `N`. -/
theorem isStoppingTime_firstTime {ℱ : Filtration ℕ mΩ} {S : ℕ → Set Ω}
    (hS : ∀ t, MeasurableSet[ℱ t] (S t)) (N : ℕ) :
    IsStoppingTime ℱ (firstTime S) ∧
      IsStoppingTime ℱ fun ω => min (firstTime S ω) (N : WithTop ℕ) := by
  have h : IsStoppingTime ℱ (firstTime S) := by
    intro n
    have e : {ω | firstTime S ω ≤ n} = ⋃ t ∈ Set.Iic n, S t := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, mem_Iic, exists_prop]
      exact firstTime_le_iff
    have m : MeasurableSet[ℱ n] (⋃ t ∈ Set.Iic n, S t) :=
      MeasurableSet.biUnion (Set.to_countable _) fun t ht => ℱ.mono ht _ (hS t)
    rw [← e] at m
    exact m
  exact ⟨h, h.min_const N⟩

end DengLuChen
end ExperimentLib
