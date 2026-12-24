/-
Berger & Hsu (1996), Sections 2.1, 4.1, 5.2 and 6.1: the two one-sided tests (TOST) as an
intersection–union test, with size exactly `α`.

The model is a pivotal location–scale family, one coordinate `j : ι` per bioequivalence parameter.
On a fixed probability space `(Ω₀, μ)` there are pivots `Zⱼ` and `Wⱼ > 0` whose joint law does not
depend on the parameter. The parameter is `θ = (δ, σ)` with every `σⱼ > 0`; the data are
`Dⱼ = δⱼ + σⱼ Zⱼ` (the estimate of `ηT − ηR`) and `SEⱼ = σⱼ Wⱼ` (its standard error). In the
normal-theory model of the paper `Zⱼ` is standard normal, `r Wⱼ²` is an independent `χ²_r`, and
`Zⱼ / Wⱼ` is Student's `t` with `r` degrees of freedom. The size results use none of this, and the
joint law of the coordinates is arbitrary; the strict inequality of Section 2.1 uses that `Z` is
normal and independent of `W`.

For coordinate `j` the lower test rejects `H₀₁ : δⱼ ≤ θLⱼ` when `TLⱼ = (Dⱼ − θLⱼ)/SEⱼ > cLⱼ`, and
the upper test rejects `H₀₂ : δⱼ ≥ θUⱼ` when `TUⱼ = (Dⱼ − θUⱼ)/SEⱼ < −cUⱼ` (equation (7)). Their
levels are the pivot tail probabilities `P(Zⱼ/Wⱼ > cLⱼ)` and `P(Zⱼ/Wⱼ < −cUⱼ)` (`tostLevels`).

* `tost_isSize`: the IUT of all `2|ι|` one-sided tests has size exactly the largest of their
  levels, by Theorem 2 along `σ → 0` at a boundary point.
* `tost_size` (**Section 4.1**, one coordinate, both levels `α`): the TOST is size `α`.
* `tost_real_lt`, `tost_size_and_real_lt_gaussian` (**Section 2.1**): for a normal `Z` independent
  of `W`, the rejection probability is strictly below `α` at every null point.
* `unequal_tails_size` (**Section 5.2**, interval (21)): levels `α₁`, `α₂` give size `max α₁ α₂`;
  with `α₁ + α₂ = 2α` that is `α` only for equal tails (`unequal_tails_isSize_iff`), and `2α − α₁`
  for `α₁ ≤ α` (`unequal_tails_size_two_mul_sub`).
* `simultaneous_tost_size` (**Section 6.1**): TOSTs for AUC and `Cmax`, each at level `α`, give a
  size-`α` test of joint bioequivalence; at `α/2` each (Westlake's Bonferroni) the size is `α/2`.
-/
module

public import ExperimentLib.Papers.BergerHsu.IUT
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace ExperimentLib
namespace BergerHsu

open Statistics.Testing

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀) [IsProbabilityMeasure μ]
variable {ι : Type*}

/-! ### The model and the tests -/

/-- The data `(Dⱼ, SEⱼ) = (δⱼ + σⱼ Zⱼ, σⱼ Wⱼ)` at the parameter `θ = (δ, σ)`. -/
def tostData (Z W : ι → Ω₀ → ℝ) (θ : (ι → ℝ) × (ι → ℝ)) (ω : Ω₀) : ι → ℝ × ℝ :=
  fun j => (θ.1 j + θ.2 j * Z j ω, θ.2 j * W j ω)

lemma measurable_tostData {Z W : ι → Ω₀ → ℝ} (hZ : ∀ j, Measurable (Z j))
    (hW : ∀ j, Measurable (W j)) (θ : (ι → ℝ) × (ι → ℝ)) : Measurable (tostData Z W θ) :=
  measurable_pi_iff.2 fun j =>
    (measurable_const.add (measurable_const.mul (hZ j))).prodMk (measurable_const.mul (hW j))

/-- The law of the data at `θ`. -/
noncomputable def tostLaw (Z W : ι → Ω₀ → ℝ) (θ : (ι → ℝ) × (ι → ℝ)) : Measure (ι → ℝ × ℝ) :=
  μ.map (tostData Z W θ)

instance (Z W : ι → Ω₀ → ℝ) (θ : (ι → ℝ) × (ι → ℝ)) : IsProbabilityMeasure (tostLaw μ Z W θ) := by
  unfold tostLaw; infer_instance

/-- Test (5) for coordinate `j`: reject `δⱼ ≤ θLⱼ` when `(Dⱼ − θLⱼ)/SEⱼ > cⱼ`. -/
def lowerTest (θL c : ι → ℝ) (j : ι) : Set (ι → ℝ × ℝ) :=
  {x | c j < ((x j).1 - θL j) / (x j).2}

/-- Test (6) for coordinate `j`: reject `δⱼ ≥ θUⱼ` when `(Dⱼ − θUⱼ)/SEⱼ < −cⱼ`. -/
def upperTest (θU c : ι → ℝ) (j : ι) : Set (ι → ℝ × ℝ) :=
  {x | ((x j).1 - θU j) / (x j).2 < -c j}

/-- The `2|ι|` one-sided tests, indexed by `(j, false)` (lower) and `(j, true)` (upper). -/
def tostTests (θL θU cL cU : ι → ℝ) : ι × Bool → Set (ι → ℝ × ℝ)
  | (j, false) => lowerTest θL cL j
  | (j, true) => upperTest θU cU j

/-- Their nulls, on the parameter space `σ > 0`. -/
def tostNulls (θL θU : ι → ℝ) : ι × Bool → Set ((ι → ℝ) × (ι → ℝ))
  | (j, false) => {θ | (∀ k, 0 < θ.2 k) ∧ θ.1 j ≤ θL j}
  | (j, true) => {θ | (∀ k, 0 < θ.2 k) ∧ θU j ≤ θ.1 j}

/-- Their levels: pivot tail probabilities. -/
noncomputable def tostLevels (Z W : ι → Ω₀ → ℝ) (cL cU : ι → ℝ) : ι × Bool → ℝ
  | (j, false) => μ.real {ω | cL j < Z j ω / W j ω}
  | (j, true) => μ.real {ω | Z j ω / W j ω < -cU j}

lemma measurableSet_lowerTest (θL c : ι → ℝ) (j : ι) : MeasurableSet (lowerTest θL c j) :=
  measurableSet_lt measurable_const
    (((measurable_pi_apply j).fst.sub_const _).div (measurable_pi_apply j).snd)

lemma measurableSet_upperTest (θU c : ι → ℝ) (j : ι) : MeasurableSet (upperTest θU c j) :=
  measurableSet_lt (((measurable_pi_apply j).fst.sub_const _).div (measurable_pi_apply j).snd)
    measurable_const

lemma measurableSet_tostTests (θL θU cL cU : ι → ℝ) (i : ι × Bool) :
    MeasurableSet (tostTests θL θU cL cU i) := by
  rcases i with ⟨j, _ | _⟩
  · exact measurableSet_lowerTest θL cL j
  · exact measurableSet_upperTest θU cU j

/-- The standardized statistic splits into a location term and the pivot. -/
lemma stat_eq {δ σ z w a : ℝ} (hσ : 0 < σ) (hw : 0 < w) :
    (δ + σ * z - a) / (σ * w) = (δ - a) / (σ * w) + z / w := by
  field_simp
  ring

variable {μ}
variable {Z W : ι → Ω₀ → ℝ}

lemma tostLaw_real (hZ : ∀ j, Measurable (Z j)) (hW : ∀ j, Measurable (W j))
    (θ : (ι → ℝ) × (ι → ℝ)) {R : Set (ι → ℝ × ℝ)} (hR : MeasurableSet R) :
    (tostLaw μ Z W θ).real R = μ.real (tostData Z W θ ⁻¹' R) :=
  map_measureReal_apply (measurable_tostData hZ hW θ) hR

/-! ### Levels and boundary values -/

lemma lower_le (hZ : ∀ j, Measurable (Z j)) (hW : ∀ j, Measurable (W j))
    (hWpos : ∀ j ω, 0 < W j ω) (θL c : ι → ℝ) (j : ι) {θ : (ι → ℝ) × (ι → ℝ)}
    (hσ : 0 < θ.2 j) (hδ : θ.1 j ≤ θL j) :
    (tostLaw μ Z W θ).real (lowerTest θL c j) ≤ μ.real {ω | c j < Z j ω / W j ω} := by
  rw [tostLaw_real hZ hW θ (measurableSet_lowerTest θL c j)]
  refine measureReal_mono fun ω hω => ?_
  simp only [lowerTest, tostData, Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
  rw [stat_eq hσ (hWpos j ω)] at hω
  have : (θ.1 j - θL j) / (θ.2 j * W j ω) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hσ (hWpos j ω)).le
  linarith

lemma upper_le (hZ : ∀ j, Measurable (Z j)) (hW : ∀ j, Measurable (W j))
    (hWpos : ∀ j ω, 0 < W j ω) (θU c : ι → ℝ) (j : ι) {θ : (ι → ℝ) × (ι → ℝ)}
    (hσ : 0 < θ.2 j) (hδ : θU j ≤ θ.1 j) :
    (tostLaw μ Z W θ).real (upperTest θU c j) ≤ μ.real {ω | Z j ω / W j ω < -c j} := by
  rw [tostLaw_real hZ hW θ (measurableSet_upperTest θU c j)]
  refine measureReal_mono fun ω hω => ?_
  simp only [upperTest, tostData, Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
  rw [stat_eq hσ (hWpos j ω)] at hω
  have : 0 ≤ (θ.1 j - θU j) / (θ.2 j * W j ω) :=
    div_nonneg (by linarith) (mul_pos hσ (hWpos j ω)).le
  linarith

lemma lower_eq (hZ : ∀ j, Measurable (Z j)) (hW : ∀ j, Measurable (W j))
    (hWpos : ∀ j ω, 0 < W j ω) (θL c : ι → ℝ) (j : ι) {θ : (ι → ℝ) × (ι → ℝ)}
    (hσ : 0 < θ.2 j) (hδ : θ.1 j = θL j) :
    (tostLaw μ Z W θ).real (lowerTest θL c j) = μ.real {ω | c j < Z j ω / W j ω} := by
  rw [tostLaw_real hZ hW θ (measurableSet_lowerTest θL c j)]
  congr 1
  ext ω
  simp only [lowerTest, tostData, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [stat_eq hσ (hWpos j ω), hδ, sub_self, zero_div, zero_add]

lemma upper_eq (hZ : ∀ j, Measurable (Z j)) (hW : ∀ j, Measurable (W j))
    (hWpos : ∀ j ω, 0 < W j ω) (θU c : ι → ℝ) (j : ι) {θ : (ι → ℝ) × (ι → ℝ)}
    (hσ : 0 < θ.2 j) (hδ : θ.1 j = θU j) :
    (tostLaw μ Z W θ).real (upperTest θU c j) = μ.real {ω | Z j ω / W j ω < -c j} := by
  rw [tostLaw_real hZ hW θ (measurableSet_upperTest θU c j)]
  congr 1
  ext ω
  simp only [upperTest, tostData, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [stat_eq hσ (hWpos j ω), hδ, sub_self, zero_div, zero_add]

/-! ### Power tends to one as `σ → 0` inside the alternative -/

omit [IsProbabilityMeasure μ] in
/-- `P(g < a (l + 1)) → 1` for `a > 0`: continuity from below. -/
lemma tendsto_real_lt_mul_succ (μ : Measure Ω₀) [IsProbabilityMeasure μ] (g : Ω₀ → ℝ) {a : ℝ}
    (ha : 0 < a) :
    Tendsto (fun l : ℕ => μ.real {ω | g ω < a * ((l : ℝ) + 1)}) atTop (𝓝 1) := by
  set E : ℕ → Set Ω₀ := fun l => {ω | g ω < a * ((l : ℝ) + 1)}
  have hmono : Monotone E := by
    intro l l' hll' ω hω
    simp only [E, Set.mem_ofPred_eq] at hω ⊢
    have : (l : ℝ) ≤ l' := by exact_mod_cast hll'
    nlinarith
  have hU : (⋃ l, E l) = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => Set.mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (g ω / a)
    refine ⟨n, ?_⟩
    simp only [E, Set.mem_ofPred_eq]
    rw [div_lt_iff₀ ha] at hn
    nlinarith
  have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU, measure_univ] at h
  have h' := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  simpa [Function.comp_def, measureReal_def] using h'

/-- The scale `σₗ = 1/(l + 1)`. -/
noncomputable def sigmaSeq (l : ℕ) : ℝ := 1 / ((l : ℝ) + 1)

lemma sigmaSeq_pos (l : ℕ) : 0 < sigmaSeq l := by
  unfold sigmaSeq; positivity

lemma sigmaSeq_mul (l : ℕ) : sigmaSeq l * ((l : ℝ) + 1) = 1 := by
  unfold sigmaSeq; field_simp

lemma lower_tendsto_one (hZ : ∀ j, Measurable (Z j)) (hW : ∀ j, Measurable (W j))
    (hWpos : ∀ j ω, 0 < W j ω) (θL c : ι → ℝ) (j : ι) (δ : ι → ℝ) (hδ : θL j < δ j) :
    Tendsto (fun l : ℕ => (tostLaw μ Z W (δ, fun _ => sigmaSeq l)).real (lowerTest θL c j))
      atTop (𝓝 1) := by
  have ha : 0 < δ j - θL j := sub_pos.2 hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_real_lt_mul_succ μ (fun ω => c j * W j ω - Z j ω) ha) tendsto_const_nhds
    (fun l => ?_) (fun l => measureReal_le_one)
  rw [tostLaw_real hZ hW _ (measurableSet_lowerTest θL c j)]
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω
  simp only [lowerTest, tostData, Set.mem_preimage, Set.mem_ofPred_eq]
  have hσ := sigmaSeq_pos l
  rw [lt_div_iff₀ (mul_pos hσ (hWpos j ω))]
  have h1 := mul_lt_mul_of_pos_left hω hσ
  have h2 : sigmaSeq l * ((δ j - θL j) * ((l : ℝ) + 1)) = δ j - θL j := by
    rw [mul_left_comm, sigmaSeq_mul, mul_one]
  nlinarith

lemma upper_tendsto_one (hZ : ∀ j, Measurable (Z j)) (hW : ∀ j, Measurable (W j))
    (hWpos : ∀ j ω, 0 < W j ω) (θU c : ι → ℝ) (j : ι) (δ : ι → ℝ) (hδ : δ j < θU j) :
    Tendsto (fun l : ℕ => (tostLaw μ Z W (δ, fun _ => sigmaSeq l)).real (upperTest θU c j))
      atTop (𝓝 1) := by
  have ha : 0 < θU j - δ j := sub_pos.2 hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_real_lt_mul_succ μ (fun ω => c j * W j ω + Z j ω) ha) tendsto_const_nhds
    (fun l => ?_) (fun l => measureReal_le_one)
  rw [tostLaw_real hZ hW _ (measurableSet_upperTest θU c j)]
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω
  simp only [upperTest, tostData, Set.mem_preimage, Set.mem_ofPred_eq]
  have hσ := sigmaSeq_pos l
  rw [div_lt_iff₀ (mul_pos hσ (hWpos j ω))]
  have h1 := mul_lt_mul_of_pos_left hω hσ
  have h2 : sigmaSeq l * ((θU j - δ j) * ((l : ℝ) + 1)) = θU j - δ j := by
    rw [mul_left_comm, sigmaSeq_mul, mul_one]
  nlinarith

/-! ### The size of the IUT of one-sided tests -/

/-- The boundary point used in Theorem 2: coordinate `i₀.1` on the boundary of the null of test
`i₀`, every other coordinate at the midpoint of its equivalence interval. -/
noncomputable def boundaryDelta [DecidableEq ι] (θL θU : ι → ℝ) (i₀ : ι × Bool) : ι → ℝ :=
  fun k => if k = i₀.1 then (if i₀.2 then θU k else θL k) else (θL k + θU k) / 2

/-- **Theorem 2 for the TOST family.** With `θLⱼ < θUⱼ` for every coordinate, the IUT of all the
one-sided tests has size exactly the largest of their levels `tostLevels`. The supremum is
approached as `σ → 0` at a boundary point, as Berger & Hsu say for the TOST. -/
theorem tost_isSize [Fintype ι] [DecidableEq ι] (hZ : ∀ j, Measurable (Z j))
    (hW : ∀ j, Measurable (W j)) (hWpos : ∀ j ω, 0 < W j ω) (θL θU : ι → ℝ)
    (hLU : ∀ j, θL j < θU j) (cL cU : ι → ℝ) (i₀ : ι × Bool)
    (hmax : ∀ i, tostLevels μ Z W cL cU i ≤ tostLevels μ Z W cL cU i₀) :
    IsSize (tostLaw μ Z W) (⋃ i, tostNulls θL θU i) (⋂ i, tostTests θL θU cL cU i)
      (tostLevels μ Z W cL cU i₀) := by
  set δ₀ := boundaryDelta θL θU i₀ with hδ₀
  have hlev : ∀ i, IsLevel (tostLaw μ Z W) (tostNulls θL θU i) (tostTests θL θU cL cU i)
      (tostLevels μ Z W cL cU i) := by
    rintro ⟨j, _ | _⟩ θ ⟨hσ, hδ⟩
    · exact lower_le hZ hW hWpos θL cL j (hσ j) hδ
    · exact upper_le hZ hW hWpos θU cU j (hσ j) hδ
  obtain ⟨j₀, b₀⟩ := i₀
  refine iut_isSize_max _ _ (measurableSet_tostTests θL θU cL cU) hlev (j₀, b₀) hmax
    (fun l => (δ₀, fun _ => sigmaSeq l)) (fun l => ?_) ?_ ?_
  · cases b₀ <;> exact ⟨fun _ => sigmaSeq_pos l, by simp [hδ₀, boundaryDelta]⟩
  · cases b₀
    · simp only [tostTests, tostLevels]
      refine tendsto_const_nhds.congr fun l => ?_
      exact (lower_eq hZ hW hWpos θL cL j₀ (sigmaSeq_pos l) (by simp [hδ₀, boundaryDelta])).symm
    · simp only [tostTests, tostLevels]
      refine tendsto_const_nhds.congr fun l => ?_
      exact (upper_eq hZ hW hWpos θU cU j₀ (sigmaSeq_pos l) (by simp [hδ₀, boundaryDelta])).symm
  · rintro ⟨j, b⟩ hne
    have mid_lo : θL j < (θL j + θU j) / 2 := by linarith [hLU j]
    have mid_hi : (θL j + θU j) / 2 < θU j := by linarith [hLU j]
    cases b
    · refine lower_tendsto_one hZ hW hWpos θL cL j δ₀ ?_
      by_cases hj : j = j₀
      · subst hj
        cases b₀
        · exact absurd rfl hne
        · simp [hδ₀, boundaryDelta, hLU j]
      · simp [hδ₀, boundaryDelta, hj, mid_lo]
    · refine upper_tendsto_one hZ hW hWpos θU cU j δ₀ ?_
      by_cases hj : j = j₀
      · subst hj
        cases b₀
        · simp [hδ₀, boundaryDelta, hLU j]
        · exact absurd rfl hne
      · simp [hδ₀, boundaryDelta, hj, mid_hi]

/-- All one-sided tests at the same level `α` (e.g. `cLⱼ = cUⱼ = t_{α,r}` for a symmetric pivot):
the IUT has size exactly `α`. -/
theorem tost_isSize_of_levels_eq [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hZ : ∀ j, Measurable (Z j)) (hW : ∀ j, Measurable (W j)) (hWpos : ∀ j ω, 0 < W j ω)
    (θL θU : ι → ℝ) (hLU : ∀ j, θL j < θU j) (cL cU : ι → ℝ) {α : ℝ}
    (hα : ∀ i, tostLevels μ Z W cL cU i = α) :
    IsSize (tostLaw μ Z W) (⋃ i, tostNulls θL θU i) (⋂ i, tostTests θL θU cL cU i) α := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have h := tost_isSize hZ hW hWpos θL θU hLU cL cU (j, false) (fun i => by rw [hα, hα])
  rwa [hα] at h

/-- **Section 4.1 (TOST).** One coordinate; the lower test rejects when `TL > t` and the upper test
when `TU < −t`, each of level `α` (`P(Z/W > t) = P(Z/W < −t) = α`). The TOST, their IUT, has size
exactly `α` for `H₀ : δ ≤ θL or δ ≥ θU`. -/
theorem tost_size {Z W : Unit → Ω₀ → ℝ} (hZ : ∀ j, Measurable (Z j))
    (hW : ∀ j, Measurable (W j)) (hWpos : ∀ j ω, 0 < W j ω) (θL θU : Unit → ℝ)
    (hLU : θL () < θU ()) (t : ℝ) {α : ℝ}
    (hlo : μ.real {ω | t < Z () ω / W () ω} = α) (hup : μ.real {ω | Z () ω / W () ω < -t} = α) :
    IsSize (tostLaw μ Z W) (⋃ i, tostNulls θL θU i)
      (⋂ i, tostTests θL θU (fun _ => t) (fun _ => t) i) α :=
  tost_isSize_of_levels_eq hZ hW hWpos θL θU (fun _ => hLU) _ _ (by
    rintro ⟨⟨⟩, _ | _⟩
    · exact hlo
    · exact hup)

/-- **Section 5.2, interval (21).** The unequal-tailed `100(1 − 2α)%` interval
`(D − t_{α₂} SE, D + t_{α₁} SE)` defines the IUT whose lower test has level `α₂` and whose upper
test has level `α₁`; its size is exactly `max α₁ α₂`. -/
theorem unequal_tails_size {Z W : Unit → Ω₀ → ℝ} (hZ : ∀ j, Measurable (Z j))
    (hW : ∀ j, Measurable (W j)) (hWpos : ∀ j ω, 0 < W j ω) (θL θU : Unit → ℝ)
    (hLU : θL () < θU ()) (t₁ t₂ : ℝ) {α₁ α₂ : ℝ}
    (hlo : μ.real {ω | t₂ < Z () ω / W () ω} = α₂)
    (hup : μ.real {ω | Z () ω / W () ω < -t₁} = α₁) :
    IsSize (tostLaw μ Z W) (⋃ i, tostNulls θL θU i)
      (⋂ i, tostTests θL θU (fun _ => t₂) (fun _ => t₁) i) (max α₁ α₂) := by
  have hlev : ∀ b : Bool, tostLevels μ Z W (fun _ => t₂) (fun _ => t₁) ((), b) =
      if b then α₁ else α₂ := by
    rintro (_ | _)
    · exact hlo
    · exact hup
  rcases le_total α₁ α₂ with h | h
  · have := tost_isSize hZ hW hWpos θL θU (fun _ => hLU) (fun _ => t₂) (fun _ => t₁) ((), false)
      (by rintro ⟨⟨⟩, b⟩; rw [hlev, hlev]; cases b <;> simp [h])
    rw [hlev] at this
    simpa [max_eq_right h] using this
  · have := tost_isSize hZ hW hWpos θL θU (fun _ => hLU) (fun _ => t₂) (fun _ => t₁) ((), true)
      (by rintro ⟨⟨⟩, b⟩; rw [hlev, hlev]; cases b <;> simp [h])
    rw [hlev] at this
    simpa [max_eq_left h] using this

/-- **Section 5.2.** With `α₁ + α₂ = 2α`, the test defined by the interval (21) has size `α` exactly
when the interval is equal-tailed, `α₁ = α₂ = α`. -/
theorem unequal_tails_isSize_iff {Z W : Unit → Ω₀ → ℝ} (hZ : ∀ j, Measurable (Z j))
    (hW : ∀ j, Measurable (W j)) (hWpos : ∀ j ω, 0 < W j ω) (θL θU : Unit → ℝ)
    (hLU : θL () < θU ()) (t₁ t₂ : ℝ) {α α₁ α₂ : ℝ}
    (hlo : μ.real {ω | t₂ < Z () ω / W () ω} = α₂)
    (hup : μ.real {ω | Z () ω / W () ω < -t₁} = α₁) (hsum : α₁ + α₂ = 2 * α) :
    IsSize (tostLaw μ Z W) (⋃ i, tostNulls θL θU i)
      (⋂ i, tostTests θL θU (fun _ => t₂) (fun _ => t₁) i) α ↔ α₁ = α ∧ α₂ = α := by
  have h := unequal_tails_size hZ hW hWpos θL θU hLU t₁ t₂ hlo hup
  constructor
  · intro h'
    have hmax := h.unique h'
    have h1 := le_max_left α₁ α₂
    have h2 := le_max_right α₁ α₂
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    simpa using h

/-- **Section 5.2.** With `α₁ + α₂ = 2α` and `α₁ ≤ α`, the test defined by (21) has size `2α − α₁`,
which is within `α₁` of `2α`. -/
theorem unequal_tails_size_two_mul_sub {Z W : Unit → Ω₀ → ℝ} (hZ : ∀ j, Measurable (Z j))
    (hW : ∀ j, Measurable (W j)) (hWpos : ∀ j ω, 0 < W j ω) (θL θU : Unit → ℝ)
    (hLU : θL () < θU ()) (t₁ t₂ : ℝ) {α α₁ α₂ : ℝ}
    (hlo : μ.real {ω | t₂ < Z () ω / W () ω} = α₂)
    (hup : μ.real {ω | Z () ω / W () ω < -t₁} = α₁) (hsum : α₁ + α₂ = 2 * α) (hle : α₁ ≤ α) :
    IsSize (tostLaw μ Z W) (⋃ i, tostNulls θL θU i)
      (⋂ i, tostTests θL θU (fun _ => t₂) (fun _ => t₁) i) (2 * α - α₁) := by
  have h := unequal_tails_size hZ hW hWpos θL θU hLU t₁ t₂ hlo hup
  rwa [max_eq_right (by linarith), show α₂ = 2 * α - α₁ by linarith] at h

/-! ### Strict inequality at every null point -/

/-- `P(A) < P(C)` when `A ⊆ C` misses an event `B ⊆ C` of positive probability. -/
lemma real_lt_of_disjoint {A B C : Set Ω₀} (hB : MeasurableSet B) (hAC : A ⊆ C) (hBC : B ⊆ C)
    (hAB : Disjoint A B) (hpos : 0 < μ.real B) : μ.real A < μ.real C := by
  have h := measureReal_union (μ := μ) hAB hB
  have h' := measureReal_mono (μ := μ) (Set.union_subset hAC hBC)
  linarith

/-- `P(E) < P(C)` when `E ⊆ C` misses the event `Z⁻¹ S ∩ {W < m} ⊆ C`, for independent `Z` and `W`
with `P(Z ∈ S) > 0` and `P(W < m) > 0`. -/
lemma real_lt_of_indep {Z W : Ω₀ → ℝ} (hZ : Measurable Z) (hW : Measurable W)
    (hind : IndepFun Z W μ) {S : Set ℝ} (hS : MeasurableSet S) (hSpos : 0 < μ.real (Z ⁻¹' S))
    {m : ℝ} (hm : 0 < μ.real {ω | W ω < m}) {E C : Set Ω₀} (hE : E ⊆ C)
    (hG : ∀ ω, Z ω ∈ S → W ω < m → ω ∈ C ∧ ω ∉ E) : μ.real E < μ.real C := by
  have hsub : Z ⁻¹' S ∩ W ⁻¹' Set.Iio m ⊆ C \ E := fun ω hg => hG ω hg.1 hg.2
  refine real_lt_of_disjoint ((hZ hS).inter (hW measurableSet_Iio)) hE
    (hsub.trans Set.sdiff_subset) (Set.disjoint_left.2 fun ω he hg => (hsub hg).2 he) ?_
  rw [measureReal_def, hind.measure_inter_preimage_eq_mul _ _ hS measurableSet_Iio,
    ENNReal.toReal_mul]
  exact mul_pos hSpos hm

/-- **Section 2.1, strict inequality.** If `Z` and `W` are independent and `Z` is unbounded above
and below, the TOST rejects with probability strictly below `α` at every point of the null. -/
theorem tost_real_lt {Z W : Unit → Ω₀ → ℝ} (hZ : ∀ j, Measurable (Z j))
    (hW : ∀ j, Measurable (W j)) (hWpos : ∀ j ω, 0 < W j ω) (hind : IndepFun (Z ()) (W ()) μ)
    (hZup : ∀ M, 0 < μ.real {ω | M < Z () ω}) (hZlo : ∀ M, 0 < μ.real {ω | Z () ω < M})
    (θL θU : Unit → ℝ) (t : ℝ) {α : ℝ}
    (hlo : μ.real {ω | t < Z () ω / W () ω} = α) (hup : μ.real {ω | Z () ω / W () ω < -t} = α)
    {θ : (Unit → ℝ) × (Unit → ℝ)} (hθ : θ ∈ ⋃ i, tostNulls θL θU i) :
    (tostLaw μ Z W θ).real (⋂ i, tostTests θL θU (fun _ => t) (fun _ => t) i) < α := by
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ 0 < μ.real {ω | W () ω < m} := by
    obtain ⟨l, hl⟩ := ((tendsto_real_lt_mul_succ μ (W ()) one_pos).eventually
      (lt_mem_nhds one_pos)).exists
    exact ⟨1 * ((l : ℝ) + 1), by positivity, hl⟩
  rw [tostLaw_real hZ hW θ (MeasurableSet.iInter (measurableSet_tostTests θL θU _ _))]
  have hmem : ∀ ω, ω ∈ tostData Z W θ ⁻¹' (⋂ i, tostTests θL θU (fun _ => t) (fun _ => t) i) →
      t < (θ.1 () + θ.2 () * Z () ω - θL ()) / (θ.2 () * W () ω) ∧
        (θ.1 () + θ.2 () * Z () ω - θU ()) / (θ.2 () * W () ω) < -t := fun ω hω => by
    have h := Set.mem_iInter.1 hω
    exact ⟨h ((), false), h ((), true)⟩
  have htm : ∀ ω, W () ω < m → |t * W () ω| ≤ |t| * m := fun ω h => by
    rw [abs_mul, abs_of_pos (hWpos () ω)]
    exact mul_le_mul_of_nonneg_left h.le (abs_nonneg t)
  obtain ⟨⟨⟨⟩, b⟩, hi⟩ := Set.mem_iUnion.1 hθ
  cases b
  · obtain ⟨hσ', hδ⟩ := hi
    have hσ := hσ' ()
    rw [← hlo]
    refine real_lt_of_indep (hZ ()) (hW ()) hind (S := Set.Ioi (|t| * m +
      |(θU () - θ.1 ()) / θ.2 ()|)) measurableSet_Ioi (hZup _) hm (fun ω hω => ?_)
      fun ω hz hw => ⟨?_, fun hω => ?_⟩
    · have h1 := (hmem ω hω).1
      rw [stat_eq hσ (hWpos () ω)] at h1
      have : (θ.1 () - θL ()) / (θ.2 () * W () ω) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hσ (hWpos () ω)).le
      simp only [Set.mem_ofPred_eq]; linarith
    · simp only [Set.mem_ofPred_eq, Set.mem_Ioi] at hz ⊢
      rw [lt_div_iff₀ (hWpos () ω)]
      linarith [htm ω hw, le_abs_self (t * W () ω), abs_nonneg ((θU () - θ.1 ()) / θ.2 ())]
    · have h2 := (hmem ω hω).2
      rw [div_lt_iff₀ (mul_pos hσ (hWpos () ω))] at h2
      have h3 : Z () ω < (θU () - θ.1 ()) / θ.2 () - t * W () ω := by
        rw [lt_sub_iff_add_lt, lt_div_iff₀ hσ]; linarith
      simp only [Set.mem_Ioi] at hz
      linarith [htm ω hw, neg_abs_le (t * W () ω), le_abs_self ((θU () - θ.1 ()) / θ.2 ())]
  · obtain ⟨hσ', hδ⟩ := hi
    have hσ := hσ' ()
    rw [← hup]
    refine real_lt_of_indep (hZ ()) (hW ()) hind (S := Set.Iio (-(|t| * m +
      |(θL () - θ.1 ()) / θ.2 ()|))) measurableSet_Iio (hZlo _) hm (fun ω hω => ?_)
      fun ω hz hw => ⟨?_, fun hω => ?_⟩
    · have h1 := (hmem ω hω).2
      rw [stat_eq hσ (hWpos () ω)] at h1
      have : 0 ≤ (θ.1 () - θU ()) / (θ.2 () * W () ω) :=
        div_nonneg (by linarith) (mul_pos hσ (hWpos () ω)).le
      simp only [Set.mem_ofPred_eq]; linarith
    · simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hz ⊢
      rw [div_lt_iff₀ (hWpos () ω)]
      linarith [htm ω hw, le_abs_self (t * W () ω), abs_nonneg ((θL () - θ.1 ()) / θ.2 ())]
    · have h2 := (hmem ω hω).1
      rw [lt_div_iff₀ (mul_pos hσ (hWpos () ω))] at h2
      have h3 : (θL () - θ.1 ()) / θ.2 () + t * W () ω < Z () ω := by
        rw [← lt_sub_iff_add_lt, div_lt_iff₀ hσ]; linarith
      simp only [Set.mem_Iio] at hz
      linarith [htm ω hw, neg_abs_le (t * W () ω), neg_abs_le ((θL () - θ.1 ()) / θ.2 ())]

/-- **Section 2.1** in the paper's normal model: `Z` is standard normal and independent of `W > 0`,
and the two one-sided tests are size `α`. The TOST has size exactly `α`, and it rejects with
probability strictly below `α` at every point of the null. -/
theorem tost_size_and_real_lt_gaussian {Z W : Unit → Ω₀ → ℝ} (hZ : ∀ j, Measurable (Z j))
    (hW : ∀ j, Measurable (W j)) (hWpos : ∀ j ω, 0 < W j ω) (hind : IndepFun (Z ()) (W ()) μ)
    (hZlaw : HasLaw (Z ()) (gaussianReal 0 1) μ) (θL θU : Unit → ℝ) (hLU : θL () < θU ()) (t : ℝ)
    {α : ℝ} (hlo : μ.real {ω | t < Z () ω / W () ω} = α)
    (hup : μ.real {ω | Z () ω / W () ω < -t} = α) :
    IsSize (tostLaw μ Z W) (⋃ i, tostNulls θL θU i)
        (⋂ i, tostTests θL θU (fun _ => t) (fun _ => t) i) α ∧
      ∀ θ ∈ ⋃ i, tostNulls θL θU i,
        (tostLaw μ Z W θ).real (⋂ i, tostTests θL θU (fun _ => t) (fun _ => t) i) < α := by
  have hpos : ∀ S : Set ℝ, MeasurableSet S → volume S ≠ 0 → 0 < (gaussianReal 0 1).real S :=
    fun S _ h => ENNReal.toReal_pos
      (fun h0 => h (gaussianReal_absolutelyContinuous' 0 one_ne_zero h0)) (measure_ne_top _ _)
  refine ⟨tost_size hZ hW hWpos θL θU hLU t hlo hup, fun θ hθ =>
    tost_real_lt hZ hW hWpos hind (fun M => ?_) (fun M => ?_) θL θU t hlo hup hθ⟩
  · rw [hZlaw.measureReal_eq (p := fun x => M < x) measurableSet_Ioi]
    exact hpos (Set.Ioi M) measurableSet_Ioi (by rw [Real.volume_Ioi]; exact ENNReal.top_ne_zero)
  · rw [hZlaw.measureReal_eq (p := fun x => x < M) measurableSet_Iio]
    exact hpos (Set.Iio M) measurableSet_Iio (by rw [Real.volume_Iio]; exact ENNReal.top_ne_zero)

/-- **Section 6.1.** TOSTs for several parameters (AUC and `Cmax`: `ι = Fin 2`), every one-sided
test at level `a`, combined as an IUT: the test of joint bioequivalence `Hₐᵐ` has size exactly
`a`. With `a = α` (Hauck et al.) the size is `α`; with Westlake's Bonferroni `a = α/2` it is
`α/2`, not `α`. -/
theorem simultaneous_tost_size {Z W : Fin 2 → Ω₀ → ℝ} (hZ : ∀ j, Measurable (Z j))
    (hW : ∀ j, Measurable (W j)) (hWpos : ∀ j ω, 0 < W j ω) (θL θU : Fin 2 → ℝ)
    (hLU : ∀ j, θL j < θU j) (t : Fin 2 → ℝ) {a : ℝ}
    (hlo : ∀ j, μ.real {ω | t j < Z j ω / W j ω} = a)
    (hup : ∀ j, μ.real {ω | Z j ω / W j ω < -t j} = a) :
    IsSize (tostLaw μ Z W) (⋃ i, tostNulls θL θU i) (⋂ i, tostTests θL θU t t i) a :=
  tost_isSize_of_levels_eq hZ hW hWpos θL θU hLU t t (by
    rintro ⟨j, _ | _⟩
    · exact hlo j
    · exact hup j)

end BergerHsu
end ExperimentLib
