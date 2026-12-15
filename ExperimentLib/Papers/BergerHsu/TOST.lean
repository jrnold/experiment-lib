/-
Berger & Hsu (1996), Sections 2.1, 4.1, 5.2 and 6.1: the two one-sided tests (TOST) as an
intersection–union test, with size exactly `α`.

The model is a pivotal location–scale family, one coordinate `j : ι` per bioequivalence parameter.
On a fixed probability space `(Ω₀, μ)` there are pivots `Zⱼ` and `Wⱼ > 0` whose joint law does not
depend on the parameter. The parameter is `θ = (δ, σ)` with every `σⱼ > 0`; the data are
`Dⱼ = δⱼ + σⱼ Zⱼ` (the estimate of `ηT − ηR`) and `SEⱼ = σⱼ Wⱼ` (its standard error). In the
normal-theory model of the paper `Zⱼ` is standard normal, `r Wⱼ²` is an independent `χ²_r`, and
`Zⱼ / Wⱼ` is Student's `t` with `r` degrees of freedom; nothing here uses that law, and the joint law
of the coordinates is arbitrary.

For coordinate `j` the lower test rejects `H₀₁ : δⱼ ≤ θLⱼ` when `TLⱼ = (Dⱼ − θLⱼ)/SEⱼ > cLⱼ`, and the
upper test rejects `H₀₂ : δⱼ ≥ θUⱼ` when `TUⱼ = (Dⱼ − θUⱼ)/SEⱼ < −cUⱼ` (equation (7)). Their levels
are the pivot tail probabilities `P(Zⱼ/Wⱼ > cLⱼ)` and `P(Zⱼ/Wⱼ < −cUⱼ)` (`tostLevels`).

* `tost_isSize`: the IUT of all `2|ι|` one-sided tests has size exactly the largest of their
  levels, by Theorem 2 along `σ → 0` at a boundary point.
* `tost_size` (**Section 4.1**, one coordinate, both levels `α`): the TOST is size `α`.
* `unequal_tails_size` (**Section 5.2**, interval (21)): levels `α₁`, `α₂` give size `max α₁ α₂`.
* `simultaneous_tost_size` (**Section 6.1**): TOSTs for AUC and `Cmax`, each at level `α`, give a
  size-`α` test of joint bioequivalence; at `α/2` each (Westlake's Bonferroni) the size is `α/2`.
-/
module

public import ExperimentLib.Papers.BergerHsu.IUT
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Pi

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Finset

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
