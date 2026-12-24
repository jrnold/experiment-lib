/-
Park & Wager (arXiv:2603.25032v2), §2.3 and §3.1.2 on the unit square: kernels, the cut norm of an
integrable function (Definition 2), graphs as step functions, graph convergence (Definition 3), the
remark after Definition 3, and Lemma 4 (`perturb`).

* `kernelCutNorm`: Definition 2, the supremum over measurable `S, T ⊆ [0, 1]`.
* `stepFn`: a matrix as a step function on the `n × n` grid. The paper leaves the values on the
  grid lines free; here cells are half-open, so the function is `0` at `u = 1` and `v = 1`.
* `kernelCutNorm_stepFn`: on step functions `kernelCutNorm` is the finite `cutNorm` of
  `CutNorm.lean`.
* `abs_block_le_kernelCutNorm`: the display after Definition 2.
* `GraphTendsto`: Definition 3. `graphTendsto_edgeDensity`: the remark after it.
* `perturb_kernel_tendsto`: Lemma 4. `isolateFirst_tendsto`: a sequence it applies to, along which
  Condition 3(b) fails.

TauCeti has the cut norm of a uniformly bounded symmetric kernel (`TauCeti.DenseGraphLimits`). The
paper needs unbounded integrable kernels, so the definition here is stated for those.
-/
module

public import ExperimentLib.Papers.ParkWager.CutNorm
public import ExperimentLib.Papers.ParkWager.Gaps
public import ExperimentLib.Papers.ParkWager.Relabel
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open scoped BigOperators Topology
open MeasureTheory Set Filter

namespace ExperimentLib

namespace ParkWager

/-! ### Definition 2: the cut norm -/

/-- The [unit square](goal) `[0, 1]²`. -/
abbrev unitSq : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- The [measurable subsets of `[0, 1]`](goal). -/
abbrev MeasSub : Type := {S : Set ℝ // MeasurableSet S ∧ S ⊆ Icc 0 1}

/-- **Definition 2.** The [cut norm](goal) `sup_{S, T} |∫_{S × T} A|` of [a function on the unit
square](hyp:A), over measurable `S, T ⊆ [0, 1]`. The paper defines it for integrable `A`. -/
noncomputable def kernelCutNorm (A : ℝ → ℝ → ℝ) : ℝ :=
  ⨆ ST : MeasSub × MeasSub, |∫ p in ST.1.1 ×ˢ ST.2.1, A p.1 p.2|

/-- [Integrability on the unit square](goal) of [a function of two variables](hyp:A). -/
abbrev SqIntegrable (A : ℝ → ℝ → ℝ) : Prop := IntegrableOn (fun p : ℝ × ℝ => A p.1 p.2) unitSq

/-- A [kernel](goal): [a function](hyp:A) that is symmetric, non-negative and integrable on
`[0, 1]²`. -/
structure IsKernel (A : ℝ → ℝ → ℝ) : Prop where
  symm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, A u v = A v u
  nonneg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ A u v
  integrable : SqIntegrable A

lemma measurableSet_unitSq : MeasurableSet unitSq := measurableSet_Icc.prod measurableSet_Icc

lemma abs_rect_le_l1 {A : ℝ → ℝ → ℝ} (hA : SqIntegrable A) (S T : MeasSub) :
    |∫ p in S.1 ×ˢ T.1, A p.1 p.2| ≤ ∫ p in unitSq, |A p.1 p.2| :=
  (abs_integral_le_integral_abs).trans <|
    setIntegral_mono_set hA.abs (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ hp => Set.prod_mono S.2.2 T.2.2 hp)

lemma bddAbove_rect {A : ℝ → ℝ → ℝ} (hA : SqIntegrable A) :
    BddAbove (range fun ST : MeasSub × MeasSub => |∫ p in ST.1.1 ×ˢ ST.2.1, A p.1 p.2|) :=
  ⟨_, by rintro _ ⟨ST, rfl⟩; exact abs_rect_le_l1 hA ST.1 ST.2⟩

instance : Nonempty MeasSub := ⟨⟨∅, MeasurableSet.empty, empty_subset _⟩⟩

lemma rect_le_kernelCutNorm {A : ℝ → ℝ → ℝ} (hA : SqIntegrable A) (S T : MeasSub) :
    |∫ p in S.1 ×ˢ T.1, A p.1 p.2| ≤ kernelCutNorm A :=
  le_ciSup (bddAbove_rect hA) (S, T)

lemma kernelCutNorm_le {A : ℝ → ℝ → ℝ} {c : ℝ}
    (h : ∀ S T : MeasSub, |∫ p in S.1 ×ˢ T.1, A p.1 p.2| ≤ c) : kernelCutNorm A ≤ c :=
  ciSup_le fun ST => h ST.1 ST.2

lemma kernelCutNorm_nonneg (A : ℝ → ℝ → ℝ) : 0 ≤ kernelCutNorm A :=
  Real.iSup_nonneg fun _ => abs_nonneg _

lemma SqIntegrable.mono_rect {A : ℝ → ℝ → ℝ} (hA : SqIntegrable A) (S T : MeasSub) :
    IntegrableOn (fun p : ℝ × ℝ => A p.1 p.2) (S.1 ×ˢ T.1) :=
  hA.mono_set (Set.prod_mono S.2.2 T.2.2)

lemma SqIntegrable.sub' {A B : ℝ → ℝ → ℝ} (hA : SqIntegrable A) (hB : SqIntegrable B) :
    SqIntegrable fun u v => A u v - B u v := Integrable.sub hA hB

lemma SqIntegrable.const_mul' {A : ℝ → ℝ → ℝ} (hA : SqIntegrable A) (c : ℝ) :
    SqIntegrable fun u v => c * A u v := Integrable.const_mul hA c

/-- The triangle inequality for the cut norm of [integrable functions](hyp:hA,hB). -/
theorem kernelCutNorm_add_le {A B : ℝ → ℝ → ℝ} (hA : SqIntegrable A) (hB : SqIntegrable B) :
    kernelCutNorm (fun u v => A u v + B u v) ≤ kernelCutNorm A + kernelCutNorm B :=
  kernelCutNorm_le fun S T => by
    rw [integral_add (hA.mono_rect S T) (hB.mono_rect S T)]
    exact (abs_add_le _ _).trans
      (add_le_add (rect_le_kernelCutNorm hA S T) (rect_le_kernelCutNorm hB S T))

/-! ### Matrices as step functions -/

variable {n : ℕ}

/-- The [`i`-th cell](goal) `[i/n, (i + 1)/n)` of the partition of `[0, 1)` into `n` intervals. -/
noncomputable def cell (n : ℕ) (i : Fin n) : Set ℝ := Ico ((i : ℝ) / n) (((i : ℝ) + 1) / n)

/-- [The step function](goal) on the `n × n` grid with cell values [`M i j`](hyp:M). -/
noncomputable def stepFn (M : Fin n → Fin n → ℝ) (u v : ℝ) : ℝ :=
  ∑ i, ∑ j, (cell n i ×ˢ cell n j).indicator (fun _ => M i j) (u, v)

lemma measurableSet_cell (i : Fin n) : MeasurableSet (cell n i) := measurableSet_Ico

lemma cell_subset (i : Fin n) : cell n i ⊆ Icc 0 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  rintro u ⟨h1, h2⟩
  exact ⟨le_trans (by positivity) h1, h2.le.trans ((div_le_one hn).mpr hi)⟩

lemma volume_cell (i : Fin n) : volume.real (cell n i) = 1 / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
  rw [cell, Real.volume_real_Ico_of_le (by gcongr; linarith)]
  ring

lemma eq_of_mem_cell {i j : Fin n} {u : ℝ} (hi : u ∈ cell n i) (hj : u ∈ cell n j) : i = j := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
  have h1 := (div_lt_div_iff_of_pos_right hn).mp (hi.1.trans_lt hj.2)
  have h2 := (div_lt_div_iff_of_pos_right hn).mp (hj.1.trans_lt hi.2)
  have h1' : (i : ℕ) < j + 1 := by exact_mod_cast h1
  have h2' : (j : ℕ) < i + 1 := by exact_mod_cast h2
  exact Fin.ext (by omega)

lemma integrable_cell (M : Fin n → Fin n → ℝ) (s : Set (ℝ × ℝ)) (i j : Fin n) :
    IntegrableOn ((cell n i ×ˢ cell n j).indicator fun _ => M i j) s := by
  have hm := (measurableSet_cell i).prod (measurableSet_cell j)
  refine Integrable.integrableOn ((integrable_indicator_iff hm).mpr ?_)
  refine integrableOn_const ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp [cell, Real.volume_Ico, ENNReal.mul_eq_top]

lemma sqIntegrable_stepFn (M : Fin n → Fin n → ℝ) : SqIntegrable (stepFn M) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_cell M _ i j

/-- The integral of a step function over a measurable rectangle. -/
lemma integral_stepFn (M : Fin n → Fin n → ℝ) (S T : Set ℝ) :
    ∫ p in S ×ˢ T, stepFn M p.1 p.2
      = ∑ i, ∑ j, volume.real (S ∩ cell n i) * volume.real (T ∩ cell n j) * M i j := by
  unfold stepFn
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_cell M _ i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_cell M _ i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [setIntegral_indicator ((measurableSet_cell i).prod (measurableSet_cell j)),
    Set.prod_inter_prod, setIntegral_const, Measure.volume_eq_prod, measureReal_prod_prod,
    smul_eq_mul]

/-- The total integral of a step function is the average of its cells. -/
lemma integral_unitSq_stepFn (M : Fin n → Fin n → ℝ) :
    ∫ p in unitSq, stepFn M p.1 p.2 = (∑ i, ∑ j, M i j) / (n : ℝ) ^ 2 := by
  rw [integral_stepFn, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inter_eq_right.mpr (cell_subset i), inter_eq_right.mpr (cell_subset j), volume_cell,
    volume_cell]
  ring

lemma stepFn_nonneg {M : Fin n → Fin n → ℝ} (hM : ∀ i j, 0 ≤ M i j) (u v : ℝ) :
    0 ≤ stepFn M u v :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => hM i j) _

lemma stepFn_add (M N : Fin n → Fin n → ℝ) (u v : ℝ) :
    stepFn (fun i j => M i j + N i j) u v = stepFn M u v + stepFn N u v := by
  simp only [stepFn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (u, v) ∈ cell n i ×ˢ cell n j <;> simp [h]

lemma stepFn_smul (c : ℝ) (M : Fin n → Fin n → ℝ) (u v : ℝ) :
    stepFn (fun i j => c * M i j) u v = c * stepFn M u v := by
  simp only [stepFn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (u, v) ∈ cell n i ×ˢ cell n j <;> simp [h]

lemma iUnion_cell_inter (S : Finset (Fin n)) (j : Fin n) :
    volume.real ((⋃ i ∈ S, cell n i) ∩ cell n j) = if j ∈ S then 1 / (n : ℝ) else 0 := by
  split_ifs with h
  · rw [inter_eq_right.mpr (fun u hu => mem_iUnion₂.mpr ⟨j, h, hu⟩), volume_cell]
  · rw [show (⋃ i ∈ S, cell n i) ∩ cell n j = ∅ from ?_, measureReal_empty]
    refine eq_empty_of_forall_notMem fun u hu => ?_
    obtain ⟨i, hi, hui⟩ := mem_iUnion₂.mp hu.1
    exact h (eq_of_mem_cell hui hu.2 ▸ hi)

/-- [Unions of cells](goal), as measurable subsets of `[0, 1]`, for [a set of units](hyp:S). -/
noncomputable def cellUnion (S : Finset (Fin n)) : MeasSub :=
  ⟨⋃ i ∈ S, cell n i, Finset.measurableSet_biUnion _ fun i _ => measurableSet_cell i,
    iUnion₂_subset fun i _ => cell_subset i⟩

lemma abs_div_sq (x y : ℝ) : |x| / y ^ 2 = |x / y ^ 2| := by
  rw [abs_div, abs_of_nonneg (sq_nonneg y)]

/-- **The cut norm of a step function.** The supremum over measurable sets is [the maximum over
unions of cells](goal), `cutNorm M = max_{S, T} |∑_{i ∈ S, j ∈ T} M i j| / n²`. -/
theorem kernelCutNorm_stepFn (M : Fin n → Fin n → ℝ) : kernelCutNorm (stepFn M) = cutNorm M := by
  apply le_antisymm
  · refine kernelCutNorm_le fun S T => ?_
    have hw : ∀ (S : MeasSub) (i : Fin n),
        0 ≤ n * volume.real (S.1 ∩ cell n i) ∧ n * volume.real (S.1 ∩ cell n i) ≤ 1 := by
      intro S i
      have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
      refine ⟨by positivity, ?_⟩
      have h : volume.real (S.1 ∩ cell n i) ≤ volume.real (cell n i) :=
        measureReal_mono inter_subset_right (by simp [cell, Real.volume_Ico])
      rw [volume_cell] at h
      calc n * volume.real (S.1 ∩ cell n i) ≤ n * (1 / n) := by gcongr
        _ = 1 := by field_simp
    refine le_trans (le_of_eq ?_) (abs_bilinear_le_cutNorm M _ _ (hw S) (hw T))
    rw [integral_stepFn, Fintype.card_fin, abs_div_sq, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
    field_simp
  · refine cutNorm_le_of _ _ fun S T => ?_
    refine le_trans (le_of_eq ?_)
      (rect_le_kernelCutNorm (sqIntegrable_stepFn M) (cellUnion S) (cellUnion T))
    simp only [cellUnion, integral_stepFn, iUnion_cell_inter, Fintype.card_fin]
    rw [abs_div_sq]
    congr 1
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_div]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ S)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun i => i ∉ S) fun i hi => by
      simp [(Finset.mem_filter.mp hi).2], add_zero]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    simp only [hi, ite_true]
    ring

/-- **The display after Definition 2.** For [graphs `A, B` on `n` vertices](hyp:A,B) and [sets of
vertices](hyp:S,T), [`|(1/n²) ∑_{i ∈ S} ∑_{j ∈ T} (A(i, j) − B(i, j))| ≤ ‖A − B‖_□`](goal). -/
theorem abs_block_le_kernelCutNorm (A B : Graph (Fin n)) (S T : Finset (Fin n)) :
    |1 / (n : ℝ) ^ 2 * ∑ i ∈ S, ∑ j ∈ T, (adj A i j - adj B i j)|
      ≤ kernelCutNorm (fun u v => stepFn (adj A) u v - stepFn (adj B) u v) := by
  have he : (fun u v => stepFn (adj A) u v - stepFn (adj B) u v)
      = stepFn (fun i j => adj A i j - adj B i j) := by
    funext u v
    have h := stepFn_add (adj A) (fun i j => -1 * adj B i j) u v
    rw [stepFn_smul] at h
    rw [show (fun i j => adj A i j - adj B i j) = fun i j => adj A i j + -1 * adj B i j by
      funext i j; ring, h]
    ring
  rw [he, kernelCutNorm_stepFn, abs_mul, abs_of_nonneg (by positivity), one_div_mul_eq_div]
  simpa using le_cutNorm (fun i j => adj A i j - adj B i j) S T

/-! ### Definition 3 and the remark after it -/

/-- **Definition 3.** [Convergence at scale `ρₙ`](goal) of [graphs `Gₙ` on `n` vertices](hyp:G) to
[a kernel](hyp:A): `‖ρₙ⁻¹ Gₙ^φ − A‖_□ → 0` for some permutations `φₙ`. -/
def GraphTendsto (G : ∀ n, Graph (Fin n)) (ρ : ℕ → ℝ) (A : ℝ → ℝ → ℝ) : Prop :=
  ∃ φ : ∀ n, Equiv.Perm (Fin n), Tendsto (fun n => kernelCutNorm fun u v =>
    (ρ n)⁻¹ * stepFn (adj (relabel (G n) (φ n))) u v - A u v) atTop (𝓝 0)

lemma sum_adj_relabel (G : Graph (Fin n)) (φ : Equiv.Perm (Fin n)) :
    ∑ i, ∑ j, adj (relabel G φ) i j = ∑ i, ∑ j, adj G i j := by
  rw [← Equiv.sum_comp φ fun i => ∑ j, adj G i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp φ fun j => adj G (φ i) j]
  exact Finset.sum_congr rfl fun j _ => by simp only [adj, mem_relabel]

lemma adj_nonneg (G : Graph (Fin n)) (i j : Fin n) : 0 ≤ adj G i j := by
  unfold adj; split_ifs <;> norm_num

/-- The unit interval, as a measurable subset of itself. -/
def fullSet : MeasSub := ⟨Icc 0 1, measurableSet_Icc, Subset.rfl⟩

/-- **The remark after Definition 3.** If [`Gₙ` converges to a kernel `A` at scale
`ρₙ`](hyp:hA,hG), then [`‖Gₙ‖₁/ρₙ → ‖A‖₁`](goal), with `L¹` norms on `[0, 1]²`. -/
theorem graphTendsto_edgeDensity (G : ∀ n, Graph (Fin n)) (ρ : ℕ → ℝ) (A : ℝ → ℝ → ℝ)
    (hA : IsKernel A) (hG : GraphTendsto G ρ A) :
    Tendsto (fun n => (∫ p in unitSq, |stepFn (adj (G n)) p.1 p.2|) / ρ n) atTop
      (𝓝 (∫ p in unitSq, |A p.1 p.2|)) := by
  obtain ⟨φ, hφ⟩ := hG
  have hAabs : ∫ p in unitSq, |A p.1 p.2| = ∫ p in unitSq, A p.1 p.2 :=
    setIntegral_congr_fun measurableSet_unitSq fun p hp =>
      abs_of_nonneg (hA.nonneg _ hp.1 _ hp.2)
  have hmass : ∀ n, (∫ p in unitSq, |stepFn (adj (G n)) p.1 p.2|) / ρ n
      = ∫ p in unitSq, (ρ n)⁻¹ * stepFn (adj (relabel (G n) (φ n))) p.1 p.2 := fun n => by
    simp only [abs_of_nonneg (stepFn_nonneg (adj_nonneg (G n)) _ _)]
    rw [integral_const_mul, integral_unitSq_stepFn, integral_unitSq_stepFn, sum_adj_relabel,
      inv_mul_eq_div]
  rw [hAabs, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hφ
  have hi : SqIntegrable fun u v => (ρ n)⁻¹ * stepFn (adj (relabel (G n) (φ n))) u v :=
    SqIntegrable.const_mul' (sqIntegrable_stepFn _) _
  rw [hmass, ← integral_sub hi hA.integrable, Real.norm_eq_abs]
  exact rect_le_kernelCutNorm (SqIntegrable.sub' hi hA.integrable) fullSet fullSet

/-! ### Lemma 4 -/

lemma cutNorm_scaled_sub_le (A B : Graph (Fin n)) (ρ : ℝ) (hρ : 0 < ρ) :
    cutNorm (fun i j => ρ⁻¹ * adj B i j - ρ⁻¹ * adj A i j)
      ≤ 2 * (numDiff A B : ℝ) / ((n : ℝ) ^ 2 * ρ) := by
  have h := perturb_finite A B (fun i j => ρ⁻¹ * adj A i j) ρ hρ
  have h0 : cutNorm (fun i j => ρ⁻¹ * adj A i j - ρ⁻¹ * adj A i j) ≤ 0 :=
    (cutNorm_le_l1 _).trans (by simp)
  rw [Fintype.card_fin] at h
  linarith

/-- **Lemma 4 (`perturb`).** Let [`L` be integrable on the unit square](hyp:hL) (any kernel is)
and [`ρₙ > 0`](hyp:hρ). If [`‖ρₙ⁻¹Aₙ − L‖_□ → 0`](hyp:hA) and [`Bₙ` differs from `Aₙ` on `o(n²ρₙ)`
unordered pairs of vertices](hyp:hk), then [`‖ρₙ⁻¹Bₙ − L‖_□ → 0`](goal). -/
theorem perturb_kernel_tendsto (A B : ∀ n, Graph (Fin n)) (L : ℝ → ℝ → ℝ) (hL : SqIntegrable L)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hA : Tendsto (fun n => kernelCutNorm fun u v => (ρ n)⁻¹ * stepFn (adj (A n)) u v - L u v)
      atTop (𝓝 0))
    (hk : Tendsto (fun n : ℕ => (numDiff (A n) (B n) : ℝ) / ((n : ℝ) ^ 2 * ρ n)) atTop (𝓝 0)) :
    Tendsto (fun n => kernelCutNorm fun u v => (ρ n)⁻¹ * stepFn (adj (B n)) u v - L u v)
      atTop (𝓝 0) := by
  have hsum := hA.add (hk.const_mul 2)
  simp only [mul_zero, add_zero] at hsum
  refine squeeze_zero (fun n => kernelCutNorm_nonneg _) (fun n => ?_) hsum
  have hsplit : (fun u v => (ρ n)⁻¹ * stepFn (adj (B n)) u v - L u v)
      = fun u v => ((ρ n)⁻¹ * stepFn (adj (A n)) u v - L u v)
        + stepFn (fun i j => (ρ n)⁻¹ * adj (B n) i j - (ρ n)⁻¹ * adj (A n) i j) u v := by
    funext u v
    have h := stepFn_add (fun i j => (ρ n)⁻¹ * adj (B n) i j)
      (fun i j => -(ρ n)⁻¹ * adj (A n) i j) u v
    rw [stepFn_smul, stepFn_smul] at h
    rw [show (fun i j => (ρ n)⁻¹ * adj (B n) i j - (ρ n)⁻¹ * adj (A n) i j)
      = fun i j => (ρ n)⁻¹ * adj (B n) i j + -(ρ n)⁻¹ * adj (A n) i j by funext i j; ring, h]
    ring
  rw [hsplit]
  refine (kernelCutNorm_add_le
    (SqIntegrable.sub' (SqIntegrable.const_mul' (sqIntegrable_stepFn _) _) hL)
    (sqIntegrable_stepFn _)).trans (add_le_add_right ?_ _)
  rw [kernelCutNorm_stepFn, ← mul_div_assoc]
  exact cutNorm_scaled_sub_le (A n) (B n) (ρ n) (hρ n)

/-! ### A sequence for Lemma 4 along which Condition 3(b) fails -/

/-- [The complete graph on `n` vertices with every edge at the first vertex deleted](goal). -/
def isolateFirst : ∀ n, Graph (Fin n)
  | 0 => Graph.complete (Fin 0)
  | n + 1 => isolate (Graph.complete (Fin (n + 1))) 0

/-- The constant graphon `1` is a kernel. -/
theorem isKernel_one : IsKernel fun _ _ => 1 where
  symm _ _ _ _ := rfl
  nonneg _ _ _ _ := zero_le_one
  integrable := by
    refine integrableOn_const ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp

/-- The step function of the all-ones matrix differs from `1` by a function of cut norm `0`. -/
lemma kernelCutNorm_one_sub (hn : 0 < n) :
    kernelCutNorm (fun u v => stepFn (fun _ _ : Fin n => (1 : ℝ)) u v - 1) ≤ 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hle : ∀ u v, stepFn (fun _ _ : Fin n => (1 : ℝ)) u v ≤ 1 := by
    intro u v
    unfold stepFn
    by_cases h : ∃ i j : Fin n, (u, v) ∈ cell n i ×ˢ cell n j
    · obtain ⟨i, j, hij⟩ := h
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp [hij]
      · exact fun j' _ hj' => indicator_of_notMem
          (fun h' : (u, v) ∈ cell n i ×ˢ cell n j' => hj' (eq_of_mem_cell h'.2 hij.2)) _
      · simp
      · exact fun i' _ hi' => Finset.sum_eq_zero fun j' _ => indicator_of_notMem
          (fun h' : (u, v) ∈ cell n i' ×ˢ cell n j' => hi' (eq_of_mem_cell h'.1 hij.1)) _
      · simp
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        indicator_of_notMem (fun h' => h ⟨i, j, h'⟩) _)) zero_le_one
  have hi := SqIntegrable.sub' (sqIntegrable_stepFn fun _ _ : Fin n => (1 : ℝ))
    isKernel_one.integrable
  refine kernelCutNorm_le fun S T => (abs_rect_le_l1 hi S T).trans (le_of_eq ?_)
  have he : ∀ p : ℝ × ℝ, |stepFn (fun _ _ : Fin n => (1 : ℝ)) p.1 p.2 - 1|
      = 1 - stepFn (fun _ _ : Fin n => (1 : ℝ)) p.1 p.2 := fun p => by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hle _ _))]
  simp only [he]
  rw [integral_sub isKernel_one.integrable (sqIntegrable_stepFn _), integral_unitSq_stepFn,
    setIntegral_const, Measure.volume_eq_prod, measureReal_prod_prod]
  simp
  field_simp
  simp

/-- `Kₙ` converges to the constant graphon `1` in cut norm. -/
theorem complete_tendsto_one :
    Tendsto (fun n : ℕ => kernelCutNorm fun u v =>
      (1 : ℝ)⁻¹ * stepFn (adj (Graph.complete (Fin n))) u v - 1) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => kernelCutNorm_nonneg _) ?_
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hsplit : (fun u v => (1 : ℝ)⁻¹ * stepFn (adj (Graph.complete (Fin n))) u v - 1)
      = fun u v => stepFn (fun i j => adj (Graph.complete (Fin n)) i j - 1) u v
        + (stepFn (fun _ _ : Fin n => (1 : ℝ)) u v - 1) := by
    funext u v
    have h := stepFn_add (fun i j => adj (Graph.complete (Fin n)) i j - 1) (fun _ _ => 1) u v
    simp only [sub_add_cancel] at h
    rw [inv_one, one_mul, h]
    ring
  rw [hsplit]
  refine (kernelCutNorm_add_le (sqIntegrable_stepFn _)
    (SqIntegrable.sub' (sqIntegrable_stepFn _) isKernel_one.integrable)).trans ?_
  rw [kernelCutNorm_stepFn]
  have h := cutNorm_complete_sub_one (U := Fin n)
  rw [Fintype.card_fin] at h
  linarith [kernelCutNorm_one_sub hn]

/-- **Witness for Lemma 4, and what it does not keep.** Deleting every edge at the first vertex
of `Kₙ` changes `n − 1` pairs, so by Lemma 4 [the graphs still converge to the constant graphon
`1`](goal) at `ρₙ = 1`. The first vertex has degree `0` for every `n`. -/
theorem isolateFirst_tendsto :
    Tendsto (fun n : ℕ => kernelCutNorm fun u v =>
        (1 : ℝ)⁻¹ * stepFn (adj (isolateFirst n)) u v - 1) atTop (𝓝 0)
      ∧ ∀ n : ℕ, ((isolateFirst (n + 1)).N 0).card = 0 := by
  refine ⟨perturb_kernel_tendsto (fun n => Graph.complete (Fin n)) isolateFirst (fun _ _ => 1)
    isKernel_one.integrable (fun _ => 1) (fun _ => one_pos) complete_tendsto_one ?_,
    fun n => by simp [isolateFirst, isolate]⟩
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_eq_add_one, isolateFirst]
  rw [numDiff_isolate_complete, Fintype.card_fin, Nat.add_sub_cancel, mul_one]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- The graphs of `isolateFirst_tendsto` converge in the sense of Definition 3. -/
theorem isolateFirst_graphTendsto : GraphTendsto isolateFirst (fun _ => 1) fun _ _ => 1 := by
  refine ⟨fun _ => Equiv.refl _, isolateFirst_tendsto.1.congr fun n => ?_⟩
  have h : relabel (isolateFirst n) (Equiv.refl _) = isolateFirst n := by
    simp [relabel]
  rw [h]

/-- **Witness for the remark after Definition 3.** The edge densities of the graphs of
`isolateFirst_tendsto` [converge to `‖1‖₁`](goal). -/
theorem isolateFirst_edgeDensity :
    Tendsto (fun n => (∫ p in unitSq, |stepFn (adj (isolateFirst n)) p.1 p.2|) / 1) atTop
      (𝓝 (∫ _p in unitSq, |(1 : ℝ)|)) :=
  graphTendsto_edgeDensity isolateFirst (fun _ => 1) (fun _ _ => 1) isKernel_one
    isolateFirst_graphTendsto

end ParkWager

end ExperimentLib
