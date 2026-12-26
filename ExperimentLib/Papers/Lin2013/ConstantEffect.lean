module

public import ExperimentLib.Papers.Lin2013.Bias

/-!
# Lin (2013): the bias under a constant treatment effect can diverge

Section 7.3 of Lin (arXiv:1208.2301) says that with a constant treatment effect the bias of
`ATÊ_adj` is of order `n ^ (-3/2)` or smaller. Under Conditions 1-3 this fails in unbalanced
designs. In the populations `constS` the treatment has no effect, the covariate is `1` for the first
third of the subjects and `0` for the others, except that the first subject is moved by a tiny
amount, and a third of the subjects are treated. If the treated subjects are the first third, the
covariate is almost constant within both groups and the slope is very large.

## Main definitions

* `constS`: the counterexample.

## Main results

* `constS_conditions`, `constS_effect`, `tendsto_bias_adj_const`.

## References

* [lin2013]
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open ExperimentLib.Statistics.Regression ExperimentLib.Statistics.DesignBased
open scoped Matrix Topology Matrix.Norms.Elementwise

namespace ExperimentLib.Lin2013

/-- The size of the perturbation: `1 / (n * n.choose (n / 3))`. -/
noncomputable def constEps (n : ℕ) : ℝ := 1 / ((n : ℝ) * (n.choose (n / 3) : ℝ))

/-- The covariate: `1` for the first `n / 3` subjects and `0` for the others, except that
`constEps n` is added for the first subject. -/
noncomputable def constZ (n : ℕ) (i : Fin n) : ℝ :=
  (if (i : ℕ) < n / 3 then 1 else 0) + constEps n * if (i : ℕ) = 0 then 1 else 0

/-- The counterexample: both potential outcomes are `1` for the first subject and `0` for the
others, and a third of the subjects are assigned to group `A`. -/
noncomputable def constS : Populations Unit where
  a _ i := if (i : ℕ) = 0 then 1 else 0
  b _ i := if (i : ℕ) = 0 then 1 else 0
  z n i _ := constZ n i
  nA n := n / 3
  nA_le n := Nat.div_le_self n 3

/-- The treatment has no effect on any subject. -/
theorem constS_effect (n : ℕ) (i : Fin n) : constS.a n i - constS.b n i = 0 := sub_self _

lemma choose_third_pos (n : ℕ) : (1 : ℝ) ≤ (n.choose (n / 3) : ℝ) := by
  exact_mod_cast Nat.choose_pos (Nat.div_le_self n 3)

lemma constEps_nonneg (n : ℕ) : 0 ≤ constEps n := by unfold constEps; positivity

lemma constEps_le (n : ℕ) : constEps n ≤ 1 / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [constEps]
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    unfold constEps
    gcongr
    nlinarith [choose_third_pos n]

lemma constEps_le_one (n : ℕ) : constEps n ≤ 1 := by
  refine (constEps_le n).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (div_le_one (by linarith)).2 this

lemma constZ_nonneg (n : ℕ) (i : Fin n) : 0 ≤ constZ n i := by
  have h0 := constEps_nonneg n
  unfold constZ
  split_ifs <;> linarith

lemma constZ_le (n : ℕ) (i : Fin n) : constZ n i ≤ 2 := by
  have h0 := constEps_nonneg n
  have h1 := constEps_le_one n
  unfold constZ
  split_ifs <;> linarith

lemma third_bounds (n : ℕ) :
    3 * ((n / 3 : ℕ) : ℝ) ≤ n ∧ (n : ℝ) - 2 ≤ 3 * ((n / 3 : ℕ) : ℝ) := by
  have h1 : 3 * (n / 3) ≤ n := by omega
  have h2 : n ≤ 3 * (n / 3) + 2 := by omega
  have h1' : 3 * ((n / 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ 3 * ((n / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h2
  exact ⟨h1', by linarith⟩

lemma tendsto_third : Tendsto (fun n : ℕ ↦ ((n / 3 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 3)) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h : Tendsto (fun n : ℕ ↦ 1 / 3 - 2 / 3 * (1 / (n : ℝ))) atTop (𝓝 (1 / 3)) := by
    simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).sub (hinv.const_mul (2 / 3))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := third_bounds n
    rw [le_div_iff₀ hn', sub_mul, mul_assoc, one_div_mul_cancel hn'.ne']
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := third_bounds n
    rw [div_le_iff₀ hn']
    linarith

/-- A quantity that differs from the indicator of the first third only for the first subject, and
there by at most `3`, has limiting mean `1 / 3`. -/
lemma tendsto_mean_third {q : ∀ n, Fin n → ℝ}
    (h : ∀ n i, |q n i - if (i : ℕ) < n / 3 then 1 else 0| ≤ 3 * if (i : ℕ) = 0 then 1 else 0) :
    Tendsto (fun n ↦ fpMean (q n)) atTop (𝓝 (1 / 3)) := by
  have hinv : Tendsto (fun n : ℕ ↦ 3 * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (3 : ℝ)
  have h1 : ∀ n, fpMean (fun i : Fin n ↦ if (i : ℕ) < n / 3 then (1 : ℝ) else 0) =
      ((n / 3 : ℕ) : ℝ) / n := fun n ↦ by
    rw [fpMean_def, Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right (Nat.div_le_self n 3),
      Fintype.card_fin]
  have h2 : Tendsto (fun n ↦ fpMean (q n) - ((n / 3 : ℕ) : ℝ) / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hinv
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← h1, ← fpMean_sub, Real.norm_eq_abs, fpMean_def, abs_div, Nat.abs_cast, Fintype.card_fin,
      mul_one_div]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ h n i).trans (le_of_eq ?_))
    rw [← Finset.mul_sum, sum_ite_first hn, mul_one]
  simpa using h2.add tendsto_third

/-- A quantity that is zero except for the first subject, and there at most `2`, has limiting
mean `0`. -/
lemma tendsto_mean_first {q : ∀ n, Fin n → ℝ}
    (h : ∀ n i, |q n i| ≤ 2 * if (i : ℕ) = 0 then 1 else 0) :
    Tendsto (fun n ↦ fpMean (q n)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ 2 * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  refine squeeze_zero_norm' ?_ hinv
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs, fpMean_def, abs_div, Nat.abs_cast, Fintype.card_fin, mul_one_div]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ h n i).trans (le_of_eq ?_))
  rw [← Finset.mul_sum, sum_ite_first hn, mul_one]

/-- The counterexample satisfies Conditions 1-3 with `p = 1 / 3`. -/
theorem constS_conditions : Conditions constS (1 / 3) := by
  have hy : ∀ n (i : Fin n), |if (i : ℕ) = 0 then (1 : ℝ) else 0| ≤ 2 := fun n i ↦ by
    split_ifs <;> norm_num
  have hz : ∀ n (i : Fin n), |constZ n i| ≤ 2 := fun n i ↦
    abs_le.2 ⟨by linarith [constZ_nonneg n i], constZ_le n i⟩
  refine conditions_of_bounded (B := 2) (mz := 1 / 3) (mzz := 1 / 3) hy hy hz
    (tendsto_mean_third fun n i ↦ ?_) (tendsto_mean_third fun n i ↦ ?_) (by norm_num)
    ⟨0, tendsto_mean_first fun n i ↦ ?_⟩ ⟨0, tendsto_mean_first fun n i ↦ ?_⟩
    ⟨0, tendsto_mean_first fun n i ↦ ?_⟩ ⟨0, tendsto_mean_first fun n i ↦ ?_⟩
    ⟨0, tendsto_mean_first fun n i ↦ ?_⟩ ⟨0, tendsto_mean_first fun n i ↦ ?_⟩
    ⟨0, tendsto_mean_first fun n i ↦ ?_⟩ tendsto_third (by norm_num) (by norm_num)
  · have h0 := constEps_nonneg n
    have h1 := constEps_le_one n
    simp only [constS, constZ, add_sub_cancel_left]
    split_ifs
    · rw [mul_one, abs_of_nonneg h0]; linarith
    · simp
  · have h0 := constEps_nonneg n
    have h1 := constEps_le_one n
    simp only [constS, constZ]
    rw [abs_le]
    constructor <;> split_ifs <;> nlinarith
  iterate 5 · simp only [constS]; split_ifs <;> simp
  all_goals
    have h2 := hz n i
    simp only [constS]
    split_ifs
    · simpa using h2
    · simp

/-- The assignment that puts the first `n / 3` subjects in group `A`. -/
def badThird (n : ℕ) : Fin n → Bool := fun i ↦ decide ((i : ℕ) < n / 3)

lemma card_badThird (n : ℕ) : (armSet (badThird n) true).card = n / 3 := by
  rw [armSet_def]
  simpa [badThird, Fin.card_filter_val_lt] using Nat.div_le_self n 3

/-- The sum of products when only the subject `i₀` has a nonzero outcome. -/
lemma sumProd_single {ι : Type*} [Fintype ι] {T : ι → Bool} {w Y : ι → ℝ} {i₀ : ι}
    (h1 : Y i₀ = 1) (h0 : ∀ i, i ≠ i₀ → Y i = 0) (g : Bool) :
    sumProd T w Y g = if T i₀ = g then w i₀ - armMean T w g else 0 := by
  rw [sumProd]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem i₀ (mem_armSet.2 h) fun i _ hi ↦ by rw [h0 i hi, mul_zero],
      h1, mul_one]
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [h0 i (fun e ↦ h (e ▸ mem_armSet.1 hi)), mul_zero]

lemma armMean_mem_Icc {ι : Type*} [Fintype ι] {T : ι → Bool} {q : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ B) (g : Bool) :
    0 ≤ armMean T q g ∧ armMean T q g ≤ B :=
  ⟨by rw [armMean_def]; exact div_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i) (by positivity),
    (abs_le.1 (abs_armMean_le hB (fun i ↦ abs_le.2 ⟨by linarith [h0 i], h1 i⟩) g)).2⟩

/-- Bounds on `ATÊ_adj` for each assignment of the counterexample. -/
lemma constS_bound {n : ℕ} (hn : 6 ≤ n) {T : Fin n → Bool} (hT : (armSet T true).card = n / 3) :
    (T ≠ badThird n → ateAdj T (constS.Y n T) (constS.z n) ≤ 9) ∧
    (T = badThird n → ateAdj T (constS.Y n T) (constS.z n) ≤ 1 - 1 / (2 * constEps n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hε : 0 < constEps n := by
    have := choose_third_pos n
    unfold constEps; positivity
  let i₀ : Fin n := ⟨0, by omega⟩
  have hY : ∀ i, constS.Y n T i = if (i : ℕ) = 0 then 1 else 0 := fun i ↦ by
    simp only [Populations.Y, observed, constS]
    split_ifs <;> rfl
  have hY1 : constS.Y n T i₀ = 1 := by rw [hY]; simp [i₀]
  have hY0 : ∀ i, i ≠ i₀ → constS.Y n T i = 0 := fun i hi ↦ by
    rw [hY]; exact ite_eq_right fun h ↦ hi (Fin.ext h)
  have hYb := fun g ↦ armMean_mem_Icc (T := T) (q := constS.Y n T) zero_le_one
    (fun i ↦ by rw [hY]; split_ifs <;> norm_num) (fun i ↦ by rw [hY]; split_ifs <;> norm_num) g
  have hzb := fun g ↦ armMean_mem_Icc (T := T) (q := constZ n) zero_le_two (constZ_nonneg n)
    (constZ_le n) g
  have hz0 : constZ n i₀ = 1 + constEps n := by
    have h1 : 0 < n / 3 := by omega
    simp [constZ, i₀, h1]
  have hzero : ∀ i : Fin n, n / 3 ≤ (i : ℕ) → constZ n i = 0 := fun i hi ↦ by
    have h1 : ¬ (i : ℕ) < n / 3 := by omega
    have h2 : (i : ℕ) ≠ 0 := by omega
    simp [constZ, h1, h2]
  have hS0 : ∀ g, 0 ≤ sumSq T (constZ n) g := fun g ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hSP := fun g ↦ sumProd_single (T := T) (w := constZ n) hY1 hY0 g
  have hest : IsUnit (gramMatrix (adjDesign T (constS.z n))).det →
      ateAdj T (constS.Y n T) (constS.z n) =
        armMean T (constS.Y n T) true - armMean T (constS.Y n T) false -
          (armMean T (constZ n) true - armMean T (constZ n) false) *
            slopeAdj T (constS.Y n T) (constS.z n) () := fun hX ↦ by
    rw [ateAdj_eq hX, adjMean_unit, adjMean_unit]
    change _ - (armMean T (constZ n) true - _) * _ - (_ - (armMean T (constZ n) false - _) * _) = _
    ring
  have hnormal : IsUnit (gramMatrix (adjDesign T (constS.z n))).det →
      slopeAdj T (constS.Y n T) (constS.z n) () *
        (sumSq T (constZ n) true + sumSq T (constZ n) false) =
      constZ n i₀ - armMean T (constZ n) (T i₀) := fun hX ↦ by
    have h := slopeAdj_mul hX (constS.Y n T)
    change _ * (sumSq T (constZ n) true + sumSq T (constZ n) false) =
      sumProd T (constZ n) _ true + sumProd T (constZ n) _ false at h
    rw [h, hSP, hSP]
    cases T i₀ <;> simp
  constructor
  · intro hne
    by_cases hX : IsUnit (gramMatrix (adjDesign T (constS.z n))).det
    · -- The group of the first subject has a member from outside the first third.
      obtain ⟨j, hj, hj2⟩ : ∃ j, T j = T i₀ ∧ n / 3 ≤ (j : ℕ) := by
        by_contra hcon
        push Not at hcon
        have hsub : armSet T (T i₀) ⊆ armSet (badThird n) true := fun i hi ↦
          mem_armSet.2 (by simpa [badThird] using hcon i (mem_armSet.1 hi))
        have hle := Finset.card_le_card hsub
        rw [card_badThird] at hle
        cases h0 : T i₀
        · rw [h0] at hle
          have h1 := card_armSet_false_of_mem_creAssignmentSet (mem_creAssignmentSet.2 hT)
          rw [h1, Fintype.card_fin] at hle
          omega
        · rw [h0] at hsub
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hT, card_badThird])
          refine hne (funext fun i ↦ ?_)
          have h1 : T i = true ↔ badThird n i = true := by
            rw [← mem_armSet, ← mem_armSet, heq]
          exact Bool.eq_iff_iff.2 h1
      have hzj := hzero j hj2
      have hij : i₀ ≠ j := fun h ↦ by rw [← h, hz0] at hzj; linarith
      have hS : 1 / 2 ≤ sumSq T (constZ n) (T i₀) := by
        have hsub : ({i₀, j} : Finset (Fin n)) ⊆ armSet T (T i₀) := by
          intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact mem_armSet.2 rfl
          · rw [Finset.mem_singleton.1 hi]; exact mem_armSet.2 hj
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun i ↦ (constZ n i - armMean T (constZ n) (T i₀)) ^ 2) hsub
          fun i _ _ ↦ sq_nonneg _
        rw [Finset.sum_pair hij, hz0, hzj] at h1
        change _ ≤ ∑ i ∈ armSet T (T i₀), (constZ n i - armMean T (constZ n) (T i₀)) ^ 2
        refine le_trans ?_ h1
        set m := armMean T (constZ n) (T i₀)
        nlinarith [sq_nonneg (1 + constEps n - m + (0 - m)), sq_nonneg (constEps n)]
      have hS' : 1 / 2 ≤ sumSq T (constZ n) true + sumSq T (constZ n) false := by
        have h1 := hS0 true
        have h2 := hS0 false
        cases h : T i₀ <;> rw [h] at hS <;> linarith
      have hq := hnormal hX
      set s := sumSq T (constZ n) true + sumSq T (constZ n) false
      set q := slopeAdj T (constS.Y n T) (constS.z n) ()
      have hqs : |q * s| ≤ 2 := by
        rw [hq]
        have h1 := hzb (T i₀)
        exact abs_le.2 ⟨by linarith [constZ_nonneg n i₀], by linarith [constZ_le n i₀]⟩
      have hq4 : |q| ≤ 4 := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ s)] at hqs
        nlinarith [abs_nonneg q]
      have hd : |armMean T (constZ n) true - armMean T (constZ n) false| ≤ 2 :=
        abs_le.2 ⟨by linarith [(hzb true).1, (hzb false).2],
          by linarith [(hzb true).2, (hzb false).1]⟩
      have hprod := abs_mul (armMean T (constZ n) true - armMean T (constZ n) false) q
      have h8 : |(armMean T (constZ n) true - armMean T (constZ n) false) * q| ≤ 8 := by
        rw [hprod]; nlinarith [abs_nonneg q,
          abs_nonneg (armMean T (constZ n) true - armMean T (constZ n) false)]
      rw [hest hX]
      linarith [(abs_le.1 h8).1, (hYb true).2, (hYb false).1]
    · rw [ateAdj, ite_eq_right hX, ateUnadj]
      linarith [(hYb true).2, (hYb false).1]
  · intro hbad
    have hTi : ∀ i : Fin n, T i = decide ((i : ℕ) < n / 3) := fun i ↦ by rw [hbad]; rfl
    have h0 : T i₀ = true := by
      rw [hTi]; exact decide_eq_true (by change 0 < n / 3; omega)
    have hT1 : T ⟨1, by omega⟩ = true := by
      rw [hTi]; exact decide_eq_true (by change 1 < n / 3; omega)
    have hTm : T ⟨n / 3, by omega⟩ = false := by rw [hTi]; simp
    have hzT : ∀ i, T i = true → constZ n i = 1 + constEps n * if (i : ℕ) = 0 then 1 else 0 := by
      intro i hi
      have h1 : (i : ℕ) < n / 3 := by simpa [hTi] using hi
      simp [constZ, h1]
    have hzF : ∀ i, T i = false → constZ n i = 0 := fun i hi ↦
      hzero i (by simpa [hTi] using hi)
    have hX : IsUnit (gramMatrix (adjDesign T (constS.z n))).det := by
      refine isUnit_adj_of_varies h0 hT1 hTm ?_
      change constZ n i₀ ≠ constZ n _
      rw [hz0, hzT _ hT1]
      simp [hε.ne']
    have hc : (2 : ℝ) ≤ (armSet T true).card := by
      rw [hT]; exact_mod_cast (by omega : 2 ≤ n / 3)
    have hc0 : (0 : ℝ) < (armSet T true).card := by linarith
    have hind : ∑ i ∈ armSet T true, (if (i : ℕ) = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single_of_mem i₀ (mem_armSet.2 h0)
        fun i _ hi ↦ ite_eq_right fun h ↦ hi (Fin.ext h)]
      simp [i₀]
    have hmA : armMean T (constZ n) true = 1 + constEps n / (armSet T true).card := by
      rw [armMean_def, Finset.sum_congr rfl fun i hi ↦ hzT i (mem_armSet.1 hi),
        Finset.sum_add_distrib, ← Finset.mul_sum, hind, Finset.sum_const, nsmul_eq_mul]
      field_simp
    have hmB : armMean T (constZ n) false = 0 := by
      rw [armMean_def, Finset.sum_eq_zero fun i hi ↦ hzF i (mem_armSet.1 hi), zero_div]
    have hsB : sumSq T (constZ n) false = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [hmB, hzF i (mem_armSet.1 hi)]; norm_num
    set δ := constEps n / (armSet T true).card with hδ
    have hδ0 : 0 ≤ δ := by positivity
    have hδ2 : δ ≤ constEps n / 2 := by rw [hδ]; gcongr
    have hcδ : (armSet T true).card * δ = constEps n := by rw [hδ]; field_simp
    have hsA : sumSq T (constZ n) true ≤ constEps n ^ 2 := by
      have h1 : sumSq T (constZ n) true = ∑ i ∈ armSet T true,
          ((constEps n ^ 2 - 2 * constEps n * δ) * (if (i : ℕ) = 0 then (1 : ℝ) else 0) +
            δ ^ 2) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hmA, hzT i (mem_armSet.1 hi)]
        split_ifs <;> ring
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hind, Finset.sum_const, nsmul_eq_mul]
      have h2 : ((armSet T true).card : ℝ) * δ ^ 2 = constEps n * δ := by
        rw [pow_two, ← mul_assoc, hcδ]
      rw [h2]
      nlinarith [mul_nonneg hε.le hδ0]
    have hq := hnormal hX
    rw [h0, hmA, hz0, hsB, add_zero] at hq
    set q := slopeAdj T (constS.Y n T) (constS.z n) ()
    have hq1 : constEps n / 2 ≤ q * sumSq T (constZ n) true := by rw [hq]; linarith
    have hq0 : 0 < q := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (hS0 true)
      linarith
    have hq2 : 1 / (2 * constEps n) ≤ q := by
      have h1 : constEps n / 2 ≤ q * constEps n ^ 2 :=
        hq1.trans (mul_le_mul_of_nonneg_left hsA hq0.le)
      rw [div_le_iff₀ (by positivity)]
      have h2 : constEps n * (1 / 2) ≤ constEps n * (q * constEps n) := by linarith
      have := le_of_mul_le_mul_left h2 hε
      linarith
    rw [hest hX, hmA, hmB]
    nlinarith [(hYb true).2, (hYb false).1, mul_nonneg hδ0 hq0.le]

/-- The bias of `ATÊ_adj` in the counterexample is at most `9 - n / 2`. -/
lemma constS_bias_le {n : ℕ} (hn : 6 ≤ n) :
    ∫ T, ateAdj T (constS.Y n T) (constS.z n) ∂constS.law n - constS.ATE n ≤ 9 - n / 2 := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hC := choose_third_pos n
  have hATE : constS.ATE n = 0 := sub_self _
  have hε : 1 / (2 * constEps n) = n * (n.choose (n / 3) : ℝ) / 2 := by
    unfold constEps; field_simp
  have hmem : badThird n ∈ creFinset (Fin n) (n / 3) := by
    rw [← Finset.mem_coe, coe_creFinset]
    exact mem_creAssignmentSet.2 (card_badThird n)
  have hbound : ∀ T ∈ creFinset (Fin n) (n / 3), ateAdj T (constS.Y n T) (constS.z n) ≤ 9 -
      if T = badThird n then n * (n.choose (n / 3) : ℝ) / 2 else 0 := by
    intro T hT
    have hT' : (armSet T true).card = n / 3 := by
      rw [← Finset.mem_coe, coe_creFinset] at hT
      exact mem_creAssignmentSet.1 hT
    split_ifs with h
    · have h1 := (constS_bound hn hT').2 h
      rw [hε] at h1
      linarith
    · rw [sub_zero]; exact (constS_bound hn hT').1 h
  have hcard : ((creFinset (Fin n) (n / 3)).card : ℝ) = n.choose (n / 3) := by
    have : (creFinset (Fin n) (n / 3)).card = (Fintype.card (Fin n)).choose (n / 3) :=
      card_creFinset _ _
    rw [this, Fintype.card_fin]
  rw [hATE, sub_zero]
  change ∫ T, ateAdj T (constS.Y n T) (constS.z n) ∂creSubsetMeasure (Fin n) (n / 3) ≤ _
  rw [integral_creSubsetMeasure, Fintype.card_fin, div_le_iff₀ (by linarith)]
  refine (Finset.sum_le_sum hbound).trans (le_of_eq ?_)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq' _ _ _,
    ite_eq_left hmem, hcard]
  ring

/-- **Section 7.3**: under Conditions 1-3 the bias of the usual adjusted estimator can diverge
although the treatment effect is constant. -/
theorem tendsto_bias_adj_const :
    Tendsto (fun n ↦ ∫ T, ateAdj T (constS.Y n T) (constS.z n) ∂constS.law n - constS.ATE n)
      atTop atBot := by
  have h : Tendsto (fun n : ℕ ↦ 9 - (n : ℝ) / 2) atTop atBot := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const two_pos
    exact (tendsto_atBot_add_const_left atTop (9 : ℝ) (tendsto_neg_atTop_atBot.comp h1)).congr
      fun n ↦ (sub_eq_add_neg _ _).symm
  refine tendsto_atBot_mono' _ ?_ h
  filter_upwards [eventually_ge_atTop 6] with n hn
  exact constS_bias_le hn

end ExperimentLib.Lin2013
