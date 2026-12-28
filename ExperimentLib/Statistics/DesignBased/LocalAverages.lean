module

public import Causalean.Stat.FiniteDesign.ProductMeasure
public import ExperimentLib.Statistics.DesignBased.DependencyVariance
public import ExperimentLib.Statistics.DesignBased.Locality
public import PaperLib.Probability.Concentration.BoundedDifferences

/-!
# Averages of local statistics of independent coins

Bounds for averages of statistics that each read a few coordinates of a product design on
`C → Bool`: a floor on the probability of a local event, McDiarmid's inequality, and the variance
and concentration of the average. They are what a design-based argument needs when unit `i`'s
outcome depends on the coins of its neighborhood only.

## Main definitions

* `readers S k`: the units whose statistic reads coordinate `k`.

## Main results

* `pow_le_Pr_of_agree`: an event that contains every assignment agreeing with `ω₀` on `S` has
  probability at least `q^|S|`, when each coin side has probability at least `q`.
* `mcdiarmid`: the bounded-differences inequality for a product design, from PaperLib's
  `HasBoundedDifferences.measureReal_abs_sub_integral_ge_le`.
* `Var_avg_le`: the variance of an average of `n` local statistics is at most `K V / n`, from
  `Var_sum_le_sum_card_mul_Var`.
* `Pr_avg_dev_le`: an average of `n` bounded local statistics has sub-Gaussian deviations.
-/

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased

namespace ExperimentLib.Statistics.DesignBased

variable {C : Type*} [Fintype C] [DecidableEq C]

/-! ### A floor on the probability of a local event -/

/-- If each coordinate takes each value with probability at least `q ≥ 0`, an event that contains
every assignment agreeing with `ω₀` on `S` has probability at least `q^|S|`. -/
theorem pow_le_Pr_of_agree (D : C → FiniteDesign Bool) {q : ℝ} (hq : 0 ≤ q)
    (hD : ∀ k b, q ≤ (D k).p b) (S : Finset C) (ω₀ : C → Bool) (A : (C → Bool) → Prop)
    [DecidablePred A] (hA : ∀ ω, (∀ k ∈ S, ω k = ω₀ k) → A ω) :
    q ^ S.card ≤ (prodDesign D).Pr A := by
  classical
  have h1 : ∑ ω : C → Bool, ∏ k, ((D k).p (ω k) * if k ∈ S → ω k = ω₀ k then 1 else 0)
      = ∏ k, ∑ b, ((D k).p b * if k ∈ S → b = ω₀ k then 1 else 0) := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
  have h2 : q ^ S.card ≤ ∏ k, ∑ b, ((D k).p b * if k ∈ S → b = ω₀ k then 1 else 0) := by
    have : q ^ S.card = ∏ k, if k ∈ S then q else 1 := by
      rw [prod_ite_mem, univ_inter, prod_const]
    rw [this]
    refine Finset.prod_le_prod₀ (fun k _ => by split_ifs <;> [exact hq; norm_num]) fun k _ => ?_
    by_cases hk : k ∈ S
    · simp only [hk, ite_true, forall_true_left, mul_ite, mul_one, mul_zero, sum_ite_eq',
        mem_univ]
      exact hD k _
    · simp [hk, (D k).p_sum, -Fintype.univ_bool]
  refine h2.trans (h1.symm.le.trans ?_)
  unfold FiniteDesign.Pr FiniteDesign.E
  refine sum_le_sum fun ω _ => ?_
  rw [prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ ((prodDesign D).p_nonneg ω)
  unfold FiniteDesign.ind
  by_cases hω : ∀ k ∈ S, ω k = ω₀ k
  · rw [ite_eq_left (hA ω hω)]
    exact (prod_eq_one fun k _ => ite_eq_left (hω k)).le
  · push Not at hω
    obtain ⟨k, hk, hne⟩ := hω
    rw [prod_eq_zero (mem_univ k) (by simp [hk, hne])]
    split_ifs <;> norm_num

/-! ### Bounded differences -/

/-- **McDiarmid's inequality for a product design.** If [changing coordinate `k` moves `F` by at
most `c k`](hyp:hF), then [`F` deviates from its mean by `t ≥ 0`](hyp:ht) with [probability at
most `2 exp(−2t² / ∑ c_k²)`](goal). PaperLib's inequality, carried over by Causalean's
`prodDesign_toMeasure_eq_pi`. -/
theorem mcdiarmid (D : C → FiniteDesign Bool) {F : (C → Bool) → ℝ} {c : C → ℝ}
    (hF : ProbabilityTheory.HasBoundedDifferences F c) {t : ℝ} (ht : 0 ≤ t) :
    (prodDesign D).Pr (fun ω => t ≤ |F ω - (prodDesign D).E F|)
      ≤ 2 * Real.exp (-2 * t ^ 2 / ∑ k, c k ^ 2) := by
  have h := hF.measureReal_abs_sub_integral_ge_le (fun k => (D k).toMeasure)
    (measurable_of_finite F) ht
  rwa [← prodDesign_toMeasure_eq_pi, FiniteDesign.integral_toMeasure,
    FiniteDesign.toMeasure_real_setOf] at h

/-! ### Averages of local statistics -/

section Local

variable {U : Type*} [Fintype U] (S : U → Finset C)

/-- The units whose statistic reads coordinate `k`. -/
def readers (k : C) : Finset U := univ.filter fun i => k ∈ S i

omit [Fintype C] in
/-- If each statistic reads at most `s` coordinates and each coordinate is read by at most `L`
statistics, each statistic shares a coordinate with at most `s L` of them. -/
lemma card_not_disjoint_le {s L : ℕ} (hs : ∀ i, (S i).card ≤ s)
    (hL : ∀ k, (readers S k).card ≤ L) (i : U) :
    (univ.filter fun j => ¬ Disjoint (S i) (S j)).card ≤ s * L := by
  classical
  calc _ ≤ ((S i).biUnion (readers S)).card := by
        refine card_le_card fun j hj => ?_
        obtain ⟨k, hk, hk'⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2
        exact mem_biUnion.mpr ⟨k, hk, by simp [readers, hk']⟩
    _ ≤ ∑ k ∈ S i, (readers S k).card := card_biUnion_le
    _ ≤ (S i).card * L := by
        rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun k _ => hL k
    _ ≤ s * L := Nat.mul_le_mul_right _ (hs i)

/-- **Variance of an average of local statistics.** If [statistic `i` reads only `S i`](hyp:hX),
has [second moment at most `V`](hyp:hV), and [shares a coordinate with at most `K`
statistics](hyp:hK), then [the average over the `n` units has variance at most
`K V / n`](goal). -/
theorem Var_avg_le [Nonempty U] (D : C → FiniteDesign Bool) (X : U → (C → Bool) → ℝ)
    (hX : ∀ i, ReadsOnly (S i) (X i)) {V : ℝ} {K : ℕ}
    (hV : ∀ i, (prodDesign D).E (fun ω => X i ω ^ 2) ≤ V)
    (hK : ∀ i, (univ.filter fun j => ¬ Disjoint (S i) (S j)).card ≤ K) :
    (prodDesign D).Var (fun ω => (1 / (Fintype.card U : ℝ)) * ∑ i, X i ω)
      ≤ K * V / Fintype.card U := by
  classical
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hV0 : 0 ≤ V := by
    obtain ⟨i⟩ := ‹Nonempty U›
    exact ((prodDesign D).E_nonneg fun ω => sq_nonneg (X i ω)).trans (hV i)
  have h := Var_sum_le_sum_card_mul_Var (prodDesign D) X
    (fun i => univ.filter fun j => ¬ Disjoint (S i) (S j))
    (fun i j hj => by simpa [disjoint_comm] using hj)
    (fun i j hj => Cov_eq_zero_of_disjoint D (by simpa using hj) (hX i) (hX j))
  have h2 : (prodDesign D).Var (fun ω => ∑ i, X i ω) ≤ Fintype.card U * (K * V) := by
    refine h.trans ((sum_le_sum fun i _ => mul_le_mul (by exact_mod_cast hK i)
      ((Var_le_E_sq (prodDesign D) (X i)).trans (hV i))
      ((prodDesign D).E_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg K)).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  rw [FiniteDesign.Var_const_mul]
  calc _ ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * (Fintype.card U * (K * V)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = K * V / Fintype.card U := by field_simp

/-- **Concentration of an average of local statistics.** If statistic `i` reads only `S i` and is
bounded by `B`, each reads between one and `s` coordinates, and each coordinate is read by at most
`L` statistics, then the average over the `n` units deviates from its mean by `t` with probability
at most `2 exp(−n t² / (2 B² L s))`. -/
theorem Pr_avg_dev_le [Nonempty U] (D : C → FiniteDesign Bool) (X : U → (C → Bool) → ℝ)
    (hX : ∀ i, ReadsOnly (S i) (X i)) {B : ℝ} (hB : 0 < B) (hXB : ∀ i ω, |X i ω| ≤ B)
    (hne : ∀ i, (S i).Nonempty) {s L : ℕ} (hs0 : 0 < s) (hL0 : 0 < L)
    (hs : ∀ i, (S i).card ≤ s) (hL : ∀ k, (readers S k).card ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    (prodDesign D).Pr (fun ω => t ≤ |(1 / (Fintype.card U : ℝ)) * ∑ i, X i ω
        - (prodDesign D).E (fun ω => (1 / (Fintype.card U : ℝ)) * ∑ i, X i ω)|)
      ≤ 2 * Real.exp (-(Fintype.card U * t ^ 2 / (2 * B ^ 2 * L * s))) := by
  classical
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card U : ℝ) with hndef
  have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
  have hL0' : (0 : ℝ) < L := by exact_mod_cast hL0
  let c : C → ℝ := fun k => 2 * B / n * (readers S k).card
  have hbd : ProbabilityTheory.HasBoundedDifferences
      (fun ω : C → Bool => (1 / n) * ∑ i, X i ω) c := by
    rw [ProbabilityTheory.hasBoundedDifferences_iff]
    intro k x x' hxx
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1 / n)]
    have : ∀ i, |X i x - X i x'| ≤ if k ∈ S i then 2 * B else 0 := by
      intro i
      split_ifs with hk
      · have h1 := abs_le.mp (hXB i x); have h2 := abs_le.mp (hXB i x')
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · rw [hX i x x' fun j hj => hxx j fun h => hk (h ▸ hj), sub_self, abs_zero]
    calc 1 / n * |∑ i, (X i x - X i x')| ≤ 1 / n * ∑ i, if k ∈ S i then 2 * B else 0 :=
          mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => this i))
            (by positivity)
      _ = c k := by
          simp only [c, readers]
          rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
  have hcount : ∑ k, ((readers S k).card : ℝ) ≤ n * s := by
    have : ∑ k, (readers S k).card = ∑ i, (S i).card := by
      simp only [readers, card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by simp
    calc ∑ k, ((readers S k).card : ℝ) = ((∑ i, (S i).card : ℕ) : ℝ) := by
          rw [← this]; push_cast; rfl
      _ ≤ ((∑ _i : U, s : ℕ) : ℝ) := by exact_mod_cast sum_le_sum fun i _ => hs i
      _ = n * s := by simp [hndef]
  have hc : ∑ k, c k ^ 2 ≤ 4 * B ^ 2 * L * s / n := by
    calc ∑ k, c k ^ 2 ≤ ∑ k, (2 * B / n) ^ 2 * L * (readers S k).card := by
          refine sum_le_sum fun k _ => ?_
          have h1 : ((readers S k).card : ℝ) ≤ L := by exact_mod_cast hL k
          have h2 : (0 : ℝ) ≤ (readers S k).card := Nat.cast_nonneg _
          simp only [c]
          rw [mul_pow, sq ((readers S k).card : ℝ), mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h2) (by positivity)
      _ = (2 * B / n) ^ 2 * L * ∑ k, ((readers S k).card : ℝ) := by rw [mul_sum]
      _ ≤ (2 * B / n) ^ 2 * L * (n * s) := mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = _ := by field_simp; ring
  refine (mcdiarmid D hbd ht).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hpos : 0 < ∑ k, c k ^ 2 := by
    obtain ⟨i⟩ := ‹Nonempty U›
    obtain ⟨k, hk⟩ := hne i
    refine sum_pos' (fun k _ => sq_nonneg _) ⟨k, mem_univ k, ?_⟩
    have : (0 : ℝ) < (readers S k).card := by
      exact_mod_cast card_pos.mpr ⟨i, by simp [readers, hk]⟩
    simp only [c]; positivity
  rw [neg_mul, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hpos]
  calc n * t ^ 2 * ∑ k, c k ^ 2 ≤ n * t ^ 2 * (4 * B ^ 2 * L * s / n) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 2 * t ^ 2 * (2 * B ^ 2 * L * s) := by field_simp; ring

end Local

end ExperimentLib.Statistics.DesignBased
