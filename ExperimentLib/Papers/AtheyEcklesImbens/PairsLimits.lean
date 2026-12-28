module

public import ExperimentLib.Papers.AtheyEcklesImbens.Pairs
public import ExperimentLib.Statistics.DesignBased.CompleteRandomizationLimits
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.Distributions.StdNormal.Basic
public import Causalean.Stat.FiniteDesign.Chebyshev

/-!
# Athey, Eckles, and Imbens (2015): the example of Appendix A, limits

The population is `n` pairs and `n` of the `2 n` units are treated.

## Main results

* `tendstoInDistribution_bond`: `√n T → N(0, 1)`; `tendstoInDistribution_both`:
  `√n (M / n - 1 / 4) → N(0, 1 / 16)`.
* `tendstoInDistribution_perm`: with the outcomes held fixed, as in the p-value of Bond et al.,
  `√n T → N(0, 1 / 2)`, for any sequence of realized assignments.

## Implementation notes

The paper derives the limit of `M` from independent assignment of each unit by conditioning on the
number of treated units, which needs a local limit theorem. Here the treatments of the first unit
of each pair are fixed: the treatments of the second units are then completely randomized, the
finite-population central limit theorem applies, and the limit is the same for almost all values of
the first units' treatments.

## References

* [athey2018exact]
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased Causalean.Experimentation.TwoStageInterference
open ExperimentLib.Statistics.Testing ExperimentLib.Statistics.DesignBased
open scoped Topology

namespace ExperimentLib.AtheyEcklesImbens

/-! ### Conditioning on the first unit of each pair -/

section Condition

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- An assignment of pairs from the treatments of the first and of the second units. -/
def join (p : (κ → Bool) × (κ → Bool)) (i : κ × Bool) : Bool := if i.2 then p.2 i.1 else p.1 i.1

/-- Assignments of pairs are pairs of assignments. -/
def joinEquiv (κ : Type*) : (κ → Bool) × (κ → Bool) ≃ (κ × Bool → Bool) where
  toFun := join
  invFun w := (fun k ↦ w (k, false), fun k ↦ w (k, true))
  left_inv p := by ext <;> simp [join]
  right_inv w := by
    funext ⟨k, b⟩
    cases b <;> simp [join]

omit [DecidableEq κ] in
lemma treated_join (z u : κ → Bool) : treated (join (z, u)) = treated z + treated u := by
  simp only [treated, card_eq_sum_ones, sum_filter]
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]
  simp [join]

/-- Given the treatments of the first units, those of the second units are completely
randomized. -/
theorem pairDesign_E_condition (F : (κ × Bool → Bool) → ℝ) :
    (pairDesign κ).E F = (pairDesign κ).E fun w ↦
      ∫ u, F (join (fun k ↦ w (k, false), u))
        ∂creSubsetMeasure κ (Fintype.card κ - treated fun k ↦ w (k, false)) := by
  have key : ∀ H : (κ × Bool → Bool) → ℝ, (pairDesign κ).E H =
      (∑ z : κ → Bool, ∑ u ∈ creFinset κ (Fintype.card κ - treated z), H (join (z, u))) /
        (Fintype.card (κ × Bool)).choose (Fintype.card κ) := by
    intro H
    rw [FiniteDesign.E, ← (joinEquiv κ).sum_comp, Fintype.sum_prod_type, sum_div]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [sum_div, creFinset_def, sum_filter]
    refine sum_congr rfl fun u _ ↦ ?_
    change (pairDesign κ).p (join (z, u)) * H (join (z, u)) = _
    have hz : treated z ≤ Fintype.card κ := card_le_univ _
    have hiff : treated (join (z, u)) = Fintype.card κ ↔
        #(armSet u true) = Fintype.card κ - treated z := by
      rw [treated_join, armSet_def]
      change _ ↔ treated u = _
      omega
    rw [pairDesign_p]
    simp only [hiff]
    split_ifs <;> ring
  rw [key, key]
  congr 1
  refine sum_congr rfl fun z _ ↦ ?_
  have hc : ((Fintype.card κ).choose (Fintype.card κ - treated z) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.sub_le _ _)).ne'
  have h1 : ∀ u : κ → Bool, (fun k ↦ join (z, u) (k, false)) = z := fun u ↦ by
    funext k; simp [join]
  simp only [h1, sum_const, card_creFinset, nsmul_eq_mul, integral_creSubsetMeasure]
  field_simp

/-- The number of treated first units has mean `N / 2` and variance `N² / (4 (2 N - 1))`. -/
theorem first_moments [Nonempty κ] :
    (pairDesign κ).E (fun w ↦ (treated fun k ↦ w (k, false) : ℝ)) = Fintype.card κ / 2 ∧
    (pairDesign κ).Var (fun w ↦ (treated fun k ↦ w (k, false) : ℝ)) =
      (Fintype.card κ : ℝ) ^ 2 / (4 * (2 * Fintype.card κ - 1)) := by
  have hN : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have h3 : (2 * Fintype.card κ - 1 : ℝ) ≠ 0 := by linarith
  have h4 : (Fintype.card κ * 2 - 1 : ℝ) ≠ 0 := by linarith
  have h5 : (Fintype.card κ : ℝ) ≠ 0 := by linarith
  constructor
  · have h1 : ∀ w : κ × Bool → Bool, (treated fun k ↦ w (k, false) : ℝ) =
        ∑ k, if w (k, false) = true then (1 : ℝ) else 0 := by
      intro w
      simp [treated]
    simp only [h1]
    rw [FiniteDesign.E_sum]
    simp only [pairDesign, crdOn_prob, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod,
      Fintype.card_bool]
    push_cast
    field_simp
  · have h1 : ∀ w : κ × Bool → Bool, (treated fun k ↦ w (k, false) : ℝ) =
        ∑ j : κ × Bool, (if j.2 then (0 : ℝ) else 1) * if w j = true then (1 : ℝ) else 0 := by
      intro w
      simp [treated, Fintype.sum_prod_type]
    simp only [h1]
    have hc : 2 ≤ Fintype.card (κ × Bool) := by
      have : 0 < Fintype.card κ := Fintype.card_pos
      rw [Fintype.card_prod, Fintype.card_bool]
      omega
    rw [pairDesign, Var_crdOn_linear _ _ hc]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool]
    push_cast
    norm_num
    field_simp
    ring

end Condition

/-- Averages over almost constant quantities: if `a n (z n) → L` along every sequence of outcomes
that is eventually good, `a` is bounded, and bad outcomes have vanishing probability, then the mean
of `a n` tends to `L`. -/
theorem tendsto_E_of_good {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] (D : ∀ n, FiniteDesign (Ω n))
    (good : ∀ n, Ω n → Prop) [∀ n, DecidablePred (good n)]
    (hbad : Tendsto (fun n ↦ (D n).Pr fun z ↦ ¬good n z) atTop (𝓝 0))
    {a : ∀ n, Ω n → ℝ} {L C : ℝ} (hC : ∀ n z, |a n z - L| ≤ C)
    (ha : ∀ z : ∀ n, Ω n, (∀ᶠ n in atTop, good n (z n)) →
      Tendsto (fun n ↦ a n (z n)) atTop (𝓝 L)) :
    Tendsto (fun n ↦ (D n).E (a n)) atTop (𝓝 L) := by
  classical
  have hne : ∀ n, Nonempty (Ω n) := by
    intro n
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using (D n).p_sum
  have hex : ∀ n, ∃ z, (∃ z', good n z') → good n z ∧ ∀ z', good n z' →
      |a n z' - L| ≤ |a n z - L| := by
    intro n
    by_cases h : ∃ z', good n z'
    · obtain ⟨z, hz, hmax⟩ := exists_max_image ({z | good n z} : Finset (Ω n))
        (fun z ↦ |a n z - L|) (by obtain ⟨z', hz'⟩ := h; exact ⟨z', by simpa using hz'⟩)
      exact ⟨z, fun _ ↦ ⟨by simpa using hz, fun z' hz' ↦ hmax z' (by simpa using hz')⟩⟩
    · exact ⟨(hne n).some, fun h' ↦ absurd h' h⟩
  choose z hz using hex
  have hev : ∀ᶠ n in atTop, ∃ z', good n z' := by
    filter_upwards [hbad.eventually_lt_const one_pos] with n hn
    by_contra h
    push Not at h
    refine hn.ne ?_
    rw [FiniteDesign.Pr, FiniteDesign.E]
    simp [FiniteDesign.ind, h, (D n).p_sum]
  have h1 := (ha z (hev.mono fun n hn ↦ (hz n hn).1)).sub_const L
  rw [sub_self] at h1
  have h2 := h1.abs.add (hbad.const_mul C)
  rw [abs_zero, mul_zero, add_zero] at h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h2
  filter_upwards [hev] with n hn
  have e : (D n).E (a n) - L = (D n).E fun z ↦ a n z - L := by
    rw [FiniteDesign.E_sub, FiniteDesign.E_const]
  rw [e, Real.norm_eq_abs, FiniteDesign.Pr, ← FiniteDesign.E_const_mul,
    ← (D n).E_const |a n (z n) - L|, ← FiniteDesign.E_add]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg ((D n).p_nonneg x)]
  refine mul_le_mul_of_nonneg_left ?_ ((D n).p_nonneg x)
  by_cases hx : good n x
  · simpa [FiniteDesign.ind, hx, FiniteDesign.E_const] using (hz n hn).2 x hx
  · have := hC n x
    simp only [FiniteDesign.ind, hx, not_false_eq_true, ite_true, mul_one]
    linarith [abs_nonneg (a n (z n) - L)]

/-! ### Limit laws -/

/-- An affine map with convergent coefficients of a sequence that converges in distribution to a
centered normal law. The affine relation needs to hold only almost surely and eventually. -/
theorem tendstoInDistribution_affine {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {X Y : ∀ n, Ω n → ℝ} {v : NNReal}
    (h : TendstoInDistribution X atTop (id : ℝ → ℝ) P (gaussianReal 0 v))
    (hY : ∀ n, AEMeasurable (Y n) (P n)) {c d : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀))
    (hd : Tendsto d atTop (𝓝 0))
    (hXY : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, Y n ω = c n * X n ω + d n) :
    TendstoInDistribution Y atTop (id : ℝ → ℝ) P
      (gaussianReal 0 (NNReal.mk (c₀ ^ 2) (sq_nonneg _) * v)) := by
  have h1 := h.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : ℝ × (ℝ × ℝ) ↦ p.2.1 * p.1 + p.2.2) (W := fun n _ ↦ (c n, d n)) (c := (c₀, 0))
    (by fun_prop) (fun n ↦ aemeasurable_const) (fun ε hε ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(Metric.tendsto_nhds.1 (hc.prodMk_nhds hd)) ε hε] with n hn
      have : {ω : Ω n | ε ≤ dist (c n, d n) (c₀, 0)} = ∅ := by
        ext ω
        simpa using hn
      rw [this, measureReal_empty])
  refine ⟨hY, aemeasurable_id, ?_⟩
  have e : (gaussianReal 0 v).map (fun ω' ↦ c₀ * id ω' + 0) =
      (gaussianReal 0 (NNReal.mk (c₀ ^ 2) (sq_nonneg _) * v)).map id := by
    simp only [id, add_zero]
    rw [gaussianReal_map_const_mul, mul_zero]
    exact Measure.map_id.symm
  have h2 := h1.tendsto
  simp only [e] at h2
  refine h2.congr' ?_
  filter_upwards [hXY] with n hn
  exact Subtype.ext (Measure.map_congr (hn.mono fun ω hω ↦ hω.symm))

lemma fpMean_ind {ι : Type*} [Fintype ι] (z : ι → Bool) :
    fpMean (fun i ↦ ind (z i)) = treated z / Fintype.card ι := by
  simp [fpMean_def, treated, ind]

lemma popCov_ind {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → Bool) :
    popCov (fun i ↦ ind (z i)) (fun i ↦ ind (z i)) =
      treated z / Fintype.card ι - (treated z / Fintype.card ι : ℝ) ^ 2 := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : (fun i ↦ ind (z i) * ind (z i)) = fun i ↦ ind (z i) := by
    funext i
    cases z i <;> simp [ind]
  rw [popCov_eq, h1, fpMean_ind]
  ring

lemma fpMean_ind_pow_le {ι : Type*} [Fintype ι] (z : ι → Bool) :
    fpMean (fun i ↦ ind (z i) ^ 4) ≤ 1 := by
  have h1 : (fun i ↦ ind (z i) ^ 4) = fun i ↦ ind (z i) := by
    funext i
    cases z i <;> simp [ind]
  rw [h1, fpMean_ind]
  exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (by positivity)

/-- With the treatments `z` of the first units fixed, `k` of them treated, and `N - k` treated
second units, `4 M / N` is an affine function of a difference in means. -/
lemma both_join_eq {κ : Type*} [Fintype κ] {z u : κ → Bool} (hk : 0 < treated z)
    (hk' : treated z < Fintype.card κ) (hu : #(armSet u true) = Fintype.card κ - treated z) :
    4 * ((both (join (z, u)) : ℝ) / Fintype.card κ) =
      4 * (treated z / Fintype.card κ) * (1 - treated z / Fintype.card κ) *
        (fpDiffInMeans u (fun i ↦ ind (z i)) (fun i ↦ ind (z i)) + 1) := by
  have h1 : ∑ i ∈ armSet u true, ind (z i) = both (join (z, u)) := by
    simp only [both, join, ind, armSet_def, sum_ite, sum_const_zero, add_zero, sum_const,
      nsmul_eq_mul, mul_one, filter_filter]
    norm_num [and_comm]
  have h2 : ∑ i ∈ armSet u true, ind (z i) + ∑ i ∈ armSet u false, ind (z i) = treated z := by
    have := fpMean_ind z
    have e : ∑ i, ind (z i) = treated z := by simp [treated, ind]
    rw [← e, armSet_def, armSet_def, ← sum_filter_add_sum_filter_not univ (fun i ↦ u i = true)]
    simp
  have h3 := card_armSet_add_card_armSet_not u true
  have hN : (0 : ℝ) < Fintype.card κ := by exact_mod_cast hk.trans hk'
  have hf : #(armSet u false) = treated z := by
    rw [hu, Bool.not_true] at h3
    omega
  have hkr : (0 : ℝ) < treated z := by exact_mod_cast hk
  have hkr' : (treated z : ℝ) < Fintype.card κ := by exact_mod_cast hk'
  have h4 : ∑ i ∈ armSet u false, ind (z i) = treated z - both (join (z, u)) := by
    rw [← h2, h1]
    ring
  have h5 : (Fintype.card κ : ℝ) - treated z ≠ 0 := by linarith
  rw [fpDiffInMeans_def, armMean_def, armMean_def, h1, h4, hu, hf, Nat.cast_sub hk'.le]
  field_simp
  ring

/-- The limit for given treatments of the first units, when almost half of them are treated. -/
lemma tendstoInDistribution_join {z : ∀ n, Fin n → Bool} {d : ℕ → ℝ}
    (hd : Tendsto (fun n : ℕ ↦ √(n : ℝ) * d n ^ 2) atTop (𝓝 0)) (hd0 : Tendsto d atTop (𝓝 0))
    (hz : ∀ᶠ n in atTop, |(treated (z n) : ℝ) / n - 1 / 2| ≤ d n) :
    haveI := fun n ↦ isProbabilityMeasure_creSubsetMeasure
      (Nat.sub_le (Fintype.card (Fin n)) (treated (z n)))
    TendstoInDistribution
      (fun (n : ℕ) u ↦ √(n : ℝ) * (4 * ((both (join (z n, u)) : ℝ) / n - 1 / 4))) atTop (id : ℝ → ℝ)
      (fun n ↦ creSubsetMeasure (Fin n) (Fintype.card (Fin n) - treated (z n)))
      (gaussianReal 0 1) := by
  have := fun n ↦ isProbabilityMeasure_creSubsetMeasure
    (Nat.sub_le (Fintype.card (Fin n)) (treated (z n)))
  have hp : Tendsto (fun n ↦ (treated (z n) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hz hd0
  have hle : ∀ n, treated (z n) ≤ n := fun n ↦ (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hp1 : Tendsto (fun n ↦ ((Fintype.card (Fin n) - treated (z n) : ℕ) : ℝ) /
      Fintype.card (Fin n)) atTop (𝓝 (1 / 2)) := by
    have h := hp.const_sub 1
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    rw [Fintype.card_fin, Nat.cast_sub (hle n)]
    field_simp
  have hcov : Tendsto (fun n ↦ popCov (fun i ↦ ind (z n i)) fun i ↦ ind (z n i)) atTop
      (𝓝 (1 / 4)) := by
    have h := hp.sub (hp.pow 2)
    rw [show (1 / 2 : ℝ) - (1 / 2) ^ 2 = 1 / 4 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [popCov_ind, Fintype.card_fin]
  have hN : Tendsto (fun n ↦ Fintype.card (Fin n)) atTop atTop := by
    simp only [Fintype.card_fin]
    exact tendsto_id
  have hclt := (tendstoInDistribution_diffInMeans_of_fourth_moment hN (fun n ↦ Nat.sub_le _ _)
    hp1 (by norm_num) (by norm_num) (fun n ↦ fpMean_ind_pow_le (z n))
    (fun n ↦ fpMean_ind_pow_le (z n)) hcov hcov hcov).2
  have hv : ((1 - 1 / 2) / (1 / 2) * (1 / 4) + 1 / 2 / (1 - 1 / 2) * (1 / 4) + 2 * (1 / 4) :
      ℝ).toNNReal = 1 := by norm_num
  rw [hv] at hclt
  let c : ℕ → ℝ := fun n ↦ 4 * (treated (z n) / n) * (1 - treated (z n) / n)
  have hc : Tendsto c atTop (𝓝 1) := by
    have h := (hp.const_mul 4).mul (hp.const_sub 1)
    rwa [show (4 * (1 / 2) * (1 - 1 / 2) : ℝ) = 1 by norm_num] at h
  have hcd : Tendsto (fun n : ℕ ↦ √(n : ℝ) * (c n - 1)) atTop (𝓝 0) := by
    have h := hd.const_mul 4
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [hz] with n hn
    have e : c n - 1 = -(4 * ((treated (z n) : ℝ) / n - 1 / 2) ^ 2) := by
      simp only [c]
      ring
    rw [e, norm_mul, norm_neg, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (by positivity)]
    have := sq_le_sq' (abs_le.1 hn).1 (abs_le.1 hn).2
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have h := tendstoInDistribution_affine hclt
    (Y := fun (n : ℕ) u ↦ √(n : ℝ) * (4 * ((both (join (z n, u)) : ℝ) / n - 1 / 4)))
    (fun n ↦ (measurable_of_countable _).aemeasurable) hc hcd ?_
  · have e : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg _) * 1 = 1 := by ext; simp
    rwa [e] at h
  · have h1 := hp.eventually_const_lt (show (0 : ℝ) < 1 / 2 by norm_num)
    have h2 := hp.eventually_lt_const (show (1 / 2 : ℝ) < 1 by norm_num)
    filter_upwards [h1, h2, eventually_gt_atTop 0] with n a b hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hk : 0 < treated (z n) := by
      have := (div_pos_iff_of_pos_right hn').1 a
      exact_mod_cast this
    have hk' : treated (z n) < Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact_mod_cast (div_lt_one hn').1 b
    refine (ae_card_true_creSubsetMeasure _ _).mono fun u hu ↦ ?_
    have h3 := both_join_eq hk hk' hu
    simp only [Fintype.card_fin] at h3
    simp only [sub_self, sub_zero, c, Fintype.card_fin]
    rw [mul_sub, h3]
    ring

/-- Convergence in distribution under finite designs, from means of bounded continuous
functions. -/
lemma tendstoInDistribution_of_E {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
    (D : ∀ n, FiniteDesign (Ω n)) {X : ∀ n, Ω n → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n ↦ (D n).E fun w ↦ f (X n w)) atTop (𝓝 (∫ x, f x ∂ν))) :
    TendstoInDistribution X atTop (id : ℝ → ℝ) (fun n ↦ (D n).toMeasure) ν := by
  have hm : ∀ n, Measurable (X n) := fun n ↦ measurable_of_finite _
  refine ⟨fun n ↦ (hm n).aemeasurable, aemeasurable_id, ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [Measure.map_id]
  refine (h f).congr fun n ↦ ?_
  change _ = ∫ x, f x ∂(D n).toMeasure.map (X n)
  rw [integral_map (hm n).aemeasurable f.continuous.measurable.aestronglyMeasurable,
    FiniteDesign.integral_toMeasure]

/-- The number of treated first units is within `n ^ (2 / 3)` of `n / 2` with probability tending
to one. -/
lemma tendsto_bad : Tendsto (fun n : ℕ ↦ (pairDesign (Fin n)).Pr fun w ↦
    ¬|(treated fun k ↦ w (k, false) : ℝ) / n - 1 / 2| ≤ (n : ℝ) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (.of_forall fun n ↦ sum_nonneg fun w _ ↦
    mul_nonneg ((pairDesign (Fin n)).p_nonneg w) ?_) ?_ h0
  · simp only [FiniteDesign.ind]
    split_ifs <;> norm_num
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set r : ℝ := (n : ℝ) ^ (-(1 / 3) : ℝ) with hr
  have hrpos : 0 < r := Real.rpow_pos_of_pos hn0 _
  have hr3 : r ^ 3 = 1 / n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num [Real.rpow_neg_one]
  have hc := (pairDesign (Fin n)).chebyshev (fun w ↦ (treated fun k ↦ w (k, false) : ℝ))
    (mul_pos hn0 hrpos)
  rw [first_moments.1, first_moments.2, Fintype.card_fin] at hc
  refine (sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_
    ((pairDesign (Fin n)).p_nonneg w)).trans (hc.trans ?_)
  · have himp : ¬|(treated fun k ↦ w (k, false) : ℝ) / n - 1 / 2| ≤ r →
        n * r ≤ |(treated fun k ↦ w (k, false) : ℝ) - n / 2| := by
      intro h
      have e : (treated fun k ↦ w (k, false) : ℝ) - n / 2 =
          n * ((treated fun k ↦ w (k, false) : ℝ) / n - 1 / 2) := by field_simp
      rw [e, abs_mul, abs_of_pos hn0]
      exact mul_le_mul_of_nonneg_left (not_le.1 h).le hn0.le
    simp only [FiniteDesign.ind]
    by_cases h1 : |(treated fun k ↦ w (k, false) : ℝ) / n - 1 / 2| ≤ r
    · rw [ite_eq_right (not_not.2 h1)]
      split_ifs <;> norm_num
    · rw [ite_eq_left h1, ite_eq_left (himp h1)]
  · have h2n : (0 : ℝ) < 2 * n - 1 := by linarith
    have e : r = r ^ 3 / r ^ 2 := by field_simp
    rw [mul_pow, div_div, div_le_iff₀ (by positivity)]
    have e2 : r * (4 * (2 * n - 1) * (n ^ 2 * r ^ 2)) = 4 * (2 * n - 1) * n ^ 2 * r ^ 3 := by ring
    rw [e2, hr3, mul_one_div, le_div_iff₀ hn0]
    nlinarith [pow_pos hn0 2]

/-- **Appendix A**: `√n T → N(0, 1)` under the assignment mechanism. -/
theorem tendstoInDistribution_bond :
    TendstoInDistribution
      (fun (n : ℕ) w ↦ √(n : ℝ) * bond (pairGraph (Fin n)) w (exOutcome w)) atTop (id : ℝ → ℝ)
      (fun n ↦ (pairDesign (Fin n)).toMeasure) (gaussianReal 0 1) := by
  refine tendstoInDistribution_of_E _ fun f ↦ ?_
  let T : ∀ n : ℕ, (Fin n × Bool → Bool) → ℝ :=
    fun n w ↦ √(n : ℝ) * (4 * ((both w : ℝ) / n - 1 / 4))
  have h1 : Tendsto (fun n ↦ (pairDesign (Fin n)).E fun w ↦ f (T n w)) atTop
      (𝓝 (∫ x, f x ∂gaussianReal 0 1)) := by
    refine (tendsto_E_of_good (fun n ↦ pairDesign (Fin n)) _ tendsto_bad
      (a := fun n w ↦ ∫ u, f (T n (join (fun k ↦ w (k, false), u)))
        ∂creSubsetMeasure (Fin n) (Fintype.card (Fin n) - treated fun k ↦ w (k, false)))
      (C := ‖f‖ + ‖f‖) ?_ ?_).congr fun n ↦ (pairDesign_E_condition _).symm
    · intro n w
      have := isProbabilityMeasure_creSubsetMeasure
        (Nat.sub_le (Fintype.card (Fin n)) (treated fun k ↦ w (k, false)))
      rw [← Real.norm_eq_abs]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_integral_le_of_norm_le_const (μ := creSubsetMeasure (Fin n)
          (Fintype.card (Fin n) - treated fun k ↦ w (k, false)))
          (ae_of_all _ fun u ↦ f.norm_coe_le_norm (T n (join (fun k ↦ w (k, false), u)))))
          |>.trans_eq ?_
        rw [probReal_univ, mul_one]
      · simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
          (ae_of_all _ f.norm_coe_le_norm)
    · intro w hw
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
      have h6 : Tendsto (fun n : ℕ ↦ √(n : ℝ) * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2) atTop (𝓝 0) := by
        have h7 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 6) : ℝ)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
        refine h7.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
          ← Real.rpow_add hn0]
        norm_num
      have := fun n ↦ isProbabilityMeasure_creSubsetMeasure
        (Nat.sub_le (Fintype.card (Fin n)) (treated fun k ↦ w n (k, false)))
      have h8 := (tendstoInDistribution_join (z := fun n k ↦ w n (k, false)) h6 h0 hw).tendsto
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h8
      have h9 := h8 f
      simp only [Measure.map_id] at h9
      refine h9.congr fun n ↦ ?_
      change ∫ x, f x ∂(creSubsetMeasure (Fin n) _).map _ = _
      rw [integral_map (measurable_of_countable _).aemeasurable
        f.continuous.measurable.aestronglyMeasurable]
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine pairDesign_E_congr fun w hw ↦ ?_
  rw [bond_pairs hw, Fintype.card_fin]

lemma ae_toMeasure_pairDesign {κ : Type*} [Fintype κ] [DecidableEq κ] :
    ∀ᵐ w ∂(pairDesign κ).toMeasure, treated w = Fintype.card κ := by
  rw [pairDesign, toMeasure_crdOn]
  exact (ae_card_true_creSubsetMeasure (κ × Bool) (Fintype.card κ)).mono fun w hw ↦ by
    rwa [armSet_def] at hw

/-- **Appendix A**: `√n (M / n - 1 / 4) → N(0, 1 / 16)`. -/
theorem tendstoInDistribution_both :
    TendstoInDistribution (fun (n : ℕ) w ↦ √(n : ℝ) * ((both w : ℝ) / n - 1 / 4)) atTop
      (id : ℝ → ℝ) (fun n ↦ (pairDesign (Fin n)).toMeasure) (gaussianReal 0 (1 / 16)) := by
  have h := tendstoInDistribution_affine tendstoInDistribution_bond
    (Y := fun (n : ℕ) w ↦ √(n : ℝ) * ((both w : ℝ) / n - 1 / 4))
    (fun n ↦ (measurable_of_finite _).aemeasurable) (tendsto_const_nhds (x := (1 / 4 : ℝ)))
    tendsto_const_nhds ?_
  · have e : NNReal.mk ((1 / 4 : ℝ) ^ 2) (sq_nonneg _) * 1 = 1 / 16 := by
      ext
      norm_num
    rwa [e] at h
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ae_toMeasure_pairDesign.mono fun w hw ↦ ?_
    rw [bond_pairs hw, Fintype.card_fin]
    ring

/-! ### The distribution used by Bond et al. -/

section Permutation

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The outcome of the other unit of the pair. -/
def alter {β : Type*} (y : κ × Bool → β) (i : κ × Bool) : β := y (i.1, !i.2)

/-- `Ȳ_t`: the mean outcome over the `N` units whose alter is treated. -/
noncomputable def meanTreatedAlter (w' : κ × Bool → Bool) (y : κ × Bool → ℝ) : ℝ :=
  1 / Fintype.card κ * ∑ i, ind (alter w' i) * y i

omit [DecidableEq κ] in
lemma sum_alter (f : κ × Bool → ℝ) : ∑ i : κ × Bool, f (i.1, !i.2) = ∑ i, f i := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.not_true, Bool.not_false]
  exact sum_congr rfl fun k _ ↦ add_comm _ _

omit [DecidableEq κ] in
lemma sum_ind (w : κ × Bool → Bool) : ∑ i, ind (w i) = treated w := by simp [treated, ind]

omit [DecidableEq κ] in
lemma meanTreatedAlter_eq (w' : κ × Bool → Bool) (y : κ × Bool → ℝ) :
    meanTreatedAlter w' y =
      ∑ j, 1 / Fintype.card κ * alter y j * if w' j = true then (1 : ℝ) else 0 := by
  rw [meanTreatedAlter, ← sum_alter, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [alter, Bool.not_not, ind]
  ring

/-- **Appendix A**: when the outcomes add up to `N`, the statistic is `2 Ȳ_t - 1`. -/
theorem bond_eq_meanTreatedAlter [Nonempty κ] {w' : κ × Bool → Bool}
    (h : treated w' = Fintype.card κ) {y : κ × Bool → ℝ} (hy : ∑ i, y i = Fintype.card κ) :
    bond (pairGraph κ) w' y = 2 * meanTreatedAlter w' y - 1 := by
  have hN : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e1 : ∑ i, ind (alter w' i) = Fintype.card κ := by
    rw [← h, ← sum_ind w']
    exact sum_alter fun i ↦ ind (w' i)
  simp only [bond, pairGraph, sum_singleton]
  change (∑ i, ind (alter w' i) * y i) / (∑ i, ind (alter w' i)) -
    (∑ i, (1 - ind (alter w' i)) * y i) / (∑ i, (1 - ind (alter w' i))) = _
  simp only [sub_mul, one_mul, sum_sub_distrib, e1, hy, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_bool, meanTreatedAlter]
  push_cast
  have h2 : (Fintype.card κ : ℝ) * 2 * 1 - Fintype.card κ = Fintype.card κ := by ring
  rw [h2]
  field_simp
  ring

/-- The statistic is a difference in means of the alters' outcomes. -/
theorem bond_eq_diffInMeans [Nonempty κ] {w' : κ × Bool → Bool}
    (h : treated w' = Fintype.card κ) {y : κ × Bool → ℝ} (hy : ∑ i, y i = Fintype.card κ) :
    bond (pairGraph κ) w' y = fpDiffInMeans w' (alter y) (alter y) := by
  have hN : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : #(armSet w' true) = Fintype.card κ := by rwa [armSet_def]
  have h2 : #(armSet w' false) = Fintype.card κ := by
    have h3 := card_armSet_add_card_armSet_not w' true
    rw [h1, Bool.not_true, Fintype.card_prod, Fintype.card_bool] at h3
    omega
  have h4 : ∑ i ∈ armSet w' true, alter y i = Fintype.card κ * meanTreatedAlter w' y := by
    rw [meanTreatedAlter_eq, mul_sum, armSet_def, sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> field_simp; simp
  have h5 : ∑ i ∈ armSet w' true, alter y i + ∑ i ∈ armSet w' false, alter y i =
      Fintype.card κ := by
    rw [← hy, ← sum_alter y, armSet_def, armSet_def,
      ← sum_filter_add_sum_filter_not univ (fun i ↦ w' i = true)]
    simp [alter]
  rw [bond_eq_meanTreatedAlter h hy, fpDiffInMeans_def, armMean_def, armMean_def, h1, h2,
    eq_sub_of_add_eq' h5, h4]
  field_simp
  ring

omit [DecidableEq κ] in
lemma sum_exOutcome {w : κ × Bool → Bool} (h : treated w = Fintype.card κ) :
    ∑ i, exOutcome w i = Fintype.card κ := by
  rw [← h, ← sum_ind w]
  rfl

omit [DecidableEq κ] in
lemma treated_alter (w : κ × Bool → Bool) : treated (alter w) = treated w := by
  have h := sum_alter fun i ↦ ind (w i)
  have h' := sum_ind (alter w)
  rw [sum_ind w] at h
  exact_mod_cast h'.symm.trans h

/-- **Appendix A**: the mean and the variance of `Ȳ_t` when the treatments are reassigned and the
outcomes are held fixed at those of the realized assignment `w`. -/
theorem meanTreatedAlter_moments [Nonempty κ] {w : κ × Bool → Bool}
    (h : treated w = Fintype.card κ) :
    (pairDesign κ).E (fun w' ↦ meanTreatedAlter w' (exOutcome w)) = 1 / 2 ∧
    (pairDesign κ).Var (fun w' ↦ meanTreatedAlter w' (exOutcome w)) =
      1 / (4 * Fintype.card κ) -
        1 / (4 * Fintype.card κ) * ((Fintype.card κ - 1) / (2 * Fintype.card κ - 1)) := by
  have hN : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have h3 : (2 * Fintype.card κ - 1 : ℝ) ≠ 0 := by linarith
  have h4 : (Fintype.card κ * 2 - 1 : ℝ) ≠ 0 := by linarith
  have h5 : (Fintype.card κ : ℝ) ≠ 0 := by linarith
  have hs : ∑ i, alter (exOutcome w) i = Fintype.card κ := by
    rw [← sum_exOutcome h]
    exact sum_alter _
  have hsq : ∀ i, alter (exOutcome w) i ^ 2 = alter (exOutcome w) i := fun i ↦ by
    simp only [alter, exOutcome, ind]
    split_ifs <;> norm_num
  simp only [meanTreatedAlter_eq]
  constructor
  · rw [FiniteDesign.E_sum]
    simp only [FiniteDesign.E_const_mul]
    simp only [pairDesign, crdOn_prob, ← sum_mul, ← mul_sum, hs, Fintype.card_prod,
      Fintype.card_bool]
    push_cast
    field_simp
  · have hc : 2 ≤ Fintype.card (κ × Bool) := by
      have : 0 < Fintype.card κ := Fintype.card_pos
      rw [Fintype.card_prod, Fintype.card_bool]
      omega
    rw [pairDesign, Var_crdOn_linear _ _ hc]
    simp only [← mul_sum, hs, Fintype.card_prod, Fintype.card_bool]
    push_cast
    have e : ∑ u : κ × Bool, (1 / (Fintype.card κ : ℝ) * alter (exOutcome w) u -
        ((Fintype.card κ : ℝ) * 2)⁻¹ * (1 / Fintype.card κ * Fintype.card κ)) ^ 2 =
        1 / (2 * (Fintype.card κ : ℝ)) := by
      have e1 : ∀ u : κ × Bool, (1 / (Fintype.card κ : ℝ) * alter (exOutcome w) u -
          ((Fintype.card κ : ℝ) * 2)⁻¹ * (1 / Fintype.card κ * Fintype.card κ)) ^ 2 =
          1 / (4 * (Fintype.card κ : ℝ) ^ 2) := by
        intro u
        have : (1 / (Fintype.card κ : ℝ) * alter (exOutcome w) u -
          ((Fintype.card κ : ℝ) * 2)⁻¹ * (1 / Fintype.card κ * Fintype.card κ)) ^ 2 =
          (alter (exOutcome w) u ^ 2 - alter (exOutcome w) u + 1 / 4) /
            (Fintype.card κ : ℝ) ^ 2 := by
          field_simp
          ring
        rw [this, hsq, sub_self, zero_add]
        field_simp
      simp only [e1, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool]
      push_cast
      field_simp
      norm_num
    rw [e]
    field_simp
    ring

end Permutation

/-- **Appendix A**: with the outcomes held fixed, `√n T → N(0, 1 / 2)`, half the variance of the
actual limit. The realized assignments `w n` are arbitrary. -/
theorem tendstoInDistribution_perm (w : ∀ n, Fin n × Bool → Bool) (hw : ∀ n, treated (w n) = n) :
    TendstoInDistribution
      (fun (n : ℕ) w' ↦ √(n : ℝ) * bond (pairGraph (Fin n)) w' (exOutcome (w n))) atTop
      (id : ℝ → ℝ) (fun n ↦ (pairDesign (Fin n)).toMeasure) (gaussianReal 0 (1 / 2)) := by
  have hm : ∀ n, (pairDesign (Fin n)).toMeasure =
      creSubsetMeasure (Fin n × Bool) (Fintype.card (Fin n)) := fun n ↦ toMeasure_crdOn _ _
  have hcard : ∀ n, Fintype.card (Fin n × Bool) = n * 2 := fun n ↦ by simp
  have hN : Tendsto (fun n ↦ Fintype.card (Fin n × Bool)) atTop atTop := by
    simp only [hcard]
    exact tendsto_id.atTop_mul_const' two_pos
  have hp : Tendsto (fun n ↦ (Fintype.card (Fin n) : ℝ) / Fintype.card (Fin n × Bool)) atTop
      (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    rw [hcard, Fintype.card_fin]
    push_cast
    field_simp
  have hcov : Tendsto (fun n ↦ popCov (alter (exOutcome (w n))) (alter (exOutcome (w n)))) atTop
      (𝓝 (1 / 4)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h0 : (n : ℝ) ≠ 0 := by positivity
    have h := popCov_ind (alter (w n))
    rw [treated_alter, hw, hcard] at h
    refine Eq.trans ?_ h.symm
    push_cast
    field_simp
    norm_num
  have hclt := (tendstoInDistribution_diffInMeans_of_fourth_moment hN
    (fun n ↦ card_le_pairs (Fin n)) hp (by norm_num) (by norm_num)
    (fun n ↦ fpMean_ind_pow_le (alter (w n))) (fun n ↦ fpMean_ind_pow_le (alter (w n)))
    hcov hcov hcov).2
  have hv : ((1 - 1 / 2) / (1 / 2) * (1 / 4) + 1 / 2 / (1 - 1 / 2) * (1 / 4) + 2 * (1 / 4) :
      ℝ).toNNReal = 1 := by norm_num
  rw [hv] at hclt
  have := fun n ↦ isProbabilityMeasure_creSubsetMeasure (card_le_pairs (Fin n))
  have h := tendstoInDistribution_affine hclt
    (Y := fun (n : ℕ) w' ↦ √(n : ℝ) * bond (pairGraph (Fin n)) w' (exOutcome (w n)))
    (fun n ↦ (measurable_of_countable _).aemeasurable) (tendsto_const_nhds (x := (√2)⁻¹))
    tendsto_const_nhds ?_
  · have e : NNReal.mk ((√2)⁻¹ ^ 2) (sq_nonneg _) * 1 = 1 / 2 := by
      ext
      norm_num
    rw [e] at h
    simpa only [hm] using h
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine (ae_card_true_creSubsetMeasure _ _).mono fun w' hw' ↦ ?_
    rw [armSet_def] at hw'
    have hwn : treated (w n) = Fintype.card (Fin n) := by rw [hw, Fintype.card_fin]
    rw [bond_eq_diffInMeans hw' (sum_exOutcome hwn), hcard]
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
    change _ = (√2)⁻¹ * (√(n : ℝ) * √2 * (fpDiffInMeans w' (alter (exOutcome (w n)))
      (alter (exOutcome (w n))) - (_ - _))) + 0
    field_simp
    ring

end ExperimentLib.AtheyEcklesImbens
