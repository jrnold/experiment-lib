module

public import ExperimentLib.Economics.Market.Continuum.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Fin.Basic

/-!
# Dividing an interval among buyers with ordered values

Let the items be an interval with Lebesgue measure and let the values be ordered by monotone
likelihood ratio: for `i < j`, the ratio `v j / v i` is nondecreasing, so that lower-numbered buyers
care relatively more about the left end. Then every feasible utility vector is attained by cutting
the interval into consecutive pieces, buyer 0 getting the leftmost. Buyers are served greedily: each
cut gives a buyer exactly the required utility.

The proof is an exchange argument, one buyer at a time, and uses neither equilibria nor convexity.
Gao and Kroer (2021) prove the case of normalized linear values from market equilibria.

## Main definitions

* `IsRatioOrdered`: the order on values.

## Main results

* `exists_cuts`: greedy cuts attain any feasible utilities.
* `mem_utilitySet_iff_cuts`: feasible utilities are those attained by cuts.

## References

* Gao and Kroer, "Infinite-Dimensional Fisher Markets and Tractable Fair Division" (2021)
  [gao2021infinite].
-/

open MeasureTheory Finset Filter

@[expose] public section

namespace ExperimentLib.Economics.Continuum

/-- [Values ordered by monotone likelihood ratio on `(l, h)`](goal): for `i < j` and `θ ≤ θ'`,
`v i θ' * v j θ ≤ v i θ * v j θ'`. -/
def IsRatioOrdered {n : ℕ} (v : Fin n → ℝ → ℝ) (l h : ℝ) : Prop :=
  ∀ i j, i < j → ∀ θ ∈ Set.Ioo l h, ∀ θ' ∈ Set.Ioo l h, θ ≤ θ' →
    v i θ' * v j θ ≤ v i θ * v j θ'

theorem ae_mem_Ioo (l h : ℝ) : ∀ᵐ θ ∂volume.restrict (Set.Icc l h), θ ∈ Set.Ioo l h := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

/-- Some point `a` of `[l, h]` cuts off [exactly the value `u`](goal). -/
theorem exists_cut {l h u : ℝ} (hlh : l ≤ h) {w : ℝ → ℝ} (hw : IntegrableOn w (Set.Icc l h))
    (hu0 : 0 ≤ u) (hu : u ≤ ∫ θ in Set.Icc l h, w θ) :
    ∃ a ∈ Set.Icc l h, ∫ θ in Set.Icc l a, w θ = u := by
  have hc : ContinuousOn (fun a => ∫ θ in Set.Icc l a, w θ) (Set.Icc l h) := by
    simp only [integral_Icc_eq_integral_Ioc]
    exact intervalIntegral.continuousOn_primitive hw
  have := intermediate_value_Icc hlh hc
  simp only [Set.Icc_self] at this
  obtain ⟨a, ha, h⟩ := this ⟨by simpa using hu0, hu⟩
  exact ⟨a, ha, h⟩

/-- **The exchange step.** Buyer 0 can be moved to the left end of the interval: [for some cut `a`,
buyer 0 gets the same utility from `[l, a]`, and the others can get theirs from `[a, h]`](goal). -/
theorem exists_first_cut {m : ℕ} {l h : ℝ} (hlh : l ≤ h) {v : Fin (m + 1) → ℝ → ℝ}
    (hv : ∀ i, IntegrableOn (v i) (Set.Icc l h)) (hpos : ∀ i, ∀ θ ∈ Set.Ioo l h, 0 < v i θ)
    (ho : IsRatioOrdered v l h) {x : Fin (m + 1) → ℝ → ℝ}
    (hx : IsFeasible (volume.restrict (Set.Icc l h)) x) :
    ∃ a ∈ Set.Icc l h,
      ∫ θ in Set.Icc l a, v 0 θ = pair (volume.restrict (Set.Icc l h)) (v 0) (x 0) ∧
      (fun j : Fin m => pair (volume.restrict (Set.Icc l h)) (v j.succ) (x j.succ)) ∈
        utilitySet (volume.restrict (Set.Icc a h)) fun j => v j.succ := by
  set μ := volume.restrict (Set.Icc l h) with hμ
  have hv0 (i) : ∀ᵐ θ ∂μ, 0 ≤ v i θ := by
    filter_upwards [ae_mem_Ioo l h] with θ hθ using (hpos i θ hθ).le
  have hv' (i) : Integrable (v i) μ := hv i
  have hu : pair μ (v 0) (x 0) ≤ ∫ θ, v 0 θ ∂μ := by
    have := pair_mono_right (hx.isBundle 0) (isBundle_const zero_le_one) (hv' 0) (hv0 0)
      (hx.le_one 0)
    rwa [pair_const, one_mul] at this
  obtain ⟨a, ha, hcut⟩ := exists_cut hlh (hv 0) (pair_nonneg (hv0 0) (hx.nonneg 0)) hu
  refine ⟨a, ha, hcut, ?_⟩
  -- the left part of a bundle, and its right part
  set L : (ℝ → ℝ) → ℝ → ℝ := fun y => (Set.Iic a).indicator y with hL
  set H : (ℝ → ℝ) → ℝ → ℝ := fun y => (Set.Ioi a).indicator y with hH
  have hLb {y} (hy : IsBundle μ y) : IsBundle μ (L y) := by
    obtain ⟨C, hC⟩ := hy.bdd
    refine ⟨hy.aesm.indicator measurableSet_Iic, ?_, |C|, ?_⟩
    · filter_upwards [hy.nonneg] with θ h
      exact Set.indicator_apply_nonneg fun _ => h
    · filter_upwards [hC] with θ h
      exact Set.indicator_apply_le' (fun _ => h.trans (le_abs_self C)) fun _ => abs_nonneg C
  have hHb {y} (hy : IsBundle μ y) : IsBundle μ (H y) := by
    obtain ⟨C, hC⟩ := hy.bdd
    refine ⟨hy.aesm.indicator measurableSet_Ioi, ?_, |C|, ?_⟩
    · filter_upwards [hy.nonneg] with θ h
      exact Set.indicator_apply_nonneg fun _ => h
    · filter_upwards [hC] with θ h
      exact Set.indicator_apply_le' (fun _ => h.trans (le_abs_self C)) fun _ => abs_nonneg C
  have hsplit (i) {y} (hy : IsBundle μ y) :
      pair μ (v i) y = pair μ (v i) (L y) + pair μ (v i) (H y) := by
    rw [← pair_add (hv' i) (hLb hy) (hHb hy)]
    refine pair_congr (.of_forall fun θ => ?_)
    by_cases h : θ ≤ a
    · simp [hL, hH, h]
    · simp [hL, hH, h, not_le.1 h]
  set w := H (x 0) with hw
  set R := pair μ (v 0) w with hR
  have hwb : IsBundle μ w := hHb (hx.isBundle 0)
  have hR0 : 0 ≤ R := pair_nonneg (hv0 0) hwb.nonneg
  -- what buyer 0 lacks on the left is what it holds on the right
  have hone : pair μ (v 0) (L fun _ => 1) = pair μ (v 0) (x 0) := by
    rw [← hcut]
    refine (pair_indicator measurableSet_Iic.nullMeasurableSet).trans ?_
    rw [hμ, Measure.restrict_restrict measurableSet_Iic]
    congr 2
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor <;> intro h <;> refine ⟨?_, ?_⟩ <;> grind
  set k : Fin m → ℝ := fun j => pair μ (v 0) (L (x j.succ)) with hk
  have hk0 (j) : 0 ≤ k j := pair_nonneg (hv0 0) (hLb (hx.isBundle _)).nonneg
  have hkR : ∑ j, k j ≤ R := by
    have h1 : ∑ i, pair μ (v 0) (L (x i)) ≤ pair μ (v 0) (L fun _ => 1) := by
      simp only [pair]
      rw [← integral_finsetSum _ fun i _ => (hLb (hx.isBundle i)).integrable_mul (hv' 0)]
      refine integral_mono_ae
        (integrable_finsetSum _ fun i _ => (hLb (hx.isBundle i)).integrable_mul (hv' 0))
        ((hLb (isBundle_const zero_le_one)).integrable_mul (hv' 0)) ?_
      filter_upwards [hx.sum_le, hv0 0] with θ h h'
      simp only [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ h'
      by_cases hθ : θ ≤ a <;> simp [hL, hθ, h]
    rw [hone, hsplit 0 (hx.isBundle 0), Fin.sum_univ_succ] at h1
    linarith
  set x' : Fin m → ℝ → ℝ := fun j θ => H (x j.succ) θ + k j / R * w θ with hx'
  have hxb (j) : IsBundle μ fun θ => k j / R * w θ := hwb.const_mul (div_nonneg (hk0 j) hR0)
  have hsub : Set.Icc a h ⊆ Set.Icc l h := Set.Icc_subset_Icc_left ha.1
  have hf : IsFeasible μ x' := by
    refine ⟨fun j => (hHb (hx.isBundle _)).aesm.add (hxb j).aesm, fun j => ?_, ?_⟩
    · filter_upwards [(hHb (hx.isBundle j.succ)).nonneg, (hxb j).nonneg] with θ h h'
      exact add_nonneg h h'
    · filter_upwards [hx.sum_le, ae_all_iff.2 hx.nonneg] with θ h h'
      rw [Fin.sum_univ_succ] at h
      have hr : ∑ j, k j / R ≤ 1 := by
        rw [← sum_div]
        exact div_le_one_of_le₀ hkR hR0
      by_cases hθ : θ ≤ a
      · simp [hx', hw, hH, hθ]
      · simp only [hx', hw, hH, Set.indicator_of_mem (Set.mem_Ioi.2 (not_le.1 hθ)),
          sum_add_distrib, ← sum_mul]
        nlinarith [h' 0]
  -- the others lose nothing
  have hgain (j : Fin m) : pair μ (v j.succ) (L (x j.succ)) ≤
      k j / R * pair μ (v j.succ) w := by
    have hLj := hLb (hx.isBundle j.succ)
    rcases hR0.eq_or_lt with h0 | h0
    · have hkj : k j = 0 := le_antisymm
        ((single_le_sum (fun j _ => hk0 j) (mem_univ j)).trans (hkR.trans h0.ge)) (hk0 j)
      have hz := (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [hv0 0, hLj.nonneg] with θ h h' using mul_nonneg h h')
        (hLj.integrable_mul (hv' 0))).1 hkj
      rw [hkj, zero_div, zero_mul]
      refine le_of_eq (integral_eq_zero_of_ae ?_)
      filter_upwards [hz, ae_mem_Ioo l h] with θ h1 h2
      rw [Pi.zero_apply, (mul_eq_zero.1 h1).resolve_left (hpos 0 θ h2).ne', mul_zero]
    · rw [div_mul_eq_mul_div, le_div_iff₀ h0]
      have h1 : ∀ᵐ θ ∂μ, R * v j.succ θ * L (x j.succ) θ ≤
          pair μ (v j.succ) w * v 0 θ * L (x j.succ) θ := by
        filter_upwards [hLj.nonneg, ae_mem_Ioo l h] with θ h2 h3
        by_cases hθ : θ ≤ a
        · refine mul_le_mul_of_nonneg_right ?_ h2
          have h4 := integral_mono_ae ((hwb.integrable_mul (hv' 0)).mul_const (v j.succ θ))
            ((hwb.integrable_mul (hv' j.succ)).mul_const (v 0 θ)) (by
              filter_upwards [hwb.nonneg, ae_mem_Ioo l h] with θ' h5 h6
              by_cases hθ' : θ' ≤ a
              · simp [hw, hH, hθ']
              · have := mul_le_mul_of_nonneg_right
                  (ho 0 j.succ (Fin.succ_pos j) θ h3 θ' h6 (hθ.trans (not_le.1 hθ').le)) h5
                linarith)
          rwa [integral_mul_const, integral_mul_const] at h4
        · simp [hL, hθ]
      have h2 := integral_mono_ae
        (hLj.integrable_mul ((hv' j.succ).const_mul R))
        (hLj.integrable_mul ((hv' 0).const_mul (pair μ (v j.succ) w))) h1
      have h3 := pair_const_mul_left (μ := μ) (w := v j.succ) (y := L (x j.succ)) R
      have h4 := pair_const_mul_left (μ := μ) (w := v 0) (y := L (x j.succ))
        (pair μ (v j.succ) w)
      simp only [pair] at h3 h4 h2 ⊢
      rw [h3, h4] at h2
      simp only [hk, pair]
      linarith
  have hle : volume.restrict (Set.Icc a h) ≤ μ := Measure.restrict_mono hsub le_rfl
  refine mem_utilitySet_of_le (x := x')
    ⟨fun j => (hf.aesm j).mono_measure hle, fun j => ae_mono hle (hf.nonneg j),
      ae_mono hle hf.sum_le⟩ (fun j => pair_nonneg (hv0 _) (hx.nonneg _)) fun j => ?_
  have e : pair (volume.restrict (Set.Icc a h)) (v j.succ) (x' j) = pair μ (v j.succ) (x' j) := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsub
      fun θ hθ => ?_).symm
    have : θ ≤ a := by
      by_contra hne
      exact hθ.2 ⟨(not_le.1 hne).le, hθ.1.2⟩
    simp [hx', hw, hH, this]
  rw [e, pair_add (hv' _) (hHb (hx.isBundle _)) (hxb j), pair_const_mul,
    hsplit _ (hx.isBundle _)]
  linarith [hgain j]

/-- **Greedy cuts.** For [ordered](hyp:ho) values that are [positive inside the
interval](hyp:hpos), [any feasible utilities](hyp:hu) are attained by consecutive pieces:
[there are cuts `l = a₀ ≤ ⋯ ≤ aₙ = h` at which every buyer but the last gets exactly `u i` from
piece `i` and the last gets at least that](goal). -/
theorem exists_cuts {m : ℕ} {l h : ℝ} (hlh : l ≤ h) {v : Fin (m + 1) → ℝ → ℝ}
    (hv : ∀ i, IntegrableOn (v i) (Set.Icc l h)) (hpos : ∀ i, ∀ θ ∈ Set.Ioo l h, 0 < v i θ)
    (ho : IsRatioOrdered v l h) {u : Fin (m + 1) → ℝ}
    (hu : u ∈ utilitySet (volume.restrict (Set.Icc l h)) v) :
    ∃ a : Fin (m + 2) → ℝ, Monotone a ∧ a 0 = l ∧ a (Fin.last _) = h ∧
      (∀ i : Fin m, ∫ θ in Set.Icc (a i.castSucc.castSucc) (a i.castSucc.succ),
        v i.castSucc θ = u i.castSucc) ∧
      u (Fin.last m) ≤ ∫ θ in Set.Icc (a (Fin.last m).castSucc) (a (Fin.last m).succ),
        v (Fin.last m) θ := by
  induction m generalizing l with
  | zero =>
    obtain ⟨x, hx, he⟩ := hu
    refine ⟨![l, h], ?_, rfl, rfl, fun i => i.elim0, ?_⟩
    · rw [Fin.monotone_iff_le_succ]
      intro i
      fin_cases i
      exact hlh
    · rw [he]
      have hv0 : ∀ᵐ θ ∂volume.restrict (Set.Icc l h), 0 ≤ v 0 θ := by
        filter_upwards [ae_mem_Ioo l h] with θ hθ using (hpos 0 θ hθ).le
      have := pair_mono_right (hx.isBundle 0) (isBundle_const zero_le_one) (hv 0) hv0 (hx.le_one 0)
      rwa [pair_const, one_mul] at this
  | succ m ih =>
    obtain ⟨x, hx, he⟩ := hu
    obtain ⟨b, hb, hb0, hb1⟩ := exists_first_cut hlh hv hpos ho hx
    have hsub : Set.Ioo b h ⊆ Set.Ioo l h := Set.Ioo_subset_Ioo_left hb.1
    obtain ⟨a, ha, ha0, ha1, ha2, ha3⟩ := ih hb.2
      (fun i => (hv i.succ).mono_set (Set.Icc_subset_Icc_left hb.1))
      (fun i θ hθ => hpos i.succ θ (hsub hθ))
      (fun i j hij θ hθ θ' hθ' => ho i.succ j.succ (Fin.succ_lt_succ_iff.2 hij) θ (hsub hθ) θ'
        (hsub hθ')) hb1
    refine ⟨Fin.cons l a, ?_, rfl, ?_, fun i => ?_, ?_⟩
    · rw [Fin.monotone_iff_le_succ]
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ha0]
        exact hb.1
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact ha i.castSucc_le_succ
    · rw [← Fin.succ_last, Fin.cons_succ, ha1]
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ha0]
        rw [hb0, he]
      · have := ha2 i
        simp only [← Fin.succ_castSucc, Fin.cons_succ]
        rw [he]
        exact this
    · simp only [← Fin.succ_last, ← Fin.succ_castSucc, Fin.cons_succ]
      rw [he]
      exact ha3

/-- [Consecutive pieces form a pure allocation](goal). -/
theorem isPure_cuts {n : ℕ} {l h : ℝ} {a : Fin (n + 1) → ℝ} (ha : Monotone a) :
    IsPure (volume.restrict (Set.Icc l h))
      fun i : Fin n => (Set.Icc (a i.castSucc) (a i.succ)).indicator 1 := by
  refine ⟨fun i => Set.Icc (a i.castSucc) (a i.succ), fun i => measurableSet_Icc, ?_,
    fun i => EventuallyEq.rfl⟩
  have key : ∀ i j : Fin n, i < j →
      volume (Set.Icc (a i.castSucc) (a i.succ) ∩ Set.Icc (a j.castSucc) (a j.succ)) = 0 := by
    intro i j hij
    refine measure_mono_null (t := {a i.succ}) (fun θ hθ => ?_) (measure_singleton _)
    have : a i.succ ≤ a j.castSucc := ha (Fin.succ_le_castSucc_iff.2 hij)
    exact le_antisymm hθ.1.2 (this.trans hθ.2.1)
  intro i j hij
  refine Measure.absolutelyContinuous_of_le Measure.restrict_le_self ?_
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · rw [Set.inter_comm]
    exact key j i h

theorem pair_cuts {n : ℕ} {l h : ℝ} {a : Fin (n + 1) → ℝ} (ha : Monotone a) (h0 : a 0 = l)
    (h1 : a (Fin.last _) = h) (w : ℝ → ℝ) (i : Fin n) :
    pair (volume.restrict (Set.Icc l h)) w ((Set.Icc (a i.castSucc) (a i.succ)).indicator 1) =
      ∫ θ in Set.Icc (a i.castSucc) (a i.succ), w θ := by
  rw [pair_indicator measurableSet_Icc.nullMeasurableSet,
    Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.2]
  exact Set.Icc_subset_Icc (h0 ▸ ha (Fin.zero_le _)) (h1 ▸ ha (Fin.le_last _))

/-- [Consecutive pieces give feasible utilities, and so does anything smaller](goal). -/
theorem mem_utilitySet_of_cuts {n : ℕ} {l h : ℝ} {v : Fin n → ℝ → ℝ}
    {a : Fin (n + 1) → ℝ} (ha : Monotone a) (h0 : a 0 = l) (h1 : a (Fin.last _) = h)
    {u : Fin n → ℝ} (hu0 : ∀ i, 0 ≤ u i)
    (hu : ∀ i, u i ≤ ∫ θ in Set.Icc (a i.castSucc) (a i.succ), v i θ) :
    u ∈ utilitySet (volume.restrict (Set.Icc l h)) v :=
  mem_utilitySet_of_le (isPure_cuts ha).isFeasible hu0 fun i =>
    (hu i).trans (pair_cuts ha h0 h1 _ i).ge

/-- **Feasible utilities are those of consecutive pieces**, for [ordered](hyp:ho) values that are
[positive inside the interval](hyp:hpos). -/
theorem mem_utilitySet_iff_cuts {m : ℕ} {l h : ℝ} (hlh : l ≤ h) {v : Fin (m + 1) → ℝ → ℝ}
    (hv : ∀ i, IntegrableOn (v i) (Set.Icc l h)) (hpos : ∀ i, ∀ θ ∈ Set.Ioo l h, 0 < v i θ)
    (ho : IsRatioOrdered v l h) {u : Fin (m + 1) → ℝ} :
    u ∈ utilitySet (volume.restrict (Set.Icc l h)) v ↔ (∀ i, 0 ≤ u i) ∧
      ∃ a : Fin (m + 2) → ℝ, Monotone a ∧ a 0 = l ∧ a (Fin.last _) = h ∧
        ∀ i, u i ≤ ∫ θ in Set.Icc (a i.castSucc) (a i.succ), v i θ := by
  constructor
  · intro hu
    refine ⟨utilitySet_nonneg (fun i => ?_) hu, ?_⟩
    · filter_upwards [ae_mem_Ioo l h] with θ hθ using (hpos i θ hθ).le
    · obtain ⟨a, ha, h0, h1, h2, h3⟩ := exists_cuts hlh hv hpos ho hu
      exact ⟨a, ha, h0, h1, fun i => Fin.lastCases h3 (fun i => (h2 i).ge) i⟩
  · rintro ⟨hu0, a, ha, h0, h1, h2⟩
    exact mem_utilitySet_of_cuts ha h0 h1 hu0 h2

end ExperimentLib.Economics.Continuum
