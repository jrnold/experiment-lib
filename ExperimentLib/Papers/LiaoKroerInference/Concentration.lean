module

public import ExperimentLib.Economics.Market.Sample
public import ExperimentLib.Papers.LiaoKroerInference.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Liao and Kroer (2024): finite-sample bounds for Fisher markets

Theorems 2 and 3 and Corollaries 1 and 2, with explicit constants, for the normalized market of
E-Companion B. The corollaries need `t ≥ 2 V² log (2 n / α)`, which the paper omits.

## Main results

* `nashWelfare_concentration`: Theorem 2 with explicit constants.
* `nashWelfare_concentration_printed`: Theorem 2 in the printed form, with the constant `8`.
* `approxMin_containment`: Theorem 3, with the constant `512`.
* `multiplier_concentration`: Corollaries 1 and 2, corrected.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522).
-/

open Finset MeasureTheory ProbabilityTheory

@[expose] public section

namespace ExperimentLib.LiaoKroerInference

open Economics Optimization

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V c : ℝ} {b β : ι → ℝ} {x : ι → Θ → ℝ}
  {t : ℕ} {θ : Fin t → Ω → Θ}

/-- The [sample dual objective](goal) `H_t` for the items `s`. -/
noncomputable def sampleDual (v : ι → Θ → ℝ) (b : ι → ℝ) (s : Fin t → Θ) (β : ι → ℝ) : ℝ :=
  dualObjective (sampleSupply t) (sampleValue v s) b β

/-- [The logarithm of Nash social welfare](goal), `∑ i, b i log (u i)`. -/
noncomputable def logNashWelfare (b u : ι → ℝ) : ℝ := ∑ i, b i * Real.log (u i)

/-- [The positive orthant](goal), the domain of the Fisher market's dual. -/
def posOrthant (ι : Type*) : Set (ι → ℝ) := {β | ∀ i, 0 < β i}

theorem sampleDual_sub (s : Fin t → Θ) (β β' : ι → ℝ) :
    sampleDual v b s β - dualObjective μ v b β' =
      ((t : ℝ)⁻¹ * ∑ τ, topBid β (v · (s τ)) - meanTopBid μ v β') -
        (∑ i, b i * Real.log (β i) - ∑ i, b i * Real.log (β' i)) := by
  rw [sampleDual, dualObjective, dualObjective, meanTopBid_sample]; ring

omit [Nonempty ι] in
theorem norm_sub_one_le_of_mem_lfmBox (hb : ∀ i, 0 < b i) (h : β ∈ lfmBox b) :
    β ∈ Metric.closedBall (1 : ι → ℝ) 1 := by
  rw [mem_closedBall_iff_norm]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [Pi.sub_apply, Pi.one_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(h i).1, (h i).2, hb i]

omit [Nonempty ι] in
theorem norm_sub_le_two_of_mem_lfmBox (hb : ∀ i, 0 < b i) {β' : ι → ℝ} (h : β ∈ lfmBox b)
    (h' : β' ∈ lfmBox b) : ‖β' - β‖ ≤ 2 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_two).mpr fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(h i).1, (h i).2, hb i, (h' i).1, (h' i).2]

omit [Nonempty ι] in
/-- [A subset of the box has a net of mesh `ν` with at most `(1 + 2/ν)ⁿ` points](goal). -/
theorem exists_net (hb : ∀ i, 0 < b i) {S : Set (ι → ℝ)} (hS : S ⊆ lfmBox b) {ν : ℝ}
    (hν : 0 < ν) : ∃ N : Finset (ι → ℝ), (N : Set (ι → ℝ)) ⊆ S ∧
      (∀ y ∈ S, ∃ z ∈ N, dist y z ≤ ν) ∧ (#N : ℝ) ≤ (1 + 2 / ν) ^ Fintype.card ι := by
  obtain ⟨N, h1, h2, h3⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall (A := S)
    (x := (1 : ι → ℝ)) (r := 1) (ε := ν.toNNReal) (by simpa using hν)
    fun y hy => by simpa using norm_sub_one_le_of_mem_lfmBox hb (hS hy)
  refine ⟨N, h1, fun y hy => ?_, by simpa [Real.coe_toNNReal ν hν.le] using h3⟩
  obtain ⟨z, hz, hyz⟩ := h2 hy
  refine ⟨z, hz, ?_⟩
  have h4 : edist y z ≤ ENNReal.ofReal ν := hyz
  rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hν.le] at h4

/-! ### The normalized market -/

namespace IsNormalized

theorem one_le_bound [IsProbabilityMeasure μ] (hN : IsNormalized μ v b)
    (hv : IsBoundedValuation v V) : 1 ≤ V := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [← hN.mean_value i]
  have := integral_mono (μ := μ) (.of_bound (hv.measurable i).aestronglyMeasurable V <|
    .of_forall fun θ => by rw [Real.norm_of_nonneg (hv.nonneg i θ)]; exact hv.le i θ)
    (integrable_const V) (hv.le i)
  simpa using this

theorem mem_lfmBox [IsProbabilityMeasure μ] (hN : IsNormalized μ v b)
    (hv : IsBoundedValuation v V) (h : IsLimitLFM μ v b β x) : β ∈ lfmBox b :=
  h.mem_lfmBox hv hN.budget_sum (fun i => by rw [hN.mean_value i]; norm_num)
    fun i => by rw [hN.mean_value i]; norm_num

end IsNormalized

/-- The equilibrium multipliers minimize the dual objective over the positive orthant. -/
theorem _root_.ExperimentLib.Economics.IsLimitLFM.dualObjective_le [IsFiniteMeasure μ]
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitLFM μ v b β x) {β' : ι → ℝ}
    (h0 : ∀ i, 0 < β' i) : dualObjective μ v b β ≤ dualObjective μ v b β' :=
  sub_nonneg.mp <| (sum_nonneg fun i _ => mul_nonneg (hb i).le
    (sub_one_sub_log_nonneg (div_pos (h0 i) (h.beta_pos i)))).trans (h.dualObjective_sub_ge hv h0)

/-- On the event that every average value lies in `[1/2, 2]`, [the sampled market has an equilibrium
and all its multipliers lie in the box](goal). -/
theorem sample_mem_lfmBox [NeZero t] (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
    (hb1 : ∑ i, b i = 1) {s : Fin t → Θ}
    (hs : ∀ i, 1 / 2 ≤ (t : ℝ)⁻¹ * ∑ τ, v i (s τ) ∧ (t : ℝ)⁻¹ * ∑ τ, v i (s τ) ≤ 2) :
    (∃ β' x', IsLimitLFM (sampleSupply t) (sampleValue v s) b β' x') ∧
      ∀ β' x', IsLimitLFM (sampleSupply t) (sampleValue v s) b β' x' → β' ∈ lfmBox b := by
  have e : ∀ i, ∫ τ, sampleValue v s i τ ∂(sampleSupply t) = (t : ℝ)⁻¹ * ∑ τ, v i (s τ) :=
    fun i => integral_sampleSupply _
  exact ⟨exists_isLimitLFM (hv.sample s) (fun i => by rw [e]; linarith [(hs i).1]) hb,
    fun β' x' h => h.mem_lfmBox (hv.sample s) hb1 (fun i => by rw [e]; exact (hs i).1)
      fun i => by rw [e]; exact (hs i).2⟩

/-- **Lemma EC.4(i).** For [independent items](hyp:h) from [a normalized market](hyp:hN) with
[values in `[0, V]`](hyp:hv), and [`t ≥ 2 V² log (2 n / η)`](hyp:ht), [with probability at least `1
- η` every average value lies in `[1/2, 2]`; and that event implies that an equilibrium exists and
that all equilibrium multipliers lie in the box](goal). -/
theorem one_sub_le_measureReal_mem_lfmBox [NeZero t] (h : IsIIDSample P μ θ)
    (hN : IsNormalized μ v b) (hv : IsBoundedValuation v V) {η : ℝ} (hη : 0 < η)
    (ht : 2 * V ^ 2 * Real.log (2 * Fintype.card ι / η) ≤ t) :
    1 - η ≤ P.real {ω | ∀ i, 1 / 2 ≤ (t : ℝ)⁻¹ * ∑ τ, v i (θ τ ω) ∧
        (t : ℝ)⁻¹ * ∑ τ, v i (θ τ ω) ≤ 2} ∧
      {ω | ∀ i, 1 / 2 ≤ (t : ℝ)⁻¹ * ∑ τ, v i (θ τ ω) ∧ (t : ℝ)⁻¹ * ∑ τ, v i (θ τ ω) ≤ 2} ⊆
        {ω | (∃ β' x', IsLimitLFM (sampleSupply t) (sampleValue v (θ · ω)) b β' x') ∧
          ∀ β' x', IsLimitLFM (sampleSupply t) (sampleValue v (θ · ω)) b β' x' →
            β' ∈ lfmBox b} := by
  have := h.isProbabilityMeasure
  have := h.isProbabilityMeasure'
  exact ⟨one_sub_le_measureReal_of_compl_le <| h.measureReal_compl_means_le hv
      (zero_lt_one.trans_le (hN.one_le_bound hv)) hN.mean_value hη ht,
    fun ω hω => sample_mem_lfmBox hv hN.budget_pos hN.budget_sum hω⟩

/-! ### Theorem 2 -/

/-- **Uniform concentration on a net.** For [`N` in the box](hyp:hN), [the chance that `H_t` and `H`
differ by `r` or more somewhere on `N` is at most `2 |N| exp (-t r² / (2 V²))`](goal). -/
theorem measureReal_exists_net_le [NeZero t] (h : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hV : 0 < V) (hb : ∀ i, 0 < b i) {N : Finset (ι → ℝ)}
    (hN : (N : Set (ι → ℝ)) ⊆ lfmBox b) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | ∃ β ∈ N, r ≤ |sampleDual v b (θ · ω) β - dualObjective μ v b β|} ≤
      2 * #N * Real.exp (-(t * r ^ 2 / (2 * V ^ 2))) := by
  have := h.isProbabilityMeasure
  set A : (ι → ℝ) → Set Ω := fun β =>
    {ω | r ≤ |(t : ℝ)⁻¹ * ∑ τ, topBid β (v · (θ τ ω)) - ∫ x, topBid β (v · x) ∂μ|}
  calc _ ≤ P.real (⋃ β ∈ N, A β) := by
        refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
        rw [Set.mem_ofPred_eq] at hω
        obtain ⟨β, hβ, hω⟩ := hω
        rw [sampleDual_sub, sub_self, sub_zero] at hω
        exact Set.mem_biUnion hβ hω
    _ ≤ ∑ β ∈ N, P.real (A β) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _β ∈ N, 2 * Real.exp (-(t * r ^ 2 / (2 * V ^ 2))) := by
        refine sum_le_sum fun β hβ => ?_
        have hβ' := hN hβ
        have hβ0 := pos_of_mem_lfmBox hb hβ'
        refine (h.measureReal_abs_le (a := 0) (b := 2 * V) (measurable_topBid hv β)
          (by positivity) (fun x => ⟨topBid_nonneg (fun i => (hβ0 i).le) fun i => hv.nonneg i x,
            topBid_le fun i => mul_le_mul (hβ' i).2 (hv.le i x) (hv.nonneg i x) zero_le_two⟩)
          hr).trans_eq ?_
        congr 2
        field_simp
        ring
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- **Theorem 2 with explicit constants.** Take [independent items](hyp:h) from [a normalized
market](hyp:hN) with [values in `[0, V]`](hyp:hv), [its equilibrium](hyp:hβ), and [`0 < η`](hyp:hη).
If [`t ≥ 2 V² log (4 n / η)`](hyp:ht), then [with probability at least `1 - η` the sampled market
has an equilibrium, and at every equilibrium log Nash welfare is within `2/√t + V √(2 (log (4/η) + n
log (1 + 2 √t (2 n + V))) / t)` of its limit](goal). -/
theorem nashWelfare_concentration [NeZero t] (h : IsIIDSample P μ θ) (hN : IsNormalized μ v b)
    (hv : IsBoundedValuation v V) (hβ : IsLimitLFM μ v b β x) {η : ℝ} (hη : 0 < η)
    (ht : 2 * V ^ 2 * Real.log (4 * Fintype.card ι / η) ≤ t) :
    1 - η ≤ P.real {ω |
      (∃ β' x', IsLimitLFM (sampleSupply t) (sampleValue v (θ · ω)) b β' x') ∧
      ∀ β' x', IsLimitLFM (sampleSupply t) (sampleValue v (θ · ω)) b β' x' →
        |logNashWelfare b (meanUtility (sampleSupply t) (sampleValue v (θ · ω)) x') -
          logNashWelfare b (meanUtility μ v x)| ≤
        2 / √t + V * √(2 * (Real.log (4 / η) +
          Fintype.card ι * Real.log (1 + 2 * √t * (2 * Fintype.card ι + V))) / t)} := by
  have := h.isProbabilityMeasure
  have := h.isProbabilityMeasure'
  have hb := hN.budget_pos
  have hV : 0 < V := zero_lt_one.trans_le (hN.one_le_bound hv)
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (NeZero.pos t)
  have hst : 0 < √(t : ℝ) := Real.sqrt_pos.mpr ht0
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set L : ℝ := 2 * n + V with hL
  have hL0 : 0 < L := by positivity
  set ν : ℝ := 1 / (√t * L) with hν
  have hν0 : 0 < ν := by positivity
  set K : ℝ := Real.log (4 / η) + n * Real.log (1 + 2 * √t * L) with hK
  set r : ℝ := V * √(2 * K / t) with hr
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_net hb (subset_refl (lfmBox b)) hν0
  have hcard : (#N : ℝ) ≤ (1 + 2 * √t * L) ^ Fintype.card ι := by
    refine hN3.trans_eq ?_
    rw [hν]; congr 2; field_simp
  refine one_sub_le_measureReal_of_compl_le ?_
  set G₁ : Set Ω := {ω | ∀ i, 1 / 2 ≤ (t : ℝ)⁻¹ * ∑ τ, v i (θ τ ω) ∧
      (t : ℝ)⁻¹ * ∑ τ, v i (θ τ ω) ≤ 2}
  set B₂ : Set Ω := {ω | ∃ β ∈ N, r ≤ |sampleDual v b (θ · ω) β - dualObjective μ v b β|}
  have h1 : P.real G₁ᶜ ≤ η / 2 := h.measureReal_compl_means_le hv hV hN.mean_value (half_pos hη)
    (by rwa [show 2 * (Fintype.card ι : ℝ) / (η / 2) = 4 * n / η by
      rw [hn]; field_simp; norm_num])
  have h2 : P.real B₂ ≤ η / 2 := by
    by_cases hK0 : 0 ≤ K
    · refine (measureReal_exists_net_le h hv hV hb hN1 (by positivity)).trans ?_
      have e : (t : ℝ) * r ^ 2 / (2 * V ^ 2) = K := by
        rw [hr, mul_pow, Real.sq_sqrt (by positivity)]; field_simp
      have hp : (0 : ℝ) < 1 + 2 * √t * L := by positivity
      have e2 : Real.exp (-K) = η / 4 / (1 + 2 * √t * L) ^ Fintype.card ι := by
        rw [hK, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), hn,
          ← Real.log_pow, Real.exp_neg, Real.exp_log (by positivity), inv_div,
          ← div_eq_mul_inv]
      rw [e, e2]
      calc 2 * (#N : ℝ) * (η / 4 / (1 + 2 * √t * L) ^ Fintype.card ι)
          ≤ 2 * (1 + 2 * √t * L) ^ Fintype.card ι *
              (η / 4 / (1 + 2 * √t * L) ^ Fintype.card ι) := by gcongr
        _ = η / 2 := by field_simp; norm_num
    · -- then `η > 4`, and the bound is trivial
      have h3 : 0 ≤ n * Real.log (1 + 2 * √t * L) :=
        mul_nonneg hn0.le (Real.log_nonneg (by linarith [(by positivity : 0 ≤ 2 * √t * L)]))
      have h4 : Real.log (4 / η) < 0 := by linarith
      have h5 : 4 / η < 1 := (Real.log_neg_iff (by positivity)).mp h4
      rw [div_lt_one hη] at h5
      exact measureReal_le_one.trans (by linarith)
  refine le_trans (measureReal_mono (s₂ := G₁ᶜ ∪ B₂) (fun ω hω => ?_) (measure_ne_top _ _))
    ((measureReal_union_le _ _).trans (by linarith))
  by_contra hcon
  rw [Set.mem_union, not_or, Set.notMem_compl_iff] at hcon
  obtain ⟨hω1, hω2⟩ := hcon
  refine hω ?_
  rw [Set.mem_ofPred_eq] at hω1 hω2 ⊢
  push Not at hω2
  obtain ⟨hex, hbox⟩ := sample_mem_lfmBox hv hb hN.budget_sum hω1
  refine ⟨hex, fun β' x' h' => ?_⟩
  -- the two dual objectives are close on the whole box
  have hunif : ∀ y ∈ lfmBox b,
      |sampleDual v b (θ · ω) y - dualObjective μ v b y| ≤ 2 / √t + r := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := hN2 y hy
    have a1 := abs_dualObjective_sub_le (μ := sampleSupply t) (hv.sample (θ · ω)) hb (hN1 hz) hy
    have a2 := abs_dualObjective_sub_le (μ := μ) hv hb (hN1 hz) hy
    have a3 := hω2 z hz
    rw [dist_eq_norm] at hyz
    have a4 : L * ‖y - z‖ ≤ 1 / √t := (mul_le_mul_of_nonneg_left hyz hL0.le).trans_eq (by
      rw [hν]; field_simp)
    change |sampleDual v b (θ · ω) y - sampleDual v b (θ · ω) z| ≤ L * _ at a1
    change _ ≤ L * _ at a2
    rw [abs_le] at a1 a2 ⊢
    rw [abs_lt] at a3
    have a5 : 2 / √(t : ℝ) = 1 / √t + 1 / √t := by ring
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have hβb := hN.mem_lfmBox hv hβ
  have hβb' := hbox β' x' h'
  rw [logNashWelfare, logNashWelfare, h'.sum_mul_log_utility (hv.sample _) hb,
    hβ.sum_mul_log_utility hv hb, add_sub_add_right_eq_sub]
  have k1 := h'.dualObjective_le (hv.sample _) hb hβ.beta_pos
  have k2 := hβ.dualObjective_le hv hb h'.beta_pos
  have k3 := abs_le.mp (hunif β hβb)
  have k4 := abs_le.mp (hunif β' hβb')
  change |sampleDual v b (θ · ω) β' - _| ≤ _
  change sampleDual v b (θ · ω) β' ≤ sampleDual v b (θ · ω) β at k1
  rw [abs_le]
  constructor <;> linarith [k3.1, k3.2, k4.1, k4.2]

/-- The explicit bound of `nashWelfare_concentration` is at most the printed one, with constant
`8`. -/
theorem explicit_le_printed {n V T η : ℝ} (hn : 1 ≤ n) (hV : 1 ≤ V) (hT : 1 ≤ T) (hη : 0 < η)
    (hη1 : η < 1) :
    2 / √T + V * √(2 * (Real.log (4 / η) + n * Real.log (1 + 2 * √T * (2 * n + V))) / T) ≤
      8 * (V * (√(n * Real.log ((n + V) * T)) + √(Real.log (1 / η))) / √T) := by
  have hT0 : 0 < T := by linarith
  have hsT : 1 ≤ √T := Real.one_le_sqrt.mpr hT
  have hsT' : √T ≤ T := by nlinarith [Real.sq_sqrt hT0.le]
  set W := (n + V) * T with hW
  have hW2 : 2 ≤ W := by nlinarith
  set ℓ := Real.log W with hℓ
  have hlog2 : Real.log 2 ≤ ℓ := Real.log_le_log two_pos hW2
  have hℓ1 : 1 / 2 ≤ ℓ := by linarith [Real.log_two_gt_d9]
  set e := Real.log (1 / η) with he
  have he0 : 0 ≤ e := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have h1 : Real.log (4 / η) ≤ 2 * ℓ + e := by
    rw [show 4 / η = 2 ^ 2 * (1 / η) by ring, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    push_cast; linarith
  have h2 : Real.log (1 + 2 * √T * (2 * n + V)) ≤ 4 * ℓ := by
    rw [show 4 * ℓ = Real.log (W ^ 4) by rw [Real.log_pow]; push_cast; ring]
    refine Real.log_le_log (by positivity) ?_
    have a1 : √T * (2 * n + V) ≤ 2 * W := by
      calc √T * (2 * n + V) ≤ T * (2 * (n + V)) := by gcongr; linarith
        _ = _ := by rw [hW]; ring
    have a2 : 8 * W ≤ W ^ 4 := by nlinarith [pow_le_pow_left₀ zero_le_two hW2 3]
    linarith
  have h3 : 2 * (Real.log (4 / η) + n * Real.log (1 + 2 * √T * (2 * n + V))) ≤
      12 * (n * ℓ) + 2 * e := by
    have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ n)
    nlinarith
  have hnℓ : 1 / 2 ≤ n * ℓ := by nlinarith
  set p := √(n * ℓ) with hp
  set q := √e with hq
  have hp2 : p ^ 2 = n * ℓ := Real.sq_sqrt (by linarith)
  have hq2 : q ^ 2 = e := Real.sq_sqrt he0
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hp1 : 1 / 2 ≤ p := by nlinarith
  have h4 : √(2 * (Real.log (4 / η) + n * Real.log (1 + 2 * √T * (2 * n + V))) / T) ≤
      (4 * p + 2 * q) / √T := by
    rw [Real.sqrt_div' _ hT0.le]
    refine div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity, h3.trans ?_⟩)
      (by linarith)
    nlinarith [mul_nonneg hp0 hq0]
  calc _ ≤ 2 / √T + V * ((4 * p + 2 * q) / √T) := by gcongr
    _ = (2 + V * (4 * p + 2 * q)) / √T := by ring
    _ ≤ (8 * (V * (p + q))) / √T := by
        gcongr
        nlinarith [mul_nonneg (by linarith : 0 ≤ V) hq0, mul_le_mul hV hp1 (by norm_num)
          (by linarith : 0 ≤ V)]
    _ = _ := by ring

/-- **Theorem 2, in the printed form.** Under the hypotheses of `nashWelfare_concentration` and [`0
< η < 1`](hyp:hη,hη1), [with probability at least `1 - η` the sampled market has an equilibrium, and
at every equilibrium log Nash welfare is within `8 V (√(n log ((n + V) t)) + √(log (1/η))) / √t` of
its limit](goal). -/
theorem nashWelfare_concentration_printed [NeZero t] (h : IsIIDSample P μ θ)
    (hN : IsNormalized μ v b) (hv : IsBoundedValuation v V) (hβ : IsLimitLFM μ v b β x) {η : ℝ}
    (hη : 0 < η) (hη1 : η < 1) (ht : 2 * V ^ 2 * Real.log (4 * Fintype.card ι / η) ≤ t) :
    1 - η ≤ P.real {ω |
      (∃ β' x', IsLimitLFM (sampleSupply t) (sampleValue v (θ · ω)) b β' x') ∧
      ∀ β' x', IsLimitLFM (sampleSupply t) (sampleValue v (θ · ω)) b β' x' →
        |logNashWelfare b (meanUtility (sampleSupply t) (sampleValue v (θ · ω)) x') -
          logNashWelfare b (meanUtility μ v x)| ≤
        8 * (V * (√(Fintype.card ι * Real.log ((Fintype.card ι + V) * t)) +
          √(Real.log (1 / η))) / √t)} := by
  have := h.isProbabilityMeasure
  have := h.isProbabilityMeasure'
  refine (nashWelfare_concentration h hN hv hβ hη ht).trans
    (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _))
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine ⟨hω.1, fun β' x' h' => (hω.2 β' x' h').trans (explicit_le_printed ?_
    (hN.one_le_bound hv) ?_ hη hη1)⟩
  · exact_mod_cast Fintype.card_pos (α := ι)
  · exact_mod_cast NeZero.pos t

/-! ### Theorem 3 -/

/-- **Step 2 of the proof of Theorem 3.** Let [`X` be a finite subset of the box](hyp:hX) that
[contains the equilibrium multipliers `β`](hyp:hβX) and [lies within `D` of them](hyp:hD). For [`δ'
≤ ε'`](hyp:hδε), [the chance that some `δ'`-minimizer of `H_t` on `X` is not an `ε'`-minimizer of
`H` is at most `|X| exp (-t (ε' - δ')² / (2 V² D²))`](goal). -/
theorem measureReal_compl_inclusion_le [NeZero t] (h : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hV : 0 < V) (hb : ∀ i, 0 < b i) (hβ : IsLimitLFM μ v b β x)
    {X : Finset (ι → ℝ)} (hX : (X : Set (ι → ℝ)) ⊆ lfmBox b) (hβX : β ∈ X) {D : ℝ} (hD0 : 0 < D)
    (hD : ∀ y ∈ X, ‖y - β‖ ≤ D) {δ' ε' : ℝ} (hδε : δ' ≤ ε') :
    P.real {ω | approxMin (sampleDual v b (θ · ω)) X δ' ⊆ approxMin (dualObjective μ v b) X ε'}ᶜ ≤
      #X * Real.exp (-(t * (ε' - δ') ^ 2 / (2 * V ^ 2 * D ^ 2))) := by
  have := h.isProbabilityMeasure
  have := h.isProbabilityMeasure'
  let g : (ι → ℝ) → Θ → ℝ := fun y ξ => topBid β (v · ξ) - topBid y (v · ξ)
  have hg : ∀ y, Measurable (g y) := fun y => (measurable_topBid hv β).sub (measurable_topBid hv y)
  set A : (ι → ℝ) → Set Ω := fun y =>
    {ω | ε' - δ' ≤ (t : ℝ)⁻¹ * ∑ τ, g y (θ τ ω) - ∫ ξ, g y ξ ∂μ}
  calc _ ≤ P.real (⋃ y ∈ X, A y) := by
        refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.not_subset] at hω
        obtain ⟨y, hy, hy'⟩ := hω
        have h1 := hy.2 β hβX
        have h2 : dualObjective μ v b β + ε' < dualObjective μ v b y := by
          by_contra hcon
          refine hy' ⟨hy.1, fun z hz => (not_lt.mp hcon).trans ?_⟩
          linarith [hβ.dualObjective_le hv hb (pos_of_mem_lfmBox hb (hX hz))]
        refine Set.mem_biUnion hy.1 ?_
        have e1 : (t : ℝ)⁻¹ * ∑ τ, g y (θ τ ω) - ∫ ξ, g y ξ ∂μ =
            (sampleDual v b (θ · ω) β - sampleDual v b (θ · ω) y) -
              (dualObjective μ v b β - dualObjective μ v b y) := by
          simp only [g]
          rw [integral_sub (integrable_topBid hv β) (integrable_topBid hv y), sum_sub_distrib,
            mul_sub]
          simp only [sampleDual, dualObjective, meanTopBid_sample]
          simp only [meanTopBid]
          ring
        rw [Set.mem_ofPred_eq, e1]
        linarith
    _ ≤ ∑ y ∈ X, P.real (A y) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ X, Real.exp (-(t * (ε' - δ') ^ 2 / (2 * V ^ 2 * D ^ 2))) := by
        refine sum_le_sum fun y hy => ?_
        refine (h.measureReal_le (a := -(V * D)) (b := V * D) (hg y)
          (by linarith [mul_pos hV hD0]) (fun ξ => ?_) (sub_nonneg.mpr hδε)).trans_eq ?_
        · have := abs_topBid_sub_le (fun i => hv.nonneg i ξ) (fun i => hv.le i ξ) y β
          rw [norm_sub_rev] at this
          exact abs_le.mp (this.trans (mul_le_mul_of_nonneg_left (hD y hy) hV.le))
        · congr 1
          field_simp
          ring
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- **Theorem 3, with an explicit constant.** Take [independent items](hyp:h) from [a normalized
market](hyp:hN) with [values in `[0, V]`](hyp:hv), [its equilibrium](hyp:hβ), [budgets at least `c >
0`](hyp:hc,hcb), [`0 < ε`](hyp:hε), [`0 ≤ δ ≤ ε/2`](hyp:hδ,hδε), and [`α ∈ (0, 1]`](hyp:hα,hα1).
If [`t ≥ 512 V² min(1/(c ε), 1/ε²) (n log (16 (2 n + V)/(ε - δ)) + log (1/α))`](hyp:ht), then [with
probability at least `1 - α` every `δ`-minimizer of `H_t` in the box is an `ε`-minimizer of
`H`](goal). The paper has `1 - 2 α`. -/
theorem approxMin_containment [NeZero t] (h : IsIIDSample P μ θ) (hN : IsNormalized μ v b)
    (hv : IsBoundedValuation v V) (hβ : IsLimitLFM μ v b β x) (hc : 0 < c) (hcb : ∀ i, c ≤ b i)
    {δ ε α : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hδε : δ ≤ ε / 2) (hα : 0 < α) (hα1 : α ≤ 1)
    (ht : 512 * V ^ 2 * min (1 / (c * ε)) (1 / ε ^ 2) *
      (Fintype.card ι * Real.log (16 * (2 * Fintype.card ι + V) / (ε - δ)) + Real.log (1 / α))
        ≤ t) :
    1 - α ≤ P.real {ω |
      lfmBox b ∩ approxMin (sampleDual v b (θ · ω)) (posOrthant ι) δ ⊆
        lfmBox b ∩ approxMin (dualObjective μ v b) (posOrthant ι) ε} := by
  have := h.isProbabilityMeasure
  have := h.isProbabilityMeasure'
  have hb := hN.budget_pos
  have hV : 0 < V := zero_lt_one.trans_le (hN.one_le_bound hv)
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (NeZero.pos t)
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set L : ℝ := 2 * n + V with hL
  have hL0 : 0 < L := by positivity
  set H := dualObjective μ v b with hH
  have hβb := hN.mem_lfmBox hv hβ
  have hsub : lfmBox b ⊆ posOrthant ι := fun y hy => pos_of_mem_lfmBox hb hy
  have hHmin : ∀ y ∈ posOrthant ι, H β ≤ H y := fun y hy => hβ.dualObjective_le hv hb hy
  -- it is enough to bound `H` by `H(β) + ε`
  have hfin : ∀ y, y ∈ lfmBox b → H y ≤ H β + ε →
      y ∈ lfmBox b ∩ approxMin H (posOrthant ι) ε := fun y hy hle =>
    ⟨hy, hsub hy, fun z hz => hle.trans (by linarith [hHmin z hz])⟩
  refine one_sub_le_measureReal_of_compl_le ?_
  by_cases hεL : 2 * L ≤ ε
  · -- every point of the box is an `ε`-minimizer
    have : ({ω | lfmBox b ∩ approxMin (sampleDual v b (θ · ω)) (posOrthant ι) δ ⊆
        lfmBox b ∩ approxMin H (posOrthant ι) ε}ᶜ : Set Ω) = ∅ := by
      rw [Set.compl_empty_iff, Set.eq_univ_iff_forall]
      intro ω
      rw [Set.mem_ofPred_eq]
      refine fun y hy => hfin y hy.1 ?_
      have h1 := abs_le.mp (abs_dualObjective_sub_le (μ := μ) hv hb hβb hy.1)
      have h2 := mul_le_mul_of_nonneg_left (norm_sub_le_two_of_mem_lfmBox hb hβb hy.1) hL0.le
      change _ ∧ H y - H β ≤ L * _ at h1
      linarith [h1.2]
    rw [this, measureReal_empty]
    exact hα.le
  push Not at hεL
  set s : ℝ := ε - δ with hs
  have hs0 : 0 < s := by linarith
  set ν : ℝ := s / (4 * L) with hν
  have hν0 : 0 < ν := by positivity
  have hν1 : ν ≤ 1 := by rw [hν, div_le_one (by positivity)]; linarith
  have hLν : L * ν = s / 4 := by rw [hν]; field_simp
  set S : Set (ι → ℝ) := {y ∈ lfmBox b | H y ≤ H β + 2 * ε} with hS
  have hSC : S ⊆ lfmBox b := fun y hy => hy.1
  have hβS : β ∈ S := ⟨hβb, by linarith⟩
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_net hb hSC hν0
  classical
  set X : Finset (ι → ℝ) := insert β N with hX
  have hXS : (X : Set (ι → ℝ)) ⊆ S := by
    rw [hX, coe_insert]; exact Set.insert_subset hβS hN1
  set M : ℝ := 16 * L / s with hM
  have hM0 : 0 < M := by positivity
  have hcard : (#X : ℝ) ≤ M ^ Fintype.card ι := by
    calc (#X : ℝ) ≤ #N + 1 := by exact_mod_cast card_insert_le β N
      _ ≤ (1 + 2 / ν) ^ Fintype.card ι + 1 ^ Fintype.card ι := by rw [one_pow]; gcongr
      _ ≤ (1 + 2 / ν + 1) ^ Fintype.card ι :=
          pow_add_pow_le (by positivity) zero_le_one Fintype.card_ne_zero
      _ ≤ M ^ Fintype.card ι := by
          gcongr
          have e : M = 4 / ν := by rw [hM, hν]; field_simp; norm_num
          have : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith
          rw [e]
          calc 1 + 2 / ν + 1 ≤ 2 * (1 / ν) + 2 / ν := by linarith
            _ = 4 / ν := by ring
  -- the points of `S` are close to `β`
  set D2 : ℝ := min (16 * ε / c) 4 with hD2
  have hD20 : 0 < D2 := lt_min (by positivity) (by norm_num)
  have hD : ∀ y ∈ X, ‖y - β‖ ≤ √D2 := fun y hy => by
    have hyS := hXS hy
    refine Real.le_sqrt_of_sq_le (le_min ?_ ?_)
    · have h1 := hβ.sum_sq_le_dualObjective_sub hv hc hcb (M := 2) (fun i => (hβb i).2)
        (hsub hyS.1) fun i => (hyS.1 i).2
      have h2 := norm_sq_le_sum_sq (y - β)
      simp only [Pi.sub_apply] at h2
      have h3 : c / (2 * 2 ^ 2) * ‖y - β‖ ^ 2 ≤ 2 * ε :=
        (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (h1.trans (by linarith [hyS.2]))
      rw [le_div_iff₀ hc]
      linarith
    · have := norm_sub_le_two_of_mem_lfmBox hb hβb hyS.1
      nlinarith [norm_nonneg (y - β)]
  have key := measureReal_compl_inclusion_le (δ' := δ + L * ν) (ε' := ε - L * ν) h hv hV hb hβ
    (hXS.trans hSC) (mem_insert_self β N) (Real.sqrt_pos.mpr hD20) hD (by linarith)
  -- the exponent
  set B : ℝ := n * Real.log M + Real.log (1 / α) with hB
  have hB0 : 0 ≤ B := by
    refine add_nonneg (mul_nonneg hn0.le (Real.log_nonneg ?_)) (Real.log_nonneg ?_)
    · rw [hM, le_div_iff₀ hs0]; linarith
    · rw [le_div_iff₀ hα]; linarith
  have hexp : B ≤ t * ((ε - L * ν) - (δ + L * ν)) ^ 2 / (2 * V ^ 2 * √D2 ^ 2) := by
    rw [Real.sq_sqrt hD20.le, le_div_iff₀ (by positivity), hLν]
    set m : ℝ := min (1 / (c * ε)) (1 / ε ^ 2) with hm
    have hD2m : D2 ≤ 16 * ε ^ 2 * m := by
      rcases min_choice (1 / (c * ε)) (1 / ε ^ 2) with h0 | h0
      · refine (min_le_left _ _).trans_eq ?_
        rw [hm, h0]; field_simp
      · refine (min_le_right _ _).trans ?_
        rw [hm, h0]; field_simp; norm_num
    have hm0 : 0 ≤ m := le_min (by positivity) (by positivity)
    have h1 : (ε - s / 4 - (δ + s / 4)) ^ 2 = s ^ 2 / 4 := by rw [hs]; ring
    have h2 : ε ^ 2 / 4 ≤ s ^ 2 := by nlinarith
    rw [h1]
    calc B * (2 * V ^ 2 * D2) ≤ B * (2 * V ^ 2 * (16 * ε ^ 2 * m)) := by gcongr
      _ = 512 * V ^ 2 * m * B * (ε ^ 2 / 4 / 4) := by ring
      _ ≤ t * (s ^ 2 / 4) := by gcongr
  have hbound : (#X : ℝ) * Real.exp (-(t * ((ε - L * ν) - (δ + L * ν)) ^ 2 /
      (2 * V ^ 2 * √D2 ^ 2))) ≤ α := by
    calc _ ≤ M ^ Fintype.card ι * Real.exp (-B) := by gcongr
      _ = α := by
        rw [hB, neg_add, Real.exp_add, hn, ← Real.log_pow, Real.exp_neg,
          Real.exp_log (by positivity), Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
  refine le_trans (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)) (key.trans hbound)
  -- the inclusion on the net implies the inclusion on the box
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω ⊢
  refine fun hinc => hω ?_
  have hi1 : approxMin (sampleDual v b (θ · ω)) S δ ⊆ approxMin H S ε :=
    inclusion_of_net (μ' := sampleSupply t) hv (hv.sample (θ · ω)) hb hβ hXS hSC
      (fun y hy => by
        obtain ⟨z, hz, hyz⟩ := hN2 y hy
        exact ⟨z, by simp [hX, hz], hyz⟩) (by simp [hX]) hinc
  have hi2 : approxMin (sampleDual v b (θ · ω)) (lfmBox b) δ ⊆
      approxMin (sampleDual v b (θ · ω)) S δ :=
    inclusion_of_sublevel (μ' := sampleSupply t) hv (hv.sample (θ · ω)) hb hβb hS hδ hε.le
      (by linarith) hi1
  intro y hy
  have hy' : y ∈ approxMin (sampleDual v b (θ · ω)) (lfmBox b) δ :=
    ⟨hy.1, fun z hz => hy.2.2 z (hsub hz)⟩
  exact hfin y hy.1 ((hi1 (hi2 hy')).2 β hβS)

/-! ### Corollaries 1 and 2 -/

omit [Nonempty ι] in
/-- On the box, [utilities `b i / β i` are `4/c`-Lipschitz in the multipliers, in the Euclidean
norm](goal). -/
theorem sqrt_sum_div_sub_le (hc : 0 < c) (hcb : ∀ i, c ≤ b i) {β' : ι → ℝ} (hβ : β ∈ lfmBox b)
    (hβ' : β' ∈ lfmBox b) :
    √(∑ i, (b i / β' i - b i / β i) ^ 2) ≤ 4 / c * √(∑ i, (β' i - β i) ^ 2) := by
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _),
    mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hb : 0 < b i := hc.trans_le (hcb i)
  have h1 := (hβ i).1
  have h2 := (hβ' i).1
  have h3 : 0 < β i := by linarith
  have h4 : 0 < β' i := by linarith
  have e : b i / β' i - b i / β i = -(b i / (β' i * β i) * (β' i - β i)) := by field_simp; ring
  rw [e, neg_sq, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h5 : b i / (β' i * β i) ≤ 4 / c := by
    rw [div_le_div_iff₀ (mul_pos h4 h3) hc]
    have h6 : b i / 2 * (b i / 2) ≤ β' i * β i := mul_le_mul h2 h1 (by positivity) h4.le
    nlinarith [hcb i]
  exact pow_le_pow_left₀ (by positivity) h5 2

/-- **Corollaries 1 and 2, corrected.** Assume the hypotheses of Theorem 3 with `δ = 0`, and [`t ≥ 2
V² log (2 n / α)`](hyp:ht'), which the paper omits. Then [with probability at least `1 - 2 α` the
sampled market has an equilibrium, and every equilibrium has `H(β^γ) ≤ H(β) + ε`, `‖β^γ - β‖₂ ≤ √(8
ε / c)`, and `‖u^γ - u‖₂ ≤ (4/c) √(8 ε / c)`](goal). -/
theorem multiplier_concentration [NeZero t] (h : IsIIDSample P μ θ) (hN : IsNormalized μ v b)
    (hv : IsBoundedValuation v V) (hβ : IsLimitLFM μ v b β x) (hc : 0 < c) (hcb : ∀ i, c ≤ b i)
    {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) (hα1 : α ≤ 1)
    (ht : 512 * V ^ 2 * min (1 / (c * ε)) (1 / ε ^ 2) *
      (Fintype.card ι * Real.log (16 * (2 * Fintype.card ι + V) / ε) + Real.log (1 / α)) ≤ t)
    (ht' : 2 * V ^ 2 * Real.log (2 * Fintype.card ι / α) ≤ t) :
    1 - 2 * α ≤ P.real {ω |
      (∃ β' x', IsLimitLFM (sampleSupply t) (sampleValue v (θ · ω)) b β' x') ∧
      ∀ β' x', IsLimitLFM (sampleSupply t) (sampleValue v (θ · ω)) b β' x' →
        dualObjective μ v b β' ≤ dualObjective μ v b β + ε ∧
        √(∑ i, (β' i - β i) ^ 2) ≤ √(8 * ε / c) ∧
        √(∑ i, (meanUtility (sampleSupply t) (sampleValue v (θ · ω)) x' i -
          meanUtility μ v x i) ^ 2) ≤ 4 / c * √(8 * ε / c)} := by
  have := h.isProbabilityMeasure
  have := h.isProbabilityMeasure'
  have hb := hN.budget_pos
  have hV : 0 < V := zero_lt_one.trans_le (hN.one_le_bound hv)
  set G₁ : Set Ω := {ω | ∀ i, 1 / 2 ≤ (t : ℝ)⁻¹ * ∑ τ, v i (θ τ ω) ∧
      (t : ℝ)⁻¹ * ∑ τ, v i (θ τ ω) ≤ 2}
  have h1 : P.real G₁ᶜ ≤ α := h.measureReal_compl_means_le hv hV hN.mean_value hα ht'
  have h2 := approxMin_containment h hN hv hβ hc hcb hε le_rfl (by linarith) hα hα1
    (by simpa using ht)
  set G₂ : Set Ω := {ω | lfmBox b ∩ approxMin (sampleDual v b (θ · ω)) (posOrthant ι) 0 ⊆
        lfmBox b ∩ approxMin (dualObjective μ v b) (posOrthant ι) ε}
  have h3 : P.real G₂ ≤ P.real (G₁ ∩ G₂) + P.real G₁ᶜ := by
    refine (measureReal_mono (s₂ := (G₁ ∩ G₂) ∪ G₁ᶜ) (fun ω hω => ?_) (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
    by_cases h0 : ω ∈ G₁
    · exact Or.inl ⟨h0, hω⟩
    · exact Or.inr h0
  refine le_trans (by linarith) (measureReal_mono (s₁ := G₁ ∩ G₂) (fun ω hω => ?_)
    (measure_ne_top _ _))
  obtain ⟨hω1, hω2⟩ := hω
  rw [Set.mem_ofPred_eq] at hω1 hω2 ⊢
  obtain ⟨hex, hbox⟩ := sample_mem_lfmBox hv hb hN.budget_sum hω1
  refine ⟨hex, fun β' x' h' => ?_⟩
  have hβb := hN.mem_lfmBox hv hβ
  have hβb' := hbox β' x' h'
  have k1 : dualObjective μ v b β' ≤ dualObjective μ v b β + ε :=
    (hω2 ⟨hβb', h'.beta_pos, fun y hy => by
      rw [add_zero]; exact h'.dualObjective_le (hv.sample _) hb hy⟩).2.2 β hβ.beta_pos
  have k2 : √(∑ i, (β' i - β i) ^ 2) ≤ √(8 * ε / c) := by
    refine Real.sqrt_le_sqrt ?_
    have := hβ.sum_sq_le_dualObjective_sub hv hc hcb (M := 2) (fun i => (hβb i).2) h'.beta_pos
      fun i => (hβb' i).2
    rw [le_div_iff₀ hc]
    linarith
  refine ⟨k1, k2, ?_⟩
  simp only [h'.utility_eq_div, hβ.utility_eq_div]
  exact (sqrt_sum_div_sub_le hc hcb hβb hβb').trans
    (mul_le_mul_of_nonneg_left k2 (by positivity))

end ExperimentLib.LiaoKroerInference
