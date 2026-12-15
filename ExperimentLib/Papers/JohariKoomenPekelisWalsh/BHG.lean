/-
Proposition 8 of Johari, Pekelis & Walsh (arXiv:1512.04922v3): the Benjamini–Yekutieli (BH-G)
procedure applied to always valid p-values at any stopping time controls the FDR, whatever the
dependence between the experiments.

* `stepUpR c q` and `stepUpRej c q`: the step-up procedure with thresholds `c k`, rejecting the
  `p`-values at or below `c R` where `R = max {k ≤ m : #{i : q i ≤ c k} ≥ k}`. BH-I is
  `c k = αk/m`; BH-G is `c k = αk/(m H_m)`.
* `stepUp_card`: the rejection set has exactly `R` elements (thresholds nondecreasing).
* `stepUp_bucket_bound`: a rejected `i` has `1/R ≤ ∑_j 1{q_i ∈ (c_j, c_{j+1}]}/(j+1)`.
* `stepUp_fdr`: with `c k = βk`, `βm ≤ 1`, and super-uniform (always valid) null p-values at
  the stopping time `T`, `FDR ≤ |N₀| β H_m`.
* `bhg_fdr` (**Proposition 8**): with `β = α/(m H_m)`, `FDR ≤ |N₀|α/m ≤ α`.

The FDR is `E[|S ∩ N₀| / max(|S|, 1); T < ∞]`, a lower Lebesgue integral.
-/
module

public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.Multiple

@[expose] public section

open MeasureTheory Finset
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace JohariKoomenPekelisWalsh

open Statistics.Sequential

variable {m : ℕ}

/-! ### The step-up procedure -/

/-- Number of coordinates of `q` at or below `t`. -/
noncomputable def cnt (q : Fin m → ℝ) (t : ℝ) : ℕ := (univ.filter fun i => q i ≤ t).card

lemma cnt_mono (q : Fin m → ℝ) {s t : ℝ} (h : s ≤ t) : cnt q s ≤ cnt q t :=
  card_le_card fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact hi.trans h

lemma cnt_le (q : Fin m → ℝ) (t : ℝ) : cnt q t ≤ m :=
  (card_filter_le _ _).trans_eq (by simp)

/-- The step-up count `R = max {k ≤ m : k ≤ #{i : q i ≤ c k}}`. -/
noncomputable def stepUpR (c : ℕ → ℝ) (q : Fin m → ℝ) : ℕ :=
  ((range (m + 1)).filter fun k => k ≤ cnt q (c k)).max' ⟨0, by simp⟩

/-- The step-up rejection set `{i : q i ≤ c R}`. -/
noncomputable def stepUpRej (c : ℕ → ℝ) (q : Fin m → ℝ) : Finset (Fin m) :=
  univ.filter fun i => q i ≤ c (stepUpR c q)

lemma stepUpR_spec (c : ℕ → ℝ) (q : Fin m → ℝ) : stepUpR c q ≤ cnt q (c (stepUpR c q)) := by
  have := max'_mem ((range (m + 1)).filter fun k => k ≤ cnt q (c k)) ⟨0, by simp⟩
  exact (mem_filter.1 this).2

lemma le_stepUpR (c : ℕ → ℝ) (q : Fin m → ℝ) {k : ℕ} (hk : k ≤ m) (h : k ≤ cnt q (c k)) :
    k ≤ stepUpR c q :=
  le_max' _ _ (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hk), h⟩)

/-- The step-up rejection set has exactly `R` elements. -/
theorem stepUp_card {c : ℕ → ℝ} (hc : Monotone c) (q : Fin m → ℝ) :
    (stepUpRej c q).card = stepUpR c q := by
  set R := stepUpR c q
  have hK : (stepUpRej c q).card = cnt q (c R) := rfl
  refine le_antisymm ?_ (hK ▸ stepUpR_spec c q)
  rw [hK]
  refine le_stepUpR c q (cnt_le q _) (cnt_mono q (hc ?_))
  exact stepUpR_spec c q

/-- The bucket `(c_j, c_{j+1}]` (for `j = 0`, `(−∞, c_1]`) as a predicate. -/
def bucket (c : ℕ → ℝ) (j : ℕ) (x : ℝ) : Prop := (j = 0 ∨ c j < x) ∧ x ≤ c (j + 1)

/-- The weight `1/(j+1)` on bucket `j`. -/
noncomputable def bucketW (c : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  Set.indicator {y | bucket c j y} (fun _ => 1 / ((j : ℝ) + 1)) x

lemma bucketW_nonneg (c : ℕ → ℝ) (j : ℕ) (x : ℝ) : 0 ≤ bucketW c j x := by
  unfold bucketW
  exact Set.indicator_nonneg (fun _ _ => by positivity) _

/-- **The key inequality.** If `i` is rejected, `1/R ≤ ∑_{j<m} 1{q_i ∈ bucket j}/(j+1)`. -/
theorem stepUp_bucket_bound {c : ℕ → ℝ} (hc : Monotone c) (q : Fin m → ℝ) {i : Fin m}
    (hi : i ∈ stepUpRej c q) :
    1 / (stepUpR c q : ℝ) ≤ ∑ j ∈ range m, bucketW c j (q i) := by
  classical
  set R := stepUpR c q with hRdef
  have hR1 : 1 ≤ R := by
    have h := card_pos.2 ⟨i, hi⟩
    rw [stepUp_card hc q] at h
    exact h
  have hRm : R ≤ m := by
    have := max'_mem ((range (m + 1)).filter fun k => k ≤ cnt q (c k)) ⟨0, by simp⟩
    exact Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 this).1)
  have hqi : q i ≤ c R := (mem_filter.1 hi).2
  have hex : ∃ j, q i ≤ c (j + 1) := ⟨R - 1, by rwa [Nat.sub_add_cancel hR1]⟩
  set j := Nat.find hex with hj
  have hjspec : q i ≤ c (j + 1) := Nat.find_spec hex
  have hjle : j ≤ R - 1 := Nat.find_min' hex (by rwa [Nat.sub_add_cancel hR1])
  have hjm : j < m := by omega
  have hbucket : bucket c j (q i) := by
    refine ⟨?_, hjspec⟩
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · exact Or.inl h0
    · right
      have := Nat.find_min hex (show j - 1 < j by omega)
      rw [Nat.sub_add_cancel hpos] at this
      exact lt_of_not_ge this
  have hterm : bucketW c j (q i) = 1 / ((j : ℝ) + 1) := by
    simp [bucketW, Set.indicator, hbucket]
  calc 1 / (R : ℝ) ≤ 1 / ((j : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (j : ℝ) + 1 ≤ R := by exact_mod_cast (show j + 1 ≤ R by omega)
        exact this
    _ = bucketW c j (q i) := hterm.symm
    _ ≤ ∑ j ∈ range m, bucketW c j (q i) :=
        single_le_sum (fun k _ => bucketW_nonneg c k (q i)) (mem_range.2 hjm)

/-- The false discovery proportion `|S ∩ N₀| / max(|S|, 1)`. -/
noncomputable def fdp (N₀ S : Finset (Fin m)) : ℝ := ((N₀ ∩ S).card : ℝ) / max (S.card : ℝ) 1

/-- Pointwise: `FDP ≤ ∑_{i ∈ N₀} ∑_j 1{q_i ∈ bucket j}/(j+1)`. -/
theorem fdp_le_buckets {c : ℕ → ℝ} (hc : Monotone c) (N₀ : Finset (Fin m)) (q : Fin m → ℝ) :
    fdp N₀ (stepUpRej c q) ≤ ∑ i ∈ N₀, ∑ j ∈ range m, bucketW c j (q i) := by
  classical
  unfold fdp
  rcases (stepUpRej c q).eq_empty_or_nonempty with hS | hS
  · rw [hS]
    simp only [inter_empty, card_empty, Nat.cast_zero, zero_div]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => bucketW_nonneg c j _
  have hcard := stepUp_card hc q
  have hR : (1 : ℝ) ≤ (stepUpRej c q).card := by exact_mod_cast card_pos.2 hS
  rw [max_eq_left hR, hcard, div_eq_mul_one_div, ← nsmul_eq_mul, ← sum_const]
  calc ∑ _i ∈ N₀ ∩ stepUpRej c q, 1 / (stepUpR c q : ℝ)
      ≤ ∑ i ∈ N₀ ∩ stepUpRej c q, ∑ j ∈ range m, bucketW c j (q i) :=
        sum_le_sum fun i hi => stepUp_bucket_bound hc q (mem_inter.1 hi).2
    _ ≤ ∑ i ∈ N₀, ∑ j ∈ range m, bucketW c j (q i) :=
        sum_le_sum_of_subset_of_nonneg inter_subset_left fun i _ _ =>
          sum_nonneg fun j _ => bucketW_nonneg c j _

/-! ### FDR control at a stopping time -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}

/-- The FDR of the step-up procedure with thresholds `c`, applied at the stopping time `T`:
`E[FDP(p_T); T < ∞]`. -/
noncomputable def stepUpFDR (μ : Measure Ω) (c : ℕ → ℝ) (N₀ : Finset (Fin m))
    (p : Fin m → ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, Set.indicator {ω | T ω ≠ ⊤}
    (fun ω => ENNReal.ofReal (fdp N₀ (stepUpRej c fun i => stoppedValue (p i) T ω))) ω ∂μ

/-- The event `{T < ∞, p^i_T ≤ t}`. -/
def hitLe (p : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (t : ℝ) : Set Ω :=
  {ω | ∃ n : ℕ, T ω = n ∧ p n ω ≤ t}

lemma measurableSet_hitLe {p : ℕ → Ω → ℝ} (hp : Adapted 𝒢 p) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime 𝒢 T) (t : ℝ) : MeasurableSet (hitLe p T t) := by
  have : hitLe p T t = ⋃ n : ℕ, ({ω | T ω = n} ∩ {ω | p n ω ≤ t}) := by
    ext ω; simp [hitLe]
  rw [this]
  exact MeasurableSet.iUnion fun n =>
    (𝒢.le n _ (hT.measurableSet_eq n)).inter
      (((hp n).mono (𝒢.le n) le_rfl) measurableSet_Iic)

lemma hitLe_mono (p : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) {s t : ℝ} (h : s ≤ t) :
    hitLe p T s ⊆ hitLe p T t := by
  rintro ω ⟨n, hn, hp⟩
  exact ⟨n, hn, hp.trans h⟩

/-- The event `{T < ∞, p^i_T ∈ bucket j}`. -/
def hitBucket (c : ℕ → ℝ) (p : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (j : ℕ) : Set Ω :=
  {ω | ∃ n : ℕ, T ω = n ∧ bucket c j (p n ω)}

lemma hitBucket_eq {c : ℕ → ℝ} (p : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (j : ℕ) :
    hitBucket c p T j = if j = 0 then hitLe p T (c 1) else hitLe p T (c (j + 1)) \ hitLe p T (c j)
    := by
  ext ω
  split_ifs with hj
  · subst hj; simp [hitBucket, hitLe, bucket]
  · simp only [hitBucket, hitLe, bucket, hj, false_or, Set.mem_sdiff, Set.mem_ofPred_eq, not_exists,
      not_and, not_le]
    constructor
    · rintro ⟨n, hn, h1, h2⟩
      refine ⟨⟨n, hn, h2⟩, fun n' hn' => ?_⟩
      rw [hn] at hn'
      have := WithTop.coe_injective hn'
      subst this
      exact h1
    · rintro ⟨⟨n, hn, h2⟩, h1⟩
      exact ⟨n, hn, h1 n hn, h2⟩

lemma measurableSet_hitBucket {c : ℕ → ℝ} {p : ℕ → Ω → ℝ} (hp : Adapted 𝒢 p)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime 𝒢 T) (j : ℕ) :
    MeasurableSet (hitBucket c p T j) := by
  rw [hitBucket_eq]
  split_ifs
  · exact measurableSet_hitLe hp hT _
  · exact (measurableSet_hitLe hp hT _).diff (measurableSet_hitLe hp hT _)

/-- **Per-hypothesis bound** (Lemma 4 applied to one always valid p-value at a stopping time):
with thresholds `c k = βk`, `βm ≤ 1`,
`∑_{j<m} P(T < ∞, p_T ∈ bucket j)/(j+1) ≤ β H_m`. -/
theorem hitBucket_sum_le [IsFiniteMeasure μ] {p : ℕ → Ω → ℝ}
    (hp : IsAlwaysValidPValue 𝒢 μ p) (T : Ω → WithTop ℕ) (hT : IsStoppingTime 𝒢 T) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β * m ≤ 1) :
    ∑ j ∈ range m, ENNReal.ofReal (1 / ((j : ℝ) + 1)) *
        μ (hitBucket (fun k => β * k) p T j) ≤
      ENNReal.ofReal (β * ∑ j ∈ range m, 1 / ((j : ℝ) + 1)) := by
  set c : ℕ → ℝ := fun k => β * k with hcdef
  have hc : Monotone c := fun a b h => mul_le_mul_of_nonneg_left (by exact_mod_cast h) hβ0
  set F : ℕ → ℝ := fun k => if k = 0 then 0 else μ.real (hitLe p T (c k)) with hF
  have hF0 : F 0 = 0 := by simp [hF]
  have hFbound : ∀ j ∈ range m, F (j + 1) ≤ β * (j + 1) := by
    intro j hj
    have hj' : j + 1 ≤ m := Nat.succ_le_of_lt (mem_range.1 hj)
    have hck0 : 0 ≤ c (j + 1) := by simp only [hcdef]; positivity
    have hck1 : c (j + 1) ≤ 1 := by
      simp only [hcdef]
      refine le_trans ?_ hβ1
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj') hβ0
    have := hp.valid T hT (c (j + 1)) hck0 hck1
    simp only [hF, Nat.succ_ne_zero, ite_false]
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
    rw [ENNReal.toReal_ofReal hck0] at h2
    simpa [hcdef, measureReal_def, hitLe] using h2
  have hreal : ∀ j ∈ range m, μ.real (hitBucket c p T j) = F (j + 1) - F j := by
    intro j _
    rw [hitBucket_eq]
    split_ifs with hj
    · subst hj; simp [hF]
    · rw [measureReal_sdiff (hitLe_mono _ _ (hc (Nat.le_succ j)))
        (measurableSet_hitLe hp.adapted hT _)]
      simp [hF, hj]
  have hsumR := sum_sub_div_le_harmonic F hF0 m hFbound
  calc ∑ j ∈ range m, ENNReal.ofReal (1 / ((j : ℝ) + 1)) * μ (hitBucket c p T j)
      = ∑ j ∈ range m, ENNReal.ofReal ((F (j + 1) - F j) / (j + 1)) := by
        refine sum_congr rfl fun j hj => ?_
        rw [← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_mul (by positivity),
          hreal j hj]
        ring_nf
    _ = ENNReal.ofReal (∑ j ∈ range m, (F (j + 1) - F j) / (j + 1)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro j hj
        rw [← hreal j hj]
        exact div_nonneg measureReal_nonneg (by positivity)
    _ ≤ _ := ENNReal.ofReal_le_ofReal hsumR

/-- **Step-up FDR bound.** With thresholds `c k = βk`, `β ≥ 0`, `βm ≤ 1`, and null p-values that
are always valid, the FDR at any stopping time is at most `|N₀| β H_m`, for any dependence. -/
theorem stepUp_fdr [IsFiniteMeasure μ] (p : Fin m → ℕ → Ω → ℝ) (N₀ : Finset (Fin m))
    (hp : ∀ i ∈ N₀, IsAlwaysValidPValue 𝒢 μ (p i)) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime 𝒢 T) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β * m ≤ 1) :
    stepUpFDR μ (fun k => β * k) N₀ p T ≤
      N₀.card * ENNReal.ofReal (β * ∑ j ∈ range m, 1 / ((j : ℝ) + 1)) := by
  set c : ℕ → ℝ := fun k => β * k with hcdef
  have hc : Monotone c := fun a b h => mul_le_mul_of_nonneg_left (by exact_mod_cast h) hβ0
  -- pointwise bound
  have hpt : ∀ ω, Set.indicator {ω | T ω ≠ ⊤}
      (fun ω => ENNReal.ofReal (fdp N₀ (stepUpRej c fun i => stoppedValue (p i) T ω))) ω ≤
      ∑ i ∈ N₀, ∑ j ∈ range m, Set.indicator (hitBucket c (p i) T j)
        (fun _ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) ω := by
    intro ω
    by_cases hTω : T ω = ⊤
    · simp [Set.indicator, hTω]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hTω
    rw [Set.indicator_of_mem (show ω ∈ {ω | T ω ≠ ⊤} from hTω)]
    refine (ENNReal.ofReal_le_ofReal (fdp_le_buckets hc N₀ _)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sum_nonneg fun j _ => bucketW_nonneg c j _]
    refine sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => bucketW_nonneg c j _]
    refine sum_congr rfl fun j _ => ?_
    have hsv : stoppedValue (p i) T ω = p i n ω :=
      congrArg (fun t : WithTop ℕ => p i t.untopA ω) hn.symm
    by_cases hb : bucket c j (p i n ω)
    · have hmem : ω ∈ hitBucket c (p i) T j := ⟨n, hn.symm, hb⟩
      simp [bucketW, Set.indicator, hsv, hb, hmem]
    · have hmem : ω ∉ hitBucket c (p i) T j := by
        rintro ⟨n', hn', hb'⟩
        rw [← hn] at hn'
        have := WithTop.coe_injective hn'
        subst this
        exact hb hb'
      simp [bucketW, Set.indicator, hsv, hb, hmem]
  have hmeasB : ∀ i ∈ N₀, ∀ j, MeasurableSet (hitBucket c (p i) T j) := fun i hi j =>
    measurableSet_hitBucket (hp i hi).adapted hT j
  have hper : ∀ i ∈ N₀, ∑ j ∈ range m, ENNReal.ofReal (1 / ((j : ℝ) + 1)) *
      μ (hitBucket c (p i) T j) ≤ ENNReal.ofReal (β * ∑ j ∈ range m, 1 / ((j : ℝ) + 1)) :=
    fun i hi => hitBucket_sum_le (hp i hi) T hT hβ0 hβ1
  calc stepUpFDR μ c N₀ p T ≤ ∫⁻ ω, ∑ i ∈ N₀, ∑ j ∈ range m, Set.indicator
        (hitBucket c (p i) T j) (fun _ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) ω ∂μ :=
        lintegral_mono hpt
    _ = ∑ i ∈ N₀, ∑ j ∈ range m, ENNReal.ofReal (1 / ((j : ℝ) + 1)) *
          μ (hitBucket c (p i) T j) := by
        rw [lintegral_finsetSum _ fun i hi => Finset.measurable_sum _ fun j _ =>
          measurable_const.indicator (hmeasB i hi j)]
        refine sum_congr rfl fun i hi => ?_
        rw [lintegral_finsetSum _ fun j _ => measurable_const.indicator (hmeasB i hi j)]
        exact sum_congr rfl fun j _ => lintegral_indicator_const (hmeasB i hi j) _
    _ ≤ ∑ _i ∈ N₀, ENNReal.ofReal (β * ∑ j ∈ range m, 1 / ((j : ℝ) + 1)) := sum_le_sum hper
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- The harmonic number `H_m = ∑_{k=1}^m 1/k`. -/
noncomputable def harm (m : ℕ) : ℝ := ∑ j ∈ range m, 1 / ((j : ℝ) + 1)

lemma one_le_harm {m : ℕ} (hm : 0 < m) : 1 ≤ harm m := by
  unfold harm
  calc (1 : ℝ) = 1 / ((0 : ℕ) + 1 : ℝ) := by norm_num
    _ ≤ ∑ j ∈ range m, 1 / ((j : ℝ) + 1) :=
        single_le_sum (f := fun j : ℕ => 1 / ((j : ℝ) + 1)) (fun j _ => by positivity)
          (mem_range.2 hm)

/-- **Proposition 8.** BH-G (thresholds `αk/(m H_m)`) applied to always valid p-values at any
stopping time has `FDR ≤ |N₀|α/m ≤ α`, under arbitrary dependence between the experiments. -/
theorem bhg_fdr [IsFiniteMeasure μ] (hm : 0 < m) (p : Fin m → ℕ → Ω → ℝ)
    (N₀ : Finset (Fin m)) (hp : ∀ i ∈ N₀, IsAlwaysValidPValue 𝒢 μ (p i)) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime 𝒢 T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    stepUpFDR μ (fun k => α / (m * harm m) * k) N₀ p T ≤ ENNReal.ofReal α := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hH : 1 ≤ harm m := one_le_harm hm
  have hH0 : 0 < harm m := lt_of_lt_of_le one_pos hH
  have hβ0 : 0 ≤ α / (m * harm m) := by positivity
  have hβ1 : α / (m * harm m) * m ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  refine (stepUp_fdr p N₀ hp T hT hβ0 hβ1).trans ?_
  have hβH : α / (m * harm m) * ∑ j ∈ range m, 1 / ((j : ℝ) + 1) = α / m := by
    change α / (m * harm m) * harm m = α / m
    field_simp
  rw [hβH, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : (N₀.card : ℝ) ≤ m := by
    exact_mod_cast (card_le_univ N₀).trans_eq (Fintype.card_fin m)
  calc (N₀.card : ℝ) * (α / m) ≤ m * (α / m) := by gcongr
    _ = α := by field_simp

end JohariKoomenPekelisWalsh
end ExperimentLib
