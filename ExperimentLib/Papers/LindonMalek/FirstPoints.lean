/-
Which of several independent processes produces the next point: the probability argument behind
Theorem 4.1 and Lemmas A.2 and A.3 of Lindon & Malek (arXiv:2011.03567v2).

After time `T`, process `k` has a random first point time `τ k`, with value `⊤` when there is no
further point. `IsFirstPoints` asks that these times are independent and that
`P(τ k > t) = e^{−a_k Λ(T, t]}`, `Λ(T, t] = ∫_T^t λ`: the survival functions of independent
inhomogeneous Poisson processes with intensities `a_k λ`. `PoissonProcess.lean` derives
`IsFirstPoints` from actual Poisson processes. The intensity `λ` is nonnegative and locally
integrable, as in the paper.

* `eq_of_abs_sub_le_sq`: if `|D t − D s| ≤ C (L t − L s)²` for a continuous nondecreasing `L`, then
  `D` is constant. It replaces differentiation, which would need a continuous `λ`.
* `measureReal_firstBy`: process `j` has the first point, and it falls in `(T, t]`, with
  probability `(a_j/A)(1 − e^{−AΛ(T, t]})`, `A = ∑ a_k`.
* `measureReal_nextMark`: `P(the next point has mark j) = (a_j/A) · P(there is a next point)`.
* `cond_nextMark`: given that there is a next point, its mark is `j` with probability `a_j/A`.
* `measureReal_somePoint_of_tendsto_atTop`, `measureReal_somePoint_of_tendsto`: there is a next
  point with probability one if `Λ(T, t] → ∞`, and with probability `1 − e^{−AL}` if it
  tends to `L`.
* `cond_firstPoint_eq_integral`: Lemma A.2, the density of the first point given no point so far.
-/
module

public import ExperimentLib.Papers.LindonMalek.Poisson
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real Filter Topology Set

namespace ExperimentLib
namespace LindonMalek

/-! ### The cumulative intensity of a locally integrable `λ` -/

section CumInt

variable {lam : ℝ → ℝ}

lemma intervalIntegrable_of_locallyIntegrable (hlam : LocallyIntegrable lam) (s t : ℝ) :
    IntervalIntegrable lam volume s t :=
  intervalIntegrable_iff.2 ((hlam.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

lemma continuous_cumInt_of_locallyIntegrable (hlam : LocallyIntegrable lam) (T : ℝ) :
    Continuous (cumInt lam T) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_of_locallyIntegrable hlam) T

lemma cumInt_sub (hlam : LocallyIntegrable lam) (T s t : ℝ) :
    cumInt lam T t - cumInt lam T s = cumInt lam s t :=
  intervalIntegral.integral_interval_sub_left (intervalIntegrable_of_locallyIntegrable hlam T t)
    (intervalIntegrable_of_locallyIntegrable hlam T s)

lemma cumInt_nonneg (hnn : ∀ s, 0 ≤ lam s) {s t : ℝ} (hst : s ≤ t) : 0 ≤ cumInt lam s t :=
  intervalIntegral.integral_nonneg hst fun x _ => hnn x

lemma cumInt_mono (hlam : LocallyIntegrable lam) (hnn : ∀ s, 0 ≤ lam s) (T : ℝ) :
    Monotone (cumInt lam T) := fun s t hst =>
  sub_nonneg.1 (by rw [cumInt_sub hlam]; exact cumInt_nonneg hnn hst)

end CumInt

/-! ### A function with quadratically small increments is constant -/

/-- If the increments of `D` are at most `C` times the square of those of a continuous
nondecreasing `L`, then `D` is constant: split `[T, t]` into `n` pieces on which `L` grows by the
same amount, and let `n → ∞`. -/
lemma eq_of_abs_sub_le_sq {D L : ℝ → ℝ} {T : ℝ} (hL : Continuous L) (hmono : Monotone L)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s t, T ≤ s → s ≤ t → |D t - D s| ≤ C * (L t - L s) ^ 2) {t : ℝ} (ht : T ≤ t) :
    D t = D T := by
  have key : ∀ ε : ℝ, 0 ≤ ε → ∀ n : ℕ, ∀ s, T ≤ s → s ≤ t → L t - L s ≤ n * ε →
      |D t - D s| ≤ n * (C * ε ^ 2) := by
    intro ε hε n
    induction n with
    | zero =>
      intro s hs hst hle
      have h0 : L t - L s = 0 :=
        le_antisymm (by simpa using hle) (sub_nonneg.2 (hmono hst))
      simpa [h0] using h s t hs hst
    | succ n ih =>
      intro s hs hst hle
      push_cast at hle ⊢
      rcases le_total (L t - L s) ε with h1 | h1
      · have h2 := h s t hs hst
        have h3 : (L t - L s) ^ 2 ≤ ε ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.2 (hmono hst)) h1 2
        have h4 : 0 ≤ (n : ℝ) * (C * ε ^ 2) := by positivity
        have h5 := mul_le_mul_of_nonneg_left h3 hC
        linarith
      · obtain ⟨r, hr, hLr⟩ : ∃ r ∈ Set.Icc s t, L r = L s + ε :=
          intermediate_value_Icc hst hL.continuousOn ⟨by linarith, by linarith⟩
        have h2 := h s r hs hr.1
        have h3 := ih r (hs.trans hr.1) hr.2 (by rw [hLr]; linarith)
        rw [hLr, add_sub_cancel_left] at h2
        have h4 : D t - D s = (D t - D r) + (D r - D s) := by ring
        rw [h4]
        refine (abs_add_le _ _).trans ?_
        linarith
  have hd : ∀ n : ℕ, |D t - D T| ≤ C * (L t - L T) ^ 2 * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have := key ((L t - L T) / (n + 1)) (div_nonneg (sub_nonneg.2 (hmono ht)) hn.le) (n + 1) T
      le_rfl ht (by push_cast; rw [mul_div_cancel₀ _ hn.ne'])
    refine this.trans_eq ?_
    push_cast
    field_simp
  have hlim : Tendsto (fun n : ℕ => C * (L t - L T) ^ 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (C * (L t - L T) ^ 2)
  have h0 : |D t - D T| ≤ 0 := ge_of_tendsto' hlim hd
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _)))

/-- `e^{−z} ≤ 1 − z + z²` for `z ≥ 0`. -/
lemma exp_neg_le_quadratic {z : ℝ} (hz : 0 ≤ z) : exp (-z) ≤ 1 - z + z ^ 2 := by
  rw [Real.exp_neg]
  have h1 : 1 + z ≤ exp z := by linarith [Real.add_one_le_exp z]
  refine (inv_anti₀ (by linarith) h1).trans ?_
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith [pow_nonneg hz 3]

/-! ### Independent first point times -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ι : Type*}

/-- `τ k` is the time of the first point of process `k` after `T` (`⊤` if there is none), for
independent processes with intensities `a_k λ`: the times are independent and
`P(τ k > t) = e^{−a_k ∫_T^t λ}` for `t ≥ T`. -/
structure IsFirstPoints (μ : Measure Ω) (τ : ι → Ω → EReal) (a : ι → ℝ) (lam : ℝ → ℝ)
    (T : ℝ) : Prop where
  meas : ∀ k, Measurable (τ k)
  indep : iIndepFun τ μ
  surv : ∀ k t, T ≤ t → μ.real {ω | (t : EReal) < τ k ω} = exp (-(a k * cumInt lam T t))

/-- The event that the next point exists and comes from process `j`. -/
def nextMark (τ : ι → Ω → EReal) (j : ι) : Set Ω :=
  {ω | τ j ω < ⊤ ∧ ∀ k, k ≠ j → τ j ω < τ k ω}

/-- The event that the next point comes from process `j` and falls at or before `t`. -/
def firstBy (τ : ι → Ω → EReal) (j : ι) (t : ℝ) : Set Ω :=
  {ω | τ j ω ≤ t ∧ ∀ k, k ≠ j → τ j ω < τ k ω}

/-- The event that some process has a further point. -/
def somePoint (τ : ι → Ω → EReal) : Set Ω := {ω | ∃ k, τ k ω < ⊤}

/-- The event that some process has a further point at or before `t`. -/
def somePointBy (τ : ι → Ω → EReal) (t : ℝ) : Set Ω := {ω | ∃ k, τ k ω ≤ t}

lemma nextMark_subset_somePoint (τ : ι → Ω → EReal) (j : ι) : nextMark τ j ⊆ somePoint τ :=
  fun _ h => ⟨j, h.1⟩

lemma firstBy_mono (τ : ι → Ω → EReal) (j : ι) : Monotone (firstBy τ j) := fun _ _ hst _ h =>
  ⟨h.1.trans (EReal.coe_le_coe_iff.2 hst), h.2⟩

lemma somePointBy_mono (τ : ι → Ω → EReal) : Monotone (somePointBy τ) := fun _ _ hst _ h =>
  h.imp fun _ hk => hk.trans (EReal.coe_le_coe_iff.2 hst)

/-- Given a point by time `t`, the next mark is `j` exactly on `firstBy τ j t`. -/
lemma somePointBy_inter_nextMark (τ : ι → Ω → EReal) (j : ι) (t : ℝ) :
    somePointBy τ t ∩ nextMark τ j = firstBy τ j t := by
  ext ω
  constructor
  · rintro ⟨⟨k, hk⟩, -, h2⟩
    refine ⟨?_, h2⟩
    by_cases hkj : k = j
    · exact hkj ▸ hk
    · exact (h2 k hkj).le.trans hk
  · rintro ⟨h1, h2⟩
    exact ⟨⟨j, h1⟩, h1.trans_lt (EReal.coe_lt_top t), h2⟩

lemma exists_nat_ge_of_lt_top (T : ℝ) {x : EReal} (hx : x < ⊤) :
    ∃ n : ℕ, x ≤ ((T + n : ℝ) : EReal) := by
  induction x using EReal.rec with
  | bot => exact ⟨0, bot_le⟩
  | top => exact absurd hx (lt_irrefl _)
  | coe r =>
    obtain ⟨n, hn⟩ := exists_nat_ge (r - T)
    exact ⟨n, EReal.coe_le_coe_iff.2 (by linarith)⟩

lemma iUnion_firstBy (τ : ι → Ω → EReal) (j : ι) (T : ℝ) :
    ⋃ n : ℕ, firstBy τ j (T + n) = nextMark τ j := by
  ext ω
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨n, h1, h2⟩
    exact ⟨h1.trans_lt (EReal.coe_lt_top _), h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := exists_nat_ge_of_lt_top T h1
    exact ⟨n, hn, h2⟩

lemma iUnion_somePointBy (τ : ι → Ω → EReal) (T : ℝ) :
    ⋃ n : ℕ, somePointBy τ (T + n) = somePoint τ := by
  ext ω
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨n, k, hk⟩
    exact ⟨k, hk.trans_lt (EReal.coe_lt_top _)⟩
  · rintro ⟨k, hk⟩
    obtain ⟨n, hn⟩ := exists_nat_ge_of_lt_top T hk
    exact ⟨n, k, hn⟩

lemma tendsto_measureReal_iUnion [IsFiniteMeasure μ] {s : ℝ → Set Ω} (hs : Monotone s) (T : ℝ) :
    Tendsto (fun n : ℕ => μ.real (s (T + n))) atTop (𝓝 (μ.real (⋃ n : ℕ, s (T + n)))) := by
  have hm : Monotone fun n : ℕ => s (T + n) := fun a b hab =>
    hs (by simpa using hab)
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)

variable {τ : ι → Ω → EReal} {a : ι → ℝ} {lam : ℝ → ℝ} {T : ℝ}

omit m0 in
lemma setOf_coe_lt_anti (σ : Ω → EReal) {s t : ℝ} (hst : s ≤ t) :
    {ω | (t : EReal) < σ ω} ⊆ {ω | (s : EReal) < σ ω} := fun _ hω =>
  lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hst) hω

lemma IsFirstPoints.measureReal_Ioc [IsFiniteMeasure μ] (h : IsFirstPoints μ τ a lam T) (k : ι)
    {s t : ℝ} (hs : T ≤ s) (hst : s ≤ t) :
    μ.real (τ k ⁻¹' Set.Ioc (s : EReal) t) =
      exp (-(a k * cumInt lam T s)) - exp (-(a k * cumInt lam T t)) := by
  have hset : τ k ⁻¹' Set.Ioc (s : EReal) t =
      {ω | (s : EReal) < τ k ω} \ {ω | (t : EReal) < τ k ω} := by
    ext ω; simp
  rw [hset, measureReal_sdiff (setOf_coe_lt_anti (τ k) hst)
    (measurableSet_lt measurable_const (h.meas k)), h.surv k s hs, h.surv k t (hs.trans hst)]

variable [Fintype ι]

section Box

variable [DecidableEq ι]

/-- The probability that process `j` has its first point in `(s, t]` and the others theirs after
`x`. -/
lemma IsFirstPoints.measureReal_box [IsFiniteMeasure μ] (h : IsFirstPoints μ τ a lam T) (j : ι)
    {s t x : ℝ} (hs : T ≤ s) (hst : s ≤ t) (hx : T ≤ x) :
    μ.real (⋂ k ∈ (Finset.univ : Finset ι),
        τ k ⁻¹' (if k = j then Set.Ioc (s : EReal) t else Set.Ioi (x : EReal))) =
      (exp (-(a j * cumInt lam T s)) - exp (-(a j * cumInt lam T t))) *
        exp (-((∑ k, a k - a j) * cumInt lam T x)) := by
  have hprod := h.indep.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun k => if k = j then Set.Ioc (s : EReal) t else Set.Ioi (x : EReal))
    (fun k _ => by split_ifs <;> measurability)
  rw [measureReal_def, hprod, ENNReal.toReal_prod, ← mul_prod_erase univ _ (mem_univ j)]
  congr 1
  · rw [ite_eq_left rfl]
    exact h.measureReal_Ioc j hs hst
  · have : ∀ k ∈ univ.erase j,
        (μ (τ k ⁻¹' (if k = j then Set.Ioc (s : EReal) t else Set.Ioi (x : EReal)))).toReal =
          exp (-(a k * cumInt lam T x)) := fun k hk => by
      rw [ite_eq_right (ne_of_mem_erase hk)]
      exact h.surv k x hx
    rw [prod_congr rfl this, ← Real.exp_sum, ← sum_erase_eq_sub (mem_univ j), sum_mul,
      ← sum_neg_distrib]

omit [DecidableEq ι] in
/-- `P(some process has a point in (T, t]) = 1 − e^{−AΛ(T, t]}`. -/
theorem IsFirstPoints.measureReal_somePointBy [IsProbabilityMeasure μ]
    (h : IsFirstPoints μ τ a lam T) {t : ℝ} (ht : T ≤ t) :
    μ.real (somePointBy τ t) = 1 - exp (-((∑ k, a k) * cumInt lam T t)) := by
  have hc : somePointBy τ t = (⋂ k ∈ (Finset.univ : Finset ι),
      τ k ⁻¹' Set.Ioi (t : EReal))ᶜ := by
    ext ω; simp [somePointBy]
  have hm : MeasurableSet (⋂ k ∈ (Finset.univ : Finset ι), τ k ⁻¹' Set.Ioi (t : EReal)) :=
    Finset.measurableSet_biInter _ fun k _ => h.meas k measurableSet_Ioi
  rw [hc, probReal_compl_eq_one_sub hm, measureReal_def,
    h.indep.measure_inter_preimage_eq_mul Finset.univ (fun k _ => measurableSet_Ioi),
    ENNReal.toReal_prod]
  have : ∀ k ∈ (univ : Finset ι), (μ (τ k ⁻¹' Set.Ioi (t : EReal))).toReal =
      exp (-(a k * cumInt lam T t)) := fun k _ => h.surv k t ht
  rw [prod_congr rfl this, ← Real.exp_sum, sum_mul, ← sum_neg_distrib]

/-- **The race.** The next point comes from process `j` and falls in `(T, t]` with probability
`(a_j/A)(1 − e^{−AΛ(T, t]})`, for every locally integrable `λ ≥ 0`. -/
theorem IsFirstPoints.measureReal_firstBy [IsProbabilityMeasure μ]
    (h : IsFirstPoints μ τ a lam T) (hlam : LocallyIntegrable lam) (hnn : ∀ s, 0 ≤ lam s)
    (ha : ∀ k, 0 ≤ a k) (hA : 0 < ∑ k, a k) (j : ι) {t : ℝ} (ht : T ≤ t) :
    μ.real (firstBy τ j t) =
      a j / (∑ k, a k) * (1 - exp (-((∑ k, a k) * cumInt lam T t))) := by
  set A := ∑ k, a k with hAdef
  set L := cumInt lam T with hLdef
  have hLc : Continuous L := continuous_cumInt_of_locallyIntegrable hlam T
  have hLm : Monotone L := cumInt_mono hlam hnn T
  have hL0 : L T = 0 := cumInt_self lam T
  have hjA : a j ≤ A := single_le_sum (fun k _ => ha k) (mem_univ j)
  set D : ℝ → ℝ := fun t =>
    μ.real (firstBy τ j t) - a j / A * (1 - exp (-(A * L t))) with hD
  have hinc : ∀ s t, T ≤ s → s ≤ t → |D t - D s| ≤ A ^ 2 * (L t - L s) ^ 2 := by
    intro s t hs hst
    have hx : 0 ≤ L s := hL0 ▸ hLm hs
    have hd : 0 ≤ L t - L s := sub_nonneg.2 (hLm hst)
    set d := L t - L s with hddef
    have hLt : L t = L s + d := by rw [hddef]; ring
    set E := exp (-(A * L s)) with hE
    have hE0 : 0 < E := exp_pos _
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg hA.le hx; linarith)
    have hsub : μ.real (firstBy τ j t) - μ.real (firstBy τ j s) =
        μ.real (firstBy τ j t \ firstBy τ j s) := by
      refine (measureReal_sdiff (firstBy_mono τ j hst) ?_).symm
      exact (measurableSet_le (h.meas j) measurable_const).inter
        (measurableSet_setOfPred.2 (Measurable.forall fun k => Measurable.imp measurable_const
          (measurableSet_setOfPred.1 (measurableSet_lt (h.meas j) (h.meas k)))))
    -- the upper and lower boxes
    have hup : μ.real (firstBy τ j t \ firstBy τ j s) ≤ E * (1 - exp (-(a j * d))) := by
      have hb := h.measureReal_box j hs hst hs
      rw [← hLdef, ← hAdef] at hb
      refine (measureReal_mono (s₂ := ⋂ k ∈ (Finset.univ : Finset ι),
        τ k ⁻¹' (if k = j then Set.Ioc (s : EReal) t else Set.Ioi (s : EReal))) ?_).trans_eq ?_
      · rintro ω ⟨⟨h1, h2⟩, h3⟩
        have hs' : (s : EReal) < τ j ω := by
          by_contra hle
          exact h3 ⟨not_lt.1 hle, h2⟩
        simp only [Finset.mem_univ, Set.iInter_true, Set.mem_iInter, Set.mem_preimage]
        intro k
        split_ifs with hk
        · subst hk; exact ⟨hs', h1⟩
        · exact hs'.trans (h2 k hk)
      · rw [hb, hLt, hE, sub_mul, mul_sub, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        ring_nf
    have hlo : E * (exp (-((A - a j) * d)) - exp (-(A * d))) ≤
        μ.real (firstBy τ j t \ firstBy τ j s) := by
      have hb := h.measureReal_box j hs hst (hs.trans hst)
      rw [← hLdef, ← hAdef] at hb
      refine Eq.trans_le ?_ (measureReal_mono (s₁ := ⋂ k ∈ (Finset.univ : Finset ι),
        τ k ⁻¹' (if k = j then Set.Ioc (s : EReal) t else Set.Ioi (t : EReal))) ?_)
      · rw [hb, hLt, hE]
        simp only [sub_mul, mul_sub, ← Real.exp_add]
        ring_nf
      · intro ω hω
        simp only [Finset.mem_univ, Set.iInter_true, Set.mem_iInter, Set.mem_preimage] at hω
        have hj : τ j ω ∈ Set.Ioc (s : EReal) t := by simpa using hω j
        refine ⟨⟨hj.2, fun k hk => ?_⟩, fun h3 => absurd h3.1 (not_le.2 hj.1)⟩
        have hk' : τ k ω ∈ Set.Ioi (t : EReal) := by simpa [hk] using hω k
        exact hj.2.trans_lt hk'
    have hH : a j / A * (1 - exp (-(A * L t))) - a j / A * (1 - exp (-(A * L s))) =
        E * (a j / A * (1 - exp (-(A * d)))) := by
      have : exp (-(A * L t)) = E * exp (-(A * d)) := by
        rw [hE, ← Real.exp_add, hLt]; ring_nf
      rw [this]; ring
    -- second-order bounds
    have hAd : 0 ≤ A * d := mul_nonneg hA.le hd
    have h1 : 1 - exp (-(a j * d)) ≤ a j * d := by
      linarith [Real.add_one_le_exp (-(a j * d))]
    have h2 : 1 - (A - a j) * d ≤ exp (-((A - a j) * d)) := by
      linarith [Real.add_one_le_exp (-((A - a j) * d))]
    have h3 : exp (-(A * d)) ≤ 1 - A * d + (A * d) ^ 2 := exp_neg_le_quadratic hAd
    have h4 : 1 - exp (-(A * d)) ≤ A * d := by
      linarith [Real.add_one_le_exp (-(A * d))]
    have hr0 : 0 ≤ a j / A := div_nonneg (ha j) hA.le
    have hr1 : a j / A ≤ 1 := (div_le_one hA).2 hjA
    have hrA : a j / A * (A * d) = a j * d := by field_simp
    have h5 : a j / A * (1 - exp (-(A * d))) ≤ a j * d :=
      (mul_le_mul_of_nonneg_left h4 hr0).trans_eq hrA
    have h6 : a j * d - (A * d) ^ 2 ≤ a j / A * (1 - exp (-(A * d))) := by
      have h7 : a j / A * (A * d - (A * d) ^ 2) ≤ a j / A * (1 - exp (-(A * d))) :=
        mul_le_mul_of_nonneg_left (by linarith) hr0
      have h8 : a j / A * (A * d) ^ 2 ≤ (A * d) ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) hr1
      rw [mul_sub, hrA] at h7
      linarith
    have hDD : D t - D s = μ.real (firstBy τ j t \ firstBy τ j s) -
        E * (a j / A * (1 - exp (-(A * d)))) := by
      rw [← hsub, ← hH, hD]; ring
    have hsq : (0 : ℝ) ≤ (A * d) ^ 2 := sq_nonneg _
    have hEsq : E * (A * d) ^ 2 ≤ (A * d) ^ 2 := mul_le_of_le_one_left hsq hE1
    have e1 := mul_le_mul_of_nonneg_left h1 hE0.le
    have e2 := mul_le_mul_of_nonneg_left h6 hE0.le
    have e3 := mul_le_mul_of_nonneg_left h5 hE0.le
    have e4 : E * (a j * d - (A * d) ^ 2) ≤ E * (exp (-((A - a j) * d)) - exp (-(A * d))) :=
      mul_le_mul_of_nonneg_left (by linarith) hE0.le
    rw [mul_sub] at e2 e4
    rw [hDD, abs_le, ← mul_pow]
    constructor <;> linarith
  have hconst := eq_of_abs_sub_le_sq hLc hLm (sq_nonneg A) hinc ht
  have hDT : D T = 0 := by
    have h0 : μ.real (firstBy τ j T) = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      calc μ.real (firstBy τ j T) ≤ μ.real (somePointBy τ T) :=
            measureReal_mono fun ω hω => ⟨j, hω.1⟩
        _ = 0 := by rw [h.measureReal_somePointBy le_rfl, cumInt_self]; simp
    rw [hD]
    simp [h0, hL0]
  rw [hDT] at hconst
  linarith [hconst]

/-- **The next mark.** `P(the next point has mark j) = (a_j/A) · P(there is a next point)`, for
every locally integrable `λ ≥ 0`. -/
theorem IsFirstPoints.measureReal_nextMark [IsProbabilityMeasure μ]
    (h : IsFirstPoints μ τ a lam T) (hlam : LocallyIntegrable lam) (hnn : ∀ s, 0 ≤ lam s)
    (ha : ∀ k, 0 ≤ a k) (hA : 0 < ∑ k, a k) (j : ι) :
    μ.real (nextMark τ j) = a j / (∑ k, a k) * μ.real (somePoint τ) := by
  have h1 := tendsto_measureReal_iUnion (μ := μ) (firstBy_mono τ j) T
  have h2 := (tendsto_measureReal_iUnion (μ := μ) (somePointBy_mono τ) T).const_mul
    (a j / ∑ k, a k)
  rw [iUnion_firstBy] at h1
  rw [iUnion_somePointBy] at h2
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  have hn : T ≤ T + n := by simp
  rw [h.measureReal_firstBy hlam hnn ha hA j hn, h.measureReal_somePointBy hn]

omit [DecidableEq ι] in
/-- If `Λ(T, t] → ∞`, there is a next point with probability one. -/
theorem IsFirstPoints.measureReal_somePoint_of_tendsto_atTop [IsProbabilityMeasure μ]
    (h : IsFirstPoints μ τ a lam T) (hA : 0 < ∑ k, a k)
    (hΛ : Tendsto (cumInt lam T) atTop atTop) : μ.real (somePoint τ) = 1 := by
  have h1 := tendsto_measureReal_iUnion (μ := μ) (somePointBy_mono τ) T
  rw [iUnion_somePointBy] at h1
  have hn : Tendsto (fun n : ℕ => T + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => 1 - exp (-((∑ k, a k) * cumInt lam T (T + n)))) atTop
      (𝓝 (1 - 0)) :=
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((hΛ.comp hn).const_mul_atTop hA))).const_sub 1
  rw [sub_zero] at h2
  exact tendsto_nhds_unique (h1.congr fun n => h.measureReal_somePointBy (by simp)) h2

omit [DecidableEq ι] in
/-- If `Λ(T, t] → L < ∞`, there is a next point with probability `1 − e^{−AL}`. -/
theorem IsFirstPoints.measureReal_somePoint_of_tendsto [IsProbabilityMeasure μ]
    (h : IsFirstPoints μ τ a lam T) {L : ℝ} (hL : Tendsto (cumInt lam T) atTop (𝓝 L)) :
    μ.real (somePoint τ) = 1 - exp (-((∑ k, a k) * L)) := by
  have h1 := tendsto_measureReal_iUnion (μ := μ) (somePointBy_mono τ) T
  rw [iUnion_somePointBy] at h1
  have hn : Tendsto (fun n : ℕ => T + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => 1 - exp (-((∑ k, a k) * cumInt lam T (T + n)))) atTop
      (𝓝 (1 - exp (-((∑ k, a k) * L)))) :=
    ((continuous_exp.tendsto _).comp ((hL.comp hn).const_mul _).neg).const_sub 1
  exact tendsto_nhds_unique (h1.congr fun n => h.measureReal_somePointBy (by simp)) h2

omit [DecidableEq ι] in
lemma IsFirstPoints.measurableSet_somePoint (h : IsFirstPoints μ τ a lam T) :
    MeasurableSet (somePoint τ) := by
  have : somePoint τ = ⋃ k, {ω | τ k ω < ⊤} := by ext ω; simp [somePoint]
  rw [this]
  exact MeasurableSet.iUnion fun k => measurableSet_lt (h.meas k) measurable_const

/-- **The next mark, given a next point.** If a next point has positive probability, then given
that there is one its mark is `j` with probability `a_j/A`. -/
theorem IsFirstPoints.cond_nextMark [IsProbabilityMeasure μ]
    (h : IsFirstPoints μ τ a lam T) (hlam : LocallyIntegrable lam) (hnn : ∀ s, 0 ≤ lam s)
    (ha : ∀ k, 0 ≤ a k) (hA : 0 < ∑ k, a k) (hne : ∃ t, 0 < cumInt lam T t) (j : ι) :
    (μ[|somePoint τ]).real (nextMark τ j) = a j / ∑ k, a k := by
  have hpos : 0 < μ.real (somePoint τ) := by
    obtain ⟨t, ht⟩ := hne
    have hTt : T ≤ t := by
      by_contra hlt
      have := cumInt_mono hlam hnn T (not_le.1 hlt).le
      rw [cumInt_self] at this
      linarith
    have h1 : 0 < μ.real (somePointBy τ t) := by
      rw [h.measureReal_somePointBy hTt, sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
      exact mul_pos hA ht
    refine h1.trans_le (measureReal_mono fun ω hω => ?_)
    exact hω.imp fun k hk => lt_of_le_of_lt hk (EReal.coe_lt_top t)
  rw [measureReal_def, cond_apply h.measurableSet_somePoint,
    Set.inter_eq_right.2 (nextMark_subset_somePoint τ j), ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, h.measureReal_nextMark hlam hnn ha hA j]
  field_simp

/-- **The next mark, given a point by time `t`.** Given a point in `(T, t]`, the first one has
mark `j` with probability `a_j/A`, whenever `Λ(T, t] > 0`. -/
theorem IsFirstPoints.cond_somePointBy_nextMark [IsProbabilityMeasure μ]
    (h : IsFirstPoints μ τ a lam T) (hlam : LocallyIntegrable lam) (hnn : ∀ s, 0 ≤ lam s)
    (ha : ∀ k, 0 ≤ a k) (hA : 0 < ∑ k, a k) {t : ℝ} (hTt : T ≤ t) (ht : 0 < cumInt lam T t)
    (j : ι) : (μ[|somePointBy τ t]).real (nextMark τ j) = a j / ∑ k, a k := by
  have hm : MeasurableSet (somePointBy τ t) := by
    have : somePointBy τ t = ⋃ k, {ω | τ k ω ≤ t} := by ext ω; simp [somePointBy]
    rw [this]
    exact MeasurableSet.iUnion fun k => measurableSet_le (h.meas k) measurable_const
  have h1 : 0 < 1 - exp (-((∑ k, a k) * cumInt lam T t)) := by
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact mul_pos hA ht
  rw [measureReal_def, cond_apply hm, somePointBy_inter_nextMark, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    h.measureReal_firstBy hlam hnn ha hA j hTt, h.measureReal_somePointBy hTt]
  field_simp

end Box

/-! ### Lemma A.2 -/

omit [Fintype ι] in
/-- `∫_T^t λ(s) e^{−Λ(T, s]} ds = 1 − e^{−Λ(T, t]}` for a locally integrable `λ ≥ 0`. -/
lemma integral_firstPoint_density (hlam : LocallyIntegrable lam) (hnn : ∀ s, 0 ≤ lam s)
    {t : ℝ} (ht : T ≤ t) :
    ∫ s in T..t, lam s * exp (-cumInt lam T s) = 1 - exp (-cumInt lam T t) := by
  set L := cumInt lam T with hLdef
  have hLc : Continuous L := continuous_cumInt_of_locallyIntegrable hlam T
  have hLm : Monotone L := cumInt_mono hlam hnn T
  have hL0 : L T = 0 := cumInt_self lam T
  have hint : ∀ x y, IntervalIntegrable (fun s => lam s * exp (-L s)) volume x y := fun x y =>
    (intervalIntegrable_of_locallyIntegrable hlam x y).mul_continuousOn
      (Real.continuous_exp.comp hLc.neg).continuousOn
  set D : ℝ → ℝ := fun t => (∫ s in T..t, lam s * exp (-L s)) - (1 - exp (-L t)) with hD
  have hinc : ∀ s t, T ≤ s → s ≤ t → |D t - D s| ≤ 1 * (L t - L s) ^ 2 := by
    intro s t hs hst
    have hx : 0 ≤ L s := hL0 ▸ hLm hs
    have hd : 0 ≤ L t - L s := sub_nonneg.2 (hLm hst)
    set d := L t - L s with hddef
    have hLt : L t = L s + d := by rw [hddef]; ring
    set E := exp (-L s) with hE
    have hE0 : 0 < E := exp_pos _
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hexp : exp (-L t) = E * exp (-d) := by rw [hE, ← Real.exp_add, hLt]; ring_nf
    have hdi : ∫ x in s..t, lam x = d := (cumInt_sub hlam T s t).symm
    have hI : (∫ x in T..t, lam x * exp (-L x)) - ∫ x in T..s, lam x * exp (-L x) =
        ∫ x in s..t, lam x * exp (-L x) :=
      intervalIntegral.integral_interval_sub_left (hint T t) (hint T s)
    have hup : ∫ x in s..t, lam x * exp (-L x) ≤ d * E := by
      rw [← hdi, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on hst (hint s t)
        ((intervalIntegrable_of_locallyIntegrable hlam s t).mul_const _) fun x hx => ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hLm hx.1))) (hnn x)
    have hlo : d * (E * exp (-d)) ≤ ∫ x in s..t, lam x * exp (-L x) := by
      rw [← hexp, ← hdi, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on hst
        ((intervalIntegrable_of_locallyIntegrable hlam s t).mul_const _) (hint s t) fun x hx => ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hLm hx.2))) (hnn x)
    have h1 : 1 - d ≤ exp (-d) := by linarith [Real.add_one_le_exp (-d)]
    have h2 : exp (-d) ≤ 1 - d + d ^ 2 := exp_neg_le_quadratic hd
    have e1 : E * (1 - d) ≤ E * exp (-d) := mul_le_mul_of_nonneg_left h1 hE0.le
    have e2 : E * exp (-d) ≤ E * (1 - d + d ^ 2) := mul_le_mul_of_nonneg_left h2 hE0.le
    have e3 : d * (E * (1 - d)) ≤ d * (E * exp (-d)) := mul_le_mul_of_nonneg_left e1 hd
    have e4 : E * d ^ 2 ≤ d ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hE1
    have hDD : D t - D s = (∫ x in s..t, lam x * exp (-L x)) - (E - E * exp (-d)) := by
      rw [← hI, hD, ← hexp]; ring
    rw [hDD, abs_le]
    constructor <;> nlinarith
  have hconst := eq_of_abs_sub_le_sq hLc hLm zero_le_one hinc ht
  have hDT : D T = 0 := by rw [hD]; simp [hL0]
  rw [hDT] at hconst
  linarith [hconst]

omit [Fintype ι] in
/-- **Lemma A.2.** Let `τ` be the time of the next point after `t₀`, `P(τ > t) = e^{−∫_{t₀}^t λ}`.
Given no point in `(t₀, T]`, `τ` has density `λ(s) e^{−∫_T^s λ}` on `(T, ∞)`: for every `t ≥ T`,
`P(T < τ ≤ t | τ > T) = ∫_T^t λ(s) e^{−∫_T^s λ} ds`. -/
theorem cond_firstPoint_eq_integral [IsProbabilityMeasure μ] {σ : Ω → EReal} (hσ : Measurable σ)
    {t₀ t : ℝ} (hsurv : ∀ t, t₀ ≤ t → μ.real {ω | (t : EReal) < σ ω} = exp (-cumInt lam t₀ t))
    (hlam : LocallyIntegrable lam) (hnn : ∀ s, 0 ≤ lam s) (hT : t₀ ≤ T) (ht : T ≤ t) :
    (μ[|{ω | (T : EReal) < σ ω}]).real {ω | (T : EReal) < σ ω ∧ σ ω ≤ t} =
      ∫ s in T..t, lam s * exp (-cumInt lam T s) := by
  have hm : ∀ x : ℝ, MeasurableSet {ω | (x : EReal) < σ ω} := fun x =>
    measurableSet_lt measurable_const hσ
  have hset : {ω | (T : EReal) < σ ω ∧ σ ω ≤ t} =
      {ω | (T : EReal) < σ ω} \ {ω | (t : EReal) < σ ω} := by
    ext ω; simp
  have hss : {ω | (T : EReal) < σ ω ∧ σ ω ≤ t} ⊆ {ω | (T : EReal) < σ ω} := fun _ hω => hω.1
  rw [integral_firstPoint_density hlam hnn ht, measureReal_def, cond_apply (hm T),
    Set.inter_eq_right.2 hss, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, hset,
    measureReal_sdiff (setOf_coe_lt_anti σ ht) (hm t), hsurv T hT, hsurv t (hT.trans ht),
    ← cumInt_sub hlam t₀ T t]
  rw [mul_sub, inv_mul_cancel₀ (exp_pos _).ne', ← Real.exp_neg, ← Real.exp_add]
  ring_nf

end LindonMalek
end ExperimentLib
