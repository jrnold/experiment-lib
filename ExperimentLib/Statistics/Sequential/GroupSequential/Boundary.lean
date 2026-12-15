module

public import ExperimentLib.Statistics.Sequential.GroupSequential.Tail
public import ExperimentLib.Statistics.Sequential.GroupSequential.Canonical

/-!
# One-parameter families of two-sided group-sequential boundaries

A two-sided group-sequential test with `K` looks rejects the null hypothesis at the first look
`k` with `|Z_k| ≥ c · b_k`, for a fixed boundary shape `b_k > 0` and a constant `c` chosen so the
test has size `α`. Pocock's test [pocock1977] has the flat shape `b_k = 1`; O'Brien and
Fleming's [obrienfleming1979] has `b_k = √(K / k)` (looks numbered from `1`), a flat boundary for
the partial sum `B(t_k)` rather than for `Z_k`.

For any information times and any positive shape, the size `c ↦ P₀(∃ k, |Z_k| ≥ c b_k)` is
continuous, equals `1` for `c ≤ 0`, strictly decreases on `[0, ∞)` and tends to `0`. So for each
`α ∈ (0, 1)` there is exactly one constant with size `α`.

## Main definitions

* `crossingProb t K b c`: the null probability that `|Z_k| ≥ c b_k` at some look `k < K`.
* `boundaryConstant t K b α`: the constant with `crossingProb t K b c = α`.
* `equalTimes K`: equally spaced information times `(k + 1) / K`.
* `pocockConstant K α`, `obrienFlemingConstant K α`, with shape `obfShape K`.
* `nominalLevel c`: `P(|N(0, 1)| ≥ c)`.

## Main results

* `exists_unique_crossingProb_eq`: existence and uniqueness of the constant.
* `crossingProb_boundaryConstant`, `boundaryConstant_pos`.
* `continuous_crossingProb`, `crossingProb_strictAntiOn`, `crossingProb_of_nonpos`,
  `tendsto_crossingProb_atTop`.
* `obfShape_le_iff`: the O'Brien–Fleming boundary on `Z_k` is the flat boundary `c` on
  `B(t_k)`; `obfShape_le_iff_sq` is its chi-square form.
* `nominalLevel_boundaryConstant_le`, `nominalLevel_pocockConstant_le`,
  `nominalLevel_obrienFlemingConstant_le`: the single-look nominal level of the constant is at
  most `α`.

## References

* [pocock1977], [obrienfleming1979]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace ExperimentLib.Statistics.Sequential.GroupSequential

variable {t : ℕ → ℝ} {K : ℕ} {b : Fin K → ℝ}

/-- The two-sided crossing probability under the null hypothesis: the probability that
`|Z_k| ≥ c · b k` at some look `k < K`. -/
noncomputable def crossingProb (t : ℕ → ℝ) (K : ℕ) (b : Fin K → ℝ) (c : ℝ) : ℝ :=
  stdNormalSeq.real {ω | ∃ k : Fin K, c * b k ≤ |zStat t k ω|}

/-- The largest ratio `|Z_k| / b_k` over the `K` looks. -/
noncomputable def maxRatio (t : ℕ → ℝ) (K : ℕ) [NeZero K] (b : Fin K → ℝ) (ω : ℕ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin K => |zStat t k ω| / b k

theorem continuous_maxRatio [NeZero K] (t : ℕ → ℝ) (b : Fin K → ℝ) :
    Continuous (maxRatio t K b) :=
  Continuous.finset_sup'_apply _ fun k _ => ((continuous_zStat t k).abs).div_const _

theorem le_maxRatio_iff [NeZero K] (hb : ∀ k, 0 < b k) (c : ℝ) (ω : ℕ → ℝ) :
    c ≤ maxRatio t K b ω ↔ ∃ k : Fin K, c * b k ≤ |zStat t k ω| := by
  simp only [maxRatio, Finset.le_sup'_iff, Finset.mem_univ, true_and]
  exact exists_congr fun k => le_div_iff₀ (hb k)

theorem crossingProb_eq_upperTail [NeZero K] (hb : ∀ k, 0 < b k) :
    crossingProb t K b = upperTail stdNormalSeq (maxRatio t K b) := by
  funext c
  simp only [crossingProb, upperTail, le_maxRatio_iff hb]

/-- The largest ratio has no atoms. -/
theorem stdNormalSeq_maxRatio_eq [NeZero K] (ht : IsInfoTimes t) (hb : ∀ k, 0 < b k) (c : ℝ) :
    stdNormalSeq {ω | maxRatio t K b ω = c} = 0 := by
  refine measure_mono_null (t := ⋃ k : Fin K, ({ω | zStat t k ω = c * b k} ∪
    {ω | zStat t k ω = -(c * b k)})) ?_ ?_
  · intro ω hω
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin K)))
      Finset.univ_nonempty fun k : Fin K => |zStat t k ω| / b k
    have h1 : |zStat t k ω| = c * b k := by
      have := hω
      simp only [mem_ofPred_eq, maxRatio] at this
      rw [hk] at this
      rw [← this]
      field_simp [(hb k).ne']
    refine mem_iUnion.2 ⟨k, ?_⟩
    rcases abs_eq (h1 ▸ abs_nonneg _) |>.1 h1 with h | h
    · exact Or.inl h
    · exact Or.inr h
  · exact measure_iUnion_null fun k =>
      measure_union_null (stdNormalSeq_zStat_eq ht k _) (stdNormalSeq_zStat_eq ht k _)

/-- The size is continuous in the constant. -/
theorem continuous_crossingProb [NeZero K] (ht : IsInfoTimes t) (hb : ∀ k, 0 < b k) :
    Continuous (crossingProb t K b) := by
  rw [crossingProb_eq_upperTail hb]
  exact continuous_upperTail (continuous_maxRatio t b).measurable
    (stdNormalSeq_maxRatio_eq ht hb)

/-- The size tends to `0` as the constant grows. -/
theorem tendsto_crossingProb_atTop [NeZero K] (ht : IsInfoTimes t) (hb : ∀ k, 0 < b k) :
    Tendsto (crossingProb t K b) atTop (𝓝 0) := by
  rw [crossingProb_eq_upperTail hb]
  exact tendsto_upperTail_atTop (continuous_maxRatio t b).measurable
    (stdNormalSeq_maxRatio_eq ht hb)

/-- A nonpositive constant rejects at the first look for sure. -/
theorem crossingProb_of_nonpos [NeZero K] (hb : ∀ k, 0 < b k) {c : ℝ} (hc : c ≤ 0) :
    crossingProb t K b c = 1 := by
  have : {ω | ∃ k : Fin K, c * b k ≤ |zStat t k ω|} = univ :=
    eq_univ_of_forall fun ω => ⟨0, (mul_nonpos_of_nonpos_of_nonneg hc (hb 0).le).trans
      (abs_nonneg _)⟩
  rw [crossingProb, this, probReal_univ]

/-- **Strict decrease.** On `[0, ∞)` the size strictly decreases in the constant: the joint law
of `(Z_0, …, Z_{K-1})` charges every value of the largest ratio. -/
theorem crossingProb_strictAntiOn [NeZero K] (ht : IsInfoTimes t) (hb : ∀ k, 0 < b k) :
    StrictAntiOn (crossingProb t K b) (Ici 0) := by
  intro c hc c' _ hcc
  rw [crossingProb_eq_upperTail hb]
  refine upperTail_lt_upperTail (continuous_maxRatio t b).measurable hcc ?_
  set F : (Fin K → ℝ) → ℝ := fun z => Finset.univ.sup' Finset.univ_nonempty
    fun k : Fin K => |z k| / b k
  have hF : Continuous F :=
    Continuous.finset_sup'_apply _ fun k _ => ((continuous_apply k).abs).div_const _
  have hU : IsOpen {z : Fin K → ℝ | c < F z ∧ F z < c'} :=
    (isOpen_lt continuous_const hF).inter (isOpen_lt hF continuous_const)
  set m := (c + c') / 2 with hm_def
  have hm : 0 < m := by simp only [mem_Ici] at hc; simp only [m]; linarith
  obtain ⟨ω, hω⟩ := exists_zStat_eq ht fun j => if h : j < K then m * b ⟨j, h⟩ else 0
  have hFm : F (fun j : Fin K => zStat t j ω) = m := by
    simp only [F, hω, Fin.is_lt, dite_true, Fin.eta]
    have : ∀ k : Fin K, |m * b k| / b k = m := fun k => by
      rw [abs_of_pos (mul_pos hm (hb k))]
      field_simp [(hb k).ne']
    simp only [this, Finset.sup'_const]
  have hmem : (fun j : Fin K => zStat t j ω) ∈ {z : Fin K → ℝ | c < F z ∧ F z < c'} := by
    show c < F _ ∧ F _ < c'
    rw [hFm]
    constructor <;> linarith [hm_def]
  exact stdNormalSeq_pos_of_isOpen hU ⟨ω, hmem⟩

/-- **Existence and uniqueness of the boundary constant.** For any information times, any
positive shape and any `α ∈ (0, 1)`, exactly one constant gives the test size `α`. -/
theorem exists_unique_crossingProb_eq [NeZero K] (ht : IsInfoTimes t) (hb : ∀ k, 0 < b k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : ∃! c, crossingProb t K b c = α := by
  obtain ⟨c, hc⟩ : ∃ c, crossingProb t K b c = α := by
    rw [crossingProb_eq_upperTail hb]
    exact exists_upperTail_eq (continuous_maxRatio t b).measurable
      (stdNormalSeq_maxRatio_eq ht hb) hα0 hα1
  have hpos : ∀ c, crossingProb t K b c = α → 0 < c := fun c hc => by
    by_contra h
    rw [crossingProb_of_nonpos hb (not_lt.1 h)] at hc
    linarith
  refine ⟨c, hc, fun c' hc' => ?_⟩
  exact (crossingProb_strictAntiOn ht hb).injOn (hpos c' hc').le (hpos c hc).le
    (hc'.trans hc.symm)

/-- The boundary constant with size `α` (junk outside the hypotheses of
`exists_unique_crossingProb_eq`). -/
noncomputable def boundaryConstant (t : ℕ → ℝ) (K : ℕ) (b : Fin K → ℝ) (α : ℝ) : ℝ :=
  Classical.epsilon fun c => crossingProb t K b c = α

theorem crossingProb_boundaryConstant [NeZero K] (ht : IsInfoTimes t) (hb : ∀ k, 0 < b k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    crossingProb t K b (boundaryConstant t K b α) = α :=
  Classical.epsilon_spec (exists_unique_crossingProb_eq ht hb hα0 hα1).exists

theorem boundaryConstant_unique [NeZero K] (ht : IsInfoTimes t) (hb : ∀ k, 0 < b k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {c : ℝ} (hc : crossingProb t K b c = α) :
    c = boundaryConstant t K b α :=
  (exists_unique_crossingProb_eq ht hb hα0 hα1).unique hc
    (crossingProb_boundaryConstant ht hb hα0 hα1)

theorem boundaryConstant_pos [NeZero K] (ht : IsInfoTimes t) (hb : ∀ k, 0 < b k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < boundaryConstant t K b α := by
  by_contra h
  have := crossingProb_boundaryConstant ht hb hα0 hα1
  rw [crossingProb_of_nonpos hb (not_lt.1 h)] at this
  linarith

/-! ### Equally spaced looks, Pocock and O'Brien–Fleming -/

/-- Equally spaced information times: look `k` (from `0`) is at `(k + 1) / K`. -/
noncomputable def equalTimes (K : ℕ) (k : ℕ) : ℝ := (k + 1) / K

theorem isInfoTimes_equalTimes {K : ℕ} (hK : 0 < K) : IsInfoTimes (equalTimes K) where
  pos := by simp only [equalTimes]; positivity
  strictMono := fun i j hij => by
    simp only [equalTimes]
    exact div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hij)
      (by exact_mod_cast hK)

theorem incr_equalTimes (K k : ℕ) : incr (equalTimes K) k = 1 / K := by
  cases k with
  | zero => simp [incr, prevTime, equalTimes]
  | succ k =>
    simp only [incr, prevTime, equalTimes, Nat.cast_add, Nat.cast_one]
    ring

/-- At equally spaced looks the partial sum is `B(t_k) = (ξ₀ + ⋯ + ξ_k) / √K`. -/
theorem partialSum_equalTimes (K k : ℕ) (ω : ℕ → ℝ) :
    partialSum (equalTimes K) k ω = (∑ i ∈ Finset.range (k + 1), ω i) / √K := by
  rw [partialSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [incr_equalTimes, one_div, Real.sqrt_inv, div_eq_inv_mul]

/-- At equally spaced looks `Z_k = (ξ₀ + ⋯ + ξ_k) / √(k + 1)`, the standardized sum of the
first `k + 1` group statistics. -/
theorem zStat_equalTimes {K : ℕ} (hK : 0 < K) (k : ℕ) (ω : ℕ → ℝ) :
    zStat (equalTimes K) k ω = (∑ i ∈ Finset.range (k + 1), ω i) / √((k : ℝ) + 1) := by
  have hK' : (0 : ℝ) < √K := Real.sqrt_pos.2 (by exact_mod_cast hK)
  rw [zStat, partialSum_equalTimes, equalTimes, Real.sqrt_div' _ (Nat.cast_nonneg K)]
  field_simp

/-- Pocock's constant: the common critical value of `|Z_k|` at `K` equally spaced looks with
size `α`. -/
noncomputable def pocockConstant (K : ℕ) (α : ℝ) : ℝ :=
  boundaryConstant (equalTimes K) K (fun _ => 1) α

/-- The O'Brien–Fleming shape `√(K / (k + 1))` (looks from `0`). -/
noncomputable def obfShape (K : ℕ) (k : Fin K) : ℝ := √(K / ((k : ℝ) + 1))

theorem obfShape_pos {K : ℕ} (k : Fin K) : 0 < obfShape K k := by
  have : (0 : ℝ) < K := by exact_mod_cast k.pos
  exact Real.sqrt_pos.2 (by positivity)

/-- O'Brien and Fleming's constant: the boundary on `|Z_k|` is `c √(K / (k + 1))`. -/
noncomputable def obrienFlemingConstant (K : ℕ) (α : ℝ) : ℝ :=
  boundaryConstant (equalTimes K) K (obfShape K) α

/-- **O'Brien–Fleming is a flat boundary for the partial sum.** At equally spaced looks,
`|Z_k| ≥ c √(K / (k + 1))` if and only if `|B(t_k)| ≥ c`. -/
theorem obfShape_le_iff {K : ℕ} (k : Fin K) (c : ℝ) (ω : ℕ → ℝ) :
    c * obfShape K k ≤ |zStat (equalTimes K) k ω| ↔ c ≤ |partialSum (equalTimes K) k ω| := by
  have hK : (0 : ℝ) < K := by exact_mod_cast k.pos
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hs : 0 < √(equalTimes K k) := Real.sqrt_pos.2 (by simp only [equalTimes]; positivity)
  have hprod : obfShape K k * √(equalTimes K k) = 1 := by
    rw [obfShape, equalTimes, ← Real.sqrt_mul (by positivity)]
    have h1 : (K : ℝ) / ((k : ℝ) + 1) * (((k : ℕ) : ℝ) + 1) / K = 1 := by field_simp
    rw [mul_div_assoc] at h1
    rw [h1, Real.sqrt_one]
  rw [zStat, abs_div, abs_of_pos hs, le_div_iff₀ hs, mul_assoc, hprod, mul_one]

/-! ### The nominal level of a look is at most the overall size -/

/-- The two-sided nominal level of the critical value `c` for one standard normal statistic:
`P(|N(0, 1)| ≥ c)`. -/
noncomputable def nominalLevel (c : ℝ) : ℝ := (gaussianReal 0 1).real {x | c ≤ |x|}

/-- A single look's two-sided tail is at most the crossing probability of the whole test. -/
theorem nominalLevel_le_crossingProb (ht : IsInfoTimes t) (k : Fin K) (c : ℝ) :
    nominalLevel (c * b k) ≤ crossingProb t K b c := by
  have hS : MeasurableSet {x : ℝ | c * b k ≤ |x|} := measurableSet_le measurable_const
    continuous_abs.measurable
  rw [nominalLevel, ← map_zStat ht k, map_measureReal_apply (measurable_zStat t k) hS]
  exact measureReal_mono fun ω hω => ⟨k, hω⟩

/-- **The constant is at least the single-look critical value.** If the shape is `1` at some
look, the test of size `α` uses a critical value whose single-look nominal level is at most
`α`: a group-sequential test is at least as conservative at each look as a fixed-sample test. -/
theorem nominalLevel_boundaryConstant_le [NeZero K] (ht : IsInfoTimes t) (hb : ∀ k, 0 < b k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : Fin K} (hbk : b k = 1) :
    nominalLevel (boundaryConstant t K b α) ≤ α := by
  have h := nominalLevel_le_crossingProb (b := b) ht k (boundaryConstant t K b α)
  rwa [hbk, mul_one, crossingProb_boundaryConstant ht hb hα0 hα1] at h

/-- The nominal level of Pocock's constant is at most `α`. -/
theorem nominalLevel_pocockConstant_le {K : ℕ} (hK : 0 < K) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) : nominalLevel (pocockConstant K α) ≤ α :=
  haveI : NeZero K := ⟨hK.ne'⟩
  nominalLevel_boundaryConstant_le (isInfoTimes_equalTimes hK) (fun _ => one_pos) hα0 hα1
    (k := ⟨0, hK⟩) rfl

theorem obfShape_last {K : ℕ} (hK : 0 < K) : obfShape K ⟨K - 1, by omega⟩ = 1 := by
  have : ((K - 1 : ℕ) : ℝ) + 1 = K := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
  rw [obfShape, Fin.val_mk, this, div_self (by exact_mod_cast hK.ne'), Real.sqrt_one]

/-- The nominal level of O'Brien and Fleming's constant at the final look is at most `α`:
`P(N, α) ≥ χ²_{1, 1-α}` in their notation. -/
theorem nominalLevel_obrienFlemingConstant_le {K : ℕ} (hK : 0 < K) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) : nominalLevel (obrienFlemingConstant K α) ≤ α :=
  haveI : NeZero K := ⟨hK.ne'⟩
  nominalLevel_boundaryConstant_le (isInfoTimes_equalTimes hK) obfShape_pos hα0 hα1
    (obfShape_last hK)

/-- **The chi-square form of the O'Brien–Fleming rule.** For `c ≥ 0`,
`|Z_k| ≥ c √(K / (k + 1))` if and only if `((k + 1) / K) Z_k² ≥ c²`. -/
theorem obfShape_le_iff_sq {K : ℕ} (k : Fin K) {c : ℝ} (hc : 0 ≤ c) (z : ℝ) :
    c * obfShape K k ≤ |z| ↔ c ^ 2 ≤ ((k : ℝ) + 1) / K * z ^ 2 := by
  have hK : (0 : ℝ) < K := by exact_mod_cast k.pos
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have ha : (0 : ℝ) ≤ K / ((k : ℝ) + 1) := by positivity
  have hl : c * √(K / ((k : ℝ) + 1)) = √(c ^ 2 * (K / ((k : ℝ) + 1))) := by
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  rw [obfShape, hl, ← Real.sqrt_sq_eq_abs, Real.sqrt_le_sqrt_iff (sq_nonneg z)]
  rw [show ((k : ℝ) + 1) / K * z ^ 2 = z ^ 2 / (K / ((k : ℝ) + 1)) by field_simp,
    le_div_iff₀ (by positivity)]

end ExperimentLib.Statistics.Sequential.GroupSequential
