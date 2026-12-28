/-
The sequential layer of Lindon, Sanden & Shirikian (arXiv:2205.14762v2, §3.3 and Appendix D):
time-uniform bands, the sequential p-value, its running minimum, the running-intersection
confidence sequences, and the stopping rules of Table 1.

The paper's sequential procedure has no martingale or mixture: it replaces `ε_n(α)` by a radius
for which the band holds at every `n` at once (eq. (16)), and every sequential claim follows from
that one event by the deterministic results of `Bands.lean`.

* `TimeUniform` (**eq. (16)**): the time-uniform band, a hypothesis on the radius.
* `szEps_eq`, `szorenyi_timeUniform` (**eq. (18)**): the radius of Szörényi et al. (2015) gives a
  time-uniform band from the DKW inequality, by a union bound over `n` and `∑ 1/n² = π²/6`.
* `howardLevelMax`, `howard_range_iff` (**eq. (19)**): the radius of Howard & Ramdas (2022) is
  cited; their Theorem 2 needs `0.8 log(1612/α) ≥ 7`, i.e. `α ≤ 1612 e^{−35/4} ≈ 0.2554`.
  `HowardRamdas.lean` derives the band from that theorem, taken as a hypothesis.
* `allWithin_fail_le`: both arms' bands at level `α/2` hold at every sample size except with
  probability `α`.
* `seq_typeI_LE`, `seq_typeI_EQ`: the sequential tests reject at some `(n_a, n_b)` with
  probability at most `α` under the null.
* `measure_pSeq_le` (**eq. (20)**): the sequential p-value satisfies
  `μ{p_{n_a,n_b} ≤ s for some (n_a, n_b)} ≤ s` for `s` below `min(1, 2 α_max)`.
* `runMin`, `runMin_zero`, `runMin_succ`, `measure_runMin_le` (**eq. (21)**): the running minimum
  `q_t = min(q_{t−1}, p_t)` along any path through `ℕ × ℕ`, possibly data dependent, is valid;
  `runMin_anytimeValid` states it with `IsAnytimeValid` of Johari, Koomen, Pekelis & Walsh, so
  `IsAnytimeValid.at_randomTime` gives validity at any data-dependent stopping time.
* `runningIntersection_cs` (**eqs. (26)–(28)**, corrected `l`): the confidence sets of
  Corollaries 3.2 and 3.3 hold at every `(n_a, n_b)` at once.
* `measure_seqError_LE_le`, `measure_seqError_GE_le`, `measure_seqError_EQ_le` (**Table 1**): the
  probability of any wrong conclusion, at any `(n_a, n_b)`, is at most `α`; `stops_of_band_lt`: once
  the band on `d` is narrower than `τ`, the test of `A =ᵈ B` has stopped.
-/
module

public import ExperimentLib.Papers.LindonSandenShirikian.Probability
public import ExperimentLib.Statistics.Sequential.AlwaysValid
public import Mathlib.NumberTheory.ZetaValues

@[expose] public section

open MeasureTheory Set

namespace ExperimentLib
namespace LindonSandenShirikian

open Statistics.Sequential

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Time-uniform bands, eqs. (16)–(19) -/

/-- **Eq. (16).** A time-uniform band with radius `eps n α` at levels `α ∈ (0, α_max)`:
`P(∃ n ≥ 1, ‖F_n − F‖∞ > eps n α) ≤ α`. -/
def TimeUniform (μ : Measure Ω) (Fn : ℕ → Ω → X → ℝ) (F : X → ℝ) (eps : ℕ → ℝ → ℝ)
    (αmax : ℝ) : Prop :=
  ∀ α, 0 < α → α < αmax →
    μ {ω | ∃ n, 1 ≤ n ∧ ¬ Within (Fn n ω) F (eps n α)} ≤ ENNReal.ofReal α

/-- The radius of eq. (18) (Szörényi et al. 2015), the DKW radius at level `6α/(π²n²)`. -/
noncomputable def szEps (n α : ℝ) : ℝ := dkwEps n (6 * α / (Real.pi ^ 2 * n ^ 2))

/-- **Eq. (18).** `ε_n(α) = √(log(π²n²/(3α))/(2n))`. -/
theorem szEps_eq {n α : ℝ} (hn : 0 < n) (hα : 0 < α) :
    szEps n α = √(Real.log (Real.pi ^ 2 * n ^ 2 / (3 * α)) / (2 * n)) := by
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hn' : n ≠ 0 := hn.ne'
  have hα' : α ≠ 0 := hα.ne'
  have e : 2 / (6 * α / (Real.pi ^ 2 * n ^ 2)) = Real.pi ^ 2 * n ^ 2 / (3 * α) := by
    field_simp
    ring
  unfold szEps dkwEps
  rw [e]

/-- **Eq. (18), validity.** The DKW inequality gives a time-uniform band with the radius of
Szörényi et al. at every level `α ∈ (0, 1)`: a union bound over `n` with
`∑_{n ≥ 1} 6α/(π²n²) = α`. -/
theorem szorenyi_timeUniform {Fn : ℕ → Ω → X → ℝ} {F : X → ℝ} (h : DKW μ Fn F) :
    TimeUniform μ Fn F (fun n α => szEps n α) 1 := by
  intro α hα0 hα1
  have hπ := Real.pi_pos
  have hπ2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have hterm : ∀ n : ℕ, μ {ω | 1 ≤ n ∧ ¬ Within (Fn n ω) F (szEps n α)} ≤
      ENNReal.ofReal (6 * α / (Real.pi ^ 2 * (n : ℝ) ^ 2)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : {ω | 1 ≤ (0 : ℕ) ∧ ¬ Within (Fn 0 ω) F (szEps ((0 : ℕ) : ℝ) α)} = ∅ := by
        ext ω
        simp
      rw [this, measure_empty]
      exact zero_le
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hβ0 : 0 < 6 * α / (Real.pi ^ 2 * (n : ℝ) ^ 2) := by positivity
      have hβ2 : 6 * α / (Real.pi ^ 2 * (n : ℝ) ^ 2) < 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have : (4 : ℝ) ≤ Real.pi ^ 2 * (n : ℝ) ^ 2 := by nlinarith
        nlinarith
      refine le_trans (measure_mono ?_) (band_fail_le h hn hβ0 hβ2)
      intro ω hω
      exact hω.2
  have hsum : HasSum (fun n : ℕ => 6 * α / (Real.pi ^ 2 * (n : ℝ) ^ 2)) α := by
    have h1 := hasSum_zeta_two.mul_left (6 * α / Real.pi ^ 2)
    have e1 : (fun n : ℕ => 6 * α / Real.pi ^ 2 * (1 / (n : ℝ) ^ 2)) =
        fun n : ℕ => 6 * α / (Real.pi ^ 2 * (n : ℝ) ^ 2) := by
      funext n
      ring
    have e2 : 6 * α / Real.pi ^ 2 * (Real.pi ^ 2 / 6) = α := by
      field_simp
    rw [e1, e2] at h1
    exact h1
  calc μ {ω | ∃ n, 1 ≤ n ∧ ¬ Within (Fn n ω) F (szEps n α)}
      ≤ μ (⋃ n : ℕ, {ω | 1 ≤ n ∧ ¬ Within (Fn n ω) F (szEps n α)}) := by
        refine measure_mono ?_
        rintro ω ⟨n, hn, hω⟩
        exact mem_iUnion.2 ⟨n, hn, hω⟩
    _ ≤ ∑' n : ℕ, μ {ω | 1 ≤ n ∧ ¬ Within (Fn n ω) F (szEps n α)} := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (6 * α / (Real.pi ^ 2 * (n : ℝ) ^ 2)) :=
        tsum_le_tsum (Pi.le_def.2 hterm)
    _ = ENNReal.ofReal (∑' n : ℕ, 6 * α / (Real.pi ^ 2 * (n : ℝ) ^ 2)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable).symm
    _ = ENNReal.ofReal α := by rw [hsum.tsum_eq]

/-- The largest level covered by Howard & Ramdas (2022, Theorem 2) for the radius of eq. (19):
their bound needs `C = 0.8 log(1612/α) ≥ 7`. -/
noncomputable def howardLevelMax : ℝ := 1612 * Real.exp (-(35 / 4))

/-- **Eq. (19), range.** `0.8 log(1612/α) ≥ 7` iff `α ≤ 1612 e^{−35/4}` (about `0.2554`). The
paper uses the radius at every level in `(0, 1]`. -/
theorem howard_range_iff {α : ℝ} (hα : 0 < α) :
    7 ≤ 4 / 5 * Real.log (1612 / α) ↔ α ≤ howardLevelMax := by
  unfold howardLevelMax
  have e : (7 : ℝ) ≤ 4 / 5 * Real.log (1612 / α) ↔ 35 / 4 ≤ Real.log (1612 / α) := by
    constructor <;> intro h <;> linarith
  rw [e, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hα, Real.exp_neg,
    ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  constructor <;> intro h <;> linarith

/-- `ε_n(α)` of eq. (19) is nonincreasing in the level `α > 0`. -/
lemma howardEps_anti_level {n α β : ℝ} (hn : 0 ≤ n) (hα : 0 < α) (hαβ : α ≤ β) :
    howardEps n β ≤ howardEps n α := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  unfold howardEps
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hn))
    (by norm_num)
  have : Real.log (1612 / β) ≤ Real.log (1612 / α) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hα hαβ)
  linarith

/-- `ε_n(α)` of eq. (18) is nonincreasing in the level `α > 0`. -/
lemma szEps_anti_level {n α β : ℝ} (hn : 0 ≤ n) (hα : 0 < α) (hαβ : α ≤ β) :
    szEps n β ≤ szEps n α := by
  rcases eq_or_lt_of_le hn with rfl | hn'
  · simp [szEps, dkwEps]
  · exact dkwEps_anti_level hn (by positivity) (by gcongr)

/-! ### Two arms at every sample size -/

section TwoArms

variable {Ga Gb : ℕ → Ω → X → ℝ} {Fa Fb : X → ℝ} {eps : ℕ → ℝ → ℝ} {αmax α : ℝ}

/-- Both arms' bands at level `α/2` hold at every sample size `n ≥ 1`. -/
def AllWithin (Ga Gb : ℕ → Ω → X → ℝ) (Fa Fb : X → ℝ) (eps : ℕ → ℝ → ℝ) (α : ℝ) (ω : Ω) :
    Prop :=
  ∀ n, 1 ≤ n → Within (Ga n ω) Fa (eps n (α / 2)) ∧ Within (Gb n ω) Fb (eps n (α / 2))

/-- **Eq. (16) for two arms.** If each arm has a time-uniform band up to level `α_max`, both hold
at every sample size except with probability `α`, for `α < 2 α_max`. -/
theorem allWithin_fail_le (ha : TimeUniform μ Ga Fa eps αmax)
    (hb : TimeUniform μ Gb Fb eps αmax) (hα0 : 0 < α) (hα : α < 2 * αmax) :
    μ {ω | ¬ AllWithin Ga Gb Fa Fb eps α ω} ≤ ENNReal.ofReal α := by
  have h := measure_not_and_le (μ := μ) (half_pos hα0).le (half_pos hα0).le
    (P := fun ω => ∀ n, 1 ≤ n → Within (Ga n ω) Fa (eps n (α / 2)))
    (Q := fun ω => ∀ n, 1 ≤ n → Within (Gb n ω) Fb (eps n (α / 2)))
    (le_trans (measure_mono fun ω hω => by push Not at hω; exact hω)
      (ha (α / 2) (half_pos hα0) (by linarith)))
    (le_trans (measure_mono fun ω hω => by push Not at hω; exact hω)
      (hb (α / 2) (half_pos hα0) (by linarith)))
  rw [add_halves] at h
  refine le_trans (measure_mono ?_) h
  intro ω hω hPQ
  exact hω fun n hn => ⟨hPQ.1 n hn, hPQ.2 n hn⟩

/-- The level-`α` test of `A ≼ B` at sample sizes `(n_a, n_b)`: reject iff some `d^l(α, x) > 0`
(Theorem 3.4 and Table 1, with radius `eps`). -/
def rejLE (Ga Gb : ℕ → Ω → X → ℝ) (eps : ℕ → ℝ → ℝ) (α : ℝ) (na nb : ℕ) (ω : Ω) : Prop :=
  ∃ x, 0 < diffL (Ga na ω) (Gb nb ω) (eps na (α / 2)) (eps nb (α / 2)) x

/-- The level-`α` test of `A =ᵈ B` at `(n_a, n_b)`: reject iff some `d^l(α, x) > 0` or some
`d^u(α, x) < 0` (§3.2.6 and Table 1). -/
def rejEQ (Ga Gb : ℕ → Ω → X → ℝ) (eps : ℕ → ℝ → ℝ) (α : ℝ) (na nb : ℕ) (ω : Ω) : Prop :=
  ∃ x, 0 < diffL (Ga na ω) (Gb nb ω) (eps na (α / 2)) (eps nb (α / 2)) x ∨
    diffU (Ga na ω) (Gb nb ω) (eps na (α / 2)) (eps nb (α / 2)) x < 0

omit [MeasurableSpace Ω] in
/-- The tests are nested in the level when the radius is nonincreasing in the level. -/
lemma rejLE_mono (hrad : ∀ n α β, 0 < α → α ≤ β → eps n β ≤ eps n α) {α β : ℝ} (hα : 0 < α)
    (hαβ : α ≤ β) {na nb : ℕ} {ω : Ω} (h : rejLE Ga Gb eps α na nb ω) :
    rejLE Ga Gb eps β na nb ω := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, lt_of_lt_of_le hx (diffL_anti_eps (hrad na _ _ (half_pos hα) (by linarith))
    (hrad nb _ _ (half_pos hα) (by linarith)) x)⟩

omit [MeasurableSpace Ω] in
lemma rejEQ_mono (hrad : ∀ n α β, 0 < α → α ≤ β → eps n β ≤ eps n α) {α β : ℝ} (hα : 0 < α)
    (hαβ : α ≤ β) {na nb : ℕ} {ω : Ω} (h : rejEQ Ga Gb eps α na nb ω) :
    rejEQ Ga Gb eps β na nb ω := by
  obtain ⟨x, hx | hx⟩ := h
  · exact ⟨x, Or.inl (lt_of_lt_of_le hx (diffL_anti_eps (hrad na _ _ (half_pos hα)
      (by linarith)) (hrad nb _ _ (half_pos hα) (by linarith)) x))⟩
  · exact ⟨x, Or.inr (lt_of_le_of_lt (diffU_mono_eps (hrad na _ _ (half_pos hα)
      (by linarith)) (hrad nb _ _ (half_pos hα) (by linarith)) x) hx)⟩

/-- **Sequential type I error, `A ≼ B`.** Under `F_a ≥ F_b` the test rejects at some
`(n_a, n_b)` with probability at most `α`. -/
theorem seq_typeI_LE (ha : TimeUniform μ Ga Fa eps αmax) (hb : TimeUniform μ Gb Fb eps αmax)
    (hFa : UnitValued Fa) (hFb : UnitValued Fb) (hnull : ∀ x, Fb x ≤ Fa x) (hα0 : 0 < α)
    (hα : α < 2 * αmax) :
    μ {ω | ∃ na nb, 1 ≤ na ∧ 1 ≤ nb ∧ rejLE Ga Gb eps α na nb ω} ≤ ENNReal.ofReal α := by
  refine le_trans (measure_mono ?_) (allWithin_fail_le ha hb hα0 hα)
  rintro ω ⟨na, nb, hna, hnb, x, hx⟩ hω
  exact absurd hx (not_lt.2 (diffL_nonpos_of_null (hω na hna).1 (hω nb hnb).2 hFa hFb hnull x))

/-- **Sequential type I error, `A =ᵈ B`.** Under `F_a = F_b` the two-sided test rejects at some
`(n_a, n_b)` with probability at most `α`. -/
theorem seq_typeI_EQ (ha : TimeUniform μ Ga Fa eps αmax) (hb : TimeUniform μ Gb Fb eps αmax)
    (hFa : UnitValued Fa) (hFb : UnitValued Fb) (hnull : ∀ x, Fa x = Fb x) (hα0 : 0 < α)
    (hα : α < 2 * αmax) :
    μ {ω | ∃ na nb, 1 ≤ na ∧ 1 ≤ nb ∧ rejEQ Ga Gb eps α na nb ω} ≤ ENNReal.ofReal α := by
  refine le_trans (measure_mono ?_) (allWithin_fail_le ha hb hα0 hα)
  rintro ω ⟨na, nb, hna, hnb, hrej⟩ hω
  exact not_reject_two_of_null (hω na hna).1 (hω nb hnb).2 hFa hFb hnull hrej

/-! ### The sequential p-value, eqs. (20) and (21) -/

/-- The sequential p-value of eq. (20) for `A ≼ B` at `(n_a, n_b)`: the smallest level at which
the time-uniform test rejects (eq. (24) with the radius of §3.3). -/
noncomputable def pSeq (Ga Gb : ℕ → Ω → X → ℝ) (eps : ℕ → ℝ → ℝ) (na nb : ℕ) (ω : Ω) : ℝ :=
  pValueOf fun α => rejLE Ga Gb eps α na nb ω

/-- **Eq. (20).** Under `F_a ≥ F_b`, `μ{p_{n_a,n_b} ≤ s for some n_a, n_b ≥ 1} ≤ s` for every
`s ∈ [0, min(1, 2 α_max))`. With the radius of eq. (18), or of eq. (19) if its cited bound held at
every level, `α_max ≥ 1/2` and this covers every `s < 1`. -/
theorem measure_pSeq_le (ha : TimeUniform μ Ga Fa eps αmax) (hb : TimeUniform μ Gb Fb eps αmax)
    (hFa : UnitValued Fa) (hFb : UnitValued Fb) (hnull : ∀ x, Fb x ≤ Fa x)
    (hrad : ∀ n α β, 0 < α → α ≤ β → eps n β ≤ eps n α) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < min 1 (2 * αmax)) :
    μ {ω | ∃ na nb, 1 ≤ na ∧ 1 ≤ nb ∧ pSeq Ga Gb eps na nb ω ≤ s} ≤ ENNReal.ofReal s := by
  have hsize : ∀ α, 0 < α → α < min 1 (2 * αmax) →
      μ {ω | ∃ i : {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2}, rejLE Ga Gb eps α i.1.1 i.1.2 ω} ≤
        ENNReal.ofReal α := by
    intro α h0 hcap
    refine le_trans (measure_mono ?_)
      (seq_typeI_LE ha hb hFa hFb hnull h0 (lt_of_lt_of_le hcap (min_le_right _ _)))
    rintro ω ⟨i, hi⟩
    exact ⟨i.1.1, i.1.2, i.2.1, i.2.2, hi⟩
  have key := pValueOf_valid (μ := μ) (ι := {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2})
    (rej := fun α i ω => rejLE Ga Gb eps α i.1.1 i.1.2 ω) (min_le_left _ _)
    (fun ω i α β h0 hαβ _ h => rejLE_mono hrad h0 hαβ h) hsize hs0 hs
  refine le_trans (measure_mono ?_) key
  rintro ω ⟨na, nb, hna, hnb, h⟩
  exact ⟨⟨(na, nb), hna, hnb⟩, h⟩

/-- The running minimum of eq. (21) along a path `t ↦ (n_a(t), n_b(t))` through `ℕ × ℕ`, which
may depend on the data: `q_t = inf {α : the level-α test rejected at some t' ≤ t}`. -/
noncomputable def runMin (Ga Gb : ℕ → Ω → X → ℝ) (eps : ℕ → ℝ → ℝ) (path : ℕ → Ω → ℕ × ℕ)
    (t : ℕ) (ω : Ω) : ℝ :=
  pValueOf fun α => ∃ t' ≤ t, rejLE Ga Gb eps α (path t' ω).1 (path t' ω).2 ω

omit [MeasurableSpace Ω] in
/-- `q_0 = p_0`, which is `min(q_{-1}, p_0)` with the paper's `q_{-1} = 1`. -/
theorem runMin_zero (Ga Gb : ℕ → Ω → X → ℝ) (eps : ℕ → ℝ → ℝ) (path : ℕ → Ω → ℕ × ℕ) (ω : Ω) :
    runMin Ga Gb eps path 0 ω = pSeq Ga Gb eps (path 0 ω).1 (path 0 ω).2 ω := by
  unfold runMin pSeq
  congr 1
  funext α
  apply propext
  constructor
  · rintro ⟨t', ht', h⟩
    obtain rfl := Nat.le_zero.1 ht'
    exact h
  · intro h
    exact ⟨0, le_rfl, h⟩

omit [MeasurableSpace Ω] in
/-- **Eq. (21).** `q_{t+1} = min(q_t, p_{t+1})`. -/
theorem runMin_succ (Ga Gb : ℕ → Ω → X → ℝ) (eps : ℕ → ℝ → ℝ) (path : ℕ → Ω → ℕ × ℕ) (t : ℕ)
    (ω : Ω) :
    runMin Ga Gb eps path (t + 1) ω =
      min (runMin Ga Gb eps path t ω) (pSeq Ga Gb eps (path (t + 1) ω).1 (path (t + 1) ω).2 ω) := by
  unfold runMin pSeq
  rw [← pValueOf_or]
  congr 1
  funext α
  apply propext
  constructor
  · rintro ⟨t', ht', h⟩
    rcases Nat.le_succ_iff.1 ht' with ht'' | rfl
    · exact Or.inl ⟨t', ht'', h⟩
    · exact Or.inr h
  · rintro (⟨t', ht', h⟩ | h)
    · exact ⟨t', ht'.trans (Nat.le_succ t), h⟩
    · exact ⟨t + 1, le_rfl, h⟩

/-- **Eq. (21), validity.** Under `F_a ≥ F_b`, along any path with `n_a, n_b ≥ 1`,
`μ{q_t ≤ s for some t} ≤ s` for `s ∈ [0, min(1, 2 α_max))`. -/
theorem measure_runMin_le (ha : TimeUniform μ Ga Fa eps αmax) (hb : TimeUniform μ Gb Fb eps αmax)
    (hFa : UnitValued Fa) (hFb : UnitValued Fb) (hnull : ∀ x, Fb x ≤ Fa x)
    (hrad : ∀ n α β, 0 < α → α ≤ β → eps n β ≤ eps n α) {path : ℕ → Ω → ℕ × ℕ}
    (hpath : ∀ t ω, 1 ≤ (path t ω).1 ∧ 1 ≤ (path t ω).2) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < min 1 (2 * αmax)) :
    μ {ω | ∃ t, runMin Ga Gb eps path t ω ≤ s} ≤ ENNReal.ofReal s := by
  refine pValueOf_valid (μ := μ) (ι := ℕ)
    (rej := fun α t ω => ∃ t' ≤ t, rejLE Ga Gb eps α (path t' ω).1 (path t' ω).2 ω)
    (min_le_left _ _) ?_ ?_ hs0 hs
  · rintro ω t α β h0 hαβ - ⟨t', ht', h⟩
    exact ⟨t', ht', rejLE_mono hrad h0 hαβ h⟩
  · intro α h0 hcap
    refine le_trans (measure_mono ?_)
      (seq_typeI_LE ha hb hFa hFb hnull h0 (lt_of_lt_of_le hcap (min_le_right _ _)))
    rintro ω ⟨t, t', -, h⟩
    exact ⟨_, _, (hpath t' ω).1, (hpath t' ω).2, h⟩

/-- **Eq. (21), anytime validity** in the sense of Johari, Koomen, Pekelis & Walsh: if the bands
hold up to level `α_max ≥ 1/2` (eq. (18) gives `α_max = 1`), the running minimum is anytime
valid, `μ{∃ t, q_t ≤ s} ≤ s` for all `s ∈ [0, 1]`. -/
theorem runMin_anytimeValid [IsProbabilityMeasure μ] (ha : TimeUniform μ Ga Fa eps αmax)
    (hb : TimeUniform μ Gb Fb eps αmax) (hmax : 1 ≤ 2 * αmax) (hFa : UnitValued Fa)
    (hFb : UnitValued Fb) (hnull : ∀ x, Fb x ≤ Fa x)
    (hrad : ∀ n α β, 0 < α → α ≤ β → eps n β ≤ eps n α) {path : ℕ → Ω → ℕ × ℕ}
    (hpath : ∀ t ω, 1 ≤ (path t ω).1 ∧ 1 ≤ (path t ω).2) :
    Statistics.Sequential.IsAnytimeValid μ (runMin Ga Gb eps path) := by
  intro s hs0 hs1
  rcases lt_or_eq_of_le hs1 with hs | rfl
  · exact measure_runMin_le ha hb hFa hFb hnull hrad hpath hs0 (by rw [min_eq_left hmax]; exact hs)
  · calc μ _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm

/-- **Eq. (21) at a data-dependent stopping time.** The running minimum read off at any random
time `T` (for instance the time the developer stops the canary) is a valid p-value
(`IsAnytimeValid.at_randomTime` of Johari, Koomen, Pekelis & Walsh). -/
theorem runMin_at_randomTime [IsProbabilityMeasure μ] (ha : TimeUniform μ Ga Fa eps αmax)
    (hb : TimeUniform μ Gb Fb eps αmax) (hmax : 1 ≤ 2 * αmax) (hFa : UnitValued Fa)
    (hFb : UnitValued Fb) (hnull : ∀ x, Fb x ≤ Fa x)
    (hrad : ∀ n α β, 0 < α → α ≤ β → eps n β ≤ eps n α) {path : ℕ → Ω → ℕ × ℕ}
    (hpath : ∀ t ω, 1 ≤ (path t ω).1 ∧ 1 ≤ (path t ω).2) (T : Ω → WithTop ℕ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    μ {ω | ∃ t : ℕ, T ω = t ∧ runMin Ga Gb eps path t ω ≤ s} ≤ ENNReal.ofReal s :=
  (runMin_anytimeValid ha hb hmax hFa hFb hnull hrad hpath).at_randomTime T hs0 hs1

/-! ### Confidence sequences and stopping rules, eqs. (26)–(28) and Table 1 -/

/-- **Eqs. (26)–(28)**, the running intersections, with the corrected `l` of Corollary 3.3: at
every `(n_a, n_b)` at once, `sup d`, `inf d`, and `‖d‖∞` lie in the intervals of Corollaries 3.2
and 3.3, except with probability at most `α`. -/
theorem runningIntersection_cs [Nonempty X] (ha : TimeUniform μ Ga Fa eps αmax)
    (hb : TimeUniform μ Gb Fb eps αmax) (hFa : UnitValued Fa) (hFb : UnitValued Fb)
    (hα0 : 0 < α) (hα : α < 2 * αmax) :
    μ {ω | ¬ ∀ na nb, 1 ≤ na → 1 ≤ nb →
      (((⨆ x, diffL (Ga na ω) (Gb nb ω) (eps na (α / 2)) (eps nb (α / 2)) x) ≤
          ⨆ x, (Fb x - Fa x)) ∧
        (⨆ x, (Fb x - Fa x)) ≤ ⨆ x, diffU (Ga na ω) (Gb nb ω) (eps na (α / 2)) (eps nb (α / 2)) x) ∧
      (((⨅ x, diffL (Ga na ω) (Gb nb ω) (eps na (α / 2)) (eps nb (α / 2)) x) ≤
          ⨅ x, (Fb x - Fa x)) ∧
        (⨅ x, (Fb x - Fa x)) ≤ ⨅ x, diffU (Ga na ω) (Gb nb ω) (eps na (α / 2)) (eps nb (α / 2)) x) ∧
      (normLow (Ga na ω) (Gb nb ω) (eps na (α / 2)) (eps nb (α / 2)) ≤
          supNorm (fun x => Fb x - Fa x) ∧
        supNorm (fun x => Fb x - Fa x) ≤
          normUp (Ga na ω) (Gb nb ω) (eps na (α / 2)) (eps nb (α / 2)))} ≤
      ENNReal.ofReal α := by
  refine of_bands (fun ω hω na nb hna hnb => ?_) (allWithin_fail_le ha hb hα0 hα)
  have h1 := (hω na hna).1
  have h2 := (hω nb hnb).2
  exact ⟨ciSup_diff_mem h1 h2 hFa hFb, ciInf_diff_mem h1 h2 hFa hFb, supNorm_mem h1 h2 hFa hFb⟩

/-- **Table 1, `A ≼ B`.** Rejecting when some `d^l > 0`, or approximately accepting when
`sup d^u < τ`, draws a wrong conclusion at some `(n_a, n_b)` (a rejection under `F_a ≥ F_b`, or
an acceptance while `F_b(x) − F_a(x) ≥ τ` somewhere) with probability at most `α`. -/
theorem measure_seqError_LE_le (ha : TimeUniform μ Ga Fa eps αmax)
    (hb : TimeUniform μ Gb Fb eps αmax)
    (hFa : UnitValued Fa) (hFb : UnitValued Fb) (hα0 : 0 < α) (hα : α < 2 * αmax) (τ : ℝ) :
    μ {ω | ∃ na nb, 1 ≤ na ∧ 1 ≤ nb ∧
      (((∀ x, Fb x ≤ Fa x) ∧ rejLE Ga Gb eps α na nb ω) ∨
        ((⨆ x, diffU (Ga na ω) (Gb nb ω) (eps na (α / 2)) (eps nb (α / 2)) x) < τ ∧
          ∃ x, τ ≤ Fb x - Fa x))} ≤ ENNReal.ofReal α := by
  refine le_trans (measure_mono ?_) (allWithin_fail_le ha hb hα0 hα)
  rintro ω ⟨na, nb, hna, hnb, ⟨hnull, x, hx⟩ | ⟨hacc, x, hx⟩⟩ hω
  · exact absurd hx
      (not_lt.2 (diffL_nonpos_of_null (hω na hna).1 (hω nb hnb).2 hFa hFb hnull x))
  · exact absurd hx (not_le.2 (lt_of_accept (hω na hna).1 (hω nb hnb).2 hFa hFb hacc x))

/-- **Table 1, `A ≽ B`.** Rejecting when some `d^u < 0`, or approximately accepting when
`inf d^l > −τ`, draws a wrong conclusion at some `(n_a, n_b)` with probability at most `α`. -/
theorem measure_seqError_GE_le (ha : TimeUniform μ Ga Fa eps αmax)
    (hb : TimeUniform μ Gb Fb eps αmax)
    (hFa : UnitValued Fa) (hFb : UnitValued Fb) (hα0 : 0 < α) (hα : α < 2 * αmax) (τ : ℝ) :
    μ {ω | ∃ na nb, 1 ≤ na ∧ 1 ≤ nb ∧
      (((∀ x, Fa x ≤ Fb x) ∧
          ∃ x, diffU (Ga na ω) (Gb nb ω) (eps na (α / 2)) (eps nb (α / 2)) x < 0) ∨
        (-τ < (⨅ x, diffL (Ga na ω) (Gb nb ω) (eps na (α / 2)) (eps nb (α / 2)) x) ∧
          ∃ x, Fb x - Fa x ≤ -τ))} ≤ ENNReal.ofReal α := by
  refine le_trans (measure_mono ?_) (allWithin_fail_le ha hb hα0 hα)
  rintro ω ⟨na, nb, hna, hnb, ⟨hnull, x, hx⟩ | ⟨hacc, x, hx⟩⟩ hω
  · exact absurd hx
      (not_lt.2 (diffU_nonneg_of_null (hω na hna).1 (hω nb hnb).2 hFa hFb hnull x))
  · exact absurd hx (not_le.2 (neg_lt_of_accept (hω na hna).1 (hω nb hnb).2 hFa hFb hacc x))

/-- **Table 1, `A =ᵈ B`, corrected `l`.** Rejecting when `l > 0` (some `d^l > 0` or some
`d^u < 0`), or approximately accepting when `u < τ`, draws a wrong conclusion at some
`(n_a, n_b)` with probability at most `α`. With the printed `l` the rejection rule fails
(`normLowPrinted_const_rejects`). -/
theorem measure_seqError_EQ_le [Nonempty X] (ha : TimeUniform μ Ga Fa eps αmax)
    (hb : TimeUniform μ Gb Fb eps αmax) (hFa : UnitValued Fa) (hFb : UnitValued Fb)
    (hα0 : 0 < α) (hα : α < 2 * αmax) (τ : ℝ) :
    μ {ω | ∃ na nb, 1 ≤ na ∧ 1 ≤ nb ∧
      (((∀ x, Fa x = Fb x) ∧ 0 < normLow (Ga na ω) (Gb nb ω) (eps na (α / 2)) (eps nb (α / 2))) ∨
        (normUp (Ga na ω) (Gb nb ω) (eps na (α / 2)) (eps nb (α / 2)) < τ ∧
          ∃ x, τ ≤ |Fb x - Fa x|))} ≤ ENNReal.ofReal α := by
  refine le_trans (measure_mono ?_) (allWithin_fail_le ha hb hα0 hα)
  rintro ω ⟨na, nb, hna, hnb, ⟨hnull, hl⟩ | ⟨hacc, x, hx⟩⟩ hω
  · have h1 := (hω na hna).1
    have h2 := (hω nb hnb).2
    have hsup := normLow_le_supNorm h1 h2 hFa hFb
    have h0 : supNorm (fun x => Fb x - Fa x) = 0 := by
      have : (fun x => Fb x - Fa x) = fun _ => (0 : ℝ) := by
        funext x
        rw [hnull x, sub_self]
      rw [this]
      simp [supNorm]
    linarith
  · exact absurd hx (not_le.2 (abs_lt_of_accept (hω na hna).1 (hω nb hnb).2 hFa hFb hacc x))

/-- **§3.3.3, maximum sample size.** Once the band on `d` is narrower than `τ`,
`2(ε_{n_a}(α/2) + ε_{n_b}(α/2)) < τ`, the test of `A =ᵈ B` has stopped: it rejects or `u < τ`.
At `r = τ/2` (diameter `τ`) the argument leaves the boundary case `u = τ`, which the strict rule
`u < τ` does not accept. -/
theorem stops_of_band_lt [Nonempty X] {Ga' Gb' : X → ℝ} {εa εb τ : ℝ} (hw : 2 * (εa + εb) < τ) :
    (∃ x, 0 < diffL Ga' Gb' εa εb x ∨ diffU Ga' Gb' εa εb x < 0) ∨ normUp Ga' Gb' εa εb < τ :=
  stops_of_width_two (fun x => diffU_sub_diffL_le Ga' Gb' εa εb x) hw

end TwoArms

end LindonSandenShirikian
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonSandenShirikian

@[deprecated (since := "2026-12-13")] alias eq20_valid := measure_pSeq_le
@[deprecated (since := "2026-12-13")] alias eq21_valid := measure_runMin_le
@[deprecated (since := "2026-12-13")] alias table1_LE := measure_seqError_LE_le
@[deprecated (since := "2026-12-13")] alias table1_GE := measure_seqError_GE_le
@[deprecated (since := "2026-12-13")] alias table1_EQ := measure_seqError_EQ_le
@[deprecated (since := "2026-12-13")] alias table1_stops := stops_of_band_lt

end ExperimentLib.LindonSandenShirikian
