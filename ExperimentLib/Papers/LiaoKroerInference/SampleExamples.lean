module

public import ExperimentLib.Economics.Market.SampleRate
public import ExperimentLib.Papers.LiaoKroerInference.Concentration
public import ExperimentLib.Papers.LiaoKroerInference.NashWelfareBias
public import ExperimentLib.Papers.LiaoKroerInference.OneBuyer

/-!
# Liao and Kroer (2024): sampled markets with one buyer

Three counterexamples to finite-sample statements as printed, and one market in which the corrected
theorems apply.

## Main definitions

* `fairCoin`: the uniform probability measure on two items.

## Main results

* `multiplier_concentration_counterexample`: Corollaries 1 and 2 fail as printed.
* `nashWelfare_normalization_counterexample`: Theorem 2 fails without the normalization.
* `revenueRate_counterexample`: the printed bound of Theorem 9 is not uniform over markets.
* `concentration_witness`, `rate_witness`, `bias_witness`: the hypotheses can hold.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522).
-/

open Finset MeasureTheory ProbabilityTheory

@[expose] public section

namespace ExperimentLib.LiaoKroerInference

open Economics

/-- [Two items with probability one half each](goal). -/
noncomputable def fairCoin : Measure Bool := ENNReal.ofReal (1 / 2) • Measure.count

theorem integral_fairCoin (f : Bool → ℝ) : ∫ x, f x ∂fairCoin = (f true + f false) / 2 := by
  rw [fairCoin, integral_smul_count (by norm_num), Fintype.sum_bool]; ring

instance : IsFiniteMeasure fairCoin := Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem fairCoin_real (A : Set Bool) : fairCoin.real A = 1 / 2 * Measure.count.real A := by
  rw [fairCoin, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by norm_num)]

instance : IsProbabilityMeasure fairCoin where
  measure_univ := by
    have h := integral_fairCoin fun _ => 1
    rw [integral_const, smul_eq_mul, mul_one] at h
    rw [← ENNReal.toReal_eq_one_iff]
    exact h.trans (by norm_num)

/-- An event that excludes `false` has [probability at most one half](goal). -/
theorem fairCoin_real_le {A : Set Bool} (h : false ∉ A) : fairCoin.real A ≤ 1 / 2 := by
  have h1 : A ⊆ {true} := fun x hx => by
    cases x
    · exact absurd hx h
    · rfl
  calc _ ≤ fairCoin.real {true} := measureReal_mono h1
    _ = _ := by rw [fairCoin_real]; simp [Measure.real]

/-- One draw from `μ` is an independent sample of size one. -/
theorem isIIDSample_one {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsProbabilityMeasure μ] :
    IsIIDSample μ μ fun (_ : Fin 1) (x : Θ) => x :=
  ⟨fun _ => measurable_id, .of_subsingleton, fun _ => Measure.map_id⟩

/-- The multiplier of a single buyer in a Fisher market is [the budget over the mean value](goal).
-/
theorem oneBuyer_mul_mean {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]
    {w : Θ → ℝ} {V : ℝ} {b β : Unit → ℝ} {x : Unit → Θ → ℝ}
    (hv : IsBoundedValuation (fun _ : Unit => w) V) (h : IsLimitLFM μ (fun _ => w) b β x) :
    β () * ∫ ξ, w ξ ∂μ = b () := by
  have := h.meanTopBid_eq hv
  rwa [oneBuyer_meanTopBid, Fintype.sum_unique] at this

/-- The values of the counterexample to Corollaries 1 and 2: `10⁻⁴` or `2 - 10⁻⁴`. -/
noncomputable def rareValue (x : Bool) : ℝ := if x then 2 - 1 / 10 ^ 4 else 1 / 10 ^ 4

/-- **Corollaries 1 and 2 fail as printed, for every hidden constant `K`.** One buyer with budget
`1` values an item at `10⁻⁴` or `2 - 10⁻⁴` with probability one half each. With `t = 1`, `δ = 0`, `ε
= 1000`, and `α = 1/10`, [the market is normalized with equilibrium multiplier `1`](goal:1), and
[the printed sample-size condition holds for every `K ≥ 0`](goal:2), as its bracket is negative.
But [`H(β^γ) ≤ H(β*) + ε`](goal:3) and [`‖β^γ - β*‖₂ ≤ √(8 ε / b)`](goal:4) each hold with
probability at most `1/2`, below the claimed `1 - 2 α = 4/5`. -/
theorem multiplier_concentration_counterexample :
    (IsNormalized fairCoin (fun _ : Unit => rareValue) (fun _ => 1) ∧
      IsBoundedValuation (fun _ : Unit => rareValue) 2 ∧
      IsLimitLFM fairCoin (fun _ : Unit => rareValue) (fun _ => 1) (fun _ => 1) fun _ _ => 1) ∧
    (∀ K : ℝ, 0 ≤ K → K * 2 ^ 2 * min (1 / (1 * 1000)) (1 / 1000 ^ 2) *
      (1 * Real.log (16 * (2 * 1 + 2) / (1000 - 0)) + Real.log (1 / (1 / 10))) ≤ (1 : ℕ)) ∧
    fairCoin.real {ω | ∃ β x, IsLimitLFM (sampleSupply 1) (sampleValue (fun _ : Unit => rareValue)
        fun _ => ω) (fun _ => 1) β x ∧ dualObjective fairCoin (fun _ : Unit => rareValue)
          (fun _ => 1) β ≤ dualObjective fairCoin (fun _ : Unit => rareValue) (fun _ => 1)
            (fun _ => 1) + 1000} ≤ 1 / 2 ∧
    fairCoin.real {ω | ∃ β x, IsLimitLFM (sampleSupply 1) (sampleValue (fun _ : Unit => rareValue)
        fun _ => ω) (fun _ => 1) β x ∧
          √(∑ i, (β i - 1) ^ 2) ≤ √(8 * 1000 / 1)} ≤ 1 / 2 := by
  have hm : ∫ x, rareValue x ∂fairCoin = 1 := by
    rw [integral_fairCoin]; norm_num [rareValue]
  have hv : IsBoundedValuation (fun _ : Unit => rareValue) 2 :=
    ⟨fun _ => .of_discrete, fun _ x => by cases x <;> norm_num [rareValue],
      fun _ x => by cases x <;> norm_num [rareValue]⟩
  -- in the bad state the multiplier is `10⁴`
  have hβ : ∀ β x, IsLimitLFM (sampleSupply 1) (sampleValue (fun _ : Unit => rareValue)
      fun _ => false) (fun _ => 1) β x → β () = 10 ^ 4 := fun β x h => by
    have := oneBuyer_mul_mean (w := fun _ => rareValue false) (hv.sample fun _ => false) h
    rw [integral_sampleSupply] at this
    norm_num [rareValue] at this
    linarith
  refine ⟨⟨⟨fun _ => one_pos, by simp, fun _ => hm⟩, hv, ?_⟩, fun K hK => ?_, ?_, ?_⟩
  · have := oneBuyer_isLimitLFM (μ := fairCoin) (w := rareValue) (B := 1) (by rw [hm]; norm_num)
      one_pos
    simpa only [hm, div_one] using this
  · have h1 : 1 * Real.log (16 * (2 * 1 + 2) / (1000 - 0)) + Real.log (1 / (1 / 10)) ≤ 0 := by
      rw [one_mul, ← Real.log_mul (by norm_num) (by norm_num)]
      exact Real.log_nonpos (by norm_num) (by norm_num)
    refine (mul_nonpos_of_nonneg_of_nonpos (by positivity) h1).trans (by norm_num)
  · refine fairCoin_real_le ?_
    rintro ⟨β, x, h, hle⟩
    rw [oneBuyer_dualObjective, oneBuyer_dualObjective, hm, hβ β x h, Real.log_one] at hle
    have h1 : Real.log (10 ^ 4) ≤ 4 * 9 := by
      rw [Real.log_pow]
      have := Real.log_le_sub_one_of_pos (x := 10) (by norm_num)
      push_cast
      linarith
    norm_num at hle h1
    linarith
  · refine fairCoin_real_le ?_
    rintro ⟨β, x, h, hle⟩
    rw [Real.sqrt_le_sqrt_iff (by norm_num), Fintype.sum_unique] at hle
    change (β () - 1) ^ 2 ≤ _ at hle
    rw [hβ β x h] at hle
    norm_num at hle

/-- **Theorem 2 fails without the normalization, for every hidden constant `K`.** One buyer with
budget `1` values an item at `c` or `2 c` with probability one half each, so `v̄ = 2 c`. With `t =
1` and `η = 1/2`, for small `c` [the sample-size condition holds](goal), but in every sample the
error of log Nash welfare exceeds the printed bound: scaling the values changes the bound and not
the error. -/
theorem nashWelfare_normalization_counterexample {K : ℝ} (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 < c ∧
      IsBoundedValuation (fun (_ : Unit) (x : Bool) => if x then 2 * c else c) (2 * c) ∧
      2 * (2 * c) ^ 2 * Real.log (4 * 1 / (1 / 2)) ≤ (1 : ℕ) ∧
      ∀ β x β' x' ω, IsLimitLFM fairCoin (fun (_ : Unit) (x : Bool) => if x then 2 * c else c)
          (fun _ => 1) β x →
        IsLimitLFM (sampleSupply 1) (sampleValue (fun (_ : Unit) (x : Bool) =>
          if x then 2 * c else c) fun _ => ω) (fun _ => 1) β' x' →
        K * (2 * c * (√(1 * Real.log ((1 + 2 * c) * 1)) + √(Real.log (1 / (1 / 2)))) / √1) <
          |logNashWelfare (fun _ => 1) (meanUtility (sampleSupply 1) (sampleValue
            (fun (_ : Unit) (x : Bool) => if x then 2 * c else c) fun _ => ω) x') -
              logNashWelfare (fun _ => 1) (meanUtility fairCoin
                (fun (_ : Unit) (x : Bool) => if x then 2 * c else c) x)| := by
  set c : ℝ := 1 / (100 * (1 + K)) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 / 100 := by
    rw [hc]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hKc : K * c ≤ 1 / 100 := by
    rw [hc, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hv : IsBoundedValuation (fun (_ : Unit) (x : Bool) => if x then 2 * c else c) (2 * c) :=
    ⟨fun _ => .of_discrete, fun _ x => by cases x <;> simp [hc0.le],
      fun _ x => by cases x; exacts [by simp; linarith, le_rfl]⟩
  refine ⟨c, hc0, hv, ?_, fun β x β' x' ω h h' => ?_⟩
  · have h1 : Real.log (4 * 1 / (1 / 2)) ≤ 7 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h2 : c ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hc0.le hc1 2
    have h3 : 0 ≤ Real.log (4 * 1 / (1 / 2) : ℝ) := Real.log_nonneg (by norm_num)
    calc _ ≤ 2 * (2 * c) ^ 2 * 7 := by gcongr
      _ ≤ _ := by push_cast; linarith
  -- the printed bound is at most `4 K c`
  have hbound : K * (2 * c * (√(1 * Real.log ((1 + 2 * c) * 1)) + √(Real.log (1 / (1 / 2)))) /
      √1) ≤ 1 / 25 := by
    have a1 : √(1 * Real.log ((1 + 2 * c) * 1)) ≤ 1 := by
      rw [one_mul, mul_one]
      refine Real.sqrt_le_one.mpr ?_
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have a2 : √(Real.log (1 / (1 / 2))) ≤ 1 := by
      refine Real.sqrt_le_one.mpr ?_
      exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    rw [Real.sqrt_one, div_one]
    calc _ ≤ K * (2 * c * (1 + 1)) := by gcongr
      _ = 4 * (K * c) := by ring
      _ ≤ _ := by linarith
  -- utilities are the average values
  have hm : ∫ x, (if x then 2 * c else c) ∂fairCoin = 3 / 2 * c := by
    rw [integral_fairCoin]; simp; ring
  have e1 : meanUtility fairCoin (fun (_ : Unit) (x : Bool) => if x then 2 * c else c) x () =
      3 / 2 * c := by
    have h1 := oneBuyer_mul_mean hv h
    rw [hm] at h1
    rw [h.utility_eq_div, div_eq_iff (h.beta_pos ()).ne', mul_comm, h1]
  have e2 : meanUtility (sampleSupply 1) (sampleValue (fun (_ : Unit) (x : Bool) =>
      if x then 2 * c else c) fun _ => ω) x' () = if ω then 2 * c else c := by
    have h1 := oneBuyer_mul_mean (w := fun _ => if ω then 2 * c else c) (hv.sample fun _ => ω) h'
    simp only [integral_sampleSupply, sum_const, card_univ, Fintype.card_fin, one_smul,
      Nat.cast_one, inv_one, one_mul] at h1
    rw [h'.utility_eq_div, div_eq_iff (h'.beta_pos ()).ne', mul_comm, h1]
  refine hbound.trans_lt ?_
  simp only [logNashWelfare, Fintype.sum_unique, one_mul]
  change _ < |Real.log (meanUtility _ _ x' ()) - Real.log (meanUtility _ _ x ())|
  rw [e1, e2]
  cases ω
  · have h1 : Real.log c - Real.log (3 / 2 * c) = -Real.log (3 / 2) := by
      rw [Real.log_mul (by norm_num) hc0.ne']; ring
    have h2 := Real.one_sub_inv_le_log_of_pos (x := 3 / 2) (by norm_num)
    simp only [Bool.false_eq_true, ite_false]
    rw [h1, abs_neg]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    norm_num at h2 ⊢
    linarith
  · have h1 : Real.log (2 * c) - Real.log (3 / 2 * c) = Real.log (4 / 3) := by
      rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp; norm_num
    have h2 := Real.one_sub_inv_le_log_of_pos (x := 4 / 3) (by norm_num)
    simp only [ite_true]
    rw [h1]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    norm_num at h2 ⊢
    linarith

/-- The value that is `1` on one item and `0` on the other. -/
def coinValue (x : Bool) : ℝ := if x then 1 else 0

/-- **The revenue bound of Theorem 9 is not uniform over markets.** One buyer values the items at
`0` or `1` with equal probability, so `v̄ = 1` and `ν̄ = 1/2`. For [every odd `t`](hyp:ht) and
[every constant `C`](hyp:C), which may include any logarithmic factor in `t`, [some budget `B ≥ 1`
makes the revenue error exceed `C v̄ √n (v̄ + 2 ν̄ n + 1) / (B √t)` in every sample](goal). The
proof in the paper uses `∑ i, b i = 1`, which Section 4 does not state. -/
theorem revenueRate_counterexample {t : ℕ} [NeZero t] (ht : Odd t) (C : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧
      IsLimitFPPE fairCoin (fun _ : Unit => coinValue) (fun _ => B) 1 (fun _ _ => 1) ∧
      ∀ s : Fin t → Bool,
        IsLimitFPPE (sampleSupply t) (sampleValue (fun _ : Unit => coinValue) s) (fun _ => B) 1
          (fun _ _ => 1) ∧
        C * (1 * √1 * (1 + 2 * (1 / 2) * 1 + 1) / (B * √t)) <
          |meanTopBid (sampleSupply t) (sampleValue (fun _ : Unit => coinValue) s) 1 -
            meanTopBid fairCoin (fun _ : Unit => coinValue) 1| := by
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (NeZero.pos t)
  have hst : 0 < √(t : ℝ) := Real.sqrt_pos.mpr ht0
  have hm : ∫ x, coinValue x ∂fairCoin = 1 / 2 := by
    rw [integral_fairCoin]; norm_num [coinValue]
  set B : ℝ := 1 + |C| * 6 * t / √t with hB
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨B, hB1, oneBuyer_isLimitFPPE (by rw [hm]; linarith), fun s => ?_⟩
  have hs : ∀ τ, coinValue (s τ) ≤ 1 := fun τ => by unfold coinValue; split <;> norm_num
  have hle : (t : ℝ)⁻¹ * ∑ τ, coinValue (s τ) ≤ 1 := by
    rw [inv_mul_le_iff₀ ht0, mul_one]
    exact (sum_le_sum fun τ _ => hs τ).trans_eq (by simp)
  refine ⟨oneBuyer_isLimitFPPE (w := fun τ => coinValue (s τ)) (by
    rw [integral_sampleSupply]; linarith), ?_⟩
  have e1 : meanTopBid (sampleSupply t) (sampleValue (fun _ : Unit => coinValue) s) 1 =
      (t : ℝ)⁻¹ * ∑ τ, coinValue (s τ) := by
    refine (oneBuyer_meanTopBid (w := fun τ => coinValue (s τ)) 1).trans ?_
    rw [integral_sampleSupply, Pi.one_apply, one_mul]
  rw [e1, oneBuyer_meanTopBid, hm, Pi.one_apply, one_mul (1 / 2 : ℝ)]
  -- the sum is an integer and `t` is odd
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∑ τ, coinValue (s τ) = k :=
    ⟨∑ τ, if s τ then 1 else 0, by push_cast; rfl⟩
  have h1 : (1 : ℝ) ≤ |2 * (k : ℝ) - t| := by
    obtain ⟨m, hm⟩ := ht
    have : (1 : ℤ) ≤ |2 * (k : ℤ) - t| := Int.one_le_abs (by omega)
    exact_mod_cast this
  have h2 : 1 / (2 * (t : ℝ)) ≤ |(t : ℝ)⁻¹ * ∑ τ, coinValue (s τ) - 1 / 2| := by
    rw [hk, show (t : ℝ)⁻¹ * k - 1 / 2 = (2 * k - t) / (2 * t) by field_simp, abs_div,
      abs_of_pos (by positivity : 0 < 2 * (t : ℝ))]
    gcongr
  refine lt_of_lt_of_le ?_ h2
  have h3 : C * 6 * t / √t < B := by
    have : C * 6 * t / √t ≤ |C| * 6 * t / √t := by gcongr; exact le_abs_self C
    linarith
  have h4 : C * 6 * t < B * √t := (div_lt_iff₀ hst).mp h3
  rw [Real.sqrt_one, show C * (1 * 1 * (1 + 2 * (1 / 2) * 1 + 1) / (B * √t)) = 3 * C / (B * √t) by
    ring, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-! ### A market where the corrected theorems apply -/

theorem unit_isNormalized :
    IsNormalized (Measure.dirac ()) (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) fun _ => 1 :=
  ⟨fun _ => one_pos, by simp, fun _ => by simp⟩

theorem unit_isLimitLFM : IsLimitLFM (Measure.dirac ()) (fun (_ : Unit) (_ : Unit) => (1 : ℝ))
    (fun _ => 1) (fun _ => 1) fun _ _ => 1 := by
  simpa using oneBuyer_isLimitLFM (μ := Measure.dirac ()) (w := fun _ : Unit => 1) (B := 1)
    (by simp) one_pos

private theorem log_le_five {y : ℝ} (hy : 0 < y) (h : y ≤ 100) : Real.log y ≤ 5 := by
  rw [Real.log_le_iff_le_exp hy]
  have h1 : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
  rw [← Real.exp_natCast_mul] at h1
  norm_num at h1 ⊢
  linarith

/-- **Theorems 2 and 3 and Corollaries 1 and 2 apply** to one buyer with value and budget `1` and
`t = 3000` items, with `η = 1/2`, `δ = 0`, `ε = 1`, and `α = 1/4`: [their sample-size conditions
hold, so their events have the stated probabilities](goal). -/
theorem concentration_witness :
    let v : Unit → Unit → ℝ := fun _ _ => 1
    let P : Measure (Fin 3000 → Unit) := Measure.pi fun _ => Measure.dirac ()
    let H := dualObjective (Measure.dirac ()) v fun _ => 1
    1 - 1 / 2 ≤ P.real {s | (∃ β x, IsLimitLFM (sampleSupply 3000) (sampleValue v s) (fun _ => 1)
        β x) ∧ ∀ β x, IsLimitLFM (sampleSupply 3000) (sampleValue v s) (fun _ => 1) β x →
          |logNashWelfare (fun _ => 1) (meanUtility (sampleSupply 3000) (sampleValue v s) x) -
            logNashWelfare (fun _ => 1) (meanUtility (Measure.dirac ()) v fun _ _ => 1)| ≤
          8 * (1 * (√(Fintype.card Unit * Real.log ((Fintype.card Unit + 1) * (3000 : ℕ))) +
            √(Real.log (1 / (1 / 2)))) / √(3000 : ℕ))} ∧
      1 - 1 / 4 ≤ P.real {s | lfmBox (fun _ => 1) ∩ Optimization.approxMin
          (sampleDual v (fun _ => 1) s) (posOrthant Unit) 0 ⊆
        lfmBox (fun _ => 1) ∩ Optimization.approxMin H (posOrthant Unit) 1} ∧
      1 - 2 * (1 / 4) ≤ P.real {s | (∃ β x, IsLimitLFM (sampleSupply 3000) (sampleValue v s)
        (fun _ => 1) β x) ∧ ∀ β x, IsLimitLFM (sampleSupply 3000) (sampleValue v s) (fun _ => 1)
          β x → H β ≤ H (fun _ => 1) + 1 ∧ √(∑ i, (β i - 1) ^ 2) ≤ √(8 * 1 / 1) ∧
          √(∑ i, (meanUtility (sampleSupply 3000) (sampleValue v s) x i -
            meanUtility (Measure.dirac ()) v (fun _ _ => 1) i) ^ 2) ≤ 4 / 1 * √(8 * 1 / 1)} := by
  intro v P H
  have h3 : Real.log (16 * (2 * 1 + 1) / 1) + Real.log (1 / (1 / 4)) ≤ 512⁻¹ * 3000 := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
      show (16 * (2 * 1 + 1) / 1 * (1 / (1 / 4)) : ℝ) = 48 * 4 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    have a1 : Real.log 48 ≤ 4.2 := by
      have : Real.log 48 ≤ Real.log (2 ^ 6) := Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at this
      push_cast at this
      linarith [Real.log_two_lt_d9]
    have a2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have : IsProbabilityMeasure (Measure.dirac () : Measure Unit) := inferInstance
  refine ⟨nashWelfare_concentration_printed (v := v) (μ := Measure.dirac ()) isIIDSample_pi
      unit_isNormalized unitValue_bounded unit_isLimitLFM (by norm_num) (by norm_num) ?_,
    approxMin_containment (c := 1) (v := v) (μ := Measure.dirac ()) isIIDSample_pi
      unit_isNormalized unitValue_bounded unit_isLimitLFM one_pos (fun _ => le_rfl) one_pos le_rfl
      (by norm_num) (by norm_num) (by norm_num) ?_,
    multiplier_concentration (c := 1) (v := v) (μ := Measure.dirac ()) isIIDSample_pi
      unit_isNormalized unitValue_bounded unit_isLimitLFM one_pos (fun _ => le_rfl) one_pos
      (by norm_num) (by norm_num) ?_ ?_⟩
  · have := log_le_five (y := 8) (by norm_num) (by norm_num)
    norm_num
    linarith
  · norm_num at h3 ⊢
    linarith
  · norm_num at h3 ⊢
    linarith
  · have := log_le_five (y := 8) (by norm_num) (by norm_num)
    norm_num
    linarith

/-- **Theorem 9 applies** to one buyer with budget `1` who values the items at `0` or `1` with equal
probability, for every sample size, with `β^γ = β = 1`: [the mean squared errors obey the
bounds](goal). -/
theorem rate_witness (t : ℕ) [NeZero t] :
    let v : Unit → Bool → ℝ := fun _ => coinValue
    let P : Measure (Fin t → Bool) := Measure.pi fun _ => fairCoin
    ∫⁻ _s, ENNReal.ofReal (∑ i : Unit, ((1 : Unit → ℝ) i - (1 : Unit → ℝ) i) ^ 2) ∂P ≤
        ENNReal.ofReal (1 ^ 2 / (1 ^ 2 * t)) ∧
      ∫⁻ s, ENNReal.ofReal ((meanTopBid (sampleSupply t) (sampleValue v s) 1 -
        meanTopBid fairCoin v 1) ^ 2) ∂P ≤
          ENNReal.ofReal (2 * 1 ^ 2 * (1 ^ 2 / 1 ^ 2 + 1) / t) := by
  intro v P
  have hv : IsBoundedValuation v 1 :=
    ⟨fun _ => .of_discrete, fun _ x => by cases x <;> norm_num [v, coinValue],
      fun _ x => by cases x <;> norm_num [v, coinValue]⟩
  have h : IsLimitFPPE fairCoin v (fun _ => 1) 1 fun _ _ => 1 :=
    oneBuyer_isLimitFPPE (by rw [integral_fairCoin]; norm_num [coinValue])
  have h' : ∀ s : Fin t → Bool, IsLimitFPPE (sampleSupply t) (sampleValue v s) (fun _ => 1) 1
      fun _ _ => 1 := fun s => oneBuyer_isLimitFPPE (w := fun τ => coinValue (s τ)) <| by
    refine (integral_mono (.of_finite) (integrable_const 1) fun τ => hv.le () (s τ)).trans_eq ?_
    simp
  exact ⟨h.lintegral_sum_sq_sub_le isIIDSample_pi hv one_pos (fun _ => le_rfl)
      (.of_forall fun s => ⟨_, h' s⟩),
    h.lintegral_revenue_sub_sq_le isIIDSample_pi hv one_pos (fun _ => le_rfl)
      (β' := fun _ => 1) (.of_forall fun s => ⟨_, h' s⟩)⟩

/-- **Section 3.3 applies** to one buyer with value and budget `1`, whose log Nash welfare is `0` in
every sample: [the bias is nonpositive and the mean is monotone](goal). -/
theorem bias_witness (t : ℕ) [NeZero t] :
    let v : Unit → Unit → ℝ := fun _ _ => 1
    ∫ _s : Fin t → Unit, (0 : ℝ) ∂(Measure.pi fun _ => Measure.dirac ()) ≤
        logNashWelfare (fun _ => 1) (meanUtility (Measure.dirac ()) v fun _ _ => 1) ∧
      ∫ _s : Fin t → Unit, (0 : ℝ) ∂(Measure.pi fun _ => Measure.dirac ()) ≤
        ∫ _s : Fin (t + 1) → Unit, (0 : ℝ) ∂(Measure.pi fun _ => Measure.dirac ()) := by
  intro v
  have h : ∀ (k : ℕ) [NeZero k] (s : Fin k → Unit),
      IsSampleNashWelfare v (fun _ => 1) s 0 := fun k _ s => by
    have h1 : ∫ _τ : Fin k, (1 : ℝ) ∂(sampleSupply k) = 1 := by simp
    have h2 := oneBuyer_isLimitLFM (μ := sampleSupply k) (w := fun _ => 1) (B := 1)
      (by rw [h1]; exact one_pos) one_pos
    refine ⟨_, _, h2, ?_⟩
    simp [logNashWelfare, meanUtility, sampleValue, v]
  exact ⟨integral_sampleNashWelfare_le unitValue_bounded (fun _ => one_pos) unit_isLimitLFM
      (.of_forall fun s => h t s) (integrable_const _),
    integral_sampleNashWelfare_mono (v := v) unitValue_bounded (fun _ => one_pos)
      (.of_forall fun s => h t s) (.of_forall fun s => h (t + 1) s) (integrable_const _)
      (integrable_const _)⟩

end ExperimentLib.LiaoKroerInference
