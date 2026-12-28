module

public import ExperimentLib.Papers.Heymann.Counterexample
public import ExperimentLib.Papers.Heymann.Stability

/-!
# Heymann (2025): the printed bound fails under two-sided smoothness

The proof of the main theorem counts the additive error `ε` of the smoothness assumption once, but
it enters once for every campaign that is active in one simulation and not in the other. In the
market here, `K` campaigns stop at the same time in the sequential simulation and never stop in
Algorithm 2. Each of them moves one more campaign by up to `ε = 1 / K`, and the errors add up.

## Main results

* `manyRule_smoothTwo`: smoothness in both directions with `γ = 1 / (K + 2)` and `ε = 1 / K`.
* `many_spend_final`, `many_parRun_final`: the last campaign spends 1/2 and 0.
* `two_sided_bound_fails`: no bound `L (C / N + t + γ ε + ε)` with a fixed `L` holds.
* `two_sided_counterexample`: the bounds of Theorem 5.2 and Corollary 5.3 fail.

## References

* [heymann2025counterfactual]
-/

@[expose] public section

namespace ExperimentLib.Heymann

open Finset Filter Topology

variable {K : ℕ}

/-- [The campaigns: `none` is the affected one, `some none` the first to stop, and
`some (some j)` for `j < K` the ones that Algorithm 2 leaves just short of their budgets](goal). -/
abbrev Many (K : ℕ) : Type := Option (Option (Fin K))

/-- [The number of the `K` middle campaigns that are not active](goal). -/
def numStopped (A : Finset (Many K)) : ℕ := #{j : Fin K | some (some j) ∉ A}

/-- [The spend rule, the same for every event](goal). The first campaign spends `1 / N`. The middle
ones spend `1 / ((K + 2) N)` each while the first is active. The affected campaign spends
`1 / (K N)` for each middle campaign that is not active. -/
noncomputable def manyRule (K N : ℕ) (_ : Unit) (A : Finset (Many K)) : Many K → ℝ
  | none => if none ∈ A then numStopped A * (1 / K / N) else 0
  | some none => if some none ∈ A then 1 / N else 0
  | some (some j) => if some none ∈ A ∧ some (some j) ∈ A then 1 / (K + 2) * (1 / N) else 0

/-- [Budgets for `2 M` events](goal). -/
noncomputable def manyBudget (K M : ℕ) : Many K → ℝ
  | none => 2
  | some none => (M - 1 / 2) * (1 / (2 * M : ℕ))
  | some (some _) => (M - 1 / 4) * (1 / (K + 2) * (1 / (2 * M : ℕ)))

theorem blockSpend_unit {C : Type*} (f : Unit → Finset C → C → ℝ) (e : ℕ → Unit) (A : Finset C)
    (m n : ℕ) (c : C) : blockSpend f e A m n c = (n - m : ℕ) * f () A c := by
  have h : ∀ i, f (e i) A c = f () A c := fun _ => rfl
  simp [blockSpend, h]

theorem remMean_unit {C : Type*} (f : Unit → Finset C → C → ℝ) {N n : ℕ} (hn : n < N)
    (e : ℕ → Unit) (A : Finset C) (c : C) : remMean f e N A n c = f () A c := by
  have : ((N - n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hn).ne'
  rw [remMean, blockSpend_unit]; field_simp

theorem numStopped_le (A : Finset (Many K)) : numStopped A ≤ K :=
  (card_filter_le _ _).trans (by simp)

theorem numStopped_erase_middle (A : Finset (Many K)) (i : Fin K) :
    numStopped A ≤ numStopped (A.erase (some (some i))) ∧
      numStopped (A.erase (some (some i))) ≤ numStopped A + 1 := by
  constructor
  · refine card_le_card fun j hj => ?_
    simp only [mem_filter, mem_univ, true_and, mem_erase, not_and] at hj ⊢
    exact fun _ => hj
  · refine le_trans (card_le_card (t := insert i ({j : Fin K | some (some j) ∉ A} : Finset _))
      fun j hj => ?_) (card_insert_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_erase, not_and, mem_insert] at hj ⊢
    by_cases h : j = i
    · exact .inl h
    · exact .inr (hj (by simpa using h))

theorem manyRule_nonneg (K N : ℕ) (e : Unit) (A : Finset (Many K)) (c : Many K) :
    0 ≤ manyRule K N e A c := by
  rcases c with _ | _ | j <;> simp only [manyRule] <;> split_ifs <;> positivity

theorem manyRule_eq_zero (K N : ℕ) (e : Unit) (A : Finset (Many K)) (c : Many K) (hc : c ∉ A) :
    manyRule K N e A c = 0 := by
  rcases c with _ | _ | j <;> simp [manyRule, hc]

theorem manyRule_le (hK : 0 < K) (N : ℕ) (e : Unit) (A : Finset (Many K)) (c : Many K) :
    manyRule K N e A c ≤ 1 / N := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hN : (0 : ℝ) ≤ 1 / N := by positivity
  rcases c with _ | _ | j <;> simp only [manyRule] <;> split_ifs <;> try exact hN
  · have h : (numStopped A : ℝ) ≤ K := by exact_mod_cast numStopped_le A
    calc (numStopped A : ℝ) * (1 / K / N) ≤ K * (1 / K / N) := by gcongr
      _ = 1 / N := by field_simp
  · exact le_rfl
  · refine mul_le_of_le_one_left hN ?_
    rw [div_le_one (by positivity)]; linarith

/-- [Smoothness in both directions with `γ = 1 / (K + 2)` and `ε = 1 / K`](goal). -/
theorem manyRule_smoothTwo {N : ℕ} (hN : 0 < N) (e : ℕ → Unit) :
    SmoothTwo (manyRule K N) e N (1 / (K + 2)) (1 / K) := by
  intro c' c hne m n _ hn A
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : (0 : ℝ) ≤ 1 / K / N := by positivity
  have hg : (0 : ℝ) ≤ 1 / (K + 2) := by positivity
  have hnn := mul_nonneg hg (manyRule_nonneg K N () A c)
  have key : |manyRule K N () (A.erase c) c' - manyRule K N () A c'| ≤
      1 / (K + 2) * manyRule K N () A c + 1 / K / N := by
    have triv : manyRule K N () (A.erase c) c' = manyRule K N () A c' →
        |manyRule K N () (A.erase c) c' - manyRule K N () A c'| ≤
          1 / (K + 2) * manyRule K N () A c + 1 / K / N := fun h => by
      rw [h, sub_self, abs_zero]; positivity
    rcases c with _ | _ | i
    · rcases c' with _ | _ | j
      · exact absurd rfl hne
      · exact triv (by simp [manyRule])
      · exact triv (by simp [manyRule])
    · rcases c' with _ | _ | j
      · exact triv (by simp [manyRule, numStopped])
      · exact absurd rfl hne
      · simp only [manyRule, mem_erase, ne_eq, not_true_eq_false, false_and, ite_false, zero_sub,
          abs_neg]
        by_cases h1 : some none ∈ A
        · by_cases h2 : some (some j) ∈ A
          · simp only [h1, h2, and_self, ite_true]
            rw [abs_of_nonneg (by positivity)]; linarith
          · simp only [h1, h2, and_false, ite_false, ite_true, abs_zero]; positivity
        · simp only [h1, false_and, ite_false, abs_zero]; positivity
    · rcases c' with _ | _ | j
      · by_cases h1 : none ∈ A
        · obtain ⟨l, u⟩ := numStopped_erase_middle A i
          have l' : (numStopped A : ℝ) ≤ numStopped (A.erase (some (some i))) := by
            exact_mod_cast l
          have u' : (numStopped (A.erase (some (some i))) : ℝ) ≤ numStopped A + 1 := by
            exact_mod_cast u
          have e1 : manyRule K N () (A.erase (some (some i))) none - manyRule K N () A none =
              (numStopped (A.erase (some (some i))) - numStopped A) * (1 / K / N) := by
            simp only [manyRule, mem_erase, ne_eq, reduceCtorEq, not_false_eq_true, true_and, h1,
              ite_true]
            ring
          rw [e1, abs_of_nonneg (mul_nonneg (by linarith) h0)]
          have := mul_le_mul_of_nonneg_right (by linarith :
            (numStopped (A.erase (some (some i))) : ℝ) - numStopped A ≤ 1) h0
          linarith
        · exact triv (by simp [manyRule, h1])
      · exact triv (by simp [manyRule])
      · have : j ≠ i := fun h => hne (by rw [h])
        exact triv (by simp [manyRule, this])
  have hL : ((n - m : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.sub_le n m).trans hn
  have hL0 : (0 : ℝ) ≤ (n - m : ℕ) := Nat.cast_nonneg _
  rw [blockSpend_unit, blockSpend_unit, blockSpend_unit, ← mul_sub, abs_mul, abs_of_nonneg hL0]
  have h1 := mul_le_mul_of_nonneg_left key hL0
  have h2 : ((n - m : ℕ) : ℝ) * (1 / K / N) ≤ 1 / K := by
    calc _ ≤ (N : ℝ) * (1 / K / N) := by gcongr
      _ = 1 / K := by field_simp
  linarith

theorem manyBudget_pos (K : ℕ) {M : ℕ} (hM : 0 < M) (c : Many K) : 0 < manyBudget K M c := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN : (0 : ℝ) < 1 / (2 * M : ℕ) := by
    have : (0 : ℝ) < (2 * M : ℕ) := by exact_mod_cast (by omega : 0 < 2 * M)
    positivity
  rcases c with _ | _ | j <;> simp only [manyBudget]
  · exact two_pos
  · exact mul_pos (by linarith) hN
  · exact mul_pos (by linarith) (by positivity)

theorem numStopped_univ : numStopped (univ : Finset (Many K)) = 0 := by simp [numStopped]

/-- [Up to the middle event everybody is active](goal). -/
theorem many_spend_le {M : ℕ} (hM : 0 < M) (e : ℕ → Unit) {n : ℕ} (hn : n ≤ M) (c : Many K) :
    spend (manyRule K (2 * M)) (manyBudget K M) e n c =
      n * manyRule K (2 * M) () univ c := by
  have hN : (0 : ℝ) < 1 / (2 * M : ℕ) := by
    have : (0 : ℝ) < (2 * M : ℕ) := by exact_mod_cast (by omega : 0 < 2 * M)
    positivity
  induction n generalizing c with
  | zero => simp [spend]
  | succ n ih =>
    have hlt : (n : ℝ) + 1 ≤ M := by exact_mod_cast hn
    have hA : active (manyBudget K M) (spend (manyRule K (2 * M)) (manyBudget K M) e n) = univ := by
      ext c
      simp only [active, mem_filter, mem_univ, true_and, iff_true]
      rw [ih (by omega) c]
      rcases c with _ | _ | j
      · simp [manyRule, manyBudget, numStopped_univ]
      · simp only [manyRule, manyBudget, mem_univ, ite_true]
        exact mul_lt_mul_of_pos_right (by linarith) hN
      · simp only [manyRule, manyBudget, mem_univ, and_self, ite_true]
        exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
    simp only [spend, hA, ih (by omega) c]
    push_cast; ring

/-- After the middle event [only the affected campaign is active](goal). -/
theorem many_spend_ge {M : ℕ} (hK : 0 < K) (hM : 0 < M) (e : ℕ → Unit) {k : ℕ} (hk : k ≤ M)
    (c : Many K) :
    spend (manyRule K (2 * M)) (manyBudget K M) e (M + k) c =
      M * manyRule K (2 * M) () univ c + k * manyRule K (2 * M) () {none} c := by
  have hN' : (0 : ℝ) < (2 * M : ℕ) := by exact_mod_cast (by omega : 0 < 2 * M)
  have hN : (0 : ℝ) < 1 / (2 * M : ℕ) := by positivity
  induction k generalizing c with
  | zero => rw [add_zero, many_spend_le hM e le_rfl]; simp
  | succ k ih =>
    have hA : active (manyBudget K M)
        (spend (manyRule K (2 * M)) (manyBudget K M) e (M + k)) = {none} := by
      ext c
      simp only [active, mem_filter, mem_univ, true_and, mem_singleton]
      rw [ih (by omega) c]
      rcases c with _ | _ | j
      · refine iff_of_true ?_ rfl
        have h1 := manyRule_le hK (2 * M) () {none} none
        have h2 : (k : ℝ) * manyRule K (2 * M) () {none} none ≤ (2 * M : ℕ) * (1 / (2 * M : ℕ)) :=
          mul_le_mul (by exact_mod_cast (by omega : k ≤ 2 * M)) h1 (manyRule_nonneg ..) hN'.le
        rw [mul_one_div_cancel hN'.ne'] at h2
        have h3 : manyRule K (2 * M) () univ none = 0 := by simp [manyRule, numStopped_univ]
        rw [h3]; simp only [manyBudget]; linarith
      · refine iff_of_false (not_lt.mpr ?_) (by simp)
        have h3 : manyRule K (2 * M) () {none} (some none) = 0 :=
          manyRule_eq_zero _ _ _ _ _ (by simp)
        rw [h3]; simp only [manyRule, manyBudget, mem_univ, ite_true]
        have := mul_le_mul_of_nonneg_right (by linarith : (M : ℝ) - 1 / 2 ≤ M) hN.le
        linarith
      · refine iff_of_false (not_lt.mpr ?_) (by simp)
        have h3 : manyRule K (2 * M) () {none} (some (some j)) = 0 :=
          manyRule_eq_zero _ _ _ _ _ (by simp)
        rw [h3]; simp only [manyRule, manyBudget, mem_univ, and_self, ite_true]
        have := mul_le_mul_of_nonneg_right (by linarith : (M : ℝ) - 1 / 4 ≤ M)
          (by positivity : (0 : ℝ) ≤ 1 / (K + 2) * (1 / (2 * M : ℕ)))
        linarith
    rw [← add_assoc]
    simp only [spend, hA, ih (by omega) c]
    push_cast; ring

/-- In the sequential simulation [the affected campaign spends 1/2](goal). -/
theorem many_spend_final {M : ℕ} (hK : 0 < K) (hM : 0 < M) (e : ℕ → Unit) :
    spend (manyRule K (2 * M)) (manyBudget K M) e (2 * M) none = 1 / 2 := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : numStopped ({none} : Finset (Many K)) = K := by simp [numStopped]
  have := many_spend_ge hK hM e le_rfl none
  rw [← two_mul] at this
  rw [this]
  simp only [manyRule, numStopped_univ, h, mem_univ, mem_singleton, ite_true]
  push_cast; field_simp; ring

/-- In Algorithm 2 [the affected campaign spends nothing](goal). -/
theorem many_parRun_final {M : ℕ} (hM : 0 < M) (e : ℕ → Unit) {T : Many K → ℝ}
    (h : ParRun (manyRule K (2 * M)) (manyBudget K M) e (2 * M) 0 univ 0 T) : T none = 0 := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN' : (0 : ℝ) < (2 * M : ℕ) := by exact_mod_cast (by omega : 0 < 2 * M)
  have hN : (0 : ℝ) < 1 / (2 * M : ℕ) := by positivity
  have r0 : manyRule K (2 * M) () univ (some none) = 1 / (2 * M : ℕ) := by simp [manyRule]
  have rv : manyRule K (2 * M) () univ none = 0 := by simp [manyRule, numStopped_univ]
  have q0 : manyBudget K M (some none) / (1 / (2 * M : ℕ)) = M - 1 / 2 := by
    simp only [manyBudget]; exact mul_div_cancel_right₀ _ hN.ne'
  cases h with
  | done h => rcases h with h | h <;> [omega; exact absurd h (by simp)]
  | idle hn h =>
    have := h (some none) (mem_univ _)
    rw [remMean_unit _ hn, r0] at this
    exact absurd this hN.ne'
  | step hn c hc hF hmin hrun =>
    have hc0 : c = some none := by
      have h0 := hmin (some none) (mem_univ _) (by rw [remMean_unit _ hn, r0]; exact hN)
      rw [remMean_unit _ hn] at hF h0
      rw [remMean_unit _ hn, r0, Pi.zero_apply, sub_zero, Pi.zero_apply, sub_zero, q0] at h0
      rcases c with _ | _ | j
      · rw [rv] at hF; exact absurd hF (lt_irrefl _)
      · rfl
      · exfalso
        have hr : manyRule K (2 * M) () univ (some (some j)) = 1 / (K + 2) * (1 / (2 * M : ℕ)) := by
          simp [manyRule]
        rw [hr] at h0
        simp only [manyBudget] at h0
        rw [mul_div_cancel_right₀ _ (by positivity)] at h0
        linarith
    subst hc0
    have hfl : ⌊(manyBudget K M (some none) - (0 : Many K → ℝ) (some none)) /
        remMean (manyRule K (2 * M)) e (2 * M) univ 0 (some none)⌋₊ = M - 1 := by
      rw [remMean_unit _ hn, r0, Pi.zero_apply, sub_zero, q0, Nat.floor_eq_iff (by linarith),
        Nat.cast_sub hM]
      constructor <;> push_cast <;> linarith
    rw [hfl, show min (0 + (M - 1)) (2 * M) = M - 1 by omega] at hrun
    have hz : ∀ c, manyRule K (2 * M) () (univ.erase (some none)) c = 0 := by
      intro c; rcases c with _ | _ | j <;> simp [manyRule, numStopped]
    have hlt : M - 1 < 2 * M := by omega
    cases hrun with
    | done h =>
      rcases h with h | h
      · omega
      · exact absurd h (Finset.Nonempty.ne_empty ⟨none, by simp⟩)
    | idle _ _ => simp [blockSpend_unit, rv, hz]
    | step hn' c _ hF _ _ => rw [remMean_unit _ hn', hz] at hF; exact absurd hF (lt_irrefl _)

/-- **No bound with a fixed factor holds, even with smoothness in both directions.** For [any factor
`L`, any `t` with `L t < 1/2`, and any `δ < 1`](hyp:hL,ht,h,hδ), [there are a number `K`, a number
of events `N`, and a market with `K + 2` campaigns that is smooth in both directions with
`γ = 1 / (K + 2)` and `ε = 1 / K` on every order of the events, where the printed probability is
positive but `L (C / N + t + γ ε + ε)` is less than the error on every order](goal). -/
theorem two_sided_bound_fails {L t δ : ℝ} (hL : 0 < L) (ht : 0 < t) (h : L * t < 1 / 2)
    (hδ : δ < 1) :
    ∃ (K N : ℕ) (f : Unit → Finset (Many K) → Many K → ℝ) (b : Many K → ℝ),
      0 < K ∧ 0 < N ∧ (∀ c, 0 < b c) ∧ (∀ e A c, 0 ≤ f e A c) ∧
      (∀ e A c, c ∉ A → f e A c = 0) ∧ SmallContribution f N 2 ∧
      (∀ e, SmoothTwo f e N (1 / (K + 2)) (1 / K)) ∧
      0 < 1 - δ - 2 * (K + 2) * Real.exp (-(2 * N * t ^ 2) / 2 ^ 2) ∧
      ∀ e T, ParRun f b e N 0 univ 0 T →
        L * (2 / N + t + 1 / (K + 2) * (1 / K) + 1 / K) < |spend f b e N none - T none| := by
  obtain ⟨K, hK1, hK⟩ : ∃ K : ℕ, 0 < K ∧ L * (2 / (K : ℝ)) < (1 / 2 - L * t) / 2 := by
    have h1 : Tendsto (fun K : ℕ => L * (2 / (K : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_natCast_atTop_atTop.const_div_atTop (2 : ℝ)).const_mul L
    exact ((eventually_gt_atTop 0).and (h1.eventually_lt_const (by linarith))).exists
  have hN : Tendsto (fun M : ℕ => ((2 * M : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' two_pos)
  have h1 : Tendsto (fun M : ℕ => L * (2 / ((2 * M : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using (hN.const_div_atTop 2).const_mul L
  have h2 : Tendsto (fun M : ℕ =>
      2 * ((K : ℝ) + 2) * Real.exp (-(2 * ((2 * M : ℕ) : ℝ) * t ^ 2) / 2 ^ 2)) atTop (𝓝 0) := by
    have h : Tendsto (fun M : ℕ => t ^ 2 / 2 * ((2 * M : ℕ) : ℝ)) atTop atTop :=
      hN.const_mul_atTop (by positivity)
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul (2 * ((K : ℝ) + 2))
    rw [mul_zero] at this
    refine this.congr fun M => ?_
    simp only [Function.comp]; congr 2; ring
  obtain ⟨M, hM, hb, hp⟩ := ((eventually_gt_atTop 0).and
    ((h1.eventually_lt_const (by linarith : 0 < (1 / 2 - L * t) / 2)).and
      (h2.eventually_lt_const (sub_pos.mpr hδ)))).exists
  have hN0 : (0 : ℝ) < (2 * M : ℕ) := by exact_mod_cast (by omega : 0 < 2 * M)
  refine ⟨K, 2 * M, manyRule K (2 * M), manyBudget K M, hK1, by omega, manyBudget_pos K hM,
    manyRule_nonneg K _, manyRule_eq_zero K _,
    fun e A c => (manyRule_le hK1 _ e A c).trans_lt (by gcongr; norm_num),
    fun e => manyRule_smoothTwo (by omega) e, by linarith, fun e T hT => ?_⟩
  rw [many_spend_final hK1 hM, many_parRun_final hM e hT, sub_zero, abs_of_pos (by norm_num)]
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK1
  have h3 : 1 / ((K : ℝ) + 2) * (1 / K) ≤ 1 / K :=
    mul_le_of_le_one_left (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  have h4 : L * (1 / ((K : ℝ) + 2) * (1 / K) + 1 / K) ≤ L * (2 / K) := by
    refine mul_le_mul_of_nonneg_left ?_ hL.le
    have : (2 : ℝ) / K = 1 / K + 1 / K := by ring
    linarith
  linarith

/-- **The main theorem and its corollary fail even with smoothness in both directions.** For
[every `t < 1/6` and `δ < 1`](hyp:ht,ht',hδ) there is [a market with `K + 2` campaigns, smooth in
both directions with `γ = 1 / (K + 2)` and `ε = 1 / K`, where the printed probability is positive
and, on every order of the events, the error exceeds the bound of the corollary with `D = 1`, and
so the smaller bound of the main theorem](goal). -/
theorem two_sided_counterexample {t δ : ℝ} (ht : 0 < t) (ht' : t < 1 / 6) (hδ : δ < 1) :
    ∃ (K N : ℕ) (f : Unit → Finset (Many K) → Many K → ℝ) (b : Many K → ℝ),
      0 < K ∧ 0 < N ∧ (∀ c, 0 < b c) ∧ (∀ e A c, 0 ≤ f e A c) ∧
      (∀ e A c, c ∉ A → f e A c = 0) ∧ SmallContribution f N 2 ∧
      (∀ e, SmoothTwo f e N (1 / (K + 2)) (1 / K)) ∧
      0 < 1 - δ - 2 * (K + 2) * Real.exp (-(2 * N * t ^ 2) / 2 ^ 2) ∧
      ∀ e T, ParRun f b e N 0 univ 0 T →
        Real.exp 1 * (2 / N + t + 1 / (K + 2) * (1 / K) + 1 / K) <
          |spend f b e N none - T none| ∧
        (1 + 1 / ((K : ℝ) + 2)) ^ (K + 2) * (2 / N + t + 1 / (K + 2) * (1 / K) + 1 / K) <
          |spend f b e N none - T none| := by
  have h3 := Real.exp_one_lt_d9
  obtain ⟨K, N, f, b, hK, hN, hb, hf, h0, hs, hsm, hp, hT⟩ :=
    two_sided_bound_fails (L := Real.exp 1) (Real.exp_pos 1) ht (by nlinarith) hδ
  refine ⟨K, N, f, b, hK, hN, hb, hf, h0, hs, hsm, hp, fun e T h => ⟨hT e T h, ?_⟩⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hT e T h)
  calc (1 + 1 / ((K : ℝ) + 2)) ^ (K + 2) ≤ Real.exp (1 / ((K : ℝ) + 2)) ^ (K + 2) := by
        gcongr; linarith [Real.add_one_le_exp (1 / ((K : ℝ) + 2))]
    _ = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; field_simp

end ExperimentLib.Heymann
