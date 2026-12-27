module

public import ExperimentLib.Papers.Heymann.Model
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Heymann (2025): the main theorem is false

Assumption 3.3 bounds how much a campaign can gain when another one stops, not how much it can lose.
In the market below, campaign 2 spends only while campaign 1 is active, and campaign 3 only while 2
is active and 1 is not. Campaigns 1 and 2 exhaust their budgets on the same event, so campaign 3
never spends. The parallel simulation stops campaign 1 one event early; campaign 2 is then one
event short of its budget for ever, and campaign 3 spends on all the remaining events.

## Main results

* `spend_final`, `parRun_final`: the two simulations differ by more than one half for campaign 3.
* `main_theorem_counterexample`, `corollary_counterexample`: the market meets the assumptions with
  `γ = 1`, and the printed bound fails for every order of the events, for all small `t`.

## References

* [heymann2025counterfactual]
-/

@[expose] public section

namespace ExperimentLib.Heymann

open Finset Filter Topology

/-- [The spend rule, the same for every event](goal): campaign 1 spends `1/N` while active,
campaign 2 while both 1 and 2 are active, and campaign 3 while 2 and 3 are active and 1 is not. -/
noncomputable def cexRule (N : ℕ) (_ : Unit) (A : Finset (Fin 3)) : Fin 3 → ℝ :=
  ![if 0 ∈ A then 1 / N else 0, if 0 ∈ A ∧ 1 ∈ A then 1 / N else 0,
    if 0 ∉ A ∧ 1 ∈ A ∧ 2 ∈ A then 1 / N else 0]

/-- [Budgets for `2 M` events](goal): `(M - 1/2) / (2 M)`, `(M - 1/4) / (2 M)`, and `2`. -/
noncomputable def cexBudget (M : ℕ) : Fin 3 → ℝ :=
  ![(M - 1 / 2) / (2 * M : ℕ), (M - 1 / 4) / (2 * M : ℕ), 2]

theorem blockSpend_cex (N : ℕ) (e : ℕ → Unit) (A : Finset (Fin 3)) (m n : ℕ) (c : Fin 3) :
    blockSpend (cexRule N) e A m n c = (n - m : ℕ) * cexRule N () A c := by
  have h : ∀ i, cexRule N (e i) A c = cexRule N () A c := fun _ => rfl
  simp [blockSpend, h]

theorem remMean_cex {N n : ℕ} (hn : n < N) (e : ℕ → Unit) (A : Finset (Fin 3)) (c : Fin 3) :
    remMean (cexRule N) e N A n c = cexRule N () A c := by
  have : ((N - n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hn).ne'
  rw [remMean, blockSpend_cex]; field_simp

theorem cexRule_smallContribution {N : ℕ} (hN : 0 < N) {K : ℝ} (hK : 1 < K) :
    SmallContribution (cexRule N) N K := by
  intro _ A c
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 1 / (N : ℝ) < K / N := by gcongr
  have h0 : 0 < K / (N : ℝ) := by positivity
  fin_cases c <;> simp only [cexRule] <;> simp <;> split_ifs <;> simp_all

theorem cexRule_smoothOn (N : ℕ) (e : ℕ → Unit) {ε : ℝ} (hε : 0 ≤ ε) :
    SmoothOn (cexRule N) e N 1 ε := by
  intro c' c hne m n _ _ A
  have hN : (0 : ℝ) ≤ 1 / N := by positivity
  have key : cexRule N () (A.erase c) c' - cexRule N () A c' ≤ cexRule N () A c := by
    fin_cases c <;> fin_cases c' <;> simp_all [cexRule] <;> split_ifs <;> simp_all
  have hk : (0 : ℝ) ≤ (n - m : ℕ) := Nat.cast_nonneg _
  rw [blockSpend_cex, blockSpend_cex, blockSpend_cex]
  nlinarith [mul_le_mul_of_nonneg_left key hk]

/-- Up to the middle event, [campaigns 1 and 2 have spent `n / N` and campaign 3 nothing](goal). -/
theorem spend_cex_le {M : ℕ} (hM : 0 < M) (e : ℕ → Unit) {n : ℕ} (hn : n ≤ M) :
    spend (cexRule (2 * M)) (cexBudget M) e n =
      ![(n : ℝ) / (2 * M : ℕ), (n : ℝ) / (2 * M : ℕ), 0] := by
  have hM' : (0 : ℝ) < (2 * M : ℕ) := by exact_mod_cast (by omega : 0 < 2 * M)
  induction n with
  | zero => funext c; fin_cases c <;> simp [spend]
  | succ n ih =>
    have hlt : (n : ℝ) + 1 ≤ M := by exact_mod_cast hn
    have h0 : (n : ℝ) / (2 * M : ℕ) < (M - 1 / 2) / (2 * M : ℕ) := by gcongr; linarith
    have h1 : (n : ℝ) / (2 * M : ℕ) < (M - 1 / 4) / (2 * M : ℕ) := by gcongr; linarith
    have hA : active (cexBudget M) ![(n : ℝ) / (2 * M : ℕ), n / (2 * M : ℕ), 0] = univ := by
      ext c; fin_cases c <;> simp only [active, cexBudget] <;> simp_all
    funext c
    rw [spend, ih (by omega), hA]
    fin_cases c <;> simp [cexRule] <;> ring

/-- After the middle event [nobody spends](goal). -/
theorem spend_cex_ge {M : ℕ} (hM : 0 < M) (e : ℕ → Unit) (k : ℕ) :
    spend (cexRule (2 * M)) (cexBudget M) e (M + k) =
      ![(M : ℝ) / (2 * M : ℕ), (M : ℝ) / (2 * M : ℕ), 0] := by
  have hM' : (0 : ℝ) < (2 * M : ℕ) := by exact_mod_cast (by omega : 0 < 2 * M)
  induction k with
  | zero => exact spend_cex_le hM e le_rfl
  | succ k ih =>
    have h0 : ¬ (M : ℝ) / (2 * M : ℕ) < (M - 1 / 2) / (2 * M : ℕ) := by
      rw [div_lt_div_iff_of_pos_right hM']; linarith
    have h1 : ¬ (M : ℝ) / (2 * M : ℕ) < (M - 1 / 4) / (2 * M : ℕ) := by
      rw [div_lt_div_iff_of_pos_right hM']; linarith
    have hA : active (cexBudget M) ![(M : ℝ) / (2 * M : ℕ), M / (2 * M : ℕ), 0] = {2} := by
      ext c; fin_cases c <;> simp only [active, cexBudget] <;> simp_all
    funext c
    rw [← add_assoc, spend, ih, hA]
    fin_cases c <;> simp [cexRule]

/-- In the sequential simulation [campaign 3 never spends](goal). -/
theorem spend_final {M : ℕ} (hM : 0 < M) (e : ℕ → Unit) :
    spend (cexRule (2 * M)) (cexBudget M) e (2 * M) 2 = 0 := by
  have h := congrFun (spend_cex_ge hM e M) 2
  rw [← two_mul] at h
  simpa using h

/-- In the parallel simulation, [whatever the tie-breaking, campaign 3 spends more than
one half](goal). -/
theorem parRun_final {M : ℕ} (hM : 0 < M) (e : ℕ → Unit) {T : Fin 3 → ℝ}
    (h : ParRun (cexRule (2 * M)) (cexBudget M) e (2 * M) 0 univ 0 T) : 1 / 2 < T 2 := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN : (0 : ℝ) < (2 * M : ℕ) := by exact_mod_cast (by omega : 0 < 2 * M)
  have hN' : ((2 * M : ℕ) : ℝ) = 2 * M := by push_cast; ring
  have h2 : (0 : ℝ) < 1 / (2 * M : ℕ) := by positivity
  cases h with
  | done h => rcases h with h | h <;> [omega; exact absurd h (by simp)]
  | idle hn h =>
    have := h 0 (mem_univ _)
    rw [remMean_cex hn] at this
    simp [cexRule] at this; omega
  | step hn c hc hF hmin hrun =>
    have hc0 : c = 0 := by
      have h0 := hmin 0 (mem_univ _) (by rw [remMean_cex hn]; simpa [cexRule] using hM)
      rw [remMean_cex hn] at hF h0
      rw [remMean_cex hn] at h0
      fin_cases c
      · rfl
      · exfalso
        simp only [cexRule, cexBudget] at h0
        simp at h0
        field_simp at h0
        linarith
      · exfalso; simp [cexRule] at hF
    subst hc0
    have hfl : ⌊(cexBudget M 0 - (0 : Fin 3 → ℝ) 0) / remMean (cexRule (2 * M)) e (2 * M) univ 0 0⌋₊
        = M - 1 := by
      rw [remMean_cex hn]
      have : (cexBudget M 0 - (0 : Fin 3 → ℝ) 0) / cexRule (2 * M) () univ 0 = M - 1 / 2 := by
        simp [cexRule, cexBudget]; field_simp
      rw [this, Nat.floor_eq_iff (by linarith), Nat.cast_sub hM]
      constructor <;> push_cast <;> linarith
    rw [hfl, show min (0 + (M - 1)) (2 * M) = M - 1 by omega,
      show (univ : Finset (Fin 3)).erase 0 = {1, 2} by decide] at hrun
    have hlt : M - 1 < 2 * M := by omega
    have r1 : cexRule (2 * M) () {1, 2} 1 = 0 := by simp [cexRule]
    have r2 : cexRule (2 * M) () {1, 2} 2 = 1 / (2 * M : ℕ) := by simp [cexRule]
    have hs : (0 : Fin 3 → ℝ) 2 + blockSpend (cexRule (2 * M)) e univ 0 (M - 1) 2 = 0 := by
      rw [blockSpend_cex]; simp [cexRule]
    have hk : ((2 * M - (M - 1) : ℕ) : ℝ) = M + 1 := by
      rw [show 2 * M - (M - 1) = M + 1 by omega]; push_cast; ring
    have hfin : 1 / 2 < ((2 * M - (M - 1) : ℕ) : ℝ) * (1 / (2 * M : ℕ)) := by
      rw [hk, hN', mul_one_div, div_lt_div_iff₀ two_pos (by linarith)]; linarith
    cases hrun with
    | done h => rcases h with h | h <;> [omega; exact absurd h (by decide)]
    | idle hn' h =>
      have := h 2 (by simp)
      rw [remMean_cex hn', r2] at this
      exact absurd this h2.ne'
    | step hn' c hc hF hmin hrun =>
      have hc2 : c = 2 := by
        rcases mem_insert.mp hc with rfl | h
        · rw [remMean_cex hn', r1] at hF; exact absurd hF (lt_irrefl _)
        · exact mem_singleton.mp h
      subst hc2
      have hge : 2 * M ≤ M - 1 + ⌊(cexBudget M 2 - ((0 : Fin 3 → ℝ) 2 +
          blockSpend (cexRule (2 * M)) e univ 0 (M - 1) 2)) /
            remMean (cexRule (2 * M)) e (2 * M) {1, 2} (M - 1) 2⌋₊ := by
        refine le_add_left (Nat.le_floor ?_)
        rw [hs, remMean_cex hn', r2, show cexBudget M 2 = 2 by simp [cexBudget], sub_zero,
          div_div_eq_mul_div, div_one]
        linarith
      rw [min_eq_right hge] at hrun
      cases hrun with
      | done _ =>
        change 1 / 2 < ((0 : Fin 3 → ℝ) 2 + blockSpend (cexRule (2 * M)) e univ 0 (M - 1) 2) +
          blockSpend (cexRule (2 * M)) e {1, 2} (M - 1) (2 * M) 2
        rw [hs, zero_add, blockSpend_cex, r2]
        exact hfin
      | idle hn _ => exact absurd hn (lt_irrefl _)
      | step hn => exact absurd hn (lt_irrefl _)

/-- The assumptions and the budgets of the counterexample: [contributions are nonnegative, an
inactive campaign spends nothing, and budgets are positive](goal). -/
theorem cex_model {M : ℕ} (hM : 0 < M) :
    (∀ e A c, 0 ≤ cexRule (2 * M) e A c) ∧ (∀ e A c, c ∉ A → cexRule (2 * M) e A c = 0) ∧
      ∀ c, 0 < cexBudget M c := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN : (0 : ℝ) < (2 * M : ℕ) := by exact_mod_cast (by omega : 0 < 2 * M)
  refine ⟨fun _ A c => ?_, fun _ A c hc => ?_, fun c => ?_⟩
  · fin_cases c <;> simp only [cexRule] <;> simp <;> split_ifs <;> positivity
  · fin_cases c <;> simp_all [cexRule]
  · fin_cases c
    · exact div_pos (by linarith) hN
    · exact div_pos (by linarith) hN
    · exact two_pos

/-- **No bound of the printed form holds.** Take [any factor `L`, any `t` and `ε`, and any `δ <
1`](hyp:ht,hε,hδ), with [`L (t + 2 ε) < 1/2`](hyp:h). Then [there is a number of events `N` and a
market with three campaigns](goal) that meets Assumptions 3.2 and 3.3 with `C = 2` and `γ = 1` on
every order of the events, where the printed probability `1 - δ - 2K exp(-2Nt²/C²)` is positive,
but `L (C/N + t + γε + ε)` is less than the error on every order and for every way of breaking
ties. -/
theorem printed_bound_fails {L t ε δ : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (h : L * (t + 2 * ε) < 1 / 2) (hδ : δ < 1) :
    ∃ (N : ℕ) (f : Unit → Finset (Fin 3) → Fin 3 → ℝ) (b : Fin 3 → ℝ),
      0 < N ∧ (∀ c, 0 < b c) ∧ (∀ e A c, 0 ≤ f e A c) ∧ (∀ e A c, c ∉ A → f e A c = 0) ∧
      SmallContribution f N 2 ∧ (∀ e, SmoothOn f e N 1 ε) ∧
      0 < 1 - δ - 2 * 3 * Real.exp (-(2 * N * t ^ 2) / 2 ^ 2) ∧
      ∀ e T, ParRun f b e N 0 univ 0 T →
        L * (2 / N + t + 1 * ε + ε) < |spend f b e N 2 - T 2| := by
  have hN : Tendsto (fun M : ℕ => ((2 * M : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' two_pos)
  have h1 : Tendsto (fun M : ℕ => L * (2 / ((2 * M : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using (hN.const_div_atTop 2).const_mul L
  have h2 : Tendsto (fun M : ℕ => 2 * 3 * Real.exp (-(2 * ((2 * M : ℕ) : ℝ) * t ^ 2) / 2 ^ 2))
      atTop (𝓝 0) := by
    have h : Tendsto (fun M : ℕ => t ^ 2 / 2 * ((2 * M : ℕ) : ℝ)) atTop atTop :=
      hN.const_mul_atTop (by positivity)
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul (2 * 3)
    rw [mul_zero] at this
    refine this.congr fun M => ?_
    simp only [Function.comp]; congr 2; ring
  obtain ⟨M, hM, hb, hp⟩ := ((eventually_gt_atTop 0).and
    ((h1.eventually_lt_const (sub_pos.mpr h)).and
      (h2.eventually_lt_const (sub_pos.mpr hδ)))).exists
  obtain ⟨hf, h0, hbud⟩ := cex_model hM
  refine ⟨2 * M, cexRule (2 * M), cexBudget M, by omega, hbud, hf, h0,
    cexRule_smallContribution (by omega) one_lt_two,
    fun e => cexRule_smoothOn _ e hε.le, by linarith, fun e T hT => ?_⟩
  rw [spend_final hM, zero_sub, abs_neg]
  have := parRun_final hM e hT
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  linarith

/-- **The main theorem is false.** [For every `t < 1/32` and `δ < 1`](hyp:ht,ht',hδ) there is [a
market with `K = 3` campaigns and `γ = 1`, `ε = 1/64` that meets the assumptions, where the printed
probability is positive and the printed bound `(1 + γ)^K (C/N + t + γε + ε)` fails on every order
of the events](goal). So taking `t` small does not help. -/
theorem main_theorem_counterexample {t δ : ℝ} (ht : 0 < t) (ht' : t < 1 / 32) (hδ : δ < 1) :
    ∃ (N : ℕ) (f : Unit → Finset (Fin 3) → Fin 3 → ℝ) (b : Fin 3 → ℝ),
      0 < N ∧ (∀ c, 0 < b c) ∧ (∀ e A c, 0 ≤ f e A c) ∧ (∀ e A c, c ∉ A → f e A c = 0) ∧
      SmallContribution f N 2 ∧ (∀ e, SmoothOn f e N 1 (1 / 64)) ∧
      0 < 1 - δ - 2 * 3 * Real.exp (-(2 * N * t ^ 2) / 2 ^ 2) ∧
      ∀ e T, ParRun f b e N 0 univ 0 T →
        (1 + 1) ^ 3 * (2 / N + t + 1 * (1 / 64) + 1 / 64) < |spend f b e N 2 - T 2| :=
  printed_bound_fails ht (by norm_num) (by linarith) hδ

/-- **The corollary is false.** [For every `t < 1/100` and `δ < 1`](hyp:ht,ht',hδ) there is [a
market with `K = 3` campaigns, `D = 3`, `γ = 1 = D / K`, and `ε = 1/200` that meets the
assumptions, where the printed probability is positive and the printed bound `e^D (C/N + t + γε +
ε)` fails on every order of the events](goal). -/
theorem corollary_counterexample {t δ : ℝ} (ht : 0 < t) (ht' : t < 1 / 100) (hδ : δ < 1) :
    ∃ (N : ℕ) (f : Unit → Finset (Fin 3) → Fin 3 → ℝ) (b : Fin 3 → ℝ),
      0 < N ∧ (∀ c, 0 < b c) ∧ (∀ e A c, 0 ≤ f e A c) ∧ (∀ e A c, c ∉ A → f e A c = 0) ∧
      SmallContribution f N 2 ∧ (∀ e, SmoothOn f e N 1 (1 / 200)) ∧
      0 < 1 - δ - 2 * 3 * Real.exp (-(2 * N * t ^ 2) / 2 ^ 2) ∧
      ∀ e T, ParRun f b e N 0 univ 0 T →
        Real.exp 3 * (2 / N + t + 1 * (1 / 200) + 1 / 200) < |spend f b e N 2 - T 2| := by
  refine printed_bound_fails ht (by norm_num) ?_ hδ
  have h1 := Real.exp_one_lt_d9
  have h3 : Real.exp 3 < 21 := by
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    calc Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := by gcongr
      _ < 21 := by norm_num
  nlinarith [Real.exp_pos 3]

/-- **For small `t` the theorem promises nothing.** If [`2 N t² / C² ≤ 1/2`](hyp:h), then [the
printed probability `1 - δ - 2K exp(-2Nt²/C²)` is at most 0](goal), for [one or more
campaigns](hyp:hK). -/
theorem printed_probability_nonpos {N K : ℕ} {t K' δ : ℝ} (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (h : 2 * N * t ^ 2 / K' ^ 2 ≤ 1 / 2) :
    1 - δ - 2 * K * Real.exp (-(2 * N * t ^ 2) / K' ^ 2) ≤ 0 := by
  have h1 := Real.add_one_le_exp (-(2 * N * t ^ 2) / K' ^ 2)
  rw [neg_div] at h1 ⊢
  have h2 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  nlinarith

/-- [Algorithm 2 has a run on the market of the counterexample](goal), so
`main_theorem_counterexample` is not vacuous. -/
theorem exists_parRun {E C : Type*} [Fintype C] [DecidableEq C] (f : E → Finset C → C → ℝ)
    (b : C → ℝ) (e : ℕ → E) (N : ℕ) (hf : ∀ e A c, 0 ≤ f e A c) (A : Finset C) :
    ∀ n s, ∃ T, ParRun f b e N n A s T := by
  induction A using Finset.strongInduction with
  | H A ih =>
    intro n s
    by_cases hn : N ≤ n
    · exact ⟨s, .done (.inl hn)⟩
    push Not at hn
    by_cases hA : ({c ∈ A | 0 < remMean f e N A n c} : Finset C).Nonempty
    · obtain ⟨c, hc, hmin⟩ := exists_min_image _
        (fun c => (b c - s c) / remMean f e N A n c) hA
      rw [mem_filter] at hc
      obtain ⟨T, hT⟩ := ih (A.erase c) (erase_ssubset hc.1) _ _
      exact ⟨T, .step hn c hc.1 hc.2 (fun c' h h' => hmin c' (mem_filter.mpr ⟨h, h'⟩)) hT⟩
    · refine ⟨_, .idle hn fun c hc => le_antisymm (not_lt.mp fun h => hA ⟨c, ?_⟩) ?_⟩
      · exact mem_filter.mpr ⟨hc, h⟩
      · exact div_nonneg (sum_nonneg fun i _ => hf _ _ _) (Nat.cast_nonneg _)

end ExperimentLib.Heymann
