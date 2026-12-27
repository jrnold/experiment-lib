module

public import ExperimentLib.Papers.Heymann.Stability
public import Mathlib.Tactic.FieldSimp

/-!
# Heymann (2025): the corrected main theorem, deterministic part

Both simulations follow budget paths, so `abs_pathSpend_sub_le` bounds their difference.

## Main definitions

* `Concentrated`: the spend on every interval is within `t` of its length times the mean spend over
  the events not yet seen.

## Main results

* `budgetPath_active`: the sequential simulation follows a budget path.
* `exists_budgetPath_of_parRun`: so does every run of Algorithm 1, on the concentration event.
* `abs_spend_sub_parRun_le`: the corrected error bound.

## References

* [heymann2025counterfactual]
-/

@[expose] public section

namespace ExperimentLib.Heymann

open Finset

variable {E C : Type*} [Fintype C] [DecidableEq C]
  {f : E → Finset C → C → ℝ} {e : ℕ → E} {N : ℕ} {b : C → ℝ} {γ ε κ t : ℝ}

/-- The concentration event: [on every interval that starts at `n`, and for every fixed active set,
the spend is within `t` of the length times the mean spend over the events not yet seen](goal). -/
def Concentrated (f : E → Finset C → C → ℝ) (e : ℕ → E) (N : ℕ) (t : ℝ) : Prop :=
  ∀ n m, n ≤ m → m ≤ N → ∀ A c, |blockSpend f e A n m c - (m - n : ℕ) * remMean f e N A n c| ≤ t

omit [DecidableEq C] in
theorem spend_eq_pathSpend (n : ℕ) :
    spend f b e n = pathSpend f e (fun i => active b (spend f b e i)) n := by
  induction n with
  | zero => funext c; simp [spend, pathSpend]
  | succ n ih => funext c; rw [spend, pathSpend, sum_range_succ, ← pathSpend, ← ih]

/-- [The active sets of the sequential simulation form a budget path](goal), when single
contributions are [at most `κ`](hyp:hκ). -/
theorem budgetPath_active (hf : ∀ e A c, 0 ≤ f e A c) (hf0 : ∀ e A c, c ∉ A → f e A c = 0)
    (hκ : ∀ e A c, f e A c ≤ κ) (hb : ∀ c, 0 ≤ b c) (hκ0 : 0 ≤ κ) {η : ℝ} (hη : κ ≤ η) :
    BudgetPath f e N b η fun i => active b (spend f b e i) := by
  have hmono : ∀ c, Monotone fun n => spend f b e n c := fun c =>
    monotone_nat_of_le_succ fun n => by rw [spend]; linarith [hf (e n) (active b (spend f b e n)) c]
  refine ⟨fun i j hij c hc => ?_, fun n _ c hc => ?_, fun n _ c => ?_⟩
  · simp only [active, mem_filter, mem_univ, true_and] at hc ⊢
    exact (hmono c hij).trans_lt hc
  · rw [← spend_eq_pathSpend]
    simp only [active, mem_filter, mem_univ, true_and, not_lt] at hc
    linarith
  · rw [← spend_eq_pathSpend]
    suffices spend f b e n c ≤ b c + κ by linarith
    induction n with
    | zero => simpa [spend] using add_nonneg (hb c) hκ0
    | succ n ih =>
      rw [spend]
      by_cases hc : c ∈ active b (spend f b e n)
      · have h1 := hκ (e n) (active b (spend f b e n)) c
        simp only [active, mem_filter, mem_univ, true_and] at hc
        linarith
      · have h1 := hf0 (e n) _ c hc
        have h2 := ih (by omega)
        linarith

omit [Fintype C] [DecidableEq C] in
theorem blockSpend_add {m k n : ℕ} (h1 : m ≤ k) (h2 : k ≤ n) (A : Finset C) (c : C) :
    blockSpend f e A m k c + blockSpend f e A k n c = blockSpend f e A m n c :=
  sum_Ico_consecutive _ h1 h2

omit [Fintype C] in
/-- Every run of Algorithm 1 follows a decreasing path that stops campaigns close to their budgets.
-/
theorem exists_path_of_parRun (hf : ∀ e A c, 0 ≤ f e A c) (hf0 : ∀ e A c, c ∉ A → f e A c = 0)
    (hκ : ∀ e A c, f e A c ≤ κ) (hκ0 : 0 ≤ κ) (ht : 0 ≤ t) (hconc : Concentrated f e N t)
    {n : ℕ} {A : Finset C} {s T : C → ℝ} (h : ParRun f b e N n A s T) :
    ∃ B : ℕ → Finset C, Antitone B ∧ (∀ i, B i ⊆ A) ∧
      (∀ c, T c = s c + ∑ i ∈ Ico n N, f (e i) (B i) c) ∧
      (∀ k, n ≤ k → k < N → ∀ c ∈ A, c ∉ B k →
        b c - (κ + t) ≤ s c + ∑ i ∈ Ico n k, f (e i) (B i) c) ∧
      ∀ k, n ≤ k → k ≤ N → ∀ c,
        s c + ∑ i ∈ Ico n k, f (e i) (B i) c ≤ max (s c) (b c + (κ + t)) := by
  induction h with
  | @done n A s h =>
    refine ⟨fun _ => A, antitone_const, fun _ => Subset.rfl, fun c => ?_,
      fun _ _ _ c hc hc' => absurd hc hc', fun k hk hkN c => ?_⟩
    · rcases h with h | h
      · rw [Ico_eq_empty (by omega)]; simp
      · rw [sum_eq_zero fun i _ => hf0 _ _ _ (by simp [h]), add_zero]
    · rcases h with h | h
      · rw [Ico_eq_empty (by omega)]; simp
      · rw [sum_eq_zero fun i _ => hf0 _ _ _ (by simp [h]), add_zero]; exact le_max_left _ _
  | @idle n A s hn h =>
    refine ⟨fun _ => A, antitone_const, fun _ => Subset.rfl, fun c => rfl,
      fun _ _ _ c hc hc' => absurd hc hc', fun k hk hkN c => ?_⟩
    have hz : ∑ i ∈ Ico n k, f (e i) A c = 0 := by
      by_cases hc : c ∈ A
      · have h0 := h c hc
        have hpos : ((N - n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hn).ne'
        rw [remMean, div_eq_zero_iff, or_iff_left hpos] at h0
        have := blockSpend_add (f := f) (e := e) hk hkN A c
        have h1 := sum_nonneg fun i (_ : i ∈ Ico n k) => hf (e i) A c
        have h2 := blockSpend_nonneg (e := e) hf A k N c
        change blockSpend f e A n k c = 0
        change 0 ≤ blockSpend f e A n k c at h1
        linarith
      · exact sum_eq_zero fun i _ => hf0 _ _ _ hc
    rw [hz, add_zero]; exact le_max_left _ _
  | @step n A s T hn c hc hF hmin hrun ih =>
    set r := (b c - s c) / remMean f e N A n c with hr
    set n' := min (n + ⌊r⌋₊) N with hn'
    have hnn' : n ≤ n' := le_min (Nat.le_add_right _ _) hn.le
    have hn'N : n' ≤ N := min_le_right _ _
    obtain ⟨B', hanti, hsub, hT, hlow, hup⟩ := ih
    let B : ℕ → Finset C := fun i => if i < n' then A else B' i
    have hB1 : ∀ i < n', B i = A := fun i hi => ite_eq_left hi
    have hB2 : ∀ i, n' ≤ i → B i = B' i := fun i hi => ite_eq_right (not_lt.mpr hi)
    have hBA : ∀ i, B i ⊆ A := fun i => by
      rcases lt_or_ge i n' with hi | hi
      · rw [hB1 i hi]
      · rw [hB2 i hi]; exact (hsub i).trans (erase_subset _ _)
    have hs1 : ∀ k, n ≤ k → k ≤ n' → ∀ c', ∑ i ∈ Ico n k, f (e i) (B i) c' =
        blockSpend f e A n k c' := fun k _ hk c' =>
      sum_congr rfl fun i hi => by rw [hB1 i ((mem_Ico.mp hi).2.trans_le hk)]
    have hs2 : ∀ k, n' ≤ k → ∀ c', ∑ i ∈ Ico n k, f (e i) (B i) c' =
        blockSpend f e A n n' c' + ∑ i ∈ Ico n' k, f (e i) (B' i) c' := fun k hk c' => by
      rw [← sum_Ico_consecutive _ hnn' hk, hs1 n' hnn' le_rfl]
      congr 1
      exact sum_congr rfl fun i hi => by rw [hB2 i (mem_Ico.mp hi).1]
    have hblock : ∀ k, n ≤ k → k ≤ n' → ∀ c',
        s c' + blockSpend f e A n k c' ≤ max (s c') (b c' + (κ + t)) := fun k hk hkn' c' => by
      have hle : blockSpend f e A n k c' ≤ blockSpend f e A n n' c' := by
        have := blockSpend_add (f := f) (e := e) hk hkn' A c'
        linarith [blockSpend_nonneg (e := e) hf A k n' c']
      have hrem0 : 0 ≤ remMean f e N A n c' :=
        div_nonneg (blockSpend_nonneg hf _ _ _ _) (Nat.cast_nonneg _)
      by_cases hc' : c' ∈ A
      swap
      · rw [show blockSpend f e A n k c' = 0 from sum_eq_zero fun i _ => hf0 _ _ _ hc', add_zero]
        exact le_max_left _ _
      have hcon := (abs_le.mp (hconc n n' hnn' hn'N A c')).2
      rcases hrem0.eq_or_lt with h0 | h0
      · refine le_trans ?_ (le_max_left _ _)
        have hpos : ((N - n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hn).ne'
        rw [remMean, eq_comm, div_eq_zero_iff, or_iff_left hpos] at h0
        have := blockSpend_add (f := f) (e := e) hk (hkn'.trans hn'N) A c'
        linarith [blockSpend_nonneg (e := e) hf A k N c']
      · rcases lt_or_ge r 0 with hr0 | hr0
        · have : n' = n := by rw [hn', Nat.floor_of_nonpos hr0.le, add_zero, min_eq_left hn.le]
          have hk' : k = n := by omega
          subst hk'; simp [blockSpend]
        · refine le_trans ?_ (le_max_right _ _)
          have hlen : ((n' - n : ℕ) : ℝ) ≤ r := by
            have : n' - n ≤ ⌊r⌋₊ := by omega
            exact (Nat.cast_le.mpr this).trans (Nat.floor_le hr0)
          have h1 := hlen.trans (hmin c' hc' h0)
          rw [le_div_iff₀ h0] at h1
          linarith
    refine ⟨B, fun i j hij => ?_, hBA, fun c' => ?_, fun k hk hkN c' hc' hc'B => ?_,
      fun k hk hkN c' => ?_⟩
    · rcases lt_or_ge i n' with hi | hi
      · rw [hB1 i hi]; exact hBA j
      · rw [hB2 i hi, hB2 j (hi.trans hij)]; exact hanti hij
    · rw [hT, hs2 N hn'N, add_assoc]
    · have hkn' : n' ≤ k := by
        by_contra hlt; rw [hB1 k (not_le.mp hlt)] at hc'B; exact hc'B hc'
      rw [hs2 k hkn', ← add_assoc]
      by_cases hcc : c' = c
      · subst hcc
        have hnon := sum_nonneg fun i (_ : i ∈ Ico n' k) => hf (e i) (B' i) c'
        have hb0 := blockSpend_nonneg (e := e) hf A n n' c'
        have hcon := (abs_le.mp (hconc n n' hnn' hn'N A c')).1
        have hFκ : remMean f e N A n c' ≤ κ := by
          have hpos : (0 : ℝ) < (N - n : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hn
          rw [remMean, div_le_iff₀ hpos]
          calc _ ≤ ∑ _i ∈ Ico n N, κ := sum_le_sum fun i _ => hκ _ _ _
            _ = _ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
        rcases lt_or_ge r 0 with hr0 | hr0
        · have : b c' - s c' < 0 := by
            by_contra hge; exact absurd (div_nonneg (not_lt.mp hge) hF.le) (not_le.mpr hr0)
          linarith
        · have hlen : n' - n = ⌊r⌋₊ := by omega
          have h1 : r - 1 ≤ ((n' - n : ℕ) : ℝ) := by
            rw [hlen]; linarith [Nat.lt_floor_add_one r]
          have h2 := mul_le_mul_of_nonneg_right h1 hF.le
          have h3 : r * remMean f e N A n c' = b c' - s c' := by rw [hr]; field_simp
          rw [sub_mul, h3, one_mul] at h2
          linarith
      · exact hlow k hkn' hkN c' (mem_erase.mpr ⟨hcc, hc'⟩) (by rwa [hB2 k hkn'] at hc'B)
    · rcases le_total k n' with hkn' | hkn'
      · rw [hs1 k hk hkn']; exact hblock k hk hkn' c'
      · rw [hs2 k hkn', ← add_assoc]
        exact (hup k hkn' hkN c').trans (max_le (hblock n' hnn' le_rfl c') (le_max_right _ _))

/-- [Every run of Algorithm 1 from the start follows a budget path](goal) on the [concentration
event](hyp:hconc). -/
theorem exists_budgetPath_of_parRun (hf : ∀ e A c, 0 ≤ f e A c)
    (hf0 : ∀ e A c, c ∉ A → f e A c = 0) (hκ : ∀ e A c, f e A c ≤ κ) (hκ0 : 0 ≤ κ) (ht : 0 ≤ t)
    (hb : ∀ c, 0 ≤ b c) (hconc : Concentrated f e N t) {T : C → ℝ}
    (h : ParRun f b e N 0 univ 0 T) :
    ∃ B, BudgetPath f e N b (κ + t) B ∧ T = pathSpend f e B N := by
  obtain ⟨B, h1, _, h3, h4, h5⟩ := exists_path_of_parRun hf hf0 hκ hκ0 ht hconc h
  refine ⟨B, ⟨h1, fun n hn c hc => ?_, fun n hn c => ?_⟩, ?_⟩
  · simpa [pathSpend] using h4 n (Nat.zero_le _) hn c (mem_univ _) hc
  · have := h5 n (Nat.zero_le _) hn c
    rw [Pi.zero_apply, max_eq_right (by linarith [hb c]), zero_add] at this
    simpa [pathSpend] using this
  · funext c; simpa [pathSpend] using h3 c

/-- **The corrected main theorem, on a fixed order of the events.** If the spend rule is [smooth in
both directions](hyp:hsm) and [interval spends are within `t` of their means](hyp:hconc), then
[every run of Algorithm 1 ends within `2 (1 + G γ)^K (2 (κ + t) + G (2 K + 1) K ε)` of the
sequential simulation, with `G = (1 + γ)^K`](goal). Here [single contributions are at most
`κ`](hyp:hκ), which is `C / N` in the paper. -/
theorem abs_spend_sub_parRun_le (hf : ∀ e A c, 0 ≤ f e A c) (hf0 : ∀ e A c, c ∉ A → f e A c = 0)
    (hκ : ∀ e A c, f e A c ≤ κ) (hκ0 : 0 ≤ κ) (ht : 0 ≤ t) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hb : ∀ c, 0 ≤ b c) (hsm : SmoothTwo f e N γ ε) (hconc : Concentrated f e N t) {T : C → ℝ}
    (h : ParRun f b e N 0 univ 0 T) (c : C) :
    |spend f b e N c - T c| ≤ 2 * (1 + (1 + γ) ^ Fintype.card C * γ) ^ Fintype.card C *
      (2 * (κ + t) + (1 + γ) ^ Fintype.card C *
        ((2 * Fintype.card C + 1) * (Fintype.card C * ε))) := by
  obtain ⟨B, hB, rfl⟩ := exists_budgetPath_of_parRun hf hf0 hκ hκ0 ht hb hconc h
  rw [spend_eq_pathSpend]
  exact abs_pathSpend_sub_le hf hf0 hγ hε (by linarith) hsm
    (budgetPath_active hf hf0 hκ hb hκ0 (by linarith)) hB c

end ExperimentLib.Heymann
