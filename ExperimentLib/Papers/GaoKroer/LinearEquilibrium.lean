module

public import ExperimentLib.Economics.Market.Continuum.Existence
public import ExperimentLib.Papers.GaoKroer.Linear

/-!
# The equilibrium for linear values with distinct intercepts (Lemma 5)

## Main results

* `exists_unique_interval_equilibrium`: equilibrium prices are piecewise linear with one piece for
  each buyer, in the order of the intercepts, and giving each buyer their piece is the unique
  equilibrium allocation.

## References

* [gao2021infinite]
-/

open MeasureTheory Finset Filter ExperimentLib.Economics.Continuum

@[expose] public section

namespace ExperimentLib.GaoKroer

/-- A continuous function that is nonnegative almost everywhere on an open interval [is nonnegative
on its closure](goal). -/
theorem nonneg_of_ae_nonneg {q r : ℝ} (hqr : q < r) {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ᵐ θ, θ ∈ Set.Ioo q r → 0 ≤ f θ) : ∀ θ ∈ Set.Icc q r, 0 ≤ f θ := by
  intro θ hθ
  by_contra hneg
  push Not at hneg
  have ho : IsOpen {t | f t < 0} := isOpen_lt hf continuous_const
  rw [← closure_Ioo hqr.ne] at hθ
  have hne := mem_closure_iff.1 hθ _ ho hneg
  refine ((ho.inter isOpen_Ioo).measure_pos volume hne).ne' (measure_mono_null ?_ (ae_iff.1 h))
  rintro t ⟨h1, h2⟩ h3
  exact absurd (h3 h2) (not_le.2 h1)

/-- A linear function that is nonnegative on an interval and [zero at an inner point](hyp:ht,h0)
[vanishes](goal). -/
theorem linear_eq_zero {q r t b e : ℝ} (ht : t ∈ Set.Ioo q r)
    (h : ∀ θ ∈ Set.Icc q r, 0 ≤ b * θ + e) (h0 : b * t + e = 0) : b = 0 ∧ e = 0 := by
  have h1 := h q ⟨le_rfl, (ht.1.trans ht.2).le⟩
  have h2 := h r ⟨(ht.1.trans ht.2).le, le_rfl⟩
  have hb : b = 0 := by
    rcases lt_trichotomy b 0 with hb | hb | hb
    · nlinarith [mul_pos_of_neg_of_neg hb (sub_neg.2 ht.2)]
    · exact hb
    · nlinarith [mul_pos hb (sub_pos.2 ht.1)]
  subst hb
  exact ⟨rfl, by linarith⟩

/-- Every point between the first and the last cut [lies in some piece](goal). -/
theorem exists_piece {n : ℕ} (a : Fin (n + 2) → ℝ) {θ : ℝ} (h0 : a 0 ≤ θ)
    (h1 : θ ≤ a (Fin.last _)) : ∃ i : Fin (n + 1), θ ∈ Set.Icc (a i.castSucc) (a i.succ) := by
  by_contra hne
  push Not at hne
  have key : ∀ i : Fin (n + 2), a i ≤ θ := by
    intro i
    induction i using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      by_contra h
      exact hne i ⟨ih, (not_le.1 h).le⟩
  have h2 : a (Fin.last (n + 1)) = θ := le_antisymm (key _) h1
  exact hne (Fin.last n) ⟨key _, by rw [Fin.succ_last]; exact h1⟩

variable {m : ℕ} {c d B : Fin (m + 1) → ℝ}

/-- **Lemma 5.** Buyers have normalized linear values with [strictly descending intercepts](hyp:hs)
in [`[0, 2]`](hyp:h0,h2) and [positive budgets](hyp:hB). [There are cuts `0 = a₀ < ⋯ < aₙ = 1` and
multipliers `β > 0` such that: prices `max_i β i v i` equal `β i v i` on piece `i`, and no other
buyer ties inside it, so there are exactly `n` linear pieces; no other cuts have this property;
giving buyer `i` piece `i` is an equilibrium; and every equilibrium has these prices and this
allocation, almost everywhere](goal). -/
theorem exists_unique_interval_equilibrium (hn : ∀ i, c i / 2 + d i = 1) (hs : StrictAnti d)
    (h0 : ∀ i, 0 ≤ d i) (h2 : ∀ i, d i ≤ 2) (hB : ∀ i, 0 < B i) :
    ∃ (a : Fin (m + 2) → ℝ) (β : Fin (m + 1) → ℝ), StrictMono a ∧ a 0 = 0 ∧ a (Fin.last _) = 1 ∧
      (∀ i, 0 < β i) ∧
      (∀ i, ∀ θ ∈ Set.Icc (a i.castSucc) (a i.succ),
        maxPrice (lin c d) β θ = β i * lin c d i θ) ∧
      (∀ i j, j ≠ i → ∀ θ ∈ Set.Ioo (a i.castSucc) (a i.succ),
        β j * lin c d j θ < β i * lin c d i θ) ∧
      (∀ a' : Fin (m + 2) → ℝ, a' 0 = 0 → a' (Fin.last _) = 1 →
        (∀ i, ∀ θ ∈ Set.Icc (a' i.castSucc) (a' i.succ),
          maxPrice (lin c d) β θ = β i * lin c d i θ) → a' = a) ∧
      IsEquilibrium (interval 0 1) (lin c d) B
        (pureAlloc fun i => Set.Icc (a i.castSucc) (a i.succ)) (maxPrice (lin c d) β) ∧
      ∀ x p, IsEquilibrium (interval 0 1) (lin c d) B x p →
        p =ᵐ[interval 0 1] maxPrice (lin c d) β ∧
        ∀ i, x i =ᵐ[interval 0 1] pureAlloc (fun i => Set.Icc (a i.castSucc) (a i.succ)) i := by
  have hpos (i) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) : 0 < lin c d i θ :=
    lin_pos (hn i) (h0 i) (h2 i) hθ
  have hv : IsValuations (interval 0 1) (lin c d) := by
    refine ⟨fun i => integrable_linear _ _ _ _, fun i => ?_, fun i => ?_⟩
    · filter_upwards [ae_mem_Ioo 0 1] with θ hθ using (hpos i hθ).le
    · rw [setIntegral_lin _ _ _ zero_le_one]
      linarith [hn i]
  obtain ⟨xo, hxo⟩ := exists_isPrimalOptimal hv hB
  obtain ⟨a, ha, ha0, ha1, hle⟩ := exists_cuts_lin hn hs.antitone h0 h2
    ⟨xo, hxo.feasible, fun i => rfl⟩
  set P : Fin (m + 1) → Set ℝ := fun i => Set.Icc (a i.castSucc) (a i.succ) with hP
  have hPm (i) : MeasurableSet (P i) := measurableSet_Icc
  have hyf : IsFeasible (interval 0 1) (pureAlloc P) := (isPure_cuts ha).isFeasible
  have hye (i) : pair (interval 0 1) (lin c d i) (pureAlloc P i) =
      ∫ θ in Set.Icc (a i.castSucc) (a i.succ), lin c d i θ := pair_cuts ha ha0 ha1 _ i
  have hyo : IsPrimalOptimal (interval 0 1) (lin c d) B (pureAlloc P) := by
    refine ⟨hyf, fun i => (hxo.pos i).trans_le ((hle i).trans_eq (hye i).symm), fun z hz hz' =>
      (hxo.max z hz hz').trans (sum_le_sum fun i _ => ?_)⟩
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (hxo.pos i) ((hle i).trans_eq (hye i).symm)) (hB i).le
  set β := multiplier (interval 0 1) (lin c d) B (pureAlloc P) with hβ
  have hβ0 (i) : 0 < β i := div_pos (hB i) (hyo.pos i)
  have hd := hyo.isDualOptimal hv hB
  have hk := hyo.isKKT hv hB
  have hlow (i) : 0 ≤ a i := ha0 ▸ ha (Fin.zero_le i)
  have hhigh (i) : a i ≤ 1 := ha1 ▸ ha (Fin.le_last i)
  have hstrict (i : Fin (m + 1)) : a i.castSucc < a i.succ := by
    refine lt_of_le_of_ne (ha i.castSucc_le_succ) fun he => ?_
    have := hyo.pos i
    rw [hye, he] at this
    simp at this
  have hwin (i j) : ∀ θ ∈ Set.Icc (a i.castSucc) (a i.succ),
      0 ≤ (β i * c i - β j * c j) * θ + (β i * d i - β j * d j) := by
    refine nonneg_of_ae_nonneg (hstrict i) (by fun_prop) ?_
    have h3 := (ae_restrict_iff' measurableSet_Icc).1
      (hk.ae_eq hv.integrable hyo.feasible hd.feasible i)
    filter_upwards [h3] with θ h4 h5
    have h6 : θ ∈ P i := ⟨h5.1.le, h5.2.le⟩
    have h7 := h4 ⟨(hlow _).trans h6.1, h6.2.trans (hhigh _)⟩ (by simp [pureAlloc, h6])
    have h8 := le_maxPrice (lin c d) β j θ
    rw [h7] at h8
    simp only [lin] at h8
    linarith
  have hmax (i) : ∀ θ ∈ Set.Icc (a i.castSucc) (a i.succ),
      maxPrice (lin c d) β θ = β i * lin c d i θ := fun θ hθ => by
    refine le_antisymm (maxPrice_le fun j => ?_) (le_maxPrice _ _ _ _)
    have := hwin i j θ hθ
    simp only [lin]
    linarith
  have hlt (i j) (hij : j ≠ i) : ∀ θ ∈ Set.Ioo (a i.castSucc) (a i.succ),
      β j * lin c d j θ < β i * lin c d i θ := by
    intro θ hθ
    have h3 := hwin i j θ ⟨hθ.1.le, hθ.2.le⟩
    refine lt_of_le_of_ne (by simp only [lin]; linarith) fun he => hij ?_
    obtain ⟨h4, h5⟩ := linear_eq_zero hθ (hwin i j) (by simp only [lin] at he; linarith)
    have h6 : β i = β j := by
      have e1 : β i * (c i / 2 + d i) - β j * (c j / 2 + d j) = 0 := by linarith
      rw [hn, hn] at e1
      linarith
    rw [h6] at h5
    refine (hs.injective ?_).symm
    have : β j * (d i - d j) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left (hβ0 j).ne']
  refine ⟨a, β, Fin.strictMono_iff_lt_succ.2 hstrict, ha0, ha1, hβ0, hmax, hlt, ?_, ?_, ?_⟩
  · intro a' h3 h4 h5
    have hsub (i : Fin (m + 1)) : Set.Ioo (a i.castSucc) (a i.succ) ⊆
        Set.Icc (a' i.castSucc) (a' i.succ) := by
      intro θ hθ
      obtain ⟨j, hj⟩ := exists_piece a' (θ := θ) (h3 ▸ (hlow _).trans hθ.1.le)
        (h4 ▸ hθ.2.le.trans (hhigh _))
      by_cases hij : j = i
      · exact hij ▸ hj
      · have := hlt i j hij θ hθ
        rw [← h5 j θ hj, ← hmax i θ ⟨hθ.1.le, hθ.2.le⟩] at this
        exact absurd this (lt_irrefl _)
    have hsub' (i) := closure_minimal (hsub i) isClosed_Icc
    have hl (i : Fin (m + 1)) : a' i.castSucc ≤ a i.castSucc := by
      have := hsub' i
      rw [closure_Ioo (hstrict i).ne] at this
      exact (this ⟨le_rfl, (hstrict i).le⟩).1
    have hr (i : Fin (m + 1)) : a i.succ ≤ a' i.succ := by
      have := hsub' i
      rw [closure_Ioo (hstrict i).ne] at this
      exact (this ⟨(hstrict i).le, le_rfl⟩).2
    funext k
    refine le_antisymm ?_ ?_
    · refine Fin.lastCases ?_ (fun i => hl i) k
      rw [h4, ha1]
    · refine Fin.cases ?_ (fun i => hr i) k
      rw [h3, ha0]
  · exact (isEquilibrium_iff_isOptimal hv hB).2 ⟨hyo, β, hd⟩
  · intro x p hx
    obtain ⟨hxo', β', hd'⟩ := (isEquilibrium_iff_isOptimal hv hB).1 hx
    obtain ⟨he, hpr⟩ := hyo.dual_unique hd' hv hB
    rw [he] at hpr hd'
    refine ⟨hpr, fun i => ?_⟩
    have hk' := hxo'.isKKT_of_isDualOptimal hd' hv hB
    have hne : ∀ᵐ θ ∂interval 0 1, ∀ k, θ ≠ a k :=
      ae_all_iff.2 fun k => ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    filter_upwards [hpr, hk'.ae_sum_eq hxo'.feasible hd'.feasible,
      ae_all_iff.2 fun j => hk'.ae_eq hv.integrable hxo'.feasible hd'.feasible j, hne,
      ae_mem_Ioo 0 1] with θ h3 h4 h5 h6 h7
    obtain ⟨k, hk1, hk2⟩ := exists_piece a (θ := θ) (ha0 ▸ h7.1.le) (ha1 ▸ h7.2.le)
    have hin : θ ∈ Set.Ioo (a k.castSucc) (a k.succ) :=
      ⟨lt_of_le_of_ne hk1 (h6 _).symm, lt_of_le_of_ne hk2 (h6 _)⟩
    have hz (j) (hj : j ≠ k) : x j θ = 0 := by
      by_contra hne
      have := hlt k j hj θ hin
      rw [← h5 j hne, h3, hmax k θ ⟨hk1, hk2⟩] at this
      exact absurd this (lt_irrefl _)
    have hp0 : p θ ≠ 0 := by
      rw [h3, hmax k θ ⟨hk1, hk2⟩]
      exact (mul_pos (hβ0 k) (hpos k h7)).ne'
    have hsum := h4 hp0
    rw [sum_eq_single k (fun j _ hj => hz j hj) (by simp)] at hsum
    by_cases hik : i = k
    · subst hik
      rw [hsum]
      exact (Set.indicator_of_mem (s := P i) ⟨hk1, hk2⟩ (1 : ℝ → ℝ)).symm
    · rw [hz i hik]
      refine (Set.indicator_of_notMem (s := P i) (fun hmem => ?_) (1 : ℝ → ℝ)).symm
      have h8 := hlt k i hik θ hin
      rw [← hmax i θ hmem, ← hmax k θ ⟨hk1, hk2⟩] at h8
      exact absurd h8 (lt_irrefl _)

end ExperimentLib.GaoKroer
