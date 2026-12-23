/-
Definitions 4 and 5 of Johari, Pekelis & Walsh (arXiv:1512.04922v3) as first hitting times, and
Theorems 5 and 6 with the events written in terms of them.

* `firstEq N r`, `firstGt N r`: the first times a counting process `N` equals `r` and exceeds `r`
  (`T_r` and `T_r^+`). `window N T r = {T_r ≤ T < T_r^+, T < ∞}`.
* `bhCount c p`: the step-up count `R_n^BH`. `othersCount c J p i v`: the number of experiments
  other than `i` in `J ∪ S_n^BH` when `p_n^i` is replaced by `v`.
* `looWindow` (**Definition 4**) and `othersWindow` (**Definition 5**): the events
  `(T_r)_0^{−i} ≤ T < (T_r^+)_0^{−i}` and `(T_r)_v^{−i,J} ≤ T < (T_r^+)_v^{−i,J}`, on `T < ∞`.
* `hitBy p T t = {T^i ≤ T < ∞}` with `T^i = inf {n : p_n ≤ t}` (`pTest p t`).
* `looWindow_eq_hitCountZero`, `othersWindow_eq_selCountEvent`, `hitBy_eq_hitLe`: for p-values
  nonincreasing in `n` these events are the ones read at time `T`. Without that they differ, and
  Theorem 5 is false with the hitting-time events (`MultipleCounterexamples.lean`).
* `bhi_fdr_hitting` (**Theorem 5**) and `fcr_hitting` (**Theorem 6** with counts `r − 1`): the
  bounds with the hitting-time events, for nonincreasing p-values.
-/
module

public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.AlwaysValid
public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.FCR

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace JohariKoomenPekelisWalsh

open Statistics.Sequential

variable {m : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}

/-! ### First hitting times of a count -/

/-- `T_r = inf {n : N_n = r}`, with `inf ∅ = ∞`. -/
noncomputable def firstEq (N : ℕ → Ω → ℕ) (r : ℕ) : Ω → WithTop ℕ := hittingAfter N {r} 0

/-- `T_r^+ = inf {n : N_n > r}`, with `inf ∅ = ∞`. -/
noncomputable def firstGt (N : ℕ → Ω → ℕ) (r : ℕ) : Ω → WithTop ℕ := hittingAfter N (Set.Ioi r) 0

/-- The event `{T_r ≤ T < T_r^+, T < ∞}`. -/
def window (N : ℕ → Ω → ℕ) (T : Ω → WithTop ℕ) (r : ℕ) : Set Ω :=
  {ω | firstEq N r ω ≤ T ω ∧ T ω < firstGt N r ω ∧ T ω < ⊤}

/-- The event `{T' ≤ T < ∞}` for `T' = inf {n : p_n ≤ t}`. With `t = αr/m` this is
`{T_r^i ≤ T < ∞}`. -/
def hitBy (p : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (t : ℝ) : Set Ω :=
  {ω | pTest p t ω ≤ T ω ∧ T ω < ⊤}

lemma firstEq_le_iff (N : ℕ → Ω → ℕ) (r n : ℕ) (ω : Ω) :
    firstEq N r ω ≤ n ↔ ∃ k ≤ n, N k ω = r :=
  (hittingAfter_le_iff (u := N) (s := {r}) (n := 0) (i := n) (ω := ω)).trans (by simp)

lemma lt_firstGt_iff (N : ℕ → Ω → ℕ) (r n : ℕ) (ω : Ω) :
    (n : WithTop ℕ) < firstGt N r ω ↔ ∀ k ≤ n, N k ω ≤ r := by
  rw [← not_le]
  refine (not_congr (hittingAfter_le_iff (u := N) (s := Set.Ioi r) (n := 0) (i := n)
    (ω := ω))).trans ?_
  simp

lemma pTest_le_iff (p : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) :
    pTest p t ω ≤ n ↔ ∃ k ≤ n, p k ω ≤ t :=
  (hittingAfter_le_iff (u := p) (s := Set.Iic t) (n := 0) (i := n) (ω := ω)).trans (by simp)

/-- At `T = n` the event `{T_r ≤ T < T_r^+}` says that the count has equaled `r` by time `n` and
has never exceeded it. -/
lemma mem_window_iff (N : ℕ → Ω → ℕ) (T : Ω → WithTop ℕ) (r : ℕ) (ω : Ω) :
    ω ∈ window N T r ↔
      ∃ n : ℕ, T ω = n ∧ (∃ k ≤ n, N k ω = r) ∧ ∀ k ≤ n, N k ω ≤ r := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 h3.ne
    rw [← hn] at h1 h2
    exact ⟨n, hn.symm, (firstEq_le_iff N r n ω).1 h1, (lt_firstGt_iff N r n ω).1 h2⟩
  · rintro ⟨n, hn, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hn]; exact (firstEq_le_iff N r n ω).2 h1
    · rw [hn]; exact (lt_firstGt_iff N r n ω).2 h2
    · rw [hn]; exact WithTop.coe_lt_top n

lemma mem_hitBy_iff (p : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (t : ℝ) (ω : Ω) :
    ω ∈ hitBy p T t ↔ ∃ n : ℕ, T ω = n ∧ ∃ k ≤ n, p k ω ≤ t := by
  constructor
  · rintro ⟨h1, h3⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 h3.ne
    rw [← hn] at h1
    exact ⟨n, hn.symm, (pTest_le_iff p t n ω).1 h1⟩
  · rintro ⟨n, hn, h1⟩
    refine ⟨?_, ?_⟩
    · rw [hn]; exact (pTest_le_iff p t n ω).2 h1
    · rw [hn]; exact WithTop.coe_lt_top n

/-- For a count nondecreasing in `n`, `{T_r ≤ T < T_r^+, T < ∞} = {T < ∞, N_T = r}`. -/
lemma mem_window_iff_of_monotone {N : ℕ → Ω → ℕ} {ω : Ω} (hN : Monotone fun n => N n ω)
    (T : Ω → WithTop ℕ) (r : ℕ) : ω ∈ window N T r ↔ ∃ n : ℕ, T ω = n ∧ N n ω = r := by
  rw [mem_window_iff]
  refine exists_congr fun n => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨k, hk, h1⟩, h2⟩
    exact le_antisymm (h2 n le_rfl) (h1.symm.trans_le (hN hk))
  · intro h
    exact ⟨⟨n, le_rfl, h⟩, fun k hk => (hN hk).trans h.le⟩

/-- For a p-value nonincreasing in `n`, `{T_r^i ≤ T < ∞} = {T < ∞, p_T ≤ t}`. -/
lemma hitBy_eq_hitLe {p : ℕ → Ω → ℝ} (hp : ∀ ω, Antitone fun n => p n ω) (T : Ω → WithTop ℕ)
    (t : ℝ) : hitBy p T t = hitLe p T t := by
  ext ω
  rw [mem_hitBy_iff]
  refine exists_congr fun n => and_congr_right fun _ => ⟨?_, fun h => ⟨n, le_rfl, h⟩⟩
  rintro ⟨k, hk, h⟩
  exact (hp ω hk).trans h

/-! ### Definitions 4 and 5 -/

/-- The step-up count process `R_n^BH`; `firstEq (bhCount c p) r` is `T_r` and
`firstGt (bhCount c p) r` is `T_r^+`. -/
noncomputable def bhCount (c : ℕ → ℝ) (p : Fin m → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  stepUpR c fun j => p j n ω

/-- The number of experiments other than `i` in `J ∪ S_n^BH` when the p-value of `i` is replaced
by `v`: `|((S_n^BH)_v^{−i} ∪ J) \ i|`. -/
noncomputable def othersCount (c : ℕ → ℝ) (J : Finset (Fin m)) (p : Fin m → ℕ → Ω → ℝ)
    (i : Fin m) (v : ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  ((J ∪ stepUpRej c (Function.update (fun j => p j n ω) i v)).erase i).card

/-- **Definition 5.** The event `(T_r)_v^{−i,J} ≤ T < (T_r^+)_v^{−i,J}`, `T < ∞`, where
`(T_r)_v^{−i,J}` and `(T_r^+)_v^{−i,J}` are the first times that exactly `r` and more than `r`
experiments other than `i` are selected, with the p-value of `i` set to `v ∈ {0, 1}`. -/
noncomputable def othersWindow (c : ℕ → ℝ) (J : Finset (Fin m))
    (p : Fin m → ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (i : Fin m) (v : ℝ) (r : ℕ) : Set Ω :=
  window (othersCount c J p i v) T r

/-- **Definition 4.** The event `(T_r)_0^{−i} ≤ T < (T_r^+)_0^{−i}`, `T < ∞`, where `(T_r)_0^{−i}`
and `(T_r^+)_0^{−i}` are the first times that the modified procedure on the hypotheses other than
`i` rejects exactly `r` and more than `r` of them. -/
noncomputable def looWindow (c : ℕ → ℝ) (p : Fin m → ℕ → Ω → ℝ) (T : Ω → WithTop ℕ)
    (i : Fin m) (r : ℕ) : Set Ω :=
  othersWindow c ∅ p T i 0 r

/-! ### Monotonicity in the p-values -/

/-- Smaller p-values give a larger step-up count. -/
lemma stepUpR_anti (c : ℕ → ℝ) {q q' : Fin m → ℝ} (h : ∀ j, q' j ≤ q j) :
    stepUpR c q ≤ stepUpR c q' := by
  refine le_stepUpR c q' (stepUpR_le c q) ((stepUpR_spec c q).trans ?_)
  refine card_le_card fun j hj => ?_
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact (h j).trans hj

/-- Smaller p-values give a larger rejection set. -/
lemma stepUpRej_anti {c : ℕ → ℝ} (hc : Monotone c) {q q' : Fin m → ℝ} (h : ∀ j, q' j ≤ q j) :
    stepUpRej c q ⊆ stepUpRej c q' := fun j hj =>
  mem_filter.2 ⟨mem_univ _, ((h j).trans (mem_filter.1 hj).2).trans (hc (stepUpR_anti c h))⟩

lemma othersCount_mono {c : ℕ → ℝ} (hc : Monotone c) (J : Finset (Fin m))
    {p : Fin m → ℕ → Ω → ℝ} {ω : Ω} (hp : ∀ j, Antitone fun n => p j n ω) (i : Fin m) (v : ℝ) :
    Monotone fun n => othersCount c J p i v n ω := by
  intro n n' hn
  refine card_le_card (erase_subset_erase i (union_subset_union_right (stepUpRej_anti hc ?_)))
  intro j
  by_cases hj : j = i
  · subst hj; simp
  · simpa [Function.update_of_ne hj] using hp j hn

/-! ### The events at time `T` -/

lemma mem_stepUpRej_update_zero {c : ℕ → ℝ} (hc0 : ∀ k, 0 ≤ c k) (q : Fin m → ℝ) (i : Fin m) :
    i ∈ stepUpRej c (Function.update q i 0) := by
  simp [stepUpRej, hc0]

/-- If `i` is selected, `r − 1` others are selected iff `r` are selected in all. -/
lemma card_erase_eq_iff {S : Finset (Fin m)} {i : Fin m} (hi : i ∈ S) {r : ℕ} (hr : 1 ≤ r) :
    (S.erase i).card = r - 1 ↔ S.card = r := by
  rw [card_erase_of_mem hi]
  have := card_pos.2 ⟨i, hi⟩
  omega

/-- For nonincreasing p-values the event of Definition 4 with `r − 1` is `hitCountZero` with
`r`. -/
lemma looWindow_eq_hitCountZero {c : ℕ → ℝ} (hc : Monotone c) (hc0 : ∀ k, 0 ≤ c k)
    {p : Fin m → ℕ → Ω → ℝ} (hp : ∀ j ω, Antitone fun n => p j n ω) (T : Ω → WithTop ℕ)
    (i : Fin m) {r : ℕ} (hr : 1 ≤ r) : looWindow c p T i (r - 1) = hitCountZero c p T i r := by
  ext ω
  rw [looWindow, othersWindow,
    mem_window_iff_of_monotone (othersCount_mono hc ∅ (fun j => hp j ω) i 0)]
  refine exists_congr fun n => and_congr_right fun _ => ?_
  rw [othersCount, empty_union, card_erase_eq_iff (mem_stepUpRej_update_zero hc0 _ i) hr,
    stepUp_card hc]

/-- For nonincreasing p-values the event of Definition 5 with `r − 1` is `selCountEvent` at `T`
with `r`, when `i` is selected: for `v = 0`, or if `i ∈ J`. -/
lemma othersWindow_eq_selCountEvent {c : ℕ → ℝ} (hc : Monotone c) (hc0 : ∀ k, 0 ≤ c k)
    (J : Finset (Fin m)) {p : Fin m → ℕ → Ω → ℝ} (hp : ∀ j ω, Antitone fun n => p j n ω)
    (T : Ω → WithTop ℕ) (i : Fin m) {v : ℝ} (hv : v = 0 ∨ i ∈ J) {r : ℕ} (hr : 1 ≤ r) :
    othersWindow c J p T i v (r - 1) =
      selCountEvent c J {ω | T ω ≠ ⊤} (fun ω j => stoppedValue (p j) T ω) i v r := by
  ext ω
  rw [othersWindow, mem_window_iff_of_monotone (othersCount_mono hc J (fun j => hp j ω) i v)]
  have hi : ∀ q : Fin m → ℝ, i ∈ J ∪ stepUpRej c (Function.update q i v) := by
    intro q
    rcases hv with rfl | h
    · exact mem_union_right _ (mem_stepUpRej_update_zero hc0 q i)
    · exact mem_union_left _ h
  simp only [othersCount, card_erase_eq_iff (hi _) hr, selCountEvent, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, h⟩
    have hsv : (fun j => stoppedValue (p j) T ω) = fun j => p j n ω := by
      funext j
      exact congrArg (fun t : WithTop ℕ => p j t.untopA ω) hn
    rw [hsv]
    exact ⟨by rw [hn]; exact WithTop.coe_ne_top, h⟩
  · rintro ⟨hne, h⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
    have hsv : (fun j => stoppedValue (p j) T ω) = fun j => p j n ω := by
      funext j
      exact congrArg (fun t : WithTop ℕ => p j t.untopA ω) hn.symm
    rw [hsv] at h
    exact ⟨n, hn.symm, h⟩

/-! ### Theorems 5 and 6 with hitting-time events -/

/-- **Theorem 5 for p-values nonincreasing in `n`**, with the paper's hitting-time events. If
every true null outside `I` satisfies
`∑_{r=1}^m P((T_{r−1})_0^{−i} ≤ T < (T_{r−1}^+)_0^{−i} | T_r^i ≤ T, T < ∞) ≤ 1`, then BH-I at `T`
has `FDR ≤ α(m₀/m + |I| ∑_{k=2}^m k⁻¹/m)`. The paper does not state the monotonicity, and the
bound is false without it (`Counterexamples.thm5_hitting_fails`). -/
theorem bhi_fdr_hitting [IsFiniteMeasure μ] (hm : 0 < m) (p : Fin m → ℕ → Ω → ℝ)
    (N₀ I : Finset (Fin m)) (hI : I ⊆ N₀) (hadp : ∀ j, Adapted 𝒢 (p j))
    (hp : ∀ i ∈ N₀, IsAlwaysValidPValue 𝒢 μ (p i)) (hanti : ∀ j ω, Antitone fun n => p j n ω)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime 𝒢 T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hcond : ∀ i ∈ N₀ \ I, ∑ r ∈ Icc 1 m,
      μ[looWindow (fun k => α / m * k) p T i (r - 1) | hitBy (p i) T (α / m * r)] ≤ 1) :
    stepUpFDR μ (fun k => α / m * k) N₀ p T ≤
      ENNReal.ofReal (α * (N₀.card / m + I.card * (harm m - 1) / m)) := by
  have hβ0 : 0 ≤ α / m := by positivity
  have hc : Monotone fun k : ℕ => α / m * k := fun a b h =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast h) hβ0
  refine bhi_fdr_sequential' hm p N₀ I hI hadp hp T hT hα0 hα1 fun i hi => ?_
  refine le_of_eq_of_le (sum_congr rfl fun r hr => ?_) (hcond i hi)
  rw [looWindow_eq_hitCountZero hc (fun k => by positivity) hanti T i (mem_Icc.1 hr).1,
    hitBy_eq_hitLe (hanti i)]

/-- **Theorem 6 for p-values nonincreasing in `n`**, with the paper's hitting-time events and the
count of the other selected experiments equal to `r − 1`. The paper prints `r`, with which the
bound is false (`Counterexamples.thm6_printed_fails`). -/
theorem fcr_hitting [IsFiniteMeasure μ] (hm : 0 < m) (p g : Fin m → ℕ → Ω → ℝ)
    (J : Finset (Fin m)) (hadp : ∀ j, Adapted 𝒢 (p j)) (hp1 : ∀ j n ω, p j n ω ≤ 1)
    (hg : ∀ i, IsAlwaysValidPValue 𝒢 μ (g i)) (hpanti : ∀ j ω, Antitone fun n => p j n ω)
    (hganti : ∀ j ω, Antitone fun n => g j n ω) (T : Ω → WithTop ℕ) (hT : IsStoppingTime 𝒢 T)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hcond0 : ∀ i, ∑ r ∈ Icc 1 m,
      μ[othersWindow (fun k => α / m * k) J p T i 0 (r - 1) | hitBy (g i) T (α / m * r)] ≤ 1)
    (hcond1 : ∀ i ∈ J, ∑ r ∈ Icc 1 m,
      μ[othersWindow (fun k => α / m * k) J p T i 1 (r - 1) | hitBy (g i) T (α / m * r)] ≤ 1) :
    fcrOn μ (fun k => α / m * k) J {ω | T ω ≠ ⊤} (fun ω j => stoppedValue (p j) T ω)
      (fun i r => hitLe (g i) T (α / m * r)) ≤ ENNReal.ofReal (α * (1 + J.card / m)) := by
  have hβ0 : 0 ≤ α / m := by positivity
  have hc : Monotone fun k : ℕ => α / m * k := fun a b h =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast h) hβ0
  have hc0 : ∀ k : ℕ, 0 ≤ α / m * k := fun k => by positivity
  refine fcr_sequential hm p g J hadp hp1 hg T hT hα0 hα1 (fun i => ?_) (fun i hi => ?_)
  · refine le_of_eq_of_le (sum_congr rfl fun r hr => ?_) (hcond0 i)
    rw [othersWindow_eq_selCountEvent hc hc0 J hpanti T i (Or.inl rfl) (mem_Icc.1 hr).1,
      hitBy_eq_hitLe (hganti i)]
  · refine le_of_eq_of_le (sum_congr rfl fun r hr => ?_) (hcond1 i hi)
    rw [othersWindow_eq_selCountEvent hc hc0 J hpanti T i (Or.inr hi) (mem_Icc.1 hr).1,
      hitBy_eq_hitLe (hganti i)]

end JohariKoomenPekelisWalsh
end ExperimentLib
