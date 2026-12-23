/-
False coverage rate of BH-corrected confidence intervals (Johari, Pekelis & Walsh,
arXiv:1512.04922v3, §7, Theorems 4 and 6).

BH-I at level `α` rejects `S` with `R = |S|`. The corrected interval of experiment `i` has level
`1 − Rα/m` if `i ∈ S` and `1 − (R + 1)α/m` otherwise. The user looks at the experiments
`J ∪ S` for a fixed set `J` of size `j`. The claim is `FCR ≤ α(1 + j/m)`.

* `fcrIndex`, `fcp`: the level index of the corrected interval and the false coverage
  proportion `#{i ∈ J ∪ S : θ^i ∉ C̃I^i} / max(|J ∪ S|, 1)`. Non-coverage is a set `nc` of pairs
  `(i, r)`: the level-`(1 − αr/m)` interval of `i` misses the truth.
* `fcp_le`: the deterministic step of both proofs. With nested intervals,
  `FCP ≤ ∑_{i ∉ J} t₀(i) + ∑_{i ∈ J} (t₀(i) + t₁(i))`, where
  `t_v(i) = ∑_r r⁻¹ 1{|J ∪ S(q with q_i := v)| = r, (i, r) ∈ nc}`. It uses the two
  leave-one-out lemmas: the rejection set is the one with `q_i = 0` if `i` is rejected and the
  one with `q_i = 1` if not.
* `fcr_le_of_cond`: `FCR ≤ α(1 + j/m)` on an event `D`, when the level-`(1 − αr/m)` interval
  misses with probability at most `αr/m` and the conditional sums
  `∑_r P(|J ∪ S(q_i := v)| = r | interval r of i misses)` are at most `1`.
* `fcr_fixed_horizon` (**Theorem 4**): with fixed-horizon p-values and intervals, the conditional
  sums are at most `1` when the non-coverage events of experiment `i` are independent of the
  other experiments' p-values.
* `fcr_sequential` (**Theorem 6**, corrected): at a stopping time `T`, with the conditions
  (16)–(17) as hypotheses, their events read at `T` and with `r − 1` other experiments
  selected. Here the interval of `i` at level `1 − s` is `{θ : p^{i,θ}_n > s}`
  (Proposition 1), so it misses the truth iff the always valid p-value `g i` of the true
  parameter is at most `s`.
-/
module

public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.BHI

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace JohariKoomenPekelisWalsh

open Statistics.Sequential

variable {m : ℕ}

/-! ### The deterministic step -/

/-- Index of the corrected interval of hypothesis `i`: `R` if it is rejected, `R + 1` if not.
The interval has level `1 − c (fcrIndex c q i)`. -/
noncomputable def fcrIndex (c : ℕ → ℝ) (q : Fin m → ℝ) (i : Fin m) : ℕ :=
  if i ∈ stepUpRej c q then stepUpR c q else stepUpR c q + 1

/-- The false coverage proportion of the corrected intervals under the selection rule
`J ∪ S^BH`. `nc` is the set of pairs `(i, r)` such that the interval of `i` at level `1 − c r`
misses the truth. -/
noncomputable def fcp (c : ℕ → ℝ) (J : Finset (Fin m)) (q : Fin m → ℝ) (nc : Set (Fin m × ℕ)) :
    ℝ :=
  (∑ i ∈ J ∪ stepUpRej c q, nc.indicator (fun _ => (1 : ℝ)) (i, fcrIndex c q i)) /
    max ((J ∪ stepUpRej c q).card : ℝ) 1

/-- The term of hypothesis `i` in the bound:
`∑_{r=1}^m r⁻¹ 1{|J ∪ S(q)| = r, (i, r) ∈ nc}`. -/
noncomputable def fcrTerm (c : ℕ → ℝ) (J : Finset (Fin m)) (q : Fin m → ℝ)
    (nc : Set (Fin m × ℕ)) (i : Fin m) : ℝ :=
  ∑ r ∈ Icc 1 m,
    if (J ∪ stepUpRej c q).card = r then nc.indicator (fun _ => 1 / (r : ℝ)) (i, r) else 0

lemma fcrTerm_nonneg (c : ℕ → ℝ) (J : Finset (Fin m)) (q : Fin m → ℝ) (nc : Set (Fin m × ℕ))
    (i : Fin m) : 0 ≤ fcrTerm c J q nc i := by
  refine sum_nonneg fun r _ => ?_
  split_ifs
  · exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · exact le_rfl

/-- If `|J ∪ S(q)| = ρ ∈ [1, m]` and `(i, ρ) ∈ nc`, the term of `i` is at least `1/ρ`. -/
lemma le_fcrTerm {c : ℕ → ℝ} {J : Finset (Fin m)} {q : Fin m → ℝ} {nc : Set (Fin m × ℕ)}
    {i : Fin m} {ρ : ℕ} (hρ : ρ ∈ Icc 1 m) (hcard : (J ∪ stepUpRej c q).card = ρ)
    (hnc : (i, ρ) ∈ nc) : 1 / (ρ : ℝ) ≤ fcrTerm c J q nc i := by
  have hterm : (if (J ∪ stepUpRej c q).card = ρ then
      nc.indicator (fun _ => 1 / (ρ : ℝ)) (i, ρ) else 0) = 1 / (ρ : ℝ) := by
    rw [ite_eq_left hcard, Set.indicator_of_mem hnc]
  rw [← hterm]
  refine single_le_sum (f := fun r : ℕ => if (J ∪ stepUpRej c q).card = r then
      nc.indicator (fun _ => 1 / (r : ℝ)) (i, r) else 0) (fun r _ => ?_) hρ
  split_ifs
  · exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · exact le_rfl

/-- **The deterministic step of Theorems 4 and 6.** With nested intervals (`nc` upward closed in
the level index) and p-values at most `1`,
`FCP ≤ ∑_{i ∉ J} t₀(i) + ∑_{i ∈ J} (t₀(i) + t₁(i))`, where `t_v(i)` is `fcrTerm` for the
p-values with `q i` replaced by `v`. -/
theorem fcp_le {c : ℕ → ℝ} (hc : Monotone c) (hc0 : ∀ k, 0 ≤ c k) (J : Finset (Fin m))
    (q : Fin m → ℝ) (hq1 : ∀ i, q i ≤ 1) (nc : Set (Fin m × ℕ))
    (hnc : ∀ i r r', r ≤ r' → (i, r) ∈ nc → (i, r') ∈ nc) :
    fcp c J q nc ≤ ∑ i ∈ Jᶜ, fcrTerm c J (Function.update q i 0) nc i +
      ∑ i ∈ J, (fcrTerm c J (Function.update q i 0) nc i +
        fcrTerm c J (Function.update q i 1) nc i) := by
  classical
  set g : Fin m → ℝ := fun i => if i ∈ J then
    fcrTerm c J (Function.update q i 0) nc i + fcrTerm c J (Function.update q i 1) nc i
    else fcrTerm c J (Function.update q i 0) nc i with hg
  have hg0 : ∀ i, 0 ≤ g i := by
    intro i
    simp only [hg]
    split_ifs
    · exact add_nonneg (fcrTerm_nonneg _ _ _ _ _) (fcrTerm_nonneg _ _ _ _ _)
    · exact fcrTerm_nonneg _ _ _ _ _
  have hRHS : ∑ i ∈ Jᶜ, fcrTerm c J (Function.update q i 0) nc i +
      ∑ i ∈ J, (fcrTerm c J (Function.update q i 0) nc i +
        fcrTerm c J (Function.update q i 1) nc i) = ∑ i, g i := by
    rw [← sum_compl_add_sum J g]
    congr 1
    · exact sum_congr rfl fun i hi => by simp only [hg, ite_eq_right (mem_compl.1 hi)]
    · exact sum_congr rfl fun i hi => by simp only [hg, ite_eq_left hi]
  rw [hRHS]
  unfold fcp
  rcases (J ∪ stepUpRej c q).eq_empty_or_nonempty with hS | hS
  · rw [hS]
    simp only [sum_empty, zero_div]
    exact sum_nonneg fun i _ => hg0 i
  set ρ := (J ∪ stepUpRej c q).card with hρdef
  have hρ1 : 1 ≤ ρ := card_pos.2 hS
  have hρm : ρ ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin m)
  have hρ' : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
  have hρmem : ρ ∈ Icc 1 m := mem_Icc.2 ⟨hρ1, hρm⟩
  have hcardS := stepUp_card hc q
  have hkey : ∀ i ∈ J ∪ stepUpRej c q,
      nc.indicator (fun _ => (1 : ℝ)) (i, fcrIndex c q i) / ρ ≤ g i := by
    intro i hi
    by_cases hnci : (i, fcrIndex c q i) ∈ nc
    · rw [Set.indicator_of_mem hnci]
      by_cases hiS : i ∈ stepUpRej c q
      · -- rejected: the rejection set is the one with `q i = 0`
        have hidx : fcrIndex c q i ≤ ρ := by
          simp only [fcrIndex, ite_eq_left hiS, ← hcardS]
          exact card_le_card subset_union_right
        have hmem := hnc i _ _ hidx hnci
        have hS0 := (stepUpRej_update_zero hc hc0 q hiS).2
        have hle : 1 / (ρ : ℝ) ≤ fcrTerm c J (Function.update q i 0) nc i :=
          le_fcrTerm hρmem (by rw [hS0]) hmem
        simp only [hg]
        split_ifs
        · linarith [fcrTerm_nonneg c J (Function.update q i 1) nc i]
        · exact hle
      · -- selected but not rejected: `i ∈ J`, and the rejection set is the one with `q i = 1`
        have hiJ : i ∈ J := (mem_union.1 hi).resolve_right hiS
        have hidx : fcrIndex c q i ≤ ρ := by
          simp only [fcrIndex, ite_eq_right hiS, ← hcardS, ← card_insert_of_notMem hiS]
          exact card_le_card (insert_subset hi subset_union_right)
        have hmem := hnc i _ _ hidx hnci
        have hS1 := (stepUpRej_update_one q (hq1 i) hiS).2
        have hle : 1 / (ρ : ℝ) ≤ fcrTerm c J (Function.update q i 1) nc i :=
          le_fcrTerm hρmem (by rw [hS1]) hmem
        simp only [hg, ite_eq_left hiJ]
        linarith [fcrTerm_nonneg c J (Function.update q i 0) nc i]
    · rw [Set.indicator_of_notMem hnci, zero_div]
      exact hg0 i
  rw [max_eq_left hρ', sum_div]
  exact (sum_le_sum hkey).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hg0 i)

/-! ### Measurability of the selection count -/

lemma measurableSet_stepUpRej_eq (c : ℕ → ℝ) (S₀ : Finset (Fin m)) :
    MeasurableSet {q : Fin m → ℝ | stepUpRej c q = S₀} := by
  have h : {q : Fin m → ℝ | stepUpRej c q = S₀} = ⋃ R ∈ range (m + 1),
      ({q | stepUpR c q = R} ∩ ⋂ i : Fin m, {q : Fin m → ℝ | q i ≤ c R ↔ i ∈ S₀}) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, mem_range,
      exists_prop]
    constructor
    · intro hq
      refine ⟨stepUpR c q, Nat.lt_succ_of_le (stepUpR_le c q), rfl, fun i => ?_⟩
      rw [← hq]
      simp [stepUpRej]
    · rintro ⟨R, -, rfl, hi⟩
      ext i
      simp [stepUpRej, hi i]
  rw [h]
  refine Finset.measurableSet_biUnion _ fun R _ => (measurableSet_stepUpR_eq c R).inter
    (MeasurableSet.iInter fun i => ?_)
  have hle : MeasurableSet {q : Fin m → ℝ | q i ≤ c R} :=
    measurableSet_le (measurable_pi_apply i) measurable_const
  by_cases hi : i ∈ S₀
  · have h1 : {q : Fin m → ℝ | q i ≤ c R ↔ i ∈ S₀} = {q | q i ≤ c R} := by
      ext q
      simp [hi]
    rw [h1]
    exact hle
  · have h1 : {q : Fin m → ℝ | q i ≤ c R ↔ i ∈ S₀} = {q | q i ≤ c R}ᶜ := by
      ext q
      simp [hi]
    rw [h1]
    exact hle.compl

lemma measurableSet_selCard (c : ℕ → ℝ) (J : Finset (Fin m)) (r : ℕ) :
    MeasurableSet {q : Fin m → ℝ | (J ∪ stepUpRej c q).card = r} := by
  classical
  have h : {q : Fin m → ℝ | (J ∪ stepUpRej c q).card = r} =
      ⋃ S₀ ∈ (univ : Finset (Finset (Fin m))).filter (fun S₀ => (J ∪ S₀).card = r),
        {q : Fin m → ℝ | stepUpRej c q = S₀} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_univ, true_and, exists_prop,
      exists_eq_right']
  rw [h]
  exact Finset.measurableSet_biUnion _ fun S₀ _ => measurableSet_stepUpRej_eq c S₀

lemma measurable_update_const (i : Fin m) (v : ℝ) :
    Measurable fun q : Fin m → ℝ => Function.update q i v := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases hj : j = i
  · subst hj
    simp
  · simpa [Function.update_of_ne hj] using measurable_pi_apply j

/-! ### FCR under the conditional-sum conditions -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}

/-- The FCR of the corrected intervals on the event `D`: `E[FCP; D]`. `q ω` are the p-values
and `N i r` is the event that the level-`(1 − c r)` interval of `i` misses the truth. -/
noncomputable def fcrOn (μ : Measure Ω) (c : ℕ → ℝ) (J : Finset (Fin m)) (D : Set Ω)
    (q : Ω → Fin m → ℝ) (N : Fin m → ℕ → Set Ω) : ℝ≥0∞ :=
  ∫⁻ ω, D.indicator
    (fun ω => ENNReal.ofReal (fcp c J (q ω) {x : Fin m × ℕ | ω ∈ N x.1 x.2})) ω ∂μ

/-- The event `{ω ∈ D : |J ∪ S^BH(q with q_i := v)| = r}`: `r` experiments would be selected if
the p-value of `i` were `v`. -/
def selCountEvent (c : ℕ → ℝ) (J : Finset (Fin m)) (D : Set Ω) (q : Ω → Fin m → ℝ) (i : Fin m)
    (v : ℝ) (r : ℕ) : Set Ω :=
  D ∩ {ω | (J ∪ stepUpRej c (Function.update (q ω) i v)).card = r}

/-- **FCR bound under the conditional-sum conditions.** On an event `D`, suppose the p-values
are at most `1`, the non-coverage events are nested in the level, the level-`(1 − αr/m)`
interval of `i` misses with probability at most `αr/m`, and
`∑_r P(|J ∪ S(q_i := 0)| = r | interval r of i misses) ≤ 1` for every `i`, with the same for
`q_i := 1` when `i ∈ J`. Then `FCR ≤ α(1 + |J|/m)`. -/
theorem fcr_le_of_cond [IsFiniteMeasure μ] (hm : 0 < m) {α : ℝ} (hα0 : 0 ≤ α)
    (J : Finset (Fin m)) (D : Set Ω) (q : Ω → Fin m → ℝ) (N : Fin m → ℕ → Set Ω)
    (hq1 : ∀ ω i, q ω i ≤ 1) (hNmono : ∀ i r r', r ≤ r' → N i r ⊆ N i r')
    (hND : ∀ i r, MeasurableSet (D ∩ N i r))
    (hA0 : ∀ i r, MeasurableSet (selCountEvent (fun k => α / m * k) J D q i 0 r))
    (hA1 : ∀ i r, MeasurableSet (selCountEvent (fun k => α / m * k) J D q i 1 r))
    (hcov : ∀ i, ∀ r ∈ Icc 1 m, μ (D ∩ N i r) ≤ ENNReal.ofReal (α / m * r))
    (hcond0 : ∀ i, ∑ r ∈ Icc 1 m,
      μ[selCountEvent (fun k => α / m * k) J D q i 0 r | D ∩ N i r] ≤ 1)
    (hcond1 : ∀ i ∈ J, ∑ r ∈ Icc 1 m,
      μ[selCountEvent (fun k => α / m * k) J D q i 1 r | D ∩ N i r] ≤ 1) :
    fcrOn μ (fun k => α / m * k) J D q N ≤ ENNReal.ofReal (α * (1 + J.card / m)) := by
  classical
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set c : ℕ → ℝ := fun k => α / m * k with hcdef
  have hβ0 : 0 ≤ α / m := by positivity
  have hc : Monotone c := fun a b h => mul_le_mul_of_nonneg_left (by exact_mod_cast h) hβ0
  have hc0 : ∀ k, 0 ≤ c k := fun k => by simp only [hcdef]; positivity
  -- the terms as sums of indicators
  set Tm : Fin m → ℝ → Ω → ℝ≥0∞ := fun i v ω => ∑ r ∈ Icc 1 m,
    Set.indicator (D ∩ N i r ∩ selCountEvent c J D q i v r)
      (fun _ => ENNReal.ofReal (1 / (r : ℝ))) ω with hTm
  have hterm : ∀ ω ∈ D, ∀ i v, ENNReal.ofReal
      (fcrTerm c J (Function.update (q ω) i v) {x : Fin m × ℕ | ω ∈ N x.1 x.2} i) = Tm i v ω := by
    intro ω hω i v
    simp only [hTm]
    unfold fcrTerm
    rw [ENNReal.ofReal_sum_of_nonneg fun r _ => by
      split_ifs
      · exact Set.indicator_nonneg (fun _ _ => by positivity) _
      · exact le_rfl]
    refine sum_congr rfl fun r _ => ?_
    have hmem : ω ∈ D ∩ N i r ∩ selCountEvent c J D q i v r ↔
        (J ∪ stepUpRej c (Function.update (q ω) i v)).card = r ∧ ω ∈ N i r := by
      constructor
      · rintro ⟨⟨-, h2⟩, -, h1⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨hω, h2⟩, hω, h1⟩
    by_cases h1 : (J ∪ stepUpRej c (Function.update (q ω) i v)).card = r
    · by_cases h2 : ω ∈ N i r
      · rw [ite_eq_left h1,
          Set.indicator_of_mem (show (i, r) ∈ {x : Fin m × ℕ | ω ∈ N x.1 x.2} from h2),
          Set.indicator_of_mem (hmem.2 ⟨h1, h2⟩)]
      · rw [ite_eq_left h1,
          Set.indicator_of_notMem (show (i, r) ∉ {x : Fin m × ℕ | ω ∈ N x.1 x.2} from h2),
          Set.indicator_of_notMem (fun hh => h2 (hmem.1 hh).2), ENNReal.ofReal_zero]
    · rw [ite_eq_right h1, Set.indicator_of_notMem (fun hh => h1 (hmem.1 hh).1),
        ENNReal.ofReal_zero]
  have hpt : ∀ ω, D.indicator
      (fun ω => ENNReal.ofReal (fcp c J (q ω) {x : Fin m × ℕ | ω ∈ N x.1 x.2})) ω ≤
      ∑ i ∈ Jᶜ, Tm i 0 ω + ∑ i ∈ J, (Tm i 0 ω + Tm i 1 ω) := by
    intro ω
    by_cases hω : ω ∈ D
    · rw [Set.indicator_of_mem hω]
      have hdet := fcp_le hc hc0 J (q ω) (hq1 ω) {x : Fin m × ℕ | ω ∈ N x.1 x.2}
        (fun i r r' hrr' h => hNmono i r r' hrr' h)
      refine (ENNReal.ofReal_le_ofReal hdet).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (sum_nonneg fun i _ => fcrTerm_nonneg _ _ _ _ _)
        (sum_nonneg fun i _ => add_nonneg (fcrTerm_nonneg _ _ _ _ _) (fcrTerm_nonneg _ _ _ _ _)),
        ENNReal.ofReal_sum_of_nonneg fun i _ => fcrTerm_nonneg _ _ _ _ _,
        ENNReal.ofReal_sum_of_nonneg fun i _ =>
          add_nonneg (fcrTerm_nonneg _ _ _ _ _) (fcrTerm_nonneg _ _ _ _ _)]
      congr 1
      · exact sum_congr rfl fun i _ => hterm ω hω i 0
      · refine sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_add (fcrTerm_nonneg _ _ _ _ _) (fcrTerm_nonneg _ _ _ _ _),
          hterm ω hω i 0, hterm ω hω i 1]
    · rw [Set.indicator_of_notMem hω]
      exact bot_le
  -- integrals of the terms
  have hTm0 : ∀ i, Measurable (Tm i 0) := fun i =>
    Finset.measurable_sum _ fun r _ => measurable_const.indicator ((hND i r).inter (hA0 i r))
  have hTm1 : ∀ i, Measurable (Tm i 1) := fun i =>
    Finset.measurable_sum _ fun r _ => measurable_const.indicator ((hND i r).inter (hA1 i r))
  have hI0 : ∀ i, ∫⁻ ω, Tm i 0 ω ∂μ ≤ ENNReal.ofReal (α / m) := by
    intro i
    simp only [hTm]
    rw [lintegral_finsetSum _ fun r _ =>
      measurable_const.indicator ((hND i r).inter (hA0 i r))]
    rw [sum_congr rfl fun r _ => lintegral_indicator_const ((hND i r).inter (hA0 i r)) _]
    exact sum_inv_mul_measure_inter_le hm (fun r => D ∩ N i r)
      (fun r => selCountEvent c J D q i 0 r) (hND i) (hcov i) (hcond0 i)
  have hI1 : ∀ i ∈ J, ∫⁻ ω, Tm i 1 ω ∂μ ≤ ENNReal.ofReal (α / m) := by
    intro i hi
    simp only [hTm]
    rw [lintegral_finsetSum _ fun r _ =>
      measurable_const.indicator ((hND i r).inter (hA1 i r))]
    rw [sum_congr rfl fun r _ => lintegral_indicator_const ((hND i r).inter (hA1 i r)) _]
    exact sum_inv_mul_measure_inter_le hm (fun r => D ∩ N i r)
      (fun r => selCountEvent c J D q i 1 r) (hND i) (hcov i) (hcond1 i hi)
  have hjm : J.card ≤ m := (card_le_univ J).trans_eq (Fintype.card_fin m)
  calc fcrOn μ c J D q N
      ≤ ∫⁻ ω, (∑ i ∈ Jᶜ, Tm i 0 ω + ∑ i ∈ J, (Tm i 0 ω + Tm i 1 ω)) ∂μ := lintegral_mono hpt
    _ = ∑ i ∈ Jᶜ, ∫⁻ ω, Tm i 0 ω ∂μ + ∑ i ∈ J, (∫⁻ ω, Tm i 0 ω ∂μ + ∫⁻ ω, Tm i 1 ω ∂μ) := by
        have hadd : ∀ i, Measurable fun ω => Tm i 0 ω + Tm i 1 ω := fun i =>
          (hTm0 i).add (hTm1 i)
        rw [lintegral_add_left (Finset.measurable_sum _ fun i _ => hTm0 i),
          lintegral_finsetSum _ fun i _ => hTm0 i, lintegral_finsetSum _ fun i _ => hadd i]
        congr 1
        exact sum_congr rfl fun i _ => lintegral_add_left (hTm0 i) _
    _ ≤ ∑ _i ∈ Jᶜ, ENNReal.ofReal (α / m) +
          ∑ _i ∈ J, (ENNReal.ofReal (α / m) + ENNReal.ofReal (α / m)) :=
        add_le_add (sum_le_sum fun i _ => hI0 i)
          (sum_le_sum fun i hi => add_le_add (hI0 i) (hI1 i hi))
    _ = ENNReal.ofReal (α * (1 + J.card / m)) := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_compl, Fintype.card_fin,
          ← ENNReal.ofReal_add hβ0 hβ0, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_natCast (n := J.card), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity), Nat.cast_sub hjm]
        congr 1
        field_simp
        ring

/-! ### Theorem 4: fixed horizon -/

/-- **Theorem 4** (fixed-horizon FCR). Let `P j` be fixed-horizon p-values (at most `1`) and
`N i r` the event that the level-`(1 − αr/m)` interval of experiment `i` misses its parameter,
with `P(N i r) ≤ αr/m` and `N i r` increasing in `r` (nested intervals). If each `N i r` is
independent of the other experiments' p-values, the BH-corrected intervals under the selection
rule `J ∪ S^BH` have `FCR ≤ α(1 + |J|/m)`. -/
theorem fcr_fixed_horizon [IsProbabilityMeasure μ] (hm : 0 < m) (P : Fin m → Ω → ℝ)
    (N : Fin m → ℕ → Set Ω) (J : Finset (Fin m)) (hP : ∀ j, Measurable (P j))
    (hP1 : ∀ j ω, P j ω ≤ 1) (hN : ∀ i r, MeasurableSet (N i r))
    (hNmono : ∀ i r r', r ≤ r' → N i r ⊆ N i r') {α : ℝ} (hα0 : 0 ≤ α)
    (hcov : ∀ i, ∀ r ∈ Icc 1 m, μ (N i r) ≤ ENNReal.ofReal (α / m * r))
    (hind : ∀ i r, ∀ B : Set (Fin m → ℝ), MeasurableSet B →
      μ (N i r ∩ (fun ω => Function.update (fun j => P j ω) i 0) ⁻¹' B) =
        μ (N i r) * μ ((fun ω => Function.update (fun j => P j ω) i 0) ⁻¹' B)) :
    fcrOn μ (fun k => α / m * k) J Set.univ (fun ω j => P j ω) N ≤
      ENNReal.ofReal (α * (1 + J.card / m)) := by
  set c : ℕ → ℝ := fun k => α / m * k with hcdef
  have hPm : Measurable fun ω => (fun j => P j ω) := measurable_pi_iff.2 hP
  have hupd : ∀ i v, Measurable fun ω => Function.update (fun j => P j ω) i v := fun i v =>
    (measurable_update_const i v).comp hPm
  -- the selection-count events are preimages under the others' p-values
  have hpre : ∀ i v r, selCountEvent c J Set.univ (fun ω j => P j ω) i v r =
      (fun ω => Function.update (fun j => P j ω) i 0) ⁻¹'
        ((fun q : Fin m → ℝ => Function.update q i v) ⁻¹'
          {q | (J ∪ stepUpRej c q).card = r}) := by
    intro i v r
    ext ω
    simp [selCountEvent, Function.update_idem]
  have hBmeas : ∀ i v r, MeasurableSet ((fun q : Fin m → ℝ => Function.update q i v) ⁻¹'
      {q | (J ∪ stepUpRej c q).card = r}) := fun i v r =>
    (measurableSet_selCard c J r).preimage (measurable_update_const i v)
  have hAmeas : ∀ i v r, MeasurableSet (selCountEvent c J Set.univ (fun ω j => P j ω) i v r) := by
    intro i v r
    rw [hpre]
    exact (hBmeas i v r).preimage (hupd i 0)
  -- independence turns each conditional sum into a sum of probabilities of disjoint events
  have hsum : ∀ i v, ∑ r ∈ Icc 1 m,
      μ[selCountEvent c J Set.univ (fun ω j => P j ω) i v r | Set.univ ∩ N i r] ≤ 1 := by
    intro i v
    calc ∑ r ∈ Icc 1 m,
          μ[selCountEvent c J Set.univ (fun ω j => P j ω) i v r | Set.univ ∩ N i r]
        ≤ ∑ r ∈ Icc 1 m, μ (selCountEvent c J Set.univ (fun ω j => P j ω) i v r) := by
          refine sum_le_sum fun r _ => ?_
          rw [Set.univ_inter, cond_apply (hN i r), hpre, hind i r _ (hBmeas i v r), ← mul_assoc]
          calc (μ (N i r))⁻¹ * μ (N i r) * μ _ ≤ 1 * μ _ := by
                gcongr
                exact ENNReal.inv_mul_le_one _
            _ = μ _ := one_mul _
      _ = μ (⋃ r ∈ Icc 1 m, selCountEvent c J Set.univ (fun ω j => P j ω) i v r) := by
          rw [measure_biUnion_finset (fun r _ r' _ hrr' => ?_) fun r _ => hAmeas i v r]
          refine Set.disjoint_left.2 fun ω h1 h2 => hrr' ?_
          exact h1.2.symm.trans h2.2
      _ ≤ 1 := prob_le_one
  refine fcr_le_of_cond hm hα0 J Set.univ (fun ω j => P j ω) N (fun ω i => hP1 i ω) hNmono
    (fun i r => by rw [Set.univ_inter]; exact hN i r) (fun i r => hAmeas i 0 r)
    (fun i r => hAmeas i 1 r) (fun i r hr => by rw [Set.univ_inter]; exact hcov i r hr)
    (fun i => hsum i 0) (fun i _ => hsum i 1)

/-! ### Theorem 6: at a stopping time -/

lemma measurableSet_selCountEvent_stopped (c : ℕ → ℝ) (J : Finset (Fin m))
    {p : Fin m → ℕ → Ω → ℝ} (hp : ∀ j, Adapted 𝒢 (p j)) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime 𝒢 T) (i : Fin m) (v : ℝ) (r : ℕ) :
    MeasurableSet (selCountEvent c J {ω | T ω ≠ ⊤} (fun ω j => stoppedValue (p j) T ω) i v r) := by
  have h : selCountEvent c J {ω | T ω ≠ ⊤} (fun ω j => stoppedValue (p j) T ω) i v r =
      ⋃ n : ℕ, ({ω | T ω = n} ∩ (fun ω => Function.update (fun j => p j n ω) i v) ⁻¹'
        {q | (J ∪ stepUpRej c q).card = r}) := by
    ext ω
    simp only [selCountEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_preimage]
    constructor
    · rintro ⟨hne, hcard⟩
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
      have hsv : (fun j => stoppedValue (p j) T ω) = fun j => p j n ω := by
        funext j
        exact congrArg (fun t : WithTop ℕ => p j t.untopA ω) hn.symm
      rw [hsv] at hcard
      exact ⟨n, hn.symm, hcard⟩
    · rintro ⟨n, hn, hcard⟩
      have hsv : (fun j => stoppedValue (p j) T ω) = fun j => p j n ω := by
        funext j
        exact congrArg (fun t : WithTop ℕ => p j t.untopA ω) hn
      rw [hsv]
      exact ⟨by rw [hn]; exact WithTop.coe_ne_top, hcard⟩
  rw [h]
  refine MeasurableSet.iUnion fun n => (𝒢.le n _ (hT.measurableSet_eq n)).inter ?_
  refine (measurableSet_selCard c J r).preimage ((measurable_update_const i v).comp
    (measurable_pi_iff.2 fun j => (hp j n).mono (𝒢.le n) le_rfl))

lemma hitLe_subset_ne_top (g : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (t : ℝ) :
    hitLe g T t ⊆ {ω | T ω ≠ ⊤} := by
  rintro ω ⟨n, hn, -⟩
  show T ω ≠ ⊤
  rw [hn]
  exact WithTop.coe_ne_top

/-- **Theorem 6** (sequential FCR). Let `p j` be the reported p-value processes (adapted, at
most `1`) and `g i` the always valid p-value process of the true parameter of experiment `i`, so
that the always valid interval `{θ : p^{i,θ}_n > s}` of Proposition 1 misses the truth at time
`n` iff `g i n ≤ s`. Let `T` be a stopping time such that, for every `i`,
`∑_r P(|J ∪ S_T(p^i := 0)| = r | T < ∞, g^i_T ≤ αr/m) ≤ 1`, and the same with `p^i := 1` for
`i ∈ J` (the paper's conditions (16)–(17), with the count of the other selected experiments
equal to `r − 1` as in its proof). Then the corrected intervals at `T` under the selection rule
`J ∪ S^BH_T` have `FCR ≤ α(1 + |J|/m)`. No independence is used. -/
theorem fcr_sequential [IsFiniteMeasure μ] (hm : 0 < m) (p g : Fin m → ℕ → Ω → ℝ)
    (J : Finset (Fin m)) (hadp : ∀ j, Adapted 𝒢 (p j)) (hp1 : ∀ j n ω, p j n ω ≤ 1)
    (hg : ∀ i, IsAlwaysValidPValue 𝒢 μ (g i)) (T : Ω → WithTop ℕ) (hT : IsStoppingTime 𝒢 T)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hcond0 : ∀ i, ∑ r ∈ Icc 1 m,
      μ[selCountEvent (fun k => α / m * k) J {ω | T ω ≠ ⊤}
        (fun ω j => stoppedValue (p j) T ω) i 0 r | hitLe (g i) T (α / m * r)] ≤ 1)
    (hcond1 : ∀ i ∈ J, ∑ r ∈ Icc 1 m,
      μ[selCountEvent (fun k => α / m * k) J {ω | T ω ≠ ⊤}
        (fun ω j => stoppedValue (p j) T ω) i 1 r | hitLe (g i) T (α / m * r)] ≤ 1) :
    fcrOn μ (fun k => α / m * k) J {ω | T ω ≠ ⊤} (fun ω j => stoppedValue (p j) T ω)
      (fun i r => hitLe (g i) T (α / m * r)) ≤ ENNReal.ofReal (α * (1 + J.card / m)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hβ0 : 0 ≤ α / m := by positivity
  have hβ1 : α / m * m ≤ 1 := by rw [div_mul_cancel₀ _ hm'.ne']; exact hα1
  have hDN : ∀ i r, {ω | T ω ≠ ⊤} ∩ hitLe (g i) T (α / m * r) = hitLe (g i) T (α / m * r) :=
    fun i r => Set.inter_eq_right.2 (hitLe_subset_ne_top _ _ _)
  refine fcr_le_of_cond hm hα0 J {ω | T ω ≠ ⊤} (fun ω j => stoppedValue (p j) T ω)
    (fun i r => hitLe (g i) T (α / m * r)) (fun ω j => hp1 j _ ω)
    (fun i r r' hrr' => hitLe_mono _ _
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hrr') hβ0))
    (fun i r => ?_) (fun i r => measurableSet_selCountEvent_stopped _ J hadp hT i 0 r)
    (fun i r => measurableSet_selCountEvent_stopped _ J hadp hT i 1 r) (fun i r hr => ?_)
    (fun i => ?_) (fun i hi => ?_)
  · rw [hDN]
    exact measurableSet_hitLe (hg i).adapted hT _
  · rw [hDN]
    have hcr1 : α / m * r ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_Icc.1 hr).2) hβ0) hβ1
    exact (hg i).valid T hT _ (by positivity) hcr1
  · simp only [hDN]
    exact hcond0 i
  · simp only [hDN]
    exact hcond1 i hi

end JohariKoomenPekelisWalsh
end ExperimentLib
