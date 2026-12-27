module

public import ExperimentLib.Economics.Market.Continuum.Existence
public import ExperimentLib.Papers.GaoKroer.Linear
public import Mathlib.Data.Fin.Tuple.Sort
public import PaperLib.Optimization.Conic.ExponentialCone
public import PaperLib.Optimization.Conic.SecondOrderCone

/-!
# Piecewise linear values: Section 4.3

`[0, 1]` is cut into `K` pieces on each of which all values are linear. The Eisenberg–Gale program
becomes a finite-dimensional one in the utilities `u i k` that buyer `i` draws from piece `k`.

## Main definitions

* `IsPiecewiseLinear`: values that are linear on each piece.
* `pieceObj`, `IsPieceOptimal`: the program in `u i k`.

## Main results

* `mem_utilitySet_iff_pieces`: utilities on `[l, h]` are sums of utilities on the pieces.
* `exists_intervals`: linear values on an interval, some possibly zero, are served by intervals.
* `exists_isPieceOptimal`, `IsPieceOptimal.value_eq`, `IsPieceOptimal.exists_equilibrium`: the
  claims of Theorem 6 on the optimum, equilibrium utilities, and interval allocations.
* `mem_piece_iff_conic`, `epigraph_iff_mem_cone`, `le_log_iff_mem_cone`: the constraints as linear
  and conic ones.

## References

* [gao2021infinite]
-/

open MeasureTheory Finset Filter ExperimentLib.Economics.Continuum

@[expose] public section

namespace ExperimentLib.GaoKroer

/-! ### Splitting an interval into pieces -/

section Pieces

variable {K : ℕ} {l h : ℝ} {a : Fin (K + 2) → ℝ}

theorem aedisjoint_pieces (ha : Monotone a) : Pairwise (Function.onFun (AEDisjoint volume)
    fun k : Fin (K + 1) => Set.Icc (a k.castSucc) (a k.succ)) := by
  have key : ∀ i j : Fin (K + 1), i < j →
      volume (Set.Icc (a i.castSucc) (a i.succ) ∩ Set.Icc (a j.castSucc) (a j.succ)) = 0 := by
    intro i j hij
    refine measure_mono_null (t := {a i.succ}) (fun θ hθ => ?_) (measure_singleton _)
    have : a i.succ ≤ a j.castSucc := ha (Fin.succ_le_castSucc_iff.2 hij)
    exact le_antisymm hθ.1.2 (this.trans hθ.2.1)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · change volume _ = 0
    rw [Set.inter_comm]
    exact key j i h

theorem exists_piece' (a : Fin (K + 2) → ℝ) {θ : ℝ} (h0 : a 0 ≤ θ) (h1 : θ ≤ a (Fin.last _)) :
    ∃ i : Fin (K + 1), θ ∈ Set.Icc (a i.castSucc) (a i.succ) := by
  by_contra hne
  push Not at hne
  have key : ∀ i : Fin (K + 2), a i ≤ θ := by
    intro i
    induction i using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      by_contra h
      exact hne i ⟨ih, (not_le.1 h).le⟩
  have h2 : a (Fin.last (K + 1)) = θ := le_antisymm (key _) h1
  exact hne (Fin.last K) ⟨key _, by rw [Fin.succ_last]; exact h1⟩

/-- [Lebesgue measure on `[l, h]` is the sum of its restrictions to the pieces](goal). -/
theorem interval_eq_sum (ha : Monotone a) (h0 : a 0 = l) (h1 : a (Fin.last _) = h) :
    interval l h = Measure.sum fun k : Fin (K + 1) => interval (a k.castSucc) (a k.succ) := by
  rw [interval, ← Measure.restrict_iUnion_ae (aedisjoint_pieces ha)
    fun k => measurableSet_Icc.nullMeasurableSet]
  congr 1
  ext θ
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨h2, h3⟩
    exact exists_piece' a (h0 ▸ h2) (h1 ▸ h3)
  · rintro ⟨k, h2, h3⟩
    exact ⟨h0 ▸ (ha (Fin.zero_le _)).trans h2, h1 ▸ h3.trans (ha (Fin.le_last _))⟩

theorem ae_interval_iff (ha : Monotone a) (h0 : a 0 = l) (h1 : a (Fin.last _) = h)
    {P : ℝ → Prop} : (∀ᵐ θ ∂interval l h, P θ) ↔
      ∀ k : Fin (K + 1), ∀ᵐ θ ∂interval (a k.castSucc) (a k.succ), P θ := by
  rw [interval_eq_sum ha h0 h1, Measure.ae_sum_iff]

theorem piece_le (ha : Monotone a) (h0 : a 0 = l) (h1 : a (Fin.last _) = h) (k : Fin (K + 1)) :
    interval (a k.castSucc) (a k.succ) ≤ interval l h :=
  Measure.restrict_mono (Set.Icc_subset_Icc (h0 ▸ ha (Fin.zero_le _)) (h1 ▸ ha (Fin.le_last _)))
    le_rfl

theorem pair_eq_sum (ha : Monotone a) (h0 : a 0 = l) (h1 : a (Fin.last _) = h) {w y : ℝ → ℝ}
    (hw : Integrable w (interval l h)) (hy : IsBundle (interval l h) y) :
    pair (interval l h) w y = ∑ k : Fin (K + 1), pair (interval (a k.castSucc) (a k.succ)) w y := by
  have hi := hy.integrable_mul hw
  simp only [pair]
  rw [interval_eq_sum ha h0 h1, Measure.sum_fintype]
  exact integral_finsetSum_measure fun k _ => hi.mono_measure (piece_le ha h0 h1 k)

/-- **Utilities add up over pieces**, for any [integrable values](hyp:hv). -/
theorem mem_utilitySet_iff_pieces {n : ℕ} {v : Fin n → ℝ → ℝ} (ha : Monotone a) (h0 : a 0 = l)
    (h1 : a (Fin.last _) = h) (hv : ∀ i, Integrable (v i) (interval l h)) {u : Fin n → ℝ} :
    u ∈ utilitySet (interval l h) v ↔ ∃ U : Fin n → Fin (K + 1) → ℝ,
      (∀ k, (fun i => U i k) ∈ utilitySet (interval (a k.castSucc) (a k.succ)) v) ∧
        ∀ i, u i = ∑ k, U i k := by
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨fun i k => pair (interval (a k.castSucc) (a k.succ)) (v i) (x i), fun k => ⟨x, ?_,
      fun i => rfl⟩, fun i => by rw [he, pair_eq_sum ha h0 h1 (hv i) (hx.isBundle i)]⟩
    have hle := piece_le ha h0 h1 k
    exact ⟨fun i => (hx.aesm i).mono_measure hle, fun i => ae_mono hle (hx.nonneg i),
      ae_mono hle hx.sum_le⟩
  · rintro ⟨U, hU, hu⟩
    choose x hx hxe using hU
    -- glue the allocations of the pieces
    set y : Fin n → ℝ → ℝ := fun i θ =>
      ∑ k : Fin (K + 1), (Set.Ioo (a k.castSucc) (a k.succ)).indicator (x k i) θ with hy
    have hglue (k : Fin (K + 1)) : ∀ᵐ θ ∂interval (a k.castSucc) (a k.succ),
        ∀ i, y i θ = x k i θ := by
      filter_upwards [ae_mem_Ioo (a k.castSucc) (a k.succ)] with θ hθ i
      simp only [hy]
      rw [sum_eq_single k (fun j _ hj => Set.indicator_of_notMem (fun hj' => ?_) _) (by simp),
        Set.indicator_of_mem hθ]
      rcases lt_or_gt_of_ne hj with h | h
      · have := ha (Fin.succ_le_castSucc_iff.2 h)
        linarith [hj'.2, hθ.1]
      · have := ha (Fin.succ_le_castSucc_iff.2 h)
        linarith [hj'.1, hθ.2]
    have hyf : IsFeasible (interval l h) y := by
      refine ⟨fun i => ?_, fun i => (ae_interval_iff ha h0 h1).2 fun k => ?_,
        (ae_interval_iff ha h0 h1).2 fun k => ?_⟩
      · rw [interval_eq_sum ha h0 h1, aestronglyMeasurable_sum_measure_iff]
        intro k
        refine ((hx k).aesm i).congr ?_
        filter_upwards [hglue k] with θ hθ using (hθ i).symm
      · filter_upwards [hglue k, (hx k).nonneg i] with θ h2 h3 using (h2 i).symm ▸ h3
      · filter_upwards [hglue k, (hx k).sum_le] with θ h2 h3
        simpa only [h2] using h3
    refine ⟨y, hyf, fun i => ?_⟩
    rw [hu, pair_eq_sum ha h0 h1 (hv i) (hyf.isBundle i)]
    refine sum_congr rfl fun k _ => ?_
    refine (hxe k i).trans ?_
    exact pair_congr (by filter_upwards [hglue k] with θ hθ using (hθ i).symm)

end Pieces

/-! ### One piece -/

/-- **One piece.** For [nonnegative linear values](hyp:hv) on `[l, h]`, some of which may vanish,
[feasible utilities](hyp:hu) [are met by intervals inside `[l, h]`, one for each buyer, that overlap
only in null sets](goal). -/
theorem exists_intervals {m : ℕ} {c d u : Fin (m + 1) → ℝ} {l h : ℝ} (hlh : l ≤ h)
    (hv : ∀ i, ∀ θ ∈ Set.Icc l h, 0 ≤ lin c d i θ)
    (hu : u ∈ utilitySet (interval l h) (lin c d)) :
    ∃ q r : Fin (m + 1) → ℝ, (∀ i, l ≤ q i ∧ q i ≤ r i ∧ r i ≤ h) ∧
      Pairwise (Function.onFun (AEDisjoint volume) fun i => Set.Icc (q i) (r i)) ∧
      ∀ i, u i ≤ ∫ θ in Set.Icc (q i) (r i), lin c d i θ := by
  classical
  obtain ⟨x, hx, he⟩ := hu
  rcases hlh.eq_or_lt with rfl | hlt
  · refine ⟨fun _ => l, fun _ => l, fun _ => ⟨le_rfl, le_rfl, le_rfl⟩, fun i j _ => ?_,
      fun i => ?_⟩
    · exact measure_mono_null Set.inter_subset_left (by simp)
    · rw [he, pair, interval, Set.Icc_self]
      simp
  have hl := sub_pos.2 hlt
  have hint (i) : ∫ θ in Set.Icc l h, lin c d i θ = lam c d l h i := setIntegral_lin c d i hlh
  have hv0 (i) : ∀ᵐ θ ∂interval l h, 0 ≤ lin c d i θ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ using hv i θ hθ
  have hL0 (i) : 0 ≤ lam c d l h i := by
    rw [← hint]; exact integral_nonneg_of_ae (hv0 i)
  -- replace vanishing values by the constant 1
  set c' : Fin (m + 1) → ℝ := fun i => if lam c d l h i = 0 then 0 else c i with hc'
  set d' : Fin (m + 1) → ℝ := fun i => if lam c d l h i = 0 then 1 else d i with hd'
  have hsame {i} (h0 : lam c d l h i ≠ 0) : lin c' d' i = lin c d i := by
    ext θ; simp [lin, hc', hd', h0]
  have hone {i} (h0 : lam c d l h i = 0) : lin c' d' i = fun _ => 1 := by
    ext θ; simp [lin, hc', hd', h0]
  have hv' (i) : ∀ θ ∈ Set.Icc l h, 0 ≤ lin c' d' i θ := fun θ hθ => by
    by_cases h0 : lam c d l h i = 0
    · rw [hone h0]; exact zero_le_one
    · rw [hsame h0]; exact hv i θ hθ
  have hL' (i) : 0 < lam c' d' l h i := by
    by_cases h0 : lam c d l h i = 0
    · have e1 : c' i = 0 := by simp [hc', h0]
      have e2 : d' i = 1 := by simp [hd', h0]
      simp only [lam, e1, e2]
      linarith
    · have e := setIntegral_lin c' d' i hlh
      rw [hsame h0, hint] at e
      change 0 < c' i / 2 * (h ^ 2 - l ^ 2) + d' i * (h - l)
      rw [← e]
      exact lt_of_le_of_ne (hL0 i) (Ne.symm h0)
  have hzero {i} (h0 : lam c d l h i = 0) : u i = 0 := by
    have h1 := (integral_eq_zero_iff_of_nonneg_ae (hv0 i) (integrable_linear _ _ _ _)).1
      ((hint i).trans h0)
    rw [he]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h1] with θ h2
    rw [h2, Pi.zero_apply, zero_mul]
  have hu0 (i) : 0 ≤ u i := he i ▸ pair_nonneg (hv0 i) (hx.nonneg i)
  have hu' : u ∈ utilitySet (interval l h) (lin c' d') := by
    refine mem_utilitySet_of_le hx hu0 fun i => ?_
    by_cases h0 : lam c d l h i = 0
    · rw [hzero h0]
      refine pair_nonneg ?_ (hx.nonneg i)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ using hv' i θ hθ
    · rw [hsame h0, he]
  -- sort the buyers and cut greedily
  set σ := Tuple.sort fun i => -dHat c' d' l h i with hσdef
  have hσ : Antitone (dHat c' d' l h ∘ σ) := fun i j hij => by
    have := Tuple.monotone_sort (fun i => -dHat c' d' l h i) hij
    simp only [Function.comp] at this ⊢
    linarith
  obtain ⟨hpos, ho⟩ := sorted_lin hlt hL' hv' hσ
  obtain ⟨-, a, ha, h0, h1, h2⟩ := (mem_utilitySet_iff_cuts (v := fun i => lin c' d' (σ i)) hlh
    (fun _ => integrable_linear _ _ _ _) hpos ho).1 ((mem_utilitySet_comp σ).1 hu')
  refine ⟨fun i => a (σ.symm i).castSucc, fun i => a (σ.symm i).succ, fun i =>
    ⟨h0 ▸ ha (Fin.zero_le _), ha (Fin.castSucc_le_succ _), h1 ▸ ha (Fin.le_last _)⟩,
    fun i j hij => aedisjoint_pieces ha fun h => hij (σ.symm.injective h), fun i => ?_⟩
  have h3 := h2 (σ.symm i)
  simp only [Function.comp, Equiv.apply_symm_apply] at h3
  by_cases h4 : lam c d l h i = 0
  · rw [hzero h4]
    refine setIntegral_nonneg measurableSet_Icc fun θ hθ => hv i θ ⟨?_, ?_⟩
    · exact (h0.symm.le.trans (ha (Fin.zero_le _))).trans hθ.1
    · exact hθ.2.trans ((ha (Fin.le_last _)).trans h1.le)
  · rwa [hsame h4] at h3

/-! ### The program in `u i k` -/

variable {m K : ℕ} {a : Fin (K + 2) → ℝ} {v : Fin (m + 1) → ℝ → ℝ}
  {c d U : Fin (m + 1) → Fin (K + 1) → ℝ} {B : Fin (m + 1) → ℝ}

/-- [Values that are linear on each piece](goal) `[a k, a (k+1)]` of `[0, 1]`: `v i` is
`c i k θ + d i k ≥ 0` there, up to a null set (the breakpoints belong to two pieces). -/
structure IsPiecewiseLinear (a : Fin (K + 2) → ℝ) (v : Fin (m + 1) → ℝ → ℝ)
    (c d : Fin (m + 1) → Fin (K + 1) → ℝ) : Prop where
  mono : Monotone a
  left : a 0 = 0
  right : a (Fin.last _) = 1
  nonneg : ∀ i k, ∀ θ ∈ Set.Icc (a k.castSucc) (a k.succ), 0 ≤ c i k * θ + d i k
  eq : ∀ i k, ∀ θ ∈ Set.Ioo (a k.castSucc) (a k.succ), v i θ = c i k * θ + d i k

/-- [The objective](goal) `∑ i, B i log (∑ k, u i k)`. -/
noncomputable def pieceObj (B : Fin (m + 1) → ℝ) (U : Fin (m + 1) → Fin (K + 1) → ℝ) : ℝ :=
  ∑ i, B i * Real.log (∑ k, U i k)

/-- [A solution of the program in `u i k`](goal): utilities feasible on each piece, with positive
totals, that maximize `∑ i, B i log (∑ k, u i k)`. -/
structure IsPieceOptimal (a : Fin (K + 2) → ℝ) (v : Fin (m + 1) → ℝ → ℝ) (B : Fin (m + 1) → ℝ)
    (U : Fin (m + 1) → Fin (K + 1) → ℝ) : Prop where
  feasible : ∀ k, (fun i => U i k) ∈ utilitySet (interval (a k.castSucc) (a k.succ)) v
  pos : ∀ i, 0 < ∑ k, U i k
  max : ∀ W : Fin (m + 1) → Fin (K + 1) → ℝ,
    (∀ k, (fun i => W i k) ∈ utilitySet (interval (a k.castSucc) (a k.succ)) v) →
    (∀ i, 0 < ∑ k, W i k) → pieceObj B W ≤ pieceObj B U

theorem IsPiecewiseLinear.integrable (hp : IsPiecewiseLinear a v c d) (i : Fin (m + 1)) :
    Integrable (v i) (interval 0 1) := by
  rw [interval_eq_sum hp.mono hp.left hp.right, Measure.sum_fintype,
    integrable_finsetSum_measure]
  intro k _
  refine (integrable_linear (c i k) (d i k) _ _).congr ?_
  filter_upwards [ae_mem_Ioo (a k.castSucc) (a k.succ)] with θ hθ using (hp.eq i k θ hθ).symm

/-- An allocation whose utilities are the totals of a solution [solves the Eisenberg–Gale
program](goal). -/
theorem IsPieceOptimal.isPrimalOptimal (h : IsPieceOptimal a v B U) (ha : Monotone a)
    (h0 : a 0 = 0) (h1 : a (Fin.last _) = 1) (hv : ∀ i, Integrable (v i) (interval 0 1))
    {x : Fin (m + 1) → ℝ → ℝ} (hx : IsFeasible (interval 0 1) x)
    (he : ∀ i, pair (interval 0 1) (v i) (x i) = ∑ k, U i k) :
    IsPrimalOptimal (interval 0 1) v B x := by
  refine ⟨hx, fun i => he i ▸ h.pos i, fun y hy hy' => ?_⟩
  obtain ⟨W, hW, hWe⟩ := (mem_utilitySet_iff_pieces ha h0 h1 hv).1 ⟨y, hy, fun i => rfl⟩
  have := h.max W hW fun i => hWe i ▸ hy' i
  simp only [primalObj, he, hWe]
  exact this

/-- **Theorem 6, attainment and value.** [The program in `u i k` has a solution, and its optimal
value is that of the Eisenberg–Gale program](goal). -/
theorem exists_isPieceOptimal (hp : IsPiecewiseLinear a v c d) (hv : IsValuations (interval 0 1) v)
    (hB : ∀ i, 0 < B i) : (∃ U, IsPieceOptimal a v B U) ∧
      ∀ U x, IsPieceOptimal a v B U → IsPrimalOptimal (interval 0 1) v B x →
        pieceObj B U = primalObj (interval 0 1) v B x := by
  have hsplit := @mem_utilitySet_iff_pieces K 0 1 a (m + 1) v hp.mono hp.left hp.right
    hv.integrable
  constructor
  · obtain ⟨x, hx⟩ := exists_isPrimalOptimal hv hB
    obtain ⟨U, hU, hUe⟩ := hsplit.1 ⟨x, hx.feasible, fun i => rfl⟩
    refine ⟨U, hU, fun i => hUe i ▸ hx.pos i, fun W hW hWp => ?_⟩
    obtain ⟨y, hy, hye⟩ := hsplit.2 ⟨W, hW, fun i => rfl⟩
    have := hx.max y hy fun i => hye i ▸ hWp i
    simp only [primalObj, ← hye, hUe] at this
    exact this
  · intro U x hU hx
    obtain ⟨y, hy, hye⟩ := hsplit.2 ⟨U, hU.feasible, fun i => rfl⟩
    have hyo := hU.isPrimalOptimal hp.mono hp.left hp.right hv.integrable hy fun i => (hye i).symm
    have e : pieceObj B U = primalObj (interval 0 1) v B y := by
      simp only [pieceObj, primalObj, ← hye]
    rw [e]
    exact le_antisymm (hx.max y hy hyo.pos) (hyo.max x hx.feasible hx.pos)

/-- **Theorem 6, equilibrium.** Let [`u i k` solve the program](hyp:hU). [Its totals `∑ k, u i k`
are the utilities of every equilibrium. Each piece divides into intervals, one for each buyer and
overlapping only in null sets, with values exactly `u i k`, and giving each buyer the union of their
intervals is an equilibrium allocation](goal). -/
theorem IsPieceOptimal.exists_equilibrium (hU : IsPieceOptimal a v B U)
    (hp : IsPiecewiseLinear a v c d) (hv : IsValuations (interval 0 1) v) (hB : ∀ i, 0 < B i) :
    (∀ x p, IsEquilibrium (interval 0 1) v B x p →
      ∀ i, pair (interval 0 1) (v i) (x i) = ∑ k, U i k) ∧
    ∃ q r : Fin (m + 1) → Fin (K + 1) → ℝ,
      (∀ i k, a k.castSucc ≤ q i k ∧ q i k ≤ r i k ∧ r i k ≤ a k.succ) ∧
      (∀ k, Pairwise (Function.onFun (AEDisjoint volume) fun i => Set.Icc (q i k) (r i k))) ∧
      (∀ i k, U i k = ∫ θ in Set.Icc (q i k) (r i k), v i θ) ∧
      ∃ p, IsEquilibrium (interval 0 1) v B
        (pureAlloc fun i => ⋃ k, Set.Icc (q i k) (r i k)) p := by
  have ha := hp.mono
  have hvk (i) (k : Fin (K + 1)) :
      v i =ᵐ[interval (a k.castSucc) (a k.succ)] lin (c · k) (d · k) i := by
    filter_upwards [ae_mem_Ioo (a k.castSucc) (a k.succ)] with θ hθ using hp.eq i k θ hθ
  have hex (k : Fin (K + 1)) := exists_intervals (u := fun i => U i k)
    (ha k.castSucc_le_succ) (fun i => hp.nonneg i k) (by
      obtain ⟨x, hx, he⟩ := hU.feasible k
      refine ⟨x, hx, fun i => (he i).trans (integral_congr_ae ?_)⟩
      filter_upwards [hvk i k] with θ hθ using by rw [hθ])
  choose q r hqr hdis hle using hex
  have hsub (i k) : Set.Icc (q k i) (r k i) ⊆ Set.Icc (a k.castSucc) (a k.succ) :=
    Set.Icc_subset_Icc (hqr k i).1 (hqr k i).2.2
  set W : Fin (m + 1) → Fin (K + 1) → ℝ := fun i k => ∫ θ in Set.Icc (q k i) (r k i), v i θ
    with hW
  have hUW (i k) : U i k ≤ W i k := by
    refine (hle k i).trans (le_of_eq ?_)
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub i k) (hvk i k)] with θ hθ
      using hθ.symm
  set A : Fin (m + 1) → Set ℝ := fun i => ⋃ k, Set.Icc (q k i) (r k i) with hA
  have hAm (i) : MeasurableSet (A i) := MeasurableSet.iUnion fun k => measurableSet_Icc
  have hAd : Pairwise (Function.onFun (AEDisjoint (interval 0 1)) A) := by
    intro i j hij
    refine Measure.absolutelyContinuous_of_le Measure.restrict_le_self ?_
    simp only [hA, Set.iUnion_inter_iUnion]
    refine measure_iUnion_null fun k => measure_iUnion_null fun k' => ?_
    by_cases hk : k = k'
    · subst hk; exact hdis k hij
    · exact measure_mono_null (Set.inter_subset_inter (hsub i k) (hsub j k'))
        (aedisjoint_pieces ha hk)
  have hyf : IsFeasible (interval 0 1) (pureAlloc A) := (isPure_pureAlloc hAm hAd).isFeasible
  -- on piece `k`, buyer `i` holds exactly the interval `k`
  have hon (i) (k : Fin (K + 1)) : pureAlloc A i =ᵐ[interval (a k.castSucc) (a k.succ)]
      (Set.Icc (q k i) (r k i)).indicator 1 := by
    filter_upwards [ae_mem_Ioo (a k.castSucc) (a k.succ)] with θ hθ
    by_cases hmem : θ ∈ Set.Icc (q k i) (r k i)
    · rw [Set.indicator_of_mem hmem]
      exact Set.indicator_of_mem (s := A i) (Set.mem_iUnion.2 ⟨k, hmem⟩) (1 : ℝ → ℝ)
    · rw [Set.indicator_of_notMem hmem]
      refine Set.indicator_of_notMem (s := A i) (fun h => ?_) (1 : ℝ → ℝ)
      obtain ⟨k', hk'⟩ := Set.mem_iUnion.1 h
      have h2 := hsub i k' hk'
      by_cases hkk : k' = k
      · subst hkk; exact hmem hk'
      · rcases lt_or_gt_of_ne hkk with h | h
        · have := ha (Fin.succ_le_castSucc_iff.2 h)
          linarith [h2.2, hθ.1]
        · have := ha (Fin.succ_le_castSucc_iff.2 h)
          linarith [h2.1, hθ.2]
  have hpk (i) (k : Fin (K + 1)) :
      pair (interval (a k.castSucc) (a k.succ)) (v i) (pureAlloc A i) = W i k := by
    rw [pair_congr (hon i k), pair_indicator measurableSet_Icc.nullMeasurableSet,
      Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.2 (hsub i k)]
  have hye (i) : pair (interval 0 1) (v i) (pureAlloc A i) = ∑ k, W i k := by
    rw [pair_eq_sum ha hp.left hp.right (hv.integrable i) (hyf.isBundle i)]
    exact sum_congr rfl fun k _ => hpk i k
  have hWf (k) : (fun i => W i k) ∈ utilitySet (interval (a k.castSucc) (a k.succ)) v := by
    have hle' := piece_le ha hp.left hp.right k
    exact ⟨pureAlloc A, ⟨fun i => (hyf.aesm i).mono_measure hle',
      fun i => ae_mono hle' (hyf.nonneg i), ae_mono hle' hyf.sum_le⟩, fun i => (hpk i k).symm⟩
  have hsumle (i) : ∑ k, U i k ≤ ∑ k, W i k := sum_le_sum fun k _ => hUW i k
  have hsum (i) : ∑ k, U i k = ∑ k, W i k := by
    have hm := hU.max W hWf fun i => (hU.pos i).trans_le (hsumle i)
    have hterm (i) : B i * Real.log (∑ k, U i k) ≤ B i * Real.log (∑ k, W i k) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (hU.pos i) (hsumle i)) (hB i).le
    have heq := (sum_eq_sum_iff_of_le fun i (_ : i ∈ univ) => hterm i).1
      (le_antisymm (sum_le_sum fun i _ => hterm i) hm) i (mem_univ i)
    exact Real.log_injOn_pos (hU.pos i) ((hU.pos i).trans_le (hsumle i))
      (mul_left_cancel₀ (hB i).ne' heq)
  have hyo := hU.isPrimalOptimal ha hp.left hp.right hv.integrable hyf fun i =>
    (hye i).trans (hsum i).symm
  have hyeq := (isEquilibrium_iff_isOptimal hv hB).2 ⟨hyo, _, hyo.isDualOptimal hv hB⟩
  refine ⟨fun x p hx i => ?_, fun i k => q k i, fun i k => r k i, fun i k => hqr k i,
    fun k => hdis k, fun i k => ?_, _, hyeq⟩
  · rw [hx.utility_unique hyeq hv hB i, hye, hsum]
  · exact (sum_eq_sum_iff_of_le fun k (_ : k ∈ univ) => hUW i k).1 (hsum i) k (mem_univ k)

/-! ### The constraints as conic ones -/

/-- **The constraint `u_k ∈ U_k` is conic.** On an interval with [positive total
values](hyp:hL), and with buyers [sorted by normalized intercept](hyp:hσ), [`u` is feasible exactly
when `u (σ j) = Λ (σ j) u' j` for some `u'` that satisfies the constraints of Theorem 4](goal). -/
theorem mem_piece_iff_conic {c d u : Fin (m + 1) → ℝ} {l h : ℝ} {σ : Equiv.Perm (Fin (m + 1))}
    (hlh : l < h) (hL : ∀ i, 0 < lam c d l h i) (hv : ∀ i, ∀ θ ∈ Set.Icc l h, 0 ≤ lin c d i θ)
    (hσ : Antitone (dHat c d l h ∘ σ)) :
    u ∈ utilitySet (interval l h) (lin c d) ↔ ∃ (u' : Fin (m + 1) → ℝ) (z w s t : Fin m → ℝ),
      IsConicRep (cHat c d l h ∘ σ) (dHat c d l h ∘ σ) u' z w s t ∧
        ∀ j, u (σ j) = lam c d l h (σ j) * u' j := by
  rw [mem_utilitySet_iff_normalized hlh hL hv hσ]
  have h4 (u' : Fin (m + 1) → ℝ) := mem_utilitySet_iff_conicRep (u := u')
    (c := cHat c d l h ∘ σ) (d := dHat c d l h ∘ σ) (fun i => cHat_add_dHat hL (σ i)) hσ
    (fun i => (dHat_mem hlh hL hv (σ i)).1) fun i => (dHat_mem hlh hL hv (σ i)).2
  constructor
  · rintro ⟨u', hu', he⟩
    obtain ⟨z, w, s, t, h⟩ := (h4 u').1 hu'
    exact ⟨u', z, w, s, t, h, he⟩
  · rintro ⟨u', z, w, s, t, h, he⟩
    exact ⟨u', (h4 u').2 ⟨z, w, s, t, h⟩, he⟩

/-- [The constraint `s² ≤ t` is membership of `(t, 1/2, s)` in the rotated second-order
cone](goal). -/
theorem epigraph_iff_mem_cone (s t : ℝ) : s ^ 2 ≤ t ↔
    WithLp.toLp 2 (WithLp.toLp 2 (t, (1 / 2 : ℝ)), s) ∈ ProperCone.rotatedSecondOrderCone ℝ := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff]
  simp only [Real.norm_eq_abs, sq_abs]
  constructor
  · intro h
    refine ⟨(sq_nonneg s).trans h, by norm_num, ?_⟩
    change s ^ 2 ≤ 2 * t * (1 / 2)
    linarith
  · rintro ⟨-, -, h⟩
    change s ^ 2 ≤ 2 * t * (1 / 2) at h
    linarith

/-- [The constraint `r ≤ log u` is membership of `(r, 1, u)` in the exponential cone](goal). -/
theorem le_log_iff_mem_cone {r u : ℝ} (hu : 0 < u) :
    r ≤ Real.log u ↔ ProperCone.expTriple r 1 u ∈ ProperCone.exponentialCone :=
  ProperCone.le_log_iff_expTriple_mem_exponentialCone hu

end ExperimentLib.GaoKroer
