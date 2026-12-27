module

public import ExperimentLib.Papers.Heymann.Corrected
public import PaperLib.Probability.Concentration.Serfling
public import Mathlib.Data.Fintype.Perm

/-!
# Heymann (2025): events in random order

The events arrive in a uniformly random order. A block of positions then holds a uniformly random
subset of the events, so Serfling's inequality gives the paper's concentration lemma, and a union
bound gives the corrected main theorem with a probability.

## Main definitions

* `orderProb`: the probability of a property of a uniformly random order.
* `eventAt`: the sequence of events in a given order.

## Main results

* `orderProb_block_le`: the concentration lemma, for any block of positions.
* `orderProb_not_concentrated_le`: concentration on all intervals and active sets at once.
* `corrected_main_theorem`: the corrected main theorem.

## References

* [heymann2025counterfactual]
-/

@[expose] public section

namespace ExperimentLib.Heymann

open Finset

variable {E C : Type*} [Fintype C] [DecidableEq C] {N : ℕ}

/-- [The share of the orders of `N` events that have the property `P`](goal). -/
noncomputable def orderProb (P : Equiv.Perm (Fin N) → Prop) : ℝ := by
  classical exact (#{π | P π} : ℝ) / Fintype.card (Equiv.Perm (Fin N))

/-- [The event in position `i` when the events `x` arrive in the order `π`](goal); positions beyond
the last one repeat event 0 and are never used. -/
def eventAt [NeZero N] (x : Fin N → E) (π : Equiv.Perm (Fin N)) (i : ℕ) : E :=
  if h : i < N then x (π ⟨i, h⟩) else x 0

theorem orderProb_nonneg (P : Equiv.Perm (Fin N) → Prop) : 0 ≤ orderProb P := by
  unfold orderProb; positivity

theorem orderProb_mono {P Q : Equiv.Perm (Fin N) → Prop} (h : ∀ π, P π → Q π) :
    orderProb P ≤ orderProb Q := by
  classical
  unfold orderProb
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun π hπ => ?_))
    (Nat.cast_nonneg _)
  rw [mem_filter] at hπ ⊢
  exact ⟨hπ.1, h π hπ.2⟩

theorem orderProb_exists_le {ι : Type*} (s : Finset ι) (P : ι → Equiv.Perm (Fin N) → Prop) :
    orderProb (fun π => ∃ i ∈ s, P i π) ≤ ∑ i ∈ s, orderProb (P i) := by
  classical
  unfold orderProb
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum]
  refine Nat.cast_le.mpr ((card_le_card fun π hπ => ?_).trans
    (card_biUnion_le (s := s) (t := fun i => ({π | P i π} : Finset (Equiv.Perm (Fin N))))))
  simpa using hπ

theorem orderProb_not (P : Equiv.Perm (Fin N) → Prop) :
    orderProb P = 1 - orderProb fun π => ¬ P π := by
  classical
  have h : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin N)) := by exact_mod_cast Fintype.card_pos
  have := card_filter_add_card_filter_not (s := (univ : Finset (Equiv.Perm (Fin N)))) P
  rw [card_univ] at this
  unfold orderProb
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h.ne']
  rw [← Nat.cast_add, Nat.cast_inj]
  convert this

/-- **The events in a fixed set `S` of positions are a uniformly random subset**: [the share of
orders for which they satisfy `P` is the share of the subsets of size `|S|` that do](goal). -/
theorem orderProb_map (S : Finset (Fin N)) (P : Finset (Fin N) → Prop) [DecidablePred P] :
    orderProb (fun π => P (S.map π.toEmbedding)) =
      (#{Q ∈ (univ : Finset (Fin N)).powersetCard #S | P Q} : ℝ) /
        #((univ : Finset (Fin N)).powersetCard #S) := by
  classical
  let F : Finset (Fin N) → Finset (Equiv.Perm (Fin N)) := fun Q => {π | S.map π.toEmbedding = Q}
  have hm : ∀ a b : Equiv.Perm (Fin N), S.map (a * b).toEmbedding =
      (S.map b.toEmbedding).map a.toEmbedding := fun a b => by rw [map_map]; rfl
  have hF : ∀ Q ∈ (univ : Finset (Fin N)).powersetCard #S, #(F Q) = #(F S) := fun Q hQ => by
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin N), S.map σ.toEmbedding = Q := by
      have e : {i // i ∈ S} ≃ {i // i ∈ Q} :=
        Fintype.equivOfCardEq (by simpa using (mem_powersetCard.mp hQ).2.symm)
      refine ⟨e.extendSubtype, ?_⟩
      refine eq_of_subset_of_card_le (fun j hj => ?_) (by
        rw [card_map]; exact (mem_powersetCard.mp hQ).2.le)
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
      exact e.extendSubtype_mem i hi
    refine (card_bij (fun π _ => σ * π) (fun π hπ => ?_) (fun π _ π' _ h => mul_left_cancel h)
      fun π hπ => ⟨σ⁻¹ * π, ?_, by simp⟩).symm
    · simp only [F, mem_filter, mem_univ, true_and] at hπ ⊢
      rw [hm, hπ, hσ]
    · simp only [F, mem_filter, mem_univ, true_and] at hπ ⊢
      rw [hm, hπ, ← hσ, ← hm, inv_mul_cancel]
      exact map_refl
  have hcount : ∀ R : Finset (Fin N) → Prop, ∀ [DecidablePred R],
      #{π : Equiv.Perm (Fin N) | R (S.map π.toEmbedding)} =
        #{Q ∈ (univ : Finset (Fin N)).powersetCard #S | R Q} * #(F S) := fun R _ => by
    rw [card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin N) => S.map π.toEmbedding)
      (t := {Q ∈ (univ : Finset (Fin N)).powersetCard #S | R Q}) fun π hπ => by
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hπ
        simp [mem_powersetCard, hπ]]
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun Q hQ => ?_
    rw [mem_filter] at hQ
    rw [← hF Q hQ.1]
    congr 1; ext π
    simp only [F, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl; exact hQ.2
  have h1 := hcount P
  have h2 := hcount fun _ => True
  simp only [filter_true, card_univ] at h2
  have hpos : (#(F S) : ℝ) ≠ 0 := by
    intro h0
    rw [Nat.cast_eq_zero] at h0
    rw [h0, mul_zero] at h2
    exact Fintype.card_ne_zero h2
  unfold orderProb
  rw [h2]
  convert mul_div_mul_right (#{Q ∈ (univ : Finset (Fin N)).powersetCard #S | P Q} : ℝ) _ hpos
    using 2
  · rw [← Nat.cast_mul, ← h1]; congr
  · push_cast; rfl

theorem uniformOn_real_eq {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (s : Finset Ω) (P : Ω → Prop) [DecidablePred P] :
    (ProbabilityTheory.uniformOn (s : Set Ω)).real {a | P a} = (#{a ∈ s | P a} : ℝ) / #s := by
  classical
  rw [MeasureTheory.measureReal_def, ← ProbabilityTheory.uniformOn_inter_self s.finite_toSet,
    show (s : Set Ω) ∩ {a | P a} = (({a ∈ s | P a} : Finset Ω) : Set Ω) by ext; simp,
    ProbabilityTheory.uniformOn_apply_finset, inter_eq_right.mpr (filter_subset _ _)]
  simp

/-- The population mean of the spend of `c` with the active set `A`: [the paper's `F`](goal). -/
noncomputable def popMean (f : E → Finset C → C → ℝ) (x : Fin N → E) (A : Finset C) (c : C) : ℝ :=
  (∑ k, f (x k) A c) / N

omit [Fintype C] [DecidableEq C] in
/-- **The concentration lemma** (Lemma 5.1), for [any block of positions `m, …, n - 1`](hyp:hmn,hn)
and events in uniformly random order: [the probability that its spend is `t` or more away from its
length times the mean is at most `2 exp(-2 N t² / K²)`](goal), if [single contributions are between
0 and `K / N`](hyp:hf,hK). -/
theorem orderProb_block_le [NeZero N] {f : E → Finset C → C → ℝ} (x : Fin N → E) {K t : ℝ}
    (hK0 : 0 < K) (hf : ∀ e A c, 0 ≤ f e A c) (hK : ∀ e A c, f e A c ≤ K / N) (ht : 0 < t)
    {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ N) (A : Finset C) (c : C) :
    orderProb (fun π => t ≤ |blockSpend f (eventAt x π) A m n c - (n - m : ℕ) * popMean f x A c|) ≤
      2 * Real.exp (-(2 * N * t ^ 2) / K ^ 2) := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set S : Finset (Fin N) := {i | m ≤ i.val ∧ i.val < n} with hS
  have hsum : ∀ g : ℕ → ℝ, ∑ i ∈ Ico m n, g i = ∑ i ∈ S, g i.val := fun g => by
    refine (sum_bij (fun i _ => i.val) (fun i hi => ?_) (fun i _ j _ h => Fin.ext h)
      (fun j hj => ?_) fun i _ => rfl).symm
    · simpa [hS] using hi
    · have := mem_Ico.mp hj
      exact ⟨⟨j, this.2.trans_le hn⟩, by simp [hS, this.1, this.2], rfl⟩
  have hcard : #S = n - m := by
    have := hsum fun _ => 1
    simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this.symm
  have hblock : ∀ π, blockSpend f (eventAt x π) A m n c =
      ∑ u ∈ S.map π.toEmbedding, f (x u) A c := fun π => by
    rw [blockSpend, hsum, sum_map]
    exact sum_congr rfl fun i _ => by simp [eventAt, i.isLt]
  rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
  · have : orderProb (fun π : Equiv.Perm (Fin N) => t ≤ |blockSpend f (eventAt x π) A m m c -
        (m - m : ℕ) * popMean f x A c|) = 0 := by
      simp [orderProb, blockSpend, not_le.mpr ht]
    rw [this]; positivity
  simp only [hblock, popMean]
  rw [orderProb_map S fun Q => t ≤ |∑ u ∈ Q, f (x u) A c - (n - m : ℕ) * ((∑ k, f (x k) A c) / N)|]
  have hs : 1 ≤ #S := by omega
  have hsN : #S ≤ N := by omega
  have key := ProbabilityTheory.powersetCard_serfling_tail (A := (univ : Finset (Fin N)))
    (s := #S) hs (by simpa using hsN) (x := fun u => f (x u) A c) (a := 0) (b := K / N) (r := t)
    (by positivity) (fun u _ => ⟨hf _ _ _, hK _ _ _⟩) ht.le
  rw [card_univ, Fintype.card_fin, hcard] at key
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · rw [hcard, uniformOn_real_eq]
  · have h1 : (1 : ℝ) ≤ (n - m : ℕ) := by exact_mod_cast (by omega : 1 ≤ n - m)
    have h2 : ((n - m : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : n - m ≤ N)
    have h3 : 0 < 1 - (((n - m : ℕ) : ℝ) - 1) / N := by
      rw [sub_pos, div_lt_one hN]; linarith
    have h4 : 1 - (((n - m : ℕ) : ℝ) - 1) / N ≤ 1 := by
      have := div_nonneg (sub_nonneg.mpr h1) hN.le; linarith
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) two_pos.le
    have h6 : (0 : ℝ) < (n - m : ℕ) := by linarith
    have h7 : 0 < ((n - m : ℕ) : ℝ) * (K / N - 0) ^ 2 * (1 - (((n - m : ℕ) : ℝ) - 1) / N) := by
      rw [sub_zero]; exact mul_pos (by positivity) h3
    rw [neg_mul, neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) h7]
    have h5 : ((n - m : ℕ) : ℝ) * (1 - (((n - m : ℕ) : ℝ) - 1) / N) ≤ N * 1 := by gcongr
    calc 2 * N * t ^ 2 * (((n - m : ℕ) : ℝ) * (K / N - 0) ^ 2 *
          (1 - (((n - m : ℕ) : ℝ) - 1) / N)) =
        2 * t ^ 2 * K ^ 2 * (((n - m : ℕ) : ℝ) * (1 - (((n - m : ℕ) : ℝ) - 1) / N)) / N := by
          field_simp; ring
      _ ≤ 2 * t ^ 2 * K ^ 2 * (N * 1) / N := by gcongr
      _ = 2 * t ^ 2 * K ^ 2 := by field_simp

omit [DecidableEq C] in
/-- **Concentration on all intervals at once.** For events in uniformly random order, [the
probability that some interval, active set, and campaign is `2 t` or more away from its mean over
the events not yet seen is at most `N² 2^|C| |C| · 2 exp(-2 N t² / K²)`](goal). The paper's `2 |C|`
in place of the count `2 N² 2^|C| |C|` would need an argument at the random times of the algorithm.
-/
theorem orderProb_not_concentrated_le [NeZero N] {f : E → Finset C → C → ℝ} (x : Fin N → E)
    {K t : ℝ} (hK0 : 0 < K) (hf : ∀ e A c, 0 ≤ f e A c) (hK : ∀ e A c, f e A c ≤ K / N)
    (ht : 0 < t) :
    orderProb (fun π => ¬ Concentrated f (eventAt x π) N (2 * t)) ≤
      (N + 1) ^ 2 * 2 ^ Fintype.card C * Fintype.card C *
        (2 * Real.exp (-(2 * N * t ^ 2) / K ^ 2)) := by
  classical
  set p := 2 * Real.exp (-(2 * N * t ^ 2) / K ^ 2)
  have hp : 0 ≤ p := by positivity
  let I : Finset ((ℕ × ℕ) × (Finset C × C)) :=
    {q ∈ (range (N + 1) ×ˢ range (N + 1)) ×ˢ univ | q.1.1 ≤ q.1.2}
  let bad : (ℕ × ℕ) × (Finset C × C) → Equiv.Perm (Fin N) → Prop := fun q π =>
    t ≤ |blockSpend f (eventAt x π) q.2.1 q.1.1 q.1.2 q.2.2 -
      (q.1.2 - q.1.1 : ℕ) * popMean f x q.2.1 q.2.2|
  have hI : ∀ q ∈ I, q.1.1 ≤ q.1.2 ∧ q.1.2 ≤ N := fun q hq => by
    simp only [I, mem_filter, mem_product, mem_range] at hq; omega
  calc _ ≤ orderProb fun π => ∃ q ∈ I, bad q π := by
        refine orderProb_mono fun π hπ => ?_
        by_contra hno
        push Not at hno
        refine hπ fun n m hnm hm A c => ?_
        have a1 := hno ((n, m), (A, c)) (by simp [I]; omega)
        have a2 := hno ((n, N), (A, c)) (by simp [I]; omega)
        simp only [bad, not_le] at a1 a2
        set F := popMean f x A c
        rcases Nat.eq_or_lt_of_le (hnm.trans hm) with h | h
        · have : m = n := by omega
          subst this; simp [blockSpend, ht.le]
        have hpos : (0 : ℝ) < (N - n : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt h
        have hle : ((m - n : ℕ) : ℝ) / (N - n : ℕ) ≤ 1 := by
          rw [div_le_one hpos]; exact_mod_cast Nat.sub_le_sub_right hm n
        have h0 : 0 ≤ ((m - n : ℕ) : ℝ) / (N - n : ℕ) := by positivity
        have e1 : blockSpend f (eventAt x π) A n m c -
            (m - n : ℕ) * remMean f (eventAt x π) N A n c =
            (blockSpend f (eventAt x π) A n m c - (m - n : ℕ) * F) -
              ((m - n : ℕ) : ℝ) / (N - n : ℕ) *
                (blockSpend f (eventAt x π) A n N c - (N - n : ℕ) * F) := by
          rw [remMean]; field_simp; ring
        rw [e1]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg h0]
        have := mul_le_mul hle a2.le (abs_nonneg _) zero_le_one
        linarith
    _ ≤ ∑ q ∈ I, orderProb (bad q) := orderProb_exists_le _ _
    _ ≤ ∑ _q ∈ I, p := sum_le_sum fun q hq =>
        orderProb_block_le x hK0 hf hK ht (hI q hq).1 (hI q hq).2 _ _
    _ = #I * p := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hp
        have : #I ≤ (N + 1) * (N + 1) * (2 ^ Fintype.card C * Fintype.card C) :=
          (card_filter_le _ _).trans (by simp [card_product])
        calc (#I : ℝ) ≤ ((N + 1) * (N + 1) * (2 ^ Fintype.card C * Fintype.card C) : ℕ) :=
              Nat.cast_le.mpr this
          _ = _ := by push_cast; ring

/-- **The corrected main theorem.** Events arrive in uniformly random order, [single contributions
are between 0 and `K / N`](hyp:hf,hK), and [with probability at least `1 - δ` the spend rule is
smooth in both directions](hyp:hsm). Then [with probability at least `1 - δ - 2 (N + 1)² 2^k k
exp(-2 N t² / K²)`, every run of Algorithm 1 ends, for every campaign, within `2 (1 + G γ)^k (2 (K
/ N + 2 t) + G (2 k + 1) k ε)` of the sequential simulation, where `k` is the number of campaigns
and `G = (1 + γ)^k`](goal). -/
theorem corrected_main_theorem [NeZero N] {f : E → Finset C → C → ℝ} (x : Fin N → E) {b : C → ℝ}
    {K t γ ε δ : ℝ} (hK0 : 0 < K) (hf : ∀ e A c, 0 ≤ f e A c)
    (hf0 : ∀ e A c, c ∉ A → f e A c = 0) (hK : ∀ e A c, f e A c ≤ K / N) (ht : 0 < t)
    (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hb : ∀ c, 0 ≤ b c)
    (hsm : 1 - δ ≤ orderProb fun π => SmoothTwo f (eventAt x π) N γ ε) :
    1 - δ - (N + 1) ^ 2 * 2 ^ Fintype.card C * Fintype.card C *
        (2 * Real.exp (-(2 * N * t ^ 2) / K ^ 2)) ≤
      orderProb fun π => ∀ T, ParRun f b (eventAt x π) N 0 univ 0 T → ∀ c,
        |spend f b (eventAt x π) N c - T c| ≤
          2 * (1 + (1 + γ) ^ Fintype.card C * γ) ^ Fintype.card C *
            (2 * (K / N + 2 * t) + (1 + γ) ^ Fintype.card C *
              ((2 * Fintype.card C + 1) * (Fintype.card C * ε))) := by
  classical
  have hκ0 : 0 ≤ K / (N : ℝ) := by positivity
  have h1 := orderProb_not_concentrated_le x hK0 hf hK ht
  have h2 := orderProb_not fun π => SmoothTwo f (eventAt x π) N γ ε
  rw [orderProb_not]
  have h3 : orderProb (fun π => ¬ ∀ T, ParRun f b (eventAt x π) N 0 univ 0 T → ∀ c,
        |spend f b (eventAt x π) N c - T c| ≤
          2 * (1 + (1 + γ) ^ Fintype.card C * γ) ^ Fintype.card C *
            (2 * (K / N + 2 * t) + (1 + γ) ^ Fintype.card C *
              ((2 * Fintype.card C + 1) * (Fintype.card C * ε)))) ≤
      orderProb (fun π => ¬ SmoothTwo f (eventAt x π) N γ ε) +
        orderProb fun π => ¬ Concentrated f (eventAt x π) N (2 * t) := by
    have := orderProb_exists_le (univ : Finset Bool) fun i π =>
      if i then ¬ SmoothTwo f (eventAt x π) N γ ε else ¬ Concentrated f (eventAt x π) N (2 * t)
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at this
    refine (orderProb_mono fun π hπ => ?_).trans this
    by_contra hno
    simp only [mem_univ, true_and, Bool.exists_bool, Bool.false_eq_true, ite_false, ite_true,
      not_or, not_not] at hno
    exact hπ fun T hT c =>
      abs_spend_sub_parRun_le hf hf0 hK hκ0 (by linarith) hγ hε hb hno.2 hno.1 hT c
  linarith

/-- **The corrected corollary.** If moreover [`γ ≤ D / k` for the `k` campaigns](hyp:hD), then
[with the same probability the error is at most `2 exp(D e^D) (2 (K / N + 2 t) + e^D (2 k + 1) k
ε)`](goal), in which the factors in front do not grow with the number of campaigns. -/
theorem corrected_corollary [NeZero N] [Nonempty C] {f : E → Finset C → C → ℝ} (x : Fin N → E)
    {b : C → ℝ} {K t γ ε δ D : ℝ} (hK0 : 0 < K) (hf : ∀ e A c, 0 ≤ f e A c)
    (hf0 : ∀ e A c, c ∉ A → f e A c = 0) (hK : ∀ e A c, f e A c ≤ K / N) (ht : 0 < t)
    (hγ : 0 ≤ γ) (hD : γ ≤ D / Fintype.card C) (hε : 0 ≤ ε) (hb : ∀ c, 0 ≤ b c)
    (hsm : 1 - δ ≤ orderProb fun π => SmoothTwo f (eventAt x π) N γ ε) :
    1 - δ - (N + 1) ^ 2 * 2 ^ Fintype.card C * Fintype.card C *
        (2 * Real.exp (-(2 * N * t ^ 2) / K ^ 2)) ≤
      orderProb fun π => ∀ T, ParRun f b (eventAt x π) N 0 univ 0 T → ∀ c,
        |spend f b (eventAt x π) N c - T c| ≤
          2 * Real.exp (D * Real.exp D) *
            (2 * (K / N + 2 * t) + Real.exp D *
              ((2 * Fintype.card C + 1) * (Fintype.card C * ε))) := by
  have hk : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hκ0 : 0 ≤ K / (N : ℝ) := by positivity
  have hkγ : Fintype.card C * γ ≤ D := by rw [le_div_iff₀ hk] at hD; linarith
  have hpow : ∀ y : ℝ, 0 ≤ y → (1 + y) ^ Fintype.card C ≤ Real.exp (Fintype.card C * y) :=
    fun y hy => by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) _
  have hG : (1 + γ) ^ Fintype.card C ≤ Real.exp D :=
    (hpow γ hγ).trans (Real.exp_le_exp.mpr hkγ)
  have hG0 : 0 ≤ (1 + γ) ^ Fintype.card C := by positivity
  have hH : (1 + (1 + γ) ^ Fintype.card C * γ) ^ Fintype.card C ≤
      Real.exp (D * Real.exp D) := by
    refine (hpow _ (by positivity)).trans (Real.exp_le_exp.mpr ?_)
    calc Fintype.card C * ((1 + γ) ^ Fintype.card C * γ) =
        Fintype.card C * γ * (1 + γ) ^ Fintype.card C := by ring
      _ ≤ D * Real.exp D := mul_le_mul hkγ hG hG0 ((by positivity : (0 : ℝ) ≤ _).trans hkγ)
  refine (corrected_main_theorem x hK0 hf hf0 hK ht hγ hε hb hsm).trans
    (orderProb_mono fun π h T hT c => (h T hT c).trans ?_)
  gcongr

end ExperimentLib.Heymann
