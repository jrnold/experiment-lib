/-
M18j: Ugander & Yin (2023), Theorems 4.6–4.9 and 4.14–4.15 under plain complete randomization at
the paper's rate (arXiv:2009.02297, §4.1.3 and §4.2).

`UganderYinPlainComplete.lean` proves these theorems with an additive term of order
`(d_max + 1)³/n`. Lemma B.6 (`π_ij ≤ πᵢπⱼ` for far pairs) would remove it, but the lemma is false
for this design too (exact arithmetic in Python, not in Lean;
`docs/notes/ugander-yin-proof-check.md`, finding 3b). This file replaces the
term by one of the order of the paper's own bound.

## Main results

* `two_pow_avoidAvg_le_one`, `one_sub_le_two_pow_avoidAvg`: averaged over the coin that rounds
  `K/2`, `1 − a(a − 1)/K ≤ 2^a Pr(a fixed clusters all in arm x) ≤ 1`.
* `pcr_far_pair_add`: with `δ = 3(d_max + 1)/(4n)`, far pairs have `π_ij ≤ (πᵢ + δ)(πⱼ + δ)`.
* `var_hatY_pcr_le_sharp`: `Var Ŷ ≤ (1/n²) ∑ᵢ Ȳ²|B₄(i)|/πᵢ + ((1 + u)² − 1)Ȳ²` with
  `u = (1/n) ∑ᵢ δ/πᵢ`, for any positive weights and every `n`.
* `var_hatY_pcr_le_growth_sharp`, `var_htExp_pcr_le_sharp`: Theorems 4.7–4.8 with
  `u = 3κ(d_max + 1)²/(2n)`, the paper's rate.
* `var_hatY_pcr_le_of_ball_sum_le_sharp`, `var_htExp_pcr_le_of_ball_sum_le_sharp`: Theorems
  4.14–4.15 with `u = 3λ(d_max + 1)/(2n)`.
* `tendsto_var_htExp_pcr_sharp`, `tendsto_var_htExp_pcr_of_const_kappa_sharp`: Theorem 4.9 under
  the paper's rate conditions, including `d_max = o(n^{1/2})` for fixed `κ`.

Everything here is at `p = 1/2` and for plain complete randomization. The paper's own complete
randomization pairs clusters by size, and these theorems say nothing about it.

See `docs/notes/ugander-yin-proof-check.md` (finding 3b).
-/
module

public import ExperimentLib.Papers.UganderYin.UganderYinPlainComplete
@[expose] public section

open scoped BigOperators Topology
open Finset Filter Asymptotics
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

namespace PlainCR

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### The rounding coin averages out the first-order error -/

/-- The [probability that `a` fixed clusters of `K` are all in one arm](goal), averaged over the
coin that rounds `K/2`. -/
noncomputable def avoidAvg (K a : ℕ) : ℝ := (avoid K (K / 2) a + avoid K ((K + 1) / 2) a) / 2

/-- [All clusters of `S`](hyp:S) are in [arm `x`](hyp:x) with [probability
`avoidAvg K |S|`](goal). -/
lemma Pr_halfSub_armEv (L : Finset U) {S : Finset U} (hS : S ⊆ L) (x : Bool) :
    (halfSub L).Pr (fun ω => armEv S x ω.2) = avoidAvg L.card S.card := by
  rw [Pr_halfSub, Pr_subDesign_armEv L _ _ hS, Pr_subDesign_armEv L _ _ hS]
  have h1 : L.card - L.card / 2 = (L.card + 1) / 2 := by omega
  have h2 : L.card - (L.card + 1) / 2 = L.card / 2 := by omega
  cases x
  · simp [sOf, tOf, avoidAvg]
  · simp only [sOf, tOf, avoidAvg, h1, h2, ite_true, Bool.false_eq_true, ite_false]
    ring

/-- From the second cluster on, each factor is at most `1/2`. -/
lemma avoid_succ_le_half (K s a : ℕ) (hs2 : K ≤ 2 * s + 1) (hs : s ≤ K) (ha1 : 1 ≤ a)
    (ha : a < K) : avoid K s (a + 1) ≤ avoid K s a / 2 := by
  rw [avoid_succ K s a hs ha, div_eq_mul_one_div (avoid K s a)]
  refine mul_le_mul_of_nonneg_left ?_ (avoid_nonneg K s a)
  have hpos : (0 : ℝ) < ((K - a : ℕ) : ℝ) := by exact_mod_cast (show 0 < K - a by omega)
  rw [div_le_iff₀ hpos]
  have : ((2 * (K - a - s) : ℕ) : ℝ) ≤ ((K - a : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * (K - a - s) ≤ K - a by omega)
  push_cast at this ⊢
  linarith

lemma avoidAvg_zero (K : ℕ) : avoidAvg K 0 = 1 := by
  unfold avoidAvg
  rw [avoid_zero K _ (by omega), avoid_zero K _ (by omega)]; norm_num

lemma avoidAvg_one (K : ℕ) (hK : 0 < K) : avoidAvg K 1 = 1 / 2 := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hs : ∀ s ≤ K, avoid K s 1 = ((K - 0 - s : ℕ) : ℝ) / ((K - 0 : ℕ) : ℝ) := fun s h => by
    have := avoid_succ K s 0 h hK
    rwa [avoid_zero K s h, one_mul] at this
  unfold avoidAvg
  rw [hs _ (by omega), hs _ (by omega)]
  have h : ((K - 0 - K / 2 : ℕ) : ℝ) + ((K - 0 - (K + 1) / 2 : ℕ) : ℝ) = K := by
    exact_mod_cast (show K - 0 - K / 2 + (K - 0 - (K + 1) / 2) = K by omega)
  rw [← add_div, h, Nat.sub_zero, div_self hK']

/-- **Upper bound**: [`2^a Pr(a clusters in one arm) ≤ 1`](goal) for [`a ≤ K`](hyp:ha), so plain
complete randomization never exceeds independent randomization once the coin is averaged. -/
theorem two_pow_avoidAvg_le_one (K a : ℕ) (ha : a ≤ K) : 2 ^ a * avoidAvg K a ≤ 1 := by
  induction a with
  | zero => simp [avoidAvg_zero]
  | succ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | h0
    · rw [zero_add, avoidAvg_one K (by omega)]; norm_num
    · have h1 := avoid_succ_le_half K (K / 2) a (by omega) (by omega) h0 (by omega)
      have h2 := avoid_succ_le_half K ((K + 1) / 2) a (by omega) (by omega) h0 (by omega)
      have h3 : avoidAvg K (a + 1) ≤ avoidAvg K a / 2 := by unfold avoidAvg; linarith
      calc 2 ^ (a + 1) * avoidAvg K (a + 1) ≤ 2 ^ (a + 1) * (avoidAvg K a / 2) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 ^ a * avoidAvg K a := by rw [pow_succ]; ring
        _ ≤ 1 := ih (by omega)

/-- Avoiding a larger set is less likely: [`avoid K t a ≤ avoid K s a`](goal) for
[`s ≤ t ≤ K`](hyp:hst,ht). -/
lemma avoid_anti (K s t a : ℕ) (hst : s ≤ t) (ht : t ≤ K) (ha : a ≤ K) :
    avoid K t a ≤ avoid K s a := by
  induction a with
  | zero => rw [avoid_zero K t ht, avoid_zero K s (hst.trans ht)]
  | succ a ih =>
    rw [avoid_succ K t a ht (by omega), avoid_succ K s a (hst.trans ht) (by omega)]
    refine mul_le_mul (ih (by omega)) ?_ (factor_nonneg K t a) (avoid_nonneg K s a)
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show K - a - t ≤ K - a - s by omega))
      (Nat.cast_nonneg _)

/-- **Lower bound**: [`1 − a(a − 1)/K ≤ 2^a Pr(a clusters in one arm)`](goal) for
[`a ≤ K`](hyp:ha). -/
theorem one_sub_le_two_pow_avoidAvg (K a : ℕ) (ha : a ≤ K) :
    1 - (a : ℝ) * (a - 1) / K ≤ 2 ^ a * avoidAvg K a := by
  induction a with
  | zero => simp [avoidAvg_zero]
  | succ a ih =>
    have hK : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hnn : 0 ≤ 2 ^ (a + 1) * avoidAvg K (a + 1) := by
      unfold avoidAvg
      have := avoid_nonneg K (K / 2) (a + 1)
      have := avoid_nonneg K ((K + 1) / 2) (a + 1)
      positivity
    by_cases h2 : 2 * a ≤ K
    · have ih' := ih (by omega)
      have hKa : (0 : ℝ) < (K : ℝ) - a := by
        have : (a : ℝ) < K := by exact_mod_cast (show a < K by omega)
        linarith
      have h2' : 2 * (a : ℝ) ≤ K := by exact_mod_cast h2
      set P := avoid K ((K + 1) / 2) a
      set Q := avoid K (K / 2) a
      have hPQ : P ≤ Q := avoid_anti K _ _ a (by omega) (by omega) (by omega)
      -- the average gains at least the factor `(K/2 − a)/(K − a)`
      have hstep : avoidAvg K a * (((K : ℝ) - 2 * a) / (2 * (K - a))) ≤ avoidAvg K (a + 1) := by
        unfold avoidAvg
        rw [avoid_succ K _ a (by omega) (by omega), avoid_succ K _ a (by omega) (by omega),
          Nat.cast_sub (show a ≤ K by omega)]
        set f1 := ((K - a - K / 2 : ℕ) : ℝ)
        set f2 := ((K - a - (K + 1) / 2 : ℕ) : ℝ)
        have hf : (K : ℝ) - 2 * a ≤ f1 + f2 := by
          have : (K : ℝ) ≤ f1 + f2 + 2 * a := by
            simp only [f1, f2]
            exact_mod_cast (show K ≤ K - a - K / 2 + (K - a - (K + 1) / 2) + 2 * a by omega)
          linarith
        have hf12 : f2 ≤ f1 := by
          simp only [f1, f2]
          exact_mod_cast (show K - a - (K + 1) / 2 ≤ K - a - K / 2 by omega)
        have hP0 : 0 ≤ P := avoid_nonneg _ _ _
        have hkey : (Q + P) * ((K : ℝ) - 2 * a) ≤ 2 * (Q * f1 + P * f2) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hPQ) (sub_nonneg.mpr hf12),
            mul_le_mul_of_nonneg_left hf (by linarith : 0 ≤ Q + P)]
        rw [show (Q + P) / 2 * (((K : ℝ) - 2 * a) / (2 * (K - a)))
            = ((Q + P) * ((K : ℝ) - 2 * a)) / (4 * (K - a)) by field_simp; ring,
          show (Q * (f1 / ((K : ℝ) - a)) + P * (f2 / (K - a))) / 2
            = (2 * (Q * f1 + P * f2)) / (4 * (K - a)) by field_simp; ring]
        exact div_le_div_of_nonneg_right hkey (by linarith)
      set r := ((K : ℝ) - 2 * a) / (K - a)
      have hr0 : 0 ≤ r := div_nonneg (by linarith) hKa.le
      have hr : 1 - 2 * a / K ≤ r := by
        simp only [r]
        rw [le_div_iff₀ hKa, sub_mul, one_mul, div_mul_eq_mul_div, sub_le_iff_le_add,
          ← sub_le_iff_le_add', le_div_iff₀ hK]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (sub_nonneg.mpr h2')]
      have hr1 : r ≤ 1 := by
        simp only [r]; rw [div_le_one hKa]; linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
      have e : 2 ^ a * avoidAvg K a * r ≤ 2 ^ (a + 1) * avoidAvg K (a + 1) := by
        have := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ 2 ^ (a + 1))
        refine le_trans (le_of_eq ?_) this
        simp only [r]; rw [pow_succ]; field_simp
      refine le_trans ?_ ((mul_le_mul_of_nonneg_right ih' hr0).trans e)
      have hv : 0 ≤ (a : ℝ) * (a - 1) / K := by
        refine div_nonneg ?_ hK.le
        rcases Nat.eq_zero_or_pos a with rfl | h0
        · simp
        · have : (1 : ℝ) ≤ a := by exact_mod_cast h0
          nlinarith
      have e2 : ((a + 1 : ℕ) : ℝ) * (((a + 1 : ℕ) : ℝ) - 1) / K
          = (a : ℝ) * (a - 1) / K + 2 * a / K := by push_cast; field_simp; ring
      rw [e2]
      nlinarith [mul_nonneg hv (sub_nonneg.mpr hr1)]
    · refine le_trans ?_ hnn
      rw [sub_nonpos, le_div_iff₀ hK, one_mul]
      exact_mod_cast (show (K : ℤ) ≤ ((a + 1 : ℕ) : ℤ) * (((a + 1 : ℕ) : ℤ) - 1) by
        push_cast; nlinarith [show (K : ℤ) + 1 ≤ 2 * a by omega, show (1 : ℤ) ≤ a by omega])

/-- [`a(a − 1)/2^a ≤ 3/4`](goal) for every natural number, with equality at `a = 3, 4`. -/
lemma mul_pred_le_two_pow (a : ℕ) : (a : ℝ) * (a - 1) * (1 / 2) ^ a ≤ 3 / 4 := by
  have h : ∀ b : ℕ, 4 * (((b + 3 : ℕ) : ℝ) * (((b + 3 : ℕ) : ℝ) - 1)) ≤ 3 * 2 ^ (b + 3) := by
    intro b
    induction b with
    | zero => norm_num
    | succ b ih =>
      rw [show b + 1 + 3 = (b + 3) + 1 by ring, pow_succ]
      push_cast at ih ⊢
      nlinarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]
  match a with
  | 0 => norm_num
  | 1 => norm_num
  | 2 => norm_num
  | b + 3 => linarith [h b]

/-! ### Far pairs -/

/-- The additive correction [`δ = 3(d_max + 1)/(4n)`](goal). -/
noncomputable def farDelta (n : ℝ) (dmax : ℕ) : ℝ := 3 * ((dmax : ℝ) + 1) / (4 * n)

/-- The exposure probability falls short of its value `E 2^{−|Sᵢ|}` under independent
randomization by at most `δ`: [`E 2^{−|Sᵢ|} ≤ πᵢ + δ`](goal), for [positive weights](hyp:hw) and
[maximum degree `d_max`](hyp:hdeg). -/
theorem pow_clusSet_le_expProb_add (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (dmax : ℕ)
    (hdeg : ∀ v, G.deg v ≤ dmax) (x : Bool) (i : U) :
    (rankDesign (Tok w)).E (fun θ => (1 / 2 : ℝ) ^ (clusSet G (hopMax G w θ) i).card)
      ≤ expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) i
        + farDelta (Fintype.card U) dmax := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  rw [← (rankDesign (Tok w)).E_const (farDelta (Fintype.card U) dmax)]
  unfold pcrDesign
  rw [expProb_mixDesign, ← FiniteDesign.E_add]
  refine FiniteDesign.E_mono _ fun θ => ?_
  rw [pcr_cond_exp, Pr_halfSub_armEv _ (clusSet_subset_labels G w θ i)]
  set a := (clusSet G (hopMax G w θ) i).card
  set K := (labels G w θ).card
  have haK : a ≤ K := Finset.card_le_card (clusSet_subset_labels G w θ i)
  have hKn : (Fintype.card U : ℝ) ≤ (K : ℝ) * ((dmax : ℝ) + 1) := by
    exact_mod_cast card_univ_le_labels G hw θ dmax hdeg
  have hA : (0 : ℝ) < (dmax : ℝ) + 1 := by positivity
  have hK : (0 : ℝ) < K := by
    by_contra h
    have : (K : ℝ) * ((dmax : ℝ) + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hA.le
    linarith
  have hlow := one_sub_le_two_pow_avoidAvg K a haK
  have hhalf : (0 : ℝ) < (1 / 2) ^ a := by positivity
  have h1 := mul_le_mul_of_nonneg_left hlow hhalf.le
  rw [← mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, one_mul] at h1
  have h2 : (a : ℝ) * (a - 1) * (1 / 2) ^ a / K ≤ farDelta (Fintype.card U) dmax := by
    unfold farDelta
    rw [div_le_div_iff₀ hK (by positivity)]
    calc (a : ℝ) * (a - 1) * (1 / 2) ^ a * (4 * (Fintype.card U : ℝ))
        ≤ 3 / 4 * (4 * (Fintype.card U : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_pred_le_two_pow a) (by positivity)
      _ ≤ 3 * ((dmax : ℝ) + 1) * K := by nlinarith
  have e : (1 / 2 : ℝ) ^ a * (1 - (a : ℝ) * (a - 1) / K)
      = (1 / 2) ^ a - (a : ℝ) * (a - 1) * (1 / 2) ^ a / K := by ring
  rw [e] at h1
  linarith

/-- **Far pairs under plain complete randomization, additive form.** For [a graph](hyp:G) with
[positive weights](hyp:hw) and [maximum degree `d_max`](hyp:hdeg), [units more than four hops
apart](hyp:hij) have [`π_ij ≤ (πᵢ + δ)(πⱼ + δ)`, `δ = 3(d_max + 1)/(4n)`](goal), for [either
arm](hyp:x) and every `n`. Lemma B.6 would be the case `δ = 0`. It is false for this design, by a
counterexample checked in exact arithmetic in Python (`test_lemma_B_6_fails_plain_complete`), not
in Lean. -/
theorem pcr_far_pair_add (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (dmax : ℕ)
    (hdeg : ∀ v, G.deg v ≤ dmax) (x : Bool) {i j : U} (hij : j ∉ G.ball 4 i) :
    jointProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) (fullExp G x) i j
      ≤ (expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) i
            + farDelta (Fintype.card U) dmax)
        * (expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) j
            + farDelta (Fintype.card U) dmax) := by
  have hi := pow_clusSet_le_expProb_add G hw dmax hdeg x i
  have hj := pow_clusSet_le_expProb_add G hw dmax hdeg x j
  have hdisj := disjoint_ball_two G hij
  refine le_trans ?_ (mul_le_mul hi hj (FiniteDesign.E_nonneg _ fun _ => by positivity)
    ((FiniteDesign.E_nonneg _ fun _ => by positivity).trans hi))
  rw [← E_mul_of_orderLocal (tok_disjoint hdisj) (orderLocal_pow_clusSet G hw i _)
    (orderLocal_pow_clusSet G hw j _)]
  unfold pcrDesign
  rw [jointProb_mixDesign]
  refine FiniteDesign.E_mono _ fun θ => ?_
  have hsub := Finset.union_subset (clusSet_subset_labels G w θ i) (clusSet_subset_labels G w θ j)
  rw [pcr_cond_joint, Pr_halfSub_armEv _ hsub]
  have hcard := Finset.card_union_of_disjoint
    (Finset.disjoint_of_subset_left (clusSet_hopMax_subset G hw θ i)
      (Finset.disjoint_of_subset_right (clusSet_hopMax_subset G hw θ j) hdisj))
  rw [← pow_add, ← hcard]
  have h := two_pow_avoidAvg_le_one _ _ (Finset.card_le_card hsub)
  rw [one_div_pow, le_div_iff₀ (by positivity)]
  linarith

/-! ### Theorems 4.6–4.8 -/

/-- **Theorem 4.6 under plain complete randomization, at the paper's rate.** For [a
graph](hyp:G) with [positive weights](hyp:hw) and [maximum degree `d_max`](hyp:hdeg), and
[responses in `[0, Ȳ]`](hyp:hy),
[`Var Ŷˣ ≤ (1/n²) ∑ᵢ Ȳ²|B₄(i)|/πᵢ + ((1 + u)² − 1)Ȳ²`, `u = (1/n) ∑ᵢ δ/πᵢ`,
`δ = 3(d_max + 1)/(4n)`](goal), for [either arm](hyp:x). -/
theorem var_hatY_pcr_le_sharp (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (dmax : ℕ)
    (hdeg : ∀ v, G.deg v ≤ dmax) (x : Bool) (y : U → ℝ) (Ybar : ℝ)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ Ybar) :
    (pcrDesign G w).Var (hatY (pcrDesign G w) (rgcrAssign G w) (fullExp G x) y)
      ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, Ybar ^ 2 * (G.ball 4 i).card
          / expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) i
        + ((1 + 1 / (Fintype.card U : ℝ) * ∑ i, farDelta (Fintype.card U) dmax
            / expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) i) ^ 2 - 1) * Ybar ^ 2 := by
  set π := fun i => expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) i with hπdef
  set δ := farDelta (Fintype.card U) dmax
  have hπ : ∀ i, 0 < π i := pcr_expProb_pos G hw x
  have hδ : 0 ≤ δ := by simp only [δ, farDelta]; positivity
  have hq : ∀ i, 0 ≤ δ / π i := fun i => div_nonneg hδ (hπ i).le
  refine (var_hatY_le_far_pairwise _ _ G x y Ybar hy hπ
    (fun i j => (1 + δ / π i) * (1 + δ / π j) - 1)
    (fun i j => by nlinarith [hq i, hq j, mul_nonneg (hq i) (hq j)]) fun i j hij => ?_).trans
    (add_le_add le_rfl ?_)
  · refine (pcr_far_pair_add G hw dmax hdeg x hij).trans (le_of_eq ?_)
    have h1 := (hπ i).ne'
    have h2 := (hπ j).ne'
    simp only [hπdef] at h1 h2 ⊢
    field_simp
    ring
  · set n : ℝ := (Fintype.card U : ℝ)
    set T := ∑ i, δ / π i
    have e : ∑ i, ∑ j, ((1 + δ / π i) * (1 + δ / π j) - 1) = (n + T) ^ 2 - n ^ 2 := by
      have h1 : ∑ i, (1 + δ / π i) = n + T := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      simp only [Finset.sum_sub_distrib, ← Finset.sum_mul_sum, h1, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      ring
    rw [e]
    by_cases h0 : n = 0
    · rw [h0]; simp
    · refine le_of_eq ?_
      field_simp

omit [DecidableEq U] in
/-- If [`1/πᵢ ≤ L`](hyp:hL) for all units, the correction `u` is at most
`3L(d_max + 1)/(4n)` ([the bound](goal)). -/
lemma avg_farDelta_le (dmax : ℕ) (π : U → ℝ) (L : ℝ) (hL : ∀ i, 1 / π i ≤ L) :
    1 / (Fintype.card U : ℝ) * ∑ i, farDelta (Fintype.card U) dmax / π i
      ≤ 3 * L * ((dmax : ℝ) + 1) / (4 * (Fintype.card U : ℝ)) := by
  set n : ℝ := (Fintype.card U : ℝ) with hn
  have hδ : 0 ≤ farDelta n dmax := by simp only [farDelta, hn]; positivity
  have h : ∑ i, farDelta n dmax / π i ≤ n * (farDelta n dmax * L) := by
    refine (Finset.sum_le_sum (g := fun _ => farDelta n dmax * L) fun i _ => ?_).trans_eq ?_
    · rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (hL i) hδ
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  unfold farDelta
  by_cases h0 : n = 0
  · rw [h0]; simp
  · field_simp

/-- The correction term grows with `u`. -/
lemma sq_corr_mono {u v Y : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ((1 + u) ^ 2 - 1) * Y ^ 2 ≤ ((1 + v) ^ 2 - 1) * Y ^ 2 :=
  mul_le_mul_of_nonneg_right
    (sub_le_sub_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) 1) (sq_nonneg _)

/-- The correction `u` of `var_hatY_pcr_le_sharp` is nonnegative. -/
lemma avg_farDelta_nonneg (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (dmax : ℕ) (x : Bool) :
    0 ≤ 1 / (Fintype.card U : ℝ) * ∑ i, farDelta (Fintype.card U) dmax
      / expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) i :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    div_nonneg (by unfold farDelta; positivity) (pcr_expProb_pos G hw x i).le)

/-- If [`1/πᵢ ≤ L`](hyp:hL) and [`|B₄(i)| ≤ M`](hyp:hM), then
[`Var Ŷˣ ≤ Ȳ²ML/n + ((1 + u)² − 1)Ȳ²` with `u = 3L(d_max + 1)/(4n)`](goal). -/
theorem var_hatY_pcr_le_of_bounds (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (dmax : ℕ)
    (hdeg : ∀ v, G.deg v ≤ dmax) (x : Bool) (y : U → ℝ) (Ybar : ℝ)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ Ybar) (L M : ℝ)
    (hL : ∀ i, 1 / expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) i ≤ L)
    (hM : ∀ i, ((G.ball 4 i).card : ℝ) ≤ M) :
    (pcrDesign G w).Var (hatY (pcrDesign G w) (rgcrAssign G w) (fullExp G x) y)
      ≤ Ybar ^ 2 * M * L / (Fintype.card U : ℝ)
        + ((1 + 3 * L * ((dmax : ℝ) + 1) / (4 * (Fintype.card U : ℝ))) ^ 2 - 1) * Ybar ^ 2 := by
  refine (var_hatY_pcr_le_sharp G hw dmax hdeg x y Ybar hy).trans (add_le_add ?_
    (sq_corr_mono (avg_farDelta_nonneg G hw dmax x) (avg_farDelta_le dmax _ L hL)))
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => Ybar ^ 2 * M * L)
    fun i _ => ?_) (sq_nonneg _)).trans_eq (inv_card_sq_mul_sum_const _)
  have hπ := pcr_expProb_pos G hw x i
  have hM0 : 0 ≤ M := (Nat.cast_nonneg _).trans (hM i)
  rw [div_eq_mul_one_div]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hM i) (sq_nonneg _)) (hL i)
    (one_div_nonneg.mpr hπ.le) (mul_nonneg (sq_nonneg _) hM0)

/-- Unit weights: [`1/πᵢ ≤ 2κ(d_max + 1)`](goal) under [restricted growth `κ`](hyp:hG) and
[maximum degree `d_max`](hyp:hdeg). -/
lemma one_div_pcr_expProb_unitW_le (G : Graph U) (dmax : ℕ) (hdeg : ∀ v, G.deg v ≤ dmax) (κ : ℝ)
    (hG : G.RestrictedGrowth κ) (x : Bool) (i : U) :
    1 / expProb (pcrDesign G unitW) (rgcrAssign G unitW) (fullExp G x) i
      ≤ 2 * (κ * ((dmax : ℝ) + 1)) := by
  refine one_div_pcr_expProb_le G unitW_pos _ (fun j => ?_) x i
  rw [sum_unitW, show ((unitW : U → ℕ) j : ℝ) = 1 by simp [unitW], mul_one]
  simpa using card_ball_le G hG dmax hdeg j 1

/-- **Theorem 4.7 under plain complete randomization, at the paper's rate.** On [a
graph](hyp:G) with [maximum degree `d_max`](hyp:hdeg) and [restricted growth `κ`](hyp:hG),
[responses in `[0, Ȳ]`](hyp:hy) give
[`Var Ŷˣ ≤ 2Ȳ²(d_max + 1)²κ⁴/n + ((1 + u)² − 1)Ȳ²`, `u = 3κ(d_max + 1)²/(2n)`](goal). The first
term is the paper's bound at `p = 1/2`. -/
theorem var_hatY_pcr_le_growth_sharp (G : Graph U) (dmax : ℕ) (hdeg : ∀ v, G.deg v ≤ dmax) (κ : ℝ)
    (hG : G.RestrictedGrowth κ) (x : Bool) (y : U → ℝ) (Ybar : ℝ)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ Ybar) :
    (pcrDesign G unitW).Var (hatY (pcrDesign G unitW) (rgcrAssign G unitW) (fullExp G x) y)
      ≤ 2 * Ybar ^ 2 * ((dmax : ℝ) + 1) ^ 2 * κ ^ 4 / (Fintype.card U : ℝ)
        + ((1 + 3 * κ * ((dmax : ℝ) + 1) ^ 2 / (2 * (Fintype.card U : ℝ))) ^ 2 - 1)
          * Ybar ^ 2 := by
  refine (var_hatY_pcr_le_of_bounds G unitW_pos dmax hdeg x y Ybar hy _ _
    (one_div_pcr_expProb_unitW_le G dmax hdeg κ hG x)
    (fun i => card_ball_le G hG dmax hdeg i 3)).trans_eq ?_
  congr 1
  · ring
  · congr 4
    rw [show 4 * (Fintype.card U : ℝ) = 2 * (2 * (Fintype.card U : ℝ)) by ring,
      show 3 * (2 * (κ * ((dmax : ℝ) + 1))) * ((dmax : ℝ) + 1)
        = 2 * (3 * κ * ((dmax : ℝ) + 1) ^ 2) by ring,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- **Theorem 4.8 under plain complete randomization, at the paper's rate.** Under the
conditions of `var_hatY_pcr_le_growth_sharp`, with [properly specified potential
outcomes](hyp:hspec) in [`[0, Ȳ]`](hyp:hy1,hy0),
[`Var τ̂ ≤ 8Ȳ²(d_max + 1)²κ⁴/n + 4((1 + u)² − 1)Ȳ²`, `u = 3κ(d_max + 1)²/(2n)`](goal). -/
theorem var_htExp_pcr_le_sharp (G : Graph U) (dmax : ℕ) (hdeg : ∀ v, G.deg v ≤ dmax) (κ : ℝ)
    (hG : G.RestrictedGrowth κ)
    (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec (fullExp G true) (fullExp G false) μ)
    (Ybar : ℝ) (hy1 : ∀ i, 0 ≤ μ i (fun _ => true) ∧ μ i (fun _ => true) ≤ Ybar)
    (hy0 : ∀ i, 0 ≤ μ i (fun _ => false) ∧ μ i (fun _ => false) ≤ Ybar) :
    (pcrDesign G unitW).Var (htExp (pcrDesign G unitW) (rgcrAssign G unitW) (fullExp G true)
        (fullExp G false) μ)
      ≤ 8 * Ybar ^ 2 * ((dmax : ℝ) + 1) ^ 2 * κ ^ 4 / (Fintype.card U : ℝ)
        + 4 * ((1 + 3 * κ * ((dmax : ℝ) + 1) ^ 2 / (2 * (Fintype.card U : ℝ))) ^ 2 - 1)
          * Ybar ^ 2 := by
  have h1 := var_hatY_pcr_le_growth_sharp G dmax hdeg κ hG true _ Ybar hy1
  have h0 := var_hatY_pcr_le_growth_sharp G dmax hdeg κ hG false _ Ybar hy0
  rw [var_htExp_decomp (pcrDesign G unitW) _ _ _ μ hspec, ← FiniteDesign.Var_sub]
  refine (var_sub_le (pcrDesign G unitW) _ _).trans ((add_le_add
    (mul_le_mul_of_nonneg_left h1 (by norm_num)) (mul_le_mul_of_nonneg_left h0 (by norm_num))).trans
    (le_of_eq (by ring)))

/-! ### Theorems 4.14 and 4.15 (spectral weights) -/

/-- **Theorem 4.14 under plain complete randomization, at the paper's rate.** With [positive
weights satisfying `∑_{j∈B₂(i)} wⱼ ≤ λ wᵢ`](hyp:hlam), [maximum degree `d_max`](hyp:hdeg),
[restricted growth `κ`](hyp:hG) and [responses in `[0, Ȳ]`](hyp:hy),
[`Var Ŷˣ ≤ 2Ȳ²λ(d_max + 1)κ³/n + ((1 + u)² − 1)Ȳ²`, `u = 3λ(d_max + 1)/(2n)`](goal). -/
theorem var_hatY_pcr_le_of_ball_sum_le_sharp (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i)
    (lam : ℝ) (hlam : ∀ i, ∑ j ∈ G.ball 2 i, (w j : ℝ) ≤ lam * w i) (dmax : ℕ)
    (hdeg : ∀ v, G.deg v ≤ dmax) (κ : ℝ) (hG : G.RestrictedGrowth κ) (x : Bool) (y : U → ℝ)
    (Ybar : ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ Ybar) :
    (pcrDesign G w).Var (hatY (pcrDesign G w) (rgcrAssign G w) (fullExp G x) y)
      ≤ 2 * Ybar ^ 2 * lam * ((dmax : ℝ) + 1) * κ ^ 3 / (Fintype.card U : ℝ)
        + ((1 + 3 * lam * ((dmax : ℝ) + 1) / (2 * (Fintype.card U : ℝ))) ^ 2 - 1)
          * Ybar ^ 2 := by
  refine (var_hatY_pcr_le_of_bounds G hw dmax hdeg x y Ybar hy _ _
    (one_div_pcr_expProb_le G hw lam hlam x)
    (fun i => card_ball_le G hG dmax hdeg i 3)).trans_eq ?_
  congr 1
  · ring
  · congr 4
    rw [show 4 * (Fintype.card U : ℝ) = 2 * (2 * (Fintype.card U : ℝ)) by ring,
      show 3 * (2 * lam) * ((dmax : ℝ) + 1) = 2 * (3 * lam * ((dmax : ℝ) + 1)) by ring,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- **Theorem 4.15 under plain complete randomization, at the paper's rate.** Under the
conditions of `var_hatY_pcr_le_of_ball_sum_le_sharp`, with [properly specified potential
outcomes](hyp:hspec) in [`[0, Ȳ]`](hyp:hy1,hy0),
[`Var τ̂ ≤ 8Ȳ²λ(d_max + 1)κ³/n + 4((1 + u)² − 1)Ȳ²`, `u = 3λ(d_max + 1)/(2n)`](goal). -/
theorem var_htExp_pcr_le_of_ball_sum_le_sharp (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i)
    (lam : ℝ) (hlam : ∀ i, ∑ j ∈ G.ball 2 i, (w j : ℝ) ≤ lam * w i) (dmax : ℕ)
    (hdeg : ∀ v, G.deg v ≤ dmax) (κ : ℝ) (hG : G.RestrictedGrowth κ)
    (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec (fullExp G true) (fullExp G false) μ)
    (Ybar : ℝ) (hy1 : ∀ i, 0 ≤ μ i (fun _ => true) ∧ μ i (fun _ => true) ≤ Ybar)
    (hy0 : ∀ i, 0 ≤ μ i (fun _ => false) ∧ μ i (fun _ => false) ≤ Ybar) :
    (pcrDesign G w).Var (htExp (pcrDesign G w) (rgcrAssign G w) (fullExp G true)
        (fullExp G false) μ)
      ≤ 8 * Ybar ^ 2 * lam * ((dmax : ℝ) + 1) * κ ^ 3 / (Fintype.card U : ℝ)
        + 4 * ((1 + 3 * lam * ((dmax : ℝ) + 1) / (2 * (Fintype.card U : ℝ))) ^ 2 - 1)
          * Ybar ^ 2 := by
  have h1 := var_hatY_pcr_le_of_ball_sum_le_sharp G hw lam hlam dmax hdeg κ hG true _ Ybar hy1
  have h0 := var_hatY_pcr_le_of_ball_sum_le_sharp G hw lam hlam dmax hdeg κ hG false _ Ybar hy0
  rw [var_htExp_decomp (pcrDesign G w) _ _ _ μ hspec, ← FiniteDesign.Var_sub]
  refine (var_sub_le (pcrDesign G w) _ _).trans ((add_le_add
    (mul_le_mul_of_nonneg_left h1 (by norm_num)) (mul_le_mul_of_nonneg_left h0 (by norm_num))).trans
    (le_of_eq (by ring)))

/-! ### Theorem 4.9 -/

section Thm49

variable {V : ℕ → Type*} [∀ t, Fintype (V t)] [∀ t, DecidableEq (V t)]

omit [Fintype U] in
/-- Restricted growth on a nonempty graph forces [`κ ≥ 1`](goal). -/
lemma one_le_of_restrictedGrowth (G : Graph U) {κ : ℝ} (hG : G.RestrictedGrowth κ) (v : U) :
    1 ≤ κ := by
  have h := hG v 1 le_rfl
  have hpos : (0 : ℝ) < (G.ball 1 v).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨v, G.mem_ball_self 1 v⟩
  have hmono : ((G.ball 1 v).card : ℝ) ≤ (G.ball (1 + 1) v).card := by
    exact_mod_cast Finset.card_le_card (G.ball_mono (by omega) v)
  by_contra hk
  nlinarith [not_le.mp hk]

/-- **Theorem 4.9 under plain complete randomization, general form, with no extra rate.** Take [a
sequence of graphs](hyp:G) with [`n → ∞`](hyp:hn), [maximum degrees `d_max(t)`](hyp:hdeg),
[restricted growth `κ(t)`](hyp:hG), and [properly specified](hyp:hspec) responses in
[`[0, Ȳ]`](hyp:hy1,hy0). If [`(d_max + 1)²κ⁴/n → 0`](hyp:hrate), then [`Var τ̂ → 0`](goal). This is
the condition used for independent randomization in `tendsto_var_htExp_rgcr`. -/
theorem tendsto_var_htExp_pcr_sharp (G : ∀ t, Graph (V t))
    (hn : Tendsto (fun t => (Fintype.card (V t) : ℝ)) atTop atTop)
    (dmax : ℕ → ℕ) (hdeg : ∀ t v, (G t).deg v ≤ dmax t) (κ : ℕ → ℝ)
    (hG : ∀ t, (G t).RestrictedGrowth (κ t)) (μ : ∀ t, V t → (V t → Bool) → ℝ)
    (hspec : ∀ t, ExposureSpec (fullExp (G t) true) (fullExp (G t) false) (μ t)) (Ybar : ℝ)
    (hy1 : ∀ t i, 0 ≤ μ t i (fun _ => true) ∧ μ t i (fun _ => true) ≤ Ybar)
    (hy0 : ∀ t i, 0 ≤ μ t i (fun _ => false) ∧ μ t i (fun _ => false) ≤ Ybar)
    (hrate : Tendsto (fun t => ((dmax t : ℝ) + 1) ^ 2 * κ t ^ 4 / (Fintype.card (V t) : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun t => (pcrDesign (G t) unitW).Var (htExp (pcrDesign (G t) unitW)
        (rgcrAssign (G t) unitW) (fullExp (G t) true) (fullExp (G t) false) (μ t)))
      atTop (𝓝 0) := by
  set q : ℕ → ℝ := fun t => ((dmax t : ℝ) + 1) ^ 2 * κ t ^ 4 / (Fintype.card (V t) : ℝ)
  have hup : Tendsto (fun t => 8 * Ybar ^ 2 * q t
      + 4 * ((1 + 3 / 2 * q t) ^ 2 - 1) * Ybar ^ 2) atTop (𝓝 0) := by
    have hc : Continuous fun s : ℝ =>
        8 * Ybar ^ 2 * s + 4 * ((1 + 3 / 2 * s) ^ 2 - 1) * Ybar ^ 2 := by fun_prop
    have h0 := hc.tendsto 0
    simp only [mul_zero, add_zero, one_pow, sub_self, zero_mul] at h0
    exact h0.comp hrate
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun t => FiniteDesign.E_nonneg _ fun _ => sq_nonneg _)
    ((hn.eventually_gt_atTop 0).mono fun t ht => ?_)
  obtain ⟨v⟩ : Nonempty (V t) := Fintype.card_pos_iff.mp (by exact_mod_cast ht)
  have hκ := one_le_of_restrictedGrowth (G t) (hG t) v
  have hκ4 : κ t ≤ κ t ^ 4 := le_self_pow₀ hκ (by norm_num)
  have hu : 3 * κ t * ((dmax t : ℝ) + 1) ^ 2 / (2 * (Fintype.card (V t) : ℝ)) ≤ 3 / 2 * q t := by
    simp only [q]
    rw [show 3 / 2 * (((dmax t : ℝ) + 1) ^ 2 * κ t ^ 4 / (Fintype.card (V t) : ℝ))
        = 3 * κ t ^ 4 * ((dmax t : ℝ) + 1) ^ 2 / (2 * (Fintype.card (V t) : ℝ)) by field_simp]
    gcongr
  have hu0 : 0 ≤ 3 * κ t * ((dmax t : ℝ) + 1) ^ 2 / (2 * (Fintype.card (V t) : ℝ)) := by positivity
  refine (var_htExp_pcr_le_sharp (G t) (dmax t) (hdeg t) (κ t) (hG t) (μ t) (hspec t) Ybar
    (hy1 t) (hy0 t)).trans (add_le_add (le_of_eq (by simp only [q]; ring)) ?_)
  have h := mul_le_mul_of_nonneg_left (sq_corr_mono (Y := Ybar) hu0 hu) (by norm_num : (0 : ℝ) ≤ 4)
  rwa [← mul_assoc, ← mul_assoc] at h

/-- **Theorem 4.9's first case at `p = 1/2`, for plain complete randomization** (the paper's own
complete randomization pairs clusters by size), with the printed rates: [`κ` fixed](hyp:hG) and
[`d_max = o(n^{1/2})`](hyp:hd), with [`n → ∞`](hyp:hn), give [`Var τ̂ → 0`](goal). This replaces
the `o(n^{1/3})` of `tendsto_var_htExp_pcr_of_const_kappa`. -/
theorem tendsto_var_htExp_pcr_of_const_kappa_sharp (G : ∀ t, Graph (V t))
    (hn : Tendsto (fun t => (Fintype.card (V t) : ℝ)) atTop atTop)
    (dmax : ℕ → ℕ) (hdeg : ∀ t v, (G t).deg v ≤ dmax t)
    (hd : (fun t => (dmax t : ℝ)) =o[atTop] (fun t => Real.sqrt (Fintype.card (V t))))
    (κ : ℝ) (hG : ∀ t, (G t).RestrictedGrowth κ) (μ : ∀ t, V t → (V t → Bool) → ℝ)
    (hspec : ∀ t, ExposureSpec (fullExp (G t) true) (fullExp (G t) false) (μ t)) (Ybar : ℝ)
    (hy1 : ∀ t i, 0 ≤ μ t i (fun _ => true) ∧ μ t i (fun _ => true) ≤ Ybar)
    (hy0 : ∀ t i, 0 ≤ μ t i (fun _ => false) ∧ μ t i (fun _ => false) ≤ Ybar) :
    Tendsto (fun t => (pcrDesign (G t) unitW).Var (htExp (pcrDesign (G t) unitW)
        (rgcrAssign (G t) unitW) (fullExp (G t) true) (fullExp (G t) false) (μ t)))
      atTop (𝓝 0) := by
  refine tendsto_var_htExp_pcr_sharp G hn dmax hdeg (fun _ => κ) hG μ hspec Ybar hy1 hy0 ?_
  have hsq : Tendsto (fun t => ‖Real.sqrt (Fintype.card (V t))‖) atTop atTop := by
    refine (Real.tendsto_sqrt_atTop.comp hn).congr fun t => ?_
    simp [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun t => Real.sqrt (Fintype.card (V t))) :=
    (isLittleO_one_left_iff ℝ).mpr hsq
  exact rate_of_sqrt (fun t => Nat.cast_nonneg _) κ (fun _ => rfl) (hd.add h1)

end Thm49

/-- **`tendsto_var_htExp_pcr_of_const_kappa_sharp` is not vacuous**, beyond the old rate: on
[`(t+1)²` disjoint cliques of `t + 1` units](hyp:cliques), `n = (t+1)³` and `d_max = t` is of order
`n^{1/3}`, outside `o(n^{1/3})` but inside `o(n^{1/2})`, and [`Var τ̂ → 0`](goal). -/
theorem tendsto_var_htExp_pcr_cliques_pow3 :
    Tendsto (fun t => (pcrDesign (cliques ((t + 1) ^ 2) (t + 1)) unitW).Var
        (htExp (pcrDesign (cliques ((t + 1) ^ 2) (t + 1)) unitW)
          (rgcrAssign (cliques _ _) unitW) (fullExp (cliques _ _) true)
          (fullExp (cliques _ _) false) (fun i z => if z i then (1 : ℝ) else 0)))
      atTop (𝓝 0) := by
  have hcard : ∀ t : ℕ, (Fintype.card (Fin ((t + 1) ^ 2) × Fin (t + 1)) : ℝ)
      = ((t : ℝ) + 1) ^ 3 := fun t => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  have hT : Tendsto (fun t : ℕ => (t : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop
  refine tendsto_var_htExp_pcr_of_const_kappa_sharp (V := fun t => Fin ((t + 1) ^ 2) × Fin (t + 1))
    (fun t => cliques _ _) ?_ (fun t => t) (fun t v => ?_) ?_ 1
    (fun t => cliques_restrictedGrowth _ _) _ (fun t => exposureSpec_own _) 1
    (fun t i => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun t i => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
  · simp only [hcard]
    exact (tendsto_pow_atTop (by norm_num)).comp hT
  · exact (cliques_deg _ _ v).trans (by omega)
  · have hs : Tendsto (fun t : ℕ => ‖Real.sqrt ((t : ℝ) + 1)‖) atTop atTop := by
      refine (Real.tendsto_sqrt_atTop.comp hT).congr fun t => ?_
      simp [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun t : ℕ => Real.sqrt ((t : ℝ) + 1)) :=
      (isLittleO_one_left_iff ℝ).mpr hs
    have hO : (fun t : ℕ => (t : ℝ)) =O[atTop] (fun t : ℕ => (t : ℝ) + 1) :=
      IsBigO.of_bound 1 (Eventually.of_forall fun t => by
        have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
        rw [one_mul, Real.norm_of_nonneg this, Real.norm_of_nonneg (by linarith)]; linarith)
    refine (hO.mul_isLittleO h1).congr (fun t => mul_one _) fun t => ?_
    have h0 : (0 : ℝ) ≤ (t : ℝ) + 1 := by positivity
    rw [hcard, pow_succ, Real.sqrt_mul (by positivity), Real.sqrt_sq h0]

end PlainCR

end ExperimentLib
