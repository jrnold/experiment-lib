/-
M18i: Ugander & Yin (2023), Theorems 4.6–4.9 under *plain* complete randomization
(arXiv:2009.02297, §3 and §4.1.3).

The paper's complete randomization pairs clusters by size, and for that design Lemma B.6 and
Theorems 4.6–4.9 are false (`jointProb_cr_far_counterexample`,
`PairedParity.var_hatY_bound_counterexample`). Here the cluster stage is *plain* complete
randomization at `p = 1/2`: given the `K` clusters, a fair coin picks `t = ⌊K/2⌋` or `t = ⌈K/2⌉`,
and a uniformly random `t` of the `K` clusters are treated (`halfDesign`, `pcrDesign`).

* `subDesign`, `Pr_subDesign_disjoint`, `Pr_subDesign_subset`: a uniformly random `t`-subset `T`
  of `L` misses a fixed `a`-subset `S ⊆ L` with probability `C(K−a, t)/C(K, t)` (`avoid`) and
  contains it with probability `C(K−a, K−t)/C(K, K−t)`.
* `two_pow_avoid_bounds`, `halfSub_bounds`: for `|S| = a ≤ M < K` and `β = M/(K − M) ≤ 1`,
  `(1 − β)^a ≤ 2^a Pr(all of S in arm x) ≤ (1 + β)^a`: the probability is within a factor
  `(1 ± β)^a` of its value `2^{−a}` under independent randomization.
* `halfDesign_marginal`: each cluster gets each arm with probability exactly `1/2`, so
  Theorem 4.2's bound holds (`pcr_expProb_ge`).
* `card_univ_le_labels`: 1-hop-max has at least `n/(d_max + 1)` clusters.
* `pcr_far_pair` (**Lemma B.6, multiplicative form**): units more than four hops apart have
  `π_ij ≤ (n/(n − 4A²))^{2A} πᵢπⱼ` with `A = d_max + 1`, whenever `n > 4A²`.
* `var_hatY_le_far`: Theorem 4.6's argument for any design whose far pairs satisfy
  `π_ij ≤ (1 + γ)πᵢπⱼ`: `Var Ŷ ≤ (1/n²) ∑ᵢ Ȳ²|B₄(i)|/πᵢ + γȲ²`.
* `var_hatY_pcr_le`, `var_hatY_pcr_le_growth`, `var_htExp_pcr_le`: Theorems
  4.6–4.8 for plain complete randomization with the additive term `γȲ²`,
  `γ = (n/(n − 4A²))^{2A} − 1 ≤ exp(8A³/(n − 4A²)) − 1 = O((d_max + 1)³/n)`. The term comes
  from the multiplicative proof. `UganderYinPlainSharp.lean` replaces it by a term of the order
  of the paper's own bound. Lemma B.6 itself (`π_ij ≤ πᵢπⱼ`) is false for this design: the cluster
  count `K` is shared by both units and can depend on `|Sᵢ|`
  (`test_lemma_B_6_fails_plain_complete`; exact arithmetic, not in Lean).
* `var_hatY_pcr_le_of_ball_sum_le`, `var_htExp_pcr_le_of_ball_sum_le`: Theorems 4.14–4.15
  (weights with `∑_{j∈B₂(i)} wⱼ ≤ λwᵢ`) with the same additive term.
* `tendsto_var_htExp_pcr`: `Var τ̂ → 0` if `(d_max + 1)²κ⁴/n → 0` and `(d_max + 1)³/n → 0`;
  `tendsto_var_htExp_pcr_of_small_kappa` is the paper's second case (`κ, d_max = o(n^{1/6})`) as
  stated, and `tendsto_var_htExp_pcr_of_const_kappa` the first case with `d_max = o(n^{1/3})` in
  place of `o(n^{1/2})` (a limitation of this proof, removed by
  `tendsto_var_htExp_pcr_of_const_kappa_sharp`).

See `docs/notes/ugander-yin-proof-check.md` (finding 3b).
-/
module

public import ExperimentLib.Papers.UganderYin.UganderYinAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Exp
@[expose] public section

open scoped BigOperators Topology
open Finset Filter Asymptotics
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (uniformDesign E_uniformDesign)

namespace ExperimentLib

namespace PlainCR

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Uniformly random `t`-subsets -/

/-- The [uniform design on the `t`-subsets](goal) of [a finite set `L`](hyp:L), for
[`t ≤ |L|`](hyp:ht). -/
noncomputable def subDesign (L : Finset U) (t : ℕ) (ht : t ≤ L.card) : FiniteDesign (Finset U) where
  p T := if T ∈ L.powersetCard t then 1 / (L.card.choose t : ℝ) else 0
  p_nonneg T := by split_ifs <;> positivity
  p_sum := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_powersetCard,
      nsmul_eq_mul]
    have : (L.card.choose t : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ht).ne'
    field_simp

lemma Pr_subDesign (L : Finset U) (t : ℕ) (ht : t ≤ L.card) (A : Finset U → Prop)
    [DecidablePred A] :
    (subDesign L t ht).Pr A = ((L.powersetCard t).filter A).card / (L.card.choose t : ℝ) := by
  unfold FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind subDesign
  have h : ∀ T : Finset U, (if T ∈ L.powersetCard t then 1 / (L.card.choose t : ℝ) else 0)
      * (if A T then 1 else 0)
      = if T ∈ (L.powersetCard t).filter A then 1 / (L.card.choose t : ℝ) else 0 := by
    intro T
    by_cases h1 : T ∈ L.powersetCard t <;> by_cases h2 : A T <;> simp [h1, h2]
  simp only [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The [probability that a random `s`-subset of a `K`-set misses a fixed `a`-subset](goal),
`C(K − a, s)/C(K, s)`, for [sizes `K`, `s`, `a`](hyp:K,s,a). -/
noncomputable def avoid (K s a : ℕ) : ℝ := ((K - a).choose s : ℝ) / (K.choose s : ℝ)

/-- A uniformly random [`t`-subset](hyp:t) of [`L`](hyp:L) [misses `S`](goal) with probability
`avoid |L| t |S|`, for [`S ⊆ L`](hyp:hS). -/
lemma Pr_subDesign_disjoint (L : Finset U) (t : ℕ) (ht : t ≤ L.card) {S : Finset U}
    (hS : S ⊆ L) :
    (subDesign L t ht).Pr (fun T => Disjoint S T) = avoid L.card t S.card := by
  rw [Pr_subDesign]
  have e : (L.powersetCard t).filter (fun T => Disjoint S T) = (L \ S).powersetCard t := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3.symm⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3.symm⟩
  rw [e, Finset.card_powersetCard, Finset.card_sdiff_of_subset hS]
  rfl

/-- A uniformly random [`t`-subset](hyp:t) of [`L`](hyp:L) [contains `S`](goal) with probability
`avoid |L| (|L| − t) |S|`, for [`S ⊆ L`](hyp:hS). -/
lemma Pr_subDesign_subset (L : Finset U) (t : ℕ) (ht : t ≤ L.card) {S : Finset U}
    (hS : S ⊆ L) :
    (subDesign L t ht).Pr (fun T => S ⊆ T) = avoid L.card (L.card - t) S.card := by
  rw [Pr_subDesign]
  have e : ((L.powersetCard t).filter (fun T => S ⊆ T)).card
      = ((L \ S).powersetCard (L.card - t)).card := by
    refine Finset.card_nbij' (fun T => L \ T) (fun T => L \ T) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hT
      simp only [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (subset_refl _) hT.2, ?_⟩
      rw [Finset.card_sdiff_of_subset hT.1.1, hT.1.2]
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
      simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq]
      have hTL : T ⊆ L := hT.1.trans Finset.sdiff_subset
      refine ⟨⟨Finset.sdiff_subset, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff_of_subset hTL, hT.2]; omega
      · intro c hc
        rw [Finset.mem_sdiff]
        refine ⟨hS hc, fun hcT => ?_⟩
        have := hT.1 hcT
        rw [Finset.mem_sdiff] at this
        exact this.2 hc
    · intro T hT
      simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hT
      exact Finset.sdiff_sdiff_eq_self hT.1.1
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
      exact Finset.sdiff_sdiff_eq_self (hT.1.trans Finset.sdiff_subset)
  rw [e, Finset.card_powersetCard, Finset.card_sdiff_of_subset hS, ← Nat.choose_symm ht]
  rfl

/-! ### The ratio `C(K − a, s)/C(K, s)` against `2^{−a}` -/

lemma avoid_zero (K s : ℕ) (hs : s ≤ K) : avoid K s 0 = 1 := by
  unfold avoid
  rw [Nat.sub_zero]
  have : (K.choose s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hs).ne'
  field_simp

lemma avoid_nonneg (K s a : ℕ) : 0 ≤ avoid K s a := by unfold avoid; positivity

/-- **One more fixed element.** For [`a < K`](hyp:ha), [`avoid K s (a + 1) = avoid K s a ·
(K − a − s)/(K − a)`](goal), with truncated subtraction in the numerator. -/
lemma avoid_succ (K s a : ℕ) (hs : s ≤ K) (ha : a < K) :
    avoid K s (a + 1) = avoid K s a * (((K - a - s : ℕ) : ℝ) / ((K - a : ℕ) : ℝ)) := by
  have h := Nat.choose_mul_succ_eq (K - a - 1) s
  rw [show K - a - 1 + 1 = K - a by omega] at h
  have hKa : ((K - a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show K - a ≠ 0 by omega)
  have hC : (K.choose s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hs).ne'
  unfold avoid
  rw [show K - (a + 1) = K - a - 1 by omega]
  have h' : ((K - a - 1).choose s : ℝ) * ((K - a : ℕ) : ℝ)
      = ((K - a).choose s : ℝ) * ((K - a - s : ℕ) : ℝ) := by exact_mod_cast h
  field_simp
  linarith [h']

/-- The factor `x = (K − a − s)/(K − a)` is within `(a + 1)/(2(K − a))` of `1/2` when [`s` is
`⌊K/2⌋` or `⌈K/2⌉`](hyp:hs1,hs2) and [`a < K`](hyp:ha): [`|2x − 1| ≤ (a + 1)/(K − a)`](goal). -/
lemma abs_two_factor_sub_one (K s a : ℕ) (hs1 : 2 * s ≤ K + 1) (hs2 : K ≤ 2 * s + 1)
    (ha : a < K) :
    |2 * (((K - a - s : ℕ) : ℝ) / ((K - a : ℕ) : ℝ)) - 1| ≤ ((a : ℝ) + 1) / ((K - a : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((K - a : ℕ) : ℝ) := by exact_mod_cast (show 0 < K - a by omega)
  rw [show 2 * (((K - a - s : ℕ) : ℝ) / ((K - a : ℕ) : ℝ)) - 1
      = (2 * ((K - a - s : ℕ) : ℝ) - ((K - a : ℕ) : ℝ)) / ((K - a : ℕ) : ℝ) by
    field_simp, abs_div, abs_of_pos hpos]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  rw [abs_le]
  by_cases h : s ≤ K - a
  · have e1 : ((K - a - s : ℕ) : ℝ) = (K : ℝ) - a - s := by
      rw [Nat.cast_sub h, Nat.cast_sub ha.le]
    have e2 : ((K - a : ℕ) : ℝ) = (K : ℝ) - a := by rw [Nat.cast_sub ha.le]
    rw [e1, e2]
    have : (2 * s : ℝ) ≤ K + 1 := by exact_mod_cast hs1
    have : (K : ℝ) ≤ 2 * s + 1 := by exact_mod_cast hs2
    constructor <;> nlinarith
  · have e1 : ((K - a - s : ℕ) : ℝ) = 0 := by rw [show K - a - s = 0 by omega]; simp
    have e2 : ((K - a : ℕ) : ℝ) = (K : ℝ) - a := by rw [Nat.cast_sub ha.le]
    rw [e1, e2]
    have : (K : ℝ) ≤ 2 * a + 1 := by exact_mod_cast (show K ≤ 2 * a + 1 by omega)
    have : (a : ℝ) < K := by exact_mod_cast ha
    constructor <;> nlinarith

lemma factor_nonneg (K s a : ℕ) : 0 ≤ ((K - a - s : ℕ) : ℝ) / ((K - a : ℕ) : ℝ) := by positivity

/-- **The avoidance probability against independent randomization.** If [`s` is `⌊K/2⌋` or
`⌈K/2⌉`](hyp:hs1,hs2), [`a ≤ M < K`](hyp:haM,hMK) and [`β = M/(K − M) ≤ 1`](hyp:hβ), then
[`(1 − β)^a ≤ 2^a C(K − a, s)/C(K, s) ≤ (1 + β)^a`](goal). -/
theorem two_pow_avoid_bounds (K s M : ℕ) (hs1 : 2 * s ≤ K + 1) (hs2 : K ≤ 2 * s + 1)
    (hMK : M < K) (hβ : (M : ℝ) / ((K : ℝ) - M) ≤ 1) (a : ℕ) (haM : a ≤ M) :
    (1 - (M : ℝ) / ((K : ℝ) - M)) ^ a ≤ 2 ^ a * avoid K s a ∧
      2 ^ a * avoid K s a ≤ (1 + (M : ℝ) / ((K : ℝ) - M)) ^ a := by
  set β := (M : ℝ) / ((K : ℝ) - M)
  have hs : s ≤ K := by omega
  have hKM : (0 : ℝ) < (K : ℝ) - M := by
    have : (M : ℝ) < K := by exact_mod_cast hMK
    linarith
  have hβ0 : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) hKM.le
  induction a with
  | zero => simp [avoid_zero K s hs]
  | succ a ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have haK : a < K := by omega
    set x := ((K - a - s : ℕ) : ℝ) / ((K - a : ℕ) : ℝ)
    have hx0 : 0 ≤ x := factor_nonneg K s a
    have hx := abs_two_factor_sub_one K s a hs1 hs2 haK
    -- `(a + 1)/(K − a) ≤ β`
    have hle : ((a : ℝ) + 1) / ((K - a : ℕ) : ℝ) ≤ β := by
      rw [Nat.cast_sub haK.le]
      have h1 : (a : ℝ) + 1 ≤ M := by exact_mod_cast haM
      have h2 : (K : ℝ) - M ≤ K - a := by
        have : (a : ℝ) ≤ M := by linarith
        linarith
      exact div_le_div₀ (Nat.cast_nonneg _) h1 hKM h2
    rw [abs_le] at hx
    have hlo : 1 - β ≤ 2 * x := by linarith [hx.1]
    have hhi : 2 * x ≤ 1 + β := by linarith [hx.2]
    have e : 2 ^ (a + 1) * avoid K s (a + 1) = (2 ^ a * avoid K s a) * (2 * x) := by
      rw [avoid_succ K s a hs haK, pow_succ]; ring
    rw [e, pow_succ, pow_succ]
    have hA0 : 0 ≤ 2 ^ a * avoid K s a := mul_nonneg (by positivity) (avoid_nonneg K s a)
    exact ⟨mul_le_mul ih1 hlo (by linarith) hA0,
      mul_le_mul ih2 hhi (by positivity) (by positivity)⟩

/-! ### Plain complete randomization of the clusters -/

/-- The [number of treated clusters](goal) among [`K`](hyp:K) after [the coin `b`](hyp:b):
`⌊K/2⌋` or `⌈K/2⌉`. -/
def tOf (K : ℕ) (b : Bool) : ℕ := if b then K / 2 else (K + 1) / 2

lemma tOf_le (K : ℕ) (b : Bool) : tOf K b ≤ K := by unfold tOf; split_ifs <;> omega

/-- **Plain complete randomization of [the clusters `L`](hyp:L)** at `p = 1/2` ([the
design](goal)): a fair coin picks `t = ⌊K/2⌋` or `⌈K/2⌉` (`K = |L|`), then a uniformly random
`t`-subset `T` of `L` is treated. -/
noncomputable def halfSub (L : Finset U) : FiniteDesign (Bool × Finset U) :=
  mixDesign (uniformDesign Bool) fun b => subDesign L (tOf L.card b) (tOf_le _ _)

lemma Pr_halfSub (L : Finset U) (A : Finset U → Prop) [DecidablePred A] :
    (halfSub L).Pr (fun ω => A ω.2)
      = ((subDesign L (tOf L.card true) (tOf_le _ _)).Pr A
        + (subDesign L (tOf L.card false) (tOf_le _ _)).Pr A) / 2 := by
  unfold halfSub
  rw [Pr_mixDesign, E_uniformDesign, Fintype.sum_bool, Fintype.card_bool]
  push_cast; ring

/-- The event that [every cluster of `S`](hyp:S) is in [arm `x`](hyp:x) when [`T` is the treated
set](hyp:T) ([the event](goal)). -/
def armEv (S : Finset U) (x : Bool) (T : Finset U) : Prop := ∀ k ∈ S, decide (k ∈ T) = x

instance (S : Finset U) (x : Bool) : DecidablePred (armEv S x) := fun T => by
  unfold armEv; infer_instance

omit [Fintype U] in
lemma armEv_true (S T : Finset U) : armEv S true T ↔ S ⊆ T := by
  simp [armEv, Finset.subset_iff]

omit [Fintype U] in
lemma armEv_false (S T : Finset U) : armEv S false T ↔ Disjoint S T := by
  simp [armEv, Finset.disjoint_left]

/-- The [size of the set a uniformly random subset must avoid](goal) for [arm `x`](hyp:x), with
[`t` treated of `K`](hyp:K,t): `K − t` (the control set) for treatment, `t` for control. -/
def sOf (K t : ℕ) (x : Bool) : ℕ := if x then K - t else t

lemma Pr_subDesign_armEv (L : Finset U) (t : ℕ) (ht : t ≤ L.card) {S : Finset U} (hS : S ⊆ L)
    (x : Bool) :
    (subDesign L t ht).Pr (armEv S x) = avoid L.card (sOf L.card t x) S.card := by
  cases x
  · rw [FiniteDesign.Pr_congr _ _ _ (armEv_false S), Pr_subDesign_disjoint L t ht hS]; rfl
  · rw [FiniteDesign.Pr_congr _ _ _ (armEv_true S), Pr_subDesign_subset L t ht hS]; rfl

lemma sOf_balanced (K : ℕ) (b x : Bool) :
    2 * sOf K (tOf K b) x ≤ K + 1 ∧ K ≤ 2 * sOf K (tOf K b) x + 1 := by
  unfold sOf tOf; cases b <;> cases x <;> simp <;> omega

/-- **Plain complete randomization against independent randomization.** For [`S ⊆ L`](hyp:hS)
with [`|S| ≤ M < K = |L|`](hyp:hSM,hMK) and [`β = M/(K − M) ≤ 1`](hyp:hβ), [the probability
that every cluster of `S` is in arm `x` lies between `(1 − β)^|S|/2^|S|` and
`(1 + β)^|S|/2^|S|`](goal), for [either arm](hyp:x). -/
theorem halfSub_bounds (L : Finset U) {S : Finset U} (hS : S ⊆ L) (x : Bool) (M : ℕ)
    (hSM : S.card ≤ M) (hMK : M < L.card) (hβ : (M : ℝ) / ((L.card : ℝ) - M) ≤ 1) :
    (1 - (M : ℝ) / ((L.card : ℝ) - M)) ^ S.card
        ≤ 2 ^ S.card * (halfSub L).Pr (fun ω => armEv S x ω.2) ∧
      2 ^ S.card * (halfSub L).Pr (fun ω => armEv S x ω.2)
        ≤ (1 + (M : ℝ) / ((L.card : ℝ) - M)) ^ S.card := by
  rw [Pr_halfSub, Pr_subDesign_armEv L _ _ hS, Pr_subDesign_armEv L _ _ hS]
  obtain ⟨a1, a2⟩ := sOf_balanced L.card true x
  obtain ⟨b1, b2⟩ := sOf_balanced L.card false x
  obtain ⟨h1, h2⟩ := two_pow_avoid_bounds L.card _ M a1 a2 hMK hβ S.card hSM
  obtain ⟨h3, h4⟩ := two_pow_avoid_bounds L.card _ M b1 b2 hMK hβ S.card hSM
  constructor <;> nlinarith

/-- The [cluster-level arms](goal) from [the coin and the treated set](hyp:ω): a cluster of
[`L`](hyp:L) is treated if it is in `T`. Labels outside `L` label no cluster and are never
used; giving them the coin's value makes every label's marginal exactly `1/2`. -/
def halfArm (L : Finset U) (ω : Bool × Finset U) : U → Bool :=
  fun c => if c ∈ L then decide (c ∈ ω.2) else ω.1

/-- **Plain complete randomization at `p = 1/2`** of [the clusters `L`](hyp:L), as [a design on
cluster-level arms](goal). -/
noncomputable def halfDesign (L : Finset U) : FiniteDesign (U → Bool) :=
  (halfSub L).map (halfArm L)

lemma Pr_halfDesign (L : Finset U) (A : (U → Bool) → Prop) [DecidablePred A] :
    (halfDesign L).Pr A = (halfSub L).Pr (fun ω => A (halfArm L ω)) := by
  unfold FiniteDesign.Pr halfDesign
  rw [FiniteDesign.E_map]
  rfl

lemma avoid_one (K s : ℕ) (hs : s ≤ K) (hK : 0 < K) :
    avoid K s 1 = ((K - s : ℕ) : ℝ) / K := by
  rw [avoid_succ K s 0 hs hK, avoid_zero K s hs]
  simp

lemma Pr_const {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (P : Prop) [Decidable P] :
    D.Pr (fun _ => P) = if P then 1 else 0 := by
  unfold FiniteDesign.Pr FiniteDesign.ind
  rw [FiniteDesign.E_const]

/-- **Marginals.** Under [plain complete randomization of `L`](hyp:L), [every label gets each
arm with probability `1/2`](goal), for [any label](hyp:c) and [arm](hyp:x). -/
theorem halfDesign_marginal (L : Finset U) (c : U) (x : Bool) :
    (halfDesign L).Pr (fun z => z c = x) = 1 / 2 := by
  rw [Pr_halfDesign]
  by_cases hc : c ∈ L
  · have hK : 0 < L.card := Finset.card_pos.mpr ⟨c, hc⟩
    have hS : ({c} : Finset U) ⊆ L := Finset.singleton_subset_iff.mpr hc
    rw [FiniteDesign.Pr_congr _ _ (fun ω => armEv {c} x ω.2) (fun ω => by
      simp [halfArm, hc, armEv]), Pr_halfSub, Pr_subDesign_armEv L _ _ hS,
      Pr_subDesign_armEv L _ _ hS, Finset.card_singleton]
    have hKr : (L.card : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    have hsum : ∀ x : Bool, (L.card - sOf L.card (tOf L.card true) x)
        + (L.card - sOf L.card (tOf L.card false) x) = L.card := by
      intro x; unfold sOf tOf; cases x <;> simp <;> omega
    have hle : ∀ b x : Bool, sOf L.card (tOf L.card b) x ≤ L.card := by
      intro b x; unfold sOf tOf; cases b <;> cases x <;> simp <;> omega
    rw [avoid_one _ _ (hle true x) hK, avoid_one _ _ (hle false x) hK, ← add_div]
    have := hsum x
    rw [← Nat.cast_add, this]
    field_simp
  · rw [FiniteDesign.Pr_congr _ _ (fun ω => ω.1 = x) (fun ω => by simp [halfArm, hc])]
    unfold halfSub
    rw [Pr_mixDesign, E_uniformDesign, Fintype.sum_bool, Fintype.card_bool]
    unfold FiniteDesign.Pr FiniteDesign.ind
    simp only []
    cases x <;> norm_num

/-! ### RGCR with plain complete randomization -/

/-- The [labels of the clusters](goal) of 1-hop-max on [a graph](hyp:G) with [weights](hyp:w)
under [a ranking](hyp:θ). -/
noncomputable def labels (G : Graph U) (w : U → ℕ) (θ : Ranking (Tok w)) : Finset U :=
  univ.image (hopMax G w θ)

/-- **RGCR with plain complete randomization** (`p = 1/2`): draw [the ranking of the tokens of
`w`](hyp:w) uniformly, cluster [the graph](hyp:G) by 1-hop-max, then treat a uniformly random
half of the clusters ([the design](goal)). The unit assignment is `rgcrAssign G w`. -/
noncomputable def pcrDesign (G : Graph U) (w : U → ℕ) :
    FiniteDesign (Ranking (Tok w) × (U → Bool)) :=
  mixDesign (rankDesign (Tok w)) fun θ => halfDesign (labels G w θ)

lemma clusSet_subset_labels (G : Graph U) (w : U → ℕ) (θ : Ranking (Tok w)) (i : U) :
    clusSet G (hopMax G w θ) i ⊆ labels G w θ :=
  Finset.image_subset_image (Finset.subset_univ _)

lemma card_clusSet_le (G : Graph U) (w : U → ℕ) (θ : Ranking (Tok w)) (dmax : ℕ)
    (hdeg : ∀ v, G.deg v ≤ dmax) (i : U) : (clusSet G (hopMax G w θ) i).card ≤ dmax + 1 :=
  Finset.card_image_le.trans (by rw [G.card_cnbhd]; exact Nat.succ_le_succ (hdeg i))

/-- **1-hop-max has at least `n/(d_max + 1)` clusters**: [`n ≤ K (d_max + 1)`](goal), for [a
graph](hyp:G) with [maximum degree `d_max`](hyp:hdeg) and [positive weights](hyp:hw), since each
cluster lies in its label's closed neighborhood. -/
theorem card_univ_le_labels (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (θ : Ranking (Tok w))
    (dmax : ℕ) (hdeg : ∀ v, G.deg v ≤ dmax) :
    Fintype.card U ≤ (labels G w θ).card * (dmax + 1) := by
  have hsub : (univ : Finset U) ⊆ (labels G w θ).biUnion G.cnbhd := by
    intro u _
    rw [Finset.mem_biUnion]
    exact ⟨hopMax G w θ u, Finset.mem_image_of_mem _ (Finset.mem_univ u),
      G.mem_cnbhd_comm.mp (hopMax_mem_cnbhd G hw θ u)⟩
  rw [← Finset.card_univ]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun c _ => ?_)
  rw [G.card_cnbhd]; exact Nat.succ_le_succ (hdeg c)

lemma pcr_cond_exp (G : Graph U) (w : U → ℕ) (θ : Ranking (Tok w)) (x : Bool) (i : U) :
    expProb (halfDesign (labels G w θ)) (fun z => rgcrAssign G w (θ, z)) (fullExp G x) i
      = (halfSub (labels G w θ)).Pr
          (fun ω => armEv (clusSet G (hopMax G w θ) i) x ω.2) := by
  unfold expProb
  rw [Pr_halfDesign]
  refine FiniteDesign.Pr_congr _ _ _ fun ω => ?_
  rw [rgcrAssign_eta, fullExp_lift_iff]
  refine forall₂_congr fun c hc => ?_
  simp [halfArm, clusSet_subset_labels G w θ i hc]

lemma pcr_cond_joint (G : Graph U) (w : U → ℕ) (θ : Ranking (Tok w)) (x : Bool) (i j : U) :
    jointProb (halfDesign (labels G w θ)) (fun z => rgcrAssign G w (θ, z)) (fullExp G x)
        (fullExp G x) i j
      = (halfSub (labels G w θ)).Pr
          (fun ω => armEv (clusSet G (hopMax G w θ) i ∪ clusSet G (hopMax G w θ) j) x ω.2) := by
  unfold jointProb
  rw [Pr_halfDesign]
  refine FiniteDesign.Pr_congr _ _ _ fun ω => ?_
  rw [rgcrAssign_eta, fullExp_lift_iff, fullExp_lift_iff]
  unfold armEv
  simp only [Finset.mem_union]
  constructor
  · rintro ⟨h1, h2⟩ c (hc | hc)
    · have := h1 c hc
      simp only [halfArm, clusSet_subset_labels G w θ i hc, ite_true] at this; exact this
    · have := h2 c hc
      simp only [halfArm, clusSet_subset_labels G w θ j hc, ite_true] at this; exact this
  · intro h
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · simp only [halfArm, clusSet_subset_labels G w θ i hc, ite_true]; exact h c (Or.inl hc)
    · simp only [halfArm, clusSet_subset_labels G w θ j hc, ite_true]; exact h c (Or.inr hc)

/-- **Theorems 4.2 and 4.11 under plain complete randomization**: for [positive
weights](hyp:hw), [`πᵢ ≥ (1/2) wᵢ/∑_{j∈B₂(i)} wⱼ`](goal) for [either arm](hyp:x). -/
theorem pcr_expProb_ge (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (x : Bool) (i : U) :
    (1 / 2 : ℝ) * ((w i : ℝ) / ∑ j ∈ G.ball 2 i, (w j : ℝ))
      ≤ expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) i :=
  expProb_rgcr_ge_of_marginal G hw _ x _ (by norm_num)
    (fun θ c => halfDesign_marginal _ c x) i

lemma pcr_expProb_pos (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (x : Bool) (i : U) :
    0 < expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) i := by
  refine lt_of_lt_of_le ?_ (pcr_expProb_ge G hw x i)
  have hwi : (0 : ℝ) < w i := by exact_mod_cast hw i
  have hS : (0 : ℝ) < ∑ j ∈ G.ball 2 i, (w j : ℝ) :=
    lt_of_lt_of_le hwi (Finset.single_le_sum (f := fun j => (w j : ℝ))
      (fun j _ => Nat.cast_nonneg _) (G.mem_ball_self 2 i))
  positivity

/-! ### Far pairs (Lemma B.6, multiplicative form) -/

/-- The per-clustering factor bound `β_θ = 2A/(K − 2A) ≤ 2A²/(n − 2A²)`. -/
lemma beta_le (n A K : ℝ) (hA : 0 < A) (hn : 4 * A ^ 2 < n) (hK : n ≤ K * A) :
    2 * A / (K - 2 * A) ≤ 2 * A ^ 2 / (n - 2 * A ^ 2) ∧ 2 * A < K := by
  have hK' : 4 * A < K := by nlinarith
  have h1 : 0 < K - 2 * A := by linarith
  have h2 : 0 < n - 2 * A ^ 2 := by nlinarith
  refine ⟨?_, by linarith⟩
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-- **Per-clustering bounds.** Under [a ranking](hyp:θ) of [a graph](hyp:G) with [maximum degree
`d_max`](hyp:hdeg), [`A = d_max + 1`, and `n > 4A²`](hyp:hn), and [a set `S` of at most `2A`
clusters](hyp:hS,hSA), [the probability that all of `S` is in arm `x` is between
`(1 − β̄)^|S|/2^|S|` and `(1 + β̄)^|S|/2^|S|`](goal), with `β̄ = 2A²/(n − 2A²)`. -/
theorem pcr_cond_bounds (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (θ : Ranking (Tok w))
    (dmax : ℕ) (hdeg : ∀ v, G.deg v ≤ dmax)
    (hn : 4 * ((dmax : ℝ) + 1) ^ 2 < Fintype.card U) {S : Finset U} (hS : S ⊆ labels G w θ)
    (hSA : S.card ≤ 2 * (dmax + 1)) (x : Bool) :
    (1 - 2 * ((dmax : ℝ) + 1) ^ 2 / (Fintype.card U - 2 * ((dmax : ℝ) + 1) ^ 2)) ^ S.card
        ≤ 2 ^ S.card * (halfSub (labels G w θ)).Pr (fun ω => armEv S x ω.2) ∧
      2 ^ S.card * (halfSub (labels G w θ)).Pr (fun ω => armEv S x ω.2)
        ≤ (1 + 2 * ((dmax : ℝ) + 1) ^ 2 / (Fintype.card U - 2 * ((dmax : ℝ) + 1) ^ 2))
            ^ S.card := by
  set A : ℝ := (dmax : ℝ) + 1
  set n : ℝ := (Fintype.card U : ℝ)
  set K := (labels G w θ).card
  have hA : 0 < A := by positivity
  have hKn : n ≤ (K : ℝ) * A := by
    have := card_univ_le_labels G hw θ dmax hdeg
    simp only [n, A]; exact_mod_cast this
  obtain ⟨hβ, hMK⟩ := beta_le n A K hA hn hKn
  have hMK' : 2 * (dmax + 1) < K := by
    have : ((2 * (dmax + 1) : ℕ) : ℝ) < K := by push_cast; exact hMK
    exact_mod_cast this
  have hcast : ((2 * (dmax + 1) : ℕ) : ℝ) = 2 * A := by push_cast; ring
  have hβ1 : 2 * A ^ 2 / (n - 2 * A ^ 2) < 1 := by
    rw [div_lt_one (by nlinarith)]; nlinarith
  have hb := halfSub_bounds (labels G w θ) hS x (2 * (dmax + 1)) hSA hMK'
    (by rw [hcast]; linarith)
  rw [hcast] at hb
  have hβ0 : 0 ≤ 2 * A / ((K : ℝ) - 2 * A) := div_nonneg (by positivity) (by linarith)
  exact ⟨le_trans (pow_le_pow_left₀ (by linarith) (by linarith) _) hb.1,
    le_trans hb.2 (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩

/-- **Lemma B.6 under plain complete randomization (multiplicative form).** Under RGCR with
1-hop-max on [a graph](hyp:G) with [positive weights](hyp:hw) and [maximum degree
`d_max`](hyp:hdeg), with plain complete randomization and [`n > 4A²`, `A = d_max + 1`](hyp:hn),
[units more than four hops apart](hyp:hij) have [`π_ij ≤ (n/(n − 4A²))^{2A} πᵢπⱼ`](goal), for
[either arm](hyp:x). -/
theorem pcr_far_pair (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (dmax : ℕ)
    (hdeg : ∀ v, G.deg v ≤ dmax) (hn : 4 * ((dmax : ℝ) + 1) ^ 2 < Fintype.card U) (x : Bool)
    {i j : U} (hij : j ∉ G.ball 4 i) :
    jointProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) (fullExp G x) i j
      ≤ ((Fintype.card U : ℝ) / (Fintype.card U - 4 * ((dmax : ℝ) + 1) ^ 2)) ^ (2 * (dmax + 1))
        * (expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) i
          * expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) j) := by
  set A : ℝ := (dmax : ℝ) + 1
  set n : ℝ := (Fintype.card U : ℝ)
  set β := 2 * A ^ 2 / (n - 2 * A ^ 2)
  have hA : 0 < A := by positivity
  have hn2 : 0 < n - 2 * A ^ 2 := by nlinarith
  have hn4 : 0 < n - 4 * A ^ 2 := by linarith
  have hβ1 : β < 1 := by rw [div_lt_one hn2]; nlinarith
  have hβ0 : 0 ≤ β := div_nonneg (by positivity) hn2.le
  have hplus : 1 + β = n / (n - 4 * A ^ 2) * (1 - β) := by
    have h2 : n - 2 * A ^ 2 ≠ 0 := hn2.ne'
    have h4 : n - 4 * A ^ 2 ≠ 0 := hn4.ne'
    simp only [β]
    rw [div_mul_eq_mul_div, eq_div_iff h4]
    field_simp
    ring
  set a := fun θ => (clusSet G (hopMax G w θ) i).card
  set b := fun θ => (clusSet G (hopMax G w θ) j).card
  set Ri := (rankDesign (Tok w)).E (fun θ => (1 / 2 : ℝ) ^ a θ)
  set Rj := (rankDesign (Tok w)).E (fun θ => (1 / 2 : ℝ) ^ b θ)
  have hRi : 0 ≤ Ri := FiniteDesign.E_nonneg _ fun _ => by positivity
  have hRj : 0 ≤ Rj := FiniteDesign.E_nonneg _ fun _ => by positivity
  have hdisj := disjoint_ball_two G hij
  have hD : ∀ θ, Disjoint (clusSet G (hopMax G w θ) i) (clusSet G (hopMax G w θ) j) :=
    fun θ => Finset.disjoint_of_subset_left (clusSet_hopMax_subset G hw θ i)
      (Finset.disjoint_of_subset_right (clusSet_hopMax_subset G hw θ j) hdisj)
  have haA : ∀ θ, a θ ≤ dmax + 1 := fun θ => card_clusSet_le G w θ dmax hdeg i
  have hbA : ∀ θ, b θ ≤ dmax + 1 := fun θ => card_clusSet_le G w θ dmax hdeg j
  -- lower bounds on the marginals
  have hlow : ∀ k : U, (1 - β) ^ (dmax + 1)
      * (rankDesign (Tok w)).E (fun θ => (1 / 2 : ℝ) ^ (clusSet G (hopMax G w θ) k).card)
      ≤ expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) k := by
    intro k
    unfold pcrDesign
    rw [expProb_mixDesign, ← FiniteDesign.E_const_mul]
    refine FiniteDesign.E_mono _ fun θ => ?_
    rw [pcr_cond_exp]
    set S := clusSet G (hopMax G w θ) k
    have hSA : S.card ≤ dmax + 1 := card_clusSet_le G w θ dmax hdeg k
    have hb := (pcr_cond_bounds G hw θ dmax hdeg hn (clusSet_subset_labels G w θ k)
      (le_trans hSA (by omega)) x).1
    have h2 : (0 : ℝ) < 2 ^ S.card := by positivity
    have hpow : (1 - β) ^ (dmax + 1) ≤ (1 - β) ^ S.card :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hSA
    calc (1 - β) ^ (dmax + 1) * (1 / 2 : ℝ) ^ S.card
        ≤ (1 - β) ^ S.card * (1 / 2 : ℝ) ^ S.card :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ _ := by
          rw [one_div_pow, ← div_eq_mul_one_div, div_le_iff₀ h2]
          linarith [hb]
  -- upper bound on the joint
  have hup : jointProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) (fullExp G x) i j
      ≤ (1 + β) ^ (2 * (dmax + 1)) * (Ri * Rj) := by
    unfold pcrDesign
    rw [jointProb_mixDesign]
    have hind : (rankDesign (Tok w)).E (fun θ => (1 / 2 : ℝ) ^ a θ * (1 / 2 : ℝ) ^ b θ)
        = Ri * Rj :=
      E_mul_of_orderLocal (tok_disjoint hdisj) (orderLocal_pow_clusSet G hw i _)
        (orderLocal_pow_clusSet G hw j _)
    rw [← hind, ← FiniteDesign.E_const_mul]
    refine FiniteDesign.E_mono _ fun θ => ?_
    rw [pcr_cond_joint]
    set S := clusSet G (hopMax G w θ) i ∪ clusSet G (hopMax G w θ) j
    have hcard : S.card = a θ + b θ := Finset.card_union_of_disjoint (hD θ)
    have hSA : S.card ≤ 2 * (dmax + 1) := by rw [hcard]; linarith [haA θ, hbA θ]
    have hb := (pcr_cond_bounds G hw θ dmax hdeg hn
      (Finset.union_subset (clusSet_subset_labels G w θ i) (clusSet_subset_labels G w θ j))
      hSA x).2
    have h2 : (0 : ℝ) < 2 ^ S.card := by positivity
    have hpow : (1 + β) ^ S.card ≤ (1 + β) ^ (2 * (dmax + 1)) :=
      pow_le_pow_right₀ (by linarith) hSA
    rw [← pow_add, ← hcard]
    calc _ ≤ (1 + β) ^ S.card / 2 ^ S.card := by
          rw [le_div_iff₀ h2]; linarith [hb]
      _ ≤ (1 + β) ^ (2 * (dmax + 1)) / 2 ^ S.card :=
          div_le_div_of_nonneg_right hpow h2.le
      _ = _ := by rw [one_div_pow, div_eq_mul_one_div]
  have hli := hlow i
  have hlj := hlow j
  set ρ := n / (n - 4 * A ^ 2)
  have hρ : 0 ≤ ρ := div_nonneg (by positivity) hn4.le
  have e : (1 + β) ^ (2 * (dmax + 1)) * (Ri * Rj)
      = ρ ^ (2 * (dmax + 1)) * (((1 - β) ^ (dmax + 1) * Ri) * ((1 - β) ^ (dmax + 1) * Rj)) := by
    rw [hplus, mul_pow]; ring
  refine hup.trans (e ▸ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ _))
  exact mul_le_mul hli hlj (mul_nonneg (pow_nonneg (by linarith) _) hRj)
    (le_trans (mul_nonneg (pow_nonneg (by linarith) _) hRi) hli)

/-! ### Theorem 4.6 for any design with a far-pair bound -/

/-- **Theorem 4.6's argument with pairwise far-pair factors.** For [a design](hyp:D) with [unit
assignment](hyp:a) on [a graph](hyp:G), [positive exposure probabilities](hyp:hπ), and [far pairs
with `π_ij ≤ (1 + γ_ij) πᵢπⱼ`](hyp:hfar) for [some `γ_ij ≥ 0`](hyp:hγ), [responses in
`[0, Ȳ]`](hyp:hy) give
[`Var Ŷˣ ≤ (1/n²) ∑ᵢ Ȳ² |B₄(i)|/πᵢ + (1/n²) (∑ᵢⱼ γ_ij) Ȳ²`](goal). -/
theorem var_hatY_le_far_pairwise {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (a : Ω → U → Bool)
    (G : Graph U) (x : Bool) (y : U → ℝ) (Ybar : ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ Ybar)
    (hπ : ∀ i, 0 < expProb D a (fullExp G x) i) (γ : U → U → ℝ)
    (hγ : ∀ i j, 0 ≤ γ i j)
    (hfar : ∀ i j, j ∉ G.ball 4 i → jointProb D a (fullExp G x) (fullExp G x) i j
      ≤ (1 + γ i j) * (expProb D a (fullExp G x) i * expProb D a (fullExp G x) j)) :
    D.Var (hatY D a (fullExp G x) y)
      ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, Ybar ^ 2 * (G.ball 4 i).card
          / expProb D a (fullExp G x) i
        + (1 / (Fintype.card U : ℝ)) ^ 2 * ((∑ i, ∑ j, γ i j) * Ybar ^ 2) := by
  set π := fun i => expProb D a (fullExp G x) i
  set n : ℝ := (Fintype.card U : ℝ)
  have hπ1 : ∀ i, π i ≤ 1 := fun i => D.Pr_le_one _
  rw [var_hatY D _ _ y fun i => (hπ i).ne', ← Finset.sum_add_distrib]
  have hper : ∀ i, (1 - π i) / π i * y i ^ 2
      + ∑ j ∈ Finset.univ.erase i, (jointProb D a (fullExp G x) (fullExp G x) i j
          - π i * π j) / (π i * π j) * y i * y j
      ≤ Ybar ^ 2 * (G.ball 4 i).card / π i + (∑ j, γ i j) * Ybar ^ 2 := by
    intro i
    set K := (1 - π i) / π i * Ybar ^ 2
    have hY : 0 ≤ Ybar := (hy i).1.trans (hy i).2
    have hK : 0 ≤ K := mul_nonneg (div_nonneg (by linarith [hπ1 i]) (hπ i).le) (sq_nonneg _)
    have hyy : ∀ j, 0 ≤ y i * y j ∧ y i * y j ≤ Ybar ^ 2 := fun j =>
      ⟨mul_nonneg (hy i).1 (hy j).1, by
        rw [sq]; exact mul_le_mul (hy i).2 (hy j).2 (hy j).1 hY⟩
    have hterm : ∀ j ∈ Finset.univ.erase i,
        (jointProb D a (fullExp G x) (fullExp G x) i j - π i * π j)
            / (π i * π j) * y i * y j
          ≤ (if j ∈ G.ball 4 i then K else 0) + γ i j * Ybar ^ 2 := by
      intro j _
      have hpp : 0 < π i * π j := mul_pos (hπ i) (hπ j)
      split_ifs with hj
      · have hjoint : jointProb D a (fullExp G x) (fullExp G x) i j ≤ π j :=
          D.Pr_mono _ _ fun ω h => h.2
        have hc : (jointProb D a (fullExp G x) (fullExp G x) i j - π i * π j)
            / (π i * π j) ≤ (1 - π i) / π i := by
          rw [div_le_div_iff₀ hpp (hπ i)]
          nlinarith [hπ i, hπ j]
        have hc0 : 0 ≤ (1 - π i) / π i := div_nonneg (by linarith [hπ1 i]) (hπ i).le
        have : (jointProb D a (fullExp G x) (fullExp G x) i j - π i * π j)
              / (π i * π j) * y i * y j ≤ K := by
          calc _ = (jointProb D a (fullExp G x) (fullExp G x) i j - π i * π j)
                  / (π i * π j) * (y i * y j) := by ring
            _ ≤ (1 - π i) / π i * (y i * y j) := by
                rcases le_or_gt 0 ((jointProb D a (fullExp G x) (fullExp G x) i j
                  - π i * π j) / (π i * π j)) with h0 | h0
                · exact mul_le_mul_of_nonneg_right hc (hyy j).1
                · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h0.le (hyy j).1)
                    (mul_nonneg hc0 (hyy j).1)
            _ ≤ K := mul_le_mul_of_nonneg_left (hyy j).2 hc0
        linarith [mul_nonneg (hγ i j) (sq_nonneg Ybar)]
      · have hf := hfar i j hj
        have hc : (jointProb D a (fullExp G x) (fullExp G x) i j - π i * π j)
            / (π i * π j) ≤ γ i j := by
          rw [div_le_iff₀ hpp]; linarith
        rw [zero_add]
        calc _ = (jointProb D a (fullExp G x) (fullExp G x) i j - π i * π j)
                / (π i * π j) * (y i * y j) := by ring
          _ ≤ γ i j * Ybar ^ 2 := by
              rcases le_or_gt 0 ((jointProb D a (fullExp G x) (fullExp G x) i j
                - π i * π j) / (π i * π j)) with h0 | h0
              · exact mul_le_mul hc (hyy j).2 (hyy j).1 (hγ i j)
              · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h0.le (hyy j).1)
                  (mul_nonneg (hγ i j) (sq_nonneg _))
    have hoff := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul] at hoff
    have hcard : ((Finset.univ.erase i ∩ G.ball 4 i).card : ℝ) = (G.ball 4 i).card - 1 := by
      rw [Finset.erase_inter, Finset.univ_inter, Finset.card_erase_of_mem (G.mem_ball_self 4 i)]
      have : 1 ≤ (G.ball 4 i).card := Finset.card_pos.mpr ⟨i, G.mem_ball_self 4 i⟩
      push_cast [this]; ring
    rw [hcard] at hoff
    have hrest : (∑ j ∈ Finset.univ.erase i, γ i j) * Ybar ^ 2 ≤ (∑ j, γ i j) * Ybar ^ 2 :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun j _ _ => hγ i j) (sq_nonneg _)
    have hdiag : (1 - π i) / π i * y i ^ 2 ≤ K := by
      have := (hyy i).2
      rw [← sq] at this
      exact mul_le_mul_of_nonneg_left this (div_nonneg (by linarith [hπ1 i]) (hπ i).le)
    have hK' : K ≤ Ybar ^ 2 / π i := by
      simp only [K]
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (hπ i)]
      nlinarith [sq_nonneg Ybar, hπ i]
    have hfin : K * (G.ball 4 i).card ≤ Ybar ^ 2 * (G.ball 4 i).card / π i := by
      calc K * (G.ball 4 i).card ≤ Ybar ^ 2 / π i * (G.ball 4 i).card :=
            mul_le_mul_of_nonneg_right hK' (Nat.cast_nonneg _)
        _ = Ybar ^ 2 * (G.ball 4 i).card / π i := by ring
    nlinarith
  calc (1 / n) ^ 2 * ∑ i, ((1 - π i) / π i * y i ^ 2
        + ∑ j ∈ Finset.univ.erase i, (jointProb D a (fullExp G x) (fullExp G x) i j
            - π i * π j) / (π i * π j) * y i * y j)
      ≤ (1 / n) ^ 2 * ∑ i, (Ybar ^ 2 * (G.ball 4 i).card / π i + (∑ j, γ i j) * Ybar ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hper i) (sq_nonneg _)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_add]

/-- **Theorem 4.6's argument for any design.** For [a design](hyp:D) with [unit
assignment](hyp:a) on [a graph](hyp:G), [positive exposure probabilities](hyp:hπ), and [far pairs
with `π_ij ≤ (1 + γ) πᵢπⱼ`](hyp:hfar) for [some `γ ≥ 0`](hyp:hγ), [responses in
`[0, Ȳ]`](hyp:hy) give [`Var Ŷˣ ≤ (1/n²) ∑ᵢ Ȳ² |B₄(i)|/πᵢ + γȲ²`](goal). -/
theorem var_hatY_le_far {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (a : Ω → U → Bool)
    (G : Graph U) (x : Bool) (y : U → ℝ) (Ybar : ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ Ybar)
    (hπ : ∀ i, 0 < expProb D a (fullExp G x) i) (γ : ℝ) (hγ : 0 ≤ γ)
    (hfar : ∀ i j, j ∉ G.ball 4 i → jointProb D a (fullExp G x) (fullExp G x) i j
      ≤ (1 + γ) * (expProb D a (fullExp G x) i * expProb D a (fullExp G x) j)) :
    D.Var (hatY D a (fullExp G x) y)
      ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, Ybar ^ 2 * (G.ball 4 i).card
          / expProb D a (fullExp G x) i + γ * Ybar ^ 2 := by
  refine (var_hatY_le_far_pairwise D a G x y Ybar hy hπ (fun _ _ => γ) (fun _ _ => hγ)
    hfar).trans (add_le_add le_rfl ?_)
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
  by_cases h0 : (Fintype.card U : ℝ) = 0
  · rw [h0]; simp only [mul_zero, zero_mul]; exact mul_nonneg hγ (sq_nonneg _)
  · field_simp; rfl

/-! ### Theorems 4.6–4.8 under plain complete randomization -/

lemma one_le_rho (n A : ℝ) (hn : 4 * A ^ 2 < n) : 1 ≤ n / (n - 4 * A ^ 2) := by
  have h : 0 < n - 4 * A ^ 2 := by linarith
  rw [le_div_iff₀ h]; nlinarith [sq_nonneg A]

/-- **Theorem 4.6 under plain complete randomization.** Under RGCR with 1-hop-max on [a
graph](hyp:G) with [positive weights](hyp:hw) and [maximum degree `d_max`](hyp:hdeg), plain
complete randomization at `p = 1/2`, and [`n > 4A²` with `A = d_max + 1`](hyp:hn), [responses in
`[0, Ȳ]`](hyp:hy) give [`Var Ŷˣ ≤ (1/n²) ∑ᵢ Ȳ²|B₄(i)|/πᵢ + γȲ²` with
`γ = (n/(n − 4A²))^{2A} − 1`](goal), for [either arm](hyp:x). The `γȲ²` term (the paper's
bound has none) comes from the multiplicative far-pair proof; `γ ≤ exp(8A³/(n − 4A²)) − 1`
(`rho_pow_le_exp`). `var_hatY_pcr_le_sharp` has a smaller term and needs no condition on `n`.
Lemma B.6, which would remove the term, is false for this design; whether the paper's bound holds
as printed is open. -/
theorem var_hatY_pcr_le (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (dmax : ℕ)
    (hdeg : ∀ v, G.deg v ≤ dmax) (hn : 4 * ((dmax : ℝ) + 1) ^ 2 < Fintype.card U) (x : Bool)
    (y : U → ℝ) (Ybar : ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ Ybar) :
    (pcrDesign G w).Var (hatY (pcrDesign G w) (rgcrAssign G w) (fullExp G x) y)
      ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, Ybar ^ 2 * (G.ball 4 i).card
          / expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) i
        + (((Fintype.card U : ℝ) / (Fintype.card U - 4 * ((dmax : ℝ) + 1) ^ 2))
            ^ (2 * (dmax + 1)) - 1) * Ybar ^ 2 := by
  have hρ := one_le_rho _ _ hn
  refine var_hatY_le_far _ _ G x y Ybar hy (pcr_expProb_pos G hw x) _
    (sub_nonneg.mpr (one_le_pow₀ hρ)) fun i j hij => ?_
  rw [add_sub_cancel]
  exact pcr_far_pair G hw dmax hdeg hn x hij

/-- **Theorem 4.7 under plain complete randomization** (unweighted 1-hop-max). On [a
graph](hyp:G) with [maximum degree `d_max`](hyp:hdeg), [restricted growth `κ`](hyp:hG) and
[`n > 4A²`, `A = d_max + 1`](hyp:hn), [responses in `[0, Ȳ]`](hyp:hy) give
[`Var Ŷˣ ≤ 2Ȳ²(d_max + 1)²κ⁴/n + γȲ²`](goal), `γ` as in `var_hatY_pcr_le`, for
[either arm](hyp:x). The first term is the paper's bound at `p = 1/2`. -/
theorem var_hatY_pcr_le_growth (G : Graph U) (dmax : ℕ) (hdeg : ∀ v, G.deg v ≤ dmax) (κ : ℝ)
    (hG : G.RestrictedGrowth κ) (hn : 4 * ((dmax : ℝ) + 1) ^ 2 < Fintype.card U) (x : Bool)
    (y : U → ℝ) (Ybar : ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ Ybar) :
    (pcrDesign G unitW).Var (hatY (pcrDesign G unitW) (rgcrAssign G unitW) (fullExp G x) y)
      ≤ 2 * Ybar ^ 2 * ((dmax : ℝ) + 1) ^ 2 * κ ^ 4 / (Fintype.card U : ℝ)
        + (((Fintype.card U : ℝ) / (Fintype.card U - 4 * ((dmax : ℝ) + 1) ^ 2))
            ^ (2 * (dmax + 1)) - 1) * Ybar ^ 2 := by
  refine (var_hatY_pcr_le G unitW_pos dmax hdeg hn x y Ybar hy).trans ?_
  refine add_le_add_left ?_ _
  have hunit : ∀ i, Ybar ^ 2 * ((G.ball 4 i).card : ℝ)
      / expProb (pcrDesign G unitW) (rgcrAssign G unitW) (fullExp G x) i
      ≤ 2 * Ybar ^ 2 * ((dmax : ℝ) + 1) ^ 2 * κ ^ 4 := by
    intro i
    have hπ := pcr_expProb_ge G unitW_pos x i
    rw [sum_unitW, show ((unitW : U → ℕ) i : ℝ) = 1 by simp [unitW]] at hπ
    have hπpos := pcr_expProb_pos G unitW_pos x i
    have hb2 := card_ball_le G hG dmax hdeg i 1
    have hb4 := card_ball_le G hG dmax hdeg i 3
    have hκ := G.nonneg_of_restrictedGrowth hG i
    have hB2pos : (0 : ℝ) < (G.ball 2 i).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨i, G.mem_ball_self 2 i⟩
    have hinv : 1 / expProb (pcrDesign G unitW) (rgcrAssign G unitW) (fullExp G x) i
        ≤ 2 * (G.ball 2 i).card := by
      rw [div_le_iff₀ hπpos]
      have : (1 / 2 : ℝ) * (1 / (G.ball 2 i).card) * (2 * (G.ball 2 i).card) = 1 := by
        field_simp
      nlinarith
    have hY : 0 ≤ Ybar ^ 2 * ((G.ball 4 i).card : ℝ) := by positivity
    calc Ybar ^ 2 * ((G.ball 4 i).card : ℝ)
          / expProb (pcrDesign G unitW) (rgcrAssign G unitW) (fullExp G x) i
        = Ybar ^ 2 * (G.ball 4 i).card
            * (1 / expProb (pcrDesign G unitW) (rgcrAssign G unitW) (fullExp G x) i) := by ring
      _ ≤ Ybar ^ 2 * (G.ball 4 i).card * (2 * (G.ball 2 i).card) :=
          mul_le_mul_of_nonneg_left hinv hY
      _ ≤ Ybar ^ 2 * (κ ^ 3 * (dmax + 1)) * (2 * (κ ^ 1 * (dmax + 1))) := by gcongr
      _ = 2 * Ybar ^ 2 * ((dmax : ℝ) + 1) ^ 2 * κ ^ 4 := by ring
  calc (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, Ybar ^ 2 * ((G.ball 4 i).card : ℝ)
          / expProb (pcrDesign G unitW) (rgcrAssign G unitW) (fullExp G x) i
      ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ _i : U, 2 * Ybar ^ 2 * ((dmax : ℝ) + 1) ^ 2 * κ ^ 4 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hunit i) (sq_nonneg _)
    _ = _ := inv_card_sq_mul_sum_const _

/-- **Theorem 4.8 under plain complete randomization.** Under the conditions of
`var_hatY_pcr_le_growth`, with [properly specified potential outcomes](hyp:hspec) in
[`[0, Ȳ]`](hyp:hy1,hy0), [`Var τ̂ ≤ 8Ȳ²(d_max + 1)²κ⁴/n + 4γȲ²`](goal). The first term is the
paper's `(2/n)Ȳ²(d_max + 1)²κ⁴(1/p + 1/(1 − p))` at `p = 1/2`. -/
theorem var_htExp_pcr_le (G : Graph U) (dmax : ℕ) (hdeg : ∀ v, G.deg v ≤ dmax) (κ : ℝ)
    (hG : G.RestrictedGrowth κ) (hn : 4 * ((dmax : ℝ) + 1) ^ 2 < Fintype.card U)
    (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec (fullExp G true) (fullExp G false) μ)
    (Ybar : ℝ) (hy1 : ∀ i, 0 ≤ μ i (fun _ => true) ∧ μ i (fun _ => true) ≤ Ybar)
    (hy0 : ∀ i, 0 ≤ μ i (fun _ => false) ∧ μ i (fun _ => false) ≤ Ybar) :
    (pcrDesign G unitW).Var (htExp (pcrDesign G unitW) (rgcrAssign G unitW) (fullExp G true)
        (fullExp G false) μ)
      ≤ 8 * Ybar ^ 2 * ((dmax : ℝ) + 1) ^ 2 * κ ^ 4 / (Fintype.card U : ℝ)
        + 4 * (((Fintype.card U : ℝ) / (Fintype.card U - 4 * ((dmax : ℝ) + 1) ^ 2))
            ^ (2 * (dmax + 1)) - 1) * Ybar ^ 2 := by
  have h1 := var_hatY_pcr_le_growth G dmax hdeg κ hG hn true _ Ybar hy1
  have h0 := var_hatY_pcr_le_growth G dmax hdeg κ hG hn false _ Ybar hy0
  rw [var_htExp_decomp (pcrDesign G unitW) _ _ _ μ hspec, ← FiniteDesign.Var_sub]
  refine (var_sub_le (pcrDesign G unitW) _ _).trans ((add_le_add
    (mul_le_mul_of_nonneg_left h1 (by norm_num)) (mul_le_mul_of_nonneg_left h0 (by norm_num))).trans
    (le_of_eq (by ring)))

/-! ### Theorems 4.14 and 4.15 (spectral weights) under plain complete randomization -/

/-- `1/πᵢ ≤ 2λ` under plain complete randomization, for [positive weights](hyp:hw) with
[`∑_{j∈B₂(i)} wⱼ ≤ λ wᵢ`](hyp:hlam) ([the bound](goal)): Theorem 4.13's `πᵢ ≥ q/λ` at
`q = 1/2`. -/
lemma one_div_pcr_expProb_le (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (lam : ℝ)
    (hlam : ∀ i, ∑ j ∈ G.ball 2 i, (w j : ℝ) ≤ lam * w i) (x : Bool) (i : U) :
    1 / expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) i ≤ 2 * lam := by
  have hπ := pcr_expProb_ge G hw x i
  have hπpos := pcr_expProb_pos G hw x i
  have hwi : (0 : ℝ) < w i := by exact_mod_cast hw i
  have hS : (0 : ℝ) < ∑ j ∈ G.ball 2 i, (w j : ℝ) :=
    lt_of_lt_of_le hwi (Finset.single_le_sum (f := fun j => (w j : ℝ))
      (fun j _ => Nat.cast_nonneg _) (G.mem_ball_self 2 i))
  have hlpos : 0 < lam := by
    by_contra hl; push Not at hl
    have := hlam i; nlinarith
  have h1 : 1 ≤ lam * ((w i : ℝ) / ∑ j ∈ G.ball 2 i, (w j : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hS]; linarith [hlam i]
  rw [div_le_iff₀ hπpos]
  nlinarith

/-- **Theorem 4.14 under plain complete randomization** (weighted 1-hop-max). With [positive
weights satisfying `∑_{j∈B₂(i)} wⱼ ≤ λ wᵢ`](hyp:hlam) (Theorem 4.13's condition), [maximum degree
`d_max`](hyp:hdeg), [restricted growth `κ`](hyp:hG), [`n > 4A²` with `A = d_max + 1`](hyp:hn) and
[responses in `[0, Ȳ]`](hyp:hy), [`Var Ŷˣ ≤ 2Ȳ²λ(d_max + 1)κ³/n + γȲ²`](goal), `γ` as in
`var_hatY_pcr_le`, for [either arm](hyp:x). The first term is the paper's
`Ȳ²λ(d_max + 1)κ³/(nq)` at `q = 1/2`; the `γȲ²` term comes from the multiplicative far-pair
bound `pcr_far_pair`, as in `var_hatY_pcr_le`. -/
theorem var_hatY_pcr_le_of_ball_sum_le (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (lam : ℝ)
    (hlam : ∀ i, ∑ j ∈ G.ball 2 i, (w j : ℝ) ≤ lam * w i) (dmax : ℕ)
    (hdeg : ∀ v, G.deg v ≤ dmax) (κ : ℝ) (hG : G.RestrictedGrowth κ)
    (hn : 4 * ((dmax : ℝ) + 1) ^ 2 < Fintype.card U) (x : Bool) (y : U → ℝ) (Ybar : ℝ)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ Ybar) :
    (pcrDesign G w).Var (hatY (pcrDesign G w) (rgcrAssign G w) (fullExp G x) y)
      ≤ 2 * Ybar ^ 2 * lam * ((dmax : ℝ) + 1) * κ ^ 3 / (Fintype.card U : ℝ)
        + (((Fintype.card U : ℝ) / (Fintype.card U - 4 * ((dmax : ℝ) + 1) ^ 2))
            ^ (2 * (dmax + 1)) - 1) * Ybar ^ 2 := by
  refine (var_hatY_pcr_le G hw dmax hdeg hn x y Ybar hy).trans ?_
  refine add_le_add_left ?_ _
  have hunit : ∀ i, Ybar ^ 2 * ((G.ball 4 i).card : ℝ)
      / expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) i
      ≤ 2 * Ybar ^ 2 * lam * ((dmax : ℝ) + 1) * κ ^ 3 := by
    intro i
    have hinv := one_div_pcr_expProb_le G hw lam hlam x i
    have hb4 := card_ball_le G hG dmax hdeg i 3
    have hY : 0 ≤ Ybar ^ 2 * ((G.ball 4 i).card : ℝ) := by positivity
    calc Ybar ^ 2 * ((G.ball 4 i).card : ℝ)
          / expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) i
        = Ybar ^ 2 * (G.ball 4 i).card
            * (1 / expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) i) := by ring
      _ ≤ Ybar ^ 2 * (G.ball 4 i).card * (2 * lam) := mul_le_mul_of_nonneg_left hinv hY
      _ ≤ Ybar ^ 2 * (κ ^ 3 * (dmax + 1)) * (2 * lam) := by
          have hl : 0 ≤ 2 * lam :=
            le_trans (one_div_nonneg.mpr (pcr_expProb_pos G hw x i).le) hinv
          gcongr
      _ = 2 * Ybar ^ 2 * lam * ((dmax : ℝ) + 1) * κ ^ 3 := by ring
  calc (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, Ybar ^ 2 * ((G.ball 4 i).card : ℝ)
          / expProb (pcrDesign G w) (rgcrAssign G w) (fullExp G x) i
      ≤ (1 / (Fintype.card U : ℝ)) ^ 2
          * ∑ _i : U, 2 * Ybar ^ 2 * lam * ((dmax : ℝ) + 1) * κ ^ 3 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hunit i) (sq_nonneg _)
    _ = _ := inv_card_sq_mul_sum_const _

/-- **Theorem 4.15 under plain complete randomization** (weighted 1-hop-max). Under the
conditions of `var_hatY_pcr_le_of_ball_sum_le`, with [properly specified potential
outcomes](hyp:hspec) in [`[0, Ȳ]`](hyp:hy1,hy0), [`Var τ̂ ≤ 8Ȳ²λ(d_max + 1)κ³/n + 4γȲ²`](goal).
The first term is the paper's `(2/n)Ȳ²λ(d_max + 1)κ³(1/p + 1/(1 − p))` at `p = 1/2`. -/
theorem var_htExp_pcr_le_of_ball_sum_le (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i)
    (lam : ℝ) (hlam : ∀ i, ∑ j ∈ G.ball 2 i, (w j : ℝ) ≤ lam * w i) (dmax : ℕ)
    (hdeg : ∀ v, G.deg v ≤ dmax) (κ : ℝ) (hG : G.RestrictedGrowth κ)
    (hn : 4 * ((dmax : ℝ) + 1) ^ 2 < Fintype.card U)
    (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec (fullExp G true) (fullExp G false) μ)
    (Ybar : ℝ) (hy1 : ∀ i, 0 ≤ μ i (fun _ => true) ∧ μ i (fun _ => true) ≤ Ybar)
    (hy0 : ∀ i, 0 ≤ μ i (fun _ => false) ∧ μ i (fun _ => false) ≤ Ybar) :
    (pcrDesign G w).Var (htExp (pcrDesign G w) (rgcrAssign G w) (fullExp G true)
        (fullExp G false) μ)
      ≤ 8 * Ybar ^ 2 * lam * ((dmax : ℝ) + 1) * κ ^ 3 / (Fintype.card U : ℝ)
        + 4 * (((Fintype.card U : ℝ) / (Fintype.card U - 4 * ((dmax : ℝ) + 1) ^ 2))
            ^ (2 * (dmax + 1)) - 1) * Ybar ^ 2 := by
  have h1 := var_hatY_pcr_le_of_ball_sum_le G hw lam hlam dmax hdeg κ hG hn true _ Ybar hy1
  have h0 := var_hatY_pcr_le_of_ball_sum_le G hw lam hlam dmax hdeg κ hG hn false _ Ybar hy0
  rw [var_htExp_decomp (pcrDesign G w) _ _ _ μ hspec, ← FiniteDesign.Var_sub]
  refine (var_sub_le (pcrDesign G w) _ _).trans ((add_le_add
    (mul_le_mul_of_nonneg_left h1 (by norm_num)) (mul_le_mul_of_nonneg_left h0 (by norm_num))).trans
    (le_of_eq (by ring)))

/-- `(n/(n − 4A²))^{2A} ≤ exp(8A³/(n − 4A²))`, so the additive term `γ` of
`var_hatY_pcr_le` is `O(A³/n)` for [`A = d_max + 1`](hyp:dmax) and [`n > 4A²`](hyp:hn)
([the bound](goal)). -/
lemma rho_pow_le_exp (n : ℝ) (dmax : ℕ) (hn : 4 * ((dmax : ℝ) + 1) ^ 2 < n) :
    (n / (n - 4 * ((dmax : ℝ) + 1) ^ 2)) ^ (2 * (dmax + 1))
      ≤ Real.exp (8 * ((dmax : ℝ) + 1) ^ 3 / (n - 4 * ((dmax : ℝ) + 1) ^ 2)) := by
  set A : ℝ := (dmax : ℝ) + 1
  have h : 0 < n - 4 * A ^ 2 := by linarith
  have e : n / (n - 4 * A ^ 2) = 4 * A ^ 2 / (n - 4 * A ^ 2) + 1 := by field_simp; ring
  have h1 : 0 ≤ n / (n - 4 * A ^ 2) := by rw [e]; positivity
  calc (n / (n - 4 * A ^ 2)) ^ (2 * (dmax + 1))
      ≤ Real.exp (4 * A ^ 2 / (n - 4 * A ^ 2)) ^ (2 * (dmax + 1)) :=
        pow_le_pow_left₀ h1 (e ▸ Real.add_one_le_exp _) _
    _ = Real.exp (8 * A ^ 3 / (n - 4 * A ^ 2)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        simp only [A]; push_cast; ring

/-! ### Theorem 4.9 under plain complete randomization -/

section Thm49

variable {V : ℕ → Type*} [∀ t, Fintype (V t)] [∀ t, DecidableEq (V t)]

/-- **Theorem 4.9 under plain complete randomization, general form.** Take [a sequence of
graphs](hyp:G) with [`n → ∞`](hyp:hn), [maximum degrees `d_max(t)`](hyp:hdeg), [restricted
growth `κ(t)`](hyp:hG), RGCR with unweighted 1-hop-max and plain complete randomization, and
[properly specified](hyp:hspec) responses in [`[0, Ȳ]`](hyp:hy1,hy0). If
[`(d_max + 1)²κ⁴/n → 0`](hyp:hrate) and [`(d_max + 1)³/n → 0`](hyp:hrate3), then
[`Var τ̂ → 0`](goal). The second condition pays for the additive term of `var_hatY_pcr_le`. -/
theorem tendsto_var_htExp_pcr (G : ∀ t, Graph (V t))
    (hn : Tendsto (fun t => (Fintype.card (V t) : ℝ)) atTop atTop)
    (dmax : ℕ → ℕ) (hdeg : ∀ t v, (G t).deg v ≤ dmax t) (κ : ℕ → ℝ)
    (hG : ∀ t, (G t).RestrictedGrowth (κ t)) (μ : ∀ t, V t → (V t → Bool) → ℝ)
    (hspec : ∀ t, ExposureSpec (fullExp (G t) true) (fullExp (G t) false) (μ t)) (Ybar : ℝ)
    (hy1 : ∀ t i, 0 ≤ μ t i (fun _ => true) ∧ μ t i (fun _ => true) ≤ Ybar)
    (hy0 : ∀ t i, 0 ≤ μ t i (fun _ => false) ∧ μ t i (fun _ => false) ≤ Ybar)
    (hrate : Tendsto (fun t => ((dmax t : ℝ) + 1) ^ 2 * κ t ^ 4 / (Fintype.card (V t) : ℝ))
      atTop (𝓝 0))
    (hrate3 : Tendsto (fun t => ((dmax t : ℝ) + 1) ^ 3 / (Fintype.card (V t) : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun t => (pcrDesign (G t) unitW).Var (htExp (pcrDesign (G t) unitW)
        (rgcrAssign (G t) unitW) (fullExp (G t) true) (fullExp (G t) false) (μ t)))
      atTop (𝓝 0) := by
  set n : ℕ → ℝ := fun t => (Fintype.card (V t) : ℝ)
  set A : ℕ → ℝ := fun t => (dmax t : ℝ) + 1
  have hA1 : ∀ t, 1 ≤ A t := fun t => by simp only [A]; linarith [(dmax t).cast_nonneg (α := ℝ)]
  have hnpos : ∀ᶠ t in atTop, 0 < n t := hn.eventually_gt_atTop 0
  -- `A²/n → 0`
  have hq : Tendsto (fun t => A t ^ 2 / n t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate3
      (hnpos.mono fun t ht => div_nonneg (sq_nonneg _) ht.le) (hnpos.mono fun t ht => ?_)
    exact div_le_div_of_nonneg_right (by nlinarith [hA1 t]) ht.le
  have hsmall : ∀ᶠ t in atTop, A t ^ 2 / n t < 1 / 8 :=
    hq.eventually (gt_mem_nhds (by norm_num))
  have hgood : ∀ᶠ t in atTop, 0 < n t ∧ 4 * A t ^ 2 < n t := by
    filter_upwards [hnpos, hsmall] with t h1 h2
    refine ⟨h1, ?_⟩
    rw [div_lt_iff₀ h1] at h2
    nlinarith [sq_nonneg (A t)]
  -- `8A³/(n − 4A²) → 0`
  have hg : Tendsto (fun t => 8 * A t ^ 3 / (n t - 4 * A t ^ 2)) atTop (𝓝 0) := by
    have h := (hrate3.const_mul 8).div ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hq.const_mul 4)) (by norm_num)
    simp only [mul_zero, sub_zero, zero_div] at h
    refine h.congr' (hgood.mono fun t ⟨h1, h2⟩ => ?_)
    simp only [Pi.div_apply]
    have h3 : n t - 4 * A t ^ 2 ≠ 0 := by linarith
    have h1' : n t ≠ 0 := h1.ne'
    simp only [A, n] at h3 h1' ⊢
    field_simp
  have hexp : Tendsto (fun t => Real.exp (8 * A t ^ 3 / (n t - 4 * A t ^ 2)) - 1)
      atTop (𝓝 0) := by
    have := ((Real.continuous_exp.tendsto 0).comp hg).sub_const 1
    simpa using this
  have hup := (hrate.const_mul (8 * Ybar ^ 2)).add (hexp.const_mul (4 * Ybar ^ 2))
  simp only [mul_zero, add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun t => FiniteDesign.E_nonneg _ fun _ => sq_nonneg _)
    (hgood.mono fun t ⟨_, h2⟩ => ?_)
  have hb := var_htExp_pcr_le (G t) (dmax t) (hdeg t) (κ t) (hG t) h2 (μ t) (hspec t)
    Ybar (hy1 t) (hy0 t)
  have hγ := rho_pow_le_exp (n t) (dmax t) h2
  have hY : 0 ≤ 4 * Ybar ^ 2 := by positivity
  refine hb.trans ?_
  simp only [A, n] at hγ ⊢
  rw [show ∀ a b c d : ℝ, 8 * Ybar ^ 2 * a ^ 2 * b ^ 4 / c + 4 * (d - 1) * Ybar ^ 2
      = 8 * Ybar ^ 2 * (a ^ 2 * b ^ 4 / c) + 4 * Ybar ^ 2 * (d - 1) from fun a b c d => by
    ring]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hγ 1) hY)

/-- **Theorem 4.9's second case at `p = 1/2`, for plain complete randomization**:
[`κ = o(n^{1/6})`](hyp:hκ) and [`d_max = o(n^{1/6})`](hyp:hd), with [`n → ∞`](hyp:hn), give
[`Var τ̂ → 0`](goal); the other hypotheses are as in `tendsto_var_htExp_pcr`. -/
theorem tendsto_var_htExp_pcr_of_small_kappa (G : ∀ t, Graph (V t))
    (hn : Tendsto (fun t => (Fintype.card (V t) : ℝ)) atTop atTop)
    (dmax : ℕ → ℕ) (hdeg : ∀ t v, (G t).deg v ≤ dmax t)
    (hd : (fun t => (dmax t : ℝ)) =o[atTop] (fun t => (Fintype.card (V t) : ℝ) ^ (1 / 6 : ℝ)))
    (κ : ℕ → ℝ) (hG : ∀ t, (G t).RestrictedGrowth (κ t))
    (hκ : κ =o[atTop] (fun t => (Fintype.card (V t) : ℝ) ^ (1 / 6 : ℝ)))
    (μ : ∀ t, V t → (V t → Bool) → ℝ)
    (hspec : ∀ t, ExposureSpec (fullExp (G t) true) (fullExp (G t) false) (μ t)) (Ybar : ℝ)
    (hy1 : ∀ t i, 0 ≤ μ t i (fun _ => true) ∧ μ t i (fun _ => true) ≤ Ybar)
    (hy0 : ∀ t i, 0 ≤ μ t i (fun _ => false) ∧ μ t i (fun _ => false) ≤ Ybar) :
    Tendsto (fun t => (pcrDesign (G t) unitW).Var (htExp (pcrDesign (G t) unitW)
        (rgcrAssign (G t) unitW) (fullExp (G t) true) (fullExp (G t) false) (μ t)))
      atTop (𝓝 0) := by
  set r : ℕ → ℝ := fun t => (Fintype.card (V t) : ℝ) ^ (1 / 6 : ℝ)
  have hr : Tendsto (fun t => ‖r t‖) atTop atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hn).congr fun t => ?_
    simp [r, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hd1 : (fun t => (dmax t : ℝ) + 1) =o[atTop] r := hd.add ((isLittleO_one_left_iff ℝ).mpr hr)
  have hr6 : ∀ t, r t ^ 6 = (Fintype.card (V t) : ℝ) := fun t => by
    simp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have h := ((hd1.pow (n := 2) two_pos).mul (hκ.pow (n := 4) four_pos)).congr_right
    (g₂ := fun t => (Fintype.card (V t) : ℝ)) fun t => by rw [← pow_add]; exact hr6 t
  have h6 : Tendsto (fun t => ((dmax t : ℝ) + 1) ^ 6 / (Fintype.card (V t) : ℝ)) atTop (𝓝 0) :=
    ((hd1.pow (n := 6) (by norm_num)).congr_right hr6).tendsto_div_nhds_zero
  refine tendsto_var_htExp_pcr G hn dmax hdeg κ hG μ hspec Ybar hy1 hy0
    h.tendsto_div_nhds_zero ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6
    (fun t => div_nonneg (by positivity) (Nat.cast_nonneg _)) fun t => ?_
  have h1 : (1 : ℝ) ≤ (dmax t : ℝ) + 1 := by linarith [(dmax t).cast_nonneg (α := ℝ)]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ h1 (by norm_num)) (Nat.cast_nonneg _)

/-- **Theorem 4.9's first case under plain complete randomization, under a stronger rate**:
[`κ` fixed](hyp:hG) and [`d_max = o(n^{1/3})`](hyp:hd) (the paper asks only `o(n^{1/2})`), with
[`n → ∞`](hyp:hn), give [`Var τ̂ → 0`](goal). The stronger rate comes from the `γȲ²` artifact of
`var_hatY_pcr_le`, which is `O((d_max + 1)³/n)`; it is not a correction to the paper.
`tendsto_var_htExp_pcr_of_const_kappa_sharp` proves the paper's `o(n^{1/2})`. -/
theorem tendsto_var_htExp_pcr_of_const_kappa (G : ∀ t, Graph (V t))
    (hn : Tendsto (fun t => (Fintype.card (V t) : ℝ)) atTop atTop)
    (dmax : ℕ → ℕ) (hdeg : ∀ t v, (G t).deg v ≤ dmax t)
    (hd : (fun t => (dmax t : ℝ)) =o[atTop] (fun t => (Fintype.card (V t) : ℝ) ^ (1 / 3 : ℝ)))
    (κ : ℝ) (hG : ∀ t, (G t).RestrictedGrowth κ) (μ : ∀ t, V t → (V t → Bool) → ℝ)
    (hspec : ∀ t, ExposureSpec (fullExp (G t) true) (fullExp (G t) false) (μ t)) (Ybar : ℝ)
    (hy1 : ∀ t i, 0 ≤ μ t i (fun _ => true) ∧ μ t i (fun _ => true) ≤ Ybar)
    (hy0 : ∀ t i, 0 ≤ μ t i (fun _ => false) ∧ μ t i (fun _ => false) ≤ Ybar) :
    Tendsto (fun t => (pcrDesign (G t) unitW).Var (htExp (pcrDesign (G t) unitW)
        (rgcrAssign (G t) unitW) (fullExp (G t) true) (fullExp (G t) false) (μ t)))
      atTop (𝓝 0) := by
  set r : ℕ → ℝ := fun t => (Fintype.card (V t) : ℝ) ^ (1 / 3 : ℝ)
  have hr : Tendsto (fun t => ‖r t‖) atTop atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hn).congr fun t => ?_
    simp [r, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hd1 : (fun t => (dmax t : ℝ) + 1) =o[atTop] r := hd.add ((isLittleO_one_left_iff ℝ).mpr hr)
  have hr3 : ∀ t, r t ^ 3 = (Fintype.card (V t) : ℝ) := fun t => by
    simp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have h3 : Tendsto (fun t => ((dmax t : ℝ) + 1) ^ 3 / (Fintype.card (V t) : ℝ)) atTop (𝓝 0) :=
    ((hd1.pow (n := 3) (by norm_num)).congr_right hr3).tendsto_div_nhds_zero
  refine tendsto_var_htExp_pcr G hn dmax hdeg (fun _ => κ) hG μ hspec Ybar hy1 hy0 ?_ h3
  have hk := h3.const_mul (κ ^ 4)
  rw [mul_zero] at hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hk
    (fun t => div_nonneg (by positivity) (Nat.cast_nonneg _)) fun t => ?_
  dsimp only
  have h1 : (1 : ℝ) ≤ (dmax t : ℝ) + 1 := by linarith [(dmax t).cast_nonneg (α := ℝ)]
  have h2 : ((dmax t : ℝ) + 1) ^ 2 ≤ ((dmax t : ℝ) + 1) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  have hκ4 : 0 ≤ κ ^ 4 := by positivity
  have hn0 : (0 : ℝ) ≤ Fintype.card (V t) := Nat.cast_nonneg _
  calc ((dmax t : ℝ) + 1) ^ 2 * κ ^ 4 / (Fintype.card (V t) : ℝ)
      = κ ^ 4 * (((dmax t : ℝ) + 1) ^ 2 / (Fintype.card (V t) : ℝ)) := by ring
    _ ≤ κ ^ 4 * (((dmax t : ℝ) + 1) ^ 3 / (Fintype.card (V t) : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hn0) hκ4

end Thm49

/-! ### Witnesses -/

section Witness

lemma card_cliques_9_2 : (Fintype.card (Fin 9 × Fin 2) : ℝ) = 18 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num

lemma hn_cliques_9_2 : 4 * (((1 : ℕ) : ℝ) + 1) ^ 2 < Fintype.card (Fin 9 × Fin 2) := by
  rw [card_cliques_9_2]; norm_num

lemma deg_cliques_9_2 (v : Fin 9 × Fin 2) : (cliques 9 2).deg v ≤ 1 :=
  (cliques_deg 9 2 v).trans (by norm_num)

/-- **`pcr_far_pair` is not vacuous.** On [nine disjoint edges](hyp:cliques) (`n = 18`,
`d_max = 1`, so `n > 4A² = 16`), units `(0, 0)` and `(1, 0)` are in different components and
[`π_ij ≤ 9⁴ πᵢπⱼ`](goal) for [either arm](hyp:x). -/
theorem pcr_far_pair_witness (x : Bool) :
    jointProb (pcrDesign (cliques 9 2) unitW) (rgcrAssign (cliques 9 2) unitW)
        (fullExp (cliques 9 2) x) (fullExp (cliques 9 2) x) (0, 0) (1, 0)
      ≤ 9 ^ 4 * (expProb (pcrDesign (cliques 9 2) unitW) (rgcrAssign (cliques 9 2) unitW)
          (fullExp (cliques 9 2) x) (0, 0)
        * expProb (pcrDesign (cliques 9 2) unitW) (rgcrAssign (cliques 9 2) unitW)
          (fullExp (cliques 9 2) x) (1, 0)) := by
  have h := pcr_far_pair (cliques 9 2) unitW_pos 1 deg_cliques_9_2 hn_cliques_9_2 x
    (i := (0, 0)) (j := (1, 0)) (by rw [cliques_ball 9 2 _ 4 (by norm_num)]; decide)
  rw [card_cliques_9_2] at h
  norm_num at h ⊢
  exact h

/-- **`var_htExp_pcr_le` is not vacuous** (nine disjoint edges, `d_max = 1`, `κ = 1`,
`Yᵢ(z) = zᵢ`): [`Var τ̂ ≤ 16/9 + 4(9⁴ − 1)`](goal). This only shows the hypotheses can hold: at
`n = 18` the bound is about 26,000 and says nothing about the variance, and with `κ = 1` the
balls never overlap. Graphs with `κ > 1` (for example a cycle, `d_max = 2`) need `n > 36` and a
restricted-growth certificate, which no witness here provides. -/
theorem var_htExp_pcr_cliques_le :
    (pcrDesign (cliques 9 2) unitW).Var (htExp (pcrDesign (cliques 9 2) unitW)
        (rgcrAssign (cliques 9 2) unitW) (fullExp (cliques 9 2) true)
        (fullExp (cliques 9 2) false) (fun i z => if z i then (1 : ℝ) else 0))
      ≤ 16 / 9 + 4 * (9 ^ 4 - 1) := by
  have h := var_htExp_pcr_le (cliques 9 2) 1 deg_cliques_9_2 1
    (cliques_restrictedGrowth 9 2) hn_cliques_9_2 _ (exposureSpec_own _) 1
    (fun i => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun i => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
  rw [card_cliques_9_2] at h
  norm_num at h ⊢
  linarith

/-- **`var_htExp_pcr_le_of_ball_sum_le` is not vacuous** (nine disjoint edges, unit weights,
`λ = 2`, `d_max = 1`, `κ = 1`, `Yᵢ(z) = zᵢ`): [`Var τ̂ ≤ 32/18 + 4(9⁴ − 1)`](goal). As for
`var_htExp_pcr_cliques_le`, this only shows that the hypotheses can hold together. -/
theorem var_htExp_pcr_le_of_ball_sum_le_cliques :
    (pcrDesign (cliques 9 2) unitW).Var (htExp (pcrDesign (cliques 9 2) unitW)
        (rgcrAssign (cliques 9 2) unitW) (fullExp (cliques 9 2) true)
        (fullExp (cliques 9 2) false) (fun i z => if z i then (1 : ℝ) else 0))
      ≤ 32 / 18 + 4 * (9 ^ 4 - 1) := by
  have hlam : ∀ i : Fin 9 × Fin 2, ∑ j ∈ (cliques 9 2).ball 2 i, ((unitW : _ → ℕ) j : ℝ)
      ≤ 2 * (unitW i : ℕ) := by
    intro i
    rw [cliques_ball 9 2 i 2 (by norm_num)]
    simp only [unitW, Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (univ.filter fun v : Fin 9 × Fin 2 => v.1 = i.1).card = 2 := by
      rw [show (univ.filter fun v : Fin 9 × Fin 2 => v.1 = i.1) = ({i.1} : Finset (Fin 9)) ×ˢ univ
        by ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton, and_true]]
      rw [Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
    rw [this]; norm_num
  have h := var_htExp_pcr_le_of_ball_sum_le (cliques 9 2) unitW_pos 2 hlam 1 deg_cliques_9_2 1
    (cliques_restrictedGrowth 9 2) hn_cliques_9_2 _ (exposureSpec_own _) 1
    (fun i => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun i => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
  rw [card_cliques_9_2] at h
  norm_num at h ⊢
  linarith

/-- **`tendsto_var_htExp_pcr_of_small_kappa` is not vacuous.** On [`(t+1)¹¹` disjoint cliques of
`t + 1` units](hyp:cliques) (`n = (t+1)¹²`, `d_max = t = o(n^{1/6})`, `κ = 1`), [`Var τ̂ → 0`](goal)
under RGCR with plain complete randomization. -/
theorem tendsto_var_htExp_pcr_cliques_pow12 :
    Tendsto (fun t => (pcrDesign (cliques ((t + 1) ^ 11) (t + 1)) unitW).Var
        (htExp (pcrDesign (cliques ((t + 1) ^ 11) (t + 1)) unitW)
          (rgcrAssign (cliques _ _) unitW) (fullExp (cliques _ _) true)
          (fullExp (cliques _ _) false) (fun i z => if z i then (1 : ℝ) else 0)))
      atTop (𝓝 0) := by
  have hcard : ∀ t : ℕ, (Fintype.card (Fin ((t + 1) ^ 11) × Fin (t + 1)) : ℝ)
      = ((t : ℝ) + 1) ^ 12 := fun t => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  have hroot : ∀ t : ℕ, (Fintype.card (Fin ((t + 1) ^ 11) × Fin (t + 1)) : ℝ) ^ (1 / 6 : ℝ)
      = ((t : ℝ) + 1) ^ 2 := fun t => by
    rw [hcard, show ((t : ℝ) + 1) ^ 12 = (((t : ℝ) + 1) ^ 2) ^ (6 : ℝ) by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul],
      ← Real.rpow_mul (by positivity)]
    norm_num
  have h1 : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun t : ℕ => ((t : ℝ) + 1) ^ 2) :=
    (isLittleO_one_left_iff ℝ).mpr (by
      refine tendsto_atTop_mono (fun t => ?_) ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop))
      rw [Real.norm_eq_abs]; exact le_abs_self _)
  refine tendsto_var_htExp_pcr_of_small_kappa (V := fun t => Fin ((t + 1) ^ 11) × Fin (t + 1))
    (fun t => cliques _ _) ?_ (fun t => t) (fun t v => ?_) ?_ (fun _ => 1)
    (fun t => cliques_restrictedGrowth _ _) ?_ _ (fun t => exposureSpec_own _) 1
    (fun t i => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun t i => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
  · simp only [hcard]
    exact tendsto_pow_atTop (by norm_num) |>.comp
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
  · exact (cliques_deg _ _ v).trans (by omega)
  · exact isLittleO_id_sq.congr_right fun t => (hroot t).symm
  · exact h1.congr_right fun t => (hroot t).symm

/-- **`tendsto_var_htExp_pcr_of_const_kappa` is not vacuous.** On [`(t+1)⁵` disjoint cliques of
`t + 1` units](hyp:cliques) (`n = (t+1)⁶`, `d_max = t = o(n^{1/3})`, `κ = 1`), [`Var τ̂ → 0`](goal).
-/
theorem tendsto_var_htExp_pcr_cliques_pow6 :
    Tendsto (fun t => (pcrDesign (cliques ((t + 1) ^ 5) (t + 1)) unitW).Var
        (htExp (pcrDesign (cliques ((t + 1) ^ 5) (t + 1)) unitW)
          (rgcrAssign (cliques _ _) unitW) (fullExp (cliques _ _) true)
          (fullExp (cliques _ _) false) (fun i z => if z i then (1 : ℝ) else 0)))
      atTop (𝓝 0) := by
  have hcard : ∀ t : ℕ, (Fintype.card (Fin ((t + 1) ^ 5) × Fin (t + 1)) : ℝ)
      = ((t : ℝ) + 1) ^ 6 := fun t => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  have hroot : ∀ t : ℕ, (Fintype.card (Fin ((t + 1) ^ 5) × Fin (t + 1)) : ℝ) ^ (1 / 3 : ℝ)
      = ((t : ℝ) + 1) ^ 2 := fun t => by
    rw [hcard, show ((t : ℝ) + 1) ^ 6 = (((t : ℝ) + 1) ^ 2) ^ (3 : ℝ) by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul],
      ← Real.rpow_mul (by positivity)]
    norm_num
  refine tendsto_var_htExp_pcr_of_const_kappa (V := fun t => Fin ((t + 1) ^ 5) × Fin (t + 1))
    (fun t => cliques _ _) ?_ (fun t => t) (fun t v => ?_) ?_ 1
    (fun t => cliques_restrictedGrowth _ _) _ (fun t => exposureSpec_own _) 1
    (fun t i => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun t i => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
  · simp only [hcard]
    exact tendsto_pow_atTop (by norm_num) |>.comp
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
  · exact (cliques_deg _ _ v).trans (by omega)
  · exact isLittleO_id_sq.congr_right fun t => (hroot t).symm

end Witness

end PlainCR

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.PlainCR

@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_6_pcr := var_hatY_pcr_le
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_7_pcr := var_hatY_pcr_le_growth
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_8_pcr := var_htExp_pcr_le
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_9_pcr := tendsto_var_htExp_pcr
@[deprecated (since := "2026-12-13")]
alias ugander_yin_thm_4_9_pcr_ii := tendsto_var_htExp_pcr_of_small_kappa
@[deprecated (since := "2026-12-13")]
alias ugander_yin_thm_4_9_pcr_i := tendsto_var_htExp_pcr_of_const_kappa
@[deprecated (since := "2026-12-13")] alias thm_4_8_pcr_witness := var_htExp_pcr_cliques_le
@[deprecated (since := "2026-12-13")]
alias thm_4_9_pcr_witness_ii := tendsto_var_htExp_pcr_cliques_pow12
@[deprecated (since := "2026-12-13")]
alias thm_4_9_pcr_witness_i := tendsto_var_htExp_pcr_cliques_pow6

end ExperimentLib.PlainCR
