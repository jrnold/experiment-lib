module

public import ExperimentLib.Economics.Market.Fisher
public import Mathlib.Topology.Order.Compact

/-!
# LQFS properties and the abstraction error

A market with values `v` is replaced by one with approximate values `v'`. This file defines the
abstraction error, the class of properties of Kroer et al. that are linear in the utilities and
quantified over a set of allocations that does not depend on the values (LQFS), and the metrics they
apply it to, and proves that LQFS properties survive the approximation.

Utilities are `util v B p q`, with `q = 0` for the linear market of the main text and `q = 1` for
the quasi-linear market of the appendix. Supplies are one, as in Section 4 of the paper.

## Main definitions

* `rowError`, `normError`: `‖Δvᵢ‖₁` and `‖ΔV‖_{1,∞}`.
* `PerBuyer`, `Global`, `IsPerBuyerLQFS`, `IsGlobalLQFS`: Definition 4.
* `regret`, `envy`, `mms`, `mmsGap`, `weakestGain`: the metrics of Section 4.2.

## Main results

* `PerBuyer.holds_of_holds`, `Global.holds_of_holds`: Theorem 1.
* `isPerBuyerLQFS_regret` and its companions, `isGlobalLQFS_welfare`: Theorems 2 and 7.

## References

* [kroer2021computing]
-/

open Finset ExperimentLib.Economics.Fisher

@[expose] public section

namespace ExperimentLib.KroerEtAl

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-! ### The abstraction error -/

/-- [`‖Δvᵢ‖₁`](goal), the `ℓ₁` distance between buyer `i`'s [true](hyp:v) and
[approximate](hyp:v') values. -/
def rowError (v v' : ι → J → ℝ) (i : ι) : ℝ := ∑ j, |v i j - v' i j|

/-- [`‖ΔV‖_{1,∞}`](goal), the largest `ℓ₁` error of a buyer. -/
noncomputable def normError [Nonempty ι] (v v' : ι → J → ℝ) : ℝ :=
  univ.sup' univ_nonempty (rowError v v')

omit [Fintype ι] in
theorem rowError_nonneg (v v' : ι → J → ℝ) (i : ι) : 0 ≤ rowError v v' i :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem rowError_le [Nonempty ι] (v v' : ι → J → ℝ) (i : ι) : rowError v v' i ≤ normError v v' :=
  le_sup' (rowError v v') (mem_univ i)

omit [Fintype ι] in
/-- The error of a difference of utilities is linear in the difference of the bundles. -/
theorem util_sub_util (v v' : ι → J → ℝ) (B : ι → ℝ) (p : J → ℝ) (q : ℝ) (i : ι) (z : J → ℝ) :
    util v B p q i z = util v' B p q i z + ∑ j, (v i j - v' i j) * z j := by
  simp only [util, value, sub_mul, sum_sub_distrib]; ring

omit [Fintype ι] in
theorem neg_mul_rowError_le (v v' : ι → J → ℝ) (i : ι) {z : J → ℝ} {M : ℝ}
    (hz : ∀ j, |z j| ≤ M) : -(M * rowError v v' i) ≤ ∑ j, (v i j - v' i j) * z j := by
  rw [rowError, mul_sum, ← sum_neg_distrib]
  refine sum_le_sum fun j _ => ?_
  have h1 := neg_abs_le ((v i j - v' i j) * z j)
  rw [abs_mul] at h1
  nlinarith [mul_le_mul_of_nonneg_left (hz j) (abs_nonneg (v i j - v' i j))]

omit [Fintype ι] in
/-- **Comparisons survive up to `‖Δvᵢ‖₁`.** If [`z` is no better than `w`](hyp:h) for the
approximate values, and both are [at most the unit supply](hyp:hz,hw), then [`z` is better than `w`
by at most `‖Δvᵢ‖₁`](goal) for the true values. -/
theorem util_le_add_rowError {v v' : ι → J → ℝ} {B : ι → ℝ} {p : J → ℝ} {q : ℝ} {i : ι}
    {z w : J → ℝ} (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1)
    (h : util v' B p q i z ≤ util v' B p q i w) :
    util v B p q i z ≤ util v B p q i w + rowError v v' i := by
  have h1 := neg_mul_rowError_le v v' i (z := fun j => w j - z j) (M := 1) fun j => by
    rw [abs_le]; constructor <;> linarith [hz j, hw j]
  rw [util_sub_util v v', util_sub_util v v' B p q i w]
  simp only [mul_sub, sum_sub_distrib] at h1
  linarith

/-! ### Definition 4 -/

/-- [The quantifier `Q ∈ {∀, ∃}` over buyers](goal). -/
inductive Quantifier
  /-- every buyer -/
  | all
  /-- some buyer -/
  | ex

/-- [`Q i, P i`](goal). -/
def Quantifier.Holds : Quantifier → (ι → Prop) → Prop
  | all, P => ∀ i, P i
  | ex, P => ∃ i, P i

/-- [The largest value of `f`](goal) over buyers. -/
noncomputable def maxOver [Nonempty ι] (f : ι → ℝ) : ℝ := univ.sup' univ_nonempty f

open Classical in
omit [Fintype ι] in
/-- [The smallest value of `f` over the group `I`](goal), and `0` for an empty group. -/
noncomputable def minOver (I : Finset ι) (f : ι → ℝ) : ℝ := if h : I.Nonempty then I.inf' h f else 0

/-- [The data of a per-buyer LQFS property](goal) (Definition 4): the comparison set, which may
depend on prices and the allocation but not on the values, the quantifier over buyers, the weights
`λ₁` and `λ₂`, and the groups `Iᵢ`. -/
structure PerBuyer (ι J : Type*) where
  /-- the comparison set `𝒳`, given prices and the allocation -/
  comp : (J → ℝ) → (ι → J → ℝ) → Set (ι → J → ℝ)
  /-- the quantifier over buyers -/
  quant : Quantifier
  /-- the weight `λ₁` on the best bundle of the allocation -/
  lam₁ : ℝ
  /-- the weight `λ₂` on the worst alternative bundle in the group -/
  lam₂ : ℝ
  lam₁_nonneg : 0 ≤ lam₁
  lam₂_nonneg : 0 ≤ lam₂
  /-- the groups `Iᵢ` -/
  group : ι → Finset ι

/-- [The LQFS inequalities with slack `err`](goal): for every `X' ∈ 𝒳`, for all (or some) `i`,
`uᵢ(xᵢ) ≥ λ₁ max_k uᵢ(x_k) + λ₂ min_{k ∈ Iᵢ} uᵢ(x'_k) − err`. -/
def PerBuyer.Holds [Nonempty ι] (k : PerBuyer ι J) (u : ι → (J → ℝ) → ℝ) (p : J → ℝ)
    (x : ι → J → ℝ) (err : ℝ) : Prop :=
  ∀ x' ∈ k.comp p x, k.quant.Holds fun i =>
    k.lam₁ * maxOver (fun l => u i (x l)) + k.lam₂ * minOver (k.group i) (fun l => u i (x' l)) - err
      ≤ u i (x i)

/-- [The data of a global LQFS property](goal) (Definition 4): comparison set and weights. -/
structure Global (ι J : Type*) where
  /-- the comparison set `𝒳`, given prices and the allocation -/
  comp : (J → ℝ) → (ι → J → ℝ) → Set (ι → J → ℝ)
  /-- the weights -/
  w : ι → ℝ
  w_nonneg : ∀ i, 0 ≤ w i

/-- [The global LQFS inequalities with slack `err`](goal). -/
def Global.Holds (k : Global ι J) (u : ι → (J → ℝ) → ℝ) (p : J → ℝ) (x : ι → J → ℝ)
    (err : ℝ) : Prop :=
  ∀ x' ∈ k.comp p x, ∑ i, k.w i * u i (x' i) - err ≤ ∑ i, k.w i * u i (x i)

/-- [A property of values, prices, and allocations is per-buyer LQFS](goal) if comparison sets of
feasible allocations, a quantifier, weights, and groups represent it on all feasible allocations. -/
def IsPerBuyerLQFS [Nonempty ι] (B : ι → ℝ) (q : ℝ)
    (P : (ι → J → ℝ) → (J → ℝ) → (ι → J → ℝ) → Prop) : Prop :=
  ∃ k : PerBuyer ι J, (∀ p x, IsFeasible 1 x → ∀ x' ∈ k.comp p x, IsFeasible 1 x') ∧
    ∀ v p x, IsFeasible 1 x → (P v p x ↔ k.Holds (util v B p q) p x 0)

/-- [A property of values, prices, and allocations is global LQFS](goal). -/
def IsGlobalLQFS (B : ι → ℝ) (q : ℝ)
    (P : (ι → J → ℝ) → (J → ℝ) → (ι → J → ℝ) → Prop) : Prop :=
  ∃ k : Global ι J, (∀ p x, IsFeasible 1 x → ∀ x' ∈ k.comp p x, IsFeasible 1 x') ∧
    ∀ v p x, IsFeasible 1 x → (P v p x ↔ k.Holds (util v B p q) p x 0)

/-! ### Theorem 1 -/

variable {v v' : ι → J → ℝ} {B : ι → ℝ} {p : J → ℝ} {x : ι → J → ℝ} {q : ℝ}

omit [Fintype J] in
theorem _root_.ExperimentLib.Economics.Fisher.IsFeasible.mem_unit (h : IsFeasible 1 x)
    (i : ι) (j : J) : 0 ≤ x i j ∧ x i j ≤ 1 :=
  ⟨h.nonneg i j, h.le i j⟩

/-- The inequality of one buyer: the error is `max(1, λ₁ + λ₂) ‖Δvᵢ‖₁`. -/
theorem perBuyer_step [Nonempty ι] {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) {I : Finset ι}
    {x' : ι → J → ℝ} (hx : IsFeasible 1 x) (hx' : IsFeasible 1 x') {i : ι}
    (h : l₁ * maxOver (fun k => util v' B p q i (x k)) +
      l₂ * minOver I (fun k => util v' B p q i (x' k)) ≤ util v' B p q i (x i)) :
    l₁ * maxOver (fun k => util v B p q i (x k)) + l₂ * minOver I (fun k => util v B p q i (x' k))
      - max 1 (l₁ + l₂) * rowError v v' i ≤ util v B p q i (x i) := by
  obtain ⟨a, -, ha⟩ := exists_mem_eq_sup' (s := (univ : Finset ι)) univ_nonempty
    fun k => util v B p q i (x k)
  have ha' : util v' B p q i (x a) ≤ maxOver fun k => util v' B p q i (x k) :=
    le_sup' (fun k => util v' B p q i (x k)) (mem_univ a)
  -- the alternative bundle: a minimizer for the approximate values
  obtain ⟨z, hz, hz1, hz2⟩ : ∃ z : J → ℝ, (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧
      minOver I (fun k => util v B p q i (x' k)) ≤
        minOver I (fun k => util v' B p q i (x' k)) + ∑ j, (v i j - v' i j) * z j ∧
      True := by
    by_cases hI : I.Nonempty
    · obtain ⟨b, hb, hb'⟩ := exists_mem_eq_inf' hI fun k => util v' B p q i (x' k)
      refine ⟨x' b, hx'.mem_unit b, ?_, trivial⟩
      simp only [minOver, hI, ↓reduceDIte]
      rw [hb', ← util_sub_util]
      exact inf'_le _ hb
    · refine ⟨0, fun j => by simp, ?_, trivial⟩
      simp [minOver, hI]
  have hmax : maxOver (fun k => util v B p q i (x k)) = util v B p q i (x a) := ha
  have hbd := neg_mul_rowError_le v v' i (z := fun j => x i j - l₁ * x a j - l₂ * z j)
    (M := max 1 (l₁ + l₂)) fun j => by
      have := hx.mem_unit i j; have := hx.mem_unit a j; have := hz j
      have h3 := mul_nonneg h₁ (hx.mem_unit a j).1
      have h4 := mul_nonneg h₂ (hz j).1
      have h5 := mul_le_mul_of_nonneg_left (hx.mem_unit a j).2 h₁
      have h6 := mul_le_mul_of_nonneg_left (hz j).2 h₂
      rw [abs_le]
      constructor <;> linarith [le_max_left 1 (l₁ + l₂), le_max_right 1 (l₁ + l₂)]
  have e : ∑ j, (v i j - v' i j) * (x i j - l₁ * x a j - l₂ * z j) =
      ∑ j, (v i j - v' i j) * x i j - l₁ * ∑ j, (v i j - v' i j) * x a j -
        l₂ * ∑ j, (v i j - v' i j) * z j := by
    simp only [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [e] at hbd
  rw [hmax, util_sub_util v v' B p q i (x a), util_sub_util v v' B p q i (x i)]
  have h7 := mul_le_mul_of_nonneg_left ha' h₁
  have h8 := mul_le_mul_of_nonneg_left hz1 h₂
  rw [mul_add] at h8
  linarith

/-- **Theorem 1, per-buyer properties.** If [a per-buyer LQFS property](hyp:k) with [feasible
comparison allocations](hyp:hk) [holds for the approximate values](hyp:h) at [a feasible
allocation](hyp:hx), then [it holds for the true values up to
`max(1, λ₁ + λ₂) ‖ΔV‖_{1,∞}`](goal). -/
theorem PerBuyer.holds_of_holds [Nonempty ι] (k : PerBuyer ι J) (hx : IsFeasible 1 x)
    (hk : ∀ x' ∈ k.comp p x, IsFeasible 1 x') (h : k.Holds (util v' B p q) p x 0) :
    k.Holds (util v B p q) p x (max 1 (k.lam₁ + k.lam₂) * normError v v') := by
  have hstep : ∀ x' ∈ k.comp p x, ∀ i, k.lam₁ * maxOver (fun l => util v' B p q i (x l)) +
      k.lam₂ * minOver (k.group i) (fun l => util v' B p q i (x' l)) - 0 ≤ util v' B p q i (x i) →
      k.lam₁ * maxOver (fun l => util v B p q i (x l)) +
        k.lam₂ * minOver (k.group i) (fun l => util v B p q i (x' l)) -
          max 1 (k.lam₁ + k.lam₂) * normError v v' ≤ util v B p q i (x i) := by
    intro x' hx' i hi
    have := perBuyer_step (v := v) k.lam₁_nonneg k.lam₂_nonneg hx (hk x' hx')
      (by simpa using hi)
    have h2 := mul_le_mul_of_nonneg_left (rowError_le v v' i)
      (zero_le_one.trans (le_max_left 1 (k.lam₁ + k.lam₂)))
    linarith
  intro x' hx'
  have hx'' := h x' hx'
  revert hx''
  cases k.quant with
  | all => exact fun hq i => hstep x' hx' i (hq i)
  | ex => exact fun ⟨i, hi⟩ => ⟨i, hstep x' hx' i hi⟩

/-- **Theorem 1, global properties.** If [a global LQFS property](hyp:k) with [feasible comparison
allocations](hyp:hk) [holds for the approximate values](hyp:h) at [a feasible allocation](hyp:hx),
then [it holds for the true values up to `∑ᵢ wᵢ ‖Δvᵢ‖₁`](goal). -/
theorem Global.holds_of_holds (k : Global ι J) (hx : IsFeasible 1 x)
    (hk : ∀ x' ∈ k.comp p x, IsFeasible 1 x') (h : k.Holds (util v' B p q) p x 0) :
    k.Holds (util v B p q) p x (∑ i, k.w i * rowError v v' i) := by
  intro x' hx'
  have h0 := h x' hx'
  have hi : ∀ i ∈ univ, k.w i * util v B p q i (x' i) - k.w i * util v B p q i (x i) -
      k.w i * rowError v v' i ≤
        k.w i * util v' B p q i (x' i) - k.w i * util v' B p q i (x i) := fun i _ => by
    have h1 := neg_mul_rowError_le v v' i (z := fun j => x i j - x' i j) (M := 1) fun j => by
      have := hx.mem_unit i j; have := (hk x' hx').mem_unit i j
      rw [abs_le]; constructor <;> linarith
    simp only [mul_sub, sum_sub_distrib] at h1
    have h2 : util v B p q i (x' i) - util v B p q i (x i) - rowError v v' i ≤
        util v' B p q i (x' i) - util v' B p q i (x i) := by
      rw [util_sub_util v v' B p q i (x' i), util_sub_util v v' B p q i (x i)]; linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (k.w_nonneg i)]
  have := sum_le_sum hi
  simp only [sum_sub_distrib] at this
  linarith

/-! ### The metrics of Section 4.2 -/

/-- [The regret of buyer `i`](goal): the best utility in the supply-aware budget set, less the
utility of [the allocation](hyp:x). -/
noncomputable def regret (v : ι → J → ℝ) (B : ι → ℝ) (s p : J → ℝ) (q : ℝ) (x : ι → J → ℝ)
    (i : ι) : ℝ :=
  sSup (util v B p q i '' budgetSet s p (B i)) - util v B p q i (x i)

/-- [The envy of buyer `i`](goal): the best utility of a buyer's bundle, less that of their own. -/
noncomputable def envy [Nonempty ι] (v : ι → J → ℝ) (B : ι → ℝ) (p : J → ℝ) (q : ℝ)
    (x : ι → J → ℝ) (i : ι) : ℝ :=
  maxOver (fun k => util v B p q i (x k)) - util v B p q i (x i)

/-- [The maximin share of buyer `i`](goal): the largest value, over feasible allocations, of the
least-valued bundle. -/
noncomputable def mms (v : ι → J → ℝ) (B : ι → ℝ) (s p : J → ℝ) (q : ℝ) (i : ι) : ℝ :=
  sSup ((fun y : ι → J → ℝ => minOver univ fun k => util v B p q i (y k)) '' {y | IsFeasible s y})

/-- [The MMS gap](goal) `max(0, MMSᵢ − uᵢ(xᵢ))`. -/
noncomputable def mmsGap (v : ι → J → ℝ) (B : ι → ℝ) (s p : J → ℝ) (q : ℝ) (x : ι → J → ℝ)
    (i : ι) : ℝ := max 0 (mms v B s p q i - util v B p q i (x i))

/-- [The gain of the buyer who gains least](goal) when [`x`](hyp:x) is replaced by [`y`](hyp:y): the
strong Pareto improvement of `y`. -/
noncomputable def weakestGain [Nonempty ι] (v : ι → J → ℝ) (B : ι → ℝ) (p : J → ℝ) (q : ℝ)
    (x y : ι → J → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun i => util v B p q i (y i) - util v B p q i (x i)

variable {s : J → ℝ}

omit [Fintype ι] in
theorem bddAbove_util (v : ι → J → ℝ) (B : ι → ℝ) (p : J → ℝ) (q : ℝ) (i : ι) (s : J → ℝ) :
    BddAbove (util v B p q i '' Set.Icc 0 s) := by
  refine isCompact_Icc.bddAbove_image (Continuous.continuousOn ?_)
  unfold util value cost
  fun_prop

omit [Fintype ι] in
theorem zero_mem_budgetSet (hs : ∀ j, 0 ≤ s j) {b : ℝ} (hb : 0 ≤ b) : 0 ∈ budgetSet s p b :=
  ⟨fun _ => le_rfl, by simpa [cost] using hb, hs⟩

omit [Fintype ι] in
theorem regret_le_iff (hs : ∀ j, 0 ≤ s j) {i : ι} (hB : 0 ≤ B i) (c : ℝ) :
    regret v B s p q x i ≤ c ↔
      ∀ z ∈ budgetSet s p (B i), util v B p q i z ≤ util v B p q i (x i) + c := by
  have hsub : budgetSet s p (B i) ⊆ Set.Icc 0 s := fun z hz => ⟨hz.1, hz.2.2⟩
  rw [regret, sub_le_iff_le_add', csSup_le_iff ((bddAbove_util v B p q i s).mono
    (Set.image_mono hsub)) ⟨_, _, zero_mem_budgetSet hs hB, rfl⟩]
  exact Set.forall_mem_image

omit [Fintype J] in
theorem isFeasible_zero (hs : ∀ j, 0 ≤ s j) : IsFeasible s (0 : ι → J → ℝ) :=
  ⟨fun _ _ => le_rfl, fun j => by simpa using hs j⟩

theorem mms_le_iff [Nonempty ι] (hs : ∀ j, 0 ≤ s j) (i : ι) (c : ℝ) :
    mms v B s p q i ≤ c ↔
      ∀ y : ι → J → ℝ, IsFeasible s y → minOver univ (fun k => util v B p q i (y k)) ≤ c := by
  have hbdd : BddAbove ((fun y : ι → J → ℝ => minOver univ fun k => util v B p q i (y k)) ''
      {y | IsFeasible s y}) := by
    obtain ⟨M, hM⟩ := bddAbove_util v B p q i s
    refine ⟨M, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨k⟩ := ‹Nonempty ι›
    simp only [minOver, univ_nonempty, ↓reduceDIte]
    exact (inf'_le _ (mem_univ k)).trans (hM ⟨y k, ⟨hy.nonneg k, hy.le k⟩, rfl⟩)
  rw [mms, csSup_le_iff hbdd ⟨_, 0, isFeasible_zero hs, rfl⟩]
  exact Set.forall_mem_image

theorem minOver_univ_le_iff [Nonempty ι] (f : ι → ℝ) (c : ℝ) :
    minOver univ f ≤ c ↔ ∃ k, f k ≤ c := by
  simp only [minOver, univ_nonempty, ↓reduceDIte, inf'_le_iff, mem_univ, true_and]

omit [Fintype ι] in
theorem minOver_singleton (i : ι) (f : ι → ℝ) : minOver {i} f = f i := by simp [minOver]

theorem envy_le_iff [Nonempty ι] (i : ι) (c : ℝ) :
    envy v B p q x i ≤ c ↔ ∀ k, util v B p q i (x k) ≤ util v B p q i (x i) + c := by
  simp only [envy, maxOver, sub_le_iff_le_add', sup'_le_iff, mem_univ, true_implies]

theorem mmsGap_le_iff [Nonempty ι] (hs : ∀ j, 0 ≤ s j) (i : ι) {c : ℝ} (hc : 0 ≤ c) :
    mmsGap v B s p q x i ≤ c ↔ ∀ y : ι → J → ℝ, IsFeasible s y →
      ∃ k, util v B p q i (y k) ≤ util v B p q i (x i) + c := by
  simp only [mmsGap, max_le_iff, hc, true_and, sub_le_iff_le_add', mms_le_iff hs,
    minOver_univ_le_iff]

theorem weakestGain_le_iff [Nonempty ι] (y : ι → J → ℝ) (c : ℝ) :
    weakestGain v B p q x y ≤ c ↔ ∃ i, util v B p q i (y i) ≤ util v B p q i (x i) + c := by
  simp only [weakestGain, inf'_le_iff, mem_univ, true_and, sub_le_iff_le_add']

/-! ### Theorems 2 and 7: which properties are LQFS -/

/-- **Regret is LQFS**, for [nonnegative budgets](hyp:hB): [no buyer has positive regret](goal) iff
the inequalities hold with allocations within every buyer's budget. -/
theorem isPerBuyerLQFS_regret [Nonempty ι] (hB : ∀ i, 0 ≤ B i) :
    IsPerBuyerLQFS (J := J) B q fun v p x => ∀ i, regret v B 1 p q x i ≤ 0 := by
  classical
  refine ⟨⟨fun p _ => {y | IsFeasible 1 y ∧ ∀ i, cost p (y i) ≤ B i}, .all, 0, 1, le_rfl,
    zero_le_one, fun i => {i}⟩, fun p x _ x' h => h.1, fun v p x _ => ?_⟩
  simp only [PerBuyer.Holds, Quantifier.Holds, zero_mul, one_mul, zero_add, sub_zero,
    minOver_singleton, regret_le_iff (s := (1 : J → ℝ)) (fun _ => zero_le_one) (hB _), add_zero]
  constructor
  · exact fun h y hy i => h i _ ⟨hy.1.nonneg i, hy.2 i, hy.1.le i⟩
  · intro h i z hz
    have := h (fun k j => if k = i then z j else 0)
      ⟨⟨fun k j => by split_ifs <;> [exact hz.1 j; exact le_rfl], fun j => by
        simpa using hz.2.2 j⟩, fun k => by
          by_cases hk : k = i
          · subst hk; simpa using hz.2.1
          · simpa [hk, cost] using hB k⟩ i
    simpa using this

/-- **Envy is LQFS**: [no buyer has positive envy](goal) iff the inequalities hold with the
allocation itself as the only comparison. -/
theorem isPerBuyerLQFS_envy [Nonempty ι] :
    IsPerBuyerLQFS (J := J) B q fun v p x => ∀ i, envy v B p q x i ≤ 0 := by
  refine ⟨⟨fun _ x => {x}, .all, 1, 0, zero_le_one, le_rfl, fun _ => ∅⟩, fun p x hx x' h => by
    rw [Set.mem_singleton_iff.mp h]; exact hx, fun v p x _ => ?_⟩
  simp [PerBuyer.Holds, Quantifier.Holds, envy]

/-- **The maximin share is LQFS**: [every buyer gets their maximin share](goal). -/
theorem isPerBuyerLQFS_mms [Nonempty ι] :
    IsPerBuyerLQFS (J := J) B q fun v p x => ∀ i, mms v B 1 p q i ≤ util v B p q i (x i) := by
  refine ⟨⟨fun _ _ => {y | IsFeasible 1 y}, .all, 0, 1, le_rfl, zero_le_one, fun _ => univ⟩,
    fun p x _ x' h => h, fun v p x _ => ?_⟩
  simp only [PerBuyer.Holds, Quantifier.Holds, zero_mul, one_mul, zero_add, sub_zero,
    mms_le_iff (s := (1 : J → ℝ)) (fun _ => zero_le_one)]
  exact ⟨fun h y hy i => h i y hy, fun h i y hy => h y hy i⟩

omit [Fintype J] in
theorem isFeasible_share [Nonempty ι] :
    IsFeasible 1 (fun (_ : ι) (_ : J) => 1 / (Fintype.card ι : ℝ)) := by
  refine ⟨fun _ _ => by positivity, fun j => ?_⟩
  simp

/-- **The proportional share is LQFS**: [every buyer is at least as well off as with `1/n` of every
item](goal). -/
theorem isPerBuyerLQFS_proportional [Nonempty ι] :
    IsPerBuyerLQFS (J := J) B q fun v p x =>
      ∀ i, util v B p q i (fun _ => 1 / (Fintype.card ι : ℝ)) ≤ util v B p q i (x i) := by
  refine ⟨⟨fun _ _ => {fun _ _ => 1 / (Fintype.card ι : ℝ)}, .all, 0, 1, le_rfl, zero_le_one,
    fun i => {i}⟩, fun p x _ x' h => by
      rw [Set.mem_singleton_iff.mp h]; exact isFeasible_share, fun v p x _ => ?_⟩
  simp [PerBuyer.Holds, Quantifier.Holds, minOver_singleton]

/-- **Strong Pareto improvement is LQFS**: [no feasible allocation makes every buyer strictly better
off](goal). -/
theorem isPerBuyerLQFS_pareto [Nonempty ι] :
    IsPerBuyerLQFS (J := J) B q fun v p x =>
      ¬ ∃ y, IsFeasible 1 y ∧ ∀ i, util v B p q i (x i) < util v B p q i (y i) := by
  refine ⟨⟨fun _ _ => {y | IsFeasible 1 y}, .ex, 0, 1, le_rfl, zero_le_one, fun i => {i}⟩,
    fun p x _ x' h => h, fun v p x _ => ?_⟩
  simp only [PerBuyer.Holds, Quantifier.Holds, zero_mul, one_mul, zero_add, sub_zero,
    minOver_singleton, Set.mem_ofPred_eq]
  push Not
  exact Iff.rfl

/-- **Weighted social welfare maximization is global LQFS**, for [nonnegative
weights](hyp:hβ). -/
theorem isGlobalLQFS_welfare {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i) :
    IsGlobalLQFS (J := J) B q fun v p x => ∀ y, IsFeasible 1 y →
      ∑ i, β i * util v B p q i (y i) ≤ ∑ i, β i * util v B p q i (x i) :=
  ⟨⟨fun _ _ => {y | IsFeasible 1 y}, β, hβ⟩, fun p x _ x' h => h, fun v p x _ => by
    simp [Global.Holds]⟩

/-- **Maximin and proportional shares agree** for divisible items in the linear market: [the maximin
share of buyer `i` is the value of `1/n` of every item](goal). -/
theorem mms_eq_proportional [Nonempty ι] (hv : ∀ i j, 0 ≤ v i j) (i : ι) :
    mms v B 1 p 0 i = value v i (fun _ => 1 / (Fintype.card ι : ℝ)) := by
  have hn : (0 : ℝ) < Fintype.card ι := by positivity
  refine le_antisymm ((mms_le_iff (fun _ => zero_le_one) i _).mpr fun y hy => ?_) ?_
  · rw [minOver_univ_le_iff]
    simp only [util_zero]
    by_contra hne
    push Not at hne
    have h1 := sum_lt_sum_of_nonempty univ_nonempty fun k (_ : k ∈ univ) => hne k
    rw [sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 : ∑ k, value v i (y k) = value v i fun j => ∑ k, y k j := by
      simp only [value, mul_sum]; exact sum_comm
    have h3 : (Fintype.card ι : ℝ) * value v i (fun _ => 1 / (Fintype.card ι : ℝ)) =
        value v i 1 := by
      rw [← value_smul]; congr 1; funext j; simp
    rw [h2, h3] at h1
    exact absurd (value_mono hv i hy.sum_le) (not_le.mpr h1)
  · have := (mms_le_iff (v := v) (B := B) (p := p) (q := 0) (s := 1)
      (fun _ => zero_le_one) i (mms v B 1 p 0 i)).mp le_rfl _ isFeasible_share
    simpa [minOver, util_zero] using this

end ExperimentLib.KroerEtAl
